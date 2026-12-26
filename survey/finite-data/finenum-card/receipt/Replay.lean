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
v n5
= 25 82
imp 83 10
all 84
imp 85 10
= 32 26
imp 87 10
all 88
imp 89 10
imp 64 90
imp 86 91
all 92
all 93
= 3 26
imp 95 10
all 96
imp 97 10
* 1 4
s 99
= 32 100
imp 101 10
all 102
imp 103 10
* 2 100
+ 105 6
= 82 106
imp 107 10
all 108
imp 109 10
imp 110 10
imp 104 111
imp 112 10
* 24 4
s 114
= 32 115
imp 116 10
all 117
imp 118 10
* 2 115
+ 120 6
= 82 121
imp 122 10
all 123
imp 124 10
imp 125 10
imp 119 126
imp 127 10
= 14 6
imp 128 129
imp 113 130
imp 30 131
imp 98 132
all 133
all 134
all 135
+ 0 2
= 137 4
imp 138 10
all 139
imp 140 10
imp 136 141
imp 94 142
all 143
all 144
all 145
all 146
* 24 26
s 148
= 32 149
imp 150 10
all 151
imp 152 10
* 2 149
+ 154 6
= 33 155
imp 156 10
all 157
imp 158 10
imp 159 10
imp 153 160
imp 161 10
= 32 4
imp 163 10
all 164
imp 165 10
imp 162 166
imp 86 167
all 168
all 169
* 1 33
s 171
= 32 172
imp 173 10
all 174
imp 175 10
* 2 172
+ 177 6
= 40 178
imp 179 10
all 180
imp 181 10
imp 182 10
imp 176 183
imp 184 10
imp 49 129
imp 185 186
imp 30 187
imp 98 188
all 189
all 190
all 191
= 32 14
imp 193 10
all 194
imp 195 10
* 31 82
s 197
= 25 198
imp 199 10
all 200
imp 201 10
* 2 198
+ 203 14
= 26 204
imp 205 10
all 206
imp 207 10
imp 208 10
imp 202 209
imp 210 10
imp 211 10
imp 166 212
imp 213 10
imp 214 10
all 215
imp 216 10
imp 217 10
= 3 14
imp 219 10
all 220
imp 221 10
imp 218 222
imp 196 223
imp 192 224
imp 170 225
all 226
all 227
all 228
all 229
all 230
imp 196 217
all 232
+ 6 2
= 234 14
imp 235 10
all 236
imp 237 10
imp 233 238
all 239
all 240
all 241
all 242
imp 243 10
imp 231 244
imp 245 10
imp 246 10
imp 147 247
imp 248 10
imp 249 10
imp 81 250
imp 251 10"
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
* 168 690
s 717
= 7 718
imp 719 89
all 720
imp 721 89
v n9
* 1 718
+ 724 5
= 723 725
imp 726 89
all 727
imp 728 89
imp 729 89
imp 722 730
imp 731 89
imp 732 528
imp 511 733
all 734
all 735
= 169 112
imp 737 89
all 738
imp 739 89
= 364 643
imp 741 89
all 742
imp 743 89
imp 744 89
imp 641 745
imp 746 89
imp 747 528
imp 740 748
imp 736 749
all 750
all 751
all 752
all 753
all 754
all 755
all 756
* 283 519
s 758
= 7 759
imp 760 89
all 761
imp 762 89
* 1 759
+ 764 5
= 690 765
imp 766 89
all 767
imp 768 89
imp 769 89
imp 763 770
imp 771 89
= 1 364
= 5 127
imp 773 774
imp 773 89
imp 776 104
imp 777 89
imp 775 778
imp 779 89
imp 780 89
imp 772 781
imp 782 89
imp 783 89
all 784
imp 785 89
imp 786 89
all 787
imp 788 89
imp 379 789
all 790
* 283 723
s 792
= 7 793
imp 794 89
all 795
imp 796 89
v n10
* 1 793
+ 799 5
= 798 800
imp 801 89
all 802
imp 803 89
imp 804 89
imp 797 805
imp 806 89
= 1 519
= 5 512
imp 808 809
imp 808 89
imp 811 104
imp 812 89
imp 810 813
imp 814 89
imp 815 89
imp 807 816
imp 817 89
imp 818 89
all 819
imp 820 89
imp 325 821
imp 511 822
all 823
all 824
imp 825 89
all 826
imp 827 89
imp 828 89
all 829
imp 830 89
imp 791 831
all 832
all 833
all 834
all 835
all 836
= 127 112
= 1 17
imp 838 839
imp 838 89
= 1 5
imp 841 842
imp 843 89
imp 840 844
imp 845 89
imp 846 89
all 847
imp 848 89
all 849
all 850
all 851
all 852
all 831
all 854
all 855
all 856
all 857
= 113 127
imp 859 89
all 860
imp 861 89
= 25 127
imp 863 89
all 864
imp 865 89
= 5 17
imp 867 89
= 5 112
imp 869 839
imp 869 89
imp 871 842
imp 872 89
imp 870 873
imp 874 89
= 7 127
imp 876 89
all 877
imp 878 89
imp 875 879
imp 868 880
imp 866 881
imp 862 882
all 883
all 884
all 885
all 886
= 17 112
imp 888 89
= 17 127
= 1 112
imp 890 891
imp 890 89
imp 893 839
imp 894 89
imp 892 895
imp 896 89
imp 774 891
imp 774 89
imp 899 842
imp 900 89
imp 898 901
imp 902 89
imp 903 37
imp 897 904
imp 871 905
imp 889 906
all 907
all 908
all 909
all 910
all 911
= 169 563
imp 913 89
all 914
imp 915 89
= 7 561
imp 917 89
all 918
imp 919 89
imp 732 920
imp 916 921
all 922
all 923
s 512
= 665 925
imp 926 89
all 927
imp 928 89
= 169 925
imp 930 89
all 931
imp 932 89
* 168 723
s 934
= 7 935
imp 936 89
all 937
imp 938 89
* 1 935
+ 940 5
= 798 941
imp 942 89
all 943
imp 944 89
imp 945 89
imp 939 946
imp 947 89
imp 948 37
imp 807 949
imp 933 950
imp 929 951
all 952
all 953
all 954
* 283 512
s 956
= 7 957
imp 958 89
all 959
imp 960 89
* 1 957
+ 962 5
= 519 963
imp 964 89
all 965
imp 966 89
imp 967 89
imp 961 968
imp 969 89
= 1 127
imp 971 869
imp 971 89
imp 973 104
imp 974 89
imp 972 975
imp 976 89
imp 977 89
imp 807 978
imp 979 89
imp 980 89
all 981
imp 982 89
imp 528 983
imp 511 984
all 985
all 986
imp 528 879
imp 511 988
all 989
all 990
= 665 512
imp 992 89
all 993
imp 994 89
imp 699 37
imp 772 996
imp 683 997
imp 995 998
all 999
all 1000
all 1001
imp 1002 89
imp 991 1003
imp 1004 89
imp 987 1005
imp 970 1006
imp 955 1007
imp 924 1008
all 1009
all 1010
all 1011
all 1012
all 1013
all 1014
all 1015
= 7 723
imp 1017 89
all 1018
imp 1019 89
imp 325 1020
imp 511 1021
all 1022
all 1023
imp 747 37
imp 624 1025
imp 683 1026
imp 995 1027
all 1028
all 1029
all 1030
= 113 519
imp 1032 89
all 1033
imp 1034 89
imp 1031 1035
imp 1024 1036
all 1037
all 1038
all 1039
= 7 925
imp 1041 89
all 1042
imp 1043 89
imp 325 1044
imp 916 1045
all 1046
all 1047
imp 933 1026
imp 929 1049
all 1050
all 1051
all 1052
= 665 561
imp 1054 89
all 1055
imp 1056 89
imp 1053 1057
imp 1048 1058
imp 1040 1059
all 1060
all 1061
all 1062
all 1063
= 7 512
imp 1065 89
all 1066
imp 1067 89
imp 325 1068
imp 511 1069
all 1070
all 1071
imp 1031 862
imp 1072 1073
all 1074
all 1075
all 1076
all 1077
* 6 364
s 1079
= 169 1080
imp 1081 89
all 1082
imp 1083 89
* 1 1080
+ 1085 17
= 512 1086
imp 1087 89
all 1088
imp 1089 89
imp 1090 89
imp 1084 1091
imp 1092 89
imp 1093 89
imp 879 1094
imp 1095 89
imp 1096 89
all 1097
imp 1098 89
imp 1099 89
= 665 17
imp 1101 89
all 1102
imp 1103 89
imp 1100 1104
imp 379 1105
imp 1002 1106
imp 991 1107
all 1108
all 1109
all 1110
all 1111
all 1112
imp 379 1099
all 1114
* 6 519
s 1116
= 169 1117
imp 1118 89
all 1119
imp 1120 89
* 1 1117
+ 1122 17
= 690 1123
imp 1124 89
all 1125
imp 1126 89
imp 1127 89
imp 1121 1128
imp 1129 89
imp 1130 89
imp 1068 1131
imp 1132 89
imp 325 1133
imp 511 1134
all 1135
all 1136
imp 1137 89
all 1138
imp 1139 89
imp 1140 89
all 1141
imp 1142 89
imp 1115 1143
all 1144
all 1145
all 1146
all 1147
imp 1115 204
all 1149
all 1150
all 1151
all 1152
imp 1153 89
imp 1113 1154
imp 1155 89
imp 1156 89
imp 1078 1157
imp 1158 89
hyp
mp 716 1160 1160
mp 1078 1160 1160
mp 1113 1160 1160
= 7 364
imp 1164 89
all 1165
imp 1166 89
* 6 512
s 1168
= 169 1169
imp 1170 89
all 1171
imp 1172 89
* 1 1169
+ 1174 17
= 519 1175
imp 1176 89
all 1177
imp 1178 89
imp 1179 89
imp 1173 1180
imp 1181 89
imp 1182 89
imp 1167 1183
imp 1184 89
imp 1185 89
all 1186
imp 1187 89
imp 379 1188
all 1189
= 7 519
imp 1191 89
all 1192
imp 1193 89
* 6 690
s 1195
= 169 1196
imp 1197 89
all 1198
imp 1199 89
* 1 1196
+ 1201 17
= 723 1202
imp 1203 89
all 1204
imp 1205 89
imp 1206 89
imp 1200 1207
imp 1208 89
imp 1209 89
imp 1194 1210
imp 1211 89
imp 325 1212
imp 511 1213
all 1214
all 1215
imp 1216 89
all 1217
imp 1218 89
imp 1219 89
all 1220
imp 1221 89
imp 1190 1222
imp 879 1131
imp 1224 89
imp 1225 89
all 1226
imp 1227 89
imp 379 1228
all 1229
* 6 723
s 1231
= 169 1232
imp 1233 89
all 1234
imp 1235 89
* 1 1232
+ 1237 17
= 798 1238
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
imp 1236 1243
imp 1244 89
imp 1245 89
imp 1068 1246
imp 1247 89
imp 325 1248
imp 511 1249
all 1250
all 1251
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
imp 1230 1258
all 1259
= 723 1086
imp 1261 89
all 1262
imp 1263 89
imp 1264 89
imp 1084 1265
imp 1266 89
imp 1267 89
imp 879 1268
imp 1269 89
imp 1270 89
all 1271
imp 1272 89
imp 379 1273
all 1274
v n11
= 1276 1123
imp 1277 89
all 1278
imp 1279 89
imp 1280 89
imp 1121 1281
imp 1282 89
imp 1283 89
imp 1068 1284
imp 1285 89
imp 325 1286
imp 511 1287
all 1288
all 1289
imp 1290 89
all 1291
imp 1292 89
imp 1293 89
all 1294
imp 1295 89
imp 1275 1296
all 1297
all 1298
spec 1147 112 1160
spec 1299 17 1300
spec 1260 5 1301
spec 1223 1 1302
mp 1115 1303 1160
= 364 318
imp 1305 89
all 1306
imp 1307 89
imp 1308 89
imp 307 1309
imp 1310 89
imp 1311 1194
imp 683 1312
all 1313
all 1314
= 665 519
imp 1316 89
all 1317
imp 1318 89
= 169 519
imp 1320 89
all 1321
imp 1322 89
= 512 617
imp 1324 89
all 1325
imp 1326 89
imp 1327 89
imp 616 1328
imp 1329 89
= 512 643
imp 1331 89
all 1332
imp 1333 89
imp 1334 89
imp 641 1335
imp 1336 89
imp 1337 37
imp 1330 1338
imp 1323 1339
imp 1319 1340
all 1341
all 1342
all 1343
= 128 364
imp 1345 89
all 1346
imp 1347 89
imp 1344 1348
imp 1315 1349
= 7 690
imp 1351 89
all 1352
imp 1353 89
imp 325 1354
imp 1323 1355
all 1356
all 1357
= 665 690
imp 1359 89
all 1360
imp 1361 89
= 169 690
imp 1363 89
all 1364
imp 1365 89
imp 1366 1026
imp 1362 1367
all 1368
all 1369
all 1370
+ 364 1
= 1372 512
imp 1373 89
all 1374
imp 1375 89
imp 1371 1376
imp 1358 1377
all 1378
spec 1077 112 1160
spec 1039 17 1380
spec 1379 5 1381
spec 1350 1 1382
= 665 1196
imp 1384 89
all 1385
imp 1386 89
+ 1201 112
= 723 1388
imp 1389 89
all 1390
imp 1391 89
imp 1392 89
imp 1387 1393
imp 1394 89
imp 1395 89
imp 1194 1396
imp 1397 89
imp 624 1398
imp 995 1399
= 7 381
imp 1401 89
all 1402
imp 1403 89
* 1 381
+ 1405 5
= 512 1406
imp 1407 89
all 1408
imp 1409 89
imp 1410 89
imp 1404 1411
imp 1412 89
imp 1354 1246
imp 1414 89
imp 1413 1415
imp 1323 1416
all 1417
spec 1418 5 1160
spec 1400 1 1419
mp 511 1420 1160
mp 325 1421 1160
mp 1068 1160 1160
intro 1423
intro 1424
mp 1132 1422 1425
intro 1426
dne 1427
intro 1428
intro 1429
gen 1430
gen 1431
mp 1072 1383 1432
= 562 935
imp 1434 89
all 1435
imp 1436 89
+ 940 127
= 798 1438
imp 1439 89
all 1440
imp 1441 89
imp 1442 89
imp 1437 1443
imp 1444 89
= 112 1
imp 948 1446
imp 1445 1447
* 283 798
s 1449
= 169 1450
imp 1451 89
all 1452
imp 1453 89
* 1 1450
+ 1455 17
= 1276 1456
imp 1457 89
all 1458
imp 1459 89
imp 1460 89
imp 1454 1461
imp 1462 89
= 7 1450
imp 1464 89
all 1465
imp 1466 89
+ 1455 5
= 1276 1468
imp 1469 89
all 1470
imp 1471 89
imp 1472 89
imp 1467 1473
imp 1474 89
imp 1475 104
imp 1463 1476
all 1477
* 283 1276
s 1479
= 169 1480
imp 1481 89
all 1482
imp 1483 89
v n12
* 1 1480
+ 1486 17
= 1485 1487
imp 1488 89
all 1489
imp 1490 89
imp 1491 89
imp 1484 1492
imp 1493 89
= 7 1480
imp 1495 89
all 1496
imp 1497 89
+ 1486 5
= 1485 1499
imp 1500 89
all 1501
imp 1502 89
imp 1503 89
imp 1498 1504
imp 1505 89
imp 1506 104
imp 1494 1507
all 1508
all 1509
v n13
= 1511 462
imp 1512 89
all 1513
imp 1514 89
imp 1515 89
imp 460 1516
imp 1517 89
= 1511 617
imp 1519 89
all 1520
imp 1521 89
imp 1522 89
imp 616 1523
imp 1524 89
imp 1525 104
imp 1518 1526
all 1527
all 1528
all 1529
spec 630 690 1160
spec 1530 519 1531
spec 1510 1 1532
spec 1478 17 1533
spec 1448 5 1534
= 562 519
imp 1536 89
all 1537
imp 1538 89
* 561 364
s 1540
= 7 1541
imp 1542 89
all 1543
imp 1544 89
* 1 1541
+ 1546 5
= 512 1547
imp 1548 89
all 1549
imp 1550 89
imp 1551 89
imp 1545 1552
imp 1553 89
= 562 1232
imp 1555 89
all 1556
imp 1557 89
+ 1237 127
= 798 1559
imp 1560 89
all 1561
imp 1562 89
imp 1563 89
imp 1558 1564
imp 1565 89
imp 1566 89
imp 1354 1567
imp 1568 89
imp 1554 1569
imp 1539 1570
* 6 798
s 1572
= 169 1573
imp 1574 89
all 1575
imp 1576 89
* 1 1573
+ 1578 17
= 1276 1579
imp 1580 89
all 1581
imp 1582 89
imp 1583 89
imp 1577 1584
imp 1585 89
imp 1586 89
imp 1020 1587
imp 1588 89
imp 528 1589
imp 1366 1590
all 1591
spec 1592 17 1160
spec 1571 1 1593
mp 995 1594 1160
mp 624 1595 1160
mp 1395 1160 1160
intro 1597
intro 1598
mp 1397 1596 1599
intro 1600
dne 1601
mp 1395 1535 1602
= 7 384
imp 1604 89
all 1605
imp 1606 89
* 1 384
+ 1608 5
= 512 1609
imp 1610 89
all 1611
imp 1612 89
imp 1613 89
imp 1607 1614
imp 1615 89
= 665 1232
imp 1617 89
all 1618
imp 1619 89
+ 1237 112
= 798 1621
imp 1622 89
all 1623
imp 1624 89
imp 1625 89
imp 1620 1626
imp 1627 89
imp 1628 89
imp 1354 1629
imp 1630 89
imp 1616 1631
imp 1319 1632
spec 1592 5 1160
spec 1633 1 1634
mp 683 1635 1160
mp 747 1636 1160
mp 1209 1160 1160
intro 1638
intro 1639
mp 1211 1637 1640
intro 1641
dne 1642
mp 1209 1603 1643
intro 1644
intro 1645
intro 1646
intro 1647
gen 1648
gen 1649
gen 1650
mp 1031 1433 1651
mp 862 1160 1652
intro 1653
gen 1654
mp 1139 1160 1655
intro 1656
dne 1657
mp 375 1160 1658
intro 1659
gen 1660
mp 1142 1304 1661
intro 1662
dne 1663
intro 1664
gen 1665
gen 1666
gen 1667
gen 1668
mp 1153 1163 1669
intro 1670
mp 1156 1162 1671
intro 1672
mp 1159 1161 1673
intro 1674
intro 1675
= 7 168
imp 1677 89
all 1678
imp 1679 89
imp 1680 1099
all 1681
imp 916 1134
all 1683
all 1684
imp 1685 89
all 1686
imp 1687 89
imp 1688 89
all 1689
imp 1690 89
imp 1682 1691
imp 1144 1692
all 1693
= 7 0
imp 1695 89
all 1696
imp 1697 89
= 169 425
imp 1699 89
all 1700
imp 1701 89
* 1 425
+ 1703 17
= 364 1704
imp 1705 89
all 1706
imp 1707 89
imp 1708 89
imp 1702 1709
imp 1710 89
imp 1711 89
imp 423 1712
imp 1713 89
imp 1714 89
all 1715
imp 1716 89
imp 1698 1717
all 1718
= 169 0
imp 1720 89
all 1721
imp 1722 89
imp 325 1185
imp 1723 1724
all 1725
all 1726
imp 1727 89
all 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
imp 1719 1733
ind 1144
= 0 318
imp 1736 89
all 1737
imp 1738 89
imp 1739 89
imp 307 1740
imp 1741 89
imp 1742 1096
imp 1723 1743
all 1744
all 1745
imp 1746 89
all 1747
imp 1748 89
spec 1731 0 1160
* 168 0
s 1751
= 7 1752
imp 1753 89
all 1754
imp 1755 89
* 1 1752
+ 1757 5
= 0 1758
imp 1759 89
all 1760
imp 1761 89
imp 1762 89
imp 1756 1763
imp 1764 89
imp 1765 1714
imp 1723 1766
all 1767
all 1768
spec 1747 0 1160
= 169 17
imp 1771 89
all 1772
imp 1773 89
spec 181 5 1160
= 2 17
imp 1776 89
all 1777
imp 1778 89
= 665 0
imp 1780 89
all 1781
imp 1782 89
= 665 5
imp 1784 89
all 1785
imp 1786 89
imp 97 1787
imp 1783 1788
= 562 17
imp 1790 89
all 1791
imp 1792 89
= 562 5
imp 1794 89
all 1795
imp 1796 89
imp 108 1797
imp 1793 1798
all 1799
spec 125 6 1160
spec 1800 0 1801
spec 1789 5 1802
mp 1723 1803 1160
spec 97 5 1160
mp 1779 1804 1805
mp 1774 1775 1806
intro 1807
dne 1808
intro 1809
intro 1810
gen 1811
gen 1812
mp 1769 1770 1813
intro 1814
mp 1749 1750 1815
intro 1816
intro 1817
mp 1734 1735 1818
imp 287 1188
spec 1820 1 1160
= 25 168
imp 1822 89
all 1823
imp 1824 89
imp 121 186
imp 740 1826
imp 108 1787
imp 1104 1828
all 1829
spec 125 193 1160
spec 1830 5 1831
spec 1827 6 1832
mp 379 1833 1160
spec 102 5 1160
mp 1825 1834 1835
mp 1680 1821 1836
intro 1837
gen 1838
mp 1115 1160 1839
imp 933 1213
all 1841
all 1842
imp 1843 89
all 1844
imp 1845 89
imp 1846 89
all 1847
imp 1848 89
s 519
= 169 1850
imp 1851 89
all 1852
imp 1853 89
imp 325 1415
imp 1854 1855
all 1856
all 1857
imp 1858 89
all 1859
imp 1860 89
imp 1861 89
all 1862
imp 1863 89
= 562 1169
imp 1865 89
all 1866
imp 1867 89
+ 1174 127
= 519 1869
imp 1870 89
all 1871
imp 1872 89
imp 1873 89
imp 1868 1874
imp 1875 89
imp 1876 89
imp 1167 1877
imp 1878 89
imp 1879 89
all 1880
= 665 283
imp 1882 89
all 1883
imp 1884 89
imp 1133 89
all 1886
imp 1887 89
imp 920 1888
spec 1889 17 1160
spec 92 168 1160
mp 1885 1890 1891
s 690
= 169 1893
imp 1894 89
all 1895
imp 1896 89
imp 325 1589
imp 1897 1898
all 1899
all 1900
imp 1901 89
all 1902
imp 1903 89
imp 1904 89
all 1905
imp 1906 89
* 925 5
s 1908
= 665 1909
imp 1910 89
all 1911
imp 1912 89
* 1 1909
+ 1914 112
= 17 1915
imp 1916 89
all 1917
imp 1918 89
imp 1919 89
imp 1913 1920
imp 1921 89
imp 528 325
imp 1366 1923
all 1924
all 1925
imp 1926 89
imp 1922 1927
imp 1928 89
imp 1929 89
all 1930
imp 1931 89
imp 1932 89
all 1933
* 1850 5
s 1935
= 665 1936
imp 1937 89
all 1938
imp 1939 89
* 1 1936
+ 1941 112
= 17 1942
imp 1943 89
all 1944
imp 1945 89
imp 1946 89
imp 1940 1947
imp 1948 89
= 169 723
imp 1950 89
all 1951
imp 1952 89
imp 1953 700
all 1954
all 1955
imp 1956 89
imp 1949 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
all 1963
imp 1964 89
imp 732 325
imp 683 1966
all 1967
all 1968
imp 1969 89
imp 679 1970
imp 1971 89
imp 1972 89
all 1973
imp 1974 89
imp 1975 89
all 1976
imp 1977 89
all 1978
= 798 692
imp 1980 89
all 1981
imp 1982 89
imp 1983 89
imp 689 1984
imp 1985 89
imp 1986 325
imp 683 1987
all 1988
all 1989
imp 1990 89
imp 679 1991
imp 1992 89
imp 1993 89
all 1994
imp 1995 89
imp 1996 89
all 1997
imp 1998 89
all 1999
all 2000
spec 715 17 1160
spec 2001 5 2002
spec 1979 112 2003
spec 1965 1 2004
s 723
= 169 2006
imp 2007 89
all 2008
imp 2009 89
= 7 798
imp 2011 89
all 2012
imp 2013 89
* 6 1276
s 2015
= 169 2016
imp 2017 89
all 2018
imp 2019 89
* 1 2016
+ 2021 17
= 1485 2022
imp 2023 89
all 2024
imp 2025 89
imp 2026 89
imp 2020 2027
imp 2028 89
imp 2029 89
imp 2014 2030
imp 2031 89
imp 325 2032
imp 2010 2033
all 2034
all 2035
imp 2036 89
all 2037
imp 2038 89
imp 2039 89
all 2040
imp 2041 89
s 798
= 169 2043
imp 2044 89
all 2045
imp 2046 89
= 7 1276
imp 2048 89
all 2049
imp 2050 89
* 6 1485
s 2052
= 169 2053
imp 2054 89
all 2055
imp 2056 89
* 1 2053
+ 2058 17
= 1511 2059
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
imp 2057 2064
imp 2065 89
imp 2066 89
imp 2051 2067
imp 2068 89
imp 325 2069
imp 2047 2070
all 2071
all 2072
imp 2073 89
all 2074
imp 2075 89
imp 2076 89
all 2077
imp 2078 89
imp 1311 2032
imp 2010 2080
all 2081
all 2082
imp 2083 89
all 2084
imp 2085 89
spec 2077 5 1160
spec 2084 1 1160
= 5 519
imp 2089 89
= 665 723
imp 2091 89
all 2092
imp 2093 89
= 665 2016
imp 2095 89
all 2096
imp 2097 89
+ 2021 112
= 1485 2099
imp 2100 89
all 2101
imp 2102 89
imp 2103 89
imp 2098 2104
imp 2105 89
imp 2106 89
imp 2014 2107
imp 2108 89
imp 772 2109
imp 2094 2110
= 169 798
imp 2112 89
all 2113
imp 2114 89
imp 732 2069
imp 2115 2116
all 2117
spec 2118 5 1160
spec 2111 1 2119
mp 1366 2120 1160
imp 732 1413
imp 2115 2122
all 2123
all 2124
= 169 1276
imp 2126 89
all 2127
imp 2128 89
imp 948 528
imp 2129 2130
all 2131
all 2132
imp 624 772
imp 2094 2134
imp 2133 2135
= 169 1485
imp 2137 89
all 2138
imp 2139 89
* 168 798
s 2141
= 7 2142
imp 2143 89
all 2144
imp 2145 89
* 1 2142
+ 2147 5
= 1276 2148
imp 2149 89
all 2150
imp 2151 89
imp 2152 89
imp 2146 2153
imp 2154 89
imp 2155 699
imp 2140 2156
all 2157
all 2158
imp 1413 732
imp 2115 2160
imp 2159 2161
all 2162
* 168 1276
s 2164
= 7 2165
imp 2166 89
all 2167
imp 2168 89
* 1 2165
+ 2170 5
= 1485 2171
imp 2172 89
all 2173
imp 2174 89
imp 2175 89
imp 2169 2176
imp 2177 89
imp 2178 732
imp 511 2179
all 2180
all 2181
imp 528 948
imp 740 2183
imp 2182 2184
all 2185
all 2186
* 168 1485
s 2188
= 7 2189
imp 2190 89
all 2191
imp 2192 89
* 1 2189
+ 2194 5
= 1511 2195
imp 2196 89
all 2197
imp 2198 89
imp 2199 89
imp 2193 2200
imp 2201 89
= 798 521
imp 2203 89
all 2204
imp 2205 89
imp 2206 89
imp 518 2207
imp 2208 89
imp 2202 2209
imp 511 2210
all 2211
all 2212
= 690 643
imp 2214 89
all 2215
imp 2216 89
imp 2217 89
imp 641 2218
imp 2219 89
imp 2220 2155
imp 740 2221
imp 2213 2222
all 2223
all 2224
all 2225
* 168 1511
s 2227
= 7 2228
imp 2229 89
all 2230
imp 2231 89
v n14
* 1 2228
+ 2234 5
= 2233 2235
imp 2236 89
all 2237
imp 2238 89
imp 2239 89
imp 2232 2240
imp 2241 89
imp 2242 528
imp 511 2243
all 2244
all 2245
imp 747 2178
imp 740 2247
imp 2246 2248
all 2249
all 2250
all 2251
all 2252
v n15
= 2254 725
imp 2255 89
all 2256
imp 2257 89
imp 2258 89
imp 722 2259
imp 2260 89
imp 2261 528
imp 511 2262
all 2263
all 2264
= 1511 521
imp 2266 89
all 2267
imp 2268 89
imp 2269 89
imp 518 2270
imp 2271 89
imp 747 2272
imp 740 2273
imp 2265 2274
all 2275
all 2276
all 2277
all 2278
all 2279
spec 756 512 1160
spec 2280 364 2281
spec 2253 112 2282
spec 2226 17 2283
spec 2187 519 2284
spec 2163 5 2285
spec 2136 1 2286
mp 2125 2287 1160
mp 1366 2288 1160
mp 325 2289 1160
mp 528 2121 2290
intro 2291
= 25 690
imp 2293 89
all 2294
imp 2295 89
= 17 1
imp 2297 89
imp 2298 1787
imp 121 2299
spec 210 5 1160
spec 2300 519 2301
= 665 6
imp 2303 89
all 2304
imp 2305 89
imp 2306 121
spec 252 5 1160
spec 2307 519 2308
mp 1897 2309 1160
mp 2296 2302 2310
mp 2090 2311 1160
mp 1366 2292 2312
mp 1589 1160 2313
intro 2314
imp 2178 89
imp 2115 2316
imp 2317 89
refl 5
law 2319
subst 839 5 519 1160 2320
+ 2006 1
= 2322 2016
imp 2323 89
all 2324
imp 2325 89
+ 2021 723
= 1485 2327
imp 2328 89
all 2329
imp 2330 89
imp 2331 89
imp 2326 2332
imp 2333 89
imp 2334 89
imp 2014 2335
imp 2336 89
* 1893 112
s 2338
= 7 2339
imp 2340 89
all 2341
imp 2342 89
* 1 2339
+ 2344 5
= 127 2345
imp 2346 89
all 2347
imp 2348 89
imp 2349 89
imp 2343 2350
imp 2351 89
+ 563 1
= 2353 2339
imp 2354 89
all 2355
imp 2356 89
+ 2344 364
= 127 2358
imp 2359 89
all 2360
imp 2361 89
imp 2362 89
imp 2357 2363
imp 2364 89
+ 925 1
* 2006 127
s 2367
= 2366 2368
imp 2369 89
all 2370
imp 2371 89
* 1 2368
+ 2373 512
= 364 2374
imp 2375 89
all 2376
imp 2377 89
imp 2378 89
imp 2372 2379
imp 2380 89
= 7 2368
imp 2382 89
all 2383
imp 2384 89
+ 2373 5
= 364 2386
imp 2387 89
all 2388
imp 2389 89
imp 2390 89
imp 2385 2391
imp 2392 89
= 364 1
imp 2393 2394
imp 2381 2395
* 2043 364
s 2397
= 169 2398
imp 2399 89
all 2400
imp 2401 89
* 1 2398
+ 2403 17
= 512 2404
imp 2405 89
all 2406
imp 2407 89
imp 2408 89
imp 2402 2409
imp 2410 89
= 7 2398
imp 2412 89
all 2413
imp 2414 89
+ 2403 5
= 512 2416
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
imp 2415 2421
imp 2422 89
imp 2423 104
imp 2411 2424
all 2425
= 169 957
imp 2427 89
all 2428
imp 2429 89
+ 962 17
= 519 2431
imp 2432 89
all 2433
imp 2434 89
imp 2435 89
imp 2430 2436
imp 2437 89
imp 970 104
imp 2438 2439
all 2440
all 2441
= 690 462
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
imp 460 2447
imp 2448 89
= 690 617
imp 2450 89
all 2451
imp 2452 89
imp 2453 89
imp 616 2454
imp 2455 89
imp 2456 104
imp 2449 2457
all 2458
all 2459
all 2460
spec 630 112 1160
spec 2461 17 2462
spec 2442 519 2463
spec 2426 127 2464
spec 2396 1 2465
mp 2365 2466 1160
subst 1711 5 519 1160 1160
mp 2352 2467 2468
subst 2337 127 1 2469 1160
subst 2318 519 5 2321 2470
mp 1589 1160 2471
intro 2472
mp 2090 2315 2473
intro 2474
dne 2475
intro 2476
intro 2477
gen 2478
gen 2479
mp 1901 2088 2480
intro 2481
mp 2086 2087 2482
intro 2483
intro 2484
mp 1926 1160 1160
intro 2486
intro 2487
mp 1928 1160 2488
intro 2489
dne 2490
mp 1926 2485 2491
intro 2492
mp 1922 1160 1160
intro 2494
intro 2495
mp 1928 1160 2496
intro 2497
dne 2498
mp 1922 2493 2499
intro 2500
mp 1929 2501 1160
mp 2079 1160 2502
intro 2503
gen 2504
mp 1931 1160 2505
intro 2506
dne 2507
mp 2042 1160 2508
intro 2509
gen 2510
mp 1934 2005 2511
intro 2512
dne 2513
mp 1907 1160 2514
intro 2515
gen 2516
mp 1881 1892 2517
intro 2518
dne 2519
mp 1864 1160 2520
intro 2521
gen 2522
mp 1139 1160 2523
intro 2524
dne 2525
mp 1849 1160 2526
intro 2527
gen 2528
mp 1142 1840 2529
intro 2530
dne 2531
intro 2532
intro 2533
gen 2534
mp 1694 1819 2535
gen 2536
gen 2537
gen 2538
mp 1148 1676 2539
intro 2540
* 563 5
s 2542
= 665 2543
imp 2544 89
all 2545
imp 2546 89
* 1 2543
+ 2548 112
= 17 2549
imp 2550 89
all 2551
imp 2552 89
imp 2553 89
imp 2547 2554
imp 2555 89
imp 1323 1966
all 2557
all 2558
imp 2559 89
imp 2556 2560
imp 2561 89
imp 2562 89
all 2563
imp 2564 89
imp 2565 89
all 2566
imp 948 325
imp 1366 2568
all 2569
all 2570
imp 2571 89
imp 1922 2572
imp 2573 89
imp 2574 89
all 2575
imp 2576 89
imp 2577 89
all 2578
imp 2579 89
imp 2155 325
imp 683 2581
all 2582
all 2583
imp 2584 89
imp 679 2585
imp 2586 89
imp 2587 89
all 2588
imp 2589 89
imp 2590 89
all 2591
imp 2592 89
all 2593
= 1485 692
imp 2595 89
all 2596
imp 2597 89
imp 2598 89
imp 689 2599
imp 2600 89
imp 2601 325
imp 683 2602
all 2603
all 2604
imp 2605 89
imp 679 2606
imp 2607 89
imp 2608 89
all 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
all 2614
all 2615
spec 715 127 1160
spec 2616 112 2617
spec 2594 17 2618
spec 2580 1 2619
= 562 112
imp 2621 89
all 2622
imp 2623 89
= 2353 127
imp 2625 89
all 2626
imp 2627 89
= 665 1893
imp 2629 89
all 2630
imp 2631 89
imp 1897 1026
imp 2632 2633
all 2634
all 2635
all 2636
imp 1854 1069
all 2638
all 2639
imp 1897 1312
all 2641
all 2642
= 665 2006
imp 2644 89
all 2645
imp 2646 89
imp 2010 1339
imp 2647 2648
all 2649
all 2650
all 2651
= 2366 364
imp 2653 89
all 2654
imp 2655 89
imp 2652 2656
imp 2643 2657
imp 2010 1355
all 2659
all 2660
= 665 2043
imp 2662 89
all 2663
imp 2664 89
imp 2047 1026
imp 2665 2666
all 2667
all 2668
all 2669
+ 1850 1
= 2671 512
imp 2672 89
all 2673
imp 2674 89
imp 2670 2675
imp 2661 2676
all 2677
spec 1039 561 1380
spec 2678 5 2679
spec 2658 1 2680
imp 809 89
imp 807 1194
imp 1362 2683
imp 2155 1354
imp 1953 2685
all 2686
spec 2687 5 1160
spec 2684 1 2688
mp 1323 2689 1160
imp 2155 1413
imp 1953 2691
all 2692
all 2693
imp 2178 528
imp 2115 2695
all 2696
all 2697
imp 624 807
imp 1362 2699
imp 2698 2700
imp 2202 699
imp 2129 2702
all 2703
all 2704
imp 1413 2155
imp 1953 2706
imp 2705 2707
all 2708
imp 2242 732
imp 511 2710
all 2711
all 2712
imp 528 2178
imp 740 2714
imp 2713 2715
all 2716
all 2717
* 168 2233
s 2719
= 7 2720
imp 2721 89
all 2722
imp 2723 89
* 1 2720
+ 2725 5
= 2254 2726
imp 2727 89
all 2728
imp 2729 89
imp 2730 89
imp 2724 2731
imp 2732 89
imp 2733 2209
imp 511 2734
all 2735
all 2736
imp 2220 2202
imp 740 2738
imp 2737 2739
all 2740
all 2741
all 2742
* 168 2254
s 2744
= 7 2745
imp 2746 89
all 2747
imp 2748 89
v n16
* 1 2745
+ 2751 5
= 2750 2752
imp 2753 89
all 2754
imp 2755 89
imp 2756 89
imp 2749 2757
imp 2758 89
imp 2759 528
imp 511 2760
all 2761
all 2762
imp 747 2242
imp 740 2764
imp 2763 2765
all 2766
all 2767
all 2768
all 2769
v n17
= 2771 725
imp 2772 89
all 2773
imp 2774 89
imp 2775 89
imp 722 2776
imp 2777 89
imp 2778 528
imp 511 2779
all 2780
all 2781
= 2254 521
imp 2783 89
all 2784
imp 2785 89
imp 2786 89
imp 518 2787
imp 2788 89
imp 747 2789
imp 740 2790
imp 2782 2791
all 2792
all 2793
all 2794
all 2795
all 2796
spec 756 690 1160
spec 2797 519 2798
spec 2770 112 2799
spec 2743 17 2800
spec 2718 512 2801
spec 2709 5 2802
spec 2701 1 2803
mp 2694 2804 1160
mp 1323 2805 1160
mp 325 2806 1160
mp 732 2690 2807
intro 2808
= 25 519
imp 2810 89
all 2811
imp 2812 89
spec 2300 512 2301
spec 2307 512 2308
mp 1854 2815 1160
mp 2813 2814 2816
mp 2682 2817 1160
mp 1323 2809 2818
mp 1068 1160 2819
intro 2820
* 1850 112
s 2822
= 2353 2823
imp 2824 89
all 2825
imp 2826 89
* 1 2823
+ 2828 364
= 127 2829
imp 2830 89
all 2831
imp 2832 89
imp 2833 89
imp 2827 2834
imp 2835 89
= 7 2823
imp 2837 89
all 2838
imp 2839 89
+ 2828 5
= 127 2841
imp 2842 89
all 2843
imp 2844 89
imp 2845 89
imp 2840 2846
imp 2847 89
* 1893 127
s 2849
= 169 2850
imp 2851 89
all 2852
imp 2853 89
* 1 2850
+ 2855 17
= 364 2856
imp 2857 89
all 2858
imp 2859 89
imp 2860 89
imp 2854 2861
imp 2862 89
= 7 2850
imp 2864 89
all 2865
imp 2866 89
+ 2855 5
= 364 2868
imp 2869 89
all 2870
imp 2871 89
imp 2872 89
imp 2867 2873
imp 2874 89
imp 2875 104
imp 2863 2876
* 2006 364
s 2878
= 169 2879
imp 2880 89
all 2881
imp 2882 89
* 1 2879
+ 2884 17
= 512 2885
imp 2886 89
all 2887
imp 2888 89
imp 2889 89
imp 2883 2890
imp 2891 89
= 7 2879
imp 2893 89
all 2894
imp 2895 89
+ 2884 5
= 512 2897
imp 2898 89
all 2899
imp 2900 89
imp 2901 89
imp 2896 2902
imp 2903 89
imp 2904 104
imp 2892 2905
all 2906
spec 2442 512 2463
spec 2907 1 2908
spec 2877 127 2909
subst 1711 5 512 1160 1160
mp 2848 2910 2911
mp 2836 2912 1160
refl 1
law 2914
subst 842 1 127 2913 2915
subst 1194 127 1 2916 1160
mp 1068 1160 2917
intro 2918
mp 2682 2821 2919
intro 2920
dne 2921
intro 2922
intro 2923
gen 2924
gen 2925
mp 2640 2681 2926
= 17 519
imp 2928 89
= 562 723
imp 2930 89
all 2931
imp 2932 89
* 561 798
s 2934
= 7 2935
imp 2936 89
all 2937
imp 2938 89
* 1 2935
+ 2940 5
= 1276 2941
imp 2942 89
all 2943
imp 2944 89
imp 2945 89
imp 2939 2946
imp 2947 89
= 112 17
imp 1475 2949
imp 2948 2950
imp 2094 2951
imp 2933 2952
= 2353 798
imp 2954 89
all 2955
imp 2956 89
* 563 1276
s 2958
= 7 2959
imp 2960 89
all 2961
imp 2962 89
* 1 2959
+ 2964 5
= 1485 2965
imp 2966 89
all 2967
imp 2968 89
imp 2969 89
imp 2963 2970
imp 2971 89
= 127 5
imp 2178 2973
imp 2972 2974
imp 2115 2975
imp 2957 2976
all 2977
= 665 1276
imp 2979 89
all 2980
imp 2981 89
* 283 1485
s 2983
= 7 2984
imp 2985 89
all 2986
imp 2987 89
* 1 2984
+ 2989 5
= 1511 2990
imp 2991 89
all 2992
imp 2993 89
imp 2994 89
imp 2988 2995
imp 2996 89
imp 2202 37
imp 2997 2998
imp 2129 2999
imp 2982 3000
all 3001
all 3002
spec 3003 17 1160
spec 2978 5 3004
spec 2953 1 3005
mp 1362 3006 1160
mp 1366 3007 1160
imp 1554 2948
imp 2933 3009
imp 2705 3010
imp 2140 2710
all 3012
all 3013
imp 2115 2714
imp 3014 3015
all 3016
imp 2733 948
imp 511 3018
all 3019
all 3020
imp 699 2202
imp 740 3022
imp 3021 3023
all 3024
all 3025
= 1276 521
imp 3027 89
all 3028
imp 3029 89
imp 3030 89
imp 518 3031
imp 3032 89
imp 2759 3033
imp 511 3034
all 3035
all 3036
= 723 643
imp 3038 89
all 3039
imp 3040 89
imp 3041 89
imp 641 3042
imp 3043 89
imp 3044 2242
imp 740 3045
imp 3037 3046
all 3047
all 3048
all 3049
* 168 2750
s 3051
= 7 3052
imp 3053 89
all 3054
imp 3055 89
* 1 3052
+ 3057 5
= 2771 3058
imp 3059 89
all 3060
imp 3061 89
imp 3062 89
imp 3056 3063
imp 3064 89
imp 3065 528
imp 511 3066
all 3067
all 3068
imp 747 2733
imp 740 3070
imp 3069 3071
all 3072
all 3073
all 3074
all 3075
v n18
= 3077 725
imp 3078 89
all 3079
imp 3080 89
imp 3081 89
imp 722 3082
imp 3083 89
imp 3084 528
imp 511 3085
all 3086
all 3087
= 2750 521
imp 3089 89
all 3090
imp 3091 89
imp 3092 89
imp 518 3093
imp 3094 89
imp 747 3095
imp 740 3096
imp 3088 3097
all 3098
all 3099
all 3100
all 3101
all 3102
spec 756 723 1160
spec 3103 690 3104
spec 3076 127 3105
spec 3050 112 3106
spec 3026 519 3107
spec 3017 17 3108
spec 3011 1 3109
mp 2698 3110 1160
mp 1362 3111 1160
mp 624 3112 1160
mp 807 3008 3113
imp 1616 1475
imp 2094 3115
imp 2705 3116
spec 3017 5 3108
spec 3117 1 3118
mp 2698 3119 1160
mp 1366 3120 1160
mp 747 3121 1160
mp 948 3114 3122
intro 3123
mp 1366 3124 2312
mp 37 1160 3125
intro 3126
= 2671 1573
imp 3128 89
all 3129
imp 3130 89
+ 1578 519
= 1276 3132
imp 3133 89
all 3134
imp 3135 89
imp 3136 89
imp 3131 3137
imp 3138 89
imp 3139 89
imp 1020 3140
imp 3141 89
imp 3142 89
all 3143
imp 3144 89
= 2366 793
imp 3146 89
all 3147
imp 3148 89
+ 799 512
= 798 3150
imp 3151 89
all 3152
imp 3153 89
imp 3154 89
imp 3149 3155
imp 3156 89
imp 3157 89
imp 1362 3158
imp 3159 89
spec 3143 17 1160
mp 1362 1160 1160
= 2366 2850
imp 3163 89
all 3164
imp 3165 89
+ 2855 512
= 364 3167
imp 3168 89
all 3169
imp 3170 89
imp 3171 89
imp 3166 3172
imp 3173 89
* 2043 512
s 3175
= 169 3176
imp 3177 89
all 3178
imp 3179 89
* 1 3176
+ 3181 17
= 519 3182
imp 3183 89
all 3184
imp 3185 89
imp 3186 89
imp 3180 3187
imp 3188 89
= 7 3176
imp 3190 89
all 3191
imp 3192 89
+ 3181 5
= 519 3194
imp 3195 89
all 3196
imp 3197 89
imp 3198 89
imp 3193 3199
imp 3200 89
imp 3201 104
imp 3189 3202
all 3203
= 169 759
imp 3205 89
all 3206
imp 3207 89
+ 764 17
= 690 3209
imp 3210 89
all 3211
imp 3212 89
imp 3213 89
imp 3208 3214
imp 3215 89
imp 772 104
imp 3216 3217
all 3218
all 3219
= 723 462
imp 3221 89
all 3222
imp 3223 89
imp 3224 89
imp 460 3225
imp 3226 89
= 723 617
imp 3228 89
all 3229
imp 3230 89
imp 3231 89
imp 616 3232
imp 3233 89
imp 3234 104
imp 3227 3235
all 3236
all 3237
all 3238
spec 630 127 1160
spec 3239 112 3240
spec 3220 519 3241
spec 3204 1 3242
spec 2906 364 3243
subst 1093 5 519 1160 1160
mp 2875 3244 3245
mp 3174 3246 1160
subst 2948 1 364 3247 3113
mp 3157 3162 3248
intro 3249
mp 3160 3161 3250
intro 3251
mp 3145 1160 3252
intro 3253
dne 3254
mp 37 1160 3255
intro 3256
mp 2090 3127 3257
intro 3258
dne 3259
intro 3260
= 113 690
imp 3262 89
all 3263
imp 3264 89
imp 1446 89
imp 3266 1797
imp 635 3267
spec 210 17 1160
spec 3268 519 3269
= 562 6
imp 3271 89
all 3272
imp 3273 89
imp 3274 635
spec 252 17 1160
spec 3275 519 3276
mp 2632 3277 1160
mp 3265 3270 3278
mp 2929 3279 1160
mp 1362 3261 3280
mp 37 1160 3281
intro 3282
= 2366 935
imp 3284 89
all 3285
imp 3286 89
+ 940 512
= 798 3288
imp 3289 89
all 3290
imp 3291 89
imp 3292 89
imp 3287 3293
imp 3294 89
imp 3295 89
imp 1366 3296
imp 3297 89
spec 3143 5 1160
mp 1366 1160 1160
subst 1093 17 519 1160 1160
mp 2875 3244 3301
mp 3174 3302 1160
subst 1475 1 364 3303 3122
mp 3295 3300 3304
intro 3305
mp 3298 3299 3306
intro 3307
mp 3145 1160 3308
intro 3309
dne 3310
intro 3311
mp 1366 3312 2312
mp 37 1160 3313
intro 3314
subst 1446 519 5 2321 1160
mp 37 1160 3316
intro 3317
mp 2090 3315 3318
intro 3319
dne 3320
mp 37 1160 3321
intro 3322
mp 2929 3283 3323
intro 3324
dne 3325
intro 3326
intro 3327
intro 3328
intro 3329
gen 3330
gen 3331
gen 3332
mp 2637 2927 3333
intro 3334
mp 2559 1160 1160
intro 3336
intro 3337
mp 2561 1160 3338
intro 3339
dne 3340
mp 2559 3335 3341
intro 3342
mp 2556 1160 1160
intro 3344
intro 3345
mp 2561 1160 3346
intro 3347
dne 3348
mp 2556 3343 3349
intro 3350
mp 2562 3351 1160
mp 2628 1160 3352
intro 3353
gen 3354
mp 2564 1160 3355
intro 3356
dne 3357
mp 2624 1160 3358
intro 3359
gen 3360
mp 2567 2620 3361
intro 3362
dne 3363
intro 3364
intro 3365
intro 3366
intro 3367
gen 3368
gen 3369
gen 3370
gen 3371
gen 3372
mp 1113 2541 3373
intro 3374
imp 511 1045
all 3376
all 3377
= 113 561
imp 3379 89
all 3380
imp 3381 89
imp 1031 3382
imp 3378 3383
all 3384
all 3385
all 3386
imp 1077 3387
all 3388
imp 325 1698
imp 511 3390
all 3391
all 3392
= 113 0
imp 3394 89
all 3395
imp 3396 89
imp 1031 3397
imp 3393 3398
all 3399
all 3400
all 3401
ind 1077
= 17 0
imp 3404 89
* 51 17
s 3406
= 7 3407
imp 3408 89
all 3409
imp 3410 89
* 1 3407
+ 3412 5
= 112 3413
imp 3414 89
all 3415
imp 3416 89
imp 3417 89
imp 3411 3418
imp 3419 89
imp 3420 89
all 3421
imp 1311 89
all 3423
imp 3424 89
all 3425
spec 335 5 1160
spec 3426 1 3427
spec 333 0 3428
= 128 0
imp 3430 89
all 3431
imp 3432 89
spec 181 1 1160
imp 97 186
imp 1723 3435
spec 1830 0 1831
spec 3436 1 3437
= 216 364
imp 3439 89
all 3440
imp 3441 89
* 51 112
s 3443
= 7 3444
imp 3445 89
all 3446
imp 3447 89
* 1 3444
+ 3449 5
= 127 3450
imp 3451 89
all 3452
imp 3453 89
imp 3454 89
imp 3448 3455
imp 3456 89
imp 3457 1698
imp 3442 3458
imp 747 1698
imp 683 3460
all 3461
spec 3462 0 1160
spec 3459 1 3463
= 0 112
imp 3465 89
= 2 127
imp 3467 89
all 3468
imp 3469 89
= 0 1
imp 3471 89
imp 3472 229
imp 97 3473
spec 210 0 1160
spec 3474 112 3475
spec 97 112 1160
mp 3470 3476 3477
= 112 0
refl 0
law 3480
subst 191 0 112 1160 3481
mp 3479 1160 3482
intro 3483
mp 3466 3478 3484
mp 359 3464 3485
mp 3420 3486 1160
mp 1698 3438 3487
spec 97 1 1160
mp 97 3488 3489
mp 180 3434 3490
intro 3491
dne 3492
mp 3433 1160 3493
intro 3494
gen 3495
mp 3422 3429 3496
intro 3497
dne 3498
mp 3397 1160 3499
intro 3500
= 8 0
imp 3502 89
all 3503
imp 3504 89
refl 17
law 3506
subst 891 17 0 1160 3507
spec 97 0 1160
subst 3505 0 17 3508 3509
mp 3397 1160 3510
intro 3511
mp 3405 3501 3512
intro 3513
dne 3514
intro 3515
intro 3516
gen 3517
gen 3518
gen 3519
mp 3402 3403 3520
= 112 193
imp 3522 89
all 3523
spec 198 17 1160
mp 3405 3525 1160
= 128 563
imp 3527 89
all 3528
imp 3529 89
= 8 925
imp 3531 89
all 3532
imp 3533 89
refl 112
law 3535
subst 971 112 193 1160 3536
= 169 561
imp 3538 89
all 3539
imp 3540 89
imp 1413 37
imp 1616 3542
imp 3541 3543
imp 1057 3544
all 3545
all 3546
all 3547
= 7 1850
imp 3549 89
all 3550
imp 3551 89
imp 747 3552
imp 586 3553
all 3554
all 3555
imp 325 2014
imp 511 3557
all 3558
all 3559
imp 1031 3265
imp 3560 3561
all 3562
all 3563
all 3564
imp 325 2051
imp 511 3566
all 3567
all 3568
= 113 723
imp 3570 89
all 3571
imp 3572 89
imp 1031 3573
imp 3569 3574
all 3575
all 3576
all 3577
= 512 318
imp 3579 89
all 3580
imp 3581 89
imp 3582 89
imp 307 3583
imp 3584 89
= 7 1893
imp 3586 89
all 3587
imp 3588 89
imp 3585 3589
imp 3541 3590
all 3591
all 3592
= 665 563
imp 3594 89
all 3595
imp 3596 89
= 519 617
imp 3598 89
all 3599
imp 3600 89
imp 3601 89
imp 616 3602
imp 3603 89
= 519 643
imp 3605 89
all 3606
imp 3607 89
imp 3608 89
imp 641 3609
imp 3610 89
imp 3611 37
imp 3604 3612
imp 916 3613
imp 3597 3614
all 3615
all 3616
all 3617
imp 3618 933
imp 3593 3619
imp 3578 3620
= 7 1485
imp 3622 89
all 3623
imp 3624 89
imp 325 3625
imp 511 3626
all 3627
all 3628
= 113 798
imp 3630 89
all 3631
imp 3632 89
imp 1031 3633
imp 3629 3634
all 3635
all 3636
all 3637
= 7 2006
imp 3639 89
all 3640
imp 3641 89
imp 325 3642
imp 916 3643
all 3644
all 3645
= 665 1850
imp 3647 89
all 3648
imp 3649 89
imp 1053 3650
imp 3646 3651
imp 3638 3652
all 3653
= 7 1511
imp 3655 89
all 3656
imp 3657 89
imp 325 3658
imp 511 3659
all 3660
all 3661
= 113 1276
imp 3663 89
all 3664
imp 3665 89
imp 1031 3666
imp 3662 3667
all 3668
all 3669
all 3670
= 7 2043
imp 3672 89
all 3673
imp 3674 89
imp 325 3675
imp 916 3676
all 3677
all 3678
imp 1053 2632
imp 3679 3680
imp 3671 3681
all 3682
all 3683
spec 1063 127 1160
spec 3684 1 3685
spec 3654 17 3686
spec 3621 5 3687
mp 3565 3688 1160
imp 1413 3589
imp 740 3690
all 3691
all 3692
subst 3693 112 193 1160 1160
mp 3556 3689 3694
= 665 127
imp 3696 89
all 3697
imp 3698 89
= 169 127
imp 3700 89
all 3701
imp 3702 89
imp 528 37
imp 970 3704
imp 3703 3705
imp 3699 3706
all 3707
all 3708
all 3709
subst 3710 112 193 1160 1160
mp 3548 3695 3711
subst 3534 193 112 3537 3712
mp 3530 1160 3713
intro 3714
gen 3715
mp 3524 3526 3716
intro 3717
dne 3718
mp 3382 1160 3719
intro 3720
= 8 563
imp 3722 89
all 3723
imp 3724 89
spec 97 283 1160
subst 3725 0 17 3508 3726
mp 3382 1160 3727
intro 3728
mp 3405 3721 3729
intro 3730
dne 3731
intro 3732
intro 3733
gen 3734
gen 3735
gen 3736
intro 3737
gen 3738
mp 3389 3521 3739
mp 1078 3375 3740
intro 3741
* 561 17
s 3743
= 7 3744
imp 3745 89
all 3746
imp 3747 89
* 1 3744
+ 3749 5
= 112 3750
imp 3751 89
all 3752
imp 3753 89
imp 3754 89
imp 3748 3755
imp 3756 89
imp 3757 89
all 3758
spec 333 17 3428
= 1 723
= 5 364
imp 3761 3762
imp 3761 89
imp 3764 104
imp 3765 89
imp 3763 3766
imp 3767 89
imp 3768 89
imp 772 3769
imp 3770 89
imp 3771 89
all 3772
imp 3773 89
imp 325 3774
imp 1366 3775
all 3776
all 3777
imp 3778 89
all 3779
imp 3780 89
imp 3781 89
all 3782
* 283 690
s 3784
= 7 3785
imp 3786 89
all 3787
imp 3788 89
* 1 3785
+ 3790 5
= 723 3791
imp 3792 89
all 3793
imp 3794 89
imp 3795 89
imp 3789 3796
imp 3797 89
= 1 798
imp 3799 809
imp 3799 89
imp 3801 104
imp 3802 89
imp 3800 3803
imp 3804 89
imp 3805 89
imp 3798 3806
imp 3807 89
imp 3808 89
all 3809
imp 3810 89
imp 325 3811
imp 511 3812
all 3813
all 3814
imp 3815 89
all 3816
imp 3817 89
imp 3818 89
all 3819
imp 3820 89
= 1 1276
imp 3822 809
imp 3822 89
imp 3824 104
imp 3825 89
imp 3823 3826
imp 3827 89
imp 3828 89
imp 807 3829
imp 3830 89
imp 3831 89
all 3832
imp 3833 89
imp 325 3834
imp 511 3835
all 3836
all 3837
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
all 3842
imp 3843 89
all 3844
imp 1475 816
imp 3846 89
imp 3847 89
all 3848
imp 3849 89
imp 325 3850
imp 511 3851
all 3852
all 3853
imp 3854 89
all 3855
imp 3856 89
imp 3857 89
all 3858
imp 3859 89
all 3860
all 3861
= 1485 800
imp 3863 89
all 3864
imp 3865 89
imp 3866 89
imp 797 3867
imp 3868 89
imp 3869 816
imp 3870 89
imp 3871 89
all 3872
imp 3873 89
imp 325 3874
imp 511 3875
all 3876
all 3877
imp 3878 89
all 3879
imp 3880 89
imp 3881 89
all 3882
imp 3883 89
all 3884
all 3885
all 3886
spec 857 17 1160
spec 3887 5 3888
spec 3862 127 3889
spec 3845 1 3890
spec 3821 112 3891
= 2353 925
imp 3893 89
all 3894
imp 3895 89
= 2366 1850
imp 3897 89
all 3898
imp 3899 89
imp 1366 1021
all 3901
all 3902
imp 1953 1026
imp 2094 3904
all 3905
all 3906
all 3907
imp 3908 89
imp 3903 3909
imp 3910 89
+ 512 1
= 3912 519
imp 3913 89
all 3914
imp 3915 89
+ 519 1
= 3917 5
imp 3918 89
all 3919
imp 3920 89
= 2671 6
imp 3922 89
all 3923
imp 3924 89
imp 3921 3925
spec 175 364 1160
spec 3926 512 3927
imp 1311 2014
imp 1953 3929
all 3930
all 3931
= 665 798
imp 3933 89
all 3934
imp 3935 89
imp 2115 1339
imp 3936 3937
all 3938
all 3939
all 3940
= 3917 690
imp 3942 89
all 3943
imp 3944 89
imp 3941 3945
imp 3932 3946
imp 2115 3566
all 3948
all 3949
imp 2129 1026
imp 2982 3951
all 3952
all 3953
all 3954
+ 690 1
= 3956 723
imp 3957 89
all 3958
imp 3959 89
imp 3955 3960
imp 3950 3961
all 3962
spec 3637 364 1160
spec 3963 5 3964
spec 3947 1 3965
mp 3903 3966 1160
mp 3908 3967 1160
mp 3916 3928 3968
intro 3969
mp 3908 1160 1160
intro 3971
intro 3972
mp 3910 1160 3973
intro 3974
dne 3975
mp 3908 3970 3976
intro 3977
mp 3903 1160 1160
intro 3979
intro 3980
mp 3910 1160 3981
intro 3982
dne 3983
mp 3903 3978 3984
intro 3985
* 925 127
s 3987
= 665 3988
imp 3989 89
all 3990
imp 3991 89
* 1 3988
+ 3993 112
= 364 3994
imp 3995 89
all 3996
imp 3997 89
imp 3998 89
imp 3992 3999
imp 4000 89
imp 2010 997
imp 2647 4002
all 4003
all 4004
all 4005
imp 528 3642
imp 1897 4007
all 4008
all 4009
imp 699 3675
imp 2010 4011
all 4012
all 4013
imp 732 37
imp 3798 4015
imp 2047 4016
imp 2665 4017
all 4018
all 4019
all 4020
* 1850 364
s 4022
= 7 4023
imp 4024 89
all 4025
imp 4026 89
* 1 4023
+ 4028 5
= 512 4029
imp 4030 89
all 4031
imp 4032 89
imp 4033 89
imp 4027 4034
imp 4035 89
imp 3799 869
imp 4037 3803
imp 4038 89
imp 4039 89
imp 3798 4040
imp 4041 89
imp 4042 89
all 4043
imp 4044 89
imp 747 4045
imp 1953 4046
all 4047
all 4048
imp 747 2014
imp 1953 4050
all 4051
all 4052
imp 2115 3543
imp 3936 4054
all 4055
all 4056
all 4057
imp 4058 89
imp 4053 4059
imp 4060 89
imp 4049 4061
imp 4036 4062
imp 4021 4063
imp 4014 4064
imp 2047 921
all 4066
all 4067
s 1276
= 665 4069
imp 4070 89
all 4071
imp 4072 89
= 169 4069
imp 4074 89
all 4075
imp 4076 89
imp 4077 950
imp 4073 4078
all 4079
all 4080
all 4081
* 1893 512
s 4083
= 7 4084
imp 4085 89
all 4086
imp 4087 89
* 1 4084
+ 4089 5
= 519 4090
imp 4091 89
all 4092
imp 4093 89
imp 4094 89
imp 4088 4095
imp 4096 89
imp 1413 983
imp 2115 4098
all 4099
all 4100
imp 1413 879
imp 2115 4102
all 4103
all 4104
imp 2129 3705
imp 2982 4106
all 4107
all 4108
all 4109
imp 4110 89
imp 4105 4111
imp 4112 89
imp 4101 4113
imp 4097 4114
imp 4082 4115
imp 4068 4116
all 4117
imp 948 920
imp 916 4119
all 4120
all 4121
imp 2155 37
imp 1475 4123
imp 933 4124
imp 929 4125
all 4126
all 4127
all 4128
imp 1475 978
imp 4130 89
imp 4131 89
all 4132
imp 4133 89
imp 528 4134
imp 511 4135
all 4136
all 4137
imp 4138 1005
imp 772 4139
imp 4129 4140
imp 4122 4141
all 4142
all 4143
imp 2155 920
imp 916 4145
all 4146
all 4147
imp 2178 37
imp 1506 4149
imp 933 4150
imp 929 4151
all 4152
all 4153
all 4154
= 690 521
imp 4156 89
all 4157
imp 4158 89
imp 4159 89
imp 518 4160
imp 4161 89
imp 1506 978
imp 4163 89
imp 4164 89
all 4165
imp 4166 89
imp 4162 4167
imp 511 4168
all 4169
all 4170
imp 4162 879
imp 511 4172
all 4173
all 4174
= 723 765
imp 4176 89
all 4177
imp 4178 89
imp 4179 89
imp 763 4180
imp 4181 89
= 723 692
imp 4183 89
all 4184
imp 4185 89
imp 4186 89
imp 689 4187
imp 4188 89
imp 4189 37
imp 4182 4190
imp 683 4191
imp 995 4192
all 4193
all 4194
all 4195
imp 4196 89
imp 4175 4197
imp 4198 89
imp 4171 4199
imp 3798 4200
imp 4155 4201
imp 4148 4202
all 4203
all 4204
all 4205
imp 2178 920
imp 916 4207
all 4208
all 4209
imp 933 2999
imp 929 4211
all 4212
all 4213
all 4214
imp 2997 978
imp 4216 89
imp 4217 89
all 4218
imp 4219 89
imp 528 4220
imp 511 4221
all 4222
all 4223
imp 4224 1005
imp 807 4225
imp 4215 4226
imp 4210 4227
all 4228
all 4229
all 4230
all 4231
= 1511 725
imp 4233 89
all 4234
imp 4235 89
imp 4236 89
imp 722 4237
imp 4238 89
imp 4239 920
imp 916 4240
all 4241
all 4242
= 2233 800
imp 4244 89
all 4245
imp 4246 89
imp 4247 89
imp 797 4248
imp 4249 89
= 2233 941
imp 4251 89
all 4252
imp 4253 89
imp 4254 89
imp 939 4255
imp 4256 89
imp 4257 37
imp 4250 4258
imp 933 4259
imp 929 4260
all 4261
all 4262
all 4263
= 1276 963
imp 4265 89
all 4266
imp 4267 89
imp 4268 89
imp 961 4269
imp 4270 89
imp 4250 978
imp 4272 89
imp 4273 89
all 4274
imp 4275 89
imp 528 4276
imp 511 4277
all 4278
all 4279
imp 4280 1005
imp 4271 4281
imp 4264 4282
imp 4243 4283
all 4284
all 4285
all 4286
all 4287
all 4288
spec 1015 127 1160
spec 4289 112 4290
spec 4232 5 4291
spec 4206 1 4292
spec 4144 364 4293
spec 4118 512 4294
spec 4065 17 4295
mp 4010 4296 1160
mp 4006 4297 1160
mp 4001 4298 1160
mp 3778 4299 1160
mp 3911 3986 4300
mp 3900 1160 4301
intro 4302
gen 4303
mp 3780 1160 4304
intro 4305
dne 4306
mp 3896 1160 4307
intro 4308
gen 4309
mp 3783 3892 4310
intro 4311
dne 4312
mp 567 1160 4313
intro 4314
gen 4315
mp 3759 3760 4316
intro 4317
dne 4318
intro 4319
intro 4320
intro 4321
gen 4322
gen 4323
gen 4324
gen 4325
mp 1064 3742 4326
intro 4327
imp 2948 781
imp 4329 89
imp 4330 89
all 4331
imp 4332 89
imp 772 4333
imp 995 4334
= 1 512
imp 4336 3762
imp 4336 89
imp 4338 104
imp 4339 89
imp 4337 4340
imp 4341 89
imp 4342 89
imp 1506 4343
imp 4344 89
imp 4345 89
all 4346
imp 4347 89
imp 732 4348
imp 1323 4349
all 4350
spec 4351 5 1160
spec 4335 1 4352
mp 511 4353 1160
mp 528 4354 1160
imp 891 89
= 8 364
imp 4357 89
all 4358
imp 4359 89
= 25 512
imp 4361 89
all 4362
imp 4363 89
imp 3762 971
imp 3762 89
imp 4366 842
imp 4367 89
imp 4365 4368
imp 4369 89
imp 4370 1068
imp 899 4371
imp 4364 4372
imp 1376 4373
imp 809 773
imp 2682 842
imp 4376 89
imp 4375 4377
imp 4378 89
imp 4379 1194
imp 4366 4380
imp 2813 4381
imp 3916 4382
all 4383
imp 2089 839
imp 2090 842
imp 4386 89
imp 4385 4387
imp 4388 89
imp 4389 1354
imp 868 4390
imp 2296 4391
imp 3265 4392
all 4393
all 4394
spec 886 127 1160
spec 4395 112 4396
spec 4384 1 4397
spec 4374 5 4398
= 2353 6
imp 4400 89
all 4401
imp 4402 89
= 1372 5
imp 4404 89
all 4405
imp 4406 89
imp 4403 4407
spec 252 112 1160
spec 4408 127 4409
* 925 723
s 4411
= 562 4412
imp 4413 89
all 4414
imp 4415 89
* 1 4412
+ 4417 127
= 798 4418
imp 4419 89
all 4420
imp 4421 89
imp 4422 89
imp 4416 4423
imp 4424 89
= 2366 925
imp 4426 89
all 4427
imp 4428 89
= 2671 1850
imp 4430 89
all 4431
imp 4432 89
* 1850 798
s 4434
= 7 4435
imp 4436 89
all 4437
imp 4438 89
* 1 4435
+ 4440 5
= 1276 4441
imp 4442 89
all 4443
imp 4444 89
imp 4445 89
imp 4439 4446
imp 4447 89
imp 4448 1044
imp 4433 4449
imp 2178 3552
imp 1897 4451
all 4452
spec 4453 364 1160
spec 4450 112 4454
spec 92 563 1160
mp 4429 4455 4456
mp 4425 4457 1160
mp 567 4410 4458
mp 1348 4399 4459
= 7 563
imp 4461 89
all 4462
imp 4463 89
spec 252 1 1160
spec 251 127 4465
= 562 1850
imp 4467 89
all 4468
imp 4469 89
imp 2948 1044
imp 4470 4471
spec 4453 17 1160
spec 4472 1 4473
= 3912 925
imp 4475 89
all 4476
imp 4477 89
imp 3921 1797
imp 1539 4479
= 2353 17
imp 4481 89
all 4482
imp 4483 89
= 2353 5
imp 4485 89
all 4486
imp 4487 89
imp 108 4488
imp 4484 4489
all 4490
spec 125 168 1160
spec 4491 364 4492
spec 4480 563 4493
mp 995 4494 1160
spec 102 364 1160
mp 4478 4495 4496
mp 929 4474 4497
mp 807 4498 1160
mp 4464 4466 4499
mp 4360 4460 4500
= 17 364
imp 1797 3266
spec 189 17 1160
spec 4503 364 4504
mp 995 4505 1160
= 562 793
imp 4507 89
all 4508
imp 4509 89
+ 799 127
= 798 4511
imp 4512 89
all 4513
imp 4514 89
imp 4515 89
imp 4510 4516
imp 4517 89
= 112 512
imp 4448 4519
imp 2948 4520
imp 4433 4521
imp 4470 4522
= 2353 1893
imp 4524 89
all 4525
imp 4526 89
imp 1897 2975
imp 4527 4528
all 4529
imp 2010 2999
imp 2647 4531
all 4532
all 4533
spec 4534 17 1160
spec 4530 364 4535
spec 4523 112 4536
mp 929 4537 4497
mp 4429 4538 4456
subst 2948 1 112 1160 1160
mp 4518 4539 4540
mp 4425 4541 1160
mp 4502 4506 4542
intro 4543
mp 4356 4501 4544
mp 977 4545 1160
intro 4546
mp 977 1160 1160
intro 4548
intro 4549
mp 979 1160 4550
intro 4551
dne 4552
mp 977 4547 4553
intro 4554
mp 807 1160 1160
intro 4556
intro 4557
mp 979 1160 4558
intro 4559
dne 4560
mp 807 4555 4561
intro 4562
mp 980 4563 1160
mp 511 1160 4564
intro 4565
gen 4566
mp 982 4355 4567
intro 4568
dne 4569
intro 4570
intro 4571
gen 4572
gen 4573
mp 991 1160 4574
* 561 690
s 4576
= 7 4577
imp 4578 89
all 4579
imp 4580 89
* 1 4577
+ 4582 5
= 723 4583
imp 4584 89
all 4585
imp 4586 89
imp 4587 89
imp 4581 4588
imp 4589 89
imp 2972 4343
imp 4591 89
imp 4592 89
all 4593
imp 4594 89
imp 4590 4595
imp 1539 4596
imp 2997 816
imp 4598 89
imp 4599 89
all 4600
imp 4601 89
imp 948 4602
imp 1366 4603
all 4604
spec 4605 17 1160
spec 4597 1 4606
mp 995 4607 1160
mp 772 4608 1160
* 561 1276
s 4610
= 7 4611
imp 4612 89
all 4613
imp 4614 89
* 1 4611
+ 4616 5
= 1485 4617
imp 4618 89
all 4619
imp 4620 89
imp 4621 89
imp 4615 4622
imp 4623 89
imp 4336 4502
imp 4338 2297
imp 4626 89
imp 4625 4627
imp 4628 89
imp 4629 89
imp 4624 4630
imp 4631 89
imp 4632 89
all 4633
= 169 3785
imp 4635 89
all 4636
imp 4637 89
+ 3790 17
= 723 4639
imp 4640 89
all 4641
imp 4642 89
imp 4643 89
imp 4638 4644
imp 4645 89
= 562 690
imp 4647 89
all 4648
imp 4649 89
* 561 723
s 4651
= 7 4652
imp 4653 89
all 4654
imp 4655 89
* 1 4652
+ 4657 5
= 798 4658
imp 4659 89
all 4660
imp 4661 89
imp 4662 89
imp 4656 4663
imp 4664 89
* 563 1485
s 4666
= 7 4667
imp 4668 89
all 4669
imp 4670 89
* 1 4667
+ 4672 5
= 1511 4673
imp 4674 89
all 4675
imp 4676 89
imp 4677 89
imp 4671 4678
imp 4679 89
imp 4680 816
imp 4681 89
imp 4682 89
all 4683
imp 4684 89
imp 4665 4685
imp 4650 4686
* 283 1511
s 4688
= 7 4689
imp 4690 89
all 4691
imp 4692 89
* 1 4689
+ 4694 5
= 2233 4695
imp 4696 89
all 4697
imp 4698 89
imp 4699 89
imp 4693 4700
imp 4701 89
= 1 690
imp 4703 2089
imp 4703 89
imp 4705 104
imp 4706 89
imp 4704 4707
imp 4708 89
imp 4709 89
imp 4702 4710
imp 4711 89
imp 4712 89
all 4713
imp 4714 89
imp 2155 4715
imp 1953 4716
all 4717
spec 4718 17 1160
spec 4687 5 4719
mp 1319 4720 1160
mp 4646 4721 1160
= 562 1893
imp 4723 89
all 4724
imp 4725 89
= 2366 2006
imp 4727 89
all 4728
imp 4729 89
= 2353 2006
imp 4731 89
all 4732
imp 4733 89
* 925 1485
s 4735
= 7 4736
imp 4737 89
all 4738
imp 4739 89
* 1 4736
+ 4741 5
= 1511 4742
imp 4743 89
all 4744
imp 4745 89
imp 4746 89
imp 4740 4747
imp 4748 89
= 364 127
imp 4680 4750
imp 4749 4751
imp 4734 4752
imp 4730 4753
= 2671 2043
imp 4755 89
all 4756
imp 4757 89
* 1850 1511
s 4759
= 7 4760
imp 4761 89
all 4762
imp 4763 89
* 1 4760
+ 4765 5
= 2233 4766
imp 4767 89
all 4768
imp 4769 89
imp 4770 89
imp 4764 4771
imp 4772 89
= 512 5
imp 2242 4774
imp 4773 4775
imp 2047 4776
imp 4758 4777
all 4778
* 283 2233
s 4780
= 7 4781
imp 4782 89
all 4783
imp 4784 89
* 1 4781
+ 4786 5
= 2254 4787
imp 4788 89
all 4789
imp 4790 89
imp 4791 89
imp 4785 4792
imp 4793 89
imp 2733 37
imp 4794 4795
imp 4077 4796
imp 4073 4797
all 4798
all 4799
spec 4800 127 1160
spec 4779 112 4801
spec 4754 1 4802
= 3956 1893
imp 4804 89
all 4805
imp 4806 89
= 2353 690
imp 4808 89
all 4809
imp 4810 89
= 2366 723
imp 4812 89
all 4813
imp 4814 89
+ 723 1
= 4816 5
imp 4817 89
all 4818
imp 4819 89
= 2366 5
imp 4821 89
all 4822
imp 4823 89
imp 4820 4824
imp 4815 4825
= 2671 17
imp 4827 89
all 4828
imp 4829 89
= 2671 5
imp 4831 89
all 4832
imp 4833 89
imp 108 4834
imp 4830 4835
all 4836
spec 125 561 1160
spec 4837 519 4838
spec 4826 1850 4839
mp 4811 4840 1160
spec 102 519 1160
mp 4807 4841 4842
mp 4527 4803 4843
= 2353 723
imp 4845 89
all 4846
imp 4847 89
imp 4820 4488
imp 4848 4849
= 2366 17
imp 4851 89
all 4852
imp 4853 89
imp 108 4824
imp 4854 4855
all 4856
spec 125 283 1160
spec 4857 519 4858
spec 4850 1850 4859
mp 4650 4860 1160
mp 4807 4861 4842
mp 4726 4844 4862
imp 809 4502
imp 2682 37
imp 4865 89
imp 4864 4866
imp 4867 89
= 17 512
imp 4869 89
imp 2928 4336
imp 2929 839
imp 4872 89
imp 4871 4873
imp 4874 89
imp 2089 4336
imp 4876 4387
imp 4877 89
imp 4878 37
imp 4875 4879
imp 2682 4880
imp 4870 4881
= 112 519
imp 4883 89
= 112 690
imp 4885 808
imp 4885 89
imp 4887 891
imp 4888 89
imp 4886 4889
imp 4890 89
= 5 690
imp 4892 808
imp 4892 89
imp 4894 842
imp 4895 89
imp 4893 4896
imp 4897 89
= 112 5
imp 4898 4899
imp 4891 4900
imp 2090 4901
imp 4884 4902
all 4903
= 17 690
imp 4905 89
= 17 723
imp 4907 4703
imp 4907 89
imp 4909 839
imp 4910 89
imp 4908 4911
imp 4912 89
= 5 723
imp 4914 4703
imp 4914 89
imp 4916 842
imp 4917 89
imp 4915 4918
imp 4919 89
imp 4920 37
imp 4913 4921
imp 4894 4922
imp 4906 4923
all 4924
all 4925
= 17 798
imp 4927 891
imp 4927 89
imp 4929 839
imp 4930 89
imp 4928 4931
imp 4932 89
= 5 798
imp 4934 891
imp 4934 89
imp 4936 842
imp 4937 89
imp 4935 4938
imp 4939 89
imp 4940 37
imp 4933 4941
imp 871 4942
imp 889 4943
all 4944
all 4945
all 4946
spec 911 512 1160
spec 4947 364 4948
spec 4926 5 4949
spec 4904 1 4950
spec 4882 17 4951
= 127 519
imp 2394 89
imp 4824 4954
spec 189 127 1160
spec 4955 519 4956
mp 4811 4957 1160
* 1893 1276
s 4959
= 2366 4960
imp 4961 89
all 4962
imp 4963 89
* 1 4960
+ 4965 512
= 1485 4966
imp 4967 89
all 4968
imp 4969 89
imp 4970 89
imp 4964 4971
imp 4972 89
= 2366 2959
imp 4974 89
all 4975
imp 4976 89
+ 2964 512
= 1485 4978
imp 4979 89
all 4980
imp 4981 89
imp 4982 89
imp 4977 4983
imp 4984 89
+ 1893 1
= 4986 1893
imp 4987 89
all 4988
imp 4989 89
= 2322 2006
imp 4991 89
all 4992
imp 4993 89
* 2006 1485
s 4995
= 7 4996
imp 4997 89
all 4998
imp 4999 89
* 1 4996
+ 5001 5
= 1511 5002
imp 5003 89
all 5004
imp 5005 89
imp 5006 89
imp 5000 5007
imp 5008 89
= 364 690
imp 5009 5010
imp 4749 5011
imp 4994 5012
imp 4730 5013
spec 4779 519 4801
spec 5014 364 5015
mp 4527 5016 4843
spec 92 1850 1160
mp 4990 5017 5018
subst 4749 5 364 1160 1160
mp 4985 5019 5020
mp 4973 5021 1160
mp 4953 4958 5022
intro 5023
mp 4366 4952 5024
= 127 1
imp 5026 89
imp 4488 5027
spec 189 112 1160
spec 5028 519 5029
mp 4650 5030 1160
= 2366 4611
imp 5032 89
all 5033
imp 5034 89
+ 4616 512
= 1485 5036
imp 5037 89
all 5038
imp 5039 89
imp 5040 89
imp 5035 5041
imp 5042 89
= 127 690
imp 5009 5044
imp 4680 5045
imp 4994 5046
imp 4734 5047
= 2366 2043
imp 5049 89
all 5050
imp 5051 89
* 925 1511
s 5053
= 7 5054
imp 5055 89
all 5056
imp 5057 89
* 1 5054
+ 5059 5
= 2233 5060
imp 5061 89
all 5062
imp 5063 89
imp 5064 89
imp 5058 5065
imp 5066 89
= 364 5
imp 2242 5068
imp 5067 5069
imp 2047 5070
imp 5052 5071
all 5072
spec 4800 112 1160
spec 5073 519 5074
spec 5048 364 5075
mp 4726 5076 4862
mp 4990 5077 5018
subst 4680 1 364 1160 1160
mp 5043 5078 5079
mp 4973 5080 1160
mp 4883 5031 5081
intro 5082
mp 776 5025 5083
mp 4868 5084 1160
mp 4629 5085 1160
subst 4749 5 1 5086 1160
mp 2972 4863 5087
mp 4624 5088 1160
intro 5089
mp 4629 1160 1160
intro 5091
intro 5092
mp 4631 1160 5093
intro 5094
dne 5095
mp 4629 5090 5096
intro 5097
mp 4624 1160 1160
intro 5099
intro 5100
mp 4631 1160 5101
intro 5102
dne 5103
mp 4624 5098 5104
intro 5105
mp 4632 5106 1160
mp 838 1160 5107
intro 5108
gen 5109
mp 4634 4722 5110
intro 5111
dne 5112
intro 5113
mp 780 1160 1160
intro 5115
intro 5116
mp 4329 1160 5117
intro 5118
dne 5119
mp 780 5114 5120
intro 5121
mp 2948 1160 1160
intro 5123
intro 5124
mp 4329 1160 5125
intro 5126
dne 5127
mp 2948 5122 5128
intro 5129
mp 4330 5130 1160
mp 2949 1160 5131
intro 5132
gen 5133
mp 4332 4609 5134
intro 5135
dne 5136
intro 5137
intro 5138
intro 5139
intro 5140
gen 5141
gen 5142
gen 5143
mp 1002 4575 5144
intro 5145
intro 5146
intro 5147
intro 5148
intro 5149
gen 5150
gen 5151
gen 5152
gen 5153
gen 5154
gen 5155
gen 5156
mp 1016 4328 5157
intro 5158
mp 900 1160 1160
intro 5160
intro 5161
mp 902 1160 5162
intro 5163
dne 5164
mp 899 5165 1160
mp 894 1160 1160
intro 5167
intro 5168
mp 896 1160 5169
intro 5170
dne 5171
mp 893 5172 1160
subst 842 1 17 5173 2915
subst 1446 1 5 5166 5174
mp 37 1160 5175
intro 5176
mp 898 1160 1160
intro 5178
intro 5179
mp 902 1160 5180
intro 5181
dne 5182
mp 774 5183 1160
subst 1446 1 112 5184 5174
mp 888 1160 5185
intro 5186
dne 5187
mp 37 1160 5188
intro 5189
mp 899 5177 5190
intro 5191
dne 5192
mp 37 1160 5193
intro 5194
mp 892 1160 1160
intro 5196
intro 5197
mp 896 1160 5198
intro 5199
dne 5200
mp 890 5201 1160
subst 842 1 5 5166 2915
subst 2297 1 112 5202 5203
mp 869 1160 5204
intro 5205
dne 5206
mp 37 1160 5207
intro 5208
subst 839 5 127 1160 2320
subst 1446 127 5 5210 1160
mp 37 1160 5211
intro 5212
mp 899 5209 5213
intro 5214
dne 5215
mp 37 1160 5216
intro 5217
mp 893 5195 5218
intro 5219
dne 5220
intro 5221
intro 5222
intro 5223
intro 5224
gen 5225
gen 5226
gen 5227
gen 5228
gen 5229
mp 912 5159 5230
intro 5231
mp 872 1160 1160
intro 5233
intro 5234
mp 874 1160 5235
intro 5236
dne 5237
mp 871 5238 1160
subst 842 1 5 5239 2915
spec 2300 112 2301
mp 866 5241 1160
mp 871 5242 1160
subst 1167 5 1 5240 5243
mp 879 1160 5244
intro 5245
mp 870 1160 1160
intro 5247
intro 5248
mp 874 1160 5249
intro 5250
dne 5251
mp 869 5252 1160
subst 842 1 17 5253 2915
spec 3268 112 3269
mp 862 5255 1160
subst 891 17 112 1160 3507
subst 2297 112 17 5257 1160
mp 867 1160 5258
intro 5259
mp 889 5256 5260
subst 1167 17 1 5254 5261
mp 879 1160 5262
intro 5263
mp 871 5246 5264
intro 5265
dne 5266
intro 5267
intro 5268
intro 5269
intro 5270
gen 5271
gen 5272
gen 5273
gen 5274
mp 887 5232 5275
intro 5276
imp 3798 4343
imp 5278 89
imp 5279 89
all 5280
imp 5281 89
imp 5282 89
all 5283
imp 5284 89
imp 379 5285
all 5286
imp 1475 4710
imp 5288 89
imp 5289 89
all 5290
imp 5291 89
imp 325 5292
imp 511 5293
all 5294
all 5295
imp 5296 89
all 5297
imp 5298 89
imp 5299 89
all 5300
imp 5301 89
imp 5287 5302
imp 808 774
imp 5304 813
imp 5305 89
imp 5306 89
imp 807 5307
imp 5308 89
imp 5309 89
all 5310
imp 5311 89
imp 5312 89
all 5313
imp 5314 89
imp 379 5315
all 5316
imp 3761 809
imp 5318 3766
imp 5319 89
imp 5320 89
imp 1506 5321
imp 5322 89
imp 5323 89
all 5324
imp 5325 89
imp 325 5326
imp 511 5327
all 5328
all 5329
imp 5330 89
all 5331
imp 5332 89
imp 5333 89
all 5334
imp 5335 89
imp 5317 5336
all 5337
imp 1475 781
imp 5339 89
imp 5340 89
all 5341
imp 5342 89
imp 5343 89
all 5344
imp 5345 89
imp 379 5346
all 5347
imp 325 4602
imp 511 5349
all 5350
all 5351
imp 5352 89
all 5353
imp 5354 89
imp 5355 89
all 5356
imp 5357 89
imp 5348 5358
all 5359
all 5360
= 1485 765
imp 5362 89
all 5363
imp 5364 89
imp 5365 89
imp 763 5366
imp 5367 89
imp 5368 781
imp 5369 89
imp 5370 89
all 5371
imp 5372 89
imp 5373 89
all 5374
imp 5375 89
imp 379 5376
all 5377
imp 4250 816
imp 5379 89
imp 5380 89
all 5381
imp 5382 89
imp 325 5383
imp 511 5384
all 5385
all 5386
imp 5387 89
all 5388
imp 5389 89
imp 5390 89
all 5391
imp 5392 89
imp 5378 5393
all 5394
all 5395
all 5396
spec 836 127 1160
spec 5397 112 5398
spec 5361 17 5399
spec 5338 5 5400
spec 5303 1 5401
imp 528 89
all 5403
imp 699 89
all 5405
imp 5406 89
= 723 318
imp 5408 89
all 5409
imp 5410 89
imp 5411 89
imp 307 5412
imp 5413 89
imp 5414 89
all 5415
imp 5416 89
all 5417
spec 335 364 1160
spec 5418 127 5419
spec 5407 1 5420
imp 4590 4343
imp 5422 89
imp 5423 89
all 5424
imp 5425 89
imp 5426 89
all 5427
imp 5428 89
imp 4370 89
all 5430
imp 4869 773
imp 4870 842
imp 5433 89
imp 5432 5434
imp 5435 89
imp 5436 89
all 5437
imp 5438 89
imp 4883 839
imp 4884 842
imp 5441 89
imp 5440 5442
imp 5443 89
imp 5444 89
all 5445
imp 5446 89
all 5447
spec 852 1 1160
spec 851 127 5449
spec 5448 112 5450
spec 5439 1 5451
* 563 723
s 5453
= 7 5454
imp 5455 89
all 5456
imp 5457 89
* 1 5454
+ 5459 5
= 798 5460
imp 5461 89
all 5462
imp 5463 89
imp 5464 89
imp 5458 5465
imp 5466 89
imp 5467 816
imp 5468 89
imp 5469 89
all 5470
imp 5471 89
imp 5472 89
all 5473
imp 5474 89
spec 5473 1 1160
imp 3216 5430
imp 5477 89
spec 5424 5 1160
mp 3216 1160 1160
mp 4370 5480 1160
intro 5481
mp 5478 5479 5482
intro 5483
mp 5426 5476 5484
intro 5485
mp 5475 1160 5486
intro 5487
gen 5488
mp 5431 5452 5489
intro 5490
dne 5491
mp 5429 1160 5492
intro 5493
gen 5494
mp 5404 5421 5495
intro 5496
dne 5497
intro 5498
gen 5499
mp 791 5402 5500
gen 5501
gen 5502
gen 5503
gen 5504
gen 5505
mp 858 5277 5506
intro 5507
imp 2949 89
imp 2949 842
= 1 1
imp 5509 5511
imp 5512 89
imp 5510 5513
imp 5514 89
spec 847 1 1160
mp 2949 1160 1160
intro 5517
dne 5518
intro 5519
mp 5510 1160 5520
intro 2915
mp 5512 5521 5522
intro 5523
mp 5515 5516 5524
intro 5525
mp 849 1160 5526
intro 5527
= 5 5
imp 2949 5529
imp 5509 104
imp 5531 89
imp 5530 5532
imp 5533 89
spec 847 5 1160
intro 2320
mp 5530 1160 5536
mp 5531 5537 5520
intro 5538
mp 5534 5535 5539
intro 5540
mp 849 1160 5541
intro 5542
mp 5509 5528 5543
intro 5544
dne 5545
gen 5546
gen 5547
gen 5548
gen 5549
mp 853 5508 5550
intro 5551
imp 1680 789
all 5553
imp 916 822
all 5555
all 5556
imp 5557 89
all 5558
imp 5559 89
imp 5560 89
all 5561
imp 5562 89
imp 5554 5563
imp 832 5564
all 5565
imp 970 978
imp 5567 89
imp 5568 89
all 5569
imp 5570 89
imp 5571 89
all 5572
imp 5573 89
imp 1698 5574
all 5575
imp 325 5282
imp 1723 5577
all 5578
all 5579
imp 5580 89
all 5581
imp 5582 89
imp 5583 89
all 5584
imp 5585 89
imp 5576 5586
ind 832
imp 1742 786
imp 1723 5589
all 5590
all 5591
imp 5592 89
all 5593
imp 5594 89
spec 5584 0 1160
imp 1765 5571
imp 1723 5597
all 5598
all 5599
spec 5593 0 1160
mp 5600 5601 1813
intro 5602
mp 5595 5596 5603
intro 5604
intro 5605
mp 5587 5588 5606
imp 287 5285
spec 5608 1 1160
mp 1680 5609 1836
intro 5610
gen 5611
mp 791 1160 5612
imp 933 5293
all 5614
all 5615
imp 5616 89
all 5617
imp 5618 89
imp 5619 89
all 5620
imp 5621 89
imp 3761 4892
imp 5623 3766
imp 5624 89
imp 5625 89
imp 1506 5626
imp 5627 89
imp 5628 89
all 5629
imp 5630 89
imp 325 5631
imp 1854 5632
all 5633
all 5634
imp 5635 89
all 5636
imp 5637 89
imp 5638 89
all 5639
imp 5640 89
* 563 690
s 5642
= 7 5643
imp 5644 89
all 5645
imp 5646 89
* 1 5643
+ 5648 5
= 723 5649
imp 5650 89
all 5651
imp 5652 89
imp 5653 89
imp 5647 5654
imp 5655 89
imp 5656 4343
imp 5657 89
imp 5658 89
all 5659
imp 5660 89
imp 5661 89
all 5662
imp 821 89
all 5664
imp 5665 89
imp 920 5666
spec 5667 17 1160
mp 1885 5668 1891
imp 3799 4914
imp 5670 3803
imp 5671 89
imp 5672 89
imp 2997 5673
imp 5674 89
imp 5675 89
all 5676
imp 5677 89
imp 325 5678
imp 1897 5679
all 5680
all 5681
imp 5682 89
all 5683
imp 5684 89
imp 5685 89
all 5686
imp 5687 89
imp 3822 4934
imp 5689 3826
imp 5690 89
imp 5691 89
imp 4702 5692
imp 5693 89
imp 5694 89
all 5695
imp 5696 89
imp 325 5697
imp 2010 5698
all 5699
all 5700
imp 5701 89
all 5702
imp 5703 89
imp 5704 89
all 5705
imp 5706 89
= 1 1485
= 5 1276
imp 5708 5709
imp 5708 89
imp 5711 104
imp 5712 89
imp 5710 5713
imp 5714 89
imp 5715 89
imp 4794 5716
imp 5717 89
imp 5718 89
all 5719
imp 5720 89
imp 325 5721
imp 2047 5722
all 5723
all 5724
imp 5725 89
all 5726
imp 5727 89
imp 5728 89
all 5729
imp 5730 89
imp 1311 5697
imp 2010 5732
all 5733
all 5734
imp 5735 89
all 5736
imp 5737 89
spec 5729 5 1160
spec 5736 1 1160
* 561 1511
s 5741
= 7 5742
imp 5743 89
all 5744
imp 5745 89
* 1 5742
+ 5747 5
= 2233 5748
imp 5749 89
all 5750
imp 5751 89
imp 5752 89
imp 5746 5753
imp 5754 89
imp 5755 5692
imp 5756 89
imp 5757 89
all 5758
imp 5759 89
imp 772 5760
imp 2094 5761
imp 732 5721
imp 2115 5763
all 5764
spec 5765 5 1160
spec 5762 1 5766
mp 1366 5767 1160
mp 528 5768 2290
intro 5769
mp 1366 5770 2312
mp 5678 1160 5771
intro 5772
imp 3822 4927
imp 3824 2297
imp 5775 89
imp 5774 5776
imp 5777 89
imp 5778 89
imp 2242 5779
imp 5780 89
imp 5781 89
all 5782
imp 5783 89
* 2043 1511
s 5785
= 7 5786
imp 5787 89
all 5788
imp 5789 89
* 1 5786
+ 5791 5
= 2233 5792
imp 5793 89
all 5794
imp 5795 89
imp 5796 89
imp 5790 5797
imp 5798 89
imp 5799 5692
imp 5800 89
imp 5801 89
all 5802
imp 5803 89
subst 5804 127 1 2469 1160
subst 5784 519 5 2321 5805
mp 5678 1160 5806
intro 5807
mp 2090 5773 5808
intro 5809
dne 5810
intro 5811
intro 5812
gen 5813
gen 5814
mp 5682 5740 5815
intro 5816
mp 5738 5739 5817
intro 5818
intro 5819
mp 1926 5820 2491
intro 5821
mp 1922 5822 2499
intro 5823
mp 1929 5824 1160
mp 5731 1160 5825
intro 5826
gen 5827
mp 1931 1160 5828
intro 5829
dne 5830
mp 5707 1160 5831
intro 5832
gen 5833
mp 1934 2005 5834
intro 5835
dne 5836
mp 5688 1160 5837
intro 5838
gen 5839
mp 5663 5669 5840
intro 5841
dne 5842
mp 5641 1160 5843
intro 5844
gen 5845
mp 827 1160 5846
intro 5847
dne 5848
mp 5622 1160 5849
intro 5850
gen 5851
mp 830 5613 5852
intro 5853
dne 5854
intro 5855
intro 5856
gen 5857
mp 5566 5607 5858
gen 5859
gen 5860
gen 5861
gen 5862
mp 837 5552 5863
intro 5864
imp 772 89
all 5866
imp 732 89
all 5868
imp 5869 89
= 798 318
imp 5871 89
all 5872
imp 5873 89
imp 5874 89
imp 307 5875
imp 5876 89
imp 5877 89
all 5878
imp 5879 89
all 5880
spec 335 512 1160
spec 5881 364 5882
spec 5870 5 5883
= 169 384
imp 5885 89
all 5886
imp 5887 89
+ 1608 17
= 512 5889
imp 5890 89
all 5891
imp 5892 89
imp 5893 89
imp 5888 5894
imp 5895 89
* 561 512
s 5897
= 169 5898
imp 5899 89
all 5900
imp 5901 89
* 1 5898
+ 5903 17
= 519 5904
imp 5905 89
all 5906
imp 5907 89
imp 5908 89
imp 5902 5909
imp 5910 89
= 7 5898
imp 5912 89
all 5913
imp 5914 89
+ 5903 5
= 519 5916
imp 5917 89
all 5918
imp 5919 89
imp 5920 89
imp 5915 5921
imp 5922 89
imp 5923 104
imp 5911 5924
* 563 519
s 5926
= 169 5927
imp 5928 89
all 5929
imp 5930 89
* 1 5927
+ 5932 17
= 690 5933
imp 5934 89
all 5935
imp 5936 89
imp 5937 89
imp 5931 5938
imp 5939 89
= 7 5927
imp 5941 89
all 5942
imp 5943 89
+ 5932 5
= 690 5945
imp 5946 89
all 5947
imp 5948 89
imp 5949 89
imp 5944 5950
imp 5951 89
imp 5952 104
imp 5940 5953
all 5954
imp 3798 104
imp 4646 5956
all 5957
all 5958
= 798 462
imp 5960 89
all 5961
imp 5962 89
imp 5963 89
imp 460 5964
imp 5965 89
= 798 617
imp 5967 89
all 5968
imp 5969 89
imp 5970 89
imp 616 5971
imp 5972 89
imp 5973 104
imp 5966 5974
all 5975
all 5976
all 5977
spec 630 364 1160
spec 5978 127 5979
spec 5959 17 5980
spec 5955 1 5981
spec 5925 5 5982
= 562 364
imp 5984 89
all 5985
imp 5986 89
imp 4590 5923
imp 5987 5988
imp 948 699
imp 683 5990
all 5991
spec 5992 17 1160
spec 5989 1 5993
mp 3699 5994 1160
mp 772 5995 1160
mp 1616 5983 5996
mp 5896 5997 1160
subst 4590 1 5 5998 1160
mp 3216 1160 5999
intro 6000
gen 6001
mp 5867 5884 6002
intro 6003
dne 6004
intro 6005
intro 6006
intro 6007
gen 6008
gen 6009
gen 6010
gen 6011
gen 6012
gen 6013
gen 6014
mp 757 5865 6015
intro 6016
imp 363 268
imp 229 6018
all 6019
+ 364 17
+ 6021 1
= 6022 5
imp 6023 89
all 6024
imp 6025 89
imp 6026 89
imp 6020 6027
imp 6028 89
imp 6029 89
imp 229 6030
imp 6031 89
imp 6032 89
all 6033
+ 512 112
+ 6035 1
= 6036 5
imp 6037 89
all 6038
imp 6039 89
imp 6040 89
imp 271 6041
imp 6042 89
imp 6043 89
imp 229 6044
imp 6045 89
imp 6046 89
all 6047
imp 6048 89
spec 281 113 1160
spec 6049 5 6050
= 562 2543
imp 6052 89
all 6053
imp 6054 89
+ 2548 127
= 17 6056
imp 6057 89
all 6058
imp 6059 89
imp 6060 89
imp 6055 6061
imp 6062 89
imp 6063 2560
imp 6064 89
imp 6065 89
all 6066
imp 6067 89
imp 6068 89
all 6069
imp 6070 89
imp 699 650
imp 683 6072
all 6073
all 6074
imp 6075 89
all 6076
imp 4360 268
imp 229 6078
all 6079
= 3912 5
imp 6081 89
all 6082
imp 6083 89
imp 732 650
imp 1323 6085
all 6086
all 6087
imp 6088 89
all 6089
imp 6090 89
imp 6084 6091
imp 6080 6092
imp 229 6093
imp 948 650
imp 511 6095
all 6096
all 6097
imp 6098 89
all 6099
imp 6100 89
imp 3921 6101
imp 271 6102
imp 229 6103
all 6104
= 3956 5
imp 6106 89
all 6107
imp 6108 89
imp 3033 650
imp 511 6110
all 6111
all 6112
imp 6113 89
all 6114
imp 6115 89
imp 6109 6116
imp 271 6117
imp 229 6118
all 6119
all 6120
spec 663 127 1160
spec 6121 112 6122
spec 6105 17 6123
spec 6094 1 6124
mp 229 6125 1160
mp 6020 6126 1160
= 1372 6021
imp 6128 89
all 6129
imp 6130 89
= 3912 6035
imp 6132 89
all 6133
imp 6134 89
imp 6040 6084
imp 6135 6136
= 3917 17
imp 6138 89
all 6139
imp 6140 89
imp 108 3921
imp 6141 6142
all 6143
+ 127 5
spec 125 127 1160
spec 6144 6145 6146
spec 6137 1 6147
= 6145 6145
spec 6129 5 1160
refl 6145
law 6151
mp 6149 6150 6152
intro 6153
mp 6131 6148 6154
mp 6026 6155 1160
mp 4407 6127 6156
= 2353 1909
imp 6158 89
all 6159
imp 6160 89
+ 1914 364
= 17 6162
imp 6163 89
all 6164
imp 6165 89
imp 6166 89
imp 6161 6167
imp 6168 89
imp 6169 2572
imp 6170 89
imp 6171 89
all 6172
imp 6173 89
imp 6174 89
all 6175
imp 6176 89
* 563 112
s 6178
= 562 6179
imp 6180 89
all 6181
imp 6182 89
* 1 6179
+ 6184 127
= 5 6185
imp 6186 89
all 6187
imp 6188 89
imp 6189 89
imp 6183 6190
imp 6191 89
= 127 1406
imp 6193 89
all 6194
imp 6195 89
imp 6196 89
imp 1404 6197
imp 6198 89
= 112 1406
imp 6200 89
all 6201
imp 6202 89
imp 6203 89
imp 1404 6204
imp 6205 89
imp 6199 6206
imp 1323 6207
all 6208
all 6209
imp 6210 89
imp 6192 6211
imp 6212 89
imp 6213 89
all 6214
imp 4360 416
imp 229 6216
all 6217
= 8 512
imp 6219 89
all 6220
imp 6221 89
imp 6222 497
imp 229 6223
all 6224
= 169 3988
imp 6226 89
all 6227
imp 6228 89
+ 3993 17
= 5 6230
imp 6231 89
all 6232
imp 6233 89
imp 6234 89
imp 6229 6235
imp 6236 89
= 364 521
imp 6238 89
all 6239
imp 6240 89
imp 6241 89
imp 518 6242
imp 6243 89
imp 6244 535
imp 1366 6245
all 6246
all 6247
imp 6248 89
imp 6237 6249
imp 6250 89
imp 6251 89
all 6252
imp 6253 89
imp 264 6254
imp 6225 6255
imp 493 6256
imp 264 368
imp 229 6258
all 6259
= 5 5889
imp 6261 89
all 6262
imp 6263 89
imp 6264 89
imp 5888 6265
imp 6266 89
= 512 692
imp 6268 89
all 6269
imp 6270 89
imp 6271 89
imp 689 6272
imp 6273 89
= 112 692
imp 6275 89
all 6276
imp 6277 89
imp 6278 89
imp 689 6279
imp 6280 89
imp 6274 6281
imp 511 6282
all 6283
all 6284
imp 6285 89
imp 6267 6286
imp 6287 89
imp 6288 89
all 6289
imp 6290 89
imp 363 6291
imp 6260 6292
imp 359 6293
all 6294
spec 551 1 1160
spec 550 5 6296
spec 6295 112 6297
spec 6257 17 6298
mp 225 6299 1160
mp 6218 6300 1160
= 6036 17
imp 6302 89
all 6303
imp 6304 89
= 113 6035
imp 6306 89
all 6307
imp 6308 89
+ 519 127
= 128 6310
imp 6311 89
all 6312
imp 6313 89
+ 6310 1
= 6315 5
imp 6316 89
all 6317
imp 6318 89
imp 6319 635
imp 6314 6320
= 1372 17
imp 6322 89
all 6323
imp 6324 89
imp 108 4407
imp 6325 6326
all 6327
spec 125 17 1160
spec 6328 6021 6329
spec 6321 5 6330
+ 17 364
= 6332 6021
spec 6307 364 1160
+ 1 112
= 113 6335
spec 15 17 1160
spec 6336 364 6337
mp 6333 6334 6338
intro 6339
mp 6309 6331 6340
mp 6305 6341 1160
mp 117 6301 6342
= 2366 1936
imp 6344 89
all 6345
imp 6346 89
+ 1941 512
= 17 6348
imp 6349 89
all 6350
imp 6351 89
imp 6352 89
imp 6347 6353
imp 6354 89
imp 1953 2581
all 6356
all 6357
imp 6358 89
imp 6355 6359
imp 6360 89
imp 6361 89
all 6362
imp 6363 89
imp 6364 89
all 6365
imp 6366 89
spec 6365 1 1160
imp 732 6206
imp 1323 6369
all 6370
all 6371
imp 6372 89
imp 6192 6373
imp 6374 89
spec 6172 17 1160
mp 6192 1160 1160
= 364 963
imp 6378 89
all 6379
imp 6380 89
imp 6381 89
imp 961 6382
imp 6383 89
= 127 963
imp 6385 89
all 6386
imp 6387 89
imp 6388 89
imp 961 6389
imp 6390 89
imp 6384 6391
imp 1362 6392
= 364 692
imp 6394 89
all 6395
imp 6396 89
imp 6397 89
imp 689 6398
imp 6399 89
imp 6274 6400
imp 1953 6401
all 6402
spec 6403 5 1160
spec 6393 1 6404
mp 1323 6405 1160
imp 807 6384
imp 1362 6407
imp 2155 6274
imp 1953 6409
all 6410
spec 6411 5 1160
spec 6408 1 6412
mp 1323 6413 1160
mp 732 6414 1160
mp 6199 6406 6415
intro 6416
intro 6417
gen 6418
gen 6419
mp 6372 6377 6420
intro 6421
mp 6375 6376 6422
intro 6423
mp 6174 6368 6424
intro 6425
intro 6426
mp 6210 1160 1160
intro 6428
intro 6429
mp 6212 1160 6430
intro 6431
dne 6432
mp 6210 6427 6433
intro 6434
intro 6377
intro 6436
mp 6212 1160 6437
intro 6438
dne 6439
mp 6192 6435 6440
intro 6441
mp 6213 6442 1160
mp 6367 1160 6443
intro 6444
gen 6445
mp 6215 6343 6446
intro 6447
dne 6448
mp 6177 1160 6449
intro 6450
gen 6451
mp 6077 6157 6452
intro 6453
dne 6454
intro 6455
mp 6026 1160 1160
intro 6457
intro 6458
mp 6028 1160 6459
intro 6460
dne 6461
mp 6026 6456 6462
intro 6463
mp 6020 1160 1160
intro 6465
intro 6466
mp 6028 1160 6467
intro 6468
dne 6469
mp 6020 6464 6470
intro 6471
mp 6029 1160 1160
intro 6473
intro 6474
mp 6031 1160 6475
intro 6476
dne 6477
mp 6029 6472 6478
intro 6479
mp 229 1160 1160
intro 6481
intro 6482
mp 6031 1160 6483
intro 6484
dne 6485
mp 229 6480 6486
intro 6487
mp 6032 6488 1160
mp 6071 1160 6489
intro 6490
gen 6491
mp 6034 6051 6492
intro 6493
dne 6494
gen 6495
gen 6496
gen 6497
gen 6498
mp 716 6017 6499
intro 6500
imp 699 6206
imp 3703 6502
all 6503
all 6504
imp 6505 89
all 6506
imp 6507 89
imp 264 6508
all 6509
= 25 17
imp 6511 89
all 6512
imp 6513 89
spec 6509 5 1160
spec 92 5 1160
mp 6514 6515 6516
intro 6517
imp 3541 6502
all 6519
all 6520
imp 6521 89
all 6522
imp 6523 89
imp 423 6524
imp 6509 6525
all 6526
imp 1723 651
all 6528
all 6529
imp 6530 89
all 6531
imp 6532 89
imp 1779 6533
ind 6509
imp 1413 1742
imp 1723 6536
all 6537
all 6538
spec 6531 0 1160
mp 6539 6540 1813
intro 6541
intro 6542
mp 6534 6535 6543
mp 264 1160 1160
imp 732 535
imp 916 6546
all 6547
all 6548
imp 6549 89
all 6550
imp 6551 89
imp 970 89
all 6553
spec 5407 5 5420
imp 948 6281
imp 933 6556
all 6557
all 6558
imp 6559 89
all 6560
imp 6561 89
= 169 1541
imp 6563 89
all 6564
imp 6565 89
+ 1546 17
= 5 6567
imp 6568 89
all 6569
imp 6570 89
imp 6571 89
imp 6566 6572
imp 6573 89
imp 6400 6281
imp 683 6575
all 6576
all 6577
imp 6578 89
imp 6574 6579
imp 6580 89
imp 6581 89
all 6582
= 59 512
imp 6584 89
all 6585
imp 6586 89
imp 4360 6587
imp 229 6588
all 6589
* 563 512
s 6591
= 169 6592
imp 6593 89
all 6594
imp 6595 89
* 1 6592
+ 6597 17
= 5 6598
imp 6599 89
all 6600
imp 6601 89
imp 6602 89
imp 6596 6603
imp 6604 89
= 512 725
imp 6606 89
all 6607
imp 6608 89
imp 6609 89
imp 722 6610
imp 6611 89
= 112 725
imp 6613 89
all 6614
imp 6615 89
imp 6616 89
imp 722 6617
imp 6618 89
imp 6612 6619
imp 1323 6620
all 6621
all 6622
imp 6623 89
imp 6605 6624
imp 6625 89
imp 6626 89
all 6627
imp 6628 89
imp 4360 6629
imp 6590 6630
imp 3442 6631
= 216 512
imp 6633 89
all 6634
imp 6635 89
= 59 519
imp 6637 89
all 6638
imp 6639 89
imp 264 6640
imp 229 6641
all 6642
= 5 3209
imp 6644 89
all 6645
imp 6646 89
imp 6647 89
imp 3208 6648
imp 6649 89
= 519 941
imp 6651 89
all 6652
imp 6653 89
imp 6654 89
imp 939 6655
imp 6656 89
= 112 941
imp 6658 89
all 6659
imp 6660 89
imp 6661 89
imp 939 6662
imp 6663 89
imp 6657 6664
imp 511 6665
all 6666
all 6667
imp 6668 89
imp 6650 6669
imp 6670 89
imp 6671 89
all 6672
imp 6673 89
imp 6222 6674
imp 6643 6675
imp 6636 6676
all 6677
imp 4162 535
imp 511 6679
all 6680
all 6681
imp 6682 89
imp 507 6683
imp 6684 89
imp 6685 89
all 6686
imp 6687 89
imp 264 6688
imp 500 6689
imp 493 6690
all 6691
all 6692
spec 551 5 1160
spec 6693 112 6694
spec 6678 17 6695
spec 6632 1 6696
mp 359 6697 1160
= 8 519
imp 6699 89
all 6700
imp 6701 89
imp 6702 6587
imp 229 6703
spec 6704 1 1160
mp 229 6705 1160
= 128 512
imp 6707 89
all 6708
imp 6709 89
= 25 364
imp 6711 89
all 6712
imp 6713 89
imp 4407 108
imp 6714 6715
spec 125 1 1160
spec 124 112 6717
spec 6716 364 6718
mp 363 6719 1160
mp 6710 6720 1160
mp 6222 6706 6721
intro 6722
intro 6723
gen 6724
mp 371 6698 6725
= 3917 127
imp 6727 89
all 6728
imp 6729 89
imp 6109 108
imp 2296 6731
spec 124 512 6717
spec 6732 112 6733
* 561 519
s 6735
= 7 6736
imp 6737 89
all 6738
imp 6739 89
* 1 6736
+ 6741 5
= 690 6742
imp 6743 89
all 6744
imp 6745 89
imp 6746 89
imp 6740 6747
imp 6748 89
= 8 690
imp 6750 89
all 6751
imp 6752 89
imp 6749 6753
= 8 723
imp 6755 89
all 6756
imp 6757 89
imp 732 6758
all 6759
= 8 798
imp 6761 89
all 6762
imp 6763 89
imp 5877 6764
all 6765
all 6766
spec 556 512 1160
spec 6767 364 6768
spec 6760 17 6769
spec 6754 1 6770
mp 970 6771 1160
mp 6702 6734 6772
mp 6730 6773 1160
mp 363 6726 6774
imp 2155 6619
imp 1854 6776
all 6777
all 6778
imp 6779 89
all 6780
imp 6781 89
spec 6780 1 1160
= 512 3791
imp 6784 89
all 6785
imp 6786 89
imp 6787 89
imp 3789 6788
imp 6789 89
= 127 3791
imp 6791 89
all 6792
imp 6793 89
imp 6794 89
imp 3789 6795
imp 6796 89
imp 6790 6797
imp 1319 6798
= 364 941
imp 6800 89
all 6801
imp 6802 89
imp 6803 89
imp 939 6804
imp 6805 89
imp 6657 6806
imp 1366 6807
all 6808
spec 6809 5 1160
spec 6799 1 6810
mp 683 6811 1160
imp 1475 6790
imp 1319 6813
imp 2178 6657
imp 1366 6815
all 6816
spec 6817 5 1160
spec 6814 1 6818
mp 683 6819 1160
mp 948 6820 1160
mp 6400 6812 6821
intro 6822
spec 2300 364 2301
spec 2307 364 2308
mp 933 6825 1160
mp 4364 6824 6826
mp 4366 6827 1160
mp 683 6823 6828
mp 6281 1160 6829
intro 6830
= 127 1202
imp 6832 89
all 6833
imp 6834 89
imp 6835 89
imp 1200 6836
imp 6837 89
subst 839 5 364 1160 2320
= 7 4412
imp 6840 89
all 6841
imp 6842 89
+ 4417 5
= 798 6844
imp 6845 89
all 6846
imp 6847 89
imp 6848 89
imp 6843 6849
imp 6850 89
* 1850 690
s 6852
= 7 6853
imp 6854 89
all 6855
imp 6856 89
* 1 6853
+ 6858 5
= 127 6859
imp 6860 89
all 6861
imp 6862 89
imp 6863 89
imp 6857 6864
imp 6865 89
= 2353 4435
imp 6867 89
all 6868
imp 6869 89
+ 4440 364
= 1276 6871
imp 6872 89
all 6873
imp 6874 89
imp 6875 89
imp 6870 6876
imp 6877 89
imp 4448 5026
imp 6878 6879
= 169 4960
imp 6881 89
all 6882
imp 6883 89
+ 4965 17
= 1485 6885
imp 6886 89
all 6887
imp 6888 89
imp 6889 89
imp 6884 6890
imp 6891 89
= 7 4960
imp 6893 89
all 6894
imp 6895 89
+ 4965 5
= 1485 6897
imp 6898 89
all 6899
imp 6900 89
imp 6901 89
imp 6896 6902
imp 6903 89
imp 6904 104
imp 6892 6905
all 6906
= 169 2984
imp 6908 89
all 6909
imp 6910 89
+ 2989 17
= 1511 6912
imp 6913 89
all 6914
imp 6915 89
imp 6916 89
imp 6911 6917
imp 6918 89
imp 2997 104
imp 6919 6920
all 6921
all 6922
= 2233 462
imp 6924 89
all 6925
imp 6926 89
imp 6927 89
imp 460 6928
imp 6929 89
= 2233 617
imp 6931 89
all 6932
imp 6933 89
imp 6934 89
imp 616 6935
imp 6936 89
imp 6937 104
imp 6930 6938
all 6939
all 6940
all 6941
spec 630 723 1160
spec 6942 690 6943
spec 6923 364 6944
spec 6907 112 6945
spec 6880 1 6946
mp 4425 6947 1160
mp 6851 6948 1160
subst 6866 112 1 6949 1160
intro 6950
refl 364
law 6952
subst 4336 364 5 6839 6953
subst 1586 5 364 6954 1160
mp 6851 6951 6955
subst 6838 364 5 6839 6956
mp 6281 1160 6957
intro 6958
mp 4366 6831 6959
intro 6960
dne 6961
intro 6962
intro 6963
gen 6964
gen 6965
mp 6559 6783 6966
intro 6967
intro 6968
mp 6578 1160 1160
intro 6970
intro 6971
mp 6580 1160 6972
intro 6973
dne 6974
mp 6578 6969 6975
intro 6976
mp 6574 1160 1160
intro 6978
intro 6979
mp 6580 1160 6980
intro 6981
dne 6982
mp 6574 6977 6983
intro 6984
mp 6581 6985 1160
mp 6782 1160 6986
intro 6987
gen 6988
mp 6583 6775 6989
intro 6990
dne 6991
mp 6562 1160 6992
intro 6993
gen 6994
mp 6554 6555 6995
intro 6996
dne 6997
mp 6552 1160 6998
intro 6999
gen 7000
mp 6507 6545 7001
intro 7002
dne 7003
intro 7004
imp 186 108
imp 1825 7006
spec 124 193 6717
spec 7007 17 7008
spec 102 1 1160
mp 102 7009 7010
mp 423 7011 1160
mp 264 7005 7012
intro 7013
intro 7014
gen 7015
mp 6527 6544 7016
mp 6510 6518 7017
intro 7018
intro 7019
intro 7020
gen 7021
gen 7022
gen 7023
gen 7024
mp 664 6501 7025
intro 7026
+ 470 5
= 7028 364
imp 7029 89
all 7030
imp 7031 89
imp 7032 89
imp 616 7033
imp 7034 89
+ 470 17
= 7036 364
imp 7037 89
all 7038
imp 7039 89
imp 7040 89
imp 460 7041
imp 7042 89
= 665 1541
imp 7044 89
all 7045
imp 7046 89
* 1541 1
+ 7048 112
= 7049 512
imp 7050 89
all 7051
imp 7052 89
imp 7053 89
imp 7047 7054
imp 7055 89
+ 7048 5
= 7057 512
imp 7058 89
all 7059
imp 7060 89
imp 7061 89
imp 1545 7062
imp 7063 89
imp 7064 2297
imp 7056 7065
* 6592 1
+ 7067 17
= 7068 519
imp 7069 89
all 7070
imp 7071 89
imp 7072 89
imp 6596 7073
imp 7074 89
= 7 6592
imp 7076 89
all 7077
imp 7078 89
+ 7067 5
= 7080 519
imp 7081 89
all 7082
imp 7083 89
imp 7084 89
imp 7079 7085
imp 7086 89
imp 7087 104
imp 7075 7088
all 7089
= 587 690
imp 7091 89
all 7092
imp 7093 89
imp 7094 89
imp 586 7095
imp 7096 89
= 289 690
imp 7098 89
all 7099
imp 7100 89
imp 7101 89
imp 287 7102
imp 7103 89
imp 7104 104
imp 7097 7105
all 7106
all 7107
spec 606 127 1160
spec 7108 302 7109
spec 7090 5 7110
spec 7066 1 7111
imp 1554 7064
* 514 1
+ 7114 5
= 7115 519
imp 7116 89
all 7117
imp 7118 89
imp 7119 89
imp 518 7120
imp 7121 89
imp 528 7122
all 7123
= 690 318
imp 7125 89
all 7126
imp 7127 89
imp 7128 89
imp 307 7129
imp 7130 89
= 309 690
imp 7132 89
all 7133
imp 7134 89
imp 7135 89
imp 307 7136
imp 7137 89
imp 7131 7138
all 7139
all 7140
spec 611 127 1160
spec 7141 112 7142
spec 7124 17 7143
spec 7113 5 7144
mp 469 7145 1160
mp 7043 7112 7146
spec 7113 1 7144
mp 624 7148 1160
mp 7035 7147 7149
intro 7150
intro 7151
gen 7152
gen 7153
gen 7154
gen 7155
gen 7156
mp 631 7027 7157
intro 7158
mp 307 1160 1160
intro 7160
intro 7161
mp 324 1160 7162
intro 7163
dne 7164
mp 307 1160 7165
mp 322 1160 1160
intro 7167
intro 7168
mp 324 1160 7169
intro 7170
dne 7171
spec 7038 1 1160
* 428 5
+ 7174 17
= 7175 1
refl 127
law 7177
subst 773 127 318 1160 7178
= 7175 42
= 470 461
spec 66 303 1160
spec 7181 1 7182
refl 309
law 7184
subst 7180 308 317 7183 7185
subst 7176 318 127 7179 7186
mp 310 7173 7187
intro 7188
mp 7040 1160 7189
intro 7190
gen 7191
mp 321 7172 7192
intro 7193
dne 7194
mp 313 7166 7195
intro 7196
intro 7197
gen 7198
gen 7199
gen 7200
gen 7201
mp 612 7159 7202
intro 7203
imp 573 89
all 7205
+ 568 17
= 569 7207
+ 1 127
= 7209 6335
imp 7210 838
+ 1 364
= 7212 13
imp 7213 5068
all 7214
spec 46 112 1160
spec 7215 17 7216
spec 7211 568 7217
* 563 17
+ 7219 127
= 7220 1
= 512 1
* 563 1
+ 7223 112
+ 7219 112
= 7224 7225
imp 264 2297
imp 121 7227
spec 214 5 1160
spec 7228 1 7229
= 562 925
imp 7231 89
all 7232
imp 7233 89
+ 2542 112
= 7235 512
+ 7223 127
= 7237 512
imp 7238 204
imp 7236 7239
imp 7234 7240
= 2353 1850
imp 7242 89
all 7243
imp 7244 89
+ 1908 127
= 7246 519
* 925 1
+ 7248 364
= 7249 519
imp 7250 204
imp 7247 7251
imp 7245 7252
all 7253
= 2366 1893
imp 7255 89
all 7256
imp 7257 89
+ 1935 364
= 7259 690
* 1850 1
+ 7261 17
= 7262 690
imp 7263 204
imp 7260 7264
imp 7258 7265
all 7266
all 7267
= 562 2006
imp 7269 89
all 7270
imp 7271 89
* 1893 5
+ 7273 112
= 7274 723
* 1893 1
+ 7276 17
= 7277 723
imp 7278 204
imp 7275 7279
imp 7272 7280
all 7281
all 7282
all 7283
= 569 798
= 572 798
imp 7286 204
imp 7285 7287
imp 567 7288
all 7289
all 7290
all 7291
all 7292
spec 581 364 1160
spec 7293 127 7294
spec 7284 17 7295
spec 7268 112 7296
spec 7254 1 7297
spec 7241 5 7298
mp 3597 7299 1160
mp 573 7300 1160
mp 570 7301 1160
mp 108 7230 7302
= 7220 512
= 7224 512
imp 7305 264
imp 7304 7306
imp 3896 7307
+ 1908 364
= 7309 519
+ 7248 127
= 7311 519
imp 7312 204
imp 7310 7313
imp 3900 7314
all 7315
= 2671 1893
imp 7317 89
all 7318
imp 7319 89
+ 1935 512
= 7321 690
imp 7322 7264
imp 7320 7323
all 7324
all 7325
spec 7284 112 7295
spec 7326 17 7327
spec 7316 5 7328
spec 7308 1 7329
mp 567 7330 1160
mp 570 7331 1160
mp 573 7332 1160
mp 204 7303 7333
subst 839 5 1 7334 2320
subst 842 1 5 7335 2915
refl 7207
law 7337
subst 7226 5 1 7336 7338
= 1 7235
refl 572
law 7341
subst 7340 572 364 1160 7342
subst 7222 572 7207 7339 7343
subst 7221 364 7207 7344 1160
mp 7208 7218 7345
mp 2949 1160 7346
intro 7347
gen 7348
mp 7206 1160 7349
intro 7350
dne 7351
mp 37 1160 7352
intro 7353
gen 7354
mp 590 1160 7355
intro 7356
dne 7357
intro 7358
mp 598 1160 1160
intro 7360
intro 7361
mp 600 1160 7362
intro 7363
dne 7364
mp 598 7359 7365
intro 7366
mp 287 1160 1160
intro 7368
intro 7369
mp 600 1160 7370
intro 7371
dne 7372
mp 287 7367 7373
intro 7374
mp 601 7375 1160
intro 7376
mp 591 1160 1160
intro 7378
intro 7379
mp 593 1160 7380
intro 7381
dne 7382
mp 591 7377 7383
intro 7384
mp 586 1160 1160
intro 7386
intro 7387
mp 593 1160 7388
intro 7389
dne 7390
mp 586 7385 7391
intro 7392
mp 594 7393 1160
intro 7394
intro 7395
gen 7396
gen 7397
gen 7398
gen 7399
mp 607 7204 7400
intro 7401
s 7220
+ 7403 1
= 7404 7220
imp 7405 89
all 7406
imp 7407 89
spec 181 569 1160
+ 7235 1
= 7410 7220
imp 7411 89
all 7412
imp 7413 89
= 7404 7235
imp 7415 89
all 7416
imp 7417 89
* 925 112
+ 7419 364
s 7420
+ 7421 1
* 925 17
+ 7423 127
= 7422 7424
imp 7425 89
all 7426
imp 7427 89
+ 7424 1
= 7429 5
imp 7430 89
all 7431
imp 7432 89
= 7422 5
imp 7434 89
all 7435
imp 7436 89
imp 7433 7437
imp 7428 7438
* 1850 127
+ 7440 512
s 7441
+ 7442 1
= 7443 17
imp 7444 89
all 7445
imp 7446 89
= 7443 5
imp 7448 89
all 7449
imp 7450 89
imp 108 7451
imp 7447 7452
all 7453
s 569
spec 125 7455 1160
spec 7454 572 7456
spec 7439 569 7457
+ 7219 563
+ 7459 1
= 7460 7235
imp 7461 89
all 7462
imp 7463 89
= 7404 7459
imp 7465 89
all 7466
imp 7467 89
+ 7419 925
= 7422 7469
imp 7470 89
all 7471
imp 7472 89
+ 7469 1
= 7474 5
imp 7475 89
all 7476
imp 7477 89
imp 7478 7437
imp 7473 7479
+ 568 561
spec 7454 7481 7456
spec 7480 572 7482
+ 7219 561
+ 7484 1
= 7485 7459
imp 7486 89
all 7487
imp 7488 89
= 7404 7484
imp 7490 89
all 7491
imp 7492 89
+ 7419 563
= 7422 7494
imp 7495 89
all 7496
imp 7497 89
+ 7494 1
= 7499 5
imp 7500 89
all 7501
imp 7502 89
imp 7503 7437
imp 7498 7504
+ 568 283
spec 7454 7506 7456
spec 7505 7481 7507
= 7455 7506
= 7403 1
imp 7510 7437
spec 110 7455 1160
spec 7511 7506 7512
= 1 7484
addS 568 112
law 7515
refl 7506
law 7517
subst 7514 7506 7455 7516 7518
mp 7509 7513 7519
mp 7493 7508 7520
+ 7219 1
= 7522 7219
imp 7523 89
all 7524
imp 7525 89
+ 7419 1
= 7527 7419
imp 7528 89
all 7529
imp 7530 89
+ 7419 5
= 7499 7532
imp 7533 89
all 7534
imp 7535 89
imp 4488 7536
imp 7531 7537
+ 7440 1
= 7539 7440
imp 7540 89
all 7541
imp 7542 89
+ 7440 17
+ 7544 1
+ 7440 5
= 7545 7546
imp 7547 89
all 7548
imp 7549 89
imp 108 7550
imp 7543 7551
all 7552
* 1893 364
+ 7554 1
= 7555 112
imp 7556 89
all 7557
imp 7558 89
+ 7554 17
+ 7560 1
= 7561 135
imp 7562 89
all 7563
imp 7564 89
imp 108 7565
imp 7559 7566
all 7567
all 7568
spec 144 568 1160
spec 7569 568 7570
spec 7553 283 7571
spec 7538 561 7572
spec 92 568 1160
mp 7526 7573 7574
mp 567 7575 1160
mp 7489 7521 7576
mp 7468 7483 7577
+ 2542 1
= 7579 7235
imp 7580 89
all 7581
imp 7582 89
= 7460 2542
imp 7584 89
all 7585
imp 7586 89
= 7474 7423
imp 7588 89
all 7589
imp 7590 89
+ 7423 1
= 7592 5
imp 7593 89
all 7594
imp 7595 89
imp 7596 7478
imp 7591 7597
+ 7440 1850
+ 7599 1
= 7600 17
imp 7601 89
all 7602
imp 7603 89
= 7600 5
imp 7605 89
all 7606
imp 7607 89
imp 108 7608
imp 7604 7609
all 7610
spec 125 7481 1160
spec 7611 571 7612
spec 7598 572 7613
* 563 168
+ 7615 1
= 7616 2542
imp 7617 89
all 7618
imp 7619 89
= 7460 7615
imp 7621 89
all 7622
imp 7623 89
* 925 283
= 7474 7625
imp 7626 89
all 7627
imp 7628 89
+ 7625 1
= 7630 5
imp 7631 89
all 7632
imp 7633 89
imp 7634 7478
imp 7629 7635
* 561 6
spec 7611 7637 7612
spec 7636 571 7638
= 7481 7637
= 7459 1
imp 7641 7478
spec 110 7481 1160
spec 7642 7637 7643
= 1 7615
mulS 561 5
law 7646
refl 7637
law 7648
subst 7645 7637 7481 7647 7649
mp 7640 7644 7650
mp 7624 7639 7651
= 2353 563
imp 7653 89
all 7654
imp 7655 89
= 7630 1908
imp 7657 89
all 7658
imp 7659 89
imp 1787 7660
imp 4429 7661
* 1850 17
+ 7663 1
= 7664 1935
imp 7665 89
all 7666
imp 7667 89
imp 108 7668
imp 4433 7669
all 7670
= 4986 112
imp 7672 89
all 7673
imp 7674 89
* 1893 17
+ 7676 1
= 7677 148
imp 7678 89
all 7679
imp 7680 89
imp 108 7681
imp 7675 7682
all 7683
all 7684
spec 157 561 1160
spec 7685 561 7686
spec 7671 6 7687
spec 7662 1 7688
spec 92 561 1160
mp 7656 7689 7690
mp 186 7691 1160
mp 7620 7652 7692
mp 7587 7614 7693
= 572 572
spec 7581 17 1160
mp 7695 7696 7342
intro 7697
mp 7583 7694 7698
mp 7464 7578 7699
mp 7418 7458 7700
= 572 569
= 7235 1
imp 7703 7433
spec 110 572 1160
spec 7704 569 7705
= 1 7220
refl 569
law 7708
subst 7707 569 364 1160 7709
subst 7703 364 569 7710 1160
mp 7702 7706 7711
mp 7414 7701 7712
mp 7408 7409 7713
intro 7714
imp 204 89
spec 559 1 1160
spec 558 5 7717
mp 7716 7718 1160
mp 186 7715 7719
intro 7720
dne 7721
intro 7722
intro 7723
intro 7724
gen 7725
gen 7726
gen 7727
gen 7728
gen 7729
gen 7730
mp 582 7402 7731
intro 7732
imp 842 89
spec 210 1 1160
spec 209 5 7735
imp 272 264
spec 206 5 1160
spec 7737 1 7738
mp 200 7739 1160
mp 204 7736 7740
imp 2297 121
spec 110 5 1160
spec 7742 1 7743
subst 842 1 5 1160 2915
mp 104 7744 7745
mp 108 1160 7746
intro 7747
mp 7734 7741 7748
intro 7749
gen 7750
gen 7751
mp 560 7733 7752
intro 7753
+ 5 317
= 7755 127
spec 6712 317 1160
* 5 428
+ 17 7758
= 7759 1
= 25 42
spec 15 5 1160
spec 7761 317 7762
subst 7760 318 127 7179 7763
mp 7756 7757 7764
intro 7765
mp 6714 1160 7766
intro 7767
gen 7768
mp 321 7172 7769
intro 7770
dne 7771
intro 7772
gen 7773
gen 7774
gen 7775
gen 7776
mp 557 7754 7777
intro 7778
* 1080 1
* 1541 17
s 7781
= 7780 7782
imp 7783 89
all 7784
imp 7785 89
imp 879 7786
all 7787
imp 7788 89
all 7789
imp 204 368
imp 229 7791
all 7792
* 1169 1
* 957 17
s 7795
= 7794 7796
imp 7797 89
all 7798
imp 7799 89
imp 423 7800
all 7801
imp 7802 89
all 7803
imp 7804 89
imp 7793 7805
imp 359 7806
spec 442 17 1160
spec 7807 5 7808
mp 493 7809 1160
mp 500 7810 1160
+ 1546 112
= 5 7812
imp 7813 89
all 7814
imp 7815 89
imp 7816 89
imp 7047 7817
imp 7818 89
imp 699 6281
imp 683 7820
all 7821
all 7822
imp 7823 89
imp 7819 7824
imp 7825 89
imp 7826 89
all 7827
imp 7828 89
s 7174
* 427 364
+ 7831 17
* 7830 7832
+ 364 7833
= 7834 462
imp 7835 89
all 7836
imp 7837 89
imp 7838 89
imp 460 7839
imp 7840 89
* 6592 112
s 7842
* 6591 519
+ 7844 127
* 7843 7845
+ 519 7846
= 7847 521
imp 7848 89
all 7849
imp 7850 89
imp 7851 89
imp 518 7852
imp 7853 89
imp 528 7854
imp 511 7855
all 7856
all 7857
imp 7858 89
imp 7841 7859
imp 7860 89
s 308
* 302 127
+ 7863 5
* 7862 7864
+ 127 7865
spec 7827 7866 1160
= 25 427
imp 7868 89
all 7869
imp 7870 89
imp 121 2306
spec 175 5 1160
spec 7872 302 7873
= 128 427
imp 7875 89
all 7876
imp 7877 89
= 113 364
imp 7879 89
all 7880
imp 7881 89
imp 4407 121
imp 7882 7883
= 128 17
imp 7885 89
all 7886
imp 7887 89
imp 108 635
imp 7888 7889
all 7890
spec 125 5 1160
spec 7891 112 7892
spec 7884 302 7893
mp 866 7894 1160
* 51 127
+ 7896 1
= 7897 427
imp 7898 89
all 7899
imp 7900 89
= 128 7896
imp 7902 89
all 7903
imp 7904 89
* 51 364
= 1372 7906
imp 7907 89
all 7908
imp 7909 89
+ 7906 1
= 7911 5
imp 7912 89
all 7913
imp 7914 89
imp 7915 4407
imp 7910 7916
= 3912 17
imp 7918 89
all 7919
imp 7920 89
imp 108 6084
imp 7921 7922
all 7923
spec 125 112 1160
spec 7924 3443 7925
spec 7917 302 7926
= 112 3443
imp 5026 4407
spec 110 112 1160
spec 7929 3443 7930
= 1 7896
spec 56 112 1160
refl 3443
law 7934
subst 7932 3443 112 7933 7935
mp 7928 7931 7936
mp 7905 7927 7937
= 128 127
imp 7939 89
all 7940
imp 7941 89
= 216 283
imp 7943 89
all 7944
imp 7945 89
= 216 561
imp 7947 89
all 7948
imp 7949 89
= 7911 568
imp 7951 89
all 7952
imp 7953 89
imp 4407 7954
imp 7950 7955
= 216 563
imp 7957 89
all 7958
imp 7959 89
+ 3406 1
= 7961 2542
imp 7962 89
all 7963
imp 7964 89
imp 108 7965
imp 7960 7966
all 7967
= 7961 148
imp 7969 89
all 7970
imp 7971 89
imp 108 7972
imp 493 7973
all 7974
all 7975
spec 157 51 1160
spec 7976 168 7977
spec 7968 112 7978
spec 7956 112 7979
spec 220 17 1160
mp 7946 7980 7981
spec 92 112 1160
mp 7942 7982 7983
mp 7901 7938 7984
mp 7878 7895 7985
mp 7871 7874 7986
mp 460 1160 7987
* 1 7864
+ 7989 127
* 7990 303
+ 7991 5
= 7866 7992
spec 7836 7990 1160
s 470
* 7995 7832
+ 364 7996
* 1 7832
+ 7998 364
* 7999 428
+ 8000 17
= 7997 8001
s 7048
* 1540 512
+ 8004 5
* 8003 8005
+ 512 8006
* 1 8005
+ 8008 512
* 8009 1541
+ 8010 5
= 8007 8011
all 8012
s 7067
* 6591 17
+ 8015 5
* 8014 8016
+ 17 8017
* 1 8016
+ 8019 17
* 8020 6592
+ 8021 5
= 8018 8022
all 8023
all 8024
spec 455 302 1160
spec 8025 127 8026
spec 8013 5 8027
spec 8002 1 8028
mp 7993 7994 8029
intro 8030
mp 7838 7988 8031
intro 8032
mp 7841 1160 8033
= 7114 7846
imp 8035 89
all 8036
imp 8037 89
* 759 1
= 8039 5
imp 8040 89
all 8041
imp 8042 89
+ 690 5
= 8044 3209
imp 8045 89
all 8046
imp 8047 89
imp 8048 89
imp 3208 8049
imp 8050 89
imp 8043 8051
imp 3216 8052
+ 8004 112
* 7782 8054
= 169 4577
imp 8056 89
all 8057
imp 8058 89
+ 4582 17
= 723 8060
imp 8061 89
all 8062
imp 8063 89
imp 8064 89
imp 8059 8065
imp 8066 89
* 4577 1
= 8068 5
imp 8069 89
all 8070
imp 8071 89
+ 723 5
= 8073 8060
imp 8074 89
all 8075
imp 8076 89
imp 8077 89
imp 8059 8078
imp 8079 89
imp 8072 8080
imp 8067 8081
all 8082
= 169 793
imp 8084 89
all 8085
imp 8086 89
+ 799 17
= 798 8088
imp 8089 89
all 8090
imp 8091 89
imp 8092 89
imp 8087 8093
imp 8094 89
* 793 1
= 8096 5
imp 8097 89
all 8098
imp 8099 89
+ 798 5
= 8101 8088
imp 8102 89
all 8103
imp 8104 89
imp 8105 89
imp 8087 8106
imp 8107 89
imp 8100 8108
imp 8095 8109
all 8110
all 8111
= 1276 462
imp 8113 89
all 8114
imp 8115 89
imp 8116 89
imp 460 8117
imp 8118 89
+ 1276 5
= 8120 462
imp 8121 89
all 8122
imp 8123 89
imp 8124 89
imp 460 8125
imp 8126 89
imp 474 8127
imp 8119 8128
all 8129
all 8130
all 8131
spec 488 512 1160
spec 8132 364 8133
spec 8112 5 8134
spec 8083 1 8135
spec 8053 8055 8136
mp 528 8137 1160
= 7114 7843
imp 8139 89
all 8140
imp 8141 89
* 925 519
s 8143
* 8144 127
s 8145
= 8039 8146
imp 8147 89
all 8148
imp 8149 89
* 8146 5
= 8039 8151
imp 8152 89
all 8153
imp 8154 89
imp 8150 8155
= 8068 17
imp 8157 89
all 8158
imp 8159 89
= 8068 69
imp 8161 89
all 8162
imp 8163 89
imp 8160 8164
all 8165
spec 249 1080 1160
spec 8166 7782 8167
spec 8156 8054 8168
* 1117 1
= 8170 8146
imp 8171 89
all 8172
imp 8173 89
imp 1068 8174
spec 8175 5 1160
mp 511 8176 1160
mp 8142 8169 8177
mp 8038 8138 8178
intro 8179
intro 8180
gen 8181
gen 8182
mp 7858 8034 8183
intro 8184
mp 7861 7867 8185
intro 8186
mp 7829 1160 8187
intro 8188
gen 8189
mp 7790 7811 8190
intro 8191
dne 8192
intro 8193
intro 8194
intro 8195
gen 8196
gen 8197
gen 8198
gen 8199
mp 552 7779 8200
intro 8201
mp 460 1160 1160
intro 8203
intro 8204
mp 468 1160 8205
intro 8206
dne 8207
mp 460 1160 8208
mp 466 1160 1160
intro 8210
intro 8211
mp 468 1160 8212
intro 8213
dne 8214
+ 512 17
= 8216 7812
imp 8217 89
all 8218
imp 8219 89
= 7048 17
imp 8221 89
all 8222
+ 519 112
+ 6597 127
= 8224 8225
imp 8226 89
all 8227
imp 8228 89
* 8 1541
+ 8230 112
= 8216 8231
spec 8227 8 1160
* 18 6592
+ 8234 127
= 6335 8235
* 5 1541
+ 8237 112
refl 512
law 8239
subst 808 512 8238 1160 8240
* 17 6592
+ 8242 127
+ 8243 1
= 8244 8235
* 6592 5
= 1 8246
refl 7048
law 8248
subst 8247 7048 17 1160 8249
subst 891 17 7048 8250 3507
+ 8243 8246
= 8252 1
* 127 364
* 1 8254
* 1 364
* 5 8254
* 5 364
+ 8258 112
+ 8257 8259
+ 5 8260
+ 8256 8261
+ 8255 8262
+ 1 8263
= 1 8235
= 8235 1
+ 8257 8258
+ 5 8267
+ 8256 8268
+ 8255 8269
+ 1 8270
+ 8271 112
* 364 512
* 5 8273
* 5 512
* 17 8273
* 17 512
+ 8276 8277
+ 17 8278
+ 8275 8279
+ 8274 8280
+ 5 8281
+ 8282 127
= 8283 1
+ 8270 112
+ 1 8285
+ 8281 127
+ 5 8287
= 8288 8
= 8287 1
+ 8269 112
+ 8255 8291
+ 8280 127
+ 8274 8293
+ 8274 1
= 8294 8295
= 8293 1
+ 8268 112
+ 8256 8298
+ 8279 127
+ 8275 8300
+ 8275 1
= 8301 8302
= 8300 1
+ 8267 112
+ 5 8305
+ 8278 127
+ 17 8307
= 8308 25
+ 8278 1
+ 8277 1
+ 8276 8311
= 8310 8312
* 512 519
* 112 8314
+ 8315 5
+ 8316 1
+ 8315 8
= 8317 8318
all 8319
spec 23 8257 1160
spec 8320 8258 8321
spec 8313 112 8322
refl 8306
law 8324
subst 8309 8305 8260 8323 8325
+ 8279 1
+ 17 8310
= 8327 8328
+ 112 8
= 159 8330
all 8331
spec 23 5 1160
spec 8332 8267 8333
spec 8329 112 8334
subst 8304 8306 8261 8326 8335
refl 8299
law 8337
subst 8303 8298 8261 8336 8338
+ 8280 1
+ 8275 8327
= 8340 8341
* 17 519
+ 8343 5
+ 8344 1
+ 8343 8
= 8345 8346
all 8347
spec 23 8256 1160
spec 8348 8268 8349
spec 8342 112 8350
subst 8297 8299 8262 8339 8351
refl 8292
law 8353
subst 8296 8291 8262 8352 8354
+ 8281 1
+ 8274 8340
= 8356 8357
* 17 8314
+ 8359 5
+ 8360 1
+ 8359 8
= 8361 8362
all 8363
spec 23 8255 1160
spec 8364 8269 8365
spec 8358 112 8366
subst 8290 8292 8263 8355 8367
refl 8286
law 8369
subst 8289 8285 8263 8368 8370
+ 8282 1
+ 5 8356
= 8372 8373
spec 23 1 1160
spec 22 8270 8375
spec 8374 112 8376
subst 8284 8286 8264 8371 8377
= 8235 7209
= 8234 1
+ 8254 364
+ 51 8381
* 13 8382
+ 5 17
+ 8273 512
+ 51 8385
* 8384 8386
= 8387 1
+ 8255 8256
+ 1 8389
+ 8390 8268
+ 8274 8275
+ 5 8392
+ 8393 8279
= 8394 1
+ 8389 8268
+ 1 8396
+ 8392 8279
+ 5 8398
= 8399 8
+ 8392 1
+ 8274 8302
= 8401 8402
spec 8364 8256 8365
spec 8403 8268 8404
refl 8397
law 8406
subst 8400 8396 8270 8405 8407
+ 8393 1
+ 5 8401
= 8409 8410
spec 22 8389 8375
spec 8411 8268 8412
subst 8395 8397 8271 8408 8413
* 1 8382
* 5 8382
+ 8415 8416
* 5 8386
* 17 8386
+ 8418 8419
= 8420 1
+ 8390 8416
+ 8393 8419
= 8423 8409
= 8419 1
* 5 51
* 5 8381
+ 8426 8427
* 17 51
* 17 8385
+ 8429 8430
= 8431 1
+ 5 8427
+ 17 8430
= 8434 25
+ 8273 1
* 17 8436
+ 8276 70
= 8437 8438
* 112 8
+ 148 238
= 8440 8441
all 8442
spec 74 5 1160
spec 8443 8254 8444
spec 8439 364 8445
refl 8433
law 8447
subst 8435 8427 8267 8446 8448
+ 1 8430
= 8431 8450
spec 53 5 1160
refl 8428
law 8453
subst 8451 8426 5 8452 8454
subst 8432 8433 8268 8449 8455
* 17 216
+ 8429 70
= 8457 8458
spec 8443 51 8444
spec 8459 8381 8460
subst 8425 8428 8268 8456 8461
refl 8422
law 8463
subst 8424 8416 8268 8462 8464
+ 1 8419
= 8420 8466
= 8418 1
* 1 8381
+ 52 8469
* 5 8385
+ 8426 8471
= 8472 1
+ 1 8469
+ 5 8471
= 8475 8
* 5 8436
+ 8274 59
= 8477 8478
spec 74 1 1160
spec 73 8254 8480
spec 8479 364 8481
refl 8474
law 8483
subst 8476 8469 8389 8482 8484
+ 1 8471
= 8472 8486
spec 53 1 1160
refl 8470
law 8489
subst 8487 52 1 8488 8490
subst 8473 8474 8390 8485 8491
* 5 216
+ 8426 59
= 8493 8494
spec 73 51 8480
spec 8495 8381 8496
subst 8468 8470 8390 8492 8497
refl 8417
law 8499
subst 8467 8415 8390 8498 8500
subst 8421 8422 8391 8465 8501
* 8384 1
+ 59 70
= 8503 8504
spec 80 1 1160
spec 79 5 8506
spec 8505 8382 8507
subst 8388 8417 8391 8502 8508
subst 8388 8391 8271 8414 8509
* 13 1541
* 8384 6592
= 8512 8503
= 6592 1
+ 8381 51
+ 8385 51
= 8516 1
+ 51 364
+ 8254 8518
+ 8273 216
+ 51 8436
= 8520 8521
+ 8314 8
+ 8314 1
+ 5 8524
= 8523 8525
all 8526
spec 34 8254 1160
spec 8527 51 8528
spec 8522 364 8529
+ 364 51
+ 8254 8531
+ 512 51
+ 8273 8533
= 8534 8436
+ 1 512
= 3912 8536
spec 15 364 1160
spec 8537 51 8538
refl 8532
law 8540
subst 8535 8531 8518 8539 8541
+ 8385 1
+ 8273 3912
= 8543 8544
+ 8314 5
+ 8546 1
= 8547 8523
all 8548
spec 23 8254 1160
spec 8549 364 8550
spec 8545 51 8551
subst 8517 8532 8519 8542 8552
subst 8517 8519 8382 8530 8553
s 8381
= 1 8516
+ 8381 0
s 8557
+ 8385 0
s 8559
= 8560 193
add0 8381
law 8562
refl 8558
law 8564
subst 8561 8557 8381 8563 8565
addS 8381 0
law 8567
subst 8517 8558 8555 8566 8568
refl 8515
law 8570
subst 8556 8515 8555 8569 8571
= 6592 193
= 6591 1
+ 51 127
* 8575 364
* 8518 512
= 8577 1
+ 364 8254
spec 8537 8254 8538
+ 7906 8254
* 51 512
+ 8582 8273
+ 1 8273
= 8583 8584
spec 56 364 1160
refl 8581
law 8587
subst 8585 7906 364 8586 8588
* 8518 1
* 364 1
+ 55 8591
= 8590 8592
+ 51 5
* 8594 1
+ 55 59
= 8595 8596
all 8597
spec 80 51 1160
spec 8598 127 8599
spec 8593 364 8600
subst 8578 8581 8579 8589 8601
subst 8578 8579 8381 8580 8602
* 1 512
= 6591 8604
= 563 1
+ 127 51
= 1372 7212
spec 15 127 1160
spec 8608 51 8609
= 1 8531
= 8531 1
+ 127 0
s 8613
+ 364 0
s 8615
= 8616 193
add0 127
law 8618
refl 8614
law 8620
subst 8617 8613 127 8619 8621
addS 127 0
law 8623
subst 8612 8614 561 8622 8624
refl 8607
law 8626
subst 8611 8607 561 8625 8627
subst 8606 8607 8575 8610 8628
refl 1540
law 8630
subst 8605 561 8575 8629 8631
subst 8574 8576 8381 8603 8632
refl 1541
law 8634
subst 8573 1540 8381 8633 8635
subst 8514 8555 8515 8572 8636
subst 8514 8515 8382 8554 8637
refl 8511
law 8639
subst 8513 1541 8382 8638 8640
= 8234 6597
spec 7761 1 7762
refl 8230
law 8644
subst 8642 8 13 8643 8645
subst 8380 8511 8383 8641 8646
subst 8380 8383 8271 8510 8647
refl 8231
law 8649
subst 8379 8230 8271 8648 8650
subst 8266 8272 8264 8378 8651
subst 8265 8231 8264 8652 8650
+ 8261 8390
+ 8277 127
+ 8276 8655
+ 17 8656
+ 8657 8393
= 8658 1
+ 8256 8260
+ 8255 8660
+ 1 8661
+ 5 8662
+ 8275 8656
+ 8274 8664
+ 5 8665
+ 17 8666
= 8667 1
+ 5 8661
+ 1 8669
+ 17 8665
+ 5 8671
= 8672 8
= 8671 1
+ 5 8660
+ 8255 8675
+ 17 8664
+ 8274 8677
= 8678 8295
+ 17 8302
+ 8275 25
= 8680 8681
+ 5 113
= 8330 8683
all 8684
spec 34 5 1160
spec 8685 8256 8686
spec 8682 8260 8687
refl 8676
law 8689
subst 8679 8675 8262 8688 8690
+ 17 8295
+ 8274 25
= 8692 8693
spec 8685 8255 8686
spec 8694 8660 8695
subst 8674 8676 8263 8691 8696
refl 8670
law 8698
subst 8673 8669 8263 8697 8699
spec 8685 1 8686
spec 32 8661 8701
subst 8668 8670 8264 8700 8702
+ 8260 8390
+ 5 8704
+ 8656 8393
+ 17 8706
= 8707 25
= 8706 1
+ 8256 8259
+ 8255 8710
+ 1 8711
+ 8257 8712
+ 8275 8655
+ 8274 8714
+ 5 8715
+ 8276 8716
= 8717 1
+ 8257 8711
+ 1 8719
+ 8276 8715
+ 5 8721
= 8722 8
= 8721 1
+ 8257 8710
+ 8255 8725
+ 8276 8714
+ 8274 8727
= 8728 8295
+ 8276 8302
+ 8276 1
+ 8275 8731
= 8730 8732
+ 8315 1
+ 5 8734
= 8318 8735
all 8736
spec 34 8257 1160
spec 8737 8256 8738
spec 8733 8259 8739
refl 8726
law 8741
subst 8729 8725 8660 8740 8742
+ 8276 8295
+ 8274 8731
= 8744 8745
spec 8737 8255 8738
spec 8746 8710 8747
subst 8724 8726 8661 8743 8748
refl 8720
law 8750
subst 8723 8719 8661 8749 8751
+ 8276 8
+ 5 8731
= 8753 8754
spec 8737 1 8738
spec 8755 8711 8756
subst 8718 8720 8662 8752 8757
+ 8259 8390
+ 8257 8759
+ 8655 8393
+ 8276 8761
= 8762 8731
= 8761 1
+ 8256 112
+ 8255 8765
+ 1 8766
+ 8258 8767
+ 8275 127
+ 8274 8769
+ 5 8770
+ 8277 8771
= 8772 1
+ 8258 8766
+ 1 8774
+ 8277 8770
+ 5 8776
= 8777 8
= 8776 1
+ 8258 8765
+ 8255 8780
+ 8277 8769
+ 8274 8782
= 8783 8295
+ 8277 8302
+ 8275 8311
= 8785 8786
* 112 519
+ 8788 8
+ 8788 1
+ 5 8790
= 8789 8791
all 8792
spec 34 8258 1160
spec 8793 8256 8794
spec 8787 112 8795
refl 8781
law 8797
subst 8784 8780 8710 8796 8798
+ 8277 8295
+ 8274 8311
= 8800 8801
spec 8793 8255 8794
spec 8802 8765 8803
subst 8779 8781 8711 8799 8804
refl 8775
law 8806
subst 8778 8774 8711 8805 8807
+ 8277 8
+ 5 8311
= 8809 8810
spec 8793 1 8794
spec 8811 8766 8812
subst 8773 8775 8712 8808 8813
+ 112 8390
+ 8258 8815
+ 127 8393
+ 8277 8817
= 8818 8311
= 8817 1
+ 112 8389
+ 1 8821
+ 127 8392
+ 5 8823
= 8824 8
= 8823 1
+ 112 8256
+ 8255 8827
+ 127 8275
+ 8274 8829
= 8830 8295
= 128 7209
spec 15 112 1160
spec 8832 8256 8833
refl 8828
law 8835
subst 8831 8827 8765 8834 8836
+ 127 8295
+ 8274 128
= 8838 8839
+ 364 8
+ 5 1372
= 8841 8842
all 8843
spec 34 112 1160
spec 8844 8255 8845
spec 8840 8256 8846
subst 8826 8828 8766 8837 8847
refl 8822
law 8849
subst 8825 8821 8766 8848 8850
+ 127 8
+ 5 128
= 8852 8853
spec 8844 1 8845
spec 8854 8389 8855
subst 8820 8822 8767 8851 8856
refl 8816
law 8858
subst 8819 8815 8767 8857 8859
+ 8655 1
+ 8277 128
= 8861 8862
+ 8788 5
+ 8864 1
= 8865 8789
all 8866
spec 23 8258 1160
spec 8867 112 8868
spec 8863 8390 8869
subst 8764 8816 8768 8860 8870
subst 8764 8768 8712 8814 8871
refl 8760
law 8873
subst 8763 8759 8712 8872 8874
+ 8656 1
+ 8276 8861
= 8876 8877
spec 8320 8259 8321
spec 8878 8390 8879
subst 8709 8760 8713 8875 8880
subst 8709 8713 8662 8758 8881
refl 8705
law 8883
subst 8708 8704 8662 8882 8884
+ 8657 1
+ 17 8876
= 8886 8887
spec 8332 8260 8333
spec 8888 8390 8889
subst 8659 8705 8663 8885 8890
subst 8659 8663 8264 8703 8891
+ 8261 7048
+ 8657 8246
= 8894 8886
= 8246 1
* 8382 1
* 8386 5
= 8898 1
* 8381 1
+ 55 8900
* 51 5
* 8385 5
+ 8902 8903
= 8904 1
+ 1 8900
+ 5 8903
= 8907 8
= 8903 1
* 8254 1
+ 8910 8591
* 8273 5
* 512 5
+ 8912 8913
= 8914 1
+ 8255 8591
+ 8274 8913
= 8917 8295
* 512 1
= 8919 8604
spec 66 364 1160
spec 8920 1 8921
refl 8916
law 8923
subst 8918 8591 8256 8922 8924
+ 1 8913
= 8914 8926
= 8912 1
* 127 8256
* 364 8275
= 8930 1
* 1 127
* 8932 364
* 8258 1
* 5 8591
= 8934 8935
spec 86 1 1160
spec 85 127 8937
spec 8936 364 8938
* 127 1
* 8940 364
* 364 5
* 8942 512
= 8943 8604
= 8591 8256
spec 66 127 1160
spec 8945 1 8946
refl 8941
law 8948
subst 8944 8940 8932 8947 8949
= 1 8943
* 8942 1
* 364 59
= 8952 8953
* 8913 1
* 512 59
= 8955 8956
all 8957
spec 86 127 1160
spec 8958 1 8959
spec 8954 364 8960
subst 8951 8941 8929 8961 8949
subst 8931 8941 8933 8950 8962
subst 8931 8933 8255 8939 8963
* 127 8591
* 364 8913
= 8966 8591
refl 8965
law 8968
subst 8967 8591 8256 8922 8969
* 8273 1
* 364 8919
= 8971 8972
spec 8958 364 8959
spec 8973 1 8974
subst 8928 8965 8929 8970 8975
subst 8928 8929 8255 8964 8976
refl 8911
law 8978
subst 8927 8910 8255 8977 8979
subst 8915 8916 8389 8925 8980
* 8385 1
+ 8971 8919
= 8982 8983
* 8546 1
* 8314 1
+ 8986 59
= 8985 8987
all 8988
spec 80 8254 1160
spec 8989 364 8990
spec 8984 1 8991
subst 8909 8911 8389 8981 8992
refl 8906
law 8994
subst 8908 8900 8389 8993 8995
+ 1 8903
= 8904 8997
spec 56 1 1160
refl 8901
law 9000
subst 8998 55 1 8999 9001
subst 8905 8906 8390 8996 9002
* 8386 1
+ 55 8982
= 9004 9005
spec 8598 8381 8599
spec 9006 1 9007
subst 8899 8901 8390 9003 9008
= 8246 64
subst 9010 1541 8382 8638 8249
subst 8896 8897 8390 9009 9011
refl 8893
law 9013
subst 8895 7048 8390 9012 9014
+ 1 8246
= 8252 9016
= 8243 1
= 8243 7209
= 8242 1
= 8242 70
refl 8237
law 9022
subst 9021 1541 8382 8638 9023
subst 9020 8416 8268 8462 9024
refl 8238
law 9026
subst 9019 8237 8268 9025 9027
subst 9018 8298 8261 8336 9028
+ 8238 7048
refl 9030
law 9031
subst 9017 8238 8261 9029 9032
subst 8253 8893 8654 9015 9033
subst 8253 8654 8264 8892 9034
subst 8253 8264 8231 8653 9035
subst 8245 7048 17 8251 9036
subst 8236 8238 512 8241 9037
mp 8232 8233 9038
intro 9039
mp 8229 1160 9040
intro 9041
gen 9042
mp 8223 1160 9043
intro 9044
dne 9045
mp 8220 1160 9046
intro 9047
gen 9048
mp 465 8215 9049
intro 9050
dne 9051
mp 479 8209 9052
intro 9053
intro 9054
intro 9055
gen 9056
gen 9057
gen 9058
gen 9059
gen 9060
mp 489 8202 9061
intro 9062
* 127 112
+ 9064 17
* 666 9065
+ 112 9066
= 9067 1
* 5 112
* 1 9069
* 17 112
* 1 9071
* 112 112
* 17 9073
* 1 9074
+ 17 9071
+ 5 9076
+ 9075 9077
+ 9072 9078
+ 9070 9079
+ 64 9080
* 5 9065
+ 9082 112
* 9083 561
+ 9084 17
= 1 9085
= 9085 1
+ 9075 9076
+ 9072 9088
+ 9070 9089
+ 64 9090
+ 9091 5
* 5 17
* 17 127
* 5 9094
* 112 127
* 5 9096
* 127 127
* 112 9098
* 5 9099
+ 112 9096
+ 9100 9101
+ 9097 9102
+ 9095 9103
+ 9093 9104
+ 9105 17
= 9106 1
+ 9090 5
+ 64 9108
+ 9104 17
+ 9093 9110
+ 9093 1
= 9111 9112
= 9110 1
+ 9089 5
+ 9070 9115
+ 9103 17
+ 9095 9117
+ 9095 1
= 9118 9119
= 9117 1
+ 9088 5
+ 9072 9122
+ 9102 17
+ 9097 9124
+ 9097 1
= 9125 9126
= 9124 1
+ 9076 5
+ 9075 9129
+ 9101 17
+ 9100 9131
+ 9100 1
= 9132 9133
= 9131 1
+ 5 9071
+ 17 9136
+ 112 25
+ 17 113
= 9138 9139
all 8854
spec 34 17 1160
spec 9141 5 9142
spec 9140 9071 9143
+ 9071 5
+ 17 9145
+ 9096 17
+ 112 9147
= 9148 113
+ 9096 1
+ 1 9096
= 9150 9151
spec 15 9071 1160
spec 9152 5 9153
refl 9146
law 9155
subst 9149 9145 9136 9154 9156
+ 9101 1
+ 112 9150
= 9158 9159
+ 6145 1
= 9161 8852
all 9162
spec 23 17 1160
spec 9163 9071 9164
spec 9160 5 9165
subst 9135 9146 9137 9157 9166
subst 9135 9137 9077 9144 9167
refl 9130
law 9169
subst 9134 9129 9077 9168 9170
+ 9102 1
+ 9100 9158
= 9172 9173
* 364 364
* 127 9175
* 17 9176
+ 9177 5
+ 9178 1
+ 9177 8
= 9179 9180
all 9181
spec 23 9075 1160
spec 9182 9076 9183
spec 9174 5 9184
subst 9128 9130 9078 9171 9185
refl 9123
law 9187
subst 9127 9122 9078 9186 9188
+ 9103 1
+ 9097 9172
= 9190 9191
* 17 8254
+ 9193 5
+ 9194 1
+ 9193 8
= 9195 9196
all 9197
spec 23 9072 1160
spec 9198 9088 9199
spec 9192 5 9200
subst 9121 9123 9079 9189 9201
refl 9116
law 9203
subst 9120 9115 9079 9202 9204
+ 9104 1
+ 9095 9190
= 9206 9207
* 112 364
* 17 9209
+ 9210 5
+ 9211 1
+ 9210 8
= 9212 9213
all 9214
spec 23 9070 1160
spec 9215 9089 9216
spec 9208 5 9217
subst 9114 9116 9080 9205 9218
refl 9109
law 9220
subst 9113 9108 9080 9219 9221
+ 9105 1
+ 9093 9206
= 9223 9224
+ 9145 1
+ 9071 8
= 9226 9227
all 9228
spec 23 64 1160
spec 9229 9090 9230
spec 9225 5 9231
subst 9107 9109 9081 9222 9232
= 9085 42
= 9084 1
+ 9072 17
+ 64 9236
+ 51 112
* 9237 9238
+ 9097 112
+ 9093 9240
* 9241 8575
= 9242 1
+ 64 9070
+ 9244 9089
+ 9093 9095
+ 9246 1
+ 9093 9119
= 9247 9248
spec 9229 9070 9230
spec 9249 9089 9250
* 64 9238
* 9236 9238
+ 9252 9253
* 9093 8575
* 9240 8575
+ 9255 9256
= 9257 1
+ 9244 9253
+ 9246 9256
= 9260 9247
= 9256 1
+ 9072 9075
+ 9263 9076
+ 9097 9100
+ 9265 1
+ 9097 9133
= 9266 9267
spec 9198 9075 9199
spec 9268 9076 9269
* 9072 9238
* 17 9238
+ 9271 9272
* 9097 8575
* 112 8575
+ 9274 9275
= 9276 1
+ 9263 9272
+ 9265 9275
= 9279 9266
= 9275 1
+ 8429 9071
* 112 51
+ 9283 9096
= 9284 9151
spec 53 17 1160
refl 9282
law 9287
subst 9285 8429 17 9286 9288
* 112 216
+ 9283 238
= 9290 9291
* 127 8
* 127 5
+ 9294 8940
= 9293 9295
all 9296
spec 74 17 1160
spec 9297 51 9298
spec 9292 112 9299
subst 9281 9282 9076 9289 9300
refl 9278
law 9302
subst 9280 9272 9076 9301 9303
+ 1 9275
= 9276 9305
= 9274 1
* 9072 51
* 9072 112
+ 9308 9309
* 9097 51
* 9097 127
+ 9311 9312
= 9313 1
+ 9072 9309
+ 9097 9312
= 9316 9126
= 9312 1
* 9071 112
* 1 9319
* 9096 127
* 5 9321
= 9322 59
* 9096 1
* 112 8940
= 9324 9325
* 9294 1
* 127 59
= 9327 9328
all 9329
spec 86 17 1160
spec 9330 112 9331
spec 9326 112 9332
refl 9320
law 9334
subst 9323 9319 9074 9333 9335
* 9097 1
* 5 9324
= 9337 9338
spec 85 9071 8937
spec 9339 112 9340
subst 9318 9320 9075 9336 9341
refl 9315
law 9343
subst 9317 9309 9075 9342 9344
+ 1 9312
= 9313 9346
spec 53 9072 1160
refl 9310
law 9349
subst 9347 9308 9072 9348 9350
subst 9314 9315 9263 9345 9351
* 9097 216
+ 9311 9337
= 9353 9354
* 9193 8
* 9193 5
* 9193 1
+ 9357 9358
= 9356 9359
all 9360
spec 74 9072 1160
spec 9361 51 9362
spec 9355 112 9363
subst 9307 9310 9263 9352 9364
refl 9273
law 9366
subst 9306 9271 9263 9365 9367
subst 9277 9278 9264 9304 9368
* 9240 1
+ 9337 238
= 9370 9371
* 9194 1
+ 9358 59
= 9373 9374
all 9375
spec 80 9072 1160
spec 9376 17 9377
spec 9372 9238 9378
subst 9262 9273 9264 9369 9379
subst 9262 9264 9089 9270 9380
refl 9259
law 9382
subst 9261 9253 9089 9381 9383
+ 1 9256
= 9257 9385
= 9255 1
* 64 51
* 64 112
+ 9388 9389
* 9093 51
* 9093 127
+ 9391 9392
= 9393 1
+ 64 9389
+ 9093 9392
= 9396 9112
* 9093 1
* 5 70
= 9398 9399
spec 85 5 8937
spec 9400 112 9401
refl 9395
law 9403
subst 9397 9389 9070 9402 9404
+ 1 9392
= 9393 9406
spec 53 64 1160
refl 9390
law 9409
subst 9407 9388 64 9408 9410
subst 9394 9395 9244 9405 9411
* 9093 216
+ 9391 9398
= 9413 9414
* 9071 8
* 9071 5
* 9071 1
+ 9417 9418
= 9416 9419
all 9420
spec 74 64 1160
spec 9421 51 9422
spec 9415 112 9423
subst 9387 9390 9244 9412 9424
refl 9254
law 9426
subst 9386 9252 9244 9425 9427
subst 9258 9259 9245 9384 9428
* 9241 1
+ 9398 9370
= 9430 9431
* 9145 1
+ 9418 59
= 9433 9434
all 9435
spec 80 64 1160
spec 9436 9236 9437
spec 9432 9238 9438
subst 9243 9254 9245 9429 9439
subst 9243 9245 9091 9251 9440
* 9237 283
* 9241 561
= 9443 9430
= 561 1
+ 112 51
spec 8832 51 8833
= 1 8607
= 8607 1
+ 112 0
s 9450
= 8614 193
add0 112
law 9453
refl 9451
law 9455
subst 9452 9450 112 9454 9456
addS 112 0
law 9458
subst 9449 9451 283 9457 9459
refl 9446
law 9461
subst 9448 9446 283 9460 9462
subst 9445 9446 9238 9447 9463
refl 9442
law 9465
subst 9444 283 9238 9464 9466
* 1 561
= 9084 9468
= 9083 1
+ 64 9072
+ 9471 17
+ 9093 9097
+ 9473 1
+ 9093 9126
= 9474 9475
spec 9229 9072 9230
spec 9476 17 9477
= 9083 6335
= 9082 1
* 1 9136
* 5 25
+ 9093 59
= 9482 9483
spec 73 5 8480
spec 9484 9071 9485
= 9082 59
= 9065 1
= 9065 42
= 8940 8932
spec 66 112 1160
spec 9490 17 9491
refl 445
law 9493
subst 9489 348 9071 9492 9494
subst 9488 9145 9136 9154 9495
refl 448
law 9497
subst 9487 445 9136 9496 9498
subst 9480 9481 9471 9486 9499
refl 449
law 9501
subst 9479 448 9471 9500 9502
subst 9470 9472 9237 9478 9503
refl 450
law 9505
subst 9469 449 9237 9504 9506
subst 9235 9442 9239 9467 9507
subst 9235 9239 9091 9441 9508
refl 451
law 9510
subst 9234 450 9091 9509 9511
subst 9087 9092 9081 9233 9512
subst 9086 451 9081 9513 9511
+ 9075 9136
+ 9072 9515
+ 9070 9516
+ 64 9517
+ 17 9518
+ 17 9096
+ 9100 9520
+ 9097 9521
+ 9095 9522
+ 9093 9523
+ 112 9524
= 9525 1
+ 17 9517
+ 64 9527
+ 112 9523
+ 9093 9529
= 9530 9112
= 9529 1
+ 17 9516
+ 9070 9533
+ 112 9522
+ 9095 9535
= 9536 9119
= 9535 1
+ 17 9515
+ 9072 9539
+ 112 9521
+ 9097 9541
= 9542 9126
= 9541 1
+ 9075 9137
+ 112 9520
+ 9100 9546
= 9547 9133
refl 9545
law 9549
subst 9548 9137 9077 9144 9550
+ 112 9133
+ 9100 113
= 9552 9553
spec 9141 9075 9142
spec 9554 9136 9555
subst 9544 9545 9078 9551 9556
refl 9540
law 9558
subst 9543 9539 9078 9557 9559
+ 112 9126
+ 9097 113
= 9561 9562
spec 9141 9072 9142
spec 9563 9515 9564
subst 9538 9540 9079 9560 9565
refl 9534
law 9567
subst 9537 9533 9079 9566 9568
+ 112 9119
+ 9095 113
= 9570 9571
spec 9141 9070 9142
spec 9572 9516 9573
subst 9532 9534 9080 9569 9574
refl 9528
law 9576
subst 9531 9527 9080 9575 9577
+ 112 9112
+ 9093 113
= 9579 9580
spec 9141 64 9142
spec 9581 9517 9582
subst 9526 9528 9081 9578 9583
= 9067 113
= 9066 1
* 1 112
+ 1 9587
+ 51 9588
* 9589 9136
* 5 127
+ 5 9591
+ 51 9592
* 9593 9520
= 9594 1
+ 9070 9263
+ 64 9596
+ 9136 9597
+ 9095 9265
+ 9093 9599
+ 9520 9600
= 9601 1
+ 9075 9071
+ 9072 9603
+ 9070 9604
+ 64 9605
+ 5 9606
+ 9100 9096
+ 9097 9608
+ 9095 9609
+ 9093 9610
+ 17 9611
= 9612 1
+ 5 9605
+ 64 9614
+ 17 9610
+ 9093 9616
= 9617 9112
= 9616 1
+ 5 9604
+ 9070 9620
+ 17 9609
+ 9095 9622
= 9623 9119
= 9622 1
+ 5 9603
+ 9072 9626
+ 17 9608
+ 9097 9628
= 9629 9126
+ 17 9133
+ 9100 25
= 9631 9632
spec 8685 9075 8686
spec 9633 9071 9634
refl 9627
law 9636
subst 9630 9626 9515 9635 9637
+ 17 9126
+ 9097 25
= 9639 9640
spec 8685 9072 8686
spec 9641 9603 9642
subst 9625 9627 9516 9638 9643
refl 9621
law 9645
subst 9624 9620 9516 9644 9646
+ 17 9119
+ 9095 25
= 9648 9649
spec 8685 9070 8686
spec 9650 9604 9651
subst 9619 9621 9517 9647 9652
refl 9615
law 9654
subst 9618 9614 9517 9653 9655
+ 17 9112
+ 9093 25
= 9657 9658
spec 8685 64 8686
spec 9659 9605 9660
subst 9613 9615 9518 9656 9661
+ 9071 9597
+ 5 9663
+ 9096 9600
+ 17 9665
= 9666 25
= 9665 1
+ 9071 9596
+ 64 9669
+ 9096 9599
+ 9093 9671
= 9672 9112
= 9671 1
+ 9071 9263
+ 9070 9675
+ 9096 9265
+ 9095 9677
= 9678 9119
= 9677 1
+ 9071 9075
+ 9072 9681
+ 9096 9100
+ 9097 9683
= 9684 9126
spec 9152 9075 9153
refl 9682
law 9687
subst 9685 9681 9603 9686 9688
+ 9096 9126
+ 9097 9150
= 9690 9691
+ 8254 8
+ 8254 1
+ 5 9694
= 9693 9695
all 9696
spec 34 9071 1160
spec 9697 9072 9698
spec 9692 9075 9699
subst 9680 9682 9604 9689 9700
refl 9676
law 9702
subst 9679 9675 9604 9701 9703
+ 9096 9119
+ 9095 9150
= 9705 9706
spec 9697 9070 9698
spec 9707 9263 9708
subst 9674 9676 9605 9704 9709
refl 9670
law 9711
subst 9673 9669 9605 9710 9712
+ 9096 9112
+ 9093 9150
= 9714 9715
spec 9697 64 9698
spec 9716 9596 9717
subst 9668 9670 9606 9713 9718
refl 9664
law 9720
subst 9667 9663 9606 9719 9721
+ 9520 1
+ 17 9150
= 9723 9724
spec 8332 9071 8333
spec 9725 9597 9726
subst 9602 9664 9607 9722 9727
subst 9602 9607 9518 9662 9728
* 51 9136
* 9588 9136
+ 9730 9731
* 51 9520
* 9592 9520
+ 9733 9734
= 9735 1
+ 9136 9731
+ 9520 9734
= 9738 9723
= 9734 1
+ 9070 9075
+ 9471 9741
+ 9095 9100
+ 9473 9743
= 9744 1
+ 9072 9741
+ 64 9746
+ 9097 9743
+ 9093 9748
= 9749 9112
+ 9097 9119
+ 9095 9126
= 9751 9752
+ 9193 1
+ 5 9754
= 9196 9755
all 9756
spec 34 9072 1160
spec 9757 9070 9758
spec 9753 9075 9759
refl 9747
law 9761
subst 9750 9746 9596 9760 9762
spec 9476 9741 9477
subst 9745 9747 9597 9763 9764
* 9587 9136
+ 9481 9766
* 5 9520
* 9591 9520
+ 9768 9769
= 9770 1
+ 9471 9766
+ 9473 9769
= 9773 9474
= 9769 1
* 9587 5
* 9587 9071
+ 9776 9777
* 9591 17
* 9591 9096
+ 9779 9780
= 9781 1
+ 9070 9777
+ 9095 9780
= 9784 9119
= 9780 1
* 112 9071
* 1 9787
* 127 9096
* 5 9789
= 9790 59
= 9789 1
* 348 112
* 9064 127
= 9794 8932
refl 9793
law 9796
subst 9795 348 9071 9492 9797
= 1 9794
* 9064 1
* 127 238
= 9800 9801
all 8954
spec 86 112 1160
spec 9803 17 9804
spec 9802 112 9805
subst 9799 9793 9787 9806 9797
subst 9792 9793 9319 9798 9807
subst 9792 9319 9074 9333 9808
refl 9788
law 9810
subst 9791 9787 9074 9809 9811
* 9591 1
* 5 8940
= 9813 9814
spec 85 112 8937
spec 9815 9071 9816
subst 9786 9788 9075 9812 9817
refl 9783
law 9819
subst 9785 9777 9075 9818 9820
+ 1 9780
= 9781 9822
= 9779 1
* 1 148
* 5 146
= 9826 59
spec 9490 5 9491
refl 9825
law 9829
subst 9827 148 9069 9828 9830
spec 9815 5 9816
subst 9824 9825 9070 9831 9832
refl 9778
law 9834
subst 9823 9776 9070 9833 9835
subst 9782 9783 9741 9821 9836
* 9591 25
+ 9779 9813
= 9838 9839
* 17 364
* 9841 8
* 9841 5
* 9841 1
+ 9843 9844
= 9842 9845
all 9846
spec 74 9587 1160
spec 9847 5 9848
spec 9840 9071 9849
subst 9775 9778 9741 9837 9850
refl 9772
law 9852
subst 9774 9766 9741 9851 9853
+ 1 9769
= 9770 9855
refl 9767
law 9857
subst 9856 9481 9471 9486 9858
subst 9771 9772 9742 9854 9859
* 9592 1
+ 59 9813
= 9861 9862
spec 79 9587 8506
spec 9863 9136 9864
subst 9740 9767 9742 9860 9865
subst 9740 9742 9597 9765 9866
refl 9737
law 9868
subst 9739 9731 9597 9867 9869
+ 1 9734
= 9735 9871
= 9733 1
* 51 9071
+ 8902 9874
* 51 9096
+ 3406 9876
= 9877 1
+ 5 9874
+ 17 9876
= 9880 25
spec 56 9071 1160
refl 9879
law 9883
subst 9881 9874 9071 9882 9884
+ 1 9876
= 9877 9886
spec 56 5 1160
refl 9875
law 9889
subst 9887 8902 5 9888 9890
subst 9878 9879 9136 9885 9891
* 51 25
+ 3406 55
= 9893 9894
* 51 8
+ 8902 55
= 9896 9897
all 9898
spec 74 51 1160
spec 9899 5 9900
spec 9895 9071 9901
subst 9873 9875 9136 9892 9902
refl 9732
law 9904
subst 9872 9730 9136 9903 9905
subst 9736 9737 9598 9870 9906
* 9593 1
+ 55 9861
= 9908 9909
spec 8598 9588 8599
spec 9910 9136 9911
subst 9595 9732 9598 9907 9912
subst 9595 9598 9518 9729 9913
* 9589 445
* 9593 9065
= 9916 9908
refl 9915
law 9918
subst 9917 445 9136 9496 9919
* 1 9065
= 9066 9921
= 666 1
+ 9588 51
+ 9592 51
= 9925 1
+ 51 9587
+ 1 9927
+ 5 216
+ 51 8
= 9929 9930
spec 34 1 1160
spec 33 51 9932
spec 9931 9587 9933
+ 9587 51
+ 1 9935
+ 9591 51
+ 5 9937
= 9938 8
+ 9591 1
+ 1 9591
= 9940 9941
spec 15 9587 1160
spec 9942 51 9943
refl 9936
law 9945
subst 9939 9935 9927 9944 9946
+ 9592 1
+ 5 9940
= 9948 9949
spec 22 9587 8375
spec 9950 51 9951
subst 9926 9936 9928 9947 9952
subst 9926 9928 9589 9934 9953
s 9588
= 1 9925
+ 9588 0
s 9957
+ 9592 0
s 9959
= 9960 193
add0 9588
law 9962
refl 9958
law 9964
subst 9961 9957 9588 9963 9965
addS 9588 0
law 9967
subst 9926 9958 9955 9966 9968
refl 9924
law 9970
subst 9956 9924 9955 9969 9971
= 666 193
= 568 1
* 9238 1
* 8575 5
= 9976 1
+ 55 238
+ 8902 9294
= 9979 1
+ 1 238
+ 5 9294
= 9982 8
spec 9490 1 9491
refl 9981
law 9985
subst 9983 238 9587 9984 9986
+ 1 9294
= 9979 9988
refl 9978
law 9990
subst 9989 55 1 8999 9991
subst 9980 9981 9588 9987 9992
* 8575 1
+ 55 8940
= 9994 9995
spec 8598 112 8599
spec 9996 1 9997
subst 9977 9978 9588 9993 9998
= 568 64
refl 288
law 10001
subst 10000 283 9238 9464 10002
subst 9974 9975 9588 9999 10003
refl 444
law 10005
subst 9973 288 9588 10004 10006
subst 9923 9955 9924 9972 10007
subst 9923 9924 9589 9954 10008
refl 446
law 10010
subst 9922 444 9589 10009 10011
subst 9586 9915 9590 9920 10012
subst 9586 9590 9518 9914 10013
refl 447
law 10015
subst 9585 446 9518 10014 10016
subst 9068 9519 9081 9584 10017
subst 9068 9081 451 9514 10018
gen 10019
gen 10020
gen 10021
gen 10022
mp 456 9063 10023
intro 10024
imp 423 7786
all 10026
imp 10027 89
all 10028
imp 10029 89
imp 204 10030
all 10031
spec 10031 1 1160
spec 92 1 1160
mp 92 10033 10034
intro 10035
imp 287 7786
all 10037
imp 10038 89
all 10039
imp 10040 89
imp 379 10041
imp 10031 10042
all 10043
imp 1698 434
all 10045
imp 10046 89
all 10047
imp 10048 89
imp 97 10049
ind 10031
* 6 112
s 10052
* 10053 1
* 303 0
s 10055
= 10054 10056
imp 10057 89
all 10058
imp 10059 89
imp 1698 10060
all 10061
spec 10047 0 1160
mp 1698 3438 1160
mp 97 10064 3489
mp 180 3434 10065
intro 10066
dne 10067
intro 10068
gen 10069
mp 10062 10063 10070
intro 10071
intro 10072
mp 10050 10051 10073
spec 7007 5 7008
mp 102 10075 7010
mp 379 10076 1160
mp 204 1160 10077
* 6592 17
s 10079
= 7794 10080
imp 10081 89
all 10082
imp 10083 89
imp 920 10084
all 10085
imp 10086 89
all 10087
imp 10088 89
* 384 5
= 10090 8003
imp 10091 89
all 10092
imp 10093 89
imp 10094 89
all 10095
= 113 112
imp 10097 89
all 10098
imp 10099 89
* 514 5
= 10101 8014
imp 10102 89
all 10103
imp 10104 89
imp 10105 89
all 10106
imp 10107 89
imp 879 10108
imp 7942 10109
imp 6590 10110
imp 3442 10111
imp 6222 6640
imp 229 10113
all 10114
* 685 5
s 8039
= 10116 10117
imp 10118 89
all 10119
imp 10120 89
imp 10121 89
all 10122
imp 10123 89
imp 379 10124
imp 6714 10125
imp 10115 10126
imp 6636 10127
all 10128
= 216 519
imp 10130 89
all 10131
imp 10132 89
= 59 690
imp 10134 89
all 10135
imp 10136 89
imp 363 10137
imp 229 10138
all 10139
* 718 5
* 3785 1
s 10142
= 10141 10143
imp 10144 89
all 10145
imp 10146 89
imp 10147 89
all 10148
imp 10149 89
imp 379 10150
imp 375 10151
imp 10140 10152
imp 10133 10153
all 10154
all 10155
spec 400 112 1160
spec 10156 17 10157
spec 10129 17 10158
spec 10112 5 10159
mp 359 10160 1160
mp 371 10161 1160
spec 92 17 1160
mp 10100 10162 10163
mp 740 10164 1160
* 8144 17
s 10166
= 8170 10167
imp 10168 89
all 10169
imp 10170 89
imp 4464 10171
all 10172
imp 10173 89
all 10174
imp 10175 89
* 1196 1
* 6853 17
s 10178
= 10177 10179
imp 10180 89
all 10181
imp 10182 89
imp 1044 10183
all 10184
imp 10185 89
all 10186
imp 10187 89
* 127 10167
+ 10189 17
* 8144 10190
s 10191
= 8170 10192
imp 10193 89
all 10194
imp 10195 89
imp 4464 10196
all 10197
* 17 8003
+ 10199 1
spec 10186 10200 1160
* 718 1
= 10202 5
imp 10203 89
all 10204
imp 10205 89
s 8246
* 7843 10207
* 112 10207
+ 10209 5
* 6592 10210
s 10211
= 1 10192
* 8144 1
s 10214
* 127 10215
+ 10216 1
* 8144 10217
s 10218
* 8146 10215
= 10219 10220
* 6853 1
s 10222
* 5 10223
+ 10224 1
* 6853 10225
s 10226
* 6853 5
s 10228
* 10229 10223
= 10227 10230
all 10231
spec 411 6592 1160
spec 10232 112 10233
spec 10221 5 10234
refl 10212
law 10236
subst 10213 10212 10208 10235 10237
* 8146 10167
= 8170 10239
imp 10240 89
all 10241
imp 10242 89
* 6853 364
s 10244
= 10202 10245
imp 10246 89
all 10247
imp 10248 89
* 10245 5
= 10202 10250
imp 10251 89
all 10252
imp 10253 89
imp 10249 10254
= 8096 17
imp 10256 89
all 10257
imp 10258 89
= 8096 69
imp 10260 89
all 10261
imp 10262 89
imp 10259 10263
all 10264
* 193 512
s 10266
spec 249 10267 1160
spec 10265 7843 10268
spec 10255 10207 10269
= 10177 10245
imp 10271 89
all 10272
imp 10273 89
imp 1068 10274
spec 10275 1 1160
spec 209 127 7735
mp 4464 4466 1160
mp 4360 10277 10278
mp 973 10279 1160
mp 1167 10276 10280
mp 8174 10270 10281
mp 10243 1160 10282
intro 10283
* 6853 112
s 10285
* 10245 10286
= 10177 10287
imp 10288 89
all 10289
imp 10290 89
subst 842 1 127 1160 2915
* 925 690
s 10293
* 10294 1
= 10295 5
imp 10296 89
all 10297
imp 10298 89
* 10207 7843
= 1 10239
* 8146 1
* 1 8146
= 10302 10303
spec 66 7843 1160
spec 10304 10207 10305
refl 10208
law 10307
subst 10301 10208 10300 10306 10308
* 5927 1
= 10310 10167
imp 10311 89
all 10312
imp 10313 89
= 10295 10286
imp 10315 89
all 10316
imp 10317 89
* 10286 5
= 10295 10319
imp 10320 89
all 10321
imp 10322 89
imp 10318 10323
* 1850 723
s 10325
* 10326 1
= 10327 17
imp 10328 89
all 10329
imp 10330 89
= 10327 69
imp 10332 89
all 10333
imp 10334 89
imp 10331 10335
all 10336
spec 249 5898 1160
spec 10337 10207 10338
spec 10324 7843 10339
* 5898 17
= 10341 10207
spec 10312 17 1160
mp 10342 10343 1160
intro 10344
mp 10314 10340 10345
subst 10299 10300 10208 10309 10346
subst 10291 127 1 10292 10347
mp 10243 1160 10348
intro 10349
mp 973 10284 10350
intro 10351
dne 10352
subst 10206 10208 10212 10238 10353
intro 10354
gen 10355
mp 10198 10201 10356
intro 10357
mp 10188 1160 10358
intro 10359
gen 10360
mp 10093 1160 10361
intro 10362
dne 10363
mp 10176 1160 10364
intro 10365
gen 10366
mp 10096 10165 10367
intro 10368
dne 10369
mp 10089 1160 10370
intro 10371
gen 10372
mp 10029 10078 10373
intro 10374
dne 10375
intro 10376
intro 10377
gen 10378
mp 10044 10074 10379
mp 10032 10036 10380
intro 10381
intro 10382
gen 10383
gen 10384
mp 443 10025 10385
intro 10386
s 148
* 17 10388
+ 10389 5
* 112 10390
s 10391
= 10392 1
* 17 17
* 5 10394
* 1 10395
* 1 17
+ 10397 9093
+ 10396 10398
+ 51 10399
s 348
* 10401 10388
= 1 10402
= 10402 1
+ 51 9093
+ 51 10397
* 10405 10406
+ 51 9071
+ 51 9069
* 10408 10409
= 10410 1
+ 10396 9093
+ 10406 10412
* 5 9074
+ 10414 9071
+ 10409 10415
= 10416 1
+ 10397 10412
+ 51 10418
+ 9069 10415
+ 51 10420
= 10421 216
+ 10414 1
+ 9069 10423
+ 9069 1
+ 10414 10425
= 10424 10426
+ 9094 8
+ 9094 1
+ 5 10429
= 10428 10430
all 10431
spec 34 10397 1160
spec 10432 10396 10433
spec 10427 9093 10434
refl 10419
law 10436
subst 10422 10418 10399 10435 10437
+ 10409 1
+ 51 10425
= 10439 10440
+ 8594 1
= 10442 9930
all 10443
spec 23 51 1160
spec 10444 10397 10445
spec 10441 10412 10446
subst 10417 10419 10400 10438 10447
* 51 10406
* 9093 10406
+ 10449 10450
* 51 10409
* 9071 10409
+ 10452 10453
= 10454 1
+ 10406 10450
+ 10409 10453
= 10457 10439
= 10453 1
+ 9093 10396
+ 9071 1
+ 1 9071
= 10461 10462
spec 15 9093 1160
spec 10463 10396 10464
* 9093 10397
+ 9391 10466
* 9071 51
* 9071 9069
+ 10468 10469
= 10470 1
+ 9093 10466
+ 9071 10469
= 10473 10461
= 10469 1
* 1 10394
* 5 10476
* 5 9073
* 17 10478
= 10479 1
* 64 10394
spec 9400 10394 9401
* 59 10394
* 69 9073
* 1 9073
= 10484 10485
= 70 10397
spec 66 5 1160
spec 10487 1 10488
refl 10483
law 10490
subst 10486 59 64 10489 10491
= 1 10484
* 148 1
* 112 59
= 10494 10495
all 10496
spec 86 5 1160
spec 10497 1 10498
spec 84 10394 10499
subst 10493 10483 10477 10500 10491
subst 10480 10483 10481 10492 10501
subst 10480 10481 10396 10482 10502
* 17 10397
* 5 10504
* 112 9069
* 17 10506
= 10507 70
= 10506 1
* 10397 17
* 9069 1
* 5 238
= 10511 10512
spec 85 17 8937
spec 10513 17 10514
* 70 17
* 148 112
= 10517 9587
= 238 9587
spec 66 17 1160
spec 10519 1 10520
refl 10516
law 10522
subst 10518 70 10397 10521 10523
= 1 10517
spec 9330 1 9331
spec 10496 17 10526
subst 10525 10516 10504 10527 10523
subst 10509 10516 10510 10524 10528
subst 10509 10510 10476 10515 10529
refl 10505
law 10531
subst 10508 10504 10476 10530 10532
* 17 238
= 9418 10534
spec 10497 17 10498
spec 10535 10397 10536
subst 10475 10505 10477 10533 10537
subst 10475 10477 10396 10503 10538
refl 10472
law 10540
subst 10474 10466 10396 10539 10541
+ 1 10469
= 10470 10543
spec 53 9093 1160
refl 10467
law 10546
subst 10544 9391 9093 10545 10547
subst 10471 10472 10460 10542 10548
* 9071 216
+ 10468 9418
= 10550 10551
* 9096 8
* 9096 5
+ 10554 9324
= 10553 10555
all 10556
spec 74 9093 1160
spec 10557 51 10558
spec 10552 10397 10559
subst 10459 10467 10460 10549 10560
subst 10459 10460 10412 10465 10561
refl 10456
law 10563
subst 10458 10450 10412 10562 10564
+ 1 10453
= 10454 10566
= 10452 1
* 51 51
* 51 10397
+ 10569 10570
* 51 9069
+ 10569 10572
= 10573 1
+ 51 10570
+ 51 10572
= 10576 216
spec 56 10397 1160
refl 10575
law 10579
subst 10577 10570 10397 10578 10580
+ 1 10572
= 10573 10582
spec 56 51 1160
refl 10571
law 10585
subst 10583 10569 51 10584 10586
subst 10574 10575 10406 10581 10587
* 51 216
+ 10569 55
= 10589 10590
spec 9899 51 9900
spec 10591 10397 10592
subst 10568 10571 10406 10588 10593
refl 10451
law 10595
subst 10567 10449 10406 10594 10596
subst 10455 10456 10413 10565 10597
* 10408 1
+ 55 9418
= 10599 10600
spec 8598 9093 8599
spec 10601 10406 10602
subst 10411 10451 10413 10598 10603
subst 10411 10413 10400 10448 10604
* 10405 402
* 10408 10388
= 10607 10599
= 10388 1
+ 10397 51
+ 1 9069
= 10425 10611
spec 15 10397 1160
spec 10612 51 10613
s 10397
+ 9069 51
= 1 10616
= 10616 1
+ 10397 0
s 10619
+ 9069 0
s 10621
= 10622 193
add0 10397
law 10624
refl 10620
law 10626
subst 10623 10619 10397 10625 10627
addS 10397 0
law 10629
subst 10618 10620 10615 10628 10630
refl 10610
law 10632
subst 10617 10610 10615 10631 10633
= 10388 193
refl 402
law 10636
subst 10635 70 10397 10521 10637
subst 10609 10615 10610 10634 10638
subst 10609 10610 10406 10614 10639
refl 10606
law 10641
subst 10608 402 10406 10640 10642
* 1 10388
= 10402 10644
= 10401 1
+ 9093 51
spec 10463 51 10464
s 9093
+ 9071 51
= 1 10650
= 10650 1
+ 9093 0
s 10653
+ 9071 0
s 10655
= 10656 193
add0 9093
law 10658
refl 10654
law 10660
subst 10657 10653 9093 10659 10661
addS 9093 0
law 10663
subst 10652 10654 10649 10662 10664
refl 10647
law 10666
subst 10651 10647 10649 10665 10667
= 10401 193
spec 10519 5 10520
refl 407
law 10671
subst 10669 69 9093 10670 10672
subst 10646 10649 10647 10668 10673
subst 10646 10647 10405 10648 10674
refl 408
law 10676
subst 10645 407 10405 10675 10677
subst 10404 10606 10407 10643 10678
subst 10404 10407 10400 10605 10679
subst 10403 408 10400 10680 10677
+ 10399 51
+ 9069 9071
+ 10414 10683
+ 10684 51
= 10685 1
+ 51 10398
+ 10396 10687
+ 10414 216
+ 51 10423
= 10689 10690
* 17 9099
+ 10692 8
+ 10692 1
+ 5 10694
= 10693 10695
all 10696
spec 34 10396 1160
spec 10697 51 10698
spec 10691 10398 10699
+ 10398 51
+ 10396 10701
+ 10683 51
+ 10414 10703
= 10704 10423
= 10703 1
+ 10397 10405
+ 9069 216
= 10708 10440
spec 10432 51 10433
spec 10709 9093 10710
+ 10397 10647
+ 9069 10650
= 10713 10425
refl 10712
law 10715
subst 10714 10647 10405 10648 10716
+ 10683 1
+ 9069 10461
= 10718 10719
+ 9094 5
+ 10721 1
= 10722 10428
all 10723
spec 23 10397 1160
spec 10724 9093 10725
spec 10720 51 10726
subst 10706 10712 10707 10717 10727
subst 10706 10707 10687 10711 10728
refl 10702
law 10730
subst 10705 10701 10687 10729 10731
+ 10684 1
+ 10414 10718
= 10733 10734
+ 10692 5
+ 10736 1
= 10737 10693
all 10738
spec 23 10396 1160
spec 10739 10398 10740
spec 10735 51 10741
subst 10686 10702 10688 10732 10742
subst 10686 10688 10400 10700 10743
s 10399
= 1 10685
+ 10399 0
s 10747
+ 10684 0
s 10749
= 10750 193
add0 10399
law 10752
refl 10748
law 10754
subst 10751 10747 10399 10753 10755
addS 10399 0
law 10757
subst 10686 10748 10745 10756 10758
refl 10682
law 10760
subst 10746 10682 10745 10759 10761
= 10392 193
= 10391 1
* 1 9093
+ 10765 5
+ 1 10766
* 17 10767
* 5 9071
+ 10769 17
+ 5 10770
* 112 10771
= 10772 1
* 17 10766
+ 70 10774
* 112 10770
+ 148 10776
= 10777 1
+ 10397 10774
+ 9069 10776
= 10780 10425
= 10776 1
* 17 10765
+ 10783 69
* 112 10769
+ 10785 348
= 10786 1
+ 10396 69
+ 10414 348
= 10789 10423
refl 10788
law 10791
subst 10790 69 9093 10670 10792
+ 1 348
= 10786 10794
= 10785 1
* 17 9093
* 1 10797
* 5 9787
= 10799 59
= 9787 1
* 9093 17
spec 10535 17 10536
* 69 17
= 9793 9587
refl 10804
law 10806
subst 10805 69 9093 10670 10807
= 1 9793
* 348 1
* 112 70
= 10810 10811
spec 9330 5 9331
spec 10812 17 10813
subst 10809 10804 10797 10814 10807
subst 10801 10804 10802 10808 10815
subst 10801 10802 10395 10803 10816
refl 10798
law 10818
subst 10800 10797 10395 10817 10819
* 10397 9093
spec 10513 9093 10514
* 70 9093
* 148 9071
= 10824 9072
refl 10823
law 10826
subst 10825 70 10397 10521 10827
= 1 10824
spec 10496 9093 10526
subst 10829 10823 10783 10830 10827
subst 10796 10823 10821 10828 10831
subst 10796 10821 10798 10822 10832
subst 10796 10798 10396 10820 10833
refl 10784
law 10835
subst 10795 10783 10396 10834 10836
subst 10787 10788 10412 10793 10837
+ 10769 1
* 112 10839
+ 10785 238
= 10840 10841
spec 9297 10765 9298
spec 10842 5 10843
subst 10782 10784 10412 10838 10844
refl 10779
law 10846
subst 10781 10774 10412 10845 10847
+ 1 10776
= 10777 10849
refl 10775
law 10851
subst 10850 70 10397 10521 10852
subst 10778 10779 10418 10848 10853
spec 9297 1 9298
spec 8442 10766 10855
subst 10773 10775 10418 10854 10856
subst 10773 10418 10399 10435 10857
= 10391 238
= 10390 1
+ 10766 1
+ 10770 5
= 10862 1
+ 10765 13
+ 10769 8
+ 5 10839
= 10865 10866
* 17 9096
+ 10868 8
+ 10868 1
+ 5 10870
= 10869 10871
all 10872
spec 34 10765 1160
spec 10873 1 10874
spec 10867 5 10875
+ 10765 8
+ 10769 18
= 10878 10839
refl 10877
law 10880
subst 10879 8 13 8643 10881
+ 10770 1
+ 10769 25
= 10883 10884
+ 10868 5
+ 10886 1
= 10887 10869
all 10888
spec 23 10765 1160
spec 10889 5 10890
spec 10885 1 10891
subst 10863 10877 10864 10882 10892
subst 10863 10864 10767 10876 10893
= 10390 13
= 10389 1
* 5 10406
* 17 10409
= 10898 1
+ 5 10765
spec 7761 10765 7762
* 5 10397
+ 8426 10902
* 17 9069
+ 8429 10904
= 10905 1
+ 5 10902
+ 17 10904
= 10908 25
= 10904 1
* 64 17
spec 9400 17 9401
* 59 17
* 69 112
= 10914 9587
refl 10913
law 10916
subst 10915 59 64 10489 10917
= 1 10914
spec 84 17 10499
subst 10919 10913 10902 10920 10917
subst 10910 10913 10911 10918 10921
subst 10910 10911 10765 10912 10922
refl 10907
law 10924
subst 10909 10902 10765 10923 10925
+ 1 10904
= 10905 10927
refl 10903
law 10929
subst 10928 8426 5 8452 10930
subst 10906 10907 10900 10926 10931
spec 8459 10397 8460
subst 10899 10903 10900 10932 10933
subst 10899 10900 10766 10901 10934
= 10389 70
refl 403
law 10937
subst 10936 402 10406 10640 10938
subst 10896 10897 10766 10935 10939
refl 404
law 10941
subst 10895 403 10766 10940 10942
subst 10860 10861 10767 10894 10943
refl 405
law 10945
subst 10859 404 10767 10944 10946
subst 10764 10768 10399 10858 10947
refl 406
law 10949
subst 10763 405 10399 10948 10950
subst 10393 10745 10682 10762 10951
subst 10393 10682 10400 10744 10952
subst 10393 10400 408 10681 10953
gen 10954
gen 10955
gen 10956
mp 412 10387 10957
intro 10958
* 957 5
* 5898 1
s 10961
= 10960 10962
imp 10963 89
all 10964
imp 10965 89
imp 10966 89
all 10967
imp 10968 89
= 58 364
imp 10970 89
all 10971
spec 6589 193 1160
spec 220 1 1160
mp 220 10973 10974
imp 635 186
imp 3703 10976
spec 1830 17 1831
spec 10977 112 10978
+ 193 5
= 10980 17
spec 421 5 1160
+ 6 17
= 10983 1
+ 51 13
+ 168 5
= 1 10986
= 10986 1
+ 51 17
+ 10989 5
= 10990 1
+ 51 18
= 10992 216
refl 9930
law 10994
subst 10993 8 13 8643 10995
+ 10989 1
+ 51 25
= 10997 10998
spec 10444 5 10445
spec 10999 1 11000
subst 10991 9930 10985 10996 11001
= 10986 13
= 168 1
+ 5 51
spec 7761 51 7762
+ 17 51
= 1 11007
= 11007 1
+ 5 0
s 11010
+ 17 0
s 11012
= 11013 193
add0 5
law 11015
refl 11011
law 11017
subst 11014 11010 5 11016 11018
addS 5 0
law 11020
subst 11009 11011 6 11019 11021
refl 11005
law 11023
subst 11008 11005 6 11022 11024
subst 11004 11005 8594 11006 11025
refl 7
law 11027
subst 11003 6 8594 11026 11028
subst 10988 10442 10985 11002 11029
subst 10987 7 10985 11030 11028
+ 216 5
spec 10444 1 10445
spec 10443 5 11033
= 10983 42
= 6 1
+ 1 51
spec 15 1 1160
spec 14 51 11038
= 1 11005
= 11005 1
+ 1 0
s 11042
= 11011 193
add0 1
law 11045
refl 11043
law 11047
subst 11044 11042 1 11046 11048
addS 1 0
law 11050
subst 11041 11043 193 11049 11051
refl 11037
law 11053
subst 11040 11037 193 11052 11054
subst 11036 11037 216 11039 11055
refl 10980
law 11057
subst 11035 193 216 11056 11058
subst 10984 11032 10985 11034 11059
subst 10984 10985 7 11031 11060
subst 10984 7 17 1160 11061
mp 10981 10982 11062
intro 11063
mp 423 10979 11064
mp 862 11065 1160
mp 879 10975 11066
* 6736 5
s 10310
= 11068 11069
imp 11070 89
all 11071
imp 11072 89
imp 11073 89
all 11074
imp 11075 89
* 957 1
* 956 956
* 956 11078
s 11079
= 11077 11080
imp 11081 89
all 11082
= 216 956
imp 11084 89
all 11085
imp 11086 89
spec 346 380 1160
= 216 568
imp 11089 89
all 11090
imp 11091 89
imp 229 11092
imp 7950 11093
spec 236 168 1160
spec 11094 364 11095
mp 7946 11096 7981
mp 6636 11097 1160
mp 11087 11088 11098
* 5643 5
s 10295
= 11100 11101
imp 11102 89
all 11103
imp 11104 89
imp 11105 89
all 11106
imp 11107 89
* 561 6735
* 3743 11109
+ 11110 5
* 6736 11111
= 11112 11069
imp 11113 89
all 11114
imp 11115 89
* 283 5
* 283 956
* 11117 11118
+ 11119 1
spec 11106 11120 1160
* 957 11120
* 5898 11119
s 11123
= 11122 11124
spec 11114 11119 1160
= 11112 1
* 957 11119
+ 11128 11077
* 6736 11110
+ 11130 11068
= 11131 1
+ 11128 11080
* 6735 6735
* 6735 11134
s 11135
+ 11130 11136
= 11137 1
* 513 11119
s 11139
+ 11128 11140
* 758 11110
s 11142
+ 11130 11143
= 11144 1
+ 957 513
* 11146 11119
s 11147
+ 6736 758
* 11149 11110
s 11150
* 1 11110
s 11152
= 11151 11153
= 1 5927
= 5927 1
+ 283 168
* 11157 512
s 11158
+ 561 283
* 11160 519
s 11161
= 11162 1
+ 956 513
s 11164
= 1 11149
+ 6736 1
+ 6735 1
s 11168
= 11167 11169
spec 11 956 1160
spec 11170 513 11171
refl 11146
law 11173
subst 11166 11146 11165 11172 11174
= 11162 193
* 11160 1
+ 571 288
= 11177 11178
+ 563 5
* 11180 1
+ 7223 59
= 11181 11182
all 11183
spec 80 283 1160
spec 11184 168 11185
spec 11179 512 11186
refl 11159
law 11188
subst 11176 11158 11164 11187 11189
subst 11163 11165 11146 11175 11190
* 1 519
s 11192
= 5927 11193
+ 283 17
s 11195
= 1 11160
addS 283 17
law 11198
refl 11157
law 11200
subst 11197 11157 11196 11199 11201
= 563 193
+ 561 112
= 1 11204
refl 11195
law 11206
subst 11205 11195 127 1160 11207
refl 561
law 11209
subst 11203 127 11195 11208 11210
subst 8606 11196 11157 11202 11211
refl 5898
law 11213
subst 11194 561 11157 11212 11214
subst 11156 11159 11146 11191 11215
subst 11155 5898 11146 11216 11214
refl 11148
law 11218
subst 11154 11146 5898 11217 11219
+ 11128 11139
s 11221
+ 11130 11142
s 11223
= 11224 193
= 1 11150
* 11149 1
* 6736 1
* 758 1
+ 11228 11229
= 11227 11230
+ 5643 5
* 11232 1
* 5643 1
+ 11234 59
= 11233 11235
all 11236
spec 80 957 1160
spec 11237 513 11238
spec 11231 11119 11239
refl 11147
law 11241
subst 11226 11147 11221 11240 11242
refl 11222
law 11244
subst 11225 11221 11147 11243 11245
addS 11128 11139
law 11247
subst 11145 11222 11148 11246 11248
subst 11145 11148 11124 11220 11249
+ 11130 193
= 11137 11251
= 1 11142
= 11142 1
* 168 11117
* 512 11118
* 11255 11256
* 519 11109
* 1 11258
= 11259 11135
* 283 3743
= 1 11261
= 11261 1
* 168 5
* 283 11264
* 283 17
* 561 11266
= 11267 571
refl 11265
law 11269
subst 11268 11264 512 1160 11270
+ 10769 9069
+ 9093 11272
+ 5 11273
= 1 11267
= 11267 1
+ 5 9093
* 9238 11277
* 8575 9076
= 11279 1
+ 11277 11272
+ 9076 1
+ 17 10461
= 11282 11283
spec 8332 9093 8333
spec 11284 11272 11285
* 51 11277
* 112 11277
+ 11287 11288
* 51 9076
* 127 9076
+ 11290 11291
= 11292 1
+ 11277 11288
+ 9076 11291
= 11295 11282
= 11291 1
+ 9069 10769
+ 1 9094
= 10429 11299
spec 15 9069 1160
spec 11300 10769 11301
* 112 9093
+ 148 11303
* 127 9071
+ 146 11305
= 11306 1
+ 9069 11303
+ 9094 11305
= 11309 10429
= 11305 1
* 5 348
* 17 9064
= 11313 70
refl 11312
law 11315
subst 11314 348 9071 9492 11316
* 9069 17
* 9094 1
* 17 8940
= 11319 11320
spec 10497 112 10498
spec 11321 17 11322
* 148 17
* 146 112
= 11325 9587
refl 11324
law 11327
subst 11326 148 9069 9828 11328
= 1 11325
* 146 1
* 127 70
= 11331 11332
spec 9803 5 9804
spec 11333 17 11334
subst 11330 11324 11303 11335 11328
subst 11311 11324 11318 11329 11336
subst 11311 11318 11312 11323 11337
subst 11311 11312 10769 11317 11338
refl 11308
law 11340
subst 11310 11303 10769 11339 11341
+ 1 11305
= 11306 11343
refl 11304
law 11345
subst 11344 148 9069 9828 11346
subst 11307 11308 11298 11342 11347
* 127 25
+ 146 8940
= 11349 11350
* 364 8
+ 8942 8591
= 11352 11353
all 11354
spec 74 112 1160
spec 11355 5 11356
spec 11351 9093 11357
subst 11297 11304 11298 11348 11358
subst 11297 11298 11272 11302 11359
refl 11294
law 11361
subst 11296 11288 11272 11360 11362
+ 1 11291
= 11292 11364
= 11290 1
* 51 9093
+ 8902 11367
+ 3406 9874
= 11369 1
+ 5 11367
+ 17 9874
= 11372 25
spec 56 9093 1160
refl 11371
law 11375
subst 11373 11367 9093 11374 11376
+ 1 9874
= 11369 11378
refl 11368
law 11380
subst 11379 8902 5 9888 11381
subst 11370 11371 11277 11377 11382
spec 9895 9093 9901
subst 11366 11368 11277 11383 11384
refl 11289
law 11386
subst 11365 11287 11277 11385 11387
subst 11293 11294 11281 11363 11388
spec 9996 11277 9997
subst 11280 11289 11281 11389 11390
subst 11280 11281 11274 11286 11391
* 9238 11264
* 8575 11266
= 11394 9994
= 11266 1
* 10989 5
* 9238 17
= 11398 1
+ 8902 69
+ 3406 348
= 11401 1
+ 5 69
+ 17 348
= 11404 25
refl 11403
law 11406
subst 11405 69 9093 10670 11407
= 11401 10794
refl 11400
law 11410
subst 11409 8902 5 9888 11411
subst 11402 11403 11277 11408 11412
= 9975 9978
spec 8598 17 8599
spec 11414 5 11415
subst 11399 11400 11277 11413 11416
= 11266 10397
= 283 1
spec 6336 51 6337
= 1 9446
= 9446 1
= 9451 193
add0 17
law 11424
refl 11013
law 11426
subst 11423 11012 17 11425 11427
addS 17 0
law 11429
subst 11422 11013 168 11428 11430
refl 11007
law 11432
subst 11421 11007 168 11431 11433
subst 11419 11007 10989 11420 11434
refl 11264
law 11436
subst 11418 168 10989 11435 11437
subst 11396 11397 11277 11417 11438
refl 11393
law 11440
subst 11395 11264 11277 11439 11441
* 1 11266
= 11267 11443
subst 11444 283 9238 9464 11270
subst 11276 11393 11278 11442 11445
subst 11276 11278 11274 11392 11446
subst 11275 11265 11274 11447 11270
+ 5 9069
* 10989 11449
+ 17 9094
* 9238 11451
= 11452 1
+ 9093 10769
+ 11449 11454
+ 9071 10868
+ 11451 11456
= 11457 1
+ 9069 11454
+ 5 11459
+ 9094 11456
+ 17 11461
= 11462 25
= 11461 1
+ 9093 11298
+ 9094 10868
+ 9071 11466
= 11467 10461
refl 11465
law 11469
subst 11468 11298 11272 11302 11470
+ 9094 10461
+ 9071 10429
= 11472 11473
+ 9209 8
+ 9209 1
+ 5 11476
= 11475 11477
all 11478
spec 34 9069 1160
spec 11479 9093 11480
spec 11474 10769 11481
subst 11464 11465 11273 11471 11482
refl 11460
law 11484
subst 11463 11459 11273 11483 11485
+ 11451 1
+ 17 10429
= 11487 11488
spec 8332 9069 8333
spec 11489 11454 11490
subst 11458 11460 11274 11486 11491
* 51 11449
* 17 11449
+ 11493 11494
* 51 11451
* 112 11451
+ 11496 11497
= 11498 1
+ 11449 11494
+ 11451 11497
= 11501 11487
= 11497 1
+ 69 10904
* 112 9094
+ 348 11505
= 11506 1
+ 9093 10904
+ 9071 11505
= 11509 10461
= 11505 1
* 9093 112
spec 10535 112 10536
* 348 127
= 11514 8932
refl 10914
law 11516
subst 11515 69 9093 10670 11517
= 1 11514
spec 10812 112 10813
subst 11519 10914 10904 11520 11517
subst 11511 10914 11512 11518 11521
subst 11511 11512 10769 11513 11522
refl 11508
law 11524
subst 11510 10904 10769 11523 11525
+ 1 11505
= 11506 11527
refl 11504
law 11529
subst 11528 69 9093 10670 11530
subst 11507 11508 11454 11526 11531
* 112 25
+ 348 238
= 11533 11534
spec 9297 5 9298
spec 11535 9069 11536
subst 11503 11504 11454 11532 11537
refl 11500
law 11539
subst 11502 11494 11454 11538 11540
+ 1 11497
= 11498 11542
= 11496 1
+ 8902 10572
* 51 9094
+ 3406 11546
= 11547 1
+ 5 10572
+ 17 11546
= 11550 25
spec 56 9069 1160
refl 11549
law 11553
subst 11551 10572 9069 11552 11554
+ 1 11546
= 11547 11556
refl 11545
law 11558
subst 11557 8902 5 9888 11559
subst 11548 11549 11449 11555 11560
spec 9895 9069 9901
subst 11544 11545 11449 11561 11562
refl 11495
law 11564
subst 11543 11493 11449 11563 11565
subst 11499 11500 11455 11541 11566
spec 11414 11449 11415
subst 11453 11495 11455 11567 11568
subst 11453 11455 11274 11492 11569
* 10989 11117
* 9238 3743
= 11572 9975
= 3743 1
* 9238 5
* 8575 17
= 11576 1
+ 8902 148
+ 3406 146
= 11579 1
+ 5 148
+ 17 146
= 11582 25
refl 11581
law 11584
subst 11583 148 9069 9828 11585
+ 1 146
= 11579 11587
refl 11578
law 11589
subst 11588 8902 5 9888 11590
subst 11580 11581 11449 11586 11591
spec 9996 5 9997
subst 11577 11578 11449 11592 11593
= 3743 10397
refl 11117
law 11596
subst 11595 283 9238 9464 11597
subst 11574 11575 11449 11594 11598
refl 11571
law 11600
subst 11573 11117 11449 11599 11601
* 1 3743
= 11261 11603
refl 11255
law 11605
subst 11604 168 10989 11435 11606
subst 11263 11571 11450 11602 11607
subst 11263 11450 11274 11570 11608
subst 11263 11274 11265 11448 11609
subst 11263 11265 956 11271 11610
subst 11262 11255 956 11611 11606
* 6735 1
= 11613 11135
= 1 11258
= 11258 1
* 512 283
* 11617 956
* 519 561
* 11619 6735
* 1 6735
= 11620 11621
* 519 1
= 11623 11192
spec 66 512 1160
spec 11624 283 11625
refl 11618
law 11627
subst 11622 11617 956 11626 11628
= 1 11620
* 11619 1
* 519 571
= 11631 11632
* 690 5
* 11634 1
* 690 59
= 11635 11636
all 11637
spec 86 512 1160
spec 11638 283 11639
spec 11633 956 11640
subst 11630 11618 11256 11641 11628
subst 11616 11618 11078 11629 11642
refl 11256
law 11644
subst 11615 11256 11078 11643 11645
refl 11079
law 11647
subst 11614 11078 11256 11646 11648
subst 11260 956 11255 11612 11649
* 3743 1
* 758 11651
* 11261 11623
= 11652 11653
* 4576 59
* 690 1
* 568 11656
= 11655 11657
all 11658
* 7219 59
* 2542 70
= 11660 11661
all 11662
all 11663
spec 354 168 1160
spec 11664 512 11665
spec 11659 11117 11666
spec 11654 11118 11667
subst 11254 11257 11079 11650 11668
refl 11139
law 11670
subst 11253 11139 11079 11669 11671
refl 11133
law 11673
subst 11252 11079 11139 11672 11674
subst 11138 11141 11124 11250 11675
+ 11130 1
= 11131 11677
refl 11129
law 11679
subst 11678 11077 11080 1160 11680
subst 11132 11133 11124 11676 11681
+ 11110 1
* 6736 11683
+ 11130 11228
= 11684 11685
* 5643 8
+ 11100 11234
= 11687 11688
all 11689
spec 74 957 1160
spec 11690 11119 11691
spec 11686 1 11692
subst 11127 11129 11124 11682 11693
mp 11125 11126 11694
intro 11695
mp 11116 11121 11696
intro 11697
mp 11108 1160 11698
intro 11699
gen 11700
mp 11083 11099 11701
intro 11702
dne 11703
mp 11076 1160 11704
intro 11705
gen 11706
mp 10972 11067 11707
intro 11708
dne 11709
mp 10969 1160 11710
intro 11711
gen 11712
mp 378 1160 11713
intro 11714
dne 11715
intro 11716
intro 11717
intro 11718
intro 11719
gen 11720
gen 11721
gen 11722
gen 11723
mp 401 10959 11724
intro 11725
* 9064 69
= 11727 1
* 112 83
* 112 69
* 127 11730
= 11731 1
* 112 9399
* 146 148
= 1 11734
spec 11333 70 11334
refl 350
law 11737
subst 11735 350 11733 11736 11738
= 11731 8940
= 11730 1
* 17 148
= 1 11742
= 11742 1
= 11742 70
refl 9399
law 11746
subst 11745 70 10397 10521 11747
subst 11744 10902 10765 10923 11748
subst 11743 9399 10765 11749 11747
* 17 64
= 11303 1
* 1 69
= 11312 59
refl 11753
law 11755
subst 11754 69 9093 10670 11756
* 10397 5
spec 10513 5 10514
* 70 5
= 11324 10397
refl 11760
law 11762
subst 11761 70 10397 10521 11763
= 1 11324
spec 10496 5 10526
subst 11765 11760 11751 11766 11763
subst 11752 11760 11758 11764 11767
subst 11752 11758 11753 11759 11768
subst 11752 11753 10765 11757 11769
= 11730 238
refl 83
law 11772
subst 11771 59 64 10489 11773
subst 11741 11751 10765 11770 11774
subst 11741 10765 9399 11750 11775
refl 11729
law 11777
subst 11740 83 9399 11776 11778
subst 11732 11733 350 11739 11779
spec 9802 59 9805
subst 11728 11729 350 11780 11781
gen 11782
gen 11783
gen 11784
gen 11785
mp 355 11726 11786
intro 11787
spec 337 1 1160
mp 229 11789 1160
* 168 1
* 17 10394
s 11792
= 11791 11793
imp 11794 89
all 11795
imp 11796 89
s 59
* 6 11798
= 11799 341
spec 11795 11798 1160
s 64
* 193 11802
* 1 1
* 1 11804
s 11805
= 11803 11806
subst 839 5 193 1160 2320
s 6
* 6 5
s 11810
* 11809 11811
= 11812 1
+ 11804 11805
+ 11804 11814
+ 11804 11815
+ 1 11816
+ 1 11817
+ 1 11818
+ 51 11819
+ 51 11820
* 193 193
* 193 11822
s 11823
* 6 6
* 6 11825
s 11826
= 1 11827
= 11827 1
+ 11820 51
+ 339 340
+ 339 11831
+ 339 11832
+ 5 11833
+ 5 11834
+ 5 11835
+ 51 11836
+ 11837 51
= 11838 1
+ 11819 51
+ 51 11840
+ 11836 51
+ 51 11842
= 11843 216
= 11842 1
+ 51 11818
+ 1 11846
spec 9931 11818 9933
+ 11818 51
+ 1 11849
+ 11835 51
+ 5 11851
= 11852 8
= 11851 1
+ 51 11817
+ 1 11855
spec 9931 11817 9933
+ 11817 51
+ 1 11858
+ 11834 51
+ 5 11860
= 11861 8
= 11860 1
+ 51 11816
+ 1 11864
spec 9931 11816 9933
+ 11816 51
+ 1 11867
+ 11833 51
+ 5 11869
= 11870 8
= 11869 1
+ 51 11815
+ 11804 11873
+ 339 216
+ 339 1
+ 51 11876
= 11875 11877
+ 10394 8
+ 10394 1
+ 5 11880
= 11879 11881
all 11882
spec 34 11804 1160
spec 11883 51 11884
spec 11878 11815 11885
+ 11815 51
+ 11804 11887
+ 11832 51
+ 339 11889
= 11890 11876
= 11889 1
+ 51 11814
+ 11804 11893
spec 11878 11814 11885
+ 11814 51
+ 11804 11896
+ 11831 51
+ 339 11898
= 11899 11876
= 11898 1
+ 51 11805
+ 11804 11902
spec 11878 11805 11885
+ 11805 51
+ 11804 11905
+ 340 51
+ 339 11907
= 11908 11876
+ 340 1
+ 1 340
= 11910 11911
spec 15 11805 1160
spec 11912 51 11913
refl 11906
law 11915
subst 11909 11905 11902 11914 11916
+ 11831 1
+ 339 11910
= 11918 11919
+ 10394 5
+ 11921 1
= 11922 11879
all 11923
spec 23 11804 1160
spec 11924 11805 11925
spec 11920 51 11926
subst 11901 11906 11903 11917 11927
subst 11901 11903 11893 11904 11928
refl 11897
law 11930
subst 11900 11896 11893 11929 11931
+ 11832 1
+ 339 11918
= 11933 11934
spec 11924 11814 11925
spec 11935 51 11936
subst 11892 11897 11894 11932 11937
subst 11892 11894 11873 11895 11938
refl 11888
law 11940
subst 11891 11887 11873 11939 11941
+ 11833 1
+ 339 11933
= 11943 11944
spec 11924 11815 11925
spec 11945 51 11946
subst 11872 11888 11874 11942 11947
subst 11872 11874 11864 11886 11948
refl 11868
law 11950
subst 11871 11867 11864 11949 11951
+ 11834 1
+ 5 11943
= 11953 11954
spec 22 11816 8375
spec 11955 51 11956
subst 11863 11868 11865 11952 11957
subst 11863 11865 11855 11866 11958
refl 11859
law 11960
subst 11862 11858 11855 11959 11961
+ 11835 1
+ 5 11953
= 11963 11964
spec 22 11817 8375
spec 11965 51 11966
subst 11854 11859 11856 11962 11967
subst 11854 11856 11846 11857 11968
refl 11850
law 11970
subst 11853 11849 11846 11969 11971
+ 11836 1
+ 5 11963
= 11973 11974
spec 22 11818 8375
spec 11975 51 11976
subst 11845 11850 11847 11972 11977
subst 11845 11847 11820 11848 11978
refl 11841
law 11980
subst 11844 11840 11820 11979 11981
+ 11837 1
+ 51 11973
= 11983 11984
spec 10444 11819 10445
spec 11985 51 11986
subst 11839 11841 11821 11982 11987
s 11820
= 1 11838
+ 11820 0
s 11991
+ 11837 0
s 11993
= 11994 193
add0 11820
law 11996
refl 11992
law 11998
subst 11995 11991 11820 11997 11999
addS 11820 0
law 12001
subst 11839 11992 11989 12000 12002
refl 11830
law 12004
subst 11990 11830 11989 12003 12005
= 11827 193
= 11826 1
+ 1 11804
+ 1 12009
+ 51 12010
* 216 12011
+ 5 339
+ 5 12013
+ 51 12014
* 8594 12015
= 12016 1
+ 1 11815
+ 12011 12018
+ 5 11832
+ 12015 12020
= 12021 1
+ 12010 12018
+ 51 12023
+ 12014 12020
+ 51 12025
= 12026 216
= 12025 1
+ 12009 12018
+ 1 12029
+ 12013 12020
+ 5 12031
= 12032 8
= 12031 1
+ 11804 12018
+ 1 12035
+ 339 12020
+ 5 12037
= 12038 8
+ 339 8
+ 5 11876
= 12040 12041
spec 11883 1 11884
spec 12042 11815 12043
refl 12036
law 12045
subst 12039 12035 11817 12044 12046
+ 12013 1
= 12048 12041
spec 22 11804 8375
spec 12049 12018 12050
subst 12034 12036 11818 12047 12051
refl 12030
law 12053
subst 12033 12029 11818 12052 12054
+ 12014 1
+ 5 12048
= 12056 12057
spec 22 12009 8375
spec 12058 12018 12059
subst 12028 12030 11819 12055 12060
refl 12024
law 12062
subst 12027 12023 11819 12061 12063
+ 12015 1
+ 51 12056
= 12065 12066
spec 10444 12010 10445
spec 12067 12018 12068
subst 12022 12024 11820 12064 12069
* 51 12011
* 1 12011
+ 12071 12072
* 51 12015
* 5 12015
+ 12074 12075
= 12076 1
+ 12011 12072
+ 12015 12075
= 12079 12065
= 12075 1
* 1 12010
+ 52 12082
* 5 12014
+ 8426 12084
= 12085 1
+ 1 12082
+ 5 12084
= 12088 8
= 12084 1
* 1 12009
+ 11804 12091
* 5 12013
+ 339 12093
= 12094 11876
* 5 8
+ 339 59
= 12096 12097
spec 73 1 8480
spec 12098 11804 12099
refl 12092
law 12101
subst 12095 12091 11814 12100 12102
spec 12098 12009 12099
subst 12090 12092 11815 12103 12104
refl 12087
law 12106
subst 12089 12082 11815 12105 12107
+ 1 12084
= 12085 12109
refl 12083
law 12111
subst 12110 52 1 8488 12112
subst 12086 12087 12018 12108 12113
spec 8495 12010 8496
subst 12081 12083 12018 12114 12115
refl 12078
law 12117
subst 12080 12072 12018 12116 12118
+ 1 12075
= 12076 12120
= 12074 1
* 51 12010
+ 10569 12123
* 51 12014
+ 10569 12125
= 12126 1
+ 51 12123
+ 51 12125
= 12129 216
= 12125 1
* 51 12009
+ 55 12132
* 51 12013
+ 8902 12134
= 12135 1
+ 1 12132
+ 5 12134
= 12138 8
= 12134 1
* 51 11804
+ 55 12141
* 51 339
+ 8902 12143
= 12144 1
+ 1 12141
+ 5 12143
= 12147 8
spec 56 11804 1160
refl 12146
law 12150
subst 12148 12141 11804 12149 12151
+ 1 12143
= 12144 12153
refl 12142
law 12155
subst 12154 55 1 8999 12156
subst 12145 12146 12009 12152 12157
spec 9899 1 9900
spec 9898 11804 12159
subst 12140 12142 12009 12158 12160
refl 12137
law 12162
subst 12139 12132 12009 12161 12163
+ 1 12134
= 12135 12165
refl 12133
law 12167
subst 12166 55 1 8999 12168
subst 12136 12137 12010 12164 12169
spec 9898 12009 12159
subst 12131 12133 12010 12170 12171
refl 12128
law 12173
subst 12130 12123 12010 12172 12174
+ 1 12125
= 12126 12176
refl 12124
law 12178
subst 12177 10569 51 10584 12179
subst 12127 12128 12011 12175 12180
spec 10591 12010 10592
subst 12122 12124 12011 12181 12182
refl 12073
law 12184
subst 12121 12071 12011 12183 12185
subst 12077 12078 12019 12119 12186
spec 8598 1 8599
spec 8597 12011 12188
subst 12017 12073 12019 12187 12189
subst 12017 12019 11820 12070 12190
* 216 11822
* 8594 11825
= 12193 8595
= 11825 1
* 216 216
* 8594 8594
= 12197 1
+ 216 12009
spec 10443 12009 11033
* 1 216
+ 10589 12201
* 51 8594
* 5 8594
+ 12203 12204
= 12205 1
+ 216 12201
+ 8594 12204
= 12208 10442
= 12204 1
+ 52 11804
+ 8426 339
+ 1 339
= 12212 12213
refl 12211
law 12215
subst 12214 52 1 8488 12216
spec 8495 1 8496
subst 12210 12211 12009 12217 12218
refl 12207
law 12220
subst 12209 12201 12009 12219 12221
+ 1 12204
= 12205 12223
= 12203 1
+ 10569 8902
= 12226 1
+ 51 55
+ 51 8902
= 12229 216
refl 12228
law 12231
subst 12230 55 1 8999 12232
+ 1 8902
= 12226 12234
refl 10590
law 12236
subst 12235 10569 51 10584 12237
subst 12227 12228 216 12233 12238
spec 10591 1 10592
subst 12225 10590 216 12239 12240
refl 12202
law 12242
subst 12224 10589 216 12241 12243
subst 12206 12207 12199 12222 12244
spec 8597 216 12188
subst 12198 12202 12199 12245 12246
subst 12198 12199 12011 12200 12247
* 216 193
* 8594 6
= 12250 8595
refl 12249
law 12252
subst 12251 193 216 11056 12253
* 1 6
= 11825 12255
refl 11822
law 12257
subst 12256 193 216 11056 12258
subst 12195 12249 12196 12254 12259
subst 12195 12196 12011 12248 12260
refl 12192
law 12262
subst 12194 11822 12011 12261 12263
* 1 11825
= 11826 12265
refl 11823
law 12267
subst 12266 193 216 11056 12268
subst 12008 12192 12012 12264 12269
subst 12008 12012 11820 12191 12270
refl 11824
law 12272
subst 12007 11823 11820 12271 12273
subst 11829 11989 11830 12006 12274
subst 11829 11830 11821 11988 12275
subst 11828 11824 11821 12276 12273
+ 51 216
+ 51 12009
* 12278 12279
+ 51 8594
+ 51 12013
* 12281 12282
= 12283 1
+ 1 12018
+ 51 12285
+ 12279 12286
+ 5 12020
+ 51 12288
+ 12282 12289
= 12290 1
+ 12009 12286
+ 51 12292
+ 12013 12289
+ 51 12294
= 12295 216
= 12294 1
+ 11804 12286
+ 1 12298
+ 339 12289
+ 5 12300
= 12301 8
= 12300 1
+ 11804 12285
+ 51 12304
+ 339 12288
+ 51 12306
= 12307 216
= 12306 1
spec 12042 12018 12043
subst 12309 12036 11818 12047 12310
refl 12305
law 12312
subst 12308 12304 11818 12311 12313
spec 11878 12285 11885
subst 12303 12305 11846 12314 12315
refl 12299
law 12317
subst 12302 12298 11846 12316 12318
spec 12049 12286 12050
subst 12297 12299 11847 12319 12320
subst 12297 11847 11820 11848 12321
refl 12293
law 12323
subst 12296 12292 11820 12322 12324
+ 12282 1
+ 51 12048
= 12326 12327
spec 10444 12009 10445
spec 12328 12286 12329
subst 12291 12293 11821 12325 12330
* 51 12279
* 216 12279
+ 12332 12333
* 51 12282
* 8594 12282
+ 12335 12336
= 12337 1
+ 12279 12333
+ 12282 12336
= 12340 12326
= 12336 1
+ 1 11814
+ 12279 12343
+ 5 11831
+ 12282 12345
= 12346 1
+ 12009 12343
+ 51 12348
+ 12013 12345
+ 51 12350
= 12351 216
= 12350 1
+ 11804 12343
+ 1 12354
+ 339 12345
+ 5 12356
= 12357 8
spec 12042 11814 12043
refl 12355
law 12360
subst 12358 12354 12018 12359 12361
spec 12049 12343 12050
subst 12353 12355 12285 12362 12363
refl 12349
law 12365
subst 12352 12348 12285 12364 12366
spec 12328 12343 12329
subst 12347 12349 12286 12367 12368
* 1 12279
+ 12332 12370
* 5 12282
+ 12335 12372
= 12373 1
+ 12279 12370
+ 12282 12372
= 12376 12326
= 12372 1
+ 52 12091
+ 8426 12093
= 12380 1
+ 1 12091
+ 5 12093
= 12383 8
refl 12382
law 12385
subst 12384 12091 11814 12100 12386
+ 1 12093
= 12380 12388
refl 12379
law 12390
subst 12389 52 1 8488 12391
subst 12381 12382 12343 12387 12392
spec 8495 12009 8496
subst 12378 12379 12343 12393 12394
refl 12375
law 12396
subst 12377 12370 12343 12395 12397
+ 1 12372
= 12373 12399
= 12335 1
+ 10569 12132
+ 10569 12134
= 12403 1
+ 51 12132
+ 51 12134
= 12406 216
refl 12405
law 12408
subst 12407 12132 12009 12161 12409
= 12403 12165
refl 12402
law 12412
subst 12411 10569 51 10584 12413
subst 12404 12405 12279 12410 12414
spec 10591 12009 10592
subst 12401 12402 12279 12415 12416
refl 12371
law 12418
subst 12400 12332 12279 12417 12419
subst 12374 12375 12344 12398 12420
spec 8597 12279 12188
subst 12342 12371 12344 12421 12422
subst 12342 12344 12286 12369 12423
refl 12339
law 12425
subst 12341 12333 12286 12424 12426
+ 1 12336
= 12337 12428
refl 12334
law 12430
subst 12429 12332 12279 12417 12431
subst 12338 12339 12287 12427 12432
* 12281 1
+ 55 8595
= 12434 12435
spec 8598 216 8599
spec 12436 12279 12437
subst 12284 12334 12287 12433 12438
subst 12284 12287 11821 12331 12439
* 193 1
s 12441
* 12278 12442
* 12281 11811
= 12444 12434
= 11811 1
+ 12009 51
+ 12013 51
= 12448 1
+ 51 11804
+ 1 12450
spec 9931 11804 9933
+ 11804 51
+ 1 12453
+ 339 51
+ 5 12455
= 12456 8
= 11876 12213
spec 15 11804 1160
spec 12458 51 12459
refl 12454
law 12461
subst 12457 12453 12450 12460 12462
spec 12049 51 12050
subst 12449 12454 12451 12463 12464
subst 12449 12451 12279 12452 12465
s 12009
= 1 12448
+ 12009 0
s 12469
+ 12013 0
s 12471
= 12472 193
add0 12009
law 12474
refl 12470
law 12476
subst 12473 12469 12009 12475 12477
addS 12009 0
law 12479
subst 12449 12470 12467 12478 12480
refl 12447
law 12482
subst 12468 12447 12467 12481 12483
= 11811 193
= 11810 1
* 216 1
* 8594 5
= 12488 1
+ 55 11804
+ 8902 339
= 12491 12213
refl 12490
law 12493
subst 12492 55 1 8999 12494
spec 8597 1 12188
subst 12489 12490 12009 12495 12496
= 11810 64
refl 12441
law 12499
subst 12498 193 216 11056 12500
subst 12486 12487 12009 12497 12501
refl 12442
law 12503
subst 12485 12441 12009 12502 12504
subst 12446 12467 12447 12484 12505
subst 12446 12447 12279 12466 12506
refl 12443
law 12508
subst 12445 12442 12279 12507 12509
* 1 11811
= 11812 12511
s 193
= 11809 1
+ 216 51
+ 8594 51
= 12516 1
+ 51 11037
+ 51 11005
= 12519 216
refl 12518
law 12521
subst 12520 11037 216 11039 12522
spec 10443 51 11033
subst 12517 12518 12278 12523 12524
s 216
= 1 12516
+ 216 0
s 12528
+ 8594 0
s 12530
= 12531 193
add0 216
law 12533
refl 12529
law 12535
subst 12532 12528 216 12534 12536
addS 216 0
law 12538
subst 12517 12529 12526 12537 12539
refl 12515
law 12541
subst 12527 12515 12526 12540 12542
= 11809 193
refl 12513
law 12545
subst 12544 193 216 11056 12546
subst 12514 12526 12515 12543 12547
subst 12514 12515 12278 12525 12548
* 12513 12442
refl 12550
law 12551
subst 12512 12513 12278 12549 12552
subst 11813 12443 12280 12510 12553
subst 11813 12280 11821 12440 12554
subst 11813 11821 11824 12277 12555
subst 11807 193 5 11808 12556
mp 11800 11801 12557
intro 12558
mp 11797 1160 12559
intro 12560
gen 12561
mp 196 11790 12562
intro 12563
dne 12564
intro 12565
gen 12566
mp 347 11788 12567
intro 12568
spec 198 1 1160
imp 229 3472
spec 189 0 1160
spec 12571 1 12572
mp 229 12573 1160
subst 842 1 0 1160 2915
mp 3471 12574 12575
intro 12576
mp 192 12570 12577
intro 12578
gen 12579
mp 338 12569 12580
intro 12581
imp 316 89
all 12583
= 7028 17
imp 12585 89
all 12586
imp 12587 89
imp 12588 89
imp 616 12589
imp 12590 89
imp 12591 89
all 12592
imp 12593 89
* 193 5
spec 300 12595 1160
spec 12594 17 12596
imp 624 89
all 12598
imp 12599 89
spec 12598 1 1160
imp 7035 624
* 381 1
+ 12603 5
= 12604 512
imp 12605 89
all 12606
imp 12607 89
imp 12608 89
imp 1404 12609
imp 12610 89
imp 12611 1413
all 12612
= 309 519
imp 12614 89
all 12615
imp 12616 89
imp 12617 89
imp 307 12618
imp 12619 89
= 519 318
imp 12621 89
all 12622
imp 12623 89
imp 12624 89
imp 307 12625
imp 12626 89
imp 12620 12627
all 12628
all 12629
spec 329 112 1160
spec 12630 17 12631
spec 12613 5 12632
spec 12602 1 12633
mp 316 12634 1160
mp 325 12601 12635
intro 12636
mp 12600 1160 12637
intro 12638
gen 12639
mp 12584 12597 12640
intro 12641
dne 12642
gen 12643
gen 12644
gen 12645
mp 336 12582 12646
intro 12647
mp 315 1160 7162
intro 12649
dne 12650
mp 307 1160 12651
mp 313 1160 1160
intro 12653
intro 12654
mp 315 1160 12655
intro 12656
dne 12657
spec 464 1 1160
= 1 7175
subst 12660 309 127 1160 7185
subst 2394 309 318 7186 12661
mp 319 12659 12662
intro 12663
mp 466 1160 12664
intro 12665
gen 12666
mp 312 12658 12667
intro 12668
dne 12669
mp 322 12652 12670
intro 12671
intro 12672
gen 12673
gen 12674
gen 12675
gen 12676
mp 330 12648 12677
intro 12678
= 289 168
imp 12680 89
all 12681
imp 12682 89
imp 12683 89
imp 287 12684
imp 12685 89
imp 12686 89
all 12687
imp 12688 89
imp 299 12689
all 12690
+ 11791 5
= 12692 0
imp 12693 89
all 12694
imp 12695 89
imp 12696 89
imp 1680 12697
imp 12698 89
imp 12699 89
all 12700
imp 12701 89
ind 299
+ 58 0
= 12704 0
imp 12705 89
all 12706
imp 12707 89
imp 12708 89
imp 220 12709
imp 12710 89
spec 12700 0 1160
mp 220 1160 10974
* 193 0
+ 12714 0
= 12715 0
spec 12706 0 1160
* 6 0
+ 12718 0
= 12719 1
mul0 193
law 12721
add0 12714
law 12723
subst 12720 12714 0 12722 12724
mp 12716 12717 12725
intro 12726
mp 12708 12713 12727
intro 12728
mp 12711 12712 12729
intro 12730
mp 12702 12703 12731
+ 571 5
= 12733 283
imp 12734 89
all 12735
imp 12736 89
imp 12737 89
imp 920 12738
imp 12739 89
imp 12740 89
all 12741
imp 12742 89
mp 293 1160 1160
intro 12744
intro 12745
mp 295 1160 12746
intro 12747
dne 12748
+ 7223 5
= 12750 561
imp 12751 89
all 12752
imp 12753 89
imp 12754 89
imp 4464 12755
imp 12756 89
imp 12757 89
all 12758
imp 12759 89
= 6 283
imp 12761 89
s 168
+ 12763 1
= 12764 561
imp 12765 89
all 12766
imp 12767 89
+ 571 168
= 12769 283
imp 12770 89
all 12771
imp 12772 89
imp 12773 89
imp 12768 12774
imp 12775 89
spec 12758 6 1160
imp 11004 89
s 283
+ 12779 1
= 12780 5
imp 12781 89
all 12782
imp 12783 89
imp 12778 12784
imp 1787 12785
spec 210 6 1160
spec 12786 283 12787
mp 3541 12788 1160
mp 12762 12789 1160
mp 12768 1160 12790
+ 288 6
= 12792 168
spec 12771 1 1160
+ 568 168
= 12795 1
s 289
s 7207
= 12798 193
refl 12797
law 12800
subst 12799 289 17 1160 12801
addS 288 5
law 12803
subst 12796 12797 168 12802 12804
mp 12793 12794 12805
intro 12806
mp 12773 12791 12807
intro 12808
mp 12776 12777 12809
intro 12810
mp 12760 1160 12811
intro 12812
+ 571 0
= 12814 283
imp 12815 89
all 12816
imp 12817 89
imp 12818 89
imp 7950 12819
imp 12820 89
spec 12758 0 1160
spec 220 112 1160
mp 7950 1160 12823
* 283 193
+ 12825 0
= 12826 168
spec 12816 193 1160
+ 7637 0
= 12829 1
+ 288 283
= 7481 1
+ 64 1
+ 64 168
= 12833 12834
= 1 561
= 1 168
refl 6
law 12838
subst 12837 6 283 1160 12839
refl 283
law 12841
subst 12836 283 6 12840 12842
+ 58 6
refl 12844
law 12845
subst 12835 6 283 12843 12846
subst 12832 12792 168 12805 12847
mulS 283 1
law 12849
add0 12825
law 12851
subst 12830 12825 12831 12850 12852
subst 12830 12831 168 12848 12853
mp 12827 12828 12854
intro 12855
mp 12818 12824 12856
intro 12857
mp 12821 12822 12858
intro 12859
mp 12760 1160 12860
intro 12861
mp 12762 12813 12862
intro 12863
dne 12864
mp 12760 1160 12865
intro 12866
gen 12867
mp 292 12749 12868
intro 12869
dne 12870
intro 12871
mp 295 1160 7370
intro 12873
dne 12874
mp 287 12872 12875
mp 12743 1160 12876
intro 12877
gen 12878
mp 298 1160 12879
intro 12880
dne 12881
intro 12882
gen 12883
mp 12691 12732 12884
gen 12885
mp 301 12679 12886
intro 12887
= 8 283
imp 12889 89
all 12890
imp 12891 89
imp 12892 268
imp 229 12893
all 12894
imp 12895 272
imp 12896 89
imp 12897 89
imp 229 12898
imp 12899 89
imp 12900 89
all 12901
imp 12902 89
imp 280 12903
all 12904
imp 3505 268
imp 229 12906
all 12907
imp 12908 200
imp 12909 89
imp 12910 89
imp 229 12911
imp 12912 89
imp 12913 89
all 12914
imp 12915 89
ind 280
= 59 168
imp 12918 89
all 12919
imp 12920 89
imp 3505 12921
imp 229 12922
all 12923
imp 102 89
imp 12924 12925
imp 12926 89
imp 12927 89
imp 220 12928
imp 12929 89
spec 12914 193 1160
= 216 0
imp 12932 89
all 12933
imp 12934 89
spec 181 0 1160
imp 108 229
imp 225 12937
all 12938
spec 125 51 1160
spec 12939 1 12940
spec 12938 0 12941
mp 229 12942 1160
mp 3505 12943 1160
mp 12935 12936 12944
intro 12945
dne 12946
intro 12947
intro 12948
gen 12949
mp 12924 1160 12950
mp 102 12951 7010
intro 12952
mp 12927 12713 12953
intro 12954
mp 12930 12931 12955
intro 12956
mp 12916 12917 12957
= 8 561
imp 12959 89
all 12960
imp 12961 89
imp 12962 268
imp 229 12963
all 12964
imp 635 89
imp 12965 12966
imp 12967 89
imp 12968 89
imp 229 12969
imp 12970 89
imp 12971 89
all 12972
imp 12973 89
* 5 168
= 216 12975
imp 12976 89
all 12977
imp 12978 89
* 17 283
= 59 12980
imp 12981 89
all 12982
imp 12983 89
imp 12892 12984
imp 229 12985
all 12986
= 113 12975
imp 12988 89
all 12989
imp 12990 89
imp 12991 89
imp 12987 12992
imp 12993 89
imp 12994 89
imp 12979 12995
imp 12996 89
spec 12972 12255 1160
= 216 168
imp 12999 89
all 13000
imp 13001 89
spec 236 1 1160
spec 235 6 13003
mp 229 13004 1160
spec 220 5 1160
mp 13002 13005 13006
mp 12979 1160 13007
imp 12837 89
= 70 112
imp 13010 89
all 13011
imp 13012 89
= 70 148
imp 13014 89
all 13015
imp 13016 89
imp 13013 13017
spec 249 1 1160
spec 248 5 13019
spec 13018 168 13020
imp 363 416
imp 229 13022
spec 13023 1 1160
mp 229 13024 1160
spec 251 17 4465
spec 209 168 7735
mp 12892 13027 1160
mp 13009 13028 1160
mp 287 13026 13029
mp 264 13025 13030
mp 268 13021 13031
mp 12984 1160 13032
intro 13033
= 64 12975
spec 12982 5 1160
= 10397 12980
subst 842 1 168 1160 2915
* 1 283
= 288 13039
spec 66 168 1160
spec 13040 5 13041
subst 13037 168 1 13038 13042
mp 13035 13036 13043
intro 13044
mp 12984 1160 13045
intro 13046
mp 13009 13034 13047
intro 13048
dne 13049
intro 13050
intro 13051
gen 13052
mp 12987 1160 13053
= 8 12975
imp 13055 89
all 13056
imp 13057 89
spec 6328 1 6329
spec 7890 12255 13059
mp 121 13060 1160
spec 259 1 1160
spec 258 6 13062
mp 13002 13063 13006
mp 13058 13061 13064
mp 12991 13054 13065
intro 13066
mp 12994 13008 13067
intro 13068
mp 12997 12998 13069
intro 13070
intro 13071
mp 121 1160 1160
intro 13073
intro 13074
mp 273 1160 13075
intro 13076
dne 13077
mp 121 13072 13078
intro 13079
mp 271 1160 1160
intro 13081
intro 13082
mp 273 1160 13083
intro 13084
dne 13085
mp 271 13080 13086
intro 13087
mp 274 1160 1160
intro 13089
intro 13090
mp 276 1160 13091
intro 13092
dne 13093
mp 274 13088 13094
intro 13095
mp 276 1160 6483
intro 13097
dne 13098
mp 229 13096 13099
intro 13100
mp 277 13101 1160
mp 12974 1160 13102
intro 13103
gen 13104
mp 279 1160 13105
intro 13106
dne 13107
intro 13108
gen 13109
mp 12905 12958 13110
gen 13111
mp 282 12888 13112
intro 13113
+ 8429 1
= 13115 69
imp 13116 89
all 13117
imp 13118 89
= 25 8429
imp 13120 89
all 13121
imp 13122 89
= 113 9283
imp 13124 89
all 13125
imp 13126 89
+ 9283 1
= 13128 5
imp 13129 89
all 13130
imp 13131 89
imp 13132 121
imp 13127 13133
spec 7891 8426 7892
spec 13134 59 13135
= 5 8426
spec 7742 8426 7743
= 1 8429
refl 8426
law 13140
subst 13139 8426 5 8452 13141
mp 13137 13138 13142
mp 13123 13136 13143
= 13128 148
imp 13145 89
all 13146
imp 13147 89
imp 229 13148
imp 10100 13149
= 147 9294
imp 13151 89
all 13152
imp 13153 89
imp 108 13154
imp 7942 13155
all 13156
= 1372 112
imp 13158 89
all 13159
imp 13160 89
* 364 17
+ 13162 1
= 13163 148
imp 13164 89
all 13165
imp 13166 89
imp 108 13167
imp 13161 13168
all 13169
all 13170
spec 157 5 1160
spec 13171 5 13172
spec 13157 51 13173
spec 13150 1 13174
mp 6514 13175 6516
mp 229 13176 1160
mp 13119 13144 13177
intro 13178
gen 13179
gen 13180
mp 260 13114 13181
intro 13182
+ 11007 1
= 13184 11005
imp 13185 89
all 13186
imp 13187 89
= 9161 18
imp 13189 89
all 13190
imp 13191 89
imp 13192 7888
all 13193
spec 166 5 1160
spec 13194 1 13195
spec 164 51 13196
= 169 11005
imp 13198 89
all 13199
imp 13200 89
= 13184 168
imp 13202 89
all 13203
imp 13204 89
+ 9446 1
= 13206 283
imp 13207 89
all 13208
imp 13209 89
= 13206 5
imp 13211 89
all 13212
imp 13213 89
imp 1787 13214
imp 13210 13215
+ 8607 1
= 13217 17
imp 13218 89
all 13219
imp 13220 89
= 13217 5
imp 13222 89
all 13223
imp 13224 89
imp 108 13225
imp 13221 13226
all 13227
spec 125 11005 1160
spec 13228 6 13229
spec 13216 11037 13230
= 11005 6
imp 11009 13214
spec 110 11005 1160
spec 13233 6 13234
subst 12837 6 8594 11026 12839
subst 11009 8594 6 13236 11006
mp 13232 13235 13237
mp 13205 13231 13238
= 7 11005
imp 13240 89
all 13241
imp 13242 89
= 665 168
imp 13244 89
all 13245
imp 13246 89
imp 186 1787
imp 13247 13248
spec 1800 193 1801
spec 13249 11037 13250
mp 173 13251 1160
= 193 11037
imp 11036 186
spec 110 193 1160
spec 13254 11037 13255
subst 11040 11037 216 11039 11054
subst 11036 216 11037 13257 11056
mp 13253 13256 13258
mp 13243 13252 13259
mp 13201 13239 13260
mp 13188 13197 13261
intro 13262
gen 13263
gen 13264
mp 253 13183 13265
intro 13266
= 8940 348
imp 13268 89
all 13269
imp 13270 89
* 112 64
= 13272 69
spec 13269 64 1160
* 127 9093
= 13275 1
* 238 5
* 9294 17
= 13278 10397
refl 13277
law 13280
subst 13279 238 17 1160 13281
= 1 13278
spec 9803 1 9804
spec 9329 5 13284
subst 13283 13277 13272 13285 13281
subst 13276 13277 69 13282 13286
mp 13273 13274 13287
intro 13288
mp 13271 1160 13289
intro 13290
gen 13291
mp 241 1160 13292
intro 13293
dne 13294
intro 13295
gen 13296
gen 13297
gen 13298
mp 250 13267 13299
intro 13300
+ 10569 1
= 13302 69
imp 13303 89
all 13304
imp 13305 89
= 216 10569
imp 13307 89
all 13308
imp 13309 89
= 13302 5
imp 13311 89
all 13312
imp 13313 89
imp 13314 229
imp 13310 13315
spec 12939 10569 12940
spec 13316 59 13317
= 51 10569
= 51 1
imp 13320 229
spec 110 51 1160
spec 13321 10569 13322
= 1 10569
refl 10569
law 13325
subst 13324 10569 51 10584 13326
mp 13319 13323 13327
mp 13310 13318 13328
= 13302 148
imp 13330 89
all 13331
imp 13332 89
imp 229 13333
imp 493 13334
= 7961 9294
imp 13336 89
all 13337
imp 13338 89
imp 108 13339
imp 359 13340
all 13341
spec 7976 5 7977
spec 13342 51 13343
spec 13335 1 13344
mp 225 13345 1160
mp 229 13346 1160
mp 13306 13329 13347
intro 13348
intro 13349
gen 13350
gen 13351
mp 237 13301 13352
intro 13353
imp 97 220
spec 175 0 1160
spec 13355 1 13356
mp 97 13357 3489
gen 13358
mp 221 13354 13359
intro 13360
spec 1800 1 1801
spec 1829 5 13362
spec 2300 1 2301
mp 108 13364 1160
mp 187 13365 1160
mp 186 13363 13366
mp 204 13367 1160
mp 1774 1775 13368
intro 13369
dne 13370
intro 13371
intro 13372
gen 13373
gen 13374
mp 215 13361 13375
intro 13376
mp 192 12570 1160
spec 2622 1 1160
+ 561 5
= 13380 1
= 1 133
refl 135
law 13383
subst 13382 135 17 1160 13384
subst 891 17 135 13385 3507
= 13380 128
+ 51 6335
+ 112 193
+ 127 6
= 1 13390
= 13390 1
+ 112 216
+ 127 8594
= 13394 1
+ 51 113
+ 51 6145
= 13397 216
spec 8832 1 8833
refl 13396
law 13400
subst 13398 113 6335 13399 13401
+ 127 216
+ 51 128
= 13403 13404
spec 8844 51 8845
spec 13405 1 13406
subst 13395 13396 13388 13402 13407
= 13390 128
refl 13389
law 13410
subst 13409 193 216 11056 13411
subst 13392 13393 13388 13408 13412
subst 13391 13389 13388 13413 13411
+ 9238 1
+ 8575 5
= 13416 1
+ 8575 1
= 13418 13404
spec 10444 112 10445
spec 13419 1 13420
subst 13417 13396 13388 13402 13421
= 13380 13
refl 665
law 13424
subst 13423 283 9238 9464 13425
subst 13381 13415 13388 13422 13426
subst 13381 13388 13389 13414 13427
subst 13387 193 5 11808 13428
subst 13381 135 17 13386 13429
mp 1101 13379 13430
intro 13431
mp 2624 1160 13432
intro 13433
gen 13434
mp 196 13378 13435
intro 13436
dne 13437
mp 1104 1160 13438
intro 13439
= 112 113
= 1 9450
refl 11012
law 13443
subst 13442 11012 17 11425 13444
subst 13441 0 1 12575 13445
subst 1446 25 5 1160 13446
mp 37 1160 13447
intro 13448
dne 13449
mp 1104 1160 13450
intro 13451
mp 192 13440 13452
intro 13453
dne 13454
mp 1104 1160 13455
intro 13456
gen 13457
mp 107 1160 13458
intro 13459
dne 13460
intro 13461
intro 13462
gen 13463
gen 13464
mp 211 13377 13465
intro 13466
imp 186 89
= 8 168
imp 13469 89
all 13470
imp 13471 89
imp 13468 13472
all 13473
imp 206 13474
all 13475
imp 97 89
imp 13477 3505
all 13478
ind 206
mp 97 1160 3489
intro 13481
dne 13482
intro 13483
gen 13484
mp 13479 13480 13485
= 25 283
imp 13487 89
all 13488
imp 13489 89
spec 175 1 1160
spec 174 17 13491
imp 12966 363
spec 13493 1 1160
imp 635 3274
spec 175 17 1160
spec 13495 1 13496
mp 121 13497 1160
subst 1797 193 5 11808 13498
mp 1104 1160 13499
intro 13500
mp 272 13494 13501
mp 264 13492 13502
subst 12962 193 5 11808 13503
mp 13490 1160 13504
intro 13505
gen 13506
mp 196 13378 13507
intro 13508
dne 13509
mp 13472 1160 13510
intro 13511
spec 97 6 1160
subst 12892 0 1 12575 13513
mp 13472 1160 13514
intro 13515
mp 192 13512 13516
intro 13517
dne 13518
intro 13519
gen 13520
intro 13521
gen 13522
mp 13476 13486 13523
mp 207 13467 13524
intro 13525
= 193 0
imp 13527 89
= 6 193
imp 13529 89
all 13530
imp 13531 89
imp 13528 13532
imp 198 13533
all 13534
= 0 0
imp 13536 89
= 0 193
imp 13538 89
all 13539
imp 13540 89
imp 13537 13541
ind 198
mp 13536 1160 3481
intro 13544
dne 13545
intro 13546
mp 13542 13543 13547
= 193 193
spec 13530 1 1160
refl 193
law 13551
mp 13549 13550 13552
intro 13553
intro 13554
intro 13555
gen 13556
mp 13535 13548 13557
mp 199 13526 13558
intro 13559
mp 186 13363 1160
spec 110 1 1160
spec 109 5 13562
subst 839 5 1 1160 2320
mp 842 13563 13564
mp 204 13561 13565
mp 1774 1775 13566
intro 13567
intro 13568
gen 13569
gen 13570
mp 190 13560 13571
intro 13572
nz 1
law 13574
+ 5 193
= 13576 11010
+ 1 6
= 13578 11042
= 6 0
imp 13579 13580
+ 1 168
= 13582 13
= 168 5
imp 13583 13584
all 13585
spec 46 193 1160
spec 13586 0 13587
spec 13581 5 13588
+ 17 6
= 13590 1
= 1 11012
refl 11010
law 13593
subst 13592 11010 5 11016 13594
subst 10988 5 11010 13595 1160
+ 17 8594
= 13597 1
+ 17 216
= 13599 10998
spec 8685 51 8686
spec 13600 1 13601
subst 13598 9930 10985 10996 13602
= 13590 25
refl 13576
law 13605
subst 13604 193 216 11056 13606
subst 13591 9929 10985 13603 13607
subst 13591 10985 7 11031 13608
subst 13591 7 11010 13596 13609
mp 13577 13589 13610
mp 13527 13575 13611
mp 89 1160 13612
intro 13613
gen 13614
mp 179 1160 13615
intro 13616
dne 13617
intro 13618
gen 13619
mp 182 13573 13620
intro 13621
spec 13245 1 1160
+ 283 5
= 13624 193
= 1 135
refl 25
law 13627
subst 13626 25 5 1160 13628
subst 839 5 25 13629 2320
= 13624 1
+ 51 42
s 25
s 135
= 1 13634
= 13634 1
+ 42 51
+ 5 112
+ 13638 51
= 13639 1
+ 1 10989
spec 9931 17 9933
+ 1 11007
+ 5 9446
= 13644 8
refl 13643
law 13646
subst 13645 11007 10989 11420 13647
+ 13638 1
= 13649 8683
spec 22 17 8375
spec 13650 51 13651
subst 13640 13643 13641 13648 13652
subst 13640 13641 13632 13642 13653
s 42
= 1 13639
+ 42 0
s 13657
+ 13638 0
s 13659
= 13660 193
add0 42
law 13662
refl 13658
law 13664
subst 13661 13657 42 13663 13665
addS 42 0
law 13667
subst 13640 13658 13655 13666 13668
refl 13637
law 13670
subst 13656 13637 13655 13669 13671
= 13634 193
spec 6336 1 6337
refl 13633
law 13675
subst 13673 25 42 13674 13676
subst 13636 13655 13637 13672 13677
subst 13636 13637 13632 13654 13678
subst 13635 13633 13632 13679 13676
+ 9238 5
= 13681 1
+ 51 135
= 13683 216
refl 10998
law 13685
subst 13684 25 42 13674 13686
= 13415 13396
spec 10444 17 10445
spec 13688 1 13689
subst 13682 10998 13632 13687 13690
= 13624 13
refl 169
law 13693
subst 13692 168 10989 11435 13694
subst 13631 10997 13632 13691 13695
subst 13631 13632 13633 13680 13696
subst 13625 25 5 13630 13697
mp 170 13623 13698
intro 13699
mp 13247 1160 13700
intro 13701
gen 13702
mp 107 1160 13703
intro 13704
dne 13705
intro 13706
gen 13707
gen 13708
mp 176 13622 13709
intro 13710
spec 130 1 1160
+ 113 5
= 13713 18
= 9161 113
= 6145 112
imp 13715 13716
= 6022 8
= 6021 5
imp 13718 13719
all 13720
spec 40 113 1160
spec 13721 17 13722
spec 13717 5 13723
+ 6145 17
= 13725 1
+ 1 13638
+ 133 5
= 1 13728
= 13728 1
+ 17 127
+ 13731 5
= 13732 1
+ 5 6335
spec 32 112 8701
+ 17 6145
= 13736 25
refl 8683
law 13738
subst 13737 113 6335 13399 13739
+ 13731 1
+ 17 128
= 13741 13742
spec 8332 112 8333
spec 13743 1 13744
subst 13733 8683 13734 13740 13745
subst 13733 13734 13727 13735 13746
= 13728 13
spec 8832 5 8833
refl 159
law 13750
subst 13748 135 13638 13749 13751
subst 13730 13649 13727 13747 13752
subst 13729 159 13727 13753 13751
+ 6335 5
+ 5 127
+ 13756 17
= 13757 1
+ 1 135
+ 5 133
= 13760 8
refl 13759
law 13762
subst 13761 135 13638 13749 13763
+ 13756 1
= 13765 8853
spec 22 112 8375
spec 13766 5 13767
subst 13758 13759 13727 13764 13768
= 13725 42
refl 13713
law 13771
subst 13770 113 6335 13399 13772
subst 13726 13755 13727 13769 13773
subst 13726 13727 159 13754 13774
subst 13726 159 18 1160 13775
mp 13714 13724 13776
mp 114 13712 13777
intro 13778
mp 132 1160 13779
intro 13780
gen 13781
mp 162 1160 13782
intro 13783
dne 13784
intro 13785
gen 13786
gen 13787
gen 13788
mp 167 13711 13789
intro 13790
* 364 112
+ 13792 1
= 13793 146
imp 13794 89
all 13795
imp 13796 89
* 512 127
+ 13798 1
= 13799 13792
imp 13800 89
all 13801
imp 13802 89
+ 9069 8940
+ 13792 13804
= 13805 146
spec 13801 13804 1160
+ 9094 64
+ 13798 13808
= 13809 9587
= 1 8216
refl 475
law 13812
subst 13811 475 127 1160 13813
subst 773 127 475 13814 7178
* 8216 5
+ 9094 13816
+ 13798 13817
* 8216 1
= 13818 13819
= 1 6145
refl 113
law 13822
subst 13821 113 17 1160 13823
subst 891 17 113 13824 3507
= 13818 1
+ 9069 9209
+ 8256 13827
+ 64 13828
* 475 113
* 8216 6145
= 1 13831
= 13831 1
+ 5 364
* 13834 6335
+ 17 512
* 13836 13756
= 13837 1
+ 64 9069
+ 8256 9209
+ 13839 13840
+ 9093 9094
* 127 512
+ 8275 13843
+ 13842 13844
= 13845 1
+ 9069 13840
+ 64 13847
+ 9094 13844
+ 9093 13849
= 13850 9112
+ 9094 8302
+ 8275 10429
= 13852 13853
spec 11479 8256 11480
spec 13854 9209 13855
refl 13848
law 13857
subst 13851 13847 13828 13856 13858
+ 13842 1
+ 9093 10429
= 13860 13861
spec 9229 9069 9230
spec 13862 13840 13863
subst 13846 13848 13829 13859 13864
* 5 6335
* 364 6335
+ 13866 13867
* 17 13756
* 512 13756
+ 13869 13870
= 13871 1
+ 13839 13867
+ 13842 13870
= 13874 13860
= 13870 1
+ 8591 13792
+ 8913 13798
= 13878 1
+ 8256 13792
+ 8275 13798
= 13881 8302
spec 8920 112 8921
refl 13880
law 13884
subst 13882 13792 9209 13883 13885
+ 1 13798
= 13878 13887
refl 13877
law 13889
subst 13888 8591 8256 8922 13890
subst 13879 13880 13840 13886 13891
* 512 8
+ 8913 8919
= 13893 13894
* 519 8
* 519 5
+ 13897 11623
= 13896 13898
all 13899
spec 74 364 1160
spec 13900 1 13901
spec 13895 112 13902
subst 13876 13877 13840 13892 13903
refl 13873
law 13905
subst 13875 13867 13840 13904 13906
+ 1 13870
= 13871 13908
= 13869 1
+ 59 9069
+ 69 9094
= 13912 11299
refl 13911
law 13914
subst 13913 59 64 10489 13915
spec 8443 1 8444
spec 72 112 13917
subst 13910 13911 13839 13916 13918
refl 13868
law 13920
subst 13909 13866 13839 13919 13921
subst 13872 13873 13841 13907 13922
* 13836 1
+ 70 8919
= 13924 13925
* 135 1
+ 238 59
= 13927 13928
all 13929
spec 80 5 1160
spec 13930 364 13931
spec 13926 6335 13932
subst 13838 13868 13841 13923 13933
subst 13838 13841 13829 13865 13934
* 13834 113
* 13836 6145
= 13937 13924
refl 13936
law 13939
subst 13938 113 6335 13399 13940
* 1 6145
= 13831 13942
spec 8537 5 8538
refl 13830
law 13945
subst 13943 475 13834 13944 13946
subst 13833 13936 13835 13941 13947
subst 13833 13835 13829 13935 13948
subst 13832 13830 13829 13949 13946
+ 8256 9069
+ 64 13951
+ 9209 13952
+ 8275 9094
+ 9093 13954
+ 13843 13955
= 13956 1
+ 9209 13951
+ 64 13958
+ 13843 13954
+ 9093 13960
= 13961 9112
= 13960 1
+ 9209 9069
+ 8256 13964
+ 13843 9094
+ 8275 13966
= 13967 8302
+ 13843 1
+ 1 13843
= 13969 13970
spec 15 9209 1160
spec 13971 9069 13972
refl 13965
law 13974
subst 13968 13964 13827 13973 13975
+ 13843 8302
+ 8275 13969
= 13977 13978
* 364 519
+ 13980 8
+ 13980 1
+ 5 13982
= 13981 13983
all 13984
spec 34 9209 1160
spec 13985 8256 13986
spec 13979 9069 13987
subst 13963 13965 13828 13976 13988
refl 13959
law 13990
subst 13962 13958 13828 13989 13991
+ 13843 9112
+ 9093 13969
= 13993 13994
spec 13985 64 13986
spec 13995 13951 13996
subst 13957 13959 13829 13992 13997
* 475 1
+ 9069 13999
+ 9209 14000
+ 13843 13817
= 14002 13969
= 13817 1
+ 64 8256
+ 9069 14005
+ 9093 8275
+ 9094 14007
= 14008 1
+ 9069 8256
+ 64 14010
+ 9094 8275
+ 9093 14012
= 14013 9112
spec 11300 8256 11301
refl 14011
law 14016
subst 14014 14010 13951 14015 14017
+ 9094 9112
= 14019 13861
spec 11479 64 11480
spec 14020 8256 14021
subst 14009 14011 13952 14018 14022
= 13817 10429
= 13816 1
* 13834 1
* 13836 5
= 14027 1
+ 59 8591
+ 69 8913
= 14030 1
+ 64 8591
+ 9093 8913
= 14033 9112
refl 14032
law 14035
subst 14034 8591 8256 8922 14036
= 14030 8926
refl 14029
law 14039
subst 14038 59 64 10489 14040
subst 14031 14032 14005 14037 14041
spec 13926 1 13932
subst 14028 14029 14005 14042 14043
= 13816 64
refl 13999
law 14046
subst 14045 475 13834 13944 14047
subst 14025 14026 14005 14044 14048
refl 14000
law 14050
subst 14024 13999 14005 14049 14051
subst 14004 14006 13952 14023 14052
refl 14001
law 14054
subst 14003 14000 13952 14053 14055
+ 1 13817
= 13818 14057
+ 13792 14000
refl 14059
law 14060
subst 14058 13792 9209 13883 14061
subst 13826 14001 13953 14056 14062
subst 13826 13953 13829 13998 14063
subst 13826 13829 13830 13950 14064
subst 13820 113 17 13825 14065
subst 13810 475 127 13815 14066
mp 13806 13807 14067
intro 14068
mp 13803 1160 14069
intro 14070
gen 14071
mp 116 1160 14072
intro 14073
dne 14074
mp 13797 1160 14075
intro 14076
gen 14077
mp 131 1160 14078
intro 14079
dne 14080
intro 14081
intro 14082
gen 14083
gen 14084
gen 14085
gen 14086
mp 158 13791 14087
intro 14088
+ 364 112
+ 14090 1
= 14091 133
imp 14092 89
all 14093
imp 14094 89
+ 512 127
+ 14096 1
= 14097 14090
imp 14098 89
all 14099
imp 14100 89
+ 14090 8
= 14102 133
spec 14099 8 1160
+ 14096 18
= 14105 6335
+ 8216 1
= 14105 14107
= 14105 1
+ 112 364
+ 5 14110
+ 1 14111
+ 475 113
+ 8216 6145
= 1 14114
= 14114 1
+ 13834 6335
+ 13836 13756
= 14118 1
+ 1 14110
+ 5 14120
spec 32 14110 8701
+ 364 6335
+ 5 14123
+ 512 13756
+ 17 14125
= 14126 25
= 14125 1
+ 1 14090
+ 5 14096
= 14130 8
spec 8537 112 8538
refl 14129
law 14133
subst 14131 14090 14110 14132 14134
+ 512 8
+ 5 3912
= 14136 14137
+ 519 8
+ 5 3917
= 14139 14140
all 14141
spec 34 364 1160
spec 14142 1 14143
spec 14138 112 14144
subst 14128 14129 14120 14135 14145
refl 14124
law 14147
subst 14127 14123 14120 14146 14148
+ 13836 1
+ 17 3912
= 14150 14151
spec 8332 364 8333
spec 14152 6335 14153
subst 14119 14124 14121 14149 14154
subst 14119 14121 14112 14122 14155
+ 13834 113
+ 13836 6145
= 14158 14150
refl 14157
law 14160
subst 14159 113 6335 13399 14161
+ 1 6145
= 14114 14163
refl 14113
law 14165
subst 14164 475 13834 13944 14166
subst 14116 14157 14117 14162 14167
subst 14116 14117 14112 14156 14168
subst 14115 14113 14112 14169 14166
+ 14110 13
+ 127 512
+ 14172 8384
= 14173 1
+ 1 13834
+ 112 14175
+ 5 13836
+ 127 14177
= 14178 1
+ 112 13834
+ 1 14180
+ 127 13836
+ 5 14182
= 14183 8
+ 127 25
= 14185 13742
spec 8844 5 8845
spec 14186 364 14187
refl 14181
law 14189
subst 14184 14180 14111 14188 14190
spec 8854 13834 8855
subst 14179 14181 14112 14191 14192
+ 364 13
+ 112 14194
+ 512 8384
+ 127 14196
= 14197 128
= 14196 1
+ 1 475
+ 5 8216
= 14201 8
refl 14200
law 14203
subst 14202 475 13834 13944 14204
spec 14138 5 14144
subst 14199 14200 14175 14205 14206
refl 14195
law 14208
subst 14198 14194 14175 14207 14209
+ 14172 1
+ 127 3912
= 14211 14212
+ 475 1
= 14214 8841
all 14215
spec 23 112 1160
spec 14216 364 14217
spec 14213 13 14218
subst 14174 14195 14176 14210 14219
subst 14174 14176 14112 14193 14220
+ 14110 8
+ 14172 18
= 14223 14211
refl 14222
law 14225
subst 14224 8 13 8643 14226
+ 1 18
= 14105 14228
refl 14102
law 14230
subst 14229 14090 14110 14132 14231
subst 14109 14222 14171 14227 14232
subst 14109 14171 14112 14221 14233
subst 14109 14112 14113 14170 14234
subst 14108 113 17 13825 14235
subst 14106 475 127 13815 14236
mp 14103 14104 14237
intro 14238
mp 14101 1160 14239
intro 14240
gen 14241
mp 116 1160 14242
intro 14243
dne 14244
mp 14095 1160 14245
intro 14246
gen 14247
mp 131 1160 14248
intro 14249
dne 14250
intro 14251
intro 14252
gen 14253
gen 14254
gen 14255
gen 14256
mp 145 14089 14257
intro 14258
= 8852 17
spec 13159 8 1160
+ 364 18
= 14262 1
= 14262 13
= 1 6021
subst 14265 6145 112 1160 6152
subst 971 112 6145 14266 3536
+ 1 13756
+ 6021 5
= 1 14269
= 14269 1
+ 6332 5
= 14272 1
+ 5 7209
spec 32 127 8701
+ 17 475
= 14276 25
spec 8608 1 8609
refl 8853
law 14279
subst 14277 128 7209 14278 14280
+ 6332 1
+ 17 1372
= 14282 14283
spec 8332 127 8333
spec 14284 1 14285
subst 14273 8853 14274 14281 14286
subst 14273 14274 14268 14275 14287
= 14269 13
spec 8608 5 8609
refl 9161
law 14291
subst 14289 6145 13756 14290 14292
subst 14271 13765 14268 14288 14293
subst 14270 9161 14268 14294 14292
+ 127 13
+ 364 8384
= 14297 1
+ 5 6021
= 14299 8
refl 14163
law 14301
subst 14300 6145 13756 14290 14302
all 14138
spec 34 127 1160
spec 14304 1 14305
spec 8843 5 14306
subst 14298 14163 14268 14303 14307
= 14262 1372
refl 8852
law 14310
subst 14309 8 13 8643 14311
subst 14263 14296 14268 14308 14312
subst 14263 14268 9161 14295 14313
subst 14264 6145 112 14267 14314
subst 14263 113 17 13825 14315
mp 14260 14261 14316
intro 14317
mp 13161 1160 14318
intro 14319
gen 14320
mp 116 1160 14321
intro 14322
dne 14323
mp 7888 1160 14324
intro 14325
gen 14326
mp 116 1160 14327
intro 14328
dne 14329
intro 14330
intro 14331
gen 14332
gen 14333
gen 14334
mp 126 14259 14335
intro 14336
= 11010 1
spec 106 0 1160
= 11012 1
subst 14340 5 1 1160 11016
mp 14338 14339 14341
intro 14342
intro 14343
gen 14344
gen 14345
mp 111 14337 14346
intro 14347
= 11037 193
spec 100 51 1160
= 1 6
subst 14351 193 216 11056 13552
subst 11041 216 193 14352 11039
mp 14349 14350 14353
intro 14354
gen 14355
mp 103 14348 14356
intro 14357
spec 95 1 1160
spec 3 1 1160
mp 3 14359 14360
intro 14361
gen 14362
mp 98 14358 14363
intro 14364
= 11042 1
spec 90 0 1160
mp 14366 14367 11046
intro 14368
gen 14369
mp 93 14365 14370
intro 14371
* 69 193
* 5 193
* 17 14374
= 14373 14375
imp 84 14376
all 14377
* 59 0
* 1 0
* 5 14380
= 14379 14381
ind 84
* 69 0
= 14384 1
* 5 0
* 17 0
= 14387 70
= 1 14386
mul0 1
law 14390
refl 14380
law 14392
subst 14389 14380 0 14391 14393
refl 14386
law 14395
subst 14388 0 14380 14394 14396
= 1 14387
mul0 5
law 14399
subst 14398 14386 0 14400 14396
subst 3471 14386 14381 14397 14401
mul0 59
law 14403
subst 14385 0 14381 14402 14404
mp 14382 14383 14405
* 348 6
= 14407 1
+ 82 69
* 348 5
+ 14410 348
= 14411 1
+ 83 69
+ 11730 348
= 14414 1
+ 59 5
* 17 14416
+ 69 17
* 112 14418
= 14419 238
* 17 6
= 1 14421
mulS 5 1
law 14423
refl 14374
law 14425
subst 14422 14374 14416 14424 14426
refl 14417
law 14428
subst 14420 14416 14374 14427 14429
= 1 14419
+ 69 1
* 112 14432
+ 11730 238
= 14433 14434
spec 9297 59 9298
spec 14435 5 14436
subst 14431 14417 14413 14437 14429
subst 14415 14417 14375 14430 14438
= 14411 10794
refl 14409
law 14441
subst 14440 82 83 1160 14442
subst 14412 14413 14375 14439 14443
mulS 69 1
law 14445
subst 14408 14409 14375 14444 14446
intro 14447
gen 14448
mp 14378 14406 14449
gen 14450
gen 14451
mp 87 14372 14452
intro 14453
+ 112 17
* 14455 5
= 14456 1
* 1 18
* 5 14455
= 14459 1
+ 10397 64
+ 9069 9093
= 14462 1
+ 70 64
+ 148 9093
+ 148 1
= 14465 14466
spec 66 1 1160
spec 65 5 14468
refl 14464
law 14470
subst 14467 64 59 14469 14471
+ 1 9093
= 14462 14473
spec 65 17 14468
refl 14461
law 14476
subst 14474 10397 70 14475 14477
subst 14463 14464 77 14472 14478
* 5 113
+ 9069 59
= 14480 14481
spec 73 17 8480
spec 14482 5 14483
subst 14460 14461 77 14479 14484
* 14455 1
* 1 14455
= 14486 14487
spec 66 18 1160
spec 14488 1 14489
subst 14457 14458 77 14485 14490
gen 14491
gen 14492
gen 14493
mp 81 14454 14494
intro 14495
* 17 13576
* 17 193
+ 69 14498
= 14497 14499
imp 72 14500
all 14501
* 5 11042
+ 59 14386
= 14503 14504
ind 72
* 17 11010
= 14507 1
= 69 1
+ 59 0
+ 69 0
= 14511 14432
refl 14510
law 14513
subst 14512 0 14386 14401 14514
= 1 14511
add0 59
law 14517
subst 14516 14510 59 14518 14514
subst 14509 14510 14504 14515 14519
= 14507 70
refl 14503
law 14522
subst 14521 11042 1 11046 14523
subst 14508 59 14504 14520 14524
mp 14505 14506 14525
* 112 13590
= 14527 1
* 17 9
s 18
* 112 14530
= 14531 1
+ 68 17
* 112 18
+ 14534 112
= 14535 1
+ 71 17
+ 348 148
+ 14538 112
= 14539 1
+ 70 17
+ 69 14541
+ 148 112
+ 348 14543
+ 348 1
= 14544 14545
* 112 6
= 1 14547
mulS 17 1
law 14549
refl 14498
law 14551
subst 14548 14498 14541 14550 14552
refl 14542
law 14554
subst 14546 14541 14498 14553 14555
+ 14538 1
+ 348 14466
= 14557 14558
+ 9064 5
+ 14560 1
+ 9064 8
= 14561 14562
all 14563
spec 23 69 1160
spec 14564 70 14565
spec 14559 17 14566
subst 14540 14542 14499 14556 14567
= 14535 6335
refl 14533
law 14570
subst 14569 68 71 1160 14571
subst 14536 14537 14499 14568 14572
mulS 17 8
law 14574
subst 14532 14533 14499 14573 14575
= 14527 238
addS 5 1
law 14578
refl 14497
law 14580
subst 14577 13576 9 14579 14581
subst 14528 14529 14499 14576 14582
intro 14583
gen 14584
mp 14502 14526 14585
gen 14586
gen 14587
mp 75 14496 14588
intro 14589
= 14374 12595
imp 65 14591
all 14592
= 14380 48
ind 65
= 14386 1
* 0 5
= 1 14597
spec 49 1 1160
refl 48
law 14600
subst 14598 48 0 14599 14601
subst 14596 0 48 14602 14391
mp 14594 14595 14603
= 14421 1
= 14418 1
+ 64 5
* 6 17
= 1 14608
spec 62 1 1160
spec 61 5 14610
refl 12595
law 14612
subst 14609 12595 14607 14611 14613
= 14418 42
refl 14416
law 14616
subst 14615 59 64 1160 14617
subst 14606 14607 12595 14614 14618
subst 14605 14416 12595 14619 14424
intro 14620
gen 14621
mp 14593 14604 14622
gen 14623
mp 67 14590 14624
intro 14625
* 6 193
+ 14374 193
= 14627 14628
imp 61 14629
all 14630
+ 14380 0
= 12714 14632
ind 61
= 12718 1
+ 14386 0
= 1 14636
add0 14380
law 14638
refl 14632
law 14640
subst 14637 14632 14380 14639 14641
subst 3471 14380 14632 14642 14394
subst 14635 0 14632 14643 12722
mp 14633 14634 14644
* 168 6
= 14646 1
+ 11264 168
= 14648 1
+ 60 6
+ 69 5
+ 14651 168
= 14652 1
+ 60 5
s 14654
+ 14651 17
s 14656
= 14657 1
+ 14416 1
s 14659
+ 14418 5
s 14661
= 14662 1
+ 14416 193
+ 14418 6
= 14665 13578
refl 14664
law 14667
subst 14666 14416 14374 14427 14668
= 1 14665
addS 14416 1
law 14671
subst 14670 14664 14660 14672 14668
subst 14663 14664 14628 14669 14673
= 14657 193
+ 14651 1
+ 14432 5
= 14676 14677
+ 445 1
+ 14545 5
= 14679 14680
all 14681
spec 29 59 1160
spec 14682 1 14683
spec 14678 5 14684
refl 14655
law 14686
subst 14675 14654 14659 14685 14687
subst 14658 14660 14628 14674 14688
addS 60 5
law 14690
subst 14653 14655 14628 14689 14691
= 14648 13582
subst 14693 58 60 1160 12846
subst 14649 14650 14628 14692 14694
mulS 6 1
law 14696
subst 14647 12844 14628 14695 14697
intro 14698
gen 14699
mp 14631 14645 14700
gen 14701
mp 63 14626 14702
intro 14703
* 51 193
= 14705 193
imp 56 14706
all 14707
* 51 0
= 14709 0
ind 56
mul0 51
law 14712
mp 14710 14711 14713
* 51 6
= 14715 1
+ 55 51
+ 8902 51
= 14718 1
+ 55 0
s 14720
+ 8902 0
s 14722
= 14723 1
s 55
s 8902
= 14726 193
refl 14725
law 14728
subst 14727 55 1 1160 14729
= 14723 193
add0 55
law 14732
refl 14721
law 14734
subst 14731 14720 55 14733 14735
subst 14724 14725 193 14730 14736
addS 55 0
law 14738
subst 14719 14721 193 14737 14739
mulS 51 1
law 14741
subst 14716 14717 193 14740 14742
intro 14743
gen 14744
mp 14708 14714 14745
mp 57 14704 14746
intro 14747
= 8426 1
+ 14380 1
+ 14386 5
= 14751 1
= 14751 13
refl 14750
law 14754
subst 14753 14380 0 14391 14755
subst 14752 2 1 14360 14756
mulS 1 0
law 14758
subst 14749 14750 1 14757 14759
gen 14760
mp 54 14748 14761
intro 14762
* 0 193
= 14764 0
imp 49 14765
all 14766
* 0 0
= 14768 0
ind 49
mul0 0
law 14771
mp 14769 14770 14772
* 0 6
= 14774 1
+ 48 0
+ 14597 0
= 14777 1
add0 48
law 14779
subst 14778 48 0 1160 14780
mulS 0 1
law 14782
subst 14775 14776 0 14781 14783
intro 14784
gen 14785
mp 14767 14773 14786
mp 50 14763 14787
intro 14788
= 113 25
imp 14790 2949
= 128 8
imp 14792 2973
all 14793
spec 40 17 1160
spec 14794 5 14795
spec 14791 1 14796
= 135 1
= 13638 1
spec 14 5 11038
subst 14799 13 8 14800 1160
subst 14798 42 8 14801 13674
mp 36 14797 14802
intro 14803
gen 14804
gen 14805
gen 14806
mp 47 14789 14807
intro 14808
+ 17 193
= 14810 13576
imp 14811 37
imp 38 14812
all 14813
= 11010 11042
imp 14815 104
ind 38
subst 14340 11042 1 11046 1160
subst 2297 11010 1 14818 13595
intro 14819
mp 14816 14817 14820
= 13633 9
inj 25 8
law 14823
+ 112 6
= 14825 1
subst 14826 13576 9 14579 1160
= 1 14825
addS 17 1
law 14829
refl 14810
law 14831
subst 14828 14810 13633 14830 14832
subst 13636 14810 9 14827 14833
mp 14822 14824 14834
mp 36 1160 14835
intro 14836
intro 14837
gen 14838
mp 14814 14821 14839
gen 14840
gen 14841
mp 41 14809 14842
intro 14843
+ 112 18
= 14845 1
+ 14455 5
= 14847 1
+ 8384 1
+ 17 112
+ 14850 1
= 14851 9139
spec 8332 17 8333
spec 14852 1 14853
= 14847 13
spec 6336 5 6337
refl 19
law 14857
subst 14855 18 8384 14856 14858
subst 14848 14849 31 14854 14859
= 1 14847
+ 14455 1
= 14862 9138
spec 9163 5 9164
spec 14863 1 14864
subst 14861 19 20 14865 14858
subst 14846 19 31 14860 14866
gen 14867
gen 14868
gen 14869
mp 35 14844 14870
intro 14871
+ 17 13
+ 135 17
= 1 14874
spec 9163 1 9164
spec 8331 5 14876
refl 26
law 14878
subst 14875 26 14873 14877 14879
= 14845 113
refl 20
law 14882
subst 14881 8 13 8643 14883
subst 14846 14873 26 14880 14884
subst 14848 20 26 14885 14865
gen 14886
gen 14887
gen 14888
mp 30 14872 14889
intro 14890
+ 18 193
+ 17 13576
= 14892 14893
imp 21 14894
all 14895
+ 8 0
+ 5 11042
= 14897 14898
ind 21
+ 18 0
= 14901 1
= 18 25
= 1 11010
refl 11042
law 14905
subst 14904 11042 1 11046 14906
refl 8
law 14908
subst 14903 1 11042 14907 14909
add0 8
law 14911
subst 14902 8 14898 14910 14912
mp 14899 14900 14913
+ 14455 6
= 14915 1
s 19
s 14847
= 14918 1
s 20
s 14845
= 14921 1
+ 17 9
+ 112 14530
= 14924 113
= 1 13590
subst 14926 13576 9 14579 13606
refl 14923
law 14928
subst 14925 9 13576 14927 14929
= 1 14924
addS 17 8
law 14932
subst 14931 14923 14920 14933 14929
subst 14922 14923 14893 14930 14934
= 14918 193
refl 14917
law 14937
subst 14936 19 20 1160 14938
subst 14919 14920 14893 14935 14939
addS 18 1
law 14941
subst 14916 14917 14893 14940 14942
intro 14943
gen 14944
mp 14896 14914 14945
gen 14946
gen 14947
mp 24 14891 14948
intro 14949
= 13576 10980
imp 14 14951
all 14952
= 11042 2
ind 14
+ 0 5
= 1 14956
refl 2
law 14958
subst 14957 2 1 14360 14959
subst 14338 1 2 14960 11046
mp 14954 14955 14961
= 14530 1
s 13
= 1 10983
spec 11 1 1160
spec 10 5 14966
subst 14965 10980 14964 14967 11058
= 14530 193
refl 9
law 14970
subst 14969 8 13 1160 14971
subst 14963 14964 10980 14968 14972
subst 13591 9 10980 14973 14579
intro 14974
gen 14975
mp 14953 14962 14976
gen 14977
mp 16 14950 14978
intro 14979
+ 6 193
s 13576
= 14981 14982
imp 10 14983
all 14984
+ 193 0
= 14986 11043
ind 10
+ 6 0
= 14989 1
subst 13529 1 11042 14907 13552
add0 193
law 14992
subst 14990 193 11043 14991 14993
mp 14987 14988 14994
+ 168 6
= 14996 1
s 7
s 10986
= 14999 1
s 9
s 14530
= 15002 193
refl 15001
law 15004
subst 15003 9 13576 14927 15005
= 14999 193
refl 14998
law 15008
subst 15007 7 9 1160 15009
subst 15000 15001 14982 15006 15010
addS 6 1
law 15012
subst 14997 14998 14982 15011 15013
intro 15014
gen 15015
mp 14985 14995 15016
gen 15017
mp 12 14980 15018
intro 15019
+ 0 193
= 15021 193
imp 3 15022
all 15023
+ 0 0
= 15025 0
ind 3
add0 0
law 15028
mp 15026 15027 15029
+ 0 6
= 15031 1
s 2
s 14956
= 15034 193
refl 15033
law 15036
subst 15035 2 1 1160 15037
addS 0 1
law 15039
subst 15032 15033 193 15038 15040
intro 15041
gen 15042
mp 15024 15030 15043
mp 4 15020 15044"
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
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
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
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 4 result9 bodyOk))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n1) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n0) → False)) → False))))) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n4) + n7) = n1) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n5) * n3))) + n6)) → False)) → False) → False)) → False) → (n4 = n5)))))))) → ((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n3) → False)) → False))))) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n2) → False)) → False) → (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → (n5 = n6)))))))) → (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n3) → False)) → False) → ((((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n2) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n5) * n1))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False) → ((∀ n5 : Nat, ((((Nat.succ n2) + n5) = n3) → False)) → False)))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n3) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n2) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n5) * n1))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((∀ n4 : Nat, (((n3 + n4) = n2) → False)) → False)))))) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n1)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (∃ n6 : Nat, (((Nat.succ n5) + n6) = n0)))))) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n4) + n7) = n1)) → ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n5) * n3))) + n6)))) → (n4 = n5)))))))) → (∃ n4 : Nat, ((n1 + n4) = n0)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → (∃ n7 : Nat, (((Nat.succ n6) + n7) = n3)))))) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n2)) → ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n7)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → (n5 = n6)))))))) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n3)) → (((∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n2)) ∧ ((∃ n6 : Nat, (((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n5) * n1))) + n4)))))) → False) → (∃ n5 : Nat, (((Nat.succ n2) + n5) = n3))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n3)) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n2)) ∧ ((∃ n6 : Nat, (((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n5) * n1))) + n4)))))))) → (∃ n4 : Nat, ((n3 + n4) = n2)))))))))) :=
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
