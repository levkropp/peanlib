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
+ 5 2
= 82 0
imp 83 10
all 84
imp 85 10
v n5
= 3 87
imp 88 10
all 89
imp 90 10
z
s 92
+ 93 2
* 93 26
s 95
= 94 96
imp 97 10
all 98
imp 99 10
* 2 96
+ 101 92
= 33 102
imp 103 10
all 104
imp 105 10
imp 106 10
imp 100 107
imp 108 10
* 5 26
s 110
= 25 111
imp 112 10
all 113
imp 114 10
* 2 111
+ 116 14
= 33 117
imp 118 10
all 119
imp 120 10
imp 121 10
imp 115 122
imp 123 10
* 1 26
s 125
= 32 126
imp 127 10
all 128
imp 129 10
* 2 126
+ 131 6
= 33 132
imp 133 10
all 134
imp 135 10
imp 136 10
imp 130 137
imp 138 10
= 25 33
imp 140 10
all 141
imp 142 10
* 24 40
s 144
= 32 145
imp 146 10
all 147
imp 148 10
v n9
* 2 145
+ 151 6
= 150 152
imp 153 10
all 154
imp 155 10
imp 156 10
imp 149 157
imp 158 10
s 31
+ 160 2
s 24
* 162 40
s 163
= 161 164
imp 165 10
all 166
imp 167 10
* 2 164
+ 169 31
= 150 170
imp 171 10
all 172
imp 173 10
imp 174 10
imp 168 175
imp 176 10
imp 159 177
imp 143 178
all 179
all 180
= 25 6
imp 182 10
all 183
imp 184 10
imp 181 185
imp 139 186
imp 124 187
imp 109 188
imp 91 189
imp 86 190
all 191
all 192
all 193
all 194
all 195
all 196
all 197
imp 198 10
imp 81 199
imp 200 10"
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
= 562 112
imp 717 89
all 718
imp 719 89
= 665 364
imp 721 89
all 722
imp 723 89
* 51 512
s 725
= 216 726
imp 727 89
all 728
imp 729 89
* 1 726
+ 731 0
= 519 732
imp 733 89
all 734
imp 735 89
imp 736 89
imp 730 737
imp 738 89
* 561 512
s 740
= 169 741
imp 742 89
all 743
imp 744 89
* 1 741
+ 746 17
= 519 747
imp 748 89
all 749
imp 750 89
imp 751 89
imp 745 752
imp 753 89
* 283 512
s 755
= 7 756
imp 757 89
all 758
imp 759 89
* 1 756
+ 761 5
= 519 762
imp 763 89
all 764
imp 765 89
imp 766 89
imp 760 767
imp 768 89
= 169 519
imp 770 89
all 771
imp 772 89
* 168 690
s 774
= 7 775
imp 776 89
all 777
imp 778 89
v n9
* 1 775
+ 781 5
= 780 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 779 787
imp 788 89
s 6
+ 790 1
s 168
* 792 690
s 793
= 791 794
imp 795 89
all 796
imp 797 89
* 1 794
+ 799 6
= 780 800
imp 801 89
all 802
imp 803 89
imp 804 89
imp 798 805
imp 806 89
imp 789 807
imp 773 808
all 809
all 810
imp 811 186
imp 769 812
imp 754 813
imp 739 814
imp 724 815
imp 720 816
all 817
all 818
all 819
all 820
all 821
all 822
all 823
hyp
mp 716 825 825
mp 824 826 825
intro 827
intro 828
= 8 512
imp 830 89
all 831
imp 832 89
* 6 519
s 834
= 7 835
imp 836 89
all 837
imp 838 89
* 1 835
+ 840 5
= 690 841
imp 842 89
all 843
imp 844 89
imp 845 89
imp 839 846
imp 847 89
imp 833 848
all 849
= 1 17
= 562 741
imp 852 89
all 853
imp 854 89
+ 746 127
= 519 856
imp 857 89
all 858
imp 859 89
imp 860 89
imp 855 861
imp 862 89
* 563 519
s 864
= 665 865
imp 866 89
all 867
imp 868 89
* 1 865
+ 870 112
= 690 871
imp 872 89
all 873
imp 874 89
imp 875 89
imp 869 876
imp 877 89
= 7 865
imp 879 89
all 880
imp 881 89
+ 870 5
= 690 883
imp 884 89
all 885
imp 886 89
imp 887 89
imp 882 888
imp 889 89
= 17 1
imp 890 891
imp 878 892
s 512
* 894 690
s 895
= 169 896
imp 897 89
all 898
imp 899 89
* 1 896
+ 901 17
= 780 902
imp 903 89
all 904
imp 905 89
imp 906 89
imp 900 907
imp 908 89
= 7 896
imp 910 89
all 911
imp 912 89
+ 901 5
= 780 914
imp 915 89
all 916
imp 917 89
imp 918 89
imp 913 919
imp 920 89
imp 921 104
imp 909 922
all 923
* 283 780
s 925
= 169 926
imp 927 89
all 928
imp 929 89
v n10
* 1 926
+ 932 17
= 931 933
imp 934 89
all 935
imp 936 89
imp 937 89
imp 930 938
imp 939 89
= 7 926
imp 941 89
all 942
imp 943 89
+ 932 5
= 931 945
imp 946 89
all 947
imp 948 89
imp 949 89
imp 944 950
imp 951 89
imp 952 104
imp 940 953
all 954
all 955
v n11
= 957 462
imp 958 89
all 959
imp 960 89
imp 961 89
imp 460 962
imp 963 89
= 957 617
imp 965 89
all 966
imp 967 89
imp 968 89
imp 616 969
imp 970 89
imp 971 104
imp 964 972
all 973
all 974
all 975
spec 630 512 825
spec 976 364 977
spec 956 112 978
spec 924 5 979
spec 893 112 980
mp 754 981 825
= 128 364
imp 983 89
all 984
imp 985 89
spec 849 112 825
= 562 364
imp 988 89
all 989
imp 990 89
= 128 561
imp 992 89
all 993
imp 994 89
+ 364 1
= 996 563
imp 997 89
all 998
imp 999 89
+ 563 1
= 1001 5
imp 1002 89
all 1003
imp 1004 89
= 996 5
imp 1006 89
all 1007
imp 1008 89
imp 1005 1009
imp 1000 1010
+ 512 1
= 1012 17
imp 1013 89
all 1014
imp 1015 89
= 1012 5
imp 1017 89
all 1018
imp 1019 89
imp 108 1020
imp 1016 1021
all 1022
spec 125 112 825
spec 1023 283 1024
spec 1011 127 1025
spec 102 112 825
mp 995 1026 1027
= 113 364
imp 1029 89
all 1030
imp 1031 89
= 1001 127
imp 1033 89
all 1034
imp 1035 89
imp 635 1005
imp 1036 1037
+ 894 1
= 1039 17
imp 1040 89
all 1041
imp 1042 89
= 1039 5
imp 1044 89
all 1045
imp 1046 89
imp 108 1047
imp 1043 1048
all 1049
spec 125 283 825
spec 1050 17 1051
spec 1038 127 1052
mp 720 1053 825
= 113 283
imp 1055 89
all 1056
imp 1057 89
= 562 5
imp 1059 89
all 1060
imp 1061 89
imp 1062 635
imp 995 1063
= 996 17
imp 1065 89
all 1066
imp 1067 89
imp 108 1009
imp 1068 1069
all 1070
spec 125 17 825
spec 1071 168 1072
spec 1064 127 1073
spec 102 17 825
mp 1058 1074 1075
mp 724 1076 825
mp 1032 1054 1077
mp 991 1028 1078
mp 986 987 1079
mp 863 982 1080
refl 5
law 1082
subst 851 5 112 1081 1083
= 1 5
= 665 756
imp 1086 89
all 1087
imp 1088 89
+ 761 112
= 519 1090
imp 1091 89
all 1092
imp 1093 89
imp 1094 89
imp 1089 1095
imp 1096 89
* 561 519
s 1098
= 169 1099
imp 1100 89
all 1101
imp 1102 89
* 1 1099
+ 1104 17
= 690 1105
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
imp 1103 1110
imp 1111 89
= 7 1099
imp 1113 89
all 1114
imp 1115 89
+ 1104 5
= 690 1117
imp 1118 89
all 1119
imp 1120 89
imp 1121 89
imp 1116 1122
imp 1123 89
imp 1124 104
imp 1112 1125
* 563 690
s 1127
= 169 1128
imp 1129 89
all 1130
imp 1131 89
* 1 1128
+ 1133 17
= 780 1134
imp 1135 89
all 1136
imp 1137 89
imp 1138 89
imp 1132 1139
imp 1140 89
= 7 1128
imp 1142 89
all 1143
imp 1144 89
+ 1133 5
= 780 1146
imp 1147 89
all 1148
imp 1149 89
imp 1150 89
imp 1145 1151
imp 1152 89
imp 1153 104
imp 1141 1154
all 1155
spec 956 17 978
spec 1156 1 1157
spec 1126 17 1158
mp 769 1159 825
spec 849 17 825
mp 1032 1161 1077
mp 1097 1160 1162
refl 1
law 1164
subst 1085 1 17 1163 1165
subst 1005 17 1 1166 825
subst 379 112 5 1084 1167
intro 1168
= 7 512
imp 1170 89
all 1171
imp 1172 89
* 790 519
s 1174
= 791 1175
imp 1176 89
all 1177
imp 1178 89
* 1 1175
+ 1180 6
= 690 1181
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
imp 1179 1186
imp 1187 89
imp 1173 1188
imp 849 1189
all 1190
= 2 364
imp 1192 89
all 1193
imp 1194 89
imp 1195 739
ind 849
intro 825
mp 1196 1197 1198
= 169 690
imp 1200 89
all 1201
imp 1202 89
* 168 780
s 1204
= 7 1205
imp 1206 89
all 1207
imp 1208 89
* 1 1205
+ 1210 5
= 931 1211
imp 1212 89
all 1213
imp 1214 89
imp 1215 89
imp 1209 1216
imp 1217 89
* 792 780
s 1219
= 791 1220
imp 1221 89
all 1222
imp 1223 89
* 1 1220
+ 1225 6
= 931 1226
imp 1227 89
all 1228
imp 1229 89
imp 1230 89
imp 1224 1231
imp 1232 89
imp 1218 1233
imp 1203 1234
all 1235
spec 1236 1 825
spec 809 1 1237
mp 1173 1238 825
= 25 168
imp 1240 89
all 1241
imp 1242 89
imp 186 108
imp 1243 1244
spec 125 1 825
spec 124 193 1246
spec 1245 364 1247
spec 102 1 825
mp 102 1248 1249
mp 1173 1250 825
mp 833 825 1251
mp 848 1239 1252
intro 1253
intro 1254
gen 1255
mp 1191 1199 1256
mp 850 1169 1257
intro 1258
intro 1259
intro 1260
intro 1261
intro 1262
intro 1263
gen 1264
gen 1265
gen 1266
gen 1267
gen 1268
gen 1269
gen 1270
mp 824 829 1271
intro 1272
imp 363 268
imp 229 1274
all 1275
+ 364 17
+ 1277 1
= 1278 5
imp 1279 89
all 1280
imp 1281 89
imp 1282 89
imp 1276 1283
imp 1284 89
imp 1285 89
imp 229 1286
imp 1287 89
imp 1288 89
all 1289
+ 512 112
+ 1291 1
= 1292 5
imp 1293 89
all 1294
imp 1295 89
imp 1296 89
imp 271 1297
imp 1298 89
imp 1299 89
imp 229 1300
imp 1301 89
imp 1302 89
all 1303
imp 1304 89
spec 281 113 825
spec 1305 5 1306
* 563 5
s 1308
= 562 1309
imp 1310 89
all 1311
imp 1312 89
* 1 1309
+ 1314 127
= 17 1315
imp 1316 89
all 1317
imp 1318 89
imp 1319 89
imp 1313 1320
imp 1321 89
imp 789 325
imp 773 1323
all 1324
all 1325
imp 1326 89
imp 1322 1327
imp 1328 89
imp 1329 89
all 1330
imp 1331 89
imp 1332 89
all 1333
imp 1334 89
imp 699 650
imp 683 1336
all 1337
all 1338
imp 1339 89
all 1340
= 8 364
imp 1342 89
all 1343
imp 1344 89
imp 1345 268
imp 229 1346
all 1347
imp 789 650
imp 773 1349
all 1350
all 1351
imp 1352 89
all 1353
imp 1354 89
imp 1020 1355
imp 1348 1356
imp 229 1357
+ 519 1
= 1359 5
imp 1360 89
all 1361
imp 1362 89
imp 1218 650
imp 511 1364
all 1365
all 1366
imp 1367 89
all 1368
imp 1369 89
imp 1363 1370
imp 271 1371
imp 229 1372
all 1373
+ 690 1
= 1375 5
imp 1376 89
all 1377
imp 1378 89
= 957 521
imp 1380 89
all 1381
imp 1382 89
imp 1383 89
imp 518 1384
imp 1385 89
imp 1386 650
imp 511 1387
all 1388
all 1389
imp 1390 89
all 1391
imp 1392 89
imp 1379 1393
imp 271 1394
imp 229 1395
all 1396
all 1397
spec 663 127 825
spec 1398 112 1399
spec 1374 17 1400
spec 1358 1 1401
mp 229 1402 825
mp 1276 1403 825
= 996 1277
imp 1405 89
all 1406
imp 1407 89
= 1012 1291
imp 1409 89
all 1410
imp 1411 89
imp 1296 1020
imp 1412 1413
= 1359 17
imp 1415 89
all 1416
imp 1417 89
imp 108 1363
imp 1418 1419
all 1420
+ 127 5
spec 125 127 825
spec 1421 1422 1423
spec 1414 1 1424
= 1422 1422
spec 1406 5 825
refl 1422
law 1428
mp 1426 1427 1429
intro 1430
mp 1408 1425 1431
mp 1282 1432 825
mp 1009 1404 1433
* 894 5
s 1435
= 1001 1436
imp 1437 89
all 1438
imp 1439 89
* 1 1436
+ 1441 364
= 17 1442
imp 1443 89
all 1444
imp 1445 89
imp 1446 89
imp 1440 1447
imp 1448 89
imp 1218 325
imp 1203 1450
all 1451
all 1452
imp 1453 89
imp 1449 1454
imp 1455 89
imp 1456 89
all 1457
imp 1458 89
imp 1459 89
all 1460
imp 1461 89
* 563 112
s 1463
= 562 1464
imp 1465 89
all 1466
imp 1467 89
* 1 1464
+ 1469 127
= 5 1470
imp 1471 89
all 1472
imp 1473 89
imp 1474 89
imp 1468 1475
imp 1476 89
= 7 381
imp 1478 89
all 1479
imp 1480 89
* 1 381
+ 1482 5
= 127 1483
imp 1484 89
all 1485
imp 1486 89
imp 1487 89
imp 1481 1488
imp 1489 89
= 112 1483
imp 1491 89
all 1492
imp 1493 89
imp 1494 89
imp 1481 1495
imp 1496 89
imp 1490 1497
imp 773 1498
all 1499
all 1500
imp 1501 89
imp 1477 1502
imp 1503 89
imp 1504 89
all 1505
imp 1345 416
imp 229 1507
all 1508
imp 833 497
imp 229 1510
all 1511
* 894 127
s 1513
= 169 1514
imp 1515 89
all 1516
imp 1517 89
* 1 1514
+ 1519 17
= 5 1520
imp 1521 89
all 1522
imp 1523 89
imp 1524 89
imp 1518 1525
imp 1526 89
= 364 521
imp 1528 89
all 1529
imp 1530 89
imp 1531 89
imp 518 1532
imp 1533 89
imp 1534 535
imp 1203 1535
all 1536
all 1537
imp 1538 89
imp 1527 1539
imp 1540 89
imp 1541 89
all 1542
imp 1543 89
imp 264 1544
imp 1512 1545
imp 493 1546
imp 264 368
imp 229 1548
all 1549
= 169 384
imp 1551 89
all 1552
imp 1553 89
* 1 384
+ 1555 17
= 5 1556
imp 1557 89
all 1558
imp 1559 89
imp 1560 89
imp 1554 1561
imp 1562 89
= 512 692
imp 1564 89
all 1565
imp 1566 89
imp 1567 89
imp 689 1568
imp 1569 89
= 112 692
imp 1571 89
all 1572
imp 1573 89
imp 1574 89
imp 689 1575
imp 1576 89
imp 1570 1577
imp 511 1578
all 1579
all 1580
imp 1581 89
imp 1563 1582
imp 1583 89
imp 1584 89
all 1585
imp 1586 89
imp 363 1587
imp 1550 1588
imp 359 1589
all 1590
spec 551 1 825
spec 550 5 1592
spec 1591 112 1593
spec 1547 17 1594
mp 225 1595 825
mp 1509 1596 825
= 1292 17
imp 1598 89
all 1599
imp 1600 89
= 113 1291
imp 1602 89
all 1603
imp 1604 89
+ 519 127
= 128 1606
imp 1607 89
all 1608
imp 1609 89
+ 1606 1
= 1611 5
imp 1612 89
all 1613
imp 1614 89
imp 1615 635
imp 1610 1616
spec 1071 1277 1072
spec 1617 5 1618
+ 17 364
= 1620 1277
spec 1603 364 825
+ 1 112
= 113 1623
spec 15 17 825
spec 1624 364 1625
mp 1621 1622 1626
intro 1627
mp 1605 1619 1628
mp 1601 1629 825
mp 117 1597 1630
s 519
* 1632 5
s 1633
= 1039 1634
imp 1635 89
all 1636
imp 1637 89
* 1 1634
+ 1639 512
= 17 1640
imp 1641 89
all 1642
imp 1643 89
imp 1644 89
imp 1638 1645
imp 1646 89
= 169 780
imp 1648 89
all 1649
imp 1650 89
* 168 931
s 1652
= 7 1653
imp 1654 89
all 1655
imp 1656 89
* 1 1653
+ 1658 5
= 957 1659
imp 1660 89
all 1661
imp 1662 89
imp 1663 89
imp 1657 1664
imp 1665 89
imp 1666 325
imp 1651 1667
all 1668
all 1669
imp 1670 89
imp 1647 1671
imp 1672 89
imp 1673 89
all 1674
imp 1675 89
imp 1676 89
all 1677
imp 1678 89
spec 1677 1 825
imp 789 1497
imp 773 1681
all 1682
all 1683
imp 1684 89
imp 1477 1685
imp 1686 89
spec 1457 17 825
mp 1477 825 825
= 665 690
imp 1690 89
all 1691
imp 1692 89
= 364 762
imp 1694 89
all 1695
imp 1696 89
imp 1697 89
imp 760 1698
imp 1699 89
= 127 762
imp 1701 89
all 1702
imp 1703 89
imp 1704 89
imp 760 1705
imp 1706 89
imp 1700 1707
imp 1693 1708
= 364 692
imp 1710 89
all 1711
imp 1712 89
imp 1713 89
imp 689 1714
imp 1715 89
imp 1570 1716
imp 1651 1717
all 1718
spec 1719 5 825
spec 1709 1 1720
mp 773 1721 825
imp 952 1700
imp 1693 1723
imp 1666 1570
imp 1651 1725
all 1726
spec 1727 5 825
spec 1724 1 1728
mp 773 1729 825
mp 789 1730 825
mp 1490 1722 1731
intro 1732
intro 1733
gen 1734
gen 1735
mp 1684 1689 1736
intro 1737
mp 1687 1688 1738
intro 1739
mp 1459 1680 1740
intro 1741
intro 1742
mp 1501 825 825
intro 1744
intro 1745
mp 1503 825 1746
intro 1747
dne 1748
mp 1501 1743 1749
intro 1750
intro 1689
intro 1752
mp 1503 825 1753
intro 1754
dne 1755
mp 1477 1751 1756
intro 1757
mp 1504 1758 825
mp 1679 825 1759
intro 1760
gen 1761
mp 1506 1631 1762
intro 1763
dne 1764
mp 1462 825 1765
intro 1766
gen 1767
mp 1341 1434 1768
intro 1769
dne 1770
intro 1771
mp 1282 825 825
intro 1773
intro 1774
mp 1284 825 1775
intro 1776
dne 1777
mp 1282 1772 1778
intro 1779
mp 1276 825 825
intro 1781
intro 1782
mp 1284 825 1783
intro 1784
dne 1785
mp 1276 1780 1786
intro 1787
mp 1285 825 825
intro 1789
intro 1790
mp 1287 825 1791
intro 1792
dne 1793
mp 1285 1788 1794
intro 1795
mp 229 825 825
intro 1797
intro 1798
mp 1287 825 1799
intro 1800
dne 1801
mp 229 1796 1802
intro 1803
mp 1288 1804 825
mp 1335 825 1805
intro 1806
gen 1807
mp 1290 1307 1808
intro 1809
dne 1810
gen 1811
gen 1812
gen 1813
gen 1814
mp 716 1273 1815
intro 1816
= 169 127
imp 1818 89
all 1819
imp 1820 89
imp 699 1497
imp 1821 1822
all 1823
all 1824
imp 1825 89
all 1826
imp 1827 89
imp 264 1828
all 1829
= 25 17
imp 1831 89
all 1832
imp 1833 89
spec 1829 5 825
spec 92 5 825
mp 1834 1835 1836
intro 1837
= 169 561
imp 1839 89
all 1840
imp 1841 89
imp 1842 1822
all 1843
all 1844
imp 1845 89
all 1846
imp 1847 89
imp 423 1848
imp 1829 1849
all 1850
= 2 17
imp 1852 89
all 1853
imp 1854 89
= 169 0
imp 1856 89
all 1857
imp 1858 89
imp 1859 651
all 1860
all 1861
imp 1862 89
all 1863
imp 1864 89
imp 1855 1865
ind 1829
= 512 1483
imp 1868 89
all 1869
imp 1870 89
imp 1871 89
imp 1481 1872
imp 1873 89
= 0 318
imp 1875 89
all 1876
imp 1877 89
imp 1878 89
imp 307 1879
imp 1880 89
imp 1874 1881
imp 1859 1882
all 1883
all 1884
spec 1863 0 825
= 169 17
imp 1887 89
all 1888
imp 1889 89
spec 181 5 825
= 665 0
imp 1892 89
all 1893
imp 1894 89
= 665 5
imp 1896 89
all 1897
imp 1898 89
imp 97 1899
imp 1895 1900
= 562 17
imp 1902 89
all 1903
imp 1904 89
imp 108 1062
imp 1905 1906
all 1907
spec 125 6 825
spec 1908 0 1909
spec 1901 5 1910
mp 1859 1911 825
spec 97 5 825
mp 1855 1912 1913
mp 1890 1891 1914
intro 1915
dne 1916
intro 1917
intro 1918
gen 1919
gen 1920
mp 1885 1886 1921
intro 1922
intro 1923
mp 1866 1867 1924
mp 264 825 825
= 169 563
imp 1927 89
all 1928
imp 1929 89
imp 789 535
imp 1930 1931
all 1932
all 1933
imp 1934 89
all 1935
imp 1936 89
imp 769 89
all 1938
imp 699 89
all 1940
imp 1941 89
= 780 318
imp 1943 89
all 1944
imp 1945 89
imp 1946 89
imp 307 1947
imp 1948 89
imp 1949 89
all 1950
imp 1951 89
all 1952
spec 335 364 825
spec 1953 127 1954
spec 1942 5 1955
= 169 894
imp 1957 89
all 1958
imp 1959 89
imp 1218 1577
imp 1960 1961
all 1962
all 1963
imp 1964 89
all 1965
imp 1966 89
* 561 364
s 1968
= 169 1969
imp 1970 89
all 1971
imp 1972 89
* 1 1969
+ 1974 17
= 5 1975
imp 1976 89
all 1977
imp 1978 89
imp 1979 89
imp 1973 1980
imp 1981 89
imp 1716 1577
imp 683 1983
all 1984
all 1985
imp 1986 89
imp 1982 1987
imp 1988 89
imp 1989 89
all 1990
= 216 364
imp 1992 89
all 1993
imp 1994 89
= 59 512
imp 1996 89
all 1997
imp 1998 89
imp 1345 1999
imp 229 2000
all 2001
* 563 512
s 2003
= 169 2004
imp 2005 89
all 2006
imp 2007 89
* 1 2004
+ 2009 17
= 5 2010
imp 2011 89
all 2012
imp 2013 89
imp 2014 89
imp 2008 2015
imp 2016 89
= 512 782
imp 2018 89
all 2019
imp 2020 89
imp 2021 89
imp 779 2022
imp 2023 89
= 112 782
imp 2025 89
all 2026
imp 2027 89
imp 2028 89
imp 779 2029
imp 2030 89
imp 2024 2031
imp 773 2032
all 2033
all 2034
imp 2035 89
imp 2017 2036
imp 2037 89
imp 2038 89
all 2039
imp 2040 89
imp 1345 2041
imp 2002 2042
imp 1995 2043
= 216 512
imp 2045 89
all 2046
imp 2047 89
= 59 519
imp 2049 89
all 2050
imp 2051 89
imp 264 2052
imp 229 2053
all 2054
* 283 519
s 2056
= 169 2057
imp 2058 89
all 2059
imp 2060 89
* 1 2057
+ 2062 17
= 5 2063
imp 2064 89
all 2065
imp 2066 89
imp 2067 89
imp 2061 2068
imp 2069 89
= 519 1211
imp 2071 89
all 2072
imp 2073 89
imp 2074 89
imp 1209 2075
imp 2076 89
= 112 1211
imp 2078 89
all 2079
imp 2080 89
imp 2081 89
imp 1209 2082
imp 2083 89
imp 2077 2084
imp 511 2085
all 2086
all 2087
imp 2088 89
imp 2070 2089
imp 2090 89
imp 2091 89
all 2092
imp 2093 89
imp 833 2094
imp 2055 2095
imp 2048 2096
all 2097
= 690 521
imp 2099 89
all 2100
imp 2101 89
imp 2102 89
imp 518 2103
imp 2104 89
imp 2105 535
imp 511 2106
all 2107
all 2108
imp 2109 89
imp 507 2110
imp 2111 89
imp 2112 89
all 2113
imp 2114 89
imp 264 2115
imp 500 2116
imp 493 2117
all 2118
all 2119
spec 551 5 825
spec 2120 112 2121
spec 2098 17 2122
spec 2044 1 2123
mp 359 2124 825
= 8 519
imp 2126 89
all 2127
imp 2128 89
imp 2129 1999
imp 229 2130
spec 2131 1 825
mp 229 2132 825
= 128 512
imp 2134 89
all 2135
imp 2136 89
= 25 364
imp 2138 89
all 2139
imp 2140 89
imp 1009 108
imp 2141 2142
spec 124 112 1246
spec 2143 364 2144
mp 363 2145 825
mp 2137 2146 825
mp 833 2133 2147
intro 2148
intro 2149
gen 2150
mp 371 2125 2151
= 1359 127
imp 2153 89
all 2154
imp 2155 89
= 25 690
imp 2157 89
all 2158
imp 2159 89
imp 1379 108
imp 2160 2161
spec 124 512 1246
spec 2162 112 2163
= 8 690
imp 2165 89
all 2166
imp 2167 89
imp 1124 2168
= 8 780
imp 2170 89
all 2171
imp 2172 89
imp 789 2173
all 2174
= 931 318
imp 2176 89
all 2177
imp 2178 89
imp 2179 89
imp 307 2180
imp 2181 89
= 8 931
imp 2183 89
all 2184
imp 2185 89
imp 2182 2186
all 2187
all 2188
spec 556 512 825
spec 2189 364 2190
spec 2175 17 2191
spec 2169 1 2192
mp 769 2193 825
mp 2129 2164 2194
mp 2156 2195 825
mp 363 2152 2196
= 169 1632
imp 2198 89
all 2199
imp 2200 89
imp 1666 2031
imp 2201 2202
all 2203
all 2204
imp 2205 89
all 2206
imp 2207 89
spec 2206 1 825
= 5 364
imp 2210 89
= 665 519
imp 2212 89
all 2213
imp 2214 89
* 283 690
s 2216
= 7 2217
imp 2218 89
all 2219
imp 2220 89
* 1 2217
+ 2222 5
= 512 2223
imp 2224 89
all 2225
imp 2226 89
imp 2227 89
imp 2221 2228
imp 2229 89
= 127 2223
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
imp 2221 2235
imp 2236 89
imp 2230 2237
imp 2215 2238
= 364 1211
imp 2240 89
all 2241
imp 2242 89
imp 2243 89
imp 1209 2244
imp 2245 89
imp 2077 2246
imp 1203 2247
all 2248
spec 2249 5 825
spec 2239 1 2250
mp 683 2251 825
* 283 931
s 2253
= 7 2254
imp 2255 89
all 2256
imp 2257 89
* 1 2254
+ 2259 5
= 957 2260
imp 2261 89
all 2262
imp 2263 89
imp 2264 89
imp 2258 2265
imp 2266 89
imp 2267 2230
imp 2215 2268
* 168 957
s 2270
= 7 2271
imp 2272 89
all 2273
imp 2274 89
v n12
* 1 2271
+ 2277 5
= 2276 2278
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
imp 2275 2283
imp 2284 89
imp 2285 2077
imp 1203 2286
all 2287
spec 2288 5 825
spec 2269 1 2289
mp 683 2290 825
mp 1218 2291 825
mp 1716 2252 2292
intro 2293
= 25 512
imp 2295 89
all 2296
imp 2297 89
imp 891 89
imp 2299 1899
imp 121 2300
spec 210 5 825
spec 2301 364 2302
= 665 6
imp 2304 89
all 2305
imp 2306 89
imp 2307 121
spec 252 5 825
spec 2308 364 2309
mp 1960 2310 825
mp 2298 2303 2311
mp 2211 2312 825
mp 683 2294 2313
mp 1577 825 2314
intro 2315
* 6 690
s 2317
= 169 2318
imp 2319 89
all 2320
imp 2321 89
* 1 2318
+ 2323 17
= 127 2324
imp 2325 89
all 2326
imp 2327 89
imp 2328 89
imp 2322 2329
imp 2330 89
subst 851 5 364 825 1083
* 894 780
s 2333
= 7 2334
imp 2335 89
all 2336
imp 2337 89
* 1 2334
+ 2339 5
= 931 2340
imp 2341 89
all 2342
imp 2343 89
imp 2344 89
imp 2338 2345
imp 2346 89
* 1632 690
s 2348
= 7 2349
imp 2350 89
all 2351
imp 2352 89
* 1 2349
+ 2354 5
= 127 2355
imp 2356 89
all 2357
imp 2358 89
imp 2359 89
imp 2353 2360
imp 2361 89
= 562 2334
imp 2363 89
all 2364
imp 2365 89
+ 2339 127
= 931 2367
imp 2368 89
all 2369
imp 2370 89
imp 2371 89
imp 2366 2372
imp 2373 89
* 1632 931
s 2375
= 1001 2376
imp 2377 89
all 2378
imp 2379 89
* 1 2376
+ 2381 364
= 957 2382
imp 2383 89
all 2384
imp 2385 89
imp 2386 89
imp 2380 2387
imp 2388 89
= 7 2376
imp 2390 89
all 2391
imp 2392 89
+ 2381 5
= 957 2394
imp 2395 89
all 2396
imp 2397 89
imp 2398 89
imp 2393 2399
imp 2400 89
= 127 1
imp 2401 2402
imp 2389 2403
s 690
* 2405 957
s 2406
= 169 2407
imp 2408 89
all 2409
imp 2410 89
* 1 2407
+ 2412 17
= 2276 2413
imp 2414 89
all 2415
imp 2416 89
imp 2417 89
imp 2411 2418
imp 2419 89
= 7 2407
imp 2421 89
all 2422
imp 2423 89
+ 2412 5
= 2276 2425
imp 2426 89
all 2427
imp 2428 89
imp 2429 89
imp 2424 2430
imp 2431 89
imp 2432 104
imp 2420 2433
all 2434
* 283 2276
s 2436
= 169 2437
imp 2438 89
all 2439
imp 2440 89
v n13
* 1 2437
+ 2443 17
= 2442 2444
imp 2445 89
all 2446
imp 2447 89
imp 2448 89
imp 2441 2449
imp 2450 89
= 7 2437
imp 2452 89
all 2453
imp 2454 89
+ 2443 5
= 2442 2456
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
imp 2455 2461
imp 2462 89
imp 2463 104
imp 2451 2464
all 2465
all 2466
v n14
= 2468 462
imp 2469 89
all 2470
imp 2471 89
imp 2472 89
imp 460 2473
imp 2474 89
= 2468 617
imp 2476 89
all 2477
imp 2478 89
imp 2479 89
imp 616 2480
imp 2481 89
imp 2482 104
imp 2475 2483
all 2484
all 2485
all 2486
spec 630 780 825
spec 2487 690 2488
spec 2467 364 2489
spec 2435 112 2490
spec 2404 1 2491
mp 2374 2492 825
mp 2347 2493 825
subst 2362 112 1 2494 825
intro 2495
* 6 931
s 2497
= 169 2498
imp 2499 89
all 2500
imp 2501 89
* 1 2498
+ 2503 17
= 957 2504
imp 2505 89
all 2506
imp 2507 89
imp 2508 89
imp 2502 2509
imp 2510 89
= 1 512
refl 364
law 2513
subst 2512 364 5 2332 2514
subst 2511 5 364 2515 825
mp 2347 2496 2516
subst 2331 364 5 2332 2517
mp 1577 825 2518
intro 2519
mp 2211 2316 2520
intro 2521
dne 2522
intro 2523
intro 2524
gen 2525
gen 2526
mp 1964 2209 2527
intro 2528
intro 2529
mp 1986 825 825
intro 2531
intro 2532
mp 1988 825 2533
intro 2534
dne 2535
mp 1986 2530 2536
intro 2537
mp 1982 825 825
intro 2539
intro 2540
mp 1988 825 2541
intro 2542
dne 2543
mp 1982 2538 2544
intro 2545
mp 1989 2546 825
mp 2208 825 2547
intro 2548
gen 2549
mp 1991 2197 2550
intro 2551
dne 2552
mp 1967 825 2553
intro 2554
gen 2555
mp 1939 1956 2556
intro 2557
dne 2558
mp 1937 825 2559
intro 2560
gen 2561
mp 1827 1926 2562
intro 2563
dne 2564
intro 2565
spec 1245 17 1247
mp 102 2567 1249
mp 423 2568 825
mp 264 2566 2569
intro 2570
intro 2571
gen 2572
mp 1851 1925 2573
mp 1830 1838 2574
intro 2575
intro 2576
intro 2577
gen 2578
gen 2579
gen 2580
gen 2581
mp 664 1817 2582
intro 2583
+ 470 5
= 2585 364
imp 2586 89
all 2587
imp 2588 89
imp 2589 89
imp 616 2590
imp 2591 89
+ 470 17
= 2593 364
imp 2594 89
all 2595
imp 2596 89
imp 2597 89
imp 460 2598
imp 2599 89
= 665 1969
imp 2601 89
all 2602
imp 2603 89
* 1969 1
+ 2605 112
= 2606 512
imp 2607 89
all 2608
imp 2609 89
imp 2610 89
imp 2604 2611
imp 2612 89
= 7 1969
imp 2614 89
all 2615
imp 2616 89
+ 2605 5
= 2618 512
imp 2619 89
all 2620
imp 2621 89
imp 2622 89
imp 2617 2623
imp 2624 89
imp 2625 891
imp 2613 2626
* 2004 1
+ 2628 17
= 2629 519
imp 2630 89
all 2631
imp 2632 89
imp 2633 89
imp 2008 2634
imp 2635 89
= 7 2004
imp 2637 89
all 2638
imp 2639 89
+ 2628 5
= 2641 519
imp 2642 89
all 2643
imp 2644 89
imp 2645 89
imp 2640 2646
imp 2647 89
imp 2648 104
imp 2636 2649
all 2650
= 587 690
imp 2652 89
all 2653
imp 2654 89
imp 2655 89
imp 586 2656
imp 2657 89
= 289 690
imp 2659 89
all 2660
imp 2661 89
imp 2662 89
imp 287 2663
imp 2664 89
imp 2665 104
imp 2658 2666
all 2667
all 2668
spec 606 127 825
spec 2669 302 2670
spec 2651 5 2671
spec 2627 1 2672
+ 1974 5
= 512 2674
imp 2675 89
all 2676
imp 2677 89
imp 2678 89
imp 2617 2679
imp 2680 89
imp 2681 2625
* 514 1
+ 2683 5
= 2684 519
imp 2685 89
all 2686
imp 2687 89
imp 2688 89
imp 518 2689
imp 2690 89
imp 528 2691
all 2692
= 690 318
imp 2694 89
all 2695
imp 2696 89
imp 2697 89
imp 307 2698
imp 2699 89
= 309 690
imp 2701 89
all 2702
imp 2703 89
imp 2704 89
imp 307 2705
imp 2706 89
imp 2700 2707
all 2708
all 2709
spec 611 127 825
spec 2710 112 2711
spec 2693 17 2712
spec 2682 5 2713
mp 469 2714 825
mp 2600 2673 2715
spec 2682 1 2713
mp 624 2717 825
mp 2592 2716 2718
intro 2719
intro 2720
gen 2721
gen 2722
gen 2723
gen 2724
gen 2725
mp 631 2584 2726
intro 2727
mp 307 825 825
intro 2729
intro 2730
mp 324 825 2731
intro 2732
dne 2733
mp 307 825 2734
mp 322 825 825
intro 2736
intro 2737
mp 324 825 2738
intro 2739
dne 2740
spec 2595 1 825
* 428 5
+ 2743 17
= 2744 1
= 1 364
refl 127
law 2747
subst 2746 127 318 825 2748
= 2744 42
= 470 461
spec 66 303 825
spec 2751 1 2752
refl 309
law 2754
subst 2750 308 317 2753 2755
subst 2745 318 127 2749 2756
mp 310 2742 2757
intro 2758
mp 2597 825 2759
intro 2760
gen 2761
mp 321 2741 2762
intro 2763
dne 2764
mp 313 2735 2765
intro 2766
intro 2767
gen 2768
gen 2769
gen 2770
gen 2771
mp 612 2728 2772
intro 2773
imp 573 89
all 2775
= 112 17
+ 568 17
= 569 2778
+ 1 127
= 2780 1623
= 127 112
imp 2781 2782
+ 1 364
= 2784 13
= 364 5
imp 2785 2786
all 2787
spec 46 112 825
spec 2788 17 2789
spec 2783 568 2790
* 563 17
+ 2792 127
= 2793 1
= 512 1
* 563 1
+ 2796 112
+ 2792 112
= 2797 2798
imp 264 891
imp 121 2800
spec 214 5 825
spec 2801 1 2802
= 665 563
imp 2804 89
all 2805
imp 2806 89
= 562 894
imp 2808 89
all 2809
imp 2810 89
+ 1308 112
= 2812 512
+ 2796 127
= 2814 512
imp 2815 204
imp 2813 2816
imp 2811 2817
= 1001 1632
imp 2819 89
all 2820
imp 2821 89
+ 1435 127
= 2823 519
* 894 1
+ 2825 364
= 2826 519
imp 2827 204
imp 2824 2828
imp 2822 2829
all 2830
= 1039 2405
imp 2832 89
all 2833
imp 2834 89
+ 1633 364
= 2836 690
* 1632 1
+ 2838 17
= 2839 690
imp 2840 204
imp 2837 2841
imp 2835 2842
all 2843
all 2844
s 780
= 562 2846
imp 2847 89
all 2848
imp 2849 89
* 2405 5
+ 2851 112
= 2852 780
* 2405 1
+ 2854 17
= 2855 780
imp 2856 204
imp 2853 2857
imp 2850 2858
all 2859
all 2860
all 2861
= 569 931
= 572 931
imp 2864 204
imp 2863 2865
imp 567 2866
all 2867
all 2868
all 2869
all 2870
spec 581 364 825
spec 2871 127 2872
spec 2862 17 2873
spec 2845 112 2874
spec 2831 1 2875
spec 2818 5 2876
mp 2807 2877 825
mp 573 2878 825
mp 570 2879 825
mp 108 2803 2880
= 1001 894
imp 2882 89
all 2883
imp 2884 89
= 2793 512
= 2797 512
imp 2887 264
imp 2886 2888
imp 2885 2889
= 1039 1632
imp 2891 89
all 2892
imp 2893 89
+ 1435 364
= 2895 519
+ 2825 127
= 2897 519
imp 2898 204
imp 2896 2899
imp 2894 2900
all 2901
+ 1632 1
= 2903 2405
imp 2904 89
all 2905
imp 2906 89
+ 1633 512
= 2908 690
imp 2909 2841
imp 2907 2910
all 2911
all 2912
spec 2862 112 2873
spec 2913 17 2914
spec 2902 5 2915
spec 2890 1 2916
mp 567 2917 825
mp 570 2918 825
mp 573 2919 825
mp 204 2881 2920
subst 851 5 1 2921 1083
subst 1085 1 5 2922 1165
refl 2778
law 2924
subst 2799 5 1 2923 2925
= 1 2812
refl 572
law 2928
subst 2927 572 364 825 2929
subst 2795 572 2778 2926 2930
subst 2794 364 2778 2931 825
mp 2779 2791 2932
mp 2777 825 2933
intro 2934
gen 2935
mp 2776 825 2936
intro 2937
dne 2938
mp 37 825 2939
intro 2940
gen 2941
mp 590 825 2942
intro 2943
dne 2944
intro 2945
mp 598 825 825
intro 2947
intro 2948
mp 600 825 2949
intro 2950
dne 2951
mp 598 2946 2952
intro 2953
mp 287 825 825
intro 2955
intro 2956
mp 600 825 2957
intro 2958
dne 2959
mp 287 2954 2960
intro 2961
mp 601 2962 825
intro 2963
mp 591 825 825
intro 2965
intro 2966
mp 593 825 2967
intro 2968
dne 2969
mp 591 2964 2970
intro 2971
mp 586 825 825
intro 2973
intro 2974
mp 593 825 2975
intro 2976
dne 2977
mp 586 2972 2978
intro 2979
mp 594 2980 825
intro 2981
intro 2982
gen 2983
gen 2984
gen 2985
gen 2986
mp 607 2774 2987
intro 2988
s 2793
+ 2990 1
= 2991 2793
imp 2992 89
all 2993
imp 2994 89
spec 181 569 825
+ 2812 1
= 2997 2793
imp 2998 89
all 2999
imp 3000 89
= 2991 2812
imp 3002 89
all 3003
imp 3004 89
* 894 112
+ 3006 364
s 3007
+ 3008 1
* 894 17
+ 3010 127
= 3009 3011
imp 3012 89
all 3013
imp 3014 89
+ 3011 1
= 3016 5
imp 3017 89
all 3018
imp 3019 89
= 3009 5
imp 3021 89
all 3022
imp 3023 89
imp 3020 3024
imp 3015 3025
* 1632 127
+ 3027 512
s 3028
+ 3029 1
= 3030 17
imp 3031 89
all 3032
imp 3033 89
= 3030 5
imp 3035 89
all 3036
imp 3037 89
imp 108 3038
imp 3034 3039
all 3040
s 569
spec 125 3042 825
spec 3041 572 3043
spec 3026 569 3044
+ 2792 563
+ 3046 1
= 3047 2812
imp 3048 89
all 3049
imp 3050 89
= 2991 3046
imp 3052 89
all 3053
imp 3054 89
+ 3006 894
= 3009 3056
imp 3057 89
all 3058
imp 3059 89
+ 3056 1
= 3061 5
imp 3062 89
all 3063
imp 3064 89
imp 3065 3024
imp 3060 3066
+ 568 561
spec 3041 3068 3043
spec 3067 572 3069
+ 2792 561
+ 3071 1
= 3072 3046
imp 3073 89
all 3074
imp 3075 89
= 2991 3071
imp 3077 89
all 3078
imp 3079 89
+ 3006 563
= 3009 3081
imp 3082 89
all 3083
imp 3084 89
+ 3081 1
= 3086 5
imp 3087 89
all 3088
imp 3089 89
imp 3090 3024
imp 3085 3091
+ 568 283
spec 3041 3093 3043
spec 3092 3068 3094
= 3042 3093
= 2990 1
imp 3097 3024
spec 110 3042 825
spec 3098 3093 3099
= 1 3071
addS 568 112
law 3102
refl 3093
law 3104
subst 3101 3093 3042 3103 3105
mp 3096 3100 3106
mp 3080 3095 3107
+ 2792 1
= 3109 2792
imp 3110 89
all 3111
imp 3112 89
+ 3006 1
= 3114 3006
imp 3115 89
all 3116
imp 3117 89
+ 3006 5
= 3086 3119
imp 3120 89
all 3121
imp 3122 89
imp 1005 3123
imp 3118 3124
+ 3027 1
= 3126 3027
imp 3127 89
all 3128
imp 3129 89
+ 3027 17
+ 3131 1
+ 3027 5
= 3132 3133
imp 3134 89
all 3135
imp 3136 89
imp 108 3137
imp 3130 3138
all 3139
* 2405 364
+ 3141 1
= 3142 112
imp 3143 89
all 3144
imp 3145 89
+ 3141 17
+ 3147 1
= 3148 135
imp 3149 89
all 3150
imp 3151 89
imp 108 3152
imp 3146 3153
all 3154
all 3155
spec 144 568 825
spec 3156 568 3157
spec 3140 283 3158
spec 3125 561 3159
spec 92 568 825
mp 3113 3160 3161
mp 567 3162 825
mp 3076 3108 3163
mp 3055 3070 3164
+ 1308 1
= 3166 2812
imp 3167 89
all 3168
imp 3169 89
= 3047 1308
imp 3171 89
all 3172
imp 3173 89
= 3061 3010
imp 3175 89
all 3176
imp 3177 89
+ 3010 1
= 3179 5
imp 3180 89
all 3181
imp 3182 89
imp 3183 3065
imp 3178 3184
+ 3027 1632
+ 3186 1
= 3187 17
imp 3188 89
all 3189
imp 3190 89
= 3187 5
imp 3192 89
all 3193
imp 3194 89
imp 108 3195
imp 3191 3196
all 3197
spec 125 3068 825
spec 3198 571 3199
spec 3185 572 3200
* 563 168
+ 3202 1
= 3203 1308
imp 3204 89
all 3205
imp 3206 89
= 3047 3202
imp 3208 89
all 3209
imp 3210 89
* 894 283
= 3061 3212
imp 3213 89
all 3214
imp 3215 89
+ 3212 1
= 3217 5
imp 3218 89
all 3219
imp 3220 89
imp 3221 3065
imp 3216 3222
* 561 6
spec 3198 3224 3199
spec 3223 571 3225
= 3068 3224
= 3046 1
imp 3228 3065
spec 110 3068 825
spec 3229 3224 3230
= 1 3202
mulS 561 5
law 3233
refl 3224
law 3235
subst 3232 3224 3068 3234 3236
mp 3227 3231 3237
mp 3211 3226 3238
= 1001 563
imp 3240 89
all 3241
imp 3242 89
= 1039 894
imp 3244 89
all 3245
imp 3246 89
= 3217 1435
imp 3248 89
all 3249
imp 3250 89
imp 1899 3251
imp 3247 3252
= 2903 1632
imp 3254 89
all 3255
imp 3256 89
* 1632 17
+ 3258 1
= 3259 1633
imp 3260 89
all 3261
imp 3262 89
imp 108 3263
imp 3257 3264
all 3265
+ 2405 1
= 3267 112
imp 3268 89
all 3269
imp 3270 89
* 2405 17
+ 3272 1
= 3273 148
imp 3274 89
all 3275
imp 3276 89
imp 108 3277
imp 3271 3278
all 3279
all 3280
spec 157 561 825
spec 3281 561 3282
spec 3266 6 3283
spec 3253 1 3284
spec 92 561 825
mp 3243 3285 3286
mp 186 3287 825
mp 3207 3239 3288
mp 3174 3201 3289
= 572 572
spec 3168 17 825
mp 3291 3292 2929
intro 3293
mp 3170 3290 3294
mp 3051 3165 3295
mp 3005 3045 3296
= 572 569
= 2812 1
imp 3299 3020
spec 110 572 825
spec 3300 569 3301
= 1 2793
refl 569
law 3304
subst 3303 569 364 825 3305
subst 3299 364 569 3306 825
mp 3298 3302 3307
mp 3001 3297 3308
mp 2995 2996 3309
intro 3310
imp 204 89
spec 559 1 825
spec 558 5 3313
mp 3312 3314 825
mp 186 3311 3315
intro 3316
dne 3317
intro 3318
intro 3319
intro 3320
gen 3321
gen 3322
gen 3323
gen 3324
gen 3325
gen 3326
mp 582 2989 3327
intro 3328
imp 1085 89
spec 210 1 825
spec 209 5 3331
imp 272 264
spec 206 5 825
spec 3333 1 3334
mp 200 3335 825
mp 204 3332 3336
imp 891 121
spec 110 5 825
spec 3338 1 3339
subst 1085 1 5 825 1165
mp 104 3340 3341
mp 108 825 3342
intro 3343
mp 3330 3337 3344
intro 3345
gen 3346
gen 3347
mp 560 3329 3348
intro 3349
+ 5 317
= 3351 127
spec 2139 317 825
* 5 428
+ 17 3354
= 3355 1
= 25 42
spec 15 5 825
spec 3357 317 3358
subst 3356 318 127 2749 3359
mp 3352 3353 3360
intro 3361
mp 2141 825 3362
intro 3363
gen 3364
mp 321 2741 3365
intro 3366
dne 3367
intro 3368
gen 3369
gen 3370
gen 3371
gen 3372
mp 557 3350 3373
intro 3374
= 7 127
imp 3376 89
all 3377
imp 3378 89
* 6 364
s 3380
* 3381 1
* 1969 17
s 3383
= 3382 3384
imp 3385 89
all 3386
imp 3387 89
imp 3379 3388
all 3389
imp 3390 89
all 3391
imp 204 368
imp 229 3393
all 3394
* 6 512
s 3396
* 3397 1
* 756 17
s 3399
= 3398 3400
imp 3401 89
all 3402
imp 3403 89
imp 423 3404
all 3405
imp 3406 89
all 3407
imp 3408 89
imp 3395 3409
imp 359 3410
spec 442 17 825
spec 3411 5 3412
mp 493 3413 825
mp 500 3414 825
+ 1974 112
= 5 3416
imp 3417 89
all 3418
imp 3419 89
imp 3420 89
imp 2604 3421
imp 3422 89
imp 699 1577
imp 683 3424
all 3425
all 3426
imp 3427 89
imp 3423 3428
imp 3429 89
imp 3430 89
all 3431
imp 3432 89
s 2743
* 427 364
+ 3435 17
* 3434 3436
+ 364 3437
= 3438 462
imp 3439 89
all 3440
imp 3441 89
imp 3442 89
imp 460 3443
imp 3444 89
* 2004 112
s 3446
* 2003 519
+ 3448 127
* 3447 3449
+ 519 3450
= 3451 521
imp 3452 89
all 3453
imp 3454 89
imp 3455 89
imp 518 3456
imp 3457 89
imp 528 3458
imp 511 3459
all 3460
all 3461
imp 3462 89
imp 3445 3463
imp 3464 89
s 308
* 302 127
+ 3467 5
* 3466 3468
+ 127 3469
spec 3431 3470 825
= 25 427
imp 3472 89
all 3473
imp 3474 89
imp 121 2307
spec 175 5 825
spec 3476 302 3477
= 128 427
imp 3479 89
all 3480
imp 3481 89
= 25 127
imp 3483 89
all 3484
imp 3485 89
imp 1009 121
imp 1032 3487
= 128 17
imp 3489 89
all 3490
imp 3491 89
imp 108 635
imp 3492 3493
all 3494
spec 125 5 825
spec 3495 112 3496
spec 3488 302 3497
mp 3486 3498 825
* 51 127
+ 3500 1
= 3501 427
imp 3502 89
all 3503
imp 3504 89
= 128 3500
imp 3506 89
all 3507
imp 3508 89
* 51 364
= 996 3510
imp 3511 89
all 3512
imp 3513 89
+ 3510 1
= 3515 5
imp 3516 89
all 3517
imp 3518 89
imp 3519 1009
imp 3514 3520
* 51 112
spec 1023 3522 1024
spec 3521 302 3523
= 112 3522
imp 2402 1009
spec 110 112 825
spec 3526 3522 3527
= 1 3500
spec 56 112 825
refl 3522
law 3531
subst 3529 3522 112 3530 3532
mp 3525 3528 3533
mp 3509 3524 3534
= 128 127
imp 3536 89
all 3537
imp 3538 89
= 216 283
imp 3540 89
all 3541
imp 3542 89
= 216 561
imp 3544 89
all 3545
imp 3546 89
= 3515 568
imp 3548 89
all 3549
imp 3550 89
imp 1009 3551
imp 3547 3552
= 216 563
imp 3554 89
all 3555
imp 3556 89
* 51 17
+ 3558 1
= 3559 1308
imp 3560 89
all 3561
imp 3562 89
imp 108 3563
imp 3557 3564
all 3565
= 3559 148
imp 3567 89
all 3568
imp 3569 89
imp 108 3570
imp 493 3571
all 3572
all 3573
spec 157 51 825
spec 3574 168 3575
spec 3566 112 3576
spec 3553 112 3577
spec 220 17 825
mp 3543 3578 3579
spec 92 112 825
mp 3539 3580 3581
mp 3505 3535 3582
mp 3482 3499 3583
mp 3475 3478 3584
mp 460 825 3585
* 1 3468
+ 3587 127
* 3588 303
+ 3589 5
= 3470 3590
spec 3440 3588 825
s 470
* 3593 3436
+ 364 3594
* 1 3436
+ 3596 364
* 3597 428
+ 3598 17
= 3595 3599
s 2605
* 1968 512
+ 3602 5
* 3601 3603
+ 512 3604
* 1 3603
+ 3606 512
* 3607 1969
+ 3608 5
= 3605 3609
all 3610
s 2628
* 2003 17
+ 3613 5
* 3612 3614
+ 17 3615
* 1 3614
+ 3617 17
* 3618 2004
+ 3619 5
= 3616 3620
all 3621
all 3622
spec 455 302 825
spec 3623 127 3624
spec 3611 5 3625
spec 3600 1 3626
mp 3591 3592 3627
intro 3628
mp 3442 3586 3629
intro 3630
mp 3445 825 3631
= 2683 3450
imp 3633 89
all 3634
imp 3635 89
= 690 2063
imp 3637 89
all 3638
imp 3639 89
imp 3640 89
imp 2061 3641
imp 3642 89
* 2057 1
= 3644 5
imp 3645 89
all 3646
imp 3647 89
+ 690 5
= 3649 2063
imp 3650 89
all 3651
imp 3652 89
imp 3653 89
imp 2061 3654
imp 3655 89
imp 3648 3656
imp 3643 3657
+ 3602 112
* 3384 3659
* 561 690
s 3661
= 169 3662
imp 3663 89
all 3664
imp 3665 89
* 1 3662
+ 3667 17
= 780 3668
imp 3669 89
all 3670
imp 3671 89
imp 3672 89
imp 3666 3673
imp 3674 89
* 3662 1
= 3676 5
imp 3677 89
all 3678
imp 3679 89
+ 780 5
= 3681 3668
imp 3682 89
all 3683
imp 3684 89
imp 3685 89
imp 3666 3686
imp 3687 89
imp 3680 3688
imp 3675 3689
all 3690
* 926 1
= 3692 5
imp 3693 89
all 3694
imp 3695 89
+ 931 5
= 3697 933
imp 3698 89
all 3699
imp 3700 89
imp 3701 89
imp 930 3702
imp 3703 89
imp 3696 3704
imp 940 3705
all 3706
all 3707
+ 957 5
= 3709 462
imp 3710 89
all 3711
imp 3712 89
imp 3713 89
imp 460 3714
imp 3715 89
imp 474 3716
imp 964 3717
all 3718
all 3719
all 3720
spec 488 512 825
spec 3721 364 3722
spec 3708 5 3723
spec 3691 1 3724
spec 3658 3660 3725
mp 528 3726 825
= 2683 3447
imp 3728 89
all 3729
imp 3730 89
* 894 519
s 3732
* 3733 127
s 3734
= 3644 3735
imp 3736 89
all 3737
imp 3738 89
* 3735 5
= 3644 3740
imp 3741 89
all 3742
imp 3743 89
imp 3739 3744
= 3676 17
imp 3746 89
all 3747
imp 3748 89
= 3676 69
imp 3750 89
all 3751
imp 3752 89
imp 3749 3753
all 3754
spec 249 3381 825
spec 3755 3384 3756
spec 3745 3659 3757
* 835 1
= 3759 3735
imp 3760 89
all 3761
imp 3762 89
imp 1173 3763
spec 3764 5 825
mp 511 3765 825
mp 3731 3758 3766
mp 3636 3727 3767
intro 3768
intro 3769
gen 3770
gen 3771
mp 3462 3632 3772
intro 3773
mp 3465 3471 3774
intro 3775
mp 3433 825 3776
intro 3777
gen 3778
mp 3392 3415 3779
intro 3780
dne 3781
intro 3782
intro 3783
intro 3784
gen 3785
gen 3786
gen 3787
gen 3788
mp 552 3375 3789
intro 3790
mp 460 825 825
intro 3792
intro 3793
mp 468 825 3794
intro 3795
dne 3796
mp 460 825 3797
mp 466 825 825
intro 3799
intro 3800
mp 468 825 3801
intro 3802
dne 3803
+ 512 17
= 3805 3416
imp 3806 89
all 3807
imp 3808 89
= 2605 17
imp 3810 89
all 3811
+ 519 112
+ 2009 127
= 3813 3814
imp 3815 89
all 3816
imp 3817 89
* 8 1969
+ 3819 112
= 3805 3820
spec 3816 8 825
* 18 2004
+ 3823 127
= 1623 3824
* 5 1969
+ 3826 112
= 1 519
refl 512
law 3829
subst 3828 512 3827 825 3830
* 17 2004
+ 3832 127
+ 3833 1
= 3834 3824
= 1 112
* 2004 5
= 1 3837
refl 2605
law 3839
subst 3838 2605 17 825 3840
refl 17
law 3842
subst 3836 17 2605 3841 3843
+ 3833 3837
= 3845 1
* 127 364
* 1 3847
* 1 364
* 5 3847
* 5 364
+ 3851 112
+ 3850 3852
+ 5 3853
+ 3849 3854
+ 3848 3855
+ 1 3856
= 1 3824
= 3824 1
+ 3850 3851
+ 5 3860
+ 3849 3861
+ 3848 3862
+ 1 3863
+ 3864 112
* 364 512
* 5 3866
* 5 512
* 17 3866
* 17 512
+ 3869 3870
+ 17 3871
+ 3868 3872
+ 3867 3873
+ 5 3874
+ 3875 127
= 3876 1
+ 3863 112
+ 1 3878
+ 3874 127
+ 5 3880
= 3881 8
= 3880 1
+ 3862 112
+ 3848 3884
+ 3873 127
+ 3867 3886
+ 3867 1
= 3887 3888
= 3886 1
+ 3861 112
+ 3849 3891
+ 3872 127
+ 3868 3893
+ 3868 1
= 3894 3895
= 3893 1
+ 3860 112
+ 5 3898
+ 3871 127
+ 17 3900
= 3901 25
+ 3871 1
+ 3870 1
+ 3869 3904
= 3903 3905
* 512 519
* 112 3907
+ 3908 5
+ 3909 1
+ 3908 8
= 3910 3911
all 3912
spec 23 3850 825
spec 3913 3851 3914
spec 3906 112 3915
refl 3899
law 3917
subst 3902 3898 3853 3916 3918
+ 3872 1
+ 17 3903
= 3920 3921
+ 112 8
= 159 3923
all 3924
spec 23 5 825
spec 3925 3860 3926
spec 3922 112 3927
subst 3897 3899 3854 3919 3928
refl 3892
law 3930
subst 3896 3891 3854 3929 3931
+ 3873 1
+ 3868 3920
= 3933 3934
* 17 519
+ 3936 5
+ 3937 1
+ 3936 8
= 3938 3939
all 3940
spec 23 3849 825
spec 3941 3861 3942
spec 3935 112 3943
subst 3890 3892 3855 3932 3944
refl 3885
law 3946
subst 3889 3884 3855 3945 3947
+ 3874 1
+ 3867 3933
= 3949 3950
* 17 3907
+ 3952 5
+ 3953 1
+ 3952 8
= 3954 3955
all 3956
spec 23 3848 825
spec 3957 3862 3958
spec 3951 112 3959
subst 3883 3885 3856 3948 3960
refl 3879
law 3962
subst 3882 3878 3856 3961 3963
+ 3875 1
+ 5 3949
= 3965 3966
spec 23 1 825
spec 22 3863 3968
spec 3967 112 3969
subst 3877 3879 3857 3964 3970
= 3824 2780
= 3823 1
+ 3847 364
+ 51 3974
* 13 3975
+ 5 17
+ 3866 512
+ 51 3978
* 3977 3979
= 3980 1
+ 3848 3849
+ 1 3982
+ 3983 3861
+ 3867 3868
+ 5 3985
+ 3986 3872
= 3987 1
+ 3982 3861
+ 1 3989
+ 3985 3872
+ 5 3991
= 3992 8
+ 3985 1
+ 3867 3895
= 3994 3995
spec 3957 3849 3958
spec 3996 3861 3997
refl 3990
law 3999
subst 3993 3989 3863 3998 4000
+ 3986 1
+ 5 3994
= 4002 4003
spec 22 3982 3968
spec 4004 3861 4005
subst 3988 3990 3864 4001 4006
* 1 3975
* 5 3975
+ 4008 4009
* 5 3979
* 17 3979
+ 4011 4012
= 4013 1
+ 3983 4009
+ 3986 4012
= 4016 4002
= 4012 1
* 5 51
* 5 3974
+ 4019 4020
* 17 51
* 17 3978
+ 4022 4023
= 4024 1
+ 5 4020
+ 17 4023
= 4027 25
+ 3866 1
* 17 4029
+ 3869 70
= 4030 4031
* 112 8
+ 148 238
= 4033 4034
all 4035
spec 74 5 825
spec 4036 3847 4037
spec 4032 364 4038
refl 4026
law 4040
subst 4028 4020 3860 4039 4041
+ 1 4023
= 4024 4043
spec 53 5 825
refl 4021
law 4046
subst 4044 4019 5 4045 4047
subst 4025 4026 3861 4042 4048
* 17 216
+ 4022 70
= 4050 4051
spec 4036 51 4037
spec 4052 3974 4053
subst 4018 4021 3861 4049 4054
refl 4015
law 4056
subst 4017 4009 3861 4055 4057
+ 1 4012
= 4013 4059
= 4011 1
* 1 3974
+ 52 4062
* 5 3978
+ 4019 4064
= 4065 1
+ 1 4062
+ 5 4064
= 4068 8
* 5 4029
+ 3867 59
= 4070 4071
spec 74 1 825
spec 73 3847 4073
spec 4072 364 4074
refl 4067
law 4076
subst 4069 4062 3982 4075 4077
+ 1 4064
= 4065 4079
spec 53 1 825
refl 4063
law 4082
subst 4080 52 1 4081 4083
subst 4066 4067 3983 4078 4084
* 5 216
+ 4019 59
= 4086 4087
spec 73 51 4073
spec 4088 3974 4089
subst 4061 4063 3983 4085 4090
refl 4010
law 4092
subst 4060 4008 3983 4091 4093
subst 4014 4015 3984 4058 4094
* 3977 1
+ 59 70
= 4096 4097
spec 80 1 825
spec 79 5 4099
spec 4098 3975 4100
subst 3981 4010 3984 4095 4101
subst 3981 3984 3864 4007 4102
* 13 1969
* 3977 2004
= 4105 4096
= 2004 1
+ 3974 51
+ 3978 51
= 4109 1
+ 51 364
+ 3847 4111
+ 3866 216
+ 51 4029
= 4113 4114
+ 3907 8
+ 3907 1
+ 5 4117
= 4116 4118
all 4119
spec 34 3847 825
spec 4120 51 4121
spec 4115 364 4122
+ 364 51
+ 3847 4124
+ 512 51
+ 3866 4126
= 4127 4029
+ 1 512
= 1012 4129
spec 15 364 825
spec 4130 51 4131
refl 4125
law 4133
subst 4128 4124 4111 4132 4134
+ 3978 1
+ 3866 1012
= 4136 4137
+ 3907 5
+ 4139 1
= 4140 4116
all 4141
spec 23 3847 825
spec 4142 364 4143
spec 4138 51 4144
subst 4110 4125 4112 4135 4145
subst 4110 4112 3975 4123 4146
s 3974
= 1 4109
+ 3974 0
s 4150
+ 3978 0
s 4152
= 4153 193
add0 3974
law 4155
refl 4151
law 4157
subst 4154 4150 3974 4156 4158
addS 3974 0
law 4160
subst 4110 4151 4148 4159 4161
refl 4108
law 4163
subst 4149 4108 4148 4162 4164
= 2004 193
= 2003 1
+ 51 127
* 4168 364
* 4111 512
= 4170 1
+ 364 3847
spec 4130 3847 4131
+ 3510 3847
+ 725 3866
+ 1 3866
= 4175 4176
spec 56 364 825
refl 4174
law 4179
subst 4177 3510 364 4178 4180
* 4111 1
* 364 1
+ 55 4183
= 4182 4184
+ 51 5
* 4186 1
+ 55 59
= 4187 4188
all 4189
spec 80 51 825
spec 4190 127 4191
spec 4185 364 4192
subst 4171 4174 4172 4181 4193
subst 4171 4172 3974 4173 4194
* 1 512
= 2003 4196
= 563 1
+ 127 51
= 996 2784
spec 15 127 825
spec 4200 51 4201
= 1 4124
= 4124 1
+ 127 0
s 4205
+ 364 0
s 4207
= 4208 193
add0 127
law 4210
refl 4206
law 4212
subst 4209 4205 127 4211 4213
addS 127 0
law 4215
subst 4204 4206 561 4214 4216
refl 4199
law 4218
subst 4203 4199 561 4217 4219
subst 4198 4199 4168 4202 4220
refl 1968
law 4222
subst 4197 561 4168 4221 4223
subst 4167 4169 3974 4195 4224
refl 1969
law 4226
subst 4166 1968 3974 4225 4227
subst 4107 4148 4108 4165 4228
subst 4107 4108 3975 4147 4229
refl 4104
law 4231
subst 4106 1969 3975 4230 4232
= 3823 2009
spec 3357 1 3358
refl 3819
law 4236
subst 4234 8 13 4235 4237
subst 3973 4104 3976 4233 4238
subst 3973 3976 3864 4103 4239
refl 3820
law 4241
subst 3972 3819 3864 4240 4242
subst 3859 3865 3857 3971 4243
subst 3858 3820 3857 4244 4242
+ 3854 3983
+ 3870 127
+ 3869 4247
+ 17 4248
+ 4249 3986
= 4250 1
+ 3849 3853
+ 3848 4252
+ 1 4253
+ 5 4254
+ 3868 4248
+ 3867 4256
+ 5 4257
+ 17 4258
= 4259 1
+ 5 4253
+ 1 4261
+ 17 4257
+ 5 4263
= 4264 8
= 4263 1
+ 5 4252
+ 3848 4267
+ 17 4256
+ 3867 4269
= 4270 3888
+ 17 3895
+ 3868 25
= 4272 4273
+ 5 113
= 3923 4275
all 4276
spec 34 5 825
spec 4277 3849 4278
spec 4274 3853 4279
refl 4268
law 4281
subst 4271 4267 3855 4280 4282
+ 17 3888
+ 3867 25
= 4284 4285
spec 4277 3848 4278
spec 4286 4252 4287
subst 4266 4268 3856 4283 4288
refl 4262
law 4290
subst 4265 4261 3856 4289 4291
spec 4277 1 4278
spec 32 4253 4293
subst 4260 4262 3857 4292 4294
+ 3853 3983
+ 5 4296
+ 4248 3986
+ 17 4298
= 4299 25
= 4298 1
+ 3849 3852
+ 3848 4302
+ 1 4303
+ 3850 4304
+ 3868 4247
+ 3867 4306
+ 5 4307
+ 3869 4308
= 4309 1
+ 3850 4303
+ 1 4311
+ 3869 4307
+ 5 4313
= 4314 8
= 4313 1
+ 3850 4302
+ 3848 4317
+ 3869 4306
+ 3867 4319
= 4320 3888
+ 3869 3895
+ 3869 1
+ 3868 4323
= 4322 4324
+ 3908 1
+ 5 4326
= 3911 4327
all 4328
spec 34 3850 825
spec 4329 3849 4330
spec 4325 3852 4331
refl 4318
law 4333
subst 4321 4317 4252 4332 4334
+ 3869 3888
+ 3867 4323
= 4336 4337
spec 4329 3848 4330
spec 4338 4302 4339
subst 4316 4318 4253 4335 4340
refl 4312
law 4342
subst 4315 4311 4253 4341 4343
+ 3869 8
+ 5 4323
= 4345 4346
spec 4329 1 4330
spec 4347 4303 4348
subst 4310 4312 4254 4344 4349
+ 3852 3983
+ 3850 4351
+ 4247 3986
+ 3869 4353
= 4354 4323
= 4353 1
+ 3849 112
+ 3848 4357
+ 1 4358
+ 3851 4359
+ 3868 127
+ 3867 4361
+ 5 4362
+ 3870 4363
= 4364 1
+ 3851 4358
+ 1 4366
+ 3870 4362
+ 5 4368
= 4369 8
= 4368 1
+ 3851 4357
+ 3848 4372
+ 3870 4361
+ 3867 4374
= 4375 3888
+ 3870 3895
+ 3868 3904
= 4377 4378
* 112 519
+ 4380 8
+ 4380 1
+ 5 4382
= 4381 4383
all 4384
spec 34 3851 825
spec 4385 3849 4386
spec 4379 112 4387
refl 4373
law 4389
subst 4376 4372 4302 4388 4390
+ 3870 3888
+ 3867 3904
= 4392 4393
spec 4385 3848 4386
spec 4394 4357 4395
subst 4371 4373 4303 4391 4396
refl 4367
law 4398
subst 4370 4366 4303 4397 4399
+ 3870 8
+ 5 3904
= 4401 4402
spec 4385 1 4386
spec 4403 4358 4404
subst 4365 4367 4304 4400 4405
+ 112 3983
+ 3851 4407
+ 127 3986
+ 3870 4409
= 4410 3904
= 4409 1
+ 112 3982
+ 1 4413
+ 127 3985
+ 5 4415
= 4416 8
= 4415 1
+ 112 3849
+ 3848 4419
+ 127 3868
+ 3867 4421
= 4422 3888
= 128 2780
spec 15 112 825
spec 4424 3849 4425
refl 4420
law 4427
subst 4423 4419 4357 4426 4428
+ 127 3888
+ 3867 128
= 4430 4431
+ 364 8
+ 5 996
= 4433 4434
all 4435
spec 34 112 825
spec 4436 3848 4437
spec 4432 3849 4438
subst 4418 4420 4358 4429 4439
refl 4414
law 4441
subst 4417 4413 4358 4440 4442
+ 127 8
+ 5 128
= 4444 4445
spec 4436 1 4437
spec 4446 3982 4447
subst 4412 4414 4359 4443 4448
refl 4408
law 4450
subst 4411 4407 4359 4449 4451
+ 4247 1
+ 3870 128
= 4453 4454
+ 4380 5
+ 4456 1
= 4457 4381
all 4458
spec 23 3851 825
spec 4459 112 4460
spec 4455 3983 4461
subst 4356 4408 4360 4452 4462
subst 4356 4360 4304 4406 4463
refl 4352
law 4465
subst 4355 4351 4304 4464 4466
+ 4248 1
+ 3869 4453
= 4468 4469
spec 3913 3852 3914
spec 4470 3983 4471
subst 4301 4352 4305 4467 4472
subst 4301 4305 4254 4350 4473
refl 4297
law 4475
subst 4300 4296 4254 4474 4476
+ 4249 1
+ 17 4468
= 4478 4479
spec 3925 3853 3926
spec 4480 3983 4481
subst 4251 4297 4255 4477 4482
subst 4251 4255 3857 4295 4483
+ 3854 2605
+ 4249 3837
= 4486 4478
= 3837 1
* 3975 1
* 3979 5
= 4490 1
* 3974 1
+ 55 4492
* 51 5
* 3978 5
+ 4494 4495
= 4496 1
+ 1 4492
+ 5 4495
= 4499 8
= 4495 1
* 3847 1
+ 4502 4183
* 3866 5
* 512 5
+ 4504 4505
= 4506 1
+ 3848 4183
+ 3867 4505
= 4509 3888
* 512 1
= 4511 4196
spec 66 364 825
spec 4512 1 4513
refl 4508
law 4515
subst 4510 4183 3849 4514 4516
+ 1 4505
= 4506 4518
= 4504 1
* 127 3849
* 364 3868
= 4522 1
* 1 127
* 4524 364
* 3851 1
* 5 4183
= 4526 4527
spec 86 1 825
spec 85 127 4529
spec 4528 364 4530
* 127 1
* 4532 364
* 364 5
* 4534 512
= 4535 4196
= 4183 3849
spec 66 127 825
spec 4537 1 4538
refl 4533
law 4540
subst 4536 4532 4524 4539 4541
= 1 4535
* 4534 1
* 364 59
= 4544 4545
* 4505 1
* 512 59
= 4547 4548
all 4549
spec 86 127 825
spec 4550 1 4551
spec 4546 364 4552
subst 4543 4533 4521 4553 4541
subst 4523 4533 4525 4542 4554
subst 4523 4525 3848 4531 4555
* 127 4183
* 364 4505
= 4558 4183
refl 4557
law 4560
subst 4559 4183 3849 4514 4561
* 3866 1
* 364 4511
= 4563 4564
spec 4550 364 4551
spec 4565 1 4566
subst 4520 4557 4521 4562 4567
subst 4520 4521 3848 4556 4568
refl 4503
law 4570
subst 4519 4502 3848 4569 4571
subst 4507 4508 3982 4517 4572
* 3978 1
+ 4563 4511
= 4574 4575
* 4139 1
* 3907 1
+ 4578 59
= 4577 4579
all 4580
spec 80 3847 825
spec 4581 364 4582
spec 4576 1 4583
subst 4501 4503 3982 4573 4584
refl 4498
law 4586
subst 4500 4492 3982 4585 4587
+ 1 4495
= 4496 4589
spec 56 1 825
refl 4493
law 4592
subst 4590 55 1 4591 4593
subst 4497 4498 3983 4588 4594
* 3979 1
+ 55 4574
= 4596 4597
spec 4190 3974 4191
spec 4598 1 4599
subst 4491 4493 3983 4595 4600
= 3837 64
subst 4602 1969 3975 4230 3840
subst 4488 4489 3983 4601 4603
refl 4485
law 4605
subst 4487 2605 3983 4604 4606
+ 1 3837
= 3845 4608
= 3833 1
= 3833 2780
= 3832 1
= 3832 70
refl 3826
law 4614
subst 4613 1969 3975 4230 4615
subst 4612 4009 3861 4055 4616
refl 3827
law 4618
subst 4611 3826 3861 4617 4619
subst 4610 3891 3854 3929 4620
+ 3827 2605
refl 4622
law 4623
subst 4609 3827 3854 4621 4624
subst 3846 4485 4246 4607 4625
subst 3846 4246 3857 4484 4626
subst 3846 3857 3820 4245 4627
subst 3835 2605 17 3844 4628
subst 3825 3827 512 3831 4629
mp 3821 3822 4630
intro 4631
mp 3818 825 4632
intro 4633
gen 4634
mp 3812 825 4635
intro 4636
dne 4637
mp 3809 825 4638
intro 4639
gen 4640
mp 465 3804 4641
intro 4642
dne 4643
mp 479 3798 4644
intro 4645
intro 4646
intro 4647
gen 4648
gen 4649
gen 4650
gen 4651
gen 4652
mp 489 3791 4653
intro 4654
* 127 112
+ 4656 17
* 666 4657
+ 112 4658
= 4659 1
* 5 112
* 1 4661
* 17 112
* 1 4663
* 112 112
* 17 4665
* 1 4666
+ 17 4663
+ 5 4668
+ 4667 4669
+ 4664 4670
+ 4662 4671
+ 64 4672
* 5 4657
+ 4674 112
* 4675 561
+ 4676 17
= 1 4677
= 4677 1
+ 4667 4668
+ 4664 4680
+ 4662 4681
+ 64 4682
+ 4683 5
* 5 17
* 17 127
* 5 4686
* 112 127
* 5 4688
* 127 127
* 112 4690
* 5 4691
+ 112 4688
+ 4692 4693
+ 4689 4694
+ 4687 4695
+ 4685 4696
+ 4697 17
= 4698 1
+ 4682 5
+ 64 4700
+ 4696 17
+ 4685 4702
+ 4685 1
= 4703 4704
= 4702 1
+ 4681 5
+ 4662 4707
+ 4695 17
+ 4687 4709
+ 4687 1
= 4710 4711
= 4709 1
+ 4680 5
+ 4664 4714
+ 4694 17
+ 4689 4716
+ 4689 1
= 4717 4718
= 4716 1
+ 4668 5
+ 4667 4721
+ 4693 17
+ 4692 4723
+ 4692 1
= 4724 4725
= 4723 1
+ 5 4663
+ 17 4728
+ 112 25
+ 17 113
= 4730 4731
all 4446
spec 34 17 825
spec 4733 5 4734
spec 4732 4663 4735
+ 4663 5
+ 17 4737
+ 4688 17
+ 112 4739
= 4740 113
+ 4688 1
+ 1 4688
= 4742 4743
spec 15 4663 825
spec 4744 5 4745
refl 4738
law 4747
subst 4741 4737 4728 4746 4748
+ 4693 1
+ 112 4742
= 4750 4751
+ 1422 1
= 4753 4444
all 4754
spec 23 17 825
spec 4755 4663 4756
spec 4752 5 4757
subst 4727 4738 4729 4749 4758
subst 4727 4729 4669 4736 4759
refl 4722
law 4761
subst 4726 4721 4669 4760 4762
+ 4694 1
+ 4692 4750
= 4764 4765
* 364 364
* 127 4767
* 17 4768
+ 4769 5
+ 4770 1
+ 4769 8
= 4771 4772
all 4773
spec 23 4667 825
spec 4774 4668 4775
spec 4766 5 4776
subst 4720 4722 4670 4763 4777
refl 4715
law 4779
subst 4719 4714 4670 4778 4780
+ 4695 1
+ 4689 4764
= 4782 4783
* 17 3847
+ 4785 5
+ 4786 1
+ 4785 8
= 4787 4788
all 4789
spec 23 4664 825
spec 4790 4680 4791
spec 4784 5 4792
subst 4713 4715 4671 4781 4793
refl 4708
law 4795
subst 4712 4707 4671 4794 4796
+ 4696 1
+ 4687 4782
= 4798 4799
* 112 364
* 17 4801
+ 4802 5
+ 4803 1
+ 4802 8
= 4804 4805
all 4806
spec 23 4662 825
spec 4807 4681 4808
spec 4800 5 4809
subst 4706 4708 4672 4797 4810
refl 4701
law 4812
subst 4705 4700 4672 4811 4813
+ 4697 1
+ 4685 4798
= 4815 4816
+ 4737 1
+ 4663 8
= 4818 4819
all 4820
spec 23 64 825
spec 4821 4682 4822
spec 4817 5 4823
subst 4699 4701 4673 4814 4824
= 4677 42
= 4676 1
+ 4664 17
+ 64 4828
+ 51 112
* 4829 4830
+ 4689 112
+ 4685 4832
* 4833 4168
= 4834 1
+ 64 4662
+ 4836 4681
+ 4685 4687
+ 4838 1
+ 4685 4711
= 4839 4840
spec 4821 4662 4822
spec 4841 4681 4842
* 64 4830
* 4828 4830
+ 4844 4845
* 4685 4168
* 4832 4168
+ 4847 4848
= 4849 1
+ 4836 4845
+ 4838 4848
= 4852 4839
= 4848 1
+ 4664 4667
+ 4855 4668
+ 4689 4692
+ 4857 1
+ 4689 4725
= 4858 4859
spec 4790 4667 4791
spec 4860 4668 4861
* 4664 4830
* 17 4830
+ 4863 4864
* 4689 4168
* 112 4168
+ 4866 4867
= 4868 1
+ 4855 4864
+ 4857 4867
= 4871 4858
= 4867 1
+ 4022 4663
* 112 51
+ 4875 4688
= 4876 4743
spec 53 17 825
refl 4874
law 4879
subst 4877 4022 17 4878 4880
* 112 216
+ 4875 238
= 4882 4883
* 127 8
* 127 5
+ 4886 4532
= 4885 4887
all 4888
spec 74 17 825
spec 4889 51 4890
spec 4884 112 4891
subst 4873 4874 4668 4881 4892
refl 4870
law 4894
subst 4872 4864 4668 4893 4895
+ 1 4867
= 4868 4897
= 4866 1
* 4664 51
* 4664 112
+ 4900 4901
* 4689 51
* 4689 127
+ 4903 4904
= 4905 1
+ 4664 4901
+ 4689 4904
= 4908 4718
= 4904 1
* 4663 112
* 1 4911
* 4688 127
* 5 4913
= 4914 59
* 4688 1
* 112 4532
= 4916 4917
* 4886 1
* 127 59
= 4919 4920
all 4921
spec 86 17 825
spec 4922 112 4923
spec 4918 112 4924
refl 4912
law 4926
subst 4915 4911 4666 4925 4927
* 4689 1
* 5 4916
= 4929 4930
spec 85 4663 4529
spec 4931 112 4932
subst 4910 4912 4667 4928 4933
refl 4907
law 4935
subst 4909 4901 4667 4934 4936
+ 1 4904
= 4905 4938
spec 53 4664 825
refl 4902
law 4941
subst 4939 4900 4664 4940 4942
subst 4906 4907 4855 4937 4943
* 4689 216
+ 4903 4929
= 4945 4946
* 4785 8
* 4785 5
* 4785 1
+ 4949 4950
= 4948 4951
all 4952
spec 74 4664 825
spec 4953 51 4954
spec 4947 112 4955
subst 4899 4902 4855 4944 4956
refl 4865
law 4958
subst 4898 4863 4855 4957 4959
subst 4869 4870 4856 4896 4960
* 4832 1
+ 4929 238
= 4962 4963
* 4786 1
+ 4950 59
= 4965 4966
all 4967
spec 80 4664 825
spec 4968 17 4969
spec 4964 4830 4970
subst 4854 4865 4856 4961 4971
subst 4854 4856 4681 4862 4972
refl 4851
law 4974
subst 4853 4845 4681 4973 4975
+ 1 4848
= 4849 4977
= 4847 1
* 64 51
* 64 112
+ 4980 4981
* 4685 51
* 4685 127
+ 4983 4984
= 4985 1
+ 64 4981
+ 4685 4984
= 4988 4704
* 4685 1
* 5 70
= 4990 4991
spec 85 5 4529
spec 4992 112 4993
refl 4987
law 4995
subst 4989 4981 4662 4994 4996
+ 1 4984
= 4985 4998
spec 53 64 825
refl 4982
law 5001
subst 4999 4980 64 5000 5002
subst 4986 4987 4836 4997 5003
* 4685 216
+ 4983 4990
= 5005 5006
* 4663 8
* 4663 5
* 4663 1
+ 5009 5010
= 5008 5011
all 5012
spec 74 64 825
spec 5013 51 5014
spec 5007 112 5015
subst 4979 4982 4836 5004 5016
refl 4846
law 5018
subst 4978 4844 4836 5017 5019
subst 4850 4851 4837 4976 5020
* 4833 1
+ 4990 4962
= 5022 5023
* 4737 1
+ 5010 59
= 5025 5026
all 5027
spec 80 64 825
spec 5028 4828 5029
spec 5024 4830 5030
subst 4835 4846 4837 5021 5031
subst 4835 4837 4683 4843 5032
* 4829 283
* 4833 561
= 5035 5022
= 561 1
+ 112 51
spec 4424 51 4425
= 1 4199
= 4199 1
+ 112 0
s 5042
= 4206 193
add0 112
law 5045
refl 5043
law 5047
subst 5044 5042 112 5046 5048
addS 112 0
law 5050
subst 5041 5043 283 5049 5051
refl 5038
law 5053
subst 5040 5038 283 5052 5054
subst 5037 5038 4830 5039 5055
refl 5034
law 5057
subst 5036 283 4830 5056 5058
* 1 561
= 4676 5060
= 4675 1
+ 64 4664
+ 5063 17
+ 4685 4689
+ 5065 1
+ 4685 4718
= 5066 5067
spec 4821 4664 4822
spec 5068 17 5069
= 4675 1623
= 4674 1
* 1 4728
* 5 25
+ 4685 59
= 5074 5075
spec 73 5 4073
spec 5076 4663 5077
= 4674 59
= 4657 1
= 4657 42
= 4532 4524
spec 66 112 825
spec 5082 17 5083
refl 445
law 5085
subst 5081 348 4663 5084 5086
subst 5080 4737 4728 4746 5087
refl 448
law 5089
subst 5079 445 4728 5088 5090
subst 5072 5073 5063 5078 5091
refl 449
law 5093
subst 5071 448 5063 5092 5094
subst 5062 5064 4829 5070 5095
refl 450
law 5097
subst 5061 449 4829 5096 5098
subst 4827 5034 4831 5059 5099
subst 4827 4831 4683 5033 5100
refl 451
law 5102
subst 4826 450 4683 5101 5103
subst 4679 4684 4673 4825 5104
subst 4678 451 4673 5105 5103
+ 4667 4728
+ 4664 5107
+ 4662 5108
+ 64 5109
+ 17 5110
+ 17 4688
+ 4692 5112
+ 4689 5113
+ 4687 5114
+ 4685 5115
+ 112 5116
= 5117 1
+ 17 5109
+ 64 5119
+ 112 5115
+ 4685 5121
= 5122 4704
= 5121 1
+ 17 5108
+ 4662 5125
+ 112 5114
+ 4687 5127
= 5128 4711
= 5127 1
+ 17 5107
+ 4664 5131
+ 112 5113
+ 4689 5133
= 5134 4718
= 5133 1
+ 4667 4729
+ 112 5112
+ 4692 5138
= 5139 4725
refl 5137
law 5141
subst 5140 4729 4669 4736 5142
+ 112 4725
+ 4692 113
= 5144 5145
spec 4733 4667 4734
spec 5146 4728 5147
subst 5136 5137 4670 5143 5148
refl 5132
law 5150
subst 5135 5131 4670 5149 5151
+ 112 4718
+ 4689 113
= 5153 5154
spec 4733 4664 4734
spec 5155 5107 5156
subst 5130 5132 4671 5152 5157
refl 5126
law 5159
subst 5129 5125 4671 5158 5160
+ 112 4711
+ 4687 113
= 5162 5163
spec 4733 4662 4734
spec 5164 5108 5165
subst 5124 5126 4672 5161 5166
refl 5120
law 5168
subst 5123 5119 4672 5167 5169
+ 112 4704
+ 4685 113
= 5171 5172
spec 4733 64 4734
spec 5173 5109 5174
subst 5118 5120 4673 5170 5175
= 4659 113
= 4658 1
* 1 112
+ 1 5179
+ 51 5180
* 5181 4728
* 5 127
+ 5 5183
+ 51 5184
* 5185 5112
= 5186 1
+ 4662 4855
+ 64 5188
+ 4728 5189
+ 4687 4857
+ 4685 5191
+ 5112 5192
= 5193 1
+ 4667 4663
+ 4664 5195
+ 4662 5196
+ 64 5197
+ 5 5198
+ 4692 4688
+ 4689 5200
+ 4687 5201
+ 4685 5202
+ 17 5203
= 5204 1
+ 5 5197
+ 64 5206
+ 17 5202
+ 4685 5208
= 5209 4704
= 5208 1
+ 5 5196
+ 4662 5212
+ 17 5201
+ 4687 5214
= 5215 4711
= 5214 1
+ 5 5195
+ 4664 5218
+ 17 5200
+ 4689 5220
= 5221 4718
+ 17 4725
+ 4692 25
= 5223 5224
spec 4277 4667 4278
spec 5225 4663 5226
refl 5219
law 5228
subst 5222 5218 5107 5227 5229
+ 17 4718
+ 4689 25
= 5231 5232
spec 4277 4664 4278
spec 5233 5195 5234
subst 5217 5219 5108 5230 5235
refl 5213
law 5237
subst 5216 5212 5108 5236 5238
+ 17 4711
+ 4687 25
= 5240 5241
spec 4277 4662 4278
spec 5242 5196 5243
subst 5211 5213 5109 5239 5244
refl 5207
law 5246
subst 5210 5206 5109 5245 5247
+ 17 4704
+ 4685 25
= 5249 5250
spec 4277 64 4278
spec 5251 5197 5252
subst 5205 5207 5110 5248 5253
+ 4663 5189
+ 5 5255
+ 4688 5192
+ 17 5257
= 5258 25
= 5257 1
+ 4663 5188
+ 64 5261
+ 4688 5191
+ 4685 5263
= 5264 4704
= 5263 1
+ 4663 4855
+ 4662 5267
+ 4688 4857
+ 4687 5269
= 5270 4711
= 5269 1
+ 4663 4667
+ 4664 5273
+ 4688 4692
+ 4689 5275
= 5276 4718
spec 4744 4667 4745
refl 5274
law 5279
subst 5277 5273 5195 5278 5280
+ 4688 4718
+ 4689 4742
= 5282 5283
+ 3847 8
+ 3847 1
+ 5 5286
= 5285 5287
all 5288
spec 34 4663 825
spec 5289 4664 5290
spec 5284 4667 5291
subst 5272 5274 5196 5281 5292
refl 5268
law 5294
subst 5271 5267 5196 5293 5295
+ 4688 4711
+ 4687 4742
= 5297 5298
spec 5289 4662 5290
spec 5299 4855 5300
subst 5266 5268 5197 5296 5301
refl 5262
law 5303
subst 5265 5261 5197 5302 5304
+ 4688 4704
+ 4685 4742
= 5306 5307
spec 5289 64 5290
spec 5308 5188 5309
subst 5260 5262 5198 5305 5310
refl 5256
law 5312
subst 5259 5255 5198 5311 5313
+ 5112 1
+ 17 4742
= 5315 5316
spec 3925 4663 3926
spec 5317 5189 5318
subst 5194 5256 5199 5314 5319
subst 5194 5199 5110 5254 5320
* 51 4728
* 5180 4728
+ 5322 5323
* 51 5112
* 5184 5112
+ 5325 5326
= 5327 1
+ 4728 5323
+ 5112 5326
= 5330 5315
= 5326 1
+ 4662 4667
+ 5063 5333
+ 4687 4692
+ 5065 5335
= 5336 1
+ 4664 5333
+ 64 5338
+ 4689 5335
+ 4685 5340
= 5341 4704
+ 4689 4711
+ 4687 4718
= 5343 5344
+ 4785 1
+ 5 5346
= 4788 5347
all 5348
spec 34 4664 825
spec 5349 4662 5350
spec 5345 4667 5351
refl 5339
law 5353
subst 5342 5338 5188 5352 5354
spec 5068 5333 5069
subst 5337 5339 5189 5355 5356
* 5179 4728
+ 5073 5358
* 5 5112
* 5183 5112
+ 5360 5361
= 5362 1
+ 5063 5358
+ 5065 5361
= 5365 5066
= 5361 1
* 5179 5
* 5179 4663
+ 5368 5369
* 5183 17
* 5183 4688
+ 5371 5372
= 5373 1
+ 4662 5369
+ 4687 5372
= 5376 4711
= 5372 1
* 112 4663
* 1 5379
* 127 4688
* 5 5381
= 5382 59
= 5381 1
* 348 112
* 4656 127
= 5386 4524
refl 5385
law 5388
subst 5387 348 4663 5084 5389
= 1 5386
* 4656 1
* 127 238
= 5392 5393
all 4546
spec 86 112 825
spec 5395 17 5396
spec 5394 112 5397
subst 5391 5385 5379 5398 5389
subst 5384 5385 4911 5390 5399
subst 5384 4911 4666 4925 5400
refl 5380
law 5402
subst 5383 5379 4666 5401 5403
* 5183 1
* 5 4532
= 5405 5406
spec 85 112 4529
spec 5407 4663 5408
subst 5378 5380 4667 5404 5409
refl 5375
law 5411
subst 5377 5369 4667 5410 5412
+ 1 5372
= 5373 5414
= 5371 1
* 1 148
* 5 146
= 5418 59
spec 5082 5 5083
refl 5417
law 5421
subst 5419 148 4661 5420 5422
spec 5407 5 5408
subst 5416 5417 4662 5423 5424
refl 5370
law 5426
subst 5415 5368 4662 5425 5427
subst 5374 5375 5333 5413 5428
* 5183 25
+ 5371 5405
= 5430 5431
* 17 364
* 5433 8
* 5433 5
* 5433 1
+ 5435 5436
= 5434 5437
all 5438
spec 74 5179 825
spec 5439 5 5440
spec 5432 4663 5441
subst 5367 5370 5333 5429 5442
refl 5364
law 5444
subst 5366 5358 5333 5443 5445
+ 1 5361
= 5362 5447
refl 5359
law 5449
subst 5448 5073 5063 5078 5450
subst 5363 5364 5334 5446 5451
* 5184 1
+ 59 5405
= 5453 5454
spec 79 5179 4099
spec 5455 4728 5456
subst 5332 5359 5334 5452 5457
subst 5332 5334 5189 5357 5458
refl 5329
law 5460
subst 5331 5323 5189 5459 5461
+ 1 5326
= 5327 5463
= 5325 1
* 51 4663
+ 4494 5466
* 51 4688
+ 3558 5468
= 5469 1
+ 5 5466
+ 17 5468
= 5472 25
spec 56 4663 825
refl 5471
law 5475
subst 5473 5466 4663 5474 5476
+ 1 5468
= 5469 5478
spec 56 5 825
refl 5467
law 5481
subst 5479 4494 5 5480 5482
subst 5470 5471 4728 5477 5483
* 51 25
+ 3558 55
= 5485 5486
* 51 8
+ 4494 55
= 5488 5489
all 5490
spec 74 51 825
spec 5491 5 5492
spec 5487 4663 5493
subst 5465 5467 4728 5484 5494
refl 5324
law 5496
subst 5464 5322 4728 5495 5497
subst 5328 5329 5190 5462 5498
* 5185 1
+ 55 5453
= 5500 5501
spec 4190 5180 4191
spec 5502 4728 5503
subst 5187 5324 5190 5499 5504
subst 5187 5190 5110 5321 5505
* 5181 445
* 5185 4657
= 5508 5500
refl 5507
law 5510
subst 5509 445 4728 5088 5511
* 1 4657
= 4658 5513
= 666 1
+ 5180 51
+ 5184 51
= 5517 1
+ 51 5179
+ 1 5519
+ 5 216
+ 51 8
= 5521 5522
spec 34 1 825
spec 33 51 5524
spec 5523 5179 5525
+ 5179 51
+ 1 5527
+ 5183 51
+ 5 5529
= 5530 8
+ 5183 1
+ 1 5183
= 5532 5533
spec 15 5179 825
spec 5534 51 5535
refl 5528
law 5537
subst 5531 5527 5519 5536 5538
+ 5184 1
+ 5 5532
= 5540 5541
spec 22 5179 3968
spec 5542 51 5543
subst 5518 5528 5520 5539 5544
subst 5518 5520 5181 5526 5545
s 5180
= 1 5517
+ 5180 0
s 5549
+ 5184 0
s 5551
= 5552 193
add0 5180
law 5554
refl 5550
law 5556
subst 5553 5549 5180 5555 5557
addS 5180 0
law 5559
subst 5518 5550 5547 5558 5560
refl 5516
law 5562
subst 5548 5516 5547 5561 5563
= 666 193
= 568 1
* 4830 1
* 4168 5
= 5568 1
+ 55 238
+ 4494 4886
= 5571 1
+ 1 238
+ 5 4886
= 5574 8
spec 5082 1 5083
refl 5573
law 5577
subst 5575 238 5179 5576 5578
+ 1 4886
= 5571 5580
refl 5570
law 5582
subst 5581 55 1 4591 5583
subst 5572 5573 5180 5579 5584
* 4168 1
+ 55 4532
= 5586 5587
spec 4190 112 4191
spec 5588 1 5589
subst 5569 5570 5180 5585 5590
= 568 64
refl 288
law 5593
subst 5592 283 4830 5056 5594
subst 5566 5567 5180 5591 5595
refl 444
law 5597
subst 5565 288 5180 5596 5598
subst 5515 5547 5516 5564 5599
subst 5515 5516 5181 5546 5600
refl 446
law 5602
subst 5514 444 5181 5601 5603
subst 5178 5507 5182 5512 5604
subst 5178 5182 5110 5506 5605
refl 447
law 5607
subst 5177 446 5110 5606 5608
subst 4660 5111 4673 5176 5609
subst 4660 4673 451 5106 5610
gen 5611
gen 5612
gen 5613
gen 5614
mp 456 4655 5615
intro 5616
imp 423 3388
all 5618
imp 5619 89
all 5620
imp 5621 89
imp 204 5622
all 5623
spec 5623 1 825
spec 92 1 825
mp 92 5625 5626
intro 5627
imp 287 3388
all 5629
imp 5630 89
all 5631
imp 5632 89
imp 379 5633
imp 5623 5634
all 5635
= 7 0
imp 5637 89
all 5638
imp 5639 89
imp 5640 434
all 5641
imp 5642 89
all 5643
imp 5644 89
imp 97 5645
ind 5623
* 6 112
s 5648
* 5649 1
* 303 0
s 5651
= 5650 5652
imp 5653 89
all 5654
imp 5655 89
imp 5640 5656
all 5657
spec 5643 0 825
spec 181 1 825
imp 97 186
imp 1859 5661
= 665 17
imp 5663 89
all 5664
imp 5665 89
imp 108 1899
imp 5666 5667
all 5668
spec 125 193 825
spec 5669 0 5670
spec 5662 1 5671
mp 5640 5672 825
spec 97 1 825
mp 97 5673 5674
mp 180 5660 5675
intro 5676
dne 5677
intro 5678
gen 5679
mp 5658 5659 5680
intro 5681
intro 5682
mp 5646 5647 5683
spec 1245 5 1247
mp 102 5685 1249
mp 379 5686 825
mp 204 825 5687
= 7 561
imp 5689 89
all 5690
imp 5691 89
* 2004 17
s 5693
= 3398 5694
imp 5695 89
all 5696
imp 5697 89
imp 5692 5698
all 5699
imp 5700 89
all 5701
imp 5702 89
* 384 5
= 5704 3601
imp 5705 89
all 5706
imp 5707 89
imp 5708 89
all 5709
= 169 112
imp 5711 89
all 5712
imp 5713 89
= 113 112
imp 5715 89
all 5716
imp 5717 89
* 514 5
= 5719 3612
imp 5720 89
all 5721
imp 5722 89
imp 5723 89
all 5724
imp 5725 89
imp 3379 5726
imp 3539 5727
imp 2002 5728
imp 1995 5729
imp 833 2052
imp 229 5731
all 5732
* 685 5
s 3644
= 5734 5735
imp 5736 89
all 5737
imp 5738 89
imp 5739 89
all 5740
imp 5741 89
imp 379 5742
imp 2141 5743
imp 5733 5744
imp 2048 5745
all 5746
= 216 519
imp 5748 89
all 5749
imp 5750 89
= 59 690
imp 5752 89
all 5753
imp 5754 89
imp 363 5755
imp 229 5756
all 5757
* 775 5
* 2217 1
s 5760
= 5759 5761
imp 5762 89
all 5763
imp 5764 89
imp 5765 89
all 5766
imp 5767 89
imp 379 5768
imp 375 5769
imp 5758 5770
imp 5751 5771
all 5772
all 5773
spec 400 112 825
spec 5774 17 5775
spec 5747 17 5776
spec 5730 5 5777
mp 359 5778 825
mp 371 5779 825
spec 92 17 825
mp 5718 5780 5781
mp 5714 5782 825
= 7 563
imp 5784 89
all 5785
imp 5786 89
* 3733 17
s 5788
= 3759 5789
imp 5790 89
all 5791
imp 5792 89
imp 5787 5793
all 5794
imp 5795 89
all 5796
imp 5797 89
= 7 894
imp 5799 89
all 5800
imp 5801 89
* 2318 1
* 2349 17
s 5804
= 5803 5805
imp 5806 89
all 5807
imp 5808 89
imp 5802 5809
all 5810
imp 5811 89
all 5812
imp 5813 89
* 127 5789
+ 5815 17
* 3733 5816
s 5817
= 3759 5818
imp 5819 89
all 5820
imp 5821 89
imp 5787 5822
all 5823
* 17 3601
+ 5825 1
spec 5812 5826 825
* 775 1
= 5828 5
imp 5829 89
all 5830
imp 5831 89
s 3837
* 3447 5833
* 112 5833
+ 5835 5
* 2004 5836
s 5837
= 1 5818
* 3733 1
s 5840
* 127 5841
+ 5842 1
* 3733 5843
s 5844
* 3735 5841
= 5845 5846
* 2349 1
s 5848
* 5 5849
+ 5850 1
* 2349 5851
s 5852
* 2349 5
s 5854
* 5855 5849
= 5853 5856
all 5857
spec 411 2004 825
spec 5858 112 5859
spec 5847 5 5860
refl 5838
law 5862
subst 5839 5838 5834 5861 5863
= 1 127
imp 5865 89
* 3735 5789
= 3759 5867
imp 5868 89
all 5869
imp 5870 89
* 2349 364
s 5872
= 5828 5873
imp 5874 89
all 5875
imp 5876 89
* 5873 5
= 5828 5878
imp 5879 89
all 5880
imp 5881 89
imp 5877 5882
= 3692 17
imp 5884 89
all 5885
imp 5886 89
= 3692 69
imp 5888 89
all 5889
imp 5890 89
imp 5887 5891
all 5892
* 193 512
s 5894
spec 249 5895 825
spec 5893 3447 5896
spec 5883 5833 5897
= 7 364
imp 5899 89
all 5900
imp 5901 89
= 5803 5873
imp 5903 89
all 5904
imp 5905 89
imp 1173 5906
spec 5907 1 825
spec 209 127 3331
spec 252 1 825
spec 251 127 5910
mp 5787 5911 825
mp 1345 5909 5912
mp 5866 5913 825
mp 5902 5908 5914
mp 3763 5898 5915
mp 5871 825 5916
intro 5917
* 2349 112
s 5919
* 5873 5920
= 5803 5921
imp 5922 89
all 5923
imp 5924 89
subst 1085 1 127 825 1165
* 896 1
= 5927 5
imp 5928 89
all 5929
imp 5930 89
* 5833 3447
= 1 5867
* 3735 1
* 1 3735
= 5934 5935
spec 66 3447 825
spec 5936 5833 5937
refl 5834
law 5939
subst 5933 5834 5932 5938 5940
* 865 1
= 5942 5789
imp 5943 89
all 5944
imp 5945 89
= 5927 5920
imp 5947 89
all 5948
imp 5949 89
* 5920 5
= 5927 5951
imp 5952 89
all 5953
imp 5954 89
imp 5950 5955
* 1632 780
s 5957
* 5958 1
= 5959 17
imp 5960 89
all 5961
imp 5962 89
= 5959 69
imp 5964 89
all 5965
imp 5966 89
imp 5963 5967
all 5968
spec 249 741 825
spec 5969 5833 5970
spec 5956 3447 5971
* 741 17
= 5973 5833
spec 5944 17 825
mp 5974 5975 825
intro 5976
mp 5946 5972 5977
subst 5931 5932 5834 5941 5978
subst 5925 127 1 5926 5979
mp 5871 825 5980
intro 5981
mp 5866 5918 5982
intro 5983
dne 5984
subst 5832 5834 5838 5864 5985
intro 5986
gen 5987
mp 5824 5827 5988
intro 5989
mp 5814 825 5990
intro 5991
gen 5992
mp 5707 825 5993
intro 5994
dne 5995
mp 5798 825 5996
intro 5997
gen 5998
mp 5710 5783 5999
intro 6000
dne 6001
mp 5703 825 6002
intro 6003
gen 6004
mp 5621 5688 6005
intro 6006
dne 6007
intro 6008
intro 6009
gen 6010
mp 5636 5684 6011
mp 5624 5628 6012
intro 6013
intro 6014
gen 6015
gen 6016
mp 443 5617 6017
intro 6018
s 148
* 17 6020
+ 6021 5
* 112 6022
s 6023
= 6024 1
* 17 17
* 5 6026
* 1 6027
* 1 17
+ 6029 4685
+ 6028 6030
+ 51 6031
s 348
* 6033 6020
= 1 6034
= 6034 1
+ 51 4685
+ 51 6029
* 6037 6038
+ 51 4663
+ 51 4661
* 6040 6041
= 6042 1
+ 6028 4685
+ 6038 6044
* 5 4666
+ 6046 4663
+ 6041 6047
= 6048 1
+ 6029 6044
+ 51 6050
+ 4661 6047
+ 51 6052
= 6053 216
+ 6046 1
+ 4661 6055
+ 4661 1
+ 6046 6057
= 6056 6058
+ 4686 8
+ 4686 1
+ 5 6061
= 6060 6062
all 6063
spec 34 6029 825
spec 6064 6028 6065
spec 6059 4685 6066
refl 6051
law 6068
subst 6054 6050 6031 6067 6069
+ 6041 1
+ 51 6057
= 6071 6072
+ 4186 1
= 6074 5522
all 6075
spec 23 51 825
spec 6076 6029 6077
spec 6073 6044 6078
subst 6049 6051 6032 6070 6079
* 51 6038
* 4685 6038
+ 6081 6082
* 51 6041
* 4663 6041
+ 6084 6085
= 6086 1
+ 6038 6082
+ 6041 6085
= 6089 6071
= 6085 1
+ 4685 6028
+ 4663 1
+ 1 4663
= 6093 6094
spec 15 4685 825
spec 6095 6028 6096
* 4685 6029
+ 4983 6098
* 4663 51
* 4663 4661
+ 6100 6101
= 6102 1
+ 4685 6098
+ 4663 6101
= 6105 6093
= 6101 1
* 1 6026
* 5 6108
* 5 4665
* 17 6110
= 6111 1
* 64 6026
spec 4992 6026 4993
* 59 6026
* 69 4665
* 1 4665
= 6116 6117
= 70 6029
spec 66 5 825
spec 6119 1 6120
refl 6115
law 6122
subst 6118 59 64 6121 6123
= 1 6116
* 148 1
* 112 59
= 6126 6127
all 6128
spec 86 5 825
spec 6129 1 6130
spec 84 6026 6131
subst 6125 6115 6109 6132 6123
subst 6112 6115 6113 6124 6133
subst 6112 6113 6028 6114 6134
* 17 6029
* 5 6136
* 112 4661
* 17 6138
= 6139 70
= 6138 1
* 6029 17
* 4661 1
* 5 238
= 6143 6144
spec 85 17 4529
spec 6145 17 6146
* 70 17
* 148 112
= 6149 5179
= 238 5179
spec 66 17 825
spec 6151 1 6152
refl 6148
law 6154
subst 6150 70 6029 6153 6155
= 1 6149
spec 4922 1 4923
spec 6128 17 6158
subst 6157 6148 6136 6159 6155
subst 6141 6148 6142 6156 6160
subst 6141 6142 6108 6147 6161
refl 6137
law 6163
subst 6140 6136 6108 6162 6164
* 17 238
= 5010 6166
spec 6129 17 6130
spec 6167 6029 6168
subst 6107 6137 6109 6165 6169
subst 6107 6109 6028 6135 6170
refl 6104
law 6172
subst 6106 6098 6028 6171 6173
+ 1 6101
= 6102 6175
spec 53 4685 825
refl 6099
law 6178
subst 6176 4983 4685 6177 6179
subst 6103 6104 6092 6174 6180
* 4663 216
+ 6100 5010
= 6182 6183
* 4688 8
* 4688 5
+ 6186 4916
= 6185 6187
all 6188
spec 74 4685 825
spec 6189 51 6190
spec 6184 6029 6191
subst 6091 6099 6092 6181 6192
subst 6091 6092 6044 6097 6193
refl 6088
law 6195
subst 6090 6082 6044 6194 6196
+ 1 6085
= 6086 6198
= 6084 1
* 51 51
* 51 6029
+ 6201 6202
* 51 4661
+ 6201 6204
= 6205 1
+ 51 6202
+ 51 6204
= 6208 216
spec 56 6029 825
refl 6207
law 6211
subst 6209 6202 6029 6210 6212
+ 1 6204
= 6205 6214
spec 56 51 825
refl 6203
law 6217
subst 6215 6201 51 6216 6218
subst 6206 6207 6038 6213 6219
* 51 216
+ 6201 55
= 6221 6222
spec 5491 51 5492
spec 6223 6029 6224
subst 6200 6203 6038 6220 6225
refl 6083
law 6227
subst 6199 6081 6038 6226 6228
subst 6087 6088 6045 6197 6229
* 6040 1
+ 55 5010
= 6231 6232
spec 4190 4685 4191
spec 6233 6038 6234
subst 6043 6083 6045 6230 6235
subst 6043 6045 6032 6080 6236
* 6037 402
* 6040 6020
= 6239 6231
= 6020 1
+ 6029 51
+ 1 4661
= 6057 6243
spec 15 6029 825
spec 6244 51 6245
s 6029
+ 4661 51
= 1 6248
= 6248 1
+ 6029 0
s 6251
+ 4661 0
s 6253
= 6254 193
add0 6029
law 6256
refl 6252
law 6258
subst 6255 6251 6029 6257 6259
addS 6029 0
law 6261
subst 6250 6252 6247 6260 6262
refl 6242
law 6264
subst 6249 6242 6247 6263 6265
= 6020 193
refl 402
law 6268
subst 6267 70 6029 6153 6269
subst 6241 6247 6242 6266 6270
subst 6241 6242 6038 6246 6271
refl 6238
law 6273
subst 6240 402 6038 6272 6274
* 1 6020
= 6034 6276
= 6033 1
+ 4685 51
spec 6095 51 6096
s 4685
+ 4663 51
= 1 6282
= 6282 1
+ 4685 0
s 6285
+ 4663 0
s 6287
= 6288 193
add0 4685
law 6290
refl 6286
law 6292
subst 6289 6285 4685 6291 6293
addS 4685 0
law 6295
subst 6284 6286 6281 6294 6296
refl 6279
law 6298
subst 6283 6279 6281 6297 6299
= 6033 193
spec 6151 5 6152
refl 407
law 6303
subst 6301 69 4685 6302 6304
subst 6278 6281 6279 6300 6305
subst 6278 6279 6037 6280 6306
refl 408
law 6308
subst 6277 407 6037 6307 6309
subst 6036 6238 6039 6275 6310
subst 6036 6039 6032 6237 6311
subst 6035 408 6032 6312 6309
+ 6031 51
+ 4661 4663
+ 6046 6315
+ 6316 51
= 6317 1
+ 51 6030
+ 6028 6319
+ 6046 216
+ 51 6055
= 6321 6322
* 17 4691
+ 6324 8
+ 6324 1
+ 5 6326
= 6325 6327
all 6328
spec 34 6028 825
spec 6329 51 6330
spec 6323 6030 6331
+ 6030 51
+ 6028 6333
+ 6315 51
+ 6046 6335
= 6336 6055
= 6335 1
+ 6029 6037
+ 4661 216
= 6340 6072
spec 6064 51 6065
spec 6341 4685 6342
+ 6029 6279
+ 4661 6282
= 6345 6057
refl 6344
law 6347
subst 6346 6279 6037 6280 6348
+ 6315 1
+ 4661 6093
= 6350 6351
+ 4686 5
+ 6353 1
= 6354 6060
all 6355
spec 23 6029 825
spec 6356 4685 6357
spec 6352 51 6358
subst 6338 6344 6339 6349 6359
subst 6338 6339 6319 6343 6360
refl 6334
law 6362
subst 6337 6333 6319 6361 6363
+ 6316 1
+ 6046 6350
= 6365 6366
+ 6324 5
+ 6368 1
= 6369 6325
all 6370
spec 23 6028 825
spec 6371 6030 6372
spec 6367 51 6373
subst 6318 6334 6320 6364 6374
subst 6318 6320 6032 6332 6375
s 6031
= 1 6317
+ 6031 0
s 6379
+ 6316 0
s 6381
= 6382 193
add0 6031
law 6384
refl 6380
law 6386
subst 6383 6379 6031 6385 6387
addS 6031 0
law 6389
subst 6318 6380 6377 6388 6390
refl 6314
law 6392
subst 6378 6314 6377 6391 6393
= 6024 193
= 6023 1
* 1 4685
+ 6397 5
+ 1 6398
* 17 6399
* 5 4663
+ 6401 17
+ 5 6402
* 112 6403
= 6404 1
* 17 6398
+ 70 6406
* 112 6402
+ 148 6408
= 6409 1
+ 6029 6406
+ 4661 6408
= 6412 6057
= 6408 1
* 17 6397
+ 6415 69
* 112 6401
+ 6417 348
= 6418 1
+ 6028 69
+ 6046 348
= 6421 6055
refl 6420
law 6423
subst 6422 69 4685 6302 6424
+ 1 348
= 6418 6426
= 6417 1
* 17 4685
* 1 6429
* 5 5379
= 6431 59
= 5379 1
* 4685 17
spec 6167 17 6168
* 69 17
= 5385 5179
refl 6436
law 6438
subst 6437 69 4685 6302 6439
= 1 5385
* 348 1
* 112 70
= 6442 6443
spec 4922 5 4923
spec 6444 17 6445
subst 6441 6436 6429 6446 6439
subst 6433 6436 6434 6440 6447
subst 6433 6434 6027 6435 6448
refl 6430
law 6450
subst 6432 6429 6027 6449 6451
* 6029 4685
spec 6145 4685 6146
* 70 4685
* 148 4663
= 6456 4664
refl 6455
law 6458
subst 6457 70 6029 6153 6459
= 1 6456
spec 6128 4685 6158
subst 6461 6455 6415 6462 6459
subst 6428 6455 6453 6460 6463
subst 6428 6453 6430 6454 6464
subst 6428 6430 6028 6452 6465
refl 6416
law 6467
subst 6427 6415 6028 6466 6468
subst 6419 6420 6044 6425 6469
+ 6401 1
* 112 6471
+ 6417 238
= 6472 6473
spec 4889 6397 4890
spec 6474 5 6475
subst 6414 6416 6044 6470 6476
refl 6411
law 6478
subst 6413 6406 6044 6477 6479
+ 1 6408
= 6409 6481
refl 6407
law 6483
subst 6482 70 6029 6153 6484
subst 6410 6411 6050 6480 6485
spec 4889 1 4890
spec 4035 6398 6487
subst 6405 6407 6050 6486 6488
subst 6405 6050 6031 6067 6489
= 6023 238
= 6022 1
+ 6398 1
+ 6402 5
= 6494 1
+ 6397 13
+ 6401 8
+ 5 6471
= 6497 6498
* 17 4688
+ 6500 8
+ 6500 1
+ 5 6502
= 6501 6503
all 6504
spec 34 6397 825
spec 6505 1 6506
spec 6499 5 6507
+ 6397 8
+ 6401 18
= 6510 6471
refl 6509
law 6512
subst 6511 8 13 4235 6513
+ 6402 1
+ 6401 25
= 6515 6516
+ 6500 5
+ 6518 1
= 6519 6501
all 6520
spec 23 6397 825
spec 6521 5 6522
spec 6517 1 6523
subst 6495 6509 6496 6514 6524
subst 6495 6496 6399 6508 6525
= 6022 13
= 6021 1
* 5 6038
* 17 6041
= 6530 1
+ 5 6397
spec 3357 6397 3358
* 5 6029
+ 4019 6534
* 17 4661
+ 4022 6536
= 6537 1
+ 5 6534
+ 17 6536
= 6540 25
= 6536 1
* 64 17
spec 4992 17 4993
* 59 17
* 69 112
= 6546 5179
refl 6545
law 6548
subst 6547 59 64 6121 6549
= 1 6546
spec 84 17 6131
subst 6551 6545 6534 6552 6549
subst 6542 6545 6543 6550 6553
subst 6542 6543 6397 6544 6554
refl 6539
law 6556
subst 6541 6534 6397 6555 6557
+ 1 6536
= 6537 6559
refl 6535
law 6561
subst 6560 4019 5 4045 6562
subst 6538 6539 6532 6558 6563
spec 4052 6029 4053
subst 6531 6535 6532 6564 6565
subst 6531 6532 6398 6533 6566
= 6021 70
refl 403
law 6569
subst 6568 402 6038 6272 6570
subst 6528 6529 6398 6567 6571
refl 404
law 6573
subst 6527 403 6398 6572 6574
subst 6492 6493 6399 6526 6575
refl 405
law 6577
subst 6491 404 6399 6576 6578
subst 6396 6400 6031 6490 6579
refl 406
law 6581
subst 6395 405 6031 6580 6582
subst 6025 6377 6314 6394 6583
subst 6025 6314 6032 6376 6584
subst 6025 6032 408 6313 6585
gen 6586
gen 6587
gen 6588
mp 412 6019 6589
intro 6590
* 756 5
* 741 1
s 6593
= 6592 6594
imp 6595 89
all 6596
imp 6597 89
imp 6598 89
all 6599
imp 6600 89
= 58 364
imp 6602 89
all 6603
spec 2001 193 825
spec 220 1 825
mp 220 6605 6606
= 113 127
imp 6608 89
all 6609
imp 6610 89
imp 635 186
imp 1821 6612
spec 5669 17 5670
spec 6613 112 6614
+ 193 5
= 6616 17
spec 421 5 825
+ 6 17
= 6619 1
+ 51 13
+ 168 5
= 1 6622
= 6622 1
+ 51 17
+ 6625 5
= 6626 1
+ 51 18
= 6628 216
refl 5522
law 6630
subst 6629 8 13 4235 6631
+ 6625 1
+ 51 25
= 6633 6634
spec 6076 5 6077
spec 6635 1 6636
subst 6627 5522 6621 6632 6637
= 6622 13
= 168 1
+ 5 51
spec 3357 51 3358
+ 17 51
= 1 6643
= 6643 1
+ 5 0
s 6646
+ 17 0
s 6648
= 6649 193
add0 5
law 6651
refl 6647
law 6653
subst 6650 6646 5 6652 6654
addS 5 0
law 6656
subst 6645 6647 6 6655 6657
refl 6641
law 6659
subst 6644 6641 6 6658 6660
subst 6640 6641 4186 6642 6661
refl 7
law 6663
subst 6639 6 4186 6662 6664
subst 6624 6074 6621 6638 6665
subst 6623 7 6621 6666 6664
+ 216 5
spec 6076 1 6077
spec 6075 5 6669
= 6619 42
= 6 1
+ 1 51
spec 15 1 825
spec 14 51 6674
= 1 6641
= 6641 1
+ 1 0
s 6678
= 6647 193
add0 1
law 6681
refl 6679
law 6683
subst 6680 6678 1 6682 6684
addS 1 0
law 6686
subst 6677 6679 193 6685 6687
refl 6673
law 6689
subst 6676 6673 193 6688 6690
subst 6672 6673 216 6675 6691
refl 6616
law 6693
subst 6671 193 216 6692 6694
subst 6620 6668 6621 6670 6695
subst 6620 6621 7 6667 6696
subst 6620 7 17 825 6697
mp 6617 6618 6698
intro 6699
mp 423 6615 6700
mp 6611 6701 825
mp 3379 6607 6702
* 1099 5
s 5942
= 6704 6705
imp 6706 89
all 6707
imp 6708 89
imp 6709 89
all 6710
imp 6711 89
* 756 1
* 755 755
* 755 6714
s 6715
= 6713 6716
imp 6717 89
all 6718
= 216 755
imp 6720 89
all 6721
imp 6722 89
spec 346 380 825
= 216 568
imp 6725 89
all 6726
imp 6727 89
imp 229 6728
imp 3547 6729
spec 236 168 825
spec 6730 364 6731
mp 3543 6732 3579
mp 2048 6733 825
mp 6723 6724 6734
* 1128 5
s 5927
= 6736 6737
imp 6738 89
all 6739
imp 6740 89
imp 6741 89
all 6742
imp 6743 89
* 561 17
* 561 1098
* 6745 6746
+ 6747 5
* 1099 6748
= 6749 6705
imp 6750 89
all 6751
imp 6752 89
* 283 5
* 283 755
* 6754 6755
+ 6756 1
spec 6742 6757 825
* 756 6757
* 741 6756
s 6760
= 6759 6761
spec 6751 6756 825
= 6749 1
* 756 6756
+ 6765 6713
* 1099 6747
+ 6767 6704
= 6768 1
+ 6765 6716
* 1098 1098
* 1098 6771
s 6772
+ 6767 6773
= 6774 1
* 513 6756
s 6776
+ 6765 6777
* 2056 6747
s 6779
+ 6767 6780
= 6781 1
+ 756 513
* 6783 6756
s 6784
+ 1099 2056
* 6786 6747
s 6787
* 1 6747
s 6789
= 6788 6790
= 1 865
= 865 1
+ 283 168
* 6794 512
s 6795
+ 561 283
* 6797 519
s 6798
= 6799 1
+ 755 513
s 6801
= 1 6786
+ 1099 1
+ 1098 1
s 6805
= 6804 6806
spec 11 755 825
spec 6807 513 6808
refl 6783
law 6810
subst 6803 6783 6802 6809 6811
= 6799 193
* 6797 1
+ 571 288
= 6814 6815
+ 563 5
* 6817 1
+ 2796 59
= 6818 6819
all 6820
spec 80 283 825
spec 6821 168 6822
spec 6816 512 6823
refl 6796
law 6825
subst 6813 6795 6801 6824 6826
subst 6800 6802 6783 6812 6827
* 1 519
s 6829
= 865 6830
+ 283 17
s 6832
= 1 6797
addS 283 17
law 6835
refl 6794
law 6837
subst 6834 6794 6833 6836 6838
= 563 193
+ 561 112
= 1 6841
refl 6832
law 6843
subst 6842 6832 127 825 6844
refl 561
law 6846
subst 6840 127 6832 6845 6847
subst 4198 6833 6794 6839 6848
refl 741
law 6850
subst 6831 561 6794 6849 6851
subst 6793 6796 6783 6828 6852
subst 6792 741 6783 6853 6851
refl 6785
law 6855
subst 6791 6783 741 6854 6856
+ 6765 6776
s 6858
+ 6767 6779
s 6860
= 6861 193
= 1 6787
* 6786 1
* 1099 1
* 2056 1
+ 6865 6866
= 6864 6867
+ 1128 5
* 6869 1
* 1128 1
+ 6871 59
= 6870 6872
all 6873
spec 80 756 825
spec 6874 513 6875
spec 6868 6756 6876
refl 6784
law 6878
subst 6863 6784 6858 6877 6879
refl 6859
law 6881
subst 6862 6858 6784 6880 6882
addS 6765 6776
law 6884
subst 6782 6859 6785 6883 6885
subst 6782 6785 6761 6857 6886
+ 6767 193
= 6774 6888
= 1 6779
= 6779 1
* 168 6754
* 512 6755
* 6892 6893
* 519 6746
* 1 6895
= 6896 6772
* 283 6745
= 1 6898
= 6898 1
* 168 5
* 283 6901
* 283 17
* 561 6903
= 6904 571
refl 6902
law 6906
subst 6905 6901 512 825 6907
+ 6401 4661
+ 4685 6909
+ 5 6910
= 1 6904
= 6904 1
+ 5 4685
* 4830 6914
* 4168 4668
= 6916 1
+ 6914 6909
+ 4668 1
+ 17 6093
= 6919 6920
spec 3925 4685 3926
spec 6921 6909 6922
* 51 6914
* 112 6914
+ 6924 6925
* 51 4668
* 127 4668
+ 6927 6928
= 6929 1
+ 6914 6925
+ 4668 6928
= 6932 6919
= 6928 1
+ 4661 6401
+ 1 4686
= 6061 6936
spec 15 4661 825
spec 6937 6401 6938
* 112 4685
+ 148 6940
* 127 4663
+ 146 6942
= 6943 1
+ 4661 6940
+ 4686 6942
= 6946 6061
= 6942 1
* 5 348
* 17 4656
= 6950 70
refl 6949
law 6952
subst 6951 348 4663 5084 6953
* 4661 17
* 4686 1
* 17 4532
= 6956 6957
spec 6129 112 6130
spec 6958 17 6959
* 148 17
* 146 112
= 6962 5179
refl 6961
law 6964
subst 6963 148 4661 5420 6965
= 1 6962
* 146 1
* 127 70
= 6968 6969
spec 5395 5 5396
spec 6970 17 6971
subst 6967 6961 6940 6972 6965
subst 6948 6961 6955 6966 6973
subst 6948 6955 6949 6960 6974
subst 6948 6949 6401 6954 6975
refl 6945
law 6977
subst 6947 6940 6401 6976 6978
+ 1 6942
= 6943 6980
refl 6941
law 6982
subst 6981 148 4661 5420 6983
subst 6944 6945 6935 6979 6984
* 127 25
+ 146 4532
= 6986 6987
* 364 8
+ 4534 4183
= 6989 6990
all 6991
spec 74 112 825
spec 6992 5 6993
spec 6988 4685 6994
subst 6934 6941 6935 6985 6995
subst 6934 6935 6909 6939 6996
refl 6931
law 6998
subst 6933 6925 6909 6997 6999
+ 1 6928
= 6929 7001
= 6927 1
* 51 4685
+ 4494 7004
+ 3558 5466
= 7006 1
+ 5 7004
+ 17 5466
= 7009 25
spec 56 4685 825
refl 7008
law 7012
subst 7010 7004 4685 7011 7013
+ 1 5466
= 7006 7015
refl 7005
law 7017
subst 7016 4494 5 5480 7018
subst 7007 7008 6914 7014 7019
spec 5487 4685 5493
subst 7003 7005 6914 7020 7021
refl 6926
law 7023
subst 7002 6924 6914 7022 7024
subst 6930 6931 6918 7000 7025
spec 5588 6914 5589
subst 6917 6926 6918 7026 7027
subst 6917 6918 6911 6923 7028
* 4830 6901
* 4168 6903
= 7031 5586
= 6903 1
* 6625 5
* 4830 17
= 7035 1
+ 4494 69
+ 3558 348
= 7038 1
+ 5 69
+ 17 348
= 7041 25
refl 7040
law 7043
subst 7042 69 4685 6302 7044
= 7038 6426
refl 7037
law 7047
subst 7046 4494 5 5480 7048
subst 7039 7040 6914 7045 7049
= 5567 5570
spec 4190 17 4191
spec 7051 5 7052
subst 7036 7037 6914 7050 7053
= 6903 6029
= 283 1
spec 1624 51 1625
= 1 5038
= 5038 1
= 5043 193
add0 17
law 7061
refl 6649
law 7063
subst 7060 6648 17 7062 7064
addS 17 0
law 7066
subst 7059 6649 168 7065 7067
refl 6643
law 7069
subst 7058 6643 168 7068 7070
subst 7056 6643 6625 7057 7071
refl 6901
law 7073
subst 7055 168 6625 7072 7074
subst 7033 7034 6914 7054 7075
refl 7030
law 7077
subst 7032 6901 6914 7076 7078
* 1 6903
= 6904 7080
subst 7081 283 4830 5056 6907
subst 6913 7030 6915 7079 7082
subst 6913 6915 6911 7029 7083
subst 6912 6902 6911 7084 6907
+ 5 4661
* 6625 7086
+ 17 4686
* 4830 7088
= 7089 1
+ 4685 6401
+ 7086 7091
+ 4663 6500
+ 7088 7093
= 7094 1
+ 4661 7091
+ 5 7096
+ 4686 7093
+ 17 7098
= 7099 25
= 7098 1
+ 4685 6935
+ 4686 6500
+ 4663 7103
= 7104 6093
refl 7102
law 7106
subst 7105 6935 6909 6939 7107
+ 4686 6093
+ 4663 6061
= 7109 7110
+ 4801 8
+ 4801 1
+ 5 7113
= 7112 7114
all 7115
spec 34 4661 825
spec 7116 4685 7117
spec 7111 6401 7118
subst 7101 7102 6910 7108 7119
refl 7097
law 7121
subst 7100 7096 6910 7120 7122
+ 7088 1
+ 17 6061
= 7124 7125
spec 3925 4661 3926
spec 7126 7091 7127
subst 7095 7097 6911 7123 7128
* 51 7086
* 17 7086
+ 7130 7131
* 51 7088
* 112 7088
+ 7133 7134
= 7135 1
+ 7086 7131
+ 7088 7134
= 7138 7124
= 7134 1
+ 69 6536
* 112 4686
+ 348 7142
= 7143 1
+ 4685 6536
+ 4663 7142
= 7146 6093
= 7142 1
* 4685 112
spec 6167 112 6168
* 348 127
= 7151 4524
refl 6546
law 7153
subst 7152 69 4685 6302 7154
= 1 7151
spec 6444 112 6445
subst 7156 6546 6536 7157 7154
subst 7148 6546 7149 7155 7158
subst 7148 7149 6401 7150 7159
refl 7145
law 7161
subst 7147 6536 6401 7160 7162
+ 1 7142
= 7143 7164
refl 7141
law 7166
subst 7165 69 4685 6302 7167
subst 7144 7145 7091 7163 7168
* 112 25
+ 348 238
= 7170 7171
spec 4889 5 4890
spec 7172 4661 7173
subst 7140 7141 7091 7169 7174
refl 7137
law 7176
subst 7139 7131 7091 7175 7177
+ 1 7134
= 7135 7179
= 7133 1
+ 4494 6204
* 51 4686
+ 3558 7183
= 7184 1
+ 5 6204
+ 17 7183
= 7187 25
spec 56 4661 825
refl 7186
law 7190
subst 7188 6204 4661 7189 7191
+ 1 7183
= 7184 7193
refl 7182
law 7195
subst 7194 4494 5 5480 7196
subst 7185 7186 7086 7192 7197
spec 5487 4661 5493
subst 7181 7182 7086 7198 7199
refl 7132
law 7201
subst 7180 7130 7086 7200 7202
subst 7136 7137 7092 7178 7203
spec 7051 7086 7052
subst 7090 7132 7092 7204 7205
subst 7090 7092 6911 7129 7206
* 6625 6754
* 4830 6745
= 7209 5567
= 6745 1
* 4830 5
* 4168 17
= 7213 1
+ 4494 148
+ 3558 146
= 7216 1
+ 5 148
+ 17 146
= 7219 25
refl 7218
law 7221
subst 7220 148 4661 5420 7222
+ 1 146
= 7216 7224
refl 7215
law 7226
subst 7225 4494 5 5480 7227
subst 7217 7218 7086 7223 7228
spec 5588 5 5589
subst 7214 7215 7086 7229 7230
= 6745 6029
refl 6754
law 7233
subst 7232 283 4830 5056 7234
subst 7211 7212 7086 7231 7235
refl 7208
law 7237
subst 7210 6754 7086 7236 7238
* 1 6745
= 6898 7240
refl 6892
law 7242
subst 7241 168 6625 7072 7243
subst 6900 7208 7087 7239 7244
subst 6900 7087 6911 7207 7245
subst 6900 6911 6902 7085 7246
subst 6900 6902 755 6908 7247
subst 6899 6892 755 7248 7243
* 1098 1
= 7250 6772
= 1 6895
= 6895 1
* 512 283
* 7254 755
* 519 561
* 7256 1098
* 1 1098
= 7257 7258
* 519 1
= 7260 6829
spec 66 512 825
spec 7261 283 7262
refl 7255
law 7264
subst 7259 7254 755 7263 7265
= 1 7257
* 7256 1
* 519 571
= 7268 7269
* 690 5
* 7271 1
* 690 59
= 7272 7273
all 7274
spec 86 512 825
spec 7275 283 7276
spec 7270 755 7277
subst 7267 7255 6893 7278 7265
subst 7253 7255 6714 7266 7279
refl 6893
law 7281
subst 7252 6893 6714 7280 7282
refl 6715
law 7284
subst 7251 6714 6893 7283 7285
subst 6897 755 6892 7249 7286
* 6745 1
* 2056 7288
* 6898 7260
= 7289 7290
* 3661 59
* 690 1
* 568 7293
= 7292 7294
all 7295
* 2792 59
* 1308 70
= 7297 7298
all 7299
all 7300
spec 354 168 825
spec 7301 512 7302
spec 7296 6754 7303
spec 7291 6755 7304
subst 6891 6894 6715 7287 7305
refl 6776
law 7307
subst 6890 6776 6715 7306 7308
refl 6770
law 7310
subst 6889 6715 6776 7309 7311
subst 6775 6778 6761 6887 7312
+ 6767 1
= 6768 7314
refl 6766
law 7316
subst 7315 6713 6716 825 7317
subst 6769 6770 6761 7313 7318
+ 6747 1
* 1099 7320
+ 6767 6865
= 7321 7322
* 1128 8
+ 6736 6871
= 7324 7325
all 7326
spec 74 756 825
spec 7327 6756 7328
spec 7323 1 7329
subst 6764 6766 6761 7319 7330
mp 6762 6763 7331
intro 7332
mp 6753 6758 7333
intro 7334
mp 6744 825 7335
intro 7336
gen 7337
mp 6719 6735 7338
intro 7339
dne 7340
mp 6712 825 7341
intro 7342
gen 7343
mp 6604 6703 7344
intro 7345
dne 7346
mp 6601 825 7347
intro 7348
gen 7349
mp 378 825 7350
intro 7351
dne 7352
intro 7353
intro 7354
intro 7355
intro 7356
gen 7357
gen 7358
gen 7359
gen 7360
mp 401 6591 7361
intro 7362
* 4656 69
= 7364 1
* 112 83
* 112 69
* 127 7367
= 7368 1
* 112 4991
* 146 148
= 1 7371
spec 6970 70 6971
refl 350
law 7374
subst 7372 350 7370 7373 7375
= 7368 4532
= 7367 1
* 17 148
= 1 7379
= 7379 1
= 7379 70
refl 4991
law 7383
subst 7382 70 6029 6153 7384
subst 7381 6534 6397 6555 7385
subst 7380 4991 6397 7386 7384
* 17 64
= 6940 1
* 1 69
= 6949 59
refl 7390
law 7392
subst 7391 69 4685 6302 7393
* 6029 5
spec 6145 5 6146
* 70 5
= 6961 6029
refl 7397
law 7399
subst 7398 70 6029 6153 7400
= 1 6961
spec 6128 5 6158
subst 7402 7397 7388 7403 7400
subst 7389 7397 7395 7401 7404
subst 7389 7395 7390 7396 7405
subst 7389 7390 6397 7394 7406
= 7367 238
refl 83
law 7409
subst 7408 59 64 6121 7410
subst 7378 7388 6397 7407 7411
subst 7378 6397 4991 7387 7412
refl 7366
law 7414
subst 7377 83 4991 7413 7415
subst 7369 7370 350 7376 7416
spec 5394 59 5397
subst 7365 7366 350 7417 7418
gen 7419
gen 7420
gen 7421
gen 7422
mp 355 7363 7423
intro 7424
spec 337 1 825
mp 229 7426 825
* 168 1
* 17 6026
s 7429
= 7428 7430
imp 7431 89
all 7432
imp 7433 89
s 59
* 6 7435
= 7436 341
spec 7432 7435 825
s 64
* 193 7439
* 1 1
* 1 7441
s 7442
= 7440 7443
subst 851 5 193 825 1083
* 6 5
s 7446
* 790 7447
= 7448 1
+ 7441 7442
+ 7441 7450
+ 7441 7451
+ 1 7452
+ 1 7453
+ 1 7454
+ 51 7455
+ 51 7456
* 193 193
* 193 7458
s 7459
* 6 6
* 6 7461
s 7462
= 1 7463
= 7463 1
+ 7456 51
+ 339 340
+ 339 7467
+ 339 7468
+ 5 7469
+ 5 7470
+ 5 7471
+ 51 7472
+ 7473 51
= 7474 1
+ 7455 51
+ 51 7476
+ 7472 51
+ 51 7478
= 7479 216
= 7478 1
+ 51 7454
+ 1 7482
spec 5523 7454 5525
+ 7454 51
+ 1 7485
+ 7471 51
+ 5 7487
= 7488 8
= 7487 1
+ 51 7453
+ 1 7491
spec 5523 7453 5525
+ 7453 51
+ 1 7494
+ 7470 51
+ 5 7496
= 7497 8
= 7496 1
+ 51 7452
+ 1 7500
spec 5523 7452 5525
+ 7452 51
+ 1 7503
+ 7469 51
+ 5 7505
= 7506 8
= 7505 1
+ 51 7451
+ 7441 7509
+ 339 216
+ 339 1
+ 51 7512
= 7511 7513
+ 6026 8
+ 6026 1
+ 5 7516
= 7515 7517
all 7518
spec 34 7441 825
spec 7519 51 7520
spec 7514 7451 7521
+ 7451 51
+ 7441 7523
+ 7468 51
+ 339 7525
= 7526 7512
= 7525 1
+ 51 7450
+ 7441 7529
spec 7514 7450 7521
+ 7450 51
+ 7441 7532
+ 7467 51
+ 339 7534
= 7535 7512
= 7534 1
+ 51 7442
+ 7441 7538
spec 7514 7442 7521
+ 7442 51
+ 7441 7541
+ 340 51
+ 339 7543
= 7544 7512
+ 340 1
+ 1 340
= 7546 7547
spec 15 7442 825
spec 7548 51 7549
refl 7542
law 7551
subst 7545 7541 7538 7550 7552
+ 7467 1
+ 339 7546
= 7554 7555
+ 6026 5
+ 7557 1
= 7558 7515
all 7559
spec 23 7441 825
spec 7560 7442 7561
spec 7556 51 7562
subst 7537 7542 7539 7553 7563
subst 7537 7539 7529 7540 7564
refl 7533
law 7566
subst 7536 7532 7529 7565 7567
+ 7468 1
+ 339 7554
= 7569 7570
spec 7560 7450 7561
spec 7571 51 7572
subst 7528 7533 7530 7568 7573
subst 7528 7530 7509 7531 7574
refl 7524
law 7576
subst 7527 7523 7509 7575 7577
+ 7469 1
+ 339 7569
= 7579 7580
spec 7560 7451 7561
spec 7581 51 7582
subst 7508 7524 7510 7578 7583
subst 7508 7510 7500 7522 7584
refl 7504
law 7586
subst 7507 7503 7500 7585 7587
+ 7470 1
+ 5 7579
= 7589 7590
spec 22 7452 3968
spec 7591 51 7592
subst 7499 7504 7501 7588 7593
subst 7499 7501 7491 7502 7594
refl 7495
law 7596
subst 7498 7494 7491 7595 7597
+ 7471 1
+ 5 7589
= 7599 7600
spec 22 7453 3968
spec 7601 51 7602
subst 7490 7495 7492 7598 7603
subst 7490 7492 7482 7493 7604
refl 7486
law 7606
subst 7489 7485 7482 7605 7607
+ 7472 1
+ 5 7599
= 7609 7610
spec 22 7454 3968
spec 7611 51 7612
subst 7481 7486 7483 7608 7613
subst 7481 7483 7456 7484 7614
refl 7477
law 7616
subst 7480 7476 7456 7615 7617
+ 7473 1
+ 51 7609
= 7619 7620
spec 6076 7455 6077
spec 7621 51 7622
subst 7475 7477 7457 7618 7623
s 7456
= 1 7474
+ 7456 0
s 7627
+ 7473 0
s 7629
= 7630 193
add0 7456
law 7632
refl 7628
law 7634
subst 7631 7627 7456 7633 7635
addS 7456 0
law 7637
subst 7475 7628 7625 7636 7638
refl 7466
law 7640
subst 7626 7466 7625 7639 7641
= 7463 193
= 7462 1
+ 1 7441
+ 1 7645
+ 51 7646
* 216 7647
+ 5 339
+ 5 7649
+ 51 7650
* 4186 7651
= 7652 1
+ 1 7451
+ 7647 7654
+ 5 7468
+ 7651 7656
= 7657 1
+ 7646 7654
+ 51 7659
+ 7650 7656
+ 51 7661
= 7662 216
= 7661 1
+ 7645 7654
+ 1 7665
+ 7649 7656
+ 5 7667
= 7668 8
= 7667 1
+ 7441 7654
+ 1 7671
+ 339 7656
+ 5 7673
= 7674 8
+ 339 8
+ 5 7512
= 7676 7677
spec 7519 1 7520
spec 7678 7451 7679
refl 7672
law 7681
subst 7675 7671 7453 7680 7682
+ 7649 1
= 7684 7677
spec 22 7441 3968
spec 7685 7654 7686
subst 7670 7672 7454 7683 7687
refl 7666
law 7689
subst 7669 7665 7454 7688 7690
+ 7650 1
+ 5 7684
= 7692 7693
spec 22 7645 3968
spec 7694 7654 7695
subst 7664 7666 7455 7691 7696
refl 7660
law 7698
subst 7663 7659 7455 7697 7699
+ 7651 1
+ 51 7692
= 7701 7702
spec 6076 7646 6077
spec 7703 7654 7704
subst 7658 7660 7456 7700 7705
* 51 7647
* 1 7647
+ 7707 7708
* 51 7651
* 5 7651
+ 7710 7711
= 7712 1
+ 7647 7708
+ 7651 7711
= 7715 7701
= 7711 1
* 1 7646
+ 52 7718
* 5 7650
+ 4019 7720
= 7721 1
+ 1 7718
+ 5 7720
= 7724 8
= 7720 1
* 1 7645
+ 7441 7727
* 5 7649
+ 339 7729
= 7730 7512
* 5 8
+ 339 59
= 7732 7733
spec 73 1 4073
spec 7734 7441 7735
refl 7728
law 7737
subst 7731 7727 7450 7736 7738
spec 7734 7645 7735
subst 7726 7728 7451 7739 7740
refl 7723
law 7742
subst 7725 7718 7451 7741 7743
+ 1 7720
= 7721 7745
refl 7719
law 7747
subst 7746 52 1 4081 7748
subst 7722 7723 7654 7744 7749
spec 4088 7646 4089
subst 7717 7719 7654 7750 7751
refl 7714
law 7753
subst 7716 7708 7654 7752 7754
+ 1 7711
= 7712 7756
= 7710 1
* 51 7646
+ 6201 7759
* 51 7650
+ 6201 7761
= 7762 1
+ 51 7759
+ 51 7761
= 7765 216
= 7761 1
* 51 7645
+ 55 7768
* 51 7649
+ 4494 7770
= 7771 1
+ 1 7768
+ 5 7770
= 7774 8
= 7770 1
* 51 7441
+ 55 7777
* 51 339
+ 4494 7779
= 7780 1
+ 1 7777
+ 5 7779
= 7783 8
spec 56 7441 825
refl 7782
law 7786
subst 7784 7777 7441 7785 7787
+ 1 7779
= 7780 7789
refl 7778
law 7791
subst 7790 55 1 4591 7792
subst 7781 7782 7645 7788 7793
spec 5491 1 5492
spec 5490 7441 7795
subst 7776 7778 7645 7794 7796
refl 7773
law 7798
subst 7775 7768 7645 7797 7799
+ 1 7770
= 7771 7801
refl 7769
law 7803
subst 7802 55 1 4591 7804
subst 7772 7773 7646 7800 7805
spec 5490 7645 7795
subst 7767 7769 7646 7806 7807
refl 7764
law 7809
subst 7766 7759 7646 7808 7810
+ 1 7761
= 7762 7812
refl 7760
law 7814
subst 7813 6201 51 6216 7815
subst 7763 7764 7647 7811 7816
spec 6223 7646 6224
subst 7758 7760 7647 7817 7818
refl 7709
law 7820
subst 7757 7707 7647 7819 7821
subst 7713 7714 7655 7755 7822
spec 4190 1 4191
spec 4189 7647 7824
subst 7653 7709 7655 7823 7825
subst 7653 7655 7456 7706 7826
* 216 7458
* 4186 7461
= 7829 4187
= 7461 1
* 216 216
* 4186 4186
= 7833 1
+ 216 7645
spec 6075 7645 6669
* 1 216
+ 6221 7837
* 51 4186
* 5 4186
+ 7839 7840
= 7841 1
+ 216 7837
+ 4186 7840
= 7844 6074
= 7840 1
+ 52 7441
+ 4019 339
+ 1 339
= 7848 7849
refl 7847
law 7851
subst 7850 52 1 4081 7852
spec 4088 1 4089
subst 7846 7847 7645 7853 7854
refl 7843
law 7856
subst 7845 7837 7645 7855 7857
+ 1 7840
= 7841 7859
= 7839 1
+ 6201 4494
= 7862 1
+ 51 55
+ 51 4494
= 7865 216
refl 7864
law 7867
subst 7866 55 1 4591 7868
+ 1 4494
= 7862 7870
refl 6222
law 7872
subst 7871 6201 51 6216 7873
subst 7863 7864 216 7869 7874
spec 6223 1 6224
subst 7861 6222 216 7875 7876
refl 7838
law 7878
subst 7860 6221 216 7877 7879
subst 7842 7843 7835 7858 7880
spec 4189 216 7824
subst 7834 7838 7835 7881 7882
subst 7834 7835 7647 7836 7883
* 216 193
* 4186 6
= 7886 4187
refl 7885
law 7888
subst 7887 193 216 6692 7889
* 1 6
= 7461 7891
refl 7458
law 7893
subst 7892 193 216 6692 7894
subst 7831 7885 7832 7890 7895
subst 7831 7832 7647 7884 7896
refl 7828
law 7898
subst 7830 7458 7647 7897 7899
* 1 7461
= 7462 7901
refl 7459
law 7903
subst 7902 193 216 6692 7904
subst 7644 7828 7648 7900 7905
subst 7644 7648 7456 7827 7906
refl 7460
law 7908
subst 7643 7459 7456 7907 7909
subst 7465 7625 7466 7642 7910
subst 7465 7466 7457 7624 7911
subst 7464 7460 7457 7912 7909
+ 51 216
+ 51 7645
* 7914 7915
+ 51 4186
+ 51 7649
* 7917 7918
= 7919 1
+ 1 7654
+ 51 7921
+ 7915 7922
+ 5 7656
+ 51 7924
+ 7918 7925
= 7926 1
+ 7645 7922
+ 51 7928
+ 7649 7925
+ 51 7930
= 7931 216
= 7930 1
+ 7441 7922
+ 1 7934
+ 339 7925
+ 5 7936
= 7937 8
= 7936 1
+ 7441 7921
+ 51 7940
+ 339 7924
+ 51 7942
= 7943 216
= 7942 1
spec 7678 7654 7679
subst 7945 7672 7454 7683 7946
refl 7941
law 7948
subst 7944 7940 7454 7947 7949
spec 7514 7921 7521
subst 7939 7941 7482 7950 7951
refl 7935
law 7953
subst 7938 7934 7482 7952 7954
spec 7685 7922 7686
subst 7933 7935 7483 7955 7956
subst 7933 7483 7456 7484 7957
refl 7929
law 7959
subst 7932 7928 7456 7958 7960
+ 7918 1
+ 51 7684
= 7962 7963
spec 6076 7645 6077
spec 7964 7922 7965
subst 7927 7929 7457 7961 7966
* 51 7915
* 216 7915
+ 7968 7969
* 51 7918
* 4186 7918
+ 7971 7972
= 7973 1
+ 7915 7969
+ 7918 7972
= 7976 7962
= 7972 1
+ 1 7450
+ 7915 7979
+ 5 7467
+ 7918 7981
= 7982 1
+ 7645 7979
+ 51 7984
+ 7649 7981
+ 51 7986
= 7987 216
= 7986 1
+ 7441 7979
+ 1 7990
+ 339 7981
+ 5 7992
= 7993 8
spec 7678 7450 7679
refl 7991
law 7996
subst 7994 7990 7654 7995 7997
spec 7685 7979 7686
subst 7989 7991 7921 7998 7999
refl 7985
law 8001
subst 7988 7984 7921 8000 8002
spec 7964 7979 7965
subst 7983 7985 7922 8003 8004
* 1 7915
+ 7968 8006
* 5 7918
+ 7971 8008
= 8009 1
+ 7915 8006
+ 7918 8008
= 8012 7962
= 8008 1
+ 52 7727
+ 4019 7729
= 8016 1
+ 1 7727
+ 5 7729
= 8019 8
refl 8018
law 8021
subst 8020 7727 7450 7736 8022
+ 1 7729
= 8016 8024
refl 8015
law 8026
subst 8025 52 1 4081 8027
subst 8017 8018 7979 8023 8028
spec 4088 7645 4089
subst 8014 8015 7979 8029 8030
refl 8011
law 8032
subst 8013 8006 7979 8031 8033
+ 1 8008
= 8009 8035
= 7971 1
+ 6201 7768
+ 6201 7770
= 8039 1
+ 51 7768
+ 51 7770
= 8042 216
refl 8041
law 8044
subst 8043 7768 7645 7797 8045
= 8039 7801
refl 8038
law 8048
subst 8047 6201 51 6216 8049
subst 8040 8041 7915 8046 8050
spec 6223 7645 6224
subst 8037 8038 7915 8051 8052
refl 8007
law 8054
subst 8036 7968 7915 8053 8055
subst 8010 8011 7980 8034 8056
spec 4189 7915 7824
subst 7978 8007 7980 8057 8058
subst 7978 7980 7922 8005 8059
refl 7975
law 8061
subst 7977 7969 7922 8060 8062
+ 1 7972
= 7973 8064
refl 7970
law 8066
subst 8065 7968 7915 8053 8067
subst 7974 7975 7923 8063 8068
* 7917 1
+ 55 4187
= 8070 8071
spec 4190 216 4191
spec 8072 7915 8073
subst 7920 7970 7923 8069 8074
subst 7920 7923 7457 7967 8075
* 193 1
s 8077
* 7914 8078
* 7917 7447
= 8080 8070
= 7447 1
+ 7645 51
+ 7649 51
= 8084 1
+ 51 7441
+ 1 8086
spec 5523 7441 5525
+ 7441 51
+ 1 8089
+ 339 51
+ 5 8091
= 8092 8
= 7512 7849
spec 15 7441 825
spec 8094 51 8095
refl 8090
law 8097
subst 8093 8089 8086 8096 8098
spec 7685 51 7686
subst 8085 8090 8087 8099 8100
subst 8085 8087 7915 8088 8101
s 7645
= 1 8084
+ 7645 0
s 8105
+ 7649 0
s 8107
= 8108 193
add0 7645
law 8110
refl 8106
law 8112
subst 8109 8105 7645 8111 8113
addS 7645 0
law 8115
subst 8085 8106 8103 8114 8116
refl 8083
law 8118
subst 8104 8083 8103 8117 8119
= 7447 193
= 7446 1
* 216 1
* 4186 5
= 8124 1
+ 55 7441
+ 4494 339
= 8127 7849
refl 8126
law 8129
subst 8128 55 1 4591 8130
spec 4189 1 7824
subst 8125 8126 7645 8131 8132
= 7446 64
refl 8077
law 8135
subst 8134 193 216 6692 8136
subst 8122 8123 7645 8133 8137
refl 8078
law 8139
subst 8121 8077 7645 8138 8140
subst 8082 8103 8083 8120 8141
subst 8082 8083 7915 8102 8142
refl 8079
law 8144
subst 8081 8078 7915 8143 8145
* 1 7447
= 7448 8147
s 193
= 790 1
+ 216 51
+ 4186 51
= 8152 1
+ 51 6673
+ 51 6641
= 8155 216
refl 8154
law 8157
subst 8156 6673 216 6675 8158
spec 6075 51 6669
subst 8153 8154 7914 8159 8160
s 216
= 1 8152
+ 216 0
s 8164
+ 4186 0
s 8166
= 8167 193
add0 216
law 8169
refl 8165
law 8171
subst 8168 8164 216 8170 8172
addS 216 0
law 8174
subst 8153 8165 8162 8173 8175
refl 8151
law 8177
subst 8163 8151 8162 8176 8178
= 790 193
refl 8149
law 8181
subst 8180 193 216 6692 8182
subst 8150 8162 8151 8179 8183
subst 8150 8151 7914 8161 8184
* 8149 8078
refl 8186
law 8187
subst 8148 8149 7914 8185 8188
subst 7449 8079 7916 8146 8189
subst 7449 7916 7457 8076 8190
subst 7449 7457 7460 7913 8191
subst 7444 193 5 7445 8192
mp 7437 7438 8193
intro 8194
mp 7434 825 8195
intro 8196
gen 8197
mp 196 7427 8198
intro 8199
dne 8200
intro 8201
gen 8202
mp 347 7425 8203
intro 8204
spec 198 1 825
= 0 1
imp 8207 89
imp 229 8208
spec 189 0 825
spec 8209 1 8210
mp 229 8211 825
subst 1085 1 0 825 1165
mp 8207 8212 8213
intro 8214
mp 192 8206 8215
intro 8216
gen 8217
mp 338 8205 8218
intro 8219
imp 316 89
all 8221
= 2585 17
imp 8223 89
all 8224
imp 8225 89
imp 8226 89
imp 616 8227
imp 8228 89
imp 8229 89
all 8230
imp 8231 89
* 193 5
spec 300 8233 825
spec 8232 17 8234
imp 624 89
all 8236
imp 8237 89
spec 8236 1 825
imp 2592 624
* 381 1
+ 8241 5
= 8242 512
imp 8243 89
all 8244
imp 8245 89
imp 8246 89
imp 1481 8247
imp 8248 89
imp 8249 1874
all 8250
= 309 519
imp 8252 89
all 8253
imp 8254 89
imp 8255 89
imp 307 8256
imp 8257 89
= 519 318
imp 8259 89
all 8260
imp 8261 89
imp 8262 89
imp 307 8263
imp 8264 89
imp 8258 8265
all 8266
all 8267
spec 329 112 825
spec 8268 17 8269
spec 8251 5 8270
spec 8240 1 8271
mp 316 8272 825
mp 325 8239 8273
intro 8274
mp 8238 825 8275
intro 8276
gen 8277
mp 8222 8235 8278
intro 8279
dne 8280
gen 8281
gen 8282
gen 8283
mp 336 8220 8284
intro 8285
mp 315 825 2731
intro 8287
dne 8288
mp 307 825 8289
mp 313 825 825
intro 8291
intro 8292
mp 315 825 8293
intro 8294
dne 8295
spec 464 1 825
= 364 1
= 1 2744
subst 8299 309 127 825 2755
subst 8298 309 318 2756 8300
mp 319 8297 8301
intro 8302
mp 466 825 8303
intro 8304
gen 8305
mp 312 8296 8306
intro 8307
dne 8308
mp 322 8290 8309
intro 8310
intro 8311
gen 8312
gen 8313
gen 8314
gen 8315
mp 330 8286 8316
intro 8317
= 289 168
imp 8319 89
all 8320
imp 8321 89
imp 8322 89
imp 287 8323
imp 8324 89
imp 8325 89
all 8326
imp 8327 89
imp 299 8328
all 8329
= 7 168
imp 8331 89
all 8332
imp 8333 89
+ 7428 5
= 8335 0
imp 8336 89
all 8337
imp 8338 89
imp 8339 89
imp 8334 8340
imp 8341 89
imp 8342 89
all 8343
imp 8344 89
ind 299
+ 58 0
= 8347 0
imp 8348 89
all 8349
imp 8350 89
imp 8351 89
imp 220 8352
imp 8353 89
spec 8343 0 825
mp 220 825 6606
* 193 0
+ 8357 0
= 8358 0
spec 8349 0 825
* 6 0
+ 8361 0
= 8362 1
mul0 193
law 8364
add0 8357
law 8366
subst 8363 8357 0 8365 8367
mp 8359 8360 8368
intro 8369
mp 8351 8356 8370
intro 8371
mp 8354 8355 8372
intro 8373
mp 8345 8346 8374
+ 571 5
= 8376 283
imp 8377 89
all 8378
imp 8379 89
imp 8380 89
imp 5692 8381
imp 8382 89
imp 8383 89
all 8384
imp 8385 89
mp 293 825 825
intro 8387
intro 8388
mp 295 825 8389
intro 8390
dne 8391
+ 2796 5
= 8393 561
imp 8394 89
all 8395
imp 8396 89
imp 8397 89
imp 5787 8398
imp 8399 89
imp 8400 89
all 8401
imp 8402 89
= 6 283
imp 8404 89
+ 792 1
= 8406 561
imp 8407 89
all 8408
imp 8409 89
+ 571 168
= 8411 283
imp 8412 89
all 8413
imp 8414 89
imp 8415 89
imp 8410 8416
imp 8417 89
spec 8401 6 825
imp 6640 89
s 283
+ 8421 1
= 8422 5
imp 8423 89
all 8424
imp 8425 89
imp 8420 8426
imp 1899 8427
spec 210 6 825
spec 8428 283 8429
mp 1842 8430 825
mp 8405 8431 825
mp 8410 825 8432
+ 288 6
= 8434 168
spec 8413 1 825
+ 568 168
= 8437 1
s 289
s 2778
= 8440 193
refl 8439
law 8442
subst 8441 289 17 825 8443
addS 288 5
law 8445
subst 8438 8439 168 8444 8446
mp 8435 8436 8447
intro 8448
mp 8415 8433 8449
intro 8450
mp 8418 8419 8451
intro 8452
mp 8403 825 8453
intro 8454
+ 571 0
= 8456 283
imp 8457 89
all 8458
imp 8459 89
imp 8460 89
imp 3547 8461
imp 8462 89
spec 8401 0 825
spec 220 112 825
mp 3547 825 8465
* 283 193
+ 8467 0
= 8468 168
spec 8458 193 825
+ 3224 0
= 8471 1
+ 288 283
= 3068 1
+ 64 1
+ 64 168
= 8475 8476
= 1 561
= 1 168
refl 6
law 8480
subst 8479 6 283 825 8481
refl 283
law 8483
subst 8478 283 6 8482 8484
+ 58 6
refl 8486
law 8487
subst 8477 6 283 8485 8488
subst 8474 8434 168 8447 8489
mulS 283 1
law 8491
add0 8467
law 8493
subst 8472 8467 8473 8492 8494
subst 8472 8473 168 8490 8495
mp 8469 8470 8496
intro 8497
mp 8460 8466 8498
intro 8499
mp 8463 8464 8500
intro 8501
mp 8403 825 8502
intro 8503
mp 8405 8455 8504
intro 8505
dne 8506
mp 8403 825 8507
intro 8508
gen 8509
mp 292 8392 8510
intro 8511
dne 8512
intro 8513
mp 295 825 2957
intro 8515
dne 8516
mp 287 8514 8517
mp 8386 825 8518
intro 8519
gen 8520
mp 298 825 8521
intro 8522
dne 8523
intro 8524
gen 8525
mp 8330 8375 8526
gen 8527
mp 301 8318 8528
intro 8529
= 8 283
imp 8531 89
all 8532
imp 8533 89
imp 8534 268
imp 229 8535
all 8536
imp 8537 272
imp 8538 89
imp 8539 89
imp 229 8540
imp 8541 89
imp 8542 89
all 8543
imp 8544 89
imp 280 8545
all 8546
= 8 0
imp 8548 89
all 8549
imp 8550 89
imp 8551 268
imp 229 8552
all 8553
imp 8554 200
imp 8555 89
imp 8556 89
imp 229 8557
imp 8558 89
imp 8559 89
all 8560
imp 8561 89
ind 280
= 59 168
imp 8564 89
all 8565
imp 8566 89
imp 8551 8567
imp 229 8568
all 8569
imp 102 89
imp 8570 8571
imp 8572 89
imp 8573 89
imp 220 8574
imp 8575 89
spec 8560 193 825
= 216 0
imp 8578 89
all 8579
imp 8580 89
spec 181 0 825
imp 108 229
imp 225 8583
all 8584
spec 125 51 825
spec 8585 1 8586
spec 8584 0 8587
mp 229 8588 825
mp 8551 8589 825
mp 8581 8582 8590
intro 8591
dne 8592
intro 8593
intro 8594
gen 8595
mp 8570 825 8596
mp 102 8597 1249
intro 8598
mp 8573 8356 8599
intro 8600
mp 8576 8577 8601
intro 8602
mp 8562 8563 8603
= 8 561
imp 8605 89
all 8606
imp 8607 89
imp 8608 268
imp 229 8609
all 8610
imp 635 89
imp 8611 8612
imp 8613 89
imp 8614 89
imp 229 8615
imp 8616 89
imp 8617 89
all 8618
imp 8619 89
* 5 168
= 216 8621
imp 8622 89
all 8623
imp 8624 89
* 17 283
= 59 8626
imp 8627 89
all 8628
imp 8629 89
imp 8534 8630
imp 229 8631
all 8632
= 113 8621
imp 8634 89
all 8635
imp 8636 89
imp 8637 89
imp 8633 8638
imp 8639 89
imp 8640 89
imp 8625 8641
imp 8642 89
spec 8618 7891 825
= 216 168
imp 8645 89
all 8646
imp 8647 89
spec 236 1 825
spec 235 6 8649
mp 229 8650 825
spec 220 5 825
mp 8648 8651 8652
mp 8625 825 8653
imp 8479 89
= 70 112
imp 8656 89
all 8657
imp 8658 89
= 70 148
imp 8660 89
all 8661
imp 8662 89
imp 8659 8663
spec 249 1 825
spec 248 5 8665
spec 8664 168 8666
imp 363 416
imp 229 8668
spec 8669 1 825
mp 229 8670 825
spec 251 17 5910
spec 209 168 3331
mp 8534 8673 825
mp 8655 8674 825
mp 287 8672 8675
mp 264 8671 8676
mp 268 8667 8677
mp 8630 825 8678
intro 8679
= 64 8621
spec 8628 5 825
= 6029 8626
subst 1085 1 168 825 1165
* 1 283
= 288 8685
spec 66 168 825
spec 8686 5 8687
subst 8683 168 1 8684 8688
mp 8681 8682 8689
intro 8690
mp 8630 825 8691
intro 8692
mp 8655 8680 8693
intro 8694
dne 8695
intro 8696
intro 8697
gen 8698
mp 8633 825 8699
= 8 8621
imp 8701 89
all 8702
imp 8703 89
spec 1071 1 1072
spec 3494 7891 8705
mp 121 8706 825
spec 259 1 825
spec 258 6 8708
mp 8648 8709 8652
mp 8704 8707 8710
mp 8637 8700 8711
intro 8712
mp 8640 8654 8713
intro 8714
mp 8643 8644 8715
intro 8716
intro 8717
mp 121 825 825
intro 8719
intro 8720
mp 273 825 8721
intro 8722
dne 8723
mp 121 8718 8724
intro 8725
mp 271 825 825
intro 8727
intro 8728
mp 273 825 8729
intro 8730
dne 8731
mp 271 8726 8732
intro 8733
mp 274 825 825
intro 8735
intro 8736
mp 276 825 8737
intro 8738
dne 8739
mp 274 8734 8740
intro 8741
mp 276 825 1799
intro 8743
dne 8744
mp 229 8742 8745
intro 8746
mp 277 8747 825
mp 8620 825 8748
intro 8749
gen 8750
mp 279 825 8751
intro 8752
dne 8753
intro 8754
gen 8755
mp 8547 8604 8756
gen 8757
mp 282 8530 8758
intro 8759
+ 4022 1
= 8761 69
imp 8762 89
all 8763
imp 8764 89
= 25 4022
imp 8766 89
all 8767
imp 8768 89
= 113 4875
imp 8770 89
all 8771
imp 8772 89
+ 4875 1
= 8774 5
imp 8775 89
all 8776
imp 8777 89
imp 8778 121
imp 8773 8779
spec 3495 4019 3496
spec 8780 59 8781
= 5 4019
spec 3338 4019 3339
= 1 4022
refl 4019
law 8786
subst 8785 4019 5 4045 8787
mp 8783 8784 8788
mp 8769 8782 8789
= 8774 148
imp 8791 89
all 8792
imp 8793 89
imp 229 8794
imp 5718 8795
= 147 4886
imp 8797 89
all 8798
imp 8799 89
imp 108 8800
imp 3539 8801
all 8802
= 996 112
imp 8804 89
all 8805
imp 8806 89
* 364 17
+ 8808 1
= 8809 148
imp 8810 89
all 8811
imp 8812 89
imp 108 8813
imp 8807 8814
all 8815
all 8816
spec 157 5 825
spec 8817 5 8818
spec 8803 51 8819
spec 8796 1 8820
mp 1834 8821 1836
mp 229 8822 825
mp 8765 8790 8823
intro 8824
gen 8825
gen 8826
mp 260 8760 8827
intro 8828
+ 6643 1
= 8830 6641
imp 8831 89
all 8832
imp 8833 89
= 4753 18
imp 8835 89
all 8836
imp 8837 89
imp 8838 3492
all 8839
spec 166 5 825
spec 8840 1 8841
spec 164 51 8842
= 169 6641
imp 8844 89
all 8845
imp 8846 89
= 8830 168
imp 8848 89
all 8849
imp 8850 89
+ 5038 1
= 8852 283
imp 8853 89
all 8854
imp 8855 89
= 8852 5
imp 8857 89
all 8858
imp 8859 89
imp 1899 8860
imp 8856 8861
+ 4199 1
= 8863 17
imp 8864 89
all 8865
imp 8866 89
= 8863 5
imp 8868 89
all 8869
imp 8870 89
imp 108 8871
imp 8867 8872
all 8873
spec 125 6641 825
spec 8874 6 8875
spec 8862 6673 8876
= 6641 6
imp 6645 8860
spec 110 6641 825
spec 8879 6 8880
subst 8479 6 4186 6662 8481
subst 6645 4186 6 8882 6642
mp 8878 8881 8883
mp 8851 8877 8884
= 7 6641
imp 8886 89
all 8887
imp 8888 89
= 665 168
imp 8890 89
all 8891
imp 8892 89
imp 186 1899
imp 8893 8894
spec 1908 193 1909
spec 8895 6673 8896
mp 173 8897 825
= 193 6673
imp 6672 186
spec 110 193 825
spec 8900 6673 8901
subst 6676 6673 216 6675 6690
subst 6672 216 6673 8903 6692
mp 8899 8902 8904
mp 8889 8898 8905
mp 8847 8885 8906
mp 8834 8843 8907
intro 8908
gen 8909
gen 8910
mp 253 8829 8911
intro 8912
= 4532 348
imp 8914 89
all 8915
imp 8916 89
* 112 64
= 8918 69
spec 8915 64 825
* 127 4685
= 8921 1
* 238 5
* 4886 17
= 8924 6029
refl 8923
law 8926
subst 8925 238 17 825 8927
= 1 8924
spec 5395 1 5396
spec 4921 5 8930
subst 8929 8923 8918 8931 8927
subst 8922 8923 69 8928 8932
mp 8919 8920 8933
intro 8934
mp 8917 825 8935
intro 8936
gen 8937
mp 241 825 8938
intro 8939
dne 8940
intro 8941
gen 8942
gen 8943
gen 8944
mp 250 8913 8945
intro 8946
+ 6201 1
= 8948 69
imp 8949 89
all 8950
imp 8951 89
= 216 6201
imp 8953 89
all 8954
imp 8955 89
= 8948 5
imp 8957 89
all 8958
imp 8959 89
imp 8960 229
imp 8956 8961
spec 8585 6201 8586
spec 8962 59 8963
= 51 6201
= 51 1
imp 8966 229
spec 110 51 825
spec 8967 6201 8968
= 1 6201
refl 6201
law 8971
subst 8970 6201 51 6216 8972
mp 8965 8969 8973
mp 8956 8964 8974
= 8948 148
imp 8976 89
all 8977
imp 8978 89
imp 229 8979
imp 493 8980
= 3559 4886
imp 8982 89
all 8983
imp 8984 89
imp 108 8985
imp 359 8986
all 8987
spec 3574 5 3575
spec 8988 51 8989
spec 8981 1 8990
mp 225 8991 825
mp 229 8992 825
mp 8952 8975 8993
intro 8994
intro 8995
gen 8996
gen 8997
mp 237 8947 8998
intro 8999
imp 97 220
spec 175 0 825
spec 9001 1 9002
mp 97 9003 5674
gen 9004
mp 221 9000 9005
intro 9006
spec 1908 1 1909
spec 5668 5 9008
spec 2301 1 2302
mp 108 9010 825
mp 187 9011 825
mp 186 9009 9012
mp 204 9013 825
mp 1890 1891 9014
intro 9015
dne 9016
intro 9017
intro 9018
gen 9019
gen 9020
mp 215 9007 9021
intro 9022
mp 192 8206 825
spec 718 1 825
+ 561 5
= 9026 1
= 1 133
refl 135
law 9029
subst 9028 135 17 825 9030
subst 3836 17 135 9031 3843
= 9026 128
+ 51 1623
+ 112 193
+ 127 6
= 1 9036
= 9036 1
+ 112 216
+ 127 4186
= 9040 1
+ 51 113
+ 51 1422
= 9043 216
spec 4424 1 4425
refl 9042
law 9046
subst 9044 113 1623 9045 9047
+ 127 216
+ 51 128
= 9049 9050
spec 4436 51 4437
spec 9051 1 9052
subst 9041 9042 9034 9048 9053
= 9036 128
refl 9035
law 9056
subst 9055 193 216 6692 9057
subst 9038 9039 9034 9054 9058
subst 9037 9035 9034 9059 9057
+ 4830 1
+ 4168 5
= 9062 1
+ 4168 1
= 9064 9050
spec 6076 112 6077
spec 9065 1 9066
subst 9063 9042 9034 9048 9067
= 9026 13
refl 665
law 9070
subst 9069 283 4830 5056 9071
subst 9027 9061 9034 9068 9072
subst 9027 9034 9035 9060 9073
subst 9033 193 5 7445 9074
subst 9027 135 17 9032 9075
mp 5663 9025 9076
intro 9077
mp 720 825 9078
intro 9079
gen 9080
mp 196 9024 9081
intro 9082
dne 9083
mp 5666 825 9084
intro 9085
= 112 1
= 112 113
= 1 5042
refl 6648
law 9090
subst 9089 6648 17 7062 9091
subst 9088 0 1 8213 9092
subst 9087 25 5 825 9093
mp 37 825 9094
intro 9095
dne 9096
mp 5666 825 9097
intro 9098
mp 192 9086 9099
intro 9100
dne 9101
mp 5666 825 9102
intro 9103
gen 9104
mp 107 825 9105
intro 9106
dne 9107
intro 9108
intro 9109
gen 9110
gen 9111
mp 211 9023 9112
intro 9113
imp 186 89
= 8 168
imp 9116 89
all 9117
imp 9118 89
imp 9115 9119
all 9120
imp 206 9121
all 9122
imp 97 89
imp 9124 8551
all 9125
ind 206
mp 97 825 5674
intro 9128
dne 9129
intro 9130
gen 9131
mp 9126 9127 9132
= 25 283
imp 9134 89
all 9135
imp 9136 89
spec 175 1 825
spec 174 17 9138
imp 8612 363
spec 9140 1 825
= 562 6
imp 9142 89
all 9143
imp 9144 89
imp 635 9145
spec 175 17 825
spec 9146 1 9147
mp 121 9148 825
subst 1062 193 5 7445 9149
mp 5666 825 9150
intro 9151
mp 272 9141 9152
mp 264 9139 9153
subst 8608 193 5 7445 9154
mp 9137 825 9155
intro 9156
gen 9157
mp 196 9024 9158
intro 9159
dne 9160
mp 9119 825 9161
intro 9162
spec 97 6 825
subst 8534 0 1 8213 9164
mp 9119 825 9165
intro 9166
mp 192 9163 9167
intro 9168
dne 9169
intro 9170
gen 9171
intro 9172
gen 9173
mp 9123 9133 9174
mp 207 9114 9175
intro 9176
= 193 0
imp 9178 89
= 6 193
imp 9180 89
all 9181
imp 9182 89
imp 9179 9183
imp 198 9184
all 9185
= 0 0
imp 9187 89
= 0 193
imp 9189 89
all 9190
imp 9191 89
imp 9188 9192
ind 198
refl 0
law 9195
mp 9187 825 9196
intro 9197
dne 9198
intro 9199
mp 9193 9194 9200
= 193 193
spec 9181 1 825
refl 193
law 9204
mp 9202 9203 9205
intro 9206
intro 9207
intro 9208
gen 9209
mp 9186 9201 9210
mp 199 9177 9211
intro 9212
mp 186 9009 825
spec 110 1 825
spec 109 5 9215
subst 851 5 1 825 1083
mp 1085 9216 9217
mp 204 9214 9218
mp 1890 1891 9219
intro 9220
intro 9221
gen 9222
gen 9223
mp 190 9213 9224
intro 9225
nz 1
law 9227
+ 5 193
= 9229 6646
+ 1 6
= 9231 6678
= 6 0
imp 9232 9233
+ 1 168
= 9235 13
= 168 5
imp 9236 9237
all 9238
spec 46 193 825
spec 9239 0 9240
spec 9234 5 9241
+ 17 6
= 9243 1
= 1 6648
refl 6646
law 9246
subst 9245 6646 5 6652 9247
subst 6624 5 6646 9248 825
+ 17 4186
= 9250 1
+ 17 216
= 9252 6634
spec 4277 51 4278
spec 9253 1 9254
subst 9251 5522 6621 6632 9255
= 9243 25
refl 9229
law 9258
subst 9257 193 216 6692 9259
subst 9244 5521 6621 9256 9260
subst 9244 6621 7 6667 9261
subst 9244 7 6646 9249 9262
mp 9230 9242 9263
mp 9178 9228 9264
mp 89 825 9265
intro 9266
gen 9267
mp 179 825 9268
intro 9269
dne 9270
intro 9271
gen 9272
mp 182 9226 9273
intro 9274
spec 8891 1 825
+ 283 5
= 9277 193
= 1 135
refl 25
law 9280
subst 9279 25 5 825 9281
subst 851 5 25 9282 1083
= 9277 1
+ 51 42
s 25
s 135
= 1 9287
= 9287 1
+ 42 51
+ 5 112
+ 9291 51
= 9292 1
+ 1 6625
spec 5523 17 5525
+ 1 6643
+ 5 5038
= 9297 8
refl 9296
law 9299
subst 9298 6643 6625 7057 9300
+ 9291 1
= 9302 4275
spec 22 17 3968
spec 9303 51 9304
subst 9293 9296 9294 9301 9305
subst 9293 9294 9285 9295 9306
s 42
= 1 9292
+ 42 0
s 9310
+ 9291 0
s 9312
= 9313 193
add0 42
law 9315
refl 9311
law 9317
subst 9314 9310 42 9316 9318
addS 42 0
law 9320
subst 9293 9311 9308 9319 9321
refl 9290
law 9323
subst 9309 9290 9308 9322 9324
= 9287 193
spec 1624 1 1625
refl 9286
law 9328
subst 9326 25 42 9327 9329
subst 9289 9308 9290 9325 9330
subst 9289 9290 9285 9307 9331
subst 9288 9286 9285 9332 9329
+ 4830 5
= 9334 1
+ 51 135
= 9336 216
refl 6634
law 9338
subst 9337 25 42 9327 9339
= 9061 9042
spec 6076 17 6077
spec 9341 1 9342
subst 9335 6634 9285 9340 9343
= 9277 13
refl 169
law 9346
subst 9345 168 6625 7072 9347
subst 9284 6633 9285 9344 9348
subst 9284 9285 9286 9333 9349
subst 9278 25 5 9283 9350
mp 170 9276 9351
intro 9352
mp 8893 825 9353
intro 9354
gen 9355
mp 107 825 9356
intro 9357
dne 9358
intro 9359
gen 9360
gen 9361
mp 176 9275 9362
intro 9363
spec 130 1 825
+ 113 5
= 9366 18
= 4753 113
= 1422 112
imp 9368 9369
= 1278 8
= 1277 5
imp 9371 9372
all 9373
spec 40 113 825
spec 9374 17 9375
spec 9370 5 9376
+ 1422 17
= 9378 1
+ 1 9291
+ 133 5
= 1 9381
= 9381 1
+ 17 127
+ 9384 5
= 9385 1
+ 5 1623
spec 32 112 4293
+ 17 1422
= 9389 25
refl 4275
law 9391
subst 9390 113 1623 9045 9392
+ 9384 1
+ 17 128
= 9394 9395
spec 3925 112 3926
spec 9396 1 9397
subst 9386 4275 9387 9393 9398
subst 9386 9387 9380 9388 9399
= 9381 13
spec 4424 5 4425
refl 159
law 9403
subst 9401 135 9291 9402 9404
subst 9383 9302 9380 9400 9405
subst 9382 159 9380 9406 9404
+ 1623 5
+ 5 127
+ 9409 17
= 9410 1
+ 1 135
+ 5 133
= 9413 8
refl 9412
law 9415
subst 9414 135 9291 9402 9416
+ 9409 1
= 9418 4445
spec 22 112 3968
spec 9419 5 9420
subst 9411 9412 9380 9417 9421
= 9378 42
refl 9366
law 9424
subst 9423 113 1623 9045 9425
subst 9379 9408 9380 9422 9426
subst 9379 9380 159 9407 9427
subst 9379 159 18 825 9428
mp 9367 9377 9429
mp 114 9365 9430
intro 9431
mp 132 825 9432
intro 9433
gen 9434
mp 162 825 9435
intro 9436
dne 9437
intro 9438
gen 9439
gen 9440
gen 9441
mp 167 9364 9442
intro 9443
* 364 112
+ 9445 1
= 9446 146
imp 9447 89
all 9448
imp 9449 89
* 512 127
+ 9451 1
= 9452 9445
imp 9453 89
all 9454
imp 9455 89
+ 4661 4532
+ 9445 9457
= 9458 146
spec 9454 9457 825
+ 4686 64
+ 9451 9461
= 9462 5179
= 1 3805
refl 475
law 9465
subst 9464 475 127 825 9466
subst 2746 127 475 9467 2748
* 3805 5
+ 4686 9469
+ 9451 9470
* 3805 1
= 9471 9472
= 1 1422
refl 113
law 9475
subst 9474 113 17 825 9476
subst 3836 17 113 9477 3843
= 9471 1
+ 4661 4801
+ 3849 9480
+ 64 9481
* 475 113
* 3805 1422
= 1 9484
= 9484 1
+ 5 364
* 9487 1623
+ 17 512
* 9489 9409
= 9490 1
+ 64 4661
+ 3849 4801
+ 9492 9493
+ 4685 4686
* 127 512
+ 3868 9496
+ 9495 9497
= 9498 1
+ 4661 9493
+ 64 9500
+ 4686 9497
+ 4685 9502
= 9503 4704
+ 4686 3895
+ 3868 6061
= 9505 9506
spec 7116 3849 7117
spec 9507 4801 9508
refl 9501
law 9510
subst 9504 9500 9481 9509 9511
+ 9495 1
+ 4685 6061
= 9513 9514
spec 4821 4661 4822
spec 9515 9493 9516
subst 9499 9501 9482 9512 9517
* 5 1623
* 364 1623
+ 9519 9520
* 17 9409
* 512 9409
+ 9522 9523
= 9524 1
+ 9492 9520
+ 9495 9523
= 9527 9513
= 9523 1
+ 4183 9445
+ 4505 9451
= 9531 1
+ 3849 9445
+ 3868 9451
= 9534 3895
spec 4512 112 4513
refl 9533
law 9537
subst 9535 9445 4801 9536 9538
+ 1 9451
= 9531 9540
refl 9530
law 9542
subst 9541 4183 3849 4514 9543
subst 9532 9533 9493 9539 9544
* 512 8
+ 4505 4511
= 9546 9547
* 519 8
* 519 5
+ 9550 7260
= 9549 9551
all 9552
spec 74 364 825
spec 9553 1 9554
spec 9548 112 9555
subst 9529 9530 9493 9545 9556
refl 9526
law 9558
subst 9528 9520 9493 9557 9559
+ 1 9523
= 9524 9561
= 9522 1
+ 59 4661
+ 69 4686
= 9565 6936
refl 9564
law 9567
subst 9566 59 64 6121 9568
spec 4036 1 4037
spec 72 112 9570
subst 9563 9564 9492 9569 9571
refl 9521
law 9573
subst 9562 9519 9492 9572 9574
subst 9525 9526 9494 9560 9575
* 9489 1
+ 70 4511
= 9577 9578
* 135 1
+ 238 59
= 9580 9581
all 9582
spec 80 5 825
spec 9583 364 9584
spec 9579 1623 9585
subst 9491 9521 9494 9576 9586
subst 9491 9494 9482 9518 9587
* 9487 113
* 9489 1422
= 9590 9577
refl 9589
law 9592
subst 9591 113 1623 9045 9593
* 1 1422
= 9484 9595
spec 4130 5 4131
refl 9483
law 9598
subst 9596 475 9487 9597 9599
subst 9486 9589 9488 9594 9600
subst 9486 9488 9482 9588 9601
subst 9485 9483 9482 9602 9599
+ 3849 4661
+ 64 9604
+ 4801 9605
+ 3868 4686
+ 4685 9607
+ 9496 9608
= 9609 1
+ 4801 9604
+ 64 9611
+ 9496 9607
+ 4685 9613
= 9614 4704
= 9613 1
+ 4801 4661
+ 3849 9617
+ 9496 4686
+ 3868 9619
= 9620 3895
+ 9496 1
+ 1 9496
= 9622 9623
spec 15 4801 825
spec 9624 4661 9625
refl 9618
law 9627
subst 9621 9617 9480 9626 9628
+ 9496 3895
+ 3868 9622
= 9630 9631
* 364 519
+ 9633 8
+ 9633 1
+ 5 9635
= 9634 9636
all 9637
spec 34 4801 825
spec 9638 3849 9639
spec 9632 4661 9640
subst 9616 9618 9481 9629 9641
refl 9612
law 9643
subst 9615 9611 9481 9642 9644
+ 9496 4704
+ 4685 9622
= 9646 9647
spec 9638 64 9639
spec 9648 9604 9649
subst 9610 9612 9482 9645 9650
* 475 1
+ 4661 9652
+ 4801 9653
+ 9496 9470
= 9655 9622
= 9470 1
+ 64 3849
+ 4661 9658
+ 4685 3868
+ 4686 9660
= 9661 1
+ 4661 3849
+ 64 9663
+ 4686 3868
+ 4685 9665
= 9666 4704
spec 6937 3849 6938
refl 9664
law 9669
subst 9667 9663 9604 9668 9670
+ 4686 4704
= 9672 9514
spec 7116 64 7117
spec 9673 3849 9674
subst 9662 9664 9605 9671 9675
= 9470 6061
= 9469 1
* 9487 1
* 9489 5
= 9680 1
+ 59 4183
+ 69 4505
= 9683 1
+ 64 4183
+ 4685 4505
= 9686 4704
refl 9685
law 9688
subst 9687 4183 3849 4514 9689
= 9683 4518
refl 9682
law 9692
subst 9691 59 64 6121 9693
subst 9684 9685 9658 9690 9694
spec 9579 1 9585
subst 9681 9682 9658 9695 9696
= 9469 64
refl 9652
law 9699
subst 9698 475 9487 9597 9700
subst 9678 9679 9658 9697 9701
refl 9653
law 9703
subst 9677 9652 9658 9702 9704
subst 9657 9659 9605 9676 9705
refl 9654
law 9707
subst 9656 9653 9605 9706 9708
+ 1 9470
= 9471 9710
+ 9445 9653
refl 9712
law 9713
subst 9711 9445 4801 9536 9714
subst 9479 9654 9606 9709 9715
subst 9479 9606 9482 9651 9716
subst 9479 9482 9483 9603 9717
subst 9473 113 17 9478 9718
subst 9463 475 127 9468 9719
mp 9459 9460 9720
intro 9721
mp 9456 825 9722
intro 9723
gen 9724
mp 116 825 9725
intro 9726
dne 9727
mp 9450 825 9728
intro 9729
gen 9730
mp 131 825 9731
intro 9732
dne 9733
intro 9734
intro 9735
gen 9736
gen 9737
gen 9738
gen 9739
mp 158 9444 9740
intro 9741
+ 364 112
+ 9743 1
= 9744 133
imp 9745 89
all 9746
imp 9747 89
+ 512 127
+ 9749 1
= 9750 9743
imp 9751 89
all 9752
imp 9753 89
+ 9743 8
= 9755 133
spec 9752 8 825
+ 9749 18
= 9758 1623
+ 3805 1
= 9758 9760
= 9758 1
+ 112 364
+ 5 9763
+ 1 9764
+ 475 113
+ 3805 1422
= 1 9767
= 9767 1
+ 9487 1623
+ 9489 9409
= 9771 1
+ 1 9763
+ 5 9773
spec 32 9763 4293
+ 364 1623
+ 5 9776
+ 512 9409
+ 17 9778
= 9779 25
= 9778 1
+ 1 9743
+ 5 9749
= 9783 8
spec 4130 112 4131
refl 9782
law 9786
subst 9784 9743 9763 9785 9787
+ 512 8
+ 5 1012
= 9789 9790
+ 519 8
+ 5 1359
= 9792 9793
all 9794
spec 34 364 825
spec 9795 1 9796
spec 9791 112 9797
subst 9781 9782 9773 9788 9798
refl 9777
law 9800
subst 9780 9776 9773 9799 9801
+ 9489 1
+ 17 1012
= 9803 9804
spec 3925 364 3926
spec 9805 1623 9806
subst 9772 9777 9774 9802 9807
subst 9772 9774 9765 9775 9808
+ 9487 113
+ 9489 1422
= 9811 9803
refl 9810
law 9813
subst 9812 113 1623 9045 9814
+ 1 1422
= 9767 9816
refl 9766
law 9818
subst 9817 475 9487 9597 9819
subst 9769 9810 9770 9815 9820
subst 9769 9770 9765 9809 9821
subst 9768 9766 9765 9822 9819
+ 9763 13
+ 127 512
+ 9825 3977
= 9826 1
+ 1 9487
+ 112 9828
+ 5 9489
+ 127 9830
= 9831 1
+ 112 9487
+ 1 9833
+ 127 9489
+ 5 9835
= 9836 8
+ 127 25
= 9838 9395
spec 4436 5 4437
spec 9839 364 9840
refl 9834
law 9842
subst 9837 9833 9764 9841 9843
spec 4446 9487 4447
subst 9832 9834 9765 9844 9845
+ 364 13
+ 112 9847
+ 512 3977
+ 127 9849
= 9850 128
= 9849 1
+ 1 475
+ 5 3805
= 9854 8
refl 9853
law 9856
subst 9855 475 9487 9597 9857
spec 9791 5 9797
subst 9852 9853 9828 9858 9859
refl 9848
law 9861
subst 9851 9847 9828 9860 9862
+ 9825 1
+ 127 1012
= 9864 9865
+ 475 1
= 9867 4433
all 9868
spec 23 112 825
spec 9869 364 9870
spec 9866 13 9871
subst 9827 9848 9829 9863 9872
subst 9827 9829 9765 9846 9873
+ 9763 8
+ 9825 18
= 9876 9864
refl 9875
law 9878
subst 9877 8 13 4235 9879
+ 1 18
= 9758 9881
refl 9755
law 9883
subst 9882 9743 9763 9785 9884
subst 9762 9875 9824 9880 9885
subst 9762 9824 9765 9874 9886
subst 9762 9765 9766 9823 9887
subst 9761 113 17 9478 9888
subst 9759 475 127 9468 9889
mp 9756 9757 9890
intro 9891
mp 9754 825 9892
intro 9893
gen 9894
mp 116 825 9895
intro 9896
dne 9897
mp 9748 825 9898
intro 9899
gen 9900
mp 131 825 9901
intro 9902
dne 9903
intro 9904
intro 9905
gen 9906
gen 9907
gen 9908
gen 9909
mp 145 9742 9910
intro 9911
= 4444 17
spec 8805 8 825
+ 364 18
= 9915 1
= 9915 13
= 1 1277
subst 9918 1422 112 825 1429
refl 112
law 9920
subst 5865 112 1422 9919 9921
+ 1 9409
+ 1277 5
= 1 9924
= 9924 1
+ 1620 5
= 9927 1
+ 5 2780
spec 32 127 4293
+ 17 475
= 9931 25
spec 4200 1 4201
refl 4445
law 9934
subst 9932 128 2780 9933 9935
+ 1620 1
+ 17 996
= 9937 9938
spec 3925 127 3926
spec 9939 1 9940
subst 9928 4445 9929 9936 9941
subst 9928 9929 9923 9930 9942
= 9924 13
spec 4200 5 4201
refl 4753
law 9946
subst 9944 1422 9409 9945 9947
subst 9926 9418 9923 9943 9948
subst 9925 4753 9923 9949 9947
+ 127 13
+ 364 3977
= 9952 1
+ 5 1277
= 9954 8
refl 9816
law 9956
subst 9955 1422 9409 9945 9957
all 9791
spec 34 127 825
spec 9959 1 9960
spec 4435 5 9961
subst 9953 9816 9923 9958 9962
= 9915 996
refl 4444
law 9965
subst 9964 8 13 4235 9966
subst 9916 9951 9923 9963 9967
subst 9916 9923 4753 9950 9968
subst 9917 1422 112 9922 9969
subst 9916 113 17 9478 9970
mp 9913 9914 9971
intro 9972
mp 8807 825 9973
intro 9974
gen 9975
mp 116 825 9976
intro 9977
dne 9978
mp 3492 825 9979
intro 9980
gen 9981
mp 116 825 9982
intro 9983
dne 9984
intro 9985
intro 9986
gen 9987
gen 9988
gen 9989
mp 126 9912 9990
intro 9991
= 6646 1
spec 106 0 825
= 6648 1
subst 9995 5 1 825 6652
mp 9993 9994 9996
intro 9997
intro 9998
gen 9999
gen 10000
mp 111 9992 10001
intro 10002
= 6673 193
spec 100 51 825
= 1 6
subst 10006 193 216 6692 9205
subst 6677 216 193 10007 6675
mp 10004 10005 10008
intro 10009
gen 10010
mp 103 10003 10011
intro 10012
spec 95 1 825
spec 3 1 825
mp 3 10014 10015
intro 10016
gen 10017
mp 98 10013 10018
intro 10019
= 6678 1
spec 90 0 825
mp 10021 10022 6682
intro 10023
gen 10024
mp 93 10020 10025
intro 10026
* 69 193
* 5 193
* 17 10029
= 10028 10030
imp 84 10031
all 10032
* 59 0
* 1 0
* 5 10035
= 10034 10036
ind 84
* 69 0
= 10039 1
* 5 0
* 17 0
= 10042 70
= 1 10041
mul0 1
law 10045
refl 10035
law 10047
subst 10044 10035 0 10046 10048
refl 10041
law 10050
subst 10043 0 10035 10049 10051
= 1 10042
mul0 5
law 10054
subst 10053 10041 0 10055 10051
subst 8207 10041 10036 10052 10056
mul0 59
law 10058
subst 10040 0 10036 10057 10059
mp 10037 10038 10060
* 348 6
= 10062 1
+ 82 69
* 348 5
+ 10065 348
= 10066 1
+ 83 69
+ 7367 348
= 10069 1
+ 59 5
* 17 10071
+ 69 17
* 112 10073
= 10074 238
* 17 6
= 1 10076
mulS 5 1
law 10078
refl 10029
law 10080
subst 10077 10029 10071 10079 10081
refl 10072
law 10083
subst 10075 10071 10029 10082 10084
= 1 10074
+ 69 1
* 112 10087
+ 7367 238
= 10088 10089
spec 4889 59 4890
spec 10090 5 10091
subst 10086 10072 10068 10092 10084
subst 10070 10072 10030 10085 10093
= 10066 6426
refl 10064
law 10096
subst 10095 82 83 825 10097
subst 10067 10068 10030 10094 10098
mulS 69 1
law 10100
subst 10063 10064 10030 10099 10101
intro 10102
gen 10103
mp 10033 10061 10104
gen 10105
gen 10106
mp 87 10027 10107
intro 10108
+ 112 17
* 10110 5
= 10111 1
* 1 18
* 5 10110
= 10114 1
+ 6029 64
+ 4661 4685
= 10117 1
+ 70 64
+ 148 4685
+ 148 1
= 10120 10121
spec 66 1 825
spec 65 5 10123
refl 10119
law 10125
subst 10122 64 59 10124 10126
+ 1 4685
= 10117 10128
spec 65 17 10123
refl 10116
law 10131
subst 10129 6029 70 10130 10132
subst 10118 10119 77 10127 10133
* 5 113
+ 4661 59
= 10135 10136
spec 73 17 4073
spec 10137 5 10138
subst 10115 10116 77 10134 10139
* 10110 1
* 1 10110
= 10141 10142
spec 66 18 825
spec 10143 1 10144
subst 10112 10113 77 10140 10145
gen 10146
gen 10147
gen 10148
mp 81 10109 10149
intro 10150
* 17 9229
* 17 193
+ 69 10153
= 10152 10154
imp 72 10155
all 10156
* 5 6678
+ 59 10041
= 10158 10159
ind 72
* 17 6646
= 10162 1
= 69 1
+ 59 0
+ 69 0
= 10166 10087
refl 10165
law 10168
subst 10167 0 10041 10056 10169
= 1 10166
add0 59
law 10172
subst 10171 10165 59 10173 10169
subst 10164 10165 10159 10170 10174
= 10162 70
refl 10158
law 10177
subst 10176 6678 1 6682 10178
subst 10163 59 10159 10175 10179
mp 10160 10161 10180
* 112 9243
= 10182 1
* 17 9
s 18
* 112 10185
= 10186 1
+ 68 17
* 112 18
+ 10189 112
= 10190 1
+ 71 17
+ 348 148
+ 10193 112
= 10194 1
+ 70 17
+ 69 10196
+ 148 112
+ 348 10198
+ 348 1
= 10199 10200
* 112 6
= 1 10202
mulS 17 1
law 10204
refl 10153
law 10206
subst 10203 10153 10196 10205 10207
refl 10197
law 10209
subst 10201 10196 10153 10208 10210
+ 10193 1
+ 348 10121
= 10212 10213
+ 4656 5
+ 10215 1
+ 4656 8
= 10216 10217
all 10218
spec 23 69 825
spec 10219 70 10220
spec 10214 17 10221
subst 10195 10197 10154 10211 10222
= 10190 1623
refl 10188
law 10225
subst 10224 68 71 825 10226
subst 10191 10192 10154 10223 10227
mulS 17 8
law 10229
subst 10187 10188 10154 10228 10230
= 10182 238
addS 5 1
law 10233
refl 10152
law 10235
subst 10232 9229 9 10234 10236
subst 10183 10184 10154 10231 10237
intro 10238
gen 10239
mp 10157 10181 10240
gen 10241
gen 10242
mp 75 10151 10243
intro 10244
= 10029 8233
imp 65 10246
all 10247
= 10035 48
ind 65
= 10041 1
* 0 5
= 1 10252
spec 49 1 825
refl 48
law 10255
subst 10253 48 0 10254 10256
subst 10251 0 48 10257 10046
mp 10249 10250 10258
= 10076 1
= 10073 1
+ 64 5
* 6 17
= 1 10263
spec 62 1 825
spec 61 5 10265
refl 8233
law 10267
subst 10264 8233 10262 10266 10268
= 10073 42
refl 10071
law 10271
subst 10270 59 64 825 10272
subst 10261 10262 8233 10269 10273
subst 10260 10071 8233 10274 10079
intro 10275
gen 10276
mp 10248 10259 10277
gen 10278
mp 67 10245 10279
intro 10280
* 6 193
+ 10029 193
= 10282 10283
imp 61 10284
all 10285
+ 10035 0
= 8357 10287
ind 61
= 8361 1
+ 10041 0
= 1 10291
add0 10035
law 10293
refl 10287
law 10295
subst 10292 10287 10035 10294 10296
subst 8207 10035 10287 10297 10049
subst 10290 0 10287 10298 8365
mp 10288 10289 10299
* 168 6
= 10301 1
+ 6901 168
= 10303 1
+ 60 6
+ 69 5
+ 10306 168
= 10307 1
+ 60 5
s 10309
+ 10306 17
s 10311
= 10312 1
+ 10071 1
s 10314
+ 10073 5
s 10316
= 10317 1
+ 10071 193
+ 10073 6
= 10320 9231
refl 10319
law 10322
subst 10321 10071 10029 10082 10323
= 1 10320
addS 10071 1
law 10326
subst 10325 10319 10315 10327 10323
subst 10318 10319 10283 10324 10328
= 10312 193
+ 10306 1
+ 10087 5
= 10331 10332
+ 445 1
+ 10200 5
= 10334 10335
all 10336
spec 29 59 825
spec 10337 1 10338
spec 10333 5 10339
refl 10310
law 10341
subst 10330 10309 10314 10340 10342
subst 10313 10315 10283 10329 10343
addS 60 5
law 10345
subst 10308 10310 10283 10344 10346
= 10303 9235
subst 10348 58 60 825 8488
subst 10304 10305 10283 10347 10349
mulS 6 1
law 10351
subst 10302 8486 10283 10350 10352
intro 10353
gen 10354
mp 10286 10300 10355
gen 10356
mp 63 10281 10357
intro 10358
* 51 193
= 10360 193
imp 56 10361
all 10362
* 51 0
= 10364 0
ind 56
mul0 51
law 10367
mp 10365 10366 10368
* 51 6
= 10370 1
+ 55 51
+ 4494 51
= 10373 1
+ 55 0
s 10375
+ 4494 0
s 10377
= 10378 1
s 55
s 4494
= 10381 193
refl 10380
law 10383
subst 10382 55 1 825 10384
= 10378 193
add0 55
law 10387
refl 10376
law 10389
subst 10386 10375 55 10388 10390
subst 10379 10380 193 10385 10391
addS 55 0
law 10393
subst 10374 10376 193 10392 10394
mulS 51 1
law 10396
subst 10371 10372 193 10395 10397
intro 10398
gen 10399
mp 10363 10369 10400
mp 57 10359 10401
intro 10402
= 4019 1
+ 10035 1
+ 10041 5
= 10406 1
= 10406 13
refl 10405
law 10409
subst 10408 10035 0 10046 10410
subst 10407 2 1 10015 10411
mulS 1 0
law 10413
subst 10404 10405 1 10412 10414
gen 10415
mp 54 10403 10416
intro 10417
* 0 193
= 10419 0
imp 49 10420
all 10421
* 0 0
= 10423 0
ind 49
mul0 0
law 10426
mp 10424 10425 10427
* 0 6
= 10429 1
+ 48 0
+ 10252 0
= 10432 1
add0 48
law 10434
subst 10433 48 0 825 10435
mulS 0 1
law 10437
subst 10430 10431 0 10436 10438
intro 10439
gen 10440
mp 10422 10428 10441
mp 50 10418 10442
intro 10443
= 113 25
imp 10445 2777
= 128 8
= 127 5
imp 10447 10448
all 10449
spec 40 17 825
spec 10450 5 10451
spec 10446 1 10452
= 135 1
= 9291 1
spec 14 5 6674
subst 10455 13 8 10456 825
subst 10454 42 8 10457 9327
mp 36 10453 10458
intro 10459
gen 10460
gen 10461
gen 10462
mp 47 10444 10463
intro 10464
+ 17 193
= 10466 9229
imp 10467 37
imp 38 10468
all 10469
= 6646 6678
imp 10471 104
ind 38
subst 9995 6678 1 6682 825
subst 891 6646 1 10474 9248
intro 10475
mp 10472 10473 10476
= 9286 9
inj 25 8
law 10479
+ 112 6
= 10481 1
subst 10482 9229 9 10234 825
= 1 10481
addS 17 1
law 10485
refl 10466
law 10487
subst 10484 10466 9286 10486 10488
subst 9289 10466 9 10483 10489
mp 10478 10480 10490
mp 36 825 10491
intro 10492
intro 10493
gen 10494
mp 10470 10477 10495
gen 10496
gen 10497
mp 41 10465 10498
intro 10499
+ 112 18
= 10501 1
+ 10110 5
= 10503 1
+ 3977 1
+ 17 112
+ 10506 1
= 10507 4731
spec 3925 17 3926
spec 10508 1 10509
= 10503 13
spec 1624 5 1625
refl 19
law 10513
subst 10511 18 3977 10512 10514
subst 10504 10505 31 10510 10515
= 1 10503
+ 10110 1
= 10518 4730
spec 4755 5 4756
spec 10519 1 10520
subst 10517 19 20 10521 10514
subst 10502 19 31 10516 10522
gen 10523
gen 10524
gen 10525
mp 35 10500 10526
intro 10527
+ 17 13
+ 135 17
= 1 10530
spec 4755 1 4756
spec 3924 5 10532
refl 26
law 10534
subst 10531 26 10529 10533 10535
= 10501 113
refl 20
law 10538
subst 10537 8 13 4235 10539
subst 10502 10529 26 10536 10540
subst 10504 20 26 10541 10521
gen 10542
gen 10543
gen 10544
mp 30 10528 10545
intro 10546
+ 18 193
+ 17 9229
= 10548 10549
imp 21 10550
all 10551
+ 8 0
+ 5 6678
= 10553 10554
ind 21
+ 18 0
= 10557 1
= 18 25
= 1 6646
refl 6678
law 10561
subst 10560 6678 1 6682 10562
refl 8
law 10564
subst 10559 1 6678 10563 10565
add0 8
law 10567
subst 10558 8 10554 10566 10568
mp 10555 10556 10569
+ 10110 6
= 10571 1
s 19
s 10503
= 10574 1
s 20
s 10501
= 10577 1
+ 17 9
+ 112 10185
= 10580 113
= 1 9243
subst 10582 9229 9 10234 9259
refl 10579
law 10584
subst 10581 9 9229 10583 10585
= 1 10580
addS 17 8
law 10588
subst 10587 10579 10576 10589 10585
subst 10578 10579 10549 10586 10590
= 10574 193
refl 10573
law 10593
subst 10592 19 20 825 10594
subst 10575 10576 10549 10591 10595
addS 18 1
law 10597
subst 10572 10573 10549 10596 10598
intro 10599
gen 10600
mp 10552 10570 10601
gen 10602
gen 10603
mp 24 10547 10604
intro 10605
= 9229 6616
imp 14 10607
all 10608
= 6678 2
ind 14
+ 0 5
= 1 10612
refl 2
law 10614
subst 10613 2 1 10015 10615
subst 9993 1 2 10616 6682
mp 10610 10611 10617
= 10185 1
s 13
= 1 6619
spec 11 1 825
spec 10 5 10622
subst 10621 6616 10620 10623 6694
= 10185 193
refl 9
law 10626
subst 10625 8 13 825 10627
subst 10619 10620 6616 10624 10628
subst 9244 9 6616 10629 10234
intro 10630
gen 10631
mp 10609 10618 10632
gen 10633
mp 16 10606 10634
intro 10635
+ 6 193
s 9229
= 10637 10638
imp 10 10639
all 10640
+ 193 0
= 10642 6679
ind 10
+ 6 0
= 10645 1
subst 9180 1 6678 10563 9205
add0 193
law 10648
subst 10646 193 6679 10647 10649
mp 10643 10644 10650
+ 168 6
= 10652 1
s 7
s 6622
= 10655 1
s 9
s 10185
= 10658 193
refl 10657
law 10660
subst 10659 9 9229 10583 10661
= 10655 193
refl 10654
law 10664
subst 10663 7 9 825 10665
subst 10656 10657 10638 10662 10666
addS 6 1
law 10668
subst 10653 10654 10638 10667 10669
intro 10670
gen 10671
mp 10641 10651 10672
gen 10673
mp 12 10636 10674
intro 10675
+ 0 193
= 10677 193
imp 3 10678
all 10679
+ 0 0
= 10681 0
ind 3
add0 0
law 10684
mp 10682 10683 10685
+ 0 6
= 10687 1
s 2
s 10612
= 10690 193
refl 10689
law 10692
subst 10691 2 1 825 10693
addS 0 1
law 10695
subst 10688 10689 193 10694 10696
intro 10697
gen 10698
mp 10680 10686 10699
mp 4 10676 10700"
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
theorem bodyOk : done Peanis.Theory.pa target part7.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 1 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7 bodyOk))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n3) + n7) = n4) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ n4) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n3) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (Nat.succ n8))) → False)) → False) → False)) → False))))) → ((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n6) → False)) → False)))))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n3) + n7) = n4)) → ((∃ n7 : Nat, (((Nat.succ n4) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n3) * n1))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (Nat.succ n8))))))))) → (∃ n7 : Nat, (((Nat.succ n5) + n7) = n6)))))))))))))))) :=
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
