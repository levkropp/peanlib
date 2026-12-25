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
= 25 0
imp 82 10
all 83
imp 84 10
z
s 86
+ 87 2
* 87 4
s 89
= 88 90
imp 91 10
all 92
imp 93 10
v n5
* 2 90
+ 96 86
= 95 97
imp 98 10
all 99
imp 100 10
imp 101 10
imp 94 102
imp 103 10
* 1 4
s 105
= 32 106
imp 107 10
all 108
imp 109 10
* 2 106
+ 111 6
= 95 112
imp 113 10
all 114
imp 115 10
imp 116 10
imp 110 117
imp 118 10
= 25 95
imp 120 10
all 121
imp 122 10
* 24 26
s 124
= 32 125
imp 126 10
all 127
imp 128 10
* 2 125
+ 130 6
= 33 131
imp 132 10
all 133
imp 134 10
imp 135 10
imp 129 136
imp 137 10
= 25 4
imp 139 10
all 140
imp 141 10
s 31
+ 143 2
s 24
* 145 26
s 146
= 144 147
imp 148 10
all 149
imp 150 10
* 2 147
+ 152 31
= 33 153
imp 154 10
all 155
imp 156 10
imp 157 10
imp 151 158
imp 159 10
imp 142 160
+ 4 2
= 162 14
imp 163 10
all 164
imp 165 10
= 32 147
imp 167 10
all 168
imp 169 10
+ 152 6
= 33 171
imp 172 10
all 173
imp 174 10
imp 175 10
imp 170 176
imp 177 10
imp 166 178
imp 179 10
imp 161 180
imp 181 10
imp 138 182
imp 123 183
all 184
all 185
= 2 6
imp 186 187
imp 119 188
imp 104 189
imp 85 190
all 191
all 192
all 193
all 194
all 195
imp 196 10
imp 81 197
imp 198 10"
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
= 169 112
imp 717 89
all 718
imp 719 89
* 51 127
s 721
= 216 722
imp 723 89
all 724
imp 725 89
* 1 722
+ 727 0
= 364 728
imp 729 89
all 730
imp 731 89
imp 732 89
imp 726 733
imp 734 89
= 169 127
imp 736 89
all 737
imp 738 89
s 6
+ 740 1
s 168
* 742 512
s 743
= 741 744
imp 745 89
all 746
imp 747 89
* 1 744
+ 749 6
= 519 750
imp 751 89
all 752
imp 753 89
imp 754 89
imp 748 755
imp 756 89
imp 739 757
= 128 17
imp 759 89
all 760
imp 761 89
= 7 744
imp 763 89
all 764
imp 765 89
+ 749 5
= 519 767
imp 768 89
all 769
imp 770 89
imp 771 89
imp 766 772
imp 773 89
imp 762 774
imp 775 89
imp 758 776
imp 777 89
imp 528 778
imp 511 779
all 780
all 781
= 1 5
imp 782 783
imp 624 784
imp 735 785
imp 720 786
all 787
all 788
all 789
all 790
all 791
hyp
mp 716 793 793
mp 792 794 793
intro 795
intro 796
* 6 364
s 798
= 7 799
imp 800 89
all 801
imp 802 89
* 1 799
+ 804 5
= 512 805
imp 806 89
all 807
imp 808 89
imp 809 89
imp 803 810
imp 811 89
imp 264 812
= 665 5
imp 814 89
all 815
imp 816 89
= 665 799
imp 818 89
all 819
imp 820 89
+ 804 112
= 512 822
imp 823 89
all 824
imp 825 89
imp 826 89
imp 821 827
imp 828 89
imp 817 829
imp 830 89
imp 813 831
imp 832 89
imp 363 833
all 834
* 561 364
s 836
= 169 837
imp 838 89
all 839
imp 840 89
* 1 837
+ 842 17
= 512 843
imp 844 89
all 845
imp 846 89
imp 847 89
imp 841 848
imp 849 89
= 7 837
imp 851 89
all 852
imp 853 89
+ 842 5
= 512 855
imp 856 89
all 857
imp 858 89
imp 859 89
imp 854 860
imp 861 89
imp 862 104
imp 850 863
* 563 512
s 865
= 169 866
imp 867 89
all 868
imp 869 89
* 1 866
+ 871 17
= 519 872
imp 873 89
all 874
imp 875 89
imp 876 89
imp 870 877
imp 878 89
= 7 866
imp 880 89
all 881
imp 882 89
+ 871 5
= 519 884
imp 885 89
all 886
imp 887 89
imp 888 89
imp 883 889
imp 890 89
imp 891 104
imp 879 892
all 893
* 283 519
s 895
= 169 896
imp 897 89
all 898
imp 899 89
* 1 896
+ 901 17
= 690 902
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
= 690 914
imp 915 89
all 916
imp 917 89
imp 918 89
imp 913 919
imp 920 89
imp 921 104
imp 909 922
all 923
all 924
v n9
= 926 462
imp 927 89
all 928
imp 929 89
imp 930 89
imp 460 931
imp 932 89
= 926 617
imp 934 89
all 935
imp 936 89
imp 937 89
imp 616 938
imp 939 89
imp 940 104
imp 933 941
all 942
all 943
all 944
spec 630 127 793
spec 945 112 946
spec 925 17 947
spec 894 1 948
spec 864 5 949
mp 624 950 793
= 665 428
imp 952 89
all 953
imp 954 89
+ 461 112
= 364 956
imp 957 89
all 958
imp 959 89
imp 960 89
imp 955 961
imp 962 89
imp 117 963
imp 720 469
imp 965 89
imp 964 966
= 113 112
imp 968 89
all 969
imp 970 89
spec 834 17 793
spec 92 17 793
mp 971 972 973
mp 965 793 793
intro 975
intro 976
mp 967 974 977
intro 978
dne 979
mp 720 980 793
mp 469 951 981
intro 982
= 7 127
imp 984 89
all 985
imp 986 89
* 740 364
s 988
= 741 989
imp 990 89
all 991
imp 992 89
* 1 989
+ 994 6
= 512 995
imp 996 89
all 997
imp 998 89
imp 999 89
imp 993 1000
imp 1001 89
imp 423 1002
= 665 6
imp 1004 89
all 1005
imp 1006 89
= 665 989
imp 1008 89
all 1009
imp 1010 89
+ 994 112
= 512 1012
imp 1013 89
all 1014
imp 1015 89
imp 1016 89
imp 1011 1017
imp 1018 89
imp 1007 1019
imp 1020 89
imp 1003 1021
imp 1022 89
imp 987 1023
imp 834 1024
all 1025
= 2 112
imp 1027 89
all 1028
imp 1029 89
= 2 17
imp 1031 89
all 1032
imp 1033 89
imp 1034 735
= 169 0
imp 1036 89
all 1037
imp 1038 89
= 169 722
imp 1040 89
all 1041
imp 1042 89
+ 727 17
= 364 1044
imp 1045 89
all 1046
imp 1047 89
imp 1048 89
imp 1043 1049
imp 1050 89
imp 1039 1051
imp 1052 89
imp 1035 1053
imp 1054 89
imp 1030 1055
ind 834
intro 793
mp 1035 793 1058
= 169 17
imp 1060 89
all 1061
imp 1062 89
spec 181 5 793
= 665 0
imp 1065 89
all 1066
imp 1067 89
imp 97 817
imp 1068 1069
= 562 17
imp 1071 89
all 1072
imp 1073 89
= 562 5
imp 1075 89
all 1076
imp 1077 89
imp 108 1078
imp 1074 1079
all 1080
spec 125 6 793
spec 1081 0 1082
spec 1070 5 1083
mp 1039 1084 793
spec 97 5 793
mp 1034 1085 1086
mp 1063 1064 1087
intro 1088
dne 1089
intro 1090
mp 1052 1059 1091
intro 1092
intro 1093
mp 1056 1057 1094
= 7 989
imp 1096 89
all 1097
imp 1098 89
+ 994 5
= 512 1100
imp 1101 89
all 1102
imp 1103 89
imp 1104 89
imp 1099 1105
imp 1106 89
imp 121 1107
imp 1108 89
imp 1003 1109
* 742 519
s 1111
= 741 1112
imp 1113 89
all 1114
imp 1115 89
* 1 1112
+ 1117 6
= 690 1118
imp 1119 89
all 1120
imp 1121 89
imp 1122 89
imp 1116 1123
imp 1124 89
imp 511 1125
+ 364 1
= 1127 17
imp 1128 89
all 1129
imp 1130 89
= 7 1112
imp 1132 89
all 1133
imp 1134 89
+ 1117 5
= 690 1136
imp 1137 89
all 1138
imp 1139 89
imp 1140 89
imp 1135 1141
imp 1142 89
imp 1131 1143
imp 1144 89
imp 1126 1145
imp 1146 89
imp 699 1147
imp 683 1148
all 1149
spec 1150 1 793
spec 780 1 1151
mp 987 1152 793
= 25 168
imp 1154 89
all 1155
imp 1156 89
imp 186 108
imp 1157 1158
spec 125 1 793
spec 124 193 1160
spec 1159 112 1161
spec 102 1 793
mp 102 1162 1163
mp 987 1164 793
mp 363 793 1165
mp 813 793 793
intro 1167
intro 1168
mp 832 1166 1169
intro 1170
dne 1171
spec 1159 17 1161
mp 102 1173 1163
mp 423 1174 793
mp 264 1172 1175
mp 812 1153 1176
mp 1003 793 793
intro 1178
intro 1179
mp 1110 1177 1180
intro 1181
dne 1182
mp 423 1183 793
intro 1184
mp 1003 793 1185
= 1 17
imp 1187 89
s 283
+ 1189 1
= 1190 989
imp 1191 89
all 1192
imp 1193 89
+ 994 283
= 512 1195
imp 1196 89
all 1197
imp 1198 89
imp 1199 89
imp 1194 1200
imp 1201 89
imp 423 1202
imp 121 1019
imp 1204 89
imp 1203 1205
spec 780 17 1151
mp 987 1207 793
mp 830 793 793
intro 1209
intro 1210
mp 832 1166 1211
intro 1212
dne 1213
= 17 1
imp 1215 89
= 112 1
imp 1217 89
imp 1218 1078
imp 635 1219
spec 210 17 793
spec 1220 1 1221
= 562 6
imp 1223 89
all 1224
imp 1225 89
imp 1226 635
spec 252 17 793
spec 1227 1 1228
mp 1007 1229 793
mp 121 1222 1230
= 1 112
refl 17
law 1233
subst 1232 17 1 793 1234
mp 1187 793 1235
intro 1236
mp 1216 1231 1237
mp 817 1214 1238
mp 829 1208 1239
mp 1204 793 793
intro 1241
intro 1242
mp 1206 1240 1243
intro 1244
dne 1245
mp 121 1246 1230
mp 1019 793 1247
intro 1248
spec 110 1 793
spec 109 17 1250
mp 1187 1251 793
mp 264 1172 1252
subst 528 1 17 793 1253
mp 829 1208 1254
mp 1206 1255 1243
intro 1256
dne 1257
imp 1217 635
spec 110 17 793
spec 1259 1 1260
refl 1
law 1262
subst 783 1 17 793 1263
mp 1215 1261 1264
mp 121 1258 1265
mp 1019 793 1266
intro 1267
mp 1188 1249 1268
intro 1269
dne 1270
intro 1271
mp 1020 1186 1272
intro 1273
intro 1274
intro 1275
gen 1276
mp 1026 1095 1277
mp 835 983 1278
intro 1279
intro 1280
intro 1281
intro 1282
gen 1283
gen 1284
gen 1285
gen 1286
gen 1287
mp 792 797 1288
intro 1289
imp 363 268
imp 229 1291
all 1292
+ 364 17
+ 1294 1
= 1295 5
imp 1296 89
all 1297
imp 1298 89
imp 1299 89
imp 1293 1300
imp 1301 89
imp 1302 89
imp 229 1303
imp 1304 89
imp 1305 89
all 1306
+ 512 112
+ 1308 1
= 1309 5
imp 1310 89
all 1311
imp 1312 89
imp 1313 89
imp 271 1314
imp 1315 89
imp 1316 89
imp 229 1317
imp 1318 89
imp 1319 89
all 1320
imp 1321 89
spec 281 113 793
spec 1322 5 1323
* 563 5
s 1325
= 562 1326
imp 1327 89
all 1328
imp 1329 89
* 1 1326
+ 1331 127
= 17 1332
imp 1333 89
all 1334
imp 1335 89
imp 1336 89
imp 1330 1337
imp 1338 89
= 169 519
imp 1340 89
all 1341
imp 1342 89
* 168 690
s 1344
= 7 1345
imp 1346 89
all 1347
imp 1348 89
* 1 1345
+ 1350 5
= 926 1351
imp 1352 89
all 1353
imp 1354 89
imp 1355 89
imp 1349 1356
imp 1357 89
imp 1358 325
imp 1343 1359
all 1360
all 1361
imp 1362 89
imp 1339 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
imp 1368 89
all 1369
imp 1370 89
imp 699 650
imp 683 1372
all 1373
all 1374
imp 1375 89
all 1376
= 1127 5
imp 1378 89
all 1379
imp 1380 89
= 8 364
imp 1382 89
all 1383
imp 1384 89
imp 1385 268
imp 229 1386
all 1387
+ 512 1
= 1389 5
imp 1390 89
all 1391
imp 1392 89
imp 1358 650
imp 1343 1394
all 1395
all 1396
imp 1397 89
all 1398
imp 1399 89
imp 1393 1400
imp 1388 1401
imp 229 1402
+ 519 1
= 1404 5
imp 1405 89
all 1406
imp 1407 89
* 168 926
s 1409
= 7 1410
imp 1411 89
all 1412
imp 1413 89
v n10
* 1 1410
+ 1416 5
= 1415 1417
imp 1418 89
all 1419
imp 1420 89
imp 1421 89
imp 1414 1422
imp 1423 89
imp 1424 650
imp 511 1425
all 1426
all 1427
imp 1428 89
all 1429
imp 1430 89
imp 1408 1431
imp 271 1432
imp 229 1433
all 1434
+ 690 1
= 1436 5
imp 1437 89
all 1438
imp 1439 89
v n11
= 1441 521
imp 1442 89
all 1443
imp 1444 89
imp 1445 89
imp 518 1446
imp 1447 89
imp 1448 650
imp 511 1449
all 1450
all 1451
imp 1452 89
all 1453
imp 1454 89
imp 1440 1455
imp 271 1456
imp 229 1457
all 1458
all 1459
spec 663 127 793
spec 1460 112 1461
spec 1435 17 1462
spec 1403 1 1463
mp 229 1464 793
mp 1293 1465 793
= 1127 1294
imp 1467 89
all 1468
imp 1469 89
= 1389 1308
imp 1471 89
all 1472
imp 1473 89
imp 1313 1393
imp 1474 1475
= 1404 17
imp 1477 89
all 1478
imp 1479 89
imp 108 1408
imp 1480 1481
all 1482
+ 127 5
spec 125 127 793
spec 1483 1484 1485
spec 1476 1 1486
= 1484 1484
spec 1468 5 793
refl 1484
law 1490
mp 1488 1489 1491
intro 1492
mp 1470 1487 1493
mp 1299 1494 793
mp 1381 1466 1495
+ 563 1
s 512
* 1498 5
s 1499
= 1497 1500
imp 1501 89
all 1502
imp 1503 89
* 1 1500
+ 1505 364
= 17 1506
imp 1507 89
all 1508
imp 1509 89
imp 1510 89
imp 1504 1511
imp 1512 89
= 169 690
imp 1514 89
all 1515
imp 1516 89
imp 1424 325
imp 1517 1518
all 1519
all 1520
imp 1521 89
imp 1513 1522
imp 1523 89
imp 1524 89
all 1525
imp 1526 89
imp 1527 89
all 1528
imp 1529 89
* 563 112
s 1531
= 562 1532
imp 1533 89
all 1534
imp 1535 89
* 1 1532
+ 1537 127
= 5 1538
imp 1539 89
all 1540
imp 1541 89
imp 1542 89
imp 1536 1543
imp 1544 89
= 7 381
imp 1546 89
all 1547
imp 1548 89
* 1 381
+ 1550 5
= 127 1551
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
imp 1549 1556
imp 1557 89
= 112 1551
imp 1559 89
all 1560
imp 1561 89
imp 1562 89
imp 1549 1563
imp 1564 89
imp 1558 1565
imp 1343 1566
all 1567
all 1568
imp 1569 89
imp 1545 1570
imp 1571 89
imp 1572 89
all 1573
imp 1385 416
imp 229 1575
all 1576
= 8 512
imp 1578 89
all 1579
imp 1580 89
imp 1581 497
imp 229 1582
all 1583
* 1498 127
s 1585
= 169 1586
imp 1587 89
all 1588
imp 1589 89
* 1 1586
+ 1591 17
= 5 1592
imp 1593 89
all 1594
imp 1595 89
imp 1596 89
imp 1590 1597
imp 1598 89
= 364 521
imp 1600 89
all 1601
imp 1602 89
imp 1603 89
imp 518 1604
imp 1605 89
imp 1606 535
imp 1517 1607
all 1608
all 1609
imp 1610 89
imp 1599 1611
imp 1612 89
imp 1613 89
all 1614
imp 1615 89
imp 264 1616
imp 1584 1617
imp 493 1618
imp 264 368
imp 229 1620
all 1621
= 169 384
imp 1623 89
all 1624
imp 1625 89
* 1 384
+ 1627 17
= 5 1628
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
imp 1626 1633
imp 1634 89
= 512 692
imp 1636 89
all 1637
imp 1638 89
imp 1639 89
imp 689 1640
imp 1641 89
= 112 692
imp 1643 89
all 1644
imp 1645 89
imp 1646 89
imp 689 1647
imp 1648 89
imp 1642 1649
imp 511 1650
all 1651
all 1652
imp 1653 89
imp 1635 1654
imp 1655 89
imp 1656 89
all 1657
imp 1658 89
imp 363 1659
imp 1622 1660
imp 359 1661
all 1662
spec 551 1 793
spec 550 5 1664
spec 1663 112 1665
spec 1619 17 1666
mp 225 1667 793
mp 1577 1668 793
= 1309 17
imp 1670 89
all 1671
imp 1672 89
= 113 1308
imp 1674 89
all 1675
imp 1676 89
+ 519 127
= 128 1678
imp 1679 89
all 1680
imp 1681 89
+ 1678 1
= 1683 5
imp 1684 89
all 1685
imp 1686 89
imp 1687 635
imp 1682 1688
imp 108 1381
imp 1131 1690
all 1691
spec 125 17 793
spec 1692 1294 1693
spec 1689 5 1694
+ 17 364
= 1696 1294
spec 1675 364 793
+ 1 112
= 113 1699
spec 15 17 793
spec 1700 364 1701
mp 1697 1698 1702
intro 1703
mp 1677 1695 1704
mp 1673 1705 793
mp 117 1669 1706
+ 1498 1
s 519
* 1709 5
s 1710
= 1708 1711
imp 1712 89
all 1713
imp 1714 89
* 1 1711
+ 1716 512
= 17 1717
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
imp 1715 1722
imp 1723 89
= 169 926
imp 1725 89
all 1726
imp 1727 89
* 168 1415
s 1729
= 7 1730
imp 1731 89
all 1732
imp 1733 89
* 1 1730
+ 1735 5
= 1441 1736
imp 1737 89
all 1738
imp 1739 89
imp 1740 89
imp 1734 1741
imp 1742 89
imp 1743 325
imp 1728 1744
all 1745
all 1746
imp 1747 89
imp 1724 1748
imp 1749 89
imp 1750 89
all 1751
imp 1752 89
imp 1753 89
all 1754
imp 1755 89
spec 1754 1 793
imp 1358 1565
imp 1343 1758
all 1759
all 1760
imp 1761 89
imp 1545 1762
imp 1763 89
spec 1525 17 793
mp 1545 793 793
= 665 690
imp 1767 89
all 1768
imp 1769 89
* 283 512
s 1771
= 7 1772
imp 1773 89
all 1774
imp 1775 89
* 1 1772
+ 1777 5
= 364 1778
imp 1779 89
all 1780
imp 1781 89
imp 1782 89
imp 1776 1783
imp 1784 89
= 127 1778
imp 1786 89
all 1787
imp 1788 89
imp 1789 89
imp 1776 1790
imp 1791 89
imp 1785 1792
imp 1770 1793
= 364 692
imp 1795 89
all 1796
imp 1797 89
imp 1798 89
imp 689 1799
imp 1800 89
imp 1642 1801
imp 1728 1802
all 1803
spec 1804 5 793
spec 1794 1 1805
mp 1343 1806 793
* 283 926
s 1808
= 7 1809
imp 1810 89
all 1811
imp 1812 89
* 1 1809
+ 1814 5
= 1415 1815
imp 1816 89
all 1817
imp 1818 89
imp 1819 89
imp 1813 1820
imp 1821 89
imp 1822 1785
imp 1770 1823
imp 1743 1642
imp 1728 1825
all 1826
spec 1827 5 793
spec 1824 1 1828
mp 1343 1829 793
mp 1358 1830 793
mp 1558 1807 1831
intro 1832
intro 1833
gen 1834
gen 1835
mp 1761 1766 1836
intro 1837
mp 1764 1765 1838
intro 1839
mp 1527 1757 1840
intro 1841
intro 1842
mp 1569 793 793
intro 1844
intro 1845
mp 1571 793 1846
intro 1847
dne 1848
mp 1569 1843 1849
intro 1850
intro 1766
intro 1852
mp 1571 793 1853
intro 1854
dne 1855
mp 1545 1851 1856
intro 1857
mp 1572 1858 793
mp 1756 793 1859
intro 1860
gen 1861
mp 1574 1707 1862
intro 1863
dne 1864
mp 1530 793 1865
intro 1866
gen 1867
mp 1377 1496 1868
intro 1869
dne 1870
intro 1871
mp 1299 793 793
intro 1873
intro 1874
mp 1301 793 1875
intro 1876
dne 1877
mp 1299 1872 1878
intro 1879
mp 1293 793 793
intro 1881
intro 1882
mp 1301 793 1883
intro 1884
dne 1885
mp 1293 1880 1886
intro 1887
mp 1302 793 793
intro 1889
intro 1890
mp 1304 793 1891
intro 1892
dne 1893
mp 1302 1888 1894
intro 1895
mp 229 793 793
intro 1897
intro 1898
mp 1304 793 1899
intro 1900
dne 1901
mp 229 1896 1902
intro 1903
mp 1305 1904 793
mp 1371 793 1905
intro 1906
gen 1907
mp 1307 1324 1908
intro 1909
dne 1910
gen 1911
gen 1912
gen 1913
gen 1914
mp 716 1290 1915
intro 1916
imp 699 1565
imp 739 1918
all 1919
all 1920
imp 1921 89
all 1922
imp 1923 89
imp 264 1924
all 1925
= 25 17
imp 1927 89
all 1928
imp 1929 89
spec 1925 5 793
spec 92 5 793
mp 1930 1931 1932
intro 1933
= 169 561
imp 1935 89
all 1936
imp 1937 89
imp 1938 1918
all 1939
all 1940
imp 1941 89
all 1942
imp 1943 89
imp 423 1944
imp 1925 1945
all 1946
imp 1039 651
all 1948
all 1949
imp 1950 89
all 1951
imp 1952 89
imp 1034 1953
ind 1925
= 512 1551
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
imp 1549 1960
imp 1961 89
= 0 318
imp 1963 89
all 1964
imp 1965 89
imp 1966 89
imp 307 1967
imp 1968 89
imp 1962 1969
imp 1039 1970
all 1971
all 1972
spec 1951 0 793
intro 1091
gen 1975
gen 1976
mp 1973 1974 1977
intro 1978
intro 1979
mp 1954 1955 1980
mp 264 793 793
= 169 563
imp 1983 89
all 1984
imp 1985 89
imp 1358 535
imp 1986 1987
all 1988
all 1989
imp 1990 89
all 1991
imp 1992 89
= 519 1778
imp 1994 89
all 1995
imp 1996 89
imp 1997 89
imp 1776 1998
imp 1999 89
imp 2000 89
all 2001
imp 699 89
all 2003
imp 2004 89
= 926 318
imp 2006 89
all 2007
imp 2008 89
imp 2009 89
imp 307 2010
imp 2011 89
imp 2012 89
all 2013
imp 2014 89
all 2015
spec 335 364 793
spec 2016 127 2017
spec 2005 5 2018
= 169 1498
imp 2020 89
all 2021
imp 2022 89
imp 1424 1649
imp 2023 2024
all 2025
all 2026
imp 2027 89
all 2028
imp 2029 89
= 5 843
imp 2031 89
all 2032
imp 2033 89
imp 2034 89
imp 841 2035
imp 2036 89
imp 1801 1649
imp 683 2038
all 2039
all 2040
imp 2041 89
imp 2037 2042
imp 2043 89
imp 2044 89
all 2045
= 216 364
imp 2047 89
all 2048
imp 2049 89
= 59 512
imp 2051 89
all 2052
imp 2053 89
imp 1385 2054
imp 229 2055
all 2056
= 5 872
imp 2058 89
all 2059
imp 2060 89
imp 2061 89
imp 870 2062
imp 2063 89
= 512 1351
imp 2065 89
all 2066
imp 2067 89
imp 2068 89
imp 1349 2069
imp 2070 89
= 112 1351
imp 2072 89
all 2073
imp 2074 89
imp 2075 89
imp 1349 2076
imp 2077 89
imp 2071 2078
imp 1343 2079
all 2080
all 2081
imp 2082 89
imp 2064 2083
imp 2084 89
imp 2085 89
all 2086
imp 2087 89
imp 1385 2088
imp 2057 2089
imp 2050 2090
= 216 512
imp 2092 89
all 2093
imp 2094 89
= 59 519
imp 2096 89
all 2097
imp 2098 89
imp 264 2099
imp 229 2100
all 2101
= 5 902
imp 2103 89
all 2104
imp 2105 89
imp 2106 89
imp 900 2107
imp 2108 89
= 519 1417
imp 2110 89
all 2111
imp 2112 89
imp 2113 89
imp 1414 2114
imp 2115 89
= 112 1417
imp 2117 89
all 2118
imp 2119 89
imp 2120 89
imp 1414 2121
imp 2122 89
imp 2116 2123
imp 511 2124
all 2125
all 2126
imp 2127 89
imp 2109 2128
imp 2129 89
imp 2130 89
all 2131
imp 2132 89
imp 1581 2133
imp 2102 2134
imp 2095 2135
all 2136
= 690 521
imp 2138 89
all 2139
imp 2140 89
imp 2141 89
imp 518 2142
imp 2143 89
imp 2144 535
imp 511 2145
all 2146
all 2147
imp 2148 89
imp 507 2149
imp 2150 89
imp 2151 89
all 2152
imp 2153 89
imp 264 2154
imp 500 2155
imp 493 2156
all 2157
all 2158
spec 551 5 793
spec 2159 112 2160
spec 2137 17 2161
spec 2091 1 2162
mp 359 2163 793
= 8 519
imp 2165 89
all 2166
imp 2167 89
imp 2168 2054
imp 229 2169
spec 2170 1 793
mp 229 2171 793
= 128 512
imp 2173 89
all 2174
imp 2175 89
= 25 364
imp 2177 89
all 2178
imp 2179 89
imp 1381 108
imp 2180 2181
spec 124 112 1160
spec 2182 364 2183
mp 363 2184 793
mp 2176 2185 793
mp 1581 2172 2186
intro 2187
intro 2188
gen 2189
mp 371 2164 2190
= 1404 127
imp 2192 89
all 2193
imp 2194 89
= 25 690
imp 2196 89
all 2197
imp 2198 89
imp 1440 108
imp 2199 2200
spec 124 512 1160
spec 2201 112 2202
* 561 519
s 2204
= 7 2205
imp 2206 89
all 2207
imp 2208 89
* 1 2205
+ 2210 5
= 690 2211
imp 2212 89
all 2213
imp 2214 89
imp 2215 89
imp 2209 2216
imp 2217 89
= 8 690
imp 2219 89
all 2220
imp 2221 89
imp 2218 2222
= 8 926
imp 2224 89
all 2225
imp 2226 89
imp 1358 2227
all 2228
= 1415 318
imp 2230 89
all 2231
imp 2232 89
imp 2233 89
imp 307 2234
imp 2235 89
= 8 1415
imp 2237 89
all 2238
imp 2239 89
imp 2236 2240
all 2241
all 2242
spec 556 512 793
spec 2243 364 2244
spec 2229 17 2245
spec 2223 1 2246
mp 2000 2247 793
mp 2168 2203 2248
mp 2195 2249 793
mp 363 2191 2250
= 169 1709
imp 2252 89
all 2253
imp 2254 89
imp 1743 2078
imp 2255 2256
all 2257
all 2258
imp 2259 89
all 2260
imp 2261 89
spec 2260 1 793
= 5 364
imp 2264 89
= 665 519
imp 2266 89
all 2267
imp 2268 89
* 283 690
s 2270
= 7 2271
imp 2272 89
all 2273
imp 2274 89
* 1 2271
+ 2276 5
= 512 2277
imp 2278 89
all 2279
imp 2280 89
imp 2281 89
imp 2275 2282
imp 2283 89
= 127 2277
imp 2285 89
all 2286
imp 2287 89
imp 2288 89
imp 2275 2289
imp 2290 89
imp 2284 2291
imp 2269 2292
= 364 1417
imp 2294 89
all 2295
imp 2296 89
imp 2297 89
imp 1414 2298
imp 2299 89
imp 2116 2300
imp 1517 2301
all 2302
spec 2303 5 793
spec 2293 1 2304
mp 683 2305 793
* 283 1415
s 2307
= 7 2308
imp 2309 89
all 2310
imp 2311 89
* 1 2308
+ 2313 5
= 1441 2314
imp 2315 89
all 2316
imp 2317 89
imp 2318 89
imp 2312 2319
imp 2320 89
imp 2321 2284
imp 2269 2322
* 168 1441
s 2324
= 7 2325
imp 2326 89
all 2327
imp 2328 89
v n12
* 1 2325
+ 2331 5
= 2330 2332
imp 2333 89
all 2334
imp 2335 89
imp 2336 89
imp 2329 2337
imp 2338 89
imp 2339 2116
imp 1517 2340
all 2341
spec 2342 5 793
spec 2323 1 2343
mp 683 2344 793
mp 1424 2345 793
mp 1801 2306 2346
intro 2347
= 25 512
imp 2349 89
all 2350
imp 2351 89
imp 1216 817
imp 121 2353
spec 210 5 793
spec 2354 364 2355
imp 1007 121
spec 252 5 793
spec 2357 364 2358
mp 2023 2359 793
mp 2352 2356 2360
mp 2265 2361 793
mp 683 2348 2362
mp 1649 793 2363
intro 2364
* 6 690
s 2366
= 169 2367
imp 2368 89
all 2369
imp 2370 89
* 1 2367
+ 2372 17
= 127 2373
imp 2374 89
all 2375
imp 2376 89
imp 2377 89
imp 2371 2378
imp 2379 89
refl 5
law 2381
subst 1187 5 364 793 2382
* 1498 926
s 2384
= 7 2385
imp 2386 89
all 2387
imp 2388 89
* 1 2385
+ 2390 5
= 1415 2391
imp 2392 89
all 2393
imp 2394 89
imp 2395 89
imp 2389 2396
imp 2397 89
* 1709 690
s 2399
= 7 2400
imp 2401 89
all 2402
imp 2403 89
* 1 2400
+ 2405 5
= 127 2406
imp 2407 89
all 2408
imp 2409 89
imp 2410 89
imp 2404 2411
imp 2412 89
= 562 2385
imp 2414 89
all 2415
imp 2416 89
+ 2390 127
= 1415 2418
imp 2419 89
all 2420
imp 2421 89
imp 2422 89
imp 2417 2423
imp 2424 89
* 1709 1415
s 2426
= 1497 2427
imp 2428 89
all 2429
imp 2430 89
* 1 2427
+ 2432 364
= 1441 2433
imp 2434 89
all 2435
imp 2436 89
imp 2437 89
imp 2431 2438
imp 2439 89
= 7 2427
imp 2441 89
all 2442
imp 2443 89
+ 2432 5
= 1441 2445
imp 2446 89
all 2447
imp 2448 89
imp 2449 89
imp 2444 2450
imp 2451 89
= 127 1
imp 2452 2453
imp 2440 2454
s 690
* 2456 1441
s 2457
= 169 2458
imp 2459 89
all 2460
imp 2461 89
* 1 2458
+ 2463 17
= 2330 2464
imp 2465 89
all 2466
imp 2467 89
imp 2468 89
imp 2462 2469
imp 2470 89
= 7 2458
imp 2472 89
all 2473
imp 2474 89
+ 2463 5
= 2330 2476
imp 2477 89
all 2478
imp 2479 89
imp 2480 89
imp 2475 2481
imp 2482 89
imp 2483 104
imp 2471 2484
all 2485
* 283 2330
s 2487
= 169 2488
imp 2489 89
all 2490
imp 2491 89
v n13
* 1 2488
+ 2494 17
= 2493 2495
imp 2496 89
all 2497
imp 2498 89
imp 2499 89
imp 2492 2500
imp 2501 89
= 7 2488
imp 2503 89
all 2504
imp 2505 89
+ 2494 5
= 2493 2507
imp 2508 89
all 2509
imp 2510 89
imp 2511 89
imp 2506 2512
imp 2513 89
imp 2514 104
imp 2502 2515
all 2516
all 2517
v n14
= 2519 462
imp 2520 89
all 2521
imp 2522 89
imp 2523 89
imp 460 2524
imp 2525 89
= 2519 617
imp 2527 89
all 2528
imp 2529 89
imp 2530 89
imp 616 2531
imp 2532 89
imp 2533 104
imp 2526 2534
all 2535
all 2536
all 2537
spec 630 926 793
spec 2538 690 2539
spec 2518 364 2540
spec 2486 112 2541
spec 2455 1 2542
mp 2425 2543 793
mp 2398 2544 793
subst 2413 112 1 2545 793
intro 2546
* 6 1415
s 2548
= 169 2549
imp 2550 89
all 2551
imp 2552 89
* 1 2549
+ 2554 17
= 1441 2555
imp 2556 89
all 2557
imp 2558 89
imp 2559 89
imp 2553 2560
imp 2561 89
= 1 512
refl 364
law 2564
subst 2563 364 5 2383 2565
subst 2562 5 364 2566 793
mp 2398 2547 2567
subst 2380 364 5 2383 2568
mp 1649 793 2569
intro 2570
mp 2265 2365 2571
intro 2572
dne 2573
intro 2574
intro 2575
gen 2576
gen 2577
mp 2027 2263 2578
intro 2579
intro 2580
mp 2041 793 793
intro 2582
intro 2583
mp 2043 793 2584
intro 2585
dne 2586
mp 2041 2581 2587
intro 2588
mp 2037 793 793
intro 2590
intro 2591
mp 2043 793 2592
intro 2593
dne 2594
mp 2037 2589 2595
intro 2596
mp 2044 2597 793
mp 2262 793 2598
intro 2599
gen 2600
mp 2046 2251 2601
intro 2602
dne 2603
mp 2030 793 2604
intro 2605
gen 2606
mp 2002 2019 2607
intro 2608
dne 2609
mp 1993 793 2610
intro 2611
gen 2612
mp 1923 1982 2613
intro 2614
dne 2615
intro 2616
mp 264 2617 1175
intro 2618
intro 2619
gen 2620
mp 1947 1981 2621
mp 1926 1934 2622
intro 2623
intro 2624
intro 2625
gen 2626
gen 2627
gen 2628
gen 2629
mp 664 1917 2630
intro 2631
+ 470 5
= 2633 364
imp 2634 89
all 2635
imp 2636 89
imp 2637 89
imp 616 2638
imp 2639 89
+ 470 17
= 2641 364
imp 2642 89
all 2643
imp 2644 89
imp 2645 89
imp 460 2646
imp 2647 89
= 665 837
imp 2649 89
all 2650
imp 2651 89
* 837 1
+ 2653 112
= 2654 512
imp 2655 89
all 2656
imp 2657 89
imp 2658 89
imp 2652 2659
imp 2660 89
+ 2653 5
= 2662 512
imp 2663 89
all 2664
imp 2665 89
imp 2666 89
imp 854 2667
imp 2668 89
imp 2669 1215
imp 2661 2670
* 866 1
+ 2672 17
= 2673 519
imp 2674 89
all 2675
imp 2676 89
imp 2677 89
imp 870 2678
imp 2679 89
+ 2672 5
= 2681 519
imp 2682 89
all 2683
imp 2684 89
imp 2685 89
imp 883 2686
imp 2687 89
imp 2688 104
imp 2680 2689
all 2690
= 587 690
imp 2692 89
all 2693
imp 2694 89
imp 2695 89
imp 586 2696
imp 2697 89
= 289 690
imp 2699 89
all 2700
imp 2701 89
imp 2702 89
imp 287 2703
imp 2704 89
imp 2705 104
imp 2698 2706
all 2707
all 2708
spec 606 127 793
spec 2709 302 2710
spec 2691 5 2711
spec 2671 1 2712
imp 862 2669
* 514 1
+ 2715 5
= 2716 519
imp 2717 89
all 2718
imp 2719 89
imp 2720 89
imp 518 2721
imp 2722 89
imp 528 2723
all 2724
= 690 318
imp 2726 89
all 2727
imp 2728 89
imp 2729 89
imp 307 2730
imp 2731 89
= 309 690
imp 2733 89
all 2734
imp 2735 89
imp 2736 89
imp 307 2737
imp 2738 89
imp 2732 2739
all 2740
all 2741
spec 611 127 793
spec 2742 112 2743
spec 2725 17 2744
spec 2714 5 2745
mp 469 2746 793
mp 2648 2713 2747
spec 2714 1 2745
mp 624 2749 793
mp 2640 2748 2750
intro 2751
intro 2752
gen 2753
gen 2754
gen 2755
gen 2756
gen 2757
mp 631 2632 2758
intro 2759
mp 307 793 793
intro 2761
intro 2762
mp 324 793 2763
intro 2764
dne 2765
mp 307 793 2766
mp 322 793 793
intro 2768
intro 2769
mp 324 793 2770
intro 2771
dne 2772
spec 2643 1 793
* 428 5
+ 2775 17
= 2776 1
= 1 364
refl 127
law 2779
subst 2778 127 318 793 2780
= 2776 42
= 470 461
spec 66 303 793
spec 2783 1 2784
refl 309
law 2786
subst 2782 308 317 2785 2787
subst 2777 318 127 2781 2788
mp 310 2774 2789
intro 2790
mp 2645 793 2791
intro 2792
gen 2793
mp 321 2773 2794
intro 2795
dne 2796
mp 313 2767 2797
intro 2798
intro 2799
gen 2800
gen 2801
gen 2802
gen 2803
mp 612 2760 2804
intro 2805
imp 573 89
all 2807
= 112 17
+ 568 17
= 569 2810
+ 1 127
= 2812 1699
= 127 112
imp 2813 2814
+ 1 364
= 2816 13
= 364 5
imp 2817 2818
all 2819
spec 46 112 793
spec 2820 17 2821
spec 2815 568 2822
* 563 17
+ 2824 127
= 2825 1
= 512 1
* 563 1
+ 2828 112
+ 2824 112
= 2829 2830
imp 264 1215
imp 121 2832
spec 214 5 793
spec 2833 1 2834
= 665 563
imp 2836 89
all 2837
imp 2838 89
= 562 1498
imp 2840 89
all 2841
imp 2842 89
+ 1325 112
= 2844 512
+ 2828 127
= 2846 512
imp 2847 204
imp 2845 2848
imp 2843 2849
= 1497 1709
imp 2851 89
all 2852
imp 2853 89
+ 1499 127
= 2855 519
* 1498 1
+ 2857 364
= 2858 519
imp 2859 204
imp 2856 2860
imp 2854 2861
all 2862
= 1708 2456
imp 2864 89
all 2865
imp 2866 89
+ 1710 364
= 2868 690
* 1709 1
+ 2870 17
= 2871 690
imp 2872 204
imp 2869 2873
imp 2867 2874
all 2875
all 2876
s 926
= 562 2878
imp 2879 89
all 2880
imp 2881 89
* 2456 5
+ 2883 112
= 2884 926
* 2456 1
+ 2886 17
= 2887 926
imp 2888 204
imp 2885 2889
imp 2882 2890
all 2891
all 2892
all 2893
= 569 1415
= 572 1415
imp 2896 204
imp 2895 2897
imp 567 2898
all 2899
all 2900
all 2901
all 2902
spec 581 364 793
spec 2903 127 2904
spec 2894 17 2905
spec 2877 112 2906
spec 2863 1 2907
spec 2850 5 2908
mp 2839 2909 793
mp 573 2910 793
mp 570 2911 793
mp 108 2835 2912
= 1497 1498
imp 2914 89
all 2915
imp 2916 89
= 2825 512
= 2829 512
imp 2919 264
imp 2918 2920
imp 2917 2921
= 1708 1709
imp 2923 89
all 2924
imp 2925 89
+ 1499 364
= 2927 519
+ 2857 127
= 2929 519
imp 2930 204
imp 2928 2931
imp 2926 2932
all 2933
+ 1709 1
= 2935 2456
imp 2936 89
all 2937
imp 2938 89
+ 1710 512
= 2940 690
imp 2941 2873
imp 2939 2942
all 2943
all 2944
spec 2894 112 2905
spec 2945 17 2946
spec 2934 5 2947
spec 2922 1 2948
mp 567 2949 793
mp 570 2950 793
mp 573 2951 793
mp 204 2913 2952
subst 1187 5 1 2953 2382
subst 783 1 5 2954 1263
refl 2810
law 2956
subst 2831 5 1 2955 2957
= 1 2844
refl 572
law 2960
subst 2959 572 364 793 2961
subst 2827 572 2810 2958 2962
subst 2826 364 2810 2963 793
mp 2811 2823 2964
mp 2809 793 2965
intro 2966
gen 2967
mp 2808 793 2968
intro 2969
dne 2970
mp 37 793 2971
intro 2972
gen 2973
mp 590 793 2974
intro 2975
dne 2976
intro 2977
mp 598 793 793
intro 2979
intro 2980
mp 600 793 2981
intro 2982
dne 2983
mp 598 2978 2984
intro 2985
mp 287 793 793
intro 2987
intro 2988
mp 600 793 2989
intro 2990
dne 2991
mp 287 2986 2992
intro 2993
mp 601 2994 793
intro 2995
mp 591 793 793
intro 2997
intro 2998
mp 593 793 2999
intro 3000
dne 3001
mp 591 2996 3002
intro 3003
mp 586 793 793
intro 3005
intro 3006
mp 593 793 3007
intro 3008
dne 3009
mp 586 3004 3010
intro 3011
mp 594 3012 793
intro 3013
intro 3014
gen 3015
gen 3016
gen 3017
gen 3018
mp 607 2806 3019
intro 3020
s 2825
+ 3022 1
= 3023 2825
imp 3024 89
all 3025
imp 3026 89
spec 181 569 793
+ 2844 1
= 3029 2825
imp 3030 89
all 3031
imp 3032 89
= 3023 2844
imp 3034 89
all 3035
imp 3036 89
* 1498 112
+ 3038 364
s 3039
+ 3040 1
* 1498 17
+ 3042 127
= 3041 3043
imp 3044 89
all 3045
imp 3046 89
+ 3043 1
= 3048 5
imp 3049 89
all 3050
imp 3051 89
= 3041 5
imp 3053 89
all 3054
imp 3055 89
imp 3052 3056
imp 3047 3057
* 1709 127
+ 3059 512
s 3060
+ 3061 1
= 3062 17
imp 3063 89
all 3064
imp 3065 89
= 3062 5
imp 3067 89
all 3068
imp 3069 89
imp 108 3070
imp 3066 3071
all 3072
s 569
spec 125 3074 793
spec 3073 572 3075
spec 3058 569 3076
+ 2824 563
+ 3078 1
= 3079 2844
imp 3080 89
all 3081
imp 3082 89
= 3023 3078
imp 3084 89
all 3085
imp 3086 89
+ 3038 1498
= 3041 3088
imp 3089 89
all 3090
imp 3091 89
+ 3088 1
= 3093 5
imp 3094 89
all 3095
imp 3096 89
imp 3097 3056
imp 3092 3098
+ 568 561
spec 3073 3100 3075
spec 3099 572 3101
+ 2824 561
+ 3103 1
= 3104 3078
imp 3105 89
all 3106
imp 3107 89
= 3023 3103
imp 3109 89
all 3110
imp 3111 89
+ 3038 563
= 3041 3113
imp 3114 89
all 3115
imp 3116 89
+ 3113 1
= 3118 5
imp 3119 89
all 3120
imp 3121 89
imp 3122 3056
imp 3117 3123
+ 568 283
spec 3073 3125 3075
spec 3124 3100 3126
= 3074 3125
= 3022 1
imp 3129 3056
spec 110 3074 793
spec 3130 3125 3131
= 1 3103
addS 568 112
law 3134
refl 3125
law 3136
subst 3133 3125 3074 3135 3137
mp 3128 3132 3138
mp 3112 3127 3139
+ 2824 1
= 3141 2824
imp 3142 89
all 3143
imp 3144 89
+ 3038 1
= 3146 3038
imp 3147 89
all 3148
imp 3149 89
= 1497 5
imp 3151 89
all 3152
imp 3153 89
+ 3038 5
= 3118 3155
imp 3156 89
all 3157
imp 3158 89
imp 3154 3159
imp 3150 3160
+ 3059 1
= 3162 3059
imp 3163 89
all 3164
imp 3165 89
+ 3059 17
+ 3167 1
+ 3059 5
= 3168 3169
imp 3170 89
all 3171
imp 3172 89
imp 108 3173
imp 3166 3174
all 3175
* 2456 364
+ 3177 1
= 3178 112
imp 3179 89
all 3180
imp 3181 89
+ 3177 17
+ 3183 1
= 3184 135
imp 3185 89
all 3186
imp 3187 89
imp 108 3188
imp 3182 3189
all 3190
all 3191
spec 144 568 793
spec 3192 568 3193
spec 3176 283 3194
spec 3161 561 3195
spec 92 568 793
mp 3145 3196 3197
mp 567 3198 793
mp 3108 3140 3199
mp 3087 3102 3200
+ 1325 1
= 3202 2844
imp 3203 89
all 3204
imp 3205 89
= 3079 1325
imp 3207 89
all 3208
imp 3209 89
= 3093 3042
imp 3211 89
all 3212
imp 3213 89
+ 3042 1
= 3215 5
imp 3216 89
all 3217
imp 3218 89
imp 3219 3097
imp 3214 3220
+ 3059 1709
+ 3222 1
= 3223 17
imp 3224 89
all 3225
imp 3226 89
= 3223 5
imp 3228 89
all 3229
imp 3230 89
imp 108 3231
imp 3227 3232
all 3233
spec 125 3100 793
spec 3234 571 3235
spec 3221 572 3236
* 563 168
+ 3238 1
= 3239 1325
imp 3240 89
all 3241
imp 3242 89
= 3079 3238
imp 3244 89
all 3245
imp 3246 89
* 1498 283
= 3093 3248
imp 3249 89
all 3250
imp 3251 89
+ 3248 1
= 3253 5
imp 3254 89
all 3255
imp 3256 89
imp 3257 3097
imp 3252 3258
* 561 6
spec 3234 3260 3235
spec 3259 571 3261
= 3100 3260
= 3078 1
imp 3264 3097
spec 110 3100 793
spec 3265 3260 3266
= 1 3238
mulS 561 5
law 3269
refl 3260
law 3271
subst 3268 3260 3100 3270 3272
mp 3263 3267 3273
mp 3247 3262 3274
= 1497 563
imp 3276 89
all 3277
imp 3278 89
= 1708 1498
imp 3280 89
all 3281
imp 3282 89
= 3253 1499
imp 3284 89
all 3285
imp 3286 89
imp 817 3287
imp 3283 3288
= 2935 1709
imp 3290 89
all 3291
imp 3292 89
* 1709 17
+ 3294 1
= 3295 1710
imp 3296 89
all 3297
imp 3298 89
imp 108 3299
imp 3293 3300
all 3301
+ 2456 1
= 3303 112
imp 3304 89
all 3305
imp 3306 89
* 2456 17
+ 3308 1
= 3309 148
imp 3310 89
all 3311
imp 3312 89
imp 108 3313
imp 3307 3314
all 3315
all 3316
spec 157 561 793
spec 3317 561 3318
spec 3302 6 3319
spec 3289 1 3320
spec 92 561 793
mp 3279 3321 3322
mp 186 3323 793
mp 3243 3275 3324
mp 3210 3237 3325
= 572 572
spec 3204 17 793
mp 3327 3328 2961
intro 3329
mp 3206 3326 3330
mp 3083 3201 3331
mp 3037 3077 3332
= 572 569
= 2844 1
imp 3335 3052
spec 110 572 793
spec 3336 569 3337
= 1 2825
refl 569
law 3340
subst 3339 569 364 793 3341
subst 3335 364 569 3342 793
mp 3334 3338 3343
mp 3033 3333 3344
mp 3027 3028 3345
intro 3346
imp 204 89
spec 559 1 793
spec 558 5 3349
mp 3348 3350 793
mp 186 3347 3351
intro 3352
dne 3353
intro 3354
intro 3355
intro 3356
gen 3357
gen 3358
gen 3359
gen 3360
gen 3361
gen 3362
mp 582 3021 3363
intro 3364
imp 783 89
spec 210 1 793
spec 209 5 3367
imp 272 264
spec 206 5 793
spec 3369 1 3370
mp 200 3371 793
mp 204 3368 3372
imp 1215 121
spec 110 5 793
spec 3374 1 3375
subst 783 1 5 793 1263
mp 104 3376 3377
mp 108 793 3378
intro 3379
mp 3366 3373 3380
intro 3381
gen 3382
gen 3383
mp 560 3365 3384
intro 3385
+ 5 317
= 3387 127
spec 2178 317 793
* 5 428
+ 17 3390
= 3391 1
= 25 42
spec 15 5 793
spec 3393 317 3394
subst 3392 318 127 2781 3395
mp 3388 3389 3396
intro 3397
mp 2180 793 3398
intro 3399
gen 3400
mp 321 2773 3401
intro 3402
dne 3403
intro 3404
gen 3405
gen 3406
gen 3407
gen 3408
mp 557 3386 3409
intro 3410
* 799 1
* 837 17
s 3413
= 3412 3414
imp 3415 89
all 3416
imp 3417 89
imp 987 3418
all 3419
imp 3420 89
all 3421
imp 204 368
imp 229 3423
all 3424
* 6 512
s 3426
* 3427 1
* 1772 17
s 3429
= 3428 3430
imp 3431 89
all 3432
imp 3433 89
imp 423 3434
all 3435
imp 3436 89
all 3437
imp 3438 89
imp 3425 3439
imp 359 3440
spec 442 17 793
spec 3441 5 3442
mp 493 3443 793
mp 500 3444 793
+ 842 112
= 5 3446
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
imp 2652 3451
imp 3452 89
imp 699 1649
imp 683 3454
all 3455
all 3456
imp 3457 89
imp 3453 3458
imp 3459 89
imp 3460 89
all 3461
imp 3462 89
s 2775
* 427 364
+ 3465 17
* 3464 3466
+ 364 3467
= 3468 462
imp 3469 89
all 3470
imp 3471 89
imp 3472 89
imp 460 3473
imp 3474 89
* 866 112
s 3476
* 865 519
+ 3478 127
* 3477 3479
+ 519 3480
= 3481 521
imp 3482 89
all 3483
imp 3484 89
imp 3485 89
imp 518 3486
imp 3487 89
imp 528 3488
imp 511 3489
all 3490
all 3491
imp 3492 89
imp 3475 3493
imp 3494 89
s 308
* 302 127
+ 3497 5
* 3496 3498
+ 127 3499
spec 3461 3500 793
= 25 427
imp 3502 89
all 3503
imp 3504 89
imp 121 1007
spec 175 5 793
spec 3506 302 3507
= 128 427
imp 3509 89
all 3510
imp 3511 89
= 25 127
imp 3513 89
all 3514
imp 3515 89
= 113 364
imp 3517 89
all 3518
imp 3519 89
imp 1381 121
imp 3520 3521
imp 108 635
imp 762 3523
all 3524
spec 125 5 793
spec 3525 112 3526
spec 3522 302 3527
mp 3516 3528 793
+ 721 1
= 3530 427
imp 3531 89
all 3532
imp 3533 89
= 128 721
imp 3535 89
all 3536
imp 3537 89
* 51 364
= 1127 3539
imp 3540 89
all 3541
imp 3542 89
+ 3539 1
= 3544 5
imp 3545 89
all 3546
imp 3547 89
imp 3548 1381
imp 3543 3549
= 1389 17
imp 3551 89
all 3552
imp 3553 89
imp 108 1393
imp 3554 3555
all 3556
* 51 112
spec 125 112 793
spec 3557 3558 3559
spec 3550 302 3560
= 112 3558
imp 2453 1381
spec 110 112 793
spec 3563 3558 3564
= 1 721
spec 56 112 793
refl 3558
law 3568
subst 3566 3558 112 3567 3569
mp 3562 3565 3570
mp 3538 3561 3571
= 128 127
imp 3573 89
all 3574
imp 3575 89
= 216 283
imp 3577 89
all 3578
imp 3579 89
= 216 561
imp 3581 89
all 3582
imp 3583 89
= 3544 568
imp 3585 89
all 3586
imp 3587 89
imp 1381 3588
imp 3584 3589
= 216 563
imp 3591 89
all 3592
imp 3593 89
* 51 17
+ 3595 1
= 3596 1325
imp 3597 89
all 3598
imp 3599 89
imp 108 3600
imp 3594 3601
all 3602
= 3596 148
imp 3604 89
all 3605
imp 3606 89
imp 108 3607
imp 493 3608
all 3609
all 3610
spec 157 51 793
spec 3611 168 3612
spec 3603 112 3613
spec 3590 112 3614
spec 220 17 793
mp 3580 3615 3616
spec 92 112 793
mp 3576 3617 3618
mp 3534 3572 3619
mp 3512 3529 3620
mp 3505 3508 3621
mp 460 793 3622
* 1 3498
+ 3624 127
* 3625 303
+ 3626 5
= 3500 3627
spec 3470 3625 793
s 470
* 3630 3466
+ 364 3631
* 1 3466
+ 3633 364
* 3634 428
+ 3635 17
= 3632 3636
s 2653
* 836 512
+ 3639 5
* 3638 3640
+ 512 3641
* 1 3640
+ 3643 512
* 3644 837
+ 3645 5
= 3642 3646
all 3647
s 2672
* 865 17
+ 3650 5
* 3649 3651
+ 17 3652
* 1 3651
+ 3654 17
* 3655 866
+ 3656 5
= 3653 3657
all 3658
all 3659
spec 455 302 793
spec 3660 127 3661
spec 3648 5 3662
spec 3637 1 3663
mp 3628 3629 3664
intro 3665
mp 3472 3623 3666
intro 3667
mp 3475 793 3668
= 2715 3480
imp 3670 89
all 3671
imp 3672 89
* 896 1
= 3674 5
imp 3675 89
all 3676
imp 3677 89
+ 690 5
= 3679 902
imp 3680 89
all 3681
imp 3682 89
imp 3683 89
imp 900 3684
imp 3685 89
imp 3678 3686
imp 909 3687
+ 3639 112
* 3414 3689
* 561 690
s 3691
= 169 3692
imp 3693 89
all 3694
imp 3695 89
* 1 3692
+ 3697 17
= 926 3698
imp 3699 89
all 3700
imp 3701 89
imp 3702 89
imp 3696 3703
imp 3704 89
* 3692 1
= 3706 5
imp 3707 89
all 3708
imp 3709 89
+ 926 5
= 3711 3698
imp 3712 89
all 3713
imp 3714 89
imp 3715 89
imp 3696 3716
imp 3717 89
imp 3710 3718
imp 3705 3719
all 3720
= 169 1809
imp 3722 89
all 3723
imp 3724 89
+ 1814 17
= 1415 3726
imp 3727 89
all 3728
imp 3729 89
imp 3730 89
imp 3725 3731
imp 3732 89
* 1809 1
= 3734 5
imp 3735 89
all 3736
imp 3737 89
+ 1415 5
= 3739 3726
imp 3740 89
all 3741
imp 3742 89
imp 3743 89
imp 3725 3744
imp 3745 89
imp 3738 3746
imp 3733 3747
all 3748
all 3749
= 1441 462
imp 3751 89
all 3752
imp 3753 89
imp 3754 89
imp 460 3755
imp 3756 89
+ 1441 5
= 3758 462
imp 3759 89
all 3760
imp 3761 89
imp 3762 89
imp 460 3763
imp 3764 89
imp 474 3765
imp 3757 3766
all 3767
all 3768
all 3769
spec 488 512 793
spec 3770 364 3771
spec 3750 5 3772
spec 3721 1 3773
spec 3688 3690 3774
mp 528 3775 793
= 2715 3477
imp 3777 89
all 3778
imp 3779 89
* 1498 519
s 3781
* 3782 127
s 3783
= 3674 3784
imp 3785 89
all 3786
imp 3787 89
* 3784 5
= 3674 3789
imp 3790 89
all 3791
imp 3792 89
imp 3788 3793
= 3706 17
imp 3795 89
all 3796
imp 3797 89
= 3706 69
imp 3799 89
all 3800
imp 3801 89
imp 3798 3802
all 3803
spec 249 799 793
spec 3804 3414 3805
spec 3794 3689 3806
= 7 512
imp 3808 89
all 3809
imp 3810 89
* 6 519
s 3812
* 3813 1
= 3814 3784
imp 3815 89
all 3816
imp 3817 89
imp 3811 3818
spec 3819 5 793
mp 511 3820 793
mp 3780 3807 3821
mp 3673 3776 3822
intro 3823
intro 3824
gen 3825
gen 3826
mp 3492 3669 3827
intro 3828
mp 3495 3501 3829
intro 3830
mp 3463 793 3831
intro 3832
gen 3833
mp 3422 3445 3834
intro 3835
dne 3836
intro 3837
intro 3838
intro 3839
gen 3840
gen 3841
gen 3842
gen 3843
mp 552 3411 3844
intro 3845
mp 460 793 793
intro 3847
intro 3848
mp 468 793 3849
intro 3850
dne 3851
mp 460 793 3852
mp 466 793 793
intro 3854
intro 3855
mp 468 793 3856
intro 3857
dne 3858
+ 512 17
= 3860 3446
imp 3861 89
all 3862
imp 3863 89
= 2653 17
imp 3865 89
all 3866
+ 519 112
+ 871 127
= 3868 3869
imp 3870 89
all 3871
imp 3872 89
* 8 837
+ 3874 112
= 3860 3875
spec 3871 8 793
* 18 866
+ 3878 127
= 1699 3879
* 5 837
+ 3881 112
= 1 519
refl 512
law 3884
subst 3883 512 3882 793 3885
* 17 866
+ 3887 127
+ 3888 1
= 3889 3879
* 866 5
= 1 3891
refl 2653
law 3893
subst 3892 2653 17 793 3894
subst 1232 17 2653 3895 1234
+ 3888 3891
= 3897 1
* 127 364
* 1 3899
* 1 364
* 5 3899
* 5 364
+ 3903 112
+ 3902 3904
+ 5 3905
+ 3901 3906
+ 3900 3907
+ 1 3908
= 1 3879
= 3879 1
+ 3902 3903
+ 5 3912
+ 3901 3913
+ 3900 3914
+ 1 3915
+ 3916 112
* 364 512
* 5 3918
* 5 512
* 17 3918
* 17 512
+ 3921 3922
+ 17 3923
+ 3920 3924
+ 3919 3925
+ 5 3926
+ 3927 127
= 3928 1
+ 3915 112
+ 1 3930
+ 3926 127
+ 5 3932
= 3933 8
= 3932 1
+ 3914 112
+ 3900 3936
+ 3925 127
+ 3919 3938
+ 3919 1
= 3939 3940
= 3938 1
+ 3913 112
+ 3901 3943
+ 3924 127
+ 3920 3945
+ 3920 1
= 3946 3947
= 3945 1
+ 3912 112
+ 5 3950
+ 3923 127
+ 17 3952
= 3953 25
+ 3923 1
+ 3922 1
+ 3921 3956
= 3955 3957
* 512 519
* 112 3959
+ 3960 5
+ 3961 1
+ 3960 8
= 3962 3963
all 3964
spec 23 3902 793
spec 3965 3903 3966
spec 3958 112 3967
refl 3951
law 3969
subst 3954 3950 3905 3968 3970
+ 3924 1
+ 17 3955
= 3972 3973
+ 112 8
= 159 3975
all 3976
spec 23 5 793
spec 3977 3912 3978
spec 3974 112 3979
subst 3949 3951 3906 3971 3980
refl 3944
law 3982
subst 3948 3943 3906 3981 3983
+ 3925 1
+ 3920 3972
= 3985 3986
* 17 519
+ 3988 5
+ 3989 1
+ 3988 8
= 3990 3991
all 3992
spec 23 3901 793
spec 3993 3913 3994
spec 3987 112 3995
subst 3942 3944 3907 3984 3996
refl 3937
law 3998
subst 3941 3936 3907 3997 3999
+ 3926 1
+ 3919 3985
= 4001 4002
* 17 3959
+ 4004 5
+ 4005 1
+ 4004 8
= 4006 4007
all 4008
spec 23 3900 793
spec 4009 3914 4010
spec 4003 112 4011
subst 3935 3937 3908 4000 4012
refl 3931
law 4014
subst 3934 3930 3908 4013 4015
+ 3927 1
+ 5 4001
= 4017 4018
spec 23 1 793
spec 22 3915 4020
spec 4019 112 4021
subst 3929 3931 3909 4016 4022
= 3879 2812
= 3878 1
+ 3899 364
+ 51 4026
* 13 4027
+ 5 17
+ 3918 512
+ 51 4030
* 4029 4031
= 4032 1
+ 3900 3901
+ 1 4034
+ 4035 3913
+ 3919 3920
+ 5 4037
+ 4038 3924
= 4039 1
+ 4034 3913
+ 1 4041
+ 4037 3924
+ 5 4043
= 4044 8
+ 4037 1
+ 3919 3947
= 4046 4047
spec 4009 3901 4010
spec 4048 3913 4049
refl 4042
law 4051
subst 4045 4041 3915 4050 4052
+ 4038 1
+ 5 4046
= 4054 4055
spec 22 4034 4020
spec 4056 3913 4057
subst 4040 4042 3916 4053 4058
* 1 4027
* 5 4027
+ 4060 4061
* 5 4031
* 17 4031
+ 4063 4064
= 4065 1
+ 4035 4061
+ 4038 4064
= 4068 4054
= 4064 1
* 5 51
* 5 4026
+ 4071 4072
* 17 51
* 17 4030
+ 4074 4075
= 4076 1
+ 5 4072
+ 17 4075
= 4079 25
+ 3918 1
* 17 4081
+ 3921 70
= 4082 4083
* 112 8
+ 148 238
= 4085 4086
all 4087
spec 74 5 793
spec 4088 3899 4089
spec 4084 364 4090
refl 4078
law 4092
subst 4080 4072 3912 4091 4093
+ 1 4075
= 4076 4095
spec 53 5 793
refl 4073
law 4098
subst 4096 4071 5 4097 4099
subst 4077 4078 3913 4094 4100
* 17 216
+ 4074 70
= 4102 4103
spec 4088 51 4089
spec 4104 4026 4105
subst 4070 4073 3913 4101 4106
refl 4067
law 4108
subst 4069 4061 3913 4107 4109
+ 1 4064
= 4065 4111
= 4063 1
* 1 4026
+ 52 4114
* 5 4030
+ 4071 4116
= 4117 1
+ 1 4114
+ 5 4116
= 4120 8
* 5 4081
+ 3919 59
= 4122 4123
spec 74 1 793
spec 73 3899 4125
spec 4124 364 4126
refl 4119
law 4128
subst 4121 4114 4034 4127 4129
+ 1 4116
= 4117 4131
spec 53 1 793
refl 4115
law 4134
subst 4132 52 1 4133 4135
subst 4118 4119 4035 4130 4136
* 5 216
+ 4071 59
= 4138 4139
spec 73 51 4125
spec 4140 4026 4141
subst 4113 4115 4035 4137 4142
refl 4062
law 4144
subst 4112 4060 4035 4143 4145
subst 4066 4067 4036 4110 4146
* 4029 1
+ 59 70
= 4148 4149
spec 80 1 793
spec 79 5 4151
spec 4150 4027 4152
subst 4033 4062 4036 4147 4153
subst 4033 4036 3916 4059 4154
* 13 837
* 4029 866
= 4157 4148
= 866 1
+ 4026 51
+ 4030 51
= 4161 1
+ 51 364
+ 3899 4163
+ 3918 216
+ 51 4081
= 4165 4166
+ 3959 8
+ 3959 1
+ 5 4169
= 4168 4170
all 4171
spec 34 3899 793
spec 4172 51 4173
spec 4167 364 4174
+ 364 51
+ 3899 4176
+ 512 51
+ 3918 4178
= 4179 4081
+ 1 512
= 1389 4181
spec 15 364 793
spec 4182 51 4183
refl 4177
law 4185
subst 4180 4176 4163 4184 4186
+ 4030 1
+ 3918 1389
= 4188 4189
+ 3959 5
+ 4191 1
= 4192 4168
all 4193
spec 23 3899 793
spec 4194 364 4195
spec 4190 51 4196
subst 4162 4177 4164 4187 4197
subst 4162 4164 4027 4175 4198
s 4026
= 1 4161
+ 4026 0
s 4202
+ 4030 0
s 4204
= 4205 193
add0 4026
law 4207
refl 4203
law 4209
subst 4206 4202 4026 4208 4210
addS 4026 0
law 4212
subst 4162 4203 4200 4211 4213
refl 4160
law 4215
subst 4201 4160 4200 4214 4216
= 866 193
= 865 1
+ 51 127
* 4220 364
* 4163 512
= 4222 1
+ 364 3899
spec 4182 3899 4183
+ 3539 3899
* 51 512
+ 4227 3918
+ 1 3918
= 4228 4229
spec 56 364 793
refl 4226
law 4232
subst 4230 3539 364 4231 4233
* 4163 1
* 364 1
+ 55 4236
= 4235 4237
+ 51 5
* 4239 1
+ 55 59
= 4240 4241
all 4242
spec 80 51 793
spec 4243 127 4244
spec 4238 364 4245
subst 4223 4226 4224 4234 4246
subst 4223 4224 4026 4225 4247
* 1 512
= 865 4249
= 563 1
+ 127 51
= 1127 2816
spec 15 127 793
spec 4253 51 4254
= 1 4176
= 4176 1
+ 127 0
s 4258
+ 364 0
s 4260
= 4261 193
add0 127
law 4263
refl 4259
law 4265
subst 4262 4258 127 4264 4266
addS 127 0
law 4268
subst 4257 4259 561 4267 4269
refl 4252
law 4271
subst 4256 4252 561 4270 4272
subst 4251 4252 4220 4255 4273
refl 836
law 4275
subst 4250 561 4220 4274 4276
subst 4219 4221 4026 4248 4277
refl 837
law 4279
subst 4218 836 4026 4278 4280
subst 4159 4200 4160 4217 4281
subst 4159 4160 4027 4199 4282
refl 4156
law 4284
subst 4158 837 4027 4283 4285
= 3878 871
spec 3393 1 3394
refl 3874
law 4289
subst 4287 8 13 4288 4290
subst 4025 4156 4028 4286 4291
subst 4025 4028 3916 4155 4292
refl 3875
law 4294
subst 4024 3874 3916 4293 4295
subst 3911 3917 3909 4023 4296
subst 3910 3875 3909 4297 4295
+ 3906 4035
+ 3922 127
+ 3921 4300
+ 17 4301
+ 4302 4038
= 4303 1
+ 3901 3905
+ 3900 4305
+ 1 4306
+ 5 4307
+ 3920 4301
+ 3919 4309
+ 5 4310
+ 17 4311
= 4312 1
+ 5 4306
+ 1 4314
+ 17 4310
+ 5 4316
= 4317 8
= 4316 1
+ 5 4305
+ 3900 4320
+ 17 4309
+ 3919 4322
= 4323 3940
+ 17 3947
+ 3920 25
= 4325 4326
+ 5 113
= 3975 4328
all 4329
spec 34 5 793
spec 4330 3901 4331
spec 4327 3905 4332
refl 4321
law 4334
subst 4324 4320 3907 4333 4335
+ 17 3940
+ 3919 25
= 4337 4338
spec 4330 3900 4331
spec 4339 4305 4340
subst 4319 4321 3908 4336 4341
refl 4315
law 4343
subst 4318 4314 3908 4342 4344
spec 4330 1 4331
spec 32 4306 4346
subst 4313 4315 3909 4345 4347
+ 3905 4035
+ 5 4349
+ 4301 4038
+ 17 4351
= 4352 25
= 4351 1
+ 3901 3904
+ 3900 4355
+ 1 4356
+ 3902 4357
+ 3920 4300
+ 3919 4359
+ 5 4360
+ 3921 4361
= 4362 1
+ 3902 4356
+ 1 4364
+ 3921 4360
+ 5 4366
= 4367 8
= 4366 1
+ 3902 4355
+ 3900 4370
+ 3921 4359
+ 3919 4372
= 4373 3940
+ 3921 3947
+ 3921 1
+ 3920 4376
= 4375 4377
+ 3960 1
+ 5 4379
= 3963 4380
all 4381
spec 34 3902 793
spec 4382 3901 4383
spec 4378 3904 4384
refl 4371
law 4386
subst 4374 4370 4305 4385 4387
+ 3921 3940
+ 3919 4376
= 4389 4390
spec 4382 3900 4383
spec 4391 4355 4392
subst 4369 4371 4306 4388 4393
refl 4365
law 4395
subst 4368 4364 4306 4394 4396
+ 3921 8
+ 5 4376
= 4398 4399
spec 4382 1 4383
spec 4400 4356 4401
subst 4363 4365 4307 4397 4402
+ 3904 4035
+ 3902 4404
+ 4300 4038
+ 3921 4406
= 4407 4376
= 4406 1
+ 3901 112
+ 3900 4410
+ 1 4411
+ 3903 4412
+ 3920 127
+ 3919 4414
+ 5 4415
+ 3922 4416
= 4417 1
+ 3903 4411
+ 1 4419
+ 3922 4415
+ 5 4421
= 4422 8
= 4421 1
+ 3903 4410
+ 3900 4425
+ 3922 4414
+ 3919 4427
= 4428 3940
+ 3922 3947
+ 3920 3956
= 4430 4431
* 112 519
+ 4433 8
+ 4433 1
+ 5 4435
= 4434 4436
all 4437
spec 34 3903 793
spec 4438 3901 4439
spec 4432 112 4440
refl 4426
law 4442
subst 4429 4425 4355 4441 4443
+ 3922 3940
+ 3919 3956
= 4445 4446
spec 4438 3900 4439
spec 4447 4410 4448
subst 4424 4426 4356 4444 4449
refl 4420
law 4451
subst 4423 4419 4356 4450 4452
+ 3922 8
+ 5 3956
= 4454 4455
spec 4438 1 4439
spec 4456 4411 4457
subst 4418 4420 4357 4453 4458
+ 112 4035
+ 3903 4460
+ 127 4038
+ 3922 4462
= 4463 3956
= 4462 1
+ 112 4034
+ 1 4466
+ 127 4037
+ 5 4468
= 4469 8
= 4468 1
+ 112 3901
+ 3900 4472
+ 127 3920
+ 3919 4474
= 4475 3940
= 128 2812
spec 15 112 793
spec 4477 3901 4478
refl 4473
law 4480
subst 4476 4472 4410 4479 4481
+ 127 3940
+ 3919 128
= 4483 4484
+ 364 8
+ 5 1127
= 4486 4487
all 4488
spec 34 112 793
spec 4489 3900 4490
spec 4485 3901 4491
subst 4471 4473 4411 4482 4492
refl 4467
law 4494
subst 4470 4466 4411 4493 4495
+ 127 8
+ 5 128
= 4497 4498
spec 4489 1 4490
spec 4499 4034 4500
subst 4465 4467 4412 4496 4501
refl 4461
law 4503
subst 4464 4460 4412 4502 4504
+ 4300 1
+ 3922 128
= 4506 4507
+ 4433 5
+ 4509 1
= 4510 4434
all 4511
spec 23 3903 793
spec 4512 112 4513
spec 4508 4035 4514
subst 4409 4461 4413 4505 4515
subst 4409 4413 4357 4459 4516
refl 4405
law 4518
subst 4408 4404 4357 4517 4519
+ 4301 1
+ 3921 4506
= 4521 4522
spec 3965 3904 3966
spec 4523 4035 4524
subst 4354 4405 4358 4520 4525
subst 4354 4358 4307 4403 4526
refl 4350
law 4528
subst 4353 4349 4307 4527 4529
+ 4302 1
+ 17 4521
= 4531 4532
spec 3977 3905 3978
spec 4533 4035 4534
subst 4304 4350 4308 4530 4535
subst 4304 4308 3909 4348 4536
+ 3906 2653
+ 4302 3891
= 4539 4531
= 3891 1
* 4027 1
* 4031 5
= 4543 1
* 4026 1
+ 55 4545
* 51 5
* 4030 5
+ 4547 4548
= 4549 1
+ 1 4545
+ 5 4548
= 4552 8
= 4548 1
* 3899 1
+ 4555 4236
* 3918 5
* 512 5
+ 4557 4558
= 4559 1
+ 3900 4236
+ 3919 4558
= 4562 3940
* 512 1
= 4564 4249
spec 66 364 793
spec 4565 1 4566
refl 4561
law 4568
subst 4563 4236 3901 4567 4569
+ 1 4558
= 4559 4571
= 4557 1
* 127 3901
* 364 3920
= 4575 1
* 1 127
* 4577 364
* 3903 1
* 5 4236
= 4579 4580
spec 86 1 793
spec 85 127 4582
spec 4581 364 4583
* 127 1
* 4585 364
* 364 5
* 4587 512
= 4588 4249
= 4236 3901
spec 66 127 793
spec 4590 1 4591
refl 4586
law 4593
subst 4589 4585 4577 4592 4594
= 1 4588
* 4587 1
* 364 59
= 4597 4598
* 4558 1
* 512 59
= 4600 4601
all 4602
spec 86 127 793
spec 4603 1 4604
spec 4599 364 4605
subst 4596 4586 4574 4606 4594
subst 4576 4586 4578 4595 4607
subst 4576 4578 3900 4584 4608
* 127 4236
* 364 4558
= 4611 4236
refl 4610
law 4613
subst 4612 4236 3901 4567 4614
* 3918 1
* 364 4564
= 4616 4617
spec 4603 364 4604
spec 4618 1 4619
subst 4573 4610 4574 4615 4620
subst 4573 4574 3900 4609 4621
refl 4556
law 4623
subst 4572 4555 3900 4622 4624
subst 4560 4561 4034 4570 4625
* 4030 1
+ 4616 4564
= 4627 4628
* 4191 1
* 3959 1
+ 4631 59
= 4630 4632
all 4633
spec 80 3899 793
spec 4634 364 4635
spec 4629 1 4636
subst 4554 4556 4034 4626 4637
refl 4551
law 4639
subst 4553 4545 4034 4638 4640
+ 1 4548
= 4549 4642
spec 56 1 793
refl 4546
law 4645
subst 4643 55 1 4644 4646
subst 4550 4551 4035 4641 4647
* 4031 1
+ 55 4627
= 4649 4650
spec 4243 4026 4244
spec 4651 1 4652
subst 4544 4546 4035 4648 4653
= 3891 64
subst 4655 837 4027 4283 3894
subst 4541 4542 4035 4654 4656
refl 4538
law 4658
subst 4540 2653 4035 4657 4659
+ 1 3891
= 3897 4661
= 3888 1
= 3888 2812
= 3887 1
= 3887 70
refl 3881
law 4667
subst 4666 837 4027 4283 4668
subst 4665 4061 3913 4107 4669
refl 3882
law 4671
subst 4664 3881 3913 4670 4672
subst 4663 3943 3906 3981 4673
+ 3882 2653
refl 4675
law 4676
subst 4662 3882 3906 4674 4677
subst 3898 4538 4299 4660 4678
subst 3898 4299 3909 4537 4679
subst 3898 3909 3875 4298 4680
subst 3890 2653 17 3896 4681
subst 3880 3882 512 3886 4682
mp 3876 3877 4683
intro 4684
mp 3873 793 4685
intro 4686
gen 4687
mp 3867 793 4688
intro 4689
dne 4690
mp 3864 793 4691
intro 4692
gen 4693
mp 465 3859 4694
intro 4695
dne 4696
mp 479 3853 4697
intro 4698
intro 4699
intro 4700
gen 4701
gen 4702
gen 4703
gen 4704
gen 4705
mp 489 3846 4706
intro 4707
* 127 112
+ 4709 17
* 666 4710
+ 112 4711
= 4712 1
* 5 112
* 1 4714
* 17 112
* 1 4716
* 112 112
* 17 4718
* 1 4719
+ 17 4716
+ 5 4721
+ 4720 4722
+ 4717 4723
+ 4715 4724
+ 64 4725
* 5 4710
+ 4727 112
* 4728 561
+ 4729 17
= 1 4730
= 4730 1
+ 4720 4721
+ 4717 4733
+ 4715 4734
+ 64 4735
+ 4736 5
* 5 17
* 17 127
* 5 4739
* 112 127
* 5 4741
* 127 127
* 112 4743
* 5 4744
+ 112 4741
+ 4745 4746
+ 4742 4747
+ 4740 4748
+ 4738 4749
+ 4750 17
= 4751 1
+ 4735 5
+ 64 4753
+ 4749 17
+ 4738 4755
+ 4738 1
= 4756 4757
= 4755 1
+ 4734 5
+ 4715 4760
+ 4748 17
+ 4740 4762
+ 4740 1
= 4763 4764
= 4762 1
+ 4733 5
+ 4717 4767
+ 4747 17
+ 4742 4769
+ 4742 1
= 4770 4771
= 4769 1
+ 4721 5
+ 4720 4774
+ 4746 17
+ 4745 4776
+ 4745 1
= 4777 4778
= 4776 1
+ 5 4716
+ 17 4781
+ 112 25
+ 17 113
= 4783 4784
all 4499
spec 34 17 793
spec 4786 5 4787
spec 4785 4716 4788
+ 4716 5
+ 17 4790
+ 4741 17
+ 112 4792
= 4793 113
+ 4741 1
+ 1 4741
= 4795 4796
spec 15 4716 793
spec 4797 5 4798
refl 4791
law 4800
subst 4794 4790 4781 4799 4801
+ 4746 1
+ 112 4795
= 4803 4804
+ 1484 1
= 4806 4497
all 4807
spec 23 17 793
spec 4808 4716 4809
spec 4805 5 4810
subst 4780 4791 4782 4802 4811
subst 4780 4782 4722 4789 4812
refl 4775
law 4814
subst 4779 4774 4722 4813 4815
+ 4747 1
+ 4745 4803
= 4817 4818
* 364 364
* 127 4820
* 17 4821
+ 4822 5
+ 4823 1
+ 4822 8
= 4824 4825
all 4826
spec 23 4720 793
spec 4827 4721 4828
spec 4819 5 4829
subst 4773 4775 4723 4816 4830
refl 4768
law 4832
subst 4772 4767 4723 4831 4833
+ 4748 1
+ 4742 4817
= 4835 4836
* 17 3899
+ 4838 5
+ 4839 1
+ 4838 8
= 4840 4841
all 4842
spec 23 4717 793
spec 4843 4733 4844
spec 4837 5 4845
subst 4766 4768 4724 4834 4846
refl 4761
law 4848
subst 4765 4760 4724 4847 4849
+ 4749 1
+ 4740 4835
= 4851 4852
* 112 364
* 17 4854
+ 4855 5
+ 4856 1
+ 4855 8
= 4857 4858
all 4859
spec 23 4715 793
spec 4860 4734 4861
spec 4853 5 4862
subst 4759 4761 4725 4850 4863
refl 4754
law 4865
subst 4758 4753 4725 4864 4866
+ 4750 1
+ 4738 4851
= 4868 4869
+ 4790 1
+ 4716 8
= 4871 4872
all 4873
spec 23 64 793
spec 4874 4735 4875
spec 4870 5 4876
subst 4752 4754 4726 4867 4877
= 4730 42
= 4729 1
+ 4717 17
+ 64 4881
+ 51 112
* 4882 4883
+ 4742 112
+ 4738 4885
* 4886 4220
= 4887 1
+ 64 4715
+ 4889 4734
+ 4738 4740
+ 4891 1
+ 4738 4764
= 4892 4893
spec 4874 4715 4875
spec 4894 4734 4895
* 64 4883
* 4881 4883
+ 4897 4898
* 4738 4220
* 4885 4220
+ 4900 4901
= 4902 1
+ 4889 4898
+ 4891 4901
= 4905 4892
= 4901 1
+ 4717 4720
+ 4908 4721
+ 4742 4745
+ 4910 1
+ 4742 4778
= 4911 4912
spec 4843 4720 4844
spec 4913 4721 4914
* 4717 4883
* 17 4883
+ 4916 4917
* 4742 4220
* 112 4220
+ 4919 4920
= 4921 1
+ 4908 4917
+ 4910 4920
= 4924 4911
= 4920 1
+ 4074 4716
* 112 51
+ 4928 4741
= 4929 4796
spec 53 17 793
refl 4927
law 4932
subst 4930 4074 17 4931 4933
* 112 216
+ 4928 238
= 4935 4936
* 127 8
* 127 5
+ 4939 4585
= 4938 4940
all 4941
spec 74 17 793
spec 4942 51 4943
spec 4937 112 4944
subst 4926 4927 4721 4934 4945
refl 4923
law 4947
subst 4925 4917 4721 4946 4948
+ 1 4920
= 4921 4950
= 4919 1
* 4717 51
* 4717 112
+ 4953 4954
* 4742 51
* 4742 127
+ 4956 4957
= 4958 1
+ 4717 4954
+ 4742 4957
= 4961 4771
= 4957 1
* 4716 112
* 1 4964
* 4741 127
* 5 4966
= 4967 59
* 4741 1
* 112 4585
= 4969 4970
* 4939 1
* 127 59
= 4972 4973
all 4974
spec 86 17 793
spec 4975 112 4976
spec 4971 112 4977
refl 4965
law 4979
subst 4968 4964 4719 4978 4980
* 4742 1
* 5 4969
= 4982 4983
spec 85 4716 4582
spec 4984 112 4985
subst 4963 4965 4720 4981 4986
refl 4960
law 4988
subst 4962 4954 4720 4987 4989
+ 1 4957
= 4958 4991
spec 53 4717 793
refl 4955
law 4994
subst 4992 4953 4717 4993 4995
subst 4959 4960 4908 4990 4996
* 4742 216
+ 4956 4982
= 4998 4999
* 4838 8
* 4838 5
* 4838 1
+ 5002 5003
= 5001 5004
all 5005
spec 74 4717 793
spec 5006 51 5007
spec 5000 112 5008
subst 4952 4955 4908 4997 5009
refl 4918
law 5011
subst 4951 4916 4908 5010 5012
subst 4922 4923 4909 4949 5013
* 4885 1
+ 4982 238
= 5015 5016
* 4839 1
+ 5003 59
= 5018 5019
all 5020
spec 80 4717 793
spec 5021 17 5022
spec 5017 4883 5023
subst 4907 4918 4909 5014 5024
subst 4907 4909 4734 4915 5025
refl 4904
law 5027
subst 4906 4898 4734 5026 5028
+ 1 4901
= 4902 5030
= 4900 1
* 64 51
* 64 112
+ 5033 5034
* 4738 51
* 4738 127
+ 5036 5037
= 5038 1
+ 64 5034
+ 4738 5037
= 5041 4757
* 4738 1
* 5 70
= 5043 5044
spec 85 5 4582
spec 5045 112 5046
refl 5040
law 5048
subst 5042 5034 4715 5047 5049
+ 1 5037
= 5038 5051
spec 53 64 793
refl 5035
law 5054
subst 5052 5033 64 5053 5055
subst 5039 5040 4889 5050 5056
* 4738 216
+ 5036 5043
= 5058 5059
* 4716 8
* 4716 5
* 4716 1
+ 5062 5063
= 5061 5064
all 5065
spec 74 64 793
spec 5066 51 5067
spec 5060 112 5068
subst 5032 5035 4889 5057 5069
refl 4899
law 5071
subst 5031 4897 4889 5070 5072
subst 4903 4904 4890 5029 5073
* 4886 1
+ 5043 5015
= 5075 5076
* 4790 1
+ 5063 59
= 5078 5079
all 5080
spec 80 64 793
spec 5081 4881 5082
spec 5077 4883 5083
subst 4888 4899 4890 5074 5084
subst 4888 4890 4736 4896 5085
* 4882 283
* 4886 561
= 5088 5075
= 561 1
+ 112 51
spec 4477 51 4478
= 1 4252
= 4252 1
+ 112 0
s 5095
= 4259 193
add0 112
law 5098
refl 5096
law 5100
subst 5097 5095 112 5099 5101
addS 112 0
law 5103
subst 5094 5096 283 5102 5104
refl 5091
law 5106
subst 5093 5091 283 5105 5107
subst 5090 5091 4883 5092 5108
refl 5087
law 5110
subst 5089 283 4883 5109 5111
* 1 561
= 4729 5113
= 4728 1
+ 64 4717
+ 5116 17
+ 4738 4742
+ 5118 1
+ 4738 4771
= 5119 5120
spec 4874 4717 4875
spec 5121 17 5122
= 4728 1699
= 4727 1
* 1 4781
* 5 25
+ 4738 59
= 5127 5128
spec 73 5 4125
spec 5129 4716 5130
= 4727 59
= 4710 1
= 4710 42
= 4585 4577
spec 66 112 793
spec 5135 17 5136
refl 445
law 5138
subst 5134 348 4716 5137 5139
subst 5133 4790 4781 4799 5140
refl 448
law 5142
subst 5132 445 4781 5141 5143
subst 5125 5126 5116 5131 5144
refl 449
law 5146
subst 5124 448 5116 5145 5147
subst 5115 5117 4882 5123 5148
refl 450
law 5150
subst 5114 449 4882 5149 5151
subst 4880 5087 4884 5112 5152
subst 4880 4884 4736 5086 5153
refl 451
law 5155
subst 4879 450 4736 5154 5156
subst 4732 4737 4726 4878 5157
subst 4731 451 4726 5158 5156
+ 4720 4781
+ 4717 5160
+ 4715 5161
+ 64 5162
+ 17 5163
+ 17 4741
+ 4745 5165
+ 4742 5166
+ 4740 5167
+ 4738 5168
+ 112 5169
= 5170 1
+ 17 5162
+ 64 5172
+ 112 5168
+ 4738 5174
= 5175 4757
= 5174 1
+ 17 5161
+ 4715 5178
+ 112 5167
+ 4740 5180
= 5181 4764
= 5180 1
+ 17 5160
+ 4717 5184
+ 112 5166
+ 4742 5186
= 5187 4771
= 5186 1
+ 4720 4782
+ 112 5165
+ 4745 5191
= 5192 4778
refl 5190
law 5194
subst 5193 4782 4722 4789 5195
+ 112 4778
+ 4745 113
= 5197 5198
spec 4786 4720 4787
spec 5199 4781 5200
subst 5189 5190 4723 5196 5201
refl 5185
law 5203
subst 5188 5184 4723 5202 5204
+ 112 4771
+ 4742 113
= 5206 5207
spec 4786 4717 4787
spec 5208 5160 5209
subst 5183 5185 4724 5205 5210
refl 5179
law 5212
subst 5182 5178 4724 5211 5213
+ 112 4764
+ 4740 113
= 5215 5216
spec 4786 4715 4787
spec 5217 5161 5218
subst 5177 5179 4725 5214 5219
refl 5173
law 5221
subst 5176 5172 4725 5220 5222
+ 112 4757
+ 4738 113
= 5224 5225
spec 4786 64 4787
spec 5226 5162 5227
subst 5171 5173 4726 5223 5228
= 4712 113
= 4711 1
* 1 112
+ 1 5232
+ 51 5233
* 5234 4781
* 5 127
+ 5 5236
+ 51 5237
* 5238 5165
= 5239 1
+ 4715 4908
+ 64 5241
+ 4781 5242
+ 4740 4910
+ 4738 5244
+ 5165 5245
= 5246 1
+ 4720 4716
+ 4717 5248
+ 4715 5249
+ 64 5250
+ 5 5251
+ 4745 4741
+ 4742 5253
+ 4740 5254
+ 4738 5255
+ 17 5256
= 5257 1
+ 5 5250
+ 64 5259
+ 17 5255
+ 4738 5261
= 5262 4757
= 5261 1
+ 5 5249
+ 4715 5265
+ 17 5254
+ 4740 5267
= 5268 4764
= 5267 1
+ 5 5248
+ 4717 5271
+ 17 5253
+ 4742 5273
= 5274 4771
+ 17 4778
+ 4745 25
= 5276 5277
spec 4330 4720 4331
spec 5278 4716 5279
refl 5272
law 5281
subst 5275 5271 5160 5280 5282
+ 17 4771
+ 4742 25
= 5284 5285
spec 4330 4717 4331
spec 5286 5248 5287
subst 5270 5272 5161 5283 5288
refl 5266
law 5290
subst 5269 5265 5161 5289 5291
+ 17 4764
+ 4740 25
= 5293 5294
spec 4330 4715 4331
spec 5295 5249 5296
subst 5264 5266 5162 5292 5297
refl 5260
law 5299
subst 5263 5259 5162 5298 5300
+ 17 4757
+ 4738 25
= 5302 5303
spec 4330 64 4331
spec 5304 5250 5305
subst 5258 5260 5163 5301 5306
+ 4716 5242
+ 5 5308
+ 4741 5245
+ 17 5310
= 5311 25
= 5310 1
+ 4716 5241
+ 64 5314
+ 4741 5244
+ 4738 5316
= 5317 4757
= 5316 1
+ 4716 4908
+ 4715 5320
+ 4741 4910
+ 4740 5322
= 5323 4764
= 5322 1
+ 4716 4720
+ 4717 5326
+ 4741 4745
+ 4742 5328
= 5329 4771
spec 4797 4720 4798
refl 5327
law 5332
subst 5330 5326 5248 5331 5333
+ 4741 4771
+ 4742 4795
= 5335 5336
+ 3899 8
+ 3899 1
+ 5 5339
= 5338 5340
all 5341
spec 34 4716 793
spec 5342 4717 5343
spec 5337 4720 5344
subst 5325 5327 5249 5334 5345
refl 5321
law 5347
subst 5324 5320 5249 5346 5348
+ 4741 4764
+ 4740 4795
= 5350 5351
spec 5342 4715 5343
spec 5352 4908 5353
subst 5319 5321 5250 5349 5354
refl 5315
law 5356
subst 5318 5314 5250 5355 5357
+ 4741 4757
+ 4738 4795
= 5359 5360
spec 5342 64 5343
spec 5361 5241 5362
subst 5313 5315 5251 5358 5363
refl 5309
law 5365
subst 5312 5308 5251 5364 5366
+ 5165 1
+ 17 4795
= 5368 5369
spec 3977 4716 3978
spec 5370 5242 5371
subst 5247 5309 5252 5367 5372
subst 5247 5252 5163 5307 5373
* 51 4781
* 5233 4781
+ 5375 5376
* 51 5165
* 5237 5165
+ 5378 5379
= 5380 1
+ 4781 5376
+ 5165 5379
= 5383 5368
= 5379 1
+ 4715 4720
+ 5116 5386
+ 4740 4745
+ 5118 5388
= 5389 1
+ 4717 5386
+ 64 5391
+ 4742 5388
+ 4738 5393
= 5394 4757
+ 4742 4764
+ 4740 4771
= 5396 5397
+ 4838 1
+ 5 5399
= 4841 5400
all 5401
spec 34 4717 793
spec 5402 4715 5403
spec 5398 4720 5404
refl 5392
law 5406
subst 5395 5391 5241 5405 5407
spec 5121 5386 5122
subst 5390 5392 5242 5408 5409
* 5232 4781
+ 5126 5411
* 5 5165
* 5236 5165
+ 5413 5414
= 5415 1
+ 5116 5411
+ 5118 5414
= 5418 5119
= 5414 1
* 5232 5
* 5232 4716
+ 5421 5422
* 5236 17
* 5236 4741
+ 5424 5425
= 5426 1
+ 4715 5422
+ 4740 5425
= 5429 4764
= 5425 1
* 112 4716
* 1 5432
* 127 4741
* 5 5434
= 5435 59
= 5434 1
* 348 112
* 4709 127
= 5439 4577
refl 5438
law 5441
subst 5440 348 4716 5137 5442
= 1 5439
* 4709 1
* 127 238
= 5445 5446
all 4599
spec 86 112 793
spec 5448 17 5449
spec 5447 112 5450
subst 5444 5438 5432 5451 5442
subst 5437 5438 4964 5443 5452
subst 5437 4964 4719 4978 5453
refl 5433
law 5455
subst 5436 5432 4719 5454 5456
* 5236 1
* 5 4585
= 5458 5459
spec 85 112 4582
spec 5460 4716 5461
subst 5431 5433 4720 5457 5462
refl 5428
law 5464
subst 5430 5422 4720 5463 5465
+ 1 5425
= 5426 5467
= 5424 1
* 1 148
* 5 146
= 5471 59
spec 5135 5 5136
refl 5470
law 5474
subst 5472 148 4714 5473 5475
spec 5460 5 5461
subst 5469 5470 4715 5476 5477
refl 5423
law 5479
subst 5468 5421 4715 5478 5480
subst 5427 5428 5386 5466 5481
* 5236 25
+ 5424 5458
= 5483 5484
* 17 364
* 5486 8
* 5486 5
* 5486 1
+ 5488 5489
= 5487 5490
all 5491
spec 74 5232 793
spec 5492 5 5493
spec 5485 4716 5494
subst 5420 5423 5386 5482 5495
refl 5417
law 5497
subst 5419 5411 5386 5496 5498
+ 1 5414
= 5415 5500
refl 5412
law 5502
subst 5501 5126 5116 5131 5503
subst 5416 5417 5387 5499 5504
* 5237 1
+ 59 5458
= 5506 5507
spec 79 5232 4151
spec 5508 4781 5509
subst 5385 5412 5387 5505 5510
subst 5385 5387 5242 5410 5511
refl 5382
law 5513
subst 5384 5376 5242 5512 5514
+ 1 5379
= 5380 5516
= 5378 1
* 51 4716
+ 4547 5519
* 51 4741
+ 3595 5521
= 5522 1
+ 5 5519
+ 17 5521
= 5525 25
spec 56 4716 793
refl 5524
law 5528
subst 5526 5519 4716 5527 5529
+ 1 5521
= 5522 5531
spec 56 5 793
refl 5520
law 5534
subst 5532 4547 5 5533 5535
subst 5523 5524 4781 5530 5536
* 51 25
+ 3595 55
= 5538 5539
* 51 8
+ 4547 55
= 5541 5542
all 5543
spec 74 51 793
spec 5544 5 5545
spec 5540 4716 5546
subst 5518 5520 4781 5537 5547
refl 5377
law 5549
subst 5517 5375 4781 5548 5550
subst 5381 5382 5243 5515 5551
* 5238 1
+ 55 5506
= 5553 5554
spec 4243 5233 4244
spec 5555 4781 5556
subst 5240 5377 5243 5552 5557
subst 5240 5243 5163 5374 5558
* 5234 445
* 5238 4710
= 5561 5553
refl 5560
law 5563
subst 5562 445 4781 5141 5564
* 1 4710
= 4711 5566
= 666 1
+ 5233 51
+ 5237 51
= 5570 1
+ 51 5232
+ 1 5572
+ 5 216
+ 51 8
= 5574 5575
spec 34 1 793
spec 33 51 5577
spec 5576 5232 5578
+ 5232 51
+ 1 5580
+ 5236 51
+ 5 5582
= 5583 8
+ 5236 1
+ 1 5236
= 5585 5586
spec 15 5232 793
spec 5587 51 5588
refl 5581
law 5590
subst 5584 5580 5572 5589 5591
+ 5237 1
+ 5 5585
= 5593 5594
spec 22 5232 4020
spec 5595 51 5596
subst 5571 5581 5573 5592 5597
subst 5571 5573 5234 5579 5598
s 5233
= 1 5570
+ 5233 0
s 5602
+ 5237 0
s 5604
= 5605 193
add0 5233
law 5607
refl 5603
law 5609
subst 5606 5602 5233 5608 5610
addS 5233 0
law 5612
subst 5571 5603 5600 5611 5613
refl 5569
law 5615
subst 5601 5569 5600 5614 5616
= 666 193
= 568 1
* 4883 1
* 4220 5
= 5621 1
+ 55 238
+ 4547 4939
= 5624 1
+ 1 238
+ 5 4939
= 5627 8
spec 5135 1 5136
refl 5626
law 5630
subst 5628 238 5232 5629 5631
+ 1 4939
= 5624 5633
refl 5623
law 5635
subst 5634 55 1 4644 5636
subst 5625 5626 5233 5632 5637
* 4220 1
+ 55 4585
= 5639 5640
spec 4243 112 4244
spec 5641 1 5642
subst 5622 5623 5233 5638 5643
= 568 64
refl 288
law 5646
subst 5645 283 4883 5109 5647
subst 5619 5620 5233 5644 5648
refl 444
law 5650
subst 5618 288 5233 5649 5651
subst 5568 5600 5569 5617 5652
subst 5568 5569 5234 5599 5653
refl 446
law 5655
subst 5567 444 5234 5654 5656
subst 5231 5560 5235 5565 5657
subst 5231 5235 5163 5559 5658
refl 447
law 5660
subst 5230 446 5163 5659 5661
subst 4713 5164 4726 5229 5662
subst 4713 4726 451 5159 5663
gen 5664
gen 5665
gen 5666
gen 5667
mp 456 4708 5668
intro 5669
imp 423 3418
all 5671
imp 5672 89
all 5673
imp 5674 89
imp 204 5675
all 5676
spec 5676 1 793
spec 92 1 793
mp 92 5678 5679
intro 5680
imp 287 3418
all 5682
imp 5683 89
all 5684
imp 5685 89
imp 379 5686
imp 5676 5687
all 5688
= 7 0
imp 5690 89
all 5691
imp 5692 89
imp 5693 434
all 5694
imp 5695 89
all 5696
imp 5697 89
imp 97 5698
ind 5676
* 6 112
s 5701
* 5702 1
* 303 0
s 5704
= 5703 5705
imp 5706 89
all 5707
imp 5708 89
imp 5693 5709
all 5710
spec 5696 0 793
spec 181 1 793
imp 97 186
imp 1039 5714
= 665 17
imp 5716 89
all 5717
imp 5718 89
imp 108 817
imp 5719 5720
all 5721
spec 125 193 793
spec 5722 0 5723
spec 5715 1 5724
mp 5693 5725 793
spec 97 1 793
mp 97 5726 5727
mp 180 5713 5728
intro 5729
dne 5730
intro 5731
gen 5732
mp 5711 5712 5733
intro 5734
intro 5735
mp 5699 5700 5736
spec 1159 5 1161
mp 102 5738 1163
mp 379 5739 793
mp 204 793 5740
= 7 561
imp 5742 89
all 5743
imp 5744 89
* 866 17
s 5746
= 3428 5747
imp 5748 89
all 5749
imp 5750 89
imp 5745 5751
all 5752
imp 5753 89
all 5754
imp 5755 89
* 384 5
= 5757 3638
imp 5758 89
all 5759
imp 5760 89
imp 5761 89
all 5762
* 514 5
= 5764 3649
imp 5765 89
all 5766
imp 5767 89
imp 5768 89
all 5769
imp 5770 89
imp 987 5771
imp 3576 5772
imp 2057 5773
imp 2050 5774
imp 1581 2099
imp 229 5776
all 5777
* 685 5
s 3674
= 5779 5780
imp 5781 89
all 5782
imp 5783 89
imp 5784 89
all 5785
imp 5786 89
imp 379 5787
imp 2180 5788
imp 5778 5789
imp 2095 5790
all 5791
= 216 519
imp 5793 89
all 5794
imp 5795 89
= 59 690
imp 5797 89
all 5798
imp 5799 89
imp 363 5800
imp 229 5801
all 5802
* 1345 5
* 2271 1
s 5805
= 5804 5806
imp 5807 89
all 5808
imp 5809 89
imp 5810 89
all 5811
imp 5812 89
imp 379 5813
imp 375 5814
imp 5803 5815
imp 5796 5816
all 5817
all 5818
spec 400 112 793
spec 5819 17 5820
spec 5792 17 5821
spec 5775 5 5822
mp 359 5823 793
mp 371 5824 793
mp 971 5825 973
mp 720 5826 793
= 7 563
imp 5828 89
all 5829
imp 5830 89
* 3782 17
s 5832
= 3814 5833
imp 5834 89
all 5835
imp 5836 89
imp 5831 5837
all 5838
imp 5839 89
all 5840
imp 5841 89
= 7 1498
imp 5843 89
all 5844
imp 5845 89
* 2367 1
* 2400 17
s 5848
= 5847 5849
imp 5850 89
all 5851
imp 5852 89
imp 5846 5853
all 5854
imp 5855 89
all 5856
imp 5857 89
* 127 5833
+ 5859 17
* 3782 5860
s 5861
= 3814 5862
imp 5863 89
all 5864
imp 5865 89
imp 5831 5866
all 5867
* 17 3638
+ 5869 1
spec 5856 5870 793
* 1345 1
= 5872 5
imp 5873 89
all 5874
imp 5875 89
s 3891
* 3477 5877
* 112 5877
+ 5879 5
* 866 5880
s 5881
= 1 5862
* 3782 1
s 5884
* 127 5885
+ 5886 1
* 3782 5887
s 5888
* 3784 5885
= 5889 5890
* 2400 1
s 5892
* 5 5893
+ 5894 1
* 2400 5895
s 5896
* 2400 5
s 5898
* 5899 5893
= 5897 5900
all 5901
spec 411 866 793
spec 5902 112 5903
spec 5891 5 5904
refl 5882
law 5906
subst 5883 5882 5878 5905 5907
= 1 127
imp 5909 89
* 3784 5833
= 3814 5911
imp 5912 89
all 5913
imp 5914 89
* 2400 364
s 5916
= 5872 5917
imp 5918 89
all 5919
imp 5920 89
* 5917 5
= 5872 5922
imp 5923 89
all 5924
imp 5925 89
imp 5921 5926
= 3734 17
imp 5928 89
all 5929
imp 5930 89
= 3734 69
imp 5932 89
all 5933
imp 5934 89
imp 5931 5935
all 5936
* 193 512
s 5938
spec 249 5939 793
spec 5937 3477 5940
spec 5927 5877 5941
= 7 364
imp 5943 89
all 5944
imp 5945 89
= 5847 5917
imp 5947 89
all 5948
imp 5949 89
imp 3811 5950
spec 5951 1 793
spec 209 127 3367
spec 252 1 793
spec 251 127 5954
mp 5831 5955 793
mp 1385 5953 5956
mp 5910 5957 793
mp 5946 5952 5958
mp 3818 5942 5959
mp 5915 793 5960
intro 5961
* 2400 112
s 5963
* 5917 5964
= 5847 5965
imp 5966 89
all 5967
imp 5968 89
subst 783 1 127 793 1263
* 1498 690
s 5971
* 5972 1
= 5973 5
imp 5974 89
all 5975
imp 5976 89
* 5877 3477
= 1 5911
* 3784 1
* 1 3784
= 5980 5981
spec 66 3477 793
spec 5982 5877 5983
refl 5878
law 5985
subst 5979 5878 5978 5984 5986
* 563 519
s 5988
* 5989 1
= 5990 5833
imp 5991 89
all 5992
imp 5993 89
= 5973 5964
imp 5995 89
all 5996
imp 5997 89
* 5964 5
= 5973 5999
imp 6000 89
all 6001
imp 6002 89
imp 5998 6003
* 1709 926
s 6005
* 6006 1
= 6007 17
imp 6008 89
all 6009
imp 6010 89
= 6007 69
imp 6012 89
all 6013
imp 6014 89
imp 6011 6015
all 6016
* 561 512
s 6018
spec 249 6019 793
spec 6017 5877 6020
spec 6004 3477 6021
* 6019 17
= 6023 5877
spec 5992 17 793
mp 6024 6025 793
intro 6026
mp 5994 6022 6027
subst 5977 5978 5878 5987 6028
subst 5969 127 1 5970 6029
mp 5915 793 6030
intro 6031
mp 5910 5962 6032
intro 6033
dne 6034
subst 5876 5878 5882 5908 6035
intro 6036
gen 6037
mp 5868 5871 6038
intro 6039
mp 5858 793 6040
intro 6041
gen 6042
mp 5760 793 6043
intro 6044
dne 6045
mp 5842 793 6046
intro 6047
gen 6048
mp 5763 5827 6049
intro 6050
dne 6051
mp 5756 793 6052
intro 6053
gen 6054
mp 5674 5741 6055
intro 6056
dne 6057
intro 6058
intro 6059
gen 6060
mp 5689 5737 6061
mp 5677 5681 6062
intro 6063
intro 6064
gen 6065
gen 6066
mp 443 5670 6067
intro 6068
s 148
* 17 6070
+ 6071 5
* 112 6072
s 6073
= 6074 1
* 17 17
* 5 6076
* 1 6077
* 1 17
+ 6079 4738
+ 6078 6080
+ 51 6081
s 348
* 6083 6070
= 1 6084
= 6084 1
+ 51 4738
+ 51 6079
* 6087 6088
+ 51 4716
+ 51 4714
* 6090 6091
= 6092 1
+ 6078 4738
+ 6088 6094
* 5 4719
+ 6096 4716
+ 6091 6097
= 6098 1
+ 6079 6094
+ 51 6100
+ 4714 6097
+ 51 6102
= 6103 216
+ 6096 1
+ 4714 6105
+ 4714 1
+ 6096 6107
= 6106 6108
+ 4739 8
+ 4739 1
+ 5 6111
= 6110 6112
all 6113
spec 34 6079 793
spec 6114 6078 6115
spec 6109 4738 6116
refl 6101
law 6118
subst 6104 6100 6081 6117 6119
+ 6091 1
+ 51 6107
= 6121 6122
+ 4239 1
= 6124 5575
all 6125
spec 23 51 793
spec 6126 6079 6127
spec 6123 6094 6128
subst 6099 6101 6082 6120 6129
* 51 6088
* 4738 6088
+ 6131 6132
* 51 6091
* 4716 6091
+ 6134 6135
= 6136 1
+ 6088 6132
+ 6091 6135
= 6139 6121
= 6135 1
+ 4738 6078
+ 4716 1
+ 1 4716
= 6143 6144
spec 15 4738 793
spec 6145 6078 6146
* 4738 6079
+ 5036 6148
* 4716 51
* 4716 4714
+ 6150 6151
= 6152 1
+ 4738 6148
+ 4716 6151
= 6155 6143
= 6151 1
* 1 6076
* 5 6158
* 5 4718
* 17 6160
= 6161 1
* 64 6076
spec 5045 6076 5046
* 59 6076
* 69 4718
* 1 4718
= 6166 6167
= 70 6079
spec 66 5 793
spec 6169 1 6170
refl 6165
law 6172
subst 6168 59 64 6171 6173
= 1 6166
* 148 1
* 112 59
= 6176 6177
all 6178
spec 86 5 793
spec 6179 1 6180
spec 84 6076 6181
subst 6175 6165 6159 6182 6173
subst 6162 6165 6163 6174 6183
subst 6162 6163 6078 6164 6184
* 17 6079
* 5 6186
* 112 4714
* 17 6188
= 6189 70
= 6188 1
* 6079 17
* 4714 1
* 5 238
= 6193 6194
spec 85 17 4582
spec 6195 17 6196
* 70 17
* 148 112
= 6199 5232
= 238 5232
spec 66 17 793
spec 6201 1 6202
refl 6198
law 6204
subst 6200 70 6079 6203 6205
= 1 6199
spec 4975 1 4976
spec 6178 17 6208
subst 6207 6198 6186 6209 6205
subst 6191 6198 6192 6206 6210
subst 6191 6192 6158 6197 6211
refl 6187
law 6213
subst 6190 6186 6158 6212 6214
* 17 238
= 5063 6216
spec 6179 17 6180
spec 6217 6079 6218
subst 6157 6187 6159 6215 6219
subst 6157 6159 6078 6185 6220
refl 6154
law 6222
subst 6156 6148 6078 6221 6223
+ 1 6151
= 6152 6225
spec 53 4738 793
refl 6149
law 6228
subst 6226 5036 4738 6227 6229
subst 6153 6154 6142 6224 6230
* 4716 216
+ 6150 5063
= 6232 6233
* 4741 8
* 4741 5
+ 6236 4969
= 6235 6237
all 6238
spec 74 4738 793
spec 6239 51 6240
spec 6234 6079 6241
subst 6141 6149 6142 6231 6242
subst 6141 6142 6094 6147 6243
refl 6138
law 6245
subst 6140 6132 6094 6244 6246
+ 1 6135
= 6136 6248
= 6134 1
* 51 51
* 51 6079
+ 6251 6252
* 51 4714
+ 6251 6254
= 6255 1
+ 51 6252
+ 51 6254
= 6258 216
spec 56 6079 793
refl 6257
law 6261
subst 6259 6252 6079 6260 6262
+ 1 6254
= 6255 6264
spec 56 51 793
refl 6253
law 6267
subst 6265 6251 51 6266 6268
subst 6256 6257 6088 6263 6269
* 51 216
+ 6251 55
= 6271 6272
spec 5544 51 5545
spec 6273 6079 6274
subst 6250 6253 6088 6270 6275
refl 6133
law 6277
subst 6249 6131 6088 6276 6278
subst 6137 6138 6095 6247 6279
* 6090 1
+ 55 5063
= 6281 6282
spec 4243 4738 4244
spec 6283 6088 6284
subst 6093 6133 6095 6280 6285
subst 6093 6095 6082 6130 6286
* 6087 402
* 6090 6070
= 6289 6281
= 6070 1
+ 6079 51
+ 1 4714
= 6107 6293
spec 15 6079 793
spec 6294 51 6295
s 6079
+ 4714 51
= 1 6298
= 6298 1
+ 6079 0
s 6301
+ 4714 0
s 6303
= 6304 193
add0 6079
law 6306
refl 6302
law 6308
subst 6305 6301 6079 6307 6309
addS 6079 0
law 6311
subst 6300 6302 6297 6310 6312
refl 6292
law 6314
subst 6299 6292 6297 6313 6315
= 6070 193
refl 402
law 6318
subst 6317 70 6079 6203 6319
subst 6291 6297 6292 6316 6320
subst 6291 6292 6088 6296 6321
refl 6288
law 6323
subst 6290 402 6088 6322 6324
* 1 6070
= 6084 6326
= 6083 1
+ 4738 51
spec 6145 51 6146
s 4738
+ 4716 51
= 1 6332
= 6332 1
+ 4738 0
s 6335
+ 4716 0
s 6337
= 6338 193
add0 4738
law 6340
refl 6336
law 6342
subst 6339 6335 4738 6341 6343
addS 4738 0
law 6345
subst 6334 6336 6331 6344 6346
refl 6329
law 6348
subst 6333 6329 6331 6347 6349
= 6083 193
spec 6201 5 6202
refl 407
law 6353
subst 6351 69 4738 6352 6354
subst 6328 6331 6329 6350 6355
subst 6328 6329 6087 6330 6356
refl 408
law 6358
subst 6327 407 6087 6357 6359
subst 6086 6288 6089 6325 6360
subst 6086 6089 6082 6287 6361
subst 6085 408 6082 6362 6359
+ 6081 51
+ 4714 4716
+ 6096 6365
+ 6366 51
= 6367 1
+ 51 6080
+ 6078 6369
+ 6096 216
+ 51 6105
= 6371 6372
* 17 4744
+ 6374 8
+ 6374 1
+ 5 6376
= 6375 6377
all 6378
spec 34 6078 793
spec 6379 51 6380
spec 6373 6080 6381
+ 6080 51
+ 6078 6383
+ 6365 51
+ 6096 6385
= 6386 6105
= 6385 1
+ 6079 6087
+ 4714 216
= 6390 6122
spec 6114 51 6115
spec 6391 4738 6392
+ 6079 6329
+ 4714 6332
= 6395 6107
refl 6394
law 6397
subst 6396 6329 6087 6330 6398
+ 6365 1
+ 4714 6143
= 6400 6401
+ 4739 5
+ 6403 1
= 6404 6110
all 6405
spec 23 6079 793
spec 6406 4738 6407
spec 6402 51 6408
subst 6388 6394 6389 6399 6409
subst 6388 6389 6369 6393 6410
refl 6384
law 6412
subst 6387 6383 6369 6411 6413
+ 6366 1
+ 6096 6400
= 6415 6416
+ 6374 5
+ 6418 1
= 6419 6375
all 6420
spec 23 6078 793
spec 6421 6080 6422
spec 6417 51 6423
subst 6368 6384 6370 6414 6424
subst 6368 6370 6082 6382 6425
s 6081
= 1 6367
+ 6081 0
s 6429
+ 6366 0
s 6431
= 6432 193
add0 6081
law 6434
refl 6430
law 6436
subst 6433 6429 6081 6435 6437
addS 6081 0
law 6439
subst 6368 6430 6427 6438 6440
refl 6364
law 6442
subst 6428 6364 6427 6441 6443
= 6074 193
= 6073 1
* 1 4738
+ 6447 5
+ 1 6448
* 17 6449
* 5 4716
+ 6451 17
+ 5 6452
* 112 6453
= 6454 1
* 17 6448
+ 70 6456
* 112 6452
+ 148 6458
= 6459 1
+ 6079 6456
+ 4714 6458
= 6462 6107
= 6458 1
* 17 6447
+ 6465 69
* 112 6451
+ 6467 348
= 6468 1
+ 6078 69
+ 6096 348
= 6471 6105
refl 6470
law 6473
subst 6472 69 4738 6352 6474
+ 1 348
= 6468 6476
= 6467 1
* 17 4738
* 1 6479
* 5 5432
= 6481 59
= 5432 1
* 4738 17
spec 6217 17 6218
* 69 17
= 5438 5232
refl 6486
law 6488
subst 6487 69 4738 6352 6489
= 1 5438
* 348 1
* 112 70
= 6492 6493
spec 4975 5 4976
spec 6494 17 6495
subst 6491 6486 6479 6496 6489
subst 6483 6486 6484 6490 6497
subst 6483 6484 6077 6485 6498
refl 6480
law 6500
subst 6482 6479 6077 6499 6501
* 6079 4738
spec 6195 4738 6196
* 70 4738
* 148 4716
= 6506 4717
refl 6505
law 6508
subst 6507 70 6079 6203 6509
= 1 6506
spec 6178 4738 6208
subst 6511 6505 6465 6512 6509
subst 6478 6505 6503 6510 6513
subst 6478 6503 6480 6504 6514
subst 6478 6480 6078 6502 6515
refl 6466
law 6517
subst 6477 6465 6078 6516 6518
subst 6469 6470 6094 6475 6519
+ 6451 1
* 112 6521
+ 6467 238
= 6522 6523
spec 4942 6447 4943
spec 6524 5 6525
subst 6464 6466 6094 6520 6526
refl 6461
law 6528
subst 6463 6456 6094 6527 6529
+ 1 6458
= 6459 6531
refl 6457
law 6533
subst 6532 70 6079 6203 6534
subst 6460 6461 6100 6530 6535
spec 4942 1 4943
spec 4087 6448 6537
subst 6455 6457 6100 6536 6538
subst 6455 6100 6081 6117 6539
= 6073 238
= 6072 1
+ 6448 1
+ 6452 5
= 6544 1
+ 6447 13
+ 6451 8
+ 5 6521
= 6547 6548
* 17 4741
+ 6550 8
+ 6550 1
+ 5 6552
= 6551 6553
all 6554
spec 34 6447 793
spec 6555 1 6556
spec 6549 5 6557
+ 6447 8
+ 6451 18
= 6560 6521
refl 6559
law 6562
subst 6561 8 13 4288 6563
+ 6452 1
+ 6451 25
= 6565 6566
+ 6550 5
+ 6568 1
= 6569 6551
all 6570
spec 23 6447 793
spec 6571 5 6572
spec 6567 1 6573
subst 6545 6559 6546 6564 6574
subst 6545 6546 6449 6558 6575
= 6072 13
= 6071 1
* 5 6088
* 17 6091
= 6580 1
+ 5 6447
spec 3393 6447 3394
* 5 6079
+ 4071 6584
* 17 4714
+ 4074 6586
= 6587 1
+ 5 6584
+ 17 6586
= 6590 25
= 6586 1
* 64 17
spec 5045 17 5046
* 59 17
* 69 112
= 6596 5232
refl 6595
law 6598
subst 6597 59 64 6171 6599
= 1 6596
spec 84 17 6181
subst 6601 6595 6584 6602 6599
subst 6592 6595 6593 6600 6603
subst 6592 6593 6447 6594 6604
refl 6589
law 6606
subst 6591 6584 6447 6605 6607
+ 1 6586
= 6587 6609
refl 6585
law 6611
subst 6610 4071 5 4097 6612
subst 6588 6589 6582 6608 6613
spec 4104 6079 4105
subst 6581 6585 6582 6614 6615
subst 6581 6582 6448 6583 6616
= 6071 70
refl 403
law 6619
subst 6618 402 6088 6322 6620
subst 6578 6579 6448 6617 6621
refl 404
law 6623
subst 6577 403 6448 6622 6624
subst 6542 6543 6449 6576 6625
refl 405
law 6627
subst 6541 404 6449 6626 6628
subst 6446 6450 6081 6540 6629
refl 406
law 6631
subst 6445 405 6081 6630 6632
subst 6075 6427 6364 6444 6633
subst 6075 6364 6082 6426 6634
subst 6075 6082 408 6363 6635
gen 6636
gen 6637
gen 6638
mp 412 6069 6639
intro 6640
* 1772 5
* 6019 1
s 6643
= 6642 6644
imp 6645 89
all 6646
imp 6647 89
imp 6648 89
all 6649
imp 6650 89
= 58 364
imp 6652 89
all 6653
spec 2056 193 793
spec 220 1 793
mp 220 6655 6656
= 113 127
imp 6658 89
all 6659
imp 6660 89
imp 635 186
imp 739 6662
spec 5722 17 5723
spec 6663 112 6664
+ 193 5
= 6666 17
spec 421 5 793
+ 6 17
= 6669 1
+ 51 13
+ 168 5
= 1 6672
= 6672 1
+ 51 17
+ 6675 5
= 6676 1
+ 51 18
= 6678 216
refl 5575
law 6680
subst 6679 8 13 4288 6681
+ 6675 1
+ 51 25
= 6683 6684
spec 6126 5 6127
spec 6685 1 6686
subst 6677 5575 6671 6682 6687
= 6672 13
= 168 1
+ 5 51
spec 3393 51 3394
+ 17 51
= 1 6693
= 6693 1
+ 5 0
s 6696
+ 17 0
s 6698
= 6699 193
add0 5
law 6701
refl 6697
law 6703
subst 6700 6696 5 6702 6704
addS 5 0
law 6706
subst 6695 6697 6 6705 6707
refl 6691
law 6709
subst 6694 6691 6 6708 6710
subst 6690 6691 4239 6692 6711
refl 7
law 6713
subst 6689 6 4239 6712 6714
subst 6674 6124 6671 6688 6715
subst 6673 7 6671 6716 6714
+ 216 5
spec 6126 1 6127
spec 6125 5 6719
= 6669 42
= 6 1
+ 1 51
spec 15 1 793
spec 14 51 6724
= 1 6691
= 6691 1
+ 1 0
s 6728
= 6697 193
add0 1
law 6731
refl 6729
law 6733
subst 6730 6728 1 6732 6734
addS 1 0
law 6736
subst 6727 6729 193 6735 6737
refl 6723
law 6739
subst 6726 6723 193 6738 6740
subst 6722 6723 216 6725 6741
refl 6666
law 6743
subst 6721 193 216 6742 6744
subst 6670 6718 6671 6720 6745
subst 6670 6671 7 6717 6746
subst 6670 7 17 793 6747
mp 6667 6668 6748
intro 6749
mp 423 6665 6750
mp 6661 6751 793
mp 987 6657 6752
* 2205 5
s 5990
= 6754 6755
imp 6756 89
all 6757
imp 6758 89
imp 6759 89
all 6760
imp 6761 89
* 1772 1
* 1771 1771
* 1771 6764
s 6765
= 6763 6766
imp 6767 89
all 6768
= 216 1771
imp 6770 89
all 6771
imp 6772 89
spec 346 380 793
= 216 568
imp 6775 89
all 6776
imp 6777 89
imp 229 6778
imp 3584 6779
spec 236 168 793
spec 6780 364 6781
mp 3580 6782 3616
mp 2095 6783 793
mp 6773 6774 6784
* 563 690
s 6786
* 6787 5
s 5973
= 6788 6789
imp 6790 89
all 6791
imp 6792 89
imp 6793 89
all 6794
imp 6795 89
* 561 17
* 561 2204
* 6797 6798
+ 6799 5
* 2205 6800
= 6801 6755
imp 6802 89
all 6803
imp 6804 89
* 283 5
* 283 1771
* 6806 6807
+ 6808 1
spec 6794 6809 793
* 1772 6809
* 6019 6808
s 6812
= 6811 6813
spec 6803 6808 793
= 6801 1
* 1772 6808
+ 6817 6763
* 2205 6799
+ 6819 6754
= 6820 1
+ 6817 6766
* 2204 2204
* 2204 6823
s 6824
+ 6819 6825
= 6826 1
* 513 6808
s 6828
+ 6817 6829
* 895 6799
s 6831
+ 6819 6832
= 6833 1
+ 1772 513
* 6835 6808
s 6836
+ 2205 895
* 6838 6799
s 6839
* 1 6799
s 6841
= 6840 6842
= 1 5989
= 5989 1
+ 283 168
* 6846 512
s 6847
+ 561 283
* 6849 519
s 6850
= 6851 1
+ 1771 513
s 6853
= 1 6838
+ 2205 1
+ 2204 1
s 6857
= 6856 6858
spec 11 1771 793
spec 6859 513 6860
refl 6835
law 6862
subst 6855 6835 6854 6861 6863
= 6851 193
* 6849 1
+ 571 288
= 6866 6867
+ 563 5
* 6869 1
+ 2828 59
= 6870 6871
all 6872
spec 80 283 793
spec 6873 168 6874
spec 6868 512 6875
refl 6848
law 6877
subst 6865 6847 6853 6876 6878
subst 6852 6854 6835 6864 6879
* 1 519
s 6881
= 5989 6882
+ 283 17
s 6884
= 1 6849
addS 283 17
law 6887
refl 6846
law 6889
subst 6886 6846 6885 6888 6890
= 563 193
+ 561 112
= 1 6893
refl 6884
law 6895
subst 6894 6884 127 793 6896
refl 561
law 6898
subst 6892 127 6884 6897 6899
subst 4251 6885 6846 6891 6900
refl 6019
law 6902
subst 6883 561 6846 6901 6903
subst 6845 6848 6835 6880 6904
subst 6844 6019 6835 6905 6903
refl 6837
law 6907
subst 6843 6835 6019 6906 6908
+ 6817 6828
s 6910
+ 6819 6831
s 6912
= 6913 193
= 1 6839
* 6838 1
* 2205 1
* 895 1
+ 6917 6918
= 6916 6919
+ 6787 5
* 6921 1
* 6787 1
+ 6923 59
= 6922 6924
all 6925
spec 80 1772 793
spec 6926 513 6927
spec 6920 6808 6928
refl 6836
law 6930
subst 6915 6836 6910 6929 6931
refl 6911
law 6933
subst 6914 6910 6836 6932 6934
addS 6817 6828
law 6936
subst 6834 6911 6837 6935 6937
subst 6834 6837 6813 6909 6938
+ 6819 193
= 6826 6940
= 1 6831
= 6831 1
* 168 6806
* 512 6807
* 6944 6945
* 519 6798
* 1 6947
= 6948 6824
* 283 6797
= 1 6950
= 6950 1
* 168 5
* 283 6953
* 283 17
* 561 6955
= 6956 571
refl 6954
law 6958
subst 6957 6953 512 793 6959
+ 6451 4714
+ 4738 6961
+ 5 6962
= 1 6956
= 6956 1
+ 5 4738
* 4883 6966
* 4220 4721
= 6968 1
+ 6966 6961
+ 4721 1
+ 17 6143
= 6971 6972
spec 3977 4738 3978
spec 6973 6961 6974
* 51 6966
* 112 6966
+ 6976 6977
* 51 4721
* 127 4721
+ 6979 6980
= 6981 1
+ 6966 6977
+ 4721 6980
= 6984 6971
= 6980 1
+ 4714 6451
+ 1 4739
= 6111 6988
spec 15 4714 793
spec 6989 6451 6990
* 112 4738
+ 148 6992
* 127 4716
+ 146 6994
= 6995 1
+ 4714 6992
+ 4739 6994
= 6998 6111
= 6994 1
* 5 348
* 17 4709
= 7002 70
refl 7001
law 7004
subst 7003 348 4716 5137 7005
* 4714 17
* 4739 1
* 17 4585
= 7008 7009
spec 6179 112 6180
spec 7010 17 7011
* 148 17
* 146 112
= 7014 5232
refl 7013
law 7016
subst 7015 148 4714 5473 7017
= 1 7014
* 146 1
* 127 70
= 7020 7021
spec 5448 5 5449
spec 7022 17 7023
subst 7019 7013 6992 7024 7017
subst 7000 7013 7007 7018 7025
subst 7000 7007 7001 7012 7026
subst 7000 7001 6451 7006 7027
refl 6997
law 7029
subst 6999 6992 6451 7028 7030
+ 1 6994
= 6995 7032
refl 6993
law 7034
subst 7033 148 4714 5473 7035
subst 6996 6997 6987 7031 7036
* 127 25
+ 146 4585
= 7038 7039
* 364 8
+ 4587 4236
= 7041 7042
all 7043
spec 74 112 793
spec 7044 5 7045
spec 7040 4738 7046
subst 6986 6993 6987 7037 7047
subst 6986 6987 6961 6991 7048
refl 6983
law 7050
subst 6985 6977 6961 7049 7051
+ 1 6980
= 6981 7053
= 6979 1
* 51 4738
+ 4547 7056
+ 3595 5519
= 7058 1
+ 5 7056
+ 17 5519
= 7061 25
spec 56 4738 793
refl 7060
law 7064
subst 7062 7056 4738 7063 7065
+ 1 5519
= 7058 7067
refl 7057
law 7069
subst 7068 4547 5 5533 7070
subst 7059 7060 6966 7066 7071
spec 5540 4738 5546
subst 7055 7057 6966 7072 7073
refl 6978
law 7075
subst 7054 6976 6966 7074 7076
subst 6982 6983 6970 7052 7077
spec 5641 6966 5642
subst 6969 6978 6970 7078 7079
subst 6969 6970 6963 6975 7080
* 4883 6953
* 4220 6955
= 7083 5639
= 6955 1
* 6675 5
* 4883 17
= 7087 1
+ 4547 69
+ 3595 348
= 7090 1
+ 5 69
+ 17 348
= 7093 25
refl 7092
law 7095
subst 7094 69 4738 6352 7096
= 7090 6476
refl 7089
law 7099
subst 7098 4547 5 5533 7100
subst 7091 7092 6966 7097 7101
= 5620 5623
spec 4243 17 4244
spec 7103 5 7104
subst 7088 7089 6966 7102 7105
= 6955 6079
= 283 1
spec 1700 51 1701
= 1 5091
= 5091 1
= 5096 193
add0 17
law 7113
refl 6699
law 7115
subst 7112 6698 17 7114 7116
addS 17 0
law 7118
subst 7111 6699 168 7117 7119
refl 6693
law 7121
subst 7110 6693 168 7120 7122
subst 7108 6693 6675 7109 7123
refl 6953
law 7125
subst 7107 168 6675 7124 7126
subst 7085 7086 6966 7106 7127
refl 7082
law 7129
subst 7084 6953 6966 7128 7130
* 1 6955
= 6956 7132
subst 7133 283 4883 5109 6959
subst 6965 7082 6967 7131 7134
subst 6965 6967 6963 7081 7135
subst 6964 6954 6963 7136 6959
+ 5 4714
* 6675 7138
+ 17 4739
* 4883 7140
= 7141 1
+ 4738 6451
+ 7138 7143
+ 4716 6550
+ 7140 7145
= 7146 1
+ 4714 7143
+ 5 7148
+ 4739 7145
+ 17 7150
= 7151 25
= 7150 1
+ 4738 6987
+ 4739 6550
+ 4716 7155
= 7156 6143
refl 7154
law 7158
subst 7157 6987 6961 6991 7159
+ 4739 6143
+ 4716 6111
= 7161 7162
+ 4854 8
+ 4854 1
+ 5 7165
= 7164 7166
all 7167
spec 34 4714 793
spec 7168 4738 7169
spec 7163 6451 7170
subst 7153 7154 6962 7160 7171
refl 7149
law 7173
subst 7152 7148 6962 7172 7174
+ 7140 1
+ 17 6111
= 7176 7177
spec 3977 4714 3978
spec 7178 7143 7179
subst 7147 7149 6963 7175 7180
* 51 7138
* 17 7138
+ 7182 7183
* 51 7140
* 112 7140
+ 7185 7186
= 7187 1
+ 7138 7183
+ 7140 7186
= 7190 7176
= 7186 1
+ 69 6586
* 112 4739
+ 348 7194
= 7195 1
+ 4738 6586
+ 4716 7194
= 7198 6143
= 7194 1
* 4738 112
spec 6217 112 6218
* 348 127
= 7203 4577
refl 6596
law 7205
subst 7204 69 4738 6352 7206
= 1 7203
spec 6494 112 6495
subst 7208 6596 6586 7209 7206
subst 7200 6596 7201 7207 7210
subst 7200 7201 6451 7202 7211
refl 7197
law 7213
subst 7199 6586 6451 7212 7214
+ 1 7194
= 7195 7216
refl 7193
law 7218
subst 7217 69 4738 6352 7219
subst 7196 7197 7143 7215 7220
* 112 25
+ 348 238
= 7222 7223
spec 4942 5 4943
spec 7224 4714 7225
subst 7192 7193 7143 7221 7226
refl 7189
law 7228
subst 7191 7183 7143 7227 7229
+ 1 7186
= 7187 7231
= 7185 1
+ 4547 6254
* 51 4739
+ 3595 7235
= 7236 1
+ 5 6254
+ 17 7235
= 7239 25
spec 56 4714 793
refl 7238
law 7242
subst 7240 6254 4714 7241 7243
+ 1 7235
= 7236 7245
refl 7234
law 7247
subst 7246 4547 5 5533 7248
subst 7237 7238 7138 7244 7249
spec 5540 4714 5546
subst 7233 7234 7138 7250 7251
refl 7184
law 7253
subst 7232 7182 7138 7252 7254
subst 7188 7189 7144 7230 7255
spec 7103 7138 7104
subst 7142 7184 7144 7256 7257
subst 7142 7144 6963 7181 7258
* 6675 6806
* 4883 6797
= 7261 5620
= 6797 1
* 4883 5
* 4220 17
= 7265 1
+ 4547 148
+ 3595 146
= 7268 1
+ 5 148
+ 17 146
= 7271 25
refl 7270
law 7273
subst 7272 148 4714 5473 7274
+ 1 146
= 7268 7276
refl 7267
law 7278
subst 7277 4547 5 5533 7279
subst 7269 7270 7138 7275 7280
spec 5641 5 5642
subst 7266 7267 7138 7281 7282
= 6797 6079
refl 6806
law 7285
subst 7284 283 4883 5109 7286
subst 7263 7264 7138 7283 7287
refl 7260
law 7289
subst 7262 6806 7138 7288 7290
* 1 6797
= 6950 7292
refl 6944
law 7294
subst 7293 168 6675 7124 7295
subst 6952 7260 7139 7291 7296
subst 6952 7139 6963 7259 7297
subst 6952 6963 6954 7137 7298
subst 6952 6954 1771 6960 7299
subst 6951 6944 1771 7300 7295
* 2204 1
= 7302 6824
= 1 6947
= 6947 1
* 512 283
* 7306 1771
* 519 561
* 7308 2204
* 1 2204
= 7309 7310
* 519 1
= 7312 6881
spec 66 512 793
spec 7313 283 7314
refl 7307
law 7316
subst 7311 7306 1771 7315 7317
= 1 7309
* 7308 1
* 519 571
= 7320 7321
* 690 5
* 7323 1
* 690 59
= 7324 7325
all 7326
spec 86 512 793
spec 7327 283 7328
spec 7322 1771 7329
subst 7319 7307 6945 7330 7317
subst 7305 7307 6764 7318 7331
refl 6945
law 7333
subst 7304 6945 6764 7332 7334
refl 6765
law 7336
subst 7303 6764 6945 7335 7337
subst 6949 1771 6944 7301 7338
* 6797 1
* 895 7340
* 6950 7312
= 7341 7342
* 3691 59
* 690 1
* 568 7345
= 7344 7346
all 7347
* 2824 59
* 1325 70
= 7349 7350
all 7351
all 7352
spec 354 168 793
spec 7353 512 7354
spec 7348 6806 7355
spec 7343 6807 7356
subst 6943 6946 6765 7339 7357
refl 6828
law 7359
subst 6942 6828 6765 7358 7360
refl 6822
law 7362
subst 6941 6765 6828 7361 7363
subst 6827 6830 6813 6939 7364
+ 6819 1
= 6820 7366
refl 6818
law 7368
subst 7367 6763 6766 793 7369
subst 6821 6822 6813 7365 7370
+ 6799 1
* 2205 7372
+ 6819 6917
= 7373 7374
* 6787 8
+ 6788 6923
= 7376 7377
all 7378
spec 74 1772 793
spec 7379 6808 7380
spec 7375 1 7381
subst 6816 6818 6813 7371 7382
mp 6814 6815 7383
intro 7384
mp 6805 6810 7385
intro 7386
mp 6796 793 7387
intro 7388
gen 7389
mp 6769 6785 7390
intro 7391
dne 7392
mp 6762 793 7393
intro 7394
gen 7395
mp 6654 6753 7396
intro 7397
dne 7398
mp 6651 793 7399
intro 7400
gen 7401
mp 378 793 7402
intro 7403
dne 7404
intro 7405
intro 7406
intro 7407
intro 7408
gen 7409
gen 7410
gen 7411
gen 7412
mp 401 6641 7413
intro 7414
* 4709 69
= 7416 1
* 112 83
* 112 69
* 127 7419
= 7420 1
* 112 5044
* 146 148
= 1 7423
spec 7022 70 7023
refl 350
law 7426
subst 7424 350 7422 7425 7427
= 7420 4585
= 7419 1
* 17 148
= 1 7431
= 7431 1
= 7431 70
refl 5044
law 7435
subst 7434 70 6079 6203 7436
subst 7433 6584 6447 6605 7437
subst 7432 5044 6447 7438 7436
* 17 64
= 6992 1
* 1 69
= 7001 59
refl 7442
law 7444
subst 7443 69 4738 6352 7445
* 6079 5
spec 6195 5 6196
* 70 5
= 7013 6079
refl 7449
law 7451
subst 7450 70 6079 6203 7452
= 1 7013
spec 6178 5 6208
subst 7454 7449 7440 7455 7452
subst 7441 7449 7447 7453 7456
subst 7441 7447 7442 7448 7457
subst 7441 7442 6447 7446 7458
= 7419 238
refl 83
law 7461
subst 7460 59 64 6171 7462
subst 7430 7440 6447 7459 7463
subst 7430 6447 5044 7439 7464
refl 7418
law 7466
subst 7429 83 5044 7465 7467
subst 7421 7422 350 7428 7468
spec 5447 59 5450
subst 7417 7418 350 7469 7470
gen 7471
gen 7472
gen 7473
gen 7474
mp 355 7415 7475
intro 7476
spec 337 1 793
mp 229 7478 793
* 168 1
* 17 6076
s 7481
= 7480 7482
imp 7483 89
all 7484
imp 7485 89
s 59
* 6 7487
= 7488 341
spec 7484 7487 793
s 64
* 193 7491
* 1 1
* 1 7493
s 7494
= 7492 7495
subst 1187 5 193 793 2382
* 6 5
s 7498
* 740 7499
= 7500 1
+ 7493 7494
+ 7493 7502
+ 7493 7503
+ 1 7504
+ 1 7505
+ 1 7506
+ 51 7507
+ 51 7508
* 193 193
* 193 7510
s 7511
* 6 6
* 6 7513
s 7514
= 1 7515
= 7515 1
+ 7508 51
+ 339 340
+ 339 7519
+ 339 7520
+ 5 7521
+ 5 7522
+ 5 7523
+ 51 7524
+ 7525 51
= 7526 1
+ 7507 51
+ 51 7528
+ 7524 51
+ 51 7530
= 7531 216
= 7530 1
+ 51 7506
+ 1 7534
spec 5576 7506 5578
+ 7506 51
+ 1 7537
+ 7523 51
+ 5 7539
= 7540 8
= 7539 1
+ 51 7505
+ 1 7543
spec 5576 7505 5578
+ 7505 51
+ 1 7546
+ 7522 51
+ 5 7548
= 7549 8
= 7548 1
+ 51 7504
+ 1 7552
spec 5576 7504 5578
+ 7504 51
+ 1 7555
+ 7521 51
+ 5 7557
= 7558 8
= 7557 1
+ 51 7503
+ 7493 7561
+ 339 216
+ 339 1
+ 51 7564
= 7563 7565
+ 6076 8
+ 6076 1
+ 5 7568
= 7567 7569
all 7570
spec 34 7493 793
spec 7571 51 7572
spec 7566 7503 7573
+ 7503 51
+ 7493 7575
+ 7520 51
+ 339 7577
= 7578 7564
= 7577 1
+ 51 7502
+ 7493 7581
spec 7566 7502 7573
+ 7502 51
+ 7493 7584
+ 7519 51
+ 339 7586
= 7587 7564
= 7586 1
+ 51 7494
+ 7493 7590
spec 7566 7494 7573
+ 7494 51
+ 7493 7593
+ 340 51
+ 339 7595
= 7596 7564
+ 340 1
+ 1 340
= 7598 7599
spec 15 7494 793
spec 7600 51 7601
refl 7594
law 7603
subst 7597 7593 7590 7602 7604
+ 7519 1
+ 339 7598
= 7606 7607
+ 6076 5
+ 7609 1
= 7610 7567
all 7611
spec 23 7493 793
spec 7612 7494 7613
spec 7608 51 7614
subst 7589 7594 7591 7605 7615
subst 7589 7591 7581 7592 7616
refl 7585
law 7618
subst 7588 7584 7581 7617 7619
+ 7520 1
+ 339 7606
= 7621 7622
spec 7612 7502 7613
spec 7623 51 7624
subst 7580 7585 7582 7620 7625
subst 7580 7582 7561 7583 7626
refl 7576
law 7628
subst 7579 7575 7561 7627 7629
+ 7521 1
+ 339 7621
= 7631 7632
spec 7612 7503 7613
spec 7633 51 7634
subst 7560 7576 7562 7630 7635
subst 7560 7562 7552 7574 7636
refl 7556
law 7638
subst 7559 7555 7552 7637 7639
+ 7522 1
+ 5 7631
= 7641 7642
spec 22 7504 4020
spec 7643 51 7644
subst 7551 7556 7553 7640 7645
subst 7551 7553 7543 7554 7646
refl 7547
law 7648
subst 7550 7546 7543 7647 7649
+ 7523 1
+ 5 7641
= 7651 7652
spec 22 7505 4020
spec 7653 51 7654
subst 7542 7547 7544 7650 7655
subst 7542 7544 7534 7545 7656
refl 7538
law 7658
subst 7541 7537 7534 7657 7659
+ 7524 1
+ 5 7651
= 7661 7662
spec 22 7506 4020
spec 7663 51 7664
subst 7533 7538 7535 7660 7665
subst 7533 7535 7508 7536 7666
refl 7529
law 7668
subst 7532 7528 7508 7667 7669
+ 7525 1
+ 51 7661
= 7671 7672
spec 6126 7507 6127
spec 7673 51 7674
subst 7527 7529 7509 7670 7675
s 7508
= 1 7526
+ 7508 0
s 7679
+ 7525 0
s 7681
= 7682 193
add0 7508
law 7684
refl 7680
law 7686
subst 7683 7679 7508 7685 7687
addS 7508 0
law 7689
subst 7527 7680 7677 7688 7690
refl 7518
law 7692
subst 7678 7518 7677 7691 7693
= 7515 193
= 7514 1
+ 1 7493
+ 1 7697
+ 51 7698
* 216 7699
+ 5 339
+ 5 7701
+ 51 7702
* 4239 7703
= 7704 1
+ 1 7503
+ 7699 7706
+ 5 7520
+ 7703 7708
= 7709 1
+ 7698 7706
+ 51 7711
+ 7702 7708
+ 51 7713
= 7714 216
= 7713 1
+ 7697 7706
+ 1 7717
+ 7701 7708
+ 5 7719
= 7720 8
= 7719 1
+ 7493 7706
+ 1 7723
+ 339 7708
+ 5 7725
= 7726 8
+ 339 8
+ 5 7564
= 7728 7729
spec 7571 1 7572
spec 7730 7503 7731
refl 7724
law 7733
subst 7727 7723 7505 7732 7734
+ 7701 1
= 7736 7729
spec 22 7493 4020
spec 7737 7706 7738
subst 7722 7724 7506 7735 7739
refl 7718
law 7741
subst 7721 7717 7506 7740 7742
+ 7702 1
+ 5 7736
= 7744 7745
spec 22 7697 4020
spec 7746 7706 7747
subst 7716 7718 7507 7743 7748
refl 7712
law 7750
subst 7715 7711 7507 7749 7751
+ 7703 1
+ 51 7744
= 7753 7754
spec 6126 7698 6127
spec 7755 7706 7756
subst 7710 7712 7508 7752 7757
* 51 7699
* 1 7699
+ 7759 7760
* 51 7703
* 5 7703
+ 7762 7763
= 7764 1
+ 7699 7760
+ 7703 7763
= 7767 7753
= 7763 1
* 1 7698
+ 52 7770
* 5 7702
+ 4071 7772
= 7773 1
+ 1 7770
+ 5 7772
= 7776 8
= 7772 1
* 1 7697
+ 7493 7779
* 5 7701
+ 339 7781
= 7782 7564
* 5 8
+ 339 59
= 7784 7785
spec 73 1 4125
spec 7786 7493 7787
refl 7780
law 7789
subst 7783 7779 7502 7788 7790
spec 7786 7697 7787
subst 7778 7780 7503 7791 7792
refl 7775
law 7794
subst 7777 7770 7503 7793 7795
+ 1 7772
= 7773 7797
refl 7771
law 7799
subst 7798 52 1 4133 7800
subst 7774 7775 7706 7796 7801
spec 4140 7698 4141
subst 7769 7771 7706 7802 7803
refl 7766
law 7805
subst 7768 7760 7706 7804 7806
+ 1 7763
= 7764 7808
= 7762 1
* 51 7698
+ 6251 7811
* 51 7702
+ 6251 7813
= 7814 1
+ 51 7811
+ 51 7813
= 7817 216
= 7813 1
* 51 7697
+ 55 7820
* 51 7701
+ 4547 7822
= 7823 1
+ 1 7820
+ 5 7822
= 7826 8
= 7822 1
* 51 7493
+ 55 7829
* 51 339
+ 4547 7831
= 7832 1
+ 1 7829
+ 5 7831
= 7835 8
spec 56 7493 793
refl 7834
law 7838
subst 7836 7829 7493 7837 7839
+ 1 7831
= 7832 7841
refl 7830
law 7843
subst 7842 55 1 4644 7844
subst 7833 7834 7697 7840 7845
spec 5544 1 5545
spec 5543 7493 7847
subst 7828 7830 7697 7846 7848
refl 7825
law 7850
subst 7827 7820 7697 7849 7851
+ 1 7822
= 7823 7853
refl 7821
law 7855
subst 7854 55 1 4644 7856
subst 7824 7825 7698 7852 7857
spec 5543 7697 7847
subst 7819 7821 7698 7858 7859
refl 7816
law 7861
subst 7818 7811 7698 7860 7862
+ 1 7813
= 7814 7864
refl 7812
law 7866
subst 7865 6251 51 6266 7867
subst 7815 7816 7699 7863 7868
spec 6273 7698 6274
subst 7810 7812 7699 7869 7870
refl 7761
law 7872
subst 7809 7759 7699 7871 7873
subst 7765 7766 7707 7807 7874
spec 4243 1 4244
spec 4242 7699 7876
subst 7705 7761 7707 7875 7877
subst 7705 7707 7508 7758 7878
* 216 7510
* 4239 7513
= 7881 4240
= 7513 1
* 216 216
* 4239 4239
= 7885 1
+ 216 7697
spec 6125 7697 6719
* 1 216
+ 6271 7889
* 51 4239
* 5 4239
+ 7891 7892
= 7893 1
+ 216 7889
+ 4239 7892
= 7896 6124
= 7892 1
+ 52 7493
+ 4071 339
+ 1 339
= 7900 7901
refl 7899
law 7903
subst 7902 52 1 4133 7904
spec 4140 1 4141
subst 7898 7899 7697 7905 7906
refl 7895
law 7908
subst 7897 7889 7697 7907 7909
+ 1 7892
= 7893 7911
= 7891 1
+ 6251 4547
= 7914 1
+ 51 55
+ 51 4547
= 7917 216
refl 7916
law 7919
subst 7918 55 1 4644 7920
+ 1 4547
= 7914 7922
refl 6272
law 7924
subst 7923 6251 51 6266 7925
subst 7915 7916 216 7921 7926
spec 6273 1 6274
subst 7913 6272 216 7927 7928
refl 7890
law 7930
subst 7912 6271 216 7929 7931
subst 7894 7895 7887 7910 7932
spec 4242 216 7876
subst 7886 7890 7887 7933 7934
subst 7886 7887 7699 7888 7935
* 216 193
* 4239 6
= 7938 4240
refl 7937
law 7940
subst 7939 193 216 6742 7941
* 1 6
= 7513 7943
refl 7510
law 7945
subst 7944 193 216 6742 7946
subst 7883 7937 7884 7942 7947
subst 7883 7884 7699 7936 7948
refl 7880
law 7950
subst 7882 7510 7699 7949 7951
* 1 7513
= 7514 7953
refl 7511
law 7955
subst 7954 193 216 6742 7956
subst 7696 7880 7700 7952 7957
subst 7696 7700 7508 7879 7958
refl 7512
law 7960
subst 7695 7511 7508 7959 7961
subst 7517 7677 7518 7694 7962
subst 7517 7518 7509 7676 7963
subst 7516 7512 7509 7964 7961
+ 51 216
+ 51 7697
* 7966 7967
+ 51 4239
+ 51 7701
* 7969 7970
= 7971 1
+ 1 7706
+ 51 7973
+ 7967 7974
+ 5 7708
+ 51 7976
+ 7970 7977
= 7978 1
+ 7697 7974
+ 51 7980
+ 7701 7977
+ 51 7982
= 7983 216
= 7982 1
+ 7493 7974
+ 1 7986
+ 339 7977
+ 5 7988
= 7989 8
= 7988 1
+ 7493 7973
+ 51 7992
+ 339 7976
+ 51 7994
= 7995 216
= 7994 1
spec 7730 7706 7731
subst 7997 7724 7506 7735 7998
refl 7993
law 8000
subst 7996 7992 7506 7999 8001
spec 7566 7973 7573
subst 7991 7993 7534 8002 8003
refl 7987
law 8005
subst 7990 7986 7534 8004 8006
spec 7737 7974 7738
subst 7985 7987 7535 8007 8008
subst 7985 7535 7508 7536 8009
refl 7981
law 8011
subst 7984 7980 7508 8010 8012
+ 7970 1
+ 51 7736
= 8014 8015
spec 6126 7697 6127
spec 8016 7974 8017
subst 7979 7981 7509 8013 8018
* 51 7967
* 216 7967
+ 8020 8021
* 51 7970
* 4239 7970
+ 8023 8024
= 8025 1
+ 7967 8021
+ 7970 8024
= 8028 8014
= 8024 1
+ 1 7502
+ 7967 8031
+ 5 7519
+ 7970 8033
= 8034 1
+ 7697 8031
+ 51 8036
+ 7701 8033
+ 51 8038
= 8039 216
= 8038 1
+ 7493 8031
+ 1 8042
+ 339 8033
+ 5 8044
= 8045 8
spec 7730 7502 7731
refl 8043
law 8048
subst 8046 8042 7706 8047 8049
spec 7737 8031 7738
subst 8041 8043 7973 8050 8051
refl 8037
law 8053
subst 8040 8036 7973 8052 8054
spec 8016 8031 8017
subst 8035 8037 7974 8055 8056
* 1 7967
+ 8020 8058
* 5 7970
+ 8023 8060
= 8061 1
+ 7967 8058
+ 7970 8060
= 8064 8014
= 8060 1
+ 52 7779
+ 4071 7781
= 8068 1
+ 1 7779
+ 5 7781
= 8071 8
refl 8070
law 8073
subst 8072 7779 7502 7788 8074
+ 1 7781
= 8068 8076
refl 8067
law 8078
subst 8077 52 1 4133 8079
subst 8069 8070 8031 8075 8080
spec 4140 7697 4141
subst 8066 8067 8031 8081 8082
refl 8063
law 8084
subst 8065 8058 8031 8083 8085
+ 1 8060
= 8061 8087
= 8023 1
+ 6251 7820
+ 6251 7822
= 8091 1
+ 51 7820
+ 51 7822
= 8094 216
refl 8093
law 8096
subst 8095 7820 7697 7849 8097
= 8091 7853
refl 8090
law 8100
subst 8099 6251 51 6266 8101
subst 8092 8093 7967 8098 8102
spec 6273 7697 6274
subst 8089 8090 7967 8103 8104
refl 8059
law 8106
subst 8088 8020 7967 8105 8107
subst 8062 8063 8032 8086 8108
spec 4242 7967 7876
subst 8030 8059 8032 8109 8110
subst 8030 8032 7974 8057 8111
refl 8027
law 8113
subst 8029 8021 7974 8112 8114
+ 1 8024
= 8025 8116
refl 8022
law 8118
subst 8117 8020 7967 8105 8119
subst 8026 8027 7975 8115 8120
* 7969 1
+ 55 4240
= 8122 8123
spec 4243 216 4244
spec 8124 7967 8125
subst 7972 8022 7975 8121 8126
subst 7972 7975 7509 8019 8127
* 193 1
s 8129
* 7966 8130
* 7969 7499
= 8132 8122
= 7499 1
+ 7697 51
+ 7701 51
= 8136 1
+ 51 7493
+ 1 8138
spec 5576 7493 5578
+ 7493 51
+ 1 8141
+ 339 51
+ 5 8143
= 8144 8
= 7564 7901
spec 15 7493 793
spec 8146 51 8147
refl 8142
law 8149
subst 8145 8141 8138 8148 8150
spec 7737 51 7738
subst 8137 8142 8139 8151 8152
subst 8137 8139 7967 8140 8153
s 7697
= 1 8136
+ 7697 0
s 8157
+ 7701 0
s 8159
= 8160 193
add0 7697
law 8162
refl 8158
law 8164
subst 8161 8157 7697 8163 8165
addS 7697 0
law 8167
subst 8137 8158 8155 8166 8168
refl 8135
law 8170
subst 8156 8135 8155 8169 8171
= 7499 193
= 7498 1
* 216 1
* 4239 5
= 8176 1
+ 55 7493
+ 4547 339
= 8179 7901
refl 8178
law 8181
subst 8180 55 1 4644 8182
spec 4242 1 7876
subst 8177 8178 7697 8183 8184
= 7498 64
refl 8129
law 8187
subst 8186 193 216 6742 8188
subst 8174 8175 7697 8185 8189
refl 8130
law 8191
subst 8173 8129 7697 8190 8192
subst 8134 8155 8135 8172 8193
subst 8134 8135 7967 8154 8194
refl 8131
law 8196
subst 8133 8130 7967 8195 8197
* 1 7499
= 7500 8199
s 193
= 740 1
+ 216 51
+ 4239 51
= 8204 1
+ 51 6723
+ 51 6691
= 8207 216
refl 8206
law 8209
subst 8208 6723 216 6725 8210
spec 6125 51 6719
subst 8205 8206 7966 8211 8212
s 216
= 1 8204
+ 216 0
s 8216
+ 4239 0
s 8218
= 8219 193
add0 216
law 8221
refl 8217
law 8223
subst 8220 8216 216 8222 8224
addS 216 0
law 8226
subst 8205 8217 8214 8225 8227
refl 8203
law 8229
subst 8215 8203 8214 8228 8230
= 740 193
refl 8201
law 8233
subst 8232 193 216 6742 8234
subst 8202 8214 8203 8231 8235
subst 8202 8203 7966 8213 8236
* 8201 8130
refl 8238
law 8239
subst 8200 8201 7966 8237 8240
subst 7501 8131 7968 8198 8241
subst 7501 7968 7509 8128 8242
subst 7501 7509 7512 7965 8243
subst 7496 193 5 7497 8244
mp 7489 7490 8245
intro 8246
mp 7486 793 8247
intro 8248
gen 8249
mp 196 7479 8250
intro 8251
dne 8252
intro 8253
gen 8254
mp 347 7477 8255
intro 8256
spec 198 1 793
= 0 1
imp 8259 89
imp 229 8260
spec 189 0 793
spec 8261 1 8262
mp 229 8263 793
subst 783 1 0 793 1263
mp 8259 8264 8265
intro 8266
mp 192 8258 8267
intro 8268
gen 8269
mp 338 8257 8270
intro 8271
imp 316 89
all 8273
= 2633 17
imp 8275 89
all 8276
imp 8277 89
imp 8278 89
imp 616 8279
imp 8280 89
imp 8281 89
all 8282
imp 8283 89
* 193 5
spec 300 8285 793
spec 8284 17 8286
imp 624 89
all 8288
imp 8289 89
spec 8288 1 793
imp 2640 624
* 381 1
+ 8293 5
= 8294 512
imp 8295 89
all 8296
imp 8297 89
imp 8298 89
imp 1549 8299
imp 8300 89
imp 8301 1962
all 8302
= 309 519
imp 8304 89
all 8305
imp 8306 89
imp 8307 89
imp 307 8308
imp 8309 89
= 519 318
imp 8311 89
all 8312
imp 8313 89
imp 8314 89
imp 307 8315
imp 8316 89
imp 8310 8317
all 8318
all 8319
spec 329 112 793
spec 8320 17 8321
spec 8303 5 8322
spec 8292 1 8323
mp 316 8324 793
mp 325 8291 8325
intro 8326
mp 8290 793 8327
intro 8328
gen 8329
mp 8274 8287 8330
intro 8331
dne 8332
gen 8333
gen 8334
gen 8335
mp 336 8272 8336
intro 8337
mp 315 793 2763
intro 8339
dne 8340
mp 307 793 8341
mp 313 793 793
intro 8343
intro 8344
mp 315 793 8345
intro 8346
dne 8347
spec 464 1 793
= 364 1
= 1 2776
subst 8351 309 127 793 2787
subst 8350 309 318 2788 8352
mp 319 8349 8353
intro 8354
mp 466 793 8355
intro 8356
gen 8357
mp 312 8348 8358
intro 8359
dne 8360
mp 322 8342 8361
intro 8362
intro 8363
gen 8364
gen 8365
gen 8366
gen 8367
mp 330 8338 8368
intro 8369
= 289 168
imp 8371 89
all 8372
imp 8373 89
imp 8374 89
imp 287 8375
imp 8376 89
imp 8377 89
all 8378
imp 8379 89
imp 299 8380
all 8381
= 7 168
imp 8383 89
all 8384
imp 8385 89
+ 7480 5
= 8387 0
imp 8388 89
all 8389
imp 8390 89
imp 8391 89
imp 8386 8392
imp 8393 89
imp 8394 89
all 8395
imp 8396 89
ind 299
+ 58 0
= 8399 0
imp 8400 89
all 8401
imp 8402 89
imp 8403 89
imp 220 8404
imp 8405 89
spec 8395 0 793
mp 220 793 6656
* 193 0
+ 8409 0
= 8410 0
spec 8401 0 793
* 6 0
+ 8413 0
= 8414 1
mul0 193
law 8416
add0 8409
law 8418
subst 8415 8409 0 8417 8419
mp 8411 8412 8420
intro 8421
mp 8403 8408 8422
intro 8423
mp 8406 8407 8424
intro 8425
mp 8397 8398 8426
+ 571 5
= 8428 283
imp 8429 89
all 8430
imp 8431 89
imp 8432 89
imp 5745 8433
imp 8434 89
imp 8435 89
all 8436
imp 8437 89
mp 293 793 793
intro 8439
intro 8440
mp 295 793 8441
intro 8442
dne 8443
+ 2828 5
= 8445 561
imp 8446 89
all 8447
imp 8448 89
imp 8449 89
imp 5831 8450
imp 8451 89
imp 8452 89
all 8453
imp 8454 89
= 6 283
imp 8456 89
+ 742 1
= 8458 561
imp 8459 89
all 8460
imp 8461 89
+ 571 168
= 8463 283
imp 8464 89
all 8465
imp 8466 89
imp 8467 89
imp 8462 8468
imp 8469 89
spec 8453 6 793
imp 6690 89
= 1190 5
imp 8473 89
all 8474
imp 8475 89
imp 8472 8476
imp 817 8477
spec 210 6 793
spec 8478 283 8479
mp 1938 8480 793
mp 8457 8481 793
mp 8462 793 8482
+ 288 6
= 8484 168
spec 8465 1 793
+ 568 168
= 8487 1
s 289
s 2810
= 8490 193
refl 8489
law 8492
subst 8491 289 17 793 8493
addS 288 5
law 8495
subst 8488 8489 168 8494 8496
mp 8485 8486 8497
intro 8498
mp 8467 8483 8499
intro 8500
mp 8470 8471 8501
intro 8502
mp 8455 793 8503
intro 8504
+ 571 0
= 8506 283
imp 8507 89
all 8508
imp 8509 89
imp 8510 89
imp 3584 8511
imp 8512 89
spec 8453 0 793
spec 220 112 793
mp 3584 793 8515
* 283 193
+ 8517 0
= 8518 168
spec 8508 193 793
+ 3260 0
= 8521 1
+ 288 283
= 3100 1
+ 64 1
+ 64 168
= 8525 8526
= 1 561
= 1 168
refl 6
law 8530
subst 8529 6 283 793 8531
refl 283
law 8533
subst 8528 283 6 8532 8534
+ 58 6
refl 8536
law 8537
subst 8527 6 283 8535 8538
subst 8524 8484 168 8497 8539
mulS 283 1
law 8541
add0 8517
law 8543
subst 8522 8517 8523 8542 8544
subst 8522 8523 168 8540 8545
mp 8519 8520 8546
intro 8547
mp 8510 8516 8548
intro 8549
mp 8513 8514 8550
intro 8551
mp 8455 793 8552
intro 8553
mp 8457 8505 8554
intro 8555
dne 8556
mp 8455 793 8557
intro 8558
gen 8559
mp 292 8444 8560
intro 8561
dne 8562
intro 8563
mp 295 793 2989
intro 8565
dne 8566
mp 287 8564 8567
mp 8438 793 8568
intro 8569
gen 8570
mp 298 793 8571
intro 8572
dne 8573
intro 8574
gen 8575
mp 8382 8427 8576
gen 8577
mp 301 8370 8578
intro 8579
= 8 283
imp 8581 89
all 8582
imp 8583 89
imp 8584 268
imp 229 8585
all 8586
imp 8587 272
imp 8588 89
imp 8589 89
imp 229 8590
imp 8591 89
imp 8592 89
all 8593
imp 8594 89
imp 280 8595
all 8596
= 8 0
imp 8598 89
all 8599
imp 8600 89
imp 8601 268
imp 229 8602
all 8603
imp 8604 200
imp 8605 89
imp 8606 89
imp 229 8607
imp 8608 89
imp 8609 89
all 8610
imp 8611 89
ind 280
= 59 168
imp 8614 89
all 8615
imp 8616 89
imp 8601 8617
imp 229 8618
all 8619
imp 102 89
imp 8620 8621
imp 8622 89
imp 8623 89
imp 220 8624
imp 8625 89
spec 8610 193 793
= 216 0
imp 8628 89
all 8629
imp 8630 89
spec 181 0 793
imp 108 229
imp 225 8633
all 8634
spec 125 51 793
spec 8635 1 8636
spec 8634 0 8637
mp 229 8638 793
mp 8601 8639 793
mp 8631 8632 8640
intro 8641
dne 8642
intro 8643
intro 8644
gen 8645
mp 8620 793 8646
mp 102 8647 1163
intro 8648
mp 8623 8408 8649
intro 8650
mp 8626 8627 8651
intro 8652
mp 8612 8613 8653
= 8 561
imp 8655 89
all 8656
imp 8657 89
imp 8658 268
imp 229 8659
all 8660
imp 635 89
imp 8661 8662
imp 8663 89
imp 8664 89
imp 229 8665
imp 8666 89
imp 8667 89
all 8668
imp 8669 89
* 5 168
= 216 8671
imp 8672 89
all 8673
imp 8674 89
* 17 283
= 59 8676
imp 8677 89
all 8678
imp 8679 89
imp 8584 8680
imp 229 8681
all 8682
= 113 8671
imp 8684 89
all 8685
imp 8686 89
imp 8687 89
imp 8683 8688
imp 8689 89
imp 8690 89
imp 8675 8691
imp 8692 89
spec 8668 7943 793
= 216 168
imp 8695 89
all 8696
imp 8697 89
spec 236 1 793
spec 235 6 8699
mp 229 8700 793
spec 220 5 793
mp 8698 8701 8702
mp 8675 793 8703
imp 8529 89
= 70 112
imp 8706 89
all 8707
imp 8708 89
= 70 148
imp 8710 89
all 8711
imp 8712 89
imp 8709 8713
spec 249 1 793
spec 248 5 8715
spec 8714 168 8716
imp 363 416
imp 229 8718
spec 8719 1 793
mp 229 8720 793
spec 251 17 5954
spec 209 168 3367
mp 8584 8723 793
mp 8705 8724 793
mp 287 8722 8725
mp 264 8721 8726
mp 268 8717 8727
mp 8680 793 8728
intro 8729
= 64 8671
spec 8678 5 793
= 6079 8676
subst 783 1 168 793 1263
* 1 283
= 288 8735
spec 66 168 793
spec 8736 5 8737
subst 8733 168 1 8734 8738
mp 8731 8732 8739
intro 8740
mp 8680 793 8741
intro 8742
mp 8705 8730 8743
intro 8744
dne 8745
intro 8746
intro 8747
gen 8748
mp 8683 793 8749
= 8 8671
imp 8751 89
all 8752
imp 8753 89
spec 1692 1 1693
spec 3524 7943 8755
mp 121 8756 793
spec 259 1 793
spec 258 6 8758
mp 8698 8759 8702
mp 8754 8757 8760
mp 8687 8750 8761
intro 8762
mp 8690 8704 8763
intro 8764
mp 8693 8694 8765
intro 8766
intro 8767
mp 121 793 793
intro 8769
intro 8770
mp 273 793 8771
intro 8772
dne 8773
mp 121 8768 8774
intro 8775
mp 271 793 793
intro 8777
intro 8778
mp 273 793 8779
intro 8780
dne 8781
mp 271 8776 8782
intro 8783
mp 274 793 793
intro 8785
intro 8786
mp 276 793 8787
intro 8788
dne 8789
mp 274 8784 8790
intro 8791
mp 276 793 1899
intro 8793
dne 8794
mp 229 8792 8795
intro 8796
mp 277 8797 793
mp 8670 793 8798
intro 8799
gen 8800
mp 279 793 8801
intro 8802
dne 8803
intro 8804
gen 8805
mp 8597 8654 8806
gen 8807
mp 282 8580 8808
intro 8809
+ 4074 1
= 8811 69
imp 8812 89
all 8813
imp 8814 89
= 25 4074
imp 8816 89
all 8817
imp 8818 89
= 113 4928
imp 8820 89
all 8821
imp 8822 89
+ 4928 1
= 8824 5
imp 8825 89
all 8826
imp 8827 89
imp 8828 121
imp 8823 8829
spec 3525 4071 3526
spec 8830 59 8831
= 5 4071
spec 3374 4071 3375
= 1 4074
refl 4071
law 8836
subst 8835 4071 5 4097 8837
mp 8833 8834 8838
mp 8819 8832 8839
= 8824 148
imp 8841 89
all 8842
imp 8843 89
imp 229 8844
imp 971 8845
= 147 4939
imp 8847 89
all 8848
imp 8849 89
imp 108 8850
imp 3576 8851
all 8852
= 1127 112
imp 8854 89
all 8855
imp 8856 89
* 364 17
+ 8858 1
= 8859 148
imp 8860 89
all 8861
imp 8862 89
imp 108 8863
imp 8857 8864
all 8865
all 8866
spec 157 5 793
spec 8867 5 8868
spec 8853 51 8869
spec 8846 1 8870
mp 1930 8871 1932
mp 229 8872 793
mp 8815 8840 8873
intro 8874
gen 8875
gen 8876
mp 260 8810 8877
intro 8878
+ 6693 1
= 8880 6691
imp 8881 89
all 8882
imp 8883 89
= 4806 18
imp 8885 89
all 8886
imp 8887 89
imp 8888 762
all 8889
spec 166 5 793
spec 8890 1 8891
spec 164 51 8892
= 169 6691
imp 8894 89
all 8895
imp 8896 89
= 8880 168
imp 8898 89
all 8899
imp 8900 89
+ 5091 1
= 8902 283
imp 8903 89
all 8904
imp 8905 89
= 8902 5
imp 8907 89
all 8908
imp 8909 89
imp 817 8910
imp 8906 8911
+ 4252 1
= 8913 17
imp 8914 89
all 8915
imp 8916 89
= 8913 5
imp 8918 89
all 8919
imp 8920 89
imp 108 8921
imp 8917 8922
all 8923
spec 125 6691 793
spec 8924 6 8925
spec 8912 6723 8926
= 6691 6
imp 6695 8910
spec 110 6691 793
spec 8929 6 8930
subst 8529 6 4239 6712 8531
subst 6695 4239 6 8932 6692
mp 8928 8931 8933
mp 8901 8927 8934
= 7 6691
imp 8936 89
all 8937
imp 8938 89
= 665 168
imp 8940 89
all 8941
imp 8942 89
imp 186 817
imp 8943 8944
spec 1081 193 1082
spec 8945 6723 8946
mp 173 8947 793
= 193 6723
imp 6722 186
spec 110 193 793
spec 8950 6723 8951
subst 6726 6723 216 6725 6740
subst 6722 216 6723 8953 6742
mp 8949 8952 8954
mp 8939 8948 8955
mp 8897 8935 8956
mp 8884 8893 8957
intro 8958
gen 8959
gen 8960
mp 253 8879 8961
intro 8962
= 4585 348
imp 8964 89
all 8965
imp 8966 89
* 112 64
= 8968 69
spec 8965 64 793
* 127 4738
= 8971 1
* 238 5
* 4939 17
= 8974 6079
refl 8973
law 8976
subst 8975 238 17 793 8977
= 1 8974
spec 5448 1 5449
spec 4974 5 8980
subst 8979 8973 8968 8981 8977
subst 8972 8973 69 8978 8982
mp 8969 8970 8983
intro 8984
mp 8967 793 8985
intro 8986
gen 8987
mp 241 793 8988
intro 8989
dne 8990
intro 8991
gen 8992
gen 8993
gen 8994
mp 250 8963 8995
intro 8996
+ 6251 1
= 8998 69
imp 8999 89
all 9000
imp 9001 89
= 216 6251
imp 9003 89
all 9004
imp 9005 89
= 8998 5
imp 9007 89
all 9008
imp 9009 89
imp 9010 229
imp 9006 9011
spec 8635 6251 8636
spec 9012 59 9013
= 51 6251
= 51 1
imp 9016 229
spec 110 51 793
spec 9017 6251 9018
= 1 6251
refl 6251
law 9021
subst 9020 6251 51 6266 9022
mp 9015 9019 9023
mp 9006 9014 9024
= 8998 148
imp 9026 89
all 9027
imp 9028 89
imp 229 9029
imp 493 9030
= 3596 4939
imp 9032 89
all 9033
imp 9034 89
imp 108 9035
imp 359 9036
all 9037
spec 3611 5 3612
spec 9038 51 9039
spec 9031 1 9040
mp 225 9041 793
mp 229 9042 793
mp 9002 9025 9043
intro 9044
intro 9045
gen 9046
gen 9047
mp 237 8997 9048
intro 9049
imp 97 220
spec 175 0 793
spec 9051 1 9052
mp 97 9053 5727
gen 9054
mp 221 9050 9055
intro 9056
spec 1081 1 1082
spec 5721 5 9058
spec 2354 1 2355
mp 108 9060 793
mp 187 9061 793
mp 186 9059 9062
mp 204 9063 793
mp 1063 1064 9064
intro 9065
dne 9066
intro 9067
intro 9068
gen 9069
gen 9070
mp 215 9057 9071
intro 9072
mp 192 8258 793
= 562 112
imp 9075 89
all 9076
imp 9077 89
spec 9076 1 793
+ 561 5
= 9080 1
= 1 133
refl 135
law 9083
subst 9082 135 17 793 9084
subst 1232 17 135 9085 1234
= 9080 128
+ 51 1699
+ 112 193
+ 127 6
= 1 9090
= 9090 1
+ 112 216
+ 127 4239
= 9094 1
+ 51 113
+ 51 1484
= 9097 216
spec 4477 1 4478
refl 9096
law 9100
subst 9098 113 1699 9099 9101
+ 127 216
+ 51 128
= 9103 9104
spec 4489 51 4490
spec 9105 1 9106
subst 9095 9096 9088 9102 9107
= 9090 128
refl 9089
law 9110
subst 9109 193 216 6742 9111
subst 9092 9093 9088 9108 9112
subst 9091 9089 9088 9113 9111
+ 4883 1
+ 4220 5
= 9116 1
+ 4220 1
= 9118 9104
spec 6126 112 6127
spec 9119 1 9120
subst 9117 9096 9088 9102 9121
= 9080 13
refl 665
law 9124
subst 9123 283 4883 5109 9125
subst 9081 9115 9088 9122 9126
subst 9081 9088 9089 9114 9127
subst 9087 193 5 7497 9128
subst 9081 135 17 9086 9129
mp 5716 9079 9130
intro 9131
mp 9078 793 9132
intro 9133
gen 9134
mp 196 9074 9135
intro 9136
dne 9137
mp 5719 793 9138
intro 9139
= 112 113
= 1 5095
refl 6698
law 9143
subst 9142 6698 17 7114 9144
subst 9141 0 1 8265 9145
subst 1217 25 5 793 9146
mp 37 793 9147
intro 9148
dne 9149
mp 5719 793 9150
intro 9151
mp 192 9140 9152
intro 9153
dne 9154
mp 5719 793 9155
intro 9156
gen 9157
mp 107 793 9158
intro 9159
dne 9160
intro 9161
intro 9162
gen 9163
gen 9164
mp 211 9073 9165
intro 9166
imp 186 89
= 8 168
imp 9169 89
all 9170
imp 9171 89
imp 9168 9172
all 9173
imp 206 9174
all 9175
imp 97 89
imp 9177 8601
all 9178
ind 206
mp 97 793 5727
intro 9181
dne 9182
intro 9183
gen 9184
mp 9179 9180 9185
= 25 283
imp 9187 89
all 9188
imp 9189 89
spec 175 1 793
spec 174 17 9191
imp 8662 363
spec 9193 1 793
imp 635 1226
spec 175 17 793
spec 9195 1 9196
mp 121 9197 793
subst 1078 193 5 7497 9198
mp 5719 793 9199
intro 9200
mp 272 9194 9201
mp 264 9192 9202
subst 8658 193 5 7497 9203
mp 9190 793 9204
intro 9205
gen 9206
mp 196 9074 9207
intro 9208
dne 9209
mp 9172 793 9210
intro 9211
spec 97 6 793
subst 8584 0 1 8265 9213
mp 9172 793 9214
intro 9215
mp 192 9212 9216
intro 9217
dne 9218
intro 9219
gen 9220
intro 9221
gen 9222
mp 9176 9186 9223
mp 207 9167 9224
intro 9225
= 193 0
imp 9227 89
= 6 193
imp 9229 89
all 9230
imp 9231 89
imp 9228 9232
imp 198 9233
all 9234
= 0 0
imp 9236 89
= 0 193
imp 9238 89
all 9239
imp 9240 89
imp 9237 9241
ind 198
refl 0
law 9244
mp 9236 793 9245
intro 9246
dne 9247
intro 9248
mp 9242 9243 9249
= 193 193
spec 9230 1 793
refl 193
law 9253
mp 9251 9252 9254
intro 9255
intro 9256
intro 9257
gen 9258
mp 9235 9250 9259
mp 199 9226 9260
intro 9261
mp 186 9059 793
spec 109 5 1250
subst 1187 5 1 793 2382
mp 783 9264 9265
mp 204 9263 9266
mp 1063 1064 9267
intro 9268
intro 9269
gen 9270
gen 9271
mp 190 9262 9272
intro 9273
nz 1
law 9275
+ 5 193
= 9277 6696
+ 1 6
= 9279 6728
= 6 0
imp 9280 9281
+ 1 168
= 9283 13
= 168 5
imp 9284 9285
all 9286
spec 46 193 793
spec 9287 0 9288
spec 9282 5 9289
+ 17 6
= 9291 1
= 1 6698
refl 6696
law 9294
subst 9293 6696 5 6702 9295
subst 6674 5 6696 9296 793
+ 17 4239
= 9298 1
+ 17 216
= 9300 6684
spec 4330 51 4331
spec 9301 1 9302
subst 9299 5575 6671 6682 9303
= 9291 25
refl 9277
law 9306
subst 9305 193 216 6742 9307
subst 9292 5574 6671 9304 9308
subst 9292 6671 7 6717 9309
subst 9292 7 6696 9297 9310
mp 9278 9290 9311
mp 9227 9276 9312
mp 89 793 9313
intro 9314
gen 9315
mp 179 793 9316
intro 9317
dne 9318
intro 9319
gen 9320
mp 182 9274 9321
intro 9322
spec 8941 1 793
+ 283 5
= 9325 193
= 1 135
refl 25
law 9328
subst 9327 25 5 793 9329
subst 1187 5 25 9330 2382
= 9325 1
+ 51 42
s 25
s 135
= 1 9335
= 9335 1
+ 42 51
+ 5 112
+ 9339 51
= 9340 1
+ 1 6675
spec 5576 17 5578
+ 1 6693
+ 5 5091
= 9345 8
refl 9344
law 9347
subst 9346 6693 6675 7109 9348
+ 9339 1
= 9350 4328
spec 22 17 4020
spec 9351 51 9352
subst 9341 9344 9342 9349 9353
subst 9341 9342 9333 9343 9354
s 42
= 1 9340
+ 42 0
s 9358
+ 9339 0
s 9360
= 9361 193
add0 42
law 9363
refl 9359
law 9365
subst 9362 9358 42 9364 9366
addS 42 0
law 9368
subst 9341 9359 9356 9367 9369
refl 9338
law 9371
subst 9357 9338 9356 9370 9372
= 9335 193
spec 1700 1 1701
refl 9334
law 9376
subst 9374 25 42 9375 9377
subst 9337 9356 9338 9373 9378
subst 9337 9338 9333 9355 9379
subst 9336 9334 9333 9380 9377
+ 4883 5
= 9382 1
+ 51 135
= 9384 216
refl 6684
law 9386
subst 9385 25 42 9375 9387
= 9115 9096
spec 6126 17 6127
spec 9389 1 9390
subst 9383 6684 9333 9388 9391
= 9325 13
refl 169
law 9394
subst 9393 168 6675 7124 9395
subst 9332 6683 9333 9392 9396
subst 9332 9333 9334 9381 9397
subst 9326 25 5 9331 9398
mp 170 9324 9399
intro 9400
mp 8943 793 9401
intro 9402
gen 9403
mp 107 793 9404
intro 9405
dne 9406
intro 9407
gen 9408
gen 9409
mp 176 9323 9410
intro 9411
spec 130 1 793
+ 113 5
= 9414 18
= 4806 113
= 1484 112
imp 9416 9417
= 1295 8
= 1294 5
imp 9419 9420
all 9421
spec 40 113 793
spec 9422 17 9423
spec 9418 5 9424
+ 1484 17
= 9426 1
+ 1 9339
+ 133 5
= 1 9429
= 9429 1
+ 17 127
+ 9432 5
= 9433 1
+ 5 1699
spec 32 112 4346
+ 17 1484
= 9437 25
refl 4328
law 9439
subst 9438 113 1699 9099 9440
+ 9432 1
+ 17 128
= 9442 9443
spec 3977 112 3978
spec 9444 1 9445
subst 9434 4328 9435 9441 9446
subst 9434 9435 9428 9436 9447
= 9429 13
spec 4477 5 4478
refl 159
law 9451
subst 9449 135 9339 9450 9452
subst 9431 9350 9428 9448 9453
subst 9430 159 9428 9454 9452
+ 1699 5
+ 5 127
+ 9457 17
= 9458 1
+ 1 135
+ 5 133
= 9461 8
refl 9460
law 9463
subst 9462 135 9339 9450 9464
+ 9457 1
= 9466 4498
spec 22 112 4020
spec 9467 5 9468
subst 9459 9460 9428 9465 9469
= 9426 42
refl 9414
law 9472
subst 9471 113 1699 9099 9473
subst 9427 9456 9428 9470 9474
subst 9427 9428 159 9455 9475
subst 9427 159 18 793 9476
mp 9415 9425 9477
mp 114 9413 9478
intro 9479
mp 132 793 9480
intro 9481
gen 9482
mp 162 793 9483
intro 9484
dne 9485
intro 9486
gen 9487
gen 9488
gen 9489
mp 167 9412 9490
intro 9491
* 364 112
+ 9493 1
= 9494 146
imp 9495 89
all 9496
imp 9497 89
* 512 127
+ 9499 1
= 9500 9493
imp 9501 89
all 9502
imp 9503 89
+ 4714 4585
+ 9493 9505
= 9506 146
spec 9502 9505 793
+ 4739 64
+ 9499 9509
= 9510 5232
= 1 3860
refl 475
law 9513
subst 9512 475 127 793 9514
subst 2778 127 475 9515 2780
* 3860 5
+ 4739 9517
+ 9499 9518
* 3860 1
= 9519 9520
= 1 1484
refl 113
law 9523
subst 9522 113 17 793 9524
subst 1232 17 113 9525 1234
= 9519 1
+ 4714 4854
+ 3901 9528
+ 64 9529
* 475 113
* 3860 1484
= 1 9532
= 9532 1
+ 5 364
* 9535 1699
+ 17 512
* 9537 9457
= 9538 1
+ 64 4714
+ 3901 4854
+ 9540 9541
+ 4738 4739
* 127 512
+ 3920 9544
+ 9543 9545
= 9546 1
+ 4714 9541
+ 64 9548
+ 4739 9545
+ 4738 9550
= 9551 4757
+ 4739 3947
+ 3920 6111
= 9553 9554
spec 7168 3901 7169
spec 9555 4854 9556
refl 9549
law 9558
subst 9552 9548 9529 9557 9559
+ 9543 1
+ 4738 6111
= 9561 9562
spec 4874 4714 4875
spec 9563 9541 9564
subst 9547 9549 9530 9560 9565
* 5 1699
* 364 1699
+ 9567 9568
* 17 9457
* 512 9457
+ 9570 9571
= 9572 1
+ 9540 9568
+ 9543 9571
= 9575 9561
= 9571 1
+ 4236 9493
+ 4558 9499
= 9579 1
+ 3901 9493
+ 3920 9499
= 9582 3947
spec 4565 112 4566
refl 9581
law 9585
subst 9583 9493 4854 9584 9586
+ 1 9499
= 9579 9588
refl 9578
law 9590
subst 9589 4236 3901 4567 9591
subst 9580 9581 9541 9587 9592
* 512 8
+ 4558 4564
= 9594 9595
* 519 8
* 519 5
+ 9598 7312
= 9597 9599
all 9600
spec 74 364 793
spec 9601 1 9602
spec 9596 112 9603
subst 9577 9578 9541 9593 9604
refl 9574
law 9606
subst 9576 9568 9541 9605 9607
+ 1 9571
= 9572 9609
= 9570 1
+ 59 4714
+ 69 4739
= 9613 6988
refl 9612
law 9615
subst 9614 59 64 6171 9616
spec 4088 1 4089
spec 72 112 9618
subst 9611 9612 9540 9617 9619
refl 9569
law 9621
subst 9610 9567 9540 9620 9622
subst 9573 9574 9542 9608 9623
* 9537 1
+ 70 4564
= 9625 9626
* 135 1
+ 238 59
= 9628 9629
all 9630
spec 80 5 793
spec 9631 364 9632
spec 9627 1699 9633
subst 9539 9569 9542 9624 9634
subst 9539 9542 9530 9566 9635
* 9535 113
* 9537 1484
= 9638 9625
refl 9637
law 9640
subst 9639 113 1699 9099 9641
* 1 1484
= 9532 9643
spec 4182 5 4183
refl 9531
law 9646
subst 9644 475 9535 9645 9647
subst 9534 9637 9536 9642 9648
subst 9534 9536 9530 9636 9649
subst 9533 9531 9530 9650 9647
+ 3901 4714
+ 64 9652
+ 4854 9653
+ 3920 4739
+ 4738 9655
+ 9544 9656
= 9657 1
+ 4854 9652
+ 64 9659
+ 9544 9655
+ 4738 9661
= 9662 4757
= 9661 1
+ 4854 4714
+ 3901 9665
+ 9544 4739
+ 3920 9667
= 9668 3947
+ 9544 1
+ 1 9544
= 9670 9671
spec 15 4854 793
spec 9672 4714 9673
refl 9666
law 9675
subst 9669 9665 9528 9674 9676
+ 9544 3947
+ 3920 9670
= 9678 9679
* 364 519
+ 9681 8
+ 9681 1
+ 5 9683
= 9682 9684
all 9685
spec 34 4854 793
spec 9686 3901 9687
spec 9680 4714 9688
subst 9664 9666 9529 9677 9689
refl 9660
law 9691
subst 9663 9659 9529 9690 9692
+ 9544 4757
+ 4738 9670
= 9694 9695
spec 9686 64 9687
spec 9696 9652 9697
subst 9658 9660 9530 9693 9698
* 475 1
+ 4714 9700
+ 4854 9701
+ 9544 9518
= 9703 9670
= 9518 1
+ 64 3901
+ 4714 9706
+ 4738 3920
+ 4739 9708
= 9709 1
+ 4714 3901
+ 64 9711
+ 4739 3920
+ 4738 9713
= 9714 4757
spec 6989 3901 6990
refl 9712
law 9717
subst 9715 9711 9652 9716 9718
+ 4739 4757
= 9720 9562
spec 7168 64 7169
spec 9721 3901 9722
subst 9710 9712 9653 9719 9723
= 9518 6111
= 9517 1
* 9535 1
* 9537 5
= 9728 1
+ 59 4236
+ 69 4558
= 9731 1
+ 64 4236
+ 4738 4558
= 9734 4757
refl 9733
law 9736
subst 9735 4236 3901 4567 9737
= 9731 4571
refl 9730
law 9740
subst 9739 59 64 6171 9741
subst 9732 9733 9706 9738 9742
spec 9627 1 9633
subst 9729 9730 9706 9743 9744
= 9517 64
refl 9700
law 9747
subst 9746 475 9535 9645 9748
subst 9726 9727 9706 9745 9749
refl 9701
law 9751
subst 9725 9700 9706 9750 9752
subst 9705 9707 9653 9724 9753
refl 9702
law 9755
subst 9704 9701 9653 9754 9756
+ 1 9518
= 9519 9758
+ 9493 9701
refl 9760
law 9761
subst 9759 9493 4854 9584 9762
subst 9527 9702 9654 9757 9763
subst 9527 9654 9530 9699 9764
subst 9527 9530 9531 9651 9765
subst 9521 113 17 9526 9766
subst 9511 475 127 9516 9767
mp 9507 9508 9768
intro 9769
mp 9504 793 9770
intro 9771
gen 9772
mp 116 793 9773
intro 9774
dne 9775
mp 9498 793 9776
intro 9777
gen 9778
mp 131 793 9779
intro 9780
dne 9781
intro 9782
intro 9783
gen 9784
gen 9785
gen 9786
gen 9787
mp 158 9492 9788
intro 9789
+ 364 112
+ 9791 1
= 9792 133
imp 9793 89
all 9794
imp 9795 89
+ 512 127
+ 9797 1
= 9798 9791
imp 9799 89
all 9800
imp 9801 89
+ 9791 8
= 9803 133
spec 9800 8 793
+ 9797 18
= 9806 1699
+ 3860 1
= 9806 9808
= 9806 1
+ 112 364
+ 5 9811
+ 1 9812
+ 475 113
+ 3860 1484
= 1 9815
= 9815 1
+ 9535 1699
+ 9537 9457
= 9819 1
+ 1 9811
+ 5 9821
spec 32 9811 4346
+ 364 1699
+ 5 9824
+ 512 9457
+ 17 9826
= 9827 25
= 9826 1
+ 1 9791
+ 5 9797
= 9831 8
spec 4182 112 4183
refl 9830
law 9834
subst 9832 9791 9811 9833 9835
+ 512 8
+ 5 1389
= 9837 9838
+ 519 8
+ 5 1404
= 9840 9841
all 9842
spec 34 364 793
spec 9843 1 9844
spec 9839 112 9845
subst 9829 9830 9821 9836 9846
refl 9825
law 9848
subst 9828 9824 9821 9847 9849
+ 9537 1
+ 17 1389
= 9851 9852
spec 3977 364 3978
spec 9853 1699 9854
subst 9820 9825 9822 9850 9855
subst 9820 9822 9813 9823 9856
+ 9535 113
+ 9537 1484
= 9859 9851
refl 9858
law 9861
subst 9860 113 1699 9099 9862
+ 1 1484
= 9815 9864
refl 9814
law 9866
subst 9865 475 9535 9645 9867
subst 9817 9858 9818 9863 9868
subst 9817 9818 9813 9857 9869
subst 9816 9814 9813 9870 9867
+ 9811 13
+ 127 512
+ 9873 4029
= 9874 1
+ 1 9535
+ 112 9876
+ 5 9537
+ 127 9878
= 9879 1
+ 112 9535
+ 1 9881
+ 127 9537
+ 5 9883
= 9884 8
+ 127 25
= 9886 9443
spec 4489 5 4490
spec 9887 364 9888
refl 9882
law 9890
subst 9885 9881 9812 9889 9891
spec 4499 9535 4500
subst 9880 9882 9813 9892 9893
+ 364 13
+ 112 9895
+ 512 4029
+ 127 9897
= 9898 128
= 9897 1
+ 1 475
+ 5 3860
= 9902 8
refl 9901
law 9904
subst 9903 475 9535 9645 9905
spec 9839 5 9845
subst 9900 9901 9876 9906 9907
refl 9896
law 9909
subst 9899 9895 9876 9908 9910
+ 9873 1
+ 127 1389
= 9912 9913
+ 475 1
= 9915 4486
all 9916
spec 23 112 793
spec 9917 364 9918
spec 9914 13 9919
subst 9875 9896 9877 9911 9920
subst 9875 9877 9813 9894 9921
+ 9811 8
+ 9873 18
= 9924 9912
refl 9923
law 9926
subst 9925 8 13 4288 9927
+ 1 18
= 9806 9929
refl 9803
law 9931
subst 9930 9791 9811 9833 9932
subst 9810 9923 9872 9928 9933
subst 9810 9872 9813 9922 9934
subst 9810 9813 9814 9871 9935
subst 9809 113 17 9526 9936
subst 9807 475 127 9516 9937
mp 9804 9805 9938
intro 9939
mp 9802 793 9940
intro 9941
gen 9942
mp 116 793 9943
intro 9944
dne 9945
mp 9796 793 9946
intro 9947
gen 9948
mp 131 793 9949
intro 9950
dne 9951
intro 9952
intro 9953
gen 9954
gen 9955
gen 9956
gen 9957
mp 145 9790 9958
intro 9959
= 4497 17
spec 8855 8 793
+ 364 18
= 9963 1
= 9963 13
= 1 1294
subst 9966 1484 112 793 1491
refl 112
law 9968
subst 5909 112 1484 9967 9969
+ 1 9457
+ 1294 5
= 1 9972
= 9972 1
+ 1696 5
= 9975 1
+ 5 2812
spec 32 127 4346
+ 17 475
= 9979 25
spec 4253 1 4254
refl 4498
law 9982
subst 9980 128 2812 9981 9983
+ 1696 1
+ 17 1127
= 9985 9986
spec 3977 127 3978
spec 9987 1 9988
subst 9976 4498 9977 9984 9989
subst 9976 9977 9971 9978 9990
= 9972 13
spec 4253 5 4254
refl 4806
law 9994
subst 9992 1484 9457 9993 9995
subst 9974 9466 9971 9991 9996
subst 9973 4806 9971 9997 9995
+ 127 13
+ 364 4029
= 10000 1
+ 5 1294
= 10002 8
refl 9864
law 10004
subst 10003 1484 9457 9993 10005
all 9839
spec 34 127 793
spec 10007 1 10008
spec 4488 5 10009
subst 10001 9864 9971 10006 10010
= 9963 1127
refl 4497
law 10013
subst 10012 8 13 4288 10014
subst 9964 9999 9971 10011 10015
subst 9964 9971 4806 9998 10016
subst 9965 1484 112 9970 10017
subst 9964 113 17 9526 10018
mp 9961 9962 10019
intro 10020
mp 8857 793 10021
intro 10022
gen 10023
mp 116 793 10024
intro 10025
dne 10026
mp 762 793 10027
intro 10028
gen 10029
mp 116 793 10030
intro 10031
dne 10032
intro 10033
intro 10034
gen 10035
gen 10036
gen 10037
mp 126 9960 10038
intro 10039
= 6696 1
spec 106 0 793
= 6698 1
subst 10043 5 1 793 6702
mp 10041 10042 10044
intro 10045
intro 10046
gen 10047
gen 10048
mp 111 10040 10049
intro 10050
= 6723 193
spec 100 51 793
= 1 6
subst 10054 193 216 6742 9254
subst 6727 216 193 10055 6725
mp 10052 10053 10056
intro 10057
gen 10058
mp 103 10051 10059
intro 10060
spec 95 1 793
spec 3 1 793
mp 3 10062 10063
intro 10064
gen 10065
mp 98 10061 10066
intro 10067
= 6728 1
spec 90 0 793
mp 10069 10070 6732
intro 10071
gen 10072
mp 93 10068 10073
intro 10074
* 69 193
* 5 193
* 17 10077
= 10076 10078
imp 84 10079
all 10080
* 59 0
* 1 0
* 5 10083
= 10082 10084
ind 84
* 69 0
= 10087 1
* 5 0
* 17 0
= 10090 70
= 1 10089
mul0 1
law 10093
refl 10083
law 10095
subst 10092 10083 0 10094 10096
refl 10089
law 10098
subst 10091 0 10083 10097 10099
= 1 10090
mul0 5
law 10102
subst 10101 10089 0 10103 10099
subst 8259 10089 10084 10100 10104
mul0 59
law 10106
subst 10088 0 10084 10105 10107
mp 10085 10086 10108
* 348 6
= 10110 1
+ 82 69
* 348 5
+ 10113 348
= 10114 1
+ 83 69
+ 7419 348
= 10117 1
+ 59 5
* 17 10119
+ 69 17
* 112 10121
= 10122 238
* 17 6
= 1 10124
mulS 5 1
law 10126
refl 10077
law 10128
subst 10125 10077 10119 10127 10129
refl 10120
law 10131
subst 10123 10119 10077 10130 10132
= 1 10122
+ 69 1
* 112 10135
+ 7419 238
= 10136 10137
spec 4942 59 4943
spec 10138 5 10139
subst 10134 10120 10116 10140 10132
subst 10118 10120 10078 10133 10141
= 10114 6476
refl 10112
law 10144
subst 10143 82 83 793 10145
subst 10115 10116 10078 10142 10146
mulS 69 1
law 10148
subst 10111 10112 10078 10147 10149
intro 10150
gen 10151
mp 10081 10109 10152
gen 10153
gen 10154
mp 87 10075 10155
intro 10156
+ 112 17
* 10158 5
= 10159 1
* 1 18
* 5 10158
= 10162 1
+ 6079 64
+ 4714 4738
= 10165 1
+ 70 64
+ 148 4738
+ 148 1
= 10168 10169
spec 66 1 793
spec 65 5 10171
refl 10167
law 10173
subst 10170 64 59 10172 10174
+ 1 4738
= 10165 10176
spec 65 17 10171
refl 10164
law 10179
subst 10177 6079 70 10178 10180
subst 10166 10167 77 10175 10181
* 5 113
+ 4714 59
= 10183 10184
spec 73 17 4125
spec 10185 5 10186
subst 10163 10164 77 10182 10187
* 10158 1
* 1 10158
= 10189 10190
spec 66 18 793
spec 10191 1 10192
subst 10160 10161 77 10188 10193
gen 10194
gen 10195
gen 10196
mp 81 10157 10197
intro 10198
* 17 9277
* 17 193
+ 69 10201
= 10200 10202
imp 72 10203
all 10204
* 5 6728
+ 59 10089
= 10206 10207
ind 72
* 17 6696
= 10210 1
= 69 1
+ 59 0
+ 69 0
= 10214 10135
refl 10213
law 10216
subst 10215 0 10089 10104 10217
= 1 10214
add0 59
law 10220
subst 10219 10213 59 10221 10217
subst 10212 10213 10207 10218 10222
= 10210 70
refl 10206
law 10225
subst 10224 6728 1 6732 10226
subst 10211 59 10207 10223 10227
mp 10208 10209 10228
* 112 9291
= 10230 1
* 17 9
s 18
* 112 10233
= 10234 1
+ 68 17
* 112 18
+ 10237 112
= 10238 1
+ 71 17
+ 348 148
+ 10241 112
= 10242 1
+ 70 17
+ 69 10244
+ 148 112
+ 348 10246
+ 348 1
= 10247 10248
* 112 6
= 1 10250
mulS 17 1
law 10252
refl 10201
law 10254
subst 10251 10201 10244 10253 10255
refl 10245
law 10257
subst 10249 10244 10201 10256 10258
+ 10241 1
+ 348 10169
= 10260 10261
+ 4709 5
+ 10263 1
+ 4709 8
= 10264 10265
all 10266
spec 23 69 793
spec 10267 70 10268
spec 10262 17 10269
subst 10243 10245 10202 10259 10270
= 10238 1699
refl 10236
law 10273
subst 10272 68 71 793 10274
subst 10239 10240 10202 10271 10275
mulS 17 8
law 10277
subst 10235 10236 10202 10276 10278
= 10230 238
addS 5 1
law 10281
refl 10200
law 10283
subst 10280 9277 9 10282 10284
subst 10231 10232 10202 10279 10285
intro 10286
gen 10287
mp 10205 10229 10288
gen 10289
gen 10290
mp 75 10199 10291
intro 10292
= 10077 8285
imp 65 10294
all 10295
= 10083 48
ind 65
= 10089 1
* 0 5
= 1 10300
spec 49 1 793
refl 48
law 10303
subst 10301 48 0 10302 10304
subst 10299 0 48 10305 10094
mp 10297 10298 10306
= 10124 1
= 10121 1
+ 64 5
* 6 17
= 1 10311
spec 62 1 793
spec 61 5 10313
refl 8285
law 10315
subst 10312 8285 10310 10314 10316
= 10121 42
refl 10119
law 10319
subst 10318 59 64 793 10320
subst 10309 10310 8285 10317 10321
subst 10308 10119 8285 10322 10127
intro 10323
gen 10324
mp 10296 10307 10325
gen 10326
mp 67 10293 10327
intro 10328
* 6 193
+ 10077 193
= 10330 10331
imp 61 10332
all 10333
+ 10083 0
= 8409 10335
ind 61
= 8413 1
+ 10089 0
= 1 10339
add0 10083
law 10341
refl 10335
law 10343
subst 10340 10335 10083 10342 10344
subst 8259 10083 10335 10345 10097
subst 10338 0 10335 10346 8417
mp 10336 10337 10347
* 168 6
= 10349 1
+ 6953 168
= 10351 1
+ 60 6
+ 69 5
+ 10354 168
= 10355 1
+ 60 5
s 10357
+ 10354 17
s 10359
= 10360 1
+ 10119 1
s 10362
+ 10121 5
s 10364
= 10365 1
+ 10119 193
+ 10121 6
= 10368 9279
refl 10367
law 10370
subst 10369 10119 10077 10130 10371
= 1 10368
addS 10119 1
law 10374
subst 10373 10367 10363 10375 10371
subst 10366 10367 10331 10372 10376
= 10360 193
+ 10354 1
+ 10135 5
= 10379 10380
+ 445 1
+ 10248 5
= 10382 10383
all 10384
spec 29 59 793
spec 10385 1 10386
spec 10381 5 10387
refl 10358
law 10389
subst 10378 10357 10362 10388 10390
subst 10361 10363 10331 10377 10391
addS 60 5
law 10393
subst 10356 10358 10331 10392 10394
= 10351 9283
subst 10396 58 60 793 8538
subst 10352 10353 10331 10395 10397
mulS 6 1
law 10399
subst 10350 8536 10331 10398 10400
intro 10401
gen 10402
mp 10334 10348 10403
gen 10404
mp 63 10329 10405
intro 10406
* 51 193
= 10408 193
imp 56 10409
all 10410
* 51 0
= 10412 0
ind 56
mul0 51
law 10415
mp 10413 10414 10416
* 51 6
= 10418 1
+ 55 51
+ 4547 51
= 10421 1
+ 55 0
s 10423
+ 4547 0
s 10425
= 10426 1
s 55
s 4547
= 10429 193
refl 10428
law 10431
subst 10430 55 1 793 10432
= 10426 193
add0 55
law 10435
refl 10424
law 10437
subst 10434 10423 55 10436 10438
subst 10427 10428 193 10433 10439
addS 55 0
law 10441
subst 10422 10424 193 10440 10442
mulS 51 1
law 10444
subst 10419 10420 193 10443 10445
intro 10446
gen 10447
mp 10411 10417 10448
mp 57 10407 10449
intro 10450
= 4071 1
+ 10083 1
+ 10089 5
= 10454 1
= 10454 13
refl 10453
law 10457
subst 10456 10083 0 10094 10458
subst 10455 2 1 10063 10459
mulS 1 0
law 10461
subst 10452 10453 1 10460 10462
gen 10463
mp 54 10451 10464
intro 10465
* 0 193
= 10467 0
imp 49 10468
all 10469
* 0 0
= 10471 0
ind 49
mul0 0
law 10474
mp 10472 10473 10475
* 0 6
= 10477 1
+ 48 0
+ 10300 0
= 10480 1
add0 48
law 10482
subst 10481 48 0 793 10483
mulS 0 1
law 10485
subst 10478 10479 0 10484 10486
intro 10487
gen 10488
mp 10470 10476 10489
mp 50 10466 10490
intro 10491
= 113 25
imp 10493 2809
= 128 8
= 127 5
imp 10495 10496
all 10497
spec 40 17 793
spec 10498 5 10499
spec 10494 1 10500
= 135 1
= 9339 1
spec 14 5 6724
subst 10503 13 8 10504 793
subst 10502 42 8 10505 9375
mp 36 10501 10506
intro 10507
gen 10508
gen 10509
gen 10510
mp 47 10492 10511
intro 10512
+ 17 193
= 10514 9277
imp 10515 37
imp 38 10516
all 10517
= 6696 6728
imp 10519 104
ind 38
subst 10043 6728 1 6732 793
subst 1215 6696 1 10522 9296
intro 10523
mp 10520 10521 10524
= 9334 9
inj 25 8
law 10527
+ 112 6
= 10529 1
subst 10530 9277 9 10282 793
= 1 10529
addS 17 1
law 10533
refl 10514
law 10535
subst 10532 10514 9334 10534 10536
subst 9337 10514 9 10531 10537
mp 10526 10528 10538
mp 36 793 10539
intro 10540
intro 10541
gen 10542
mp 10518 10525 10543
gen 10544
gen 10545
mp 41 10513 10546
intro 10547
+ 112 18
= 10549 1
+ 10158 5
= 10551 1
+ 4029 1
+ 17 112
+ 10554 1
= 10555 4784
spec 3977 17 3978
spec 10556 1 10557
= 10551 13
spec 1700 5 1701
refl 19
law 10561
subst 10559 18 4029 10560 10562
subst 10552 10553 31 10558 10563
= 1 10551
+ 10158 1
= 10566 4783
spec 4808 5 4809
spec 10567 1 10568
subst 10565 19 20 10569 10562
subst 10550 19 31 10564 10570
gen 10571
gen 10572
gen 10573
mp 35 10548 10574
intro 10575
+ 17 13
+ 135 17
= 1 10578
spec 4808 1 4809
spec 3976 5 10580
refl 26
law 10582
subst 10579 26 10577 10581 10583
= 10549 113
refl 20
law 10586
subst 10585 8 13 4288 10587
subst 10550 10577 26 10584 10588
subst 10552 20 26 10589 10569
gen 10590
gen 10591
gen 10592
mp 30 10576 10593
intro 10594
+ 18 193
+ 17 9277
= 10596 10597
imp 21 10598
all 10599
+ 8 0
+ 5 6728
= 10601 10602
ind 21
+ 18 0
= 10605 1
= 18 25
= 1 6696
refl 6728
law 10609
subst 10608 6728 1 6732 10610
refl 8
law 10612
subst 10607 1 6728 10611 10613
add0 8
law 10615
subst 10606 8 10602 10614 10616
mp 10603 10604 10617
+ 10158 6
= 10619 1
s 19
s 10551
= 10622 1
s 20
s 10549
= 10625 1
+ 17 9
+ 112 10233
= 10628 113
= 1 9291
subst 10630 9277 9 10282 9307
refl 10627
law 10632
subst 10629 9 9277 10631 10633
= 1 10628
addS 17 8
law 10636
subst 10635 10627 10624 10637 10633
subst 10626 10627 10597 10634 10638
= 10622 193
refl 10621
law 10641
subst 10640 19 20 793 10642
subst 10623 10624 10597 10639 10643
addS 18 1
law 10645
subst 10620 10621 10597 10644 10646
intro 10647
gen 10648
mp 10600 10618 10649
gen 10650
gen 10651
mp 24 10595 10652
intro 10653
= 9277 6666
imp 14 10655
all 10656
= 6728 2
ind 14
+ 0 5
= 1 10660
refl 2
law 10662
subst 10661 2 1 10063 10663
subst 10041 1 2 10664 6732
mp 10658 10659 10665
= 10233 1
s 13
= 1 6669
spec 11 1 793
spec 10 5 10670
subst 10669 6666 10668 10671 6744
= 10233 193
refl 9
law 10674
subst 10673 8 13 793 10675
subst 10667 10668 6666 10672 10676
subst 9292 9 6666 10677 10282
intro 10678
gen 10679
mp 10657 10666 10680
gen 10681
mp 16 10654 10682
intro 10683
+ 6 193
s 9277
= 10685 10686
imp 10 10687
all 10688
+ 193 0
= 10690 6729
ind 10
+ 6 0
= 10693 1
subst 9229 1 6728 10611 9254
add0 193
law 10696
subst 10694 193 6729 10695 10697
mp 10691 10692 10698
+ 168 6
= 10700 1
s 7
s 6672
= 10703 1
s 9
s 10233
= 10706 193
refl 10705
law 10708
subst 10707 9 9277 10631 10709
= 10703 193
refl 10702
law 10712
subst 10711 7 9 793 10713
subst 10704 10705 10686 10710 10714
addS 6 1
law 10716
subst 10701 10702 10686 10715 10717
intro 10718
gen 10719
mp 10689 10699 10720
gen 10721
mp 12 10684 10722
intro 10723
+ 0 193
= 10725 193
imp 3 10726
all 10727
+ 0 0
= 10729 0
ind 3
add0 0
law 10732
mp 10730 10731 10733
+ 0 6
= 10735 1
s 2
s 10660
= 10738 193
refl 10737
law 10740
subst 10739 2 1 793 10741
addS 0 1
law 10743
subst 10736 10737 193 10742 10744
intro 10745
gen 10746
mp 10728 10734 10747
mp 4 10724 10748"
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
noncomputable def part7 := take Peanis.Theory.pa part6.rest 5
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 1
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 1 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 5 result7
    (link Peanis.Theory.pa target part7.rest 1 result8 bodyOk)))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n2) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n4)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n3) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + (Nat.succ n6))) → False)) → False) → False)) → False)) → ((((∀ n7 : Nat, (((n3 + n7) = n5) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n6)) → False)) → False) → False)) → False)) → False)) → False))))) → (n4 = n3)))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n3) + n5) = n2)) → (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n4)))) → ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = n3)) → ((∃ n7 : Nat, (((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + (Nat.succ n6)))))) ∧ ((∃ n7 : Nat, ((n3 + n7) = n5)) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n6)))))))))) → (n4 = n3))))))))))) :=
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
