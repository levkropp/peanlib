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
  peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n1
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
v n6
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
* 23 5
s 49
+ 50 3
s 23
* 52 32
s 53
= 51 54
imp 55 9
all 56
imp 57 9
* 3 54
+ 59 49
= 39 60
imp 61 9
all 62
imp 63 9
imp 64 9
imp 58 65
imp 66 9
imp 48 67
imp 29 68
all 69
all 70
s 32
+ 72 3
s 39
* 74 5
s 75
= 73 76
imp 77 9
all 78
imp 79 9
* 3 76
+ 81 32
= 13 82
imp 83 9
all 84
imp 85 9
imp 86 9
imp 80 87
imp 88 9
imp 89 9
imp 71 90
imp 91 9
imp 92 9
imp 22 93
imp 94 9
imp 95 9
all 96
imp 97 9
imp 98 9
all 99
imp 100 9
imp 101 9
all 102
imp 103 9
all 104
v n7
s 106
+ 107 25
v n8
s 109
= 108 110
* 2 109
s 112
+ 113 3
= 114 109
imp 115 9
all 116
imp 117 9
v n5
= 119 0
imp 118 120
+ 109 3
= 122 112
imp 123 9
all 124
imp 125 9
v n11
+ 127 32
* 2 127
= 128 129
v n16
* 2 131
= 24 132
imp 133 9
all 134
imp 135 9
imp 136 68
all 137
all 138
s 119
+ 140 3
v n14
* 2 142
s 143
* 144 5
s 145
= 141 146
imp 147 9
all 148
imp 149 9
* 3 146
+ 151 119
= 13 152
imp 153 9
all 154
imp 155 9
imp 156 9
imp 150 157
imp 158 9
imp 159 9
imp 139 160
imp 161 9
imp 162 9
imp 22 163
imp 164 9
imp 165 9
all 166
imp 167 9
imp 168 9
all 169
imp 170 9
= 24 131
imp 172 9
all 173
imp 174 9
imp 175 68
all 176
all 177
+ 74 3
s 142
* 180 5
s 181
= 179 182
imp 183 9
all 184
imp 185 9
* 3 182
+ 187 39
= 13 188
imp 189 9
all 190
imp 191 9
imp 192 9
imp 186 193
imp 194 9
imp 195 9
imp 178 196
imp 197 9
imp 198 9
imp 22 199
imp 200 9
imp 201 9
all 202
imp 203 9
imp 204 9
all 205
imp 206 9
= 24 109
imp 208 9
all 209
imp 210 9
imp 211 68
all 212
all 213
s 25
* 215 5
s 216
= 73 217
imp 218 9
all 219
imp 220 9
* 3 217
+ 222 32
= 13 223
imp 224 9
all 225
imp 226 9
imp 227 9
imp 221 228
imp 229 9
imp 230 9
imp 214 231
imp 232 9
imp 233 9
imp 22 234
imp 235 9
imp 236 9
all 237
imp 238 9
imp 239 9
all 240
imp 241 9
* 5 3
v n9
* 243 244
= 245 13
imp 246 9
imp 242 247
imp 248 9
imp 249 9
imp 207 250
imp 251 9
imp 252 9
imp 171 253
imp 254 9
imp 255 9
imp 130 256
imp 257 9
imp 258 9
all 259
imp 260 9
imp 261 9
all 262
imp 263 9
imp 264 9
all 265
imp 266 9
imp 267 9
all 268
imp 269 9
imp 126 270
imp 271 9
imp 121 272
imp 273 9
* 2 106
s 275
+ 276 3
= 277 106
imp 278 9
all 279
imp 280 9
= 39 0
imp 281 282
+ 106 3
= 284 275
imp 285 9
all 286
imp 287 9
v n10
+ 289 32
* 2 289
= 290 291
v n15
* 2 293
= 24 294
imp 295 9
all 296
imp 297 9
imp 298 68
all 299
all 300
v n13
* 2 302
s 303
* 304 5
s 305
= 141 306
imp 307 9
all 308
imp 309 9
* 3 306
+ 311 119
= 13 312
imp 313 9
all 314
imp 315 9
imp 316 9
imp 310 317
imp 318 9
imp 319 9
imp 301 320
imp 321 9
imp 322 9
imp 22 323
imp 324 9
imp 325 9
all 326
imp 327 9
imp 328 9
all 329
imp 330 9
= 24 293
imp 332 9
all 333
imp 334 9
imp 335 68
all 336
all 337
s 302
* 339 5
s 340
= 179 341
imp 342 9
all 343
imp 344 9
* 3 341
+ 346 39
= 13 347
imp 348 9
all 349
imp 350 9
imp 351 9
imp 345 352
imp 353 9
imp 354 9
imp 338 355
imp 356 9
imp 357 9
imp 22 358
imp 359 9
imp 360 9
all 361
imp 362 9
imp 363 9
all 364
imp 365 9
* 243 109
= 367 13
imp 368 9
imp 242 369
imp 370 9
imp 371 9
imp 366 372
imp 373 9
imp 374 9
imp 331 375
imp 376 9
imp 377 9
imp 292 378
imp 379 9
imp 380 9
all 381
imp 382 9
imp 383 9
all 384
imp 385 9
imp 386 9
all 387
imp 388 9
imp 389 9
all 390
imp 391 9
imp 288 392
imp 393 9
imp 283 394
imp 395 9
* 2 110
s 397
+ 398 3
= 399 110
imp 400 9
all 401
imp 402 9
= 32 0
imp 403 404
+ 110 3
= 406 397
imp 407 9
all 408
imp 409 9
s 127
+ 411 32
* 2 411
= 412 413
s 131
* 2 415
= 24 416
imp 417 9
all 418
imp 419 9
imp 420 68
all 421
all 422
* 2 180
s 424
* 425 5
s 426
= 141 427
imp 428 9
all 429
imp 430 9
* 3 427
+ 432 119
= 13 433
imp 434 9
all 435
imp 436 9
imp 437 9
imp 431 438
imp 439 9
imp 440 9
imp 423 441
imp 442 9
imp 443 9
imp 22 444
imp 445 9
imp 446 9
all 447
imp 448 9
imp 449 9
all 450
imp 451 9
= 24 415
imp 453 9
all 454
imp 455 9
imp 456 68
all 457
all 458
s 180
* 460 5
s 461
= 179 462
imp 463 9
all 464
imp 465 9
* 3 462
+ 467 39
= 13 468
imp 469 9
all 470
imp 471 9
imp 472 9
imp 466 473
imp 474 9
imp 475 9
imp 459 476
imp 477 9
imp 478 9
imp 22 479
imp 480 9
imp 481 9
all 482
imp 483 9
imp 484 9
all 485
imp 486 9
* 243 106
= 488 13
imp 489 9
imp 242 490
imp 491 9
imp 492 9
imp 487 493
imp 494 9
imp 495 9
imp 452 496
imp 497 9
imp 498 9
imp 414 499
imp 500 9
imp 501 9
all 502
imp 503 9
imp 504 9
all 505
imp 506 9
imp 507 9
all 508
imp 509 9
imp 510 9
all 511
imp 512 9
imp 410 513
imp 514 9
imp 405 515
imp 516 9
* 2 107
s 518
+ 519 3
= 520 107
imp 521 9
all 522
imp 523 9
= 13 0
imp 524 525
+ 107 3
= 527 518
imp 528 9
all 529
imp 530 9
s 289
+ 532 32
* 2 532
= 533 534
s 293
* 2 536
= 24 537
imp 538 9
all 539
imp 540 9
imp 541 68
all 542
all 543
* 2 339
s 545
* 546 5
s 547
= 141 548
imp 549 9
all 550
imp 551 9
* 3 548
+ 553 119
= 13 554
imp 555 9
all 556
imp 557 9
imp 558 9
imp 552 559
imp 560 9
imp 561 9
imp 544 562
imp 563 9
imp 564 9
imp 22 565
imp 566 9
imp 567 9
all 568
imp 569 9
imp 570 9
all 571
imp 572 9
= 24 536
imp 574 9
all 575
imp 576 9
imp 577 68
all 578
all 579
s 339
* 581 5
s 582
= 179 583
imp 584 9
all 585
imp 586 9
* 3 583
+ 588 39
= 13 589
imp 590 9
all 591
imp 592 9
imp 593 9
imp 587 594
imp 595 9
imp 596 9
imp 580 597
imp 598 9
imp 599 9
imp 22 600
imp 601 9
imp 602 9
all 603
imp 604 9
imp 605 9
all 606
imp 607 9
* 243 25
= 609 13
imp 610 9
imp 242 611
imp 612 9
imp 613 9
imp 608 614
imp 615 9
imp 616 9
imp 573 617
imp 618 9
imp 619 9
imp 535 620
imp 621 9
imp 622 9
all 623
imp 624 9
imp 625 9
all 626
imp 627 9
imp 628 9
all 629
imp 630 9
imp 631 9
all 632
imp 633 9
imp 531 634
imp 635 9
imp 526 636
imp 637 9
* 107 5
= 639 119
* 215 3
= 641 39
* 119 13
* 275 643
s 110
* 397 645
* 646 243
+ 644 647
* 32 39
* 110 649
+ 648 650
* 518 649
* 110 643
+ 652 653
= 651 654
imp 642 655
imp 640 656
imp 638 657
imp 517 658
imp 396 659
imp 274 660
imp 111 661
all 662
all 663
all 664
all 665
all 666
all 667
all 668
all 669
all 670
* 30 3
+ 672 672
s 30
* 673 674
* 2 30
* 676 674
* 677 3
= 675 678
all 679
all 680
imp 681 9
imp 671 682
imp 683 9
imp 684 9
imp 105 685
imp 686 9"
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
= 8 0
imp 216 191
all 217
all 218
* 17 193
* 5 193
= 220 221
imp 222 37
imp 117 223
all 224
all 225
all 226
all 223
all 228
all 229
s 51
+ 231 1
* 51 5
s 233
= 232 234
imp 235 89
all 236
imp 237 89
* 1 234
+ 239 51
= 17 240
imp 241 89
all 242
imp 243 89
imp 244 89
imp 238 245
imp 246 89
= 169 0
imp 248 89
all 249
imp 250 89
* 168 112
s 252
= 7 253
imp 254 89
all 255
imp 256 89
* 1 253
+ 258 5
= 127 259
imp 260 89
all 261
imp 262 89
imp 263 89
imp 257 264
imp 265 89
* 168 5
s 267
+ 268 1
s 168
* 270 112
s 271
= 269 272
imp 273 89
all 274
imp 275 89
* 1 272
+ 277 267
= 127 278
imp 279 89
all 280
imp 281 89
imp 282 89
imp 276 283
imp 284 89
imp 266 285
imp 251 286
all 287
all 288
imp 247 89
imp 289 290
imp 291 89
imp 292 89
imp 247 293
imp 294 89
imp 295 89
all 296
imp 297 89
imp 298 89
all 299
imp 300 89
+ 51 1
= 302 6
imp 303 89
all 304
imp 305 89
all 306
= 302 17
imp 308 89
all 309
imp 310 89
= 302 5
imp 312 89
all 313
imp 314 89
= 302 69
imp 316 89
all 317
imp 318 89
imp 315 319
imp 311 320
all 321
all 322
* 112 1
= 324 17
imp 325 89
all 326
imp 327 89
= 324 69
imp 329 89
all 330
imp 331 89
imp 328 332
all 333
all 334
all 335
imp 173 108
all 337
all 338
= 25 69
imp 340 89
all 341
imp 342 89
imp 315 343
all 344
all 345
= 8 112
imp 347 89
all 348
imp 349 89
= 59 17
imp 351 89
all 352
imp 353 89
imp 350 354
imp 315 355
all 356
imp 121 89
imp 357 358
imp 359 89
imp 360 89
imp 315 361
imp 362 89
imp 363 89
all 364
imp 365 89
all 366
all 367
s 112
= 7 369
imp 370 89
all 371
imp 372 89
* 369 1
+ 374 5
= 375 17
imp 376 89
all 377
imp 378 89
imp 379 89
imp 373 380
imp 381 89
imp 382 89
all 383
imp 384 89
all 385
all 386
* 253 1
+ 388 5
= 389 127
imp 390 89
all 391
imp 392 89
imp 393 89
imp 257 394
imp 395 89
imp 396 266
all 397
all 398
all 399
all 400
imp 266 89
all 402
imp 403 89
all 404
all 405
all 406
imp 315 197
all 408
* 5 5
* 5 410
s 411
= 58 412
imp 413 89
all 414
imp 415 89
imp 315 416
all 417
* 112 17
* 419 59
* 148 70
= 420 421
all 422
all 423
all 424
all 425
= 302 127
imp 427 89
all 428
imp 429 89
= 8 127
imp 431 89
all 432
imp 433 89
v n5
= 59 435
imp 436 89
all 437
imp 438 89
imp 434 439
imp 315 440
all 441
= 25 112
imp 443 89
all 444
imp 445 89
= 7 17
imp 447 89
all 448
imp 449 89
* 168 435
s 451
* 452 5
* 369 435
s 454
* 455 1
s 456
= 453 457
imp 458 89
all 459
imp 460 89
imp 461 89
all 462
imp 463 89
imp 450 464
imp 446 465
imp 442 466
imp 430 467
all 468
all 469
all 470
all 471
s 70
* 5 473
+ 474 1
* 17 475
s 476
s 69
* 478 473
= 477 479
all 480
all 481
all 482
= 59 112
imp 484 89
all 485
imp 486 89
imp 204 487
imp 315 488
all 489
= 7 112
imp 491 89
all 492
imp 493 89
* 6 127
s 495
* 496 1
* 369 127
s 498
* 499 17
s 500
= 497 501
imp 502 89
all 503
imp 504 89
imp 494 505
all 506
imp 507 89
all 508
imp 509 89
imp 490 510
imp 311 511
all 512
all 513
s 374
+ 419 5
* 515 516
+ 17 517
* 1 516
+ 519 17
* 520 369
+ 521 5
= 518 522
all 523
all 524
all 525
all 526
= 169 499
imp 528 89
all 529
imp 530 89
* 1 499
+ 532 17
= 435 533
imp 534 89
all 535
imp 536 89
imp 537 89
imp 531 538
imp 539 89
* 499 1
= 541 5
imp 542 89
all 543
imp 544 89
+ 435 5
= 546 533
imp 547 89
all 548
imp 549 89
imp 550 89
imp 531 551
imp 552 89
imp 545 553
imp 540 554
all 555
all 556
all 557
all 558
all 559
= 302 112
imp 561 89
all 562
imp 563 89
= 59 127
imp 565 89
all 566
imp 567 89
imp 350 568
imp 315 569
all 570
= 5 533
imp 572 89
all 573
imp 574 89
imp 575 89
imp 531 576
imp 577 89
= 169 435
imp 579 89
all 580
imp 581 89
v n6
* 168 583
s 584
= 7 585
imp 586 89
all 587
imp 588 89
v n7
* 1 585
+ 591 5
= 590 592
imp 593 89
all 594
imp 595 89
imp 596 89
imp 589 597
imp 598 89
= 112 592
imp 600 89
all 601
imp 602 89
imp 603 89
imp 589 604
imp 605 89
imp 599 606
imp 582 607
all 608
all 609
imp 610 89
imp 578 611
imp 612 89
imp 613 89
all 614
imp 615 89
imp 350 616
imp 571 617
imp 564 618
all 619
all 620
all 621
all 622
imp 266 434
all 624
all 625
all 626
all 627
imp 200 450
all 629
all 630
s 127
+ 632 1
s 435
= 633 634
imp 635 89
all 636
imp 637 89
* 632 5
+ 639 112
= 640 435
* 632 1
+ 642 17
= 643 435
imp 644 204
imp 641 645
imp 638 646
all 647
all 648
all 649
all 650
all 651
all 652
= 169 369
imp 654 89
all 655
imp 656 89
+ 374 17
= 658 127
imp 659 89
all 660
imp 661 89
imp 662 89
imp 657 663
imp 664 89
= 375 127
imp 666 89
all 667
imp 668 89
imp 669 89
imp 373 670
imp 671 89
imp 672 104
imp 665 673
all 674
all 675
all 676
all 677
imp 266 396
all 679
all 680
all 681
all 682
= 7 499
imp 684 89
all 685
imp 686 89
+ 532 5
= 435 688
imp 689 89
all 690
imp 691 89
imp 692 89
imp 687 693
imp 694 89
imp 695 104
imp 540 696
all 697
all 698
all 699
all 700
all 701
= 128 5
imp 703 89
all 704
imp 705 89
* 168 127
s 707
= 7 708
imp 709 89
all 710
imp 711 89
* 1 708
+ 713 5
= 112 714
imp 715 89
all 716
imp 717 89
imp 718 89
imp 712 719
imp 720 89
imp 599 721
imp 582 722
all 723
all 724
imp 725 89
all 726
imp 727 89
imp 706 728
imp 357 729
imp 315 730
all 731
all 732
all 733
all 734
+ 369 1
s 639
= 736 737
imp 738 89
all 739
imp 740 89
* 1 737
+ 742 112
= 17 743
imp 744 89
all 745
imp 746 89
imp 747 89
imp 741 748
imp 749 89
= 169 583
imp 751 89
all 752
imp 753 89
* 168 590
s 755
= 7 756
imp 757 89
all 758
imp 759 89
v n8
* 1 756
+ 762 5
= 761 763
imp 764 89
all 765
imp 766 89
imp 767 89
imp 760 768
imp 769 89
imp 770 266
imp 754 771
all 772
all 773
imp 774 89
imp 750 775
imp 776 89
imp 777 89
all 778
imp 779 89
imp 780 89
all 781
imp 782 89
all 783
all 784
all 785
all 786
* 168 761
s 788
= 7 789
imp 790 89
all 791
imp 792 89
v n9
* 1 789
+ 795 5
= 794 796
imp 797 89
all 798
imp 799 89
imp 800 89
imp 793 801
imp 802 89
imp 803 599
imp 582 804
all 805
all 806
= 169 112
imp 808 89
all 809
imp 810 89
= 435 714
imp 812 89
all 813
imp 814 89
imp 815 89
imp 712 816
imp 817 89
imp 818 599
imp 811 819
imp 807 820
all 821
all 822
all 823
all 824
all 825
all 826
all 827
imp 754 286
all 829
all 830
imp 750 89
imp 831 832
imp 833 89
imp 834 89
imp 247 835
imp 836 89
imp 837 89
all 838
imp 839 89
imp 840 89
all 841
imp 842 89
s 583
= 169 844
imp 845 89
all 846
imp 847 89
imp 848 286
all 849
all 850
* 632 112
s 852
+ 853 1
s 632
* 855 5
s 856
= 854 857
imp 858 89
all 859
imp 860 89
* 1 857
+ 862 852
= 17 863
imp 864 89
all 865
imp 866 89
imp 867 89
imp 861 868
imp 869 89
imp 870 89
imp 851 871
imp 872 89
imp 873 89
imp 247 874
imp 875 89
imp 876 89
all 877
imp 878 89
imp 879 89
all 880
imp 881 89
imp 843 882
all 883
all 884
imp 843 89
all 886
imp 887 89
all 888
= 0 0
imp 186 890
+ 127 112
= 892 435
v n10
= 169 894
imp 895 89
all 896
imp 897 89
imp 898 286
all 899
all 900
+ 634 1
s 761
* 903 5
s 904
= 902 905
imp 906 89
all 907
imp 908 89
* 1 905
+ 910 435
= 17 911
imp 912 89
all 913
imp 914 89
imp 915 89
imp 909 916
imp 917 89
imp 918 89
imp 901 919
imp 920 89
imp 921 89
imp 247 922
imp 923 89
imp 924 89
all 925
imp 926 89
imp 927 89
all 928
imp 929 89
= 169 794
imp 931 89
all 932
imp 933 89
imp 934 286
all 935
all 936
s 590
* 938 5
s 939
= 633 940
imp 941 89
all 942
imp 943 89
* 1 940
+ 945 127
= 17 946
imp 947 89
all 948
imp 949 89
imp 950 89
imp 944 951
imp 952 89
imp 953 89
imp 937 954
imp 955 89
imp 956 89
imp 247 957
imp 958 89
imp 959 89
all 960
imp 961 89
imp 962 89
all 963
imp 964 89
= 169 761
imp 966 89
all 967
imp 968 89
imp 969 286
all 970
all 971
* 844 5
s 973
= 736 974
imp 975 89
all 976
imp 977 89
* 1 974
+ 979 112
= 17 980
imp 981 89
all 982
imp 983 89
imp 984 89
imp 978 985
imp 986 89
imp 987 89
imp 972 988
imp 989 89
imp 990 89
imp 247 991
imp 992 89
imp 993 89
all 994
imp 995 89
imp 996 89
all 997
imp 998 89
* 59 0
= 1000 17
imp 1001 89
imp 999 1002
imp 1003 89
imp 1004 89
imp 965 1005
imp 1006 89
imp 1007 89
imp 930 1008
imp 1009 89
imp 1010 89
imp 893 1011
imp 1012 89
imp 1013 89
all 1014
imp 1015 89
imp 1016 89
all 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
imp 1022 89
all 1023
imp 1024 89
imp 204 1025
imp 1026 89
imp 891 1027
imp 1028 89
imp 186 1029
all 1030
all 1031
+ 435 112
= 1033 583
v n11
= 169 1035
imp 1036 89
all 1037
imp 1038 89
imp 1039 286
all 1040
all 1041
s 794
* 1043 5
s 1044
= 902 1045
imp 1046 89
all 1047
imp 1048 89
* 1 1045
+ 1050 435
= 17 1051
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
imp 1049 1056
imp 1057 89
imp 1058 89
imp 1042 1059
imp 1060 89
imp 1061 89
imp 247 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
= 633 905
imp 1071 89
all 1072
imp 1073 89
+ 910 127
= 17 1075
imp 1076 89
all 1077
imp 1078 89
imp 1079 89
imp 1074 1080
imp 1081 89
imp 1082 89
imp 901 1083
imp 1084 89
imp 1085 89
imp 247 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
all 1092
imp 1093 89
* 59 127
= 1095 17
+ 938 1
= 1097 583
imp 1098 89
all 1099
imp 1100 89
= 127 0
imp 1101 1102
+ 583 1
= 1104 590
imp 1105 89
all 1106
imp 1107 89
+ 794 112
= 1109 894
v n15
= 169 1111
imp 1112 89
all 1113
imp 1114 89
imp 1115 286
all 1116
all 1117
v n13
s 1119
* 1120 5
s 1121
= 902 1122
imp 1123 89
all 1124
imp 1125 89
* 1 1122
+ 1127 435
= 17 1128
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
imp 1126 1133
imp 1134 89
imp 1135 89
imp 1118 1136
imp 1137 89
imp 1138 89
imp 247 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
v n14
= 169 1148
imp 1149 89
all 1150
imp 1151 89
imp 1152 286
all 1153
all 1154
v n12
s 1156
* 1157 5
s 1158
= 633 1159
imp 1160 89
all 1161
imp 1162 89
* 1 1159
+ 1164 127
= 17 1165
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
imp 1163 1170
imp 1171 89
imp 1172 89
imp 1155 1173
imp 1174 89
imp 1175 89
imp 247 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
* 59 761
= 1185 17
imp 1186 89
imp 999 1187
imp 1188 89
imp 1189 89
imp 1184 1190
imp 1191 89
imp 1192 89
imp 1147 1193
imp 1194 89
imp 1195 89
imp 1110 1196
imp 1197 89
imp 1198 89
all 1199
imp 1200 89
imp 1201 89
all 1202
imp 1203 89
imp 1204 89
all 1205
imp 1206 89
imp 1207 89
all 1208
imp 1209 89
imp 1108 1210
imp 1211 89
imp 1103 1212
imp 1213 89
imp 1096 1214
imp 999 1215
imp 1094 1216
imp 1070 1217
imp 1034 1218
all 1219
all 1220
all 1221
all 1222
all 1223
all 1224
all 1225
= 7 0
imp 1227 89
all 1228
imp 1229 89
= 51 0
imp 1230 1231
+ 0 112
= 1233 127
= 902 940
imp 1235 89
all 1236
imp 1237 89
+ 945 435
= 17 1239
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
imp 1238 1244
imp 1245 89
imp 1246 89
imp 937 1247
imp 1248 89
imp 1249 89
imp 247 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
= 633 234
imp 1259 89
all 1260
imp 1261 89
+ 239 127
= 17 1263
imp 1264 89
all 1265
imp 1266 89
imp 1267 89
imp 1262 1268
imp 1269 89
imp 1270 89
imp 289 1271
imp 1272 89
imp 1273 89
imp 247 1274
imp 1275 89
imp 1276 89
all 1277
imp 1278 89
imp 1279 89
all 1280
imp 1281 89
* 59 51
= 1283 17
imp 1284 89
imp 999 1285
imp 1286 89
imp 1287 89
imp 1282 1288
imp 1289 89
imp 1290 89
imp 1258 1291
imp 1292 89
imp 1293 89
imp 1234 1294
imp 1295 89
imp 1296 89
all 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
all 1306
imp 1307 89
imp 97 1308
imp 1309 89
imp 1232 1310
imp 1311 89
all 1312
imp 186 89
imp 1314 204
all 1315
all 1316
= 736 234
imp 1318 89
all 1319
imp 1320 89
+ 239 112
= 17 1322
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
imp 1321 1327
imp 1328 89
imp 1329 89
imp 289 1330
imp 1331 89
imp 1332 89
imp 247 1333
imp 1334 89
imp 1335 89
all 1336
imp 1337 89
imp 1338 89
all 1339
imp 1340 89
= 1 51
imp 1341 1342
all 1343
= 736 857
imp 1345 89
all 1346
imp 1347 89
+ 862 112
= 17 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
imp 1348 1354
imp 1355 89
imp 1356 89
imp 851 1357
imp 1358 89
imp 1359 89
imp 247 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
= 169 590
imp 1369 89
all 1370
imp 1371 89
imp 1372 286
all 1373
all 1374
* 634 5
s 1376
= 736 1377
imp 1378 89
all 1379
imp 1380 89
* 1 1377
+ 1382 112
= 17 1383
imp 1384 89
all 1385
imp 1386 89
imp 1387 89
imp 1381 1388
imp 1389 89
imp 1390 89
imp 1375 1391
imp 1392 89
imp 1393 89
imp 247 1394
imp 1395 89
imp 1396 89
all 1397
imp 1398 89
imp 1399 89
all 1400
imp 1401 89
* 168 1
= 5 1403
imp 1404 89
imp 1402 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
imp 1368 1410
all 1411
all 1412
= 633 1377
imp 1414 89
all 1415
imp 1416 89
+ 1382 127
= 17 1418
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
imp 1417 1423
imp 1424 89
imp 1425 89
imp 1375 1426
imp 1427 89
imp 1428 89
imp 247 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
imp 1402 104
imp 1437 1438
all 1439
all 1440
all 1441
imp 999 1096
imp 1094 1443
imp 1070 1444
imp 1034 1445
imp 1214 1446
all 1447
all 1448
all 1449
all 1450
all 1451
all 1452
all 1453
+ 369 17
= 1455 127
= 902 127
imp 1457 89
all 1458
imp 1459 89
= 5 0
imp 1460 1461
= 128 435
imp 1463 89
all 1464
imp 1465 89
+ 590 112
= 1467 761
= 169 1119
imp 1469 89
all 1470
imp 1471 89
imp 1472 286
all 1473
all 1474
s 1035
* 1476 5
s 1477
= 902 1478
imp 1479 89
all 1480
imp 1481 89
* 1 1478
+ 1483 435
= 17 1484
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
imp 1482 1489
imp 1490 89
imp 1491 89
imp 1475 1492
imp 1493 89
imp 1494 89
imp 247 1495
imp 1496 89
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
= 169 1156
imp 1504 89
all 1505
imp 1506 89
imp 1507 286
all 1508
all 1509
s 894
* 1511 5
s 1512
= 633 1513
imp 1514 89
all 1515
imp 1516 89
* 1 1513
+ 1518 127
= 17 1519
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
imp 1517 1524
imp 1525 89
imp 1526 89
imp 1510 1527
imp 1528 89
imp 1529 89
imp 247 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
* 59 435
= 1539 17
imp 1540 89
imp 999 1541
imp 1542 89
imp 1543 89
imp 1538 1544
imp 1545 89
imp 1546 89
imp 1503 1547
imp 1548 89
imp 1549 89
imp 1468 1550
imp 1551 89
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
all 1556
imp 1557 89
imp 1558 89
all 1559
imp 1560 89
imp 1561 89
all 1562
imp 1563 89
imp 1466 1564
imp 1565 89
imp 1462 1566
imp 1567 89
= 902 632
imp 1569 89
all 1570
imp 1571 89
imp 1572 191
= 633 435
imp 1574 89
all 1575
imp 1576 89
+ 938 112
= 1578 761
= 169 1157
imp 1580 89
all 1581
imp 1582 89
imp 1583 286
all 1584
all 1585
s 1511
* 1587 5
s 1588
= 633 1589
imp 1590 89
all 1591
imp 1592 89
* 1 1589
+ 1594 127
= 17 1595
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
imp 1593 1600
imp 1601 89
imp 1602 89
imp 1586 1603
imp 1604 89
imp 1605 89
imp 247 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
all 1612
imp 1613 89
imp 1096 89
imp 999 1615
imp 1616 89
imp 1617 89
imp 1614 1618
imp 1619 89
imp 1620 89
imp 1503 1621
imp 1622 89
imp 1623 89
imp 1579 1624
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
imp 1577 1638
imp 1639 89
imp 1573 1640
imp 1641 89
s 634
+ 1643 1
= 1644 632
imp 1645 89
all 1646
imp 1647 89
imp 1648 216
= 1578 903
= 169 1120
imp 1651 89
all 1652
imp 1653 89
imp 1654 286
all 1655
all 1656
s 1476
* 1658 5
s 1659
= 902 1660
imp 1661 89
all 1662
imp 1663 89
* 1 1660
+ 1665 435
= 17 1666
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
imp 1664 1671
imp 1672 89
imp 1673 89
imp 1657 1674
imp 1675 89
imp 1676 89
imp 247 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
+ 435 127
* 59 1686
= 1687 17
imp 1688 89
imp 999 1689
imp 1690 89
imp 1691 89
imp 1614 1692
imp 1693 89
imp 1694 89
imp 1685 1695
imp 1696 89
imp 1697 89
imp 1650 1698
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
all 1707
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
imp 638 1712
imp 1713 89
imp 1649 1714
imp 1715 89
imp 1642 1716
imp 1568 1717
imp 1456 1718
all 1719
all 1720
all 1721
all 1722
all 1723
imp 843 315
all 1725
all 1726
= 736 17
imp 1728 89
all 1729
imp 1730 89
imp 1731 191
imp 1094 1618
imp 1733 89
imp 1734 89
imp 1070 1735
imp 1736 89
imp 1737 89
imp 1034 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
all 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
all 1750
imp 1751 89
imp 446 1752
imp 1753 89
imp 1732 1754
imp 1755 89
imp 1756 191
imp 1731 1757
all 1758
all 1759
all 1760
= 633 112
imp 1762 89
all 1763
imp 1764 89
imp 1765 1461
= 113 127
imp 1767 89
all 1768
imp 1769 89
+ 583 112
= 1771 590
= 902 1513
imp 1773 89
all 1774
imp 1775 89
+ 1518 435
= 17 1777
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
imp 1776 1782
imp 1783 89
imp 1784 89
imp 1510 1785
imp 1786 89
imp 1787 89
imp 247 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
= 633 1045
imp 1797 89
all 1798
imp 1799 89
+ 1050 127
= 17 1801
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
imp 1800 1806
imp 1807 89
imp 1808 89
imp 1042 1809
imp 1810 89
imp 1811 89
imp 247 1812
imp 1813 89
imp 1814 89
all 1815
imp 1816 89
imp 1817 89
all 1818
imp 1819 89
imp 1820 1544
imp 1821 89
imp 1822 89
imp 1796 1823
imp 1824 89
imp 1825 89
imp 1772 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
all 1835
imp 1836 89
imp 1837 89
all 1838
imp 1839 89
imp 1770 1840
imp 1841 89
imp 1766 1842
imp 1843 89
imp 1765 191
imp 1820 1618
imp 1846 89
imp 1847 89
imp 1796 1848
imp 1849 89
imp 1850 89
imp 1772 1851
imp 1852 89
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
imp 1862 89
all 1863
imp 1864 89
imp 1770 1865
imp 1866 89
imp 1845 1867
imp 1868 89
imp 1869 104
imp 1844 1870
all 1871
all 1872
all 1873
all 1874
imp 180 1231
= 892 127
imp 965 1288
imp 1878 89
imp 1879 89
imp 1258 1880
imp 1881 89
imp 1882 89
imp 1877 1883
imp 1884 89
imp 1885 89
all 1886
imp 1887 89
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
imp 92 1897
imp 1898 89
imp 1876 1899
imp 1900 89
all 1901
= 633 369
imp 1903 89
all 1904
imp 1905 89
imp 1906 191
= 736 127
imp 1908 89
all 1909
imp 1910 89
+ 844 112
= 1912 590
= 169 1476
imp 1914 89
all 1915
imp 1916 89
imp 1917 286
all 1918
all 1919
s 1043
* 1921 5
s 1922
= 633 1923
imp 1924 89
all 1925
imp 1926 89
* 1 1923
+ 1928 127
= 17 1929
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
imp 1927 1934
imp 1935 89
imp 1936 89
imp 1920 1937
imp 1938 89
imp 1939 89
imp 247 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
imp 1948 1618
imp 1949 89
imp 1950 89
imp 1796 1951
imp 1952 89
imp 1953 89
imp 1913 1954
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
imp 1911 1968
imp 1969 89
imp 1907 1970
imp 1971 89
+ 855 1
= 1973 369
imp 1974 89
all 1975
imp 1976 89
imp 1977 216
= 736 632
imp 1979 89
all 1980
imp 1981 89
= 1912 938
= 902 1589
imp 1984 89
all 1985
imp 1986 89
+ 1594 435
= 17 1988
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
imp 1987 1993
imp 1994 89
imp 1995 89
imp 1586 1996
imp 1997 89
imp 1998 89
imp 247 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
imp 1948 1692
imp 2008 89
imp 2009 89
imp 2007 2010
imp 2011 89
imp 2012 89
imp 1983 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
imp 2021 89
all 2022
imp 2023 89
imp 2024 89
all 2025
imp 2026 89
imp 1982 2027
imp 2028 89
imp 1978 2029
imp 2030 89
imp 1972 2031
imp 1844 2032
all 2033
all 2034
all 2035
all 2036
imp 1756 89
all 2038
imp 2039 89
all 2040
all 2041
= 17 0
imp 1648 2043
* 59 583
= 2045 17
imp 2046 89
imp 999 2047
imp 2048 89
imp 2049 89
imp 1614 2050
imp 2051 89
imp 2052 89
imp 1685 2053
imp 2054 89
imp 2055 89
imp 1650 2056
imp 2057 89
imp 2058 89
all 2059
imp 2060 89
imp 2061 89
all 2062
imp 2063 89
imp 2064 89
all 2065
imp 2066 89
imp 2067 89
all 2068
imp 2069 89
imp 638 2070
imp 2071 89
imp 2044 2072
imp 2073 89
= 17 8
imp 1642 2075
imp 1568 2076
imp 2074 2077
all 2078
all 2079
all 2080
all 2081
all 2082
= 18 112
= 633 17
imp 2085 89
all 2086
imp 2087 89
imp 2088 191
= 25 127
imp 2090 89
all 2091
imp 2092 89
= 1033 590
imp 1796 1735
imp 2095 89
imp 2096 89
imp 2094 2097
imp 2098 89
imp 2099 89
all 2100
imp 2101 89
imp 2102 89
all 2103
imp 2104 89
imp 2105 89
all 2106
imp 2107 89
imp 2108 89
all 2109
imp 2110 89
imp 2093 2111
imp 2112 89
imp 2089 2113
imp 2114 89
imp 1869 2115
imp 2084 2116
all 2117
all 2118
all 2119
all 2120
* 231 112
s 2122
s 2123
+ 2124 1
= 2125 369
imp 2126 89
all 2127
imp 2128 89
imp 2129 1461
= 736 2123
imp 2131 89
all 2132
imp 2133 89
* 231 583
s 2135
= 1912 2136
* 231 1035
s 2138
= 169 2139
imp 2140 89
all 2141
imp 2142 89
imp 2143 286
all 2144
all 2145
* 231 794
s 2147
s 2148
* 2149 5
s 2150
= 902 2151
imp 2152 89
all 2153
imp 2154 89
* 1 2151
+ 2156 435
= 17 2157
imp 2158 89
all 2159
imp 2160 89
imp 2161 89
imp 2155 2162
imp 2163 89
imp 2164 89
imp 2146 2165
imp 2166 89
imp 2167 89
imp 247 2168
imp 2169 89
imp 2170 89
all 2171
imp 2172 89
imp 2173 89
all 2174
imp 2175 89
imp 1948 1544
imp 2177 89
imp 2178 89
imp 2176 2179
imp 2180 89
imp 2181 89
imp 2137 2182
imp 2183 89
imp 2184 89
all 2185
imp 2186 89
imp 2187 89
all 2188
imp 2189 89
imp 2190 89
all 2191
imp 2192 89
imp 2193 89
all 2194
imp 2195 89
imp 2134 2196
imp 2197 89
imp 2130 2198
imp 2199 89
+ 112 51
* 231 2201
s 2202
+ 2203 1
= 2204 2201
imp 2205 89
all 2206
imp 2207 89
imp 2208 191
+ 2201 1
= 2210 2202
imp 2211 89
all 2212
imp 2213 89
+ 583 51
+ 2215 112
* 231 2215
= 2216 2217
+ 1035 51
* 231 2219
= 169 2220
imp 2221 89
all 2222
imp 2223 89
imp 2224 286
all 2225
all 2226
+ 794 51
* 231 2228
s 2229
* 2230 5
s 2231
= 902 2232
imp 2233 89
all 2234
imp 2235 89
* 1 2232
+ 2237 435
= 17 2238
imp 2239 89
all 2240
imp 2241 89
imp 2242 89
imp 2236 2243
imp 2244 89
imp 2245 89
imp 2227 2246
imp 2247 89
imp 2248 89
imp 247 2249
imp 2250 89
imp 2251 89
all 2252
imp 2253 89
imp 2254 89
all 2255
imp 2256 89
= 169 2219
imp 2258 89
all 2259
imp 2260 89
imp 2261 286
all 2262
all 2263
s 2228
* 2265 5
s 2266
= 633 2267
imp 2268 89
all 2269
imp 2270 89
* 1 2267
+ 2272 127
= 17 2273
imp 2274 89
all 2275
imp 2276 89
imp 2277 89
imp 2271 2278
imp 2279 89
imp 2280 89
imp 2264 2281
imp 2282 89
imp 2283 89
imp 247 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
imp 2289 89
all 2290
imp 2291 89
imp 2292 1618
imp 2293 89
imp 2294 89
imp 2257 2295
imp 2296 89
imp 2297 89
imp 2218 2298
imp 2299 89
imp 2300 89
all 2301
imp 2302 89
imp 2303 89
all 2304
imp 2305 89
imp 2306 89
all 2307
imp 2308 89
imp 2309 89
all 2310
imp 2311 89
imp 2214 2312
imp 2313 89
imp 2209 2314
imp 2315 89
* 231 5
= 1 2317
imp 2316 2318
imp 2200 2319
all 2320
all 2321
all 2322
imp 1977 191
imp 2007 1951
imp 2325 89
imp 2326 89
imp 1983 2327
imp 2328 89
imp 2329 89
all 2330
imp 2331 89
imp 2332 89
all 2333
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
imp 1982 2341
imp 2342 89
imp 2324 2343
imp 2344 89
* 369 5
* 1 168
= 2346 2347
imp 2345 2348
imp 1844 2349
all 2350
all 2351
all 2352
all 2353
imp 2208 1461
imp 2292 1544
imp 2356 89
imp 2357 89
imp 2257 2358
imp 2359 89
imp 2360 89
imp 2218 2361
imp 2362 89
imp 2363 89
all 2364
imp 2365 89
imp 2366 89
all 2367
imp 2368 89
imp 2369 89
all 2370
imp 2371 89
imp 2372 89
all 2373
imp 2374 89
imp 2214 2375
imp 2376 89
imp 2355 2377
imp 2378 89
+ 2123 1
= 2380 112
imp 2381 89
all 2382
imp 2383 89
imp 2384 191
= 113 2122
imp 2386 89
all 2387
imp 2388 89
= 1771 2135
= 169 2138
imp 2391 89
all 2392
imp 2393 89
imp 2394 286
all 2395
all 2396
* 2148 5
s 2398
= 902 2399
imp 2400 89
all 2401
imp 2402 89
* 1 2399
+ 2404 435
= 17 2405
imp 2406 89
all 2407
imp 2408 89
imp 2409 89
imp 2403 2410
imp 2411 89
imp 2412 89
imp 2397 2413
imp 2414 89
imp 2415 89
imp 247 2416
imp 2417 89
imp 2418 89
all 2419
imp 2420 89
imp 2421 89
all 2422
imp 2423 89
imp 2424 1848
imp 2425 89
imp 2426 89
imp 2390 2427
imp 2428 89
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
all 2433
imp 2434 89
imp 2435 89
all 2436
imp 2437 89
imp 2438 89
all 2439
imp 2440 89
imp 2389 2441
imp 2442 89
imp 2385 2443
imp 2444 89
+ 17 51
* 2446 5
* 231 17
+ 2448 51
* 231 2449
* 2450 1
= 2447 2451
imp 2445 2452
imp 2379 2453
all 2454
all 2455
all 2456
* 231 1
* 5 2458
* 231 59
= 2459 2460
all 2461
all 2462
+ 5 112
+ 17 127
= 2464 2465
* 231 127
* 2467 112
* 1 193
+ 2468 2469
* 1 127
+ 2470 2471
* 1 112
+ 2317 2473
* 2467 127
+ 2474 2475
= 2472 2476
* 2467 17
+ 2478 2469
+ 2479 64
* 231 632
* 2481 5
* 1 17
+ 2482 2483
= 2480 2484
imp 2477 2485
imp 2466 2486
all 2487
all 2488
all 2489
all 2490
all 2491
+ 2317 51
* 2493 193
+ 2494 1
+ 2458 51
* 6 2496
+ 2497 5
= 2495 2498
all 2499
all 2500
* 2317 1
s 9
* 9 2503
+ 2502 2504
* 9 5
+ 2505 2506
* 231 2494
* 9 1
+ 2508 2509
* 2317 5
+ 2510 2511
= 2507 2512
all 2513
all 2514
* 231 2496
* 6 2516
* 2317 2517
* 231 9
* 2519 2503
+ 2518 2520
* 231 2493
* 2522 193
* 9 2523
+ 2521 2524
* 231 6
* 2526 2523
* 9 2517
+ 2527 2528
= 2525 2529
all 2530
all 2531
+ 938 583
= 2533 903
* 231 761
s 2535
+ 2536 1
= 2537 761
imp 2538 89
all 2539
imp 2540 89
= 435 0
imp 2541 2542
+ 761 1
= 2544 2535
imp 2545 89
all 2546
imp 2547 89
+ 1035 112
= 2549 2138
v n16
* 231 2551
= 169 2552
imp 2553 89
all 2554
imp 2555 89
imp 2556 286
all 2557
all 2558
* 231 1148
s 2560
* 2561 5
s 2562
= 902 2563
imp 2564 89
all 2565
imp 2566 89
* 1 2563
+ 2568 435
= 17 2569
imp 2570 89
all 2571
imp 2572 89
imp 2573 89
imp 2567 2574
imp 2575 89
imp 2576 89
imp 2559 2577
imp 2578 89
imp 2579 89
imp 247 2580
imp 2581 89
imp 2582 89
all 2583
imp 2584 89
imp 2585 89
all 2586
imp 2587 89
= 169 2551
imp 2589 89
all 2590
imp 2591 89
imp 2592 286
all 2593
all 2594
s 1148
* 2596 5
s 2597
= 633 2598
imp 2599 89
all 2600
imp 2601 89
* 1 2598
+ 2603 127
= 17 2604
imp 2605 89
all 2606
imp 2607 89
imp 2608 89
imp 2602 2609
imp 2610 89
imp 2611 89
imp 2595 2612
imp 2613 89
imp 2614 89
imp 247 2615
imp 2616 89
imp 2617 89
all 2618
imp 2619 89
imp 2620 89
all 2621
imp 2622 89
* 59 794
= 2624 17
imp 2625 89
imp 999 2626
imp 2627 89
imp 2628 89
imp 2623 2629
imp 2630 89
imp 2631 89
imp 2588 2632
imp 2633 89
imp 2634 89
imp 2550 2635
imp 2636 89
imp 2637 89
all 2638
imp 2639 89
imp 2640 89
all 2641
imp 2642 89
imp 2643 89
all 2644
imp 2645 89
imp 2646 89
all 2647
imp 2648 89
imp 2548 2649
imp 2650 89
imp 2543 2651
imp 2652 89
* 231 590
s 2654
+ 2655 1
= 2656 590
imp 2657 89
all 2658
imp 2659 89
imp 2660 1102
+ 590 1
= 2662 2654
imp 2663 89
all 2664
imp 2665 89
+ 894 112
* 231 894
= 2667 2668
* 231 1111
= 169 2670
imp 2671 89
all 2672
imp 2673 89
imp 2674 286
all 2675
all 2676
* 231 1119
s 2678
* 2679 5
s 2680
= 902 2681
imp 2682 89
all 2683
imp 2684 89
* 1 2681
+ 2686 435
= 17 2687
imp 2688 89
all 2689
imp 2690 89
imp 2691 89
imp 2685 2692
imp 2693 89
imp 2694 89
imp 2677 2695
imp 2696 89
imp 2697 89
imp 247 2698
imp 2699 89
imp 2700 89
all 2701
imp 2702 89
imp 2703 89
all 2704
imp 2705 89
= 633 1122
imp 2707 89
all 2708
imp 2709 89
+ 1127 127
= 17 2711
imp 2712 89
all 2713
imp 2714 89
imp 2715 89
imp 2710 2716
imp 2717 89
imp 2718 89
imp 1118 2719
imp 2720 89
imp 2721 89
imp 247 2722
imp 2723 89
imp 2724 89
all 2725
imp 2726 89
imp 2727 89
all 2728
imp 2729 89
imp 2730 1190
imp 2731 89
imp 2732 89
imp 2706 2733
imp 2734 89
imp 2735 89
imp 2669 2736
imp 2737 89
imp 2738 89
all 2739
imp 2740 89
imp 2741 89
all 2742
imp 2743 89
imp 2744 89
all 2745
imp 2746 89
imp 2747 89
all 2748
imp 2749 89
imp 2666 2750
imp 2751 89
imp 2661 2752
imp 2753 89
* 231 903
s 2755
+ 2756 1
= 2757 903
imp 2758 89
all 2759
imp 2760 89
= 112 0
imp 2761 2762
+ 903 1
= 2764 2755
imp 2765 89
all 2766
imp 2767 89
+ 1476 112
* 231 1476
= 2769 2770
s 2551
* 231 2772
= 169 2773
imp 2774 89
all 2775
imp 2776 89
imp 2777 286
all 2778
all 2779
* 231 2596
s 2781
* 2782 5
s 2783
= 902 2784
imp 2785 89
all 2786
imp 2787 89
* 1 2784
+ 2789 435
= 17 2790
imp 2791 89
all 2792
imp 2793 89
imp 2794 89
imp 2788 2795
imp 2796 89
imp 2797 89
imp 2780 2798
imp 2799 89
imp 2800 89
imp 247 2801
imp 2802 89
imp 2803 89
all 2804
imp 2805 89
imp 2806 89
all 2807
imp 2808 89
= 169 2772
imp 2810 89
all 2811
imp 2812 89
imp 2813 286
all 2814
all 2815
s 2596
* 2817 5
s 2818
= 633 2819
imp 2820 89
all 2821
imp 2822 89
* 1 2819
+ 2824 127
= 17 2825
imp 2826 89
all 2827
imp 2828 89
imp 2829 89
imp 2823 2830
imp 2831 89
imp 2832 89
imp 2816 2833
imp 2834 89
imp 2835 89
imp 247 2836
imp 2837 89
imp 2838 89
all 2839
imp 2840 89
imp 2841 89
all 2842
imp 2843 89
* 59 590
= 2845 17
imp 2846 89
imp 999 2847
imp 2848 89
imp 2849 89
imp 2844 2850
imp 2851 89
imp 2852 89
imp 2809 2853
imp 2854 89
imp 2855 89
imp 2771 2856
imp 2857 89
imp 2858 89
all 2859
imp 2860 89
imp 2861 89
all 2862
imp 2863 89
imp 2864 89
all 2865
imp 2866 89
imp 2867 89
all 2868
imp 2869 89
imp 2768 2870
imp 2871 89
imp 2763 2872
imp 2873 89
* 231 938
s 2875
+ 2876 1
= 2877 938
imp 2878 89
all 2879
imp 2880 89
imp 2881 2043
= 1097 2875
imp 2883 89
all 2884
imp 2885 89
+ 1511 112
* 231 1511
= 2887 2888
s 1111
* 231 2890
= 169 2891
imp 2892 89
all 2893
imp 2894 89
imp 2895 286
all 2896
all 2897
* 231 1120
s 2899
* 2900 5
s 2901
= 902 2902
imp 2903 89
all 2904
imp 2905 89
* 1 2902
+ 2907 435
= 17 2908
imp 2909 89
all 2910
imp 2911 89
imp 2912 89
imp 2906 2913
imp 2914 89
imp 2915 89
imp 2898 2916
imp 2917 89
imp 2918 89
imp 247 2919
imp 2920 89
imp 2921 89
all 2922
imp 2923 89
imp 2924 89
all 2925
imp 2926 89
= 169 2890
imp 2928 89
all 2929
imp 2930 89
imp 2931 286
all 2932
all 2933
s 1120
* 2935 5
s 2936
= 633 2937
imp 2938 89
all 2939
imp 2940 89
* 1 2937
+ 2942 127
= 17 2943
imp 2944 89
all 2945
imp 2946 89
imp 2947 89
imp 2941 2948
imp 2949 89
imp 2950 89
imp 2934 2951
imp 2952 89
imp 2953 89
imp 247 2954
imp 2955 89
imp 2956 89
all 2957
imp 2958 89
imp 2959 89
all 2960
imp 2961 89
imp 2962 2050
imp 2963 89
imp 2964 89
imp 2927 2965
imp 2966 89
imp 2967 89
imp 2889 2968
imp 2969 89
imp 2970 89
all 2971
imp 2972 89
imp 2973 89
all 2974
imp 2975 89
imp 2976 89
all 2977
imp 2978 89
imp 2979 89
all 2980
imp 2981 89
imp 2886 2982
imp 2983 89
imp 2882 2984
imp 2985 89
= 939 435
* 844 1
= 2988 127
* 435 17
* 2654 2990
s 903
* 2755 2992
* 2993 59
+ 2991 2994
* 112 127
* 903 2996
+ 2995 2997
* 2875 2996
* 903 2990
+ 2999 3000
= 2998 3001
imp 2989 3002
imp 2987 3003
imp 2986 3004
imp 2874 3005
imp 2754 3006
imp 2653 3007
imp 2534 3008
all 3009
all 3010
all 3011
all 3012
all 3013
all 3014
all 3015
all 3016
all 3017
+ 58 58
s 6
* 3019 3020
* 2526 3020
* 3022 1
= 3021 3023
all 3024
all 3025
imp 3026 89
imp 3018 3027
imp 3028 89
hyp
mp 889 3030 3030
mp 3018 3030 3030
mp 3026 3032 3030
intro 3033
mp 3029 3031 3034
intro 3035
intro 3036
+ 267 267
* 3038 270
= 3039 1
* 1 410
+ 3041 3041
+ 64 3042
+ 64 3043
+ 64 3044
+ 64 3045
+ 64 3046
+ 64 3047
+ 1 3048
+ 1 3049
+ 1 3050
+ 1 3051
* 231 168
* 3053 270
* 3054 5
= 1 3055
= 3055 1
+ 410 410
+ 5 3058
+ 5 3059
+ 5 3060
+ 5 3061
+ 5 3062
+ 5 3063
+ 51 3064
+ 51 3065
+ 51 3066
+ 51 3067
* 3068 1
* 17 17
+ 3070 3070
+ 17 3071
+ 17 3072
+ 17 3073
+ 17 3074
+ 17 3075
+ 17 3076
+ 51 3077
+ 51 3078
+ 51 3079
+ 51 3080
* 3081 5
= 3082 1
* 3067 1
+ 55 3084
* 3080 5
+ 233 3086
= 3087 1
+ 1 3084
+ 5 3086
= 3090 8
= 3086 1
* 3066 1
+ 55 3093
* 3079 5
+ 233 3095
= 3096 1
+ 1 3093
+ 5 3095
= 3099 8
= 3095 1
* 3065 1
+ 55 3102
* 3078 5
+ 233 3104
= 3105 1
+ 1 3102
+ 5 3104
= 3108 8
= 3104 1
* 3064 1
+ 55 3111
* 3077 5
+ 233 3113
= 3114 1
+ 1 3111
+ 5 3113
= 3117 8
= 3113 1
* 3063 1
+ 59 3120
* 3076 5
+ 69 3122
= 3123 1
+ 64 3120
* 5 17
+ 3126 3122
+ 3126 1
= 3127 3128
= 3122 1
* 3062 1
+ 59 3131
* 3075 5
+ 69 3133
= 3134 1
+ 64 3131
+ 3126 3133
= 3137 3128
= 3133 1
* 3061 1
+ 59 3140
* 3074 5
+ 69 3142
= 3143 1
+ 64 3140
+ 3126 3142
= 3146 3128
= 3142 1
* 3060 1
+ 59 3149
* 3073 5
+ 69 3151
= 3152 1
+ 64 3149
+ 3126 3151
= 3155 3128
= 3151 1
* 3059 1
+ 59 3158
* 3072 5
+ 69 3160
= 3161 1
+ 64 3158
+ 3126 3160
= 3164 3128
= 3160 1
* 3058 1
+ 59 3167
* 3071 5
+ 69 3169
= 3170 1
+ 64 3167
+ 3126 3169
= 3173 3128
= 3169 1
* 410 1
+ 3176 3176
* 3070 5
+ 3178 3178
= 3179 1
+ 3041 3176
* 5 3070
+ 3182 3178
+ 3182 1
= 3183 3184
= 3178 1
* 5 64
* 17 3126
= 3188 1
* 64 5
* 3126 1
* 5 70
= 3191 3192
spec 86 1 3030
spec 85 5 3194
spec 3193 5 3195
* 59 5
* 69 17
= 3198 2483
= 70 2483
spec 66 5 3030
spec 3200 1 3201
refl 3197
law 3203
subst 3199 59 64 3202 3204
= 1 3198
* 148 1
* 112 59
= 3207 3208
all 3209
spec 86 5 3030
spec 3210 1 3211
spec 84 5 3212
subst 3206 3197 3187 3213 3204
subst 3189 3197 3190 3205 3214
subst 3189 3190 3041 3196 3215
* 5 59
* 17 69
= 3218 70
refl 3217
law 3220
subst 3219 59 64 3202 3221
* 3070 1
* 17 70
= 3223 3224
spec 3210 5 3211
spec 3225 1 3226
subst 3186 3217 3187 3222 3227
subst 3186 3187 3041 3216 3228
refl 3181
law 3230
subst 3185 3176 3041 3229 3231
+ 1 3178
= 3179 3233
refl 3177
law 3235
subst 3234 3176 3041 3229 3236
subst 3180 3181 3042 3232 3237
* 3071 1
+ 3223 3223
= 3239 3240
* 112 112
+ 3242 5
* 3243 1
* 3242 1
+ 3245 59
= 3244 3246
all 3247
spec 80 410 3030
spec 3248 410 3249
spec 3241 1 3250
subst 3175 3177 3042 3238 3251
refl 3172
law 3253
subst 3174 3167 3042 3252 3254
+ 1 3169
= 3170 3256
refl 3168
law 3258
subst 3257 59 64 3202 3259
subst 3171 3172 3043 3255 3260
* 3072 1
+ 70 3239
= 3262 3263
* 135 1
+ 324 59
= 3265 3266
all 3267
spec 80 5 3030
spec 3268 3058 3269
spec 3264 1 3270
subst 3166 3168 3043 3261 3271
refl 3163
law 3273
subst 3165 3158 3043 3272 3274
+ 1 3160
= 3161 3276
refl 3159
law 3278
subst 3277 59 64 3202 3279
subst 3162 3163 3044 3275 3280
* 3073 1
+ 70 3262
= 3282 3283
spec 3268 3059 3269
spec 3284 1 3285
subst 3157 3159 3044 3281 3286
refl 3154
law 3288
subst 3156 3149 3044 3287 3289
+ 1 3151
= 3152 3291
refl 3150
law 3293
subst 3292 59 64 3202 3294
subst 3153 3154 3045 3290 3295
* 3074 1
+ 70 3282
= 3297 3298
spec 3268 3060 3269
spec 3299 1 3300
subst 3148 3150 3045 3296 3301
refl 3145
law 3303
subst 3147 3140 3045 3302 3304
+ 1 3142
= 3143 3306
refl 3141
law 3308
subst 3307 59 64 3202 3309
subst 3144 3145 3046 3305 3310
* 3075 1
+ 70 3297
= 3312 3313
spec 3268 3061 3269
spec 3314 1 3315
subst 3139 3141 3046 3311 3316
refl 3136
law 3318
subst 3138 3131 3046 3317 3319
+ 1 3133
= 3134 3321
refl 3132
law 3323
subst 3322 59 64 3202 3324
subst 3135 3136 3047 3320 3325
* 3076 1
+ 70 3312
= 3327 3328
spec 3268 3062 3269
spec 3329 1 3330
subst 3130 3132 3047 3326 3331
refl 3125
law 3333
subst 3129 3120 3047 3332 3334
+ 1 3122
= 3123 3336
refl 3121
law 3338
subst 3337 59 64 3202 3339
subst 3124 3125 3048 3335 3340
* 3077 1
+ 70 3327
= 3342 3343
spec 3268 3063 3269
spec 3344 1 3345
subst 3119 3121 3048 3341 3346
refl 3116
law 3348
subst 3118 3111 3048 3347 3349
+ 1 3113
= 3114 3351
spec 56 1 3030
refl 3112
law 3354
subst 3352 55 1 3353 3355
subst 3115 3116 3049 3350 3356
* 3078 1
+ 55 3342
= 3358 3359
+ 51 5
* 3361 1
+ 55 59
= 3362 3363
all 3364
spec 80 51 3030
spec 3365 3064 3366
spec 3360 1 3367
subst 3110 3112 3049 3357 3368
refl 3107
law 3370
subst 3109 3102 3049 3369 3371
+ 1 3104
= 3105 3373
refl 3103
law 3375
subst 3374 55 1 3353 3376
subst 3106 3107 3050 3372 3377
* 3079 1
+ 55 3358
= 3379 3380
spec 3365 3065 3366
spec 3381 1 3382
subst 3101 3103 3050 3378 3383
refl 3098
law 3385
subst 3100 3093 3050 3384 3386
+ 1 3095
= 3096 3388
refl 3094
law 3390
subst 3389 55 1 3353 3391
subst 3097 3098 3051 3387 3392
* 3080 1
+ 55 3379
= 3394 3395
spec 3365 3066 3366
spec 3396 1 3397
subst 3092 3094 3051 3393 3398
refl 3089
law 3400
subst 3091 3084 3051 3399 3401
+ 1 3086
= 3087 3403
refl 3085
law 3405
subst 3404 55 1 3353 3406
subst 3088 3089 3052 3402 3407
* 3081 1
+ 55 3394
= 3409 3410
spec 3365 3067 3366
spec 3411 1 3412
subst 3083 3085 3052 3408 3413
= 3055 64
= 3054 1
+ 5 5
+ 51 3417
+ 51 3418
+ 51 3361
* 3419 3420
+ 17 17
+ 51 3422
+ 51 3423
+ 51 17
+ 51 3425
* 3424 3426
= 3427 1
+ 51 3063
+ 51 3429
+ 3420 3430
+ 51 3076
+ 51 3432
+ 3426 3433
= 3434 1
+ 3361 3430
+ 51 3436
+ 3425 3433
+ 51 3438
= 3439 302
= 3438 1
+ 5 3430
+ 51 3442
+ 17 3433
+ 51 3444
= 3445 302
= 3444 1
+ 5 3429
+ 51 3448
+ 17 3432
+ 51 3450
= 3451 302
+ 17 302
+ 51 25
= 3453 3454
+ 112 8
+ 5 113
= 3456 3457
all 3458
spec 34 5 3030
spec 3459 51 3460
spec 3455 3063 3461
refl 3449
law 3463
subst 3452 3448 3065 3462 3464
spec 3455 3429 3461
subst 3447 3449 3066 3465 3466
refl 3443
law 3468
subst 3446 3442 3066 3467 3469
+ 3425 1
= 3471 3454
+ 3361 1
+ 51 8
= 3473 3474
all 3475
spec 23 51 3030
spec 3476 5 3477
spec 3472 3430 3478
subst 3441 3443 3067 3470 3479
refl 3437
law 3481
subst 3440 3436 3067 3480 3482
+ 3426 1
+ 51 3471
= 3484 3485
spec 3476 3361 3477
spec 3486 3430 3487
subst 3435 3437 3068 3483 3488
* 51 3420
* 3418 3420
+ 3490 3491
* 51 3426
* 3423 3426
+ 3493 3494
= 3495 1
+ 3420 3491
+ 3426 3494
= 3498 3484
= 3494 1
+ 3420 3062
+ 3426 3075
= 3502 1
+ 3361 3062
+ 51 3504
+ 3425 3075
+ 51 3506
= 3507 302
spec 3472 3062 3478
refl 3505
law 3510
subst 3508 3504 3429 3509 3511
spec 3486 3062 3487
subst 3503 3505 3430 3512 3513
* 3417 3420
+ 3490 3515
* 3422 3426
+ 3493 3517
= 3518 1
+ 3420 3515
+ 3426 3517
= 3521 3484
= 3517 1
+ 5 410
+ 5 3524
+ 3525 3525
+ 17 3070
+ 17 3527
+ 3528 3528
= 3529 1
+ 3524 3525
+ 5 3531
+ 3527 3528
+ 17 3533
= 3534 25
= 3533 1
+ 410 3525
+ 5 3537
+ 3070 3528
+ 17 3539
= 3540 25
= 3539 1
+ 410 3524
+ 5 3543
+ 3070 3527
+ 17 3545
= 3546 25
+ 3070 25
+ 3070 1
+ 17 3549
= 3548 3550
+ 3242 8
+ 3242 1
+ 5 3553
= 3552 3554
all 3555
spec 34 410 3030
spec 3556 5 3557
spec 3551 410 3558
refl 3544
law 3560
subst 3547 3543 3059 3559 3561
spec 3551 3524 3558
subst 3542 3544 3060 3562 3563
refl 3538
law 3565
subst 3541 3537 3060 3564 3566
+ 3527 1
= 3568 3550
= 159 3456
all 3570
spec 23 5 3030
spec 3571 410 3572
spec 3569 3525 3573
subst 3536 3538 3061 3567 3574
refl 3532
law 3576
subst 3535 3531 3061 3575 3577
+ 3528 1
+ 17 3568
= 3579 3580
spec 3571 3524 3572
spec 3581 3525 3582
subst 3530 3532 3062 3578 3583
* 5 3420
+ 3585 3585
* 17 3426
+ 3587 3587
= 3588 1
+ 3525 3585
+ 3528 3587
= 3591 3579
= 3587 1
* 5 51
* 5 3361
+ 3594 3595
* 17 51
* 17 3425
+ 3597 3598
= 3599 1
+ 5 3595
+ 17 3598
= 3602 25
= 3598 1
+ 3594 410
+ 3597 3070
+ 1 3070
= 3606 3607
spec 53 5 3030
refl 3605
law 3610
subst 3608 3594 5 3609 3611
* 17 302
+ 3597 70
= 3613 3614
* 112 8
+ 148 324
= 3616 3617
all 3618
spec 74 5 3030
spec 3619 51 3620
spec 3615 5 3621
subst 3604 3605 3524 3612 3622
refl 3601
law 3624
subst 3603 3595 3524 3623 3625
+ 1 3598
= 3599 3627
refl 3596
law 3629
subst 3628 3594 5 3609 3630
subst 3600 3601 3525 3626 3631
spec 3615 3361 3621
subst 3593 3596 3525 3632 3633
refl 3590
law 3635
subst 3592 3585 3525 3634 3636
+ 1 3587
= 3588 3638
refl 3586
law 3640
subst 3639 3585 3525 3634 3641
subst 3589 3590 3526 3637 3642
* 3422 1
+ 70 70
= 3644 3645
spec 3268 5 3269
spec 3646 3420 3647
subst 3523 3586 3526 3643 3648
subst 3523 3526 3062 3584 3649
refl 3520
law 3651
subst 3522 3515 3062 3650 3652
+ 1 3517
= 3518 3654
= 3493 1
* 51 51
* 51 3361
+ 3657 3658
* 51 3425
+ 3657 3660
= 3661 1
+ 51 3658
+ 51 3660
= 3664 302
= 3660 1
+ 3657 233
* 51 17
+ 3657 3668
= 3669 1
+ 51 233
+ 51 3668
= 3672 302
spec 56 5 3030
refl 3671
law 3675
subst 3673 233 5 3674 3676
+ 1 3668
= 3669 3678
spec 56 51 3030
refl 3667
law 3681
subst 3679 3657 51 3680 3682
subst 3670 3671 3361 3677 3683
* 51 302
+ 3657 55
= 3685 3686
* 51 8
+ 233 55
= 3688 3689
all 3690
spec 74 51 3030
spec 3691 51 3692
spec 3687 5 3693
subst 3666 3667 3361 3684 3694
refl 3663
law 3696
subst 3665 3658 3361 3695 3697
+ 1 3660
= 3661 3699
refl 3659
law 3701
subst 3700 3657 51 3680 3702
subst 3662 3663 3420 3698 3703
spec 3687 3361 3693
subst 3656 3659 3420 3704 3705
refl 3516
law 3707
subst 3655 3490 3420 3706 3708
subst 3519 3520 3501 3653 3709
* 3423 1
+ 55 3644
= 3711 3712
spec 3365 3417 3366
spec 3713 3420 3714
subst 3500 3516 3501 3710 3715
subst 3500 3501 3430 3514 3716
refl 3497
law 3718
subst 3499 3491 3430 3717 3719
+ 1 3494
= 3495 3721
refl 3492
law 3723
subst 3722 3490 3420 3706 3724
subst 3496 3497 3431 3720 3725
* 3424 1
+ 55 3711
= 3727 3728
spec 3365 3418 3366
spec 3729 3420 3730
subst 3428 3492 3431 3726 3731
subst 3428 3431 3068 3489 3732
* 3419 3020
* 3424 270
= 3735 3727
= 270 1
+ 3361 51
+ 3425 51
= 3739 1
+ 5 51
+ 51 3741
+ 51 2446
= 3743 302
= 25 42
spec 15 5 3030
spec 3745 51 3746
refl 3742
law 3748
subst 3744 3741 3361 3747 3749
spec 3472 51 3478
subst 3740 3742 3420 3750 3751
s 3361
= 1 3739
+ 3361 0
s 3755
+ 3425 0
s 3757
= 3758 193
add0 3361
law 3760
refl 3756
law 3762
subst 3759 3755 3361 3761 3763
addS 3361 0
law 3765
subst 3740 3756 3753 3764 3766
refl 3738
law 3768
subst 3754 3738 3753 3767 3769
= 270 193
= 168 1
= 1 2446
= 2446 1
+ 5 0
s 3775
+ 17 0
s 3777
= 3778 193
add0 5
law 3780
refl 3776
law 3782
subst 3779 3775 5 3781 3783
addS 5 0
law 3785
subst 3774 3776 6 3784 3786
refl 3741
law 3788
subst 3773 3741 6 3787 3789
subst 3772 3741 3361 3747 3790
refl 3020
law 3792
subst 3771 6 3361 3791 3793
subst 3737 3753 3738 3770 3794
subst 3737 3738 3420 3752 3795
refl 3734
law 3797
subst 3736 3020 3420 3796 3798
* 1 270
= 3054 3800
= 3053 1
+ 51 51
* 3803 3361
* 3803 3425
= 3805 1
+ 3361 3361
+ 3425 3425
= 3808 1
+ 5 3361
+ 51 3810
+ 17 3425
+ 51 3812
= 3813 302
spec 3455 5 3461
refl 3811
law 3816
subst 3814 3810 3418 3815 3817
spec 3472 3361 3478
subst 3809 3811 3419 3818 3819
+ 3658 3658
+ 3660 3660
= 3822 1
+ 3361 3658
+ 3425 3660
= 3825 3471
refl 3824
law 3827
subst 3826 3658 3361 3695 3828
= 3822 3699
refl 3821
law 3831
subst 3830 3658 3361 3695 3832
subst 3823 3824 3807 3829 3833
* 3803 1
+ 55 55
= 3835 3836
spec 3365 51 3366
spec 3837 3361 3838
subst 3806 3821 3807 3834 3839
subst 3806 3807 3419 3820 3840
* 3803 6
* 3803 168
= 3843 3835
refl 3842
law 3845
subst 3844 6 3361 3791 3846
= 3053 2347
= 1 3803
= 3803 1
+ 51 0
s 3851
= 3852 193
add0 51
law 3854
refl 3852
law 3856
subst 3853 3851 51 3855 3857
addS 51 0
law 3859
subst 3850 3852 231 3858 3860
refl 3803
law 3862
subst 3849 3803 231 3861 3863
refl 2526
law 3865
subst 3848 231 3803 3864 3866
subst 3802 3842 3804 3847 3867
subst 3802 3804 3419 3841 3868
refl 3022
law 3870
subst 3801 2526 3419 3869 3871
subst 3416 3734 3421 3799 3872
subst 3416 3421 3068 3733 3873
refl 3023
law 3875
subst 3415 3022 3068 3874 3876
subst 3057 3069 3052 3414 3877
subst 3056 3023 3052 3878 3876
+ 64 64
+ 1 3880
+ 1 3881
* 3882 3420
+ 3126 3126
+ 5 3884
+ 5 3885
* 3886 3426
= 3887 1
+ 1 64
+ 1 3889
+ 1 3047
+ 1 3891
+ 3890 3892
+ 5 3126
+ 5 3894
+ 3182 3182
+ 3126 3896
+ 3126 3897
+ 3126 3898
+ 3126 3899
+ 3126 3900
+ 5 3901
+ 5 3902
+ 3895 3903
= 3904 1
+ 3889 3892
+ 1 3906
+ 3894 3903
+ 5 3908
= 3909 8
= 3908 1
+ 64 3892
+ 1 3912
+ 3126 3903
+ 5 3914
= 3915 8
= 3914 1
+ 64 3891
+ 1 3918
+ 3126 3902
+ 5 3920
= 3921 8
+ 3126 8
+ 5 3128
= 3923 3924
* 17 112
+ 3926 8
+ 3926 1
+ 5 3928
= 3927 3929
all 3930
spec 34 64 3030
spec 3931 1 3932
spec 3925 3047 3933
refl 3919
law 3935
subst 3922 3918 3049 3934 3936
spec 3925 3891 3933
subst 3917 3919 3050 3937 3938
refl 3913
law 3940
subst 3916 3912 3050 3939 3941
+ 3894 1
= 3943 3924
spec 23 1 3030
spec 22 64 3945
spec 3944 3892 3946
subst 3911 3913 3051 3942 3947
refl 3907
law 3949
subst 3910 3906 3051 3948 3950
+ 3895 1
+ 5 3943
= 3952 3953
spec 22 3889 3945
spec 3954 3892 3955
subst 3905 3907 3052 3951 3956
* 1 3420
* 3881 3420
+ 3958 3959
* 5 3426
* 3885 3426
+ 3961 3962
= 3963 1
+ 3890 3959
+ 3895 3962
= 3966 3952
= 3962 1
+ 3890 3046
+ 3895 3900
= 3970 1
+ 3889 3046
+ 1 3972
+ 3894 3900
+ 5 3974
= 3975 8
spec 3944 3046 3946
refl 3973
law 3978
subst 3976 3972 3891 3977 3979
spec 3954 3046 3955
subst 3971 3973 3892 3980 3981
* 3880 3420
+ 3958 3983
* 3884 3426
+ 3961 3985
= 3986 1
+ 3890 3983
+ 3895 3985
= 3989 3952
= 3985 1
+ 64 3041
+ 64 3992
+ 3993 3993
+ 3126 3182
+ 3126 3995
+ 3996 3996
= 3997 1
+ 3992 3993
+ 64 3999
+ 3995 3996
+ 3126 4001
= 4002 3128
= 4001 1
+ 3041 3993
+ 64 4005
+ 3182 3996
+ 3126 4007
= 4008 3128
= 4007 1
+ 3041 3992
+ 64 4011
+ 3182 3995
+ 3126 4013
= 4014 3128
+ 3182 3128
+ 3126 3184
= 4016 4017
* 17 3242
+ 4019 8
+ 4019 1
+ 5 4021
= 4020 4022
all 4023
spec 34 3041 3030
spec 4024 64 4025
spec 4018 3041 4026
refl 4012
law 4028
subst 4015 4011 3043 4027 4029
spec 4018 3992 4026
subst 4010 4012 3044 4030 4031
refl 4006
law 4033
subst 4009 4005 3044 4032 4034
+ 3995 1
= 4036 4017
+ 3926 5
+ 4038 1
= 4039 3927
all 4040
spec 23 64 3030
spec 4041 3041 4042
spec 4037 3993 4043
subst 4004 4006 3045 4035 4044
refl 4000
law 4046
subst 4003 3999 3045 4045 4047
+ 3996 1
+ 3126 4036
= 4049 4050
spec 4041 3992 4042
spec 4051 3993 4052
subst 3998 4000 3046 4048 4053
* 64 3420
+ 4055 4055
* 3126 3426
+ 4057 4057
= 4058 1
+ 3993 4055
+ 3996 4057
= 4061 4049
= 4057 1
* 64 51
* 64 3361
+ 4064 4065
* 3126 51
* 3126 3425
+ 4067 4068
= 4069 1
+ 64 4065
+ 3126 4068
= 4072 3128
= 4068 1
+ 4064 3190
* 3126 17
+ 4067 4076
= 4077 1
+ 64 3190
+ 3126 4076
= 4080 3128
refl 4079
law 4082
subst 4081 3190 3041 3196 4083
+ 1 4076
= 4077 4085
spec 53 64 3030
refl 4075
law 4088
subst 4086 4064 64 4087 4089
subst 4078 4079 3992 4084 4090
* 3126 302
+ 4067 3191
= 4092 4093
* 3926 8
* 3926 5
* 3926 1
+ 4096 4097
= 4095 4098
all 4099
spec 74 64 3030
spec 4100 51 4101
spec 4094 5 4102
subst 4074 4075 3992 4091 4103
refl 4071
law 4105
subst 4073 4065 3992 4104 4106
+ 1 4068
= 4069 4108
refl 4066
law 4110
subst 4109 4064 64 4087 4111
subst 4070 4071 3993 4107 4112
spec 4094 3361 4102
subst 4063 4066 3993 4113 4114
refl 4060
law 4116
subst 4062 4055 3993 4115 4117
+ 1 4057
= 4058 4119
refl 4056
law 4121
subst 4120 4055 3993 4115 4122
subst 4059 4060 3994 4118 4123
* 3884 1
+ 3191 3191
= 4125 4126
* 4038 1
+ 4097 59
= 4128 4129
all 4130
spec 80 64 3030
spec 4131 64 4132
spec 4127 3420 4133
subst 3991 4056 3994 4124 4134
subst 3991 3994 3046 4054 4135
refl 3988
law 4137
subst 3990 3983 3046 4136 4138
+ 1 3985
= 3986 4140
= 3961 1
* 1 3361
+ 52 4143
* 5 3425
+ 3594 4145
= 4146 1
+ 1 4143
+ 5 4145
= 4149 8
= 4145 1
+ 52 64
+ 3594 3126
+ 1 3126
= 4153 4154
spec 53 1 3030
refl 4152
law 4157
subst 4155 52 1 4156 4158
* 5 302
+ 3594 59
= 4160 4161
spec 74 1 3030
spec 73 51 4163
spec 4162 5 4164
subst 4151 4152 3889 4159 4165
refl 4148
law 4167
subst 4150 4143 3889 4166 4168
+ 1 4145
= 4146 4170
refl 4144
law 4172
subst 4171 52 1 4156 4173
subst 4147 4148 3890 4169 4174
spec 4162 3361 4164
subst 4142 4144 3890 4175 4176
refl 3984
law 4178
subst 4141 3958 3890 4177 4179
subst 3987 3988 3969 4139 4180
* 3885 1
+ 59 4125
= 4182 4183
spec 80 1 3030
spec 79 3880 4185
spec 4184 3420 4186
subst 3968 3984 3969 4181 4187
subst 3968 3969 3892 3982 4188
refl 3965
law 4190
subst 3967 3959 3892 4189 4191
+ 1 3962
= 3963 4193
refl 3960
law 4195
subst 4194 3958 3890 4177 4196
subst 3964 3965 3893 4192 4197
* 3886 1
+ 59 4182
= 4199 4200
spec 79 3881 4185
spec 4201 3420 4202
subst 3888 3960 3893 4198 4203
subst 3888 3893 3052 3957 4204
* 3882 3020
* 3886 270
= 4207 4199
refl 4206
law 4209
subst 4208 3020 3420 3796 4210
= 3039 3800
= 3038 1
+ 3889 3889
+ 3894 3894
= 4215 1
+ 64 3889
+ 1 4217
+ 3126 3894
+ 5 4219
= 4220 8
spec 3925 64 3933
refl 4218
law 4223
subst 4221 4217 3881 4222 4224
spec 3944 3889 3946
subst 4216 4218 3882 4225 4226
+ 3889 58
+ 3894 267
= 4229 3943
= 267 1
* 3425 5
= 4232 1
+ 233 69
= 4234 1
+ 1 59
+ 5 69
= 4237 8
refl 4236
law 4239
subst 4238 59 64 3202 4240
+ 1 69
= 4234 4242
refl 3363
law 4244
subst 4243 55 1 3353 4245
subst 4235 4236 3889 4241 4246
* 3425 1
+ 55 70
= 4248 4249
spec 3365 5 3366
spec 4250 1 4251
subst 4233 3363 3889 4247 4252
= 267 64
refl 58
law 4255
subst 4254 6 3361 3791 4256
subst 4231 3362 3889 4253 4257
refl 4228
law 4259
subst 4230 58 3889 4258 4260
+ 1 267
= 3038 4262
refl 3019
law 4264
subst 4263 58 3889 4258 4265
subst 4213 4228 4214 4261 4266
subst 4213 4214 3882 4227 4267
refl 3021
law 4269
subst 4212 3019 3882 4268 4270
subst 3040 4206 3883 4211 4271
subst 3040 3883 3052 4205 4272
subst 3040 3052 3023 3879 4273
gen 4274
gen 4275
mp 3026 3037 4276
intro 4277
* 583 112
* 2535 4279
* 231 1043
* 4281 1921
* 4282 69
+ 4280 4283
* 127 435
* 1043 4285
+ 4284 4286
= 4287 1
+ 2135 51
* 231 4289
* 938 4290
* 4291 59
* 2654 4292
+ 4293 2994
+ 2654 51
* 231 4295
* 4296 844
* 4297 59
* 903 4298
+ 4294 4299
* 903 4296
* 4301 69
* 2535 4302
+ 4303 4283
+ 2535 51
* 231 4305
* 4306 938
* 4307 69
* 1043 4308
+ 4304 4309
= 4310 1
* 2654 4291
+ 4312 2993
* 903 4297
+ 4313 4314
* 4315 59
* 2535 4301
+ 4317 4282
* 1043 4307
+ 4318 4319
* 4320 69
= 4321 1
* 2875 4297
* 903 4291
+ 4323 4324
* 4325 59
* 2755 4307
* 1043 4301
+ 4327 4328
* 4329 69
= 4330 1
* 2875 4298
* 903 4292
+ 4332 4333
* 2755 4308
* 1043 4302
+ 4335 4336
* 2755 4285
* 1043 1
+ 4338 4339
= 4337 4340
= 1 4279
= 2473 4302
= 1 583
* 903 17
= 1 4345
refl 939
law 4347
subst 4346 939 435 3030 4348
refl 435
law 4350
subst 4344 435 939 4349 4351
* 4345 1
= 4353 4302
* 4290 1
= 1 112
= 938 193
imp 4357 89
all 4358
= 844 0
imp 4360 89
spec 198 844 3030
= 0 844
= 302 938
imp 4364 89
all 4365
imp 4366 89
= 0 1
imp 4368 89
imp 315 4369
spec 189 0 3030
spec 4370 844 4371
spec 306 583 3030
mp 4367 4372 4373
= 1 938
refl 844
law 4376
subst 4375 844 0 3030 4377
mp 4363 4374 4378
intro 4379
mp 4361 4362 4380
* 4296 5
= 112 4382
* 112 193
* 4382 193
= 4384 4385
* 127 193
* 4306 17
* 4388 193
= 4387 4389
= 127 4388
imp 4390 4391
* 435 193
= 4393 221
= 435 5
imp 4394 4395
all 4396
spec 229 112 3030
spec 4397 4382 4398
spec 4392 1 4399
* 127 1
* 4388 1
= 4401 4402
* 127 903
= 4404 1
+ 590 51
* 4406 112
* 4382 938
+ 761 51
* 4409 127
= 4410 1
* 4296 435
* 4306 1
* 4388 903
= 4413 4414
* 4306 4345
= 4416 1
* 5 590
* 590 590
* 5 4419
+ 4420 4420
+ 4420 4421
+ 4420 4422
+ 4418 4423
+ 4418 4424
+ 4418 4425
+ 4418 4426
+ 4418 4427
+ 4418 4428
+ 5 4429
+ 5 4430
= 1 4414
= 4414 1
+ 4418 4418
+ 4418 4434
+ 4418 4435
+ 5 4436
+ 5 4437
+ 51 590
* 4438 4439
* 17 761
+ 4441 4441
+ 4441 4442
+ 4441 4443
+ 17 4444
+ 17 4445
+ 51 761
* 4446 4447
= 4448 1
+ 5 4418
+ 5 4428
+ 4450 4451
+ 17 4441
* 761 761
* 17 4454
+ 4455 4455
+ 4455 4456
+ 4455 4457
+ 4441 4458
+ 4441 4459
+ 4441 4460
+ 4441 4461
+ 4441 4462
+ 17 4463
+ 4453 4464
= 4465 1
+ 4418 4451
+ 5 4467
+ 4441 4464
+ 17 4469
= 4470 25
+ 4441 25
+ 4441 1
+ 17 4473
= 4472 4474
* 112 794
+ 4476 8
+ 4476 1
+ 5 4478
= 4477 4479
all 4480
spec 34 4418 3030
spec 4481 5 4482
spec 4475 4428 4483
refl 4468
law 4485
subst 4471 4467 4430 4484 4486
+ 4453 1
= 4488 4474
spec 3571 4418 3572
spec 4489 4451 4490
subst 4466 4468 4431 4487 4491
* 5 4439
* 4437 4439
+ 4493 4494
* 17 4447
* 4445 4447
+ 4496 4497
= 4498 1
+ 4450 4494
+ 4453 4497
= 4501 4488
= 4497 1
+ 4450 4427
spec 4489 4427 4490
* 4436 4439
+ 4493 4506
* 4444 4447
+ 4496 4508
= 4509 1
+ 4450 4506
+ 4453 4508
= 4512 4488
= 4508 1
+ 4418 4420
+ 4418 4422
+ 4418 4516
+ 4418 4517
+ 4515 4518
+ 4441 4455
+ 4441 4457
+ 4441 4521
+ 4441 4522
+ 4520 4523
= 4524 1
+ 4420 4518
+ 4418 4526
+ 4455 4523
+ 4441 4528
= 4529 4473
= 4528 1
+ 4420 4517
+ 4418 4532
+ 4455 4522
+ 4441 4534
= 4535 4473
= 4534 1
+ 4420 4516
+ 4418 4538
+ 4455 4521
+ 4441 4540
= 4541 4473
+ 4455 4473
+ 4455 1
+ 4441 4544
= 4543 4545
* 794 794
* 112 4547
+ 4548 8
+ 4548 1
+ 5 4550
= 4549 4551
all 4552
spec 34 4420 3030
spec 4553 4418 4554
spec 4546 4422 4555
refl 4539
law 4557
subst 4542 4538 4424 4556 4558
spec 4546 4516 4555
subst 4537 4539 4425 4559 4560
refl 4533
law 4562
subst 4536 4532 4425 4561 4563
spec 4546 4517 4555
subst 4531 4533 4426 4564 4565
refl 4527
law 4567
subst 4530 4526 4426 4566 4568
+ 4520 1
= 4570 4545
+ 4476 5
+ 4572 1
= 4573 4477
all 4574
spec 23 4418 3030
spec 4575 4420 4576
spec 4571 4518 4577
subst 4525 4527 4427 4569 4578
* 4418 4439
* 4435 4439
+ 4580 4581
* 4441 4447
* 4443 4447
+ 4583 4584
= 4585 1
+ 4515 4581
+ 4520 4584
= 4588 4570
= 4584 1
+ 4418 4421
+ 4418 4591
+ 4515 4592
+ 4441 4456
+ 4441 4594
+ 4520 4595
= 4596 1
+ 4420 4592
+ 4418 4598
+ 4455 4595
+ 4441 4600
= 4601 4473
= 4600 1
+ 4420 4591
+ 4418 4604
+ 4455 4594
+ 4441 4606
= 4607 4473
spec 4546 4421 4555
refl 4605
law 4610
subst 4608 4604 4516 4609 4611
spec 4546 4591 4555
subst 4603 4605 4517 4612 4613
refl 4599
law 4615
subst 4602 4598 4517 4614 4616
spec 4571 4592 4577
subst 4597 4599 4518 4617 4618
* 4434 4439
+ 4580 4620
* 4442 4447
+ 4583 4622
= 4623 1
+ 4515 4620
+ 4520 4622
= 4626 4570
= 4622 1
+ 4515 4515
+ 4520 4520
= 4630 1
+ 4420 4515
+ 4418 4632
+ 4455 4520
+ 4441 4634
= 4635 4473
spec 4546 4420 4555
refl 4633
law 4638
subst 4636 4632 4591 4637 4639
spec 4571 4515 4577
subst 4631 4633 4592 4640 4641
+ 4580 4580
+ 4583 4583
= 4644 1
+ 4515 4580
+ 4520 4583
= 4647 4570
= 4583 1
* 4418 51
* 4418 590
+ 4650 4651
* 4441 51
* 4441 761
+ 4653 4654
= 4655 1
+ 4418 4651
+ 4441 4654
= 4658 4473
* 4441 1
* 761 1
* 17 4661
= 4660 4662
spec 3210 590 3211
spec 4663 590 4664
refl 4657
law 4666
subst 4659 4651 4420 4665 4667
+ 1 4654
= 4655 4669
spec 53 4418 3030
refl 4652
law 4672
subst 4670 4650 4418 4671 4673
subst 4656 4657 4515 4668 4674
* 4441 302
+ 4653 4660
= 4676 4677
* 4476 8
* 4476 5
* 4476 1
+ 4680 4681
= 4679 4682
all 4683
spec 74 4418 3030
spec 4684 51 4685
spec 4678 590 4686
subst 4649 4652 4515 4675 4687
refl 4646
law 4689
subst 4648 4580 4515 4688 4690
+ 1 4583
= 4644 4692
refl 4643
law 4694
subst 4693 4580 4515 4688 4695
subst 4645 4646 4629 4691 4696
* 4442 1
+ 4660 4660
= 4698 4699
* 4572 1
+ 4681 59
= 4701 4702
all 4703
spec 80 4418 3030
spec 4704 4418 4705
spec 4700 4439 4706
subst 4628 4643 4629 4697 4707
subst 4628 4629 4592 4642 4708
refl 4625
law 4710
subst 4627 4620 4592 4709 4711
+ 1 4622
= 4623 4713
refl 4621
law 4715
subst 4714 4580 4515 4688 4716
subst 4624 4625 4593 4712 4717
* 4443 1
+ 4660 4698
= 4719 4720
spec 4704 4434 4705
spec 4721 4439 4722
subst 4590 4621 4593 4718 4723
subst 4590 4593 4518 4619 4724
refl 4587
law 4726
subst 4589 4581 4518 4725 4727
+ 1 4584
= 4585 4729
refl 4582
law 4731
subst 4730 4580 4515 4688 4732
subst 4586 4587 4519 4728 4733
* 4444 1
+ 4660 4719
= 4735 4736
spec 4704 4435 4705
spec 4737 4439 4738
subst 4514 4582 4519 4734 4739
subst 4514 4519 4427 4579 4740
refl 4511
law 4742
subst 4513 4506 4427 4741 4743
+ 1 4508
= 4509 4745
= 4496 1
+ 3594 4418
+ 3597 4441
+ 1 4441
= 4749 4750
refl 4748
law 4752
subst 4751 3594 5 3609 4753
spec 3615 590 3621
subst 4747 4748 4450 4754 4755
refl 4507
law 4757
subst 4746 4493 4450 4756 4758
subst 4510 4511 4504 4744 4759
* 4445 1
+ 70 4735
= 4761 4762
spec 3268 4436 3269
spec 4763 4439 4764
subst 4503 4507 4504 4760 4765
subst 4503 4504 4451 4505 4766
refl 4500
law 4768
subst 4502 4494 4451 4767 4769
+ 1 4497
= 4498 4771
refl 4495
law 4773
subst 4772 4493 4450 4756 4774
subst 4499 4500 4452 4770 4775
* 4446 1
+ 70 4761
= 4777 4778
spec 3268 4437 3269
spec 4779 4439 4780
subst 4449 4495 4452 4776 4781
subst 4449 4452 4431 4492 4782
* 4438 938
* 4446 903
= 4785 4777
= 903 1
+ 1 761
= 2544 4788
spec 15 590 3030
spec 4789 51 4790
= 1 4409
= 4409 1
+ 590 0
s 4794
+ 761 0
s 4796
= 4797 193
add0 590
law 4799
refl 4795
law 4801
subst 4798 4794 590 4800 4802
addS 590 0
law 4804
subst 4793 4795 938 4803 4805
refl 4406
law 4807
subst 4792 4406 938 4806 4808
subst 4787 4406 4439 4791 4809
refl 4784
law 4811
subst 4786 938 4439 4810 4812
* 1 903
= 4414 4814
= 4388 1
+ 590 590
+ 590 4817
+ 590 4818
+ 51 4819
+ 51 4820
* 4821 5
+ 761 761
+ 761 4823
+ 761 4824
+ 51 4825
+ 51 4826
* 4827 17
= 4828 1
* 4820 5
+ 233 4830
* 4826 17
+ 3668 4832
= 4833 1
+ 5 4830
+ 17 4832
= 4836 25
= 4832 1
* 4819 5
+ 233 4839
* 4825 17
+ 3668 4841
= 4842 1
+ 5 4839
+ 17 4841
= 4845 25
= 4841 1
* 590 5
* 4818 5
+ 4848 4849
* 761 17
* 4824 17
+ 4851 4852
= 4853 1
+ 4418 4849
+ 4441 4852
= 4856 4473
= 4852 1
* 4817 5
+ 4848 4859
* 4823 17
+ 4851 4861
= 4862 1
+ 4418 4859
+ 4441 4861
= 4865 4473
= 4861 1
+ 4848 4848
+ 4851 4851
= 4869 1
+ 4418 4848
+ 4441 4851
= 4872 4473
* 1 761
= 4661 4874
spec 66 590 3030
spec 4875 5 4876
refl 4871
law 4878
subst 4873 4848 4418 4877 4879
+ 1 4851
= 4869 4881
refl 4868
law 4883
subst 4882 4848 4418 4877 4884
subst 4870 4871 4434 4880 4885
* 4823 1
+ 4661 4661
= 4887 4888
+ 794 5
* 4890 1
* 794 1
+ 4892 59
= 4891 4893
all 4894
spec 80 590 3030
spec 4895 590 4896
spec 4889 5 4897
subst 4867 4868 4434 4886 4898
refl 4864
law 4900
subst 4866 4859 4434 4899 4901
+ 1 4861
= 4862 4903
refl 4860
law 4905
subst 4904 4848 4418 4877 4906
subst 4863 4864 4435 4902 4907
* 4824 1
+ 4661 4887
= 4909 4910
spec 4895 4817 4896
spec 4911 5 4912
subst 4858 4860 4435 4908 4913
refl 4855
law 4915
subst 4857 4849 4435 4914 4916
+ 1 4852
= 4853 4918
refl 4850
law 4920
subst 4919 4848 4418 4877 4921
subst 4854 4855 4436 4917 4922
* 4825 1
+ 4661 4909
= 4924 4925
spec 4895 4818 4896
spec 4926 5 4927
subst 4847 4850 4436 4923 4928
refl 4844
law 4930
subst 4846 4839 4436 4929 4931
+ 1 4841
= 4842 4933
refl 4840
law 4935
subst 4934 233 5 3674 4936
subst 4843 4844 4437 4932 4937
* 4826 1
+ 55 4924
= 4939 4940
spec 3365 4819 3366
spec 4941 5 4942
subst 4838 4840 4437 4938 4943
refl 4835
law 4945
subst 4837 4830 4437 4944 4946
+ 1 4832
= 4833 4948
refl 4831
law 4950
subst 4949 233 5 3674 4951
subst 4834 4835 4438 4947 4952
* 4827 1
+ 55 4939
= 4954 4955
spec 3365 4820 3366
spec 4956 5 4957
subst 4829 4831 4438 4953 4958
= 4388 2483
= 4306 1
+ 51 4817
* 3803 4962
+ 51 4823
* 3803 4964
= 4965 1
+ 4962 4962
+ 4964 4964
= 4968 1
+ 4817 4962
+ 51 4970
+ 4823 4964
+ 51 4972
= 4973 302
= 4972 1
+ 51 4818
+ 590 4976
+ 761 302
+ 51 2544
= 4978 4979
+ 794 8
+ 794 1
+ 5 4982
= 4981 4983
all 4984
spec 34 590 3030
spec 4985 51 4986
spec 4980 4818 4987
+ 590 4962
+ 590 4989
+ 761 4964
+ 761 4991
= 4992 2544
spec 4980 4817 4987
refl 4990
law 4995
subst 4993 4989 4976 4994 4996
+ 4823 1
+ 761 2544
= 4998 4999
+ 4890 1
= 5001 4981
all 5002
spec 23 590 3030
spec 5003 590 5004
spec 5000 4962 5005
subst 4975 4990 4977 4997 5006
subst 4975 4977 4820 4988 5007
refl 4971
law 5009
subst 4974 4970 4820 5008 5010
+ 4964 1
+ 51 4998
= 5012 5013
spec 3476 4817 3477
spec 5014 4962 5015
subst 4969 4971 4821 5011 5016
* 51 4962
+ 5018 5018
* 51 4964
+ 5020 5020
= 5021 1
+ 4962 5018
+ 4964 5020
= 5024 5012
= 5020 1
* 51 4817
+ 3657 5027
* 51 4823
+ 3657 5029
= 5030 1
+ 51 5027
+ 51 5029
= 5033 302
= 5029 1
* 51 590
+ 5036 5036
* 51 761
+ 5038 5038
= 5039 1
+ 590 5036
+ 761 5038
= 5042 2544
spec 56 590 3030
refl 5041
law 5045
subst 5043 5036 590 5044 5046
+ 1 5038
= 5039 5048
refl 5037
law 5050
subst 5049 5036 590 5044 5051
subst 5040 5041 4817 5047 5052
* 51 2544
+ 5038 55
= 5054 5055
spec 3691 590 3692
spec 5056 590 5057
subst 5035 5037 4817 5053 5058
refl 5032
law 5060
subst 5034 5027 4817 5059 5061
+ 1 5029
= 5030 5063
refl 5028
law 5065
subst 5064 3657 51 3680 5066
subst 5031 5032 4962 5062 5067
spec 3687 4817 3693
subst 5026 5028 4962 5068 5069
refl 5023
law 5071
subst 5025 5018 4962 5070 5072
+ 1 5020
= 5021 5074
refl 5019
law 5076
subst 5075 5018 4962 5070 5077
subst 5022 5023 4967 5073 5078
spec 3837 4962 3838
subst 4966 5019 4967 5079 5080
subst 4966 4967 4821 5017 5081
* 3803 4295
* 3803 4305
= 5084 3835
= 4305 1
+ 4817 51
+ 4823 51
= 5088 1
+ 590 4439
spec 4980 590 4987
+ 590 4406
+ 761 4409
= 5093 2544
refl 5092
law 5095
subst 5094 4406 4439 4791 5096
spec 5000 51 5005
subst 5089 5092 5090 5097 5098
subst 5089 5090 4962 5091 5099
+ 1 51
= 4305 5101
= 2535 1
* 3803 590
* 3803 761
= 5105 1
spec 3837 590 3838
subst 5106 5037 4817 5053 5107
= 2535 4874
refl 2654
law 5110
subst 5109 231 3803 3864 5111
subst 5103 5104 4817 5108 5112
refl 4295
law 5114
subst 5102 2654 4817 5113 5115
subst 5086 5087 4962 5100 5116
refl 5083
law 5118
subst 5085 4295 4962 5117 5119
* 1 4305
= 4306 5121
refl 4296
law 5123
subst 5122 231 3803 3864 5124
subst 4961 5083 4963 5120 5125
subst 4961 4963 4821 5082 5126
refl 4382
law 5128
subst 4960 4296 4821 5127 5129
subst 4816 4822 4438 4959 5130
refl 4408
law 5132
subst 4815 4382 4438 5131 5133
subst 4433 4784 4440 4813 5134
subst 4433 4440 4431 4783 5135
subst 4432 4408 4431 5136 5133
* 4821 4450
* 4827 4453
= 5139 1
* 51 4450
* 4820 4450
+ 5141 5142
* 51 4453
* 4826 4453
+ 5144 5145
= 5146 1
+ 4450 5142
+ 4453 5145
= 5149 4488
= 5145 1
* 4819 4450
+ 5141 5152
* 4825 4453
+ 5144 5154
= 5155 1
+ 4450 5152
+ 4453 5154
= 5158 4488
= 5154 1
* 590 4450
* 4818 4450
+ 5161 5162
* 761 4453
* 4824 4453
+ 5164 5165
= 5166 1
+ 4515 5162
+ 4520 5165
= 5169 4570
= 5165 1
* 4817 4450
+ 5161 5172
* 4823 4453
+ 5164 5174
= 5175 1
+ 4515 5172
+ 4520 5174
= 5178 4570
= 5174 1
+ 5161 5161
+ 5164 5164
= 5182 1
+ 4515 5161
+ 4520 5164
= 5185 4570
= 5164 1
* 590 4418
+ 4848 5188
* 761 4441
+ 4851 5190
= 5191 1
+ 4418 5188
+ 4441 5190
= 5194 4473
= 5190 1
* 4848 590
* 4851 761
= 5198 4874
refl 5197
law 5200
subst 5199 4848 4418 4877 5201
= 1 5198
* 4851 1
* 761 70
= 5204 5205
* 794 5
* 5207 1
* 794 59
= 5208 5209
all 5210
spec 86 590 3030
spec 5211 5 5212
spec 5206 590 5213
subst 5203 5197 5188 5214 5201
subst 5196 5197 4651 5202 5215
subst 5196 4651 4420 4665 5216
refl 5193
law 5218
subst 5195 5188 4420 5217 5219
+ 1 5190
= 5191 5221
refl 5189
law 5223
subst 5222 4848 4418 4877 5224
subst 5192 5193 4515 5220 5225
* 761 25
+ 4851 4661
= 5227 5228
* 794 8
+ 5207 4892
= 5230 5231
all 5232
spec 74 590 3030
spec 5233 5 5234
spec 5229 4418 5235
subst 5187 5189 4515 5226 5236
refl 5184
law 5238
subst 5186 5161 4515 5237 5239
+ 1 5164
= 5182 5241
refl 5181
law 5243
subst 5242 5161 4515 5237 5244
subst 5183 5184 4629 5240 5245
spec 4889 4450 4897
subst 5180 5181 4629 5246 5247
subst 5180 4629 4592 4642 5248
refl 5177
law 5250
subst 5179 5172 4592 5249 5251
+ 1 5174
= 5175 5253
refl 5173
law 5255
subst 5254 5161 4515 5237 5256
subst 5176 5177 4593 5252 5257
spec 4911 4450 4912
subst 5171 5173 4593 5258 5259
subst 5171 4593 4518 4619 5260
refl 5168
law 5262
subst 5170 5162 4518 5261 5263
+ 1 5165
= 5166 5265
refl 5163
law 5267
subst 5266 5161 4515 5237 5268
subst 5167 5168 4519 5264 5269
spec 4926 4450 4927
subst 5160 5163 4519 5270 5271
subst 5160 4519 4427 4579 5272
refl 5157
law 5274
subst 5159 5152 4427 5273 5275
+ 1 5154
= 5155 5277
= 5144 1
* 51 4418
+ 233 5280
* 51 4441
+ 3668 5282
= 5283 1
+ 5 5280
+ 17 5282
= 5286 25
spec 56 4418 3030
refl 5285
law 5289
subst 5287 5280 4418 5288 5290
+ 1 5282
= 5283 5292
refl 5281
law 5294
subst 5293 233 5 3674 5295
subst 5284 5285 4450 5291 5296
* 51 25
+ 3668 55
= 5298 5299
spec 3691 5 3692
spec 5300 4418 5301
subst 5279 5281 4450 5297 5302
refl 5153
law 5304
subst 5278 5141 4450 5303 5305
subst 5156 5157 4504 5276 5306
spec 4941 4450 4942
subst 5151 5153 4504 5307 5308
subst 5151 4504 4451 4505 5309
refl 5148
law 5311
subst 5150 5142 4451 5310 5312
+ 1 5145
= 5146 5314
refl 5143
law 5316
subst 5315 5141 4450 5303 5317
subst 5147 5148 4452 5313 5318
spec 4956 4450 4957
subst 5140 5143 4452 5319 5320
subst 5140 4452 4431 4492 5321
* 4821 939
* 4827 4345
= 5324 4954
= 4345 1
* 4439 5
* 4447 17
= 5328 1
+ 233 4848
+ 3668 4851
= 5331 1
+ 5 4848
+ 17 4851
= 5334 25
refl 5333
law 5336
subst 5335 4848 4418 4877 5337
= 5331 4881
refl 5330
law 5340
subst 5339 233 5 3674 5341
subst 5332 5333 4450 5338 5342
* 4447 1
+ 55 4661
= 5344 5345
spec 3365 590 3366
spec 5346 5 5347
subst 5329 5330 4450 5343 5348
= 4345 2483
subst 5350 938 4439 4810 4348
subst 5326 5327 4450 5349 5351
refl 5323
law 5353
subst 5325 939 4450 5352 5354
* 1 4345
= 4416 5356
* 4296 939
refl 5358
law 5359
subst 5357 4296 4821 5127 5360
subst 4417 5323 5138 5355 5361
subst 4417 5138 4431 5322 5362
subst 4417 4431 4408 5137 5363
subst 4415 939 435 4352 5364
* 231 4409
s 5366
+ 5367 1
= 5368 4409
imp 5369 89
all 5370
imp 5371 89
imp 5372 2762
+ 4409 1
= 5374 5366
imp 5375 89
all 5376
imp 5377 89
+ 2219 112
= 5379 2220
+ 2551 51
* 231 5381
= 169 5382
imp 5383 89
all 5384
imp 5385 89
imp 5386 286
all 5387
all 5388
+ 1148 51
* 231 5390
s 5391
* 5392 5
s 5393
= 902 5394
imp 5395 89
all 5396
imp 5397 89
* 1 5394
+ 5399 435
= 17 5400
imp 5401 89
all 5402
imp 5403 89
imp 5404 89
imp 5398 5405
imp 5406 89
imp 5407 89
imp 5389 5408
imp 5409 89
imp 5410 89
imp 247 5411
imp 5412 89
imp 5413 89
all 5414
imp 5415 89
imp 5416 89
all 5417
imp 5418 89
= 169 5381
imp 5420 89
all 5421
imp 5422 89
imp 5423 286
all 5424
all 5425
s 5390
* 5427 5
s 5428
= 633 5429
imp 5430 89
all 5431
imp 5432 89
* 1 5429
+ 5434 127
= 17 5435
imp 5436 89
all 5437
imp 5438 89
imp 5439 89
imp 5433 5440
imp 5441 89
imp 5442 89
imp 5426 5443
imp 5444 89
imp 5445 89
imp 247 5446
imp 5447 89
imp 5448 89
all 5449
imp 5450 89
imp 5451 89
all 5452
imp 5453 89
imp 5454 2850
imp 5455 89
imp 5456 89
imp 5419 5457
imp 5458 89
imp 5459 89
imp 5380 5460
imp 5461 89
imp 5462 89
all 5463
imp 5464 89
imp 5465 89
all 5466
imp 5467 89
imp 5468 89
all 5469
imp 5470 89
imp 5471 89
all 5472
imp 5473 89
imp 5378 5474
imp 5475 89
imp 5373 5476
imp 5477 89
+ 2230 1
= 5479 2228
imp 5480 89
all 5481
imp 5482 89
imp 5483 1102
+ 2228 1
= 5485 2229
imp 5486 89
all 5487
imp 5488 89
+ 1156 51
+ 5490 112
* 231 5490
= 5491 5492
v n17
+ 5494 51
* 231 5495
= 169 5496
imp 5497 89
all 5498
imp 5499 89
imp 5500 286
all 5501
all 5502
+ 1111 51
* 231 5504
s 5505
* 5506 5
s 5507
= 902 5508
imp 5509 89
all 5510
imp 5511 89
* 1 5508
+ 5513 435
= 17 5514
imp 5515 89
all 5516
imp 5517 89
imp 5518 89
imp 5512 5519
imp 5520 89
imp 5521 89
imp 5503 5522
imp 5523 89
imp 5524 89
imp 247 5525
imp 5526 89
imp 5527 89
all 5528
imp 5529 89
imp 5530 89
all 5531
imp 5532 89
= 169 5495
imp 5534 89
all 5535
imp 5536 89
imp 5537 286
all 5538
all 5539
s 5504
* 5541 5
s 5542
= 633 5543
imp 5544 89
all 5545
imp 5546 89
* 1 5543
+ 5548 127
= 17 5549
imp 5550 89
all 5551
imp 5552 89
imp 5553 89
imp 5547 5554
imp 5555 89
imp 5556 89
imp 5540 5557
imp 5558 89
imp 5559 89
imp 247 5560
imp 5561 89
imp 5562 89
all 5563
imp 5564 89
imp 5565 89
all 5566
imp 5567 89
imp 5568 1190
imp 5569 89
imp 5570 89
imp 5533 5571
imp 5572 89
imp 5573 89
imp 5493 5574
imp 5575 89
imp 5576 89
all 5577
imp 5578 89
imp 5579 89
all 5580
imp 5581 89
imp 5582 89
all 5583
imp 5584 89
imp 5585 89
all 5586
imp 5587 89
imp 5489 5588
imp 5589 89
imp 5484 5590
imp 5591 89
+ 2148 1
= 5593 794
imp 5594 89
all 5595
imp 5596 89
imp 5597 191
= 4982 2147
imp 5599 89
all 5600
imp 5601 89
+ 1156 112
* 231 1156
= 5603 5604
* 231 5494
= 169 5606
imp 5607 89
all 5608
imp 5609 89
imp 5610 286
all 5611
all 5612
s 2670
* 5614 5
s 5615
= 902 5616
imp 5617 89
all 5618
imp 5619 89
* 1 5616
+ 5621 435
= 17 5622
imp 5623 89
all 5624
imp 5625 89
imp 5626 89
imp 5620 5627
imp 5628 89
imp 5629 89
imp 5613 5630
imp 5631 89
imp 5632 89
imp 247 5633
imp 5634 89
imp 5635 89
all 5636
imp 5637 89
imp 5638 89
all 5639
imp 5640 89
= 169 5494
imp 5642 89
all 5643
imp 5644 89
imp 5645 286
all 5646
all 5647
* 2890 5
s 5649
= 633 5650
imp 5651 89
all 5652
imp 5653 89
* 1 5650
+ 5655 127
= 17 5656
imp 5657 89
all 5658
imp 5659 89
imp 5660 89
imp 5654 5661
imp 5662 89
imp 5663 89
imp 5648 5664
imp 5665 89
imp 5666 89
imp 247 5667
imp 5668 89
imp 5669 89
all 5670
imp 5671 89
imp 5672 89
all 5673
imp 5674 89
imp 5675 1618
imp 5676 89
imp 5677 89
imp 5641 5678
imp 5679 89
imp 5680 89
imp 5605 5681
imp 5682 89
imp 5683 89
all 5684
imp 5685 89
imp 5686 89
all 5687
imp 5688 89
imp 5689 89
all 5690
imp 5691 89
imp 5692 89
all 5693
imp 5694 89
imp 5602 5695
imp 5696 89
imp 5598 5697
imp 5698 89
= 4410 4413
imp 5699 5700
imp 5592 5701
+ 894 51
* 231 5703
s 5704
+ 5705 1
= 5706 5703
imp 5707 89
all 5708
imp 5709 89
imp 5710 1461
+ 5703 1
= 5712 5704
imp 5713 89
all 5714
imp 5715 89
+ 1119 51
+ 5717 112
* 231 5717
= 5718 5719
v n18
+ 5721 51
* 231 5722
= 169 5723
imp 5724 89
all 5725
imp 5726 89
imp 5727 286
all 5728
all 5729
s 5382
* 5731 5
s 5732
= 902 5733
imp 5734 89
all 5735
imp 5736 89
* 1 5733
+ 5738 435
= 17 5739
imp 5740 89
all 5741
imp 5742 89
imp 5743 89
imp 5737 5744
imp 5745 89
imp 5746 89
imp 5730 5747
imp 5748 89
imp 5749 89
imp 247 5750
imp 5751 89
imp 5752 89
all 5753
imp 5754 89
imp 5755 89
all 5756
imp 5757 89
= 169 5722
imp 5759 89
all 5760
imp 5761 89
imp 5762 286
all 5763
all 5764
s 5381
* 5766 5
s 5767
= 633 5768
imp 5769 89
all 5770
imp 5771 89
* 1 5768
+ 5773 127
= 17 5774
imp 5775 89
all 5776
imp 5777 89
imp 5778 89
imp 5772 5779
imp 5780 89
imp 5781 89
imp 5765 5782
imp 5783 89
imp 5784 89
imp 247 5785
imp 5786 89
imp 5787 89
all 5788
imp 5789 89
imp 5790 89
all 5791
imp 5792 89
imp 5793 1544
imp 5794 89
imp 5795 89
imp 5758 5796
imp 5797 89
imp 5798 89
imp 5720 5799
imp 5800 89
imp 5801 89
all 5802
imp 5803 89
imp 5804 89
all 5805
imp 5806 89
imp 5807 89
all 5808
imp 5809 89
imp 5810 89
all 5811
imp 5812 89
imp 5716 5813
imp 5814 89
imp 5711 5815
imp 5816 89
s 2668
+ 5818 1
= 5819 894
imp 5820 89
all 5821
imp 5822 89
imp 5823 191
+ 894 1
= 5825 2668
imp 5826 89
all 5827
imp 5828 89
+ 1119 112
= 5830 2678
* 231 5721
= 169 5832
imp 5833 89
all 5834
imp 5835 89
imp 5836 286
all 5837
all 5838
s 2552
* 5840 5
s 5841
= 902 5842
imp 5843 89
all 5844
imp 5845 89
* 1 5842
+ 5847 435
= 17 5848
imp 5849 89
all 5850
imp 5851 89
imp 5852 89
imp 5846 5853
imp 5854 89
imp 5855 89
imp 5839 5856
imp 5857 89
imp 5858 89
imp 247 5859
imp 5860 89
imp 5861 89
all 5862
imp 5863 89
imp 5864 89
all 5865
imp 5866 89
= 169 5721
imp 5868 89
all 5869
imp 5870 89
imp 5871 286
all 5872
all 5873
* 2772 5
s 5875
= 633 5876
imp 5877 89
all 5878
imp 5879 89
* 1 5876
+ 5881 127
= 17 5882
imp 5883 89
all 5884
imp 5885 89
imp 5886 89
imp 5880 5887
imp 5888 89
imp 5889 89
imp 5874 5890
imp 5891 89
imp 5892 89
imp 247 5893
imp 5894 89
imp 5895 89
all 5896
imp 5897 89
imp 5898 89
all 5899
imp 5900 89
imp 5901 1618
imp 5902 89
imp 5903 89
imp 5867 5904
imp 5905 89
imp 5906 89
imp 5831 5907
imp 5908 89
imp 5909 89
all 5910
imp 5911 89
imp 5912 89
all 5913
imp 5914 89
imp 5915 89
all 5916
imp 5917 89
imp 5918 89
all 5919
imp 5920 89
imp 5829 5921
imp 5922 89
imp 5824 5923
imp 5924 89
* 2228 5
+ 2147 51
* 231 5927
* 5928 1
= 5926 5929
imp 5925 5930
imp 5817 5931
all 5932
spec 2456 590 3030
spec 5933 112 5934
spec 5702 435 5935
s 2317
+ 5937 1
= 5938 5
imp 5939 89
all 5940
imp 5941 89
imp 5942 1102
= 8 2317
imp 5944 89
all 5945
imp 5946 89
= 892 2467
= 169 2147
imp 5949 89
all 5950
imp 5951 89
imp 5952 286
all 5953
all 5954
* 2655 5
s 5956
= 902 5957
imp 5958 89
all 5959
imp 5960 89
* 1 5957
+ 5962 435
= 17 5963
imp 5964 89
all 5965
imp 5966 89
imp 5967 89
imp 5961 5968
imp 5969 89
imp 5970 89
imp 5955 5971
imp 5972 89
imp 5973 89
imp 247 5974
imp 5975 89
imp 5976 89
all 5977
imp 5978 89
imp 5979 89
all 5980
imp 5981 89
imp 965 1190
imp 5983 89
imp 5984 89
imp 5982 5985
imp 5986 89
imp 5987 89
imp 5948 5988
imp 5989 89
imp 5990 89
all 5991
imp 5992 89
imp 5993 89
all 5994
imp 5995 89
imp 5996 89
all 5997
imp 5998 89
imp 5999 89
all 6000
imp 6001 89
imp 5947 6002
imp 6003 89
imp 5943 6004
imp 6005 89
subst 4792 4406 4439 4791 4808
subst 4787 4439 4406 6007 4810
subst 6006 938 4406 6008 3030
mp 5478 5936 6009
mp 2653 6010 3030
subst 4411 4412 4408 5365 6011
* 112 590
+ 112 6013
= 1 4410
* 4439 112
* 4447 127
= 6017 1
* 51 112
* 590 112
+ 6019 6020
* 51 127
* 761 127
+ 6022 6023
= 6024 1
+ 112 6020
+ 127 6023
= 6027 128
spec 4875 112 4876
refl 6026
law 6030
subst 6028 6020 6013 6029 6031
+ 1 6023
= 6024 6033
spec 56 112 3030
refl 6021
law 6036
subst 6034 6019 112 6035 6037
subst 6025 6026 6014 6032 6038
spec 5346 112 5347
subst 6018 6021 6014 6039 6040
= 4410 2471
refl 4407
law 6043
subst 6042 4406 4439 4791 6044
subst 4411 6016 6014 6041 6045
subst 6015 4407 6014 6046 6044
* 112 4439
* 127 4447
= 6049 1
* 112 51
+ 6051 6013
* 127 51
* 127 761
+ 6053 6054
+ 1 6054
= 6055 6056
spec 53 112 3030
refl 6052
law 6059
subst 6057 6051 112 6058 6060
* 127 302
+ 6053 4401
= 6062 6063
* 435 8
* 435 5
* 435 1
+ 6066 6067
= 6065 6068
all 6069
spec 74 112 3030
spec 6070 51 6071
spec 6064 590 6072
subst 6050 6052 6014 6061 6073
= 4404 4401
* 112 938
refl 6076
law 6077
subst 6075 938 4439 4810 6078
subst 4405 6048 6014 6074 6079
subst 4405 6014 4407 6047 6080
subst 4405 4407 4408 6012 6081
subst 4403 938 193 3030 6082
mp 4386 4400 6083
mp 4383 3030 6084
intro 6085
gen 6086
mp 4359 4381 6087
intro 6088
dne 6089
refl 17
law 6091
subst 4356 17 4355 6090 6092
* 4345 4382
= 6094 1
* 5 583
* 1 6096
* 583 590
* 5 6098
* 1 6099
* 1 4418
+ 6101 6101
+ 6100 6102
+ 6100 6103
+ 6100 6104
+ 6100 6105
+ 6097 6106
+ 6097 6107
+ 6097 6108
+ 6097 6109
+ 64 6110
+ 64 6111
= 1 4302
= 4302 1
+ 6098 4817
+ 6098 6115
+ 6098 6116
+ 6098 6117
+ 583 6118
+ 583 6119
+ 583 6120
+ 583 6121
+ 51 6122
+ 51 6123
* 6124 64
* 590 761
+ 6126 4823
+ 6126 6127
+ 6126 6128
+ 6126 6129
+ 590 6130
+ 590 6131
+ 590 6132
+ 590 6133
+ 51 6134
+ 51 6135
* 6136 3126
= 6137 1
* 51 64
* 6123 64
+ 6139 6140
* 51 3126
* 6135 3126
+ 6142 6143
= 6144 1
+ 64 6140
+ 3126 6143
= 6147 3128
= 6143 1
* 6122 64
+ 6139 6150
* 6134 3126
+ 6142 6152
= 6153 1
+ 64 6150
+ 3126 6152
= 6156 3128
= 6152 1
* 583 64
* 6121 64
+ 6159 6160
* 590 3126
* 6133 3126
+ 6162 6163
= 6164 1
+ 6097 6160
* 17 590
* 5 6167
+ 6168 6163
+ 6168 1
= 6169 6170
= 6163 1
* 6120 64
+ 6159 6173
* 6132 3126
+ 6162 6175
= 6176 1
+ 6097 6173
+ 6168 6175
= 6179 6170
= 6175 1
* 6119 64
+ 6159 6182
* 6131 3126
+ 6162 6184
= 6185 1
+ 6097 6182
+ 6168 6184
= 6188 6170
= 6184 1
* 6118 64
+ 6159 6191
* 6130 3126
+ 6162 6193
= 6194 1
+ 6097 6191
+ 6168 6193
= 6197 6170
= 6193 1
* 6098 64
* 6117 64
+ 6200 6201
* 6126 3126
* 6129 3126
+ 6203 6204
= 6205 1
+ 6100 6201
* 17 6126
* 5 6208
+ 6209 6204
+ 6209 1
= 6210 6211
= 6204 1
* 6116 64
+ 6200 6214
* 6128 3126
+ 6203 6216
= 6217 1
+ 6100 6214
+ 6209 6216
= 6220 6211
= 6216 1
* 6115 64
+ 6200 6223
* 6127 3126
+ 6203 6225
= 6226 1
+ 6100 6223
+ 6209 6225
= 6229 6211
= 6225 1
* 4817 64
+ 6200 6232
* 4823 3126
+ 6203 6234
= 6235 1
+ 6100 6232
+ 6209 6234
= 6238 6211
= 6234 1
* 590 64
+ 6241 6241
* 761 3126
+ 6243 6243
= 6244 1
+ 6101 6241
* 5 4441
+ 6247 6243
+ 6247 1
= 6248 6249
= 6243 1
* 1 4848
* 5 4851
= 6253 59
refl 6252
law 6255
subst 6254 4848 4418 4877 6256
* 1 590
* 6258 5
* 5 761
* 6260 1
* 5 4661
= 6261 6262
spec 85 590 3194
spec 6263 5 6264
* 590 1
* 6266 5
* 761 5
* 6268 17
= 6269 2483
spec 4875 1 4876
refl 6267
law 6272
subst 6270 6266 6258 6271 6273
= 1 6269
* 6268 1
* 761 59
= 6276 6277
spec 5211 1 5212
spec 6278 5 6279
subst 6275 6267 6241 6280 6273
subst 6251 6267 6259 6274 6281
subst 6251 6259 6252 6265 6282
subst 6251 6252 6101 6257 6283
refl 6246
law 6285
subst 6250 6241 6101 6284 6286
+ 1 6243
= 6244 6288
refl 6242
law 6290
subst 6289 6241 6101 6284 6291
subst 6245 6246 6102 6287 6292
spec 4889 64 4897
subst 6240 6242 6102 6293 6294
refl 6237
law 6296
subst 6239 6232 6102 6295 6297
+ 1 6234
= 6235 6299
= 6203 1
* 583 6101
* 590 6247
= 6303 1
* 583 4418
* 1 6305
* 590 4441
* 5 6307
= 6308 59
= 6307 1
* 6096 590
* 6167 1
* 17 6266
= 6312 6313
spec 3210 583 3211
spec 6314 590 6315
* 583 5
* 6317 590
* 590 17
* 6319 761
= 6320 4874
= 6266 6258
spec 66 583 3030
spec 6322 5 6323
refl 6318
law 6325
subst 6321 6317 6096 6324 6326
= 1 6320
* 6319 1
* 590 70
= 6329 6330
all 6278
spec 86 583 3030
spec 6332 5 6333
spec 6331 590 6334
subst 6328 6318 6305 6335 6326
subst 6310 6318 6311 6327 6336
subst 6310 6311 6099 6316 6337
refl 6306
law 6339
subst 6309 6305 6099 6338 6340
* 1 583
* 6342 4418
* 4418 1
* 5 6266
= 6344 6345
spec 85 583 3194
spec 6346 4418 6347
* 583 1
* 6349 4418
* 4848 4441
* 1 4441
= 6351 6352
spec 6322 1 6323
refl 6350
law 6355
subst 6353 6349 6342 6354 6356
= 1 6351
* 4848 1
* 590 59
= 6359 6360
spec 6332 1 6333
spec 6361 4418 6362
subst 6358 6350 6302 6363 6356
subst 6304 6350 6343 6357 6364
subst 6304 6343 6306 6348 6365
subst 6304 6306 6100 6341 6366
* 583 6241
* 590 6243
= 6369 6266
refl 6368
law 6371
subst 6370 6241 6101 6284 6372
* 6126 1
* 590 4661
= 6374 6375
spec 6332 590 6333
spec 6376 64 6377
subst 6301 6368 6302 6373 6378
subst 6301 6302 6100 6367 6379
refl 6233
law 6381
subst 6300 6200 6100 6380 6382
subst 6236 6237 6103 6298 6383
* 6127 1
+ 6374 4887
= 6385 6386
* 761 794
+ 6388 5
* 6389 1
* 6388 1
+ 6391 59
= 6390 6392
all 6393
spec 80 6098 3030
spec 6394 4817 6395
spec 6387 64 6396
subst 6231 6233 6103 6384 6397
refl 6228
law 6399
subst 6230 6223 6103 6398 6400
+ 1 6225
= 6226 6402
refl 6224
law 6404
subst 6403 6200 6100 6380 6405
subst 6227 6228 6104 6401 6406
* 6128 1
+ 6374 6385
= 6408 6409
spec 6394 6115 6395
spec 6410 64 6411
subst 6222 6224 6104 6407 6412
refl 6219
law 6414
subst 6221 6214 6104 6413 6415
+ 1 6216
= 6217 6417
refl 6215
law 6419
subst 6418 6200 6100 6380 6420
subst 6218 6219 6105 6416 6421
* 6129 1
+ 6374 6408
= 6423 6424
spec 6394 6116 6395
spec 6425 64 6426
subst 6213 6215 6105 6422 6427
refl 6207
law 6429
subst 6212 6201 6105 6428 6430
+ 1 6204
= 6205 6432
refl 6202
law 6434
subst 6433 6200 6100 6380 6435
subst 6206 6207 6106 6431 6436
* 6130 1
+ 6374 6423
= 6438 6439
spec 6394 6117 6395
spec 6440 64 6441
subst 6199 6202 6106 6437 6442
refl 6196
law 6444
subst 6198 6191 6106 6443 6445
+ 1 6193
= 6194 6447
= 6162 1
* 1 6317
* 5 6319
= 6451 59
refl 6450
law 6453
subst 6452 6317 6096 6324 6454
* 6342 5
spec 6346 5 6347
* 6349 5
* 4848 17
= 6459 2483
refl 6458
law 6461
subst 6460 6349 6342 6354 6462
= 1 6459
spec 6361 5 6362
subst 6464 6458 6159 6465 6462
subst 6449 6458 6456 6463 6466
subst 6449 6456 6450 6457 6467
subst 6449 6450 6097 6455 6468
refl 6192
law 6470
subst 6448 6159 6097 6469 6471
subst 6195 6196 6107 6446 6472
* 6131 1
+ 6266 6438
= 6474 6475
+ 761 5
* 6477 1
+ 4661 59
= 6478 6479
all 6480
spec 80 583 3030
spec 6481 6118 6482
spec 6476 64 6483
subst 6190 6192 6107 6473 6484
refl 6187
law 6486
subst 6189 6182 6107 6485 6487
+ 1 6184
= 6185 6489
refl 6183
law 6491
subst 6490 6159 6097 6469 6492
subst 6186 6187 6108 6488 6493
* 6132 1
+ 6266 6474
= 6495 6496
spec 6481 6119 6482
spec 6497 64 6498
subst 6181 6183 6108 6494 6499
refl 6178
law 6501
subst 6180 6173 6108 6500 6502
+ 1 6175
= 6176 6504
refl 6174
law 6506
subst 6505 6159 6097 6469 6507
subst 6177 6178 6109 6503 6508
* 6133 1
+ 6266 6495
= 6510 6511
spec 6481 6120 6482
spec 6512 64 6513
subst 6172 6174 6109 6509 6514
refl 6166
law 6516
subst 6171 6160 6109 6515 6517
+ 1 6163
= 6164 6519
refl 6161
law 6521
subst 6520 6159 6097 6469 6522
subst 6165 6166 6110 6518 6523
* 6134 1
+ 6266 6510
= 6525 6526
spec 6481 6121 6482
spec 6527 64 6528
subst 6158 6161 6110 6524 6529
refl 6155
law 6531
subst 6157 6150 6110 6530 6532
+ 1 6152
= 6153 6534
spec 56 64 3030
refl 6151
law 6537
subst 6535 6139 64 6536 6538
subst 6154 6155 6111 6533 6539
* 6135 1
+ 55 6525
= 6541 6542
spec 3365 6122 3366
spec 6543 64 6544
subst 6149 6151 6111 6540 6545
refl 6146
law 6547
subst 6148 6140 6111 6546 6548
+ 1 6143
= 6144 6550
refl 6141
law 6552
subst 6551 6139 64 6536 6553
subst 6145 6146 6112 6549 6554
* 6136 1
+ 55 6541
= 6556 6557
spec 3365 6123 3366
spec 6558 64 6559
subst 6138 6141 6112 6555 6560
* 6124 59
* 6136 69
= 6563 6556
refl 6562
law 6565
subst 6564 59 64 3202 6566
* 1 69
= 4302 6568
= 4301 1
+ 583 583
+ 583 6571
+ 583 6572
+ 51 6573
+ 51 6574
* 4439 6575
* 4447 4821
= 6577 1
+ 6575 6118
+ 4821 6130
= 6580 1
+ 6574 6118
+ 51 6582
+ 4820 6130
+ 51 6584
= 6585 302
= 6584 1
+ 6573 6118
+ 51 6588
+ 4819 6130
+ 51 6590
= 6591 302
= 6590 1
+ 6572 6118
+ 583 6594
+ 4818 6130
+ 590 6596
= 6597 2662
= 6596 1
+ 6571 6118
+ 583 6600
+ 4817 6130
+ 590 6602
= 6603 2662
+ 4817 1
+ 590 2662
= 6605 6606
+ 6477 1
+ 761 8
= 6608 6609
all 6610
spec 23 583 3030
spec 6611 583 6612
spec 6607 6118 6613
refl 6601
law 6615
subst 6604 6600 6120 6614 6616
+ 4818 1
+ 590 6605
= 6618 6619
spec 6611 6571 6612
spec 6620 6118 6621
subst 6599 6601 6121 6617 6622
refl 6595
law 6624
subst 6598 6594 6121 6623 6625
+ 4819 1
+ 590 6618
= 6627 6628
spec 6611 6572 6612
spec 6629 6118 6630
subst 6593 6595 6122 6626 6631
refl 6589
law 6633
subst 6592 6588 6122 6632 6634
+ 4820 1
+ 51 6627
= 6636 6637
spec 3476 6573 3477
spec 6638 6118 6639
subst 6587 6589 6123 6635 6640
refl 6583
law 6642
subst 6586 6582 6123 6641 6643
+ 4821 1
+ 51 6636
= 6645 6646
spec 3476 6574 3477
spec 6647 6118 6648
subst 6581 6583 6124 6644 6649
* 51 6575
* 590 6575
+ 6651 6652
* 51 4821
* 761 4821
+ 6654 6655
= 6656 1
+ 6575 6652
+ 4821 6655
= 6659 6645
= 6655 1
+ 6098 590
+ 6098 6662
+ 6098 6663
+ 6098 6664
+ 590 6665
+ 6126 761
+ 6126 6667
+ 6126 6668
+ 6126 6669
+ 761 6670
= 6671 1
+ 590 6664
+ 6098 6673
+ 761 6669
+ 6126 6675
+ 6126 1
= 6676 6677
= 6675 1
+ 590 6663
+ 6098 6680
+ 761 6668
+ 6126 6682
= 6683 6677
= 6682 1
+ 590 6662
+ 6098 6686
+ 761 6667
+ 6126 6688
= 6689 6677
+ 761 6677
+ 6126 2544
= 6691 6692
spec 4985 6098 4986
spec 6693 590 6694
refl 6687
law 6696
subst 6690 6686 6115 6695 6697
spec 6693 6662 6694
subst 6685 6687 6116 6698 6699
refl 6681
law 6701
subst 6684 6680 6116 6700 6702
spec 6693 6663 6694
subst 6679 6681 6117 6703 6704
refl 6674
law 6706
subst 6678 6673 6117 6705 6707
spec 6693 6664 6694
subst 6672 6674 6118 6708 6709
* 590 51
* 590 6574
+ 6711 6712
* 761 51
* 761 4820
+ 6714 6715
= 6716 1
+ 590 6712
+ 761 6715
= 6719 2544
= 6715 1
+ 6098 6098
+ 6098 6722
+ 6098 6723
+ 590 6724
+ 6126 6126
+ 6126 6726
+ 6126 6727
+ 761 6728
= 6729 1
+ 590 6723
+ 6098 6731
+ 761 6727
+ 6126 6733
= 6734 6677
= 6733 1
+ 590 6722
+ 6098 6737
+ 761 6726
+ 6126 6739
= 6740 6677
= 6739 1
+ 590 6098
+ 6098 6743
+ 761 6126
+ 6126 6745
= 6746 6677
spec 4789 6098 4790
refl 6744
law 6749
subst 6747 6743 6662 6748 6750
spec 6693 6098 6694
subst 6742 6744 6663 6751 6752
refl 6738
law 6754
subst 6741 6737 6663 6753 6755
spec 6693 6722 6694
subst 6736 6738 6664 6756 6757
refl 6732
law 6759
subst 6735 6731 6664 6758 6760
spec 6693 6723 6694
subst 6730 6732 6665 6761 6762
* 590 6573
+ 6711 6764
* 761 4819
+ 6714 6766
= 6767 1
+ 590 6764
+ 761 6766
= 6770 2544
= 6766 1
* 590 583
* 590 6572
+ 6773 6774
* 761 590
* 761 4818
+ 6776 6777
= 6778 1
+ 6098 6774
+ 6126 6777
= 6781 6677
= 6777 1
* 590 6571
+ 6773 6784
* 761 4817
+ 6776 6786
= 6787 1
+ 6098 6784
+ 6126 6786
= 6790 6677
= 6786 1
+ 6773 6773
+ 6776 6776
= 6794 1
+ 6098 6773
+ 6126 6776
= 6797 6677
spec 4875 583 4876
refl 6796
law 6800
subst 6798 6773 6098 6799 6801
+ 1 6776
= 6794 6803
refl 6793
law 6805
subst 6804 6773 6098 6799 6806
subst 6795 6796 6722 6802 6807
* 761 2662
+ 6776 4661
= 6809 6810
spec 5233 583 5234
spec 6811 583 6812
subst 6792 6793 6722 6808 6813
refl 6789
law 6815
subst 6791 6784 6722 6814 6816
+ 1 6786
= 6787 6818
refl 6785
law 6820
subst 6819 6773 6098 6799 6821
subst 6788 6789 6723 6817 6822
spec 6811 6571 6812
subst 6783 6785 6723 6823 6824
refl 6780
law 6826
subst 6782 6774 6723 6825 6827
+ 1 6777
= 6778 6829
refl 6775
law 6831
subst 6830 6773 6098 6799 6832
subst 6779 6780 6724 6828 6833
spec 6811 6572 6812
subst 6772 6775 6724 6834 6835
refl 6769
law 6837
subst 6771 6764 6724 6836 6838
+ 1 6766
= 6767 6840
spec 53 590 3030
refl 6765
law 6843
subst 6841 6711 590 6842 6844
subst 6768 6769 6725 6839 6845
* 761 302
+ 6714 4661
= 6847 6848
spec 5233 51 5234
spec 6849 6573 6850
subst 6721 6765 6725 6846 6851
subst 6721 6725 6665 6763 6852
refl 6718
law 6854
subst 6720 6712 6665 6853 6855
+ 1 6715
= 6716 6857
refl 6713
law 6859
subst 6858 6711 590 6842 6860
subst 6717 6718 6666 6856 6861
spec 6849 6574 6850
subst 6661 6713 6666 6862 6863
subst 6661 6666 6118 6710 6864
refl 6658
law 6866
subst 6660 6652 6118 6865 6867
+ 1 6655
= 6656 6869
= 6654 1
* 51 6574
+ 3657 6872
* 51 4820
+ 3657 6874
= 6875 1
+ 51 6872
+ 51 6874
= 6878 302
= 6874 1
* 51 6573
+ 3657 6881
* 51 4819
+ 3657 6883
= 6884 1
+ 51 6881
+ 51 6883
= 6887 302
= 6883 1
* 51 583
* 51 6572
+ 6890 6891
* 51 4818
+ 5036 6893
= 6894 1
+ 583 6891
+ 590 6893
= 6897 2662
= 6893 1
* 51 6571
+ 6890 6900
+ 5036 5027
= 6902 1
+ 583 6900
+ 590 5027
= 6905 2662
= 5027 1
+ 6890 6890
= 5037 1
+ 583 6890
= 5041 2662
spec 56 583 3030
refl 6910
law 6913
subst 6911 6890 583 6912 6914
+ 1 5036
= 5037 6916
refl 6908
law 6918
subst 6917 6890 583 6912 6919
subst 6909 6910 6571 6915 6920
* 51 2662
+ 5036 55
= 6922 6923
spec 3691 583 3692
spec 6924 583 6925
subst 6907 6908 6571 6921 6926
refl 6904
law 6928
subst 6906 6900 6571 6927 6929
+ 1 5027
= 6902 6931
refl 6901
law 6933
subst 6932 6890 583 6912 6934
subst 6903 6904 6572 6930 6935
spec 6924 6571 6925
subst 6899 6901 6572 6936 6937
refl 6896
law 6939
subst 6898 6891 6572 6938 6940
+ 1 6893
= 6894 6942
refl 6892
law 6944
subst 6943 6890 583 6912 6945
subst 6895 6896 6573 6941 6946
spec 6924 6572 6925
subst 6889 6892 6573 6947 6948
refl 6886
law 6950
subst 6888 6881 6573 6949 6951
+ 1 6883
= 6884 6953
refl 6882
law 6955
subst 6954 3657 51 3680 6956
subst 6885 6886 6574 6952 6957
spec 3687 6573 3693
subst 6880 6882 6574 6958 6959
refl 6877
law 6961
subst 6879 6872 6574 6960 6962
+ 1 6874
= 6875 6964
refl 6873
law 6966
subst 6965 3657 51 3680 6967
subst 6876 6877 6575 6963 6968
spec 3687 6574 3693
subst 6871 6873 6575 6969 6970
refl 6653
law 6972
subst 6870 6651 6575 6971 6973
subst 6657 6658 6579 6868 6974
spec 5346 6575 5347
subst 6578 6653 6579 6975 6976
subst 6578 6579 6124 6650 6977
* 4439 4290
* 4447 4296
= 6980 5344
= 4296 1
+ 51 6571
* 3803 6983
= 4963 1
+ 6983 6983
= 4967 1
+ 6571 6983
+ 51 6988
= 4971 302
= 4970 1
+ 51 6572
+ 583 6992
+ 590 302
+ 51 2662
= 6994 6995
+ 5 2544
= 6609 6997
all 6998
spec 34 583 3030
spec 6999 51 7000
spec 6996 6572 7001
+ 583 6983
+ 583 7003
= 4990 2662
spec 6996 6571 7001
refl 7004
law 7007
subst 7005 7003 6992 7006 7008
spec 6607 6983 6613
subst 6991 7004 6993 7009 7010
subst 6991 6993 6574 7002 7011
refl 6989
law 7013
subst 6990 6988 6574 7012 7014
+ 4962 1
+ 51 6605
= 7016 7017
spec 3476 6571 3477
spec 7018 6983 7019
subst 6987 6989 6575 7015 7020
* 51 6983
+ 7022 7022
= 5019 1
+ 6983 7022
= 5023 7016
= 5018 1
+ 3657 6900
= 5028 1
+ 51 6900
= 5032 302
refl 7030
law 7032
subst 7031 6900 6571 6927 7033
= 5028 6931
refl 7028
law 7036
subst 7035 3657 51 3680 7037
subst 7029 7030 6983 7034 7038
spec 3687 6571 3693
subst 7027 7028 6983 7039 7040
refl 7025
law 7042
subst 7026 7022 6983 7041 7043
+ 1 5018
= 5019 7045
refl 7023
law 7047
subst 7046 7022 6983 7041 7048
subst 7024 7025 6986 7044 7049
spec 3837 6983 3838
subst 6985 7023 6986 7050 7051
subst 6985 6986 6575 7021 7052
* 3803 4289
= 5083 3835
= 4295 1
+ 6571 51
= 5087 1
+ 51 583
+ 583 7059
spec 6996 583 7001
+ 583 2215
= 5092 2662
+ 1 590
= 2662 7064
spec 15 583 3030
spec 7065 51 7066
refl 7062
law 7068
subst 7063 2215 7059 7067 7069
spec 6607 51 6613
subst 7058 7062 7060 7070 7071
subst 7058 7060 6983 7061 7072
= 4295 5101
= 2654 1
* 3803 583
= 5104 1
spec 3837 583 3838
subst 7077 6908 6571 6921 7078
= 2654 6258
refl 2135
law 7081
subst 7080 231 3803 3864 7082
subst 7075 7076 6571 7079 7083
refl 4289
law 7085
subst 7074 2135 6571 7084 7086
subst 7056 7057 6983 7073 7087
refl 7054
law 7089
subst 7055 4289 6983 7088 7090
* 1 4295
= 4296 7092
refl 4290
law 7094
subst 7093 231 3803 3864 7095
subst 6982 7054 6984 7091 7096
subst 6982 6984 6575 7053 7097
refl 6979
law 7099
subst 6981 4290 6575 7098 7100
* 1 4296
= 4301 7102
refl 4291
law 7104
subst 7103 938 4439 4810 7105
subst 6570 6979 6576 7101 7106
subst 6570 6576 6124 6978 7107
refl 4292
law 7109
subst 6569 4291 6124 7108 7110
subst 6114 6562 6125 6567 7111
subst 6114 6125 6112 6561 7112
subst 6113 4292 6112 7113 7110
+ 6342 6342
+ 6342 7115
+ 6342 7116
+ 1 7117
+ 1 7118
* 4450 7119
* 4453 4438
= 7121 1
+ 6097 6097
+ 6097 7123
+ 6097 7124
+ 64 7125
+ 64 7126
+ 7127 6106
+ 6168 6168
+ 6168 7129
+ 6168 7130
+ 3126 7131
+ 3126 7132
+ 6247 6247
+ 6209 7134
+ 6209 7135
+ 6209 7136
+ 6209 7137
+ 7133 7138
= 7139 1
+ 7126 6106
+ 64 7141
+ 7132 7138
+ 3126 7143
= 7144 3128
= 7143 1
+ 7125 6106
+ 64 7147
+ 7131 7138
+ 3126 7149
= 7150 3128
= 7149 1
+ 7124 6106
+ 6097 7153
+ 7130 7138
+ 6168 7155
= 7156 6170
= 7155 1
+ 7123 6106
+ 6097 7159
+ 7129 7138
+ 6168 7161
= 7162 6170
+ 7129 1
+ 6168 6170
= 7164 7165
* 112 761
* 17 7167
+ 7168 5
+ 7169 1
+ 7168 8
= 7170 7171
all 7172
spec 23 6097 3030
spec 7173 6097 7174
spec 7166 6106 7175
refl 7160
law 7177
subst 7163 7159 6108 7176 7178
+ 7130 1
+ 6168 7164
= 7180 7181
spec 7173 7123 7174
spec 7182 6106 7183
subst 7158 7160 6109 7179 7184
refl 7154
law 7186
subst 7157 7153 6109 7185 7187
+ 7131 1
+ 6168 7180
= 7189 7190
spec 7173 7124 7174
spec 7191 6106 7192
subst 7152 7154 6110 7188 7193
refl 7148
law 7195
subst 7151 7147 6110 7194 7196
+ 7132 1
+ 3126 7189
= 7198 7199
spec 4041 7125 4042
spec 7200 6106 7201
subst 7146 7148 6111 7197 7202
refl 7142
law 7204
subst 7145 7141 6111 7203 7205
+ 7133 1
+ 3126 7198
= 7207 7208
spec 4041 7126 4042
spec 7209 6106 7210
subst 7140 7142 6112 7206 7211
* 5 7119
* 4418 7119
+ 7213 7214
* 17 4438
* 4441 4438
+ 7216 7217
= 7218 1
+ 7127 7214
+ 7133 7217
= 7221 7207
= 7217 1
+ 6100 6101
+ 6100 7224
+ 6100 7225
+ 6100 7226
+ 6101 7227
+ 6209 6247
+ 6209 7229
+ 6209 7230
+ 6209 7231
+ 6247 7232
= 7233 1
+ 6101 7226
+ 6100 7235
+ 6247 7231
+ 6209 7237
= 7238 6211
= 7237 1
+ 6101 7225
+ 6100 7241
+ 6247 7230
+ 6209 7243
= 7244 6211
= 7243 1
+ 6101 7224
+ 6100 7247
+ 6247 7229
+ 6209 7249
= 7250 6211
+ 6247 6211
+ 6209 6249
= 7252 7253
* 17 4476
+ 7255 8
+ 7255 1
+ 5 7257
= 7256 7258
all 7259
spec 34 6101 3030
spec 7260 6100 7261
spec 7254 6101 7262
refl 7248
law 7264
subst 7251 7247 6103 7263 7265
spec 7254 7224 7262
subst 7246 7248 6104 7266 7267
refl 7242
law 7269
subst 7245 7241 6104 7268 7270
spec 7254 7225 7262
subst 7240 7242 6105 7271 7272
refl 7236
law 7274
subst 7239 7235 6105 7273 7275
spec 7254 7226 7262
subst 7234 7236 6106 7276 7277
* 4418 7118
+ 6344 7279
* 4441 5
* 4441 4437
+ 7281 7282
= 7283 1
+ 6101 7279
+ 6247 7282
= 7286 6249
= 7282 1
+ 6100 6100
+ 6100 7289
+ 6100 7290
+ 6101 7291
+ 6209 6209
+ 6209 7293
+ 6209 7294
+ 6247 7295
= 7296 1
+ 6101 7290
+ 6100 7298
+ 6247 7294
+ 6209 7300
= 7301 6211
= 7300 1
+ 6101 7289
+ 6100 7304
+ 6247 7293
+ 6209 7306
= 7307 6211
= 7306 1
+ 6101 6100
+ 6100 7310
+ 6247 6209
+ 6209 7312
= 7313 6211
+ 1 6247
= 6249 7315
spec 15 6101 3030
spec 7316 6100 7317
refl 7311
law 7319
subst 7314 7310 7224 7318 7320
spec 7254 6100 7262
subst 7309 7311 7225 7321 7322
refl 7305
law 7324
subst 7308 7304 7225 7323 7325
spec 7254 7289 7262
subst 7303 7305 7226 7326 7327
refl 7299
law 7329
subst 7302 7298 7226 7328 7330
spec 7254 7290 7262
subst 7297 7299 7227 7331 7332
* 4418 7117
+ 6344 7334
* 4441 4436
+ 7281 7336
= 7337 1
+ 6101 7334
+ 6247 7336
= 7340 6249
= 7336 1
* 4418 6342
* 4418 7116
+ 7343 7344
* 4441 4418
* 4441 4435
+ 7346 7347
= 7348 1
+ 6100 7344
+ 6209 7347
= 7351 6211
= 7347 1
* 4418 7115
+ 7343 7354
* 4441 4434
+ 7346 7356
= 7357 1
+ 6100 7354
+ 6209 7356
= 7360 6211
= 7356 1
+ 7343 7343
+ 7346 7346
= 7364 1
+ 6100 7343
+ 6209 7346
= 7367 6211
= 7346 1
* 1 6098
* 5 7370
* 5 6126
* 17 7372
= 7373 1
* 64 6098
spec 3193 6098 3195
* 59 6098
* 69 6126
* 1 6126
= 7378 7379
refl 7377
law 7381
subst 7380 59 64 3202 7382
= 1 7378
spec 84 6098 3212
subst 7384 7377 7371 7385 7382
subst 7374 7377 7375 7383 7386
subst 7374 7375 6100 7376 7387
* 590 6342
* 5 7389
* 761 4418
* 17 7391
= 7392 70
= 7391 1
* 1 6773
* 5 6776
= 7396 59
refl 7395
law 7398
subst 7397 6773 6098 6799 7399
* 6258 583
spec 6263 583 6264
* 6266 583
* 6268 590
= 7404 6258
refl 7403
law 7406
subst 7405 6266 6258 6271 7407
= 1 7404
spec 6278 583 6279
subst 7409 7403 7389 7410 7407
subst 7394 7403 7401 7408 7411
subst 7394 7401 7395 7402 7412
subst 7394 7395 7370 7400 7413
refl 7390
law 7415
subst 7393 7389 7370 7414 7416
spec 4663 6342 4664
subst 7369 7390 7371 7417 7418
subst 7369 7371 6100 7388 7419
refl 7366
law 7421
subst 7368 7343 6100 7420 7422
+ 1 7346
= 7364 7424
refl 7363
law 7426
subst 7425 7343 6100 7420 7427
subst 7365 7366 7289 7423 7428
+ 4418 1
* 4441 7430
+ 7346 4660
= 7431 7432
spec 4684 6342 4685
spec 7433 6342 7434
subst 7362 7363 7289 7429 7435
refl 7359
law 7437
subst 7361 7354 7289 7436 7438
+ 1 7356
= 7357 7440
refl 7355
law 7442
subst 7441 7343 6100 7420 7443
subst 7358 7359 7290 7439 7444
spec 7433 7115 7434
subst 7353 7355 7290 7445 7446
refl 7350
law 7448
subst 7352 7344 7290 7447 7449
+ 1 7347
= 7348 7451
refl 7345
law 7453
subst 7452 7343 6100 7420 7454
subst 7349 7350 7291 7450 7455
spec 7433 7116 7434
subst 7342 7345 7291 7456 7457
refl 7339
law 7459
subst 7341 7334 7291 7458 7460
+ 1 7336
= 7337 7462
= 7281 1
* 5 6258
* 17 6260
= 7466 1
* 64 590
spec 3193 590 3195
* 69 761
= 7470 4874
refl 2845
law 7472
subst 7471 59 64 3202 7473
= 1 7470
spec 84 590 3212
subst 7475 2845 7465 7476 7473
subst 7467 2845 7468 7474 7477
subst 7467 7468 6101 7469 7478
* 17 6268
= 7480 70
refl 6345
law 7482
subst 7481 6266 6258 6271 7483
spec 4663 1 4664
subst 7464 6345 7465 7484 7485
subst 7464 7465 6101 7479 7486
refl 7335
law 7488
subst 7463 6344 6101 7487 7489
subst 7338 7339 7292 7461 7490
* 4441 8
+ 7281 4660
= 7492 7493
spec 4684 1 4685
spec 7494 7117 7495
subst 7288 7335 7292 7491 7496
subst 7288 7292 7227 7333 7497
refl 7285
law 7499
subst 7287 7279 7227 7498 7500
+ 1 7282
= 7283 7502
refl 7280
law 7504
subst 7503 6344 6101 7487 7505
subst 7284 7285 7228 7501 7506
spec 7494 7118 7495
subst 7223 7280 7228 7507 7508
subst 7223 7228 6106 7278 7509
refl 7220
law 7511
subst 7222 7214 6106 7510 7512
+ 1 7217
= 7218 7514
= 7216 1
* 5 7118
+ 59 7517
* 17 4437
+ 69 7519
= 7520 1
+ 64 7517
+ 3126 7519
= 7523 3128
= 7519 1
* 5 7117
+ 59 7526
* 17 4436
+ 69 7528
= 7529 1
+ 64 7526
+ 3126 7528
= 7532 3128
= 7528 1
* 5 6342
* 5 7116
+ 7535 7536
* 17 4418
* 17 4435
+ 7538 7539
= 7540 1
+ 6097 7536
+ 6168 7539
= 7543 6170
= 7539 1
* 5 7115
+ 7535 7546
* 17 4434
+ 7538 7548
= 7549 1
+ 6097 7546
+ 6168 7548
= 7552 6170
= 7548 1
+ 7535 7535
+ 7538 7538
= 7556 1
+ 6097 7535
+ 6168 7538
= 7559 6170
= 7538 1
* 64 583
spec 3193 583 3195
* 69 590
= 7564 6258
refl 2045
law 7566
subst 7565 59 64 3202 7567
= 1 7564
spec 84 583 3212
subst 7569 2045 7535 7570 7567
subst 7561 2045 7562 7568 7571
subst 7561 7562 6097 7563 7572
refl 7558
law 7574
subst 7560 7535 6097 7573 7575
+ 1 7538
= 7556 7577
refl 7555
law 7579
subst 7578 7535 6097 7573 7580
subst 7557 7558 7123 7576 7581
* 17 7430
+ 7538 70
= 7583 7584
spec 3619 6342 3620
spec 7585 6342 7586
subst 7554 7555 7123 7582 7587
refl 7551
law 7589
subst 7553 7546 7123 7588 7590
+ 1 7548
= 7549 7592
refl 7547
law 7594
subst 7593 7535 6097 7573 7595
subst 7550 7551 7124 7591 7596
spec 7585 7115 7586
subst 7545 7547 7124 7597 7598
refl 7542
law 7600
subst 7544 7536 7124 7599 7601
+ 1 7539
= 7540 7603
refl 7537
law 7605
subst 7604 7535 6097 7573 7606
subst 7541 7542 7125 7602 7607
spec 7585 7116 7586
subst 7534 7537 7125 7608 7609
refl 7531
law 7611
subst 7533 7526 7125 7610 7612
+ 1 7528
= 7529 7614
refl 7527
law 7616
subst 7615 59 64 3202 7617
subst 7530 7531 7126 7613 7618
spec 3619 1 3620
spec 72 7117 7620
subst 7525 7527 7126 7619 7621
refl 7522
law 7623
subst 7524 7517 7126 7622 7624
+ 1 7519
= 7520 7626
refl 7518
law 7628
subst 7627 59 64 3202 7629
subst 7521 7522 7127 7625 7630
spec 72 7118 7620
subst 7516 7518 7127 7631 7632
refl 7215
law 7634
subst 7515 7213 7127 7633 7635
subst 7219 7220 7128 7513 7636
* 4453 1
+ 70 4660
= 7638 7639
spec 3268 4418 3269
spec 7640 7119 7641
subst 7122 7215 7128 7637 7642
subst 7122 7128 6112 7212 7643
* 4450 4355
* 4453 4382
= 7646 7638
= 4382 1
* 6575 1
= 4822 1
* 6574 1
+ 55 7651
= 4831 1
+ 1 7651
= 4835 8
= 4830 1
* 6573 1
+ 55 7657
= 4840 1
+ 1 7657
= 4844 8
= 4839 1
* 6572 1
+ 6349 7663
= 4850 1
+ 6342 7663
= 4855 7430
= 4849 1
* 6571 1
+ 6349 7669
= 4860 1
+ 6342 7669
= 4864 7430
= 4859 1
+ 6349 6349
= 4868 1
+ 6342 6349
= 4871 7430
refl 7677
law 7679
subst 7678 6349 6342 6354 7680
+ 1 4848
= 4868 7682
refl 7675
law 7684
subst 7683 6349 6342 6354 7685
subst 7676 7677 7115 7681 7686
* 4817 1
+ 6266 6266
= 7688 7689
spec 6481 583 6482
spec 7690 1 7691
subst 7674 7675 7115 7687 7692
refl 7672
law 7694
subst 7673 7669 7115 7693 7695
+ 1 4859
= 4860 7697
refl 7670
law 7699
subst 7698 6349 6342 6354 7700
subst 7671 7672 7116 7696 7701
* 4818 1
+ 6266 7688
= 7703 7704
spec 6481 6571 6482
spec 7705 1 7706
subst 7668 7670 7116 7702 7707
refl 7666
law 7709
subst 7667 7663 7116 7708 7710
+ 1 4849
= 4850 7712
refl 7664
law 7714
subst 7713 6349 6342 6354 7715
subst 7665 7666 7117 7711 7716
* 4819 1
+ 6266 7703
= 7718 7719
spec 6481 6572 6482
spec 7720 1 7721
subst 7662 7664 7117 7717 7722
refl 7660
law 7724
subst 7661 7657 7117 7723 7725
+ 1 4839
= 4840 7727
refl 7658
law 7729
subst 7728 55 1 3353 7730
subst 7659 7660 7118 7726 7731
* 4820 1
+ 55 7718
= 7733 7734
spec 3365 6573 3366
spec 7735 1 7736
subst 7656 7658 7118 7732 7737
refl 7654
law 7739
subst 7655 7651 7118 7738 7740
+ 1 4830
= 4831 7742
refl 7652
law 7744
subst 7743 55 1 3353 7745
subst 7653 7654 7119 7741 7746
* 4821 1
+ 55 7733
= 7748 7749
spec 3365 6574 3366
spec 7750 1 7751
subst 7650 7652 7119 7747 7752
= 4382 64
refl 4355
law 7755
subst 7754 4290 6575 7098 7756
subst 7648 7649 7119 7753 7757
refl 7645
law 7759
subst 7647 4355 7119 7758 7760
* 1 4382
= 6094 7762
* 939 4355
refl 7764
law 7765
subst 7763 939 4450 5352 7766
subst 6095 7645 7120 7761 7767
subst 6095 7120 6112 7644 7768
subst 6095 6112 4292 7114 7769
subst 4354 4355 17 6093 7770
subst 4343 939 435 4352 7771
refl 2990
law 7773
subst 4342 2990 4292 7772 7774
* 2755 1
+ 7776 4336
= 4337 7777
= 1 4285
* 1 435
= 7780 4308
= 1 127
= 903 193
imp 7783 89
all 7784
= 938 0
imp 7786 89
spec 198 938 3030
= 0 938
= 302 903
imp 7790 89
all 7791
imp 7792 89
spec 4370 938 4371
spec 306 590 3030
mp 7793 7794 7795
= 1 903
refl 938
law 7798
subst 7797 938 0 3030 7799
mp 7789 7796 7800
intro 7801
mp 7787 7788 7802
* 5928 112
* 7804 193
= 4393 7805
= 435 7804
imp 7806 7807
* 583 193
= 7809 221
= 583 5
imp 7810 7811
all 7812
spec 229 127 3030
spec 7813 4388 7814
spec 7808 1 7815
* 7804 1
= 6067 7817
* 435 1043
= 7819 1
* 2228 435
= 7821 1
* 4306 583
* 7804 1043
= 5929 7824
= 1 590
* 1043 112
= 1 7827
refl 4345
law 7829
subst 7828 4345 583 3030 7830
refl 583
law 7832
subst 7826 583 4345 7831 7833
* 5928 7827
= 7835 1
+ 4441 4463
+ 17 7837
+ 17 7838
= 1 7824
= 7824 1
+ 4476 4476
+ 4476 7842
+ 4476 7843
+ 112 7844
+ 112 7845
+ 51 794
* 7846 7847
= 7848 1
+ 112 4476
+ 4548 4548
+ 4548 7851
+ 4548 7852
+ 4476 7853
+ 4476 7854
+ 4476 7855
+ 4476 7856
+ 4476 7857
+ 112 7858
+ 7850 7859
= 7860 1
+ 4476 7859
+ 112 7862
= 7863 113
+ 4476 113
+ 112 4478
= 7865 7866
* 127 894
+ 7868 8
+ 7868 1
+ 5 7870
= 7869 7871
all 7872
spec 34 4441 3030
spec 7873 17 7874
spec 7867 4463 7875
refl 4470
law 7877
subst 7864 4469 7838 7876 7878
+ 7850 1
= 7880 7866
+ 127 5
+ 7882 1
+ 127 8
= 7883 7884
all 7885
spec 23 17 3030
spec 7886 4441 7887
spec 7881 4464 7888
subst 7861 4470 7839 7879 7889
* 112 7847
* 7845 7847
+ 7891 7892
= 7893 1
+ 7850 7892
= 7895 7880
= 7892 1
+ 4453 4462
spec 7881 4462 7888
* 7844 7847
+ 7891 7900
= 7901 1
+ 7850 7900
= 7903 7880
= 7900 1
+ 4476 4548
+ 4476 7852
+ 4476 7907
+ 4476 7908
+ 7906 7909
= 7910 1
+ 4548 7909
+ 4476 7912
= 7913 4478
= 7912 1
+ 4548 7908
+ 4476 7916
= 7917 4478
= 7916 1
+ 4548 7907
+ 4476 7920
= 7921 4478
+ 4548 4478
+ 4476 4550
= 7923 7924
* 894 894
* 127 7926
+ 7927 8
+ 7927 1
+ 5 7929
= 7928 7930
all 7931
spec 34 4455 3030
spec 7932 4441 7933
spec 7925 4457 7934
refl 4541
law 7936
subst 7922 4540 4459 7935 7937
spec 7925 4521 7934
subst 7919 4541 4460 7938 7939
refl 4535
law 7941
subst 7918 4534 4460 7940 7942
spec 7925 4522 7934
subst 7915 4535 4461 7943 7944
refl 4529
law 7946
subst 7914 4528 4461 7945 7947
+ 7906 1
= 7949 7924
+ 7868 5
+ 7951 1
= 7952 7869
all 7953
spec 23 4441 3030
spec 7954 4455 7955
spec 7950 4523 7956
subst 7911 4529 4462 7948 7957
* 4476 7847
* 7843 7847
+ 7959 7960
= 7961 1
+ 7906 7960
= 7963 7949
= 7960 1
+ 4476 7851
+ 4476 7966
+ 7906 7967
= 7968 1
+ 4548 7967
+ 4476 7970
= 7971 4478
= 7970 1
+ 4548 7966
+ 4476 7974
= 7975 4478
spec 7925 4456 7934
refl 4607
law 7978
subst 7976 4606 4521 7977 7979
spec 7925 4594 7934
subst 7973 4607 4522 7980 7981
refl 4601
law 7983
subst 7972 4600 4522 7982 7984
spec 7950 4595 7956
subst 7969 4601 4523 7985 7986
* 7842 7847
+ 7959 7988
= 7989 1
+ 7906 7988
= 7991 7949
= 7988 1
+ 7906 7906
= 7994 1
+ 4548 7906
+ 4476 7996
= 7997 4478
spec 7925 4455 7934
refl 4635
law 8000
subst 7998 4634 4594 7999 8001
spec 7950 4520 7956
subst 7995 4635 4595 8002 8003
+ 7959 7959
= 8005 1
+ 7906 7959
= 8007 7949
= 7959 1
* 4476 51
* 4476 794
+ 8010 8011
= 8012 1
+ 4476 8011
= 8014 4478
* 112 4892
= 4681 8016
* 127 5
* 8018 1
* 127 59
= 8019 8020
all 8021
spec 86 17 3030
spec 8022 761 8023
spec 8017 761 8024
refl 4658
law 8026
subst 8015 4654 4455 8025 8027
+ 1 8011
= 8012 8029
spec 53 4441 3030
refl 4655
law 8032
subst 8030 4653 4441 8031 8033
subst 8013 4658 4520 8028 8034
* 4476 302
+ 8010 4681
= 8036 8037
* 7868 8
* 7868 5
* 7868 1
+ 8040 8041
= 8039 8042
all 8043
spec 74 4441 3030
spec 8044 51 8045
spec 8038 761 8046
subst 8009 4655 4520 8035 8047
refl 4647
law 8049
subst 8008 4583 4520 8048 8050
+ 1 7959
= 8005 8052
refl 4644
law 8054
subst 8053 4583 4520 8048 8055
subst 8006 4647 4630 8051 8056
* 7842 1
+ 4681 4681
= 8058 8059
* 7951 1
+ 8041 59
= 8061 8062
all 8063
spec 80 4441 3030
spec 8064 4441 8065
spec 8060 4447 8066
subst 7993 4644 4630 8057 8067
subst 7993 4630 4595 8004 8068
refl 4626
law 8070
subst 7992 4622 4595 8069 8071
+ 1 7988
= 7989 8073
refl 4623
law 8075
subst 8074 4583 4520 8048 8076
subst 7990 4626 4596 8072 8077
* 7843 1
+ 4681 8058
= 8079 8080
spec 8064 4442 8065
spec 8081 4447 8082
subst 7965 4623 4596 8078 8083
subst 7965 4596 4523 7987 8084
refl 4588
law 8086
subst 7964 4584 4523 8085 8087
+ 1 7960
= 7961 8089
refl 4585
law 8091
subst 8090 4583 4520 8048 8092
subst 7962 4588 4524 8088 8093
* 7844 1
+ 4681 8079
= 8095 8096
spec 8064 4443 8065
spec 8097 4447 8098
subst 7905 4585 4524 8094 8099
subst 7905 4524 4462 7958 8100
refl 4512
law 8102
subst 7904 4508 4462 8101 8103
+ 1 7900
= 7901 8105
= 7891 1
+ 6051 4476
+ 1 4476
= 8108 8109
spec 53 17 3030
refl 4749
law 8112
subst 8110 3597 17 8111 8113
* 112 302
+ 6051 324
= 8115 8116
* 127 8
+ 8018 4401
= 8118 8119
all 8120
spec 74 17 3030
spec 8121 51 8122
spec 8117 761 8123
subst 8107 4749 4453 8114 8124
refl 4509
law 8126
subst 8106 4496 4453 8125 8127
subst 7902 4512 7898 8104 8128
* 7845 1
+ 324 8095
= 8130 8131
* 7882 1
+ 4401 59
= 8133 8134
all 8135
spec 80 17 3030
spec 8136 4444 8137
spec 8132 4447 8138
subst 7897 4509 7898 8129 8139
subst 7897 7898 4464 7899 8140
refl 4501
law 8142
subst 7896 4497 4464 8141 8143
+ 1 7892
= 7893 8145
refl 4498
law 8147
subst 8146 4496 4453 8125 8148
subst 7894 4501 4465 8144 8149
* 7846 1
+ 324 8130
= 8151 8152
spec 8136 4445 8137
spec 8153 4447 8154
subst 7849 4498 4465 8150 8155
subst 7849 4465 7839 7890 8156
* 7846 1043
= 8158 8151
= 1043 1
+ 1 794
= 4982 8161
spec 15 761 3030
spec 8162 51 8163
= 1 2228
= 2228 1
+ 794 0
s 8167
= 8168 193
add0 761
law 8170
refl 4797
law 8172
subst 8169 4796 761 8171 8173
addS 761 0
law 8175
subst 8166 4797 903 8174 8176
refl 4409
law 8178
subst 8165 4409 903 8177 8179
subst 8160 4409 4447 8164 8180
refl 4785
law 8182
subst 8159 903 4447 8181 8183
* 1 1043
= 7824 8185
= 7804 1
+ 794 794
+ 794 8188
+ 794 8189
+ 51 8190
+ 51 8191
* 8192 112
= 8193 1
* 8191 112
+ 6019 8195
= 8196 1
+ 112 8195
= 8198 113
= 8195 1
* 8190 112
+ 6019 8201
= 8202 1
+ 112 8201
= 8204 113
= 8201 1
* 794 112
* 8189 112
+ 8207 8208
= 8209 1
+ 4476 8208
= 8211 4478
= 8208 1
* 8188 112
+ 8207 8214
= 8215 1
+ 4476 8214
= 8217 4478
= 8214 1
+ 8207 8207
= 8220 1
+ 4476 8207
= 8222 4478
* 1 794
= 4892 8224
spec 66 761 3030
spec 8225 17 8226
refl 4872
law 8228
subst 8223 4851 4441 8227 8229
+ 1 8207
= 8220 8231
refl 4869
law 8233
subst 8232 4851 4441 8227 8234
subst 8221 4872 4442 8230 8235
* 8188 1
+ 4892 4892
= 8237 8238
+ 894 5
* 8240 1
* 894 1
+ 8242 59
= 8241 8243
all 8244
spec 80 761 3030
spec 8245 761 8246
spec 8239 17 8247
subst 8219 4869 4442 8236 8248
refl 4865
law 8250
subst 8218 4861 4442 8249 8251
+ 1 8214
= 8215 8253
refl 4862
law 8255
subst 8254 4851 4441 8227 8256
subst 8216 4865 4443 8252 8257
* 8189 1
+ 4892 8237
= 8259 8260
spec 8245 4823 8246
spec 8261 17 8262
subst 8213 4862 4443 8258 8263
refl 4856
law 8265
subst 8212 4852 4443 8264 8266
+ 1 8208
= 8209 8268
refl 4853
law 8270
subst 8269 4851 4441 8227 8271
subst 8210 4856 4444 8267 8272
* 8190 1
+ 4892 8259
= 8274 8275
spec 8245 4824 8246
spec 8276 17 8277
subst 8206 4853 4444 8273 8278
refl 4845
law 8280
subst 8205 4841 4444 8279 8281
+ 1 8201
= 8202 8283
spec 56 17 3030
refl 4842
law 8286
subst 8284 3668 17 8285 8287
subst 8203 4845 4445 8282 8288
* 8191 1
+ 55 8274
= 8290 8291
spec 3365 4825 3366
spec 8292 17 8293
subst 8200 4842 4445 8289 8294
refl 4836
law 8296
subst 8199 4832 4445 8295 8297
+ 1 8195
= 8196 8299
refl 4833
law 8301
subst 8300 3668 17 8285 8302
subst 8197 4836 4446 8298 8303
* 8192 1
+ 55 8290
= 8305 8306
spec 3365 4826 3366
spec 8307 17 8308
subst 8194 4833 4446 8304 8309
= 7804 2473
= 5928 1
+ 51 8188
* 3803 8313
= 8314 1
+ 8313 8313
= 8316 1
+ 8188 8313
+ 51 8318
= 8319 302
= 8318 1
+ 51 4824
+ 761 8322
+ 794 302
+ 51 4982
= 8324 8325
+ 894 8
+ 5 5825
= 8327 8328
all 8329
spec 34 761 3030
spec 8330 51 8331
spec 8326 4824 8332
+ 794 8313
+ 794 8334
= 8335 4982
spec 8326 4823 8332
refl 4992
law 8338
subst 8336 4991 8322 8337 8339
+ 8188 1
+ 794 4982
= 8341 8342
+ 8240 1
= 8344 8327
all 8345
spec 23 761 3030
spec 8346 761 8347
spec 8343 4964 8348
subst 8321 4992 8323 8340 8349
subst 8321 8323 4826 8333 8350
refl 4973
law 8352
subst 8320 4972 4826 8351 8353
+ 8313 1
+ 51 8341
= 8355 8356
spec 3476 4823 3477
spec 8357 4964 8358
subst 8317 4973 4827 8354 8359
* 51 8313
+ 8361 8361
= 8362 1
+ 8313 8361
= 8364 8355
= 8361 1
* 51 8188
+ 3657 8367
= 8368 1
+ 51 8367
= 8370 302
= 8367 1
* 51 794
+ 8373 8373
= 8374 1
+ 794 8373
= 8376 4982
spec 56 761 3030
refl 5042
law 8379
subst 8377 5038 761 8378 8380
+ 1 8373
= 8374 8382
refl 5039
law 8384
subst 8383 5038 761 8378 8385
subst 8375 5042 4823 8381 8386
* 51 4982
+ 8373 55
= 8388 8389
spec 3691 761 3692
spec 8390 761 8391
subst 8372 5039 4823 8387 8392
refl 5033
law 8394
subst 8371 5029 4823 8393 8395
+ 1 8367
= 8368 8397
refl 5030
law 8399
subst 8398 3657 51 3680 8400
subst 8369 5033 4964 8396 8401
spec 3687 4823 3693
subst 8366 5030 4964 8402 8403
refl 5024
law 8405
subst 8365 5020 4964 8404 8406
+ 1 8361
= 8362 8408
refl 5021
law 8410
subst 8409 5020 4964 8404 8411
subst 8363 5024 4968 8407 8412
spec 3837 4964 3838
subst 8315 5021 4968 8413 8414
subst 8315 4968 4827 8360 8415
* 3803 5927
= 8417 3835
= 5927 1
+ 8188 51
= 8420 1
+ 761 4447
spec 8326 761 8332
+ 794 2228
= 8424 4982
refl 5093
law 8426
subst 8425 4409 4447 8164 8427
spec 8343 51 8348
subst 8421 5093 8422 8428 8429
subst 8421 8422 4964 8423 8430
= 5927 5101
= 2147 1
* 3803 794
= 8434 1
spec 3837 761 3838
subst 8435 5039 4823 8387 8436
= 2147 8224
refl 2535
law 8439
subst 8438 231 3803 3864 8440
subst 8433 5105 4823 8437 8441
refl 4305
law 8443
subst 8432 2535 4823 8442 8444
subst 8419 5088 4964 8431 8445
refl 5084
law 8447
subst 8418 4305 4964 8446 8448
* 1 5927
= 5928 8450
refl 4306
law 8452
subst 8451 231 3803 3864 8453
subst 8312 5084 4965 8449 8454
subst 8312 4965 4827 8416 8455
refl 4388
law 8457
subst 8311 4306 4827 8456 8458
subst 8187 4828 4446 8310 8459
refl 4414
law 8461
subst 8186 4388 4446 8460 8462
subst 7841 4785 4448 8184 8463
subst 7841 4448 7839 8157 8464
subst 7840 4414 7839 8465 8462
* 8192 7850
= 8467 1
* 51 7850
* 8191 7850
+ 8469 8470
= 8471 1
+ 7850 8470
= 8473 7880
= 8470 1
* 8190 7850
+ 8469 8476
= 8477 1
+ 7850 8476
= 8479 7880
= 8476 1
* 794 7850
* 8189 7850
+ 8482 8483
= 8484 1
+ 7906 8483
= 8486 7949
= 8483 1
* 8188 7850
+ 8482 8489
= 8490 1
+ 7906 8489
= 8492 7949
= 8489 1
+ 8482 8482
= 8495 1
+ 7906 8482
= 8497 7949
= 8482 1
* 794 4476
+ 8207 8500
= 8501 1
+ 4476 8500
= 8503 4478
= 8500 1
* 8207 794
= 8506 8224
refl 5198
law 8508
subst 8507 4851 4441 8227 8509
= 1 8506
* 8207 1
* 794 324
= 8512 8513
* 894 5
* 8515 1
* 894 59
= 8516 8517
all 8518
spec 86 761 3030
spec 8519 17 8520
spec 8514 761 8521
subst 8511 5198 5190 8522 8509
subst 8505 5198 4654 8510 8523
subst 8505 4654 4455 8025 8524
refl 5194
law 8526
subst 8504 5190 4455 8525 8527
+ 1 8500
= 8501 8529
refl 5191
law 8531
subst 8530 4851 4441 8227 8532
subst 8502 5194 4520 8528 8533
* 794 113
+ 8207 4892
= 8535 8536
* 894 8
+ 8515 8242
= 8538 8539
all 8540
spec 74 761 3030
spec 8541 17 8542
spec 8537 4441 8543
subst 8499 5191 4520 8534 8544
refl 5185
law 8546
subst 8498 5164 4520 8545 8547
+ 1 8482
= 8495 8549
refl 5182
law 8551
subst 8550 5164 4520 8545 8552
subst 8496 5185 4630 8548 8553
spec 8239 4453 8247
subst 8494 5182 4630 8554 8555
subst 8494 4630 4595 8004 8556
refl 5178
law 8558
subst 8493 5174 4595 8557 8559
+ 1 8489
= 8490 8561
refl 5175
law 8563
subst 8562 5164 4520 8545 8564
subst 8491 5178 4596 8560 8565
spec 8261 4453 8262
subst 8488 5175 4596 8566 8567
subst 8488 4596 4523 7987 8568
refl 5169
law 8570
subst 8487 5165 4523 8569 8571
+ 1 8483
= 8484 8573
refl 5166
law 8575
subst 8574 5164 4520 8545 8576
subst 8485 5169 4524 8572 8577
spec 8276 4453 8277
subst 8481 5166 4524 8578 8579
subst 8481 4524 4462 7958 8580
refl 5158
law 8582
subst 8480 5154 4462 8581 8583
+ 1 8476
= 8477 8585
= 8469 1
* 51 4476
+ 6019 8588
= 8589 1
+ 112 8588
= 8591 113
spec 56 4441 3030
refl 5286
law 8594
subst 8592 5282 4441 8593 8595
+ 1 8588
= 8589 8597
refl 5283
law 8599
subst 8598 3668 17 8285 8600
subst 8590 5286 4453 8596 8601
* 51 113
+ 6019 55
= 8603 8604
spec 3691 17 3692
spec 8605 4441 8606
subst 8587 5283 4453 8602 8607
refl 5155
law 8609
subst 8586 5144 4453 8608 8610
subst 8478 5158 7898 8584 8611
spec 8292 4453 8293
subst 8475 5155 7898 8612 8613
subst 8475 7898 4464 7899 8614
refl 5149
law 8616
subst 8474 5145 4464 8615 8617
+ 1 8470
= 8471 8619
refl 5146
law 8621
subst 8620 5144 4453 8608 8622
subst 8472 5149 4465 8618 8623
spec 8307 4453 8308
subst 8468 5146 4465 8624 8625
subst 8468 4465 7839 7890 8626
* 8192 7827
= 8628 8305
= 7827 1
* 7847 112
= 8631 1
+ 6019 8207
= 8633 1
+ 112 8207
= 8635 113
refl 5334
law 8637
subst 8636 4851 4441 8227 8638
= 8633 8231
refl 5331
law 8641
subst 8640 3668 17 8285 8642
subst 8634 5334 4453 8639 8643
* 7847 1
+ 55 4892
= 8645 8646
spec 3365 761 3366
spec 8647 17 8648
subst 8632 5331 4453 8644 8649
= 7827 2473
subst 8651 903 4447 8181 7830
subst 8630 5328 4453 8650 8652
refl 5324
law 8654
subst 8629 4345 4453 8653 8655
* 1 7827
= 7835 8657
refl 4416
law 8659
subst 8658 4306 4827 8456 8660
subst 7836 5324 5139 8656 8661
subst 7836 5139 7839 8627 8662
subst 7836 7839 4414 8466 8663
subst 7825 4345 583 7834 8664
= 583 0
imp 5597 8666
* 59 894
= 8668 17
imp 8669 89
imp 999 8670
imp 8671 89
imp 8672 89
imp 5675 8673
imp 8674 89
imp 8675 89
imp 5641 8676
imp 8677 89
imp 8678 89
imp 5605 8679
imp 8680 89
imp 8681 89
all 8682
imp 8683 89
imp 8684 89
all 8685
imp 8686 89
imp 8687 89
all 8688
imp 8689 89
imp 8690 89
all 8691
imp 8692 89
imp 5602 8693
imp 8694 89
imp 8667 8695
imp 8696 89
imp 5710 2542
imp 5793 2629
imp 8699 89
imp 8700 89
imp 5758 8701
imp 8702 89
imp 8703 89
imp 5720 8704
imp 8705 89
imp 8706 89
all 8707
imp 8708 89
imp 8709 89
all 8710
imp 8711 89
imp 8712 89
all 8713
imp 8714 89
imp 8715 89
all 8716
imp 8717 89
imp 5716 8718
imp 8719 89
imp 8698 8720
imp 8721 89
= 7821 5929
imp 5925 8723
imp 8722 8724
s 2220
+ 8726 1
= 8727 2219
imp 8728 89
all 8729
imp 8730 89
imp 8731 1461
+ 2219 1
= 8733 2220
imp 8734 89
all 8735
imp 8736 89
+ 5390 112
= 8738 5391
v n19
+ 8740 51
* 231 8741
= 169 8742
imp 8743 89
all 8744
imp 8745 89
imp 8746 286
all 8747
all 8748
s 5496
* 8750 5
s 8751
= 902 8752
imp 8753 89
all 8754
imp 8755 89
* 1 8752
+ 8757 435
= 17 8758
imp 8759 89
all 8760
imp 8761 89
imp 8762 89
imp 8756 8763
imp 8764 89
imp 8765 89
imp 8749 8766
imp 8767 89
imp 8768 89
imp 247 8769
imp 8770 89
imp 8771 89
all 8772
imp 8773 89
imp 8774 89
all 8775
imp 8776 89
= 169 8741
imp 8778 89
all 8779
imp 8780 89
imp 8781 286
all 8782
all 8783
s 5495
* 8785 5
s 8786
= 633 8787
imp 8788 89
all 8789
imp 8790 89
* 1 8787
+ 8792 127
= 17 8793
imp 8794 89
all 8795
imp 8796 89
imp 8797 89
imp 8791 8798
imp 8799 89
imp 8800 89
imp 8784 8801
imp 8802 89
imp 8803 89
imp 247 8804
imp 8805 89
imp 8806 89
all 8807
imp 8808 89
imp 8809 89
all 8810
imp 8811 89
imp 8812 1544
imp 8813 89
imp 8814 89
imp 8777 8815
imp 8816 89
imp 8817 89
imp 8739 8818
imp 8819 89
imp 8820 89
all 8821
imp 8822 89
imp 8823 89
all 8824
imp 8825 89
imp 8826 89
all 8827
imp 8828 89
imp 8829 89
all 8830
imp 8831 89
imp 8737 8832
imp 8833 89
imp 8732 8834
imp 8835 89
+ 2139 1
= 8837 1035
imp 8838 89
all 8839
imp 8840 89
imp 8841 191
+ 1035 1
= 8843 2138
imp 8844 89
all 8845
imp 8846 89
+ 1148 112
= 8848 2560
* 231 8740
= 169 8850
imp 8851 89
all 8852
imp 8853 89
imp 8854 286
all 8855
all 8856
s 5606
* 8858 5
s 8859
= 902 8860
imp 8861 89
all 8862
imp 8863 89
* 1 8860
+ 8865 435
= 17 8866
imp 8867 89
all 8868
imp 8869 89
imp 8870 89
imp 8864 8871
imp 8872 89
imp 8873 89
imp 8857 8874
imp 8875 89
imp 8876 89
imp 247 8877
imp 8878 89
imp 8879 89
all 8880
imp 8881 89
imp 8882 89
all 8883
imp 8884 89
= 169 8740
imp 8886 89
all 8887
imp 8888 89
imp 8889 286
all 8890
all 8891
s 5494
* 8893 5
s 8894
= 633 8895
imp 8896 89
all 8897
imp 8898 89
* 1 8895
+ 8900 127
= 17 8901
imp 8902 89
all 8903
imp 8904 89
imp 8905 89
imp 8899 8906
imp 8907 89
imp 8908 89
imp 8892 8909
imp 8910 89
imp 8911 89
imp 247 8912
imp 8913 89
imp 8914 89
all 8915
imp 8916 89
imp 8917 89
all 8918
imp 8919 89
imp 8920 1618
imp 8921 89
imp 8922 89
imp 8885 8923
imp 8924 89
imp 8925 89
imp 8849 8926
imp 8927 89
imp 8928 89
all 8929
imp 8930 89
imp 8931 89
all 8932
imp 8933 89
imp 8934 89
all 8935
imp 8936 89
imp 8937 89
all 8938
imp 8939 89
imp 8847 8940
imp 8941 89
imp 8842 8942
imp 8943 89
* 5703 5
+ 2668 51
* 231 8946
* 8947 1
= 8945 8948
imp 8944 8949
imp 8836 8950
all 8951
spec 2456 761 3030
spec 8952 127 8953
spec 8725 583 8954
imp 5942 2542
imp 965 2629
imp 8957 89
imp 8958 89
imp 5982 8959
imp 8960 89
imp 8961 89
imp 5948 8962
imp 8963 89
imp 8964 89
all 8965
imp 8966 89
imp 8967 89
all 8968
imp 8969 89
imp 8970 89
all 8971
imp 8972 89
imp 8973 89
all 8974
imp 8975 89
imp 5947 8976
imp 8977 89
imp 8956 8978
imp 8979 89
subst 8165 4409 4447 8164 8179
subst 8160 4447 4409 8981 8181
subst 8980 903 4409 8982 3030
mp 5592 8955 8983
mp 8697 8984 3030
subst 7822 7823 4414 8665 8985
+ 127 6054
= 1 7821
* 7847 435
= 8989 1
* 51 435
* 794 435
+ 8991 8992
= 8993 1
+ 435 8992
+ 435 1
= 8995 8996
spec 8225 127 8226
refl 6027
law 8999
subst 8997 6023 6054 8998 9000
+ 1 8992
= 8993 9002
spec 56 127 3030
refl 6024
law 9005
subst 9003 6022 127 9004 9006
subst 8994 6027 8987 9001 9007
spec 8647 127 8648
subst 8990 6024 8987 9008 9009
= 7821 7780
refl 4410
law 9012
subst 9011 4409 4447 8164 9013
subst 7822 6017 8987 9010 9014
subst 8988 4410 8987 9015 9013
* 435 7847
= 9017 1
* 435 51
* 435 794
+ 9019 9020
+ 1 9020
= 9021 9022
spec 53 127 3030
refl 6055
law 9025
subst 9023 6053 127 9024 9026
* 435 302
+ 9019 6067
= 9028 9029
* 583 8
+ 6317 6349
= 9031 9032
all 9033
spec 74 127 3030
spec 9034 51 9035
spec 9030 761 9036
subst 9018 6055 8987 9027 9037
= 7819 6067
refl 4404
law 9040
subst 9039 903 4447 8181 9041
subst 7820 6049 8987 9038 9042
subst 7820 8987 4410 9016 9043
subst 7820 4410 4414 8986 9044
subst 7818 903 193 3030 9045
mp 4390 7816 9046
mp 4391 3030 9047
intro 9048
gen 9049
mp 7785 7803 9050
intro 9051
dne 9052
refl 112
law 9054
subst 7782 112 4382 9053 9055
= 4402 4308
= 1 435
= 1 939
refl 2988
law 9060
subst 9059 2988 127 3030 9061
refl 127
law 9063
subst 9058 127 2988 9062 9064
* 4388 939
= 9066 1
+ 6101 6102
+ 6101 9068
+ 6100 9069
+ 6100 9070
+ 6100 9071
+ 6100 9072
+ 6097 9073
+ 6097 9074
+ 64 9075
+ 64 9076
= 1 4308
= 4308 1
+ 6098 4819
+ 6098 9080
+ 6098 9081
+ 6098 9082
+ 583 9083
+ 583 9084
+ 51 9085
+ 51 9086
* 9087 64
+ 6126 4825
+ 6126 9089
+ 6126 9090
+ 6126 9091
+ 590 9092
+ 590 9093
+ 51 9094
+ 51 9095
* 9096 3126
= 9097 1
* 9086 64
+ 6139 9099
* 9095 3126
+ 6142 9101
= 9102 1
+ 64 9099
+ 3126 9101
= 9105 3128
= 9101 1
* 9085 64
+ 6139 9108
* 9094 3126
+ 6142 9110
= 9111 1
+ 64 9108
+ 3126 9110
= 9114 3128
= 9110 1
* 9084 64
+ 6159 9117
* 9093 3126
+ 6162 9119
= 9120 1
+ 6097 9117
+ 6168 9119
= 9123 6170
= 9119 1
* 9083 64
+ 6159 9126
* 9092 3126
+ 6162 9128
= 9129 1
+ 6097 9126
+ 6168 9128
= 9132 6170
= 9128 1
* 9082 64
+ 6200 9135
* 9091 3126
+ 6203 9137
= 9138 1
+ 6100 9135
+ 6209 9137
= 9141 6211
= 9137 1
* 9081 64
+ 6200 9144
* 9090 3126
+ 6203 9146
= 9147 1
+ 6100 9144
+ 6209 9146
= 9150 6211
= 9146 1
* 9080 64
+ 6200 9153
* 9089 3126
+ 6203 9155
= 9156 1
+ 6100 9153
+ 6209 9155
= 9159 6211
= 9155 1
* 4819 64
+ 6200 9162
* 4825 3126
+ 6203 9164
= 9165 1
+ 6100 9162
+ 6209 9164
= 9168 6211
= 9164 1
* 4818 64
+ 6241 9171
* 4824 3126
+ 6243 9173
= 9174 1
+ 6101 9171
+ 6247 9173
= 9177 6249
= 9173 1
+ 6241 6232
+ 6243 6234
= 9181 1
+ 6101 6232
+ 6247 6234
= 9184 6249
refl 9183
law 9186
subst 9185 6232 6102 6295 9187
= 9181 6299
refl 9180
law 9190
subst 9189 6241 6101 6284 9191
subst 9182 9183 9068 9188 9192
spec 4911 64 4912
subst 9179 9180 9068 9193 9194
refl 9176
law 9196
subst 9178 9171 9068 9195 9197
+ 1 9173
= 9174 9199
refl 9172
law 9201
subst 9200 6241 6101 6284 9202
subst 9175 9176 9069 9198 9203
spec 4926 64 4927
subst 9170 9172 9069 9204 9205
refl 9167
law 9207
subst 9169 9162 9069 9206 9208
+ 1 9164
= 9165 9210
refl 9163
law 9212
subst 9211 6200 6100 6380 9213
subst 9166 9167 9070 9209 9214
* 9089 1
+ 6374 4924
= 9216 9217
spec 6394 4819 6395
spec 9218 64 9219
subst 9161 9163 9070 9215 9220
refl 9158
law 9222
subst 9160 9153 9070 9221 9223
+ 1 9155
= 9156 9225
refl 9154
law 9227
subst 9226 6200 6100 6380 9228
subst 9157 9158 9071 9224 9229
* 9090 1
+ 6374 9216
= 9231 9232
spec 6394 9080 6395
spec 9233 64 9234
subst 9152 9154 9071 9230 9235
refl 9149
law 9237
subst 9151 9144 9071 9236 9238
+ 1 9146
= 9147 9240
refl 9145
law 9242
subst 9241 6200 6100 6380 9243
subst 9148 9149 9072 9239 9244
* 9091 1
+ 6374 9231
= 9246 9247
spec 6394 9081 6395
spec 9248 64 9249
subst 9143 9145 9072 9245 9250
refl 9140
law 9252
subst 9142 9135 9072 9251 9253
+ 1 9137
= 9138 9255
refl 9136
law 9257
subst 9256 6200 6100 6380 9258
subst 9139 9140 9073 9254 9259
* 9092 1
+ 6374 9246
= 9261 9262
spec 6394 9082 6395
spec 9263 64 9264
subst 9134 9136 9073 9260 9265
refl 9131
law 9267
subst 9133 9126 9073 9266 9268
+ 1 9128
= 9129 9270
refl 9127
law 9272
subst 9271 6159 6097 6469 9273
subst 9130 9131 9074 9269 9274
* 9093 1
+ 6266 9261
= 9276 9277
spec 6481 9083 6482
spec 9278 64 9279
subst 9125 9127 9074 9275 9280
refl 9122
law 9282
subst 9124 9117 9074 9281 9283
+ 1 9119
= 9120 9285
refl 9118
law 9287
subst 9286 6159 6097 6469 9288
subst 9121 9122 9075 9284 9289
* 9094 1
+ 6266 9276
= 9291 9292
spec 6481 9084 6482
spec 9293 64 9294
subst 9116 9118 9075 9290 9295
refl 9113
law 9297
subst 9115 9108 9075 9296 9298
+ 1 9110
= 9111 9300
refl 9109
law 9302
subst 9301 6139 64 6536 9303
subst 9112 9113 9076 9299 9304
* 9095 1
+ 55 9291
= 9306 9307
spec 3365 9085 3366
spec 9308 64 9309
subst 9107 9109 9076 9305 9310
refl 9104
law 9312
subst 9106 9099 9076 9311 9313
+ 1 9101
= 9102 9315
refl 9100
law 9317
subst 9316 6139 64 6536 9318
subst 9103 9104 9077 9314 9319
* 9096 1
+ 55 9306
= 9321 9322
spec 3365 9086 3366
spec 9323 64 9324
subst 9098 9100 9077 9320 9325
* 9087 59
* 9096 69
= 9328 9321
refl 9327
law 9330
subst 9329 59 64 3202 9331
= 4308 6568
= 4307 1
* 4821 7059
* 4827 4439
= 9336 1
+ 51 9084
+ 7059 9338
+ 51 9093
+ 4439 9340
= 9341 1
+ 583 9338
+ 51 9343
+ 590 9340
+ 51 9345
= 9346 302
spec 6996 9084 7001
refl 9344
law 9349
subst 9347 9343 9086 9348 9350
+ 4439 1
= 9352 6995
spec 3476 583 3477
spec 9353 9338 9354
subst 9342 9344 9087 9351 9355
* 51 7059
* 4820 7059
+ 9357 9358
* 51 4439
* 4826 4439
+ 9360 9361
= 9362 1
+ 7059 9358
+ 4439 9361
= 9365 9352
= 9361 1
+ 7059 9083
spec 9353 9083 9354
* 4819 7059
+ 9357 9370
* 4825 4439
+ 9360 9372
= 9373 1
+ 7059 9370
+ 4439 9372
= 9376 9352
= 9372 1
+ 6098 4818
+ 6098 9379
+ 6098 9380
+ 6662 9381
+ 6126 4824
+ 6126 9383
+ 6126 9384
+ 6667 9385
= 9386 1
+ 590 9381
+ 6098 9388
+ 761 9385
+ 6126 9390
= 9391 6677
= 9390 1
+ 590 9380
+ 6098 9394
+ 761 9384
+ 6126 9396
= 9397 6677
= 9396 1
+ 590 9379
+ 6098 9400
+ 761 9383
+ 6126 9402
= 9403 6677
spec 6693 4818 6694
refl 9401
law 9406
subst 9404 9400 9080 9405 9407
spec 6693 9379 6694
subst 9399 9401 9081 9408 9409
refl 9395
law 9411
subst 9398 9394 9081 9410 9412
spec 6693 9380 6694
subst 9393 9395 9082 9413 9414
refl 9389
law 9416
subst 9392 9388 9082 9415 9417
+ 6667 1
= 9419 6692
+ 6389 1
+ 6388 8
= 9421 9422
all 9423
spec 23 6098 3030
spec 9424 590 9425
spec 9420 9381 9426
subst 9387 9389 9083 9418 9427
* 590 7059
* 4818 7059
+ 9429 9430
* 761 4439
* 4824 4439
+ 9432 9433
= 9434 1
+ 6662 9430
+ 6667 9433
= 9437 9419
= 9433 1
+ 6662 6116
+ 6667 6128
= 9441 1
+ 590 6116
+ 6098 9443
+ 761 6128
+ 6126 9445
= 9446 6677
= 9445 1
+ 590 6115
+ 6098 9449
+ 761 6127
+ 6126 9451
= 9452 6677
spec 6693 4817 6694
refl 9450
law 9455
subst 9453 9449 9379 9454 9456
spec 6693 6115 6694
subst 9448 9450 9380 9457 9458
refl 9444
law 9460
subst 9447 9443 9380 9459 9461
spec 9420 6116 9426
subst 9442 9444 9381 9462 9463
* 4817 7059
+ 9429 9465
* 4823 4439
+ 9432 9467
= 9468 1
+ 6662 9465
+ 6667 9467
= 9471 9419
= 9467 1
+ 6662 6662
+ 6667 6667
= 9475 1
spec 9420 6662 9426
subst 9476 6687 6116 6698 9477
+ 9429 9429
+ 9432 9432
= 9480 1
+ 6662 9429
+ 6667 9432
= 9483 9419
= 9432 1
+ 6711 6773
+ 6714 6776
= 9487 1
+ 590 6773
+ 761 6776
= 9490 2544
refl 9489
law 9492
subst 9491 6773 6098 6799 9493
= 9487 6803
refl 9486
law 9496
subst 9495 6711 590 6842 9497
subst 9488 9489 6743 9494 9498
spec 6849 583 6850
subst 9485 9486 6743 9499 9500
subst 9485 6743 6662 6748 9501
refl 9482
law 9503
subst 9484 9429 6662 9502 9504
+ 1 9432
= 9480 9506
refl 9479
law 9508
subst 9507 9429 6662 9502 9509
subst 9481 9482 9474 9505 9510
spec 4889 7059 4897
subst 9473 9479 9474 9511 9512
subst 9473 9474 6116 9478 9513
refl 9470
law 9515
subst 9472 9465 6116 9514 9516
+ 1 9467
= 9468 9518
refl 9466
law 9520
subst 9519 9429 6662 9502 9521
subst 9469 9470 9440 9517 9522
spec 4911 7059 4912
subst 9439 9466 9440 9523 9524
subst 9439 9440 9381 9464 9525
refl 9436
law 9527
subst 9438 9430 9381 9526 9528
+ 1 9433
= 9434 9530
refl 9431
law 9532
subst 9531 9429 6662 9502 9533
subst 9435 9436 9382 9529 9534
spec 4926 7059 4927
subst 9378 9431 9382 9535 9536
subst 9378 9382 9083 9428 9537
refl 9375
law 9539
subst 9377 9370 9083 9538 9540
+ 1 9372
= 9373 9542
= 9360 1
+ 3657 6890
+ 3657 5036
= 9546 1
+ 51 6890
+ 51 5036
= 9549 302
refl 9548
law 9551
subst 9550 6890 583 6912 9552
= 9546 6916
refl 9545
law 9555
subst 9554 3657 51 3680 9556
subst 9547 9548 7059 9553 9557
spec 3687 583 3693
subst 9544 9545 7059 9558 9559
refl 9371
law 9561
subst 9543 9357 7059 9560 9562
subst 9374 9375 9368 9541 9563
spec 4941 7059 4942
subst 9367 9371 9368 9564 9565
subst 9367 9368 9338 9369 9566
refl 9364
law 9568
subst 9366 9358 9338 9567 9569
+ 1 9361
= 9362 9571
refl 9359
law 9573
subst 9572 9357 7059 9560 9574
subst 9363 9364 9339 9570 9575
spec 4956 7059 4957
subst 9337 9359 9339 9576 9577
subst 9337 9339 9087 9356 9578
* 4821 844
* 4827 938
= 9581 4954
= 938 1
= 1 4406
= 4406 1
+ 583 0
s 9586
= 4795 193
add0 583
law 9589
refl 9587
law 9591
subst 9588 9586 583 9590 9592
addS 583 0
law 9594
subst 9585 9587 844 9593 9595
refl 2215
law 9597
subst 9584 2215 844 9596 9598
subst 9583 2215 7059 7067 9599
refl 9580
law 9601
subst 9582 844 7059 9600 9602
* 1 938
= 4307 9604
refl 4297
law 9606
subst 9605 4296 4821 5127 9607
subst 9334 9580 9335 9603 9608
subst 9334 9335 9087 9579 9609
refl 4298
law 9611
subst 9333 4297 9087 9610 9612
subst 9079 9327 9088 9332 9613
subst 9079 9088 9077 9326 9614
subst 9078 4298 9077 9615 9612
+ 1 6342
* 4438 9617
* 4446 4450
= 9619 1
+ 64 6097
+ 64 9074
+ 9621 9622
+ 3126 6168
+ 6247 7134
+ 6247 9625
+ 6209 9626
+ 6209 9627
+ 6209 9628
+ 6209 9629
+ 6168 9630
+ 3126 9631
+ 9624 9632
= 9633 1
+ 6097 9622
+ 64 9635
+ 6168 9632
+ 3126 9637
= 9638 3128
+ 6168 3128
+ 3126 6170
= 9640 9641
+ 7168 1
+ 5 9643
= 7171 9644
all 9645
spec 34 6097 3030
spec 9646 64 9647
spec 9642 9074 9648
refl 9636
law 9650
subst 9639 9635 9076 9649 9651
+ 9624 1
= 9653 9641
spec 4041 6097 4042
spec 9654 9622 9655
subst 9634 9636 9077 9652 9656
* 5 9617
* 4437 9617
+ 9658 9659
* 17 4450
* 4445 4450
+ 9661 9662
= 9663 1
+ 9621 9659
+ 9624 9662
= 9666 9653
= 9662 1
+ 9621 9073
spec 9654 9073 9655
* 4436 9617
+ 9658 9671
* 4444 4450
+ 9661 9673
= 9674 1
+ 9621 9671
+ 9624 9673
= 9677 9653
= 9673 1
+ 6100 9068
+ 6100 9680
+ 6100 9681
+ 7224 9682
+ 6209 9625
+ 6209 9684
+ 6209 9685
+ 7229 9686
= 9687 1
+ 6101 9682
+ 6100 9689
+ 6247 9686
+ 6209 9691
= 9692 6211
= 9691 1
+ 6101 9681
+ 6100 9695
+ 6247 9685
+ 6209 9697
= 9698 6211
= 9697 1
+ 6101 9680
+ 6100 9701
+ 6247 9684
+ 6209 9703
= 9704 6211
spec 7254 9068 7262
refl 9702
law 9707
subst 9705 9701 9070 9706 9708
spec 7254 9680 7262
subst 9700 9702 9071 9709 9710
refl 9696
law 9712
subst 9699 9695 9071 9711 9713
spec 7254 9681 7262
subst 9694 9696 9072 9714 9715
refl 9690
law 9717
subst 9693 9689 9072 9716 9718
+ 7229 1
= 9720 7253
* 112 6388
* 17 9722
+ 9723 5
+ 9724 1
+ 9723 8
= 9725 9726
all 9727
spec 23 6100 3030
spec 9728 6101 9729
spec 9721 9682 9730
subst 9688 9690 9073 9719 9731
* 4418 9617
* 4435 9617
+ 9733 9734
* 4441 4450
* 4443 4450
+ 9736 9737
= 9738 1
+ 7224 9734
+ 7229 9737
= 9741 9720
= 9737 1
+ 7224 6104
+ 7229 7136
= 9745 1
+ 6101 6104
+ 6100 9747
+ 6247 7136
+ 6209 9749
= 9750 6211
= 9749 1
+ 6101 6103
+ 6100 9753
+ 6247 7135
+ 6209 9755
= 9756 6211
spec 7254 6102 7262
refl 9754
law 9759
subst 9757 9753 9680 9758 9760
spec 7254 6103 7262
subst 9752 9754 9681 9761 9762
refl 9748
law 9764
subst 9751 9747 9681 9763 9765
spec 9721 6104 9730
subst 9746 9748 9682 9766 9767
* 4434 9617
+ 9733 9769
* 4442 4450
+ 9736 9771
= 9772 1
+ 7224 9769
+ 7229 9771
= 9775 9720
= 9771 1
+ 7224 7224
+ 7229 7229
= 9779 1
spec 9721 7224 9730
subst 9780 7248 6104 7266 9781
+ 9733 9733
+ 9736 9736
= 9784 1
+ 7224 9733
+ 7229 9736
= 9787 9720
= 9736 1
+ 6344 7343
+ 7281 7346
= 9791 1
+ 6101 7343
+ 6247 7346
= 9794 6249
refl 9793
law 9796
subst 9795 7343 6100 7420 9797
= 9791 7424
refl 9790
law 9800
subst 9799 6344 6101 7487 9801
subst 9792 9793 7310 9798 9802
spec 7494 6342 7495
subst 9789 9790 7310 9803 9804
subst 9789 7310 7224 7318 9805
refl 9786
law 9807
subst 9788 9733 7224 9806 9808
+ 1 9736
= 9784 9810
refl 9783
law 9812
subst 9811 9733 7224 9806 9813
subst 9785 9786 9778 9809 9814
spec 4700 9617 4706
subst 9777 9783 9778 9815 9816
subst 9777 9778 6104 9782 9817
refl 9774
law 9819
subst 9776 9769 6104 9818 9820
+ 1 9771
= 9772 9822
refl 9770
law 9824
subst 9823 9733 7224 9806 9825
subst 9773 9774 9744 9821 9826
spec 4721 9617 4722
subst 9743 9770 9744 9827 9828
subst 9743 9744 9682 9768 9829
refl 9740
law 9831
subst 9742 9734 9682 9830 9832
+ 1 9737
= 9738 9834
refl 9735
law 9836
subst 9835 9733 7224 9806 9837
subst 9739 9740 9683 9833 9838
spec 4737 9617 4738
subst 9679 9735 9683 9839 9840
subst 9679 9683 9073 9732 9841
refl 9676
law 9843
subst 9678 9671 9073 9842 9844
+ 1 9673
= 9674 9846
= 9661 1
+ 59 7535
+ 69 7538
= 9850 1
+ 64 7535
+ 3126 7538
= 9853 3128
refl 9852
law 9855
subst 9854 7535 6097 7573 9856
= 9850 7577
refl 9849
law 9859
subst 9858 59 64 3202 9860
subst 9851 9852 9621 9857 9861
spec 72 6342 7620
subst 9848 9849 9621 9862 9863
refl 9672
law 9865
subst 9847 9658 9621 9864 9866
subst 9675 9676 9669 9845 9867
spec 4763 9617 4764
subst 9668 9672 9669 9868 9869
subst 9668 9669 9622 9670 9870
refl 9665
law 9872
subst 9667 9659 9622 9871 9873
+ 1 9662
= 9663 9875
refl 9660
law 9877
subst 9876 9658 9621 9864 9878
subst 9664 9665 9623 9874 9879
spec 4779 9617 4780
subst 9620 9660 9623 9880 9881
subst 9620 9623 9077 9657 9882
* 4438 2988
* 4446 939
= 9885 4777
= 939 1
* 7059 1
= 5327 1
+ 55 6349
= 5330 1
+ 1 6349
= 5333 8
refl 9892
law 9894
subst 9893 6349 6342 6354 9895
= 5330 7682
refl 9890
law 9898
subst 9897 55 1 3353 9899
subst 9891 9892 9617 9896 9900
* 4439 1
+ 55 6266
= 9902 9903
spec 3365 583 3366
spec 9904 1 9905
subst 9889 9890 9617 9901 9906
= 939 64
subst 9908 844 7059 9600 9061
subst 9887 9888 9617 9907 9909
refl 9884
law 9911
subst 9886 2988 9617 9910 9912
* 1 939
= 9066 9914
* 4382 2988
refl 9916
law 9917
subst 9915 4382 4438 5131 9918
subst 9067 9884 9618 9913 9919
subst 9067 9618 9077 9883 9920
subst 9067 9077 4298 9616 9921
subst 9057 2988 127 9065 9922
subst 7781 4382 112 9056 9923
refl 2996
law 9925
subst 7779 2996 4298 9924 9926
refl 4334
law 9928
subst 7778 4298 2996 9927 9929
subst 4341 4292 2990 7775 9930
= 1 4337
= 4337 1
* 4323 59
* 4324 59
+ 9934 9935
= 1 4330
* 4329 1
* 4327 1
* 4328 1
+ 9939 9940
= 9938 9941
* 5928 903
* 4281 9943
+ 9944 5
* 9945 1
* 9944 1
+ 9947 59
= 9946 9948
all 9949
spec 80 4323 3030
spec 9950 4324 9951
spec 9942 59 9952
refl 4326
law 9954
subst 9937 4326 9936 9953 9955
+ 1 4336
* 4327 69
* 4328 69
+ 9958 9959
= 9957 9960
= 1 4335
= 1 9958
* 4307 1
* 2755 9964
= 9939 9965
* 4281 5
* 9967 1
* 4281 59
= 9968 9969
all 9970
spec 86 2875 3030
spec 9971 4297 9972
spec 9966 59 9973
refl 9934
law 9975
subst 9963 9934 4332 9974 9976
refl 4332
law 9978
subst 9962 4332 9934 9977 9979
+ 9958 1
= 9981 9960
= 1 4336
= 1 9959
* 4301 1
* 1043 9985
= 9940 9986
* 1512 1
* 1511 59
= 9988 9989
all 9990
spec 86 903 3030
spec 9991 4291 9992
spec 9987 59 9993
refl 9935
law 9995
subst 9984 9935 4333 9994 9996
refl 4333
law 9998
subst 9983 4333 9935 9997 9999
refl 9936
law 10001
subst 9982 9935 4333 10000 10002
subst 9961 9934 4332 9980 10003
subst 9933 9936 4326 9956 10004
subst 9932 4334 4326 10005 9929
subst 4331 4334 3001 9931 10006
= 6568 4330
= 1 4320
* 231 193
s 193
* 10010 10011
+ 4317 10012
* 193 4307
+ 10013 10014
* 193 4301
+ 4327 10016
= 10015 10017
+ 590 583
= 1 794
+ 761 590
= 1 10021
+ 10019 51
= 10023 4409
+ 10021 1
= 10025 4982
= 10021 794
imp 10026 10027
+ 794 761
+ 10029 1
= 10030 8
= 10029 5
imp 10031 10032
all 10033
spec 40 10019 3030
spec 10034 761 10035
spec 10028 51 10036
+ 10021 51
= 10038 1
+ 903 590
= 10040 1
subst 10041 903 4409 8982 3030
+ 583 590
+ 51 10043
= 1 10040
+ 4439 583
+ 4447 590
= 10047 1
+ 51 10019
+ 51 10021
= 10050 302
spec 4789 583 4790
refl 10049
law 10053
subst 10051 10019 10043 10052 10054
+ 4447 1
= 10056 4979
spec 3476 590 3477
spec 10057 583 10058
subst 10048 10049 10044 10055 10059
= 10040 7064
refl 2533
law 10062
subst 10061 938 4439 4810 10063
subst 10041 10046 10044 10060 10064
subst 10045 2533 10044 10065 10063
+ 10043 51
+ 590 761
+ 10068 51
= 10069 1
+ 583 4439
spec 6996 590 7001
+ 583 4406
+ 590 4409
= 10074 2662
refl 10073
law 10076
subst 10075 4406 4439 4791 10077
+ 10068 1
+ 590 2544
= 10079 10080
spec 6611 590 6612
spec 10081 51 10082
subst 10070 10073 10071 10078 10083
subst 10070 10071 10044 10072 10084
= 10038 5101
refl 10023
law 10087
subst 10086 10019 10043 10052 10088
subst 10039 10067 10044 10085 10089
subst 10039 10044 2533 10066 10090
subst 10039 2533 4409 10042 10091
mp 10024 10037 10092
refl 10019
law 10094
subst 10022 10019 761 10093 10095
refl 761
law 10097
subst 10020 761 10019 10096 10098
* 903 2516
* 2535 10100
s 2544
* 231 10102
s 10102
* 10103 10104
+ 10101 10105
* 4306 193
* 10102 10107
+ 10106 10108
* 2755 10107
* 10102 10100
+ 10110 10111
= 10109 10112
spec 2531 590 3030
spec 10113 583 10114
subst 10018 10019 761 10099 10115
refl 4315
law 10117
subst 10009 4315 4325 10116 10118
subst 10008 4325 4315 10119 9955
subst 4322 4326 3001 10007 10120
* 4312 59
+ 10122 2994
* 4314 59
+ 10123 10124
* 4317 69
+ 10126 4283
* 4319 69
+ 10127 10128
= 10129 1
* 4313 59
+ 10131 10124
= 1 4321
* 4320 1
* 4318 1
* 4319 1
+ 10135 10136
= 10134 10137
* 1043 4306
* 2147 10139
* 2888 1587
+ 10140 10141
+ 10142 5
* 10143 1
* 10142 1
+ 10145 59
= 10144 10146
all 10147
spec 80 4313 3030
spec 10148 4314 10149
spec 10138 59 10150
refl 4316
law 10152
subst 10133 4316 10132 10151 10153
+ 1 10128
* 4318 69
+ 10156 10128
= 10155 10157
= 1 10127
= 1 10156
* 4317 1
* 4282 1
+ 10161 10162
= 10135 10163
+ 10140 5
* 10165 1
* 10140 1
+ 10167 59
= 10166 10168
all 10169
spec 80 4312 3030
spec 10170 2993 10171
spec 10164 59 10172
refl 10131
law 10174
subst 10160 10131 10123 10173 10175
refl 10123
law 10177
subst 10159 10123 10131 10176 10178
refl 10132
law 10180
subst 10158 10131 10123 10179 10181
subst 10130 10132 4316 10154 10182
+ 1 4283
+ 10184 4309
= 10185 10129
= 1 4303
= 1 10126
* 2535 9985
= 10161 10189
* 2147 5
* 10191 1
* 2147 59
= 10192 10193
all 10194
spec 86 2654 3030
spec 10195 4291 10196
spec 10190 59 10197
refl 10122
law 10199
subst 10188 10122 4293 10198 10200
refl 4293
law 10202
subst 10187 4293 10122 10201 10203
+ 10127 1
= 10205 10129
= 1 4309
= 1 10128
* 1043 9964
= 10136 10209
spec 9991 4297 9992
spec 10210 59 10211
refl 10124
law 10213
subst 10208 10124 4299 10212 10214
refl 4299
law 10216
subst 10207 4299 10124 10215 10217
refl 10125
law 10219
subst 10206 10124 4299 10218 10220
subst 10186 10122 4293 10204 10221
subst 4311 10125 4316 10183 10222
subst 4311 4316 3001 10121 10223
* 2535 1
+ 10225 4283
+ 10226 4286
= 10227 4310
+ 4304 4339
= 10229 4310
refl 4300
law 10231
subst 10230 4298 2996 9927 10232
subst 10228 4292 2990 7775 10233
subst 4288 4300 3001 10224 10234
intro 10235
intro 10236
intro 10237
intro 10238
intro 10239
intro 10240
intro 10241
gen 10242
gen 10243
gen 10244
gen 10245
gen 10246
gen 10247
gen 10248
gen 10249
gen 10250
mp 3018 4278 10251
intro 10252
* 168 2522
* 2448 10254
s 18
* 231 10256
s 10256
* 10257 10258
+ 10255 10259
* 2450 6
* 10256 10261
+ 10260 10262
= 10263 1
* 2317 2497
+ 10265 2504
* 9 2494
+ 10266 10267
* 231 10268
* 168 2493
* 2448 10270
* 10256 10258
+ 10271 10272
* 2449 6
* 10256 10274
+ 10273 10275
* 231 10276
= 10277 1
* 2526 2494
* 9 2497
+ 10279 10280
* 231 10281
* 3053 10261
* 10256 10254
+ 10283 10284
= 1 10285
+ 1 10284
* 3053 10274
* 10256 10270
+ 10288 10289
* 231 10290
= 10287 10291
* 231 10279
= 1 10283
* 3053 1
* 231 10288
= 10295 10296
= 1 10261
= 10261 1
refl 2508
law 10300
+ 5 3417
+ 5 10302
+ 64 10303
+ 64 10304
+ 64 10305
+ 64 10306
+ 1 10307
+ 1 10308
+ 51 10309
+ 51 10310
* 231 10274
= 1 10312
= 10312 1
+ 64 3417
+ 64 10315
+ 1 10316
+ 51 10317
* 3803 10318
+ 3126 3422
+ 3126 10320
+ 5 10321
+ 51 10322
* 3803 10323
= 10324 1
+ 10318 10318
+ 10323 10323
= 10327 1
+ 10317 10318
+ 51 10329
+ 10322 10323
+ 51 10331
= 10332 302
= 10331 1
+ 51 10308
+ 1 10335
+ 5 302
= 10337 3474
spec 34 1 3030
spec 33 51 10339
spec 10338 10308 10340
+ 10316 10318
+ 1 10342
+ 10321 10323
+ 5 10344
= 10345 8
= 10344 1
+ 1 10306
+ 51 10348
+ 64 10349
+ 17 3422
+ 17 10351
+ 3126 10352
+ 3126 10353
+ 3126 10354
+ 5 10355
+ 51 10356
+ 3126 10357
= 10358 1
+ 64 10348
+ 51 10360
+ 3126 10356
+ 51 10362
= 10363 302
spec 3925 10306 3933
refl 10361
law 10366
subst 10364 10360 10308 10365 10367
+ 3126 302
+ 51 3128
= 10369 10370
spec 3931 51 3932
spec 10371 10348 10372
subst 10359 10361 10335 10368 10373
+ 10315 10318
+ 64 10375
+ 10320 10323
+ 3126 10377
= 10378 3128
= 10377 1
+ 1 10305
+ 51 10381
+ 64 10382
+ 5 10354
+ 51 10384
+ 3126 10385
= 10386 1
+ 64 10381
+ 51 10388
+ 3126 10384
+ 51 10390
= 10391 302
spec 3925 10305 3933
refl 10389
law 10394
subst 10392 10388 10348 10393 10395
spec 10371 10381 10372
subst 10387 10389 10349 10396 10397
+ 3417 10318
+ 64 10399
+ 3422 10323
+ 3126 10401
= 10402 3128
= 10401 1
+ 64 10302
+ 64 10405
+ 1 10406
+ 51 10407
+ 5 10408
+ 3126 10351
+ 3126 10410
+ 5 10411
+ 51 10412
+ 17 10413
= 10414 1
+ 5 10407
+ 51 10416
+ 17 10412
+ 51 10418
= 10419 302
= 10418 1
+ 5 10406
+ 1 10422
+ 17 10411
+ 5 10424
= 10425 8
= 10424 1
+ 5 10405
+ 64 10428
+ 17 10410
+ 3126 10430
= 10431 3128
+ 17 3128
+ 3126 25
= 10433 10434
spec 3459 64 3460
spec 10435 10302 10436
refl 10429
law 10438
subst 10432 10428 10304 10437 10439
spec 10435 10405 10436
subst 10427 10429 10305 10440 10441
refl 10423
law 10443
subst 10426 10422 10305 10442 10444
spec 3459 1 3460
spec 32 10406 10446
subst 10421 10423 10381 10445 10447
refl 10417
law 10449
subst 10420 10416 10381 10448 10450
spec 3455 10407 3461
subst 10415 10417 10382 10451 10452
+ 5 10318
+ 5 10454
+ 17 10323
+ 17 10456
= 10457 25
= 10456 1
+ 5 10317
+ 51 10460
+ 17 10322
+ 51 10462
= 10463 302
= 10462 1
+ 5 10316
+ 1 10466
+ 17 10321
+ 5 10468
= 10469 8
= 10468 1
+ 5 10315
+ 64 10472
+ 17 10320
+ 3126 10474
= 10475 3128
spec 10435 3417 10436
refl 10473
law 10478
subst 10476 10472 10405 10477 10479
spec 10435 10315 10436
subst 10471 10473 10406 10480 10481
refl 10467
law 10483
subst 10470 10466 10406 10482 10484
spec 32 10316 10446
subst 10465 10467 10407 10485 10486
refl 10461
law 10488
subst 10464 10460 10407 10487 10489
spec 3455 10317 3461
subst 10459 10461 10408 10490 10491
refl 10455
law 10493
subst 10458 10454 10408 10492 10494
+ 3422 1
+ 17 25
= 10496 10497
spec 3571 5 3572
spec 10498 10318 10499
subst 10404 10455 10409 10495 10500
subst 10404 10409 10382 10453 10501
refl 10400
law 10503
subst 10403 10399 10382 10502 10504
+ 10320 1
+ 3126 10496
= 10506 10507
spec 4041 3417 4042
spec 10508 10318 10509
subst 10380 10400 10383 10505 10510
subst 10380 10383 10349 10398 10511
refl 10376
law 10513
subst 10379 10375 10349 10512 10514
+ 10321 1
+ 3126 10506
= 10516 10517
spec 4041 10315 4042
spec 10518 10318 10519
subst 10347 10376 10350 10515 10520
subst 10347 10350 10335 10374 10521
refl 10343
law 10523
subst 10346 10342 10335 10522 10524
+ 10322 1
+ 5 10516
= 10526 10527
spec 22 10316 3945
spec 10528 10318 10529
subst 10334 10343 10336 10525 10530
subst 10334 10336 10310 10341 10531
refl 10330
law 10533
subst 10333 10329 10310 10532 10534
+ 10323 1
+ 51 10526
= 10536 10537
spec 3476 10317 3477
spec 10538 10318 10539
subst 10328 10330 10311 10535 10540
* 51 10318
+ 10542 10542
* 51 10323
+ 10544 10544
= 10545 1
+ 10318 10542
+ 10323 10544
= 10548 10536
= 10544 1
* 51 10317
+ 3657 10551
* 51 10322
+ 3657 10553
= 10554 1
+ 51 10551
+ 51 10553
= 10557 302
= 10553 1
* 51 10316
+ 55 10560
* 51 10321
+ 233 10562
= 10563 1
+ 1 10560
+ 5 10562
= 10566 8
= 10562 1
* 51 10315
+ 6139 10569
* 51 10320
+ 6142 10571
= 10572 1
+ 64 10569
+ 3126 10571
= 10575 3128
= 10571 1
* 51 3417
+ 6139 10578
* 51 3422
+ 6142 10580
= 10581 1
+ 64 10578
+ 3126 10580
= 10584 3128
= 10580 1
+ 233 233
+ 3668 3668
= 10588 1
+ 5 233
+ 17 3668
= 10591 25
refl 10590
law 10593
subst 10592 233 5 3674 10594
= 10588 3678
refl 10587
law 10597
subst 10596 233 5 3674 10598
subst 10589 10590 3417 10595 10599
spec 5300 5 5301
subst 10586 10587 3417 10600 10601
refl 10583
law 10603
subst 10585 10578 3417 10602 10604
+ 1 10580
= 10581 10606
refl 10579
law 10608
subst 10607 6139 64 6536 10609
subst 10582 10583 10315 10605 10610
* 51 3128
+ 6142 55
= 10612 10613
spec 3691 64 3692
spec 10614 3417 10615
subst 10577 10579 10315 10611 10616
refl 10574
law 10618
subst 10576 10569 10315 10617 10619
+ 1 10571
= 10572 10621
refl 10570
law 10623
subst 10622 6139 64 6536 10624
subst 10573 10574 10316 10620 10625
spec 10614 10315 10615
subst 10568 10570 10316 10626 10627
refl 10565
law 10629
subst 10567 10560 10316 10628 10630
+ 1 10562
= 10563 10632
refl 10561
law 10634
subst 10633 55 1 3353 10635
subst 10564 10565 10317 10631 10636
spec 3691 1 3692
spec 3690 10316 10638
subst 10559 10561 10317 10637 10639
refl 10556
law 10641
subst 10558 10551 10317 10640 10642
+ 1 10553
= 10554 10644
refl 10552
law 10646
subst 10645 3657 51 3680 10647
subst 10555 10556 10318 10643 10648
spec 3687 10317 3693
subst 10550 10552 10318 10649 10650
refl 10547
law 10652
subst 10549 10542 10318 10651 10653
+ 1 10544
= 10545 10655
refl 10543
law 10657
subst 10656 10542 10318 10651 10658
subst 10546 10547 10326 10654 10659
spec 3837 10318 3838
subst 10325 10543 10326 10660 10661
subst 10325 10326 10311 10541 10662
* 3803 2494
* 3803 10274
= 10665 3835
= 10274 1
* 3418 302
* 3423 3361
= 10669 1
+ 302 10316
spec 3476 1 3477
spec 3475 10316 10672
* 3417 302
+ 3685 10674
* 3422 3361
+ 3658 10676
= 10677 1
+ 302 10674
+ 3361 10676
= 10680 3473
= 10676 1
+ 64 5
+ 10683 10683
+ 3126 17
+ 10685 10685
= 10686 1
+ 5 10683
+ 64 10688
+ 17 10685
+ 3126 10690
= 10691 3128
spec 10435 5 10436
refl 10689
law 10694
subst 10692 10688 10315 10693 10695
+ 10685 1
= 10697 10434
spec 4041 5 4042
spec 10698 10683 10699
subst 10687 10689 10316 10696 10700
+ 4160 4160
* 17 3361
+ 10703 10703
= 10704 1
+ 10683 4160
+ 10685 10703
= 10707 10697
= 10703 1
+ 5 64
spec 3745 64 3746
+ 3597 69
= 10712 1
+ 5 59
+ 17 69
= 10715 25
refl 10714
law 10717
subst 10716 59 64 3202 10718
= 10712 4242
refl 4161
law 10721
subst 10720 3594 5 3609 10722
subst 10713 10714 10710 10719 10723
spec 3615 1 3621
subst 10709 4161 10710 10724 10725
subst 10709 10710 10683 10711 10726
refl 10706
law 10728
subst 10708 4160 10683 10727 10729
+ 1 10703
= 10704 10731
refl 10702
law 10733
subst 10732 4160 10683 10727 10734
subst 10705 10706 10684 10730 10735
spec 3646 302 3647
subst 10682 10702 10684 10736 10737
subst 10682 10684 10316 10701 10738
refl 10679
law 10740
subst 10681 10674 10316 10739 10741
+ 1 10676
= 10677 10743
= 3658 1
= 3667 1
+ 51 55
= 3671 302
refl 10747
law 10749
subst 10748 55 1 3353 10750
+ 1 233
= 3667 10752
refl 3686
law 10754
subst 10753 3657 51 3680 10755
subst 10746 10747 302 10751 10756
spec 3687 1 3693
subst 10745 3686 302 10757 10758
refl 10675
law 10760
subst 10744 3685 302 10759 10761
subst 10678 10679 10671 10742 10762
spec 3713 302 3714
subst 10670 10675 10671 10763 10764
subst 10670 10671 10318 10673 10765
* 3418 193
* 3423 6
= 10768 3711
= 6 1
spec 15 1 3030
spec 14 51 10771
= 1 3741
= 3741 1
+ 1 0
s 10775
= 3776 193
add0 1
law 10778
refl 10776
law 10780
subst 10777 10775 1 10779 10781
addS 1 0
law 10783
subst 10774 10776 193 10782 10784
refl 5101
law 10786
subst 10773 5101 193 10785 10787
subst 10770 5101 302 10772 10788
refl 10767
law 10790
subst 10769 193 302 10789 10791
* 1 6
= 10274 10793
= 2449 1
+ 3417 51
+ 3422 51
= 10797 1
+ 5 3741
+ 17 2446
= 10800 25
refl 10799
law 10802
subst 10801 3741 3361 3747 10803
spec 10498 51 10499
subst 10798 10799 3810 10804 10805
subst 10798 3810 3418 3815 10806
= 2449 5101
= 2448 1
* 3803 5
* 3803 17
= 10811 1
spec 3837 5 3838
subst 10812 10587 3417 10600 10813
= 2448 2483
refl 2317
law 10816
subst 10815 231 3803 3864 10817
subst 10809 10810 3417 10814 10818
refl 2493
law 10820
subst 10808 2317 3417 10819 10821
subst 10795 10796 3418 10807 10822
refl 2494
law 10824
subst 10794 2493 3418 10823 10825
subst 10667 10767 10668 10792 10826
subst 10667 10668 10318 10766 10827
refl 10664
law 10829
subst 10666 2494 10318 10828 10830
* 1 10274
= 10312 10832
subst 10833 231 3803 3864 10301
subst 10314 10664 10319 10831 10834
subst 10314 10319 10311 10663 10835
subst 10313 2508 10311 10836 10301
+ 51 10303
+ 51 10838
* 10839 302
+ 51 10352
+ 51 10841
* 10842 3361
= 10843 1
+ 302 10335
+ 3126 10355
+ 5 10846
+ 51 10847
+ 3361 10848
= 10849 1
+ 51 10336
+ 5 10848
+ 51 10852
= 10853 302
refl 10851
law 10855
subst 10854 10336 10310 10341 10856
spec 3475 10335 10672
subst 10850 10851 10311 10857 10858
* 10838 302
+ 3685 10860
* 10841 3361
+ 3658 10862
= 10863 1
+ 302 10860
+ 3361 10862
= 10866 3473
= 10862 1
+ 302 10307
spec 3475 10307 10672
* 10303 302
+ 3685 10871
* 10352 3361
+ 3658 10873
= 10874 1
+ 302 10871
+ 3361 10873
= 10877 3473
= 10873 1
+ 64 10406
+ 10683 10880
+ 3126 10411
+ 10685 10882
= 10883 1
+ 5 10880
+ 64 10885
+ 17 10882
+ 3126 10887
= 10888 3128
= 10887 1
+ 64 10422
+ 3126 10424
= 10892 3128
refl 10891
law 10894
subst 10893 10422 10305 10442 10895
spec 10435 10406 10436
subst 10890 10891 10306 10896 10897
refl 10886
law 10899
subst 10889 10885 10306 10898 10900
spec 10698 10880 10699
subst 10884 10886 10307 10901 10902
* 10302 302
+ 4160 10904
* 10351 3361
+ 10703 10906
= 10907 1
+ 10683 10904
+ 10685 10906
= 10910 10697
= 10906 1
+ 10683 10316
+ 10685 10321
= 10914 1
+ 64 10466
+ 3126 10468
= 10917 3128
refl 10916
law 10919
subst 10918 10466 10406 10482 10920
spec 10698 10316 10699
subst 10915 10916 10880 10921 10922
+ 4160 10674
+ 10703 10676
= 10925 1
+ 10683 10674
+ 10685 10676
= 10928 10697
refl 10927
law 10930
subst 10929 10674 10316 10739 10931
= 10925 10743
refl 10924
law 10934
subst 10933 4160 10683 10727 10935
subst 10926 10927 10913 10932 10936
* 10351 1
+ 70 3644
= 10938 10939
spec 3268 3417 3269
spec 10940 302 10941
subst 10912 10924 10913 10937 10942
subst 10912 10913 10880 10923 10943
refl 10909
law 10945
subst 10911 10904 10880 10944 10946
+ 1 10906
= 10907 10948
refl 10905
law 10950
subst 10949 4160 10683 10727 10951
subst 10908 10909 10881 10947 10952
* 10352 1
+ 70 10938
= 10954 10955
spec 3268 10302 3269
spec 10956 302 10957
subst 10879 10905 10881 10953 10958
subst 10879 10881 10307 10903 10959
refl 10876
law 10961
subst 10878 10871 10307 10960 10962
+ 1 10873
= 10874 10964
refl 10872
law 10966
subst 10965 3685 302 10759 10967
subst 10875 10876 10869 10963 10968
* 10841 1
+ 55 10954
= 10970 10971
spec 3365 10303 3366
spec 10972 302 10973
subst 10868 10872 10869 10969 10974
subst 10868 10869 10335 10870 10975
refl 10865
law 10977
subst 10867 10860 10335 10976 10978
+ 1 10862
= 10863 10980
refl 10861
law 10982
subst 10981 3685 302 10759 10983
subst 10864 10865 10845 10979 10984
* 10842 1
+ 55 10970
= 10986 10987
spec 3365 10838 3366
spec 10988 302 10989
subst 10844 10861 10845 10985 10990
subst 10844 10845 10311 10859 10991
* 10839 193
* 10842 6
= 10994 10986
refl 10993
law 10996
subst 10995 193 302 10789 10997
= 10261 10793
= 2450 1
* 3803 3418
* 3803 3423
= 11002 1
+ 3418 3418
+ 3423 3423
= 11005 1
+ 3417 3418
+ 51 11007
+ 3422 3423
+ 51 11009
= 11010 302
= 11009 1
+ 51 10302
+ 5 11013
spec 3455 10302 3461
+ 5 3418
+ 5 11016
+ 17 3423
+ 17 11018
= 11019 25
spec 3455 3417 3461
refl 11017
law 11022
subst 11020 11016 11013 11021 11023
spec 10498 3418 10499
subst 11012 11017 11014 11024 11025
subst 11012 11014 10838 11015 11026
refl 11008
law 11028
subst 11011 11007 10838 11027 11029
+ 3423 1
+ 51 10496
= 11031 11032
spec 3476 3417 3477
spec 11033 3418 11034
subst 11006 11008 10839 11030 11035
* 51 3418
+ 11037 11037
* 51 3423
+ 11039 11039
= 11040 1
+ 3418 11037
+ 3423 11039
= 11043 11031
= 11039 1
+ 3657 10578
+ 3657 10580
= 11047 1
+ 51 10578
+ 51 10580
= 11050 302
refl 11049
law 11052
subst 11051 10578 3417 10602 11053
= 11047 10606
refl 11046
law 11056
subst 11055 3657 51 3680 11057
subst 11048 11049 3418 11054 11058
spec 3687 3417 3693
subst 11045 11046 3418 11059 11060
refl 11042
law 11062
subst 11044 11037 3418 11061 11063
+ 1 11039
= 11040 11065
refl 11038
law 11067
subst 11066 11037 3418 11061 11068
subst 11041 11042 11004 11064 11069
spec 3837 3418 3838
subst 11003 11038 11004 11070 11071
subst 11003 11004 10839 11036 11072
* 3803 2493
* 3803 2449
= 11075 3835
refl 11074
law 11077
subst 11076 2493 3418 10823 11078
* 1 2449
= 2450 11080
refl 2522
law 11082
subst 11081 231 3803 3864 11083
subst 11000 11074 11001 11079 11084
subst 11000 11001 10839 11073 11085
refl 2523
law 11087
subst 10999 2522 10839 11086 11088
subst 10299 10993 10840 10998 11089
subst 10299 10840 10311 10992 11090
subst 10299 10311 2508 10837 11091
subst 10299 2508 2508 10301 11092
subst 10298 2523 2508 11093 11088
* 3053 2458
* 231 10295
= 11095 11096
spec 2462 2526 3030
spec 11097 2494 11098
subst 10297 2508 2523 11094 11099
refl 2527
law 11101
subst 10294 2527 10293 11100 11102
+ 10296 1
= 11104 10291
* 231 10280
= 1 10284
* 10256 1
* 231 10289
= 11108 11109
* 231 2497
= 1 10254
= 10254 1
refl 11111
law 11114
+ 64 10316
+ 64 11116
+ 1 11117
+ 1 11118
+ 1 11119
+ 1 11120
+ 51 11121
+ 51 11122
* 231 10270
= 1 11124
= 11124 1
+ 64 10683
+ 1 11127
+ 1 11128
+ 51 11129
* 3803 11130
+ 3126 10685
+ 5 11132
+ 5 11133
+ 51 11134
* 3803 11135
= 11136 1
+ 11130 11130
+ 11135 11135
= 11139 1
+ 11129 11130
+ 51 11141
+ 11134 11135
+ 51 11143
= 11144 302
= 11143 1
+ 51 11120
+ 1 11147
spec 10338 11120 10340
+ 11128 11130
+ 1 11150
+ 11133 11135
+ 5 11152
= 11153 8
= 11152 1
+ 51 11119
+ 1 11156
spec 10338 11119 10340
+ 11127 11130
+ 1 11159
+ 11132 11135
+ 5 11161
= 11162 8
= 11161 1
+ 1 11116
+ 1 11165
+ 51 11166
+ 64 11167
+ 3126 10321
+ 5 11169
+ 5 11170
+ 51 11171
+ 3126 11172
= 11173 1
+ 64 11166
+ 51 11175
+ 3126 11171
+ 51 11177
= 11178 302
= 11177 1
+ 64 11165
+ 1 11181
+ 3126 11170
+ 5 11183
= 11184 8
spec 3925 11116 3933
refl 11182
law 11187
subst 11185 11181 11118 11186 11188
spec 3925 11165 3933
subst 11180 11182 11119 11189 11190
refl 11176
law 11192
subst 11179 11175 11119 11191 11193
spec 10371 11166 10372
subst 11174 11176 11156 11194 11195
+ 10683 11130
+ 64 11197
+ 10685 11135
+ 3126 11199
= 11200 3128
= 11199 1
+ 1 10317
+ 51 11203
+ 64 11204
+ 5 10322
+ 51 11206
+ 3126 11207
= 11208 1
+ 64 11203
+ 51 11210
+ 3126 11206
+ 51 11212
= 11213 302
= 11212 1
+ 64 10317
+ 1 11216
+ 3126 10322
+ 5 11218
= 11219 8
spec 3925 10316 3933
refl 11217
law 11222
subst 11220 11216 11165 11221 11223
spec 3925 10317 3933
subst 11215 11217 11166 11224 11225
refl 11211
law 11227
subst 11214 11210 11166 11226 11228
spec 10371 11203 10372
subst 11209 11211 11167 11229 11230
+ 5 11130
+ 64 11232
+ 17 11135
+ 3126 11234
= 11235 3128
= 11234 1
+ 5 11129
+ 51 11238
+ 17 11134
+ 51 11240
= 11241 302
= 11240 1
+ 5 11128
+ 1 11244
+ 17 11133
+ 5 11246
= 11247 8
= 11246 1
+ 5 11127
+ 1 11250
+ 17 11132
+ 5 11252
= 11253 8
= 11252 1
spec 10435 10683 10436
subst 11255 10689 10316 10696 11256
refl 11251
law 11258
subst 11254 11250 10316 11257 11259
spec 32 11127 10446
subst 11249 11251 10317 11260 11261
refl 11245
law 11263
subst 11248 11244 10317 11262 11264
spec 32 11128 10446
subst 11243 11245 11203 11265 11266
refl 11239
law 11268
subst 11242 11238 11203 11267 11269
spec 3455 11129 3461
subst 11237 11239 11204 11270 11271
refl 11233
law 11273
subst 11236 11232 11204 11272 11274
spec 10698 11130 10699
subst 11202 11233 11205 11275 11276
subst 11202 11205 11167 11231 11277
refl 11198
law 11279
subst 11201 11197 11167 11278 11280
+ 11132 1
+ 3126 10697
= 11282 11283
spec 4041 10683 4042
spec 11284 11130 11285
subst 11164 11198 11168 11281 11286
subst 11164 11168 11156 11196 11287
refl 11160
law 11289
subst 11163 11159 11156 11288 11290
+ 11133 1
+ 5 11282
= 11292 11293
spec 22 11127 3945
spec 11294 11130 11295
subst 11155 11160 11157 11291 11296
subst 11155 11157 11147 11158 11297
refl 11151
law 11299
subst 11154 11150 11147 11298 11300
+ 11134 1
+ 5 11292
= 11302 11303
spec 22 11128 3945
spec 11304 11130 11305
subst 11146 11151 11148 11301 11306
subst 11146 11148 11122 11149 11307
refl 11142
law 11309
subst 11145 11141 11122 11308 11310
+ 11135 1
+ 51 11302
= 11312 11313
spec 3476 11129 3477
spec 11314 11130 11315
subst 11140 11142 11123 11311 11316
* 51 11130
+ 11318 11318
* 51 11135
+ 11320 11320
= 11321 1
+ 11130 11318
+ 11135 11320
= 11324 11312
= 11320 1
* 51 11129
+ 3657 11327
* 51 11134
+ 3657 11329
= 11330 1
+ 51 11327
+ 51 11329
= 11333 302
= 11329 1
* 51 11128
+ 55 11336
* 51 11133
+ 233 11338
= 11339 1
+ 1 11336
+ 5 11338
= 11342 8
= 11338 1
* 51 11127
+ 55 11345
* 51 11132
+ 233 11347
= 11348 1
+ 1 11345
+ 5 11347
= 11351 8
= 11347 1
* 51 10683
+ 6139 11354
* 51 10685
+ 6142 11356
= 11357 1
+ 64 11354
+ 3126 11356
= 11360 3128
= 11356 1
+ 6139 233
+ 6142 3668
= 11364 1
+ 64 233
+ 3126 3668
= 11367 3128
refl 11366
law 11369
subst 11368 233 5 3674 11370
= 11364 3678
refl 11363
law 11373
subst 11372 6139 64 6536 11374
subst 11365 11366 10683 11371 11375
spec 10614 5 10615
subst 11362 11363 10683 11376 11377
refl 11359
law 11379
subst 11361 11354 10683 11378 11380
+ 1 11356
= 11357 11382
refl 11355
law 11384
subst 11383 6139 64 6536 11385
subst 11358 11359 11127 11381 11386
spec 10614 10683 10615
subst 11353 11355 11127 11387 11388
refl 11350
law 11390
subst 11352 11345 11127 11389 11391
+ 1 11347
= 11348 11393
refl 11346
law 11395
subst 11394 55 1 3353 11396
subst 11349 11350 11128 11392 11397
spec 3690 11127 10638
subst 11344 11346 11128 11398 11399
refl 11341
law 11401
subst 11343 11336 11128 11400 11402
+ 1 11338
= 11339 11404
refl 11337
law 11406
subst 11405 55 1 3353 11407
subst 11340 11341 11129 11403 11408
spec 3690 11128 10638
subst 11335 11337 11129 11409 11410
refl 11332
law 11412
subst 11334 11327 11129 11411 11413
+ 1 11329
= 11330 11415
refl 11328
law 11417
subst 11416 3657 51 3680 11418
subst 11331 11332 11130 11414 11419
spec 3687 11129 3693
subst 11326 11328 11130 11420 11421
refl 11323
law 11423
subst 11325 11318 11130 11422 11424
+ 1 11320
= 11321 11426
refl 11319
law 11428
subst 11427 11318 11130 11422 11429
subst 11322 11323 11138 11425 11430
spec 3837 11130 3838
subst 11137 11319 11138 11431 11432
subst 11137 11138 11123 11317 11433
* 3803 2497
* 3803 10270
= 11436 3835
= 10270 1
+ 1 1
+ 51 11439
* 3361 11440
* 3425 3418
= 11442 1
+ 11440 11127
+ 3418 11132
= 11445 1
+ 11439 11127
+ 51 11447
+ 3417 11132
+ 51 11449
= 11450 302
+ 3417 1
+ 5 8
= 11452 11453
spec 22 1 3945
spec 11454 11127 11455
refl 11448
law 11457
subst 11451 11447 11129 11456 11458
+ 3418 1
+ 51 11452
= 11460 11461
spec 3476 11439 3477
spec 11462 11127 11463
subst 11446 11448 11130 11459 11464
* 51 11440
* 5 11440
+ 11466 11467
* 17 3418
+ 11037 11469
= 11470 1
+ 11440 11467
+ 3418 11469
= 11473 11460
= 11469 1
+ 5 3880
+ 17 3884
= 11477 1
+ 64 10710
+ 17 3126
+ 3126 11480
= 11481 3128
refl 11479
law 11483
subst 11482 10710 10683 10711 11484
spec 10435 64 10436
subst 11478 11479 11127 11485 11486
* 5 11439
+ 3594 11488
* 17 3417
+ 3597 11490
= 11491 1
+ 5 11488
+ 17 11490
= 11494 25
= 11490 1
+ 59 59
+ 69 69
= 11498 1
+ 64 59
+ 3126 69
= 11501 3128
refl 11500
law 11503
subst 11502 59 64 3202 11504
= 11498 4242
refl 11497
law 11507
subst 11506 59 64 3202 11508
subst 11499 11500 3880 11505 11509
spec 72 1 7620
subst 11496 11497 3880 11510 11511
refl 11493
law 11513
subst 11495 11488 3880 11512 11514
+ 1 11490
= 11491 11516
refl 11489
law 11518
subst 11517 3594 5 3609 11519
subst 11492 11493 11476 11515 11520
spec 3615 11439 3621
subst 11475 11489 11476 11521 11522
subst 11475 11476 11127 11487 11523
refl 11472
law 11525
subst 11474 11467 11127 11524 11526
+ 1 11469
= 11470 11528
= 11037 1
* 51 11439
+ 3657 11531
= 11046 1
+ 51 11531
= 11049 302
= 10578 1
= 10587 1
+ 1 55
= 10590 8
refl 11538
law 11540
subst 11539 55 1 3353 11541
= 10587 10752
refl 3836
law 11544
subst 11543 55 1 3353 11545
subst 11537 11538 11439 11542 11546
spec 3690 1 10638
subst 11536 3836 11439 11547 11548
refl 11534
law 11550
subst 11535 11531 11439 11549 11551
+ 1 10578
= 11046 11553
refl 11532
law 11555
subst 11554 3657 51 3680 11556
subst 11533 11534 11440 11552 11557
spec 3687 11439 3693
subst 11530 11532 11440 11558 11559
refl 11468
law 11561
subst 11529 11466 11440 11560 11562
subst 11471 11472 11444 11527 11563
spec 4250 11440 4251
subst 11443 11468 11444 11564 11565
subst 11443 11444 11130 11465 11566
* 3361 2496
* 3425 2493
= 11569 4248
= 2493 1
+ 11439 51
= 10796 1
+ 1 302
spec 10338 1 10340
+ 1 5101
= 10799 8
refl 11576
law 11578
subst 11577 5101 302 10772 11579
spec 11454 51 11455
subst 11573 11576 11574 11580 11581
subst 11573 11574 11440 11575 11582
= 2493 5101
= 2317 1
= 10810 1
spec 3837 1 3838
subst 11586 3836 11439 11547 11587
= 2317 64
refl 2458
law 11590
subst 11589 231 3803 3864 11591
subst 11585 3835 11439 11588 11592
refl 2496
law 11594
subst 11584 2458 11439 11593 11595
subst 11571 11572 11440 11583 11596
refl 11568
law 11598
subst 11570 2496 11440 11597 11599
* 1 2493
= 10270 11601
refl 2497
law 11603
subst 11602 6 3361 3791 11604
subst 11438 11568 11441 11600 11605
subst 11438 11441 11130 11567 11606
refl 11435
law 11608
subst 11437 2497 11130 11607 11609
* 1 10270
= 11124 11611
subst 11612 231 3803 3864 11115
subst 11126 11435 11131 11610 11613
subst 11126 11131 11123 11434 11614
subst 11125 11111 11123 11615 11115
+ 1 11439
+ 1 11617
+ 51 11618
+ 51 11619
* 3361 11620
* 3425 10839
= 11622 1
+ 11620 11117
+ 3126 11169
+ 10839 11625
= 11626 1
+ 11619 11117
+ 51 11628
+ 10838 11625
+ 51 11630
= 11631 302
= 11630 1
+ 11618 11117
+ 51 11634
+ 10303 11625
+ 51 11636
= 11637 302
= 11636 1
+ 11617 11117
+ 1 11640
+ 10302 11625
+ 5 11642
= 11643 8
= 11642 1
+ 11439 11117
+ 1 11646
+ 3417 11625
+ 5 11648
= 11649 8
spec 11454 11117 11455
refl 11647
law 11652
subst 11650 11646 11119 11651 11653
+ 10302 1
+ 5 11452
= 11655 11656
spec 22 11439 3945
spec 11657 11117 11658
subst 11645 11647 11120 11654 11659
refl 11641
law 11661
subst 11644 11640 11120 11660 11662
+ 10303 1
+ 5 11655
= 11664 11665
spec 22 11617 3945
spec 11666 11117 11667
subst 11639 11641 11121 11663 11668
refl 11635
law 11670
subst 11638 11634 11121 11669 11671
+ 10838 1
+ 51 11664
= 11673 11674
spec 3476 11618 3477
spec 11675 11117 11676
subst 11633 11635 11122 11672 11677
refl 11629
law 11679
subst 11632 11628 11122 11678 11680
+ 10839 1
+ 51 11673
= 11682 11683
spec 3476 11619 3477
spec 11684 11117 11685
subst 11627 11629 11123 11681 11686
* 51 11620
* 5 11620
+ 11688 11689
* 51 10839
* 17 10839
+ 11691 11692
= 11693 1
+ 11620 11689
+ 10839 11692
= 11696 11682
= 11692 1
+ 64 11127
+ 64 11699
+ 5 11700
+ 3126 11132
+ 3126 11702
+ 17 11703
= 11704 1
+ 5 11699
+ 64 11706
+ 17 11702
+ 3126 11708
= 11709 3128
= 11708 1
+ 64 11250
+ 3126 11252
= 11713 3128
refl 11712
law 11715
subst 11714 11250 10316 11257 11716
spec 10435 11127 10436
subst 11711 11712 11116 11717 11718
refl 11707
law 11720
subst 11710 11706 11116 11719 11721
spec 10435 11699 10436
subst 11705 11707 11117 11722 11723
* 5 11619
+ 3594 11725
* 17 10838
+ 3597 11727
= 11728 1
+ 5 11725
+ 17 11727
= 11731 25
= 11727 1
+ 64 3880
+ 64 11734
+ 5 11735
+ 3126 3884
+ 3126 11737
+ 17 11738
= 11739 1
+ 5 11734
+ 64 11741
+ 17 11737
+ 3126 11743
= 11744 3128
= 11743 1
+ 64 11476
+ 3126 11477
= 11748 3128
refl 11747
law 11750
subst 11749 11476 11127 11487 11751
spec 10435 3880 10436
subst 11746 11747 11699 11752 11753
refl 11742
law 11755
subst 11745 11741 11699 11754 11756
spec 10435 11734 10436
subst 11740 11742 11700 11757 11758
* 5 11618
+ 3594 11760
* 17 10303
+ 3597 11762
= 11763 1
+ 5 11760
+ 17 11762
= 11766 25
= 11762 1
* 5 11617
+ 59 11769
* 17 10302
+ 69 11771
= 11772 1
+ 64 11769
+ 3126 11771
= 11775 3128
= 11771 1
+ 59 11488
+ 69 11490
= 11779 1
+ 64 11488
+ 3126 11490
= 11782 3128
refl 11781
law 11784
subst 11783 11488 3880 11512 11785
= 11779 11516
refl 11778
law 11788
subst 11787 59 64 3202 11789
subst 11780 11781 11734 11786 11790
spec 72 11439 7620
subst 11777 11778 11734 11791 11792
refl 11774
law 11794
subst 11776 11769 11734 11793 11795
+ 1 11771
= 11772 11797
refl 11770
law 11799
subst 11798 59 64 3202 11800
subst 11773 11774 11735 11796 11801
spec 72 11617 7620
subst 11768 11770 11735 11802 11803
refl 11765
law 11805
subst 11767 11760 11735 11804 11806
+ 1 11762
= 11763 11808
refl 11761
law 11810
subst 11809 3594 5 3609 11811
subst 11764 11765 11736 11807 11812
spec 3615 11618 3621
subst 11733 11761 11736 11813 11814
subst 11733 11736 11700 11759 11815
refl 11730
law 11817
subst 11732 11725 11700 11816 11818
+ 1 11727
= 11728 11820
refl 11726
law 11822
subst 11821 3594 5 3609 11823
subst 11729 11730 11701 11819 11824
spec 3615 11619 3621
subst 11698 11726 11701 11825 11826
subst 11698 11701 11117 11724 11827
refl 11695
law 11829
subst 11697 11689 11117 11828 11830
+ 1 11692
= 11693 11832
= 11691 1
* 51 11619
+ 3657 11835
* 51 10838
+ 3657 11837
= 11838 1
+ 51 11835
+ 51 11837
= 11841 302
= 11837 1
* 51 11618
+ 3657 11844
* 51 10303
+ 3657 11846
= 11847 1
+ 51 11844
+ 51 11846
= 11850 302
= 11846 1
* 51 11617
+ 55 11853
* 51 10302
+ 233 11855
= 11856 1
+ 1 11853
+ 5 11855
= 11859 8
= 11855 1
+ 55 11531
+ 233 10578
= 11863 1
+ 1 11531
+ 5 10578
= 11866 8
refl 11865
law 11868
subst 11867 11531 11439 11549 11869
= 11863 11553
refl 11862
law 11872
subst 11871 55 1 3353 11873
subst 11864 11865 11617 11870 11874
spec 3690 11439 10638
subst 11861 11862 11617 11875 11876
refl 11858
law 11878
subst 11860 11853 11617 11877 11879
+ 1 11855
= 11856 11881
refl 11854
law 11883
subst 11882 55 1 3353 11884
subst 11857 11858 11618 11880 11885
spec 3690 11617 10638
subst 11852 11854 11618 11886 11887
refl 11849
law 11889
subst 11851 11844 11618 11888 11890
+ 1 11846
= 11847 11892
refl 11845
law 11894
subst 11893 3657 51 3680 11895
subst 11848 11849 11619 11891 11896
spec 3687 11618 3693
subst 11843 11845 11619 11897 11898
refl 11840
law 11900
subst 11842 11835 11619 11899 11901
+ 1 11837
= 11838 11903
refl 11836
law 11905
subst 11904 3657 51 3680 11906
subst 11839 11840 11620 11902 11907
spec 3687 11619 3693
subst 11834 11836 11620 11908 11909
refl 11690
law 11911
subst 11833 11688 11620 11910 11912
subst 11694 11695 11624 11831 11913
spec 4250 11620 4251
subst 11623 11690 11624 11914 11915
subst 11623 11624 11123 11687 11916
* 3361 2516
* 3425 2522
= 11919 4248
= 2522 1
* 3803 11440
= 11001 1
+ 11440 11440
= 11004 1
+ 11439 11440
+ 51 11926
= 11008 302
= 11007 1
+ 51 11617
+ 1 11930
spec 10338 11617 10340
+ 1 11440
+ 1 11933
= 11017 8
spec 10338 11439 10340
refl 11934
law 11937
subst 11935 11933 11930 11936 11938
spec 11454 11440 11455
subst 11929 11934 11931 11939 11940
subst 11929 11931 11619 11932 11941
refl 11927
law 11943
subst 11928 11926 11619 11942 11944
spec 11462 11440 11463
subst 11925 11927 11620 11945 11946
+ 11466 11466
= 11038 1
+ 11440 11466
= 11042 11460
refl 11950
law 11952
subst 11951 11466 11440 11560 11953
+ 1 11037
= 11038 11955
refl 11948
law 11957
subst 11956 11466 11440 11560 11958
subst 11949 11950 11924 11954 11959
spec 3837 11440 3838
subst 11923 11948 11924 11960 11961
subst 11923 11924 11620 11947 11962
* 3803 2496
= 11074 3835
refl 11964
law 11966
subst 11965 2496 11440 11597 11967
= 2522 11601
refl 2516
law 11970
subst 11969 231 3803 3864 11971
subst 11921 11964 11922 11968 11972
subst 11921 11922 11620 11963 11973
refl 11918
law 11975
subst 11920 2516 11620 11974 11976
* 1 2522
= 10254 11978
refl 2517
law 11980
subst 11979 6 3361 3791 11981
subst 11113 11918 11621 11977 11982
subst 11113 11621 11123 11917 11983
subst 11113 11123 11111 11616 11984
subst 11113 11111 11111 11115 11985
subst 11112 2517 11111 11986 11981
* 10256 2458
* 231 11108
= 11988 11989
spec 2462 9 3030
spec 11990 2497 11991
subst 11110 11111 2517 11987 11992
refl 2528
law 11994
subst 11107 2528 11106 11993 11995
= 1 10291
+ 10293 11106
+ 10288 1
* 231 11999
+ 10296 2458
= 12000 12001
* 231 8
+ 2317 2458
= 12003 12004
all 12005
spec 74 231 3030
spec 12006 10279 12007
spec 12002 10280 12008
refl 10282
law 12010
subst 11997 10282 11998 12009 12011
subst 11105 11106 2528 11996 12012
subst 10292 10293 2527 11103 12013
refl 2529
law 12015
subst 10286 2529 10282 12014 12016
= 10277 2458
+ 10274 5
+ 10270 17
= 12019 12020
* 2448 5
+ 12022 2469
+ 12023 2483
+ 10312 64
* 2448 17
+ 12025 12026
= 12024 12027
+ 10271 2469
+ 12029 10832
+ 10288 11611
= 12030 12031
imp 12028 12032
imp 12021 12033
+ 5 17
* 369 2449
+ 12036 112
= 12035 12037
* 2122 17
+ 12039 2469
+ 12040 2473
+ 2317 2483
* 2122 112
+ 12042 12043
= 12041 12044
* 2122 12036
+ 12046 2469
+ 12047 64
* 231 369
* 12049 5
* 1 12036
+ 12050 12051
= 12048 12052
imp 12045 12053
imp 12038 12054
all 12055
+ 17 435
= 2464 12057
* 231 435
* 12059 112
+ 12060 2469
+ 12061 7780
* 12059 435
+ 2474 12063
= 12062 12064
* 12059 17
+ 12066 2469
+ 12067 64
* 231 634
* 12069 5
+ 12070 2483
= 12068 12071
imp 12065 12072
imp 12058 12073
all 12074
all 12075
all 12076
spec 2491 5 3030
spec 12077 1 12078
spec 2489 2497 12079
spec 12056 2494 12080
spec 12034 9 12081
* 2449 193
+ 12083 1
* 168 2496
+ 12085 17
= 12084 12086
spec 2500 5 3030
spec 12087 1 12088
mp 2499 12082 12089
* 2448 1
s 25
s 12092
* 12092 12093
+ 12091 12094
* 12092 17
+ 12095 12096
* 231 12083
* 12092 1
+ 12098 12099
+ 12100 12026
= 12097 12101
spec 2514 5 3030
spec 12102 1 12103
mp 2513 12090 12104
refl 10269
law 12106
subst 12018 10268 10281 12105 12107
subst 10278 10282 2529 12017 12108
+ 1 10259
+ 12110 10262
= 12111 10277
* 231 10265
= 1 10255
* 231 10271
= 12091 12115
* 2448 2458
* 231 12091
= 12117 12118
spec 2462 2317 3030
spec 12119 2497 12120
subst 12116 11111 2517 11987 12121
refl 2518
law 12123
subst 12114 2518 12113 12122 12124
+ 12115 1
+ 12126 10262
= 12127 10277
* 231 2504
= 1 10259
* 10257 1
= 12131 11989
= 2502 2460
all 12133
spec 86 231 3030
spec 12134 9 12135
spec 12132 2503 12136
refl 2520
law 12138
subst 12130 2520 12129 12137 12139
* 231 10272
+ 12115 12141
+ 12142 1
= 12143 10277
* 231 10267
= 1 10262
* 231 10275
= 11108 12147
spec 11990 2494 11991
subst 12148 2508 2523 11094 12149
refl 2524
law 12151
subst 12146 2524 12145 12150 12152
+ 1 12147
= 12154 10277
* 231 10266
+ 12113 12129
= 1 12142
* 231 10273
= 1 12159
+ 10271 1
* 231 12161
+ 12115 2458
= 12162 12163
spec 12006 10265 12007
spec 12164 2504 12165
refl 12156
law 12167
subst 12160 12156 12157 12166 12168
refl 12157
law 12170
subst 12158 12157 12156 12169 12171
= 1 10277
+ 12156 12145
+ 10273 1
* 231 12175
+ 12159 2458
= 12176 12177
spec 12006 10266 12007
spec 12178 10267 12179
subst 12173 10269 12174 12180 12107
subst 12155 12156 12157 12172 12181
subst 12144 12145 2524 12153 12182
subst 12128 12129 2520 12140 12183
subst 12112 12113 2518 12125 12184
subst 10264 10269 2529 12109 12185
gen 12186
gen 12187
mp 2532 10253 12188
intro 12189
+ 12022 10272
* 10256 17
+ 12191 12192
= 12193 1
* 1 1
+ 64 3062
+ 64 12196
+ 64 12197
+ 64 12198
+ 64 12199
+ 12195 12200
+ 1 12201
+ 1 12202
+ 1 12203
+ 51 12204
+ 51 12205
* 10256 5
+ 10312 12207
+ 12208 12026
= 1 12209
= 12209 1
+ 64 10307
+ 12195 12212
+ 1 12213
+ 1 12214
+ 1 12215
+ 51 12216
+ 51 12217
+ 12218 3058
+ 3126 10846
+ 410 12220
+ 5 12221
+ 5 12222
+ 5 12223
+ 51 12224
+ 51 12225
+ 12226 3071
= 12227 1
+ 12217 3058
+ 51 12229
+ 12225 3071
+ 51 12231
= 12232 302
= 12231 1
+ 12216 3058
+ 51 12235
+ 12224 3071
+ 51 12237
= 12238 302
= 12237 1
+ 12215 3058
+ 1 12241
+ 12223 3071
+ 5 12243
= 12244 8
= 12243 1
+ 12214 3058
+ 1 12247
+ 12222 3071
+ 5 12249
= 12250 8
= 12249 1
+ 12213 3058
+ 1 12253
+ 12221 3071
+ 5 12255
= 12256 8
= 12255 1
+ 12212 3058
+ 12195 12259
+ 12220 3071
+ 410 12261
+ 410 1
= 12262 12263
= 12261 1
+ 10307 3058
+ 64 12266
+ 10846 3071
+ 3126 12268
= 12269 3128
= 12268 1
+ 10306 3058
+ 64 12272
+ 10355 3071
+ 3126 12274
= 12275 3128
= 12274 1
+ 10305 3058
+ 64 12278
+ 10354 3071
+ 3126 12280
= 12281 3128
= 12280 1
+ 10304 3058
+ 64 12284
+ 10353 3071
+ 3126 12286
= 12287 3128
= 12286 1
+ 10303 3058
+ 64 12290
+ 10352 3071
+ 3126 12292
= 12293 3128
= 12292 1
+ 10302 3058
+ 5 12296
+ 10351 3071
+ 17 12298
= 12299 25
= 12298 1
+ 3417 3058
+ 5 12302
+ 3422 3071
+ 17 12304
= 12305 25
spec 10498 3058 10499
refl 12303
law 12308
subst 12306 12302 3060 12307 12309
+ 10351 1
+ 17 10496
= 12311 12312
spec 3571 3417 3572
spec 12313 3058 12314
subst 12301 12303 3061 12310 12315
refl 12297
law 12317
subst 12300 12296 3061 12316 12318
+ 10352 1
+ 17 12311
= 12320 12321
spec 3571 10302 3572
spec 12322 3058 12323
subst 12295 12297 3062 12319 12324
refl 12291
law 12326
subst 12294 12290 3062 12325 12327
+ 10353 1
+ 3126 12320
= 12329 12330
spec 4041 10303 4042
spec 12331 3058 12332
subst 12289 12291 12196 12328 12333
refl 12285
law 12335
subst 12288 12284 12196 12334 12336
+ 10354 1
+ 3126 12329
= 12338 12339
spec 4041 10304 4042
spec 12340 3058 12341
subst 12283 12285 12197 12337 12342
refl 12279
law 12344
subst 12282 12278 12197 12343 12345
+ 10355 1
+ 3126 12338
= 12347 12348
spec 4041 10305 4042
spec 12349 3058 12350
subst 12277 12279 12198 12346 12351
refl 12273
law 12353
subst 12276 12272 12198 12352 12354
+ 10846 1
+ 3126 12347
= 12356 12357
spec 4041 10306 4042
spec 12358 3058 12359
subst 12271 12273 12199 12355 12360
refl 12267
law 12362
subst 12270 12266 12199 12361 12363
+ 12220 1
+ 3126 12356
= 12365 12366
spec 4041 10307 4042
spec 12367 3058 12368
subst 12265 12267 12200 12364 12369
refl 12260
law 12371
subst 12264 12259 12200 12370 12372
+ 12221 1
+ 410 12365
= 12374 12375
+ 3070 5
+ 12377 1
+ 3070 8
= 12378 12379
all 12380
spec 23 12195 3030
spec 12381 12212 12382
spec 12376 3058 12383
subst 12258 12260 12201 12373 12384
refl 12254
law 12386
subst 12257 12253 12201 12385 12387
+ 12222 1
+ 5 12374
= 12389 12390
spec 22 12213 3945
spec 12391 3058 12392
subst 12252 12254 12202 12388 12393
refl 12248
law 12395
subst 12251 12247 12202 12394 12396
+ 12223 1
+ 5 12389
= 12398 12399
spec 22 12214 3945
spec 12400 3058 12401
subst 12246 12248 12203 12397 12402
refl 12242
law 12404
subst 12245 12241 12203 12403 12405
+ 12224 1
+ 5 12398
= 12407 12408
spec 22 12215 3945
spec 12409 3058 12410
subst 12240 12242 12204 12406 12411
refl 12236
law 12413
subst 12239 12235 12204 12412 12414
+ 12225 1
+ 51 12407
= 12416 12417
spec 3476 12216 3477
spec 12418 3058 12419
subst 12234 12236 12205 12415 12420
refl 12230
law 12422
subst 12233 12229 12205 12421 12423
+ 12226 1
+ 51 12416
= 12425 12426
spec 3476 12217 3477
spec 12427 3058 12428
subst 12228 12230 12206 12424 12429
+ 12218 2511
+ 12226 12026
= 12432 12425
= 12026 1
* 3417 5
spec 3646 5 3647
= 12026 2483
refl 2511
law 12438
subst 12437 2317 3417 10819 12439
subst 12434 12435 3058 12436 12440
refl 12431
law 12442
subst 12433 2511 3058 12441 12443
+ 1 12026
= 12209 12445
= 12208 1
+ 12195 64
+ 1 12448
+ 10311 12449
+ 5 10847
+ 51 12451
+ 51 12452
+ 410 3126
+ 5 12454
+ 12453 12455
= 12456 1
+ 10310 12449
+ 51 12458
+ 12452 12455
+ 51 12460
= 12461 302
= 12460 1
+ 10309 12449
+ 51 12464
+ 12451 12455
+ 51 12466
= 12467 302
= 12466 1
+ 10308 12449
+ 1 12470
+ 10847 12455
+ 5 12472
= 12473 8
= 12472 1
+ 10307 12449
+ 1 12476
+ 10846 12455
+ 5 12478
= 12479 8
= 12478 1
+ 12195 10307
+ 1 12482
+ 64 12483
+ 410 10846
+ 5 12485
+ 3126 12486
= 12487 1
+ 64 12482
+ 1 12489
+ 3126 12485
+ 5 12491
= 12492 8
+ 3126 12263
+ 410 3128
= 12494 12495
spec 3931 12195 3932
spec 12496 10307 12497
refl 12490
law 12499
subst 12493 12489 12213 12498 12500
spec 3925 12482 3933
subst 12488 12490 12214 12501 12502
+ 10306 12449
+ 64 12504
+ 10355 12455
+ 3126 12506
= 12507 3128
= 12506 1
+ 12195 10306
+ 1 12510
+ 64 12511
+ 410 10355
+ 5 12513
+ 3126 12514
= 12515 1
+ 64 12510
+ 1 12517
+ 3126 12513
+ 5 12519
= 12520 8
spec 12496 10306 12497
refl 12518
law 12523
subst 12521 12517 12482 12522 12524
spec 3925 12510 3933
subst 12516 12518 12483 12525 12526
+ 10305 12449
+ 64 12528
+ 10354 12455
+ 3126 12530
= 12531 3128
= 12530 1
+ 12195 10305
+ 1 12534
+ 64 12535
+ 410 10354
+ 5 12537
+ 3126 12538
= 12539 1
+ 64 12534
+ 1 12541
+ 3126 12537
+ 5 12543
= 12544 8
spec 12496 10305 12497
refl 12542
law 12547
subst 12545 12541 12510 12546 12548
spec 3925 12534 3933
subst 12540 12542 12511 12549 12550
+ 10304 12449
+ 64 12552
+ 10353 12455
+ 3126 12554
= 12555 3128
= 12554 1
+ 12195 10304
+ 1 12558
+ 64 12559
+ 410 10353
+ 5 12561
+ 3126 12562
= 12563 1
+ 64 12558
+ 1 12565
+ 3126 12561
+ 5 12567
= 12568 8
spec 12496 10304 12497
refl 12566
law 12571
subst 12569 12565 12534 12570 12572
spec 3925 12558 3933
subst 12564 12566 12535 12573 12574
+ 10303 12449
+ 64 12576
+ 10352 12455
+ 3126 12578
= 12579 3128
= 12578 1
+ 12195 10405
+ 1 12582
+ 5 12583
+ 410 10410
+ 5 12585
+ 17 12586
= 12587 1
+ 5 12582
+ 1 12589
+ 17 12585
+ 5 12591
= 12592 8
= 12591 1
+ 12195 10428
+ 410 10430
= 12596 12263
refl 12595
law 12598
subst 12597 10428 10304 10437 12599
+ 17 12263
+ 410 25
= 12601 12602
spec 3459 12195 3460
spec 12603 10405 12604
subst 12594 12595 12558 12600 12605
refl 12590
law 12607
subst 12593 12589 12558 12606 12608
spec 32 12582 10446
subst 12588 12590 12559 12609 12610
+ 10302 12449
+ 5 12612
+ 10351 12455
+ 17 12614
= 12615 25
= 12614 1
+ 12195 10315
+ 1 12618
+ 5 12619
+ 410 10320
+ 5 12621
+ 17 12622
= 12623 1
+ 5 12618
+ 1 12625
+ 17 12621
+ 5 12627
= 12628 8
= 12627 1
+ 12195 10472
+ 410 10474
= 12632 12263
refl 12631
law 12634
subst 12633 10472 10405 10477 12635
spec 12603 10315 12604
subst 12630 12631 12582 12636 12637
refl 12626
law 12639
subst 12629 12625 12582 12638 12640
spec 32 12618 10446
subst 12624 12626 12583 12641 12642
+ 3417 12449
+ 5 12644
+ 3422 12455
+ 17 12646
= 12647 25
= 12646 1
+ 12195 10683
+ 1 12650
+ 5 12651
+ 410 10685
+ 5 12653
+ 17 12654
= 12655 1
+ 5 12650
+ 1 12657
+ 17 12653
+ 5 12659
= 12660 8
= 12659 1
+ 12195 10688
+ 410 10690
= 12664 12263
refl 12663
law 12666
subst 12665 10688 10315 10693 12667
spec 12603 10683 12604
subst 12662 12663 12618 12668 12669
refl 12658
law 12671
subst 12661 12657 12618 12670 12672
spec 32 12650 10446
subst 12656 12658 12619 12673 12674
+ 5 12449
+ 5 12676
+ 17 12455
+ 17 12678
= 12679 25
= 12678 1
+ 5 12448
+ 1 12682
+ 17 12454
+ 5 12684
= 12685 8
= 12684 1
+ 12195 10710
+ 410 11480
= 12689 12263
refl 12688
law 12691
subst 12690 10710 10683 10711 12692
spec 12603 64 12604
subst 12687 12688 12650 12693 12694
refl 12683
law 12696
subst 12686 12682 12650 12695 12697
spec 32 12448 10446
subst 12681 12683 12651 12698 12699
refl 12677
law 12701
subst 12680 12676 12651 12700 12702
spec 10498 12449 10499
subst 12649 12677 12652 12703 12704
subst 12649 12652 12619 12675 12705
refl 12645
law 12707
subst 12648 12644 12619 12706 12708
spec 12313 12449 12314
subst 12617 12645 12620 12709 12710
subst 12617 12620 12583 12643 12711
refl 12613
law 12713
subst 12616 12612 12583 12712 12714
spec 12322 12449 12323
subst 12581 12613 12584 12715 12716
subst 12581 12584 12559 12611 12717
refl 12577
law 12719
subst 12580 12576 12559 12718 12720
spec 12331 12449 12332
subst 12557 12577 12560 12721 12722
subst 12557 12560 12535 12575 12723
refl 12553
law 12725
subst 12556 12552 12535 12724 12726
spec 12340 12449 12341
subst 12533 12553 12536 12727 12728
subst 12533 12536 12511 12551 12729
refl 12529
law 12731
subst 12532 12528 12511 12730 12732
spec 12349 12449 12350
subst 12509 12529 12512 12733 12734
subst 12509 12512 12483 12527 12735
refl 12505
law 12737
subst 12508 12504 12483 12736 12738
spec 12358 12449 12359
subst 12481 12505 12484 12739 12740
subst 12481 12484 12214 12503 12741
refl 12477
law 12743
subst 12480 12476 12214 12742 12744
+ 10847 1
+ 5 12356
= 12746 12747
spec 22 10307 3945
spec 12748 12449 12749
subst 12475 12477 12215 12745 12750
refl 12471
law 12752
subst 12474 12470 12215 12751 12753
+ 12451 1
+ 5 12746
= 12755 12756
spec 22 10308 3945
spec 12757 12449 12758
subst 12469 12471 12216 12754 12759
refl 12465
law 12761
subst 12468 12464 12216 12760 12762
+ 12452 1
+ 51 12755
= 12764 12765
spec 3476 10309 3477
spec 12766 12449 12767
subst 12463 12465 12217 12763 12768
refl 12459
law 12770
subst 12462 12458 12217 12769 12771
+ 12453 1
+ 51 12764
= 12773 12774
spec 3476 10310 3477
spec 12775 12449 12776
subst 12457 12459 12218 12772 12777
+ 10311 2509
+ 12453 12207
= 12780 12773
= 12207 1
+ 51 13
* 12783 1
+ 51 12035
* 12785 5
= 12786 1
* 13 1
+ 55 12788
* 12035 5
+ 233 12790
= 12791 1
+ 1 12788
+ 5 12790
= 12794 8
= 12790 1
+ 12195 59
+ 410 69
= 12798 12263
refl 12797
law 12800
subst 12799 59 64 3202 12801
* 12035 1
+ 59 70
= 12803 12804
spec 79 5 4185
spec 12805 1 12806
subst 12796 12797 12448 12802 12807
refl 12793
law 12809
subst 12795 12788 12448 12808 12810
+ 1 12790
= 12791 12812
refl 12789
law 12814
subst 12813 55 1 3353 12815
subst 12792 12793 12449 12811 12816
* 12785 1
+ 55 12803
= 12818 12819
spec 3365 13 3366
spec 12820 1 12821
subst 12787 12789 12449 12817 12822
= 12207 64
= 10256 1
+ 13 51
+ 12035 51
= 12827 1
+ 1 3361
spec 10338 5 10340
+ 1 3741
+ 5 2446
= 12832 8
refl 12831
law 12834
subst 12833 3741 3361 3747 12835
+ 12035 1
= 12837 31
spec 22 5 3945
spec 12838 51 12839
subst 12828 12831 12829 12836 12840
subst 12828 12829 12783 12830 12841
s 13
= 1 12827
+ 13 0
s 12845
+ 12035 0
s 12847
= 12848 193
add0 13
law 12850
refl 12846
law 12852
subst 12849 12845 13 12851 12853
addS 13 0
law 12855
subst 12828 12846 12843 12854 12856
refl 12826
law 12858
subst 12844 12826 12843 12857 12859
= 10256 193
spec 3745 1 3746
refl 9
law 12863
subst 12861 8 13 12862 12864
subst 12825 12843 12826 12860 12865
subst 12825 12826 12783 12842 12866
refl 2509
law 12868
subst 12824 9 12783 12867 12869
subst 12782 12784 12449 12823 12870
refl 12779
law 12872
subst 12781 2509 12449 12871 12873
+ 1 12207
= 12208 12875
refl 2510
law 12877
subst 12876 2508 10311 10836 12878
subst 12447 12779 12450 12874 12879
subst 12447 12450 12218 12778 12880
refl 2512
law 12882
subst 12446 2510 12218 12881 12883
subst 12211 12431 12219 12444 12884
subst 12211 12219 12206 12430 12885
subst 12210 2512 12206 12886 12883
+ 5 3525
+ 64 12888
+ 64 12889
+ 64 12890
+ 64 12891
+ 12195 12892
+ 1 12893
+ 1 12894
+ 1 12895
+ 51 12896
+ 51 12897
+ 64 3524
+ 12898 12899
+ 17 3528
+ 3126 12901
+ 3126 12902
+ 3126 12903
+ 3126 12904
+ 410 12905
+ 5 12906
+ 5 12907
+ 5 12908
+ 51 12909
+ 51 12910
+ 3126 3527
+ 12911 12912
= 12913 1
+ 12897 12899
+ 51 12915
+ 12910 12912
+ 51 12917
= 12918 302
= 12917 1
+ 12896 12899
+ 51 12921
+ 12909 12912
+ 51 12923
= 12924 302
= 12923 1
+ 12895 12899
+ 1 12927
+ 12908 12912
+ 5 12929
= 12930 8
= 12929 1
+ 12894 12899
+ 1 12933
+ 12907 12912
+ 5 12935
= 12936 8
= 12935 1
+ 12893 12899
+ 1 12939
+ 12906 12912
+ 5 12941
= 12942 8
= 12941 1
+ 12892 12899
+ 12195 12945
+ 12905 12912
+ 410 12947
= 12948 12263
= 12947 1
+ 12891 12899
+ 64 12951
+ 12904 12912
+ 3126 12953
= 12954 3128
= 12953 1
+ 12890 12899
+ 64 12957
+ 12903 12912
+ 3126 12959
= 12960 3128
= 12959 1
+ 12889 12899
+ 64 12963
+ 12902 12912
+ 3126 12965
= 12966 3128
= 12965 1
+ 12888 12899
+ 64 12969
+ 12901 12912
+ 3126 12971
= 12972 3128
= 12971 1
+ 64 3061
+ 5 12975
spec 10435 3061 10436
+ 3525 12899
+ 5 12978
+ 3528 12912
+ 17 12980
= 12981 25
= 12980 1
+ 64 3060
+ 5 12984
spec 10435 3060 10436
+ 3524 12899
+ 5 12987
+ 3527 12912
+ 17 12989
= 12990 25
= 12989 1
+ 64 3059
+ 5 12993
spec 10435 3059 10436
+ 410 12899
+ 5 12996
+ 3070 12912
+ 17 12998
= 12999 25
= 12998 1
+ 64 3543
+ 3126 3545
= 13003 3128
refl 13002
law 13005
subst 13004 3543 3059 3559 13006
+ 3070 3128
+ 3126 3549
= 13008 13009
spec 3556 64 3557
spec 13010 3524 13011
subst 13001 13002 12993 13007 13012
refl 12997
law 13014
subst 13000 12996 12993 13013 13015
spec 3569 12899 3573
subst 12992 12997 12994 13016 13017
subst 12992 12994 12984 12995 13018
refl 12988
law 13020
subst 12991 12987 12984 13019 13021
spec 3581 12899 3582
subst 12983 12988 12985 13022 13023
subst 12983 12985 12975 12986 13024
refl 12979
law 13026
subst 12982 12978 12975 13025 13027
+ 12901 1
+ 17 3579
= 13029 13030
spec 3571 3525 3572
spec 13031 12899 13032
subst 12974 12979 12976 13028 13033
subst 12974 12976 12196 12977 13034
refl 12970
law 13036
subst 12973 12969 12196 13035 13037
+ 12902 1
+ 3126 13029
= 13039 13040
spec 4041 12888 4042
spec 13041 12899 13042
subst 12968 12970 12197 13038 13043
refl 12964
law 13045
subst 12967 12963 12197 13044 13046
+ 12903 1
+ 3126 13039
= 13048 13049
spec 4041 12889 4042
spec 13050 12899 13051
subst 12962 12964 12198 13047 13052
refl 12958
law 13054
subst 12961 12957 12198 13053 13055
+ 12904 1
+ 3126 13048
= 13057 13058
spec 4041 12890 4042
spec 13059 12899 13060
subst 12956 12958 12199 13056 13061
refl 12952
law 13063
subst 12955 12951 12199 13062 13064
+ 12905 1
+ 3126 13057
= 13066 13067
spec 4041 12891 4042
spec 13068 12899 13069
subst 12950 12952 12200 13065 13070
refl 12946
law 13072
subst 12949 12945 12200 13071 13073
+ 12906 1
+ 410 13066
= 13075 13076
spec 12381 12892 12382
spec 13077 12899 13078
subst 12944 12946 12201 13074 13079
refl 12940
law 13081
subst 12943 12939 12201 13080 13082
+ 12907 1
+ 5 13075
= 13084 13085
spec 22 12893 3945
spec 13086 12899 13087
subst 12938 12940 12202 13083 13088
refl 12934
law 13090
subst 12937 12933 12202 13089 13091
+ 12908 1
+ 5 13084
= 13093 13094
spec 22 12894 3945
spec 13095 12899 13096
subst 12932 12934 12203 13092 13097
refl 12928
law 13099
subst 12931 12927 12203 13098 13100
+ 12909 1
+ 5 13093
= 13102 13103
spec 22 12895 3945
spec 13104 12899 13105
subst 12926 12928 12204 13101 13106
refl 12922
law 13108
subst 12925 12921 12204 13107 13109
+ 12910 1
+ 51 13102
= 13111 13112
spec 3476 12896 3477
spec 13113 12899 13114
subst 12920 12922 12205 13110 13115
refl 12916
law 13117
subst 12919 12915 12205 13116 13118
+ 12911 1
+ 51 13111
= 13120 13121
spec 3476 12897 3477
spec 13122 12899 13123
subst 12914 12916 12206 13119 13124
+ 12898 2506
+ 12911 12192
= 13127 13120
= 12192 1
* 12783 5
* 12785 17
= 13131 1
+ 64 410
+ 5 13133
spec 10435 410 10436
* 13 5
+ 233 13136
* 12035 17
+ 3668 13138
= 13139 1
+ 5 13136
+ 17 13138
= 13142 25
spec 12805 5 12806
refl 13141
law 13145
subst 13143 13136 13133 13144 13146
+ 1 13138
= 13139 13148
refl 13137
law 13150
subst 13149 233 5 3674 13151
subst 13140 13141 13134 13147 13152
spec 12820 5 12821
subst 13132 13137 13134 13153 13154
subst 13132 13134 12899 13135 13155
= 12192 2483
refl 2506
law 13158
subst 13157 9 12783 12867 13159
subst 13129 13130 12899 13156 13160
refl 13126
law 13162
subst 13128 2506 12899 13161 13163
+ 1 12192
= 12193 13165
= 12191 1
+ 12195 12890
+ 1 13168
+ 1 13169
+ 1 13170
+ 51 13171
+ 51 13172
+ 3880 13173
+ 410 12903
+ 5 13175
+ 5 13176
+ 5 13177
+ 51 13178
+ 51 13179
+ 3884 13180
= 13181 1
+ 12195 12891
+ 1 13183
+ 1 13184
+ 1 13185
+ 51 13186
+ 51 13187
+ 64 13188
+ 410 12904
+ 5 13190
+ 5 13191
+ 5 13192
+ 51 13193
+ 51 13194
+ 3126 13195
= 13196 1
+ 64 13187
+ 51 13198
+ 3126 13194
+ 51 13200
= 13201 302
= 13200 1
+ 64 13186
+ 51 13204
+ 3126 13193
+ 51 13206
= 13207 302
= 13206 1
+ 64 13185
+ 1 13210
+ 3126 13192
+ 5 13212
= 13213 8
= 13212 1
+ 64 13184
+ 1 13216
+ 3126 13191
+ 5 13218
= 13219 8
= 13218 1
+ 64 13183
+ 1 13222
+ 3126 13190
+ 5 13224
= 13225 8
spec 12496 12891 12497
refl 13223
law 13228
subst 13226 13222 12893 13227 13229
spec 3925 13183 3933
subst 13221 13223 12894 13230 13231
refl 13217
law 13233
subst 13220 13216 12894 13232 13234
spec 3925 13184 3933
subst 13215 13217 12895 13235 13236
refl 13211
law 13238
subst 13214 13210 12895 13237 13239
spec 3925 13185 3933
subst 13209 13211 12896 13240 13241
refl 13205
law 13243
subst 13208 13204 12896 13242 13244
spec 10371 13186 10372
subst 13203 13205 12897 13245 13246
refl 13199
law 13248
subst 13202 13198 12897 13247 13249
spec 10371 13187 10372
subst 13197 13199 12898 13250 13251
+ 64 13173
+ 64 13253
+ 3126 13180
+ 3126 13255
= 13256 3128
= 13255 1
+ 64 13172
+ 51 13259
+ 3126 13179
+ 51 13261
= 13262 302
= 13261 1
+ 64 13171
+ 51 13265
+ 3126 13178
+ 51 13267
= 13268 302
= 13267 1
+ 64 13170
+ 1 13271
+ 3126 13177
+ 5 13273
= 13274 8
= 13273 1
+ 64 13169
+ 1 13277
+ 3126 13176
+ 5 13279
= 13280 8
= 13279 1
+ 64 13168
+ 1 13283
+ 3126 13175
+ 5 13285
= 13286 8
spec 12496 12890 12497
refl 13284
law 13289
subst 13287 13283 13183 13288 13290
spec 3925 13168 3933
subst 13282 13284 13184 13291 13292
refl 13278
law 13294
subst 13281 13277 13184 13293 13295
spec 3925 13169 3933
subst 13276 13278 13185 13296 13297
refl 13272
law 13299
subst 13275 13271 13185 13298 13300
spec 3925 13170 3933
subst 13270 13272 13186 13301 13302
refl 13266
law 13304
subst 13269 13265 13186 13303 13305
spec 10371 13171 10372
subst 13264 13266 13187 13306 13307
refl 13260
law 13309
subst 13263 13259 13187 13308 13310
spec 10371 13172 10372
subst 13258 13260 13188 13311 13312
refl 13254
law 13314
subst 13257 13253 13188 13313 13315
+ 3884 1
+ 3126 3128
= 13317 13318
spec 4041 64 4042
spec 13319 13173 13320
subst 13182 13254 13189 13316 13321
subst 13182 13189 12898 13252 13322
+ 3880 2504
+ 3884 10272
= 13325 13317
= 10272 1
+ 51 12783
* 12783 13328
+ 51 12785
* 12785 13330
= 13331 1
+ 64 3525
+ 64 13333
+ 12195 13334
+ 1 13335
+ 1 13336
+ 13328 13337
+ 3126 3528
+ 3126 13339
+ 410 13340
+ 5 13341
+ 5 13342
+ 13330 13343
= 13344 1
+ 12783 13337
+ 51 13346
+ 12785 13343
+ 51 13348
= 13349 302
= 13348 1
+ 13 13337
+ 51 13352
+ 12035 13343
+ 51 13354
= 13355 302
= 13354 1
+ 5 13337
+ 1 13358
+ 17 13343
+ 5 13360
= 13361 8
= 13360 1
+ 5 13336
+ 1 13364
+ 17 13342
+ 5 13366
= 13367 8
= 13366 1
+ 5 13335
+ 1 13370
+ 17 13341
+ 5 13372
= 13373 8
= 13372 1
+ 5 13334
+ 12195 13376
+ 17 13340
+ 410 13378
= 13379 12263
= 13378 1
+ 5 13333
+ 64 13382
+ 17 13339
+ 3126 13384
= 13385 3128
spec 10435 3525 10436
refl 13383
law 13388
subst 13386 13382 12889 13387 13389
spec 10435 13333 10436
subst 13381 13383 12890 13390 13391
refl 13377
law 13393
subst 13380 13376 12890 13392 13394
spec 12603 13334 12604
subst 13375 13377 13168 13395 13396
refl 13371
law 13398
subst 13374 13370 13168 13397 13399
spec 32 13335 10446
subst 13369 13371 13169 13400 13401
refl 13365
law 13403
subst 13368 13364 13169 13402 13404
spec 32 13336 10446
subst 13363 13365 13170 13405 13406
refl 13359
law 13408
subst 13362 13358 13170 13407 13409
spec 12838 13337 12839
subst 13357 13359 13171 13410 13411
refl 13353
law 13413
subst 13356 13352 13171 13412 13414
+ 12785 1
+ 51 12837
= 13416 13417
spec 3476 13 3477
spec 13418 13337 13419
subst 13351 13353 13172 13415 13420
refl 13347
law 13422
subst 13350 13346 13172 13421 13423
+ 13330 1
+ 51 13416
= 13425 13426
spec 3476 12783 3477
spec 13427 13337 13428
subst 13345 13347 13173 13424 13429
* 51 13328
* 13 13328
+ 13431 13432
* 51 13330
* 12035 13330
+ 13434 13435
= 13436 1
+ 13328 13432
+ 13330 13435
= 13439 13425
= 13435 1
+ 1 12449
+ 13442 13333
+ 5 12455
+ 13444 13339
= 13445 1
+ 12449 13333
+ 1 13447
+ 12455 13339
+ 5 13449
= 13450 8
= 13449 1
+ 12448 13333
+ 1 13453
+ 12454 13339
+ 5 13455
= 13456 8
+ 12454 1
= 13458 12495
spec 12381 64 12382
spec 13459 13333 13460
refl 13454
law 13462
subst 13457 13453 13335 13461 13463
+ 12455 1
+ 5 13458
= 13465 13466
spec 22 12448 3945
spec 13467 13333 13468
subst 13452 13454 13336 13464 13469
refl 13448
law 13471
subst 13451 13447 13336 13470 13472
+ 13444 1
+ 5 13465
= 13474 13475
spec 22 12449 3945
spec 13476 13333 13477
subst 13446 13448 13337 13473 13478
* 1 13328
* 5 13328
+ 13480 13481
* 5 13330
* 17 13330
+ 13483 13484
= 13485 1
+ 13442 13481
+ 13444 13484
= 13488 13474
= 13484 1
+ 5 12899
spec 10435 3524 10436
* 5 12783
+ 3594 13493
* 17 12785
+ 3597 13495
= 13496 1
+ 5 13493
+ 17 13495
= 13499 25
= 13495 1
* 5 13
+ 3594 13502
* 17 12035
+ 3597 13504
= 13505 1
+ 5 13502
+ 17 13504
= 13508 25
= 13504 1
+ 59 410
+ 69 3070
= 13512 3607
refl 13511
law 13514
subst 13513 59 64 3202 13515
spec 72 5 7620
subst 13510 13511 13133 13516 13517
refl 13507
law 13519
subst 13509 13502 13133 13518 13520
+ 1 13504
= 13505 13522
refl 13503
law 13524
subst 13523 3594 5 3609 13525
subst 13506 13507 13134 13521 13526
spec 3615 13 3621
subst 13501 13503 13134 13527 13528
subst 13501 13134 12899 13135 13529
refl 13498
law 13531
subst 13500 13493 12899 13530 13532
+ 1 13495
= 13496 13534
refl 13494
law 13536
subst 13535 3594 5 3609 13537
subst 13497 13498 13491 13533 13538
spec 3615 12783 3621
subst 13490 13494 13491 13539 13540
subst 13490 13491 13333 13492 13541
refl 13487
law 13543
subst 13489 13481 13333 13542 13544
+ 1 13484
= 13485 13546
= 13483 1
* 1 12783
+ 52 13549
* 5 12785
+ 3594 13551
= 13552 1
+ 1 13549
+ 5 13551
= 13555 8
= 13551 1
* 1 13
+ 52 13558
* 5 12035
+ 3594 13560
= 13561 1
+ 1 13558
+ 5 13560
= 13564 8
* 5 8
+ 410 59
= 13566 13567
spec 73 1 4163
spec 13568 5 13569
refl 13563
law 13571
subst 13565 13558 12448 13570 13572
+ 1 13560
= 13561 13574
refl 13559
law 13576
subst 13575 52 1 4156 13577
subst 13562 13563 12449 13573 13578
spec 4162 13 4164
subst 13557 13559 12449 13579 13580
refl 13554
law 13582
subst 13556 13549 12449 13581 13583
+ 1 13551
= 13552 13585
refl 13550
law 13587
subst 13586 52 1 4156 13588
subst 13553 13554 13442 13584 13589
spec 4162 12783 4164
subst 13548 13550 13442 13590 13591
refl 13482
law 13593
subst 13547 13480 13442 13592 13594
subst 13486 13487 13443 13545 13595
spec 12805 13328 12806
subst 13441 13482 13443 13596 13597
subst 13441 13443 13337 13479 13598
refl 13438
law 13600
subst 13440 13432 13337 13599 13601
+ 1 13435
= 13436 13603
= 13434 1
* 51 12783
+ 3657 13606
* 51 12785
+ 3657 13608
= 13609 1
+ 51 13606
+ 51 13608
= 13612 302
= 13608 1
* 51 13
+ 3657 13615
* 51 12035
+ 3657 13617
= 13618 1
+ 51 13615
+ 51 13617
= 13621 302
= 13617 1
+ 55 233
+ 233 3668
= 13625 1
+ 5 3668
= 13627 8
refl 10752
law 13629
subst 13628 233 5 3674 13630
= 13625 3678
refl 13624
law 13633
subst 13632 55 1 3353 13634
subst 13626 10752 13 13631 13635
spec 3690 5 10638
subst 13623 13624 13 13636 13637
refl 13620
law 13639
subst 13622 13615 13 13638 13640
+ 1 13617
= 13618 13642
refl 13616
law 13644
subst 13643 3657 51 3680 13645
subst 13619 13620 12783 13641 13646
spec 3687 13 3693
subst 13614 13616 12783 13647 13648
refl 13611
law 13650
subst 13613 13606 12783 13649 13651
+ 1 13608
= 13609 13653
refl 13607
law 13655
subst 13654 3657 51 3680 13656
subst 13610 13611 13328 13652 13657
spec 3687 12783 3693
subst 13605 13607 13328 13658 13659
refl 13433
law 13661
subst 13604 13431 13328 13660 13662
subst 13437 13438 13338 13602 13663
spec 12820 13328 12821
subst 13332 13433 13338 13664 13665
subst 13332 13338 13173 13430 13666
* 12783 2503
* 12785 10258
= 13669 12818
= 10258 1
+ 12783 51
+ 12785 51
= 13673 1
+ 51 12826
+ 51 12827
= 13676 302
refl 13675
law 13678
subst 13677 12826 12783 12842 13679
spec 13418 51 13419
subst 13674 13675 13328 13680 13681
s 12783
= 1 13673
+ 12783 0
s 13685
+ 12785 0
s 13687
= 13688 193
add0 12783
law 13690
refl 13686
law 13692
subst 13689 13685 12783 13691 13693
addS 12783 0
law 13695
subst 13674 13686 13683 13694 13696
refl 13672
law 13698
subst 13684 13672 13683 13697 13699
= 10258 193
refl 2503
law 13702
subst 13701 9 12783 12867 13703
subst 13671 13683 13672 13700 13704
subst 13671 13672 13328 13682 13705
refl 13668
law 13707
subst 13670 2503 13328 13706 13708
* 1 10258
= 10272 13710
refl 2504
law 13712
subst 13711 9 12783 12867 13713
subst 13327 13668 13329 13709 13714
subst 13327 13329 13173 13667 13715
refl 13324
law 13717
subst 13326 2504 13173 13716 13718
+ 1 10272
= 12191 13720
= 12022 1
* 3417 1
* 3422 5
= 13724 1
spec 3646 1 3647
subst 13725 11497 3880 11510 13726
= 12022 64
refl 2502
law 13729
subst 13728 2317 3417 10819 13730
subst 13722 13723 3880 13727 13731
refl 2505
law 13733
subst 13721 2502 3880 13732 13734
subst 13167 13324 13174 13719 13735
subst 13167 13174 12898 13323 13736
refl 2507
law 13738
subst 13166 2505 12898 13737 13739
subst 12194 13126 12900 13164 13740
subst 12194 12900 12206 13125 13741
subst 12194 12206 2512 12887 13742
gen 13743
gen 13744
mp 2515 12190 13745
intro 13746
= 12019 1
= 1 12020
= 12020 1
+ 11130 5
+ 11135 17
= 13752 1
+ 11129 5
+ 51 13754
+ 11134 17
+ 51 13756
= 13757 302
= 13756 1
+ 11128 5
+ 1 13760
+ 11133 17
+ 5 13762
= 13763 8
= 13762 1
+ 11127 5
+ 1 13766
+ 11132 17
+ 5 13768
= 13769 8
= 13768 1
+ 10683 5
+ 64 13772
+ 10685 17
+ 3126 13774
= 13775 3128
spec 10698 5 10699
refl 13773
law 13778
subst 13776 13772 10315 13777 13779
spec 11284 5 11285
subst 13771 13773 10316 13780 13781
refl 13767
law 13783
subst 13770 13766 10316 13782 13784
spec 11294 5 11295
subst 13765 13767 10317 13785 13786
refl 13761
law 13788
subst 13764 13760 10317 13787 13789
spec 11304 5 11305
subst 13759 13761 11203 13790 13791
refl 13755
law 13793
subst 13758 13754 11203 13792 13794
spec 11314 5 11315
subst 13753 13755 11204 13795 13796
= 12020 42
refl 2498
law 13799
subst 13798 2497 11130 11607 13800
subst 13750 13751 11204 13797 13801
subst 13749 2498 11204 13802 13800
+ 10318 1
+ 10323 5
= 13805 1
+ 10317 1
+ 51 13807
+ 10322 5
+ 51 13809
= 13810 302
= 13809 1
+ 10316 1
+ 1 13813
+ 10321 5
+ 5 13815
= 13816 8
= 13815 1
+ 1 10315
+ 64 13819
spec 3925 10315 3933
+ 10315 1
+ 64 13822
+ 10320 5
+ 3126 13824
= 13825 3128
= 13824 1
+ 1 3417
+ 64 13828
spec 3925 3417 3933
+ 64 11452
+ 3422 5
+ 3126 13832
= 13833 3128
= 13832 1
+ 5 13
spec 32 5 10446
+ 17 18
= 13838 25
refl 11453
law 13840
subst 13839 8 13 12862 13841
spec 10498 1 10499
subst 13835 11453 13836 13842 13843
subst 13835 13836 13828 13837 13844
refl 13831
law 13846
subst 13834 11452 13828 13845 13847
spec 10508 1 10509
subst 13827 13831 13829 13848 13849
subst 13827 13829 13819 13830 13850
refl 13823
law 13852
subst 13826 13822 13819 13851 13853
spec 10518 1 10519
subst 13818 13823 13820 13854 13855
subst 13818 13820 10317 13821 13856
refl 13814
law 13858
subst 13817 13813 10317 13857 13859
spec 10528 1 10529
subst 13812 13814 11203 13860 13861
refl 13808
law 13863
subst 13811 13807 11203 13862 13864
spec 10538 1 10539
subst 13806 13808 11204 13865 13866
= 12019 13
refl 2495
law 13869
subst 13868 2494 10318 10828 13870
subst 13748 13804 11204 13867 13871
subst 13748 11204 2498 13803 13872
gen 13873
gen 13874
mp 2501 13747 13875
intro 13876
+ 2473 2475
+ 2480 13878
+ 2484 13878
= 13879 13880
* 5 6
+ 12060 13882
+ 13883 3126
+ 13884 1
* 12069 17
* 5 112
+ 13886 13887
+ 13888 1
= 13885 13889
= 13884 13888
imp 13890 13891
* 2135 127
* 17 168
+ 13893 13894
+ 13895 3926
+ 13896 1
= 13897 8
= 13896 5
imp 13898 13899
all 13900
spec 40 2480 3030
spec 13901 2484 13902
spec 13892 13878 13903
* 5 127
+ 13905 12063
+ 13884 13906
= 13907 1
+ 2478 2475
+ 64 2473
+ 2469 13910
+ 13909 13911
+ 12060 12063
+ 3126 13905
+ 13882 13914
+ 13913 13915
= 13916 1
* 2467 5
+ 13918 2468
+ 2483 2471
+ 2469 13920
+ 13919 13921
* 12059 127
+ 12066 13923
* 5 435
+ 13887 13925
+ 13882 13926
+ 13924 13927
= 13928 1
+ 13918 2483
+ 13930 2472
+ 12066 13887
+ 13923 13882
+ 13933 13925
+ 13932 13934
= 13935 1
+ 13930 2476
+ 2448 13905
+ 13938 12063
+ 13932 13939
= 13940 1
* 127 127
+ 13942 13942
+ 13905 13943
+ 13905 13944
+ 5 13945
+ 5 13946
+ 2473 13947
+ 2483 13948
+ 13888 13906
= 1 13950
= 13950 1
+ 13905 13905
+ 5 13953
+ 5 13954
+ 2483 13955
+ 2473 13943
+ 13956 13957
* 17 435
+ 13959 13959
+ 17 13960
+ 17 13961
+ 13887 13962
* 435 435
+ 13964 13964
+ 13905 13965
+ 13963 13966
= 13967 1
+ 13955 13957
+ 2483 13969
+ 13962 13966
+ 13887 13971
+ 13887 1
= 13972 13973
= 13971 1
+ 2473 13946
+ 5 13976
+ 13905 1
+ 17 13978
+ 13905 25
= 13979 13980
spec 3459 2473 3460
spec 13981 13946 13982
+ 13954 13957
+ 5 13984
+ 13961 13966
+ 17 13986
= 13987 25
= 13986 1
+ 2473 13945
+ 5 13990
spec 13981 13945 13982
+ 13953 13957
+ 5 13993
+ 13960 13966
+ 17 13995
= 13996 25
= 13995 1
+ 2473 13944
+ 13905 13999
+ 13959 13978
+ 13959 1
+ 13905 14002
= 14001 14003
* 112 583
+ 14005 8
+ 14005 1
+ 5 14007
= 14006 14008
all 14009
spec 34 13905 3030
spec 14010 2473 14011
spec 14004 13944 14012
+ 13905 13957
+ 13905 14014
+ 13959 13966
+ 13959 14016
= 14017 14002
spec 14004 13943 14012
refl 14015
law 14020
subst 14018 14014 13999 14019 14021
+ 13960 1
+ 13959 14002
= 14023 14024
+ 14005 5
+ 14026 1
= 14027 14006
all 14028
spec 23 13905 3030
spec 14029 13905 14030
spec 14025 13957 14031
subst 13998 14015 14000 14022 14032
subst 13998 14000 13990 14013 14033
refl 13994
law 14035
subst 13997 13993 13990 14034 14036
+ 13961 1
+ 17 14023
= 14038 14039
spec 3571 13953 3572
spec 14040 13957 14041
subst 13989 13994 13991 14037 14042
subst 13989 13991 13976 13992 14043
refl 13985
law 14045
subst 13988 13984 13976 14044 14046
+ 13962 1
+ 17 14038
= 14048 14049
spec 3571 13954 3572
spec 14050 13957 14051
subst 13975 13985 13977 14047 14052
subst 13975 13977 13948 13983 14053
refl 13970
law 14055
subst 13974 13969 13948 14054 14056
+ 13963 1
+ 13887 14048
= 14058 14059
* 17 127
+ 14061 5
+ 14062 1
+ 14061 8
= 14063 14064
all 14065
spec 23 2483 3030
spec 14066 13955 14067
spec 14060 13957 14068
subst 13968 13970 13949 14057 14069
+ 13956 13878
+ 13963 13906
= 14072 14058
= 13906 13978
= 12063 1
+ 127 127
* 14076 127
+ 435 435
* 14078 1
+ 6067 6067
= 14079 14080
+ 583 5
* 14082 1
+ 6349 59
= 14083 14084
all 14085
spec 80 127 3030
spec 14086 127 14087
spec 14081 127 14088
= 12063 7780
= 12059 1
* 3803 127
* 3803 435
= 14093 1
+ 6022 6022
+ 8991 8991
= 14096 1
+ 127 6022
+ 435 8991
= 14099 8996
refl 14098
law 14101
subst 14100 6022 127 9004 14102
+ 1 8991
= 14096 14104
refl 14095
law 14106
subst 14105 6022 127 9004 14107
subst 14097 14098 14076 14103 14108
spec 3837 127 3838
subst 14094 14095 14076 14109 14110
= 12059 7780
refl 2467
law 14113
subst 14112 231 3803 3864 14114
subst 14091 14092 14076 14111 14115
refl 2475
law 14117
subst 14090 2467 14076 14116 14118
subst 14075 14077 13943 14089 14119
refl 13878
law 14121
subst 14074 2475 13943 14120 14122
refl 14071
law 14124
subst 14073 13878 13957 14123 14125
+ 1 13906
= 13950 14127
= 13888 1
+ 13955 2483
+ 13962 13887
= 14131 1
+ 2483 13954
+ 5 14133
+ 17 13973
+ 13887 25
= 14135 14136
spec 3459 2483 3460
spec 14137 13954 14138
+ 13954 2483
+ 5 14140
+ 13961 13887
+ 17 14142
= 14143 25
= 14142 1
+ 2483 13953
+ 5 14146
spec 14137 13953 14138
+ 13953 2483
+ 5 14149
+ 13960 13887
+ 17 14151
= 14152 25
= 14151 1
+ 2483 13905
+ 13905 14155
+ 13959 13973
+ 13887 14002
= 14157 14158
spec 14010 2483 14011
spec 14159 13905 14160
+ 13905 2483
+ 13905 14162
+ 13959 13887
+ 13959 14164
= 14165 14002
+ 1 13959
= 14002 14167
spec 15 13905 3030
spec 14168 2483 14169
refl 14163
law 14171
subst 14166 14162 14155 14170 14172
spec 14025 2483 14031
subst 14154 14163 14156 14173 14174
subst 14154 14156 14146 14161 14175
refl 14150
law 14177
subst 14153 14149 14146 14176 14178
spec 14040 2483 14041
subst 14145 14150 14147 14179 14180
subst 14145 14147 14133 14148 14181
refl 14141
law 14183
subst 14144 14140 14133 14182 14184
spec 14050 2483 14051
subst 14132 14141 14134 14185 14186
subst 14132 14134 13956 14139 14187
+ 1 13887
= 13888 14189
= 13886 1
+ 51 14076
+ 51 14192
* 14193 5
+ 51 14078
+ 51 14195
* 14196 17
= 14197 1
* 14192 5
+ 233 14199
* 14195 17
+ 3668 14201
= 14202 1
+ 5 14199
+ 17 14201
= 14205 25
= 14201 1
* 14076 5
+ 233 14208
* 14078 17
+ 3668 14210
= 14211 1
+ 5 14208
+ 17 14210
= 14214 25
= 14210 1
+ 8018 8018
+ 2990 2990
= 14218 1
+ 13905 8018
+ 13959 2990
= 14221 14002
= 6067 7780
spec 66 127 3030
spec 14223 5 14224
refl 14220
law 14226
subst 14222 8018 13905 14225 14227
+ 1 2990
= 14218 14229
refl 14217
law 14231
subst 14230 8018 13905 14225 14232
subst 14219 14220 13953 14228 14233
spec 14081 5 14088
subst 14216 14217 13953 14234 14235
refl 14213
law 14237
subst 14215 14208 13953 14236 14238
+ 1 14210
= 14211 14240
refl 14209
law 14242
subst 14241 233 5 3674 14243
subst 14212 14213 13954 14239 14244
* 14195 1
+ 55 14079
= 14246 14247
spec 3365 14076 3366
spec 14248 5 14249
subst 14207 14209 13954 14245 14250
refl 14204
law 14252
subst 14206 14199 13954 14251 14253
+ 1 14201
= 14202 14255
refl 14200
law 14257
subst 14256 233 5 3674 14258
subst 14203 14204 13955 14254 14259
* 14196 1
+ 55 14246
= 14261 14262
spec 3365 14192 3366
spec 14263 5 14264
subst 14198 14200 13955 14260 14265
= 13886 2483
= 12069 1
+ 51 127
* 3803 14269
+ 51 435
* 3803 14271
= 14272 1
+ 14269 14269
+ 14271 14271
= 14275 1
+ 127 14269
+ 51 14277
+ 435 14271
+ 51 14279
= 14280 302
+ 435 302
+ 51 8996
= 14282 14283
+ 583 8
+ 5 1104
= 14285 14286
all 14287
spec 34 127 3030
spec 14288 51 14289
spec 14284 127 14290
refl 14278
law 14292
subst 14281 14277 14192 14291 14293
+ 14271 1
= 14295 14283
spec 3476 127 3477
spec 14296 14269 14297
subst 14276 14278 14193 14294 14298
* 51 14269
+ 14300 14300
* 51 14271
+ 14302 14302
= 14303 1
+ 14269 14300
+ 14271 14302
= 14306 14295
= 14302 1
+ 3657 6022
+ 3657 8991
= 14310 1
+ 51 6022
+ 51 8991
= 14313 302
refl 14312
law 14315
subst 14314 6022 127 9004 14316
= 14310 14104
refl 14309
law 14319
subst 14318 3657 51 3680 14320
subst 14311 14312 14269 14317 14321
spec 3687 127 3693
subst 14308 14309 14269 14322 14323
refl 14305
law 14325
subst 14307 14300 14269 14324 14326
+ 1 14302
= 14303 14328
refl 14301
law 14330
subst 14329 14300 14269 14324 14331
subst 14304 14305 14274 14327 14332
spec 3837 14269 3838
subst 14273 14301 14274 14333 14334
subst 14273 14274 14193 14299 14335
* 3803 632
* 3803 634
= 14338 3835
= 634 1
+ 127 51
+ 1 435
= 8996 14342
spec 15 127 3030
spec 14343 51 14344
+ 435 51
= 1 14346
= 14346 1
+ 127 0
s 14349
+ 435 0
s 14351
= 14352 193
add0 127
law 14354
refl 14350
law 14356
subst 14353 14349 127 14355 14357
addS 127 0
law 14359
subst 14348 14350 632 14358 14360
refl 14341
law 14362
subst 14347 14341 632 14361 14363
subst 14340 14341 14269 14345 14364
refl 14337
law 14366
subst 14339 632 14269 14365 14367
* 1 634
= 12069 14369
refl 2481
law 14371
subst 14370 231 3803 3864 14372
subst 14268 14337 14270 14368 14373
subst 14268 14270 14193 14336 14374
refl 2482
law 14376
subst 14267 2481 14193 14375 14377
subst 14191 14194 13955 14266 14378
refl 2484
law 14380
subst 14190 2482 13955 14379 14381
subst 14129 14130 13956 14188 14382
refl 13880
law 14384
subst 14128 2484 13956 14383 14385
subst 13952 14071 13958 14126 14386
subst 13952 13958 13949 14070 14387
subst 13951 13880 13949 14388 14385
+ 5 13943
+ 5 14390
+ 2473 14391
+ 14146 14392
+ 13887 13960
+ 17 13965
+ 17 14395
+ 13905 14396
+ 14394 14397
= 14398 1
+ 13953 14392
+ 2483 14400
+ 13960 14397
+ 13887 14402
= 14403 13973
= 14402 1
+ 5 13944
+ 5 14406
+ 2473 14407
+ 13905 14408
+ 13959 13965
+ 17 14410
+ 17 14411
+ 13905 14412
+ 13959 14413
= 14414 1
+ 13905 14407
+ 2473 14416
+ 13959 14412
+ 13905 14418
= 14419 13978
= 14418 1
+ 13905 14406
+ 5 14422
+ 13959 14411
+ 17 14424
= 14425 25
+ 13959 25
+ 17 14002
= 14427 14428
spec 14010 5 14011
spec 14429 13944 14430
refl 14423
law 14432
subst 14426 14422 13946 14431 14433
spec 14429 14406 14430
subst 14421 14423 13947 14434 14435
refl 14417
law 14437
subst 14420 14416 13947 14436 14438
spec 14004 14407 14012
subst 14415 14417 13948 14439 14440
+ 13905 14392
+ 13905 14442
+ 13959 14397
+ 13959 14444
= 14445 14002
= 14444 1
+ 13905 14391
+ 2473 14448
+ 13959 14396
+ 13905 14450
= 14451 13978
= 14450 1
+ 13905 14390
+ 5 14454
+ 13959 14395
+ 17 14456
= 14457 25
spec 14429 13943 14430
refl 14455
law 14460
subst 14458 14454 14406 14459 14461
spec 14429 14390 14430
subst 14453 14455 14407 14462 14463
refl 14449
law 14465
subst 14452 14448 14407 14464 14466
spec 14004 14391 14012
subst 14447 14449 14408 14467 14468
refl 14443
law 14470
subst 14446 14442 14408 14469 14471
spec 14025 14392 14031
subst 14405 14443 14409 14472 14473
subst 14405 14409 13948 14441 14474
refl 14401
law 14476
subst 14404 14400 13948 14475 14477
+ 14394 1
+ 13887 14023
= 14479 14480
spec 14066 13953 14067
spec 14481 14392 14482
subst 14399 14401 13949 14478 14483
+ 14146 2476
+ 14394 13939
= 14486 14479
= 13939 1
+ 2473 3417
+ 14489 13943
+ 13905 3422
+ 14491 13965
= 14492 1
+ 3417 13943
+ 2473 14494
+ 3422 13965
+ 13905 14496
= 14497 13978
spec 10498 13943 10499
refl 14495
law 14500
subst 14498 14494 14391 14499 14501
+ 14491 1
+ 13905 10496
= 14503 14504
+ 13959 5
+ 14506 1
+ 13959 8
= 14507 14508
all 14509
spec 23 2473 3030
spec 14510 3417 14511
spec 14505 13943 14512
subst 14493 14495 14392 14502 14513
+ 14489 2475
+ 14491 12063
= 14516 14503
refl 14515
law 14518
subst 14517 2475 13943 14120 14519
+ 1 12063
= 13939 14521
= 13938 1
+ 3417 2473
+ 3422 13905
= 14525 1
+ 2473 5
+ 5 14527
spec 13981 5 13982
+ 5 2473
+ 5 14530
+ 17 13905
+ 17 14532
= 14533 25
spec 3745 2473 3746
refl 14531
law 14536
subst 14534 14530 14527 14535 14537
spec 10498 2473 10499
subst 14526 14531 14528 14538 14539
subst 14526 14528 14489 14529 14540
+ 1 13905
= 13938 14542
refl 2474
law 14544
subst 14543 2317 3417 10819 14545
subst 14523 14524 14489 14541 14546
refl 2476
law 14548
subst 14522 2474 14489 14547 14549
subst 14488 14515 14490 14520 14550
subst 14488 14490 14392 14514 14551
refl 14485
law 14553
subst 14487 2476 14392 14552 14554
+ 1 13939
= 13940 14556
= 13932 1
= 13932 14189
= 12066 1
= 12066 2483
refl 13918
law 14562
subst 14561 2467 14076 14116 14563
subst 14560 14208 13953 14236 14564
refl 13930
law 14566
subst 14559 13918 13953 14565 14567
subst 14558 14149 14146 14176 14568
refl 13937
law 14570
subst 14557 13930 14146 14569 14571
subst 13941 14485 14393 14555 14572
subst 13941 14393 13949 14484 14573
subst 13941 13949 13880 14389 14574
+ 13932 1
= 14576 13940
= 1 13934
refl 2472
law 14579
subst 14578 2472 2476 3030 14580
subst 14577 2476 2472 14581 14571
subst 13936 13937 13880 14575 14582
+ 2996 2996
+ 13905 14584
+ 13905 14585
+ 2471 14586
+ 2483 14587
+ 12195 14588
+ 1 14589
= 1 13935
+ 2471 14584
+ 12195 14592
+ 1 14593
+ 14146 14594
+ 4285 4285
+ 13925 14596
+ 410 14597
+ 5 14598
+ 14394 14599
= 14600 1
+ 12195 14587
+ 1 14602
+ 2483 14603
+ 13959 14596
+ 13959 14605
+ 13925 14606
+ 410 14607
+ 5 14608
+ 13887 14609
= 14610 1
+ 2483 14602
+ 1 14612
+ 13887 14608
+ 5 14614
= 14615 8
+ 13887 12263
+ 410 13973
= 14617 14618
+ 14061 1
+ 5 14620
= 14064 14621
all 14622
spec 34 2483 3030
spec 14623 12195 14624
spec 14619 14587 14625
refl 14613
law 14627
subst 14616 14612 14589 14626 14628
+ 13887 8
+ 5 13973
= 14630 14631
spec 14623 1 14624
spec 14632 14602 14633
subst 14611 14613 14590 14629 14634
+ 13953 14594
+ 2483 14636
+ 13960 14599
+ 13887 14638
= 14639 13973
= 14638 1
+ 2471 14585
+ 12195 14642
+ 1 14643
+ 13905 14644
+ 13925 14605
+ 410 14646
+ 5 14647
+ 13959 14648
= 14649 1
+ 13905 14643
+ 1 14651
+ 13959 14647
+ 5 14653
= 14654 8
= 14653 1
+ 13905 14642
+ 12195 14657
+ 13959 14646
+ 410 14659
= 14660 12263
+ 13925 1
+ 13959 14662
+ 13925 14002
= 14663 14664
spec 14010 2471 14011
spec 14665 14585 14666
refl 14658
law 14668
subst 14661 14657 14587 14667 14669
+ 13959 12263
+ 410 14002
= 14671 14672
spec 14010 12195 14011
spec 14673 14642 14674
subst 14656 14658 14602 14670 14675
refl 14652
law 14677
subst 14655 14651 14602 14676 14678
+ 5 14002
= 14508 14680
spec 14010 1 14011
spec 14681 14643 14682
subst 14650 14652 14603 14679 14683
+ 13905 14594
+ 13905 14685
+ 13959 14599
+ 13959 14687
= 14688 14002
= 14687 1
+ 13905 14593
+ 1 14691
+ 13959 14598
+ 5 14693
= 14694 8
= 14693 1
+ 13905 14592
+ 12195 14697
+ 13959 14597
+ 410 14699
= 14700 12263
spec 14665 14584 14666
refl 14698
law 14703
subst 14701 14697 14642 14702 14704
spec 14673 14592 14674
subst 14696 14698 14643 14705 14706
refl 14692
law 14708
subst 14695 14691 14643 14707 14709
spec 14681 14593 14682
subst 14690 14692 14644 14710 14711
refl 14686
law 14713
subst 14689 14685 14644 14712 14714
spec 14025 14594 14031
subst 14641 14686 14645 14715 14716
subst 14641 14645 14603 14684 14717
refl 14637
law 14719
subst 14640 14636 14603 14718 14720
spec 14481 14594 14482
subst 14601 14637 14604 14721 14722
subst 14601 14604 14590 14635 14723
+ 14146 2472
+ 14394 13934
= 14726 14479
= 13934 1
+ 12195 14584
+ 1 14729
+ 14730 2471
+ 410 14596
+ 5 14732
+ 14733 13925
= 14734 1
+ 14729 2471
+ 1 14736
+ 14732 13925
+ 5 14738
= 14739 8
= 14738 1
+ 14584 2471
+ 12195 14742
+ 14596 13925
+ 410 14744
= 14745 12263
= 14744 1
+ 2471 2996
+ 2996 14748
+ 4285 14662
+ 4285 1
+ 13925 14751
= 14750 14752
* 435 583
+ 14754 8
+ 14754 1
+ 5 14756
= 14755 14757
all 14758
spec 34 2996 3030
spec 14759 2471 14760
spec 14753 2996 14761
+ 2996 2471
+ 2996 14763
+ 4285 13925
+ 4285 14765
= 14766 14751
+ 1 4285
= 14751 14768
spec 15 2996 3030
spec 14769 2471 14770
refl 14764
law 14772
subst 14767 14763 14748 14771 14773
+ 14596 1
+ 4285 14751
= 14775 14776
+ 14754 5
+ 14778 1
= 14779 14755
all 14780
spec 23 2996 3030
spec 14781 2996 14782
spec 14777 2471 14783
subst 14747 14764 14749 14774 14784
subst 14747 14749 14592 14762 14785
refl 14743
law 14787
subst 14746 14742 14592 14786 14788
+ 14732 1
+ 410 14775
= 14790 14791
spec 12381 14584 12382
spec 14792 2471 14793
subst 14741 14743 14593 14789 14794
refl 14737
law 14796
subst 14740 14736 14593 14795 14797
+ 14733 1
+ 5 14790
= 14799 14800
spec 22 14729 3945
spec 14801 2471 14802
subst 14735 14737 14594 14798 14803
+ 1 13925
= 13934 14805
= 13933 1
+ 1 12195
+ 14584 14808
+ 14596 3524
= 14810 1
+ 12195 2996
+ 1 14812
+ 2996 14813
+ 410 4285
+ 5 14815
+ 4285 14816
= 14817 1
+ 2996 14812
+ 1 14819
+ 4285 14815
+ 5 14821
= 14822 8
+ 4285 12263
+ 410 14751
= 14824 14825
spec 14759 12195 14760
spec 14826 2996 14827
refl 14820
law 14829
subst 14823 14819 14729 14828 14830
+ 4285 8
+ 5 14751
= 14832 14833
spec 14759 1 14760
spec 14834 14812 14835
subst 14818 14820 14730 14831 14836
+ 2996 14808
+ 2996 14838
+ 4285 3524
+ 4285 14840
= 14841 14751
= 14840 1
+ 2996 12195
+ 1 14844
+ 4285 410
+ 5 14846
= 14847 8
spec 14769 12195 14770
refl 14845
law 14850
subst 14848 14844 14812 14849 14851
spec 14834 12195 14835
subst 14843 14845 14813 14852 14853
refl 14839
law 14855
subst 14842 14838 14813 14854 14856
spec 14777 14808 14783
subst 14811 14839 14814 14857 14858
subst 14811 14814 14730 14837 14859
+ 14584 2469
+ 14596 13882
= 14862 14775
= 13882 1
* 1 302
= 3595 1
+ 52 12195
+ 1 410
= 3605 14868
refl 14867
law 14870
subst 14869 52 1 4156 14871
spec 4162 1 4164
subst 14866 14867 14808 14872 14873
= 13882 59
refl 2469
law 14876
subst 14875 193 302 10789 14877
subst 14864 14865 14808 14874 14878
refl 14861
law 14880
subst 14863 2469 14808 14879 14881
+ 1 13882
= 13933 14883
= 13923 1
* 14076 112
* 14078 127
= 14887 1
* 127 112
+ 14889 14889
* 435 127
+ 14891 14891
= 14892 1
+ 2996 14889
+ 4285 14891
= 14895 14751
spec 14223 112 14224
refl 14894
law 14898
subst 14896 14889 2996 14897 14899
+ 1 14891
= 14892 14901
refl 14890
law 14903
subst 14902 14889 2996 14897 14904
subst 14893 14894 14584 14900 14905
spec 14081 112 14088
subst 14888 14890 14584 14906 14907
= 13923 2471
refl 2468
law 14910
subst 14909 2467 14076 14116 14911
subst 14885 14886 14584 14908 14912
refl 2470
law 14914
subst 14884 2468 14584 14913 14915
subst 14807 14861 14809 14882 14916
subst 14807 14809 14730 14860 14917
subst 14806 2470 14730 14918 14580
subst 14728 14731 14594 14804 14919
refl 14725
law 14921
subst 14727 2472 14594 14920 14922
+ 1 13934
= 13935 14924
refl 13931
law 14926
subst 14925 13930 14146 14569 14927
subst 13936 14725 14595 14923 14928
subst 13936 14595 14590 14724 14929
subst 14591 13931 14590 14930 14927
+ 12195 13920
+ 1 14932
+ 14586 14933
+ 410 13926
+ 5 14935
+ 14606 14936
= 14937 1
+ 2483 14642
+ 12195 14939
+ 1 14940
+ 13905 14941
+ 13887 14646
+ 410 14943
+ 5 14944
+ 13959 14945
= 14946 1
+ 13905 14940
+ 1 14948
+ 13959 14944
+ 5 14950
= 14951 8
= 14950 1
+ 13905 14939
+ 12195 14954
+ 13959 14943
+ 410 14956
= 14957 12263
= 14956 1
+ 2483 14657
+ 13887 14659
= 14961 13973
refl 14960
law 14963
subst 14962 14657 14587 14667 14964
spec 14159 14642 14160
subst 14959 14960 14588 14965 14966
refl 14955
law 14968
subst 14958 14954 14588 14967 14969
spec 14673 14939 14674
subst 14953 14955 14589 14970 14971
refl 14949
law 14973
subst 14952 14948 14589 14972 14974
spec 14681 14940 14682
subst 14947 14949 14590 14975 14976
+ 14585 14933
+ 13905 14978
+ 14605 14936
+ 13959 14980
= 14981 14002
= 14980 1
+ 2483 14592
+ 12195 14984
+ 1 14985
+ 13905 14986
+ 13887 14597
+ 410 14988
+ 5 14989
+ 13959 14990
= 14991 1
+ 13905 14985
+ 1 14993
+ 13959 14989
+ 5 14995
= 14996 8
= 14995 1
+ 13905 14984
+ 12195 14999
+ 13959 14988
+ 410 15001
= 15002 12263
= 15001 1
+ 2483 14697
+ 13887 14699
= 15006 13973
refl 15005
law 15008
subst 15007 14697 14642 14702 15009
spec 14159 14592 14160
subst 15004 15005 14939 15010 15011
refl 15000
law 15013
subst 15003 14999 14939 15012 15014
spec 14673 14984 14674
subst 14998 15000 14940 15015 15016
refl 14994
law 15018
subst 14997 14993 14940 15017 15019
spec 14681 14985 14682
subst 14992 14994 14941 15020 15021
+ 14584 14933
+ 13905 15023
+ 14596 14936
+ 13959 15025
= 15026 14002
= 15025 1
+ 2483 14748
+ 12195 15029
+ 1 15030
+ 2996 15031
+ 13925 4285
+ 13887 15033
+ 410 15034
+ 5 15035
+ 4285 15036
= 15037 1
+ 2996 15030
+ 1 15039
+ 4285 15035
+ 5 15041
= 15042 8
= 15041 1
+ 2996 15029
+ 12195 15045
+ 4285 15034
+ 410 15047
= 15048 12263
= 15047 1
+ 2483 14749
+ 4285 15033
+ 13887 15052
= 15053 13973
refl 15051
law 15055
subst 15054 14749 14592 14762 15056
+ 4285 13973
+ 13887 14751
= 15058 15059
spec 14759 2483 14760
spec 15060 14748 15061
subst 15050 15051 14984 15057 15062
refl 15046
law 15064
subst 15049 15045 14984 15063 15065
spec 14826 15029 14827
subst 15044 15046 14985 15066 15067
refl 15040
law 15069
subst 15043 15039 14985 15068 15070
spec 14834 15030 14835
subst 15038 15040 14986 15071 15072
+ 2996 14933
+ 2996 15074
+ 4285 14936
+ 4285 15076
= 15077 14751
= 15076 1
+ 2996 14932
+ 1 15080
+ 4285 14935
+ 5 15082
= 15083 8
= 15082 1
+ 2996 13920
+ 12195 15086
+ 4285 13926
+ 410 15088
= 15089 12263
= 15088 1
+ 2483 14763
+ 13887 14765
= 15093 13973
refl 15092
law 15095
subst 15094 14763 14748 14771 15096
spec 15060 2471 15061
subst 15091 15092 15029 15097 15098
refl 15087
law 15100
subst 15090 15086 15029 15099 15101
spec 14826 13920 14827
subst 15085 15087 15030 15102 15103
refl 15081
law 15105
subst 15084 15080 15030 15104 15106
spec 14834 14932 14835
subst 15079 15081 15031 15107 15108
refl 15075
law 15110
subst 15078 15074 15031 15109 15111
spec 14777 14933 14783
subst 15028 15075 15032 15112 15113
subst 15028 15032 14986 15073 15114
refl 15024
law 15116
subst 15027 15023 14986 15115 15117
+ 14605 1
+ 13959 14775
= 15119 15120
spec 14029 14584 14030
spec 15121 14933 15122
subst 14983 15024 14987 15118 15123
subst 14983 14987 14941 15022 15124
refl 14979
law 15126
subst 14982 14978 14941 15125 15127
+ 14606 1
+ 13959 15119
= 15129 15130
spec 14029 14585 14030
spec 15131 14933 15132
subst 14938 14979 14942 15128 15133
subst 14938 14942 14590 14977 15134
+ 14586 13921
+ 14606 13927
= 15137 15129
= 13927 1
+ 14808 13920
+ 3524 1
+ 5 12263
= 15141 15142
spec 22 12195 3945
spec 15143 13920 15144
+ 1 13926
= 13927 15146
refl 13921
law 15148
subst 15147 2469 14808 14879 15149
subst 15139 15140 14933 15145 15150
refl 15136
law 15152
subst 15138 13921 14933 15151 15153
+ 1 13927
= 13928 15155
= 13924 1
+ 13953 14584
spec 14025 14584 14031
+ 13953 2468
+ 13960 13923
= 15161 14023
refl 15160
law 15163
subst 15162 2468 14584 14913 15164
+ 1 13923
= 13924 15166
refl 13919
law 15168
subst 15167 13918 13953 14565 15169
subst 15157 15160 15158 15165 15170
subst 15157 15158 14586 15159 15171
refl 13922
law 15173
subst 15156 13919 14586 15172 15174
subst 13929 15136 14934 15154 15175
subst 13929 14934 14590 15135 15176
subst 13929 14590 13931 14931 15177
subst 13929 13931 13880 14583 15178
+ 1 13915
= 15180 13928
= 1 13913
= 1 13924
* 2467 2464
* 12059 2465
= 15185 1
* 2467 2465
+ 112 435
* 12059 15188
= 15189 1
+ 14061 13943
+ 14061 15191
= 13913 1
+ 14061 14061
+ 15194 13943
* 112 435
+ 15196 15196
+ 15197 1
+ 15196 1
+ 15196 15199
= 15198 15200
* 127 583
+ 15202 5
+ 15203 1
+ 15202 8
= 15204 15205
all 15206
spec 23 14061 3030
spec 15207 14061 15208
spec 15201 13943 15209
+ 15194 2475
+ 15197 12063
= 15212 15198
refl 15211
law 15214
subst 15213 2475 13943 14120 15215
= 13913 14521
= 12060 1
* 14076 17
* 14078 112
= 15220 1
+ 146 146
* 435 112
+ 15223 15223
= 15224 1
+ 14061 146
+ 15196 15223
= 15227 15199
spec 14223 17 14224
refl 15226
law 15230
subst 15228 146 14061 15229 15231
+ 1 15223
= 15224 15233
refl 15222
law 15235
subst 15234 146 14061 15229 15236
subst 15225 15226 15194 15232 15237
spec 14081 17 14088
subst 15221 15222 15194 15238 15239
= 12060 2473
refl 2478
law 15242
subst 15241 2467 14076 14116 15243
subst 15218 15219 15194 15240 15244
refl 13909
law 15246
subst 15217 2478 15194 15245 15247
subst 15193 15211 15195 15216 15248
subst 15193 15195 15192 15210 15249
subst 15182 13909 15192 15250 15247
* 14076 2465
* 14078 15188
= 15253 1
+ 14061 13942
+ 15255 15255
+ 15196 13964
+ 15257 15257
= 15258 1
+ 13942 15255
+ 14061 15260
+ 13964 15257
+ 15196 15262
= 15263 15199
+ 13964 15199
+ 13964 1
+ 15196 15266
= 15265 15267
* 583 583
+ 15269 8
+ 15269 1
+ 5 15271
= 15270 15272
all 15273
spec 34 13942 3030
spec 15274 14061 15275
spec 15268 13942 15276
refl 15261
law 15278
subst 15264 15260 15191 15277 15279
+ 15257 1
= 15281 15267
spec 15207 13942 15208
spec 15282 15255 15283
subst 15259 15261 15192 15280 15284
* 127 2465
+ 15286 15286
* 435 15188
+ 15288 15288
= 15289 1
+ 15255 15286
+ 15257 15288
= 15292 15281
= 15288 1
+ 146 13942
+ 15223 13964
+ 1 13964
= 15296 15297
refl 15295
law 15299
subst 15298 146 14061 15229 15300
* 435 113
+ 15223 6067
= 15302 15303
spec 9034 17 9035
spec 15304 127 15305
subst 15294 15295 15255 15301 15306
refl 15291
law 15308
subst 15293 15286 15255 15307 15309
+ 1 15288
= 15289 15311
refl 15287
law 15313
subst 15312 15286 15255 15307 15314
subst 15290 15291 15256 15310 15315
spec 14081 2465 14088
subst 15254 15287 15256 15316 15317
subst 15254 15256 15192 15285 15318
* 1 15188
= 15189 15320
refl 15187
law 15322
subst 15321 2467 14076 14116 15323
subst 15190 15252 15192 15319 15324
subst 15190 15192 13909 15251 15325
* 12059 1
= 15185 15327
refl 15184
law 15329
subst 15328 2464 2465 3030 15330
subst 15186 15187 13909 15326 15331
= 1 15185
* 14076 2464
* 14078 2465
= 15335 1
+ 13905 2996
+ 15337 15337
+ 13959 4285
+ 15339 15339
= 15340 1
+ 2996 15337
+ 13905 15342
+ 4285 15339
+ 13959 15344
= 15345 14002
+ 4285 14002
+ 13959 14751
= 15347 15348
spec 14759 13905 14760
spec 15349 2996 15350
refl 15343
law 15352
subst 15346 15342 14585 15351 15353
+ 15339 1
= 15355 15348
spec 14029 2996 14030
spec 15356 15337 15357
subst 15341 15343 14586 15354 15358
* 127 2464
+ 15360 15360
* 435 2465
+ 15362 15362
= 15363 1
+ 15337 15360
+ 15339 15362
= 15366 15355
= 15362 1
+ 8018 14889
+ 2990 14891
= 15370 1
+ 13905 14889
+ 13959 14891
= 15373 14002
refl 15372
law 15375
subst 15374 14889 2996 14897 15376
= 15370 14901
refl 15369
law 15379
subst 15378 8018 13905 14225 15380
subst 15371 15372 15337 15377 15381
* 435 25
+ 2990 6067
= 15383 15384
spec 9034 5 9035
spec 15385 112 15386
subst 15368 15369 15337 15382 15387
refl 15365
law 15389
subst 15367 15360 15337 15388 15390
+ 1 15362
= 15363 15392
refl 15361
law 15394
subst 15393 15360 15337 15388 15395
subst 15364 15365 15338 15391 15396
spec 14081 2464 14088
subst 15336 15361 15338 15397 15398
subst 15336 15338 14586 15359 15399
* 1 2465
= 15185 15401
subst 15402 2467 14076 14116 15330
subst 15186 15334 14586 15400 15403
subst 15333 15184 14586 15404 15330
subst 15157 14586 15184 15405 15172
subst 15157 15184 13909 15332 15406
subst 15183 13919 13909 15407 15169
subst 15182 13909 13919 15408 15247
+ 13882 1
+ 13924 15410
= 15411 13928
= 1 13914
= 13914 1
* 1 2464
* 5 2465
= 15416 1
* 5 113
+ 13887 59
= 15418 15419
spec 73 17 4163
spec 15420 127 15421
= 15416 59
refl 15415
law 15424
subst 15423 2464 2465 3030 15425
subst 15417 15401 13920 15422 15426
= 1 15416
* 5 25
+ 3126 59
= 15429 15430
spec 73 5 4163
spec 15431 112 15432
subst 15428 15415 13910 15433 15425
subst 15414 15415 13920 15427 15434
refl 13910
law 15436
subst 15413 13910 13920 15435 15437
subst 15412 13920 13910 15438 15174
subst 15181 13919 13909 15409 15439
subst 13917 13922 13880 15179 15440
+ 2473 15192
+ 64 15442
+ 12195 15443
+ 1 15444
= 1 13916
+ 12195 13910
+ 1 15447
+ 15192 15448
+ 15196 13965
+ 15196 15450
+ 410 13914
+ 5 15452
+ 15451 15453
= 15454 1
+ 2473 15191
+ 64 15456
+ 12195 15457
+ 1 15458
+ 14061 15459
+ 13905 15450
+ 3126 15461
+ 410 15462
+ 5 15463
+ 15196 15464
= 15465 1
+ 14061 15458
+ 1 15467
+ 15196 15463
+ 5 15469
= 15470 8
= 15469 1
+ 14061 15457
+ 12195 15473
+ 15196 15462
+ 410 15475
= 15476 12263
= 15475 1
+ 14061 15456
+ 64 15479
+ 15196 15461
+ 3126 15481
= 15482 3128
+ 15196 13978
+ 13905 15199
= 15484 15485
+ 15202 1
+ 5 15487
= 15205 15488
all 15489
spec 34 14061 3030
spec 15490 2473 15491
spec 15486 15191 15492
refl 15480
law 15494
subst 15483 15479 15442 15493 15495
+ 15196 3128
+ 3126 15199
= 15497 15498
spec 15490 64 15491
spec 15499 15456 15500
subst 15478 15480 15443 15496 15501
refl 15474
law 15503
subst 15477 15473 15443 15502 15504
+ 15196 12263
+ 410 15199
= 15506 15507
spec 15490 12195 15491
spec 15508 15457 15509
subst 15472 15474 15444 15505 15510
refl 15468
law 15512
subst 15471 15467 15444 15511 15513
+ 15196 8
+ 5 15199
= 15515 15516
spec 15490 1 15491
spec 15517 15458 15518
subst 15466 15468 15445 15514 15519
+ 15191 15448
+ 14061 15521
+ 15450 15453
+ 15196 15523
= 15524 15199
= 15523 1
+ 64 13957
+ 12195 15527
+ 1 15528
+ 14061 15529
+ 3126 13966
+ 410 15531
+ 5 15532
+ 15196 15533
= 15534 1
+ 14061 15528
+ 1 15536
+ 15196 15532
+ 5 15538
= 15539 8
= 15538 1
+ 14061 15527
+ 12195 15542
+ 15196 15531
+ 410 15544
= 15545 12263
= 15544 1
+ 14061 13957
+ 64 15548
+ 15196 13966
+ 3126 15550
= 15551 3128
spec 15486 13943 15492
refl 15549
law 15554
subst 15552 15548 15456 15553 15555
spec 15499 13957 15500
subst 15547 15549 15457 15556 15557
refl 15543
law 15559
subst 15546 15542 15457 15558 15560
spec 15508 15527 15509
subst 15541 15543 15458 15561 15562
refl 15537
law 15564
subst 15540 15536 15458 15563 15565
spec 15517 15528 15518
subst 15535 15537 15459 15566 15567
+ 13943 15448
+ 14061 15569
+ 13965 15453
+ 15196 15571
= 15572 15199
= 15571 1
+ 2473 13942
+ 64 15575
+ 12195 15576
+ 1 15577
+ 13942 15578
+ 13905 13964
+ 3126 15580
+ 410 15581
+ 5 15582
+ 13964 15583
= 15584 1
+ 13942 15577
+ 1 15586
+ 13964 15582
+ 5 15588
= 15589 8
= 15588 1
+ 13942 15576
+ 12195 15592
+ 13964 15581
+ 410 15594
= 15595 12263
= 15594 1
+ 13942 15575
+ 64 15598
+ 13964 15580
+ 3126 15600
= 15601 3128
+ 13964 13978
+ 13905 15266
= 15603 15604
spec 15274 2473 15275
spec 15605 13942 15606
refl 15599
law 15608
subst 15602 15598 13957 15607 15609
+ 13964 3128
+ 3126 15266
= 15611 15612
spec 15274 64 15275
spec 15613 15575 15614
subst 15597 15599 15527 15610 15615
refl 15593
law 15617
subst 15596 15592 15527 15616 15618
+ 13964 12263
+ 410 15266
= 15620 15621
spec 15274 12195 15275
spec 15622 15576 15623
subst 15591 15593 15528 15619 15624
refl 15587
law 15626
subst 15590 15586 15528 15625 15627
+ 13964 8
+ 5 15266
= 15629 15630
spec 15274 1 15275
spec 15631 15577 15632
subst 15585 15587 15529 15628 15633
+ 13942 15448
+ 13942 15635
+ 13964 15453
+ 13964 15637
= 15638 15266
= 15637 1
+ 13942 15447
+ 1 15641
+ 13964 15452
+ 5 15643
= 15644 8
= 15643 1
+ 13942 13910
+ 12195 15647
+ 13964 13914
+ 410 15649
= 15650 12263
= 15649 1
+ 13942 2473
+ 64 15653
+ 13964 13905
+ 3126 15655
= 15656 3128
= 15266 15297
spec 15 13942 3030
spec 15658 2473 15659
refl 15654
law 15661
subst 15657 15653 15575 15660 15662
spec 15613 2473 15614
subst 15652 15654 15576 15663 15664
refl 15648
law 15666
subst 15651 15647 15576 15665 15667
spec 15622 13910 15623
subst 15646 15648 15577 15668 15669
refl 15642
law 15671
subst 15645 15641 15577 15670 15672
spec 15631 15447 15632
subst 15640 15642 15578 15673 15674
refl 15636
law 15676
subst 15639 15635 15578 15675 15677
+ 13965 1
+ 13964 15266
= 15679 15680
+ 15269 5
+ 15682 1
= 15683 15270
all 15684
spec 23 13942 3030
spec 15685 13942 15686
spec 15681 15448 15687
subst 15574 15636 15579 15678 15688
subst 15574 15579 15529 15634 15689
refl 15570
law 15691
subst 15573 15569 15529 15690 15692
+ 15450 1
+ 15196 15679
= 15694 15695
spec 15207 13943 15208
spec 15696 15448 15697
subst 15526 15570 15530 15693 15698
subst 15526 15530 15459 15568 15699
refl 15522
law 15701
subst 15525 15521 15459 15700 15702
+ 15451 1
+ 15196 15694
= 15704 15705
spec 15207 15191 15208
spec 15706 15448 15707
subst 15455 15522 15460 15703 15708
subst 15455 15460 15445 15520 15709
+ 15192 13911
+ 15451 13915
= 15712 15704
= 13915 1
+ 14808 13910
spec 15143 13910 15144
+ 1 13914
= 13915 15717
refl 13911
law 15719
subst 15718 2469 14808 14879 15720
subst 15714 15715 15448 15716 15721
refl 15711
law 15723
subst 15713 13911 15448 15722 15724
= 13916 15180
refl 13912
law 15727
subst 15726 13909 15192 15250 15728
subst 13917 15711 15449 15725 15729
subst 13917 15449 15445 15710 15730
subst 15446 13912 15445 15731 15728
+ 64 15194
+ 12195 15733
+ 1 15734
+ 15735 13957
+ 3126 15197
+ 410 15737
+ 5 15738
+ 15739 13966
= 15740 1
+ 15734 13957
+ 1 15742
+ 15738 13966
+ 5 15744
= 15745 8
= 15744 1
+ 15733 13957
+ 12195 15748
+ 15737 13966
+ 410 15750
= 15751 12263
= 15750 1
+ 15194 13957
+ 64 15754
+ 15197 13966
+ 3126 15756
= 15757 3128
= 15756 1
+ 14061 15548
+ 15196 15550
= 15761 15199
refl 15760
law 15763
subst 15762 15548 15456 15553 15764
spec 15201 13957 15209
subst 15759 15760 15479 15765 15766
subst 15759 15479 15442 15493 15767
refl 15755
law 15769
subst 15758 15754 15442 15768 15770
+ 15737 1
+ 3126 15198
= 15772 15773
spec 4041 15194 4042
spec 15774 13957 15775
subst 15753 15755 15443 15771 15776
refl 15749
law 15778
subst 15752 15748 15443 15777 15779
+ 15738 1
+ 410 15772
= 15781 15782
spec 12381 15733 12382
spec 15783 13957 15784
subst 15747 15749 15444 15780 15785
refl 15743
law 15787
subst 15746 15742 15444 15786 15788
+ 15739 1
+ 5 15781
= 15790 15791
spec 22 15734 3945
spec 15792 13957 15793
subst 15741 15743 15445 15789 15794
+ 15735 13878
+ 15739 13906
= 15797 15790
refl 15796
law 15799
subst 15798 13878 13957 14123 15800
= 13907 14127
= 13884 1
+ 12195 15194
+ 1 15804
+ 15805 64
+ 410 15197
+ 5 15807
+ 15808 3126
= 15809 1
+ 15804 64
+ 1 15811
+ 15807 3126
+ 5 15813
= 15814 8
= 15813 1
+ 15194 64
+ 12195 15817
+ 15197 3126
+ 410 15819
= 15820 12263
= 15819 1
+ 64 14061
+ 14061 15823
spec 15499 14061 15500
+ 14061 64
+ 14061 15826
+ 15196 3126
+ 15196 15828
= 15829 15199
+ 1 15196
= 15199 15831
spec 15 14061 3030
spec 15832 64 15833
refl 15827
law 15835
subst 15830 15826 15823 15834 15836
spec 15201 64 15209
subst 15822 15827 15824 15837 15838
subst 15822 15824 15733 15825 15839
refl 15818
law 15841
subst 15821 15817 15733 15840 15842
+ 15807 1
+ 410 15198
= 15844 15845
spec 12381 15194 12382
spec 15846 64 15847
subst 15816 15818 15734 15843 15848
refl 15812
law 15850
subst 15815 15811 15734 15849 15851
+ 15808 1
+ 5 15844
= 15853 15854
spec 22 15804 3945
spec 15855 64 15856
subst 15810 15812 15735 15852 15857
= 13884 4154
= 13883 1
+ 15194 14808
+ 15197 3524
= 15862 1
+ 12195 14061
+ 1 15864
+ 14061 15865
+ 410 15196
+ 5 15867
+ 15196 15868
= 15869 1
+ 14061 15864
+ 1 15871
+ 15196 15867
+ 5 15873
= 15874 8
spec 15508 14061 15509
refl 15872
law 15877
subst 15875 15871 15804 15876 15878
spec 15517 15864 15518
subst 15870 15872 15805 15879 15880
+ 14061 14808
+ 14061 15882
+ 15196 3524
+ 15196 15884
= 15885 15199
= 15884 1
+ 14061 12195
+ 1 15888
+ 15196 410
+ 5 15890
= 15891 8
spec 15832 12195 15833
refl 15889
law 15894
subst 15892 15888 15864 15893 15895
spec 15517 12195 15518
subst 15887 15889 15865 15896 15897
refl 15883
law 15899
subst 15886 15882 15865 15898 15900
spec 15201 14808 15209
subst 15863 15883 15866 15901 15902
subst 15863 15866 15805 15881 15903
+ 15194 2469
+ 15197 13882
= 15906 15198
refl 15905
law 15908
subst 15907 2469 14808 14879 15909
= 13883 14883
refl 2479
law 15912
subst 15911 2478 15194 15245 15913
subst 15860 15905 15861 15910 15914
subst 15860 15861 15805 15904 15915
refl 2480
law 15917
subst 15859 2479 15805 15916 15918
subst 15803 15806 15735 15858 15919
refl 13879
law 15921
subst 15802 2480 15735 15920 15922
subst 13908 15796 15736 15801 15923
subst 13908 15736 15445 15795 15924
subst 13908 15445 13912 15732 15925
subst 13908 13912 13880 15441 15926
mp 13881 13904 15927
intro 15928
intro 15929
gen 15930
gen 15931
gen 15932
gen 15933
gen 15934
mp 2492 13877 15935
intro 15936
* 17 2317
= 15938 1
* 231 69
= 1 15940
= 15940 1
* 3803 64
* 3803 3126
= 15944 1
+ 6139 6139
+ 6142 6142
= 15947 1
+ 64 6139
+ 3126 6142
= 15950 3128
refl 15949
law 15952
subst 15951 6139 64 6536 15953
+ 1 6142
= 15947 15955
refl 15946
law 15957
subst 15956 6139 64 6536 15958
subst 15948 15949 3880 15954 15959
spec 3837 64 3838
subst 15945 15946 3880 15960 15961
* 3803 59
* 3803 69
= 15964 3835
refl 15963
law 15966
subst 15965 59 64 3202 15967
= 15940 6568
refl 2460
law 15970
subst 15969 231 3803 3864 15971
subst 15942 15963 15943 15968 15972
subst 15942 15943 3880 15962 15973
subst 15941 2460 3880 15974 15971
= 15938 70
refl 2459
law 15977
subst 15976 2458 11439 11593 15978
subst 15939 11488 3880 11512 15979
subst 15939 3880 2460 15975 15980
gen 15981
gen 15982
mp 2463 15937 15983
intro 15984
s 2467
s 15986
+ 15987 1
= 15988 632
imp 15989 89
all 15990
imp 15991 89
imp 15992 191
= 633 15986
imp 15994 89
all 15995
imp 15996 89
= 1578 2655
s 5604
= 169 15999
imp 16000 89
all 16001
imp 16002 89
imp 16003 286
all 16004
all 16005
s 5818
* 16007 5
s 16008
= 902 16009
imp 16010 89
all 16011
imp 16012 89
* 1 16009
+ 16014 435
= 17 16015
imp 16016 89
all 16017
imp 16018 89
imp 16019 89
imp 16013 16020
imp 16021 89
imp 16022 89
imp 16006 16023
imp 16024 89
imp 16025 89
imp 247 16026
imp 16027 89
imp 16028 89
all 16029
imp 16030 89
imp 16031 89
all 16032
imp 16033 89
imp 16034 1621
imp 16035 89
imp 16036 89
imp 15998 16037
imp 16038 89
imp 16039 89
all 16040
imp 16041 89
imp 16042 89
all 16043
imp 16044 89
imp 16045 89
all 16046
imp 16047 89
imp 16048 89
all 16049
imp 16050 89
imp 15997 16051
imp 16052 89
imp 15993 16053
imp 16054 89
imp 16055 89
all 16056
s 12059
s 16058
+ 16059 1
= 16060 17
imp 16061 89
all 16062
imp 16063 89
imp 16064 191
= 25 16058
imp 16066 89
all 16067
imp 16068 89
= 1033 2536
= 169 2679
imp 16071 89
all 16072
imp 16073 89
imp 16074 286
all 16075
all 16076
s 2139
* 16078 5
s 16079
= 902 16080
imp 16081 89
all 16082
imp 16083 89
* 1 16080
+ 16085 435
= 17 16086
imp 16087 89
all 16088
imp 16089 89
imp 16090 89
imp 16084 16091
imp 16092 89
imp 16093 89
imp 16077 16094
imp 16095 89
imp 16096 89
imp 247 16097
imp 16098 89
imp 16099 89
all 16100
imp 16101 89
imp 16102 89
all 16103
imp 16104 89
imp 16105 1735
imp 16106 89
imp 16107 89
imp 16070 16108
imp 16109 89
imp 16110 89
all 16111
imp 16112 89
imp 16113 89
all 16114
imp 16115 89
imp 16116 89
all 16117
imp 16118 89
imp 16119 89
all 16120
imp 16121 89
imp 16069 16122
imp 16123 89
imp 16065 16124
imp 16125 89
imp 16126 89
all 16127
imp 16128 89
s 2448
spec 2041 16130 3030
spec 16129 168 16131
* 2201 17
+ 2122 51
* 231 16134
* 16135 5
= 16133 16136
* 14341 112
= 16138 1
* 2201 2458
* 14341 2317
= 16141 1
* 1 369
* 231 16143
* 5 632
* 231 16145
= 16146 1
* 2123 5
* 231 16148
* 15986 17
* 231 16150
= 16151 1
+ 13887 13887
+ 13887 16153
+ 13887 16154
+ 5 16155
+ 5 16156
+ 2467 51
* 231 16158
* 16159 17
= 1 16160
= 16160 1
+ 112 112
+ 112 16163
+ 112 16164
+ 51 16165
+ 51 16166
* 16167 5
+ 127 14076
+ 127 16169
+ 51 16170
+ 51 16171
* 16172 17
= 16173 1
* 16166 5
+ 233 16175
* 16171 17
+ 3668 16177
= 16178 1
+ 5 16175
+ 17 16177
= 16181 25
= 16177 1
* 16165 5
+ 233 16184
* 16170 17
+ 3668 16186
= 16187 1
+ 5 16184
+ 17 16186
= 16190 25
= 16186 1
* 16164 5
+ 148 16193
* 16169 17
+ 146 16195
= 16196 1
+ 13887 16193
+ 14061 16195
= 16199 14620
= 16195 1
* 16163 5
+ 148 16202
+ 146 15219
= 16204 1
+ 13887 16202
+ 14061 15219
= 16207 14620
= 15219 1
+ 148 148
= 15222 1
+ 13887 148
= 15226 14620
= 4401 2471
spec 66 112 3030
spec 16214 5 16215
refl 16212
law 16217
subst 16213 148 13887 16216 16218
+ 1 146
= 15222 16220
refl 16210
law 16222
subst 16221 148 13887 16216 16223
subst 16211 16212 16153 16219 16224
* 14076 1
+ 4401 4401
= 16226 16227
* 546 1
+ 6067 59
= 16229 16230
all 16231
spec 80 112 3030
spec 16232 112 16233
spec 16228 5 16234
subst 16209 16210 16153 16225 16235
refl 16206
law 16237
subst 16208 16202 16153 16236 16238
+ 1 15219
= 16204 16240
refl 16203
law 16242
subst 16241 148 13887 16216 16243
subst 16205 16206 16154 16239 16244
* 16169 1
+ 4401 16226
= 16246 16247
spec 16232 16163 16233
spec 16248 5 16249
subst 16201 16203 16154 16245 16250
refl 16198
law 16252
subst 16200 16193 16154 16251 16253
+ 1 16195
= 16196 16255
refl 16194
law 16257
subst 16256 148 13887 16216 16258
subst 16197 16198 16155 16254 16259
* 16170 1
+ 4401 16246
= 16261 16262
spec 16232 16164 16233
spec 16263 5 16264
subst 16192 16194 16155 16260 16265
refl 16189
law 16267
subst 16191 16184 16155 16266 16268
+ 1 16186
= 16187 16270
refl 16185
law 16272
subst 16271 233 5 3674 16273
subst 16188 16189 16156 16269 16274
* 16171 1
+ 55 16261
= 16276 16277
spec 3365 16165 3366
spec 16278 5 16279
subst 16183 16185 16156 16275 16280
refl 16180
law 16282
subst 16182 16175 16156 16281 16283
+ 1 16177
= 16178 16285
refl 16176
law 16287
subst 16286 233 5 3674 16288
subst 16179 16180 16157 16284 16289
* 16172 1
+ 55 16276
= 16291 16292
spec 3365 16166 3366
spec 16293 5 16294
subst 16174 16176 16157 16290 16295
= 16160 2483
= 16159 1
+ 51 16163
* 3803 16299
* 3803 14192
= 16301 1
+ 16299 16299
+ 14192 14192
= 16304 1
+ 16163 16299
+ 51 16306
+ 14076 14192
+ 51 16308
= 16309 302
= 16308 1
+ 51 16164
+ 112 16312
+ 127 302
+ 51 128
= 16314 16315
+ 435 8
+ 5 8996
= 16317 16318
all 16319
spec 34 112 3030
spec 16320 51 16321
spec 16316 16164 16322
+ 112 16299
+ 112 16324
+ 127 14192
+ 127 16326
= 16327 128
spec 16316 16163 16322
refl 16325
law 16330
subst 16328 16324 16312 16329 16331
+ 14076 1
+ 127 128
= 16333 16334
+ 546 1
= 16336 16317
all 16337
spec 23 112 3030
spec 16338 112 16339
spec 16335 16299 16340
subst 16311 16325 16313 16332 16341
subst 16311 16313 16166 16323 16342
refl 16307
law 16344
subst 16310 16306 16166 16343 16345
+ 14192 1
+ 51 16333
= 16347 16348
spec 3476 16163 3477
spec 16349 16299 16350
subst 16305 16307 16167 16346 16351
* 51 16299
+ 16353 16353
* 51 14192
+ 16355 16355
= 16356 1
+ 16299 16353
+ 14192 16355
= 16359 16347
= 16355 1
* 51 16163
+ 3657 16362
* 51 14076
+ 3657 16364
= 16365 1
+ 51 16362
+ 51 16364
= 16368 302
= 16364 1
+ 6019 6019
= 14095 1
+ 112 6019
= 14098 128
refl 16373
law 16375
subst 16374 6019 112 6035 16376
+ 1 6022
= 14095 16378
refl 16371
law 16380
subst 16379 6019 112 6035 16381
subst 16372 16373 16163 16377 16382
* 51 128
+ 6022 55
= 16384 16385
spec 3691 112 3692
spec 16386 112 16387
subst 16370 16371 16163 16383 16388
refl 16367
law 16390
subst 16369 16362 16163 16389 16391
+ 1 16364
= 16365 16393
refl 16363
law 16395
subst 16394 3657 51 3680 16396
subst 16366 16367 16299 16392 16397
spec 3687 16163 3693
subst 16361 16363 16299 16398 16399
refl 16358
law 16401
subst 16360 16353 16299 16400 16402
+ 1 16355
= 16356 16404
refl 16354
law 16406
subst 16405 16353 16299 16400 16407
subst 16357 16358 16303 16403 16408
spec 3837 16299 3838
subst 16302 16354 16303 16409 16410
subst 16302 16303 16167 16352 16411
* 3803 16134
* 3803 16158
= 16414 3835
= 16158 1
+ 16163 51
+ 14076 51
= 16418 1
+ 51 112
+ 112 16420
spec 16316 112 16322
+ 112 2201
+ 127 14341
= 16424 128
+ 1 127
= 128 16426
spec 15 112 3030
spec 16427 51 16428
refl 16423
law 16430
subst 16425 2201 16420 16429 16431
spec 16335 51 16340
subst 16419 16423 16421 16432 16433
subst 16419 16421 16299 16422 16434
= 16158 5101
= 2467 1
* 3803 112
= 14092 1
spec 3837 112 3838
subst 16439 16371 16163 16383 16440
= 2467 2471
refl 2122
law 16443
subst 16442 231 3803 3864 16444
subst 16437 16438 16163 16441 16445
refl 16134
law 16447
subst 16436 2122 16163 16446 16448
subst 16416 16417 16299 16435 16449
refl 16413
law 16451
subst 16415 16134 16299 16450 16452
* 1 16158
= 16159 16454
refl 16135
law 16456
subst 16455 231 3803 3864 16457
subst 16298 16413 16300 16453 16458
subst 16298 16300 16167 16412 16459
refl 16136
law 16461
subst 16297 16135 16167 16460 16462
subst 16162 16168 16157 16296 16463
subst 16161 16136 16157 16464 16462
+ 5 16153
* 3803 16466
+ 17 15194
* 3803 16468
= 16469 1
+ 16466 16466
+ 16468 16468
= 16472 1
+ 16153 16466
+ 5 16474
+ 15194 16468
+ 17 16476
= 16477 25
= 16476 1
+ 5 16154
+ 13887 16480
+ 14061 25
+ 17 14620
= 16482 16483
all 15517
spec 34 13887 3030
spec 16485 5 16486
spec 16484 16154 16487
+ 13887 16466
+ 13887 16489
+ 14061 16468
+ 14061 16491
= 16492 14620
spec 16484 16153 16487
refl 16490
law 16495
subst 16493 16489 16480 16494 16496
+ 15194 1
+ 14061 14620
= 16498 16499
+ 15196 5
+ 16501 1
= 16502 15515
all 16503
spec 23 13887 3030
spec 16504 13887 16505
spec 16500 16466 16506
subst 16479 16490 16481 16497 16507
subst 16479 16481 16156 16488 16508
refl 16475
law 16510
subst 16478 16474 16156 16509 16511
+ 16468 1
+ 17 16498
= 16513 16514
spec 3571 16153 3572
spec 16515 16466 16516
subst 16473 16475 16157 16512 16517
* 51 16466
+ 16519 16519
* 51 16468
+ 16521 16521
= 16522 1
+ 16466 16519
+ 16468 16521
= 16525 16513
= 16521 1
* 51 16153
+ 233 16528
* 51 15194
+ 3668 16530
= 16531 1
+ 5 16528
+ 17 16530
= 16534 25
= 16530 1
* 51 13887
+ 16537 16537
* 51 14061
+ 16539 16539
= 16540 1
+ 13887 16537
+ 14061 16539
= 16543 14620
spec 56 13887 3030
refl 16542
law 16546
subst 16544 16537 13887 16545 16547
+ 1 16539
= 16540 16549
refl 16538
law 16551
subst 16550 16537 13887 16545 16552
subst 16541 16542 16153 16548 16553
* 51 14620
+ 16539 55
= 16555 16556
spec 3691 13887 3692
spec 16557 13887 16558
subst 16536 16538 16153 16554 16559
refl 16533
law 16561
subst 16535 16528 16153 16560 16562
+ 1 16530
= 16531 16564
refl 16529
law 16566
subst 16565 233 5 3674 16567
subst 16532 16533 16466 16563 16568
spec 5300 16153 5301
subst 16527 16529 16466 16569 16570
refl 16524
law 16572
subst 16526 16519 16466 16571 16573
+ 1 16521
= 16522 16575
refl 16520
law 16577
subst 16576 16519 16466 16571 16578
subst 16523 16524 16471 16574 16579
spec 3837 16466 3838
subst 16470 16520 16471 16580 16581
subst 16470 16471 16157 16518 16582
* 3803 16148
* 3803 16150
= 16585 3835
= 16150 1
* 16299 5
* 14192 17
= 16589 1
+ 233 16202
+ 3668 15219
= 16592 1
+ 5 16202
+ 17 15219
= 16595 25
refl 16594
law 16597
subst 16596 16202 16153 16236 16598
= 16592 16240
refl 16591
law 16601
subst 16600 233 5 3674 16602
subst 16593 16594 16466 16599 16603
* 14192 1
+ 55 16226
= 16605 16606
spec 3365 16163 3366
spec 16607 5 16608
subst 16590 16591 16466 16604 16609
= 16150 2483
= 15986 1
s 16163
= 1 16418
+ 16163 0
s 16615
+ 14076 0
s 16617
= 16618 193
add0 16163
law 16620
refl 16616
law 16622
subst 16619 16615 16163 16621 16623
addS 16163 0
law 16625
subst 16419 16616 16613 16624 16626
refl 16417
law 16628
subst 16614 16417 16613 16627 16629
= 15986 193
refl 2123
law 16632
subst 16631 2122 16163 16446 16633
subst 16612 16613 16417 16630 16634
subst 16612 16417 16299 16435 16635
refl 16148
law 16637
subst 16611 2123 16299 16636 16638
subst 16587 16588 16466 16610 16639
refl 16584
law 16641
subst 16586 16148 16466 16640 16642
* 1 16150
= 16151 16644
refl 16149
law 16646
subst 16645 231 3803 3864 16647
subst 16152 16584 16467 16643 16648
subst 16152 16467 16157 16583 16649
subst 16152 16157 16136 16465 16650
= 16146 2458
= 1 16150
+ 15986 1
= 16654 127
imp 16655 89
all 16656
imp 16657 89
imp 16658 1461
= 128 2467
imp 16660 89
all 16661
imp 16662 89
= 1467 2654
= 169 5604
imp 16665 89
all 16666
imp 16667 89
imp 16668 286
all 16669
all 16670
* 5818 5
s 16672
= 902 16673
imp 16674 89
all 16675
imp 16676 89
* 1 16673
+ 16678 435
= 17 16679
imp 16680 89
all 16681
imp 16682 89
imp 16683 89
imp 16677 16684
imp 16685 89
imp 16686 89
imp 16671 16687
imp 16688 89
imp 16689 89
imp 247 16690
imp 16691 89
imp 16692 89
all 16693
imp 16694 89
imp 16695 89
all 16696
imp 16697 89
imp 16698 1547
imp 16699 89
imp 16700 89
imp 16664 16701
imp 16702 89
imp 16703 89
all 16704
imp 16705 89
imp 16706 89
all 16707
imp 16708 89
imp 16709 89
all 16710
imp 16711 89
imp 16712 89
all 16713
imp 16714 89
imp 16663 16715
imp 16716 89
imp 16659 16717
imp 16718 89
+ 16058 1
= 16720 435
imp 16721 89
all 16722
imp 16723 89
imp 16724 2043
= 8996 12059
imp 16726 89
all 16727
imp 16728 89
+ 761 112
= 16730 2535
= 169 2678
imp 16732 89
all 16733
imp 16734 89
imp 16735 286
all 16736
all 16737
* 2139 5
s 16739
= 902 16740
imp 16741 89
all 16742
imp 16743 89
* 1 16740
+ 16745 435
= 17 16746
imp 16747 89
all 16748
imp 16749 89
imp 16750 89
imp 16744 16751
imp 16752 89
imp 16753 89
imp 16738 16754
imp 16755 89
imp 16756 89
imp 247 16757
imp 16758 89
imp 16759 89
all 16760
imp 16761 89
imp 16762 89
all 16763
imp 16764 89
= 633 1478
imp 16766 89
all 16767
imp 16768 89
+ 1483 127
= 17 16770
imp 16771 89
all 16772
imp 16773 89
imp 16774 89
imp 16769 16775
imp 16776 89
imp 16777 89
imp 1475 16778
imp 16779 89
imp 16780 89
imp 247 16781
imp 16782 89
imp 16783 89
all 16784
imp 16785 89
imp 16786 89
all 16787
imp 16788 89
imp 16789 2050
imp 16790 89
imp 16791 89
imp 16765 16792
imp 16793 89
imp 16794 89
imp 16731 16795
imp 16796 89
imp 16797 89
all 16798
imp 16799 89
imp 16800 89
all 16801
imp 16802 89
imp 16803 89
all 16804
imp 16805 89
imp 16806 89
all 16807
imp 16808 89
imp 16729 16809
imp 16810 89
imp 16725 16811
imp 16812 89
= 16060 634
imp 16814 89
all 16815
imp 16816 89
imp 16817 191
= 902 16058
imp 16819 89
all 16820
imp 16821 89
+ 903 112
= 16823 2536
= 633 1660
imp 16825 89
all 16826
imp 16827 89
+ 1665 127
= 17 16829
imp 16830 89
all 16831
imp 16832 89
imp 16833 89
imp 16828 16834
imp 16835 89
imp 16836 89
imp 1657 16837
imp 16838 89
imp 16839 89
imp 247 16840
imp 16841 89
imp 16842 89
all 16843
imp 16844 89
imp 16845 89
all 16846
imp 16847 89
imp 16848 1618
imp 16849 89
imp 16850 89
imp 16105 16851
imp 16852 89
imp 16853 89
imp 16824 16854
imp 16855 89
imp 16856 89
all 16857
imp 16858 89
imp 16859 89
all 16860
imp 16861 89
imp 16862 89
all 16863
imp 16864 89
imp 16865 89
all 16866
imp 16867 89
imp 16822 16868
imp 16869 89
imp 16818 16870
imp 16871 89
* 1 632
= 16150 16873
imp 16872 16874
imp 16813 16875
+ 2136 1
= 16877 583
imp 16878 89
all 16879
imp 16880 89
imp 16881 1461
= 1104 2135
imp 16883 89
all 16884
imp 16885 89
= 1109 2147
= 169 2560
imp 16888 89
all 16889
imp 16890 89
imp 16891 286
all 16892
all 16893
* 15999 5
s 16895
= 902 16896
imp 16897 89
all 16898
imp 16899 89
* 1 16896
+ 16901 435
= 17 16902
imp 16903 89
all 16904
imp 16905 89
imp 16906 89
imp 16900 16907
imp 16908 89
imp 16909 89
imp 16894 16910
imp 16911 89
imp 16912 89
imp 247 16913
imp 16914 89
imp 16915 89
all 16916
imp 16917 89
imp 16918 89
all 16919
imp 16920 89
imp 1184 1544
imp 16922 89
imp 16923 89
imp 16921 16924
imp 16925 89
imp 16926 89
imp 16887 16927
imp 16928 89
imp 16929 89
all 16930
imp 16931 89
imp 16932 89
all 16933
imp 16934 89
imp 16935 89
all 16936
imp 16937 89
imp 16938 89
all 16939
imp 16940 89
imp 16886 16941
imp 16942 89
imp 16882 16943
imp 16944 89
s 2136
+ 16946 1
= 16947 844
imp 16948 89
all 16949
imp 16950 89
imp 16951 191
+ 844 1
= 16953 2136
imp 16954 89
all 16955
imp 16956 89
+ 1043 112
= 16958 2148
= 169 2561
imp 16960 89
all 16961
imp 16962 89
imp 16963 286
all 16964
all 16965
s 15999
* 16967 5
s 16968
= 902 16969
imp 16970 89
all 16971
imp 16972 89
* 1 16969
+ 16974 435
= 17 16975
imp 16976 89
all 16977
imp 16978 89
imp 16979 89
imp 16973 16980
imp 16981 89
imp 16982 89
imp 16966 16983
imp 16984 89
imp 16985 89
imp 247 16986
imp 16987 89
imp 16988 89
all 16989
imp 16990 89
imp 16991 89
all 16992
imp 16993 89
= 169 2596
imp 16995 89
all 16996
imp 16997 89
imp 16998 286
all 16999
all 17000
s 1157
* 17002 5
s 17003
= 633 17004
imp 17005 89
all 17006
imp 17007 89
* 1 17004
+ 17009 127
= 17 17010
imp 17011 89
all 17012
imp 17013 89
imp 17014 89
imp 17008 17015
imp 17016 89
imp 17017 89
imp 17001 17018
imp 17019 89
imp 17020 89
imp 247 17021
imp 17022 89
imp 17023 89
all 17024
imp 17025 89
imp 17026 89
all 17027
imp 17028 89
imp 17029 1618
imp 17030 89
imp 17031 89
imp 16994 17032
imp 17033 89
imp 17034 89
imp 16959 17035
imp 17036 89
imp 17037 89
all 17038
imp 17039 89
imp 17040 89
all 17041
imp 17042 89
imp 17043 89
all 17044
imp 17045 89
imp 17046 89
all 17047
imp 17048 89
imp 16957 17049
imp 17050 89
imp 16952 17051
imp 17052 89
* 16058 5
= 17054 14369
imp 17053 17055
imp 16945 17056
all 17057
= 2656 112
imp 17059 89
all 17060
imp 17061 89
imp 17062 1461
= 113 2654
imp 17064 89
all 17065
imp 17066 89
= 1771 2668
imp 2706 1823
imp 17069 89
imp 17070 89
imp 17068 17071
imp 17072 89
imp 17073 89
all 17074
imp 17075 89
imp 17076 89
all 17077
imp 17078 89
imp 17079 89
all 17080
imp 17081 89
imp 17082 89
all 17083
imp 17084 89
imp 17067 17085
imp 17086 89
imp 17063 17087
imp 17088 89
s 2655
+ 17090 1
= 17091 369
imp 17092 89
all 17093
imp 17094 89
imp 17095 191
= 736 2655
imp 17097 89
all 17098
imp 17099 89
= 1912 5818
= 169 5614
imp 17102 89
all 17103
imp 17104 89
imp 17105 286
all 17106
all 17107
s 2679
* 17109 5
s 17110
= 902 17111
imp 17112 89
all 17113
imp 17114 89
* 1 17111
+ 17116 435
= 17 17117
imp 17118 89
all 17119
imp 17120 89
imp 17121 89
imp 17115 17122
imp 17123 89
imp 17124 89
imp 17108 17125
imp 17126 89
imp 17127 89
imp 247 17128
imp 17129 89
imp 17130 89
all 17131
imp 17132 89
imp 17133 89
all 17134
imp 17135 89
imp 17136 1951
imp 17137 89
imp 17138 89
imp 17101 17139
imp 17140 89
imp 17141 89
all 17142
imp 17143 89
imp 17144 89
all 17145
imp 17146 89
imp 17147 89
all 17148
imp 17149 89
imp 17150 89
all 17151
imp 17152 89
imp 17100 17153
imp 17154 89
imp 17096 17155
imp 17156 89
* 2136 5
= 17158 2347
imp 17157 17159
imp 17089 17160
all 17161
all 17162
spec 2353 2122 3030
spec 17163 112 17164
spec 17058 5 17165
spec 16876 1 17166
mp 16719 17167 3030
mp 16055 17168 3030
subst 16653 16148 16143 17169 16638
refl 16144
law 17171
subst 16652 16143 16148 17170 17172
subst 16147 16149 16136 16651 17173
+ 2473 2473
+ 1 17175
+ 1 17176
= 1 16146
+ 1 2473
* 3803 17179
+ 5 13905
* 3803 17181
= 17182 1
+ 17179 17179
+ 17181 17181
= 17185 1
+ 2473 17179
+ 1 17187
+ 13905 17181
+ 5 17189
= 17190 8
+ 13905 8
+ 5 13978
= 17192 17193
all 14681
spec 34 2473 3030
spec 17195 1 17196
spec 17194 2473 17197
refl 17188
law 17199
subst 17191 17187 17176 17198 17200
+ 17181 1
= 17202 17193
spec 22 2473 3945
spec 17203 17179 17204
subst 17186 17188 17177 17201 17205
* 51 17179
+ 17207 17207
* 51 17181
+ 17209 17209
= 17210 1
+ 17179 17207
+ 17181 17209
= 17213 17202
= 17209 1
* 51 2473
+ 55 17216
* 51 13905
+ 233 17218
= 17219 1
+ 1 17216
+ 5 17218
= 17222 8
spec 56 2473 3030
refl 17221
law 17225
subst 17223 17216 2473 17224 17226
+ 1 17218
= 17219 17228
refl 17217
law 17230
subst 17229 55 1 3353 17231
subst 17220 17221 17179 17227 17232
spec 3690 2473 10638
subst 17215 17217 17179 17233 17234
refl 17212
law 17236
subst 17214 17207 17179 17235 17237
+ 1 17209
= 17210 17239
refl 17208
law 17241
subst 17240 17207 17179 17235 17242
subst 17211 17212 17184 17238 17243
spec 3837 17179 3838
subst 17183 17208 17184 17244 17245
subst 17183 17184 17177 17206 17246
* 3803 16143
* 3803 16145
= 17249 3835
= 16145 1
* 1 16420
* 5 14269
= 17253 1
+ 52 2473
+ 3594 13905
= 17256 14542
refl 17255
law 17258
subst 17257 52 1 4156 17259
spec 4162 112 4164
subst 17254 17255 17179 17260 17261
= 16145 59
= 632 1
= 1 14341
= 14341 1
+ 112 0
s 17267
= 14350 193
add0 112
law 17270
refl 17268
law 17272
subst 17269 17267 112 17271 17273
addS 112 0
law 17275
subst 17266 17268 369 17274 17276
refl 2201
law 17278
subst 17265 2201 369 17277 17279
subst 17264 2201 16420 16429 17280
refl 16143
law 17282
subst 17263 369 16420 17281 17283
subst 17251 17252 17179 17262 17284
refl 17248
law 17286
subst 17250 16143 17179 17285 17287
* 1 16145
= 16146 17289
subst 17290 231 3803 3864 17172
subst 16147 17248 17180 17288 17291
subst 16147 17180 17177 17247 17292
subst 17178 16144 17177 17293 17172
* 16420 11439
* 14269 3417
= 17296 1
+ 11439 17175
spec 11454 17175 11455
* 112 11439
+ 11531 17300
* 127 3417
+ 10578 17302
= 17303 1
+ 11439 17300
+ 3417 17302
= 17306 11452
= 17302 1
+ 324 324
= 14217 1
+ 2473 324
= 14220 13978
spec 16214 1 16215
refl 17311
law 17314
subst 17312 324 2473 17313 17315
+ 1 8018
= 14217 17317
refl 17309
law 17319
subst 17318 324 2473 17313 17320
subst 17310 17311 17175 17316 17321
spec 6070 1 6071
spec 8120 1 17323
subst 17308 17309 17175 17322 17324
refl 17305
law 17326
subst 17307 17300 17175 17325 17327
+ 1 17302
= 17303 17329
refl 17301
law 17331
subst 17330 11531 11439 11549 17332
subst 17304 17305 17298 17328 17333
* 14269 1
+ 55 4401
= 17335 17336
spec 3365 112 3366
spec 17337 11439 17338
subst 17297 17301 17298 17334 17339
subst 17297 17298 17177 17299 17340
* 16420 2458
* 14269 2317
= 17343 17335
refl 17342
law 17345
subst 17344 2458 11439 11593 17346
* 1 2317
= 16141 17348
refl 16140
law 17350
subst 17349 2201 16420 16429 17351
subst 16142 17342 17295 17347 17352
subst 16142 17295 17177 17341 17353
subst 16142 17177 16144 17294 17354
subst 16142 16144 16136 17174 17355
* 14341 1
= 17357 16141
* 231 14341
s 17359
+ 17360 1
= 17361 14341
imp 17362 89
all 17363
imp 17364 89
imp 17365 2043
+ 14341 1
= 17367 17359
imp 17368 89
all 17369
imp 17370 89
+ 4406 112
* 231 4406
= 17372 17373
= 169 5492
imp 17375 89
all 17376
imp 17377 89
imp 17378 286
all 17379
all 17380
* 5705 5
s 17382
= 902 17383
imp 17384 89
all 17385
imp 17386 89
* 1 17383
+ 17388 435
= 17 17389
imp 17390 89
all 17391
imp 17392 89
imp 17393 89
imp 17387 17394
imp 17395 89
imp 17396 89
imp 17381 17397
imp 17398 89
imp 17399 89
imp 247 17400
imp 17401 89
imp 17402 89
all 17403
imp 17404 89
imp 17405 89
all 17406
imp 17407 89
= 169 5490
imp 17409 89
all 17410
imp 17411 89
imp 17412 286
all 17413
all 17414
s 5703
* 17416 5
s 17417
= 633 17418
imp 17419 89
all 17420
imp 17421 89
* 1 17418
+ 17423 127
= 17 17424
imp 17425 89
all 17426
imp 17427 89
imp 17428 89
imp 17422 17429
imp 17430 89
imp 17431 89
imp 17415 17432
imp 17433 89
imp 17434 89
imp 247 17435
imp 17436 89
imp 17437 89
all 17438
imp 17439 89
imp 17440 89
all 17441
imp 17442 89
imp 17443 2050
imp 17444 89
imp 17445 89
imp 17408 17446
imp 17447 89
imp 17448 89
imp 17374 17449
imp 17450 89
imp 17451 89
all 17452
imp 17453 89
imp 17454 89
all 17455
imp 17456 89
imp 17457 89
all 17458
imp 17459 89
imp 17460 89
all 17461
imp 17462 89
imp 17371 17463
imp 17464 89
imp 17366 17465
imp 17466 89
imp 16817 1461
imp 16848 1544
imp 17469 89
imp 17470 89
imp 16105 17471
imp 17472 89
imp 17473 89
imp 16824 17474
imp 17475 89
imp 17476 89
all 17477
imp 17478 89
imp 17479 89
all 17480
imp 17481 89
imp 17482 89
all 17483
imp 17484 89
imp 17485 89
all 17486
imp 17487 89
imp 16822 17488
imp 17489 89
imp 17468 17490
imp 17491 89
* 231 14346
s 17493
+ 17494 1
= 17495 14346
imp 17496 89
all 17497
imp 17498 89
imp 17499 191
+ 14346 1
= 17501 17493
imp 17502 89
all 17503
imp 17504 89
+ 4409 112
= 17506 5366
= 169 5719
imp 17508 89
all 17509
imp 17510 89
imp 17511 286
all 17512
all 17513
* 8726 5
s 17515
= 902 17516
imp 17517 89
all 17518
imp 17519 89
* 1 17516
+ 17521 435
= 17 17522
imp 17523 89
all 17524
imp 17525 89
imp 17526 89
imp 17520 17527
imp 17528 89
imp 17529 89
imp 17514 17530
imp 17531 89
imp 17532 89
imp 247 17533
imp 17534 89
imp 17535 89
all 17536
imp 17537 89
imp 17538 89
all 17539
imp 17540 89
= 169 5717
imp 17542 89
all 17543
imp 17544 89
imp 17545 286
all 17546
all 17547
s 2219
* 17549 5
s 17550
= 633 17551
imp 17552 89
all 17553
imp 17554 89
* 1 17551
+ 17556 127
= 17 17557
imp 17558 89
all 17559
imp 17560 89
imp 17561 89
imp 17555 17562
imp 17563 89
imp 17564 89
imp 17548 17565
imp 17566 89
imp 17567 89
imp 247 17568
imp 17569 89
imp 17570 89
all 17571
imp 17572 89
imp 17573 89
all 17574
imp 17575 89
imp 17576 1618
imp 17577 89
imp 17578 89
imp 17541 17579
imp 17580 89
imp 17581 89
imp 17507 17582
imp 17583 89
imp 17584 89
all 17585
imp 17586 89
imp 17587 89
all 17588
imp 17589 89
imp 17590 89
all 17591
imp 17592 89
imp 17593 89
all 17594
imp 17595 89
imp 17505 17596
imp 17597 89
imp 17500 17598
imp 17599 89
imp 17600 2318
imp 17492 17601
imp 16951 1461
imp 17029 1544
imp 17604 89
imp 17605 89
imp 16994 17606
imp 17607 89
imp 17608 89
imp 16959 17609
imp 17610 89
imp 17611 89
all 17612
imp 17613 89
imp 17614 89
all 17615
imp 17616 89
imp 17617 89
all 17618
imp 17619 89
imp 17620 89
all 17621
imp 17622 89
imp 16957 17623
imp 17624 89
imp 17603 17625
imp 17626 89
s 2217
+ 17628 1
= 17629 2215
imp 17630 89
all 17631
imp 17632 89
imp 17633 191
+ 2215 1
= 17635 2217
imp 17636 89
all 17637
imp 17638 89
+ 2228 112
= 17640 2229
= 169 5391
imp 17642 89
all 17643
imp 17644 89
imp 17645 286
all 17646
all 17647
s 5492
* 17649 5
s 17650
= 902 17651
imp 17652 89
all 17653
imp 17654 89
* 1 17651
+ 17656 435
= 17 17657
imp 17658 89
all 17659
imp 17660 89
imp 17661 89
imp 17655 17662
imp 17663 89
imp 17664 89
imp 17648 17665
imp 17666 89
imp 17667 89
imp 247 17668
imp 17669 89
imp 17670 89
all 17671
imp 17672 89
imp 17673 89
all 17674
imp 17675 89
= 169 5390
imp 17677 89
all 17678
imp 17679 89
imp 17680 286
all 17681
all 17682
s 5490
* 17684 5
s 17685
= 633 17686
imp 17687 89
all 17688
imp 17689 89
* 1 17686
+ 17691 127
= 17 17692
imp 17693 89
all 17694
imp 17695 89
imp 17696 89
imp 17690 17697
imp 17698 89
imp 17699 89
imp 17683 17700
imp 17701 89
imp 17702 89
imp 247 17703
imp 17704 89
imp 17705 89
all 17706
imp 17707 89
imp 17708 89
all 17709
imp 17710 89
imp 17711 1618
imp 17712 89
imp 17713 89
imp 17676 17714
imp 17715 89
imp 17716 89
imp 17641 17717
imp 17718 89
imp 17719 89
all 17720
imp 17721 89
imp 17722 89
all 17723
imp 17724 89
imp 17725 89
all 17726
imp 17727 89
imp 17728 89
all 17729
imp 17730 89
imp 17639 17731
imp 17732 89
imp 17634 17733
imp 17734 89
imp 17735 2318
imp 17627 17736
all 17737
spec 2322 112 3030
spec 17738 1 17739
spec 17602 17 17740
mp 16055 17741 3030
mp 17467 17742 3030
subst 4356 17 2458 17743 6092
subst 17358 2458 17 17744 17351
subst 16139 16140 16136 17356 17745
mp 16137 3030 17746
intro 17747
gen 17748
mp 16057 16132 17749
intro 17750
dne 17751
intro 17752
intro 17753
gen 17754
gen 17755
gen 17756
mp 2457 15985 17757
intro 17758
imp 1765 89
= 902 5
imp 17761 89
all 17762
imp 17763 89
imp 17764 89
= 8 435
imp 17766 89
all 17767
imp 17768 89
imp 17765 17769
spec 1316 112 3030
spec 17770 17 17771
mp 17760 17772 3030
* 632 17
* 5 369
= 17774 17775
= 736 905
imp 17777 89
all 17778
imp 17779 89
+ 910 112
= 17 17781
imp 17782 89
all 17783
imp 17784 89
imp 17785 89
imp 17780 17786
imp 17787 89
imp 17788 89
imp 901 17789
imp 17790 89
imp 17791 89
imp 247 17792
imp 17793 89
imp 17794 89
all 17795
imp 17796 89
imp 17797 89
all 17798
imp 17799 89
imp 17800 89
all 17801
spec 888 127 3030
* 634 112
* 17 632
= 17804 17805
* 844 127
* 112 634
= 17807 17808
imp 999 89
all 17810
spec 888 17 3030
* 938 435
* 127 844
= 17813 17814
= 69 193
imp 17816 89
all 17817
= 59 0
imp 17819 89
spec 198 59 3030
= 0 59
spec 4370 59 4371
= 302 148
imp 17824 89
all 17825
imp 17826 89
imp 315 17827
imp 564 17828
spec 322 5 3030
spec 17829 1 17830
= 736 1513
imp 17832 89
all 17833
imp 17834 89
+ 1518 112
= 17 17836
imp 17837 89
all 17838
imp 17839 89
imp 17840 89
imp 17835 17841
imp 17842 89
imp 17843 89
imp 1510 17844
imp 17845 89
imp 17846 89
imp 247 17847
imp 17848 89
imp 17849 89
all 17850
imp 17851 89
imp 17852 89
all 17853
imp 17854 89
imp 17855 315
spec 1726 583 3030
spec 17856 5 17857
mp 1820 17858 3030
mp 311 17831 17859
= 736 940
imp 17861 89
all 17862
imp 17863 89
+ 945 112
= 17 17865
imp 17866 89
all 17867
imp 17868 89
imp 17869 89
imp 17864 17870
imp 17871 89
imp 17872 89
imp 937 17873
imp 17874 89
imp 17875 89
imp 247 17876
imp 17877 89
imp 17878 89
all 17879
imp 17880 89
imp 17881 89
all 17882
imp 17883 89
imp 17884 315
spec 1726 112 3030
spec 17885 1 17886
mp 999 17887 3030
mp 315 17860 17888
mp 319 17823 17889
= 1 69
refl 59
law 17892
subst 17891 59 0 3030 17893
mp 17822 17890 17894
intro 17895
mp 17820 17821 17896
* 903 583
* 435 938
= 17898 17899
* 17898 193
* 17899 193
= 17901 17902
* 1043 590
* 17904 193
* 583 903
* 17906 193
= 17905 17907
= 17904 17906
imp 17908 17909
* 1511 761
* 17911 193
= 17912 221
= 17911 5
imp 17913 17914
all 17915
spec 229 17898 3030
spec 17916 17899 17917
spec 17910 1 17918
* 17904 1
* 17906 1
= 17920 17921
* 17904 419
= 17923 1
* 69 583
* 903 17925
* 17899 69
* 419 590
* 1043 17928
= 17929 1
* 903 112
* 1043 127
= 17932 1
* 938 17
* 17934 5
* 17935 435
* 17931 17
* 17937 583
= 17938 1
* 5 13959
* 435 590
* 17 17941
* 5 17942
+ 17940 17943
* 17906 419
= 1 17945
= 17945 1
+ 435 17941
* 17948 3126
* 583 761
+ 583 17950
* 17951 3926
= 17952 1
* 435 3126
* 17941 3126
+ 17954 17955
* 583 3926
* 17950 3926
+ 17957 17958
= 17959 1
+ 17940 17955
* 17 14005
+ 17962 17958
+ 17962 1
= 17963 17964
= 17958 1
* 435 6168
* 583 7168
= 17968 1
* 435 6167
* 5 17970
* 583 7167
* 17 17972
= 17973 70
= 17972 1
* 13959 590
* 14005 1
* 112 6349
= 17977 17978
spec 8022 435 8023
spec 17979 590 17980
* 2990 590
* 4279 761
= 17983 4874
= 6349 6342
spec 66 435 3030
spec 17985 17 17986
refl 17982
law 17988
subst 17984 2990 13959 17987 17989
= 1 17983
* 4279 1
* 583 324
= 17992 17993
all 6361
spec 86 435 3030
spec 17995 17 17996
spec 17994 590 17997
subst 17991 17982 17970 17998 17989
subst 17975 17982 17976 17990 17999
subst 17975 17976 17942 17981 18000
refl 17971
law 18002
subst 17974 17970 17942 18001 18003
* 13925 6167
* 17 583
* 18006 1
* 17 6349
= 18007 18008
spec 3210 435 3211
spec 18009 6167 18010
* 6066 6167
* 583 17
* 18013 7167
* 1 7167
= 18014 18015
spec 17985 5 17986
refl 18012
law 18018
subst 18016 6066 13925 18017 18019
= 1 18014
* 18013 1
* 583 70
= 18022 18023
spec 17995 5 17996
spec 18024 6167 18025
subst 18021 18012 17967 18026 18019
subst 17969 18012 18005 18020 18027
subst 17969 18005 17971 18011 18028
subst 17969 17971 17943 18004 18029
* 435 6162
* 761 3926
* 583 18032
= 18033 6349
= 18032 1
* 761 112
* 17 18036
= 18037 70
spec 4875 17 4876
refl 6451
law 18040
subst 18038 6319 6167 18039 18041
* 4418 17
spec 4663 17 4664
* 4851 112
= 18045 2473
refl 6459
law 18047
subst 18046 4848 4418 4877 18048
= 1 18045
spec 5206 17 5213
subst 18050 6459 6162 18051 18048
subst 18035 6459 18043 18049 18052
subst 18035 18043 6451 18044 18053
subst 18035 6451 6168 18042 18054
refl 18031
law 18056
subst 18034 6162 6168 18055 18057
* 17950 1
* 583 4661
= 18059 18060
spec 17995 590 17996
spec 18061 3126 18062
subst 17966 18031 17967 18058 18063
subst 17966 17967 17943 18030 18064
refl 17961
law 18066
subst 17965 17955 17943 18065 18067
+ 1 17958
= 17959 18069
= 17957 1
* 5 2990
* 17 4279
= 18073 70
refl 18072
law 18075
subst 18074 2990 13959 17987 18076
* 13925 17
spec 18009 17 18010
* 6066 17
* 18013 112
= 18081 2473
refl 18080
law 18083
subst 18082 6066 13925 18017 18084
= 1 18081
spec 18024 17 18025
subst 18086 18080 17954 18087 18084
subst 18071 18080 18078 18085 18088
subst 18071 18078 18072 18079 18089
subst 18071 18072 17940 18077 18090
refl 17956
law 18092
subst 18070 17954 17940 18091 18093
subst 17960 17961 17944 18068 18094
* 17951 1
+ 6349 18059
= 18096 18097
+ 590 5
* 18099 1
+ 6266 59
= 18100 18101
all 18102
spec 80 435 3030
spec 18103 17941 18104
spec 18098 3126 18105
subst 17953 17956 17944 18095 18106
* 17948 69
* 17951 419
= 18109 18096
= 324 2473
spec 66 17 3030
spec 18111 5 18112
refl 18108
law 18114
subst 18110 69 3126 18113 18115
* 1 419
= 17945 18117
= 17906 1
* 435 4439
* 583 4447
= 18121 1
+ 9019 17941
* 583 51
+ 18124 17950
+ 1 17950
= 18125 18126
spec 53 435 3030
refl 18123
law 18129
subst 18127 9019 435 18128 18130
* 583 302
+ 18124 6349
= 18132 18133
* 590 8
+ 4848 6266
= 18135 18136
all 18137
spec 74 435 3030
spec 18138 51 18139
spec 18134 590 18140
subst 18122 18123 17948 18131 18141
= 17906 6349
refl 17899
law 18144
subst 18143 938 4439 4810 18145
subst 18119 18120 17948 18142 18146
refl 17927
law 18148
subst 18118 17899 17948 18147 18149
subst 17947 18108 17949 18116 18150
subst 17947 17949 17944 18107 18151
subst 17946 17927 17944 18152 18149
* 9624 435
+ 3926 7168
* 18155 583
= 18156 1
* 3126 435
* 6168 435
+ 18158 18159
* 3926 583
* 7168 583
+ 18161 18162
= 18163 1
+ 17940 18159
+ 17962 18162
= 18166 17964
= 18162 1
* 6167 435
* 5 18169
* 7167 583
* 17 18171
= 18172 70
= 18171 1
* 590 435
* 17 18175
* 761 583
* 112 18177
= 18178 324
spec 4875 435 4876
refl 18176
law 18181
subst 18179 18175 17941 18180 18182
* 7167 1
* 112 4661
= 18184 18185
spec 8022 590 8023
spec 18186 435 18187
subst 18174 18176 17942 18183 18188
refl 18170
law 18190
subst 18173 18169 17942 18189 18191
* 7168 1
* 17 18184
= 18193 18194
spec 3210 6167 3211
spec 18195 435 18196
subst 18168 18170 17943 18192 18197
refl 18165
law 18199
subst 18167 18159 17943 18198 18200
+ 1 18162
= 18163 18202
* 17 324
= 4097 18204
spec 3210 17 3211
spec 18205 435 18206
refl 18160
law 18208
subst 18203 18158 17940 18207 18209
subst 18164 18165 17944 18201 18210
* 18155 1
+ 4097 18193
= 18212 18213
+ 2996 5
* 18215 1
* 2996 1
+ 18217 59
= 18216 18218
all 18219
spec 80 3126 3030
spec 18220 6168 18221
spec 18214 435 18222
subst 18157 18160 17944 18211 18223
= 17938 6342
= 17937 1
+ 17 6167
* 18227 5
+ 112 7167
* 18229 17
= 18230 1
* 6167 5
+ 69 18232
* 7167 17
+ 419 18234
= 18235 1
+ 3126 18232
+ 3926 18234
= 18238 3928
= 18234 1
* 112 4441
= 18241 1
* 3126 590
spec 18205 590 18206
* 419 761
= 18245 4874
refl 7564
law 18247
subst 18246 69 3126 18113 18248
= 1 18245
* 419 1
* 112 70
= 18251 18252
spec 8022 5 8023
spec 18253 590 18254
subst 18250 7564 7538 18255 18248
subst 18242 7564 18243 18249 18256
subst 18242 18243 6168 18244 18257
* 17 4848
* 112 4851
= 18260 324
refl 18259
law 18262
subst 18261 4848 4418 4877 18263
spec 18186 5 18187
subst 18240 18259 7538 18264 18265
subst 18240 7538 6168 18258 18266
refl 18237
law 18268
subst 18239 18232 6168 18267 18269
+ 1 18234
= 18235 18271
refl 18233
law 18273
subst 18272 69 3126 18113 18274
subst 18236 18237 9624 18270 18275
* 18229 1
+ 324 18184
= 18277 18278
spec 8136 6167 8137
spec 18279 5 18280
subst 18231 18233 9624 18276 18281
= 17937 2483
= 17931 1
* 4439 17
* 4447 112
= 18286 1
+ 3668 6319
+ 6019 18036
= 18289 1
+ 17 6319
+ 112 18036
= 18292 113
refl 18291
law 18294
subst 18293 6319 6167 18039 18295
+ 1 18036
= 18289 18297
refl 18288
law 18299
subst 18298 3668 17 8285 18300
subst 18290 18291 18227 18296 18301
spec 5346 17 5347
subst 18287 18288 18227 18302 18303
= 17931 2473
refl 17934
law 18306
subst 18305 938 4439 4810 18307
subst 18284 18285 18227 18304 18308
refl 17935
law 18310
subst 18283 17934 18227 18309 18311
subst 18226 18228 9624 18282 18312
refl 17936
law 18314
subst 18225 17935 9624 18313 18315
subst 17939 18154 17944 18224 18316
subst 17939 17944 17927 18153 18317
= 1 17938
* 1511 435
s 18320
+ 18321 1
= 18322 1589
imp 18323 89
all 18324
imp 18325 89
+ 1594 18320
= 17 18327
imp 18328 89
all 18329
imp 18330 89
imp 18331 89
imp 18326 18332
imp 18333 89
imp 18334 89
imp 1586 18335
imp 18336 89
imp 18337 89
imp 247 18338
imp 18339 89
imp 18340 89
all 18341
imp 18342 89
imp 18343 89
all 18344
imp 18345 89
* 1476 583
s 18347
+ 18348 1
= 18349 1660
imp 18350 89
all 18351
imp 18352 89
+ 1665 18347
= 17 18354
imp 18355 89
all 18356
imp 18357 89
imp 18358 89
imp 18353 18359
imp 18360 89
imp 18361 89
imp 1657 18362
imp 18363 89
imp 18364 89
imp 247 18365
imp 18366 89
imp 18367 89
all 18368
imp 18369 89
imp 18370 89
all 18371
imp 18372 89
+ 938 127
= 18374 903
+ 1921 1
= 18376 903
imp 18377 89
all 18378
imp 18379 89
imp 18380 2542
= 2764 1043
imp 18382 89
all 18383
imp 18384 89
= 2769 1157
= 169 8893
imp 18387 89
all 18388
imp 18389 89
imp 18390 286
all 18391
all 18392
s 2890
* 18394 5
s 18395
= 902 18396
imp 18397 89
all 18398
imp 18399 89
* 1 18396
+ 18401 435
= 17 18402
imp 18403 89
all 18404
imp 18405 89
imp 18406 89
imp 18400 18407
imp 18408 89
imp 18409 89
imp 18393 18410
imp 18411 89
imp 18412 89
imp 247 18413
imp 18414 89
imp 18415 89
all 18416
imp 18417 89
imp 18418 89
all 18419
imp 18420 89
imp 2844 2629
imp 18422 89
imp 18423 89
imp 18421 18424
imp 18425 89
imp 18426 89
imp 18386 18427
imp 18428 89
imp 18429 89
all 18430
imp 18431 89
imp 18432 89
all 18433
imp 18434 89
imp 18435 89
all 18436
imp 18437 89
imp 18438 89
all 18439
imp 18440 89
imp 18385 18441
imp 18442 89
imp 18381 18443
imp 18444 89
+ 1587 1
= 18446 1043
imp 18447 89
all 18448
imp 18449 89
imp 18450 8666
+ 1043 1
= 18452 1511
imp 18453 89
all 18454
imp 18455 89
+ 1157 112
= 18457 1120
s 5721
= 169 18459
imp 18460 89
all 18461
imp 18462 89
imp 18463 286
all 18464
all 18465
s 2772
* 18467 5
s 18468
= 902 18469
imp 18470 89
all 18471
imp 18472 89
* 1 18469
+ 18474 435
= 17 18475
imp 18476 89
all 18477
imp 18478 89
imp 18479 89
imp 18473 18480
imp 18481 89
imp 18482 89
imp 18466 18483
imp 18484 89
imp 18485 89
imp 247 18486
imp 18487 89
imp 18488 89
all 18489
imp 18490 89
imp 18491 89
all 18492
imp 18493 89
= 633 18396
imp 18495 89
all 18496
imp 18497 89
+ 18401 127
= 17 18499
imp 18500 89
all 18501
imp 18502 89
imp 18503 89
imp 18498 18504
imp 18505 89
imp 18506 89
imp 18393 18507
imp 18508 89
imp 18509 89
imp 247 18510
imp 18511 89
imp 18512 89
all 18513
imp 18514 89
imp 18515 89
all 18516
imp 18517 89
imp 18518 8673
imp 18519 89
imp 18520 89
imp 18494 18521
imp 18522 89
imp 18523 89
imp 18458 18524
imp 18525 89
imp 18526 89
all 18527
imp 18528 89
imp 18529 89
all 18530
imp 18531 89
imp 18532 89
all 18533
imp 18534 89
imp 18535 89
all 18536
imp 18537 89
imp 18456 18538
imp 18539 89
imp 18451 18540
imp 18541 89
+ 903 435
= 18543 1043
* 1157 590
s 18545
+ 18546 1
= 18547 17004
imp 18548 89
all 18549
imp 18550 89
+ 17009 18545
= 17 18552
imp 18553 89
all 18554
imp 18555 89
imp 18556 89
imp 18551 18557
imp 18558 89
imp 18559 89
imp 17001 18560
imp 18561 89
imp 18562 89
imp 247 18563
imp 18564 89
imp 18565 89
all 18566
imp 18567 89
imp 18568 89
all 18569
imp 18570 89
* 17931 1
* 18572 583
= 18573 17932
imp 17800 18574
imp 18373 18575
imp 18571 18576
imp 18544 18577
imp 18542 18578
+ 1658 1
= 18580 1511
imp 18581 89
all 18582
imp 18583 89
= 590 0
imp 18584 18585
+ 1511 1
= 18587 1476
imp 18588 89
all 18589
imp 18590 89
+ 1120 112
= 18592 2596
s 8740
= 169 18594
imp 18595 89
all 18596
imp 18597 89
imp 18598 286
all 18599
all 18600
s 8893
* 18602 5
s 18603
= 902 18604
imp 18605 89
all 18606
imp 18607 89
* 1 18604
+ 18609 435
= 17 18610
imp 18611 89
all 18612
imp 18613 89
imp 18614 89
imp 18608 18615
imp 18616 89
imp 18617 89
imp 18601 18618
imp 18619 89
imp 18620 89
imp 247 18621
imp 18622 89
imp 18623 89
all 18624
imp 18625 89
imp 18626 89
all 18627
imp 18628 89
= 633 18469
imp 18630 89
all 18631
imp 18632 89
+ 18474 127
= 17 18634
imp 18635 89
all 18636
imp 18637 89
imp 18638 89
imp 18633 18639
imp 18640 89
imp 18641 89
imp 18466 18642
imp 18643 89
imp 18644 89
imp 247 18645
imp 18646 89
imp 18647 89
all 18648
imp 18649 89
imp 18650 89
all 18651
imp 18652 89
* 59 1035
= 18654 17
imp 18655 89
imp 999 18656
imp 18657 89
imp 18658 89
imp 18653 18659
imp 18660 89
imp 18661 89
imp 18629 18662
imp 18663 89
imp 18664 89
imp 18593 18665
imp 18666 89
imp 18667 89
all 18668
imp 18669 89
imp 18670 89
all 18671
imp 18672 89
imp 18673 89
all 18674
imp 18675 89
imp 18676 89
all 18677
imp 18678 89
imp 18591 18679
imp 18680 89
imp 18586 18681
imp 18682 89
+ 1043 583
= 18684 1511
* 1120 761
s 18686
+ 18687 1
= 18688 2937
imp 18689 89
all 18690
imp 18691 89
+ 2942 18686
= 17 18693
imp 18694 89
all 18695
imp 18696 89
imp 18697 89
imp 18692 18698
imp 18699 89
imp 18700 89
imp 2934 18701
imp 18702 89
imp 18703 89
imp 247 18704
imp 18705 89
imp 18706 89
all 18707
imp 18708 89
imp 18709 89
all 18710
imp 18711 89
= 736 1045
imp 18713 89
all 18714
imp 18715 89
+ 1050 112
= 17 18717
imp 18718 89
all 18719
imp 18720 89
imp 18721 89
imp 18716 18722
imp 18723 89
imp 18724 89
imp 1042 18725
imp 18726 89
imp 18727 89
imp 247 18728
imp 18729 89
imp 18730 89
all 18731
imp 18732 89
imp 18733 89
all 18734
imp 18735 89
= 2845 18320
imp 18736 18737
imp 17029 18738
imp 18712 18739
imp 18685 18740
imp 18683 18741
all 18742
+ 17002 1
= 18744 1476
imp 18745 89
all 18746
imp 18747 89
= 761 0
imp 18748 18749
+ 1476 1
= 18751 1157
imp 18752 89
all 18753
imp 18754 89
+ 2596 112
= 18756 2890
v n20
s 18758
= 169 18759
imp 18760 89
all 18761
imp 18762 89
imp 18763 286
all 18764
all 18765
s 18459
* 18767 5
s 18768
= 902 18769
imp 18770 89
all 18771
imp 18772 89
* 1 18769
+ 18774 435
= 17 18775
imp 18776 89
all 18777
imp 18778 89
imp 18779 89
imp 18773 18780
imp 18781 89
imp 18782 89
imp 18766 18783
imp 18784 89
imp 18785 89
imp 247 18786
imp 18787 89
imp 18788 89
all 18789
imp 18790 89
imp 18791 89
all 18792
imp 18793 89
= 633 18604
imp 18795 89
all 18796
imp 18797 89
+ 18609 127
= 17 18799
imp 18800 89
all 18801
imp 18802 89
imp 18803 89
imp 18798 18804
imp 18805 89
imp 18806 89
imp 18601 18807
imp 18808 89
imp 18809 89
imp 247 18810
imp 18811 89
imp 18812 89
all 18813
imp 18814 89
imp 18815 89
all 18816
imp 18817 89
* 59 1156
= 18819 17
imp 18820 89
imp 999 18821
imp 18822 89
imp 18823 89
imp 18818 18824
imp 18825 89
imp 18826 89
imp 18794 18827
imp 18828 89
imp 18829 89
imp 18757 18830
imp 18831 89
imp 18832 89
all 18833
imp 18834 89
imp 18835 89
all 18836
imp 18837 89
imp 18838 89
all 18839
imp 18840 89
imp 18841 89
all 18842
imp 18843 89
imp 18755 18844
imp 18845 89
imp 18750 18846
imp 18847 89
+ 1511 590
= 18849 1476
= 902 2819
imp 18851 89
all 18852
imp 18853 89
+ 2824 435
= 17 18855
imp 18856 89
all 18857
imp 18858 89
imp 18859 89
imp 18854 18860
imp 18861 89
imp 18862 89
imp 2816 18863
imp 18864 89
imp 18865 89
imp 247 18866
imp 18867 89
imp 18868 89
all 18869
imp 18870 89
imp 18871 89
all 18872
imp 18873 89
imp 17855 1186
imp 2962 18875
imp 18874 18876
imp 18850 18877
imp 18848 18878
all 18879
all 18880
+ 2935 1
= 18882 1157
imp 18883 89
all 18884
imp 18885 89
= 794 0
imp 18886 18887
+ 1157 1
= 18889 1120
imp 18890 89
all 18891
imp 18892 89
+ 2890 112
= 18894 2772
v n21
s 18896
= 169 18897
imp 18898 89
all 18899
imp 18900 89
imp 18901 286
all 18902
all 18903
s 18594
* 18905 5
s 18906
= 902 18907
imp 18908 89
all 18909
imp 18910 89
* 1 18907
+ 18912 435
= 17 18913
imp 18914 89
all 18915
imp 18916 89
imp 18917 89
imp 18911 18918
imp 18919 89
imp 18920 89
imp 18904 18921
imp 18922 89
imp 18923 89
imp 247 18924
imp 18925 89
imp 18926 89
all 18927
imp 18928 89
imp 18929 89
all 18930
imp 18931 89
= 633 18769
imp 18933 89
all 18934
imp 18935 89
+ 18774 127
= 17 18937
imp 18938 89
all 18939
imp 18940 89
imp 18941 89
imp 18936 18942
imp 18943 89
imp 18944 89
imp 18766 18945
imp 18946 89
imp 18947 89
imp 247 18948
imp 18949 89
imp 18950 89
all 18951
imp 18952 89
imp 18953 89
all 18954
imp 18955 89
* 59 1119
= 18957 17
imp 18958 89
imp 999 18959
imp 18960 89
imp 18961 89
imp 18956 18962
imp 18963 89
imp 18964 89
imp 18932 18965
imp 18966 89
imp 18967 89
imp 18895 18968
imp 18969 89
imp 18970 89
all 18971
imp 18972 89
imp 18973 89
all 18974
imp 18975 89
imp 18976 89
all 18977
imp 18978 89
imp 18979 89
all 18980
imp 18981 89
imp 18893 18982
imp 18983 89
imp 18888 18984
imp 18985 89
imp 999 2625
imp 2844 18987
imp 18421 18988
imp 18386 18989
imp 18986 18990
all 18991
all 18992
all 18993
+ 2817 1
= 18995 1120
imp 18996 89
all 18997
imp 18998 89
imp 18999 1102
+ 1120 1
= 19001 2596
imp 19002 89
all 19003
imp 19004 89
+ 2772 112
= 19006 8893
v n22
s 19008
= 169 19009
imp 19010 89
all 19011
imp 19012 89
imp 19013 286
all 19014
all 19015
s 18759
* 19017 5
s 19018
= 902 19019
imp 19020 89
all 19021
imp 19022 89
* 1 19019
+ 19024 435
= 17 19025
imp 19026 89
all 19027
imp 19028 89
imp 19029 89
imp 19023 19030
imp 19031 89
imp 19032 89
imp 19016 19033
imp 19034 89
imp 19035 89
imp 247 19036
imp 19037 89
imp 19038 89
all 19039
imp 19040 89
imp 19041 89
all 19042
imp 19043 89
= 633 18907
imp 19045 89
all 19046
imp 19047 89
+ 18912 127
= 17 19049
imp 19050 89
all 19051
imp 19052 89
imp 19053 89
imp 19048 19054
imp 19055 89
imp 19056 89
imp 18904 19057
imp 19058 89
imp 19059 89
imp 247 19060
imp 19061 89
imp 19062 89
all 19063
imp 19064 89
imp 19065 89
all 19066
imp 19067 89
imp 19068 1190
imp 19069 89
imp 19070 89
imp 19044 19071
imp 19072 89
imp 19073 89
imp 19007 19074
imp 19075 89
imp 19076 89
all 19077
imp 19078 89
imp 19079 89
all 19080
imp 19081 89
imp 19082 89
all 19083
imp 19084 89
imp 19085 89
all 19086
imp 19087 89
imp 19005 19088
imp 19089 89
imp 19000 19090
imp 19091 89
imp 18518 1443
imp 18494 19093
imp 18458 19094
imp 19092 19095
all 19096
all 19097
all 19098
all 19099
+ 18394 1
= 19101 583
imp 19102 89
all 19103
imp 19104 89
imp 19105 1102
= 1104 2890
imp 19107 89
all 19108
imp 19109 89
= 1109 18459
v n23
s 19112
= 169 19113
imp 19114 89
all 19115
imp 19116 89
imp 19117 286
all 19118
all 19119
s 18897
* 19121 5
s 19122
= 902 19123
imp 19124 89
all 19125
imp 19126 89
* 1 19123
+ 19128 435
= 17 19129
imp 19130 89
all 19131
imp 19132 89
imp 19133 89
imp 19127 19134
imp 19135 89
imp 19136 89
imp 19120 19137
imp 19138 89
imp 19139 89
imp 247 19140
imp 19141 89
imp 19142 89
all 19143
imp 19144 89
imp 19145 89
all 19146
imp 19147 89
imp 19148 1193
imp 19149 89
imp 19150 89
imp 19111 19151
imp 19152 89
imp 19153 89
all 19154
imp 19155 89
imp 19156 89
all 19157
imp 19158 89
imp 19159 89
all 19160
imp 19161 89
imp 19162 89
all 19163
imp 19164 89
imp 19110 19165
imp 19166 89
imp 19106 19167
imp 19168 89
= 1033 2596
imp 18629 1444
imp 19170 19171
imp 19169 19172
all 19173
all 19174
all 19175
all 19176
all 19177
spec 1453 903 3030
spec 19178 938 19179
spec 19100 435 19180
spec 18994 127 19181
spec 18881 17931 19182
spec 18743 17934 19183
spec 18579 5 19184
mp 18445 19185 3030
= 18543 1
+ 590 127
s 19188
+ 761 435
s 19190
= 19191 193
refl 19189
law 19193
subst 19192 19188 761 3030 19194
+ 127 590
+ 51 19196
= 1 19191
= 19191 1
+ 19196 51
+ 435 761
+ 19201 51
= 19202 1
+ 127 4439
spec 14284 590 14290
+ 127 4406
+ 435 4409
= 19207 8996
refl 19206
law 19209
subst 19208 4406 4439 4791 19210
+ 19201 1
+ 435 2544
= 19212 19213
+ 14082 1
= 19215 14285
all 19216
spec 23 127 3030
spec 19217 590 19218
spec 19214 51 19219
subst 19203 19206 19204 19211 19220
subst 19203 19204 19197 19205 19221
s 19196
= 1 19202
+ 19196 0
s 19225
+ 19201 0
s 19227
= 19228 193
add0 19196
law 19230
refl 19226
law 19232
subst 19229 19225 19196 19231 19233
addS 19196 0
law 19235
subst 19203 19226 19223 19234 19236
refl 19200
law 19238
subst 19224 19200 19223 19237 19239
spec 4789 127 4790
subst 19192 19188 19196 19241 19194
subst 19199 19223 19200 19240 19242
subst 19199 19200 19197 19222 19243
subst 19198 19189 19197 19244 19194
+ 4439 127
+ 4447 435
= 19247 1
+ 51 19188
+ 51 19190
= 19250 302
refl 19249
law 19252
subst 19251 19188 19196 19241 19253
spec 10057 127 10058
subst 19248 19249 19197 19254 19255
= 18543 14342
refl 18374
law 19258
subst 19257 938 4439 4810 19259
subst 19187 19246 19197 19256 19260
subst 19187 19197 19189 19245 19261
subst 19187 19189 903 19195 19262
mp 18375 19186 19263
= 16953 1478
imp 19265 89
all 19266
imp 19267 89
+ 1483 583
= 17 19269
imp 19270 89
all 19271
imp 19272 89
imp 19273 89
imp 19268 19274
imp 19275 89
imp 19276 89
imp 1475 19277
imp 19278 89
imp 19279 89
imp 247 19280
imp 19281 89
imp 19282 89
all 19283
imp 19284 89
imp 19285 89
all 19286
imp 19287 89
= 736 1159
imp 19289 89
all 19290
imp 19291 89
+ 1164 112
= 17 19293
imp 19294 89
all 19295
imp 19296 89
imp 19297 89
imp 19292 19298
imp 19299 89
imp 19300 89
imp 1155 19301
imp 19302 89
imp 19303 89
imp 247 19304
imp 19305 89
imp 19306 89
all 19307
imp 19308 89
imp 19309 89
all 19310
imp 19311 89
* 1157 112
s 19313
+ 19314 1
= 19315 17004
imp 19316 89
all 19317
imp 19318 89
+ 17009 19313
= 17 19320
imp 19321 89
all 19322
imp 19323 89
imp 19324 89
imp 19319 19325
imp 19326 89
imp 19327 89
imp 17001 19328
imp 19329 89
imp 19330 89
imp 247 19331
imp 19332 89
imp 19333 89
all 19334
imp 19335 89
imp 19336 89
all 19337
imp 19338 89
imp 19312 19339
spec 884 761 3030
spec 19340 112 19341
mp 19288 19342 3030
mp 18373 19264 19343
= 736 1478
imp 19345 89
all 19346
imp 19347 89
+ 1483 112
= 17 19349
imp 19350 89
all 19351
imp 19352 89
imp 19353 89
imp 19348 19354
imp 19355 89
imp 19356 89
imp 1475 19357
imp 19358 89
imp 19359 89
imp 247 19360
imp 19361 89
imp 19362 89
all 19363
imp 19364 89
imp 19365 89
all 19366
imp 19367 89
* 1476 112
s 19369
+ 19370 1
= 19371 1660
imp 19372 89
all 19373
imp 19374 89
+ 1665 19369
= 17 19376
imp 19377 89
all 19378
imp 19379 89
imp 19380 89
imp 19375 19381
imp 19382 89
imp 19383 89
imp 1657 19384
imp 19385 89
imp 19386 89
imp 247 19387
imp 19388 89
imp 19389 89
all 19390
imp 19391 89
imp 19392 89
all 19393
imp 19394 89
imp 19368 19395
spec 884 590 3030
spec 19396 17 19397
mp 1796 19398 3030
mp 18346 19344 19399
mp 965 19400 3030
subst 18319 17936 17931 19401 18315
subst 17933 17936 17927 18318 19402
= 17929 4339
= 19188 761
= 18452 761
imp 19406 89
all 19407
imp 19408 89
imp 19409 8666
= 2544 794
imp 19411 89
all 19412
imp 19413 89
= 2549 1156
= 902 5650
imp 19416 89
all 19417
imp 19418 89
+ 5655 435
= 17 19420
imp 19421 89
all 19422
imp 19423 89
imp 19424 89
imp 19419 19425
imp 19426 89
imp 19427 89
imp 5648 19428
imp 19429 89
imp 19430 89
imp 247 19431
imp 19432 89
imp 19433 89
all 19434
imp 19435 89
imp 19436 89
all 19437
imp 19438 89
imp 2623 8673
imp 19440 89
imp 19441 89
imp 19439 19442
imp 19443 89
imp 19444 89
imp 19415 19445
imp 19446 89
imp 19447 89
all 19448
imp 19449 89
imp 19450 89
all 19451
imp 19452 89
imp 19453 89
all 19454
imp 19455 89
imp 19456 89
all 19457
imp 19458 89
imp 19414 19459
imp 19460 89
imp 19410 19461
imp 19462 89
= 18587 794
imp 19464 89
all 19465
imp 19466 89
imp 19467 18585
= 4982 894
imp 19469 89
all 19470
imp 19471 89
= 5603 1119
= 902 5876
imp 19474 89
all 19475
imp 19476 89
+ 5881 435
= 17 19478
imp 19479 89
all 19480
imp 19481 89
imp 19482 89
imp 19477 19483
imp 19484 89
imp 19485 89
imp 5874 19486
imp 19487 89
imp 19488 89
imp 247 19489
imp 19490 89
imp 19491 89
all 19492
imp 19493 89
imp 19494 89
all 19495
imp 19496 89
imp 5675 18659
imp 19498 89
imp 19499 89
imp 19497 19500
imp 19501 89
imp 19502 89
imp 19473 19503
imp 19504 89
imp 19505 89
all 19506
imp 19507 89
imp 19508 89
all 19509
imp 19510 89
imp 19511 89
all 19512
imp 19513 89
imp 19514 89
all 19515
imp 19516 89
imp 19472 19517
imp 19518 89
imp 19468 19519
imp 19520 89
= 19190 794
= 1097 1159
imp 19523 89
all 19524
imp 19525 89
+ 1164 590
= 17 19527
imp 19528 89
all 19529
imp 19530 89
imp 19531 89
imp 19526 19532
imp 19533 89
imp 19534 89
imp 1155 19535
imp 19536 89
imp 19537 89
imp 247 19538
imp 19539 89
imp 19540 89
all 19541
imp 19542 89
imp 19543 89
all 19544
imp 19545 89
* 324 590
= 19547 127
imp 17800 19548
imp 19288 19549
imp 19546 19550
imp 19522 19551
imp 19521 19552
= 18751 894
imp 19554 89
all 19555
imp 19556 89
imp 19557 18749
= 5825 1035
imp 19559 89
all 19560
imp 19561 89
= 5830 1148
= 902 8895
imp 19564 89
all 19565
imp 19566 89
+ 8900 435
= 17 19568
imp 19569 89
all 19570
imp 19571 89
imp 19572 89
imp 19567 19573
imp 19574 89
imp 19575 89
imp 8892 19576
imp 19577 89
imp 19578 89
imp 247 19579
imp 19580 89
imp 19581 89
all 19582
imp 19583 89
imp 19584 89
all 19585
imp 19586 89
imp 5901 18824
imp 19588 89
imp 19589 89
imp 19587 19590
imp 19591 89
imp 19592 89
imp 19563 19593
imp 19594 89
imp 19595 89
all 19596
imp 19597 89
imp 19598 89
all 19599
imp 19600 89
imp 19601 89
all 19602
imp 19603 89
imp 19604 89
all 19605
imp 19606 89
imp 19562 19607
imp 19608 89
imp 19558 19609
imp 19610 89
+ 794 583
= 19612 894
= 2764 1122
imp 19614 89
all 19615
imp 19616 89
+ 1127 761
= 17 19618
imp 19619 89
all 19620
imp 19621 89
imp 19622 89
imp 19617 19623
imp 19624 89
imp 19625 89
imp 1118 19626
imp 19627 89
imp 19628 89
imp 247 19629
imp 19630 89
imp 19631 89
all 19632
imp 19633 89
imp 19634 89
all 19635
imp 19636 89
= 1185 435
imp 18736 19638
imp 1184 19639
imp 19637 19640
imp 19613 19641
imp 19611 19642
all 19643
= 18889 1035
imp 19645 89
all 19646
imp 19647 89
imp 19648 18887
= 8843 1156
imp 19650 89
all 19651
imp 19652 89
= 8848 1111
= 169 18758
imp 19655 89
all 19656
imp 19657 89
imp 19658 286
all 19659
all 19660
* 18459 5
s 19662
= 902 19663
imp 19664 89
all 19665
imp 19666 89
* 1 19663
+ 19668 435
= 17 19669
imp 19670 89
all 19671
imp 19672 89
imp 19673 89
imp 19667 19674
imp 19675 89
imp 19676 89
imp 19661 19677
imp 19678 89
imp 19679 89
imp 247 19680
imp 19681 89
imp 19682 89
all 19683
imp 19684 89
imp 19685 89
all 19686
imp 19687 89
imp 8920 18962
imp 19689 89
imp 19690 89
imp 19688 19691
imp 19692 89
imp 19693 89
imp 19654 19694
imp 19695 89
imp 19696 89
all 19697
imp 19698 89
imp 19699 89
all 19700
imp 19701 89
imp 19702 89
all 19703
imp 19704 89
imp 19705 89
all 19706
imp 19707 89
imp 19653 19708
imp 19709 89
imp 19649 19710
imp 19711 89
+ 894 590
= 19713 1035
= 902 2598
imp 19715 89
all 19716
imp 19717 89
+ 2603 435
= 17 19719
imp 19720 89
all 19721
imp 19722 89
imp 19723 89
imp 19718 19724
imp 19725 89
imp 19726 89
imp 2595 19727
imp 19728 89
imp 19729 89
imp 247 19730
imp 19731 89
imp 19732 89
all 19733
imp 19734 89
imp 19735 89
all 19736
imp 19737 89
imp 17855 2625
imp 2730 19739
imp 19738 19740
imp 19714 19741
imp 19712 19742
all 19743
all 19744
= 19001 1156
imp 19746 89
all 19747
imp 19748 89
= 894 0
imp 19749 19750
+ 1156 1
= 19752 1119
imp 19753 89
all 19754
imp 19755 89
+ 1111 112
= 19757 2551
= 169 18896
imp 19759 89
all 19760
imp 19761 89
imp 19762 286
all 19763
all 19764
* 18594 5
s 19766
= 902 19767
imp 19768 89
all 19769
imp 19770 89
* 1 19767
+ 19772 435
= 17 19773
imp 19774 89
all 19775
imp 19776 89
imp 19777 89
imp 19771 19778
imp 19779 89
imp 19780 89
imp 19765 19781
imp 19782 89
imp 19783 89
imp 247 19784
imp 19785 89
imp 19786 89
all 19787
imp 19788 89
imp 19789 89
all 19790
imp 19791 89
= 633 19663
imp 19793 89
all 19794
imp 19795 89
+ 19668 127
= 17 19797
imp 19798 89
all 19799
imp 19800 89
imp 19801 89
imp 19796 19802
imp 19803 89
imp 19804 89
imp 19661 19805
imp 19806 89
imp 19807 89
imp 247 19808
imp 19809 89
imp 19810 89
all 19811
imp 19812 89
imp 19813 89
all 19814
imp 19815 89
* 59 1148
= 19817 17
imp 19818 89
imp 999 19819
imp 19820 89
imp 19821 89
imp 19816 19822
imp 19823 89
imp 19824 89
imp 19792 19825
imp 19826 89
imp 19827 89
imp 19758 19828
imp 19829 89
imp 19830 89
all 19831
imp 19832 89
imp 19833 89
all 19834
imp 19835 89
imp 19836 89
all 19837
imp 19838 89
imp 19839 89
all 19840
imp 19841 89
imp 19756 19842
imp 19843 89
imp 19751 19844
imp 19845 89
imp 999 8669
imp 2623 19847
imp 19439 19848
imp 19415 19849
imp 19846 19850
all 19851
all 19852
all 19853
+ 2596 1
= 19855 1119
imp 19856 89
all 19857
imp 19858 89
imp 19859 1102
+ 1119 1
= 19861 1148
imp 19862 89
all 19863
imp 19864 89
+ 2551 112
= 19866 5494
= 169 19008
imp 19868 89
all 19869
imp 19870 89
imp 19871 286
all 19872
all 19873
* 18759 5
s 19875
= 902 19876
imp 19877 89
all 19878
imp 19879 89
* 1 19876
+ 19881 435
= 17 19882
imp 19883 89
all 19884
imp 19885 89
imp 19886 89
imp 19880 19887
imp 19888 89
imp 19889 89
imp 19874 19890
imp 19891 89
imp 19892 89
imp 247 19893
imp 19894 89
imp 19895 89
all 19896
imp 19897 89
imp 19898 89
all 19899
imp 19900 89
= 633 19767
imp 19902 89
all 19903
imp 19904 89
+ 19772 127
= 17 19906
imp 19907 89
all 19908
imp 19909 89
imp 19910 89
imp 19905 19911
imp 19912 89
imp 19913 89
imp 19765 19914
imp 19915 89
imp 19916 89
imp 247 19917
imp 19918 89
imp 19919 89
all 19920
imp 19921 89
imp 19922 89
all 19923
imp 19924 89
imp 19925 1190
imp 19926 89
imp 19927 89
imp 19901 19928
imp 19929 89
imp 19930 89
imp 19867 19931
imp 19932 89
imp 19933 89
all 19934
imp 19935 89
imp 19936 89
all 19937
imp 19938 89
imp 19939 89
all 19940
imp 19941 89
imp 19942 89
all 19943
imp 19944 89
imp 19865 19945
imp 19946 89
imp 19860 19947
imp 19948 89
imp 5675 1443
imp 19497 19950
imp 19473 19951
imp 19949 19952
all 19953
all 19954
all 19955
all 19956
+ 2890 1
= 19958 583
imp 19959 89
all 19960
imp 19961 89
imp 19962 1102
= 1104 1111
imp 19964 89
all 19965
imp 19966 89
= 1109 5721
= 169 19112
imp 19969 89
all 19970
imp 19971 89
imp 19972 286
all 19973
all 19974
* 18897 5
s 19976
= 902 19977
imp 19978 89
all 19979
imp 19980 89
* 1 19977
+ 19982 435
= 17 19983
imp 19984 89
all 19985
imp 19986 89
imp 19987 89
imp 19981 19988
imp 19989 89
imp 19990 89
imp 19975 19991
imp 19992 89
imp 19993 89
imp 247 19994
imp 19995 89
imp 19996 89
all 19997
imp 19998 89
imp 19999 89
all 20000
imp 20001 89
imp 20002 1193
imp 20003 89
imp 20004 89
imp 19968 20005
imp 20006 89
imp 20007 89
all 20008
imp 20009 89
imp 20010 89
all 20011
imp 20012 89
imp 20013 89
all 20014
imp 20015 89
imp 20016 89
all 20017
imp 20018 89
imp 19967 20019
imp 20020 89
imp 19963 20021
imp 20022 89
= 1033 1148
imp 19587 1444
imp 20024 20025
imp 20023 20026
all 20027
all 20028
all 20029
all 20030
all 20031
spec 1453 761 3030
spec 20032 590 20033
spec 19957 583 20034
spec 19854 127 20035
spec 19745 112 20036
spec 19644 17 20037
spec 19553 5 20038
mp 19463 20039 3030
mp 19405 20040 3030
mp 19288 20041 3030
mp 1796 20042 3030
mp 965 20043 3030
refl 17926
law 20045
subst 19404 17925 112 20044 20046
subst 17930 17931 17927 19403 20047
* 5 18006
* 17 17950
* 5 20050
+ 20049 20051
= 1 17929
* 4447 20049
* 17 6013
* 7847 20055
= 20056 1
* 51 20049
* 761 20049
+ 20058 20059
* 51 20055
* 794 20055
+ 20061 20062
= 20063 1
+ 20049 20059
+ 20055 20062
+ 20055 1
= 20066 20067
= 20062 1
* 761 18006
* 5 20070
* 794 6013
* 17 20072
= 20073 70
= 20072 1
* 17 18177
* 794 590
* 112 20077
= 20078 324
spec 8225 583 8226
refl 20076
law 20081
subst 20079 18177 17950 20080 20082
* 4441 583
spec 8017 583 8024
* 4851 583
* 8207 590
= 20087 6258
refl 20086
law 20089
subst 20088 4851 4441 8227 20090
= 1 20087
spec 8514 583 8521
subst 20092 20086 20070 20093 20090
subst 20075 20086 20084 20091 20094
subst 20075 20084 20076 20085 20095
subst 20075 20076 20050 20083 20096
refl 20071
law 20098
subst 20074 20070 20050 20097 20099
* 6260 18006
* 17 794
* 20102 1
* 17 4892
= 20103 20104
spec 3210 761 3211
spec 20105 18006 20106
* 6268 18006
* 794 17
* 20109 6013
* 1 6013
= 20110 20111
spec 8225 5 8226
refl 20108
law 20114
subst 20112 6268 6260 20113 20115
= 1 20110
* 20109 1
* 794 70
= 20118 20119
spec 8519 5 8520
spec 20120 18006 20121
subst 20117 20108 20059 20122 20115
subst 20069 20108 20101 20116 20123
subst 20069 20101 20071 20107 20124
subst 20069 20071 20051 20100 20125
refl 20065
law 20127
subst 20068 20059 20051 20126 20128
+ 1 20062
= 20063 20130
spec 56 20049 3030
refl 20060
law 20133
subst 20131 20058 20049 20132 20134
subst 20064 20065 20052 20129 20135
spec 8647 20049 8648
subst 20057 20060 20052 20136 20137
* 4447 17925
* 7847 17928
= 20140 8645
= 17928 1
* 3126 583
spec 18205 583 18206
= 17928 6258
refl 17925
law 20146
subst 20145 69 3126 18113 20147
subst 20142 20143 20049 20144 20148
refl 20139
law 20150
subst 20141 17925 20049 20149 20151
* 1 17928
= 17929 20153
subst 20154 903 4447 8181 20046
subst 17930 20139 20054 20152 20155
subst 17930 20054 20052 20138 20156
subst 20053 17926 20052 20157 20046
* 17951 3126
* 590 794
+ 590 20160
* 20161 3926
= 20162 1
* 583 3126
* 17950 3126
+ 20164 20165
* 590 3926
* 20160 3926
+ 20167 20168
= 20169 1
+ 20049 20165
+ 20055 20168
= 20172 20067
= 20168 1
* 583 6247
* 590 7255
= 20176 1
* 583 4441
* 5 20178
* 590 4476
* 17 20180
= 20181 70
= 20180 1
* 18006 761
* 6013 1
* 112 6266
= 20185 20186
spec 8022 583 8023
spec 20187 761 20188
* 18013 761
* 6020 794
= 20191 8224
spec 6322 17 6323
refl 20190
law 20194
subst 20192 18013 18006 20193 20195
= 1 20191
* 6020 1
* 590 324
= 20198 20199
spec 6332 17 6333
spec 20200 761 20201
subst 20197 20190 20178 20202 20195
subst 20183 20190 20184 20196 20203
subst 20183 20184 20050 20189 20204
refl 20179
law 20206
subst 20182 20178 20050 20205 20207
* 6096 4441
spec 6314 4441 6315
* 6317 4441
* 6319 4476
* 1 4476
= 20212 20213
refl 20211
law 20215
subst 20214 6317 6096 6324 20216
= 1 20212
spec 6331 4441 6334
subst 20218 20211 20175 20219 20216
subst 20177 20211 20209 20217 20220
subst 20177 20209 20179 20210 20221
subst 20177 20179 20051 20208 20222
* 583 6243
* 794 3926
* 590 20225
= 20226 6266
= 20225 1
* 17 8207
= 20229 70
refl 6253
law 20231
subst 20230 4851 4441 8227 20232
* 6260 17
spec 20105 17 20106
* 20109 112
= 20236 2473
refl 6269
law 20238
subst 20237 6268 6260 20113 20239
= 1 20236
spec 20120 17 20121
subst 20241 6269 6243 20242 20239
subst 20228 6269 20234 20240 20243
subst 20228 20234 6253 20235 20244
subst 20228 6253 6247 20233 20245
refl 20224
law 20247
subst 20227 6243 6247 20246 20248
* 20160 1
* 590 4892
= 20250 20251
spec 6332 761 6333
spec 20252 3126 20253
subst 20174 20224 20175 20249 20254
subst 20174 20175 20051 20223 20255
refl 20171
law 20257
subst 20173 20165 20051 20256 20258
+ 1 20168
= 20169 20260
= 20167 1
* 5 18013
* 17 6020
= 20264 70
refl 20263
law 20266
subst 20265 18013 18006 20193 20267
* 6096 17
spec 6314 17 6315
* 6317 17
* 6319 112
= 20272 2473
refl 20271
law 20274
subst 20273 6317 6096 6324 20275
= 1 20272
spec 6331 17 6334
subst 20277 20271 20164 20278 20275
subst 20262 20271 20269 20276 20279
subst 20262 20269 20263 20270 20280
subst 20262 20263 20049 20268 20281
refl 20166
law 20283
subst 20261 20164 20049 20282 20284
subst 20170 20171 20052 20259 20285
* 20161 1
+ 6266 20250
= 20287 20288
spec 6481 17950 6482
spec 20289 3126 20290
subst 20163 20166 20052 20286 20291
* 17951 69
* 20161 419
= 20294 20287
refl 20293
law 20296
subst 20295 69 3126 18113 20297
= 17923 18117
= 17904 1
* 4447 583
* 7847 590
= 20302 1
+ 6890 18177
+ 5036 20077
= 20305 1
+ 583 18177
+ 590 20077
= 20308 2662
refl 20307
law 20310
subst 20309 18177 17950 20080 20311
+ 1 20077
= 20305 20313
refl 20304
law 20315
subst 20314 6890 583 6912 20316
subst 20306 20307 17951 20312 20317
spec 8647 583 8648
subst 20303 20304 17951 20318 20319
= 17904 6258
refl 17898
law 20322
subst 20321 903 4447 8181 20323
subst 20300 20301 17951 20320 20324
* 17898 69
refl 20326
law 20327
subst 20299 17898 17951 20325 20328
subst 17924 20293 20159 20298 20329
subst 17924 20159 20052 20292 20330
subst 17924 20052 17926 20158 20331
subst 17924 17926 17927 20048 20332
subst 17922 69 193 3030 20333
mp 17903 17919 20334
mp 17900 3030 20335
intro 20336
gen 20337
mp 17818 17897 20338
intro 20339
dne 20340
mp 17815 3030 20341
intro 20342
gen 20343
mp 17811 17812 20344
intro 20345
dne 20346
mp 17809 3030 20347
intro 20348
gen 20349
mp 17802 17803 20350
intro 20351
dne 20352
mp 17806 3030 20353
intro 20354
gen 20355
mp 17802 17803 20356
intro 20357
dne 20358
mp 17776 3030 20359
intro 20360
gen 20361
mp 1769 17773 20362
intro 20363
dne 20364
mp 2348 3030 20365
intro 20366
= 642 17775
= 1 17
imp 1460 191
imp 1538 1618
imp 20371 89
imp 20372 89
imp 1503 20373
imp 20374 89
imp 20375 89
imp 1468 20376
imp 20377 89
imp 20378 89
all 20379
imp 20380 89
imp 20381 89
all 20382
imp 20383 89
imp 20384 89
all 20385
imp 20386 89
imp 20387 89
all 20388
imp 20389 89
imp 1466 20390
imp 20391 89
imp 20370 20392
imp 20393 89
imp 20394 191
imp 1460 20395
= 16953 17
imp 20397 89
all 20398
imp 20399 89
imp 20400 191
= 25 583
imp 20402 89
all 20403
imp 20404 89
= 1033 794
= 902 1159
imp 20407 89
all 20408
imp 20409 89
+ 1164 435
= 17 20411
imp 20412 89
all 20413
imp 20414 89
imp 20415 89
imp 20410 20416
imp 20417 89
imp 20418 89
imp 1155 20419
imp 20420 89
imp 20421 89
imp 247 20422
imp 20423 89
imp 20424 89
all 20425
imp 20426 89
imp 20427 89
all 20428
imp 20429 89
imp 20430 1735
imp 20431 89
imp 20432 89
imp 20406 20433
imp 20434 89
imp 20435 89
all 20436
imp 20437 89
imp 20438 89
all 20439
imp 20440 89
imp 20441 89
all 20442
imp 20443 89
imp 20444 89
all 20445
imp 20446 89
imp 20405 20447
imp 20448 89
imp 20401 20449
imp 20450 89
imp 20451 191
imp 20400 20452
all 20453
spec 1760 112 3030
spec 20454 17 20455
spec 20396 5 20456
mp 1765 20457 3030
mp 1844 20458 3030
refl 5
law 20460
subst 20369 5 0 20459 20461
* 632 0
= 20463 16143
= 1 5
imp 1648 191
imp 1685 1621
imp 20467 89
imp 20468 89
imp 1650 20469
imp 20470 89
imp 20471 89
all 20472
imp 20473 89
imp 20474 89
all 20475
imp 20476 89
imp 20477 89
all 20478
imp 20479 89
imp 20480 89
all 20481
imp 20482 89
imp 638 20483
imp 20484 89
imp 20466 20485
imp 20486 89
imp 20487 191
imp 1648 20488
s 844
+ 20490 1
= 20491 17
imp 20492 89
all 20493
imp 20494 89
imp 20495 191
= 25 844
imp 20497 89
all 20498
imp 20499 89
= 1033 1043
= 902 17004
imp 20502 89
all 20503
imp 20504 89
+ 17009 435
= 17 20506
imp 20507 89
all 20508
imp 20509 89
imp 20510 89
imp 20505 20511
imp 20512 89
imp 20513 89
imp 17001 20514
imp 20515 89
imp 20516 89
imp 247 20517
imp 20518 89
imp 20519 89
all 20520
imp 20521 89
imp 20522 89
all 20523
imp 20524 89
imp 20525 1735
imp 20526 89
imp 20527 89
imp 20501 20528
imp 20529 89
imp 20530 89
all 20531
imp 20532 89
imp 20533 89
all 20534
imp 20535 89
imp 20536 89
all 20537
imp 20538 89
imp 20539 89
all 20540
imp 20541 89
imp 20500 20542
imp 20543 89
imp 20496 20544
imp 20545 89
imp 20546 191
imp 20495 20547
all 20548
spec 1760 369 3030
spec 20549 168 20550
spec 20489 1 20551
= 1644 6
imp 20553 89
all 20554
imp 20555 89
imp 17764 20556
spec 175 369 3030
spec 20557 17 20558
mp 1765 20559 3030
mp 1977 20552 20560
mp 2345 20561 3030
refl 1
law 20563
subst 20465 1 0 20562 20564
= 20463 1
* 0 168
* 0 369
= 1 20568
= 20568 1
* 0 3425
spec 49 3425 3030
= 20568 48
= 369 1
+ 1 112
= 113 20575
spec 15 17 3030
spec 20576 51 20577
= 1 2201
= 2201 1
= 17268 193
add0 17
law 20582
refl 3778
law 20584
subst 20581 3777 17 20583 20585
addS 17 0
law 20587
subst 20580 3778 168 20586 20588
refl 2446
law 20590
subst 20579 2446 168 20589 20591
subst 20574 2446 3425 20578 20592
refl 20567
law 20594
subst 20573 168 3425 20593 20595
subst 20570 20571 0 20572 20596
subst 20569 20567 0 20597 20595
* 16420 0
mul0 16420
law 20600
* 1 0
= 20463 20602
* 369 0
refl 20604
law 20605
subst 20603 369 16420 17281 20606
subst 20566 20599 0 20601 20607
subst 20566 0 20567 20598 20608
subst 20464 0 1 20565 20609
subst 20368 0 5 20462 20610
mp 2348 3030 20611
intro 20612
mp 17760 20367 20613
intro 20614
dne 20615
intro 20616
intro 20617
gen 20618
gen 20619
gen 20620
gen 20621
mp 2354 17759 20622
intro 20623
= 1 2448
subst 20625 2317 3417 10819 10817
= 2125 112
imp 20627 89
all 20628
imp 20629 89
imp 20630 1461
= 113 2123
imp 20632 89
all 20633
imp 20634 89
= 1771 2136
imp 2176 1823
imp 20637 89
imp 20638 89
imp 20636 20639
imp 20640 89
imp 20641 89
all 20642
imp 20643 89
imp 20644 89
all 20645
imp 20646 89
imp 20647 89
all 20648
imp 20649 89
imp 20650 89
all 20651
imp 20652 89
imp 20635 20653
imp 20654 89
imp 20631 20655
imp 20656 89
s 2124
+ 20658 1
= 20659 369
imp 20660 89
all 20661
imp 20662 89
imp 20663 191
= 736 2124
imp 20665 89
all 20666
imp 20667 89
= 1912 16946
= 169 16078
imp 20670 89
all 20671
imp 20672 89
imp 20673 286
all 20674
all 20675
s 2149
* 20677 5
s 20678
= 902 20679
imp 20680 89
all 20681
imp 20682 89
* 1 20679
+ 20684 435
= 17 20685
imp 20686 89
all 20687
imp 20688 89
imp 20689 89
imp 20683 20690
imp 20691 89
imp 20692 89
imp 20676 20693
imp 20694 89
imp 20695 89
imp 247 20696
imp 20697 89
imp 20698 89
all 20699
imp 20700 89
imp 20701 89
all 20702
imp 20703 89
imp 20704 1951
imp 20705 89
imp 20706 89
imp 20669 20707
imp 20708 89
imp 20709 89
all 20710
imp 20711 89
imp 20712 89
all 20713
imp 20714 89
imp 20715 89
all 20716
imp 20717 89
imp 20718 89
all 20719
imp 20720 89
imp 20668 20721
imp 20722 89
imp 20664 20723
imp 20724 89
s 15987
+ 20726 1
= 20727 632
imp 20728 89
all 20729
imp 20730 89
imp 20731 1461
= 633 15987
imp 20733 89
all 20734
imp 20735 89
= 1578 17090
= 169 16967
imp 20738 89
all 20739
imp 20740 89
imp 20741 286
all 20742
all 20743
s 16007
* 20745 5
s 20746
= 902 20747
imp 20748 89
all 20749
imp 20750 89
* 1 20747
+ 20752 435
= 17 20753
imp 20754 89
all 20755
imp 20756 89
imp 20757 89
imp 20751 20758
imp 20759 89
imp 20760 89
imp 20744 20761
imp 20762 89
imp 20763 89
imp 247 20764
imp 20765 89
imp 20766 89
all 20767
imp 20768 89
imp 20769 89
all 20770
imp 20771 89
imp 1614 1544
imp 20773 89
imp 20774 89
imp 20772 20775
imp 20776 89
imp 20777 89
imp 20737 20778
imp 20779 89
imp 20780 89
all 20781
imp 20782 89
imp 20783 89
all 20784
imp 20785 89
imp 20786 89
all 20787
imp 20788 89
imp 20789 89
all 20790
imp 20791 89
imp 20736 20792
imp 20793 89
imp 20732 20794
imp 20795 89
= 15988 127
imp 20797 89
all 20798
imp 20799 89
imp 20800 2043
= 128 15986
imp 20802 89
all 20803
imp 20804 89
= 1467 2655
imp 1538 2050
imp 20807 89
imp 20808 89
imp 16034 20809
imp 20810 89
imp 20811 89
imp 20806 20812
imp 20813 89
imp 20814 89
all 20815
imp 20816 89
imp 20817 89
all 20818
imp 20819 89
imp 20820 89
all 20821
imp 20822 89
imp 20823 89
all 20824
imp 20825 89
imp 20805 20826
imp 20827 89
imp 20801 20828
imp 20829 89
= 5 25
imp 16055 20831
imp 20830 20832
imp 20796 20833
s 16059
+ 20835 1
= 20836 634
imp 20837 89
all 20838
imp 20839 89
imp 20840 2043
= 902 16059
imp 20842 89
all 20843
imp 20844 89
s 2536
= 16823 20846
= 169 17109
imp 20848 89
all 20849
imp 20850 89
imp 20851 286
all 20852
all 20853
s 16078
* 20855 5
s 20856
= 902 20857
imp 20858 89
all 20859
imp 20860 89
* 1 20857
+ 20862 435
= 17 20863
imp 20864 89
all 20865
imp 20866 89
imp 20867 89
imp 20861 20868
imp 20869 89
imp 20870 89
imp 20854 20871
imp 20872 89
imp 20873 89
imp 247 20874
imp 20875 89
imp 20876 89
all 20877
imp 20878 89
imp 20879 89
all 20880
imp 20881 89
imp 16848 2050
imp 20883 89
imp 20884 89
imp 20882 20885
imp 20886 89
imp 20887 89
imp 20847 20888
imp 20889 89
imp 20890 89
all 20891
imp 20892 89
imp 20893 89
all 20894
imp 20895 89
imp 20896 89
all 20897
imp 20898 89
imp 20899 89
all 20900
imp 20901 89
imp 20845 20902
imp 20903 89
imp 20841 20904
imp 20905 89
= 16060 435
imp 20907 89
all 20908
imp 20909 89
imp 20910 1461
= 8996 16058
imp 20912 89
all 20913
imp 20914 89
= 16730 2536
imp 16789 1544
imp 20917 89
imp 20918 89
imp 16105 20919
imp 20920 89
imp 20921 89
imp 20916 20922
imp 20923 89
imp 20924 89
all 20925
imp 20926 89
imp 20927 89
all 20928
imp 20929 89
imp 20930 89
all 20931
imp 20932 89
imp 20933 89
all 20934
imp 20935 89
imp 20915 20936
imp 20937 89
imp 20911 20938
imp 20939 89
imp 16872 2075
imp 20940 20941
imp 20906 20942
all 20943
s 16946
+ 20945 1
= 20946 844
imp 20947 89
all 20948
imp 20949 89
imp 20950 2043
= 16953 16946
imp 20952 89
all 20953
imp 20954 89
= 16958 2149
s 2561
= 169 20957
imp 20958 89
all 20959
imp 20960 89
imp 20961 286
all 20962
all 20963
s 16967
* 20965 5
s 20966
= 902 20967
imp 20968 89
all 20969
imp 20970 89
* 1 20967
+ 20972 435
= 17 20973
imp 20974 89
all 20975
imp 20976 89
imp 20977 89
imp 20971 20978
imp 20979 89
imp 20980 89
imp 20964 20981
imp 20982 89
imp 20983 89
imp 247 20984
imp 20985 89
imp 20986 89
all 20987
imp 20988 89
imp 20989 89
all 20990
imp 20991 89
imp 17029 2050
imp 20993 89
imp 20994 89
imp 20992 20995
imp 20996 89
imp 20997 89
imp 20956 20998
imp 20999 89
imp 21000 89
all 21001
imp 21002 89
imp 21003 89
all 21004
imp 21005 89
imp 21006 89
all 21007
imp 21008 89
imp 21009 89
all 21010
imp 21011 89
imp 20955 21012
imp 21013 89
imp 20951 21014
imp 21015 89
= 16947 583
imp 21017 89
all 21018
imp 21019 89
imp 21020 1461
= 1104 2136
imp 21022 89
all 21023
imp 21024 89
= 1109 2148
imp 16994 16924
imp 21027 89
imp 21028 89
imp 21026 21029
imp 21030 89
imp 21031 89
all 21032
imp 21033 89
imp 21034 89
all 21035
imp 21036 89
imp 21037 89
all 21038
imp 21039 89
imp 21040 89
all 21041
imp 21042 89
imp 21025 21043
imp 21044 89
imp 21021 21045
imp 21046 89
imp 17053 2075
imp 21047 21048
imp 21016 21049
all 21050
all 21051
s 17090
+ 21053 1
= 21054 632
imp 21055 89
all 21056
imp 21057 89
imp 21058 2043
= 633 17090
imp 21060 89
all 21061
imp 21062 89
= 1578 16007
s 5614
= 169 21065
imp 21066 89
all 21067
imp 21068 89
imp 21069 286
all 21070
all 21071
s 17109
* 21073 5
s 21074
= 902 21075
imp 21076 89
all 21077
imp 21078 89
* 1 21075
+ 21080 435
= 17 21081
imp 21082 89
all 21083
imp 21084 89
imp 21085 89
imp 21079 21086
imp 21087 89
imp 21088 89
imp 21072 21089
imp 21090 89
imp 21091 89
imp 247 21092
imp 21093 89
imp 21094 89
all 21095
imp 21096 89
imp 21097 89
all 21098
imp 21099 89
imp 21100 2053
imp 21101 89
imp 21102 89
imp 21064 21103
imp 21104 89
imp 21105 89
all 21106
imp 21107 89
imp 21108 89
all 21109
imp 21110 89
imp 21111 89
all 21112
imp 21113 89
imp 21114 89
all 21115
imp 21116 89
imp 21063 21117
imp 21118 89
imp 21059 21119
imp 21120 89
= 17091 127
imp 21122 89
all 21123
imp 21124 89
imp 21125 1461
= 128 2655
imp 21127 89
all 21128
imp 21129 89
= 1467 5818
imp 17136 1547
imp 21132 89
imp 21133 89
imp 21131 21134
imp 21135 89
imp 21136 89
all 21137
imp 21138 89
imp 21139 89
all 21140
imp 21141 89
imp 21142 89
all 21143
imp 21144 89
imp 21145 89
all 21146
imp 21147 89
imp 21130 21148
imp 21149 89
imp 21126 21150
imp 21151 89
= 17091 632
imp 21153 89
all 21154
imp 21155 89
imp 21156 191
= 633 2655
imp 21158 89
all 21159
imp 21160 89
= 1578 5818
imp 17136 1621
imp 21163 89
imp 21164 89
imp 21162 21165
imp 21166 89
imp 21167 89
all 21168
imp 21169 89
imp 21170 89
all 21171
imp 21172 89
imp 21173 89
all 21174
imp 21175 89
imp 21176 89
all 21177
imp 21178 89
imp 21161 21179
imp 21180 89
imp 21157 21181
imp 21182 89
imp 21183 2075
imp 21152 21184
imp 21121 21185
all 21186
all 21187
all 21188
spec 2082 16130 3030
spec 21189 17 21190
spec 21052 1 21191
spec 20944 5 21192
spec 20834 5 21193
= 20727 5
imp 21195 89
all 21196
imp 21197 89
imp 21198 1461
= 8 15987
imp 21200 89
all 21201
imp 21202 89
= 892 17090
imp 965 1544
imp 21205 89
imp 21206 89
imp 20772 21207
imp 21208 89
imp 21209 89
imp 21204 21210
imp 21211 89
imp 21212 89
all 21213
imp 21214 89
imp 21215 89
all 21216
imp 21217 89
imp 21218 89
all 21219
imp 21220 89
imp 21221 89
all 21222
imp 21223 89
imp 21203 21224
imp 21225 89
imp 21199 21226
imp 21227 89
= 1 369
refl 168
law 21230
subst 21229 168 3425 20593 21231
subst 20580 3425 168 21232 20578
= 7 14341
imp 21234 89
all 21235
imp 21236 89
imp 21237 1461
= 17367 5
imp 21239 89
all 21240
imp 21241 89
= 17372 127
imp 17443 1544
imp 21244 89
imp 21245 89
imp 1258 21246
imp 21247 89
imp 21248 89
imp 21243 21249
imp 21250 89
imp 21251 89
all 21252
imp 21253 89
imp 21254 89
all 21255
imp 21256 89
imp 21257 89
all 21258
imp 21259 89
imp 21260 89
all 21261
imp 21262 89
imp 21242 21263
imp 21264 89
imp 21238 21265
imp 21266 89
* 231 2446
s 16130
= 2202 1
= 1 2124
= 2124 1
+ 3423 51
+ 16299 51
= 21274 1
+ 51 10797
+ 51 16417
= 21277 302
= 16417 1
+ 112 302
+ 51 113
= 21280 21281
+ 5 128
= 7884 21283
all 21284
spec 34 17 3030
spec 21285 51 21286
spec 21282 17 21287
= 16423 113
refl 10800
law 21290
subst 21289 2446 3425 20578 21291
+ 16163 1
+ 112 113
= 21293 21294
spec 7886 17 7887
spec 21295 51 21296
subst 21279 10800 3812 21292 21297
subst 21279 3812 3423 21288 21298
refl 21276
law 21300
subst 21278 10797 3423 21299 21301
+ 16299 1
+ 51 21293
= 21303 21304
spec 3476 3422 3477
spec 21305 51 21306
subst 21275 21276 3424 21302 21307
s 3423
= 1 21274
+ 3423 0
s 21311
+ 16299 0
s 21313
= 21314 193
add0 3423
law 21316
refl 21312
law 21318
subst 21315 21311 3423 21317 21319
addS 3423 0
law 21321
subst 21275 21312 21309 21320 21322
refl 21273
law 21324
subst 21310 21273 21309 21323 21325
= 2124 193
= 2123 1
s 3422
= 1 16417
+ 3422 0
s 21331
= 16616 193
add0 3422
law 21334
refl 21332
law 21336
subst 21333 21331 3422 21335 21337
addS 3422 0
law 21339
subst 21279 21332 21329 21338 21340
refl 10797
law 21342
subst 21330 10797 21329 21341 21343
= 2123 193
= 2122 1
= 16438 1
= 16371 1
= 16373 113
refl 10591
law 21350
subst 21349 3668 17 8285 21351
+ 1 6019
= 16371 21353
refl 10588
law 21355
subst 21354 3668 17 8285 21356
subst 21348 10591 3422 21352 21357
spec 3837 17 3838
subst 21347 10588 3422 21358 21359
= 2122 2473
refl 2448
law 21362
subst 21361 231 3803 3864 21363
subst 21346 10811 3422 21360 21364
refl 16130
law 21366
subst 21345 2448 3422 21365 21367
subst 21328 21329 10797 21344 21368
subst 21328 10797 3423 21299 21369
refl 21269
law 21371
subst 21327 16130 3423 21370 21372
subst 21272 21309 21273 21326 21373
subst 21272 21273 3424 21308 21374
subst 21271 21269 3424 21375 21372
* 3803 16420
= 21377 1
+ 16420 16420
= 21379 1
+ 51 16421
= 21381 302
refl 3813
law 21383
subst 21382 3812 3423 21288 21384
+ 16420 1
= 21386 21281
spec 3476 17 3477
spec 21387 3425 21388
subst 21380 3813 3424 21385 21389
* 51 16420
+ 21391 21391
= 21392 1
+ 16420 21391
= 21394 21386
= 21391 1
+ 3657 6019
= 21397 1
+ 51 6019
= 21399 302
refl 3672
law 21401
subst 21400 3668 17 8285 21402
= 21397 21353
refl 3669
law 21405
subst 21404 3657 51 3680 21406
subst 21398 3672 3425 21403 21407
spec 3687 17 3693
subst 21396 3669 3425 21408 21409
refl 3825
law 21411
subst 21395 3660 3425 21410 21412
+ 1 21391
= 21392 21414
refl 3822
law 21416
subst 21415 3660 3425 21410 21417
subst 21393 3825 3808 21413 21418
spec 3837 3425 3838
subst 21378 3822 3808 21419 21420
subst 21378 3808 3424 21390 21421
* 3803 2446
* 3803 2201
= 21424 3835
refl 21423
law 21426
subst 21425 2446 3425 20578 21427
* 1 2201
= 2202 21429
refl 21268
law 21431
subst 21430 231 3803 3864 21432
subst 21270 21423 3805 21428 21433
subst 21270 3805 3424 21422 21434
subst 21270 3424 21269 21376 21435
subst 21267 21268 21269 21436 3030
subst 21228 2446 168 21233 21437
mp 20725 21194 21438
+ 168 17
= 21440 16130
+ 369 112
= 21442 2123
imp 20800 191
imp 16034 20373
imp 21445 89
imp 21446 89
imp 20806 21447
imp 21448 89
imp 21449 89
all 21450
imp 21451 89
imp 21452 89
all 21453
imp 21454 89
imp 21455 89
all 21456
imp 21457 89
imp 21458 89
all 21459
imp 21460 89
imp 20805 21461
imp 21462 89
imp 21444 21463
imp 21464 89
imp 16055 21465
imp 21443 21466
+ 632 5
= 21468 15986
imp 16872 16126
imp 21469 21470
all 21471
= 18 16058
= 16947 112
imp 21474 89
all 21475
imp 21476 89
imp 21477 191
= 113 2136
imp 21479 89
all 21480
imp 21481 89
= 1771 2148
imp 16994 1848
imp 21484 89
imp 21485 89
imp 21483 21486
imp 21487 89
imp 21488 89
all 21489
imp 21490 89
imp 21491 89
all 21492
imp 21493 89
imp 21494 89
all 21495
imp 21496 89
imp 21497 89
all 21498
imp 21499 89
imp 21482 21500
imp 21501 89
imp 21478 21502
imp 21503 89
= 16947 17
imp 21505 89
all 21506
imp 21507 89
imp 21508 191
= 25 2136
imp 21510 89
all 21511
imp 21512 89
= 1033 2148
imp 16994 1735
imp 21515 89
imp 21516 89
imp 21514 21517
imp 21518 89
imp 21519 89
all 21520
imp 21521 89
imp 21522 89
all 21523
imp 21524 89
imp 21525 89
all 21526
imp 21527 89
imp 21528 89
all 21529
imp 21530 89
imp 21513 21531
imp 21532 89
imp 21509 21533
imp 21534 89
imp 21504 21535
imp 21473 21536
all 21537
all 21538
spec 2120 16130 3030
spec 21539 168 21540
spec 21472 17 21541
spec 21467 5 21542
= 21442 1
= 1 2123
subst 21545 16130 3423 21370 21367
+ 3425 17
spec 21387 17 21388
= 21442 20575
refl 21440
law 21550
subst 21549 168 3425 20593 21551
subst 21544 21547 3423 21548 21552
subst 21544 3423 16130 21546 21553
mp 21441 21543 21554
mp 2200 21555 3030
mp 20657 21439 21556
mp 2200 21557 3030
subst 104 3417 2317 20626 21558
intro 21559
intro 21560
gen 21561
gen 21562
gen 21563
mp 2323 20624 21564
intro 21565
imp 17884 89
all 21567
spec 888 112 3030
= 902 112
imp 21570 89
all 21571
imp 21572 89
imp 21573 1461
= 113 435
imp 21575 89
all 21576
imp 21577 89
= 1771 761
imp 1503 1823
imp 21580 89
imp 21581 89
imp 21579 21582
imp 21583 89
imp 21584 89
all 21585
imp 21586 89
imp 21587 89
all 21588
imp 21589 89
imp 21590 89
all 21591
imp 21592 89
imp 21593 89
all 21594
imp 21595 89
imp 21578 21596
imp 21597 89
imp 21574 21598
imp 21599 89
= 16953 127
imp 21601 89
all 21602
imp 21603 89
imp 21604 2043
= 128 583
imp 21606 89
all 21607
imp 21608 89
= 1467 794
imp 20430 20809
imp 21611 89
imp 21612 89
imp 21610 21613
imp 21614 89
imp 21615 89
all 21616
imp 21617 89
imp 21618 89
all 21619
imp 21620 89
imp 21621 89
all 21622
imp 21623 89
imp 21624 89
all 21625
imp 21626 89
imp 21609 21627
imp 21628 89
imp 21605 21629
imp 21630 89
= 1097 435
imp 21632 89
all 21633
imp 21634 89
imp 21635 2762
= 8996 590
imp 21637 89
all 21638
imp 21639 89
= 16730 894
imp 16789 2850
imp 21642 89
imp 21643 89
imp 1147 21644
imp 21645 89
imp 21646 89
imp 21641 21647
imp 21648 89
imp 21649 89
all 21650
imp 21651 89
imp 21652 89
all 21653
imp 21654 89
imp 21655 89
all 21656
imp 21657 89
imp 21658 89
all 21659
imp 21660 89
imp 21640 21661
imp 21662 89
imp 21636 21663
imp 21664 89
* 64 112
= 21666 17
+ 127 435
= 21668 583
+ 435 583
= 21670 590
= 16953 1513
imp 21672 89
all 21673
imp 21674 89
+ 1518 583
= 17 21676
imp 21677 89
all 21678
imp 21679 89
imp 21680 89
imp 21675 21681
imp 21682 89
imp 21683 89
imp 1510 21684
imp 21685 89
imp 21686 89
imp 247 21687
imp 21688 89
imp 21689 89
all 21690
imp 21691 89
imp 21692 89
all 21693
imp 21694 89
= 1095 112
= 2764 583
imp 21697 89
all 21698
imp 21699 89
imp 21700 1102
= 1104 761
imp 21702 89
all 21703
imp 21704 89
= 1109 1035
imp 19738 1193
imp 21707 89
imp 21708 89
imp 21706 21709
imp 21710 89
imp 21711 89
all 21712
imp 21713 89
imp 21714 89
all 21715
imp 21716 89
imp 21717 89
all 21718
imp 21719 89
imp 21720 89
all 21721
imp 21722 89
imp 21705 21723
imp 21724 89
imp 21701 21725
imp 21726 89
imp 21696 21727
imp 18736 21728
imp 1094 21729
imp 21695 21730
imp 21671 21731
= 10043 761
= 1097 1478
imp 21734 89
all 21735
imp 21736 89
+ 1483 590
= 17 21738
imp 21739 89
all 21740
imp 21741 89
imp 21742 89
imp 21737 21743
imp 21744 89
imp 21745 89
imp 1475 21746
imp 21747 89
imp 21748 89
imp 247 21749
imp 21750 89
imp 21751 89
all 21752
imp 21753 89
imp 21754 89
all 21755
imp 21756 89
= 1539 127
= 18452 590
imp 21759 89
all 21760
imp 21761 89
imp 21762 2542
= 2662 794
imp 21764 89
all 21765
imp 21766 89
= 2667 1156
imp 2730 2629
imp 21769 89
imp 21770 89
imp 19439 21771
imp 21772 89
imp 21773 89
imp 21768 21774
imp 21775 89
imp 21776 89
all 21777
imp 21778 89
imp 21779 89
all 21780
imp 21781 89
imp 21782 89
all 21783
imp 21784 89
imp 21785 89
all 21786
imp 21787 89
imp 21767 21788
imp 21789 89
imp 21763 21790
imp 21791 89
imp 21758 21792
imp 17855 21793
imp 1820 21794
imp 21757 21795
imp 21733 21796
all 21797
= 10068 794
= 18587 761
imp 21800 89
all 21801
imp 21802 89
imp 21803 8666
= 2544 894
imp 21805 89
all 21806
imp 21807 89
= 2549 1119
imp 19497 19442
imp 21810 89
imp 21811 89
imp 21809 21812
imp 21813 89
imp 21814 89
all 21815
imp 21816 89
imp 21817 89
all 21818
imp 21819 89
imp 21820 89
all 21821
imp 21822 89
imp 21823 89
all 21824
imp 21825 89
imp 21808 21826
imp 21827 89
imp 21804 21828
imp 21829 89
imp 2046 21830
imp 19368 21831
imp 1538 21832
imp 20430 21833
imp 21799 21834
all 21835
all 21836
= 18751 794
imp 21838 89
all 21839
imp 21840 89
imp 21841 18585
= 4982 1035
imp 21843 89
all 21844
imp 21845 89
= 5603 1148
imp 19587 19500
imp 21848 89
imp 21849 89
imp 21847 21850
imp 21851 89
imp 21852 89
all 21853
imp 21854 89
imp 21855 89
all 21856
imp 21857 89
imp 21858 89
all 21859
imp 21860 89
imp 21861 89
all 21862
imp 21863 89
imp 21846 21864
imp 21865 89
imp 21842 21866
imp 21867 89
imp 2846 21868
imp 999 21869
imp 16789 21870
imp 1147 21871
imp 21641 21872
all 21873
all 21874
all 21875
= 18889 894
imp 21877 89
all 21878
imp 21879 89
imp 21880 1102
= 5825 1156
imp 21882 89
all 21883
imp 21884 89
= 5830 1111
imp 5901 1190
imp 21887 89
imp 21888 89
imp 19688 21889
imp 21890 89
imp 21891 89
imp 21886 21892
imp 21893 89
imp 21894 89
all 21895
imp 21896 89
imp 21897 89
all 21898
imp 21899 89
imp 21900 89
all 21901
imp 21902 89
imp 21903 89
all 21904
imp 21905 89
imp 21885 21906
imp 21907 89
imp 21881 21908
imp 21909 89
imp 1096 21910
imp 999 21911
imp 1184 21912
imp 19738 21913
imp 21706 21914
all 21915
all 21916
all 21917
all 21918
= 1033 1156
= 19001 583
imp 21921 89
all 21922
imp 21923 89
imp 21924 1102
= 1104 1119
imp 21926 89
all 21927
imp 21928 89
= 1109 2551
imp 19792 1193
imp 21931 89
imp 21932 89
imp 21930 21933
imp 21934 89
imp 21935 89
all 21936
imp 21937 89
imp 21938 89
all 21939
imp 21940 89
imp 21941 89
all 21942
imp 21943 89
imp 21944 89
all 21945
imp 21946 89
imp 21929 21947
imp 21948 89
imp 21925 21949
imp 21950 89
imp 1096 21951
imp 999 21952
imp 1094 21953
imp 19439 21954
imp 21920 21955
all 21956
all 21957
all 21958
all 21959
all 21960
spec 1225 583 3030
spec 21961 127 21962
spec 21919 112 21963
spec 21876 435 21964
spec 21837 17 21965
spec 21798 1 21966
spec 21732 5 21967
= 21670 1
+ 583 435
= 1 21970
+ 1 583
= 1104 21972
spec 15 435 3030
spec 21973 127 21974
refl 1686
law 21976
subst 21971 1686 21668 21975 21977
subst 21969 1686 583 3030 21978
mp 21669 21968 21979
mp 1070 21980 3030
mp 17884 21981 3030
mp 1094 21982 3030
* 3126 127
= 21984 1
* 59 112
= 1686 583
imp 1101 2762
imp 1184 2850
imp 21989 89
imp 21990 89
imp 1147 21991
imp 21992 89
imp 21993 89
imp 1110 21994
imp 21995 89
imp 21996 89
all 21997
imp 21998 89
imp 21999 89
all 22000
imp 22001 89
imp 22002 89
all 22003
imp 22004 89
imp 22005 89
all 22006
imp 22007 89
imp 1108 22008
imp 22009 89
imp 21988 22010
imp 22011 89
= 2764 590
imp 22013 89
all 22014
imp 22015 89
imp 22016 1102
= 2662 761
imp 22018 89
all 22019
imp 22020 89
= 2667 1035
imp 19738 2733
imp 22023 89
imp 22024 89
imp 22022 22025
imp 22026 89
imp 22027 89
all 22028
imp 22029 89
imp 22030 89
all 22031
imp 22032 89
imp 22033 89
all 22034
imp 22035 89
imp 22036 89
all 22037
imp 22038 89
imp 22021 22039
imp 22040 89
imp 22017 22041
imp 22042 89
= 21970 590
* 70 127
= 22045 112
imp 17800 22046
imp 1070 22047
imp 21695 22048
imp 22044 22049
imp 22043 22050
imp 19409 2542
imp 19439 2632
imp 22053 89
imp 22054 89
imp 19415 22055
imp 22056 89
imp 22057 89
all 22058
imp 22059 89
imp 22060 89
all 22061
imp 22062 89
imp 22063 89
all 22064
imp 22065 89
imp 22066 89
all 22067
imp 22068 89
imp 19414 22069
imp 22070 89
imp 22052 22071
imp 22072 89
= 10019 761
imp 18736 21758
imp 1538 22075
imp 21757 22076
imp 22074 22077
imp 22073 22078
all 22079
imp 19467 8666
imp 19497 8676
imp 22082 89
imp 22083 89
imp 19473 22084
imp 22085 89
imp 22086 89
all 22087
imp 22088 89
imp 22089 89
all 22090
imp 22091 89
imp 22092 89
all 22093
imp 22094 89
imp 22095 89
all 22096
imp 22097 89
imp 19472 22098
imp 22099 89
imp 22081 22100
imp 22101 89
imp 17855 2046
imp 16789 22103
imp 20430 22104
imp 10027 22105
imp 22102 22106
all 22107
all 22108
imp 19557 18585
imp 5901 18659
imp 22111 89
imp 22112 89
imp 19587 22113
imp 22114 89
imp 22115 89
imp 19563 22116
imp 22117 89
imp 22118 89
all 22119
imp 22120 89
imp 22121 89
all 22122
imp 22123 89
imp 22124 89
all 22125
imp 22126 89
imp 22127 89
all 22128
imp 22129 89
imp 19562 22130
imp 22131 89
imp 22110 22132
imp 22133 89
imp 999 2846
imp 1184 22135
imp 1147 22136
imp 1110 22137
imp 22134 22138
all 22139
all 22140
all 22141
imp 19648 1102
imp 8920 1190
imp 22144 89
imp 22145 89
imp 19688 22146
imp 22147 89
imp 22148 89
imp 19654 22149
imp 22150 89
imp 22151 89
all 22152
imp 22153 89
imp 22154 89
all 22155
imp 22156 89
imp 22157 89
all 22158
imp 22159 89
imp 22160 89
all 22161
imp 22162 89
imp 19653 22163
imp 22164 89
imp 22143 22165
imp 22166 89
imp 2730 1443
imp 19738 22168
imp 22022 22169
imp 22167 22170
all 22171
all 22172
all 22173
all 22174
imp 19439 1444
imp 21920 22176
imp 21951 22177
all 22178
all 22179
all 22180
all 22181
all 22182
spec 1453 583 3030
spec 22183 435 22184
spec 22175 112 22185
spec 22142 127 22186
spec 22109 17 22187
spec 22080 5 22188
spec 22051 1 22189
mp 22012 22190 3030
mp 21987 22191 3030
mp 1070 22192 3030
mp 1094 22193 3030
mp 17884 22194 3030
* 1 13887
* 69 127
= 1 22197
= 22197 1
spec 3193 112 3195
= 22197 2471
refl 21986
law 22202
subst 22201 59 64 3202 22203
subst 22199 21666 22196 22200 22204
subst 22198 21986 22196 22205 22203
subst 21985 22196 21986 22206 22200
subst 21985 21986 17 22195 22207
mp 21667 21983 22208
mp 21665 3030 22209
intro 22210
gen 22211
mp 21568 21569 22212
intro 22213
dne 22214
mp 21631 3030 22215
intro 22216
gen 22217
mp 21568 21569 22218
intro 22219
dne 22220
mp 21600 3030 22221
intro 22222
gen 22223
mp 21568 21569 22224
intro 22225
dne 22226
intro 22227
intro 22228
gen 22229
gen 22230
gen 22231
gen 22232
mp 2121 21566 22233
intro 22234
= 20491 634
imp 22236 89
all 22237
imp 22238 89
imp 22239 2762
= 902 844
imp 22241 89
all 22242
imp 22243 89
= 16823 1043
imp 16848 2850
imp 22246 89
imp 22247 89
imp 20525 22248
imp 22249 89
imp 22250 89
imp 22245 22251
imp 22252 89
imp 22253 89
all 22254
imp 22255 89
imp 22256 89
all 22257
imp 22258 89
imp 22259 89
all 22260
imp 22261 89
imp 22262 89
all 22263
imp 22264 89
imp 22244 22265
imp 22266 89
imp 22240 22267
imp 22268 89
imp 22239 191
imp 20525 16851
imp 22271 89
imp 22272 89
imp 22245 22273
imp 22274 89
imp 22275 89
all 22276
imp 22277 89
imp 22278 89
all 22279
imp 22280 89
imp 22281 89
all 22282
imp 22283 89
imp 22284 89
all 22285
imp 22286 89
imp 22244 22287
imp 22288 89
imp 22270 22289
imp 22290 89
= 112 1
imp 22291 22292
imp 22269 22293
s 938
+ 22295 1
= 22296 844
imp 22297 89
all 22298
imp 22299 89
imp 22300 1461
= 16953 938
imp 22302 89
all 22303
imp 22304 89
= 16958 1511
= 902 2937
imp 22307 89
all 22308
imp 22309 89
+ 2942 435
= 17 22311
imp 22312 89
all 22313
imp 22314 89
imp 22315 89
imp 22310 22316
imp 22317 89
imp 22318 89
imp 2934 22319
imp 22320 89
imp 22321 89
imp 247 22322
imp 22323 89
imp 22324 89
all 22325
imp 22326 89
imp 22327 89
all 22328
imp 22329 89
imp 22330 17606
imp 22331 89
imp 22332 89
imp 22306 22333
imp 22334 89
imp 22335 89
all 22336
imp 22337 89
imp 22338 89
all 22339
imp 22340 89
imp 22341 89
all 22342
imp 22343 89
imp 22344 89
all 22345
imp 22346 89
imp 22305 22347
imp 22348 89
imp 22301 22349
imp 22350 89
imp 22300 191
imp 22330 17032
imp 22353 89
imp 22354 89
imp 22306 22355
imp 22356 89
imp 22357 89
all 22358
imp 22359 89
imp 22360 89
all 22361
imp 22362 89
imp 22363 89
all 22364
imp 22365 89
imp 22366 89
all 22367
imp 22368 89
imp 22305 22369
imp 22370 89
imp 22352 22371
imp 22372 89
imp 22373 104
imp 22351 22374
all 22375
+ 2992 1
= 22377 112
imp 22378 89
all 22379
imp 22380 89
imp 22381 1461
= 113 903
imp 22383 89
all 22384
imp 22385 89
= 1771 1476
imp 18874 1823
imp 22388 89
imp 22389 89
imp 22387 22390
imp 22391 89
imp 22392 89
all 22393
imp 22394 89
imp 22395 89
all 22396
imp 22397 89
imp 22398 89
all 22399
imp 22400 89
imp 22401 89
all 22402
imp 22403 89
imp 22386 22404
imp 22405 89
imp 22382 22406
imp 22407 89
imp 22381 191
imp 18874 1848
imp 22410 89
imp 22411 89
imp 22387 22412
imp 22413 89
imp 22414 89
all 22415
imp 22416 89
imp 22417 89
all 22418
imp 22419 89
imp 22420 89
all 22421
imp 22422 89
imp 22423 89
all 22424
imp 22425 89
imp 22386 22426
imp 22427 89
imp 22409 22428
imp 22429 89
imp 22430 104
imp 22408 22431
all 22432
all 22433
spec 1874 632 3030
spec 22434 369 22435
spec 22376 17 22436
spec 22294 8 22437
mp 2074 22438 3030
= 16953 435
imp 22440 89
all 22441
imp 22442 89
imp 22443 2043
= 8996 583
imp 22445 89
all 22446
imp 22447 89
= 16730 794
imp 20430 16792
imp 22450 89
imp 22451 89
imp 22449 22452
imp 22453 89
imp 22454 89
all 22455
imp 22456 89
imp 22457 89
all 22458
imp 22459 89
imp 22460 89
all 22461
imp 22462 89
imp 22463 89
all 22464
imp 22465 89
imp 22448 22466
imp 22467 89
imp 22444 22468
imp 22469 89
= 16953 634
imp 22471 89
all 22472
imp 22473 89
imp 22474 191
= 902 583
imp 22476 89
all 22477
imp 22478 89
= 16823 794
imp 20430 16851
imp 22481 89
imp 22482 89
imp 22480 22483
imp 22484 89
imp 22485 89
all 22486
imp 22487 89
imp 22488 89
all 22489
imp 22490 89
imp 22491 89
all 22492
imp 22493 89
imp 22494 89
all 22495
imp 22496 89
imp 22479 22497
imp 22498 89
imp 22475 22499
imp 22500 89
= 25 0
imp 22239 22502
+ 583 127
* 59 22504
= 22505 17
imp 22506 89
imp 999 22507
imp 22508 89
imp 22509 89
imp 16848 22510
imp 22511 89
imp 22512 89
imp 20525 22513
imp 22514 89
imp 22515 89
imp 22245 22516
imp 22517 89
imp 22518 89
all 22519
imp 22520 89
imp 22521 89
all 22522
imp 22523 89
imp 22524 89
all 22525
imp 22526 89
imp 22527 89
all 22528
imp 22529 89
imp 22244 22530
imp 22531 89
imp 22503 22532
imp 22533 89
imp 22501 22534
imp 22470 22535
imp 1101 1461
imp 1147 16924
imp 22538 89
imp 22539 89
imp 1110 22540
imp 22541 89
imp 22542 89
all 22543
imp 22544 89
imp 22545 89
all 22546
imp 22547 89
imp 22548 89
all 22549
imp 22550 89
imp 22551 89
all 22552
imp 22553 89
imp 1108 22554
imp 22555 89
imp 22537 22556
imp 22557 89
= 1097 844
imp 22559 89
all 22560
imp 22561 89
imp 22562 191
= 16953 590
imp 22564 89
all 22565
imp 22566 89
= 16958 894
imp 1147 17032
imp 22569 89
imp 22570 89
imp 22568 22571
imp 22572 89
imp 22573 89
all 22574
imp 22575 89
imp 22576 89
all 22577
imp 22578 89
imp 22579 89
all 22580
imp 22581 89
imp 22582 89
all 22583
imp 22584 89
imp 22567 22585
imp 22586 89
imp 22563 22587
imp 22588 89
imp 22300 216
imp 17029 1692
imp 22591 89
imp 22592 89
imp 22330 22593
imp 22594 89
imp 22595 89
imp 22306 22596
imp 22597 89
imp 22598 89
all 22599
imp 22600 89
imp 22601 89
all 22602
imp 22603 89
imp 22604 89
all 22605
imp 22606 89
imp 22607 89
all 22608
imp 22609 89
imp 22305 22610
imp 22611 89
imp 22590 22612
imp 22613 89
imp 22589 22614
imp 22558 22615
all 22616
= 2764 112
imp 22618 89
all 22619
imp 22620 89
imp 22621 1461
= 113 761
imp 22623 89
all 22624
imp 22625 89
= 1771 1035
imp 19738 1823
imp 22628 89
imp 22629 89
imp 22627 22630
imp 22631 89
imp 22632 89
all 22633
imp 22634 89
imp 22635 89
all 22636
imp 22637 89
imp 22638 89
all 22639
imp 22640 89
imp 22641 89
all 22642
imp 22643 89
imp 22626 22644
imp 22645 89
imp 22622 22646
imp 22647 89
= 2764 369
imp 22649 89
all 22650
imp 22651 89
imp 22652 191
= 736 761
imp 22654 89
all 22655
imp 22656 89
= 1912 1035
imp 19738 1951
imp 22659 89
imp 22660 89
imp 22658 22661
imp 22662 89
imp 22663 89
all 22664
imp 22665 89
imp 22666 89
all 22667
imp 22668 89
imp 22669 89
all 22670
imp 22671 89
imp 22672 89
all 22673
imp 22674 89
imp 22657 22675
imp 22676 89
imp 22653 22677
imp 22678 89
= 22377 369
imp 22680 89
all 22681
imp 22682 89
imp 22683 216
= 736 903
imp 22685 89
all 22686
imp 22687 89
= 1912 1476
imp 18874 2010
imp 22690 89
imp 22691 89
imp 22689 22692
imp 22693 89
imp 22694 89
all 22695
imp 22696 89
imp 22697 89
all 22698
imp 22699 89
imp 22700 89
all 22701
imp 22702 89
imp 22703 89
all 22704
imp 22705 89
imp 22688 22706
imp 22707 89
imp 22684 22708
imp 22709 89
imp 22679 22710
imp 22648 22711
all 22712
all 22713
spec 2036 127 3030
spec 22714 112 22715
spec 22617 5 22716
spec 22536 1 22717
mp 1568 22718 3030
mp 1642 22719 3030
mp 1716 22439 22720
intro 22721
intro 22722
intro 22723
gen 22724
gen 22725
gen 22726
gen 22727
gen 22728
mp 2083 22235 22729
intro 22730
s 369
+ 22732 1
= 22733 17
imp 22734 89
all 22735
imp 22736 89
imp 22737 191
= 25 369
imp 22739 89
all 22740
imp 22741 89
= 1033 844
= 902 1923
imp 22744 89
all 22745
imp 22746 89
+ 1928 435
= 17 22748
imp 22749 89
all 22750
imp 22751 89
imp 22752 89
imp 22747 22753
imp 22754 89
imp 22755 89
imp 1920 22756
imp 22757 89
imp 22758 89
imp 247 22759
imp 22760 89
imp 22761 89
all 22762
imp 22763 89
imp 22764 89
all 22765
imp 22766 89
imp 22767 1735
imp 22768 89
imp 22769 89
imp 22743 22770
imp 22771 89
imp 22772 89
all 22773
imp 22774 89
imp 22775 89
all 22776
imp 22777 89
imp 22778 89
all 22779
imp 22780 89
imp 22781 89
all 22782
imp 22783 89
imp 22742 22784
imp 22785 89
imp 22738 22786
imp 22787 89
imp 22788 89
all 22789
imp 22790 89
all 22791
imp 2041 22792
all 22793
imp 311 191
imp 22502 89
all 22796
imp 22797 89
= 1033 0
= 902 234
imp 22800 89
all 22801
imp 22802 89
+ 239 435
= 17 22804
imp 22805 89
all 22806
imp 22807 89
imp 22808 89
imp 22803 22809
imp 22810 89
imp 22811 89
imp 289 22812
imp 22813 89
imp 22814 89
imp 247 22815
imp 22816 89
imp 22817 89
all 22818
imp 22819 89
imp 22820 89
all 22821
imp 22822 89
imp 22823 1735
imp 22824 89
imp 22825 89
imp 22799 22826
imp 22827 89
imp 22828 89
all 22829
imp 22830 89
imp 22831 89
all 22832
imp 22833 89
imp 22834 89
all 22835
imp 22836 89
imp 22837 89
all 22838
imp 22839 89
imp 22798 22840
imp 22841 89
imp 22795 22842
imp 22843 89
imp 22844 89
all 22845
imp 22846 89
all 22847
ind 2041
imp 315 890
imp 216 89
all 22851
imp 22852 89
= 892 0
imp 22823 1008
imp 22855 89
imp 22856 89
imp 22854 22857
imp 22858 89
imp 22859 89
all 22860
imp 22861 89
imp 22862 89
all 22863
imp 22864 89
imp 22865 89
all 22866
imp 22867 89
imp 22868 89
all 22869
imp 22870 89
imp 22853 22871
imp 22872 89
imp 22850 22873
imp 22874 89
spec 22845 0 3030
imp 315 22875
spec 1031 0 3030
spec 22877 1 22878
imp 4369 315
imp 97 22880
spec 210 0 3030
spec 22881 1 22882
spec 97 1 3030
mp 97 22883 22884
refl 0
law 22886
subst 191 0 1 3030 22887
mp 191 3030 22888
intro 22889
mp 4369 22885 22890
mp 315 22879 22891
mp 22875 22876 22892
intro 22893
mp 22847 3030 22894
intro 22895
imp 315 1231
imp 22823 1880
imp 22898 89
imp 22899 89
imp 22854 22900
imp 22901 89
imp 22902 89
all 22903
imp 22904 89
imp 22905 89
all 22906
imp 22907 89
imp 22908 89
all 22909
imp 22910 89
imp 22911 89
all 22912
imp 22913 89
imp 22853 22914
imp 22915 89
imp 22897 22916
imp 22917 89
spec 22845 51 3030
subst 20465 1 0 3030 20564
spec 1312 0 3030
subst 22918 0 1 22920 22921
mp 22918 22919 22922
intro 22923
mp 22847 3030 22924
intro 22925
mp 192 22896 22926
intro 22927
dne 22928
gen 22929
mp 22848 22849 22930
spec 198 1 3030
mp 192 22932 3030
= 1973 112
imp 22934 89
all 22935
imp 22936 89
imp 22937 191
= 113 632
imp 22939 89
all 22940
imp 22941 89
= 1771 938
imp 2007 1848
imp 22944 89
imp 22945 89
imp 22943 22946
imp 22947 89
imp 22948 89
all 22949
imp 22950 89
imp 22951 89
all 22952
imp 22953 89
imp 22954 89
all 22955
imp 22956 89
imp 22957 89
all 22958
imp 22959 89
imp 22942 22960
imp 22961 89
imp 22938 22962
imp 22963 89
imp 22964 89
all 22965
imp 22966 89
imp 2115 89
all 22968
= 902 17
imp 22970 89
all 22971
imp 22972 89
imp 22973 191
= 25 435
imp 22975 89
all 22976
imp 22977 89
= 1033 761
imp 1503 1735
imp 22980 89
imp 22981 89
imp 22979 22982
imp 22983 89
imp 22984 89
all 22985
imp 22986 89
imp 22987 89
all 22988
imp 22989 89
imp 22990 89
all 22991
imp 22992 89
imp 22993 89
all 22994
imp 22995 89
imp 22978 22996
imp 22997 89
imp 22974 22998
imp 22999 89
imp 23000 89
all 23001
imp 23002 89
spec 23003 1 3030
= 1644 127
imp 23005 89
all 23006
imp 23007 89
imp 23008 191
= 128 634
imp 23010 89
all 23011
imp 23012 89
= 1467 903
imp 1685 20373
imp 23015 89
imp 23016 89
imp 23014 23017
imp 23018 89
imp 23019 89
all 23020
imp 23021 89
imp 23022 89
all 23023
imp 23024 89
imp 23025 89
all 23026
imp 23027 89
imp 23028 89
all 23029
imp 23030 89
imp 23013 23031
imp 23032 89
imp 23009 23033
imp 23034 89
imp 23035 89
all 23036
imp 23037 89
= 902 369
imp 23039 89
all 23040
imp 23041 89
imp 23042 191
= 736 435
imp 23044 89
all 23045
imp 23046 89
= 1912 761
imp 1503 1951
imp 23049 89
imp 23050 89
imp 23048 23051
imp 23052 89
imp 23053 89
all 23054
imp 23055 89
imp 23056 89
all 23057
imp 23058 89
imp 23059 89
all 23060
imp 23061 89
imp 23062 89
all 23063
imp 23064 89
imp 23047 23065
imp 23066 89
imp 23043 23067
imp 23068 89
imp 23069 89
all 23070
imp 20451 89
all 23072
imp 23073 89
spec 23074 6 3030
= 20491 435
imp 23076 89
all 23077
imp 23078 89
imp 23079 191
= 8996 844
imp 23081 89
all 23082
imp 23083 89
= 16730 1043
imp 16789 1618
imp 23086 89
imp 23087 89
imp 20525 23088
imp 23089 89
imp 23090 89
imp 23085 23091
imp 23092 89
imp 23093 89
all 23094
imp 23095 89
imp 23096 89
all 23097
imp 23098 89
imp 23099 89
all 23100
imp 23101 89
imp 23102 89
all 23103
imp 23104 89
imp 23084 23105
imp 23106 89
imp 23080 23107
imp 23108 89
imp 23109 89
all 23110
imp 23111 89
imp 23008 216
imp 1538 1692
imp 23114 89
imp 23115 89
imp 1685 23116
imp 23117 89
imp 23118 89
imp 23014 23119
imp 23120 89
imp 23121 89
all 23122
imp 23123 89
imp 23124 89
all 23125
imp 23126 89
imp 23127 89
all 23128
imp 23129 89
imp 23130 89
all 23131
imp 23132 89
imp 23013 23133
imp 23134 89
imp 23113 23135
imp 23136 89
spec 23110 8 3030
= 20491 5
imp 23139 89
all 23140
imp 23141 89
= 18 0
imp 23142 23143
= 8 844
imp 23145 89
all 23146
imp 23147 89
= 892 1043
* 59 21970
= 23150 17
imp 23151 89
imp 999 23152
imp 23153 89
imp 23154 89
imp 965 23155
imp 23156 89
imp 23157 89
imp 20525 23158
imp 23159 89
imp 23160 89
imp 23149 23161
imp 23162 89
imp 23163 89
all 23164
imp 23165 89
imp 23166 89
all 23167
imp 23168 89
imp 23169 89
all 23170
imp 23171 89
imp 23172 89
all 23173
imp 23174 89
imp 23148 23175
imp 23176 89
imp 23144 23177
imp 23178 89
subst 7782 112 168 3030 9055
= 16953 632
imp 23181 89
all 23182
imp 23183 89
imp 23184 191
= 633 583
imp 23186 89
all 23187
imp 23188 89
= 1578 794
imp 20430 1621
imp 23191 89
imp 23192 89
imp 23190 23193
imp 23194 89
imp 23195 89
all 23196
imp 23197 89
imp 23198 89
all 23199
imp 23200 89
imp 23201 89
all 23202
imp 23203 89
imp 23204 89
all 23205
imp 23206 89
imp 23189 23207
imp 23208 89
imp 23185 23209
imp 23210 89
= 20491 632
imp 23212 89
all 23213
imp 23214 89
imp 23215 22502
= 633 844
imp 23217 89
all 23218
imp 23219 89
= 1578 1043
imp 1614 22510
imp 23222 89
imp 23223 89
imp 20525 23224
imp 23225 89
imp 23226 89
imp 23221 23227
imp 23228 89
imp 23229 89
all 23230
imp 23231 89
imp 23232 89
all 23233
imp 23234 89
imp 23235 89
all 23236
imp 23237 89
imp 23238 89
all 23239
imp 23240 89
imp 23220 23241
imp 23242 89
imp 23216 23243
imp 23244 89
imp 23211 23245
imp 21631 23246
imp 21635 1461
imp 1147 20919
imp 23249 89
imp 23250 89
imp 21641 23251
imp 23252 89
imp 23253 89
all 23254
imp 23255 89
imp 23256 89
all 23257
imp 23258 89
imp 23259 89
all 23260
imp 23261 89
imp 23262 89
all 23263
imp 23264 89
imp 21640 23265
imp 23266 89
imp 23248 23267
imp 23268 89
= 1097 634
imp 23270 89
all 23271
imp 23272 89
imp 23273 191
= 902 590
imp 23275 89
all 23276
imp 23277 89
= 16823 894
imp 1147 16851
imp 23280 89
imp 23281 89
imp 23279 23282
imp 23283 89
imp 23284 89
all 23285
imp 23286 89
imp 23287 89
all 23288
imp 23289 89
imp 23290 89
all 23291
imp 23292 89
imp 23293 89
all 23294
imp 23295 89
imp 23278 23296
imp 23297 89
imp 23274 23298
imp 23299 89
= 22296 634
imp 23301 89
all 23302
imp 23303 89
imp 23304 216
= 902 938
imp 23306 89
all 23307
imp 23308 89
= 16823 1511
imp 16848 1692
imp 23311 89
imp 23312 89
imp 22330 23313
imp 23314 89
imp 23315 89
imp 23310 23316
imp 23317 89
imp 23318 89
all 23319
imp 23320 89
imp 23321 89
all 23322
imp 23323 89
imp 23324 89
all 23325
imp 23326 89
imp 23327 89
all 23328
imp 23329 89
imp 23309 23330
imp 23331 89
imp 23305 23332
imp 23333 89
imp 23300 23334
imp 23269 23335
all 23336
spec 22714 17 22715
spec 23337 5 23338
spec 23247 1 23339
mp 21600 23340 3030
mp 23069 23341 3030
subst 23179 168 112 23180 23342
mp 23137 23138 23343
intro 23344
mp 23112 3030 23345
intro 23346
gen 23347
mp 23071 23075 23348
intro 23349
dne 23350
mp 23038 3030 23351
intro 23352
gen 23353
mp 22969 23004 23354
intro 23355
dne 23356
mp 22967 3030 23357
intro 23358
gen 23359
mp 196 22933 23360
intro 23361
dne 23362
mp 22791 3030 23363
intro 23364
+ 270 1
= 23366 5
imp 23367 89
all 23368
imp 23369 89
imp 23370 1231
= 8 168
imp 23372 89
all 23373
imp 23374 89
= 892 634
= 169 1511
imp 23377 89
all 23378
imp 23379 89
imp 23380 286
all 23381
all 23382
* 2992 5
s 23384
= 902 23385
imp 23386 89
all 23387
imp 23388 89
* 1 23385
+ 23390 435
= 17 23391
imp 23392 89
all 23393
imp 23394 89
imp 23395 89
imp 23389 23396
imp 23397 89
imp 23398 89
imp 23383 23399
imp 23400 89
imp 23401 89
imp 247 23402
imp 23403 89
imp 23404 89
all 23405
imp 23406 89
imp 23407 89
all 23408
imp 23409 89
imp 23410 1880
imp 23411 89
imp 23412 89
imp 23376 23413
imp 23414 89
imp 23415 89
all 23416
imp 23417 89
imp 23418 89
all 23419
imp 23420 89
imp 23421 89
all 23422
imp 23423 89
imp 23424 89
all 23425
imp 23426 89
imp 23375 23427
imp 23428 89
imp 23371 23429
imp 23430 89
spec 22789 51 3030
= 22733 5
imp 23433 89
all 23434
imp 23435 89
imp 23436 1231
= 8 369
imp 23438 89
all 23439
imp 23440 89
= 892 844
imp 22767 1880
imp 23443 89
imp 23444 89
imp 23442 23445
imp 23446 89
imp 23447 89
all 23448
imp 23449 89
imp 23450 89
all 23451
imp 23452 89
imp 23453 89
all 23454
imp 23455 89
imp 23456 89
all 23457
imp 23458 89
imp 23441 23459
imp 23460 89
imp 23437 23461
imp 23462 89
spec 1312 6 3030
subst 23463 0 1 22920 23464
mp 23431 23432 23465
intro 23466
mp 22791 3030 23467
intro 23468
mp 192 23365 23469
intro 23470
dne 23471
gen 23472
intro 23473
gen 23474
mp 22794 22931 23475
mp 2042 22731 23476
intro 23477
= 112 17
imp 23479 89
= 17 112
imp 23481 89
imp 22292 89
= 633 5
imp 23484 89
all 23485
imp 23486 89
imp 23483 23487
imp 706 23488
spec 210 17 3030
spec 23489 112 23490
mp 1770 23491 17773
subst 4356 17 112 3030 6092
mp 23479 3030 23493
intro 23494
mp 23482 23492 23495
imp 1648 23143
imp 1614 23155
imp 23498 89
imp 23499 89
imp 1685 23500
imp 23501 89
imp 23502 89
imp 1650 23503
imp 23504 89
imp 23505 89
all 23506
imp 23507 89
imp 23508 89
all 23509
imp 23510 89
imp 23511 89
all 23512
imp 23513 89
imp 23514 89
all 23515
imp 23516 89
imp 638 23517
imp 23518 89
imp 23497 23519
imp 23520 89
imp 1572 1461
imp 1503 20775
imp 23523 89
imp 23524 89
imp 1579 23525
imp 23526 89
imp 23527 89
all 23528
imp 23529 89
imp 23530 89
all 23531
imp 23532 89
imp 23533 89
all 23534
imp 23535 89
imp 23536 89
all 23537
imp 23538 89
imp 1577 23539
imp 23540 89
imp 23522 23541
imp 23542 89
imp 1460 2043
imp 1503 20809
imp 23545 89
imp 23546 89
imp 1468 23547
imp 23548 89
imp 23549 89
all 23550
imp 23551 89
imp 23552 89
all 23553
imp 23554 89
imp 23555 89
all 23556
imp 23557 89
imp 23558 89
all 23559
imp 23560 89
imp 1466 23561
imp 23562 89
imp 23544 23563
imp 23564 89
= 21468 435
imp 22443 2762
imp 20430 21644
imp 23568 89
imp 23569 89
imp 22449 23570
imp 23571 89
imp 23572 89
all 23573
imp 23574 89
imp 23575 89
all 23576
imp 23577 89
imp 23578 89
all 23579
imp 23580 89
imp 23581 89
all 23582
imp 23583 89
imp 22448 23584
imp 23585 89
imp 23567 23586
imp 23587 89
= 113 0
imp 22239 23589
* 59 19188
= 23591 17
imp 23592 89
imp 999 23593
imp 23594 89
imp 23595 89
imp 16848 23596
imp 23597 89
imp 23598 89
imp 20525 23599
imp 23600 89
imp 23601 89
imp 22245 23602
imp 23603 89
imp 23604 89
all 23605
imp 23606 89
imp 23607 89
all 23608
imp 23609 89
imp 23610 89
all 23611
imp 23612 89
imp 23613 89
all 23614
imp 23615 89
imp 22244 23616
imp 23617 89
imp 23590 23618
imp 23619 89
imp 22501 23620
imp 23588 23621
imp 23566 23622
+ 634 17
= 23624 583
imp 23625 22616
all 23626
+ 844 17
= 23628 590
imp 22016 1461
imp 2730 1544
imp 23631 89
imp 23632 89
imp 19738 23633
imp 23634 89
imp 23635 89
imp 22022 23636
imp 23637 89
imp 23638 89
all 23639
imp 23640 89
imp 23641 89
all 23642
imp 23643 89
imp 23644 89
all 23645
imp 23646 89
imp 23647 89
all 23648
imp 23649 89
imp 22021 23650
imp 23651 89
imp 23630 23652
imp 23653 89
= 2764 938
imp 23655 89
all 23656
imp 23657 89
imp 23658 191
= 1097 761
imp 23660 89
all 23661
imp 23662 89
= 2887 1035
imp 2962 1618
imp 23665 89
imp 23666 89
imp 19738 23667
imp 23668 89
imp 23669 89
imp 23664 23670
imp 23671 89
imp 23672 89
all 23673
imp 23674 89
imp 23675 89
all 23676
imp 23677 89
imp 23678 89
all 23679
imp 23680 89
imp 23681 89
all 23682
imp 23683 89
imp 23663 23684
imp 23685 89
imp 23659 23686
imp 23687 89
= 22377 938
imp 23689 89
all 23690
imp 23691 89
imp 23692 216
= 1097 903
imp 23694 89
all 23695
imp 23696 89
= 2887 1476
imp 2962 1692
imp 23699 89
imp 23700 89
imp 18874 23701
imp 23702 89
imp 23703 89
imp 23698 23704
imp 23705 89
imp 23706 89
all 23707
imp 23708 89
imp 23709 89
all 23710
imp 23711 89
imp 23712 89
all 23713
imp 23714 89
imp 23715 89
all 23716
imp 23717 89
imp 23697 23718
imp 23719 89
imp 23693 23720
imp 23721 89
imp 23688 23722
imp 23654 23723
imp 23629 23724
all 23725
all 23726
= 1455 761
= 18452 127
imp 23729 89
all 23730
imp 23731 89
imp 23732 1461
= 128 794
imp 23734 89
all 23735
imp 23736 89
= 1467 1156
imp 19439 1547
imp 23739 89
imp 23740 89
imp 23738 23741
imp 23742 89
imp 23743 89
all 23744
imp 23745 89
imp 23746 89
all 23747
imp 23748 89
imp 23749 89
all 23750
imp 23751 89
imp 23752 89
all 23753
imp 23754 89
imp 23737 23755
imp 23756 89
imp 23733 23757
imp 23758 89
= 18452 632
imp 23760 89
all 23761
imp 23762 89
imp 23763 191
= 633 794
imp 23765 89
all 23766
imp 23767 89
= 1578 1156
imp 19439 1621
imp 23770 89
imp 23771 89
imp 23769 23772
imp 23773 89
imp 23774 89
all 23775
imp 23776 89
imp 23777 89
all 23778
imp 23779 89
imp 23780 89
all 23781
imp 23782 89
imp 23783 89
all 23784
imp 23785 89
imp 23768 23786
imp 23787 89
imp 23764 23788
imp 23789 89
= 18376 632
imp 23791 89
all 23792
imp 23793 89
imp 23794 216
= 633 1043
imp 23796 89
all 23797
imp 23798 89
= 1578 1157
imp 18421 1695
imp 23801 89
imp 23802 89
imp 23800 23803
imp 23804 89
imp 23805 89
all 23806
imp 23807 89
imp 23808 89
all 23809
imp 23810 89
imp 23811 89
all 23812
imp 23813 89
imp 23814 89
all 23815
imp 23816 89
imp 23799 23817
imp 23818 89
imp 23795 23819
imp 23820 89
imp 23790 23821
imp 23759 23822
imp 23728 23823
all 23824
all 23825
all 23826
spec 1723 127 3030
spec 23827 112 23828
spec 23727 1 23829
spec 23627 17 23830
spec 23623 5 23831
mp 1908 23832 3030
mp 23565 23833 3030
mp 23543 23834 3030
mp 23521 3030 23835
intro 23836
gen 23837
mp 1910 23496 23838
intro 23839
dne 23840
mp 2031 3030 23841
intro 23842
= 1 18
= 13 51
= 736 112
imp 23846 89
all 23847
imp 23848 89
imp 23849 1231
= 113 112
imp 23851 89
all 23852
imp 23853 89
= 1771 583
imp 1820 1288
imp 23856 89
imp 23857 89
imp 1070 23858
imp 23859 89
imp 23860 89
imp 23855 23861
imp 23862 89
imp 23863 89
all 23864
imp 23865 89
imp 23866 89
all 23867
imp 23868 89
imp 23869 89
all 23870
imp 23871 89
imp 23872 89
all 23873
imp 23874 89
imp 23854 23875
imp 23876 89
imp 23850 23877
imp 23878 89
imp 23849 1461
imp 1070 1823
imp 23881 89
imp 23882 89
imp 23855 23883
imp 23884 89
imp 23885 89
all 23886
imp 23887 89
imp 23888 89
all 23889
imp 23890 89
imp 23891 89
all 23892
imp 23893 89
imp 23894 89
all 23895
imp 23896 89
imp 23854 23897
imp 23898 89
imp 23880 23899
imp 23900 89
= 633 127
imp 23902 89
all 23903
imp 23904 89
imp 23905 2043
= 128 127
imp 23907 89
all 23908
imp 23909 89
= 1467 590
imp 1796 20809
imp 23912 89
imp 23913 89
imp 23911 23914
imp 23915 89
imp 23916 89
all 23917
imp 23918 89
imp 23919 89
all 23920
imp 23921 89
imp 23922 89
all 23923
imp 23924 89
imp 23925 89
all 23926
imp 23927 89
imp 23910 23928
imp 23929 89
imp 23906 23930
imp 23931 89
imp 23905 191
imp 1796 20373
imp 23934 89
imp 23935 89
imp 23911 23936
imp 23937 89
imp 23938 89
all 23939
imp 23940 89
imp 23941 89
all 23942
imp 23943 89
imp 23944 89
all 23945
imp 23946 89
imp 23947 89
all 23948
imp 23949 89
imp 23910 23950
imp 23951 89
imp 23933 23952
imp 23953 89
= 17 1
imp 23954 23955
imp 23932 23956
= 902 435
imp 23958 89
all 23959
imp 23960 89
imp 23961 1461
= 8996 435
imp 23963 89
all 23964
imp 23965 89
= 16730 761
imp 1503 20919
imp 23968 89
imp 23969 89
imp 23967 23970
imp 23971 89
imp 23972 89
all 23973
imp 23974 89
imp 23975 89
all 23976
imp 23977 89
imp 23978 89
all 23979
imp 23980 89
imp 23981 89
all 23982
imp 23983 89
imp 23966 23984
imp 23985 89
imp 23962 23986
imp 23987 89
imp 23961 191
imp 1503 23088
imp 23990 89
imp 23991 89
imp 23967 23992
imp 23993 89
imp 23994 89
all 23995
imp 23996 89
imp 23997 89
all 23998
imp 23999 89
imp 24000 89
all 24001
imp 24002 89
imp 24003 89
all 24004
imp 24005 89
imp 23966 24006
imp 24007 89
imp 23989 24008
imp 24009 89
imp 24010 104
imp 23988 24011
all 24012
= 16953 112
imp 24014 89
all 24015
imp 24016 89
imp 24017 1461
= 113 583
imp 24019 89
all 24020
imp 24021 89
= 1771 794
imp 20430 1823
imp 24024 89
imp 24025 89
imp 24023 24026
imp 24027 89
imp 24028 89
all 24029
imp 24030 89
imp 24031 89
all 24032
imp 24033 89
imp 24034 89
all 24035
imp 24036 89
imp 24037 89
all 24038
imp 24039 89
imp 24022 24040
imp 24041 89
imp 24018 24042
imp 24043 89
imp 24017 191
imp 20430 1848
imp 24046 89
imp 24047 89
imp 24023 24048
imp 24049 89
imp 24050 89
all 24051
imp 24052 89
imp 24053 89
all 24054
imp 24055 89
imp 24056 89
all 24057
imp 24058 89
imp 24059 89
all 24060
imp 24061 89
imp 24022 24062
imp 24063 89
imp 24045 24064
imp 24065 89
imp 24066 104
imp 24044 24067
all 24068
all 24069
spec 1874 17 3030
spec 24070 17 24071
spec 24013 5 24072
spec 23957 51 24073
= 7 127
imp 24075 89
all 24076
imp 24077 89
imp 24078 2043
= 1467 127
imp 1258 20809
imp 24081 89
imp 24082 89
imp 24080 24083
imp 24084 89
imp 24085 89
all 24086
imp 24087 89
imp 24088 89
all 24089
imp 24090 89
imp 24091 89
all 24092
imp 24093 89
imp 24094 89
all 24095
imp 24096 89
imp 706 24097
imp 24098 89
imp 24079 24099
imp 24100 89
subst 24101 112 17 3030 3030
mp 23901 24074 24102
spec 1901 17 3030
mp 23879 24103 24104
subst 20369 5 51 24105 20461
= 302 51
imp 1642 191
imp 1572 24108
spec 20454 168 20455
spec 24109 1 24110
= 7 632
imp 24112 89
all 24113
imp 24114 89
subst 7782 112 17 3030 9055
spec 92 168 3030
subst 24115 17 112 24116 24117
mp 1906 24111 24118
mp 1972 24119 3030
subst 20465 1 0 24120 20564
subst 24107 0 1 24121 3855
subst 23845 51 5 24106 24122
refl 8
law 24124
subst 23844 8 51 24123 24125
imp 24115 1231
= 1578 127
imp 1614 1288
imp 24129 89
imp 24130 89
imp 1258 24131
imp 24132 89
imp 24133 89
imp 24128 24134
imp 24135 89
imp 24136 89
all 24137
imp 24138 89
imp 24139 89
all 24140
imp 24141 89
imp 24142 89
all 24143
imp 24144 89
imp 24145 89
all 24146
imp 24147 89
imp 23487 24148
imp 24149 89
imp 24127 24150
imp 24151 89
= 369 193
subst 24153 17 112 24116 21231
spec 1901 168 3030
subst 24152 168 369 24154 24155
subst 20487 51 8 24126 24156
mp 2031 3030 24157
intro 24158
mp 23480 23843 24159
intro 24160
dne 24161
mp 2031 3030 24162
intro 24163
= 13 0
= 2 0
= 113 369
imp 24167 89
all 24168
imp 24169 89
imp 706 17764
imp 1460 24171
= 16953 5
imp 24173 89
all 24174
imp 24175 89
imp 108 24176
imp 20400 24177
all 24178
spec 125 369 3030
spec 24179 17 24180
spec 24172 168 24181
mp 1765 24182 3030
spec 102 17 3030
mp 24170 24183 24184
mp 1906 24111 24185
mp 1972 24186 3030
subst 20465 1 0 24187 20564
add0 0
law 24189
subst 24166 0 1 24188 24190
subst 24165 0 5 20462 24191
subst 23844 8 0 24192 24125
= 1644 5
imp 24194 89
all 24195
imp 24196 89
imp 24197 890
= 8 634
imp 24199 89
all 24200
imp 24201 89
= 892 903
imp 1685 1008
imp 24204 89
imp 24205 89
imp 24203 24206
imp 24207 89
imp 24208 89
all 24209
imp 24210 89
imp 24211 89
all 24212
imp 24213 89
imp 24214 89
all 24215
imp 24216 89
imp 24217 89
all 24218
imp 24219 89
imp 24202 24220
imp 24221 89
imp 24198 24222
imp 24223 89
imp 24197 24224
spec 1031 369 3030
spec 24225 168 24226
mp 1977 24227 20560
subst 20487 0 8 24193 24228
mp 2031 3030 24229
intro 24230
mp 17760 24164 24231
intro 24232
dne 24233
intro 24234
intro 24235
gen 24236
gen 24237
gen 24238
gen 24239
mp 2037 23478 24240
intro 24241
spec 888 1 3030
= 169 17
imp 24244 89
all 24245
imp 24246 89
imp 24247 1231
= 25 17
imp 24249 89
all 24250
imp 24251 89
= 1033 435
imp 1094 1288
imp 24254 89
imp 24255 89
imp 930 24256
imp 24257 89
imp 24258 89
imp 24253 24259
imp 24260 89
imp 24261 89
all 24262
imp 24263 89
imp 24264 89
all 24265
imp 24266 89
imp 24267 89
all 24268
imp 24269 89
imp 24270 89
all 24271
imp 24272 89
imp 24252 24273
imp 24274 89
imp 24248 24275
imp 24276 89
* 52 51
= 24278 1
= 3775 5
= 3777 17
= 1283 5
imp 24282 23879
imp 1341 24283
imp 1437 24284
imp 1437 24285
imp 24281 24286
= 17267 112
= 902 974
imp 24289 89
all 24290
imp 24291 89
+ 979 435
= 17 24293
imp 24294 89
all 24295
imp 24296 89
imp 24297 89
imp 24292 24298
imp 24299 89
imp 24300 89
imp 972 24301
imp 24302 89
imp 24303 89
imp 247 24304
imp 24305 89
imp 24306 89
all 24307
imp 24308 89
imp 24309 89
all 24310
imp 24311 89
= 633 974
imp 24313 89
all 24314
imp 24315 89
+ 979 127
= 17 24317
imp 24318 89
all 24319
imp 24320 89
imp 24321 89
imp 24316 24322
imp 24323 89
imp 24324 89
imp 972 24325
imp 24326 89
imp 24327 89
imp 247 24328
imp 24329 89
imp 24330 89
all 24331
imp 24332 89
imp 24333 89
all 24334
imp 24335 89
imp 23905 1231
imp 1538 1288
imp 24338 89
imp 24339 89
imp 1796 24340
imp 24341 89
imp 24342 89
imp 23911 24343
imp 24344 89
imp 24345 89
all 24346
imp 24347 89
imp 24348 89
all 24349
imp 24350 89
imp 24351 89
all 24352
imp 24353 89
imp 24354 89
all 24355
imp 24356 89
imp 23910 24357
imp 24358 89
imp 24337 24359
imp 24360 89
imp 1284 24361
imp 1341 24362
imp 24336 24363
imp 24312 24364
imp 24288 24365
all 24366
= 14349 127
imp 23961 1231
imp 16789 1288
imp 24370 89
imp 24371 89
imp 1503 24372
imp 24373 89
imp 24374 89
imp 23967 24375
imp 24376 89
imp 24377 89
all 24378
imp 24379 89
imp 24380 89
all 24381
imp 24382 89
imp 24383 89
all 24384
imp 24385 89
imp 24386 89
all 24387
imp 24388 89
imp 23966 24389
imp 24390 89
imp 24369 24391
imp 24392 89
imp 1284 24393
imp 1341 24394
imp 965 24395
imp 1258 24396
imp 24368 24397
all 24398
all 24399
= 16953 583
imp 24401 89
all 24402
imp 24403 89
imp 24404 1231
= 1104 583
imp 24406 89
all 24407
imp 24408 89
= 1109 794
imp 1184 1288
imp 24411 89
imp 24412 89
imp 20430 24413
imp 24414 89
imp 24415 89
imp 24410 24416
imp 24417 89
imp 24418 89
all 24419
imp 24420 89
imp 24421 89
all 24422
imp 24423 89
imp 24424 89
all 24425
imp 24426 89
imp 24427 89
all 24428
imp 24429 89
imp 24409 24430
imp 24431 89
imp 24405 24432
imp 24433 89
imp 1284 24434
imp 999 24435
imp 1094 24436
imp 930 24437
imp 24253 24438
all 24439
all 24440
all 24441
= 1097 590
imp 24443 89
all 24444
imp 24445 89
imp 24446 1102
= 2662 590
imp 24448 89
all 24449
imp 24450 89
= 2667 894
imp 1147 2733
imp 24453 89
imp 24454 89
imp 24452 24455
imp 24456 89
imp 24457 89
all 24458
imp 24459 89
imp 24460 89
all 24461
imp 24462 89
imp 24463 89
all 24464
imp 24465 89
imp 24466 89
all 24467
imp 24468 89
imp 24451 24469
imp 24470 89
imp 24447 24471
imp 24472 89
imp 1096 24473
imp 999 24474
imp 1820 24475
imp 1070 24476
imp 23855 24477
all 24478
all 24479
all 24480
all 24481
imp 1096 21727
imp 999 24483
imp 1094 24484
imp 1796 24485
imp 2094 24486
all 24487
all 24488
all 24489
all 24490
all 24491
spec 1225 5 3030
spec 24492 5 24493
spec 24482 51 24494
spec 24442 0 24495
spec 24400 1 24496
spec 24367 1 24497
spec 24287 51 24498
mp 24280 24499 3781
mp 843 24500 3030
mp 843 24501 3030
mp 301 24502 3030
* 3594 51
= 24504 1
= 24504 52
refl 24278
law 24507
subst 24506 52 1 4156 24508
subst 24505 52 1 4156 24509
mp 24279 24503 24510
mp 24277 3030 24511
intro 24512
gen 24513
mp 887 24243 24514
intro 24515
dne 24516
gen 24517
mp 1902 24242 24518
intro 24519
= 127 112
= 435 127
= 583 435
= 7809 4393
* 590 193
= 24525 7809
= 590 583
imp 24526 24527
* 761 193
= 24529 221
= 761 5
imp 24530 24531
all 24532
spec 229 583 3030
spec 24533 435 24534
spec 24528 1 24535
= 6266 6349
* 590 419
= 24538 1
* 435 69
= 127 1
* 69 435
* 419 583
= 24543 1
* 583 419
= 1 24545
= 24545 1
= 24545 6349
refl 24540
law 24549
subst 24548 69 3126 18113 24550
subst 24547 17954 17940 18091 24551
subst 24546 24540 17940 24552 24550
= 24543 6342
refl 24542
law 24555
subst 24554 69 3126 18113 24556
subst 24544 18158 17940 18207 24557
subst 24544 17940 24540 24553 24558
= 1 24543
* 324 583
= 24561 127
imp 17800 24562
imp 19288 24563
imp 19546 24564
imp 19522 24565
imp 22102 24566
= 2845 435
imp 18736 24568
imp 1184 24569
imp 19637 24570
imp 19613 24571
imp 22134 24572
all 24573
imp 19648 18749
imp 8920 18824
imp 24576 89
imp 24577 89
imp 19688 24578
imp 24579 89
imp 24580 89
imp 19654 24581
imp 24582 89
imp 24583 89
all 24584
imp 24585 89
imp 24586 89
all 24587
imp 24588 89
imp 24589 89
all 24590
imp 24591 89
imp 24592 89
all 24593
imp 24594 89
imp 19653 24595
imp 24596 89
imp 24575 24597
imp 24598 89
imp 2730 18875
imp 19738 24600
imp 19714 24601
imp 24599 24602
all 24603
all 24604
imp 19749 18887
imp 19816 18962
imp 24607 89
imp 24608 89
imp 19792 24609
imp 24610 89
imp 24611 89
imp 19758 24612
imp 24613 89
imp 24614 89
all 24615
imp 24616 89
imp 24617 89
all 24618
imp 24619 89
imp 24620 89
all 24621
imp 24622 89
imp 24623 89
all 24624
imp 24625 89
imp 19756 24626
imp 24627 89
imp 24606 24628
imp 24629 89
imp 2623 18987
imp 19439 24631
imp 19415 24632
imp 24630 24633
all 24634
all 24635
all 24636
spec 19957 435 20034
spec 24637 127 24638
spec 24605 112 24639
spec 24574 17 24640
spec 24567 5 24641
mp 22073 24642 3030
mp 19405 24643 3030
mp 19288 24644 3030
mp 1796 24645 3030
mp 965 24646 3030
subst 24560 24542 112 24647 24556
subst 24541 24542 24540 24559 24648
subst 20142 112 24540 24649 20044
= 1 17928
subst 24651 17925 20049 20149 20147
= 24538 6266
* 583 69
refl 24654
law 24655
subst 24653 69 3126 18113 24656
subst 24539 20164 20049 20282 24657
subst 24539 20049 17925 24652 24658
subst 24539 17925 24540 24650 24659
subst 24537 69 193 3030 24660
mp 24524 24536 24661
mp 24523 3030 24662
intro 24663
gen 24664
mp 17818 17897 24665
intro 24666
dne 24667
mp 24522 3030 24668
intro 24669
gen 24670
mp 17811 17812 24671
intro 24672
dne 24673
mp 24521 3030 24674
intro 24675
gen 24676
mp 17802 17803 24677
intro 24678
dne 24679
mp 23479 3030 24680
intro 24681
gen 24682
mp 17802 17803 24683
intro 24684
dne 24685
mp 37 3030 24686
intro 24687
gen 24688
mp 1769 17773 24689
intro 24690
dne 24691
mp 104 3030 24692
intro 24693
spec 20396 1 20456
mp 1765 24695 3030
mp 1869 24696 3030
subst 20465 1 0 24697 20564
subst 23955 0 1 24698 20459
mp 104 3030 24699
intro 24700
mp 17760 24694 24701
intro 24702
dne 24703
intro 24704
intro 24705
gen 24706
gen 24707
gen 24708
gen 24709
mp 1875 24520 24710
intro 24711
mp 1732 3030 3030
intro 24713
intro 24714
mp 1755 3030 24715
intro 24716
dne 24717
mp 1731 24718 3030
intro 24719
intro 24720
gen 24721
gen 24722
gen 24723
mp 1761 24712 24724
intro 24725
imp 1368 315
all 24727
imp 1726 24728
all 24729
imp 1341 315
all 24731
ind 1726
spec 1343 1 3030
mp 1341 24734 3030
subst 20465 1 51 24735 20564
spec 306 0 3030
subst 315 51 1 24736 24737
intro 24738
gen 24739
mp 24732 24733 24740
= 169 938
imp 24742 89
all 24743
imp 24744 89
imp 24745 286
all 24746
all 24747
* 1643 5
s 24749
= 736 24750
imp 24751 89
all 24752
imp 24753 89
* 1 24750
+ 24755 112
= 17 24756
imp 24757 89
all 24758
imp 24759 89
imp 24760 89
imp 24754 24761
imp 24762 89
imp 24763 89
imp 24748 24764
imp 24765 89
imp 24766 89
imp 247 24767
imp 24768 89
imp 24769 89
all 24770
imp 24771 89
imp 24772 89
all 24773
imp 24774 89
= 5 374
imp 24776 89
imp 999 24777
imp 24778 89
imp 24779 89
all 24780
imp 24781 89
imp 24775 24782
spec 1412 5 3030
spec 24783 1 24784
mp 1368 24785 3030
subst 20369 5 1403 3030 20461
= 302 369
imp 24788 89
all 24789
imp 24790 89
= 302 632
imp 24792 89
all 24793
imp 24794 89
= 302 639
imp 24796 89
all 24797
imp 24798 89
imp 315 24799
imp 24795 24800
spec 322 168 3030
spec 24801 1 24802
spec 306 17 3030
mp 24791 24803 24804
imp 999 315
spec 24806 1 3030
mp 1402 24807 3030
mp 315 24805 24808
subst 315 1403 5 24787 24809
intro 24810
mp 1404 3030 3030
intro 24812
intro 24813
mp 1406 3030 24814
intro 24815
dne 24816
mp 1404 24811 24817
intro 24818
mp 1402 3030 3030
intro 24820
intro 24821
mp 1406 3030 24822
intro 24823
dne 24824
mp 1402 24819 24825
intro 24826
mp 1407 24827 3030
mp 311 3030 24828
intro 24829
gen 24830
mp 1409 24786 24831
intro 24832
dne 24833
intro 24834
gen 24835
intro 24836
gen 24837
mp 24730 24741 24838
mp 1727 24726 24839
intro 24840
imp 22239 23143
imp 16848 23155
imp 24843 89
imp 24844 89
imp 20525 24845
imp 24846 89
imp 24847 89
imp 22245 24848
imp 24849 89
imp 24850 89
all 24851
imp 24852 89
imp 24853 89
all 24854
imp 24855 89
imp 24856 89
all 24857
imp 24858 89
imp 24859 89
all 24860
imp 24861 89
imp 22244 24862
imp 24863 89
imp 24842 24864
imp 24865 89
+ 112 17
= 24867 0
imp 22300 24868
* 59 10019
= 24870 17
imp 24871 89
imp 999 24872
imp 24873 89
imp 24874 89
imp 17029 24875
imp 24876 89
imp 24877 89
imp 22330 24878
imp 24879 89
imp 24880 89
imp 22306 24881
imp 24882 89
imp 24883 89
all 24884
imp 24885 89
imp 24886 89
all 24887
imp 24888 89
imp 24889 89
all 24890
imp 24891 89
imp 24892 89
all 24893
imp 24894 89
imp 22305 24895
imp 24896 89
imp 24869 24897
imp 24898 89
imp 23692 22854
* 59 10021
= 24901 17
imp 24902 89
imp 999 24903
imp 24904 89
imp 24905 89
imp 2962 24906
imp 24907 89
imp 24908 89
imp 18874 24909
imp 24910 89
imp 24911 89
imp 23698 24912
imp 24913 89
imp 24914 89
all 24915
imp 24916 89
imp 24917 89
all 24918
imp 24919 89
imp 24920 89
all 24921
imp 24922 89
imp 24923 89
all 24924
imp 24925 89
imp 23697 24926
imp 24927 89
imp 24900 24928
imp 24929 89
* 634 1
* 973 24931
* 24932 892
= 24933 17934
s 17931
+ 24935 1
= 24936 23385
imp 24937 89
all 24938
imp 24939 89
+ 23390 17931
= 17 24941
imp 24942 89
all 24943
imp 24944 89
imp 24945 89
imp 24940 24946
imp 24947 89
imp 24948 89
imp 23383 24949
imp 24950 89
imp 24951 89
imp 247 24952
imp 24953 89
imp 24954 89
all 24955
imp 24956 89
imp 24957 89
all 24958
imp 24959 89
s 17932
+ 24961 1
= 24962 1923
imp 24963 89
all 24964
imp 24965 89
+ 1928 17932
= 17 24967
imp 24968 89
all 24969
imp 24970 89
imp 24971 89
imp 24966 24972
imp 24973 89
imp 24974 89
imp 1920 24975
imp 24976 89
imp 24977 89
imp 247 24978
imp 24979 89
imp 24980 89
all 24981
imp 24982 89
imp 24983 89
all 24984
imp 24985 89
+ 844 634
= 24987 938
+ 938 844
= 24989 903
= 736 1923
imp 24991 89
all 24992
imp 24993 89
+ 1928 112
= 17 24995
imp 24996 89
all 24997
imp 24998 89
imp 24999 89
imp 24994 25000
imp 25001 89
imp 25002 89
imp 1920 25003
imp 25004 89
imp 25005 89
imp 247 25006
imp 25007 89
imp 25008 89
all 25009
imp 25010 89
imp 25011 89
all 25012
imp 25013 89
* 17934 1
* 25015 1686
= 25016 17931
= 1686 0
imp 18380 25018
* 59 10029
= 25020 17
imp 25021 89
imp 999 25022
imp 25023 89
imp 25024 89
imp 2844 25025
imp 25026 89
imp 25027 89
imp 18421 25028
imp 25029 89
imp 25030 89
imp 18386 25031
imp 25032 89
imp 25033 89
all 25034
imp 25035 89
imp 25036 89
all 25037
imp 25038 89
imp 25039 89
all 25040
imp 25041 89
imp 25042 89
all 25043
imp 25044 89
imp 18385 25045
imp 25046 89
imp 25019 25047
imp 25048 89
imp 25017 25049
imp 25014 25050
imp 18346 25051
imp 18373 25052
imp 24990 25053
+ 903 938
= 25055 1043
= 736 1589
imp 25057 89
all 25058
imp 25059 89
+ 1594 112
= 17 25061
imp 25062 89
all 25063
imp 25064 89
imp 25065 89
imp 25060 25066
imp 25067 89
imp 25068 89
imp 1586 25069
imp 25070 89
imp 25071 89
imp 247 25072
imp 25073 89
imp 25074 89
all 25075
imp 25076 89
imp 25077 89
all 25078
imp 25079 89
= 23150 17932
= 21970 0
imp 18450 25082
+ 894 794
* 59 25084
= 25085 17
imp 25086 89
imp 999 25087
imp 25088 89
imp 25089 89
imp 18518 25090
imp 25091 89
imp 25092 89
imp 18494 25093
imp 25094 89
imp 25095 89
imp 18458 25096
imp 25097 89
imp 25098 89
all 25099
imp 25100 89
imp 25101 89
all 25102
imp 25103 89
imp 25104 89
all 25105
imp 25106 89
imp 25107 89
all 25108
imp 25109 89
imp 18456 25110
imp 25111 89
imp 25083 25112
imp 25113 89
imp 25081 25114
imp 25080 25115
imp 16848 25116
imp 18571 25117
imp 25056 25118
all 25119
+ 1043 903
= 25121 1511
= 736 1660
imp 25123 89
all 25124
imp 25125 89
+ 1665 112
= 17 25127
imp 25128 89
all 25129
imp 25130 89
imp 25131 89
imp 25126 25132
imp 25133 89
imp 25134 89
imp 1657 25135
imp 25136 89
imp 25137 89
imp 247 25138
imp 25139 89
imp 25140 89
all 25141
imp 25142 89
imp 25143 89
all 25144
imp 25145 89
= 10019 0
imp 18584 25147
+ 1035 894
* 59 25149
= 25150 17
imp 25151 89
imp 999 25152
imp 25153 89
imp 25154 89
imp 18653 25155
imp 25156 89
imp 25157 89
imp 18629 25158
imp 25159 89
imp 25160 89
imp 18593 25161
imp 25162 89
imp 25163 89
all 25164
imp 25165 89
imp 25166 89
all 25167
imp 25168 89
imp 25169 89
all 25170
imp 25171 89
imp 25172 89
all 25173
imp 25174 89
imp 18591 25175
imp 25176 89
imp 25148 25177
imp 25178 89
imp 24871 25179
imp 25146 25180
imp 17029 25181
imp 22330 25182
imp 25122 25183
all 25184
all 25185
= 10021 0
imp 18748 25187
+ 1156 1035
* 59 25189
= 25190 17
imp 25191 89
imp 999 25192
imp 25193 89
imp 25194 89
imp 18818 25195
imp 25196 89
imp 25197 89
imp 18794 25198
imp 25199 89
imp 25200 89
imp 18757 25201
imp 25202 89
imp 25203 89
all 25204
imp 25205 89
imp 25206 89
all 25207
imp 25208 89
imp 25209 89
all 25210
imp 25211 89
imp 25212 89
all 25213
imp 25214 89
imp 18755 25215
imp 25216 89
imp 25188 25217
imp 25218 89
imp 24902 25219
imp 999 25220
imp 2962 25221
imp 18874 25222
imp 23698 25223
all 25224
all 25225
all 25226
imp 18886 1102
imp 18956 1190
imp 25229 89
imp 25230 89
imp 18932 25231
imp 25232 89
imp 25233 89
imp 18895 25234
imp 25235 89
imp 25236 89
all 25237
imp 25238 89
imp 25239 89
all 25240
imp 25241 89
imp 25242 89
all 25243
imp 25244 89
imp 25245 89
all 25246
imp 25247 89
imp 18893 25248
imp 25249 89
imp 25228 25250
imp 25251 89
imp 1096 25252
imp 999 25253
imp 2844 25254
imp 18421 25255
imp 18386 25256
all 25257
all 25258
all 25259
all 25260
= 1033 1120
= 18995 583
imp 25263 89
all 25264
imp 25265 89
imp 25266 1102
= 1104 2596
imp 25268 89
all 25269
imp 25270 89
= 1109 8893
imp 19044 1193
imp 25273 89
imp 25274 89
imp 25272 25275
imp 25276 89
imp 25277 89
all 25278
imp 25279 89
imp 25280 89
all 25281
imp 25282 89
imp 25283 89
all 25284
imp 25285 89
imp 25286 89
all 25287
imp 25288 89
imp 25271 25289
imp 25290 89
imp 25267 25291
imp 25292 89
imp 1096 25293
imp 999 25294
imp 1094 25295
imp 18494 25296
imp 25262 25297
all 25298
all 25299
all 25300
all 25301
all 25302
spec 1225 938 3030
spec 25303 844 25304
spec 25261 892 25305
spec 25227 634 25306
spec 25186 17934 25307
spec 25120 973 25308
spec 25054 24931 25309
= 24989 1
+ 844 435
s 25312
s 2533
= 25314 193
refl 25313
law 25316
subst 25315 25312 590 3030 25317
+ 51 21670
+ 51 25319
= 1 25314
= 25314 1
+ 25319 51
+ 10044 51
= 25324 1
+ 21670 51
+ 51 25326
+ 51 10067
= 25328 302
= 10067 1
+ 435 7059
+ 583 302
+ 51 1104
= 25332 25333
+ 590 8
+ 5 2662
= 25335 25336
all 25337
spec 34 435 3030
spec 25338 51 25339
spec 25334 583 25340
+ 435 2215
= 10073 1104
refl 25342
law 25344
subst 25343 2215 7059 7067 25345
+ 10043 1
+ 583 2662
= 25347 25348
+ 18099 1
= 25350 25335
all 25351
spec 23 435 3030
spec 25352 583 25353
spec 25349 51 25354
subst 25330 25342 25331 25346 25355
subst 25330 25331 25319 25341 25356
refl 25327
law 25358
subst 25329 25326 25319 25357 25359
+ 10044 1
+ 51 25347
= 25361 25362
spec 3476 21670 3477
spec 25363 51 25364
subst 25325 25327 25320 25360 25365
s 25319
= 1 25324
+ 25319 0
s 25369
+ 10044 0
s 25371
= 25372 193
add0 25319
law 25374
refl 25370
law 25376
subst 25373 25369 25319 25375 25377
addS 25319 0
law 25379
subst 25325 25370 25367 25378 25380
refl 25323
law 25382
subst 25368 25323 25367 25381 25383
= 2533 1
+ 7059 435
= 10046 1
+ 51 21970
= 10049 302
spec 7065 435 7066
refl 25388
law 25391
subst 25389 21970 21670 25390 25392
spec 9353 435 9354
subst 25387 25388 25319 25393 25394
= 2533 21972
refl 25312
law 25397
subst 25396 844 7059 9600 25398
subst 25385 25386 25319 25395 25399
subst 25315 25312 25319 25400 25317
subst 25322 25367 25323 25384 25401
subst 25322 25323 25320 25366 25402
subst 25321 25313 25320 25403 25317
+ 7059 14271
+ 4439 7059
= 25406 1
+ 583 14271
+ 51 25408
+ 590 7059
+ 51 25410
= 25411 302
= 25410 1
spec 6996 435 7001
subst 25413 25388 25319 25393 25414
refl 25409
law 25416
subst 25412 25408 25319 25415 25417
spec 9353 14271 9354
subst 25407 25409 25320 25418 25419
+ 7059 634
+ 4439 844
= 25422 9352
= 844 1
spec 21973 51 21974
= 1 2215
= 2215 1
= 9587 193
add0 435
law 25429
refl 14352
law 25431
subst 25428 14351 435 25430 25432
addS 435 0
law 25434
subst 25427 14352 634 25433 25435
refl 14346
law 25437
subst 25426 14346 634 25436 25438
subst 25424 14346 14271 25425 25439
refl 25421
law 25441
subst 25423 634 14271 25440 25442
+ 1 844
= 24989 25444
refl 24987
law 25446
subst 25445 844 7059 9600 25447
subst 25311 25421 25405 25443 25448
subst 25311 25405 25320 25420 25449
subst 25311 25320 25313 25404 25450
subst 25311 25313 938 25318 25451
mp 24988 25310 25452
mp 18346 25453 19399
* 1511 112
s 25455
+ 25456 1
= 25457 1589
imp 25458 89
all 25459
imp 25460 89
+ 1594 25455
= 17 25462
imp 25463 89
all 25464
imp 25465 89
imp 25466 89
imp 25461 25467
imp 25468 89
imp 25469 89
imp 1586 25470
imp 25471 89
imp 25472 89
imp 247 25473
imp 25474 89
imp 25475 89
all 25476
imp 25477 89
imp 25478 89
all 25479
imp 25480 89
imp 17855 25481
spec 884 583 3030
spec 25482 5 25483
mp 1820 25484 3030
mp 24986 25454 25485
s 7827
+ 25487 1
= 25488 1923
imp 25489 89
all 25490
imp 25491 89
+ 1928 7827
= 17 25493
imp 25494 89
all 25495
imp 25496 89
imp 25497 89
imp 25492 25498
imp 25499 89
imp 25500 89
imp 1920 25501
imp 25502 89
imp 25503 89
imp 247 25504
imp 25505 89
imp 25506 89
all 25507
imp 25508 89
imp 25509 89
all 25510
imp 25511 89
imp 18736 25512
spec 884 435 3030
spec 25513 1 25514
mp 17800 25515 3030
mp 24960 25486 25516
* 17934 973
* 25518 1686
= 25519 1
* 5 24931
* 25521 127
* 844 25522
* 973 1
* 25524 112
* 634 25525
+ 25523 25526
* 17 973
* 25528 435
* 938 25529
* 17935 127
* 844 25531
+ 25530 25532
= 25533 1
* 844 17
* 634 17
+ 25535 25536
* 938 112
* 844 112
+ 25538 25539
* 193 112
= 25540 25541
= 1 761
= 1 2533
subst 25544 25312 590 3030 25398
refl 590
law 25546
subst 25543 590 25312 25545 25547
= 25540 1
+ 13959 18006
+ 17 25550
+ 17 25551
* 25313 17
* 25314 112
= 1 25554
= 25554 1
* 25320 17
+ 51 10044
* 25558 112
= 25559 1
* 25319 17
+ 3668 25561
* 10044 112
+ 6019 25563
= 25564 1
+ 17 25561
+ 112 25563
= 25567 113
= 25563 1
* 21670 17
+ 3668 25570
* 10043 112
+ 6019 25572
= 25573 1
+ 17 25570
+ 112 25572
= 25576 113
= 25572 1
+ 2990 18013
+ 4279 6020
= 25580 1
+ 13959 18013
+ 14005 6020
= 25583 14007
refl 25582
law 25585
subst 25584 18013 18006 20193 25586
+ 1 6020
= 25580 25588
refl 25579
law 25590
subst 25589 2990 13959 17987 25591
subst 25581 25582 25550 25587 25592
* 10043 1
+ 6349 6266
= 25594 25595
spec 18103 583 18104
spec 25596 17 25597
subst 25578 25579 25550 25593 25598
refl 25575
law 25600
subst 25577 25570 25550 25599 25601
+ 1 25572
= 25573 25603
refl 25571
law 25605
subst 25604 3668 17 8285 25606
subst 25574 25575 25551 25602 25607
* 10044 1
+ 55 25594
= 25609 25610
spec 3365 21670 3366
spec 25611 17 25612
subst 25569 25571 25551 25608 25613
refl 25566
law 25615
subst 25568 25561 25551 25614 25616
+ 1 25563
= 25564 25618
refl 25562
law 25620
subst 25619 3668 17 8285 25621
subst 25565 25566 25552 25617 25622
* 25558 1
+ 55 25609
= 25624 25625
spec 3365 25319 3366
spec 25626 17 25627
subst 25560 25562 25552 25623 25628
= 25554 2473
refl 25553
law 25631
subst 25630 25313 25320 25403 25632
subst 25556 25557 25552 25629 25633
subst 25555 25553 25552 25634 25632
+ 17 18006
+ 17 13959
+ 25636 25637
+ 112 14005
+ 6014 25639
= 25640 1
+ 18006 25637
+ 17 25642
+ 6013 25639
+ 112 25644
= 25645 113
= 25644 1
+ 18006 13959
+ 17 25648
+ 6013 14005
+ 112 25650
= 25651 113
+ 6013 1
+ 1 6013
= 25653 25654
spec 15 18006 3030
spec 25655 13959 25656
refl 25649
law 25658
subst 25652 25648 25550 25657 25659
+ 6013 113
+ 112 25653
= 25661 25662
+ 6054 8
+ 6054 1
+ 5 25665
= 25664 25666
all 25667
spec 34 18006 3030
spec 25668 17 25669
spec 25663 13959 25670
subst 25647 25649 25551 25660 25671
refl 25643
law 25673
subst 25646 25642 25551 25672 25674
+ 6014 1
= 25676 25662
spec 7886 18006 7887
spec 25677 25637 25678
subst 25641 25643 25552 25675 25679
+ 25636 25536
+ 6014 25539
= 25682 25676
= 25539 1
* 14271 17
* 7059 112
= 25686 1
+ 3668 2990
+ 6019 4279
= 25689 1
+ 17 2990
+ 112 4279
= 25692 113
refl 25691
law 25694
subst 25693 2990 13959 17987 25695
+ 1 4279
= 25689 25697
refl 25688
law 25699
subst 25698 3668 17 8285 25700
subst 25690 25691 25637 25696 25701
= 9888 9890
spec 3365 435 3366
spec 25703 17 25704
subst 25687 25688 25637 25702 25705
= 25539 2473
refl 25536
law 25708
subst 25707 634 14271 25440 25709
subst 25684 25685 25637 25706 25710
refl 25681
law 25712
subst 25683 25536 25637 25711 25713
+ 1 25539
= 25540 25715
= 25538 1
* 7059 17
= 6016 1
+ 3668 18013
= 6021 1
+ 17 18013
= 6026 113
refl 25722
law 25724
subst 25723 18013 18006 20193 25725
= 6021 25588
refl 25720
law 25728
subst 25727 3668 17 8285 25729
subst 25721 25722 25636 25726 25730
spec 9904 17 9905
subst 25719 25720 25636 25731 25732
= 25538 2473
refl 25535
law 25735
subst 25734 844 7059 9600 25736
subst 25717 25718 25636 25733 25737
refl 25537
law 25739
subst 25716 25535 25636 25738 25740
subst 25549 25681 25638 25714 25741
subst 25549 25638 25552 25680 25742
subst 25549 25552 25553 25635 25743
subst 25542 25312 590 25548 25744
* 938 1
+ 25746 25532
= 25747 25540
= 1 25529
+ 583 634
= 25750 590
+ 590 844
= 25752 761
* 70 435
= 25754 112
imp 25014 25755
imp 1796 25756
imp 19288 25757
imp 25753 25758
imp 22073 25759
+ 761 938
= 25761 794
= 2045 127
imp 25080 25763
imp 16789 25764
imp 19546 25765
imp 25762 25766
imp 22102 25767
all 25768
+ 794 903
= 25770 894
imp 25146 2846
imp 1184 25772
imp 1147 25773
imp 25771 25774
imp 22134 25775
all 25776
all 25777
imp 999 1186
imp 2730 25779
imp 19738 25780
imp 22022 25781
imp 24599 25782
all 25783
all 25784
all 25785
imp 19749 1102
imp 19816 1190
imp 25788 89
imp 25789 89
imp 19792 25790
imp 25791 89
imp 25792 89
imp 19758 25793
imp 25794 89
imp 25795 89
all 25796
imp 25797 89
imp 25798 89
all 25799
imp 25800 89
imp 25801 89
all 25802
imp 25803 89
imp 25804 89
all 25805
imp 25806 89
imp 19756 25807
imp 25808 89
imp 25787 25809
imp 25810 89
imp 2623 1443
imp 19439 25812
imp 19415 25813
imp 25811 25814
all 25815
all 25816
all 25817
all 25818
= 19855 583
imp 25820 89
all 25821
imp 25822 89
imp 25823 1102
= 1104 1148
imp 25825 89
all 25826
imp 25827 89
= 1109 5494
imp 19901 1193
imp 25830 89
imp 25831 89
imp 25829 25832
imp 25833 89
imp 25834 89
all 25835
imp 25836 89
imp 25837 89
all 25838
imp 25839 89
imp 25840 89
all 25841
imp 25842 89
imp 25843 89
all 25844
imp 25845 89
imp 25828 25846
imp 25847 89
imp 25824 25848
imp 25849 89
= 1033 1119
imp 19497 1444
imp 25851 25852
imp 25850 25853
all 25854
all 25855
all 25856
all 25857
all 25858
spec 1453 590 3030
spec 25859 583 25860
spec 25819 127 25861
spec 25786 634 25862
spec 25778 17 25863
spec 25769 5 25864
spec 25760 24931 25865
mp 22043 25866 3030
= 25752 1
subst 25544 25312 25319 25400 25398
= 25752 2662
refl 25750
law 25871
subst 25870 634 14271 25440 25872
subst 25868 25408 25319 25415 25873
subst 25868 25319 25312 25869 25874
subst 25868 25312 590 3030 25875
mp 25751 25867 25876
mp 1796 25877 3030
mp 1820 25878 3030
mp 24960 25879 25516
refl 25522
law 25881
subst 25749 25522 17 25880 25882
+ 25538 2988
= 25884 25540
= 1 25531
= 25312 590
imp 23658 2762
imp 2962 2850
imp 25889 89
imp 25890 89
imp 19738 25891
imp 25892 89
imp 25893 89
imp 23664 25894
imp 25895 89
imp 25896 89
all 25897
imp 25898 89
imp 25899 89
all 25900
imp 25901 89
imp 25902 89
all 25903
imp 25904 89
imp 25905 89
all 25906
imp 25907 89
imp 23663 25908
imp 25909 89
imp 25888 25910
imp 25911 89
= 18452 903
imp 25913 89
all 25914
imp 25915 89
imp 25916 1102
= 2764 794
imp 25918 89
all 25919
imp 25920 89
= 2769 1156
imp 2844 1190
imp 25923 89
imp 25924 89
imp 19439 25925
imp 25926 89
imp 25927 89
imp 25922 25928
imp 25929 89
imp 25930 89
all 25931
imp 25932 89
imp 25933 89
all 25934
imp 25935 89
imp 25936 89
all 25937
imp 25938 89
imp 25939 89
all 25940
imp 25941 89
imp 25921 25942
imp 25943 89
imp 25917 25944
imp 25945 89
= 2533 761
* 25015 127
= 25948 112
imp 18736 25949
imp 18346 25950
imp 19288 25951
imp 25947 25952
imp 25946 25953
= 18587 1043
imp 25955 89
all 25956
imp 25957 89
imp 25958 2542
= 18452 894
imp 25960 89
all 25961
imp 25962 89
= 18457 1119
imp 18518 2629
imp 25965 89
imp 25966 89
imp 19497 25967
imp 25968 89
imp 25969 89
imp 25964 25970
imp 25971 89
imp 25972 89
all 25973
imp 25974 89
imp 25975 89
all 25976
imp 25977 89
imp 25978 89
all 25979
imp 25980 89
imp 25981 89
all 25982
imp 25983 89
imp 25963 25984
imp 25985 89
imp 25959 25986
imp 25987 89
= 10040 794
imp 17855 21758
imp 16848 25990
imp 19546 25991
imp 25989 25992
imp 25988 25993
all 25994
= 18751 1511
imp 25996 89
all 25997
imp 25998 89
imp 25999 8666
= 18587 1035
imp 26001 89
all 26002
imp 26003 89
= 18592 1148
imp 18653 8673
imp 26006 89
imp 26007 89
imp 19587 26008
imp 26009 89
imp 26010 89
imp 26005 26011
imp 26012 89
imp 26013 89
all 26014
imp 26015 89
imp 26016 89
all 26017
imp 26018 89
imp 26019 89
all 26020
imp 26021 89
imp 26022 89
all 26023
imp 26024 89
imp 26004 26025
imp 26026 89
imp 26000 26027
imp 26028 89
+ 1043 761
= 26030 894
imp 19368 2046
imp 17029 26032
imp 1147 26033
imp 26031 26034
imp 26029 26035
all 26036
all 26037
= 18889 1476
imp 26039 89
all 26040
imp 26041 89
imp 26042 18585
= 18751 1156
imp 26044 89
all 26045
imp 26046 89
= 18756 1111
imp 18818 18659
imp 26049 89
imp 26050 89
imp 19688 26051
imp 26052 89
imp 26053 89
imp 26048 26054
imp 26055 89
imp 26056 89
all 26057
imp 26058 89
imp 26059 89
all 26060
imp 26061 89
imp 26062 89
all 26063
imp 26064 89
imp 26065 89
all 26066
imp 26067 89
imp 26047 26068
imp 26069 89
imp 26043 26070
imp 26071 89
imp 2962 22135
imp 19738 26073
imp 23664 26074
imp 26072 26075
all 26076
all 26077
all 26078
= 19001 1157
imp 26080 89
all 26081
imp 26082 89
imp 26083 1102
= 18889 1119
imp 26085 89
all 26086
imp 26087 89
= 18894 2551
imp 19792 25231
imp 26090 89
imp 26091 89
imp 26089 26092
imp 26093 89
imp 26094 89
all 26095
imp 26096 89
imp 26097 89
all 26098
imp 26099 89
imp 26100 89
all 26101
imp 26102 89
imp 26103 89
all 26104
imp 26105 89
imp 26088 26106
imp 26107 89
imp 26084 26108
imp 26109 89
imp 2844 1443
imp 19439 26111
imp 25922 26112
imp 26110 26113
all 26114
all 26115
all 26116
all 26117
spec 25859 844 25860
spec 26118 112 26119
spec 26079 435 26120
spec 26038 17 26121
spec 25995 973 26122
spec 25954 1 26123
mp 25912 26124 3030
mp 25887 26125 3030
mp 1796 26126 3030
mp 24986 26127 25485
mp 17800 26128 3030
refl 25525
law 26130
subst 25886 25525 17 26129 26131
subst 25885 17 25525 26132 25740
subst 25748 17 25522 25883 26133
subst 25534 25537 17934 25745 26134
* 5 15196
* 1 26136
* 112 14754
* 5 26138
* 1 26139
* 5 14005
* 1 26141
* 1 13905
* 5 4285
* 1 26144
* 127 14754
* 5 26146
* 1 26147
* 5 15202
* 1 26149
+ 26148 26150
+ 26145 26151
+ 26143 26152
+ 26142 26153
+ 26140 26154
+ 26137 26155
+ 22196 26156
= 1 25533
+ 26140 26142
+ 26137 26159
+ 22196 26160
+ 26153 26161
* 17 14754
* 5 26163
* 435 6098
* 17 26165
* 5 26166
+ 26167 17943
+ 26164 26168
+ 17940 26169
* 5 14061
* 17 15202
* 5 26172
* 127 6098
* 17 26174
* 5 26175
* 127 590
* 17 26177
* 5 26178
+ 26176 26179
+ 26173 26180
+ 26171 26181
+ 26170 26182
= 26183 1
+ 26142 26152
+ 26140 26185
+ 26137 26186
+ 22196 26187
+ 26143 26188
+ 26179 26169
+ 26176 26190
+ 26173 26191
+ 26171 26192
+ 17940 26193
= 26194 1
+ 26143 26187
+ 22196 26196
+ 17940 26192
+ 26171 26198
+ 26171 1
= 26199 26200
= 26198 1
+ 26143 26186
+ 26137 26203
+ 17940 26191
+ 26173 26205
+ 26173 1
= 26206 26207
= 26205 1
+ 26143 26185
+ 26140 26210
+ 17940 26190
+ 26176 26212
+ 26176 1
= 26213 26214
+ 26179 1
+ 17940 26216
+ 17940 1
+ 26179 26218
= 26217 26219
+ 17962 8
+ 5 17964
= 26221 26222
all 26223
spec 34 26143 3030
spec 26224 26142 26225
spec 26220 26152 26226
refl 26211
law 26228
subst 26215 26210 26154 26227 26229
+ 17940 26214
+ 26176 26218
= 26231 26232
spec 26224 26140 26225
spec 26233 26185 26234
subst 26209 26211 26155 26230 26235
refl 26204
law 26237
subst 26208 26203 26155 26236 26238
+ 17940 26207
+ 26173 26218
= 26240 26241
spec 26224 26137 26225
spec 26242 26186 26243
subst 26202 26204 26156 26239 26244
refl 26197
law 26246
subst 26201 26196 26156 26245 26247
+ 17940 26200
+ 26171 26218
= 26249 26250
spec 26224 22196 26225
spec 26251 26187 26252
subst 26195 26197 26157 26248 26253
+ 26152 26161
+ 26143 26255
+ 26169 26182
+ 17940 26257
= 26258 26218
= 26257 1
+ 26142 26151
+ 26140 26261
+ 26137 26262
+ 22196 26263
+ 26145 26264
+ 26179 26168
+ 26176 26266
+ 26173 26267
+ 26171 26268
+ 26164 26269
= 26270 1
+ 26145 26263
+ 22196 26272
+ 26164 26268
+ 26171 26274
= 26275 26200
= 26274 1
+ 26145 26262
+ 26137 26278
+ 26164 26267
+ 26173 26280
= 26281 26207
= 26280 1
+ 26145 26261
+ 26140 26284
+ 26164 26266
+ 26176 26286
= 26287 26214
+ 26164 26216
+ 26164 1
+ 26179 26290
= 26289 26291
* 112 6098
* 17 26293
+ 26294 8
+ 26294 1
+ 5 26296
= 26295 26297
all 26298
spec 34 26145 3030
spec 26299 26142 26300
spec 26292 26151 26301
refl 26285
law 26303
subst 26288 26284 26185 26302 26304
+ 26164 26214
+ 26176 26290
= 26306 26307
spec 26299 26140 26300
spec 26308 26261 26309
subst 26283 26285 26186 26305 26310
refl 26279
law 26312
subst 26282 26278 26186 26311 26313
+ 26164 26207
+ 26173 26290
= 26315 26316
spec 26299 26137 26300
spec 26317 26262 26318
subst 26277 26279 26187 26314 26319
refl 26273
law 26321
subst 26276 26272 26187 26320 26322
+ 26164 26200
+ 26171 26290
= 26324 26325
spec 26299 22196 26300
spec 26326 26263 26327
subst 26271 26273 26188 26323 26328
+ 26151 26161
+ 26145 26330
+ 26168 26182
+ 26164 26332
= 26333 26290
= 26332 1
+ 26142 26150
+ 26140 26336
+ 26137 26337
+ 22196 26338
+ 26148 26339
+ 26179 17943
+ 26176 26341
+ 26173 26342
+ 26171 26343
+ 26167 26344
= 26345 1
+ 26148 26338
+ 22196 26347
+ 26167 26343
+ 26171 26349
= 26350 26200
= 26349 1
+ 26148 26337
+ 26137 26353
+ 26167 26342
+ 26173 26355
= 26356 26207
= 26355 1
+ 26148 26336
+ 26140 26359
+ 26167 26341
+ 26176 26361
= 26362 26214
+ 26167 26216
+ 26167 1
+ 26179 26365
= 26364 26366
* 583 6126
* 112 26368
* 17 26369
+ 26370 8
+ 26370 1
+ 5 26372
= 26371 26373
all 26374
spec 34 26148 3030
spec 26375 26142 26376
spec 26367 26150 26377
refl 26360
law 26379
subst 26363 26359 26261 26378 26380
+ 26167 26214
+ 26176 26365
= 26382 26383
spec 26375 26140 26376
spec 26384 26336 26385
subst 26358 26360 26262 26381 26386
refl 26354
law 26388
subst 26357 26353 26262 26387 26389
+ 26167 26207
+ 26173 26365
= 26391 26392
spec 26375 26137 26376
spec 26393 26337 26394
subst 26352 26354 26263 26390 26395
refl 26348
law 26397
subst 26351 26347 26263 26396 26398
+ 26167 26200
+ 26171 26365
= 26400 26401
spec 26375 22196 26376
spec 26402 26338 26403
subst 26346 26348 26264 26399 26404
+ 26150 26161
+ 26148 26406
+ 17943 26182
+ 26167 26408
= 26409 26365
= 26408 1
+ 26150 26160
+ 22196 26412
+ 17943 26181
+ 26171 26414
= 26415 26200
= 26414 1
+ 26150 26159
+ 26137 26418
+ 17943 26180
+ 26173 26420
= 26421 26207
= 26420 1
+ 26150 26142
+ 26140 26424
+ 17943 26179
+ 26176 26426
= 26427 26214
+ 17943 1
+ 1 17943
= 26429 26430
spec 15 26150 3030
spec 26431 26142 26432
refl 26425
law 26434
subst 26428 26424 26336 26433 26435
+ 17943 26214
+ 26176 26429
= 26437 26438
* 112 17950
* 17 26440
+ 26441 8
+ 26441 1
+ 5 26443
= 26442 26444
all 26445
spec 34 26150 3030
spec 26446 26140 26447
spec 26439 26142 26448
subst 26423 26425 26337 26436 26449
refl 26419
law 26451
subst 26422 26418 26337 26450 26452
+ 17943 26207
+ 26173 26429
= 26454 26455
spec 26446 26137 26447
spec 26456 26159 26457
subst 26417 26419 26338 26453 26458
refl 26413
law 26460
subst 26416 26412 26338 26459 26461
+ 17943 26200
+ 26171 26429
= 26463 26464
spec 26446 22196 26447
spec 26465 26160 26466
subst 26411 26413 26339 26462 26467
refl 26407
law 26469
subst 26410 26406 26339 26468 26470
+ 26168 1
+ 26167 26429
= 26472 26473
+ 26370 5
+ 26475 1
= 26476 26371
all 26477
spec 23 26148 3030
spec 26478 26150 26479
spec 26474 26161 26480
subst 26335 26407 26340 26471 26481
subst 26335 26340 26264 26405 26482
refl 26331
law 26484
subst 26334 26330 26264 26483 26485
+ 26169 1
+ 26164 26472
= 26487 26488
+ 26294 5
+ 26490 1
= 26491 26295
all 26492
spec 23 26145 3030
spec 26493 26151 26494
spec 26489 26161 26495
subst 26260 26331 26265 26486 26496
subst 26260 26265 26188 26329 26497
refl 26256
law 26499
subst 26259 26255 26188 26498 26500
+ 26170 1
+ 17940 26487
= 26502 26503
+ 17962 5
+ 26505 1
= 26506 26221
all 26507
spec 23 26143 3030
spec 26508 26152 26509
spec 26504 26161 26510
subst 26184 26256 26189 26501 26511
subst 26184 26189 26157 26254 26512
+ 26153 25526
+ 26170 25532
= 26515 26502
= 25532 1
+ 22196 26142
* 14271 26518
+ 26171 26179
* 7059 26520
= 26521 1
+ 26137 26140
+ 26518 26523
+ 26173 26176
+ 26520 26525
= 26526 1
+ 26142 26523
+ 22196 26528
+ 26179 26525
+ 26171 26530
= 26531 26200
= 26530 1
+ 26142 26140
+ 26137 26534
+ 26179 26176
+ 26173 26536
= 26537 26207
+ 1 26179
= 26216 26539
spec 15 26142 3030
spec 26540 26140 26541
refl 26535
law 26543
subst 26538 26534 26159 26542 26544
+ 26179 26207
+ 26173 26216
= 26546 26547
* 435 761
* 112 26549
* 17 26550
+ 26551 8
+ 26551 1
+ 5 26553
= 26552 26554
all 26555
spec 34 26142 3030
spec 26556 26137 26557
spec 26548 26140 26558
subst 26533 26535 26160 26545 26559
refl 26529
law 26561
subst 26532 26528 26160 26560 26562
+ 26520 1
+ 26171 26216
= 26564 26565
* 17 15196
+ 26567 5
+ 26568 1
+ 26567 8
= 26569 26570
all 26571
spec 23 22196 3030
spec 26572 26142 26573
spec 26566 26523 26574
subst 26527 26529 26161 26563 26575
* 51 26518
* 435 26518
+ 26577 26578
* 51 26520
* 583 26520
+ 26580 26581
= 26582 1
+ 26518 26578
+ 26520 26581
= 26585 26564
= 26581 1
* 435 22196
* 435 26142
+ 26588 26589
* 583 26171
* 583 26179
+ 26591 26592
= 26593 1
+ 26137 26589
+ 26173 26592
= 26596 26207
= 26592 1
* 435 26141
* 1 26599
* 583 26178
* 5 26601
= 26602 59
= 26601 1
* 435 14005
* 5 26605
* 583 26177
* 17 26607
= 26608 70
= 26607 1
* 15196 583
* 15202 1
* 127 6349
= 26612 26613
* 6066 1
* 435 59
= 26615 26616
all 26617
spec 86 112 3030
spec 26618 435 26619
spec 26614 583 26620
* 15223 583
* 583 127
* 26623 590
= 26624 6258
spec 17985 112 17986
refl 26622
law 26627
subst 26625 15223 15196 26626 26628
= 1 26624
* 26623 1
* 583 4401
= 26631 26632
spec 17995 112 17996
spec 26633 583 26634
subst 26630 26622 26605 26635 26628
subst 26610 26622 26611 26629 26636
subst 26610 26611 26138 26621 26637
refl 26606
law 26639
subst 26609 26605 26138 26638 26640
* 13925 14005
spec 18009 14005 18010
* 6066 14005
* 18013 26177
* 1 26177
= 26645 26646
refl 26644
law 26648
subst 26647 6066 13925 18017 26649
= 1 26645
spec 18024 14005 18025
subst 26651 26644 26599 26652 26649
subst 26604 26644 26642 26650 26653
subst 26604 26642 26606 26643 26654
subst 26604 26606 26139 26641 26655
refl 26600
law 26657
subst 26603 26599 26139 26656 26658
* 7780 26141
* 6096 1
* 5 6349
= 26661 26662
spec 85 435 3194
spec 26663 26141 26664
* 6067 26141
* 6317 26178
* 1 26178
= 26667 26668
spec 17985 1 17986
refl 26666
law 26671
subst 26669 6067 7780 26670 26672
= 1 26667
* 6317 1
* 583 59
= 26675 26676
spec 17995 1 17996
spec 26677 26141 26678
subst 26674 26666 26589 26679 26672
subst 26598 26666 26660 26673 26680
subst 26598 26660 26600 26665 26681
subst 26598 26600 26140 26659 26682
refl 26595
law 26684
subst 26597 26589 26140 26683 26685
+ 1 26592
= 26593 26687
= 26591 1
* 435 13887
* 1 26690
* 583 14061
* 5 26692
= 26693 59
= 26692 1
* 5 15223
* 17 26623
= 26697 70
refl 26696
law 26699
subst 26698 15223 15196 26626 26700
* 13925 112
spec 18009 112 18010
* 6066 112
* 18013 127
= 26705 2471
refl 26704
law 26707
subst 26706 6066 13925 18017 26708
= 1 26705
spec 18024 112 18025
subst 26710 26704 26690 26711 26708
subst 26695 26704 26702 26709 26712
subst 26695 26702 26696 26703 26713
subst 26695 26696 26136 26701 26714
refl 26691
law 26716
subst 26694 26690 26136 26715 26717
* 7780 13887
spec 26663 13887 26664
* 6067 13887
* 6317 14061
* 1 14061
= 26722 26723
refl 26721
law 26725
subst 26724 6067 7780 26670 26726
= 1 26722
spec 26677 13887 26678
subst 26728 26721 26588 26729 26726
subst 26689 26721 26719 26727 26730
subst 26689 26719 26691 26720 26731
subst 26689 26691 26137 26718 26732
refl 26590
law 26734
subst 26688 26588 26137 26733 26735
subst 26594 26595 26523 26686 26736
* 583 26200
+ 26591 6349
= 26738 26739
spec 18138 22196 18139
spec 26740 26142 26741
subst 26587 26590 26523 26737 26742
refl 26584
law 26744
subst 26586 26578 26523 26743 26745
+ 1 26581
= 26582 26747
= 26580 1
* 51 22196
* 51 26142
+ 26750 26751
* 51 26171
* 51 26179
+ 26753 26754
= 26755 1
+ 22196 26751
+ 26171 26754
= 26758 26200
spec 56 26142 3030
refl 26757
law 26761
subst 26759 26751 26142 26760 26762
+ 1 26754
= 26755 26764
spec 56 22196 3030
refl 26752
law 26767
subst 26765 26750 22196 26766 26768
subst 26756 26757 26518 26763 26769
* 51 26200
+ 26753 55
= 26771 26772
spec 3691 22196 3692
spec 26773 26142 26774
subst 26749 26752 26518 26770 26775
refl 26579
law 26777
subst 26748 26577 26518 26776 26778
subst 26583 26584 26524 26746 26779
spec 25703 26518 25704
subst 26522 26579 26524 26780 26781
subst 26522 26524 26161 26576 26782
* 14271 25525
* 7059 25531
= 26785 9888
= 25531 1
* 9621 112
* 9624 127
= 26789 1
* 6097 112
+ 21666 26791
* 6168 127
+ 21984 26793
= 26794 1
+ 22196 26791
+ 26171 26793
= 26797 26200
= 26793 1
* 6096 112
* 1 26800
* 6167 127
* 5 26802
= 26803 59
= 26802 1
* 5 4279
* 590 127
* 17 26807
= 26808 70
spec 6322 112 6323
refl 26806
law 26811
subst 26809 4279 14005 26810 26812
spec 6314 112 6315
subst 26805 26806 26141 26813 26814
refl 26801
law 26816
subst 26804 26800 26141 26815 26817
* 6168 1
* 5 6312
= 26819 26820
spec 85 6096 3194
spec 26821 112 26822
subst 26799 26801 26142 26818 26823
refl 26796
law 26825
subst 26798 26791 26142 26824 26826
+ 1 26793
= 26794 26828
refl 26792
law 26830
subst 26829 21666 22196 22200 26831
subst 26795 26796 26518 26827 26832
* 9624 1
+ 3191 26819
= 26834 26835
spec 4131 6097 4132
spec 26836 112 26837
subst 26790 26792 26518 26833 26838
= 25531 2471
= 17935 1
+ 5 6096
* 26842 1
= 18228 1
+ 59 26661
= 18233 1
+ 64 26661
= 18237 3128
= 18232 1
= 18259 70
refl 26662
law 26851
subst 26850 6349 6342 6354 26852
spec 6314 1 6315
subst 26849 26662 7535 26853 26854
subst 26849 7535 6097 7573 26855
refl 26847
law 26857
subst 26848 26661 6097 26856 26858
+ 1 18232
= 18233 26860
refl 26845
law 26862
subst 26861 59 64 3202 26863
subst 26846 26847 9621 26859 26864
* 18227 1
+ 70 6312
= 26866 26867
spec 3268 6096 3269
spec 26868 1 26869
subst 26844 26845 9621 26865 26870
= 17935 64
= 17934 1
* 7059 5
= 18285 1
+ 233 6317
= 18288 1
+ 5 6317
= 18291 25
refl 26878
law 26880
subst 26879 6317 6096 6324 26881
+ 1 6319
= 18288 26883
refl 26876
law 26885
subst 26884 233 5 3674 26886
subst 26877 26878 26842 26882 26887
spec 9904 5 9905
subst 26875 26876 26842 26888 26889
= 17934 2483
refl 973
law 26892
subst 26891 844 7059 9600 26893
subst 26873 26874 26842 26890 26894
refl 25524
law 26896
subst 26872 973 26842 26895 26897
subst 26841 26843 9621 26871 26898
subst 26840 25524 9621 26899 26131
subst 26787 26788 26518 26839 26900
refl 26784
law 26902
subst 26786 25525 26518 26901 26903
* 1 25531
= 25532 26905
refl 25526
law 26907
subst 26906 634 14271 25440 26908
subst 26517 26784 26519 26904 26909
subst 26517 26519 26161 26783 26910
refl 26514
law 26912
subst 26516 25526 26161 26911 26913
+ 1 25532
= 25533 26915
= 25530 1
+ 26143 26145
* 7059 26918
+ 17940 26164
* 4439 26920
= 26921 1
+ 26918 26151
+ 26920 1
+ 17940 26290
= 26924 26925
spec 26508 26145 26509
spec 26926 26151 26927
* 51 26918
* 583 26918
+ 26929 26930
* 51 26920
* 590 26920
+ 26932 26933
= 26934 1
+ 26918 26930
+ 26920 26933
= 26937 26924
= 26933 1
+ 26150 26148
spec 26431 26148 26432
* 583 26143
* 583 26145
+ 26942 26943
* 590 17940
* 590 26164
+ 26945 26946
= 26947 1
+ 26150 26943
+ 17943 26946
= 26950 26429
= 26946 1
* 583 26144
* 1 26953
* 590 26163
* 5 26955
= 26956 59
= 26955 1
* 583 4285
* 5 26959
* 590 14754
* 17 26961
= 26962 70
= 26961 1
* 583 435
* 127 26965
* 435 6773
= 26967 6067
spec 6322 435 6323
refl 26966
law 26970
subst 26968 26965 14754 26969 26971
* 15202 435
* 17941 1
* 435 6266
= 26974 26975
all 26677
spec 86 127 3030
spec 26977 583 26978
spec 26976 435 26979
* 26623 435
* 18175 583
= 26982 6342
spec 6322 127 6323
refl 26981
law 26985
subst 26983 26623 15202 26984 26986
= 1 26982
* 18175 1
* 590 6067
= 26989 26990
spec 6332 127 6333
spec 26991 435 26992
subst 26988 26981 26959 26993 26986
subst 26964 26981 26973 26987 26994
subst 26964 26973 26966 26980 26995
subst 26964 26966 26146 26972 26996
refl 26960
law 26998
subst 26963 26959 26146 26997 26999
* 6096 4285
spec 6314 4285 6315
* 6317 4285
* 6319 14754
* 1 14754
= 27004 27005
refl 27003
law 27007
subst 27006 6317 6096 6324 27008
= 1 27004
spec 6331 4285 6334
subst 27010 27003 26953 27011 27008
subst 26958 27003 27001 27009 27012
subst 26958 27001 26960 27002 27013
subst 26958 26960 26147 27000 27014
refl 26954
law 27016
subst 26957 26953 26147 27015 27017
* 6342 26144
spec 6346 26144 6347
* 6349 26144
* 4848 26163
* 1 26163
= 27022 27023
refl 27021
law 27025
subst 27024 6349 6342 6354 27026
= 1 27022
spec 6361 26144 6362
subst 27028 27021 26943 27029 27026
subst 26952 27021 27019 27027 27030
subst 26952 27019 26954 27020 27031
subst 26952 26954 26148 27018 27032
refl 26949
law 27034
subst 26951 26943 26148 27033 27035
+ 1 26946
= 26947 27037
= 26945 1
* 583 13905
* 1 27040
* 590 13959
* 5 27042
= 27043 59
= 27042 1
* 5 26623
= 18176 70
refl 27046
law 27048
subst 27047 26623 15202 26984 27049
* 6096 127
spec 6314 127 6315
* 6317 127
* 6319 435
= 27054 7780
refl 27053
law 27056
subst 27055 6317 6096 6324 27057
= 1 27054
spec 6331 127 6334
subst 27059 27053 27040 27060 27057
subst 27045 27053 27051 27058 27061
subst 27045 27051 27046 27052 27062
subst 27045 27046 26149 27050 27063
refl 27041
law 27065
subst 27044 27040 26149 27064 27066
* 6342 13905
spec 6346 13905 6347
* 6349 13905
* 4848 13959
* 1 13959
= 27071 27072
refl 27070
law 27074
subst 27073 6349 6342 6354 27075
= 1 27071
spec 6361 13905 6362
subst 27077 27070 26942 27078 27075
subst 27039 27070 27068 27076 27079
subst 27039 27068 27041 27069 27080
subst 27039 27041 26150 27067 27081
refl 26944
law 27083
subst 27038 26942 26150 27082 27084
subst 26948 26949 26940 27036 27085
* 590 26218
+ 26945 6266
= 27087 27088
* 761 8
+ 6268 4661
= 27090 27091
all 27092
spec 74 583 3030
spec 27093 26143 27094
spec 27089 26145 27095
subst 26939 26944 26940 27086 27096
subst 26939 26940 26151 26941 27097
refl 26936
law 27099
subst 26938 26930 26151 27098 27100
+ 1 26933
= 26934 27102
= 26932 1
* 51 26143
* 51 26145
+ 27105 27106
* 51 17940
* 51 26164
+ 27108 27109
= 27110 1
+ 26143 27106
+ 17940 27109
= 27113 26218
spec 56 26145 3030
refl 27112
law 27116
subst 27114 27106 26145 27115 27117
+ 1 27109
= 27110 27119
spec 56 26143 3030
refl 27107
law 27122
subst 27120 27105 26143 27121 27123
subst 27111 27112 26918 27118 27124
* 51 26218
+ 27108 55
= 27126 27127
spec 3691 26143 3692
spec 27128 26145 27129
subst 27104 27107 26918 27125 27130
refl 26931
law 27132
subst 27103 26929 26918 27131 27133
subst 26935 26936 26923 27101 27134
spec 9904 26918 9905
subst 26922 26931 26923 27135 27136
subst 26922 26923 26153 26928 27137
* 7059 25522
* 4439 25529
= 27140 9902
= 25529 1
* 1 13925
+ 64 27143
* 27144 127
+ 3126 20049
* 27146 435
= 27147 1
* 64 127
* 27143 127
+ 27149 27150
* 20049 435
+ 18158 27152
= 27153 1
+ 26143 27150
+ 17940 27152
= 27156 26218
= 27152 1
* 13925 127
* 1 27159
* 18006 435
* 5 27161
= 27162 59
= 27161 1
* 5 14891
* 17 26965
= 27166 70
spec 17985 127 17986
refl 27165
law 27169
subst 27167 14891 4285 27168 27170
spec 18009 127 18010
subst 27164 27165 26144 27171 27172
refl 27160
law 27174
subst 27163 27159 26144 27173 27175
* 20049 1
* 5 18007
= 27177 27178
spec 85 13925 3194
spec 27179 127 27180
subst 27158 27160 26145 27176 27181
refl 27155
law 27183
subst 27157 27150 26145 27182 27184
+ 1 27152
= 27153 27186
spec 3193 127 3195
refl 27151
law 27189
subst 27187 27149 26143 27188 27190
subst 27154 27155 26918 27185 27191
* 27146 1
+ 3191 27177
= 27193 27194
spec 4131 27143 4132
spec 27195 127 27196
subst 27148 27151 26918 27192 27197
= 25529 7780
= 25528 1
+ 1 7780
* 5 27201
* 17 26842
= 27203 1
* 5 7780
+ 59 27205
* 17 6096
+ 69 27207
= 27208 1
+ 64 27205
+ 3126 27207
= 27211 3128
= 27207 1
* 64 435
spec 3193 435 3195
= 17925 6342
refl 1539
law 27217
subst 27216 59 64 3202 27218
= 1 17925
spec 84 435 3212
subst 27220 1539 27205 27221 27218
subst 27213 1539 27214 27219 27222
subst 27213 27214 27143 27215 27223
refl 27210
law 27225
subst 27212 27205 27143 27224 27226
+ 1 27207
= 27208 27228
refl 27206
law 27230
subst 27229 59 64 3202 27231
subst 27209 27210 27144 27227 27232
spec 72 7780 7620
subst 27204 27206 27144 27233 27234
= 25528 70
= 973 1
* 14271 1
= 26874 1
+ 55 6067
= 26876 1
+ 1 6067
= 26878 8
refl 27242
law 27244
subst 27243 6067 7780 26670 27245
+ 1 6317
= 26876 27247
refl 27240
law 27249
subst 27248 55 1 3353 27250
subst 27241 27242 27201 27246 27251
spec 25703 1 25704
subst 27239 27240 27201 27252 27253
= 973 64
refl 24931
law 27256
subst 27255 634 14271 25440 27257
subst 27237 27238 27201 27254 27258
refl 25521
law 27260
subst 27236 24931 27201 27259 27261
subst 27200 27202 27144 27235 27262
subst 27199 25521 27144 27263 25882
subst 27142 27145 26918 27198 27264
refl 27139
law 27266
subst 27141 25522 26918 27265 27267
* 1 25529
= 25530 27269
refl 25523
law 27271
subst 27270 844 7059 9600 27272
subst 26917 27139 26919 27268 27273
subst 26917 26919 26153 27138 27274
refl 25527
law 27276
subst 26916 25523 26153 27275 27277
subst 25534 26514 26162 26914 27278
subst 25534 26162 26157 26513 27279
subst 26158 25527 26157 27280 27277
* 5 14754
* 1 27282
+ 27283 6097
+ 27143 27284
+ 64 27285
+ 112 127
* 27286 27287
* 17 6098
* 5 27289
+ 27290 6168
+ 20049 27291
+ 3126 27292
* 27293 21668
= 27294 1
+ 22196 26143
+ 27296 26187
+ 26171 17940
+ 27298 26192
= 27299 1
+ 27298 1
= 27301 26250
spec 26572 26143 26573
spec 27302 26187 27303
subst 27300 26197 26157 26248 27304
* 64 27287
* 27285 27287
+ 27306 27307
* 3126 21668
* 27292 21668
+ 27309 27310
= 27311 1
+ 27296 27307
+ 27298 27310
= 27314 27301
= 27310 1
+ 26137 26145
+ 27317 26262
+ 26173 26164
+ 27319 26267
= 27320 1
+ 27319 1
= 27322 26316
* 112 17941
* 17 27324
+ 27325 5
+ 27326 1
+ 27325 8
= 27327 27328
all 27329
spec 23 26137 3030
spec 27330 26145 27331
spec 27323 26262 27332
subst 27321 26279 26187 26314 27333
* 27143 27287
* 27284 27287
+ 27335 27336
* 20049 21668
* 27291 21668
+ 27338 27339
= 27340 1
+ 27317 27336
+ 27319 27339
= 27343 27322
= 27339 1
+ 26140 26148
+ 27346 26336
+ 26176 26167
+ 27348 26341
= 27349 1
+ 27348 1
= 27351 26383
* 435 6126
* 112 27353
* 17 27354
+ 27355 5
+ 27356 1
+ 27355 8
= 27357 27358
all 27359
spec 23 26140 3030
spec 27360 26148 27361
spec 27352 26336 27362
subst 27350 26360 26262 26381 27363
* 27283 27287
* 6097 27287
+ 27365 27366
* 27290 21668
* 6168 21668
+ 27368 27369
= 27370 1
+ 27346 27366
+ 27348 27369
= 27373 27351
= 27369 1
* 6097 127
+ 26791 27376
+ 26793 18159
= 27378 1
+ 26142 27376
+ 26179 18159
= 27381 26216
= 18159 1
* 1 27051
= 18170 59
= 18169 1
subst 27386 27046 26149 27050 27052
refl 27384
law 27388
subst 27385 27051 26149 27387 27389
spec 26821 127 26822
subst 27383 27384 26150 27390 27391
refl 27380
law 27393
subst 27382 27376 26150 27392 27394
+ 1 18159
= 27378 27396
refl 27377
law 27398
subst 27397 26791 26142 26824 27399
subst 27379 27380 26336 27395 27400
* 6168 128
+ 26793 26819
= 27402 27403
* 7168 8
* 7168 5
+ 27406 18193
= 27405 27407
all 27408
spec 74 6097 3030
spec 27409 112 27410
spec 27404 127 27411
subst 27375 27377 26336 27401 27412
refl 27372
law 27414
subst 27374 27366 26336 27413 27415
+ 1 27369
= 27370 27417
= 27368 1
* 27283 112
* 27283 127
+ 27420 27421
* 27290 127
* 27290 435
+ 27423 27424
= 27425 1
+ 26140 27421
+ 26176 27424
= 27428 26214
= 27424 1
* 27282 127
* 1 27431
* 27289 435
* 5 27433
= 27434 59
= 27433 1
* 14754 127
* 5 27437
* 6098 435
* 17 27439
= 27440 70
= 27439 1
* 435 15202
* 583 17941
= 27444 1
* 4285 583
* 14754 1
* 435 6349
= 27447 27448
spec 26977 435 26978
spec 27449 583 27450
* 14891 583
* 26965 590
= 27453 6258
refl 27452
law 27455
subst 27454 14891 4285 27168 27456
= 1 27453
* 26965 1
* 583 6067
= 27459 27460
spec 17995 127 17996
spec 27461 583 27462
subst 27458 27452 27443 27463 27456
subst 27445 27452 27446 27457 27464
subst 27445 27446 26146 27451 27465
* 435 26623
* 583 18175
= 27468 6349
refl 27467
law 27470
subst 27469 26623 15202 26984 27471
* 6098 1
* 583 6266
= 27473 27474
spec 17995 583 17996
spec 27475 127 27476
subst 27442 27467 27443 27472 27477
subst 27442 27443 26146 27466 27478
refl 27438
law 27480
subst 27441 27437 26146 27479 27481
* 27289 1
* 17 27473
= 27483 27484
spec 3210 14754 3211
spec 27485 127 27486
subst 27436 27438 26147 27482 27487
refl 27432
law 27489
subst 27435 27431 26147 27488 27490
* 27290 1
* 5 27483
= 27492 27493
spec 85 27282 3194
spec 27494 127 27495
subst 27430 27432 26148 27491 27496
refl 27427
law 27498
subst 27429 27421 26148 27497 27499
+ 1 27424
= 27425 27501
= 27423 1
* 27282 112
* 1 27504
* 27289 127
* 5 27506
= 27507 59
= 27506 1
* 14754 112
* 5 27510
* 6098 127
* 17 27512
= 27513 70
= 27512 1
* 435 4279
* 583 26807
= 27517 6349
refl 27516
law 27519
subst 27518 4279 14005 26810 27520
spec 27475 112 27476
subst 27515 27516 26605 27521 27522
subst 27515 26605 26138 26638 27523
refl 27511
law 27525
subst 27514 27510 26138 27524 27526
spec 27485 112 27486
subst 27509 27511 26139 27527 27528
refl 27505
law 27530
subst 27508 27504 26139 27529 27531
spec 27494 112 27495
subst 27503 27505 26140 27532 27533
refl 27422
law 27535
subst 27502 27420 26140 27534 27536
subst 27426 27427 27346 27500 27537
* 27290 128
+ 27423 27492
= 27539 27540
* 112 6126
* 17 27542
* 27543 8
* 27543 5
* 27543 1
+ 27545 27546
= 27544 27547
all 27548
spec 74 27283 3030
spec 27549 112 27550
spec 27541 127 27551
subst 27419 27422 27346 27538 27552
refl 27367
law 27554
subst 27418 27365 27346 27553 27555
subst 27371 27372 27347 27416 27556
* 27291 1
+ 27492 26819
= 27558 27559
+ 27543 5
* 27561 1
+ 27546 59
= 27562 27563
all 27564
spec 80 27283 3030
spec 27565 6097 27566
spec 27560 27287 27567
subst 27345 27367 27347 27557 27568
subst 27345 27347 26262 27364 27569
refl 27342
law 27571
subst 27344 27336 26262 27570 27572
+ 1 27339
= 27340 27574
= 27338 1
* 27143 112
+ 27577 27150
* 20049 127
+ 27579 27152
= 27580 1
+ 26137 27150
+ 26173 27152
= 27583 26207
refl 27582
law 27585
subst 27584 27150 26145 27182 27586
= 27580 27186
= 27579 1
* 1 26702
* 18006 127
* 5 27591
= 27592 59
= 27591 1
subst 27594 26696 26136 26701 26703
refl 27590
law 27596
subst 27593 26702 26136 27595 27597
spec 27179 112 27180
subst 27589 27590 26137 27598 27599
refl 27578
law 27601
subst 27588 27577 26137 27600 27602
subst 27581 27582 27317 27587 27603
* 20049 128
+ 27579 27177
= 27605 27606
* 20055 8
* 20055 5
* 20055 1
+ 27609 27610
= 27608 27611
all 27612
spec 74 27143 3030
spec 27613 112 27614
spec 27607 127 27615
subst 27576 27578 27317 27604 27616
refl 27337
law 27618
subst 27575 27335 27317 27617 27619
subst 27341 27342 27318 27573 27620
* 27292 1
+ 27177 27558
= 27622 27623
+ 20055 5
* 27625 1
+ 27610 59
= 27626 27627
all 27628
spec 80 27143 3030
spec 27629 27284 27630
spec 27624 27287 27631
subst 27316 27337 27318 27621 27632
subst 27316 27318 26187 27334 27633
refl 27313
law 27635
subst 27315 27307 26187 27634 27636
+ 1 27310
= 27311 27638
= 27309 1
+ 21666 27149
+ 21984 18158
= 27642 1
+ 22196 27149
+ 26171 18158
= 27645 26200
refl 27644
law 27647
subst 27646 27149 26143 27188 27648
+ 1 18158
= 27642 27650
refl 27641
law 27652
subst 27651 21666 22196 22200 27653
subst 27643 27644 27296 27649 27654
* 3126 128
+ 21984 3191
= 27656 27657
spec 4100 112 4101
spec 27658 127 27659
subst 27640 27641 27296 27655 27660
refl 27308
law 27662
subst 27639 27306 27296 27661 27663
subst 27312 27313 27297 27637 27664
* 27293 1
+ 3191 27622
= 27666 27667
spec 4131 27285 4132
spec 27668 27287 27669
subst 27295 27308 27297 27665 27670
subst 27295 27297 26157 27305 27671
* 27286 892
* 27293 1686
= 27674 27666
spec 14343 112 14344
refl 27673
law 27677
subst 27675 892 27287 27676 27678
* 1 1686
= 25519 27680
= 25518 1
* 26842 27201
* 18227 26842
= 27684 1
+ 27144 27284
+ 27146 1
+ 20049 1
+ 3126 27688
= 27687 27689
spec 4041 27143 4042
spec 27690 27284 27691
* 6096 27201
+ 27202 27693
* 6167 26842
+ 27203 27695
= 27696 1
+ 27144 27693
+ 27146 27695
= 27699 27687
= 27695 1
+ 6097 27283
+ 1 6168
= 6170 27703
spec 15 6097 3030
spec 27704 27283 27705
* 6096 7780
+ 26661 27707
* 6167 6096
+ 18232 27709
= 27710 1
+ 6097 27707
+ 6168 27709
= 27713 6170
= 27709 1
* 5 27005
* 17 6099
= 27717 1
* 64 14754
spec 3193 14754 3195
* 59 14754
* 69 6098
= 27722 7370
refl 27721
law 27724
subst 27723 59 64 3202 27725
= 1 27722
spec 84 14754 3212
subst 27727 27721 27716 27728 27725
subst 27718 27721 27719 27726 27729
subst 27718 27719 27283 27720 27730
* 583 7780
* 5 27732
* 590 6096
* 17 27734
= 27735 70
= 27734 1
* 1 26965
* 5 6773
= 27739 59
refl 27738
law 27741
subst 27740 26965 14754 26969 27742
* 6342 435
spec 6346 435 6347
* 6349 435
* 4848 583
= 27747 6342
refl 27746
law 27749
subst 27748 6349 6342 6354 27750
= 1 27747
spec 6361 435 6362
subst 27752 27746 27732 27753 27750
subst 27737 27746 27744 27751 27754
subst 27737 27744 27738 27745 27755
subst 27737 27738 27005 27743 27756
refl 27733
law 27758
subst 27736 27732 27005 27757 27759
spec 6314 7780 6315
subst 27715 27733 27716 27760 27761
subst 27715 27716 27283 27731 27762
refl 27712
law 27764
subst 27714 27707 27283 27763 27765
+ 1 27709
= 27710 27767
refl 27708
law 27769
subst 27768 26661 6097 26856 27770
subst 27711 27712 27702 27766 27771
* 6167 8
+ 18232 6312
= 27773 27774
* 7167 8
* 7167 5
+ 27777 18184
= 27776 27778
all 27779
spec 74 6096 3030
spec 27780 1 27781
spec 27775 7780 27782
subst 27701 27708 27702 27772 27783
subst 27701 27702 27284 27706 27784
refl 27698
law 27786
subst 27700 27693 27284 27785 27787
+ 1 27695
= 27696 27789
refl 27694
law 27791
subst 27790 27202 27144 27235 27792
subst 27697 27698 27686 27788 27793
spec 26868 27201 26869
subst 27685 27694 27686 27794 27795
subst 27685 27686 27286 27692 27796
* 26842 24931
* 18227 973
= 27799 26866
refl 27798
law 27801
subst 27800 24931 27201 27259 27802
* 1 973
= 25518 27804
refl 24932
law 27806
subst 27805 973 26842 26895 27807
subst 27682 27798 27683 27803 27808
subst 27682 27683 27286 27797 27809
refl 24933
law 27811
subst 27681 24932 27286 27810 27812
subst 25520 27673 27288 27679 27813
subst 25520 27288 26157 27672 27814
subst 25520 26157 25527 27281 27815
subst 25520 25527 17934 26135 27816
mp 24934 25517 27817
mp 24930 3030 27818
intro 27819
gen 27820
mp 17802 17803 27821
intro 27822
dne 27823
mp 24899 3030 27824
intro 27825
gen 27826
mp 17802 17803 27827
intro 27828
dne 27829
mp 24866 3030 27830
intro 27831
gen 27832
mp 17802 17803 27833
intro 27834
dne 27835
intro 27836
intro 27837
intro 27838
gen 27839
gen 27840
gen 27841
gen 27842
gen 27843
mp 1724 24841 27844
intro 27845
mp 1211 3030 3030
intro 27847
intro 27848
mp 1213 3030 27849
intro 27850
dne 27851
spec 1106 112 3030
mp 1034 27853 3030
intro 27854
mp 1108 27852 27855
= 24542 112
= 24543 127
* 14889 590
= 27859 435
* 14891 761
= 27861 583
* 26965 794
= 27863 1
= 18452 1122
imp 27865 89
all 27866
imp 27867 89
+ 1127 794
= 17 27869
imp 27870 89
all 27871
imp 27872 89
imp 27873 89
imp 27868 27874
imp 27875 89
imp 27876 89
imp 1118 27877
imp 27878 89
imp 27879 89
imp 247 27880
imp 27881 89
imp 27882 89
all 27883
imp 27884 89
imp 27885 89
all 27886
imp 27887 89
= 18587 2598
imp 27889 89
all 27890
imp 27891 89
+ 2603 894
= 17 27893
imp 27894 89
all 27895
imp 27896 89
imp 27897 89
imp 27892 27898
imp 27899 89
imp 27900 89
imp 2595 27901
imp 27902 89
imp 27903 89
imp 247 27904
imp 27905 89
imp 27906 89
all 27907
imp 27908 89
imp 27909 89
all 27910
imp 27911 89
= 736 2598
imp 27913 89
all 27914
imp 27915 89
+ 2603 112
= 17 27917
imp 27918 89
all 27919
imp 27920 89
imp 27921 89
imp 27916 27922
imp 27923 89
imp 27924 89
imp 2595 27925
imp 27926 89
imp 27927 89
imp 247 27928
imp 27929 89
imp 27930 89
all 27931
imp 27932 89
imp 27933 89
all 27934
imp 27935 89
= 590 1
imp 27936 27937
imp 27912 27938
= 736 5650
imp 27940 89
all 27941
imp 27942 89
+ 5655 112
= 17 27944
imp 27945 89
all 27946
imp 27947 89
imp 27948 89
imp 27943 27949
imp 27950 89
imp 27951 89
imp 5648 27952
imp 27953 89
imp 27954 89
imp 247 27955
imp 27956 89
imp 27957 89
all 27958
imp 27959 89
imp 27960 89
all 27961
imp 27962 89
imp 27963 104
imp 5675 27964
all 27965
spec 1441 894 3030
spec 27966 583 27967
spec 27939 17 27968
mp 27888 27969 3030
mp 1147 27970 3030
subst 7826 583 17 27971 7833
* 7780 794
= 27973 112
= 2764 1159
imp 27975 89
all 27976
imp 27977 89
+ 1164 761
= 17 27979
imp 27980 89
all 27981
imp 27982 89
imp 27983 89
imp 27978 27984
imp 27985 89
imp 27986 89
imp 1155 27987
imp 27988 89
imp 27989 89
imp 247 27990
imp 27991 89
imp 27992 89
all 27993
imp 27994 89
imp 27995 89
all 27996
imp 27997 89
= 736 1122
imp 27999 89
all 28000
imp 28001 89
+ 1127 112
= 17 28003
imp 28004 89
all 28005
imp 28006 89
imp 28007 89
imp 28002 28008
imp 28009 89
imp 28010 89
imp 1118 28011
imp 28012 89
imp 28013 89
imp 247 28014
imp 28015 89
imp 28016 89
all 28017
imp 28018 89
imp 28019 89
all 28020
imp 28021 89
= 583 1
imp 28022 28023
imp 27888 28024
imp 27936 104
imp 2623 28026
all 28027
spec 1441 794 3030
spec 28028 435 28029
spec 28025 5 28030
mp 27998 28031 3030
mp 1184 28032 3030
subst 4344 435 5 28033 4351
* 70 794
= 28035 112
= 1097 1513
imp 28037 89
all 28038
imp 28039 89
+ 1518 590
= 17 28041
imp 28042 89
all 28043
imp 28044 89
imp 28045 89
imp 28040 28046
imp 28047 89
imp 28048 89
imp 1510 28049
imp 28050 89
imp 28051 89
imp 247 28052
imp 28053 89
imp 28054 89
all 28055
imp 28056 89
imp 28057 89
all 28058
imp 28059 89
= 2764 1478
imp 28061 89
all 28062
imp 28063 89
+ 1483 761
= 17 28065
imp 28066 89
all 28067
imp 28068 89
imp 28069 89
imp 28064 28070
imp 28071 89
imp 28072 89
imp 1475 28073
imp 28074 89
imp 28075 89
imp 247 28076
imp 28077 89
imp 28078 89
all 28079
imp 28080 89
imp 28081 89
all 28082
imp 28083 89
= 435 1
imp 19368 28085
imp 28084 28086
imp 19312 104
imp 1184 28088
all 28089
spec 1441 590 3030
spec 28090 127 28091
spec 28087 1 28092
mp 28060 28093 3030
imp 582 286
all 28095
all 28096
s 2346
= 633 28098
imp 28099 89
all 28100
imp 28101 89
* 1 28098
+ 28103 127
= 17 28104
imp 28105 89
all 28106
imp 28107 89
imp 28108 89
imp 28102 28109
imp 28110 89
imp 28111 89
imp 28097 28112
imp 28113 89
imp 28114 89
imp 247 28115
imp 28116 89
imp 28117 89
all 28118
imp 28119 89
imp 28120 89
all 28121
imp 28122 89
+ 794 590
= 1109 28124
= 16426 4788
= 127 761
imp 28126 28127
= 14342 13
imp 28129 4395
all 28130
spec 46 112 3030
spec 28131 590 28132
spec 28128 794 28133
+ 894 127
= 28135 1
+ 894 761
= 1 28137
refl 28124
law 28139
subst 28138 28124 894 3030 28140
subst 28136 894 28124 28141 3030
mp 28125 28134 28142
subst 28123 112 590 28143 3030
mp 17855 28094 28144
subst 9058 127 1 28145 9064
subst 28036 1 127 28146 3030
subst 27974 5 435 28034 28147
subst 27864 17 583 27972 28148
intro 28149
mp 1186 3030 3030
intro 28151
intro 28152
mp 1188 3030 28153
intro 28154
dne 28155
mp 1186 28150 28156
intro 28157
mp 999 3030 3030
intro 28159
intro 28160
mp 1188 3030 28161
intro 28162
dne 28163
mp 999 28158 28164
intro 28165
mp 1189 3030 3030
intro 28167
intro 28168
mp 1191 3030 28169
intro 28170
dne 28171
mp 1189 28166 28172
intro 28173
mp 1184 3030 3030
intro 28175
intro 28176
mp 1191 3030 28177
intro 28178
dne 28179
mp 1184 28174 28180
intro 28181
mp 1192 3030 3030
intro 28183
intro 28184
mp 1194 3030 28185
intro 28186
dne 28187
mp 1192 28182 28188
intro 28189
mp 1147 3030 3030
intro 28191
intro 28192
mp 1194 3030 28193
intro 28194
dne 28195
mp 1147 28190 28196
intro 28197
mp 1195 3030 3030
intro 28199
intro 28200
mp 1197 3030 28201
intro 28202
dne 28203
mp 1195 28198 28204
intro 28205
mp 1110 3030 3030
intro 28207
intro 28208
mp 1197 3030 28209
intro 28210
dne 28211
mp 1110 28206 28212
intro 28213
mp 1198 28214 3030
mp 27862 3030 28215
intro 28216
gen 28217
mp 1200 3030 28218
intro 28219
dne 28220
mp 27860 3030 28221
intro 28222
gen 28223
mp 1203 3030 28224
intro 28225
dne 28226
mp 27858 3030 28227
intro 28228
gen 28229
mp 1206 3030 28230
intro 28231
dne 28232
mp 27857 3030 28233
intro 28234
gen 28235
mp 1209 27856 28236
intro 28237
dne 28238
intro 28239
intro 28240
intro 28241
intro 28242
intro 28243
gen 28244
gen 28245
gen 28246
gen 28247
gen 28248
gen 28249
gen 28250
mp 1454 27846 28251
intro 28252
= 633 24750
imp 28254 89
all 28255
imp 28256 89
+ 24755 127
= 17 28258
imp 28259 89
all 28260
imp 28261 89
imp 28262 89
imp 28257 28263
imp 28264 89
imp 28265 89
imp 24748 28266
imp 28267 89
imp 28268 89
imp 247 28269
imp 28270 89
imp 28271 89
all 28272
imp 28273 89
imp 28274 89
all 28275
imp 28276 89
imp 24775 104
imp 28277 28278
all 28279
all 28280
imp 1441 28281
all 28282
imp 1341 104
imp 1282 28284
all 28285
all 28286
ind 1441
spec 1343 5 3030
mp 1282 28289 3030
subst 23955 51 1 24736 28290
intro 28291
intro 28292
gen 28293
gen 28294
mp 28287 28288 28295
= 17 374
imp 28297 89
imp 999 28298
imp 28299 89
imp 28300 89
all 28301
= 169 903
imp 28303 89
all 28304
imp 28305 89
imp 28306 286
all 28307
all 28308
* 20490 5
s 28310
= 736 28311
imp 28312 89
all 28313
imp 28314 89
* 1 28311
+ 28316 112
= 17 28317
imp 28318 89
all 28319
imp 28320 89
imp 28321 89
imp 28315 28322
imp 28323 89
imp 28324 89
imp 28309 28325
imp 28326 89
imp 28327 89
imp 247 28328
imp 28329 89
imp 28330 89
all 28331
imp 28332 89
imp 28333 89
all 28334
imp 28335 89
= 5 642
imp 28337 89
imp 17884 28338
imp 28339 89
imp 28340 89
all 28341
imp 28342 89
imp 28336 28343
spec 1412 17 3030
spec 28344 5 28345
mp 28277 28346 3030
= 17 642
imp 28348 89
imp 17884 28349
imp 28350 89
imp 28351 89
all 28352
= 633 28311
imp 28354 89
all 28355
imp 28356 89
+ 28316 127
= 17 28358
imp 28359 89
all 28360
imp 28361 89
imp 28362 89
imp 28357 28363
imp 28364 89
imp 28365 89
imp 28309 28366
imp 28367 89
imp 28368 89
imp 247 28369
imp 28370 89
imp 28371 89
all 28372
imp 28373 89
imp 28374 89
all 28375
imp 28376 89
= 169 1043
imp 28378 89
all 28379
imp 28380 89
imp 28381 286
all 28382
all 28383
* 22295 5
s 28385
= 736 28386
imp 28387 89
all 28388
imp 28389 89
* 1 28386
+ 28391 112
= 17 28392
imp 28393 89
all 28394
imp 28395 89
imp 28396 89
imp 28390 28397
imp 28398 89
imp 28399 89
imp 28384 28400
imp 28401 89
imp 28402 89
imp 247 28403
imp 28404 89
imp 28405 89
all 28406
imp 28407 89
imp 28408 89
all 28409
imp 28410 89
= 5 24931
imp 28412 89
imp 17800 28413
imp 28414 89
imp 28415 89
all 28416
imp 28417 89
imp 28411 28418
spec 1412 112 3030
spec 28419 5 28420
mp 28377 28421 3030
= 25536 1
mp 28348 3030 3030
intro 28424
intro 28425
mp 28350 3030 28426
intro 28427
dne 28428
subst 4356 17 642 28429 6092
= 25536 24931
imp 17800 23955
imp 930 28432
imp 18736 104
imp 1820 28434
all 28435
spec 28436 5 3030
spec 28433 1 28437
= 112 639
imp 28439 89
imp 965 28440
mp 965 3030 3030
intro 28442
intro 28443
mp 28441 3030 28444
intro 28445
dne 28446
mp 965 28438 28447
mp 17884 3030 3030
intro 28449
intro 28450
mp 28350 3030 28451
intro 28452
dne 28453
mp 17884 28448 28454
refl 639
law 28456
subst 28431 5 1 28455 28457
subst 28423 642 17 28430 28458
mp 28439 3030 3030
intro 28460
intro 28461
mp 28441 3030 28462
intro 28463
dne 28464
subst 24541 639 17 28459 28465
mp 23479 3030 28466
intro 28467
gen 28468
mp 28353 28422 28469
intro 28470
dne 28471
mp 37 3030 28472
intro 28473
gen 28474
mp 28302 28347 28475
intro 28476
dne 28477
intro 28478
intro 28479
gen 28480
gen 28481
intro 28482
gen 28483
mp 28283 28296 28484
mp 1442 28253 28485
intro 28486
imp 28302 89
= 112 642
imp 28489 89
imp 17884 28490
imp 28491 89
imp 28492 89
all 28493
imp 28494 89
s 25536
= 7 28496
imp 28497 89
all 28498
imp 28499 89
* 1 28496
+ 28501 5
= 112 28502
imp 28503 89
all 28504
imp 28505 89
imp 28506 89
imp 28500 28507
imp 28508 89
imp 28509 89
all 28510
= 435 259
imp 28512 89
all 28513
imp 28514 89
imp 28515 89
imp 257 28516
imp 28517 89
imp 28518 89
all 28519
imp 28520 89
all 28521
spec 406 5 3030
spec 28522 1 28523
spec 404 112 28524
= 127 24931
imp 28526 89
imp 17800 28527
imp 28528 89
imp 28529 89
all 28530
imp 28531 89
spec 28530 1 3030
= 127 240
imp 28534 89
all 28535
imp 28536 89
imp 28537 89
imp 238 28538
imp 28539 89
= 583 259
imp 28541 89
all 28542
imp 28543 89
imp 28544 89
imp 257 28545
imp 28546 89
= 583 278
imp 28548 89
all 28549
imp 28550 89
imp 28551 89
imp 276 28552
imp 28553 89
imp 28547 28554
imp 969 28555
all 28556
all 28557
= 169 974
imp 28559 89
all 28560
imp 28561 89
+ 979 17
= 127 28563
imp 28564 89
all 28565
imp 28566 89
imp 28567 89
imp 28562 28568
imp 28569 89
imp 28570 89
imp 28558 28571
imp 28572 89
imp 28573 89
imp 28540 28574
imp 28575 89
imp 28576 89
all 28577
imp 28578 89
spec 17882 17 3030
s 3668
= 232 28581
imp 28582 89
all 28583
imp 28584 89
* 1 28581
+ 28586 51
= 112 28587
imp 28588 89
all 28589
imp 28590 89
imp 28591 89
imp 28585 28592
imp 28593 89
* 270 127
s 28595
= 269 28596
imp 28597 89
all 28598
imp 28599 89
* 1 28596
+ 28601 267
= 435 28602
imp 28603 89
all 28604
imp 28605 89
imp 28606 89
imp 28600 28607
imp 28608 89
imp 818 28609
imp 1372 28610
all 28611
all 28612
imp 28613 28510
imp 28614 89
imp 28615 89
imp 28594 28616
imp 28617 89
spec 28577 5 3030
mp 28594 3030 3030
= 7 455
imp 28621 89
all 28622
imp 28623 89
* 1 455
+ 28625 5
= 583 28626
imp 28627 89
all 28628
imp 28629 89
imp 28630 89
imp 28624 28631
imp 28632 89
+ 28098 1
* 22732 435
s 28635
= 28634 28636
imp 28637 89
all 28638
imp 28639 89
* 1 28636
+ 28641 2346
= 583 28642
imp 28643 89
all 28644
imp 28645 89
imp 28646 89
imp 28640 28647
imp 28648 89
imp 28633 28649
imp 22688 28650
* 270 583
s 28652
= 269 28653
imp 28654 89
all 28655
imp 28656 89
* 1 28653
+ 28658 267
= 590 28659
imp 28660 89
all 28661
imp 28662 89
imp 28663 89
imp 28657 28664
imp 28665 89
imp 599 28666
imp 28381 28667
all 28668
spec 28669 5 3030
spec 28651 1 28670
= 2662 938
imp 28672 89
all 28673
imp 28674 89
= 2544 5
imp 28676 89
all 28677
imp 28678 89
= 736 5
imp 28680 89
all 28681
imp 28682 89
imp 28679 28683
imp 22657 28684
imp 108 23487
imp 2088 28686
all 28687
spec 125 6 3030
spec 28688 583 28689
spec 28685 844 28690
mp 1372 28691 3030
spec 102 583 3030
mp 28675 28692 28693
mp 24745 28671 28694
mp 818 28695 3030
intro 28696
intro 28697
gen 28698
gen 28699
mp 28613 3030 28700
mp 28509 28701 3030
intro 28702
mp 28615 28620 28703
intro 28704
mp 28618 28619 28705
intro 28706
mp 28579 28580 28707
intro 28708
mp 17884 3030 28709
+ 1377 1
* 1643 17
s 28712
= 28711 28713
imp 28714 89
all 28715
imp 28716 89
* 1 28713
+ 28718 1376
= 112 28719
imp 28720 89
all 28721
imp 28722 89
imp 28723 89
imp 28717 28724
imp 28725 89
= 633 28713
imp 28727 89
all 28728
imp 28729 89
+ 28718 127
= 112 28731
imp 28732 89
all 28733
imp 28734 89
imp 28735 89
imp 28730 28736
imp 28737 89
* 20490 112
s 28739
= 902 28740
imp 28741 89
all 28742
imp 28743 89
* 1 28740
+ 28745 435
= 127 28746
imp 28747 89
all 28748
imp 28749 89
imp 28750 89
imp 28744 28751
imp 28752 89
= 7 28740
imp 28754 89
all 28755
imp 28756 89
+ 28745 5
= 127 28758
imp 28759 89
all 28760
imp 28761 89
imp 28762 89
imp 28757 28763
imp 28764 89
imp 28765 24541
imp 28753 28766
* 22295 127
s 28768
= 169 28769
imp 28770 89
all 28771
imp 28772 89
* 1 28769
+ 28774 17
= 435 28775
imp 28776 89
all 28777
imp 28778 89
imp 28779 89
imp 28773 28780
imp 28781 89
= 7 28769
imp 28783 89
all 28784
imp 28785 89
+ 28774 5
= 435 28787
imp 28788 89
all 28789
imp 28790 89
imp 28791 89
imp 28786 28792
imp 28793 89
imp 28794 104
imp 28782 28795
all 28796
= 169 455
imp 28798 89
all 28799
imp 28800 89
+ 28625 17
= 583 28802
imp 28803 89
all 28804
imp 28805 89
imp 28806 89
imp 28801 28807
imp 28808 89
imp 28633 104
imp 28809 28810
all 28811
all 28812
= 590 533
imp 28814 89
all 28815
imp 28816 89
imp 28817 89
imp 531 28818
imp 28819 89
= 590 688
imp 28821 89
all 28822
imp 28823 89
imp 28824 89
imp 687 28825
imp 28826 89
imp 28827 104
imp 28820 28828
all 28829
all 28830
all 28831
spec 701 17 3030
spec 28832 5 28833
spec 28813 632 28834
spec 28797 112 28835
spec 28767 642 28836
mp 28738 28837 3030
= 902 634
imp 28839 89
all 28840
imp 28841 89
= 16953 844
imp 28843 89
all 28844
imp 28845 89
s 25539
= 7 28847
imp 28848 89
all 28849
imp 28850 89
* 1 28847
+ 28852 5
= 127 28853
imp 28854 89
all 28855
imp 28856 89
imp 28857 89
imp 28851 28858
imp 28859 89
+ 974 1
= 28861 28740
imp 28862 89
all 28863
imp 28864 89
+ 28745 973
= 127 28866
imp 28867 89
all 28868
imp 28869 89
imp 28870 89
imp 28865 28871
imp 28872 89
imp 28860 28873
imp 28846 28874
imp 24745 28610
all 28876
spec 28877 127 3030
spec 28875 1 28878
spec 92 632 3030
mp 28842 28879 28880
mp 28509 28881 3030
mp 28726 28838 28882
mp 28489 28710 28883
intro 28884
mp 28492 28533 28885
intro 28886
mp 28532 3030 28887
intro 28888
gen 28889
mp 28511 28525 28890
intro 28891
dne 28892
intro 28893
mp 1356 3030 3030
intro 28895
intro 28896
mp 1358 3030 28897
intro 28898
dne 28899
mp 1356 28894 28900
intro 28901
mp 851 3030 3030
intro 28903
intro 28904
mp 1358 3030 28905
intro 28906
dne 28907
mp 851 28902 28908
intro 28909
mp 1359 3030 3030
intro 28911
intro 28912
mp 1361 3030 28913
intro 28914
dne 28915
mp 1359 28910 28916
intro 28917
mp 247 3030 3030
intro 28919
intro 28920
mp 1361 3030 28921
intro 28922
dne 28923
mp 247 28918 28924
intro 28925
mp 1362 28926 3030
mp 28495 3030 28927
intro 28928
gen 28929
mp 1364 3030 28930
intro 28931
dne 28932
mp 28488 3030 28933
intro 28934
gen 28935
mp 1367 3030 28936
intro 28937
dne 28938
intro 28939
gen 28940
gen 28941
mp 1413 28487 28942
intro 28943
= 5 51
= 17 51
= 633 28581
imp 28947 89
all 28948
imp 28949 89
+ 28586 127
= 112 28951
imp 28952 89
all 28953
imp 28954 89
imp 28955 89
imp 28950 28956
imp 28957 89
= 7 28581
imp 28959 89
all 28960
imp 28961 89
+ 28586 5
= 112 28963
imp 28964 89
all 28965
imp 28966 89
imp 28967 89
imp 28962 28968
imp 28969 89
imp 28970 22292
imp 28958 28971
s 6019
= 169 28973
imp 28974 89
all 28975
imp 28976 89
* 1 28973
+ 28978 17
= 127 28979
imp 28980 89
all 28981
imp 28982 89
imp 28983 89
imp 28977 28984
imp 28985 89
= 7 28973
imp 28987 89
all 28988
imp 28989 89
+ 28978 5
= 127 28991
imp 28992 89
all 28993
imp 28994 89
imp 28995 89
imp 28990 28996
imp 28997 89
imp 28998 104
imp 28986 28999
all 29000
= 583 533
imp 29002 89
all 29003
imp 29004 89
imp 29005 89
imp 531 29006
imp 29007 89
= 583 688
imp 29009 89
all 29010
imp 29011 89
imp 29012 89
imp 687 29013
imp 29014 89
imp 29015 104
imp 29008 29016
all 29017
all 29018
all 29019
spec 701 5 3030
spec 29020 1 29021
spec 699 0 29022
spec 29001 17 29023
spec 28972 51 29024
mp 1329 29025 3030
mp 247 29026 3030
intro 29027
mp 1329 3030 3030
intro 29029
intro 29030
mp 1331 3030 29031
intro 29032
dne 29033
mp 1329 29028 29034
intro 29035
mp 289 3030 3030
intro 29037
intro 29038
mp 1331 3030 29039
intro 29040
dne 29041
mp 289 29036 29042
intro 29043
mp 1332 3030 3030
intro 29045
intro 29046
mp 1334 3030 29047
intro 29048
dne 29049
mp 1332 29044 29050
intro 29051
mp 1334 3030 28921
intro 29053
dne 29054
mp 247 29052 29055
intro 29056
mp 1335 29057 3030
mp 28946 3030 29058
intro 29059
gen 29060
mp 1337 3030 29061
intro 29062
dne 29063
mp 28945 3030 29064
intro 29065
gen 29066
mp 1340 3030 29067
intro 29068
dne 29069
intro 29070
gen 29071
mp 1344 28944 29072
intro 29073
imp 204 89
spec 630 1 3030
spec 629 5 29076
mp 29075 29077 3030
mp 186 3030 29078
intro 29079
dne 29080
intro 29081
gen 29082
gen 29083
mp 1317 29074 29084
intro 29085
imp 251 1231
= 2 17
imp 29088 89
all 29089
imp 29090 89
= 1233 435
imp 930 1291
imp 29093 89
imp 29094 89
imp 29092 29095
imp 29096 89
imp 29097 89
all 29098
imp 29099 89
imp 29100 89
all 29101
imp 29102 89
imp 29103 89
all 29104
imp 29105 89
imp 29106 89
all 29107
imp 29108 89
imp 29091 29109
imp 29110 89
imp 29087 29111
imp 29112 89
* 55 51
= 29114 1
+ 0 5
= 29116 5
+ 0 17
= 29118 17
= 29114 5
= 736 0
imp 29121 89
all 29122
imp 29123 89
imp 29124 1231
= 2 112
imp 29126 89
all 29127
imp 29128 89
= 1233 583
imp 1070 1291
imp 29131 89
imp 29132 89
imp 29130 29133
imp 29134 89
imp 29135 89
all 29136
imp 29137 89
imp 29138 89
all 29139
imp 29140 89
imp 29141 89
all 29142
imp 29143 89
imp 29144 89
all 29145
imp 29146 89
imp 29129 29147
imp 29148 89
imp 29125 29149
imp 29150 89
imp 29120 29151
imp 1402 29152
imp 301 29153
imp 1437 29154
imp 29119 29155
= 1233 112
= 633 0
imp 29158 89
all 29159
imp 29160 89
imp 29161 1231
= 2 127
imp 29163 89
all 29164
imp 29165 89
= 1233 590
imp 1796 1291
imp 29168 89
imp 29169 89
imp 29167 29170
imp 29171 89
imp 29172 89
all 29173
imp 29174 89
imp 29175 89
all 29176
imp 29177 89
imp 29178 89
all 29179
imp 29180 89
imp 29181 89
all 29182
imp 29183 89
imp 29166 29184
imp 29185 89
imp 29162 29186
imp 29187 89
imp 1284 29188
imp 999 29189
imp 1282 29190
imp 24312 29191
imp 29157 29192
all 29193
+ 0 127
= 29195 127
= 902 0
imp 29197 89
all 29198
imp 29199 89
imp 29200 1231
= 2 435
imp 29202 89
all 29203
imp 29204 89
= 1233 761
imp 1503 1291
imp 29207 89
imp 29208 89
imp 29206 29209
imp 29210 89
imp 29211 89
all 29212
imp 29213 89
imp 29214 89
all 29215
imp 29216 89
imp 29217 89
all 29218
imp 29219 89
imp 29220 89
all 29221
imp 29222 89
imp 29205 29223
imp 29224 89
imp 29201 29225
imp 29226 89
imp 1284 29227
imp 17884 29228
imp 1282 29229
imp 1258 29230
imp 29196 29231
all 29232
all 29233
= 16953 0
imp 29235 89
all 29236
imp 29237 89
imp 29238 1231
= 2 583
imp 29240 89
all 29241
imp 29242 89
= 1233 794
imp 20430 1291
imp 29245 89
imp 29246 89
imp 29244 29247
imp 29248 89
imp 29249 89
all 29250
imp 29251 89
imp 29252 89
all 29253
imp 29254 89
imp 29255 89
all 29256
imp 29257 89
imp 29258 89
all 29259
imp 29260 89
imp 29243 29261
imp 29262 89
imp 29239 29263
imp 29264 89
imp 1284 29265
imp 999 29266
imp 1282 29267
imp 930 29268
imp 29092 29269
all 29270
all 29271
all 29272
= 1097 0
imp 29274 89
all 29275
imp 29276 89
imp 29277 1102
= 2 590
imp 29279 89
all 29280
imp 29281 89
= 1233 894
imp 1282 1190
imp 29284 89
imp 29285 89
imp 1147 29286
imp 29287 89
imp 29288 89
imp 29283 29289
imp 29290 89
imp 29291 89
all 29292
imp 29293 89
imp 29294 89
all 29295
imp 29296 89
imp 29297 89
all 29298
imp 29299 89
imp 29300 89
all 29301
imp 29302 89
imp 29282 29303
imp 29304 89
imp 29278 29305
imp 29306 89
imp 1096 29307
imp 999 29308
imp 1282 29309
imp 1070 29310
imp 29130 29311
all 29312
all 29313
all 29314
all 29315
spec 24492 0 24493
spec 29316 51 29317
spec 29273 5 29318
spec 29234 1 29319
spec 29194 51 29320
spec 29156 1 29321
spec 3 5 3030
mp 29117 29322 29323
mp 843 29324 3030
mp 301 29325 3030
mp 843 29326 3030
* 233 51
= 29328 1
= 29328 52
refl 29114
law 29331
subst 29330 55 1 3353 29332
subst 29329 52 1 4156 29333
mp 29115 29327 29334
mp 29113 3030 29335
intro 29336
gen 29337
mp 887 24243 29338
intro 29339
dne 29340
gen 29341
mp 1313 29086 29342
intro 29343
spec 181 583 3030
= 2662 5
imp 29346 89
all 29347
imp 29348 89
= 2764 5
imp 29350 89
all 29351
imp 29352 89
imp 29349 29353
imp 22016 29354
= 18452 17
imp 29356 89
all 29357
imp 29358 89
= 18452 5
imp 29360 89
all 29361
imp 29362 89
imp 108 29363
imp 29359 29364
all 29365
spec 125 844 3030
spec 29366 435 29367
spec 29355 583 29368
mp 1101 29369 3030
mp 1108 29370 27855
mp 24446 29345 29371
intro 29372
dne 29373
intro 29374
mp 1103 3030 29375
+ 761 583
= 29377 794
imp 18736 2847
imp 29379 89
imp 29380 89
imp 16789 29381
imp 29382 89
imp 29383 89
imp 20430 29384
imp 29385 89
imp 29386 89
imp 29378 29387
imp 29388 89
imp 29389 89
all 29390
imp 29391 89
imp 29392 89
all 29393
imp 29394 89
imp 29395 89
all 29396
imp 29397 89
spec 1208 112 3030
+ 590 435
= 29400 761
imp 25763 89
imp 17800 29402
imp 29403 89
imp 29404 89
imp 1538 29405
imp 29406 89
imp 29407 89
imp 21757 29408
imp 29409 89
imp 29410 89
imp 29401 29411
imp 29412 89
imp 29413 89
all 29414
imp 29415 89
imp 29416 89
all 29417
imp 29418 89
spec 29396 17 3030
= 22504 590
imp 25755 89
imp 17884 29422
imp 29423 89
imp 29424 89
imp 1070 29425
imp 29426 89
imp 29427 89
imp 21695 29428
imp 29429 89
imp 29430 89
imp 29421 29431
imp 29432 89
imp 29433 89
all 29434
imp 29435 89
spec 29417 5 3030
spec 29434 1 3030
mp 1034 3030 3030
mp 1070 3030 3030
mp 1094 3030 3030
mp 1096 28159 3030
intro 29442
mp 1617 29441 29443
intro 29444
mp 1734 29440 29445
intro 29446
mp 1737 29439 29447
intro 29448
mp 1740 29438 29449
intro 29450
mp 29436 29437 29451
intro 29452
mp 29419 29420 29453
intro 29454
mp 29398 29399 29455
intro 29456
intro 29457
mp 1211 29376 29458
intro 29459
intro 29460
intro 29461
intro 29462
intro 29463
intro 29464
gen 29465
gen 29466
gen 29467
gen 29468
gen 29469
gen 29470
gen 29471
mp 1226 29344 29472
intro 29473
intro 22887
mp 891 3030 29475
spec 181 5 3030
imp 108 28683
imp 1731 29478
spec 28688 1 28689
spec 29479 5 29480
mp 186 29481 3030
mp 204 29482 3030
mp 24247 29477 29483
intro 29484
dne 29485
intro 29486
mp 1026 29476 29487
intro 29488
intro 29489
gen 29490
gen 29491
mp 1032 29474 29492
intro 29493
imp 1368 89
all 29495
imp 29496 89
imp 888 29497
all 29498
imp 1341 89
all 29500
imp 29501 89
ind 888
spec 29500 51 3030
mp 301 29504 3030
intro 29505
mp 29502 29503 29506
imp 24775 89
all 29508
imp 29509 89
spec 29508 58 3030
s 17804
+ 29512 1
= 29513 24750
imp 29514 89
all 29515
imp 29516 89
+ 24755 17804
= 17 29518
imp 29519 89
all 29520
imp 29521 89
imp 29522 89
imp 29517 29523
imp 29524 89
imp 29525 89
imp 24748 29526
imp 29527 89
imp 29528 89
imp 247 29529
imp 29530 89
imp 29531 89
all 29532
imp 29533 89
imp 29534 89
all 29535
imp 29536 89
imp 1402 29537
spec 884 5 3030
spec 29538 1 29539
mp 843 29540 3030
mp 882 29511 29541
intro 29542
mp 29510 3030 29543
intro 29544
gen 29545
mp 887 3030 29546
intro 29547
dne 29548
intro 29549
gen 29550
mp 29499 29507 29551
mp 889 29494 29552
intro 29553
* 634 127
s 29555
+ 29556 1
= 29557 24750
imp 29558 89
all 29559
imp 29560 89
+ 24755 29555
= 17 29562
imp 29563 89
all 29564
imp 29565 89
imp 29566 89
imp 29561 29567
imp 29568 89
imp 29569 89
imp 24748 29570
imp 29571 89
imp 29572 89
imp 247 29573
imp 29574 89
imp 29575 89
all 29576
imp 29577 89
imp 29578 89
all 29579
imp 29580 89
* 844 435
s 29582
+ 29583 1
= 29584 28311
imp 29585 89
all 29586
imp 29587 89
+ 28316 29582
= 17 29589
imp 29590 89
all 29591
imp 29592 89
imp 29593 89
imp 29588 29594
imp 29595 89
imp 29596 89
imp 28309 29597
imp 29598 89
imp 29599 89
imp 247 29600
imp 29601 89
imp 29602 89
all 29603
imp 29604 89
imp 29605 89
all 29606
imp 29607 89
= 7 452
imp 29609 89
all 29610
imp 29611 89
* 1 452
+ 29613 5
= 583 29614
imp 29615 89
all 29616
imp 29617 89
imp 29618 89
imp 29612 29619
imp 29620 89
imp 29621 266
imp 28306 29622
all 29623
all 29624
imp 29625 89
imp 29596 29626
imp 29627 89
imp 29628 89
all 29629
imp 29630 89
imp 29631 89
all 29632
imp 599 266
imp 28381 29634
all 29635
all 29636
imp 29637 89
imp 28399 29638
imp 29639 89
imp 29640 89
all 29641
imp 29642 89
imp 29643 89
all 29644
imp 29645 89
* 369 17
= 794 763
imp 29648 89
all 29649
imp 29650 89
imp 29651 89
imp 760 29652
imp 29653 89
imp 29654 266
imp 754 29655
all 29656
all 29657
imp 29658 89
imp 750 29659
imp 29660 89
imp 29661 89
all 29662
imp 29663 89
imp 29664 89
all 29665
imp 29666 89
all 29667
all 29668
spec 786 5 3030
spec 29669 1 29670
spec 784 369 29671
spec 29646 29647 29672
* 938 583
s 29674
+ 29675 1
= 29676 28386
imp 29677 89
all 29678
imp 29679 89
+ 28391 29674
= 17 29681
imp 29682 89
all 29683
imp 29684 89
imp 29685 89
imp 29680 29686
imp 29687 89
imp 29688 89
imp 28384 29689
imp 29690 89
imp 29691 89
imp 247 29692
imp 29693 89
imp 29694 89
all 29695
imp 29696 89
imp 29697 89
all 29698
imp 29699 89
* 903 590
s 29701
+ 29702 1
= 29703 23385
imp 29704 89
all 29705
imp 29706 89
+ 23390 29701
= 17 29708
imp 29709 89
all 29710
imp 29711 89
imp 29712 89
imp 29707 29713
imp 29714 89
imp 29715 89
imp 23383 29716
imp 29717 89
imp 29718 89
imp 247 29719
imp 29720 89
imp 29721 89
all 29722
imp 29723 89
imp 29724 89
all 29725
imp 29726 89
= 112 240
imp 29728 89
all 29729
imp 29730 89
imp 29731 89
imp 238 29732
imp 29733 89
= 435 278
imp 29735 89
all 29736
imp 29737 89
imp 29738 89
imp 276 29739
imp 29740 89
imp 28518 29741
imp 28381 29742
all 29743
all 29744
= 112 29681
imp 29746 89
all 29747
imp 29748 89
imp 29749 89
imp 29680 29750
imp 29751 89
imp 29752 89
imp 29745 29753
imp 29754 89
imp 29755 89
imp 29734 29756
imp 29757 89
imp 29758 89
all 29759
imp 29760 89
spec 29725 5 3030
spec 29759 1 3030
= 232 28973
imp 29764 89
all 29765
imp 29766 89
+ 28978 51
= 127 29768
imp 29769 89
all 29770
imp 29771 89
imp 29772 89
imp 29767 29773
imp 29774 89
= 302 844
imp 29776 89
all 29777
imp 29778 89
s 6022
= 7 29780
imp 29781 89
all 29782
imp 29783 89
* 1 29780
+ 29785 5
= 435 29786
imp 29787 89
all 29788
imp 29789 89
imp 29790 89
imp 29784 29791
imp 29792 89
imp 29793 28970
imp 4367 29794
spec 29624 0 3030
spec 29795 51 29796
spec 306 435 3030
mp 29779 29797 29798
mp 29775 29799 3030
mp 247 3030 29800
= 5 590
imp 29802 89
* 270 435
s 29804
= 269 29805
imp 29806 89
all 29807
imp 29808 89
* 1 29805
+ 29810 267
= 583 29811
imp 29812 89
all 29813
imp 29814 89
imp 29815 89
imp 29809 29816
imp 29817 89
= 23366 903
imp 29819 89
all 29820
imp 29821 89
= 22733 1043
imp 29823 89
all 29824
imp 29825 89
* 22732 583
s 29827
= 7 29828
imp 29829 89
all 29830
imp 29831 89
* 1 29828
+ 29833 5
= 590 29834
imp 29835 89
all 29836
imp 29837 89
imp 29838 89
imp 29832 29839
imp 29840 89
* 22732 127
s 29842
= 7 29843
imp 29844 89
all 29845
imp 29846 89
* 1 29843
+ 29848 5
= 435 29849
imp 29850 89
all 29851
imp 29852 89
imp 29853 89
imp 29847 29854
imp 29855 89
imp 29841 29856
imp 29826 29857
imp 770 29621
imp 23380 29859
all 29860
spec 29861 6 3030
spec 29858 58 29862
= 22733 6
imp 29864 89
all 29865
imp 29866 89
imp 28683 29867
spec 175 6 3030
spec 29868 590 29869
mp 969 29870 3030
mp 29822 29863 29871
= 736 794
imp 29873 89
all 29874
imp 29875 89
* 369 583
s 29877
= 7 29878
imp 29879 89
all 29880
imp 29881 89
* 1 29878
+ 29883 5
= 590 29884
imp 29885 89
all 29886
imp 29887 89
imp 29888 89
imp 29882 29889
imp 29890 89
= 28634 29828
imp 29892 89
all 29893
imp 29894 89
+ 29833 2346
= 590 29896
imp 29897 89
all 29898
imp 29899 89
imp 29900 89
imp 29895 29901
imp 29902 89
imp 29891 29903
imp 29876 29904
* 270 590
s 29906
= 269 29907
imp 29908 89
all 29909
imp 29910 89
* 1 29907
+ 29912 267
= 761 29913
imp 29914 89
all 29915
imp 29916 89
imp 29917 89
imp 29911 29918
imp 29919 89
imp 770 29920
imp 898 29921
all 29922
spec 29923 5 3030
spec 29905 1 29924
mp 969 29925 3030
all 29861
imp 1917 804
all 29928
all 29929
= 736 1043
imp 29931 89
all 29932
imp 29933 89
imp 695 29891
imp 29934 29935
imp 29930 29936
* 168 794
s 29938
= 7 29939
imp 29940 89
all 29941
imp 29942 89
* 1 29939
+ 29944 5
= 894 29945
imp 29946 89
all 29947
imp 29948 89
imp 29949 89
imp 29943 29950
imp 29951 89
imp 29952 770
imp 1583 29953
all 29954
all 29955
imp 29621 770
imp 23380 29957
imp 29956 29958
all 29959
* 168 894
s 29961
= 7 29962
imp 29963 89
all 29964
imp 29965 89
* 1 29962
+ 29967 5
= 1035 29968
imp 29969 89
all 29970
imp 29971 89
imp 29972 89
imp 29966 29973
imp 29974 89
imp 29975 803
imp 582 29976
all 29977
all 29978
imp 599 803
imp 811 29980
imp 29979 29981
all 29982
all 29983
* 168 1035
s 29985
= 7 29986
imp 29987 89
all 29988
imp 29989 89
* 1 29986
+ 29991 5
= 1156 29992
imp 29993 89
all 29994
imp 29995 89
imp 29996 89
imp 29990 29997
imp 29998 89
= 894 592
imp 30000 89
all 30001
imp 30002 89
imp 30003 89
imp 589 30004
imp 30005 89
imp 29999 30006
imp 582 30007
all 30008
all 30009
= 761 714
imp 30011 89
all 30012
imp 30013 89
imp 30014 89
imp 712 30015
imp 30016 89
imp 30017 29952
imp 811 30018
imp 30010 30019
all 30020
all 30021
all 30022
* 168 1156
s 30024
= 7 30025
imp 30026 89
all 30027
imp 30028 89
* 1 30025
+ 30030 5
= 1119 30031
imp 30032 89
all 30033
imp 30034 89
imp 30035 89
imp 30029 30036
imp 30037 89
imp 30038 599
imp 582 30039
all 30040
all 30041
imp 818 29975
imp 811 30043
imp 30042 30044
all 30045
all 30046
all 30047
all 30048
= 1148 796
imp 30050 89
all 30051
imp 30052 89
imp 30053 89
imp 793 30054
imp 30055 89
imp 30056 599
imp 582 30057
all 30058
all 30059
= 1156 592
imp 30061 89
all 30062
imp 30063 89
imp 30064 89
imp 589 30065
imp 30066 89
imp 818 30067
imp 811 30068
imp 30060 30069
all 30070
all 30071
all 30072
all 30073
all 30074
spec 827 435 3030
spec 30075 127 30076
spec 30049 112 30077
spec 30023 17 30078
spec 29984 938 30079
spec 29960 5 30080
spec 29937 1 30081
mp 29927 30082 3030
mp 28306 30083 3030
mp 266 30084 3030
mp 29621 29926 30085
mp 29818 29872 30086
intro 30087
= 25 761
imp 30089 89
all 30090
imp 30091 89
imp 23955 89
imp 30093 28683
imp 121 30094
spec 210 5 3030
spec 30095 590 30096
= 736 6
imp 30098 89
all 30099
imp 30100 89
imp 30101 121
spec 338 5 3030
spec 30102 590 30103
mp 28306 30104 3030
mp 30092 30097 30105
mp 29803 30106 3030
mp 969 30088 30107
mp 285 3030 30108
intro 30109
* 6 17
s 30111
+ 30112 1
* 3020 127
s 30114
= 30113 30115
imp 30116 89
all 30117
imp 30118 89
* 1 30115
+ 30120 30111
= 435 30121
imp 30122 89
all 30123
imp 30124 89
imp 30125 89
imp 30119 30126
imp 30127 89
subst 20369 5 590 3030 20461
+ 1045 1
* 1921 127
s 30131
= 30130 30132
imp 30133 89
all 30134
imp 30135 89
* 1 30132
+ 30137 1044
= 435 30138
imp 30139 89
all 30140
imp 30141 89
imp 30142 89
imp 30136 30143
imp 30144 89
= 7 24935
imp 30146 89
all 30147
imp 30148 89
* 1 24935
+ 30150 5
= 127 30151
imp 30152 89
all 30153
imp 30154 89
imp 30155 89
imp 30149 30156
imp 30157 89
= 1097 24935
imp 30159 89
all 30160
imp 30161 89
+ 30150 590
= 127 30163
imp 30164 89
all 30165
imp 30166 89
imp 30167 89
imp 30162 30168
imp 30169 89
= 2764 24961
imp 30171 89
all 30172
imp 30173 89
* 1 24961
+ 30175 761
= 435 30176
imp 30177 89
all 30178
imp 30179 89
imp 30180 89
imp 30174 30181
imp 30182 89
= 7 24961
imp 30184 89
all 30185
imp 30186 89
+ 30175 5
= 435 30188
imp 30189 89
all 30190
imp 30191 89
imp 30192 89
imp 30187 30193
imp 30194 89
imp 30195 27937
imp 30183 30196
= 169 18321
imp 30198 89
all 30199
imp 30200 89
* 1 18321
+ 30202 17
= 583 30203
imp 30204 89
all 30205
imp 30206 89
imp 30207 89
imp 30201 30208
imp 30209 89
= 7 18321
imp 30211 89
all 30212
imp 30213 89
+ 30202 5
= 583 30215
imp 30216 89
all 30217
imp 30218 89
imp 30219 89
imp 30214 30220
imp 30221 89
imp 30222 104
imp 30210 30223
all 30224
= 169 29878
imp 30226 89
all 30227
imp 30228 89
+ 29883 17
= 590 30230
imp 30231 89
all 30232
imp 30233 89
imp 30234 89
imp 30229 30235
imp 30236 89
imp 29891 104
imp 30237 30238
all 30239
all 30240
= 761 533
imp 30242 89
all 30243
imp 30244 89
imp 30245 89
imp 531 30246
imp 30247 89
= 761 688
imp 30249 89
all 30250
imp 30251 89
imp 30252 89
imp 687 30253
imp 30254 89
imp 30255 104
imp 30248 30256
all 30257
all 30258
all 30259
spec 701 112 3030
spec 30260 17 30261
spec 30241 590 30262
spec 30225 583 30263
spec 30197 1 30264
* 903 435
s 30266
= 1097 30267
imp 30268 89
all 30269
imp 30270 89
* 1 30267
+ 30272 590
= 583 30273
imp 30274 89
all 30275
imp 30276 89
imp 30277 89
imp 30271 30278
imp 30279 89
= 2764 903
imp 30281 89
all 30282
imp 30283 89
= 18452 1043
imp 30285 89
all 30286
imp 30287 89
* 1043 583
s 30289
= 7 30290
imp 30291 89
all 30292
imp 30293 89
* 1 30290
+ 30295 5
= 590 30296
imp 30297 89
all 30298
imp 30299 89
imp 30300 89
imp 30294 30301
imp 30302 89
imp 30303 30195
imp 30288 30304
spec 29861 590 3030
spec 30305 583 30306
spec 92 938 3030
mp 30284 30307 30308
mp 30280 30309 3030
mp 30170 30265 30310
= 169 496
imp 30312 89
all 30313
imp 30314 89
* 1 496
+ 30316 17
= 435 30317
imp 30318 89
all 30319
imp 30320 89
imp 30321 89
imp 30315 30322
imp 30323 89
subst 30324 5 590 3030 3030
mp 30158 30311 30325
subst 30145 583 1 30326 3030
subst 30128 590 5 30129 30327
mp 285 3030 30328
intro 30329
mp 29803 30110 30330
intro 30331
dne 30332
intro 30333
intro 30334
gen 30335
gen 30336
mp 28309 3030 30337
mp 29596 30338 3030
intro 30339
mp 29599 29801 30340
intro 30341
mp 29602 29763 30342
intro 30343
mp 29761 29762 30344
intro 30345
intro 30346
mp 29625 3030 3030
intro 30348
intro 30349
mp 29627 3030 30350
intro 30351
dne 30352
mp 29625 30347 30353
intro 30354
mp 29596 3030 3030
intro 30356
intro 30357
mp 29627 3030 30358
intro 30359
dne 30360
mp 29596 30355 30361
intro 30362
mp 29628 30363 3030
mp 29727 3030 30364
intro 30365
gen 30366
mp 29630 3030 30367
intro 30368
dne 30369
mp 29700 3030 30370
intro 30371
gen 30372
mp 29633 29673 30373
intro 30374
dne 30375
intro 30376
mp 750 3030 3030
intro 30378
intro 30379
mp 833 3030 30380
intro 30381
dne 30382
mp 750 30377 30383
intro 30384
mp 831 3030 3030
intro 30386
intro 30387
mp 833 3030 30388
intro 30389
dne 30390
mp 831 30385 30391
intro 30392
mp 834 3030 3030
intro 30394
intro 30395
mp 836 3030 30396
intro 30397
dne 30398
mp 834 30393 30399
intro 30400
mp 836 3030 28921
intro 30402
dne 30403
mp 247 30401 30404
intro 30405
mp 837 30406 3030
mp 29608 3030 30407
intro 30408
gen 30409
mp 839 3030 30410
intro 30411
dne 30412
mp 29581 3030 30413
intro 30414
gen 30415
mp 842 3030 30416
intro 30417
dne 30418
intro 30419
gen 30420
gen 30421
mp 885 29554 30422
intro 30423
* 369 590
s 30425
= 7 30426
imp 30427 89
all 30428
imp 30429 89
* 1 30426
+ 30431 5
= 761 30432
imp 30433 89
all 30434
imp 30435 89
imp 30436 89
imp 30430 30437
imp 30438 89
imp 30439 89
all 30440
imp 803 89
all 30442
imp 30443 89
= 894 259
imp 30445 89
all 30446
imp 30447 89
imp 30448 89
imp 257 30449
imp 30450 89
imp 30451 89
all 30452
imp 30453 89
all 30454
spec 406 583 3030
spec 30455 435 30456
spec 30444 5 30457
= 169 30426
imp 30459 89
all 30460
imp 30461 89
+ 30431 17
= 761 30463
imp 30464 89
all 30465
imp 30466 89
imp 30467 89
imp 30462 30468
imp 30469 89
* 632 761
s 30471
= 7 30472
imp 30473 89
all 30474
imp 30475 89
* 1 30472
+ 30477 5
= 794 30478
imp 30479 89
all 30480
imp 30481 89
imp 30482 89
imp 30476 30483
imp 30484 89
* 632 583
s 30486
= 169 30487
imp 30488 89
all 30489
imp 30490 89
* 1 30487
+ 30492 17
= 590 30493
imp 30494 89
all 30495
imp 30496 89
imp 30497 89
imp 30491 30498
imp 30499 89
= 7 30487
imp 30501 89
all 30502
imp 30503 89
+ 30492 5
= 590 30505
imp 30506 89
all 30507
imp 30508 89
imp 30509 89
imp 30504 30510
imp 30511 89
imp 30512 104
imp 30500 30513
* 634 590
s 30515
= 169 30516
imp 30517 89
all 30518
imp 30519 89
* 1 30516
+ 30521 17
= 761 30522
imp 30523 89
all 30524
imp 30525 89
imp 30526 89
imp 30520 30527
imp 30528 89
= 7 30516
imp 30530 89
all 30531
imp 30532 89
+ 30521 5
= 761 30534
imp 30535 89
all 30536
imp 30537 89
imp 30538 89
imp 30533 30539
imp 30540 89
imp 30541 104
imp 30529 30542
all 30543
* 369 761
s 30545
= 169 30546
imp 30547 89
all 30548
imp 30549 89
* 1 30546
+ 30551 17
= 794 30552
imp 30553 89
all 30554
imp 30555 89
imp 30556 89
imp 30550 30557
imp 30558 89
= 7 30546
imp 30560 89
all 30561
imp 30562 89
+ 30551 5
= 794 30564
imp 30565 89
all 30566
imp 30567 89
imp 30568 89
imp 30563 30569
imp 30570 89
imp 30571 104
imp 30559 30572
all 30573
all 30574
= 894 533
imp 30576 89
all 30577
imp 30578 89
imp 30579 89
imp 531 30580
imp 30581 89
= 894 688
imp 30583 89
all 30584
imp 30585 89
imp 30586 89
imp 687 30587
imp 30588 89
imp 30589 104
imp 30582 30590
all 30591
all 30592
all 30593
spec 701 435 3030
spec 30594 127 30595
spec 30575 17 30596
spec 30544 1 30597
spec 30514 5 30598
imp 30485 30512
imp 1577 30600
imp 754 29953
all 30602
spec 30603 17 3030
spec 30601 1 30604
mp 1911 30605 3030
mp 30439 30606 3030
mp 28633 30599 30607
mp 28809 30608 3030
subst 30485 1 5 30609 3030
mp 30470 3030 30610
intro 30611
gen 30612
mp 30441 30458 30613
intro 30614
dne 30615
intro 30616
intro 30617
intro 30618
gen 30619
gen 30620
gen 30621
gen 30622
gen 30623
gen 30624
gen 30625
mp 828 30424 30626
intro 30627
imp 434 354
imp 315 30629
all 30630
+ 435 17
+ 30632 1
= 30633 5
imp 30634 89
all 30635
imp 30636 89
imp 30637 89
imp 30631 30638
imp 30639 89
imp 30640 89
imp 315 30641
imp 30642 89
imp 30643 89
all 30644
+ 1771 1
= 30646 5
imp 30647 89
all 30648
imp 30649 89
imp 30650 89
imp 357 30651
imp 30652 89
imp 30653 89
imp 315 30654
imp 30655 89
imp 30656 89
all 30657
imp 30658 89
spec 367 113 3030
spec 30659 5 30660
imp 803 266
imp 1372 30662
all 30663
all 30664
imp 30665 89
imp 1425 30666
imp 30667 89
imp 30668 89
all 30669
imp 30670 89
imp 30671 89
all 30672
imp 30673 89
imp 770 721
imp 754 30675
all 30676
all 30677
imp 30678 89
all 30679
= 8996 5
imp 30681 89
all 30682
imp 30683 89
imp 17769 354
imp 315 30685
all 30686
= 1104 5
imp 30688 89
all 30689
imp 30690 89
imp 803 721
imp 1372 30692
all 30693
all 30694
imp 30695 89
all 30696
imp 30697 89
imp 30691 30698
imp 30687 30699
imp 315 30700
imp 29952 721
imp 582 30702
all 30703
all 30704
imp 30705 89
all 30706
imp 30707 89
imp 29349 30708
imp 357 30709
imp 315 30710
all 30711
= 1035 592
imp 30713 89
all 30714
imp 30715 89
imp 30716 89
imp 589 30717
imp 30718 89
imp 30719 721
imp 582 30720
all 30721
all 30722
imp 30723 89
all 30724
imp 30725 89
imp 28679 30726
imp 357 30727
imp 315 30728
all 30729
all 30730
spec 734 127 3030
spec 30731 112 30732
spec 30712 17 30733
spec 30701 1 30734
mp 315 30735 3030
mp 30631 30736 3030
= 8996 30632
imp 30738 89
all 30739
imp 30740 89
= 1104 1771
imp 30742 89
all 30743
imp 30744 89
imp 30650 30691
imp 30745 30746
= 2662 17
imp 30748 89
all 30749
imp 30750 89
imp 108 29349
imp 30751 30752
all 30753
spec 125 127 3030
spec 30754 7882 30755
spec 30747 1 30756
= 7882 7882
spec 30739 5 3030
refl 7882
law 30760
mp 30758 30759 30761
intro 30762
mp 30741 30757 30763
mp 30637 30764 3030
mp 30684 30737 30765
imp 29952 266
imp 969 30767
all 30768
all 30769
imp 30770 89
imp 24300 30771
imp 30772 89
imp 30773 89
all 30774
imp 30775 89
imp 30776 89
all 30777
imp 30778 89
= 633 29512
imp 30780 89
all 30781
imp 30782 89
* 1 29512
+ 30784 127
= 5 30785
imp 30786 89
all 30787
imp 30788 89
imp 30789 89
imp 30783 30790
imp 30791 89
= 127 29614
imp 30793 89
all 30794
imp 30795 89
imp 30796 89
imp 29612 30797
imp 30798 89
= 112 29614
imp 30800 89
all 30801
imp 30802 89
imp 30803 89
imp 29612 30804
imp 30805 89
imp 30799 30806
imp 1372 30807
all 30808
all 30809
imp 30810 89
imp 30792 30811
imp 30812 89
imp 30813 89
all 30814
imp 17769 487
imp 315 30816
all 30817
= 8 583
imp 30819 89
all 30820
imp 30821 89
imp 30822 568
imp 315 30823
all 30824
s 17807
= 169 30826
imp 30827 89
all 30828
imp 30829 89
* 1 30826
+ 30831 17
= 5 30832
imp 30833 89
all 30834
imp 30835 89
imp 30836 89
imp 30830 30837
imp 30838 89
= 435 592
imp 30840 89
all 30841
imp 30842 89
imp 30843 89
imp 589 30844
imp 30845 89
imp 30846 606
imp 969 30847
all 30848
all 30849
imp 30850 89
imp 30839 30851
imp 30852 89
imp 30853 89
all 30854
imp 30855 89
imp 350 30856
imp 30825 30857
imp 564 30858
imp 350 439
imp 315 30860
all 30861
= 5 28802
imp 30863 89
all 30864
imp 30865 89
imp 30866 89
imp 28801 30867
imp 30868 89
= 583 763
imp 30870 89
all 30871
imp 30872 89
imp 30873 89
imp 760 30874
imp 30875 89
= 112 763
imp 30877 89
all 30878
imp 30879 89
imp 30880 89
imp 760 30881
imp 30882 89
imp 30876 30883
imp 582 30884
all 30885
all 30886
imp 30887 89
imp 30869 30888
imp 30889 89
imp 30890 89
all 30891
imp 30892 89
imp 434 30893
imp 30862 30894
imp 430 30895
all 30896
spec 622 1 3030
spec 621 5 30898
spec 30897 112 30899
spec 30859 17 30900
mp 311 30901 3030
mp 30818 30902 3030
= 30646 17
imp 30904 89
all 30905
imp 30906 89
= 113 1771
imp 30908 89
all 30909
imp 30910 89
= 128 19188
imp 30912 89
all 30913
imp 30914 89
+ 19188 1
= 30916 5
imp 30917 89
all 30918
imp 30919 89
imp 30920 706
imp 30915 30921
= 8996 17
imp 30923 89
all 30924
imp 30925 89
imp 108 30684
imp 30926 30927
all 30928
spec 125 17 3030
spec 30929 30632 30930
spec 30922 5 30931
= 12057 30632
spec 30909 435 3030
spec 20576 435 20577
mp 30933 30934 30935
intro 30936
mp 30911 30932 30937
mp 30907 30938 3030
mp 117 30903 30939
= 16953 940
imp 30941 89
all 30942
imp 30943 89
+ 945 583
= 17 30945
imp 30946 89
all 30947
imp 30948 89
imp 30949 89
imp 30944 30950
imp 30951 89
imp 29975 266
imp 934 30953
all 30954
all 30955
imp 30956 89
imp 30952 30957
imp 30958 89
imp 30959 89
all 30960
imp 30961 89
imp 30962 89
all 30963
imp 30964 89
spec 30963 1 3030
imp 803 30806
imp 1372 30967
all 30968
all 30969
imp 30970 89
imp 30792 30971
imp 30972 89
spec 30774 17 3030
mp 30792 3030 3030
= 435 29884
imp 30976 89
all 30977
imp 30978 89
imp 30979 89
imp 29882 30980
imp 30981 89
= 127 29884
imp 30983 89
all 30984
imp 30985 89
imp 30986 89
imp 29882 30987
imp 30988 89
imp 30982 30989
imp 22657 30990
= 435 763
imp 30992 89
all 30993
imp 30994 89
imp 30995 89
imp 760 30996
imp 30997 89
imp 30876 30998
imp 934 30999
all 31000
spec 31001 5 3030
spec 30991 1 31002
mp 1372 31003 3030
* 369 794
s 31005
= 7 31006
imp 31007 89
all 31008
imp 31009 89
* 1 31006
+ 31011 5
= 894 31012
imp 31013 89
all 31014
imp 31015 89
imp 31016 89
imp 31010 31017
imp 31018 89
imp 31019 30982
imp 22657 31020
imp 29975 30876
imp 934 31022
all 31023
spec 31024 5 3030
spec 31021 1 31025
mp 1372 31026 3030
mp 803 31027 3030
mp 30799 31004 31028
intro 31029
intro 31030
gen 31031
gen 31032
mp 30970 30975 31033
intro 31034
mp 30973 30974 31035
intro 31036
mp 30776 30966 31037
intro 31038
intro 31039
mp 30810 3030 3030
intro 31041
intro 31042
mp 30812 3030 31043
intro 31044
dne 31045
mp 30810 31040 31046
intro 31047
intro 30975
intro 31049
mp 30812 3030 31050
intro 31051
dne 31052
mp 30792 31048 31053
intro 31054
mp 30813 31055 3030
mp 30965 3030 31056
intro 31057
gen 31058
mp 30815 30940 31059
intro 31060
dne 31061
mp 30779 3030 31062
intro 31063
gen 31064
mp 30680 30766 31065
intro 31066
dne 31067
intro 31068
mp 30637 3030 3030
intro 31070
intro 31071
mp 30639 3030 31072
intro 31073
dne 31074
mp 30637 31069 31075
intro 31076
mp 30631 3030 3030
intro 31078
intro 31079
mp 30639 3030 31080
intro 31081
dne 31082
mp 30631 31077 31083
intro 31084
mp 30640 3030 3030
intro 31086
intro 31087
mp 30642 3030 31088
intro 31089
dne 31090
mp 30640 31085 31091
intro 31092
mp 315 3030 3030
intro 31094
intro 31095
mp 30642 3030 31096
intro 31097
dne 31098
mp 315 31093 31099
intro 31100
mp 30643 31101 3030
mp 30674 3030 31102
intro 31103
gen 31104
mp 30645 30661 31105
intro 31106
dne 31107
gen 31108
gen 31109
gen 31110
gen 31111
mp 787 30628 31112
intro 31113
= 169 127
imp 31115 89
all 31116
imp 31117 89
imp 770 30806
imp 31118 31119
all 31120
all 31121
imp 31122 89
all 31123
imp 31124 89
imp 350 31125
all 31126
spec 31126 5 3030
spec 92 5 3030
mp 24252 31128 31129
intro 31130
= 169 632
imp 31132 89
all 31133
imp 31134 89
imp 31135 31119
all 31136
all 31137
imp 31138 89
all 31139
imp 31140 89
imp 494 31141
imp 31126 31142
all 31143
imp 251 722
all 31145
all 31146
imp 31147 89
all 31148
imp 31149 89
imp 29091 31150
ind 31126
= 0 259
imp 31153 89
all 31154
imp 31155 89
imp 31156 89
imp 257 31157
imp 31158 89
imp 29621 31159
imp 251 31160
all 31161
all 31162
spec 31148 0 3030
imp 97 28683
imp 29124 31165
spec 28688 0 28689
spec 31166 5 31167
mp 251 31168 3030
spec 97 5 3030
mp 29091 31169 31170
mp 24247 29477 31171
intro 31172
dne 31173
intro 31174
intro 31175
gen 31176
gen 31177
mp 31163 31164 31178
intro 31179
intro 31180
mp 31151 31152 31181
mp 350 3030 3030
= 169 634
imp 31184 89
all 31185
imp 31186 89
imp 803 606
imp 31187 31188
all 31189
all 31190
imp 31191 89
all 31192
imp 31193 89
imp 29891 89
all 31195
imp 770 89
all 31197
imp 31198 89
= 794 259
imp 31200 89
all 31201
imp 31202 89
imp 31203 89
imp 257 31204
imp 31205 89
imp 31206 89
all 31207
imp 31208 89
all 31209
spec 406 435 3030
spec 31210 127 31211
spec 31199 5 31212
imp 29952 30883
imp 848 31214
all 31215
all 31216
imp 31217 89
all 31218
imp 31219 89
* 632 435
s 31221
= 169 31222
imp 31223 89
all 31224
imp 31225 89
* 1 31222
+ 31227 17
= 5 31228
imp 31229 89
all 31230
imp 31231 89
imp 31232 89
imp 31226 31233
imp 31234 89
imp 30998 30883
imp 754 31236
all 31237
all 31238
imp 31239 89
imp 31235 31240
imp 31241 89
imp 31242 89
all 31243
= 302 435
imp 31245 89
all 31246
imp 31247 89
= 59 583
imp 31249 89
all 31250
imp 31251 89
imp 17769 31252
imp 315 31253
all 31254
* 634 583
s 31256
= 169 31257
imp 31258 89
all 31259
imp 31260 89
* 1 31257
+ 31262 17
= 5 31263
imp 31264 89
all 31265
imp 31266 89
imp 31267 89
imp 31261 31268
imp 31269 89
= 583 796
imp 31271 89
all 31272
imp 31273 89
imp 31274 89
imp 793 31275
imp 31276 89
= 112 796
imp 31278 89
all 31279
imp 31280 89
imp 31281 89
imp 793 31282
imp 31283 89
imp 31277 31284
imp 1372 31285
all 31286
all 31287
imp 31288 89
imp 31270 31289
imp 31290 89
imp 31291 89
all 31292
imp 31293 89
imp 17769 31294
imp 31255 31295
imp 31248 31296
= 302 583
imp 31298 89
all 31299
imp 31300 89
= 59 590
imp 31302 89
all 31303
imp 31304 89
imp 350 31305
imp 315 31306
all 31307
= 5 30463
imp 31309 89
all 31310
imp 31311 89
imp 31312 89
imp 30462 31313
imp 31314 89
= 590 29945
imp 31316 89
all 31317
imp 31318 89
imp 31319 89
imp 29943 31320
imp 31321 89
= 112 29945
imp 31323 89
all 31324
imp 31325 89
imp 31326 89
imp 29943 31327
imp 31328 89
imp 31322 31329
imp 582 31330
all 31331
all 31332
imp 31333 89
imp 31315 31334
imp 31335 89
imp 31336 89
all 31337
imp 31338 89
imp 30822 31339
imp 31308 31340
imp 31301 31341
all 31342
= 761 592
imp 31344 89
all 31345
imp 31346 89
imp 31347 89
imp 589 31348
imp 31349 89
imp 31350 606
imp 582 31351
all 31352
all 31353
imp 31354 89
imp 578 31355
imp 31356 89
imp 31357 89
all 31358
imp 31359 89
imp 350 31360
imp 571 31361
imp 564 31362
all 31363
all 31364
spec 622 5 3030
spec 31365 112 31366
spec 31343 17 31367
spec 31297 1 31368
mp 430 31369 3030
= 8 590
imp 31371 89
all 31372
imp 31373 89
imp 31374 31252
imp 315 31375
spec 31376 1 3030
mp 315 31377 3030
imp 30684 108
imp 22978 31379
spec 125 1 3030
spec 124 112 31381
spec 31380 435 31382
mp 434 31383 3030
mp 21609 31384 3030
mp 30822 31378 31385
intro 31386
intro 31387
gen 31388
mp 442 31370 31389
= 2662 127
imp 31391 89
all 31392
imp 31393 89
imp 28679 108
imp 30092 31395
spec 124 583 31381
spec 31396 112 31397
* 632 590
s 31399
= 7 31400
imp 31401 89
all 31402
imp 31403 89
* 1 31400
+ 31405 5
= 761 31406
imp 31407 89
all 31408
imp 31409 89
imp 31410 89
imp 31404 31411
imp 31412 89
= 8 761
imp 31414 89
all 31415
imp 31416 89
imp 31413 31417
= 8 794
imp 31419 89
all 31420
imp 31421 89
imp 803 31422
all 31423
= 8 894
imp 31425 89
all 31426
imp 31427 89
imp 30451 31428
all 31429
all 31430
spec 627 583 3030
spec 31431 435 31432
spec 31424 17 31433
spec 31418 1 31434
mp 29891 31435 3030
mp 31374 31398 31436
mp 31394 31437 3030
mp 434 31390 31438
imp 29975 31284
imp 24745 31440
all 31441
all 31442
imp 31443 89
all 31444
imp 31445 89
spec 31444 1 3030
= 5 435
imp 31448 89
= 736 590
imp 31450 89
all 31451
imp 31452 89
= 583 30564
imp 31454 89
all 31455
imp 31456 89
imp 31457 89
imp 30563 31458
imp 31459 89
= 127 30564
imp 31461 89
all 31462
imp 31463 89
imp 31464 89
imp 30563 31465
imp 31466 89
imp 31460 31467
imp 31453 31468
= 435 29945
imp 31470 89
all 31471
imp 31472 89
imp 31473 89
imp 29943 31474
imp 31475 89
imp 31322 31476
imp 969 31477
all 31478
spec 31479 5 3030
spec 31469 1 31480
mp 754 31481 3030
* 369 894
s 31483
= 7 31484
imp 31485 89
all 31486
imp 31487 89
* 1 31484
+ 31489 5
= 1035 31490
imp 31491 89
all 31492
imp 31493 89
imp 31494 89
imp 31488 31495
imp 31496 89
imp 31497 31460
imp 31453 31498
imp 29999 31322
imp 969 31500
all 31501
spec 31502 5 3030
spec 31499 1 31503
mp 754 31504 3030
mp 29952 31505 3030
mp 30998 31482 31506
intro 31507
spec 30095 435 30096
spec 30102 435 30103
mp 848 31510 3030
mp 20405 31509 31511
mp 31449 31512 3030
mp 754 31508 31513
mp 30883 3030 31514
intro 31515
* 6 761
s 31517
= 169 31518
imp 31519 89
all 31520
imp 31521 89
* 1 31518
+ 31523 17
= 127 31524
imp 31525 89
all 31526
imp 31527 89
imp 31528 89
imp 31522 31529
imp 31530 89
subst 20369 5 435 3030 20461
* 844 794
s 31533
= 7 31534
imp 31535 89
all 31536
imp 31537 89
* 1 31534
+ 31539 5
= 894 31540
imp 31541 89
all 31542
imp 31543 89
imp 31544 89
imp 31538 31545
imp 31546 89
* 938 761
s 31548
= 7 31549
imp 31550 89
all 31551
imp 31552 89
* 1 31549
+ 31554 5
= 127 31555
imp 31556 89
all 31557
imp 31558 89
imp 31559 89
imp 31553 31560
imp 31561 89
= 633 31534
imp 31563 89
all 31564
imp 31565 89
+ 31539 127
= 894 31567
imp 31568 89
all 31569
imp 31570 89
imp 31571 89
imp 31566 31572
imp 31573 89
* 938 894
s 31575
= 902 31576
imp 31577 89
all 31578
imp 31579 89
* 1 31576
+ 31581 435
= 1035 31582
imp 31583 89
all 31584
imp 31585 89
imp 31586 89
imp 31580 31587
imp 31588 89
= 7 31576
imp 31590 89
all 31591
imp 31592 89
+ 31581 5
= 1035 31594
imp 31595 89
all 31596
imp 31597 89
imp 31598 89
imp 31593 31599
imp 31600 89
imp 31601 24541
imp 31589 31602
* 903 1035
s 31604
= 169 31605
imp 31606 89
all 31607
imp 31608 89
* 1 31605
+ 31610 17
= 1156 31611
imp 31612 89
all 31613
imp 31614 89
imp 31615 89
imp 31609 31616
imp 31617 89
= 7 31605
imp 31619 89
all 31620
imp 31621 89
+ 31610 5
= 1156 31623
imp 31624 89
all 31625
imp 31626 89
imp 31627 89
imp 31622 31628
imp 31629 89
imp 31630 104
imp 31618 31631
all 31632
* 369 1156
s 31634
= 169 31635
imp 31636 89
all 31637
imp 31638 89
* 1 31635
+ 31640 17
= 1119 31641
imp 31642 89
all 31643
imp 31644 89
imp 31645 89
imp 31639 31646
imp 31647 89
= 7 31635
imp 31649 89
all 31650
imp 31651 89
+ 31640 5
= 1119 31653
imp 31654 89
all 31655
imp 31656 89
imp 31657 89
imp 31652 31658
imp 31659 89
imp 31660 104
imp 31648 31661
all 31662
all 31663
= 1148 533
imp 31665 89
all 31666
imp 31667 89
imp 31668 89
imp 531 31669
imp 31670 89
= 1148 688
imp 31672 89
all 31673
imp 31674 89
imp 31675 89
imp 687 31676
imp 31677 89
imp 31678 104
imp 31671 31679
all 31680
all 31681
all 31682
spec 701 794 3030
spec 31683 761 31684
spec 31664 435 31685
spec 31633 112 31686
spec 31603 1 31687
mp 31574 31688 3030
mp 31547 31689 3030
subst 31562 112 1 31690 3030
intro 31691
* 6 894
s 31693
= 169 31694
imp 31695 89
all 31696
imp 31697 89
* 1 31694
+ 31699 17
= 1035 31700
imp 31701 89
all 31702
imp 31703 89
imp 31704 89
imp 31698 31705
imp 31706 89
subst 4344 435 5 31532 4351
subst 31707 5 435 31708 3030
mp 31547 31692 31709
subst 31531 435 5 31532 31710
mp 30883 3030 31711
intro 31712
mp 31449 31516 31713
intro 31714
dne 31715
intro 31716
intro 31717
gen 31718
gen 31719
mp 31217 31447 31720
intro 31721
intro 31722
mp 31239 3030 3030
intro 31724
intro 31725
mp 31241 3030 31726
intro 31727
dne 31728
mp 31239 31723 31729
intro 31730
mp 31235 3030 3030
intro 31732
intro 31733
mp 31241 3030 31734
intro 31735
dne 31736
mp 31235 31731 31737
intro 31738
mp 31242 31739 3030
mp 31446 3030 31740
intro 31741
gen 31742
mp 31244 31439 31743
intro 31744
dne 31745
mp 31220 3030 31746
intro 31747
gen 31748
mp 31196 31213 31749
intro 31750
dne 31751
mp 31194 3030 31752
intro 31753
gen 31754
mp 31124 31183 31755
intro 31756
dne 31757
intro 31758
= 25 168
imp 31760 89
all 31761
imp 31762 89
imp 186 108
imp 31763 31764
spec 124 193 31381
spec 31765 17 31766
spec 102 1 3030
mp 102 31767 31768
mp 494 31769 3030
mp 350 31759 31770
intro 31771
intro 31772
gen 31773
mp 31144 31182 31774
mp 31127 31131 31775
intro 31776
intro 31777
intro 31778
gen 31779
gen 31780
gen 31781
gen 31782
mp 735 31114 31783
intro 31784
+ 541 5
= 31786 435
imp 31787 89
all 31788
imp 31789 89
imp 31790 89
imp 687 31791
imp 31792 89
+ 541 17
= 31794 435
imp 31795 89
all 31796
imp 31797 89
imp 31798 89
imp 531 31799
imp 31800 89
= 736 31222
imp 31802 89
all 31803
imp 31804 89
* 31222 1
+ 31806 112
= 31807 583
imp 31808 89
all 31809
imp 31810 89
imp 31811 89
imp 31805 31812
imp 31813 89
= 7 31222
imp 31815 89
all 31816
imp 31817 89
+ 31806 5
= 31819 583
imp 31820 89
all 31821
imp 31822 89
imp 31823 89
imp 31818 31824
imp 31825 89
imp 31826 23955
imp 31814 31827
* 31257 1
+ 31829 17
= 31830 590
imp 31831 89
all 31832
imp 31833 89
imp 31834 89
imp 31261 31835
imp 31836 89
= 7 31257
imp 31838 89
all 31839
imp 31840 89
+ 31829 5
= 31842 590
imp 31843 89
all 31844
imp 31845 89
imp 31846 89
imp 31841 31847
imp 31848 89
imp 31849 104
imp 31837 31850
all 31851
= 658 761
imp 31853 89
all 31854
imp 31855 89
imp 31856 89
imp 657 31857
imp 31858 89
= 375 761
imp 31860 89
all 31861
imp 31862 89
imp 31863 89
imp 373 31864
imp 31865 89
imp 31866 104
imp 31859 31867
all 31868
all 31869
spec 677 127 3030
spec 31870 252 31871
spec 31852 5 31872
spec 31828 1 31873
+ 31227 5
= 583 31875
imp 31876 89
all 31877
imp 31878 89
imp 31879 89
imp 31818 31880
imp 31881 89
imp 31882 31826
* 585 1
+ 31884 5
= 31885 590
imp 31886 89
all 31887
imp 31888 89
imp 31889 89
imp 589 31890
imp 31891 89
imp 599 31892
all 31893
= 761 259
imp 31895 89
all 31896
imp 31897 89
imp 31898 89
imp 257 31899
imp 31900 89
= 389 761
imp 31902 89
all 31903
imp 31904 89
imp 31905 89
imp 257 31906
imp 31907 89
imp 31901 31908
all 31909
all 31910
spec 682 127 3030
spec 31911 112 31912
spec 31894 17 31913
spec 31883 5 31914
mp 540 31915 3030
mp 31801 31874 31916
spec 31883 1 31914
mp 695 31918 3030
mp 31793 31917 31919
intro 31920
intro 31921
gen 31922
gen 31923
gen 31924
gen 31925
gen 31926
mp 702 31785 31927
intro 31928
mp 257 3030 3030
intro 31930
intro 31931
mp 265 3030 31932
intro 31933
dne 31934
mp 257 3030 31935
mp 263 3030 3030
intro 31937
intro 31938
mp 265 3030 31939
intro 31940
dne 31941
spec 31796 1 3030
* 499 5
+ 31944 17
= 31945 1
subst 9058 127 259 3030 9064
= 31945 42
= 541 532
spec 66 253 3030
spec 31949 1 31950
refl 389
law 31952
subst 31948 388 258 31951 31953
subst 31946 259 127 31947 31954
mp 390 31943 31955
intro 31956
mp 31798 3030 31957
intro 31958
gen 31959
mp 262 31942 31960
intro 31961
dne 31962
mp 393 31936 31963
intro 31964
intro 31965
gen 31966
gen 31967
gen 31968
gen 31969
mp 683 31929 31970
intro 31971
imp 644 89
all 31973
+ 639 17
= 640 31975
= 16426 20575
imp 31977 24521
spec 28131 17 28132
spec 31978 639 31979
+ 25536 127
= 31981 1
+ 24931 112
+ 25536 112
= 31983 31984
imp 350 23955
imp 121 31986
spec 214 5 3030
spec 31987 1 31988
= 736 634
imp 31990 89
all 31991
imp 31992 89
+ 1376 112
= 31994 583
+ 24931 127
= 31996 583
imp 31997 204
imp 31995 31998
imp 23220 31999
+ 973 127
= 32001 590
+ 2988 435
= 32003 590
imp 32004 204
imp 32002 32005
imp 23309 32006
all 32007
= 16953 903
imp 32009 89
all 32010
imp 32011 89
+ 939 435
= 32013 761
+ 25746 17
= 32015 761
imp 32016 204
imp 32014 32017
imp 32012 32018
all 32019
all 32020
+ 904 112
= 32022 794
* 903 1
+ 32024 17
= 32025 794
imp 32026 204
imp 32023 32027
imp 23799 32028
all 32029
all 32030
all 32031
= 640 894
= 643 894
imp 32034 204
imp 32033 32035
imp 638 32036
all 32037
all 32038
all 32039
all 32040
spec 652 435 3030
spec 32041 127 32042
spec 32032 17 32043
spec 32021 112 32044
spec 32008 1 32045
spec 32000 5 32046
mp 31993 32047 3030
mp 644 32048 3030
mp 641 32049 3030
mp 108 31989 32050
= 31981 583
= 31983 583
imp 32053 350
imp 32052 32054
imp 22244 32055
+ 973 435
= 32057 590
+ 2988 127
= 32059 590
imp 32060 204
imp 32058 32061
imp 22305 32062
all 32063
+ 939 583
= 32065 761
imp 32066 32017
imp 23697 32067
all 32068
all 32069
spec 32032 112 32043
spec 32070 17 32071
spec 32064 5 32072
spec 32056 1 32073
mp 638 32074 3030
mp 641 32075 3030
mp 644 32076 3030
mp 204 32051 32077
subst 20369 5 1 32078 20461
subst 20465 1 5 32079 20564
refl 31975
law 32081
subst 31985 5 1 32080 32082
= 1 31994
refl 643
law 32085
subst 32084 643 435 3030 32086
subst 28023 643 31975 32083 32087
subst 31982 435 31975 32088 3030
mp 31976 31980 32089
mp 23479 3030 32090
intro 32091
gen 32092
mp 31974 3030 32093
intro 32094
dne 32095
mp 37 3030 32096
intro 32097
gen 32098
mp 661 3030 32099
intro 32100
dne 32101
intro 32102
mp 669 3030 3030
intro 32104
intro 32105
mp 671 3030 32106
intro 32107
dne 32108
mp 669 32103 32109
intro 32110
mp 373 3030 3030
intro 32112
intro 32113
mp 671 3030 32114
intro 32115
dne 32116
mp 373 32111 32117
intro 32118
mp 672 32119 3030
intro 32120
mp 662 3030 3030
intro 32122
intro 32123
mp 664 3030 32124
intro 32125
dne 32126
mp 662 32121 32127
intro 32128
mp 657 3030 3030
intro 32130
intro 32131
mp 664 3030 32132
intro 32133
dne 32134
mp 657 32129 32135
intro 32136
mp 665 32137 3030
intro 32138
intro 32139
gen 32140
gen 32141
gen 32142
gen 32143
mp 678 31972 32144
intro 32145
s 31981
+ 32147 1
= 32148 31981
imp 32149 89
all 32150
imp 32151 89
spec 181 640 3030
+ 31994 1
= 32154 31981
imp 32155 89
all 32156
imp 32157 89
= 32148 31994
imp 32159 89
all 32160
imp 32161 89
+ 25539 435
s 32163
+ 32164 1
+ 25535 127
= 32165 32166
imp 32167 89
all 32168
imp 32169 89
+ 32166 1
= 32171 5
imp 32172 89
all 32173
imp 32174 89
= 32165 5
imp 32176 89
all 32177
imp 32178 89
imp 32175 32179
imp 32170 32180
* 938 127
+ 32182 583
s 32183
+ 32184 1
= 32185 17
imp 32186 89
all 32187
imp 32188 89
= 32185 5
imp 32190 89
all 32191
imp 32192 89
imp 108 32193
imp 32189 32194
all 32195
s 640
spec 125 32197 3030
spec 32196 643 32198
spec 32181 640 32199
+ 25536 634
+ 32201 1
= 32202 31994
imp 32203 89
all 32204
imp 32205 89
= 32148 32201
imp 32207 89
all 32208
imp 32209 89
+ 25539 844
= 32165 32211
imp 32212 89
all 32213
imp 32214 89
+ 32211 1
= 32216 5
imp 32217 89
all 32218
imp 32219 89
imp 32220 32179
imp 32215 32221
+ 639 632
spec 32196 32223 32198
spec 32222 643 32224
+ 25536 632
+ 32226 1
= 32227 32201
imp 32228 89
all 32229
imp 32230 89
= 32148 32226
imp 32232 89
all 32233
imp 32234 89
+ 25539 634
= 32165 32236
imp 32237 89
all 32238
imp 32239 89
+ 32236 1
= 32241 5
imp 32242 89
all 32243
imp 32244 89
imp 32245 32179
imp 32240 32246
+ 639 369
spec 32196 32248 32198
spec 32247 32223 32249
= 32197 32248
= 32147 1
imp 32252 32179
spec 110 32197 3030
spec 32253 32248 32254
= 1 32226
addS 639 112
law 32257
refl 32248
law 32259
subst 32256 32248 32197 32258 32260
mp 32251 32255 32261
mp 32235 32250 32262
+ 25536 1
= 32264 25536
imp 32265 89
all 32266
imp 32267 89
+ 25539 1
= 32269 25539
imp 32270 89
all 32271
imp 32272 89
+ 25539 5
= 32241 32274
imp 32275 89
all 32276
imp 32277 89
imp 17764 32278
imp 32273 32279
+ 32182 1
= 32281 32182
imp 32282 89
all 32283
imp 32284 89
+ 32182 17
+ 32286 1
+ 32182 5
= 32287 32288
imp 32289 89
all 32290
imp 32291 89
imp 108 32292
imp 32285 32293
all 32294
+ 30266 1
= 32296 112
imp 32297 89
all 32298
imp 32299 89
+ 30266 17
+ 32301 1
= 32302 135
imp 32303 89
all 32304
imp 32305 89
imp 108 32306
imp 32300 32307
all 32308
all 32309
spec 144 639 3030
spec 32310 639 32311
spec 32295 369 32312
spec 32280 632 32313
spec 92 639 3030
mp 32268 32314 32315
mp 638 32316 3030
mp 32231 32263 32317
mp 32210 32225 32318
+ 1376 1
= 32320 31994
imp 32321 89
all 32322
imp 32323 89
= 32202 1376
imp 32325 89
all 32326
imp 32327 89
= 32216 25535
imp 32329 89
all 32330
imp 32331 89
+ 25535 1
= 32333 5
imp 32334 89
all 32335
imp 32336 89
imp 32337 32220
imp 32332 32338
+ 32182 938
+ 32340 1
= 32341 17
imp 32342 89
all 32343
imp 32344 89
= 32341 5
imp 32346 89
all 32347
imp 32348 89
imp 108 32349
imp 32345 32350
all 32351
spec 125 32223 3030
spec 32352 642 32353
spec 32339 643 32354
* 634 168
+ 32356 1
= 32357 1376
imp 32358 89
all 32359
imp 32360 89
= 32202 32356
imp 32362 89
all 32363
imp 32364 89
* 844 369
= 32216 32366
imp 32367 89
all 32368
imp 32369 89
+ 32366 1
= 32371 5
imp 32372 89
all 32373
imp 32374 89
imp 32375 32220
imp 32370 32376
* 632 6
spec 32352 32378 32353
spec 32377 642 32379
= 32223 32378
= 32201 1
imp 32382 32220
spec 110 32223 3030
spec 32383 32378 32384
= 1 32356
mulS 632 5
law 32387
refl 32378
law 32389
subst 32386 32378 32223 32388 32390
mp 32381 32385 32391
mp 32365 32380 32392
= 32371 973
imp 32394 89
all 32395
imp 32396 89
imp 28683 32397
imp 28846 32398
= 1097 938
imp 32400 89
all 32401
imp 32402 89
+ 17934 1
= 32404 939
imp 32405 89
all 32406
imp 32407 89
imp 108 32408
imp 32403 32409
all 32410
+ 4345 1
= 32412 148
imp 32413 89
all 32414
imp 32415 89
imp 108 32416
imp 22621 32417
all 32418
all 32419
spec 157 632 3030
spec 32420 632 32421
spec 32411 6 32422
spec 32399 1 32423
mp 28842 32424 28880
mp 186 32425 3030
mp 32361 32393 32426
mp 32328 32355 32427
= 643 643
spec 32322 17 3030
mp 32429 32430 32086
intro 32431
mp 32324 32428 32432
mp 32206 32319 32433
mp 32162 32200 32434
= 643 640
= 31994 1
imp 32437 32175
spec 110 643 3030
spec 32438 640 32439
= 1 31981
refl 640
law 32442
subst 32441 640 435 3030 32443
subst 32437 435 640 32444 3030
mp 32436 32440 32445
mp 32158 32435 32446
mp 32152 32153 32447
intro 32448
mp 186 32449 29078
intro 32450
dne 32451
intro 32452
intro 32453
intro 32454
gen 32455
gen 32456
gen 32457
gen 32458
gen 32459
gen 32460
mp 653 32146 32461
intro 32462
imp 20465 89
spec 210 1 3030
spec 209 5 32465
imp 358 350
spec 206 5 3030
spec 32467 1 32468
mp 200 32469 3030
mp 204 32466 32470
imp 23955 121
spec 110 5 3030
spec 32472 1 32473
subst 20465 1 5 3030 20564
mp 104 32474 32475
mp 108 3030 32476
intro 32477
mp 32464 32471 32478
intro 32479
gen 32480
gen 32481
mp 631 32463 32482
intro 32483
+ 5 258
= 32485 127
spec 22976 258 3030
* 5 499
+ 17 32488
= 32489 1
spec 3745 258 3746
subst 32490 259 127 31947 32491
mp 32486 32487 32492
intro 32493
mp 22978 3030 32494
intro 32495
gen 32496
mp 262 31942 32497
intro 32498
dne 32499
intro 32500
gen 32501
gen 32502
gen 32503
gen 32504
mp 628 32484 32505
intro 32506
* 6 435
s 32508
* 32509 1
* 31222 17
s 32511
= 32510 32512
imp 32513 89
all 32514
imp 32515 89
imp 24078 32516
all 32517
imp 32518 89
all 32519
imp 204 439
imp 315 32521
all 32522
* 6 583
s 32524
* 32525 1
* 29878 17
s 32527
= 32526 32528
imp 32529 89
all 32530
imp 32531 89
imp 494 32532
all 32533
imp 32534 89
all 32535
imp 32536 89
imp 32523 32537
imp 430 32538
spec 513 17 3030
spec 32539 5 32540
mp 564 32541 3030
mp 571 32542 3030
+ 31227 112
= 5 32544
imp 32545 89
all 32546
imp 32547 89
imp 32548 89
imp 31805 32549
imp 32550 89
imp 770 30883
imp 754 32552
all 32553
all 32554
imp 32555 89
imp 32551 32556
imp 32557 89
imp 32558 89
all 32559
imp 32560 89
s 31944
* 498 435
+ 32563 17
* 32562 32564
+ 435 32565
= 32566 533
imp 32567 89
all 32568
imp 32569 89
imp 32570 89
imp 531 32571
imp 32572 89
* 31257 112
s 32574
* 31256 590
+ 32576 127
* 32575 32577
+ 590 32578
= 32579 592
imp 32580 89
all 32581
imp 32582 89
imp 32583 89
imp 589 32584
imp 32585 89
imp 599 32586
imp 582 32587
all 32588
all 32589
imp 32590 89
imp 32573 32591
imp 32592 89
s 388
* 252 127
+ 32595 5
* 32594 32596
+ 127 32597
spec 32559 32598 3030
= 25 498
imp 32600 89
all 32601
imp 32602 89
imp 121 30101
spec 175 5 3030
spec 32604 252 32605
= 128 498
imp 32607 89
all 32608
imp 32609 89
imp 30684 121
imp 21578 32611
= 128 17
imp 32613 89
all 32614
imp 32615 89
imp 108 706
imp 32616 32617
all 32618
spec 125 5 3030
spec 32619 112 32620
spec 32612 252 32621
mp 2093 32622 3030
+ 6022 1
= 32624 498
imp 32625 89
all 32626
imp 32627 89
= 128 6022
imp 32629 89
all 32630
imp 32631 89
= 8996 8991
imp 32633 89
all 32634
imp 32635 89
+ 8991 1
= 32637 5
imp 32638 89
all 32639
imp 32640 89
imp 32641 30684
imp 32636 32642
= 1104 17
imp 32644 89
all 32645
imp 32646 89
imp 108 30691
imp 32647 32648
all 32649
spec 125 112 3030
spec 32650 6019 32651
spec 32643 252 32652
= 112 6019
imp 24541 30684
spec 110 112 3030
spec 32655 6019 32656
= 1 6022
refl 6019
law 32659
subst 32658 6019 112 6035 32660
mp 32654 32657 32661
mp 32632 32653 32662
= 32637 639
imp 32664 89
all 32665
imp 32666 89
imp 30684 32667
imp 24795 32668
= 302 634
imp 32670 89
all 32671
imp 32672 89
+ 3668 1
= 32674 1376
imp 32675 89
all 32676
imp 32677 89
imp 108 32678
imp 32673 32679
all 32680
= 32674 148
imp 32682 89
all 32683
imp 32684 89
imp 108 32685
imp 564 32686
all 32687
all 32688
spec 157 51 3030
spec 32689 168 32690
spec 32681 112 32691
spec 32669 112 32692
mp 24791 32693 24804
spec 92 112 3030
mp 23910 32694 32695
mp 32628 32663 32696
mp 32610 32623 32697
mp 32603 32606 32698
mp 531 3030 32699
* 1 32596
+ 32701 127
* 32702 253
+ 32703 5
= 32598 32704
spec 32568 32702 3030
s 541
* 32707 32564
+ 435 32708
* 1 32564
+ 32710 435
* 32711 499
+ 32712 17
= 32709 32713
s 31806
* 31221 583
+ 32716 5
* 32715 32717
+ 583 32718
* 1 32717
+ 32720 583
* 32721 31222
+ 32722 5
= 32719 32723
all 32724
s 31829
* 31256 17
+ 32727 5
* 32726 32728
+ 17 32729
* 1 32728
+ 32731 17
* 32732 31257
+ 32733 5
= 32730 32734
all 32735
all 32736
spec 526 252 3030
spec 32737 127 32738
spec 32725 5 32739
spec 32714 1 32740
mp 32705 32706 32741
intro 32742
mp 32570 32700 32743
intro 32744
mp 32573 3030 32745
= 31884 32578
imp 32747 89
all 32748
imp 32749 89
* 30426 1
= 32751 5
imp 32752 89
all 32753
imp 32754 89
= 6477 30463
imp 32756 89
all 32757
imp 32758 89
imp 32759 89
imp 30462 32760
imp 32761 89
imp 32755 32762
imp 30470 32763
+ 32716 112
* 32512 32765
= 169 30472
imp 32767 89
all 32768
imp 32769 89
+ 30477 17
= 794 32771
imp 32772 89
all 32773
imp 32774 89
imp 32775 89
imp 32770 32776
imp 32777 89
* 30472 1
= 32779 5
imp 32780 89
all 32781
imp 32782 89
= 4890 32771
imp 32784 89
all 32785
imp 32786 89
imp 32787 89
imp 32770 32788
imp 32789 89
imp 32783 32790
imp 32778 32791
all 32792
= 169 31006
imp 32794 89
all 32795
imp 32796 89
+ 31011 17
= 894 32798
imp 32799 89
all 32800
imp 32801 89
imp 32802 89
imp 32797 32803
imp 32804 89
* 31006 1
= 32806 5
imp 32807 89
all 32808
imp 32809 89
= 8240 32798
imp 32811 89
all 32812
imp 32813 89
imp 32814 89
imp 32797 32815
imp 32816 89
imp 32810 32817
imp 32805 32818
all 32819
all 32820
= 1035 533
imp 32822 89
all 32823
imp 32824 89
imp 32825 89
imp 531 32826
imp 32827 89
+ 1035 5
= 32829 533
imp 32830 89
all 32831
imp 32832 89
imp 32833 89
imp 531 32834
imp 32835 89
imp 545 32836
imp 32828 32837
all 32838
all 32839
all 32840
spec 559 583 3030
spec 32841 435 32842
spec 32821 5 32843
spec 32793 1 32844
spec 32764 32766 32845
mp 599 32846 3030
= 31884 32575
imp 32848 89
all 32849
imp 32850 89
* 844 590
s 32852
* 32853 127
s 32854
= 32751 32855
imp 32856 89
all 32857
imp 32858 89
* 32855 5
= 32751 32860
imp 32861 89
all 32862
imp 32863 89
imp 32859 32864
= 32779 17
imp 32866 89
all 32867
imp 32868 89
= 32779 69
imp 32870 89
all 32871
imp 32872 89
imp 32869 32873
all 32874
spec 335 32509 3030
spec 32875 32512 32876
spec 32865 32765 32877
= 7 583
imp 32879 89
all 32880
imp 32881 89
* 6 590
s 32883
* 32884 1
= 32885 32855
imp 32886 89
all 32887
imp 32888 89
imp 32882 32889
spec 32890 5 3030
mp 582 32891 3030
mp 32851 32878 32892
mp 32750 32847 32893
intro 32894
intro 32895
gen 32896
gen 32897
mp 32590 32746 32898
intro 32899
mp 32593 32599 32900
intro 32901
mp 32561 3030 32902
intro 32903
gen 32904
mp 32520 32543 32905
intro 32906
dne 32907
intro 32908
intro 32909
intro 32910
gen 32911
gen 32912
gen 32913
gen 32914
mp 623 32507 32915
intro 32916
mp 531 3030 3030
intro 32918
intro 32919
mp 539 3030 32920
intro 32921
dne 32922
mp 531 3030 32923
mp 537 3030 3030
intro 32925
intro 32926
mp 539 3030 32927
intro 32928
dne 32929
+ 583 17
= 32931 32544
imp 32932 89
all 32933
imp 32934 89
= 31806 17
imp 32936 89
all 32937
+ 31262 127
= 1467 32939
imp 32940 89
all 32941
imp 32942 89
* 8 31222
+ 32944 112
= 32931 32945
spec 32941 8 3030
* 18 31257
+ 32948 127
= 20575 32949
* 5 31222
+ 32951 112
subst 7826 583 32952 3030 7833
* 17 31257
+ 32954 127
+ 32955 1
= 32956 32949
* 31257 5
= 1 32958
refl 31806
law 32960
subst 32959 31806 17 3030 32961
subst 4356 17 31806 32962 6092
+ 32955 32958
= 32964 1
* 1 4285
+ 13925 112
+ 26144 32967
+ 5 32968
+ 7780 32969
+ 32966 32970
+ 1 32971
= 1 32949
= 32949 1
+ 26144 13925
+ 5 32975
+ 7780 32976
+ 32966 32977
+ 1 32978
+ 32979 112
+ 26163 18006
+ 17 32981
+ 6096 32982
+ 27282 32983
+ 5 32984
+ 32985 127
= 32986 1
+ 32978 112
+ 1 32988
+ 32984 127
+ 5 32990
= 32991 8
= 32990 1
+ 32977 112
+ 32966 32994
+ 32983 127
+ 27282 32996
+ 27282 1
= 32997 32998
= 32996 1
+ 32976 112
+ 7780 33001
+ 32982 127
+ 6096 33003
+ 6096 1
= 33004 33005
= 33003 1
+ 32975 112
+ 5 33008
+ 32981 127
+ 17 33010
= 33011 25
+ 32981 1
+ 18006 1
+ 26163 33014
= 33013 33015
+ 26293 5
+ 33017 1
+ 26293 8
= 33018 33019
all 33020
spec 23 26144 3030
spec 33021 13925 33022
spec 33016 112 33023
refl 33009
law 33025
subst 33012 33008 32968 33024 33026
+ 32982 1
+ 17 33013
= 33028 33029
spec 3571 32975 3572
spec 33030 112 33031
subst 33007 33009 32969 33027 33032
refl 33002
law 33034
subst 33006 33001 32969 33033 33035
+ 32983 1
+ 6096 33028
= 33037 33038
+ 6167 5
+ 33040 1
+ 6167 8
= 33041 33042
all 33043
spec 23 7780 3030
spec 33044 32976 33045
spec 33039 112 33046
subst 33000 33002 32970 33036 33047
refl 32995
law 33049
subst 32999 32994 32970 33048 33050
+ 32984 1
+ 27282 33037
= 33052 33053
+ 27289 5
+ 33055 1
+ 27289 8
= 33056 33057
all 33058
spec 23 32966 3030
spec 33059 32977 33060
spec 33054 112 33061
subst 32993 32995 32971 33051 33062
refl 32989
law 33064
subst 32992 32988 32971 33063 33065
+ 32985 1
+ 5 33052
= 33067 33068
spec 22 32978 3945
spec 33069 112 33070
subst 32987 32989 32972 33066 33071
= 32949 16426
= 32948 1
+ 4285 435
+ 51 33075
* 13 33076
+ 14754 583
+ 51 33078
* 12035 33079
= 33080 1
+ 32966 7780
+ 1 33082
+ 33083 32976
+ 27282 6096
+ 5 33085
+ 33086 32982
= 33087 1
+ 33082 32976
+ 1 33089
+ 33085 32982
+ 5 33091
= 33092 8
+ 33085 1
+ 27282 33005
= 33094 33095
spec 33059 7780 33060
spec 33096 32976 33097
refl 33090
law 33099
subst 33093 33089 32978 33098 33100
+ 33086 1
+ 5 33094
= 33102 33103
spec 22 33082 3945
spec 33104 32976 33105
subst 33088 33090 32979 33101 33106
* 1 33076
* 5 33076
+ 33108 33109
* 5 33079
* 17 33079
+ 33111 33112
= 33113 1
+ 33083 33109
+ 33086 33112
= 33116 33102
= 33112 1
* 5 33075
+ 3594 33119
* 17 33078
+ 3597 33121
= 33122 1
+ 5 33119
+ 17 33121
= 33125 25
* 17 14756
+ 26163 70
= 33127 33128
spec 3619 4285 3620
spec 33129 435 33130
refl 33124
law 33132
subst 33126 33119 32975 33131 33133
+ 1 33121
= 33122 33135
refl 33120
law 33137
subst 33136 3594 5 3609 33138
subst 33123 33124 32976 33134 33139
spec 3615 33075 3621
subst 33118 33120 32976 33140 33141
refl 33115
law 33143
subst 33117 33109 32976 33142 33144
+ 1 33112
= 33113 33146
= 33111 1
* 1 33075
+ 52 33149
* 5 33078
+ 3594 33151
= 33152 1
+ 1 33149
+ 5 33151
= 33155 8
* 5 14756
+ 27282 59
= 33157 33158
spec 73 4285 4163
spec 33159 435 33160
refl 33154
law 33162
subst 33156 33149 33082 33161 33163
+ 1 33151
= 33152 33165
refl 33150
law 33167
subst 33166 52 1 4156 33168
subst 33153 33154 33083 33164 33169
spec 4162 33075 4164
subst 33148 33150 33083 33170 33171
refl 33110
law 33173
subst 33147 33108 33083 33172 33174
subst 33114 33115 33084 33145 33175
spec 12805 33076 12806
subst 33081 33110 33084 33176 33177
subst 33081 33084 32979 33107 33178
* 13 31222
* 12035 31257
= 33181 12803
= 31257 1
+ 33075 51
+ 33078 51
= 33185 1
+ 4285 14271
+ 14754 302
+ 51 14756
= 33188 33189
+ 6098 8
+ 6098 1
+ 5 33192
= 33191 33193
all 33194
spec 34 4285 3030
spec 33195 51 33196
spec 33190 435 33197
+ 4285 14346
+ 14754 2215
= 33200 14756
refl 33199
law 33202
subst 33201 14346 14271 25425 33203
+ 33078 1
+ 14754 1104
= 33205 33206
+ 6098 5
+ 33208 1
= 33209 33191
all 33210
spec 23 4285 3030
spec 33211 435 33212
spec 33207 51 33213
subst 33186 33199 33187 33204 33214
subst 33186 33187 33076 33198 33215
s 33075
= 1 33185
+ 33075 0
s 33219
+ 33078 0
s 33221
= 33222 193
add0 33075
law 33224
refl 33220
law 33226
subst 33223 33219 33075 33225 33227
addS 33075 0
law 33229
subst 33186 33220 33217 33228 33230
refl 33184
law 33232
subst 33218 33184 33217 33231 33233
= 31257 193
= 31256 1
* 14269 435
* 14271 583
= 33238 1
+ 435 4285
spec 21973 4285 21974
+ 8991 4285
+ 6890 14754
+ 1 14754
= 33243 33244
spec 56 435 3030
refl 33242
law 33247
subst 33245 8991 435 33246 33248
= 27238 27240
spec 3365 127 3366
spec 33250 435 33251
subst 33239 33242 33240 33249 33252
subst 33239 33240 33075 33241 33253
= 31256 6342
refl 31221
law 33256
subst 33255 632 14269 14365 33257
subst 33236 33237 33075 33254 33258
refl 31222
law 33260
subst 33235 31221 33075 33259 33261
subst 33183 33217 33184 33234 33262
subst 33183 33184 33076 33216 33263
refl 33180
law 33265
subst 33182 31222 33076 33264 33266
= 32948 31262
refl 32944
law 33269
subst 33268 8 13 12862 33270
subst 33074 33180 33077 33267 33271
subst 33074 33077 32979 33179 33272
refl 32945
law 33274
subst 33073 32944 32979 33273 33275
subst 32974 32980 32972 33072 33276
subst 32973 32945 32972 33277 33275
+ 32969 33083
+ 18006 127
+ 26163 33280
+ 17 33281
+ 33282 33086
= 33283 1
+ 7780 32968
+ 32966 33285
+ 1 33286
+ 5 33287
+ 6096 33281
+ 27282 33289
+ 5 33290
+ 17 33291
= 33292 1
+ 5 33286
+ 1 33294
+ 17 33290
+ 5 33296
= 33297 8
= 33296 1
+ 5 33285
+ 32966 33300
+ 17 33289
+ 27282 33302
= 33303 32998
+ 17 33005
+ 6096 25
= 33305 33306
spec 3459 7780 3460
spec 33307 32968 33308
refl 33301
law 33310
subst 33304 33300 32970 33309 33311
+ 17 32998
+ 27282 25
= 33313 33314
spec 3459 32966 3460
spec 33315 33285 33316
subst 33299 33301 32971 33312 33317
refl 33295
law 33319
subst 33298 33294 32971 33318 33320
spec 32 33286 10446
subst 33293 33295 32972 33321 33322
+ 32968 33083
+ 5 33324
+ 33281 33086
+ 17 33326
= 33327 25
= 33326 1
+ 7780 32967
+ 32966 33330
+ 1 33331
+ 26144 33332
+ 6096 33280
+ 27282 33334
+ 5 33335
+ 26163 33336
= 33337 1
+ 26144 33331
+ 1 33339
+ 26163 33335
+ 5 33341
= 33342 8
= 33341 1
+ 26144 33330
+ 32966 33345
+ 26163 33334
+ 27282 33347
= 33348 32998
+ 26163 33005
+ 26163 1
+ 6096 33351
= 33350 33352
+ 26293 1
+ 5 33354
= 33019 33355
all 33356
spec 34 26144 3030
spec 33357 7780 33358
spec 33353 32967 33359
refl 33346
law 33361
subst 33349 33345 33285 33360 33362
+ 26163 32998
+ 27282 33351
= 33364 33365
spec 33357 32966 33358
spec 33366 33330 33367
subst 33344 33346 33286 33363 33368
refl 33340
law 33370
subst 33343 33339 33286 33369 33371
+ 26163 8
+ 5 33351
= 33373 33374
spec 33357 1 33358
spec 33375 33331 33376
subst 33338 33340 33287 33372 33377
+ 32967 33083
+ 26144 33379
+ 33280 33086
+ 26163 33381
= 33382 33351
= 33381 1
+ 7780 112
+ 32966 33385
+ 1 33386
+ 13925 33387
+ 6096 127
+ 27282 33389
+ 5 33390
+ 18006 33391
= 33392 1
+ 13925 33386
+ 1 33394
+ 18006 33390
+ 5 33396
= 33397 8
= 33396 1
+ 13925 33385
+ 32966 33400
+ 18006 33389
+ 27282 33402
= 33403 32998
+ 18006 33005
+ 6096 33014
= 33405 33406
+ 6013 8
+ 5 25653
= 33408 33409
all 33410
spec 34 13925 3030
spec 33411 7780 33412
spec 33407 112 33413
refl 33401
law 33415
subst 33404 33400 33330 33414 33416
+ 18006 32998
+ 27282 33014
= 33418 33419
spec 33411 32966 33412
spec 33420 33385 33421
subst 33399 33401 33331 33417 33422
refl 33395
law 33424
subst 33398 33394 33331 33423 33425
+ 18006 8
+ 5 33014
= 33427 33428
spec 33411 1 33412
spec 33429 33386 33430
subst 33393 33395 33332 33426 33431
+ 112 33083
+ 13925 33433
+ 127 33086
+ 18006 33435
= 33436 33014
= 33435 1
+ 112 33082
+ 1 33439
+ 127 33085
+ 5 33441
= 33442 8
= 33441 1
+ 112 7780
+ 32966 33445
+ 127 6096
+ 27282 33447
= 33448 32998
spec 16427 7780 16428
refl 33446
law 33451
subst 33449 33445 33385 33450 33452
+ 127 32998
+ 27282 128
= 33454 33455
spec 16320 32966 16321
spec 33456 7780 33457
subst 33444 33446 33386 33453 33458
refl 33440
law 33460
subst 33443 33439 33386 33459 33461
spec 16320 1 16321
spec 21284 33082 33463
subst 33438 33440 33387 33462 33464
refl 33434
law 33466
subst 33437 33433 33387 33465 33467
+ 33280 1
+ 18006 128
= 33469 33470
+ 6013 5
+ 33472 1
= 33473 33408
all 33474
spec 23 13925 3030
spec 33475 112 33476
spec 33471 33083 33477
subst 33384 33434 33388 33468 33478
subst 33384 33388 33332 33432 33479
refl 33380
law 33481
subst 33383 33379 33332 33480 33482
+ 33281 1
+ 26163 33469
= 33484 33485
spec 33021 32967 33022
spec 33486 33083 33487
subst 33329 33380 33333 33483 33488
subst 33329 33333 33287 33378 33489
refl 33325
law 33491
subst 33328 33324 33287 33490 33492
+ 33282 1
+ 17 33484
= 33494 33495
spec 3571 32968 3572
spec 33496 33083 33497
subst 33284 33325 33288 33493 33498
subst 33284 33288 32972 33323 33499
+ 32969 31806
+ 33282 32958
= 33502 33494
= 32958 1
* 33076 1
* 33079 5
= 33506 1
* 33075 1
+ 55 33508
* 33078 5
+ 233 33510
= 33511 1
+ 1 33508
+ 5 33510
= 33514 8
= 33510 1
* 4285 1
+ 33517 6067
* 14754 5
+ 33519 6317
= 33520 1
+ 32966 6067
+ 27282 6317
= 33523 32998
refl 33522
law 33525
subst 33524 6067 7780 26670 33526
= 33520 27247
= 33519 1
* 127 7780
* 435 6096
= 33531 1
* 2471 435
* 13925 1
* 5 6067
= 33534 33535
spec 85 127 3194
spec 33536 435 33537
* 4401 435
* 6066 583
= 33540 6342
spec 14223 1 14224
refl 33539
law 33543
subst 33541 4401 2471 33542 33544
= 1 33540
spec 26977 1 26978
spec 26617 435 33547
subst 33546 33539 33530 33548 33544
subst 33532 33539 33533 33545 33549
subst 33532 33533 32966 33538 33550
* 127 6067
* 435 6317
= 33553 6067
refl 33552
law 33555
subst 33554 6067 7780 26670 33556
spec 27449 1 27450
subst 33529 33552 33530 33557 33558
subst 33529 33530 32966 33551 33559
refl 33518
law 33561
subst 33528 33517 32966 33560 33562
subst 33521 33522 33082 33527 33563
* 33078 1
+ 27447 6349
= 33565 33566
* 33208 1
+ 27473 59
= 33568 33569
all 33570
spec 80 4285 3030
spec 33571 435 33572
spec 33567 1 33573
subst 33516 33518 33082 33564 33574
refl 33513
law 33576
subst 33515 33508 33082 33575 33577
+ 1 33510
= 33511 33579
refl 33509
law 33581
subst 33580 55 1 3353 33582
subst 33512 33513 33083 33578 33583
* 33079 1
+ 55 33565
= 33585 33586
spec 3365 33075 3366
spec 33587 1 33588
subst 33507 33509 33083 33584 33589
= 32958 64
subst 33591 31222 33076 33264 32961
subst 33504 33505 33083 33590 33592
refl 33501
law 33594
subst 33503 31806 33083 33593 33595
+ 1 32958
= 32964 33597
= 32955 1
= 32955 16426
= 32954 1
= 32954 70
refl 32951
law 33603
subst 33602 31222 33076 33264 33604
subst 33601 33109 32976 33142 33605
refl 32952
law 33607
subst 33600 32951 32976 33606 33608
subst 33599 33001 32969 33033 33609
+ 32952 31806
refl 33611
law 33612
subst 33598 32952 32969 33610 33613
subst 32965 33501 33279 33596 33614
subst 32965 33279 32972 33500 33615
subst 32965 32972 32945 33278 33616
subst 32957 31806 17 32963 33617
subst 32950 32952 583 32953 33618
mp 32946 32947 33619
intro 33620
mp 32943 3030 33621
intro 33622
gen 33623
mp 32938 3030 33624
intro 33625
dne 33626
mp 32935 3030 33627
intro 33628
gen 33629
mp 536 32930 33630
intro 33631
dne 33632
mp 550 32924 33633
intro 33634
intro 33635
intro 33636
gen 33637
gen 33638
gen 33639
gen 33640
gen 33641
mp 560 32917 33642
intro 33643
+ 14889 17
* 737 33645
+ 112 33646
= 33647 1
* 1 3926
* 1 4019
+ 17 3926
+ 5 33651
+ 33650 33652
+ 33649 33653
+ 22196 33654
+ 64 33655
* 5 33645
+ 33657 112
* 33658 632
+ 33659 17
= 1 33660
= 33660 1
+ 33650 33651
+ 33649 33663
+ 22196 33664
+ 64 33665
+ 33666 5
* 5 2996
* 112 13942
* 5 33669
+ 112 2996
+ 33670 33671
+ 33668 33672
+ 26171 33673
+ 3126 33674
+ 33675 17
= 33676 1
+ 33665 5
+ 64 33678
+ 33674 17
+ 3126 33680
= 33681 3128
= 33680 1
+ 33664 5
+ 22196 33684
+ 33673 17
+ 26171 33686
= 33687 26200
= 33686 1
+ 33663 5
+ 33649 33690
+ 33672 17
+ 33668 33692
+ 33668 1
= 33693 33694
= 33692 1
+ 33651 5
+ 33650 33697
+ 33671 17
+ 33670 33699
+ 33670 1
= 33700 33701
= 33699 1
+ 5 3926
+ 17 33704
+ 112 25
+ 17 113
= 33706 33707
spec 21285 5 21286
spec 33708 3926 33709
+ 17 4038
+ 2996 17
+ 112 33712
= 33713 113
+ 2996 1
+ 1 2996
= 33715 33716
spec 15 3926 3030
spec 33717 5 33718
refl 33711
law 33720
subst 33714 4038 33704 33719 33721
+ 33671 1
+ 112 33715
= 33723 33724
spec 7886 3926 7887
spec 33725 5 33726
subst 33703 33711 33705 33722 33727
subst 33703 33705 33652 33710 33728
refl 33698
law 33730
subst 33702 33697 33652 33729 33731
+ 33672 1
+ 33670 33723
= 33733 33734
* 127 13964
* 17 33736
+ 33737 5
+ 33738 1
+ 33737 8
= 33739 33740
all 33741
spec 23 33650 3030
spec 33742 33651 33743
spec 33735 5 33744
subst 33696 33698 33653 33732 33745
refl 33691
law 33747
subst 33695 33690 33653 33746 33748
+ 33673 1
+ 33668 33733
= 33750 33751
* 17 4285
+ 33753 5
+ 33754 1
+ 33753 8
= 33755 33756
all 33757
spec 23 33649 3030
spec 33758 33663 33759
spec 33752 5 33760
subst 33689 33691 33654 33749 33761
refl 33685
law 33763
subst 33688 33684 33654 33762 33764
+ 33674 1
+ 26171 33750
= 33766 33767
spec 26572 33664 26573
spec 33768 5 33769
subst 33683 33685 33655 33765 33770
refl 33679
law 33772
subst 33682 33678 33655 33771 33773
+ 33675 1
+ 3126 33766
= 33775 33776
spec 4041 33665 4042
spec 33777 5 33778
subst 33677 33679 33656 33774 33779
= 33660 42
= 33659 1
+ 33649 17
+ 64 33783
* 33784 16420
+ 33668 112
+ 3126 33786
* 33787 14269
= 33788 1
+ 64 22196
+ 33790 33664
+ 3126 26171
+ 33792 1
+ 3126 26200
= 33793 33794
spec 4041 22196 4042
spec 33795 33664 33796
* 64 16420
* 33783 16420
+ 33798 33799
* 3126 14269
* 33786 14269
+ 33801 33802
= 33803 1
+ 33790 33799
+ 33792 33802
= 33806 33793
= 33802 1
+ 33649 33650
+ 33809 33651
+ 33668 33670
+ 33811 1
+ 33668 33701
= 33812 33813
spec 33758 33650 33759
spec 33814 33651 33815
* 33649 16420
* 17 16420
+ 33817 33818
* 33668 14269
* 112 14269
+ 33820 33821
= 33822 1
+ 33809 33818
+ 33811 33821
= 33825 33812
= 33821 1
+ 3597 3926
+ 6051 2996
= 33829 33716
refl 33828
law 33831
subst 33830 3597 17 8111 33832
spec 8117 112 8123
subst 33827 33828 33651 33833 33834
refl 33824
law 33836
subst 33826 33818 33651 33835 33837
+ 1 33821
= 33822 33839
= 33820 1
* 33649 51
* 33649 112
+ 33842 33843
* 33668 51
* 33668 127
+ 33845 33846
= 33847 1
+ 33649 33843
+ 33668 33846
= 33850 33694
= 33846 1
* 3926 112
* 1 33853
* 2996 127
* 5 33855
= 33856 59
* 112 4401
= 18217 33858
spec 8022 112 8023
spec 33859 112 33860
refl 33854
law 33862
subst 33857 33853 4019 33861 33863
* 33668 1
* 5 18217
= 33865 33866
spec 85 3926 3194
spec 33867 112 33868
subst 33852 33854 33650 33864 33869
refl 33849
law 33871
subst 33851 33843 33650 33870 33872
+ 1 33846
= 33847 33874
spec 53 33649 3030
refl 33844
law 33877
subst 33875 33842 33649 33876 33878
subst 33848 33849 33809 33873 33879
* 33668 302
+ 33845 33865
= 33881 33882
* 33753 8
* 33753 5
* 33753 1
+ 33885 33886
= 33884 33887
all 33888
spec 74 33649 3030
spec 33889 51 33890
spec 33883 112 33891
subst 33841 33844 33809 33880 33892
refl 33819
law 33894
subst 33840 33817 33809 33893 33895
subst 33823 33824 33810 33838 33896
* 33786 1
+ 33865 324
= 33898 33899
* 33754 1
+ 33886 59
= 33901 33902
all 33903
spec 80 33649 3030
spec 33904 17 33905
spec 33900 16420 33906
subst 33808 33819 33810 33897 33907
subst 33808 33810 33664 33816 33908
refl 33805
law 33910
subst 33807 33799 33664 33909 33911
+ 1 33802
= 33803 33913
= 33801 1
+ 4064 21666
+ 4067 21984
= 33917 1
+ 64 21666
+ 3126 21984
= 33920 3128
refl 33919
law 33922
subst 33921 21666 22196 22200 33923
+ 1 21984
= 33917 33925
refl 33916
law 33927
subst 33926 4064 64 4087 33928
subst 33918 33919 33790 33924 33929
spec 4094 112 4102
subst 33915 33916 33790 33930 33931
refl 33800
law 33933
subst 33914 33798 33790 33932 33934
subst 33804 33805 33791 33912 33935
* 33787 1
+ 3191 33898
= 33937 33938
spec 4131 33783 4132
spec 33939 16420 33940
subst 33789 33800 33791 33936 33941
subst 33789 33791 33666 33797 33942
* 33784 369
* 33787 632
= 33945 33937
refl 33944
law 33947
subst 33946 369 16420 17281 33948
= 33659 16873
= 33658 1
+ 64 33649
+ 33952 17
+ 3126 33668
+ 33954 1
+ 3126 33694
= 33955 33956
spec 4041 33649 4042
spec 33957 17 33958
= 33658 20575
= 33657 1
* 1 33704
spec 15431 3926 15432
= 33657 59
= 33645 1
= 33645 42
spec 16214 17 16215
refl 516
law 33968
subst 33966 419 3926 33967 33969
subst 33965 4038 33704 33719 33970
refl 519
law 33972
subst 33964 516 33704 33971 33973
subst 33961 33962 33952 33963 33974
refl 520
law 33976
subst 33960 519 33952 33975 33977
subst 33951 33953 33784 33959 33978
refl 521
law 33980
subst 33950 520 33784 33979 33981
subst 33782 33944 33785 33949 33982
subst 33782 33785 33666 33943 33983
refl 522
law 33985
subst 33781 521 33666 33984 33986
subst 33662 33667 33656 33780 33987
subst 33661 522 33656 33988 33986
+ 33650 33704
+ 33649 33990
+ 22196 33991
+ 64 33992
+ 17 33993
+ 17 2996
+ 33670 33995
+ 33668 33996
+ 26171 33997
+ 3126 33998
+ 112 33999
= 34000 1
+ 17 33992
+ 64 34002
+ 112 33998
+ 3126 34004
= 34005 3128
= 34004 1
+ 17 33991
+ 22196 34008
+ 112 33997
+ 26171 34010
= 34011 26200
= 34010 1
+ 17 33990
+ 33649 34014
+ 112 33996
+ 33668 34016
= 34017 33694
= 34016 1
+ 33650 33705
+ 112 33995
+ 33670 34021
= 34022 33701
refl 34020
law 34024
subst 34023 33705 33652 33710 34025
+ 112 33701
+ 33670 113
= 34027 34028
spec 21285 33650 21286
spec 34029 33704 34030
subst 34019 34020 33653 34026 34031
refl 34015
law 34033
subst 34018 34014 33653 34032 34034
+ 112 33694
+ 33668 113
= 34036 34037
spec 21285 33649 21286
spec 34038 33990 34039
subst 34013 34015 33654 34035 34040
refl 34009
law 34042
subst 34012 34008 33654 34041 34043
+ 112 26200
+ 26171 113
= 34045 34046
spec 21285 22196 21286
spec 34047 33991 34048
subst 34007 34009 33655 34044 34049
refl 34003
law 34051
subst 34006 34002 33655 34050 34052
+ 112 3128
+ 3126 113
= 34054 34055
spec 21285 64 21286
spec 34056 33992 34057
subst 34001 34003 33656 34053 34058
= 33647 113
= 33646 1
+ 51 17179
* 34062 33704
+ 51 17181
* 34064 33995
= 34065 1
+ 22196 33809
+ 64 34067
+ 33704 34068
+ 26171 33811
+ 3126 34070
+ 33995 34071
= 34072 1
+ 33650 3926
+ 33649 34074
+ 22196 34075
+ 64 34076
+ 5 34077
+ 33670 2996
+ 33668 34079
+ 26171 34080
+ 3126 34081
+ 17 34082
= 34083 1
+ 5 34076
+ 64 34085
+ 17 34081
+ 3126 34087
= 34088 3128
= 34087 1
+ 5 34075
+ 22196 34091
+ 17 34080
+ 26171 34093
= 34094 26200
= 34093 1
+ 5 34074
+ 33649 34097
+ 17 34079
+ 33668 34099
= 34100 33694
+ 17 33701
+ 33670 25
= 34102 34103
spec 3459 33650 3460
spec 34104 3926 34105
refl 34098
law 34107
subst 34101 34097 33990 34106 34108
+ 17 33694
+ 33668 25
= 34110 34111
spec 3459 33649 3460
spec 34112 34074 34113
subst 34096 34098 33991 34109 34114
refl 34092
law 34116
subst 34095 34091 33991 34115 34117
+ 17 26200
+ 26171 25
= 34119 34120
spec 3459 22196 3460
spec 34121 34075 34122
subst 34090 34092 33992 34118 34123
refl 34086
law 34125
subst 34089 34085 33992 34124 34126
spec 10435 34076 10436
subst 34084 34086 33993 34127 34128
+ 3926 34068
+ 5 34130
+ 2996 34071
+ 17 34132
= 34133 25
= 34132 1
+ 3926 34067
+ 64 34136
+ 2996 34070
+ 3126 34138
= 34139 3128
= 34138 1
+ 3926 33809
+ 22196 34142
+ 2996 33811
+ 26171 34144
= 34145 26200
= 34144 1
+ 3926 33650
+ 33649 34148
+ 2996 33670
+ 33668 34150
= 34151 33694
spec 33717 33650 33718
refl 34149
law 34154
subst 34152 34148 34074 34153 34155
+ 2996 33694
+ 33668 33715
= 34157 34158
all 14834
spec 34 3926 3030
spec 34160 33649 34161
spec 34159 33650 34162
subst 34147 34149 34075 34156 34163
refl 34143
law 34165
subst 34146 34142 34075 34164 34166
+ 2996 26200
+ 26171 33715
= 34168 34169
spec 34160 22196 34161
spec 34170 33809 34171
subst 34141 34143 34076 34167 34172
refl 34137
law 34174
subst 34140 34136 34076 34173 34175
+ 2996 3128
+ 3126 33715
= 34177 34178
spec 34160 64 34161
spec 34179 34067 34180
subst 34135 34137 34077 34176 34181
refl 34131
law 34183
subst 34134 34130 34077 34182 34184
+ 33995 1
+ 17 33715
= 34186 34187
spec 3571 3926 3572
spec 34188 34068 34189
subst 34073 34131 34078 34185 34190
subst 34073 34078 33993 34129 34191
* 51 33704
* 17179 33704
+ 34193 34194
* 51 33995
* 17181 33995
+ 34196 34197
= 34198 1
+ 33704 34194
+ 33995 34197
= 34201 34186
= 34197 1
+ 22196 33650
+ 33952 34204
+ 26171 33670
+ 33954 34206
= 34207 1
+ 33649 34204
+ 64 34209
+ 33668 34206
+ 3126 34211
= 34212 3128
+ 33668 26200
+ 26171 33694
= 34214 34215
+ 33753 1
+ 5 34217
= 33756 34218
all 34219
spec 34 33649 3030
spec 34220 22196 34221
spec 34216 33650 34222
refl 34210
law 34224
subst 34213 34209 34067 34223 34225
spec 33957 34204 33958
subst 34208 34210 34068 34226 34227
* 2473 33704
+ 33962 34229
* 5 33995
* 13905 33995
+ 34231 34232
= 34233 1
+ 33952 34229
+ 33954 34232
= 34236 33955
= 34232 1
* 2473 5
* 2473 3926
+ 34239 34240
* 13905 17
* 13905 2996
+ 34242 34243
= 34244 1
+ 22196 34240
+ 26171 34243
= 34247 26200
= 34243 1
* 112 3926
* 1 34250
* 127 2996
* 5 34252
= 34253 59
= 34252 1
* 419 112
* 14889 127
= 34257 2471
refl 34256
law 34259
subst 34258 419 3926 33967 34260
= 1 34257
* 14889 1
* 127 324
= 34263 34264
spec 26618 17 26619
spec 34265 112 34266
subst 34262 34256 34250 34267 34260
subst 34255 34256 33853 34261 34268
subst 34255 33853 4019 33861 34269
refl 34251
law 34271
subst 34254 34250 4019 34270 34272
* 13905 1
* 5 4401
= 34274 34275
spec 85 112 3194
spec 34276 3926 34277
subst 34249 34251 33650 34273 34278
refl 34246
law 34280
subst 34248 34240 33650 34279 34281
+ 1 34243
= 34244 34283
= 34242 1
* 1 148
* 5 146
= 34287 59
refl 34286
law 34289
subst 34288 148 13887 16216 34290
spec 34276 5 34277
subst 34285 34286 22196 34291 34292
refl 34241
law 34294
subst 34284 34239 22196 34293 34295
subst 34245 34246 34204 34282 34296
* 13905 25
+ 34242 34274
= 34298 34299
* 13959 8
* 13959 5
* 13959 1
+ 34302 34303
= 34301 34304
all 34305
spec 74 2473 3030
spec 34306 5 34307
spec 34300 3926 34308
subst 34238 34241 34204 34297 34309
refl 34235
law 34311
subst 34237 34229 34204 34310 34312
+ 1 34232
= 34233 34314
refl 34230
law 34316
subst 34315 33962 33952 33963 34317
subst 34234 34235 34205 34313 34318
* 17181 1
+ 59 34274
= 34320 34321
spec 79 2473 4185
spec 34322 33704 34323
subst 34203 34230 34205 34319 34324
subst 34203 34205 34068 34228 34325
refl 34200
law 34327
subst 34202 34194 34068 34326 34328
+ 1 34197
= 34198 34330
= 34196 1
* 51 3926
+ 233 34333
* 51 2996
+ 3668 34335
= 34336 1
+ 5 34333
+ 17 34335
= 34339 25
spec 56 3926 3030
refl 34338
law 34342
subst 34340 34333 3926 34341 34343
+ 1 34335
= 34336 34345
refl 34334
law 34347
subst 34346 233 5 3674 34348
subst 34337 34338 33704 34344 34349
spec 5300 3926 5301
subst 34332 34334 33704 34350 34351
refl 34195
law 34353
subst 34331 34193 33704 34352 34354
subst 34199 34200 34069 34329 34355
* 34064 1
+ 55 34320
= 34357 34358
spec 3365 17179 3366
spec 34359 33704 34360
subst 34066 34195 34069 34356 34361
subst 34066 34069 33993 34192 34362
* 34062 516
* 34064 33645
= 34365 34357
refl 34364
law 34367
subst 34366 516 33704 33971 34368
* 1 33645
= 33646 34370
= 737 1
+ 17179 51
+ 17181 51
= 34374 1
+ 51 2473
+ 1 34376
spec 10338 2473 10340
+ 2473 51
+ 1 34379
+ 13905 51
+ 5 34381
= 34382 8
= 13978 14542
spec 15 2473 3030
spec 34384 51 34385
refl 34380
law 34387
subst 34383 34379 34376 34386 34388
spec 17203 51 17204
subst 34375 34380 34377 34389 34390
subst 34375 34377 34062 34378 34391
s 17179
= 1 34374
+ 17179 0
s 34395
+ 17181 0
s 34397
= 34398 193
add0 17179
law 34400
refl 34396
law 34402
subst 34399 34395 17179 34401 34403
addS 17179 0
law 34405
subst 34375 34396 34393 34404 34406
refl 34373
law 34408
subst 34394 34373 34393 34407 34409
= 737 193
= 639 1
* 16420 1
* 14269 5
= 34414 1
+ 55 324
+ 233 8018
= 34417 1
+ 1 324
+ 5 8018
= 34420 8
refl 34419
law 34422
subst 34421 324 2473 17313 34423
= 34417 17317
refl 34416
law 34426
subst 34425 55 1 3353 34427
subst 34418 34419 17179 34424 34428
spec 17337 1 17338
subst 34415 34416 17179 34429 34430
= 639 64
refl 374
law 34433
subst 34432 369 16420 17281 34434
subst 34412 34413 17179 34431 34435
refl 515
law 34437
subst 34411 374 17179 34436 34438
subst 34372 34393 34373 34410 34439
subst 34372 34373 34062 34392 34440
refl 517
law 34442
subst 34371 515 34062 34441 34443
subst 34061 34364 34063 34369 34444
subst 34061 34063 33993 34363 34445
refl 518
law 34447
subst 34060 517 33993 34446 34448
subst 33648 33994 33656 34059 34449
subst 33648 33656 522 33989 34450
gen 34451
gen 34452
gen 34453
gen 34454
mp 527 33644 34455
intro 34456
imp 494 32516
all 34458
imp 34459 89
all 34460
imp 34461 89
imp 204 34462
all 34463
spec 34463 1 3030
spec 92 1 3030
mp 92 34465 34466
intro 34467
imp 373 32516
all 34469
imp 34470 89
all 34471
imp 34472 89
imp 450 34473
imp 34463 34474
all 34475
imp 1230 505
all 34477
imp 34478 89
all 34479
imp 34480 89
imp 97 34481
ind 34463
* 6 112
s 34484
* 34485 1
* 253 0
s 34487
= 34486 34488
imp 34489 89
all 34490
imp 34491 89
imp 1230 34492
all 34493
spec 34479 0 3030
spec 181 1 3030
imp 97 186
imp 251 34497
all 29479
spec 125 193 3030
spec 34499 0 34500
spec 34498 1 34501
mp 1230 34502 3030
mp 97 34503 22884
mp 180 34496 34504
intro 34505
dne 34506
intro 34507
gen 34508
mp 34494 34495 34509
intro 34510
intro 34511
mp 34482 34483 34512
spec 31765 5 31766
mp 102 34514 31768
mp 450 34515 3030
mp 204 3030 34516
* 31257 17
s 34518
= 32526 34519
imp 34520 89
all 34521
imp 34522 89
imp 24115 34523
all 34524
imp 34525 89
all 34526
imp 34527 89
* 455 5
= 34529 32715
imp 34530 89
all 34531
imp 34532 89
imp 34533 89
all 34534
* 585 5
= 34536 32726
imp 34537 89
all 34538
imp 34539 89
imp 34540 89
all 34541
imp 34542 89
imp 24078 34543
imp 23910 34544
imp 31255 34545
imp 31248 34546
imp 30822 31305
imp 315 34548
all 34549
* 756 5
s 32751
= 34551 34552
imp 34553 89
all 34554
imp 34555 89
imp 34556 89
all 34557
imp 34558 89
imp 450 34559
imp 22978 34560
imp 34550 34561
imp 31301 34562
all 34563
= 302 590
imp 34565 89
all 34566
imp 34567 89
= 59 761
imp 34569 89
all 34570
imp 34571 89
imp 434 34572
imp 315 34573
all 34574
* 789 5
* 30546 1
s 34577
= 34576 34578
imp 34579 89
all 34580
imp 34581 89
imp 34582 89
all 34583
imp 34584 89
imp 450 34585
imp 446 34586
imp 34575 34587
imp 34568 34588
all 34589
all 34590
spec 471 112 3030
spec 34591 17 34592
spec 34564 17 34593
spec 34547 5 34594
mp 430 34595 3030
mp 442 34596 3030
spec 92 17 3030
mp 23854 34597 34598
mp 811 34599 3030
= 7 634
imp 34601 89
all 34602
imp 34603 89
* 32853 17
s 34605
= 32885 34606
imp 34607 89
all 34608
imp 34609 89
imp 34604 34610
all 34611
imp 34612 89
all 34613
imp 34614 89
= 7 844
imp 34616 89
all 34617
imp 34618 89
* 31518 1
* 31549 17
s 34621
= 34620 34622
imp 34623 89
all 34624
imp 34625 89
imp 34619 34626
all 34627
imp 34628 89
all 34629
imp 34630 89
* 127 34606
+ 34632 17
* 32853 34633
s 34634
= 32885 34635
imp 34636 89
all 34637
imp 34638 89
imp 34604 34639
all 34640
* 17 32715
+ 34642 1
spec 34629 34643 3030
* 789 1
= 34645 5
imp 34646 89
all 34647
imp 34648 89
s 32958
* 32575 34650
* 112 34650
+ 34652 5
* 31257 34653
s 34654
= 1 34635
* 32853 1
s 34657
* 127 34658
+ 34659 1
* 32853 34660
s 34661
* 32855 34658
= 34662 34663
* 31549 1
s 34665
* 5 34666
+ 34667 1
* 31549 34668
s 34669
* 31549 5
s 34671
* 34672 34666
= 34670 34673
all 34674
spec 482 31257 3030
spec 34675 112 34676
spec 34664 5 34677
refl 34655
law 34679
subst 34656 34655 34651 34678 34680
imp 7782 89
* 32855 34606
= 32885 34683
imp 34684 89
all 34685
imp 34686 89
* 31549 435
s 34688
= 34645 34689
imp 34690 89
all 34691
imp 34692 89
* 34689 5
= 34645 34694
imp 34695 89
all 34696
imp 34697 89
imp 34693 34698
= 32806 17
imp 34700 89
all 34701
imp 34702 89
= 32806 69
imp 34704 89
all 34705
imp 34706 89
imp 34703 34707
all 34708
* 193 583
s 34710
spec 335 34711 3030
spec 34709 32575 34712
spec 34699 34650 34713
= 7 435
imp 34715 89
all 34716
imp 34717 89
= 34620 34689
imp 34719 89
all 34720
imp 34721 89
imp 32882 34722
spec 34723 1 3030
spec 209 127 32465
spec 338 1 3030
spec 337 127 34726
mp 34604 34727 3030
mp 17769 34725 34728
mp 34682 34729 3030
mp 34718 34724 34730
mp 32889 34714 34731
mp 34687 3030 34732
intro 34733
* 31549 112
s 34735
* 34689 34736
= 34620 34737
imp 34738 89
all 34739
imp 34740 89
subst 20465 1 127 3030 20564
* 844 761
s 34743
* 34744 1
= 34745 5
imp 34746 89
all 34747
imp 34748 89
* 34650 32575
= 1 34683
* 32855 1
* 1 32855
= 34752 34753
spec 66 32575 3030
spec 34754 34650 34755
refl 34651
law 34757
subst 34751 34651 34750 34756 34758
* 30516 1
= 34760 34606
imp 34761 89
all 34762
imp 34763 89
= 34745 34736
imp 34765 89
all 34766
imp 34767 89
* 34736 5
= 34745 34769
imp 34770 89
all 34771
imp 34772 89
imp 34768 34773
* 938 794
s 34775
* 34776 1
= 34777 17
imp 34778 89
all 34779
imp 34780 89
= 34777 69
imp 34782 89
all 34783
imp 34784 89
imp 34781 34785
all 34786
spec 335 30487 3030
spec 34787 34650 34788
spec 34774 32575 34789
* 30487 17
= 34791 34650
spec 34762 17 3030
mp 34792 34793 3030
intro 34794
mp 34764 34790 34795
subst 34749 34750 34651 34759 34796
subst 34741 127 1 34742 34797
mp 34687 3030 34798
intro 34799
mp 34682 34734 34800
intro 34801
dne 34802
subst 34649 34651 34655 34681 34803
intro 34804
gen 34805
mp 34641 34644 34806
intro 34807
mp 34631 3030 34808
intro 34809
gen 34810
mp 34532 3030 34811
intro 34812
dne 34813
mp 34615 3030 34814
intro 34815
gen 34816
mp 34535 34600 34817
intro 34818
dne 34819
mp 34528 3030 34820
intro 34821
gen 34822
mp 34461 34517 34823
intro 34824
dne 34825
intro 34826
intro 34827
gen 34828
mp 34476 34513 34829
mp 34464 34468 34830
intro 34831
intro 34832
gen 34833
gen 34834
mp 514 34457 34835
intro 34836
s 148
* 17 34838
+ 34839 5
* 112 34840
s 34841
= 34842 1
* 1 3182
+ 2483 3126
+ 34844 34845
+ 51 34846
s 419
* 34848 34838
= 1 34849
= 34849 1
+ 51 3126
+ 51 2483
* 34852 34853
+ 51 3926
+ 51 13887
* 34855 34856
= 34857 1
+ 34844 3126
+ 34853 34859
* 5 4019
+ 34861 3926
+ 34856 34862
= 34863 1
+ 2483 34859
+ 51 34865
+ 13887 34862
+ 51 34867
= 34868 302
+ 34861 1
+ 13887 34870
+ 34861 13973
= 34871 34872
spec 14623 34844 14624
spec 34873 3126 34874
refl 34866
law 34876
subst 34869 34865 34846 34875 34877
+ 34856 1
+ 51 13973
= 34879 34880
spec 3476 2483 3477
spec 34881 34859 34882
subst 34864 34866 34847 34878 34883
* 51 34853
* 3126 34853
+ 34885 34886
* 51 34856
* 3926 34856
+ 34888 34889
= 34890 1
+ 34853 34886
+ 34856 34889
= 34893 34879
= 34889 1
+ 3126 34844
+ 1 3926
= 3928 34897
spec 15 3126 3030
spec 34898 34844 34899
* 3126 2483
+ 4067 34901
* 3926 51
* 3926 13887
+ 34903 34904
= 34905 1
+ 3126 34901
+ 3926 34904
= 34908 3928
= 34904 1
* 1 3070
* 5 34911
* 5 3242
* 17 34913
= 34914 1
* 64 3070
spec 3193 3070 3195
* 59 3070
* 69 3242
* 1 3242
= 34919 34920
refl 34918
law 34922
subst 34921 59 64 3202 34923
= 1 34919
spec 84 3070 3212
subst 34925 34918 34912 34926 34923
subst 34915 34918 34916 34924 34927
subst 34915 34916 34844 34917 34928
* 17 2483
* 5 34930
* 112 13887
* 17 34932
= 34933 70
= 34932 1
* 2483 17
* 13887 1
* 5 324
= 34937 34938
spec 85 17 3194
spec 34939 17 34940
* 70 17
* 148 112
= 34943 2473
spec 18111 1 18112
refl 34942
law 34946
subst 34944 70 2483 34945 34947
= 1 34943
spec 8022 1 8023
spec 3209 17 34950
subst 34949 34942 34930 34951 34947
subst 34935 34942 34936 34948 34952
subst 34935 34936 34911 34941 34953
refl 34931
law 34955
subst 34934 34930 34911 34954 34956
spec 18205 2483 18206
subst 34910 34931 34912 34957 34958
subst 34910 34912 34844 34929 34959
refl 34907
law 34961
subst 34909 34901 34844 34960 34962
+ 1 34904
= 34905 34964
spec 53 3126 3030
refl 34902
law 34967
subst 34965 4067 3126 34966 34968
subst 34906 34907 34896 34963 34969
* 3926 302
+ 34903 4097
= 34971 34972
* 2996 8
* 2996 5
+ 34975 18217
= 34974 34976
all 34977
spec 74 3126 3030
spec 34978 51 34979
spec 34973 2483 34980
subst 34895 34902 34896 34970 34981
subst 34895 34896 34859 34900 34982
refl 34892
law 34984
subst 34894 34886 34859 34983 34985
+ 1 34889
= 34890 34987
= 34888 1
* 51 2483
+ 3657 34990
+ 3657 16537
= 34992 1
+ 51 34990
+ 51 16537
= 34995 302
spec 56 2483 3030
refl 34994
law 34998
subst 34996 34990 2483 34997 34999
+ 1 16537
= 34992 35001
refl 34991
law 35003
subst 35002 3657 51 3680 35004
subst 34993 34994 34853 35000 35005
spec 3687 2483 3693
subst 34989 34991 34853 35006 35007
refl 34887
law 35009
subst 34988 34885 34853 35008 35010
subst 34891 34892 34860 34986 35011
* 34855 1
+ 55 4097
= 35013 35014
spec 3365 3126 3366
spec 35015 34853 35016
subst 34858 34887 34860 35012 35017
subst 34858 34860 34847 34884 35018
* 34852 473
* 34855 34838
= 35021 35013
= 34838 1
+ 2483 51
= 13973 14189
spec 15 2483 3030
spec 35025 51 35026
s 2483
+ 13887 51
= 1 35029
= 35029 1
+ 2483 0
s 35032
+ 13887 0
s 35034
= 35035 193
add0 2483
law 35037
refl 35033
law 35039
subst 35036 35032 2483 35038 35040
addS 2483 0
law 35042
subst 35031 35033 35028 35041 35043
refl 35024
law 35045
subst 35030 35024 35028 35044 35046
= 34838 193
refl 473
law 35049
subst 35048 70 2483 34945 35050
subst 35023 35028 35024 35047 35051
subst 35023 35024 34853 35027 35052
refl 35020
law 35054
subst 35022 473 34853 35053 35055
* 1 34838
= 34849 35057
= 34848 1
+ 3126 51
spec 34898 51 34899
s 3126
+ 3926 51
= 1 35063
= 35063 1
+ 3126 0
s 35066
+ 3926 0
s 35068
= 35069 193
add0 3126
law 35071
refl 35067
law 35073
subst 35070 35066 3126 35072 35074
addS 3126 0
law 35076
subst 35065 35067 35062 35075 35077
refl 35060
law 35079
subst 35064 35060 35062 35078 35080
= 34848 193
refl 478
law 35083
subst 35082 69 3126 18113 35084
subst 35059 35062 35060 35081 35085
subst 35059 35060 34852 35061 35086
refl 479
law 35088
subst 35058 478 34852 35087 35089
subst 34851 35020 34854 35056 35090
subst 34851 34854 34847 35019 35091
subst 34850 479 34847 35092 35089
+ 34846 51
+ 13887 3926
+ 34861 35095
+ 35096 51
= 35097 1
+ 51 34845
+ 34844 35099
+ 34861 302
+ 51 34870
= 35101 35102
* 17 33669
+ 35104 8
+ 35104 1
+ 5 35106
= 35105 35107
all 35108
spec 34 34844 3030
spec 35109 51 35110
spec 35103 34845 35111
+ 34845 51
+ 34844 35113
+ 35095 51
+ 34861 35115
= 35116 34870
= 35115 1
+ 2483 34852
+ 13887 302
= 35120 34880
spec 14623 51 14624
spec 35121 3126 35122
+ 2483 35060
+ 13887 35063
= 35125 13973
refl 35124
law 35127
subst 35126 35060 34852 35061 35128
+ 35095 1
+ 13887 3928
= 35130 35131
spec 14066 3126 14067
spec 35132 51 35133
subst 35118 35124 35119 35129 35134
subst 35118 35119 35099 35123 35135
refl 35114
law 35137
subst 35117 35113 35099 35136 35138
+ 35096 1
+ 34861 35130
= 35140 35141
+ 35104 5
+ 35143 1
= 35144 35105
all 35145
spec 23 34844 3030
spec 35146 34845 35147
spec 35142 51 35148
subst 35098 35114 35100 35139 35149
subst 35098 35100 34847 35112 35150
s 34846
= 1 35097
+ 34846 0
s 35154
+ 35096 0
s 35156
= 35157 193
add0 34846
law 35159
refl 35155
law 35161
subst 35158 35154 34846 35160 35162
addS 34846 0
law 35164
subst 35098 35155 35152 35163 35165
refl 35094
law 35167
subst 35153 35094 35152 35166 35168
= 34842 193
= 34841 1
* 1 3126
+ 35172 5
+ 1 35173
* 17 35174
* 5 3926
+ 35176 17
+ 5 35177
* 112 35178
= 35179 1
* 17 35173
+ 70 35181
* 112 35177
+ 148 35183
= 35184 1
+ 2483 35181
+ 13887 35183
= 35187 13973
= 35183 1
* 17 35172
+ 35190 69
* 112 35176
+ 35192 419
= 35193 1
+ 34844 69
+ 34861 419
= 35196 34870
refl 35195
law 35198
subst 35197 69 3126 18113 35199
+ 1 419
= 35193 35201
= 35192 1
* 1 3188
* 5 34250
= 35205 59
= 34250 1
spec 18205 17 18206
= 34256 2473
refl 3198
law 35210
subst 35209 69 3126 18113 35211
= 1 34256
spec 18253 17 18254
subst 35213 3198 3188 35214 35211
subst 35207 3198 4076 35212 35215
subst 35207 4076 3182 35208 35216
refl 35204
law 35218
subst 35206 3188 3182 35217 35219
* 2483 3126
spec 34939 3126 34940
* 70 3126
* 148 3926
= 35224 33649
refl 35223
law 35226
subst 35225 70 2483 34945 35227
= 1 35224
spec 3209 3126 34950
subst 35229 35223 35190 35230 35227
subst 35203 35223 35221 35228 35231
subst 35203 35221 35204 35222 35232
subst 35203 35204 34844 35220 35233
refl 35191
law 35235
subst 35202 35190 34844 35234 35236
subst 35194 35195 34859 35200 35237
+ 35176 1
* 112 35239
+ 35192 324
= 35240 35241
spec 8121 35172 8122
spec 35242 5 35243
subst 35189 35191 34859 35238 35244
refl 35186
law 35246
subst 35188 35181 34859 35245 35247
+ 1 35183
= 35184 35249
refl 35182
law 35251
subst 35250 70 2483 34945 35252
subst 35185 35186 34865 35248 35253
spec 8121 1 8122
spec 3618 35173 35255
subst 35180 35182 34865 35254 35256
subst 35180 34865 34846 34875 35257
= 34841 324
= 34840 1
+ 35173 1
+ 35177 5
= 35262 1
+ 35172 13
+ 35176 8
+ 5 35239
= 35265 35266
* 17 2996
+ 35268 8
+ 35268 1
+ 5 35270
= 35269 35271
all 35272
spec 34 35172 3030
spec 35273 1 35274
spec 35267 5 35275
+ 35172 8
+ 35176 18
= 35278 35239
refl 35277
law 35280
subst 35279 8 13 12862 35281
+ 35177 1
+ 35176 25
= 35283 35284
+ 35268 5
+ 35286 1
= 35287 35269
all 35288
spec 23 35172 3030
spec 35289 5 35290
spec 35285 1 35291
subst 35263 35277 35264 35282 35292
subst 35263 35264 35174 35276 35293
= 34840 13
= 34839 1
* 5 34853
* 17 34856
= 35298 1
+ 5 35172
spec 3745 35172 3746
* 5 2483
+ 3594 35302
* 17 13887
+ 3597 35304
= 35305 1
+ 5 35302
+ 17 35304
= 35308 25
= 35304 1
* 64 17
spec 3193 17 3195
* 59 17
* 69 112
= 35314 2473
refl 35313
law 35316
subst 35315 59 64 3202 35317
= 1 35314
spec 84 17 3212
subst 35319 35313 35302 35320 35317
subst 35310 35313 35311 35318 35321
subst 35310 35311 35172 35312 35322
refl 35307
law 35324
subst 35309 35302 35172 35323 35325
+ 1 35304
= 35305 35327
refl 35303
law 35329
subst 35328 3594 5 3609 35330
subst 35306 35307 35300 35326 35331
spec 3615 2483 3621
subst 35299 35303 35300 35332 35333
subst 35299 35300 35173 35301 35334
= 34839 70
refl 474
law 35337
subst 35336 473 34853 35053 35338
subst 35296 35297 35173 35335 35339
refl 475
law 35341
subst 35295 474 35173 35340 35342
subst 35260 35261 35174 35294 35343
refl 476
law 35345
subst 35259 475 35174 35344 35346
subst 35171 35175 34846 35258 35347
refl 477
law 35349
subst 35170 476 34846 35348 35350
subst 34843 35152 35094 35169 35351
subst 34843 35094 34847 35151 35352
subst 34843 34847 479 35093 35353
gen 35354
gen 35355
gen 35356
mp 483 34837 35357
intro 35358
* 29878 5
* 30487 1
s 35361
= 35360 35362
imp 35363 89
all 35364
imp 35365 89
imp 35366 89
all 35367
imp 35368 89
= 58 435
imp 35370 89
all 35371
spec 31254 193 3030
spec 306 1 3030
mp 306 35373 35374
imp 706 186
imp 31118 35376
spec 34499 17 34500
spec 35377 112 35378
+ 193 5
= 35380 17
spec 492 5 3030
+ 6 17
= 35383 1
+ 168 5
= 1 35385
= 35385 1
+ 3425 5
= 35388 1
+ 51 18
= 35390 302
refl 3474
law 35392
subst 35391 8 13 12862 35393
spec 3472 1 3478
subst 35389 3474 12783 35394 35395
= 35385 13
refl 7
law 35398
subst 35397 6 3361 3791 35399
subst 35387 3473 12783 35396 35400
subst 35386 7 12783 35401 35399
+ 302 5
spec 3475 5 10672
= 35383 42
refl 35380
law 35406
subst 35405 193 302 10789 35407
subst 35384 35403 12783 35404 35408
subst 35384 12783 7 35402 35409
subst 35384 7 17 3030 35410
mp 35381 35382 35411
intro 35412
mp 494 35379 35413
mp 1770 35414 3030
mp 24078 35375 35415
* 31400 5
s 34760
= 35417 35418
imp 35419 89
all 35420
imp 35421 89
imp 35422 89
all 35423
imp 35424 89
* 29878 1
* 29877 29877
* 29877 35427
s 35428
= 35426 35429
imp 35430 89
all 35431
= 302 29877
imp 35433 89
all 35434
imp 35435 89
spec 417 451 3030
spec 24801 435 24802
mp 24791 35438 24804
mp 31301 35439 3030
mp 35436 35437 35440
* 634 761
s 35442
* 35443 5
s 34745
= 35444 35445
imp 35446 89
all 35447
imp 35448 89
imp 35449 89
all 35450
imp 35451 89
* 632 31399
* 17774 35453
+ 35454 5
* 31400 35455
= 35456 35418
imp 35457 89
all 35458
imp 35459 89
* 369 29877
* 2346 35461
+ 35462 1
spec 35450 35463 3030
* 29878 35463
* 30487 35462
s 35466
= 35465 35467
spec 35458 35462 3030
= 35456 1
* 29878 35462
+ 35471 35426
* 31400 35454
+ 35473 35417
= 35474 1
+ 35471 35429
* 31399 31399
* 31399 35477
s 35478
+ 35473 35479
= 35480 1
* 584 35462
s 35482
+ 35471 35483
* 30425 35454
s 35485
+ 35473 35486
= 35487 1
+ 29878 584
* 35489 35462
s 35490
+ 31400 30425
* 35492 35454
s 35493
* 1 35454
s 35495
= 35494 35496
= 1 30516
= 30516 1
+ 369 168
* 35500 583
s 35501
+ 632 369
* 35503 590
s 35504
= 35505 1
+ 29877 584
s 35507
= 1 35492
+ 31400 1
+ 31399 1
s 35511
= 35510 35512
spec 11 29877 3030
spec 35513 584 35514
refl 35489
law 35516
subst 35509 35489 35508 35515 35517
= 35505 193
* 35503 1
+ 642 374
= 35520 35521
+ 634 5
* 35523 1
+ 24931 59
= 35524 35525
all 35526
spec 80 369 3030
spec 35527 168 35528
spec 35522 583 35529
refl 35502
law 35531
subst 35519 35501 35507 35530 35532
subst 35506 35508 35489 35518 35533
s 6258
= 30516 35535
s 1455
= 1 35503
addS 369 17
law 35539
refl 35500
law 35541
subst 35538 35500 35537 35540 35542
= 634 193
+ 632 112
= 1 35545
refl 1455
law 35547
subst 35546 1455 127 3030 35548
refl 632
law 35550
subst 35544 127 1455 35549 35551
subst 14340 35537 35500 35543 35552
refl 30487
law 35554
subst 35536 632 35500 35553 35555
subst 35499 35502 35489 35534 35556
subst 35498 30487 35489 35557 35555
refl 35491
law 35559
subst 35497 35489 30487 35558 35560
+ 35471 35482
s 35562
+ 35473 35485
s 35564
= 35565 193
= 1 35493
* 35492 1
* 31400 1
* 30425 1
+ 35569 35570
= 35568 35571
+ 35443 5
* 35573 1
* 35443 1
+ 35575 59
= 35574 35576
all 35577
spec 80 29878 3030
spec 35578 584 35579
spec 35572 35462 35580
refl 35490
law 35582
subst 35567 35490 35562 35581 35583
refl 35563
law 35585
subst 35566 35562 35490 35584 35586
addS 35471 35482
law 35588
subst 35488 35563 35491 35587 35589
subst 35488 35491 35467 35561 35590
+ 35473 193
= 35480 35592
= 1 35485
= 35485 1
* 168 2346
* 583 35461
* 35596 35597
* 590 35453
* 1 35599
= 35600 35478
* 369 17774
= 1 35602
= 35602 1
* 369 267
* 632 29647
= 35606 642
refl 35605
law 35608
subst 35607 267 583 3030 35609
+ 35176 13887
+ 3126 35611
+ 5 35612
= 1 35606
= 35606 1
* 16420 3894
* 14269 33651
= 35617 1
+ 3894 35611
+ 33651 1
+ 17 3928
= 35620 35621
spec 3571 3126 3572
spec 35622 35611 35623
* 51 3894
* 112 3894
+ 35625 35626
* 51 33651
* 127 33651
+ 35628 35629
= 35630 1
+ 3894 35626
+ 33651 35629
= 35633 35620
= 35629 1
+ 13887 35176
+ 1 14061
= 14620 35637
spec 15 13887 3030
spec 35638 35176 35639
* 112 3126
+ 148 35641
* 127 3926
+ 146 35643
= 35644 1
+ 13887 35641
+ 14061 35643
= 35647 14620
= 35643 1
* 5 419
* 17 14889
= 35651 70
refl 35650
law 35653
subst 35652 419 3926 33967 35654
* 13887 17
* 14061 1
* 17 4401
= 35657 35658
spec 3210 112 3211
spec 35659 17 35660
* 148 17
* 146 112
= 35663 2473
refl 35662
law 35665
subst 35664 148 13887 16216 35666
= 1 35663
* 146 1
* 127 70
= 35669 35670
spec 26618 5 26619
spec 35671 17 35672
subst 35668 35662 35641 35673 35666
subst 35649 35662 35656 35667 35674
subst 35649 35656 35650 35661 35675
subst 35649 35650 35176 35655 35676
refl 35646
law 35678
subst 35648 35641 35176 35677 35679
+ 1 35643
= 35644 35681
refl 35642
law 35683
subst 35682 148 13887 16216 35684
subst 35645 35646 35636 35680 35685
* 127 25
+ 146 4401
= 35687 35688
spec 6070 5 6071
spec 35689 3126 35690
subst 35635 35642 35636 35686 35691
subst 35635 35636 35611 35640 35692
refl 35632
law 35694
subst 35634 35626 35611 35693 35695
+ 1 35629
= 35630 35697
= 35628 1
+ 233 6142
+ 3668 34333
= 35701 1
+ 5 6142
+ 17 34333
= 35704 25
spec 56 3126 3030
refl 35703
law 35707
subst 35705 6142 3126 35706 35708
+ 1 34333
= 35701 35710
refl 35700
law 35712
subst 35711 233 5 3674 35713
subst 35702 35703 3894 35709 35714
spec 5300 3126 5301
subst 35699 35700 3894 35715 35716
refl 35627
law 35718
subst 35698 35625 3894 35717 35719
subst 35631 35632 35619 35696 35720
spec 17337 3894 17338
subst 35618 35627 35619 35721 35722
subst 35618 35619 35613 35624 35723
* 16420 267
* 14269 29647
= 35726 17335
= 29647 1
* 16420 17
= 35729 1
+ 3668 419
= 35731 1
+ 17 419
= 35733 25
refl 4237
law 35735
subst 35734 69 3126 18113 35736
= 35731 35201
refl 4234
law 35739
subst 35738 233 5 3674 35740
subst 35732 4237 3894 35737 35741
= 34413 34416
spec 3365 17 3366
spec 35743 5 35744
subst 35730 4234 3894 35742 35745
= 29647 2483
refl 267
law 35748
subst 35747 168 3425 20593 35749
subst 35728 4232 3894 35746 35750
refl 35725
law 35752
subst 35727 267 3894 35751 35753
* 1 29647
= 35606 35755
subst 35756 369 16420 17281 35609
subst 35615 35725 35616 35754 35757
subst 35615 35616 35613 35724 35758
subst 35614 35605 35613 35759 35609
+ 5 13887
* 3425 35761
+ 17 14061
* 16420 35763
= 35764 1
+ 3126 35176
+ 35761 35766
+ 3926 35268
+ 35763 35768
= 35769 1
+ 13887 35766
+ 5 35771
+ 14061 35768
+ 17 35773
= 35774 25
= 35773 1
+ 3126 35636
+ 14061 35268
+ 3926 35778
= 35779 3928
refl 35777
law 35781
subst 35780 35636 35611 35640 35782
+ 14061 3928
+ 3926 14620
= 35784 35785
spec 16485 3126 16486
spec 35786 35176 35787
subst 35776 35777 35612 35783 35788
refl 35772
law 35790
subst 35775 35771 35612 35789 35791
+ 35763 1
= 35793 16483
spec 3571 13887 3572
spec 35794 35766 35795
subst 35770 35772 35613 35792 35796
* 51 35761
* 17 35761
+ 35798 35799
* 51 35763
* 112 35763
+ 35801 35802
= 35803 1
+ 35761 35799
+ 35763 35802
= 35806 35793
= 35802 1
+ 69 35304
* 112 14061
+ 419 35810
= 35811 1
+ 3126 35304
+ 3926 35810
= 35814 3928
= 35810 1
* 3126 112
spec 18205 112 18206
* 419 127
= 35819 2471
refl 35314
law 35821
subst 35820 69 3126 18113 35822
= 1 35819
spec 18253 112 18254
subst 35824 35314 35304 35825 35822
subst 35816 35314 35817 35823 35826
subst 35816 35817 35176 35818 35827
refl 35813
law 35829
subst 35815 35304 35176 35828 35830
+ 1 35810
= 35811 35832
refl 35809
law 35834
subst 35833 69 3126 18113 35835
subst 35812 35813 35766 35831 35836
* 112 25
+ 419 324
= 35838 35839
spec 8121 5 8122
spec 35840 13887 35841
subst 35808 35809 35766 35837 35842
refl 35805
law 35844
subst 35807 35799 35766 35843 35845
+ 1 35802
= 35803 35847
= 35801 1
+ 233 16537
+ 3668 16539
= 35851 1
+ 5 16537
+ 17 16539
= 35854 25
refl 35853
law 35856
subst 35855 16537 13887 16545 35857
= 35851 16549
refl 35850
law 35860
subst 35859 233 5 3674 35861
subst 35852 35853 35761 35858 35862
spec 5300 13887 5301
subst 35849 35850 35761 35863 35864
refl 35800
law 35866
subst 35848 35798 35761 35865 35867
subst 35804 35805 35767 35846 35868
spec 35743 35761 35744
subst 35765 35800 35767 35869 35870
subst 35765 35767 35613 35797 35871
* 3425 2346
* 16420 17774
= 35874 34413
= 17774 1
* 16420 5
* 14269 17
= 35878 1
+ 233 148
+ 3668 146
= 35881 1
+ 5 148
+ 17 146
= 35884 25
refl 35883
law 35886
subst 35885 148 13887 16216 35887
= 35881 16220
refl 35880
law 35890
subst 35889 233 5 3674 35891
subst 35882 35883 35761 35888 35892
spec 17337 5 17338
subst 35879 35880 35761 35893 35894
= 17774 2483
refl 2346
law 35897
subst 35896 369 16420 17281 35898
subst 35876 35877 35761 35895 35899
refl 35873
law 35901
subst 35875 2346 35761 35900 35902
* 1 17774
= 35602 35904
refl 35596
law 35906
subst 35905 168 3425 20593 35907
subst 35604 35873 35762 35903 35908
subst 35604 35762 35613 35872 35909
subst 35604 35613 35605 35760 35910
subst 35604 35605 29877 35610 35911
subst 35603 35596 29877 35912 35907
* 31399 1
= 35914 35478
= 1 35599
= 35599 1
* 583 369
* 35918 29877
* 590 632
* 35920 31399
* 1 31399
= 35921 35922
spec 6322 369 6323
refl 35919
law 35925
subst 35923 35918 29877 35924 35926
= 1 35921
* 35920 1
* 590 642
= 35929 35930
spec 6332 369 6333
spec 35931 29877 35932
subst 35928 35919 35597 35933 35926
subst 35917 35919 35427 35927 35934
refl 35597
law 35936
subst 35916 35597 35427 35935 35937
refl 35428
law 35939
subst 35915 35427 35597 35938 35940
subst 35601 29877 35596 35913 35941
* 17774 1
* 30425 35943
* 35602 6266
= 35944 35945
* 30471 59
* 639 4661
= 35947 35948
all 35949
* 25536 59
* 1376 70
= 35951 35952
all 35953
all 35954
spec 425 168 3030
spec 35955 583 35956
spec 35950 2346 35957
spec 35946 35461 35958
subst 35595 35598 35428 35942 35959
refl 35482
law 35961
subst 35594 35482 35428 35960 35962
refl 35476
law 35964
subst 35593 35428 35482 35963 35965
subst 35481 35484 35467 35591 35966
+ 35473 1
= 35474 35968
refl 35472
law 35970
subst 35969 35426 35429 3030 35971
subst 35475 35476 35467 35967 35972
+ 35454 1
* 31400 35974
+ 35473 35569
= 35975 35976
* 35443 8
+ 35444 35575
= 35978 35979
all 35980
spec 74 29878 3030
spec 35981 35462 35982
spec 35977 1 35983
subst 35470 35472 35467 35973 35984
mp 35468 35469 35985
intro 35986
mp 35460 35464 35987
intro 35988
mp 35452 3030 35989
intro 35990
gen 35991
mp 35432 35441 35992
intro 35993
dne 35994
mp 35425 3030 35995
intro 35996
gen 35997
mp 35372 35416 35998
intro 35999
dne 36000
mp 35369 3030 36001
intro 36002
gen 36003
mp 449 3030 36004
intro 36005
dne 36006
intro 36007
intro 36008
intro 36009
intro 36010
gen 36011
gen 36012
gen 36013
gen 36014
mp 472 35359 36015
intro 36016
* 14889 69
= 36018 1
* 112 83
* 112 69
* 127 36021
= 36022 1
* 112 3192
* 146 148
= 1 36025
spec 35671 70 35672
refl 421
law 36028
subst 36026 421 36024 36027 36029
= 36022 4401
= 36021 1
* 17 148
= 1 36033
= 36033 1
= 36033 70
refl 3192
law 36037
subst 36036 70 2483 34945 36038
subst 36035 35302 35172 35323 36039
subst 36034 3192 35172 36040 36038
* 17 64
= 35641 1
= 35650 59
refl 6568
law 36045
subst 36044 69 3126 18113 36046
* 2483 5
spec 34939 5 34940
* 70 5
= 35662 2483
refl 36050
law 36052
subst 36051 70 2483 34945 36053
= 1 35662
spec 3209 5 34950
subst 36055 36050 36042 36056 36053
subst 36043 36050 36048 36054 36057
subst 36043 36048 6568 36049 36058
subst 36043 6568 35172 36047 36059
= 36021 324
refl 83
law 36062
subst 36061 59 64 3202 36063
subst 36032 36042 35172 36060 36064
subst 36032 35172 3192 36041 36065
refl 36020
law 36067
subst 36031 83 3192 36066 36068
subst 36023 36024 421 36030 36069
spec 34265 59 34266
subst 36019 36020 421 36070 36071
gen 36072
gen 36073
gen 36074
gen 36075
mp 426 36017 36076
intro 36077
spec 408 1 3030
mp 315 36079 3030
* 17 3070
s 36081
= 1403 36082
imp 36083 89
all 36084
imp 36085 89
s 59
* 6 36087
= 36088 412
spec 36084 36087 3030
s 64
* 193 36091
* 1 12195
s 36093
= 36092 36094
subst 20369 5 193 3030 20461
* 6 5
s 36097
* 3020 36098
= 36099 1
+ 12195 36093
+ 12195 36101
+ 12195 36102
+ 1 36103
+ 1 36104
+ 1 36105
+ 51 36106
+ 51 36107
* 193 193
* 193 36109
s 36110
* 6 6
* 6 36112
s 36113
= 1 36114
= 36114 1
+ 36107 51
+ 410 411
+ 410 36118
+ 410 36119
+ 5 36120
+ 5 36121
+ 5 36122
+ 51 36123
+ 36124 51
= 36125 1
+ 36106 51
+ 51 36127
+ 36123 51
+ 51 36129
= 36130 302
= 36129 1
+ 51 36105
+ 1 36133
spec 10338 36105 10340
+ 36105 51
+ 1 36136
+ 36122 51
+ 5 36138
= 36139 8
= 36138 1
+ 51 36104
+ 1 36142
spec 10338 36104 10340
+ 36104 51
+ 1 36145
+ 36121 51
+ 5 36147
= 36148 8
= 36147 1
+ 51 36103
+ 1 36151
spec 10338 36103 10340
+ 36103 51
+ 1 36154
+ 36120 51
+ 5 36156
= 36157 8
= 36156 1
+ 51 36102
+ 12195 36160
+ 410 302
+ 51 12263
= 36162 36163
+ 5 3549
= 12379 36165
all 36166
spec 34 12195 3030
spec 36167 51 36168
spec 36164 36102 36169
+ 36102 51
+ 12195 36171
+ 36119 51
+ 410 36173
= 36174 12263
= 36173 1
+ 51 36101
+ 12195 36177
spec 36164 36101 36169
+ 36101 51
+ 12195 36180
+ 36118 51
+ 410 36182
= 36183 12263
= 36182 1
+ 51 36093
+ 12195 36186
spec 36164 36093 36169
+ 36093 51
+ 12195 36189
+ 411 51
+ 410 36191
= 36192 12263
+ 411 1
+ 1 411
= 36194 36195
spec 15 36093 3030
spec 36196 51 36197
refl 36190
law 36199
subst 36193 36189 36186 36198 36200
+ 36118 1
+ 410 36194
= 36202 36203
spec 12381 36093 12382
spec 36204 51 36205
subst 36185 36190 36187 36201 36206
subst 36185 36187 36177 36188 36207
refl 36181
law 36209
subst 36184 36180 36177 36208 36210
+ 36119 1
+ 410 36202
= 36212 36213
spec 12381 36101 12382
spec 36214 51 36215
subst 36176 36181 36178 36211 36216
subst 36176 36178 36160 36179 36217
refl 36172
law 36219
subst 36175 36171 36160 36218 36220
+ 36120 1
+ 410 36212
= 36222 36223
spec 12381 36102 12382
spec 36224 51 36225
subst 36159 36172 36161 36221 36226
subst 36159 36161 36151 36170 36227
refl 36155
law 36229
subst 36158 36154 36151 36228 36230
+ 36121 1
+ 5 36222
= 36232 36233
spec 22 36103 3945
spec 36234 51 36235
subst 36150 36155 36152 36231 36236
subst 36150 36152 36142 36153 36237
refl 36146
law 36239
subst 36149 36145 36142 36238 36240
+ 36122 1
+ 5 36232
= 36242 36243
spec 22 36104 3945
spec 36244 51 36245
subst 36141 36146 36143 36241 36246
subst 36141 36143 36133 36144 36247
refl 36137
law 36249
subst 36140 36136 36133 36248 36250
+ 36123 1
+ 5 36242
= 36252 36253
spec 22 36105 3945
spec 36254 51 36255
subst 36132 36137 36134 36251 36256
subst 36132 36134 36107 36135 36257
refl 36128
law 36259
subst 36131 36127 36107 36258 36260
+ 36124 1
+ 51 36252
= 36262 36263
spec 3476 36106 3477
spec 36264 51 36265
subst 36126 36128 36108 36261 36266
s 36107
= 1 36125
+ 36107 0
s 36270
+ 36124 0
s 36272
= 36273 193
add0 36107
law 36275
refl 36271
law 36277
subst 36274 36270 36107 36276 36278
addS 36107 0
law 36280
subst 36126 36271 36268 36279 36281
refl 36117
law 36283
subst 36269 36117 36268 36282 36284
= 36114 193
= 36113 1
+ 1 14808
+ 51 36288
* 302 36289
+ 51 3525
* 3361 36291
= 36292 1
+ 1 36102
+ 36289 36294
+ 5 36119
+ 36291 36296
= 36297 1
+ 36288 36294
+ 51 36299
+ 3525 36296
+ 51 36301
= 36302 302
= 36301 1
+ 14808 36294
+ 1 36305
+ 3524 36296
+ 5 36307
= 36308 8
= 36307 1
+ 12195 36294
+ 1 36311
+ 410 36296
+ 5 36313
= 36314 8
+ 410 8
= 36316 15142
spec 36167 1 36168
spec 36317 36102 36318
refl 36312
law 36320
subst 36315 36311 36104 36319 36321
spec 15143 36294 15144
subst 36310 36312 36105 36322 36323
refl 36306
law 36325
subst 36309 36305 36105 36324 36326
+ 3525 1
+ 5 15141
= 36328 36329
spec 22 14808 3945
spec 36330 36294 36331
subst 36304 36306 36106 36327 36332
refl 36300
law 36334
subst 36303 36299 36106 36333 36335
+ 36291 1
+ 51 36328
= 36337 36338
spec 3476 36288 3477
spec 36339 36294 36340
subst 36298 36300 36107 36336 36341
* 51 36289
* 1 36289
+ 36343 36344
* 51 36291
* 5 36291
+ 36346 36347
= 36348 1
+ 36289 36344
+ 36291 36347
= 36351 36337
= 36347 1
* 1 36288
+ 52 36354
* 5 3525
+ 3594 36356
= 36357 1
+ 1 36354
+ 5 36356
= 36360 8
= 36356 1
* 1 14808
+ 12195 36363
* 5 3524
+ 410 36365
= 36366 12263
spec 13568 12195 13569
refl 36364
law 36369
subst 36367 36363 36101 36368 36370
spec 13568 14808 13569
subst 36362 36364 36102 36371 36372
refl 36359
law 36374
subst 36361 36354 36102 36373 36375
+ 1 36356
= 36357 36377
refl 36355
law 36379
subst 36378 52 1 4156 36380
subst 36358 36359 36294 36376 36381
spec 4162 36288 4164
subst 36353 36355 36294 36382 36383
refl 36350
law 36385
subst 36352 36344 36294 36384 36386
+ 1 36347
= 36348 36388
= 36346 1
* 51 36288
+ 3657 36391
* 51 3525
+ 3657 36393
= 36394 1
+ 51 36391
+ 51 36393
= 36397 302
= 36393 1
* 51 14808
+ 55 36400
* 51 3524
+ 233 36402
= 36403 1
+ 1 36400
+ 5 36402
= 36406 8
= 36402 1
* 51 12195
+ 55 36409
* 51 410
+ 233 36411
= 36412 1
+ 1 36409
+ 5 36411
= 36415 8
spec 56 12195 3030
refl 36414
law 36418
subst 36416 36409 12195 36417 36419
+ 1 36411
= 36412 36421
refl 36410
law 36423
subst 36422 55 1 3353 36424
subst 36413 36414 14808 36420 36425
spec 3690 12195 10638
subst 36408 36410 14808 36426 36427
refl 36405
law 36429
subst 36407 36400 14808 36428 36430
+ 1 36402
= 36403 36432
refl 36401
law 36434
subst 36433 55 1 3353 36435
subst 36404 36405 36288 36431 36436
spec 3690 14808 10638
subst 36399 36401 36288 36437 36438
refl 36396
law 36440
subst 36398 36391 36288 36439 36441
+ 1 36393
= 36394 36443
refl 36392
law 36445
subst 36444 3657 51 3680 36446
subst 36395 36396 36289 36442 36447
spec 3687 36288 3693
subst 36390 36392 36289 36448 36449
refl 36345
law 36451
subst 36389 36343 36289 36450 36452
subst 36349 36350 36295 36387 36453
spec 3365 1 3366
spec 3364 36289 36455
subst 36293 36345 36295 36454 36456
subst 36293 36295 36107 36342 36457
* 302 36109
* 3361 36112
= 36460 3362
= 36112 1
* 302 302
* 3361 3361
= 36464 1
+ 302 14808
spec 3475 14808 10672
+ 3685 14865
+ 3658 3595
= 36469 1
+ 302 14865
+ 3361 3595
= 36472 3473
refl 36471
law 36474
subst 36473 14865 14808 14874 36475
+ 1 3595
= 36469 36477
refl 36468
law 36479
subst 36478 3685 302 10759 36480
subst 36470 36471 36466 36476 36481
spec 3364 302 36455
subst 36465 36468 36466 36482 36483
subst 36465 36466 36289 36467 36484
* 302 193
* 3361 6
= 36487 3362
refl 36486
law 36489
subst 36488 193 302 10789 36490
= 36112 10793
refl 36109
law 36493
subst 36492 193 302 10789 36494
subst 36462 36486 36463 36491 36495
subst 36462 36463 36289 36485 36496
refl 36459
law 36498
subst 36461 36109 36289 36497 36499
* 1 36112
= 36113 36501
refl 36110
law 36503
subst 36502 193 302 10789 36504
subst 36287 36459 36290 36500 36505
subst 36287 36290 36107 36458 36506
refl 36111
law 36508
subst 36286 36110 36107 36507 36509
subst 36116 36268 36117 36285 36510
subst 36116 36117 36108 36267 36511
subst 36115 36111 36108 36512 36509
+ 51 302
+ 51 14808
* 36514 36515
+ 51 3524
* 3420 36517
= 36518 1
+ 1 36294
+ 51 36520
+ 36515 36521
+ 5 36296
+ 51 36523
+ 36517 36524
= 36525 1
+ 14808 36521
+ 51 36527
+ 3524 36524
+ 51 36529
= 36530 302
= 36529 1
+ 12195 36521
+ 1 36533
+ 410 36524
+ 5 36535
= 36536 8
= 36535 1
+ 12195 36520
+ 51 36539
+ 410 36523
+ 51 36541
= 36542 302
= 36541 1
spec 36317 36294 36318
subst 36544 36312 36105 36322 36545
refl 36540
law 36547
subst 36543 36539 36105 36546 36548
spec 36164 36520 36169
subst 36538 36540 36133 36549 36550
refl 36534
law 36552
subst 36537 36533 36133 36551 36553
spec 15143 36521 15144
subst 36532 36534 36134 36554 36555
subst 36532 36134 36107 36135 36556
refl 36528
law 36558
subst 36531 36527 36107 36557 36559
+ 36517 1
+ 51 15141
= 36561 36562
spec 3476 14808 3477
spec 36563 36521 36564
subst 36526 36528 36108 36560 36565
* 51 36515
* 302 36515
+ 36567 36568
* 51 36517
* 3361 36517
+ 36570 36571
= 36572 1
+ 36515 36568
+ 36517 36571
= 36575 36561
= 36571 1
+ 1 36101
+ 36515 36578
+ 5 36118
+ 36517 36580
= 36581 1
+ 14808 36578
+ 51 36583
+ 3524 36580
+ 51 36585
= 36586 302
= 36585 1
+ 12195 36578
+ 1 36589
+ 410 36580
+ 5 36591
= 36592 8
spec 36317 36101 36318
refl 36590
law 36595
subst 36593 36589 36294 36594 36596
spec 15143 36578 15144
subst 36588 36590 36520 36597 36598
refl 36584
law 36600
subst 36587 36583 36520 36599 36601
spec 36563 36578 36564
subst 36582 36584 36521 36602 36603
* 1 36515
+ 36567 36605
* 5 36517
+ 36570 36607
= 36608 1
+ 36515 36605
+ 36517 36607
= 36611 36561
= 36607 1
+ 52 36363
+ 3594 36365
= 36615 1
+ 1 36363
+ 5 36365
= 36618 8
refl 36617
law 36620
subst 36619 36363 36101 36368 36621
+ 1 36365
= 36615 36623
refl 36614
law 36625
subst 36624 52 1 4156 36626
subst 36616 36617 36578 36622 36627
spec 4162 14808 4164
subst 36613 36614 36578 36628 36629
refl 36610
law 36631
subst 36612 36605 36578 36630 36632
+ 1 36607
= 36608 36634
= 36570 1
+ 3657 36400
+ 3657 36402
= 36638 1
+ 51 36400
+ 51 36402
= 36641 302
refl 36640
law 36643
subst 36642 36400 14808 36428 36644
= 36638 36432
refl 36637
law 36647
subst 36646 3657 51 3680 36648
subst 36639 36640 36515 36645 36649
spec 3687 14808 3693
subst 36636 36637 36515 36650 36651
refl 36606
law 36653
subst 36635 36567 36515 36652 36654
subst 36609 36610 36579 36633 36655
spec 3364 36515 36455
subst 36577 36606 36579 36656 36657
subst 36577 36579 36521 36604 36658
refl 36574
law 36660
subst 36576 36568 36521 36659 36661
+ 1 36571
= 36572 36663
refl 36569
law 36665
subst 36664 36567 36515 36652 36666
subst 36573 36574 36522 36662 36667
* 3420 1
+ 55 3362
= 36669 36670
spec 3365 302 3366
spec 36671 36515 36672
subst 36519 36569 36522 36668 36673
subst 36519 36522 36108 36566 36674
* 193 1
s 36676
* 36514 36677
* 3420 36098
= 36679 36669
= 36098 1
+ 14808 51
+ 3524 51
= 36683 1
+ 51 12195
+ 1 36685
spec 10338 12195 10340
+ 12195 51
+ 1 36688
+ 410 51
+ 5 36690
= 36691 8
= 12263 14868
spec 15 12195 3030
spec 36693 51 36694
refl 36689
law 36696
subst 36692 36688 36685 36695 36697
spec 15143 51 15144
subst 36684 36689 36686 36698 36699
subst 36684 36686 36515 36687 36700
s 14808
= 1 36683
+ 14808 0
s 36704
+ 3524 0
s 36706
= 36707 193
add0 14808
law 36709
refl 36705
law 36711
subst 36708 36704 14808 36710 36712
addS 14808 0
law 36714
subst 36684 36705 36702 36713 36715
refl 36682
law 36717
subst 36703 36682 36702 36716 36718
= 36098 193
= 36097 1
* 302 1
* 3361 5
= 36723 1
+ 55 12195
+ 233 410
= 36726 14868
refl 36725
law 36728
subst 36727 55 1 3353 36729
spec 3364 1 36455
subst 36724 36725 14808 36730 36731
= 36097 64
refl 36676
law 36734
subst 36733 193 302 10789 36735
subst 36721 36722 14808 36732 36736
refl 36677
law 36738
subst 36720 36676 14808 36737 36739
subst 36681 36702 36682 36719 36740
subst 36681 36682 36515 36701 36741
refl 36678
law 36743
subst 36680 36677 36515 36742 36744
* 1 36098
= 36099 36746
= 3020 1
+ 302 51
= 3738 1
+ 51 5101
= 3742 302
refl 36751
law 36753
subst 36752 5101 302 10772 36754
spec 3475 51 10672
subst 36750 36751 36514 36755 36756
s 302
= 1 3738
+ 302 0
s 36760
= 3756 193
add0 302
law 36763
refl 36761
law 36765
subst 36762 36760 302 36764 36766
addS 302 0
law 36768
subst 36750 36761 36758 36767 36769
refl 36749
law 36771
subst 36759 36749 36758 36770 36772
= 3020 193
refl 10011
law 36775
subst 36774 193 302 10789 36776
subst 36748 36758 36749 36773 36777
subst 36748 36749 36514 36757 36778
* 10011 36677
refl 36780
law 36781
subst 36747 10011 36514 36779 36782
subst 36100 36678 36516 36745 36783
subst 36100 36516 36108 36675 36784
subst 36100 36108 36111 36513 36785
subst 36095 193 5 36096 36786
mp 36089 36090 36787
intro 36788
mp 36086 3030 36789
intro 36790
gen 36791
mp 196 36080 36792
intro 36793
dne 36794
intro 36795
gen 36796
mp 418 36078 36797
intro 36798
spec 4370 1 4371
mp 315 36800 3030
mp 4368 36801 22920
intro 36802
mp 192 22932 36803
intro 36804
gen 36805
mp 409 36799 36806
intro 36807
imp 396 89
all 36809
= 31786 17
imp 36811 89
all 36812
imp 36813 89
imp 36814 89
imp 687 36815
imp 36816 89
imp 36817 89
all 36818
imp 36819 89
* 193 5
spec 386 36821 3030
spec 36820 17 36822
imp 695 89
all 36824
imp 36825 89
spec 36824 1 3030
imp 31793 695
* 452 1
+ 36829 5
= 36830 583
imp 36831 89
all 36832
imp 36833 89
imp 36834 89
imp 29612 36835
imp 36836 89
imp 36837 29621
all 36838
= 389 590
imp 36840 89
all 36841
imp 36842 89
imp 36843 89
imp 257 36844
imp 36845 89
= 590 259
imp 36847 89
all 36848
imp 36849 89
imp 36850 89
imp 257 36851
imp 36852 89
imp 36846 36853
all 36854
all 36855
spec 400 112 3030
spec 36856 17 36857
spec 36839 5 36858
spec 36828 1 36859
mp 396 36860 3030
mp 266 36827 36861
intro 36862
mp 36826 3030 36863
intro 36864
gen 36865
mp 36810 36823 36866
intro 36867
dne 36868
gen 36869
gen 36870
gen 36871
mp 407 36808 36872
intro 36873
mp 395 3030 31932
intro 36875
dne 36876
mp 257 3030 36877
mp 393 3030 3030
intro 36879
intro 36880
mp 395 3030 36881
intro 36882
dne 36883
spec 535 1 3030
= 1 31945
subst 36886 389 127 3030 31953
subst 28085 389 259 31954 36887
mp 260 36885 36888
intro 36889
mp 537 3030 36890
intro 36891
gen 36892
mp 392 36884 36893
intro 36894
dne 36895
mp 263 36878 36896
intro 36897
intro 36898
gen 36899
gen 36900
gen 36901
gen 36902
mp 401 36874 36903
intro 36904
= 375 168
imp 36906 89
all 36907
imp 36908 89
imp 36909 89
imp 373 36910
imp 36911 89
imp 36912 89
all 36913
imp 36914 89
imp 385 36915
all 36916
= 7 168
imp 36918 89
all 36919
imp 36920 89
+ 1403 5
= 36922 0
imp 36923 89
all 36924
imp 36925 89
imp 36926 89
imp 36921 36927
imp 36928 89
imp 36929 89
all 36930
imp 36931 89
ind 385
+ 58 0
= 36934 0
imp 36935 89
all 36936
imp 36937 89
imp 36938 89
imp 306 36939
imp 36940 89
spec 36930 0 3030
mp 306 3030 35374
* 193 0
+ 36944 0
= 36945 0
spec 36936 0 3030
* 6 0
+ 36948 0
= 36949 1
mul0 193
law 36951
add0 36944
law 36953
subst 36950 36944 0 36952 36954
mp 36946 36947 36955
intro 36956
mp 36938 36943 36957
intro 36958
mp 36941 36942 36959
intro 36960
mp 36932 36933 36961
+ 642 5
= 36963 369
imp 36964 89
all 36965
imp 36966 89
imp 36967 89
imp 24115 36968
imp 36969 89
imp 36970 89
all 36971
imp 36972 89
mp 379 3030 3030
intro 36974
intro 36975
mp 381 3030 36976
intro 36977
dne 36978
+ 24931 5
= 36980 632
imp 36981 89
all 36982
imp 36983 89
imp 36984 89
imp 34604 36985
imp 36986 89
imp 36987 89
all 36988
imp 36989 89
= 6 369
imp 36991 89
= 23366 632
imp 36993 89
all 36994
imp 36995 89
+ 642 168
= 36997 369
imp 36998 89
all 36999
imp 37000 89
imp 37001 89
imp 36996 37002
imp 37003 89
spec 36988 6 3030
imp 3772 89
imp 37006 23436
imp 28683 37007
spec 210 6 3030
spec 37008 369 37009
mp 31135 37010 3030
mp 36992 37011 3030
mp 36996 3030 37012
+ 374 6
= 37014 168
spec 36999 1 3030
+ 639 168
= 37017 1
s 375
s 31975
= 37020 193
refl 37019
law 37022
subst 37021 375 17 3030 37023
addS 374 5
law 37025
subst 37018 37019 168 37024 37026
mp 37015 37016 37027
intro 37028
mp 37001 37013 37029
intro 37030
mp 37004 37005 37031
intro 37032
mp 36990 3030 37033
intro 37034
+ 642 0
= 37036 369
imp 37037 89
all 37038
imp 37039 89
imp 37040 89
imp 24795 37041
imp 37042 89
spec 36988 0 3030
spec 306 112 3030
mp 24795 3030 37045
* 369 193
+ 37047 0
= 37048 168
spec 37038 193 3030
+ 32378 0
= 37051 1
+ 374 369
= 32223 1
+ 64 1
+ 64 168
= 37055 37056
= 1 632
= 1 168
refl 6
law 37060
subst 37059 6 369 3030 37061
refl 369
law 37063
subst 37058 369 6 37062 37064
+ 58 6
refl 37066
law 37067
subst 37057 6 369 37065 37068
subst 37054 37014 168 37027 37069
mulS 369 1
law 37071
add0 37047
law 37073
subst 37052 37047 37053 37072 37074
subst 37052 37053 168 37070 37075
mp 37049 37050 37076
intro 37077
mp 37040 37046 37078
intro 37079
mp 37043 37044 37080
intro 37081
mp 36990 3030 37082
intro 37083
mp 36992 37035 37084
intro 37085
dne 37086
mp 36990 3030 37087
intro 37088
gen 37089
mp 378 36979 37090
intro 37091
dne 37092
intro 37093
mp 381 3030 32114
intro 37095
dne 37096
mp 373 37094 37097
mp 36973 3030 37098
intro 37099
gen 37100
mp 384 3030 37101
intro 37102
dne 37103
intro 37104
gen 37105
mp 36917 36962 37106
gen 37107
mp 387 36905 37108
intro 37109
imp 23441 354
imp 315 37111
all 37112
imp 37113 358
imp 37114 89
imp 37115 89
imp 315 37116
imp 37117 89
imp 37118 89
all 37119
imp 37120 89
imp 366 37121
all 37122
imp 22853 354
imp 315 37124
all 37125
imp 37126 200
imp 37127 89
imp 37128 89
imp 315 37129
imp 37130 89
imp 37131 89
all 37132
imp 37133 89
ind 366
= 59 168
imp 37136 89
all 37137
imp 37138 89
imp 22853 37139
imp 315 37140
all 37141
imp 102 89
imp 37142 37143
imp 37144 89
imp 37145 89
imp 306 37146
imp 37147 89
spec 37132 193 3030
= 302 0
imp 37150 89
all 37151
imp 37152 89
spec 181 0 3030
imp 108 315
imp 311 37155
all 37156
spec 125 51 3030
spec 37157 1 37158
spec 37156 0 37159
mp 315 37160 3030
mp 22853 37161 3030
mp 37153 37154 37162
intro 37163
dne 37164
intro 37165
intro 37166
gen 37167
mp 37142 3030 37168
mp 102 37169 31768
intro 37170
mp 37145 36943 37171
intro 37172
mp 37148 37149 37173
intro 37174
mp 37134 37135 37175
= 8 632
imp 37177 89
all 37178
imp 37179 89
imp 37180 354
imp 315 37181
all 37182
imp 706 89
imp 37183 37184
imp 37185 89
imp 37186 89
imp 315 37187
imp 37188 89
imp 37189 89
all 37190
imp 37191 89
* 5 168
= 302 37193
imp 37194 89
all 37195
imp 37196 89
* 17 369
= 59 37198
imp 37199 89
all 37200
imp 37201 89
imp 23441 37202
imp 315 37203
all 37204
= 113 37193
imp 37206 89
all 37207
imp 37208 89
imp 37209 89
imp 37205 37210
imp 37211 89
imp 37212 89
imp 37197 37213
imp 37214 89
spec 37190 10793 3030
= 302 168
imp 37217 89
all 37218
imp 37219 89
spec 322 1 3030
spec 321 6 37221
mp 315 37222 3030
spec 306 5 3030
mp 37220 37223 37224
mp 37197 3030 37225
imp 37059 89
= 70 112
imp 37228 89
all 37229
imp 37230 89
= 70 148
imp 37232 89
all 37233
imp 37234 89
imp 37231 37235
spec 335 1 3030
spec 334 5 37237
spec 37236 168 37238
imp 434 487
imp 315 37240
spec 37241 1 3030
mp 315 37242 3030
spec 337 17 34726
spec 209 168 32465
mp 23441 37245 3030
mp 37227 37246 3030
mp 373 37244 37247
mp 350 37243 37248
mp 354 37239 37249
mp 37202 3030 37250
intro 37251
= 64 37193
spec 37200 5 3030
= 2483 37198
subst 20465 1 168 3030 20564
= 374 16143
spec 66 168 3030
spec 37257 5 37258
subst 37255 168 1 37256 37259
mp 37253 37254 37260
intro 37261
mp 37202 3030 37262
intro 37263
mp 37227 37252 37264
intro 37265
dne 37266
intro 37267
intro 37268
gen 37269
mp 37205 3030 37270
= 8 37193
imp 37272 89
all 37273
imp 37274 89
spec 30929 1 30930
spec 32618 10793 37276
mp 121 37277 3030
spec 345 1 3030
spec 344 6 37279
mp 37220 37280 37224
mp 37275 37278 37281
mp 37209 37271 37282
intro 37283
mp 37212 37226 37284
intro 37285
mp 37215 37216 37286
intro 37287
intro 37288
mp 121 3030 3030
intro 37290
intro 37291
mp 359 3030 37292
intro 37293
dne 37294
mp 121 37289 37295
intro 37296
mp 357 3030 3030
intro 37298
intro 37299
mp 359 3030 37300
intro 37301
dne 37302
mp 357 37297 37303
intro 37304
mp 360 3030 3030
intro 37306
intro 37307
mp 362 3030 37308
intro 37309
dne 37310
mp 360 37305 37311
intro 37312
mp 362 3030 31096
intro 37314
dne 37315
mp 315 37313 37316
intro 37317
mp 363 37318 3030
mp 37192 3030 37319
intro 37320
gen 37321
mp 365 3030 37322
intro 37323
dne 37324
intro 37325
gen 37326
mp 37123 37176 37327
gen 37328
mp 368 37110 37329
intro 37330
+ 3597 1
= 37332 69
imp 37333 89
all 37334
imp 37335 89
= 25 3597
imp 37337 89
all 37338
imp 37339 89
= 113 6051
imp 37341 89
all 37342
imp 37343 89
+ 6051 1
= 37345 5
imp 37346 89
all 37347
imp 37348 89
imp 37349 121
imp 37344 37350
spec 32619 3594 32620
spec 37351 59 37352
= 5 3594
spec 32472 3594 32473
= 1 3597
refl 3594
law 37357
subst 37356 3594 5 3609 37358
mp 37354 37355 37359
mp 37340 37353 37360
= 37345 148
imp 37362 89
all 37363
imp 37364 89
imp 315 37365
imp 23854 37366
= 147 8018
imp 37368 89
all 37369
imp 37370 89
imp 108 37371
imp 23910 37372
all 37373
= 8996 112
imp 37375 89
all 37376
imp 37377 89
+ 2990 1
= 37379 148
imp 37380 89
all 37381
imp 37382 89
imp 108 37383
imp 37378 37384
all 37385
all 37386
spec 157 5 3030
spec 37387 5 37388
spec 37374 51 37389
spec 37367 1 37390
mp 24252 37391 31129
mp 315 37392 3030
mp 37336 37361 37393
intro 37394
gen 37395
gen 37396
mp 346 37331 37397
intro 37398
+ 2446 1
= 37400 3741
imp 37401 89
all 37402
imp 37403 89
= 7883 18
imp 37405 89
all 37406
imp 37407 89
imp 37408 32616
all 37409
spec 166 5 3030
spec 37410 1 37411
spec 164 51 37412
= 169 3741
imp 37414 89
all 37415
imp 37416 89
= 37400 168
imp 37418 89
all 37419
imp 37420 89
= 2210 369
imp 37422 89
all 37423
imp 37424 89
= 2210 5
imp 37426 89
all 37427
imp 37428 89
imp 28683 37429
imp 37425 37430
= 17367 17
imp 37432 89
all 37433
imp 37434 89
imp 108 21242
imp 37435 37436
all 37437
spec 125 3741 3030
spec 37438 6 37439
spec 37431 5101 37440
= 3741 6
imp 3774 37429
spec 110 3741 3030
spec 37443 6 37444
subst 37059 6 3361 3791 37061
subst 3774 3361 6 37446 3747
mp 37442 37445 37447
mp 37421 37441 37448
= 7 3741
imp 37450 89
all 37451
imp 37452 89
= 736 168
imp 37454 89
all 37455
imp 37456 89
imp 186 28683
imp 37457 37458
spec 28688 193 28689
spec 37459 5101 37460
mp 173 37461 3030
= 193 5101
imp 10770 186
spec 110 193 3030
spec 37464 5101 37465
subst 10773 5101 302 10772 10787
subst 10770 302 5101 37467 10789
mp 37463 37466 37468
mp 37453 37462 37469
mp 37417 37449 37470
mp 37404 37413 37471
intro 37472
gen 37473
gen 37474
mp 339 37399 37475
intro 37476
= 4401 419
imp 37478 89
all 37479
imp 37480 89
* 112 64
= 37482 69
spec 37479 64 3030
* 127 3126
= 37485 1
* 324 5
* 8018 17
= 37488 2483
refl 37487
law 37490
subst 37489 324 17 3030 37491
= 1 37488
spec 26618 1 26619
spec 8021 5 37494
subst 37493 37487 37482 37495 37491
subst 37486 37487 69 37492 37496
mp 37483 37484 37497
intro 37498
mp 37481 3030 37499
intro 37500
gen 37501
mp 327 3030 37502
intro 37503
dne 37504
intro 37505
gen 37506
gen 37507
gen 37508
mp 336 37477 37509
intro 37510
+ 3657 1
= 37512 69
imp 37513 89
all 37514
imp 37515 89
= 302 3657
imp 37517 89
all 37518
imp 37519 89
= 37512 5
imp 37521 89
all 37522
imp 37523 89
imp 37524 315
imp 37520 37525
spec 37157 3657 37158
spec 37526 59 37527
= 51 3657
= 51 1
imp 37530 315
spec 110 51 3030
spec 37531 3657 37532
= 1 3657
refl 3657
law 37535
subst 37534 3657 51 3680 37536
mp 37529 37533 37537
mp 37520 37528 37538
= 37512 148
imp 37540 89
all 37541
imp 37542 89
imp 315 37543
imp 564 37544
= 32674 8018
imp 37546 89
all 37547
imp 37548 89
imp 108 37549
imp 430 37550
all 37551
spec 32689 5 32690
spec 37552 51 37553
spec 37545 1 37554
mp 311 37555 3030
mp 315 37556 3030
mp 37516 37539 37557
intro 37558
intro 37559
gen 37560
gen 37561
mp 323 37511 37562
intro 37563
imp 97 306
spec 175 0 3030
spec 37565 1 37566
mp 97 37567 22884
gen 37568
mp 307 37564 37569
intro 37570
= 51 240
imp 37572 89
all 37573
imp 37574 89
imp 37575 89
imp 238 37576
imp 37577 89
= 51 259
imp 37579 89
all 37580
imp 37581 89
imp 37582 89
imp 257 37583
imp 37584 89
= 51 278
imp 37586 89
all 37587
imp 37588 89
imp 37589 89
imp 276 37590
imp 37591 89
imp 37585 37592
imp 251 37593
all 37594
all 37595
imp 37578 89
imp 37596 37597
imp 37598 89
imp 37599 89
imp 37578 37600
imp 37601 89
imp 37602 89
all 37603
imp 37604 89
spec 299 51 3030
s 3657
= 232 37607
imp 37608 89
all 37609
imp 37610 89
* 1 37607
+ 37612 51
= 51 37613
imp 37614 89
all 37615
imp 37616 89
imp 37617 89
imp 37611 37618
imp 37619 89
* 168 51
s 37621
= 7 37622
imp 37623 89
all 37624
imp 37625 89
* 1 37622
+ 37627 5
= 51 37628
imp 37629 89
all 37630
imp 37631 89
imp 37632 89
imp 37626 37633
imp 37634 89
* 270 51
s 37636
= 269 37637
imp 37638 89
all 37639
imp 37640 89
* 1 37637
+ 37642 267
= 51 37643
imp 37644 89
all 37645
imp 37646 89
imp 37647 89
imp 37641 37648
imp 37649 89
imp 37635 37650
imp 251 37651
all 37652
all 37653
imp 37620 89
imp 37654 37655
imp 37656 89
imp 37657 89
imp 37620 37658
imp 37659 89
spec 37603 51 3030
+ 231 0
= 37662 37607
spec 37609 0 3030
= 37662 1
= 1 37607
= 37607 1
= 37607 193
refl 37607
law 37669
subst 37668 3657 51 3680 37670
subst 37667 231 3803 3864 37671
subst 37666 37607 3803 37672 37670
+ 3803 0
add0 3803
law 37675
= 37662 10775
refl 37662
law 37678
subst 37677 231 3803 3864 37679
subst 37665 37674 3803 37676 37680
subst 37665 3803 37607 37673 37681
mp 37663 37664 37682
intro 37683
mp 37611 3030 37684
* 0 37607
+ 37686 51
= 51 37687
spec 37615 0 3030
= 1 37687
= 37687 1
+ 0 51
spec 3 51 3030
= 37687 5101
= 37686 1
* 0 3803
spec 49 3803 3030
= 37686 48
refl 37686
law 37699
subst 37698 37607 3803 37672 37700
subst 37695 37696 0 37697 37701
refl 37687
law 37703
subst 37694 37686 0 37702 37704
subst 37691 37692 51 37693 37705
subst 37690 37687 51 37706 37704
mp 37688 37689 37707
intro 37708
mp 37617 37685 37709
intro 37710
mp 37620 3030 37711
mp 37654 3030 31178
mp 37620 37713 37711
intro 37714
mp 37657 37712 37715
intro 37716
mp 37660 37661 37717
intro 37718
mp 37605 37606 37719
intro 37720
mp 301 37571 37721
intro 37722
imp 117 89
= 221 220
= 220 4384
imp 37726 23481
imp 1770 37727
= 4384 221
= 112 5
imp 37729 37730
imp 32616 37731
all 37732
spec 226 5 3030
spec 37733 17 37734
spec 37728 1 37735
imp 37184 434
spec 206 17 3030
spec 37737 5 37738
mp 37724 37739 3030
mp 446 37736 37740
* 112 6
= 1 37742
refl 220
law 37744
subst 37743 220 221 3030 37745
mp 37725 37741 37746
subst 20369 5 17 37747 20461
mp 37 3030 37748
intro 37749
= 4384 220
imp 37751 23479
imp 132 37752
= 4387 221
= 127 5
imp 37754 37755
imp 30926 37756
all 37757
spec 226 17 3030
spec 37758 5 37759
spec 37753 1 37760
mp 117 37761 3030
mp 222 37762 3030
mp 37 3030 37763
intro 37764
mp 37724 37750 37765
intro 37766
dne 37767
intro 37768
gen 37769
gen 37770
gen 37771
mp 230 37723 37772
intro 37773
= 10793 0
= 127 128
= 1 14349
refl 17267
law 37778
subst 37777 17267 112 17271 37779
subst 37776 0 1 22920 37780
subst 24541 113 17 3030 37781
intro 37782
= 37055 0
= 3128 0
imp 37785 191
spec 218 64 3030
spec 37786 1 37787
+ 3126 5
= 37789 1
= 1 37193
mulS 1 5
law 37792
refl 10793
law 37794
subst 37791 10793 37055 37793 37795
subst 37790 10793 0 3030 37796
mp 37784 37788 37797
mp 191 37783 37798
intro 37799
+ 37742 10793
+ 37742 0
= 37801 37802
+ 1 37193
= 37804 10775
= 37193 0
imp 37805 37806
+ 1 37198
= 37808 13
= 37198 5
imp 37809 37810
all 37811
spec 46 10793 3030
spec 37812 0 37813
spec 37807 37742 37814
* 127 168
+ 37816 37193
= 37817 1
* 113 6
* 7882 168
= 37820 1
* 17 6
* 112 168
= 37823 1
+ 37816 0
= 1 37825
add0 37742
law 37827
refl 37802
law 37829
subst 37826 37802 37742 37828 37830
= 1 37816
refl 37742
law 37833
subst 37832 37742 37822 3030 37834
subst 37824 37742 37802 37831 37835
= 37820 2347
refl 37819
law 37838
subst 37837 113 17 3030 37839
subst 37821 37822 37802 37836 37840
+ 13887 112
+ 64 37842
+ 1 37843
= 1 37820
* 20575 3361
+ 5 127
* 37847 3425
= 37848 1
+ 3889 37842
spec 3944 37842 3946
* 112 3361
+ 4143 37852
* 127 3425
+ 4145 37854
= 37855 1
+ 3889 37852
+ 3894 37854
= 37858 3943
= 37854 1
+ 112 13887
spec 16427 13887 16428
+ 6051 148
+ 6053 146
= 37864 1
+ 112 148
+ 127 146
= 37867 128
refl 37866
law 37869
subst 37868 148 13887 16216 37870
= 37864 16220
refl 37863
law 37873
subst 37872 6051 112 6058 37874
subst 37865 37866 37861 37871 37875
spec 6064 5 6072
subst 37860 37863 37861 37876 37877
subst 37860 37861 37842 37862 37878
refl 37857
law 37880
subst 37859 37852 37842 37879 37881
+ 1 37854
= 37855 37883
refl 37853
law 37885
subst 37884 4143 3889 4166 37886
subst 37856 37857 37850 37882 37887
* 37847 1
+ 59 4401
= 37889 37890
spec 79 112 4185
spec 37891 3361 37892
subst 37849 37853 37850 37888 37893
subst 37849 37850 37844 37851 37894
* 20575 6
* 37847 168
= 37897 37889
refl 37896
law 37899
subst 37898 6 3361 3791 37900
spec 16427 1 16428
subst 37837 113 20575 37902 37839
subst 37821 37896 37846 37901 37903
subst 37821 37846 37844 37895 37904
subst 37845 37819 37844 37905 37839
+ 37842 3889
+ 14061 127
+ 37908 3894
= 37909 1
+ 64 112
+ 1 37911
+ 13887 37912
+ 3126 127
+ 5 37914
+ 14061 37915
= 37916 1
+ 13887 37911
+ 1 37918
+ 14061 37914
+ 5 37920
= 37921 8
+ 14061 3128
+ 3126 14620
= 37923 37924
spec 16485 64 16486
spec 37925 112 37926
refl 37919
law 37928
subst 37922 37918 37843 37927 37929
spec 16485 1 16486
spec 14622 37911 37931
subst 37917 37919 37844 37930 37932
+ 112 3889
+ 13887 37934
+ 127 3894
+ 14061 37936
= 37937 14620
= 37936 1
+ 112 64
+ 1 37940
+ 127 3126
+ 5 37942
= 37943 8
spec 16427 64 16428
refl 37941
law 37946
subst 37944 37940 37911 37945 37947
spec 21284 64 33463
subst 37939 37941 37912 37948 37949
refl 37935
law 37951
subst 37938 37934 37912 37950 37952
+ 37908 1
+ 14061 128
= 37954 37955
spec 16504 112 16505
spec 37956 3889 37957
subst 37910 37935 37913 37953 37958
subst 37910 37913 37844 37933 37959
+ 37842 10793
+ 37908 37193
= 37962 37954
= 37193 1
= 37193 59
subst 37965 6 3361 3791 37795
subst 37964 4143 3889 4166 37966
refl 37961
law 37968
subst 37963 10793 3889 37967 37969
= 37817 37804
= 37816 1
= 37816 4401
subst 37973 6 3361 3791 37834
subst 37972 37852 37842 37879 37974
refl 37801
law 37976
subst 37971 37742 37842 37975 37977
subst 37818 37961 37907 37970 37978
subst 37818 37907 37844 37960 37979
subst 37818 37844 37819 37906 37980
subst 37818 37819 37802 37841 37981
mp 37803 37815 37982
mp 37775 37800 37983
mp 23479 3030 37984
intro 37985
gen 37986
mp 116 3030 37987
intro 37988
dne 37989
intro 37990
intro 37991
gen 37992
gen 37993
gen 37994
mp 227 37774 37995
intro 37996
+ 5 193
= 37998 0
= 193 0
imp 37999 38000
imp 217 38001
all 38002
= 10775 0
imp 38004 890
ind 217
mp 38005 38006 29475
= 9 0
nz 8
law 38009
+ 17 6
= 1 38011
addS 5 1
law 38013
refl 37998
law 38015
subst 38012 37998 9 38014 38016
subst 12825 37998 0 3030 38017
mp 38008 38010 38018
intro 38019
dne 38020
intro 38021
intro 38022
gen 38023
mp 38003 38007 38024
gen 38025
mp 219 37997 38026
intro 38027
spec 30095 1 30096
mp 108 38029 3030
mp 187 38030 3030
mp 186 29481 38031
mp 204 38032 3030
mp 24247 29477 38033
intro 38034
dne 38035
intro 38036
intro 38037
gen 38038
gen 38039
mp 215 38028 38040
intro 38041
spec 1763 1 3030
= 21468 1
= 1 133
refl 135
law 38046
subst 38045 135 17 3030 38047
subst 4356 17 135 38048 6092
= 21468 128
+ 51 20575
+ 112 193
+ 127 6
= 1 38053
= 38053 1
+ 127 3361
= 38056 1
+ 51 7882
= 38058 302
refl 21281
law 38060
subst 38059 113 20575 37902 38061
spec 16316 1 16322
subst 38057 21281 38051 38062 38063
= 38053 128
refl 38052
law 38066
subst 38065 193 302 10789 38067
subst 38055 21280 38051 38064 38068
subst 38054 38052 38051 38069 38067
+ 14269 5
= 38071 1
+ 14269 1
= 38073 16315
spec 3476 112 3477
spec 38074 1 38075
subst 38072 21281 38051 38062 38076
= 21468 13
refl 736
law 38079
subst 38078 369 16420 17281 38080
subst 38044 21386 38051 38077 38081
subst 38044 38051 38052 38070 38082
subst 38050 193 5 36096 38083
subst 38044 135 17 38049 38084
mp 1728 38043 38085
intro 38086
mp 1765 3030 38087
intro 38088
gen 38089
mp 196 22933 38090
intro 38091
dne 38092
mp 1731 3030 38093
intro 38094
= 112 113
= 1 17267
refl 3777
law 38098
subst 38097 3777 17 20583 38099
subst 38096 0 1 22920 38100
subst 22292 25 5 3030 38101
mp 37 3030 38102
intro 38103
dne 38104
mp 1731 3030 38105
intro 38106
mp 192 38095 38107
intro 38108
dne 38109
mp 1731 3030 38110
intro 38111
gen 38112
mp 107 3030 38113
intro 38114
dne 38115
intro 38116
intro 38117
gen 38118
gen 38119
mp 211 38042 38120
intro 38121
imp 1314 23375
all 38123
imp 206 38124
all 38125
imp 97 89
imp 38127 22853
all 38128
ind 206
mp 97 3030 22884
intro 38131
dne 38132
intro 38133
gen 38134
mp 38129 38130 38135
spec 175 1 3030
spec 174 17 38137
spec 37737 1 3030
= 633 6
imp 38140 89
all 38141
imp 38142 89
imp 706 38143
spec 175 17 3030
spec 38144 1 38145
mp 121 38146 3030
subst 23487 193 5 36096 38147
mp 1731 3030 38148
intro 38149
mp 358 38139 38150
mp 350 38138 38151
subst 37180 193 5 36096 38152
mp 22742 3030 38153
intro 38154
gen 38155
mp 196 22933 38156
intro 38157
dne 38158
mp 23375 3030 38159
intro 38160
spec 97 6 3030
subst 23441 0 1 22920 38162
mp 23375 3030 38163
intro 38164
mp 192 38161 38165
intro 38166
dne 38167
intro 38168
gen 38169
intro 38170
gen 38171
mp 38126 38136 38172
mp 207 38122 38173
intro 38174
imp 38000 89
= 6 193
imp 38177 89
all 38178
imp 38179 89
imp 38176 38180
imp 198 38181
all 38182
imp 890 89
= 0 193
imp 38185 89
all 38186
imp 38187 89
imp 38184 38188
ind 198
mp 890 3030 22887
intro 38191
dne 38192
intro 38193
mp 38189 38190 38194
= 193 193
spec 38178 1 3030
refl 193
law 38198
mp 38196 38197 38199
intro 38200
intro 38201
intro 38202
gen 38203
mp 38183 38195 38204
mp 199 38175 38205
intro 38206
spec 110 1 3030
spec 109 5 38208
subst 20369 5 1 3030 20461
mp 20465 38209 38210
mp 204 29482 38211
mp 24247 29477 38212
intro 38213
intro 38214
gen 38215
gen 38216
mp 190 38207 38217
intro 38218
nz 1
law 38220
= 37998 3775
+ 1 6
= 38223 10775
= 6 0
imp 38224 38225
+ 1 168
= 38227 13
= 168 5
imp 38228 38229
all 38230
spec 46 193 3030
spec 38231 0 38232
spec 38226 5 38233
= 38011 1
= 1 3777
refl 3775
law 38237
subst 38236 3775 5 3781 38238
subst 35387 5 3775 38239 3030
+ 17 3361
= 38241 1
spec 3455 1 3461
subst 38242 3474 12783 35394 38243
= 38011 25
subst 38245 193 302 10789 38016
subst 38235 10337 12783 38244 38246
subst 38235 12783 7 35402 38247
subst 38235 7 3775 38240 38248
mp 38222 38234 38249
mp 38000 38221 38250
mp 89 3030 38251
intro 38252
gen 38253
mp 179 3030 38254
intro 38255
dne 38256
intro 38257
gen 38258
mp 182 38219 38259
intro 38260
spec 37455 1 3030
+ 369 5
= 38263 193
= 1 135
refl 25
law 38266
subst 38265 25 5 3030 38267
subst 20369 5 25 38268 20461
= 38263 1
+ 51 42
s 135
= 1 38272
= 38272 1
+ 42 51
+ 2464 51
= 38276 1
+ 1 3425
spec 10338 17 10340
+ 1 2446
+ 5 2201
= 38281 8
refl 38280
law 38283
subst 38282 2446 3425 20578 38284
+ 2464 1
= 38286 3457
spec 22 17 3945
spec 38287 51 38288
subst 38277 38280 38278 38285 38289
subst 38277 38278 38271 38279 38290
s 42
= 1 38276
+ 42 0
s 38294
+ 2464 0
s 38296
= 38297 193
add0 42
law 38299
refl 38295
law 38301
subst 38298 38294 42 38300 38302
addS 42 0
law 38304
subst 38277 38295 38292 38303 38305
refl 38275
law 38307
subst 38293 38275 38292 38306 38308
= 38272 193
spec 20576 1 20577
refl 12092
law 38312
subst 38310 25 42 38311 38313
subst 38274 38292 38275 38309 38314
subst 38274 38275 38271 38291 38315
subst 38273 12092 38271 38316 38313
+ 16420 5
= 38318 1
+ 51 135
= 38320 302
refl 3454
law 38322
subst 38321 25 42 38311 38323
spec 21387 1 21388
subst 38319 3454 38271 38324 38325
= 38263 13
refl 169
law 38328
subst 38327 168 3425 20593 38329
subst 38270 3471 38271 38326 38330
subst 38270 38271 12092 38317 38331
subst 38264 25 5 38269 38332
mp 170 38262 38333
intro 38334
mp 37457 3030 38335
intro 38336
gen 38337
mp 107 3030 38338
intro 38339
dne 38340
intro 38341
gen 38342
gen 38343
mp 176 38261 38344
intro 38345
spec 130 1 3030
+ 113 5
= 38348 18
= 7883 113
= 7882 112
imp 38350 38351
= 30633 8
= 30632 5
imp 38353 38354
all 38355
spec 40 113 3030
spec 38356 17 38357
spec 38352 5 38358
+ 7882 17
= 38360 1
+ 1 2464
+ 133 5
= 1 38363
= 38363 1
+ 2465 5
= 38366 1
+ 5 20575
spec 32 112 10446
+ 17 7882
= 38370 25
refl 3457
law 38372
subst 38371 113 20575 37902 38373
+ 2465 1
+ 17 128
= 38375 38376
spec 3571 112 3572
spec 38377 1 38378
subst 38367 3457 38368 38374 38379
subst 38367 38368 38362 38369 38380
= 38363 13
spec 16427 5 16428
refl 159
law 38384
subst 38382 135 2464 38383 38385
subst 38365 38286 38362 38381 38386
subst 38364 159 38362 38387 38385
+ 20575 5
+ 37847 17
= 38390 1
+ 1 135
+ 5 133
= 38393 8
refl 38392
law 38395
subst 38394 135 2464 38383 38396
+ 37847 1
= 38398 21283
spec 22 112 3945
spec 38399 5 38400
subst 38391 38392 38362 38397 38401
= 38360 42
refl 38348
law 38404
subst 38403 113 20575 37902 38405
subst 38361 38389 38362 38402 38406
subst 38361 38362 159 38388 38407
subst 38361 159 18 3030 38408
mp 38349 38359 38409
mp 114 38347 38410
intro 38411
mp 132 3030 38412
intro 38413
gen 38414
mp 162 3030 38415
intro 38416
dne 38417
intro 38418
gen 38419
gen 38420
gen 38421
mp 167 38346 38422
intro 38423
+ 15223 1
= 38425 146
imp 38426 89
all 38427
imp 38428 89
+ 26623 1
= 38430 15223
imp 38431 89
all 38432
imp 38433 89
+ 13887 4401
+ 15223 38435
= 38436 146
spec 38432 38435 3030
+ 26623 15826
= 38439 2473
= 1 32931
refl 546
law 38442
subst 38441 546 127 3030 38443
subst 9058 127 546 38444 9064
* 32931 5
+ 14061 38446
+ 26623 38447
* 32931 1
= 38448 38449
= 1 7882
refl 113
law 38452
subst 38451 113 17 3030 38453
subst 4356 17 113 38454 6092
= 38448 1
+ 13887 15196
+ 7780 38457
+ 64 38458
* 546 113
* 32931 7882
= 1 38461
= 38461 1
+ 5 435
* 38464 20575
+ 17 583
* 38466 37847
= 38467 1
+ 64 13887
+ 7780 15196
+ 38469 38470
+ 3126 14061
+ 6096 15202
+ 38472 38473
= 38474 1
+ 13887 38470
+ 64 38476
+ 14061 38473
+ 3126 38478
= 38479 3128
+ 14061 33005
+ 6096 14620
= 38481 38482
spec 16485 7780 16486
spec 38483 15196 38484
refl 38477
law 38486
subst 38480 38476 38458 38485 38487
+ 38472 1
= 38489 37924
spec 4041 13887 4042
spec 38490 38470 38491
subst 38475 38477 38459 38488 38492
* 5 20575
* 435 20575
+ 38494 38495
* 17 37847
* 583 37847
+ 38497 38498
= 38499 1
+ 38469 38495
+ 38472 38498
= 38502 38489
= 38498 1
+ 6067 15223
+ 6317 26623
= 38506 1
+ 7780 15223
+ 6096 26623
= 38509 33005
refl 38508
law 38511
subst 38510 15223 15196 26626 38512
+ 1 26623
= 38506 38514
refl 38505
law 38516
subst 38515 6067 7780 26670 38517
subst 38507 38508 38470 38513 38518
spec 18138 1 18139
spec 9033 112 38520
subst 38504 38505 38470 38519 38521
refl 38501
law 38523
subst 38503 38495 38470 38522 38524
+ 1 38498
= 38499 38526
= 38497 1
+ 59 13887
+ 69 14061
= 38530 35637
refl 38529
law 38532
subst 38531 59 64 3202 38533
spec 72 112 7620
subst 38528 38529 38469 38534 38535
refl 38496
law 38537
subst 38527 38494 38469 38536 38538
subst 38500 38501 38471 38525 38539
* 38466 1
+ 70 6349
= 38541 38542
spec 3268 435 3269
spec 38543 20575 38544
subst 38468 38496 38471 38540 38545
subst 38468 38471 38459 38493 38546
* 38464 113
* 38466 7882
= 38549 38541
refl 38548
law 38551
subst 38550 113 20575 37902 38552
* 1 7882
= 38461 38554
spec 21973 5 21974
refl 38460
law 38557
subst 38555 546 38464 38556 38558
subst 38463 38548 38465 38553 38559
subst 38463 38465 38459 38547 38560
subst 38462 38460 38459 38561 38558
+ 7780 13887
+ 64 38563
+ 15196 38564
+ 6096 14061
+ 3126 38566
+ 15202 38567
= 38568 1
+ 15196 38563
+ 64 38570
+ 15202 38566
+ 3126 38572
= 38573 3128
= 38572 1
+ 15196 13887
+ 7780 38576
+ 15202 14061
+ 6096 38578
= 38579 33005
+ 1 15202
= 15487 38581
spec 15 15196 3030
spec 38582 13887 38583
refl 38577
law 38585
subst 38580 38576 38457 38584 38586
+ 15202 33005
+ 6096 15487
= 38588 38589
+ 17941 8
+ 17941 1
+ 5 38592
= 38591 38593
all 38594
spec 34 15196 3030
spec 38595 7780 38596
spec 38590 13887 38597
subst 38575 38577 38458 38587 38598
refl 38571
law 38600
subst 38574 38570 38458 38599 38601
+ 15202 3128
+ 3126 15487
= 38603 38604
spec 38595 64 38596
spec 38605 38563 38606
subst 38569 38571 38459 38602 38607
+ 13887 16229
+ 15196 38609
+ 15202 38447
= 38611 15487
= 38447 1
+ 64 7780
+ 13887 38614
+ 3126 6096
+ 14061 38616
= 38617 1
+ 13887 7780
+ 64 38619
+ 14061 6096
+ 3126 38621
= 38622 3128
spec 35638 7780 35639
refl 38620
law 38625
subst 38623 38619 38563 38624 38626
spec 37925 7780 37926
subst 38618 38620 38564 38627 38628
= 38447 14620
= 38446 1
* 38464 1
* 38466 5
= 38633 1
+ 59 6067
+ 69 6317
= 38636 1
+ 64 6067
+ 3126 6317
= 38639 3128
refl 38638
law 38641
subst 38640 6067 7780 26670 38642
= 38636 27247
refl 38635
law 38645
subst 38644 59 64 3202 38646
subst 38637 38638 38614 38643 38647
spec 38543 1 38544
subst 38634 38635 38614 38648 38649
= 38446 64
refl 16229
law 38652
subst 38651 546 38464 38556 38653
subst 38631 38632 38614 38650 38654
refl 38609
law 38656
subst 38630 16229 38614 38655 38657
subst 38613 38615 38564 38629 38658
refl 38610
law 38660
subst 38612 38609 38564 38659 38661
+ 1 38447
= 38448 38663
+ 15223 38609
refl 38665
law 38666
subst 38664 15223 15196 26626 38667
subst 38456 38610 38565 38662 38668
subst 38456 38565 38459 38608 38669
subst 38456 38459 38460 38562 38670
subst 38450 113 17 38455 38671
subst 38440 546 127 38445 38672
mp 38437 38438 38673
intro 38674
mp 38434 3030 38675
intro 38676
gen 38677
mp 116 3030 38678
intro 38679
dne 38680
mp 38429 3030 38681
intro 38682
gen 38683
mp 131 3030 38684
intro 38685
dne 38686
intro 38687
intro 38688
gen 38689
gen 38690
gen 38691
gen 38692
mp 158 38424 38693
intro 38694
+ 1033 1
= 38696 133
imp 38697 89
all 38698
imp 38699 89
+ 22504 1
= 38701 1033
imp 38702 89
all 38703
imp 38704 89
+ 1033 8
= 38706 133
spec 38703 8 3030
+ 22504 18
= 38709 20575
+ 32931 1
= 38709 38711
= 38709 1
+ 5 15188
+ 1 38714
+ 546 113
+ 32931 7882
= 1 38717
= 38717 1
+ 38464 20575
+ 38466 37847
= 38721 1
+ 1 15188
+ 5 38723
spec 32 15188 10446
+ 435 20575
+ 5 38726
+ 583 37847
+ 17 38728
= 38729 25
= 38728 1
+ 1 1033
+ 5 22504
= 38733 8
spec 21973 112 21974
refl 38732
law 38736
subst 38734 1033 15188 38735 38737
spec 25338 1 25339
spec 14287 112 38739
subst 38731 38732 38723 38738 38740
refl 38727
law 38742
subst 38730 38726 38723 38741 38743
+ 38466 1
+ 17 1104
= 38745 38746
spec 3571 435 3572
spec 38747 20575 38748
subst 38722 38727 38724 38744 38749
subst 38722 38724 38715 38725 38750
+ 38464 113
+ 38466 7882
= 38753 38745
refl 38752
law 38755
subst 38754 113 20575 37902 38756
+ 1 7882
= 38717 38758
refl 38716
law 38760
subst 38759 546 38464 38556 38761
subst 38719 38752 38720 38757 38762
subst 38719 38720 38715 38751 38763
subst 38718 38716 38715 38764 38761
+ 15188 13
+ 127 583
+ 38767 12035
= 38768 1
+ 1 38464
+ 112 38770
+ 5 38466
+ 127 38772
= 38773 1
+ 112 38464
+ 1 38775
+ 127 38466
+ 5 38777
= 38778 8
+ 127 25
= 38780 38376
spec 16320 5 16321
spec 38781 435 38782
refl 38776
law 38784
subst 38779 38775 38714 38783 38785
spec 21284 38464 33463
subst 38774 38776 38715 38786 38787
+ 435 13
+ 112 38789
+ 583 12035
+ 127 38791
= 38792 128
= 38791 1
+ 1 546
+ 5 32931
= 38796 8
refl 38795
law 38798
subst 38797 546 38464 38556 38799
spec 14287 5 38739
subst 38794 38795 38770 38800 38801
refl 38790
law 38803
subst 38793 38789 38770 38802 38804
+ 38767 1
+ 127 1104
= 38806 38807
spec 16338 435 16339
spec 38808 13 38809
subst 38769 38790 38771 38805 38810
subst 38769 38771 38715 38788 38811
+ 15188 8
+ 38767 18
= 38814 38806
refl 38813
law 38816
subst 38815 8 13 12862 38817
+ 1 18
= 38709 38819
refl 38706
law 38821
subst 38820 1033 15188 38735 38822
subst 38713 38813 38766 38818 38823
subst 38713 38766 38715 38812 38824
subst 38713 38715 38716 38765 38825
subst 38712 113 17 38455 38826
subst 38710 546 127 38445 38827
mp 38707 38708 38828
intro 38829
mp 38705 3030 38830
intro 38831
gen 38832
mp 116 3030 38833
intro 38834
dne 38835
mp 38700 3030 38836
intro 38837
gen 38838
mp 131 3030 38839
intro 38840
dne 38841
intro 38842
intro 38843
gen 38844
gen 38845
gen 38846
gen 38847
mp 145 38695 38848
intro 38849
= 7884 17
spec 37376 8 3030
+ 435 18
= 38853 1
= 38853 13
= 1 30632
subst 38856 7882 112 3030 30761
subst 7782 112 7882 38857 9055
+ 1 37847
+ 30632 5
= 1 38860
= 38860 1
+ 12057 5
= 38863 1
+ 5 16426
spec 32 127 10446
+ 17 546
= 38867 25
spec 14343 1 14344
refl 21283
law 38870
subst 38868 128 16426 38869 38871
+ 12057 1
+ 17 8996
= 38873 38874
spec 3571 127 3572
spec 38875 1 38876
subst 38864 21283 38865 38872 38877
subst 38864 38865 38859 38866 38878
= 38860 13
spec 14343 5 14344
refl 7883
law 38882
subst 38880 7882 37847 38881 38883
subst 38862 38398 38859 38879 38884
subst 38861 7883 38859 38885 38883
+ 127 13
+ 435 12035
= 38888 1
+ 5 30632
= 38890 8
refl 38758
law 38892
subst 38891 7882 37847 38881 38893
spec 14288 1 14289
spec 16319 5 38895
subst 38889 38758 38859 38894 38896
= 38853 8996
refl 7884
law 38899
subst 38898 8 13 12862 38900
subst 38854 38887 38859 38897 38901
subst 38854 38859 7883 38886 38902
subst 38855 7882 112 38858 38903
subst 38854 113 17 38455 38904
mp 38851 38852 38905
intro 38906
mp 37378 3030 38907
intro 38908
gen 38909
mp 116 3030 38910
intro 38911
dne 38912
mp 32616 3030 38913
intro 38914
gen 38915
mp 116 3030 38916
intro 38917
dne 38918
intro 38919
intro 38920
gen 38921
gen 38922
gen 38923
mp 126 38850 38924
intro 38925
= 3775 1
spec 106 0 3030
= 3777 1
subst 38929 5 1 3030 3781
mp 38927 38928 38930
intro 38931
intro 38932
gen 38933
gen 38934
mp 111 38926 38935
intro 38936
= 5101 193
spec 100 51 3030
= 1 6
subst 38940 193 302 10789 38199
subst 10774 302 193 38941 10772
mp 38938 38939 38942
intro 38943
gen 38944
mp 103 38937 38945
intro 38946
spec 95 1 3030
spec 3 1 3030
mp 3 38948 38949
intro 38950
gen 38951
mp 98 38947 38952
intro 38953
= 10775 1
spec 90 0 3030
mp 38955 38956 10779
intro 38957
gen 38958
mp 93 38954 38959
intro 38960
* 69 193
* 17 221
= 38962 38963
imp 84 38964
all 38965
* 5 20602
= 1000 38967
ind 84
* 69 0
= 38970 1
* 5 0
* 17 0
= 38973 70
= 1 38972
mul0 1
law 38976
refl 20602
law 38978
subst 38975 20602 0 38977 38979
refl 38972
law 38981
subst 38974 0 20602 38980 38982
= 1 38973
mul0 5
law 38985
subst 38984 38972 0 38986 38982
subst 4368 38972 38967 38983 38987
mul0 59
law 38989
subst 38971 0 38967 38988 38990
mp 38968 38969 38991
* 419 6
= 38993 1
+ 82 69
* 419 5
+ 38996 419
= 38997 1
+ 83 69
+ 36021 419
= 39000 1
+ 59 5
* 17 39002
+ 69 17
* 112 39004
= 39005 324
= 1 37822
mulS 5 1
law 39008
refl 221
law 39010
subst 39007 221 39002 39009 39011
refl 39003
law 39013
subst 39006 39002 221 39012 39014
= 1 39005
+ 69 1
* 112 39017
+ 36021 324
= 39018 39019
spec 8121 59 8122
spec 39020 5 39021
subst 39016 39003 38999 39022 39014
subst 39001 39003 38963 39015 39023
= 38997 35201
refl 38995
law 39026
subst 39025 82 83 3030 39027
subst 38998 38999 38963 39024 39028
mulS 69 1
law 39030
subst 38994 38995 38963 39029 39031
intro 39032
gen 39033
mp 38966 38992 39034
gen 39035
gen 39036
mp 87 38961 39037
intro 39038
* 24867 5
= 39040 1
* 1 18
* 5 24867
= 39043 1
+ 2483 64
+ 13887 3126
= 39046 1
+ 70 64
+ 148 3126
+ 148 1
= 39049 39050
spec 66 1 3030
spec 65 5 39052
refl 39048
law 39054
subst 39051 64 59 39053 39055
= 39046 4154
spec 65 17 39052
refl 39045
law 39059
subst 39057 2483 70 39058 39060
subst 39047 39048 77 39056 39061
spec 15420 5 15421
subst 39044 39045 77 39062 39063
* 24867 1
* 1 24867
= 39065 39066
spec 66 18 3030
spec 39067 1 39068
subst 39041 39042 77 39064 39069
gen 39070
gen 39071
gen 39072
mp 81 39039 39073
intro 39074
* 17 37998
+ 69 220
= 39076 39077
imp 72 39078
all 39079
* 5 10775
+ 59 38972
= 39081 39082
ind 72
* 17 3775
= 39085 1
= 69 1
+ 59 0
+ 69 0
= 39089 39017
refl 39088
law 39091
subst 39090 0 38972 38987 39092
= 1 39089
add0 59
law 39095
subst 39094 39088 59 39096 39092
subst 39087 39088 39082 39093 39097
= 39085 70
refl 39081
law 39100
subst 39099 10775 1 10779 39101
subst 39086 59 39082 39098 39102
mp 39083 39084 39103
* 112 38011
= 39105 1
* 17 9
* 112 10256
= 39108 1
+ 68 17
* 112 18
+ 39111 112
= 39112 1
+ 71 17
+ 419 148
+ 39115 112
= 39116 1
+ 70 17
+ 69 39118
+ 148 112
+ 419 39120
+ 419 1
= 39121 39122
mulS 17 1
law 39124
subst 37743 220 39118 39125 37745
refl 39119
law 39127
subst 39123 39118 220 39126 39128
+ 39115 1
+ 419 39050
= 39130 39131
+ 14889 5
+ 39133 1
+ 14889 8
= 39134 39135
all 39136
spec 23 69 3030
spec 39137 70 39138
spec 39132 17 39139
subst 39117 39119 39077 39129 39140
= 39112 20575
refl 39110
law 39143
subst 39142 68 71 3030 39144
subst 39113 39114 39077 39141 39145
mulS 17 8
law 39147
subst 39109 39110 39077 39146 39148
= 39105 324
refl 39076
law 39151
subst 39150 37998 9 38014 39152
subst 39106 39107 39077 39149 39153
intro 39154
gen 39155
mp 39080 39104 39156
gen 39157
gen 39158
mp 75 39075 39159
intro 39160
= 221 36821
imp 65 39162
all 39163
= 20602 48
ind 65
= 38972 1
* 0 5
= 1 39168
spec 49 1 3030
refl 48
law 39171
subst 39169 48 0 39170 39172
subst 39167 0 48 39173 38977
mp 39165 39166 39174
= 37822 1
= 39004 1
= 1 30111
spec 62 1 3030
spec 61 5 39179
refl 36821
law 39181
subst 39178 36821 10683 39180 39182
= 39004 42
refl 39002
law 39185
subst 39184 59 64 3030 39186
subst 39177 10683 36821 39183 39187
subst 39176 39002 36821 39188 39009
intro 39189
gen 39190
mp 39164 39175 39191
gen 39192
mp 67 39161 39193
intro 39194
* 6 193
+ 221 193
= 39196 39197
imp 61 39198
all 39199
+ 20602 0
= 36944 39201
ind 61
= 36948 1
+ 38972 0
= 1 39205
add0 20602
law 39207
refl 39201
law 39209
subst 39206 39201 20602 39208 39210
subst 4368 20602 39201 39211 38980
subst 39204 0 39201 39212 36952
mp 39202 39203 39213
* 168 6
= 39215 1
+ 267 168
= 39217 1
+ 60 6
+ 69 5
+ 39220 168
= 39221 1
+ 60 5
s 39223
+ 39220 17
s 39225
= 39226 1
+ 39002 1
s 39228
+ 39004 5
s 39230
= 39231 1
+ 39002 193
+ 39004 6
= 39234 38223
refl 39233
law 39236
subst 39235 39002 221 39012 39237
= 1 39234
addS 39002 1
law 39240
subst 39239 39233 39229 39241 39237
subst 39232 39233 39197 39238 39242
= 39226 193
+ 39220 1
+ 39017 5
= 39245 39246
+ 516 1
+ 39122 5
= 39248 39249
all 39250
spec 29 59 3030
spec 39251 1 39252
spec 39247 5 39253
refl 39224
law 39255
subst 39244 39223 39228 39254 39256
subst 39227 39229 39197 39243 39257
addS 60 5
law 39259
subst 39222 39224 39197 39258 39260
= 39217 38227
subst 39262 58 60 3030 37068
subst 39218 39219 39197 39261 39263
mulS 6 1
law 39265
subst 39216 37066 39197 39264 39266
intro 39267
gen 39268
mp 39200 39214 39269
gen 39270
mp 63 39195 39271
intro 39272
* 51 193
= 39274 193
imp 56 39275
all 39276
* 51 0
= 39278 0
ind 56
mul0 51
law 39281
mp 39279 39280 39282
* 51 6
= 39284 1
+ 55 51
+ 233 51
= 39287 1
+ 55 0
s 39289
+ 233 0
s 39291
= 39292 1
s 55
= 234 193
refl 39294
law 39296
subst 39295 55 1 3030 39297
= 39292 193
add0 55
law 39300
refl 39290
law 39302
subst 39299 39289 55 39301 39303
subst 39293 39294 193 39298 39304
addS 55 0
law 39306
subst 39288 39290 193 39305 39307
mulS 51 1
law 39309
subst 39285 39286 193 39308 39310
intro 39311
gen 39312
mp 39277 39283 39313
mp 57 39273 39314
intro 39315
= 3594 1
+ 20602 1
+ 38972 5
= 39319 1
= 39319 13
refl 39318
law 39322
subst 39321 20602 0 38977 39323
subst 39320 2 1 38949 39324
mulS 1 0
law 39326
subst 39317 39318 1 39325 39327
gen 39328
mp 54 39316 39329
intro 39330
* 0 193
= 39332 0
imp 49 39333
all 39334
* 0 0
= 39336 0
ind 49
mul0 0
law 39339
mp 39337 39338 39340
* 0 6
= 39342 1
+ 48 0
+ 39168 0
= 39345 1
add0 48
law 39347
subst 39346 48 0 3030 39348
mulS 0 1
law 39350
subst 39343 39344 0 39349 39351
intro 39352
gen 39353
mp 39335 39341 39354
mp 50 39331 39355
intro 39356
= 113 25
imp 39358 23479
= 128 8
imp 39360 37755
all 39361
spec 40 17 3030
spec 39362 5 39363
spec 39359 1 39364
= 135 1
= 2464 1
spec 14 5 10771
subst 39367 13 8 39368 3030
subst 39366 42 8 39369 38311
mp 36 39365 39370
intro 39371
gen 39372
gen 39373
gen 39374
mp 47 39357 39375
intro 39376
+ 17 193
= 39378 37998
imp 39379 37
imp 38 39380
all 39381
= 3775 10775
imp 39383 104
ind 38
subst 38929 10775 1 10779 3030
subst 23955 3775 1 39386 38239
intro 39387
mp 39384 39385 39388
= 12092 9
inj 25 8
law 39391
+ 112 6
= 39393 1
subst 39394 37998 9 38014 3030
= 1 39393
addS 17 1
law 39397
refl 39378
law 39399
subst 39396 39378 12092 39398 39400
subst 38274 39378 9 39395 39401
mp 39390 39392 39402
mp 36 3030 39403
intro 39404
intro 39405
gen 39406
mp 39382 39389 39407
gen 39408
gen 39409
mp 41 39377 39410
intro 39411
+ 112 18
= 39413 1
+ 24867 5
= 39415 1
+ 17 112
+ 39417 1
= 39418 33707
spec 3571 17 3572
spec 39419 1 39420
= 39415 13
spec 20576 5 20577
refl 19
law 39424
subst 39422 18 12035 39423 39425
subst 39416 12837 31 39421 39426
= 1 39415
+ 24867 1
= 39429 33706
spec 7886 5 7887
spec 39430 1 39431
subst 39428 19 20 39432 39425
subst 39414 19 31 39427 39433
gen 39434
gen 39435
gen 39436
mp 35 39412 39437
intro 39438
+ 17 13
+ 135 17
= 1 39441
spec 7886 1 7887
spec 3570 5 39443
refl 26
law 39445
subst 39442 26 39440 39444 39446
= 39413 113
refl 20
law 39449
subst 39448 8 13 12862 39450
subst 39414 39440 26 39447 39451
subst 39416 20 26 39452 39432
gen 39453
gen 39454
gen 39455
mp 30 39439 39456
intro 39457
+ 18 193
+ 17 37998
= 39459 39460
imp 21 39461
all 39462
+ 8 0
+ 5 10775
= 39464 39465
ind 21
+ 18 0
= 39468 1
= 18 25
= 1 3775
refl 10775
law 39472
subst 39471 10775 1 10779 39473
subst 39470 1 10775 39474 24125
add0 8
law 39476
subst 39469 8 39465 39475 39477
mp 39466 39467 39478
+ 24867 6
= 39480 1
s 19
s 39415
= 39483 1
s 20
s 39413
= 39486 1
+ 17 9
+ 112 10256
= 39489 113
refl 39488
law 39491
subst 39490 9 37998 38017 39492
= 1 39489
addS 17 8
law 39495
subst 39494 39488 39485 39496 39492
subst 39487 39488 39460 39493 39497
= 39483 193
refl 39482
law 39500
subst 39499 19 20 3030 39501
subst 39484 39485 39460 39498 39502
addS 18 1
law 39504
subst 39481 39482 39460 39503 39505
intro 39506
gen 39507
mp 39463 39479 39508
gen 39509
gen 39510
mp 24 39458 39511
intro 39512
= 37998 35380
imp 14 39514
all 39515
= 10775 2
ind 14
= 1 29116
refl 2
law 39520
subst 39519 2 1 38949 39521
subst 38927 1 2 39522 10779
mp 39517 39518 39523
= 1 35383
spec 11 1 3030
spec 10 5 39526
subst 39525 35380 12843 39527 35407
subst 12861 8 13 3030 12864
subst 12825 12843 35380 39528 39529
subst 38235 9 35380 39530 38014
intro 39531
gen 39532
mp 39516 39524 39533
gen 39534
mp 16 39513 39535
intro 39536
+ 6 193
s 37998
= 39538 39539
imp 10 39540
all 39541
+ 193 0
= 39543 10776
ind 10
+ 6 0
= 39546 1
subst 38177 1 10775 39474 38199
add0 193
law 39549
subst 39547 193 10776 39548 39550
mp 39544 39545 39551
+ 168 6
= 39553 1
s 7
s 35385
= 39556 1
subst 13701 9 37998 38017 13703
= 39556 193
refl 39555
law 39560
subst 39559 7 9 3030 39561
subst 39557 2503 39539 39558 39562
addS 6 1
law 39564
subst 39554 39555 39539 39563 39565
intro 39566
gen 39567
mp 39542 39552 39568
gen 39569
mp 12 39537 39570
intro 39571
+ 0 193
= 39573 193
imp 3 39574
all 39575
+ 0 0
= 39577 0
ind 3
mp 39578 39579 24190
+ 0 6
= 39581 1
s 2
s 29116
= 39584 193
refl 39583
law 39586
subst 39585 2 1 3030 39587
addS 0 1
law 39589
subst 39582 39583 193 39588 39590
intro 39591
gen 39592
mp 39576 39580 39593
mp 4 39572 39594"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 9
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 8
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 1
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 1
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 2
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 1
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 1
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 1
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 1
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 1
theorem result19 : part19.passed := by decide +kernel
noncomputable def part20 := take Peanis.Theory.pa part19.rest 1
theorem result20 : part20.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part20.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 9 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 8 result11
    (link Peanis.Theory.pa target part11.rest 1 result12
    (link Peanis.Theory.pa target part12.rest 1 result13
    (link Peanis.Theory.pa target part13.rest 2 result14
    (link Peanis.Theory.pa target part14.rest 1 result15
    (link Peanis.Theory.pa target part15.rest 1 result16
    (link Peanis.Theory.pa target part16.rest 1 result17
    (link Peanis.Theory.pa target part17.rest 1 result18
    (link Peanis.Theory.pa target part18.rest 1 result19
    (link Peanis.Theory.pa target part19.rest 1 result20 bodyOk)))))))))))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ n0)) → ((((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) + n9) = n1) → False)) → False) → (n3 = 0)) → ((((∀ n9 : Nat, (((n1 + n9) = ((Nat.succ (Nat.succ 0)) * n1)) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((n1 + n9) = ((Nat.succ (Nat.succ 0)) * n1)) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = ((Nat.succ (Nat.succ 0)) * n1)) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) * n14))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n1) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n1) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n1) * n14))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n9) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n11 * n12) * n3) = n10) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n2)) + n9) = n2) → False)) → False) → (n4 = 0)) → ((((∀ n9 : Nat, (((n2 + n9) = ((Nat.succ (Nat.succ 0)) * n2)) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((n2 + n9) = ((Nat.succ (Nat.succ 0)) * n2)) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = ((Nat.succ (Nat.succ 0)) * n2)) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n2)) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n2)) * n14))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n2) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n2) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n2) * n14))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n9) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n11 * n12) * n4) = n10) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * (Nat.succ n1))) + n9) = (Nat.succ n1)) → False)) → False) → (n5 = 0)) → ((((∀ n9 : Nat, ((((Nat.succ n1) + n9) = ((Nat.succ (Nat.succ 0)) * (Nat.succ n1))) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, ((((((Nat.succ n1) + n9) = ((Nat.succ (Nat.succ 0)) * (Nat.succ n1))) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = ((Nat.succ (Nat.succ 0)) * (Nat.succ n1))) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * (Nat.succ n1))) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * (Nat.succ n1))) * n14))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ n1)) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n14))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n9) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n11 * n12) * n5) = n10) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * (Nat.succ n2))) + n9) = (Nat.succ n2)) → False)) → False) → (n6 = 0)) → ((((∀ n9 : Nat, ((((Nat.succ n2) + n9) = ((Nat.succ (Nat.succ 0)) * (Nat.succ n2))) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, ((((((Nat.succ n2) + n9) = ((Nat.succ (Nat.succ 0)) * (Nat.succ n2))) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = ((Nat.succ (Nat.succ 0)) * (Nat.succ n2))) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * (Nat.succ n2))) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * (Nat.succ n2))) * n14))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ n2)) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n14))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n9) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n11 * n12) * n6) = n10) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((Nat.succ n1) * n7) = n3) → ((((Nat.succ n2) * n8) = n4) → ((((((Nat.succ (Nat.succ 0)) * n1) * (n3 * n6)) + ((((Nat.succ (Nat.succ 0)) * (Nat.succ n0)) * (Nat.succ (Nat.succ n0))) * (n7 * n8))) + ((Nat.succ n0) * (n5 * n4))) = ((((Nat.succ (Nat.succ 0)) * (Nat.succ n1)) * (n5 * n4)) + ((Nat.succ n0) * (n3 * n6)))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((((Nat.succ n0) * n1) + ((Nat.succ n0) * n1)) * (Nat.succ (Nat.succ n0))) = ((((Nat.succ (Nat.succ 0)) * (Nat.succ n0)) * (Nat.succ (Nat.succ n0))) * n1)))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ n0)) → ((((∃ n9 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) + n9) = n1)) → (n3 = 0)) ∧ ((∃ n9 : Nat, ((n1 + n9) = ((Nat.succ (Nat.succ 0)) * n1))) → (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((n1 + n9) = ((Nat.succ (Nat.succ 0)) * n1)) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = ((Nat.succ (Nat.succ 0)) * n1))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) * n14))) + n10)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n1)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n1) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n1) * n14))) + n11)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n9)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)))))))) ∧ (((n11 * n12) * n3) = n10))))))))))) → ((((∃ n9 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n2)) + n9) = n2)) → (n4 = 0)) ∧ ((∃ n9 : Nat, ((n2 + n9) = ((Nat.succ (Nat.succ 0)) * n2))) → (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((n2 + n9) = ((Nat.succ (Nat.succ 0)) * n2)) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = ((Nat.succ (Nat.succ 0)) * n2))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n2)) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n2)) * n14))) + n10)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n2)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n2) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n2) * n14))) + n11)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n9)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)))))))) ∧ (((n11 * n12) * n4) = n10))))))))))) → ((((∃ n9 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * (Nat.succ n1))) + n9) = (Nat.succ n1))) → (n5 = 0)) ∧ ((∃ n9 : Nat, (((Nat.succ n1) + n9) = ((Nat.succ (Nat.succ 0)) * (Nat.succ n1)))) → (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, ((((Nat.succ n1) + n9) = ((Nat.succ (Nat.succ 0)) * (Nat.succ n1))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = ((Nat.succ (Nat.succ 0)) * (Nat.succ n1)))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * (Nat.succ n1))) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * (Nat.succ n1))) * n14))) + n10)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ n1))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n14))) + n11)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n9)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)))))))) ∧ (((n11 * n12) * n5) = n10))))))))))) → ((((∃ n9 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * (Nat.succ n2))) + n9) = (Nat.succ n2))) → (n6 = 0)) ∧ ((∃ n9 : Nat, (((Nat.succ n2) + n9) = ((Nat.succ (Nat.succ 0)) * (Nat.succ n2)))) → (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, ((((Nat.succ n2) + n9) = ((Nat.succ (Nat.succ 0)) * (Nat.succ n2))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = ((Nat.succ (Nat.succ 0)) * (Nat.succ n2)))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * (Nat.succ n2))) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * (Nat.succ n2))) * n14))) + n10)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ n2))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n14))) + n11)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n9)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)))))))) ∧ (((n11 * n12) * n6) = n10))))))))))) → ((((Nat.succ n1) * n7) = n3) → ((((Nat.succ n2) * n8) = n4) → ((((((Nat.succ (Nat.succ 0)) * n1) * (n3 * n6)) + ((((Nat.succ (Nat.succ 0)) * (Nat.succ n0)) * (Nat.succ (Nat.succ n0))) * (n7 * n8))) + ((Nat.succ n0) * (n5 * n4))) = ((((Nat.succ (Nat.succ 0)) * (Nat.succ n1)) * (n5 * n4)) + ((Nat.succ n0) * (n3 * n6)))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (((((Nat.succ n0) * n1) + ((Nat.succ n0) * n1)) * (Nat.succ (Nat.succ n0))) = ((((Nat.succ (Nat.succ 0)) * (Nat.succ n0)) * (Nat.succ (Nat.succ n0))) * n1)))))) :=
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
