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
z
s 82
+ 83 2
v n11
* 83 85
s 86
= 84 87
imp 88 10
all 89
imp 90 10
v n12
* 2 87
+ 93 82
= 92 94
imp 95 10
all 96
imp 97 10
imp 98 10
imp 91 99
imp 100 10
v n9
* 83 102
s 103
= 84 104
imp 105 10
all 106
imp 107 10
v n10
* 2 104
+ 110 82
= 109 111
imp 112 10
all 113
imp 114 10
imp 115 10
imp 108 116
imp 117 10
+ 5 2
s 40
* 120 85
s 121
= 119 122
imp 123 10
all 124
imp 125 10
* 2 122
+ 127 4
= 92 128
imp 129 10
all 130
imp 131 10
imp 132 10
imp 126 133
imp 134 10
* 120 102
s 136
= 3 137
imp 138 10
all 139
imp 140 10
* 2 137
+ 142 0
= 109 143
imp 144 10
all 145
imp 146 10
imp 147 10
imp 141 148
imp 149 10
= 3 85
imp 151 10
all 152
imp 153 10
v n14
* 1 155
s 156
= 25 157
imp 158 10
all 159
imp 160 10
v n15
* 2 157
+ 163 14
= 162 164
imp 165 10
all 166
imp 167 10
imp 168 10
imp 161 169
imp 170 10
* 1 92
s 172
= 32 173
imp 174 10
all 175
imp 176 10
v n13
* 2 173
+ 179 6
= 178 180
imp 181 10
all 182
imp 183 10
imp 184 10
imp 177 185
imp 186 10
* 85 0
+ 6 188
s 189
+ 190 2
s 5
* 192 162
s 193
= 191 194
imp 195 10
all 196
imp 197 10
v n16
* 2 194
+ 200 189
= 199 201
imp 202 10
all 203
imp 204 10
imp 205 10
imp 198 206
imp 207 10
* 109 14
+ 6 209
s 210
+ 211 2
* 192 178
s 213
= 212 214
imp 215 10
all 216
imp 217 10
* 2 214
+ 219 210
= 155 220
imp 221 10
all 222
imp 223 10
imp 224 10
imp 218 225
imp 226 10
imp 227 10
imp 208 228
imp 229 10
imp 230 10
all 231
imp 232 10
imp 187 233
imp 171 234
imp 154 235
all 236
all 237
all 238
= 4 82
v n5
= 241 26
imp 240 242
= 84 241
imp 244 10
all 245
imp 246 10
s 26
+ 248 2
= 249 241
imp 250 10
all 251
imp 252 10
* 241 2
+ 254 26
= 255 33
imp 256 10
all 257
imp 258 10
imp 259 10
imp 253 260
imp 261 10
imp 247 262
imp 263 10
imp 243 264
imp 265 10
= 6 0
imp 240 267
= 25 241
imp 269 10
all 270
imp 271 10
+ 254 14
= 273 4
imp 274 10
all 275
imp 276 10
imp 277 10
imp 272 278
imp 279 10
imp 247 280
imp 281 10
imp 268 282
imp 283 10
= 2 14
imp 240 285
= 32 241
imp 287 10
all 288
imp 289 10
+ 254 6
= 291 0
imp 292 10
all 293
imp 294 10
imp 295 10
imp 290 296
imp 297 10
imp 247 298
imp 299 10
imp 286 300
imp 301 10
= 6 2
imp 302 303
imp 284 304
imp 266 305
imp 239 306
imp 150 307
imp 135 308
imp 118 309
imp 101 310
all 311
all 312
all 313
all 314
all 315
all 316
all 317
all 318
all 319
all 320
all 321
all 322
imp 323 10
imp 81 324
imp 325 10"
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
= 59 0
bot
imp 88 89
all 90
imp 91 89
all 92
= 8 5
imp 94 89
all 95
imp 96 89
all 97
= 2 5
imp 99 89
all 100
imp 101 89
all 102
= 8 6
imp 104 89
all 105
imp 106 89
all 107
= 5 1
= 25 5
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 1
= 118 17
imp 119 89
all 120
imp 121 89
= 118 5
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
v n4
+ 132 1
= 133 117
imp 134 89
all 135
imp 136 89
+ 132 17
+ 138 1
+ 117 5
= 139 140
imp 141 89
all 142
imp 143 89
imp 113 144
imp 137 145
all 146
all 147
all 148
all 149
* 132 17
+ 151 1
* 117 5
= 152 153
imp 154 89
all 155
imp 156 89
imp 113 157
imp 137 158
all 159
all 160
all 161
all 162
+ 140 1
= 164 18
imp 165 89
all 166
imp 167 89
imp 168 122
all 169
all 170
all 171
s 17
+ 173 1
= 174 6
imp 175 89
all 176
imp 177 89
imp 113 178
all 179
all 180
= 7 5
imp 182 89
all 183
imp 184 89
imp 185 89
all 186
= 174 5
imp 188 89
all 189
imp 190 89
imp 109 89
imp 191 192
all 193
all 194
= 1 0
imp 196 89
s 1
= 5 198
imp 199 89
all 200
imp 201 89
imp 197 202
all 203
imp 113 89
= 8 17
imp 206 89
all 207
imp 208 89
imp 205 209
all 210
all 211
imp 192 191
imp 113 213
all 214
all 215
imp 209 109
imp 113 217
all 218
all 219
+ 51 1
= 221 6
imp 222 89
all 223
imp 224 89
all 225
= 221 17
imp 227 89
all 228
imp 229 89
= 221 5
imp 231 89
all 232
imp 233 89
= 221 69
imp 235 89
all 236
imp 237 89
imp 234 238
imp 230 239
all 240
all 241
* 117 1
= 243 17
imp 244 89
all 245
imp 246 89
= 243 69
imp 248 89
all 249
imp 250 89
imp 247 251
all 252
all 253
all 254
imp 178 113
all 256
all 257
= 25 69
imp 259 89
all 260
imp 261 89
imp 234 262
all 263
all 264
= 8 117
imp 266 89
all 267
imp 268 89
= 59 17
imp 270 89
all 271
imp 272 89
imp 269 273
imp 234 274
all 275
imp 126 89
imp 276 277
imp 278 89
imp 279 89
imp 234 280
imp 281 89
imp 282 89
all 283
imp 284 89
all 285
all 286
s 117
= 7 288
imp 289 89
all 290
imp 291 89
* 288 1
+ 293 5
= 294 17
imp 295 89
all 296
imp 297 89
imp 298 89
imp 292 299
imp 300 89
imp 301 89
all 302
imp 303 89
all 304
all 305
* 173 117
s 307
= 7 308
imp 309 89
all 310
imp 311 89
* 308 1
+ 313 5
= 314 132
imp 315 89
all 316
imp 317 89
imp 318 89
imp 312 319
imp 320 89
* 1 308
+ 322 5
= 132 323
imp 324 89
all 325
imp 326 89
imp 327 89
imp 312 328
imp 329 89
imp 321 330
all 331
all 332
all 333
all 334
imp 330 89
all 336
imp 337 89
all 338
all 339
all 340
imp 234 202
all 342
* 5 5
* 5 344
s 345
= 58 346
imp 347 89
all 348
imp 349 89
imp 234 350
all 351
* 117 17
* 353 59
* 153 70
= 354 355
all 356
all 357
all 358
all 359
= 221 132
imp 361 89
all 362
imp 363 89
= 8 132
imp 365 89
all 366
imp 367 89
v n5
= 59 369
imp 370 89
all 371
imp 372 89
imp 368 373
imp 234 374
all 375
= 25 117
imp 377 89
all 378
imp 379 89
= 7 17
imp 381 89
all 382
imp 383 89
* 173 369
s 385
* 386 5
* 288 369
s 388
* 389 1
s 390
= 387 391
imp 392 89
all 393
imp 394 89
imp 395 89
all 396
imp 397 89
imp 384 398
imp 380 399
imp 376 400
imp 364 401
all 402
all 403
all 404
all 405
s 70
* 5 407
+ 408 1
* 17 409
s 410
s 69
* 412 407
= 411 413
all 414
all 415
all 416
= 59 117
imp 418 89
all 419
imp 420 89
imp 209 421
imp 234 422
all 423
= 7 117
imp 425 89
all 426
imp 427 89
* 6 132
s 429
* 430 1
* 288 132
s 432
* 433 17
s 434
= 431 435
imp 436 89
all 437
imp 438 89
imp 428 439
all 440
imp 441 89
all 442
imp 443 89
imp 424 444
imp 230 445
all 446
all 447
s 293
+ 353 5
* 449 450
+ 17 451
* 1 450
+ 453 17
* 454 288
+ 455 5
= 452 456
all 457
all 458
all 459
all 460
= 174 433
imp 462 89
all 463
imp 464 89
* 1 433
+ 466 17
= 369 467
imp 468 89
all 469
imp 470 89
imp 471 89
imp 465 472
imp 473 89
* 433 1
= 475 5
imp 476 89
all 477
imp 478 89
+ 369 5
= 480 467
imp 481 89
all 482
imp 483 89
imp 484 89
imp 465 485
imp 486 89
imp 479 487
imp 474 488
all 489
all 490
all 491
all 492
all 493
= 221 117
imp 495 89
all 496
imp 497 89
= 59 132
imp 499 89
all 500
imp 501 89
imp 269 502
imp 234 503
all 504
= 5 467
imp 506 89
all 507
imp 508 89
imp 509 89
imp 465 510
imp 511 89
= 174 369
imp 513 89
all 514
imp 515 89
v n6
* 173 517
s 518
= 7 519
imp 520 89
all 521
imp 522 89
v n7
* 1 519
+ 525 5
= 524 526
imp 527 89
all 528
imp 529 89
imp 530 89
imp 523 531
imp 532 89
= 117 526
imp 534 89
all 535
imp 536 89
imp 537 89
imp 523 538
imp 539 89
imp 533 540
imp 516 541
all 542
all 543
imp 544 89
imp 512 545
imp 546 89
imp 547 89
all 548
imp 549 89
imp 269 550
imp 505 551
imp 498 552
all 553
all 554
all 555
all 556
imp 330 368
all 558
all 559
all 560
all 561
imp 205 384
all 563
all 564
s 132
+ 566 1
s 369
= 567 568
imp 569 89
all 570
imp 571 89
* 566 5
+ 573 117
= 574 369
* 566 1
+ 576 17
= 577 369
imp 578 209
imp 575 579
imp 572 580
all 581
all 582
all 583
all 584
all 585
all 586
= 174 288
imp 588 89
all 589
imp 590 89
+ 293 17
= 592 132
imp 593 89
all 594
imp 595 89
imp 596 89
imp 591 597
imp 598 89
= 294 132
imp 600 89
all 601
imp 602 89
imp 603 89
imp 292 604
imp 605 89
imp 606 109
imp 599 607
all 608
all 609
all 610
all 611
imp 330 321
all 613
all 614
all 615
all 616
= 7 433
imp 618 89
all 619
imp 620 89
+ 466 5
= 369 622
imp 623 89
all 624
imp 625 89
imp 626 89
imp 621 627
imp 628 89
imp 629 109
imp 474 630
all 631
all 632
all 633
all 634
all 635
= 133 5
imp 637 89
all 638
imp 639 89
* 173 132
s 641
= 7 642
imp 643 89
all 644
imp 645 89
* 1 642
+ 647 5
= 117 648
imp 649 89
all 650
imp 651 89
imp 652 89
imp 646 653
imp 654 89
imp 533 655
imp 516 656
all 657
all 658
imp 659 89
all 660
imp 661 89
imp 640 662
imp 276 663
imp 234 664
all 665
all 666
all 667
all 668
+ 288 1
s 573
= 670 671
imp 672 89
all 673
imp 674 89
* 1 671
+ 676 117
= 17 677
imp 678 89
all 679
imp 680 89
imp 681 89
imp 675 682
imp 683 89
= 174 517
imp 685 89
all 686
imp 687 89
* 173 524
s 689
= 7 690
imp 691 89
all 692
imp 693 89
v n8
* 1 690
+ 696 5
= 695 697
imp 698 89
all 699
imp 700 89
imp 701 89
imp 694 702
imp 703 89
imp 704 330
imp 688 705
all 706
all 707
imp 708 89
imp 684 709
imp 710 89
imp 711 89
all 712
imp 713 89
imp 714 89
all 715
imp 716 89
all 717
all 718
all 719
all 720
= 70 5
imp 722 89
all 723
imp 724 89
imp 197 113
imp 725 726
all 727
all 728
= 8 0
imp 730 89
all 731
imp 732 89
imp 733 196
all 734
= 243 18
imp 736 89
all 737
imp 738 89
= 243 5
imp 740 89
all 741
imp 742 89
imp 739 743
imp 247 744
all 745
all 746
all 747
imp 739 247
imp 743 749
all 750
all 751
all 752
+ 17 153
+ 0 243
= 754 755
imp 756 89
all 757
imp 758 89
imp 759 89
all 760
imp 761 89
imp 762 725
all 763
all 764
+ 17 132
* 369 5
+ 766 767
+ 17 117
* 369 1
+ 769 770
= 768 771
imp 772 89
all 773
imp 774 89
imp 775 89
all 776
imp 777 89
+ 132 767
+ 117 770
= 779 780
imp 781 89
all 782
imp 783 89
imp 784 89
all 785
imp 786 89
imp 778 787
all 788
all 789
all 790
all 791
* 132 5
+ 117 793
* 132 1
+ 17 795
= 794 796
imp 797 89
all 798
imp 799 89
imp 800 89
all 801
imp 802 89
+ 17 793
+ 117 795
= 804 805
imp 806 89
all 807
imp 808 89
imp 809 89
all 810
imp 811 89
imp 803 812
all 813
all 814
all 815
imp 787 778
all 817
all 818
all 819
all 820
imp 725 762
all 822
all 823
+ 117 17
+ 825 795
= 794 826
imp 827 89
all 828
imp 829 89
imp 830 89
all 831
imp 832 89
imp 833 743
imp 743 833
imp 835 89
imp 834 836
imp 837 89
all 838
all 839
all 840
+ 769 1
= 842 5
imp 843 89
all 844
imp 845 89
imp 191 846
imp 803 847
all 848
all 849
all 850
+ 5 117
= 174 852
imp 853 89
all 854
imp 855 89
imp 856 113
imp 803 857
all 858
all 859
all 860
= 174 117
imp 862 89
all 863
imp 864 89
imp 428 109
imp 865 866
imp 803 867
all 868
all 869
all 870
+ 117 767
+ 17 770
= 872 873
imp 874 89
all 875
imp 876 89
imp 877 89
all 878
imp 879 89
= 779 873
imp 881 89
all 882
imp 883 89
imp 884 89
all 885
imp 886 89
imp 880 887
imp 787 888
all 889
all 890
all 891
all 892
+ 69 1
= 894 117
imp 895 89
imp 428 896
imp 897 89
imp 898 89
all 899
imp 900 89
imp 901 89
all 902
imp 903 89
imp 234 904
all 905
all 906
= 17 0
= 5 0
imp 908 909
= 7 132
imp 911 89
all 912
imp 913 89
+ 353 1
= 915 132
imp 916 89
imp 914 917
imp 918 89
imp 919 89
all 920
imp 921 89
imp 498 922
imp 923 89
imp 910 924
imp 925 89
imp 898 926
all 927
all 928
all 929
all 930
imp 909 196
imp 230 901
imp 933 89
imp 932 934
imp 935 89
imp 936 89
all 937
imp 938 89
all 939
all 940
= 670 369
imp 942 89
all 943
imp 944 89
* 132 117
+ 946 17
= 947 369
imp 948 89
imp 945 949
imp 950 89
= 7 369
imp 952 89
all 953
imp 954 89
+ 793 1
= 956 369
imp 957 89
imp 955 958
imp 959 89
= 117 5
= 17 1
imp 962 89
imp 961 963
imp 964 89
imp 960 965
imp 951 966
all 967
all 968
all 969
all 970
all 971
all 972
= 1 117
imp 908 974
+ 243 5
= 976 132
imp 977 89
all 978
imp 979 89
imp 980 89
imp 428 981
imp 982 89
imp 498 983
imp 984 89
imp 975 985
imp 986 89
imp 987 898
imp 926 988
imp 498 989
all 990
all 991
all 992
all 993
imp 987 895
imp 926 995
all 996
all 997
all 998
all 999
= 1 17
imp 909 1001
+ 70 5
= 1003 117
imp 1004 89
all 1005
imp 1006 89
imp 1007 89
imp 384 1008
imp 1009 89
imp 230 1010
imp 1011 89
imp 1002 1012
imp 1013 89
+ 132 243
= 754 1015
imp 1016 89
all 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
imp 1014 1022
all 1023
all 1024
all 1025
+ 17 243
= 754 1027
imp 1028 89
all 1029
imp 1030 89
imp 1031 89
all 1032
imp 1033 89
all 1034
all 1035
* 0 5
+ 117 1037
+ 17 48
= 1038 1039
imp 1040 89
all 1041
imp 1042 89
imp 1043 89
all 1044
imp 1045 89
imp 1046 109
imp 109 1046
imp 1048 89
imp 1047 1049
imp 1050 89
all 1051
all 1052
= 132 0
= 5 117
imp 1054 1055
= 221 369
imp 1057 89
all 1058
imp 1059 89
+ 770 17
= 1061 132
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
imp 516 1066
imp 1067 89
imp 1060 1068
imp 1069 89
imp 1056 1070
imp 1071 89
imp 1054 1001
+ 770 5
= 1074 117
imp 1075 89
all 1076
imp 1077 89
imp 1078 89
imp 955 1079
imp 1080 89
imp 1060 1081
imp 1082 89
imp 1073 1083
imp 1084 89
* 517 5
+ 369 1086
* 517 1
+ 132 1088
= 1087 1089
imp 1090 89
all 1091
imp 1092 89
imp 1093 89
all 1094
imp 1095 89
imp 1096 109
imp 109 1096
imp 1098 89
imp 1097 1099
imp 1100 89
imp 1085 1101
imp 1072 1102
all 1103
all 1104
all 1105
all 1106
all 1107
+ 138 767
+ 825 770
= 1109 1110
imp 1111 89
all 1112
imp 1113 89
imp 1114 89
all 1115
imp 1116 89
imp 787 1117
all 1118
all 1119
all 1120
all 1121
+ 117 1086
+ 17 1088
= 1123 1124
imp 1125 89
all 1126
imp 1127 89
imp 1128 89
all 1129
imp 1130 89
+ 369 117
+ 1132 1086
+ 138 1088
= 1133 1134
imp 1135 89
all 1136
imp 1137 89
imp 1138 89
all 1139
imp 1140 89
imp 1131 1141
imp 1096 1142
all 1143
all 1144
all 1145
all 1146
all 1147
+ 151 767
+ 353 770
= 1149 1150
imp 1151 89
all 1152
imp 1153 89
imp 1154 89
all 1155
imp 1156 89
imp 787 1157
all 1158
all 1159
all 1160
all 1161
* 17 132
+ 1163 767
* 17 117
+ 1165 770
= 1164 1166
imp 1167 89
all 1168
imp 1169 89
imp 1170 89
all 1171
imp 1172 89
imp 787 1173
all 1174
all 1175
all 1176
all 1177
* 369 117
+ 1179 1086
+ 151 1088
= 1180 1181
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
all 1186
imp 1187 89
imp 1131 1188
imp 1096 1189
all 1190
all 1191
all 1192
all 1193
all 1194
v n9
* 51 1196
s 1197
= 221 1198
imp 1199 89
all 1200
imp 1201 89
v n10
* 1 1198
+ 1204 0
= 1203 1205
imp 1206 89
all 1207
imp 1208 89
imp 1209 89
imp 1202 1210
imp 1211 89
* 51 524
s 1213
= 221 1214
imp 1215 89
all 1216
imp 1217 89
* 1 1214
+ 1219 0
= 695 1220
imp 1221 89
all 1222
imp 1223 89
imp 1224 89
imp 1218 1225
imp 1226 89
s 517
* 1228 1196
s 1229
= 174 1230
imp 1231 89
all 1232
imp 1233 89
* 1 1230
+ 1235 17
= 1203 1236
imp 1237 89
all 1238
imp 1239 89
imp 1240 89
imp 1234 1241
imp 1242 89
* 1228 524
s 1244
= 7 1245
imp 1246 89
all 1247
imp 1248 89
* 1 1245
+ 1250 5
= 695 1251
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
imp 1249 1256
imp 1257 89
= 670 1196
imp 1259 89
all 1260
imp 1261 89
v n12
* 288 1263
s 1264
= 174 1265
imp 1266 89
all 1267
imp 1268 89
v n13
* 1 1265
+ 1271 17
= 1270 1272
imp 1273 89
all 1274
imp 1275 89
imp 1276 89
imp 1269 1277
imp 1278 89
* 288 1203
s 1280
= 7 1281
imp 1282 89
all 1283
imp 1284 89
v n11
* 1 1281
+ 1287 5
= 1286 1288
imp 1289 89
all 1290
imp 1291 89
imp 1292 89
imp 1285 1293
imp 1294 89
* 1196 117
+ 5 1296
s 1297
+ 1298 1
s 566
* 1300 1270
s 1301
= 1299 1302
imp 1303 89
all 1304
imp 1305 89
v n14
* 1 1302
+ 1308 1297
= 1307 1309
imp 1310 89
all 1311
imp 1312 89
imp 1313 89
imp 1306 1314
imp 1315 89
* 695 17
+ 5 1317
s 1318
+ 1319 1
* 1300 1286
s 1321
= 1320 1322
imp 1323 89
all 1324
imp 1325 89
* 1 1322
+ 1327 1318
= 1263 1328
imp 1329 89
all 1330
imp 1331 89
imp 1332 89
imp 1326 1333
imp 1334 89
imp 1335 89
imp 1316 1336
imp 1337 89
imp 1338 89
all 1339
imp 1340 89
imp 1295 1341
imp 1279 1342
imp 1262 1343
all 1344
all 1345
all 1346
+ 517 793
+ 369 795
= 1348 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
all 1354
imp 1355 89
imp 1356 803
imp 1347 1357
imp 1258 1358
imp 1243 1359
imp 1227 1360
imp 1212 1361
all 1362
all 1363
all 1364
all 1365
all 1366
all 1367
all 1368
all 1369
all 1370
all 1371
* 51 1286
s 1373
= 221 1374
imp 1375 89
all 1376
imp 1377 89
* 1 1374
+ 1379 0
= 1263 1380
imp 1381 89
all 1382
imp 1383 89
imp 1384 89
imp 1378 1385
imp 1386 89
s 695
* 1388 1286
s 1389
= 567 1390
imp 1391 89
all 1392
imp 1393 89
* 1 1390
+ 1395 132
= 1263 1396
imp 1397 89
all 1398
imp 1399 89
imp 1400 89
imp 1394 1401
imp 1402 89
* 1388 1196
s 1404
= 670 1405
imp 1406 89
all 1407
imp 1408 89
* 1 1405
+ 1410 117
= 1203 1411
imp 1412 89
all 1413
imp 1414 89
imp 1415 89
imp 1409 1416
imp 1417 89
= 670 1286
imp 1419 89
all 1420
imp 1421 89
* 288 1307
s 1423
= 174 1424
imp 1425 89
all 1426
imp 1427 89
v n15
* 1 1424
+ 1430 17
= 1429 1431
imp 1432 89
all 1433
imp 1434 89
imp 1435 89
imp 1428 1436
imp 1437 89
= 7 1265
imp 1439 89
all 1440
imp 1441 89
+ 1271 5
= 1270 1443
imp 1444 89
all 1445
imp 1446 89
imp 1447 89
imp 1442 1448
imp 1449 89
* 1286 117
+ 5 1451
s 1452
+ 1453 1
* 1300 1429
s 1455
= 1454 1456
imp 1457 89
all 1458
imp 1459 89
v n16
* 1 1456
+ 1462 1452
= 1461 1463
imp 1464 89
all 1465
imp 1466 89
imp 1467 89
imp 1460 1468
imp 1469 89
* 1203 17
+ 5 1471
s 1472
+ 1473 1
= 1474 1302
imp 1475 89
all 1476
imp 1477 89
+ 1308 1472
= 1307 1479
imp 1480 89
all 1481
imp 1482 89
imp 1483 89
imp 1478 1484
imp 1485 89
imp 1486 89
imp 1470 1487
imp 1488 89
imp 1489 89
all 1490
imp 1491 89
imp 1450 1492
imp 1438 1493
imp 1422 1494
all 1495
all 1496
all 1497
= 369 517
imp 1054 1499
+ 1228 1
= 1501 369
imp 1502 89
all 1503
imp 1504 89
+ 770 517
= 1506 524
imp 1507 89
all 1508
imp 1509 89
imp 1510 89
imp 1505 1511
imp 1512 89
imp 1060 1513
imp 1514 89
imp 1500 1515
imp 1516 89
imp 1085 109
imp 1072 1518
imp 1517 1519
imp 1498 1520
imp 1418 1521
imp 1403 1522
imp 1212 1523
imp 1387 1524
all 1525
all 1526
all 1527
all 1528
all 1529
all 1530
all 1531
all 1532
all 1533
all 1534
all 1535
all 1536
hyp
mp 721 1538 1538
mp 1537 1539 1538
intro 1540
intro 1541
= 369 0
= 17 132
imp 1543 1544
= 221 517
imp 1546 89
all 1547
imp 1548 89
= 670 517
imp 1550 89
all 1551
imp 1552 89
+ 1088 117
= 1554 369
imp 1555 89
all 1556
imp 1557 89
imp 1558 89
imp 1553 1559
imp 1560 89
imp 1549 1561
imp 1562 89
imp 1545 1563
imp 1564 89
imp 1543 974
= 7 517
imp 1567 89
all 1568
imp 1569 89
+ 1088 5
= 1571 132
imp 1572 89
all 1573
imp 1574 89
imp 1575 89
imp 1570 1576
imp 1577 89
imp 1549 1578
imp 1579 89
imp 1566 1580
imp 1581 89
* 524 5
+ 517 1583
* 524 1
+ 369 1585
= 1584 1586
imp 1587 89
all 1588
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
imp 1593 962
imp 962 1593
imp 1595 89
imp 1594 1596
imp 1597 89
imp 1582 1598
imp 1565 1599
= 517 0
= 5 369
imp 1601 1602
= 221 524
imp 1604 89
all 1605
imp 1606 89
= 174 524
imp 1608 89
all 1609
imp 1610 89
+ 1585 17
= 1612 517
imp 1613 89
all 1614
imp 1615 89
imp 1616 89
imp 1611 1617
imp 1618 89
imp 1607 1619
imp 1620 89
imp 1603 1621
imp 1622 89
= 1 132
imp 1601 1624
= 7 524
imp 1626 89
all 1627
imp 1628 89
+ 1585 5
= 1630 369
imp 1631 89
all 1632
imp 1633 89
imp 1634 89
imp 1629 1635
imp 1636 89
imp 1607 1637
imp 1638 89
imp 1625 1639
imp 1640 89
* 695 5
+ 524 1642
* 695 1
+ 517 1644
= 1643 1645
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
imp 1652 109
imp 109 1652
imp 1654 89
imp 1653 1655
imp 1656 89
imp 1641 1657
imp 1623 1658
all 1659
= 524 0
= 5 517
imp 1661 1662
= 221 695
imp 1664 89
all 1665
imp 1666 89
= 174 695
imp 1668 89
all 1669
imp 1670 89
+ 1644 17
= 1672 524
imp 1673 89
all 1674
imp 1675 89
imp 1676 89
imp 1671 1677
imp 1678 89
imp 1667 1679
imp 1680 89
imp 1663 1681
imp 1682 89
imp 1661 1001
= 7 695
imp 1685 89
all 1686
imp 1687 89
+ 1644 5
= 1689 117
imp 1690 89
all 1691
imp 1692 89
imp 1693 89
imp 1688 1694
imp 1695 89
imp 1667 1696
imp 1697 89
imp 1684 1698
imp 1699 89
* 1196 5
+ 695 1701
* 1196 1
+ 132 1703
= 1702 1704
imp 1705 89
all 1706
imp 1707 89
imp 1708 89
all 1709
imp 1710 89
imp 1711 109
imp 109 1711
imp 1713 89
imp 1712 1714
imp 1715 89
imp 1700 1716
imp 1683 1717
all 1718
all 1719
= 695 0
imp 1721 1055
= 221 1196
imp 1723 89
all 1724
imp 1725 89
= 174 1196
imp 1727 89
all 1728
imp 1729 89
+ 1703 17
= 1731 132
imp 1732 89
all 1733
imp 1734 89
imp 1735 89
imp 1730 1736
imp 1737 89
imp 1726 1738
imp 1739 89
imp 1722 1740
imp 1741 89
imp 1721 1001
= 7 1196
imp 1744 89
all 1745
imp 1746 89
+ 1703 5
= 1748 117
imp 1749 89
all 1750
imp 1751 89
imp 1752 89
imp 1747 1753
imp 1754 89
imp 1726 1755
imp 1756 89
imp 1743 1757
imp 1758 89
* 1203 5
+ 369 1760
* 1203 1
+ 132 1762
= 1761 1763
imp 1764 89
all 1765
imp 1766 89
imp 1767 89
all 1768
imp 1769 89
imp 1770 109
imp 109 1770
imp 1772 89
imp 1771 1773
imp 1774 89
imp 1759 1775
imp 1742 1776
all 1777
all 1778
all 1779
spec 1107 132 1538
spec 1780 117 1781
spec 1720 17 1782
spec 1660 5 1783
spec 1600 1 1784
mp 1072 1785 1538
mp 1085 1786 1538
mp 1097 1538 1538
intro 1788
intro 1789
mp 1100 1787 1790
intro 1791
dne 1792
+ 695 1086
+ 524 1088
= 1794 1795
imp 1796 89
all 1797
imp 1798 89
imp 1799 89
all 1800
imp 1801 89
* 51 1263
s 1803
= 221 1804
imp 1805 89
all 1806
imp 1807 89
* 1 1804
+ 1809 0
= 1270 1810
imp 1811 89
all 1812
imp 1813 89
imp 1814 89
imp 1808 1815
imp 1816 89
* 51 1203
s 1818
= 221 1819
imp 1820 89
all 1821
imp 1822 89
* 1 1819
+ 1824 0
= 1286 1825
imp 1826 89
all 1827
imp 1828 89
imp 1829 89
imp 1823 1830
imp 1831 89
+ 568 1
s 1196
* 1834 1263
s 1835
= 1833 1836
imp 1837 89
all 1838
imp 1839 89
* 1 1836
+ 1841 369
= 1270 1842
imp 1843 89
all 1844
imp 1845 89
imp 1846 89
imp 1840 1847
imp 1848 89
* 1834 1203
s 1850
= 7 1851
imp 1852 89
all 1853
imp 1854 89
* 1 1851
+ 1856 5
= 1286 1857
imp 1858 89
all 1859
imp 1860 89
imp 1861 89
imp 1855 1862
imp 1863 89
= 670 1263
imp 1865 89
all 1866
imp 1867 89
* 288 1429
s 1869
= 174 1870
imp 1871 89
all 1872
imp 1873 89
* 1 1870
+ 1875 17
= 1461 1876
imp 1877 89
all 1878
imp 1879 89
imp 1880 89
imp 1874 1881
imp 1882 89
* 288 1270
s 1884
= 7 1885
imp 1886 89
all 1887
imp 1888 89
* 1 1885
+ 1890 5
= 1307 1891
imp 1892 89
all 1893
imp 1894 89
imp 1895 89
imp 1889 1896
imp 1897 89
* 1263 117
+ 5 1899
s 1900
+ 1901 1
* 1300 1461
s 1903
= 1902 1904
imp 1905 89
all 1906
imp 1907 89
v n17
* 1 1904
+ 1910 1900
= 1909 1911
imp 1912 89
all 1913
imp 1914 89
imp 1915 89
imp 1908 1916
imp 1917 89
* 1286 17
+ 5 1919
s 1920
+ 1921 1
* 1300 1307
s 1923
= 1922 1924
imp 1925 89
all 1926
imp 1927 89
* 1 1924
+ 1929 1920
= 1429 1930
imp 1931 89
all 1932
imp 1933 89
imp 1934 89
imp 1928 1935
imp 1936 89
imp 1937 89
imp 1918 1938
imp 1939 89
imp 1940 89
all 1941
imp 1942 89
imp 1898 1943
imp 1883 1944
imp 1868 1945
all 1946
all 1947
all 1948
+ 1196 1583
+ 695 1585
= 1950 1951
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
+ 17 1585
= 1584 1959
imp 1960 89
all 1961
imp 1962 89
imp 1963 89
all 1964
imp 1965 89
imp 1958 1966
imp 1949 1967
imp 1864 1968
imp 1849 1969
imp 1832 1970
imp 1817 1971
* 51 1270
s 1973
= 221 1974
imp 1975 89
all 1976
imp 1977 89
* 1 1974
+ 1979 0
= 1307 1980
imp 1981 89
all 1982
imp 1983 89
imp 1984 89
imp 1978 1985
imp 1986 89
s 1203
* 1988 1270
s 1989
= 174 1990
imp 1991 89
all 1992
imp 1993 89
* 1 1990
+ 1995 17
= 1307 1996
imp 1997 89
all 1998
imp 1999 89
imp 2000 89
imp 1994 2001
imp 2002 89
* 1988 1286
s 2004
= 7 2005
imp 2006 89
all 2007
imp 2008 89
* 1 2005
+ 2010 5
= 1263 2011
imp 2012 89
all 2013
imp 2014 89
imp 2015 89
imp 2009 2016
imp 2017 89
= 670 1270
imp 2019 89
all 2020
imp 2021 89
* 288 1461
s 2023
= 174 2024
imp 2025 89
all 2026
imp 2027 89
* 1 2024
+ 2029 17
= 1909 2030
imp 2031 89
all 2032
imp 2033 89
imp 2034 89
imp 2028 2035
imp 2036 89
= 7 1424
imp 2038 89
all 2039
imp 2040 89
+ 1430 5
= 1429 2042
imp 2043 89
all 2044
imp 2045 89
imp 2046 89
imp 2041 2047
imp 2048 89
* 1270 117
+ 5 2050
s 2051
+ 2052 1
* 1300 1909
s 2054
= 2053 2055
imp 2056 89
all 2057
imp 2058 89
v n18
* 1 2055
+ 2061 2051
= 2060 2062
imp 2063 89
all 2064
imp 2065 89
imp 2066 89
imp 2059 2067
imp 2068 89
* 1263 17
+ 5 2070
s 2071
+ 2072 1
= 2073 1456
imp 2074 89
all 2075
imp 2076 89
+ 1462 2071
= 1461 2078
imp 2079 89
all 2080
imp 2081 89
imp 2082 89
imp 2077 2083
imp 2084 89
imp 2085 89
imp 2069 2086
imp 2087 89
imp 2088 89
all 2089
imp 2090 89
imp 2049 2091
imp 2037 2092
imp 2022 2093
all 2094
all 2095
all 2096
+ 1203 1642
+ 1196 1644
= 2098 2099
imp 2100 89
all 2101
imp 2102 89
imp 2103 89
all 2104
imp 2105 89
+ 117 1642
+ 17 1644
= 2107 2108
imp 2109 89
all 2110
imp 2111 89
imp 2112 89
all 2113
imp 2114 89
imp 2106 2115
imp 2097 2116
imp 2018 2117
imp 2003 2118
imp 1387 2119
imp 1987 2120
all 2121
* 51 1307
s 2123
= 221 2124
imp 2125 89
all 2126
imp 2127 89
* 1 2124
+ 2129 0
= 1429 2130
imp 2131 89
all 2132
imp 2133 89
imp 2134 89
imp 2128 2135
imp 2136 89
s 1286
* 2138 1307
s 2139
= 174 2140
imp 2141 89
all 2142
imp 2143 89
* 1 2140
+ 2145 17
= 1429 2146
imp 2147 89
all 2148
imp 2149 89
imp 2150 89
imp 2144 2151
imp 2152 89
* 2138 1263
s 2154
= 7 2155
imp 2156 89
all 2157
imp 2158 89
* 1 2155
+ 2160 5
= 1270 2161
imp 2162 89
all 2163
imp 2164 89
imp 2165 89
imp 2159 2166
imp 2167 89
= 670 1307
imp 2169 89
all 2170
imp 2171 89
* 288 1909
s 2173
= 174 2174
imp 2175 89
all 2176
imp 2177 89
* 1 2174
+ 2179 17
= 2060 2180
imp 2181 89
all 2182
imp 2183 89
imp 2184 89
imp 2178 2185
imp 2186 89
= 7 1870
imp 2188 89
all 2189
imp 2190 89
+ 1875 5
= 1461 2192
imp 2193 89
all 2194
imp 2195 89
imp 2196 89
imp 2191 2197
imp 2198 89
* 1307 117
+ 5 2200
s 2201
+ 2202 1
* 1300 2060
s 2204
= 2203 2205
imp 2206 89
all 2207
imp 2208 89
v n19
* 1 2205
+ 2211 2201
= 2210 2212
imp 2213 89
all 2214
imp 2215 89
imp 2216 89
imp 2209 2217
imp 2218 89
* 1270 17
+ 5 2220
s 2221
+ 2222 1
= 2223 1904
imp 2224 89
all 2225
imp 2226 89
+ 1910 2221
= 1909 2228
imp 2229 89
all 2230
imp 2231 89
imp 2232 89
imp 2227 2233
imp 2234 89
imp 2235 89
imp 2219 2236
imp 2237 89
imp 2238 89
all 2239
imp 2240 89
imp 2199 2241
imp 2187 2242
imp 2172 2243
all 2244
all 2245
all 2246
+ 1286 793
+ 1203 795
= 2248 2249
imp 2250 89
all 2251
imp 2252 89
imp 2253 89
all 2254
imp 2255 89
imp 2256 803
imp 2247 2257
imp 2168 2258
imp 2153 2259
imp 1817 2260
imp 2137 2261
all 2262
all 2263
* 51 1429
s 2265
= 221 2266
imp 2267 89
all 2268
imp 2269 89
* 1 2266
+ 2271 0
= 1461 2272
imp 2273 89
all 2274
imp 2275 89
imp 2276 89
imp 2270 2277
imp 2278 89
s 1263
* 2280 1429
s 2281
= 174 2282
imp 2283 89
all 2284
imp 2285 89
* 1 2282
+ 2287 17
= 1461 2288
imp 2289 89
all 2290
imp 2291 89
imp 2292 89
imp 2286 2293
imp 2294 89
* 2280 1270
s 2296
= 7 2297
imp 2298 89
all 2299
imp 2300 89
* 1 2297
+ 2302 5
= 1307 2303
imp 2304 89
all 2305
imp 2306 89
imp 2307 89
imp 2301 2308
imp 2309 89
= 670 1429
imp 2311 89
all 2312
imp 2313 89
* 288 2060
s 2315
= 174 2316
imp 2317 89
all 2318
imp 2319 89
* 1 2316
+ 2321 17
= 2210 2322
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
imp 2320 2327
imp 2328 89
= 7 2024
imp 2330 89
all 2331
imp 2332 89
+ 2029 5
= 1909 2334
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
imp 2333 2339
imp 2340 89
* 1429 117
+ 5 2342
s 2343
+ 2344 1
* 1300 2210
s 2346
= 2345 2347
imp 2348 89
all 2349
imp 2350 89
v n20
* 1 2347
+ 2353 2343
= 2352 2354
imp 2355 89
all 2356
imp 2357 89
imp 2358 89
imp 2351 2359
imp 2360 89
= 1320 2055
imp 2362 89
all 2363
imp 2364 89
+ 2061 1318
= 2060 2366
imp 2367 89
all 2368
imp 2369 89
imp 2370 89
imp 2365 2371
imp 2372 89
imp 2373 89
imp 2361 2374
imp 2375 89
imp 2376 89
all 2377
imp 2378 89
imp 2341 2379
imp 2329 2380
imp 2314 2381
all 2382
all 2383
all 2384
+ 1263 793
= 2386 1349
imp 2387 89
all 2388
imp 2389 89
imp 2390 89
all 2391
imp 2392 89
imp 2393 803
imp 2385 2394
imp 2310 2395
imp 2295 2396
imp 1987 2397
imp 2279 2398
all 2399
all 2400
all 2401
* 51 1461
s 2403
= 221 2404
imp 2405 89
all 2406
imp 2407 89
* 1 2404
+ 2409 0
= 1909 2410
imp 2411 89
all 2412
imp 2413 89
imp 2414 89
imp 2408 2415
imp 2416 89
s 1270
* 2418 1461
s 2419
= 174 2420
imp 2421 89
all 2422
imp 2423 89
* 1 2420
+ 2425 17
= 1909 2426
imp 2427 89
all 2428
imp 2429 89
imp 2430 89
imp 2424 2431
imp 2432 89
* 2418 1307
s 2434
= 7 2435
imp 2436 89
all 2437
imp 2438 89
* 1 2435
+ 2440 5
= 1429 2441
imp 2442 89
all 2443
imp 2444 89
imp 2445 89
imp 2439 2446
imp 2447 89
= 670 1461
imp 2449 89
all 2450
imp 2451 89
* 288 2210
s 2453
= 174 2454
imp 2455 89
all 2456
imp 2457 89
* 1 2454
+ 2459 17
= 2352 2460
imp 2461 89
all 2462
imp 2463 89
imp 2464 89
imp 2458 2465
imp 2466 89
= 7 2174
imp 2468 89
all 2469
imp 2470 89
+ 2179 5
= 2060 2472
imp 2473 89
all 2474
imp 2475 89
imp 2476 89
imp 2471 2477
imp 2478 89
* 1300 2352
s 2480
= 1299 2481
imp 2482 89
all 2483
imp 2484 89
v n21
* 1 2481
+ 2487 1297
= 2486 2488
imp 2489 89
all 2490
imp 2491 89
imp 2492 89
imp 2485 2493
imp 2494 89
= 1320 2205
imp 2496 89
all 2497
imp 2498 89
+ 2211 1318
= 2210 2500
imp 2501 89
all 2502
imp 2503 89
imp 2504 89
imp 2499 2505
imp 2506 89
imp 2507 89
imp 2495 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
imp 2479 2513
imp 2467 2514
imp 2452 2515
all 2516
all 2517
all 2518
imp 2519 1357
imp 2448 2520
imp 2433 2521
imp 2137 2522
imp 2417 2523
all 2524
all 2525
all 2526
all 2527
* 51 1909
s 2529
= 221 2530
imp 2531 89
all 2532
imp 2533 89
* 1 2530
+ 2535 0
= 2060 2536
imp 2537 89
all 2538
imp 2539 89
imp 2540 89
imp 2534 2541
imp 2542 89
* 1228 1909
s 2544
= 174 2545
imp 2546 89
all 2547
imp 2548 89
* 1 2545
+ 2550 17
= 2060 2551
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
imp 2549 2556
imp 2557 89
* 1228 1429
s 2559
= 7 2560
imp 2561 89
all 2562
imp 2563 89
* 1 2560
+ 2565 5
= 1461 2566
imp 2567 89
all 2568
imp 2569 89
imp 2570 89
imp 2564 2571
imp 2572 89
* 288 2352
s 2574
= 174 2575
imp 2576 89
all 2577
imp 2578 89
* 1 2575
+ 2580 17
= 2486 2581
imp 2582 89
all 2583
imp 2584 89
imp 2585 89
imp 2579 2586
imp 2587 89
= 7 2316
imp 2589 89
all 2590
imp 2591 89
+ 2321 5
= 2210 2593
imp 2594 89
all 2595
imp 2596 89
imp 2597 89
imp 2592 2598
imp 2599 89
* 1300 2486
s 2601
= 1299 2602
imp 2603 89
all 2604
imp 2605 89
v n22
* 1 2602
+ 2608 1297
= 2607 2609
imp 2610 89
all 2611
imp 2612 89
imp 2613 89
imp 2606 2614
imp 2615 89
= 1320 2347
imp 2617 89
all 2618
imp 2619 89
+ 2353 1318
= 2352 2621
imp 2622 89
all 2623
imp 2624 89
imp 2625 89
imp 2620 2626
imp 2627 89
imp 2628 89
imp 2616 2629
imp 2630 89
imp 2631 89
all 2632
imp 2633 89
imp 2600 2634
imp 2588 2635
imp 1262 2636
all 2637
all 2638
all 2639
imp 2640 1357
imp 2573 2641
imp 2558 2642
imp 2279 2643
imp 2543 2644
all 2645
all 2646
all 2647
all 2648
all 2649
* 51 2060
s 2651
= 221 2652
imp 2653 89
all 2654
imp 2655 89
* 1 2652
+ 2657 0
= 2210 2658
imp 2659 89
all 2660
imp 2661 89
imp 2662 89
imp 2656 2663
imp 2664 89
= 1909 1220
imp 2666 89
all 2667
imp 2668 89
imp 2669 89
imp 1218 2670
imp 2671 89
* 1228 2060
s 2673
= 174 2674
imp 2675 89
all 2676
imp 2677 89
* 1 2674
+ 2679 17
= 2210 2680
imp 2681 89
all 2682
imp 2683 89
imp 2684 89
imp 2678 2685
imp 2686 89
= 1909 1251
imp 2688 89
all 2689
imp 2690 89
imp 2691 89
imp 1249 2692
imp 2693 89
* 288 2486
s 2695
= 174 2696
imp 2697 89
all 2698
imp 2699 89
* 1 2696
+ 2701 17
= 2607 2702
imp 2703 89
all 2704
imp 2705 89
imp 2706 89
imp 2700 2707
imp 2708 89
= 2352 1288
imp 2710 89
all 2711
imp 2712 89
imp 2713 89
imp 1285 2714
imp 2715 89
* 1300 2607
s 2717
= 1299 2718
imp 2719 89
all 2720
imp 2721 89
v n23
* 1 2718
+ 2724 1297
= 2723 2725
imp 2726 89
all 2727
imp 2728 89
imp 2729 89
imp 2722 2730
imp 2731 89
= 2486 1328
imp 2733 89
all 2734
imp 2735 89
imp 2736 89
imp 1326 2737
imp 2738 89
imp 2739 89
imp 2732 2740
imp 2741 89
imp 2742 89
all 2743
imp 2744 89
imp 2716 2745
imp 2709 2746
imp 1262 2747
all 2748
all 2749
all 2750
imp 2751 1357
imp 2694 2752
imp 2687 2753
imp 2672 2754
imp 2665 2755
all 2756
all 2757
all 2758
all 2759
all 2760
all 2761
* 51 2210
s 2763
= 221 2764
imp 2765 89
all 2766
imp 2767 89
* 1 2764
+ 2769 0
= 2352 2770
imp 2771 89
all 2772
imp 2773 89
imp 2774 89
imp 2768 2775
imp 2776 89
* 1228 2210
s 2778
= 174 2779
imp 2780 89
all 2781
imp 2782 89
* 1 2779
+ 2784 17
= 2352 2785
imp 2786 89
all 2787
imp 2788 89
imp 2789 89
imp 2783 2790
imp 2791 89
* 288 2607
s 2793
= 174 2794
imp 2795 89
all 2796
imp 2797 89
* 1 2794
+ 2799 17
= 2723 2800
imp 2801 89
all 2802
imp 2803 89
imp 2804 89
imp 2798 2805
imp 2806 89
* 1300 2723
s 2808
= 1299 2809
imp 2810 89
all 2811
imp 2812 89
v n24
* 1 2809
+ 2815 1297
= 2814 2816
imp 2817 89
all 2818
imp 2819 89
imp 2820 89
imp 2813 2821
imp 2822 89
imp 2823 1336
imp 2824 89
imp 2825 89
all 2826
imp 2827 89
imp 1295 2828
imp 2807 2829
imp 1262 2830
all 2831
all 2832
all 2833
imp 2834 1357
imp 1258 2835
imp 2792 2836
imp 1227 2837
imp 2777 2838
all 2839
all 2840
all 2841
all 2842
all 2843
all 2844
all 2845
= 2486 1205
imp 2847 89
all 2848
imp 2849 89
imp 2850 89
imp 1202 2851
imp 2852 89
= 2486 1236
imp 2854 89
all 2855
imp 2856 89
imp 2857 89
imp 1234 2858
imp 2859 89
= 2814 1272
imp 2861 89
all 2862
imp 2863 89
imp 2864 89
imp 1269 2865
imp 2866 89
v n25
= 2868 1309
imp 2869 89
all 2870
imp 2871 89
imp 2872 89
imp 1306 2873
imp 2874 89
imp 2875 1336
imp 2876 89
imp 2877 89
all 2878
imp 2879 89
imp 1295 2880
imp 2867 2881
imp 1262 2882
all 2883
all 2884
all 2885
imp 2886 1357
imp 1258 2887
imp 2860 2888
imp 1227 2889
imp 2853 2890
all 2891
all 2892
all 2893
all 2894
all 2895
all 2896
all 2897
all 2898
spec 1371 1286 1538
spec 2899 1203 2900
spec 2846 1196 2901
spec 2762 695 2902
spec 2650 524 2903
spec 2528 517 2904
spec 2402 369 2905
spec 2264 132 2906
spec 2122 117 2907
spec 1972 17 2908
mp 1387 2909 1538
mp 1212 2910 1538
mp 1403 2911 1538
mp 1418 2912 1538
mp 1498 2913 1538
+ 524 1086
+ 695 1088
= 2915 2916
imp 2917 89
all 2918
imp 2919 89
imp 2920 89
all 2921
imp 2922 89
+ 695 1583
= 2924 1959
imp 2925 89
all 2926
imp 2927 89
imp 2928 89
all 2929
imp 2930 89
+ 17 1583
= 2932 1951
imp 2933 89
all 2934
imp 2935 89
imp 2936 89
all 2937
imp 2938 89
imp 2931 2939
+ 17 1642
+ 117 1644
= 2941 2942
imp 2943 89
all 2944
imp 2945 89
imp 2946 89
all 2947
imp 2948 89
imp 2115 2949
all 2950
spec 815 132 1538
spec 2951 369 2952
spec 2940 517 2953
= 1 524
imp 1543 2955
= 1571 695
imp 2957 89
all 2958
imp 2959 89
imp 2960 89
imp 1570 2961
imp 2962 89
imp 1549 2963
imp 2964 89
imp 2956 2965
imp 2966 89
+ 1196 1585
= 2932 2968
imp 2969 89
all 2970
imp 2971 89
imp 2972 89
all 2973
imp 2974 89
imp 2967 2975
= 1 695
imp 909 2977
= 1003 1196
imp 2979 89
all 2980
imp 2981 89
imp 2982 89
imp 384 2983
imp 2984 89
imp 230 2985
imp 2986 89
imp 2978 2987
imp 2988 89
+ 1203 243
= 754 2990
imp 2991 89
all 2992
imp 2993 89
imp 2994 89
all 2995
imp 2996 89
imp 2989 2997
all 2998
spec 1025 517 1538
spec 2999 132 3000
spec 2976 369 3001
mp 1517 3002 1538
mp 2923 2954 3003
mp 1802 2914 3004
mp 1096 1793 3005
intro 3006
intro 3007
intro 3008
intro 3009
intro 3010
intro 3011
intro 3012
intro 3013
gen 3014
gen 3015
gen 3016
gen 3017
gen 3018
gen 3019
gen 3020
gen 3021
gen 3022
gen 3023
gen 3024
gen 3025
mp 1537 1542 3026
intro 3027
= 8 524
imp 3029 89
all 3030
imp 3031 89
+ 117 1583
= 3033 1959
imp 3034 89
all 3035
imp 3036 89
imp 3037 89
all 3038
imp 3039 89
imp 1295 3040
imp 1279 3041
all 3042
all 3043
imp 3032 3044
all 3045
s 524
* 3047 1203
s 3048
= 670 3049
imp 3050 89
all 3051
imp 3052 89
* 1 3049
+ 3054 117
= 1286 3055
imp 3056 89
all 3057
imp 3058 89
imp 3059 89
imp 3053 3060
imp 3061 89
* 3047 695
s 3063
= 7 3064
imp 3065 89
all 3066
imp 3067 89
* 1 3064
+ 3069 5
= 1196 3070
imp 3071 89
all 3072
imp 3073 89
imp 3074 89
imp 3068 3075
imp 3076 89
imp 3077 887
imp 3062 3078
= 174 1390
imp 3080 89
all 3081
imp 3082 89
+ 1395 17
= 1263 3084
imp 3085 89
all 3086
imp 3087 89
imp 3088 89
imp 3083 3089
imp 3090 89
= 7 1405
imp 3092 89
all 3093
imp 3094 89
+ 1410 5
= 1203 3096
imp 3097 89
all 3098
imp 3099 89
imp 3100 89
imp 3095 3101
imp 3102 89
imp 3103 1131
imp 3091 3104
all 3105
+ 517 1
= 3107 517
imp 3108 89
all 3109
imp 3110 89
spec 3045 369 1538
spec 97 369 1538
mp 3111 3112 3113
spec 3106 5 3114
spec 3079 1 3115
mp 1243 3116 1538
mp 1258 3117 1538
intro 3118
s 288
* 3120 1263
s 3121
= 174 3122
imp 3123 89
all 3124
imp 3125 89
* 1 3122
+ 3127 17
= 1270 3128
imp 3129 89
all 3130
imp 3131 89
imp 3132 89
imp 3126 3133
imp 3134 89
* 3120 1203
s 3136
= 7 3137
imp 3138 89
all 3139
imp 3140 89
* 1 3137
+ 3142 5
= 1286 3143
imp 3144 89
all 3145
imp 3146 89
imp 3147 89
imp 3141 3148
imp 3149 89
imp 3150 3040
imp 3135 3151
all 3152
all 3153
imp 1629 3154
imp 3045 3155
all 3156
= 2 517
imp 3158 89
all 3159
imp 3160 89
= 174 1374
imp 3162 89
all 3163
imp 3164 89
+ 1379 17
= 1263 3166
imp 3167 89
all 3168
imp 3169 89
imp 3170 89
imp 3165 3171
imp 3172 89
= 7 1198
imp 3174 89
all 3175
imp 3176 89
+ 1204 5
= 1203 3178
imp 3179 89
all 3180
imp 3181 89
imp 3182 89
imp 3177 3183
imp 3184 89
imp 3185 1131
imp 3173 3186
all 3187
all 3188
imp 3161 3189
ind 3045
+ 132 1583
= 3192 1959
imp 3193 89
all 3194
imp 3195 89
imp 3196 89
all 3197
imp 3198 89
= 7 1819
imp 3200 89
all 3201
imp 3202 89
+ 1824 5
= 1286 3204
imp 3205 89
all 3206
imp 3207 89
imp 3208 89
imp 3203 3209
imp 3210 89
= 0 1
imp 3211 3212
imp 1832 3213
= 7 1374
imp 3215 89
all 3216
imp 3217 89
+ 1379 5
= 1263 3219
imp 3220 89
all 3221
imp 3222 89
imp 3223 89
imp 3218 3224
imp 3225 89
imp 3226 109
imp 3173 3227
all 3228
imp 1450 109
imp 1279 3230
all 3231
all 3232
= 1307 467
imp 3234 89
all 3235
imp 3236 89
imp 3237 89
imp 465 3238
imp 3239 89
= 1307 622
imp 3241 89
all 3242
imp 3243 89
imp 3244 89
imp 621 3245
imp 3246 89
imp 3247 109
imp 3240 3248
all 3249
all 3250
all 3251
spec 635 1196 1538
spec 3252 695 3253
spec 3233 0 3254
spec 3229 0 3255
spec 3214 1 3256
mp 1212 3257 1538
mp 3185 3258 1538
+ 0 1585
= 2932 3260
imp 3261 89
all 3262
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
= 7 1804
imp 3268 89
all 3269
imp 3270 89
+ 1809 5
= 1270 3272
imp 3273 89
all 3274
imp 3275 89
imp 3276 89
imp 3271 3277
imp 3278 89
imp 3279 3212
imp 1817 3280
= 174 1974
imp 3282 89
all 3283
imp 3284 89
+ 1979 17
= 1307 3286
imp 3287 89
all 3288
imp 3289 89
imp 3290 89
imp 3285 3291
imp 3292 89
= 7 1974
imp 3294 89
all 3295
imp 3296 89
+ 1979 5
= 1307 3298
imp 3299 89
all 3300
imp 3301 89
imp 3302 89
imp 3297 3303
imp 3304 89
imp 3305 109
imp 3293 3306
all 3307
imp 2049 109
imp 1438 3309
all 3310
all 3311
= 1461 467
imp 3313 89
all 3314
imp 3315 89
imp 3316 89
imp 465 3317
imp 3318 89
= 1461 622
imp 3320 89
all 3321
imp 3322 89
imp 3323 89
imp 621 3324
imp 3325 89
imp 3326 109
imp 3319 3327
all 3328
all 3329
all 3330
spec 635 1286 1538
spec 3331 1203 3332
spec 3312 0 3333
spec 3308 0 3334
spec 3281 5 3335
mp 1387 3336 1538
mp 3173 3337 1538
= 2932 1959
imp 3339 89
all 3340
imp 3341 89
imp 3342 89
all 3343
imp 3344 89
spec 1035 132 1538
spec 3345 0 3346
subst 3267 0 5 3338 3347
subst 3199 0 1 3259 3348
intro 3349
intro 3350
gen 3351
gen 3352
intro 3353
mp 3190 3191 3354
* 566 1270
s 3356
= 7 3357
imp 3358 89
all 3359
imp 3360 89
* 1 3357
+ 3362 5
= 1307 3363
imp 3364 89
all 3365
imp 3366 89
imp 3367 89
imp 3361 3368
imp 3369 89
imp 3370 89
all 3371
* 173 1307
s 3373
= 7 3374
imp 3375 89
all 3376
imp 3377 89
* 1 3374
+ 3379 5
= 1429 3380
imp 3381 89
all 3382
imp 3383 89
imp 3384 89
imp 3378 3385
imp 3386 89
imp 3387 89
all 3388
imp 3389 89
= 1461 323
imp 3391 89
all 3392
imp 3393 89
imp 3394 89
imp 312 3395
imp 3396 89
imp 3397 89
all 3398
imp 3399 89
all 3400
spec 340 1263 1538
spec 3401 1286 3402
spec 3390 17 3403
+ 132 1642
= 3405 2942
imp 3406 89
all 3407
imp 3408 89
imp 3409 89
all 3410
imp 3411 89
* 568 1263
s 3413
= 7 3414
imp 3415 89
all 3416
imp 3417 89
* 1 3414
+ 3419 5
= 1270 3420
imp 3421 89
all 3422
imp 3423 89
imp 3424 89
imp 3418 3425
imp 3426 89
imp 3427 89
all 3428
* 173 1270
s 3430
= 7 3431
imp 3432 89
all 3433
imp 3434 89
* 1 3431
+ 3436 5
= 1307 3437
imp 3438 89
all 3439
imp 3440 89
imp 3441 89
imp 3435 3442
imp 3443 89
imp 3444 89
all 3445
imp 3446 89
= 1429 323
imp 3448 89
all 3449
imp 3450 89
imp 3451 89
imp 312 3452
imp 3453 89
imp 3454 89
all 3455
imp 3456 89
all 3457
spec 340 1286 1538
spec 3458 1203 3459
spec 3447 117 3460
+ 369 1701
= 3462 1704
imp 3463 89
all 3464
imp 3465 89
imp 3466 89
all 3467
imp 3468 89
s 1228
* 3470 1429
s 3471
= 1454 3472
imp 3473 89
all 3474
imp 3475 89
* 1 3472
+ 3477 1452
= 1461 3478
imp 3479 89
all 3480
imp 3481 89
imp 3482 89
imp 3476 3483
imp 3484 89
* 3470 1270
s 3486
= 1474 3487
imp 3488 89
all 3489
imp 3490 89
* 1 3487
+ 3492 1472
= 1307 3493
imp 3494 89
all 3495
imp 3496 89
imp 3497 89
imp 3491 3498
imp 3499 89
imp 3500 89
imp 3485 3501
imp 3502 89
imp 3503 89
all 3504
* 568 1307
s 3506
= 174 3507
imp 3508 89
all 3509
imp 3510 89
* 1 3507
+ 3512 17
= 1429 3513
imp 3514 89
all 3515
imp 3516 89
imp 3517 89
imp 3511 3518
imp 3519 89
= 1833 1286
imp 3521 89
all 3522
imp 3523 89
= 1501 1263
imp 3525 89
all 3526
imp 3527 89
= 670 2560
imp 3529 89
all 3530
imp 3531 89
+ 2565 117
= 1461 3533
imp 3534 89
all 3535
imp 3536 89
imp 3537 89
imp 3532 3538
imp 3539 89
* 1228 1270
s 3541
= 7 3542
imp 3543 89
all 3544
imp 3545 89
* 1 3542
+ 3547 5
= 1307 3548
imp 3549 89
all 3550
imp 3551 89
imp 3552 89
imp 3546 3553
imp 3554 89
* 1263 132
+ 5 3556
s 3557
+ 3558 1
s 3047
* 3560 1461
s 3561
= 3559 3562
imp 3563 89
all 3564
imp 3565 89
* 1 3562
+ 3567 3557
= 1909 3568
imp 3569 89
all 3570
imp 3571 89
imp 3572 89
imp 3566 3573
imp 3574 89
* 3560 1307
s 3576
= 1922 3577
imp 3578 89
all 3579
imp 3580 89
* 1 3577
+ 3582 1920
= 1429 3583
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
imp 3581 3588
imp 3589 89
imp 3590 89
imp 3575 3591
imp 3592 89
imp 3593 89
all 3594
imp 3595 89
imp 3555 3596
imp 3540 3597
imp 3528 3598
+ 3047 1
= 3600 1270
imp 3601 89
all 3602
imp 3603 89
* 3047 1461
s 3605
= 174 3606
imp 3607 89
all 3608
imp 3609 89
* 1 3606
+ 3611 17
= 1909 3612
imp 3613 89
all 3614
imp 3615 89
imp 3616 89
imp 3610 3617
imp 3618 89
* 3047 1307
s 3620
= 7 3621
imp 3622 89
all 3623
imp 3624 89
* 1 3621
+ 3626 5
= 1429 3627
imp 3628 89
all 3629
imp 3630 89
imp 3631 89
imp 3625 3632
imp 3633 89
s 1388
* 3635 1909
s 3636
= 2053 3637
imp 3638 89
all 3639
imp 3640 89
* 1 3637
+ 3642 2051
= 2060 3643
imp 3644 89
all 3645
imp 3646 89
imp 3647 89
imp 3641 3648
imp 3649 89
* 3635 1429
s 3651
= 2073 3652
imp 3653 89
all 3654
imp 3655 89
* 1 3652
+ 3657 2071
= 1461 3658
imp 3659 89
all 3660
imp 3661 89
imp 3662 89
imp 3656 3663
imp 3664 89
imp 3665 89
imp 3650 3666
imp 3667 89
imp 3668 89
all 3669
imp 3670 89
imp 3634 3671
imp 3619 3672
imp 3604 3673
all 3674
spec 2246 132 1538
spec 3675 5 3676
spec 3599 1 3677
mp 3524 3678 1538
mp 3520 3679 1538
mp 3427 3680 1538
+ 517 1760
+ 369 1762
= 3682 3683
imp 3684 89
all 3685
imp 3686 89
imp 3687 89
all 3688
imp 3689 89
* 1286 5
+ 524 3691
* 1286 1
+ 17 3693
= 3692 3694
imp 3695 89
all 3696
imp 3697 89
imp 3698 89
all 3699
imp 3700 89
+ 1 1701
= 567 3487
imp 3703 89
all 3704
imp 3705 89
+ 3492 132
= 1307 3707
imp 3708 89
all 3709
imp 3710 89
imp 3711 89
imp 3706 3712
imp 3713 89
+ 17 1451
s 3715
+ 3716 1
= 3717 3577
imp 3718 89
all 3719
imp 3720 89
+ 3582 3715
= 1429 3722
imp 3723 89
all 3724
imp 3725 89
imp 3726 89
imp 3721 3727
imp 3728 89
= 7 3577
imp 3730 89
all 3731
imp 3732 89
+ 3582 5
= 1429 3734
imp 3735 89
all 3736
imp 3737 89
imp 3738 89
imp 3733 3739
imp 3740 89
= 1472 1
imp 3741 3742
imp 3729 3743
= 174 3652
imp 3745 89
all 3746
imp 3747 89
+ 3657 17
= 1461 3749
imp 3750 89
all 3751
imp 3752 89
imp 3753 89
imp 3748 3754
imp 3755 89
= 7 3652
imp 3757 89
all 3758
imp 3759 89
+ 3657 5
= 1461 3761
imp 3762 89
all 3763
imp 3764 89
imp 3765 89
imp 3760 3766
imp 3767 89
imp 3768 109
imp 3756 3769
all 3770
imp 2341 109
imp 2037 3772
all 3773
all 3774
= 2060 467
imp 3776 89
all 3777
imp 3778 89
imp 3779 89
imp 465 3780
imp 3781 89
= 2060 622
imp 3783 89
all 3784
imp 3785 89
imp 3786 89
imp 621 3787
imp 3788 89
imp 3789 109
imp 3782 3790
all 3791
all 3792
all 3793
spec 635 1270 1538
spec 3794 1263 3795
spec 3775 568 3796
spec 3771 3702 3797
spec 3744 117 3798
mp 3500 3799 1538
mp 3714 3800 1538
+ 17 3691
+ 117 3556
+ 3803 3693
= 3802 3804
imp 3805 89
all 3806
imp 3807 89
imp 3808 89
all 3809
imp 3810 89
+ 1 1471
= 1833 3472
imp 3813 89
all 3814
imp 3815 89
+ 3477 369
= 1461 3817
imp 3818 89
all 3819
imp 3820 89
imp 3821 89
imp 3816 3822
imp 3823 89
+ 17 3556
s 3825
+ 3826 1
= 3827 3562
imp 3828 89
all 3829
imp 3830 89
+ 3567 3825
= 1909 3832
imp 3833 89
all 3834
imp 3835 89
imp 3836 89
imp 3831 3837
imp 3838 89
= 7 3562
imp 3840 89
all 3841
imp 3842 89
+ 3567 5
= 1909 3844
imp 3845 89
all 3846
imp 3847 89
imp 3848 89
imp 3843 3849
imp 3850 89
= 1452 1
imp 3851 3852
imp 3839 3853
= 174 3637
imp 3855 89
all 3856
imp 3857 89
+ 3642 17
= 2060 3859
imp 3860 89
all 3861
imp 3862 89
imp 3863 89
imp 3858 3864
imp 3865 89
= 7 3637
imp 3867 89
all 3868
imp 3869 89
+ 3642 5
= 2060 3871
imp 3872 89
all 3873
imp 3874 89
imp 3875 89
imp 3870 3876
imp 3877 89
imp 3878 109
imp 3866 3879
all 3880
imp 2600 109
imp 2329 3882
all 3883
all 3884
= 2352 467
imp 3886 89
all 3887
imp 3888 89
imp 3889 89
imp 465 3890
imp 3891 89
= 2352 622
imp 3893 89
all 3894
imp 3895 89
imp 3896 89
imp 621 3897
imp 3898 89
imp 3899 109
imp 3892 3900
all 3901
all 3902
all 3903
spec 635 1429 1538
spec 3904 1307 3905
spec 3885 568 3906
spec 3881 3812 3907
spec 3854 132 3908
mp 3485 3909 1538
mp 3824 3910 1538
+ 3556 1760
+ 1451 1762
= 3912 3913
imp 3914 89
all 3915
imp 3916 89
imp 3917 89
all 3918
imp 3919 89
+ 17 1760
+ 17 1762
= 3921 3922
imp 3923 89
all 3924
imp 3925 89
imp 3926 89
all 3927
imp 3928 89
+ 117 3691
+ 117 3693
= 3930 3931
imp 3932 89
all 3933
imp 3934 89
imp 3935 89
all 3936
imp 3937 89
* 1270 369
+ 3939 3691
= 3940 3694
imp 3941 89
all 3942
imp 3943 89
imp 3944 89
all 3945
imp 3946 89
+ 117 3939
+ 3948 3691
+ 825 3693
= 3949 3950
imp 3951 89
all 3952
imp 3953 89
imp 3954 89
all 3955
imp 3956 89
imp 3947 3957
imp 3938 3958
* 1263 5
+ 132 3960
* 1263 1
+ 132 3962
= 3961 3963
imp 3964 89
all 3965
imp 3966 89
imp 3967 89
all 3968
imp 3969 89
+ 117 3960
+ 17 3962
= 3971 3972
imp 3973 89
all 3974
imp 3975 89
imp 3976 89
all 3977
imp 3978 89
+ 132 117
+ 3980 3960
+ 138 3962
= 3981 3982
imp 3983 89
all 3984
imp 3985 89
imp 3986 89
all 3987
imp 3988 89
imp 3979 3989
imp 3970 3990
all 3991
* 1270 5
+ 369 3993
* 1270 1
+ 132 3995
= 3994 3996
imp 3997 89
all 3998
imp 3999 89
imp 4000 89
all 4001
imp 4002 89
+ 117 3993
+ 17 3995
= 4004 4005
imp 4006 89
all 4007
imp 4008 89
imp 4009 89
all 4010
imp 4011 89
+ 1132 3993
+ 138 3995
= 4013 4014
imp 4015 89
all 4016
imp 4017 89
imp 4018 89
all 4019
imp 4020 89
imp 4012 4021
imp 4003 4022
all 4023
all 4024
* 1307 5
+ 369 4026
* 1307 1
+ 132 4028
= 4027 4029
imp 4030 89
all 4031
imp 4032 89
imp 4033 89
all 4034
imp 4035 89
+ 117 4026
+ 17 4028
= 4037 4038
imp 4039 89
all 4040
imp 4041 89
imp 4042 89
all 4043
imp 4044 89
+ 1132 4026
+ 138 4028
= 4046 4047
imp 4048 89
all 4049
imp 4050 89
imp 4051 89
all 4052
imp 4053 89
imp 4045 4054
imp 4036 4055
all 4056
all 4057
all 4058
spec 1147 695 1538
spec 4059 1 4060
spec 4025 1 4061
spec 3992 1471 4062
spec 3959 1701 4063
= 3802 3694
imp 4065 89
all 4066
imp 4067 89
imp 4068 89
all 4069
imp 4070 89
spec 1035 695 1538
spec 4071 1 4072
mp 3929 4064 4073
+ 132 1760
+ 117 1762
= 4075 4076
imp 4077 89
all 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
+ 1263 1760
+ 1286 1762
= 4084 4085
imp 4086 89
all 4087
imp 4088 89
imp 4089 89
all 4090
imp 4091 89
+ 1270 3691
+ 1263 3693
= 4093 4094
imp 4095 89
all 4096
imp 4097 89
imp 4098 89
all 4099
imp 4100 89
+ 369 3691
= 4102 3694
imp 4103 89
all 4104
imp 4105 89
imp 4106 89
all 4107
imp 4108 89
+ 2070 3693
= 3940 4110
imp 4111 89
all 4112
imp 4113 89
imp 4114 89
all 4115
imp 4116 89
imp 4109 4117
imp 4101 4118
+ 1307 3960
+ 1270 3962
= 4120 4121
imp 4122 89
all 4123
imp 4124 89
imp 4125 89
all 4126
imp 4127 89
+ 2200 3960
+ 2220 3962
= 4129 4130
imp 4131 89
all 4132
imp 4133 89
imp 4134 89
all 4135
imp 4136 89
imp 3979 4137
imp 4128 4138
all 4139
+ 1429 3993
= 4141 3996
imp 4142 89
all 4143
imp 4144 89
imp 4145 89
all 4146
imp 4147 89
+ 2342 3993
+ 151 3995
= 4149 4150
imp 4151 89
all 4152
imp 4153 89
imp 4154 89
all 4155
imp 4156 89
imp 4012 4157
imp 4148 4158
all 4159
all 4160
+ 1179 4026
+ 151 4028
= 4162 4163
imp 4164 89
all 4165
imp 4166 89
imp 4167 89
all 4168
imp 4169 89
imp 4045 4170
imp 4036 4171
all 4172
all 4173
all 4174
spec 1194 695 1538
spec 4175 1203 4176
spec 4161 1196 4177
spec 4140 17 4178
spec 4119 5 4179
mp 4092 4180 1538
= 174 3542
imp 4182 89
all 4183
imp 4184 89
+ 3547 17
= 1307 4186
imp 4187 89
all 4188
imp 4189 89
imp 4190 89
imp 4185 4191
imp 4192 89
= 567 3606
imp 4194 89
all 4195
imp 4196 89
+ 3611 132
= 1909 4198
imp 4199 89
all 4200
imp 4201 89
imp 4202 89
imp 4197 4203
imp 4204 89
imp 3634 4109
imp 4205 4206
* 1388 1909
s 4208
= 174 4209
imp 4210 89
all 4211
imp 4212 89
* 1 4209
+ 4214 17
= 2060 4215
imp 4216 89
all 4217
imp 4218 89
imp 4219 89
imp 4213 4220
imp 4221 89
* 1388 1429
s 4223
= 7 4224
imp 4225 89
all 4226
imp 4227 89
* 1 4224
+ 4229 5
= 1461 4230
imp 4231 89
all 4232
imp 4233 89
imp 4234 89
imp 4228 4235
imp 4236 89
imp 4237 3979
imp 4222 4238
all 4239
= 3107 1263
imp 4241 89
all 4242
imp 4243 89
= 3107 1228
imp 4245 89
all 4246
imp 4247 89
+ 524 1
= 4249 3047
imp 4250 89
all 4251
imp 4252 89
= 3600 5
imp 4254 89
all 4255
imp 4256 89
= 4249 5
imp 4258 89
all 4259
imp 4260 89
imp 4257 4261
imp 4253 4262
+ 695 1
= 4264 17
imp 4265 89
all 4266
imp 4267 89
= 4264 5
imp 4269 89
all 4270
imp 4271 89
imp 113 4272
imp 4268 4273
all 4274
spec 130 369 1538
spec 4275 568 4276
spec 4263 1286 4277
spec 107 369 1538
mp 4248 4278 4279
mp 3528 4280 1538
mp 4244 1538 4281
spec 4240 17 4282
spec 4207 5 4283
mp 3540 4284 1538
mp 4193 4285 1538
mp 4083 4181 4286
mp 3920 4074 4287
subst 3811 3812 132 3911 4288
subst 3701 3702 117 3801 4289
intro 4290
mp 3500 1538 1538
intro 4292
intro 4293
mp 3502 1538 4294
intro 4295
dne 4296
mp 3500 4291 4297
intro 4298
mp 3485 1538 1538
intro 4300
intro 4301
mp 3502 1538 4302
intro 4303
dne 4304
mp 3485 4299 4305
intro 4306
mp 3503 4307 1538
mp 3690 1538 4308
intro 4309
gen 4310
mp 3505 3681 4311
intro 4312
dne 4313
mp 3469 1538 4314
intro 4315
gen 4316
mp 3429 3461 4317
intro 4318
dne 4319
mp 3412 1538 4320
intro 4321
gen 4322
mp 3372 3404 4323
intro 4324
dne 4325
intro 4326
intro 4327
gen 4328
gen 4329
intro 4330
intro 4331
gen 4332
mp 3157 3355 4333
mp 3046 3119 4334
intro 4335
intro 4336
intro 4337
intro 4338
intro 4339
intro 4340
gen 4341
gen 4342
gen 4343
gen 4344
gen 4345
gen 4346
gen 4347
gen 4348
gen 4349
gen 4350
mp 1372 3028 4351
intro 4352
+ 946 1086
= 4354 1181
imp 4355 89
all 4356
imp 4357 89
imp 4358 89
all 4359
imp 4360 89
+ 946 1088
= 1180 4362
imp 4363 89
all 4364
imp 4365 89
imp 4366 89
all 4367
imp 4368 89
* 517 132
+ 4370 1583
* 369 132
+ 4372 1585
= 4371 4373
imp 4374 89
all 4375
imp 4376 89
imp 4377 89
all 4378
imp 4379 89
+ 4372 1583
= 4381 1959
imp 4382 89
all 4383
imp 4384 89
imp 4385 89
all 4386
imp 4387 89
= 4371 1959
imp 4389 89
all 4390
imp 4391 89
imp 4392 89
all 4393
imp 4394 89
imp 4388 4395
imp 4380 4396
* 524 369
+ 4398 1642
= 4399 2942
imp 4400 89
all 4401
imp 4402 89
imp 4403 89
all 4404
imp 4405 89
= 4399 2108
imp 4407 89
all 4408
imp 4409 89
imp 4410 89
all 4411
imp 4412 89
imp 2115 4413
imp 4406 4414
all 4415
+ 132 1701
+ 117 1703
= 4417 4418
imp 4419 89
all 4420
imp 4421 89
imp 4422 89
all 4423
imp 4424 89
+ 117 1701
+ 17 1703
= 4426 4427
imp 4428 89
all 4429
imp 4430 89
imp 4431 89
all 4432
imp 4433 89
= 4417 4427
imp 4435 89
all 4436
imp 4437 89
imp 4438 89
all 4439
imp 4440 89
imp 4434 4441
imp 4425 4442
all 4443
all 4444
spec 892 132 1538
spec 4445 153 4446
spec 4416 69 4447
spec 4397 70 4448
* 517 17
+ 4450 1583
* 369 17
+ 4452 1585
= 4451 4453
imp 4454 89
all 4455
imp 4456 89
imp 4457 89
all 4458
imp 4459 89
imp 1593 4460
= 1643 2942
imp 4462 89
all 4463
imp 4464 89
imp 4465 89
all 4466
imp 4467 89
* 524 17
+ 4469 1642
+ 353 1644
= 4470 4471
imp 4472 89
all 4473
imp 4474 89
imp 4475 89
all 4476
imp 4477 89
imp 4468 4478
all 4479
+ 151 1701
+ 353 1703
= 4481 4482
imp 4483 89
all 4484
imp 4485 89
imp 4486 89
all 4487
imp 4488 89
imp 4425 4489
all 4490
all 4491
spec 1161 132 1538
spec 4492 117 4493
spec 4480 17 4494
spec 4461 5 4495
mp 1096 4496 1538
mp 4369 4449 4497
+ 117 1585
= 3192 4499
imp 4500 89
all 4501
imp 4502 89
imp 4503 89
all 4504
imp 4505 89
+ 1163 1583
+ 1165 1585
= 4507 4508
imp 4509 89
all 4510
imp 4511 89
imp 4512 89
all 4513
imp 4514 89
imp 4506 4515
+ 369 1642
= 4517 2942
imp 4518 89
all 4519
imp 4520 89
imp 4521 89
all 4522
imp 4523 89
* 17 369
+ 4525 1642
+ 1165 1644
= 4526 4527
imp 4528 89
all 4529
imp 4530 89
imp 4531 89
all 4532
imp 4533 89
imp 4524 4534
all 4535
+ 1163 1701
+ 1165 1703
= 4537 4538
imp 4539 89
all 4540
imp 4541 89
imp 4542 89
all 4543
imp 4544 89
imp 4425 4545
all 4546
all 4547
spec 1177 132 1538
spec 4548 5 4549
spec 4536 1 4550
spec 4516 17 4551
mp 1131 4552 1538
mp 4361 4498 4553
intro 4554
intro 4555
gen 4556
gen 4557
gen 4558
gen 4559
gen 4560
mp 1195 4353 4561
intro 4562
* 117 369
+ 4564 1086
* 117 132
+ 4566 1088
= 4565 4567
imp 4568 89
all 4569
imp 4570 89
imp 4571 89
all 4572
imp 4573 89
* 132 517
+ 4575 1583
* 132 369
+ 4577 1585
= 4576 4578
imp 4579 89
all 4580
imp 4581 89
imp 4582 89
all 4583
imp 4584 89
* 517 353
+ 4564 4586
= 4587 4567
imp 4588 89
all 4589
imp 4590 89
spec 4583 69 1538
* 369 69
+ 1163 4593
* 369 70
+ 1165 4595
= 4594 4596
spec 4589 70 1538
= 4587 1
* 17 779
+ 369 4450
* 117 4601
= 4602 1
* 17 780
+ 132 1086
* 117 4605
= 4606 1
* 1 4525
+ 4608 1165
* 517 153
+ 4566 4610
= 1 4611
= 4611 1
+ 1165 4608
+ 4566 1
+ 1 4566
= 4615 4616
spec 15 1165 1538
spec 4617 4608 4618
= 4611 4615
= 4610 1
* 1 17
* 369 4622
* 5 117
* 517 4624
= 4625 1
* 1 4452
* 517 117
* 5 4628
= 4629 59
* 1 517
= 1088 4631
spec 66 369 1538
spec 4632 17 4633
refl 4627
law 4635
subst 4630 4452 4525 4634 4636
* 1 369
* 4638 17
* 5 517
* 4640 1
* 5 1088
= 4641 4642
spec 86 1 1538
spec 85 369 4644
spec 4643 17 4645
* 770 17
* 1086 117
* 1 117
= 4648 4649
spec 4632 1 4633
refl 4647
law 4652
subst 4650 770 4638 4651 4653
= 1 4648
* 1086 1
* 517 59
= 4656 4657
* 1583 1
* 524 59
= 4659 4660
all 4661
spec 86 369 1538
spec 4662 1 4663
spec 4658 17 4664
subst 4655 4647 4623 4665 4653
subst 4626 4647 4639 4654 4666
subst 4626 4639 4627 4646 4667
subst 4626 4627 4608 4637 4668
= 4610 1088
= 243 4649
spec 66 17 1538
spec 4671 1 4672
refl 4595
law 4674
subst 4670 70 4622 4673 4675
subst 4621 4623 4608 4669 4676
refl 4596
law 4678
subst 4620 4595 4608 4677 4679
subst 4613 4614 4609 4619 4680
subst 4612 4596 4609 4681 4679
+ 4638 117
* 17 4683
+ 4640 132
* 117 4685
= 4686 1
* 17 4638
+ 4688 1165
* 117 4640
+ 4690 4566
= 4691 4616
= 4690 1
* 4622 369
* 4624 1
* 5 243
= 4695 4696
spec 85 17 4644
spec 4697 369 4698
* 70 369
* 153 517
= 4701 4631
refl 4700
law 4703
subst 4702 70 4622 4673 4704
= 1 4701
* 153 1
* 117 59
= 4707 4708
* 793 1
* 132 59
= 4710 4711
all 4712
spec 86 17 1538
spec 4713 1 4714
spec 4709 369 4715
subst 4706 4700 4688 4716 4704
subst 4693 4700 4694 4705 4717
subst 4693 4694 4608 4699 4718
refl 4689
law 4720
subst 4692 4688 4608 4719 4721
+ 4640 1
* 117 4723
+ 4690 243
= 4724 4725
* 132 8
+ 793 795
= 4727 4728
all 4729
spec 74 17 1538
spec 4730 4638 4731
spec 4726 117 4732
subst 4687 4689 4609 4722 4733
= 4606 243
= 4605 1
+ 117 4638
+ 1 132
= 133 4738
spec 15 117 1538
spec 4739 4638 4740
= 4605 133
refl 780
law 4743
subst 4742 770 4638 4651 4744
subst 4736 4737 4683 4741 4745
refl 4604
law 4747
subst 4735 780 4683 4746 4748
subst 4607 4684 4609 4734 4749
subst 4607 4609 4596 4682 4750
= 4602 243
refl 4600
law 4753
subst 4752 779 780 1538 4754
subst 4603 4604 4596 4751 4755
* 5 4525
+ 4757 1163
= 1 4602
* 5 369
+ 4760 132
* 17 4761
* 17 517
+ 4763 369
* 117 4764
= 4765 1
* 17 4760
+ 4767 1163
* 117 4763
+ 4769 4564
+ 1 4564
= 4770 4771
= 4769 1
* 5 17
* 4774 369
* 1165 1
* 17 243
= 4776 4777
all 4709
spec 86 5 1538
spec 4779 17 4780
spec 4778 369 4781
* 69 369
* 353 517
= 4784 4631
spec 4671 5 4672
refl 4783
law 4787
subst 4785 69 4774 4786 4788
= 1 4784
* 353 1
* 117 70
= 4791 4792
spec 4713 5 4714
spec 4793 369 4794
subst 4790 4783 4767 4795 4788
subst 4773 4783 4775 4789 4796
subst 4773 4775 4757 4782 4797
refl 4768
law 4799
subst 4772 4767 4757 4798 4800
+ 4763 1
* 117 4802
+ 4769 243
= 4803 4804
spec 4730 4760 4731
spec 4805 132 4806
subst 4766 4768 4758 4801 4807
= 4601 1
+ 132 4760
+ 369 1
+ 1 369
= 4811 4812
spec 15 132 1538
spec 4813 4760 4814
= 4601 4811
spec 4632 5 4633
refl 779
law 4818
subst 4816 767 4760 4817 4819
subst 4809 4810 4761 4815 4820
subst 4752 779 4761 4821 4754
subst 4603 4762 4758 4808 4822
subst 4759 4600 4758 4823 4754
+ 1163 4757
+ 4564 1
= 4826 4771
spec 15 1163 1538
spec 4827 4757 4828
= 4587 4826
= 4586 1
* 369 4774
* 517 1165
= 4833 1
* 5 4452
* 17 4628
= 4836 70
refl 4835
law 4838
subst 4837 4452 4525 4634 4839
* 4760 17
* 4763 1
* 17 1088
= 4842 4843
spec 4779 369 4780
spec 4844 17 4845
* 767 17
* 4450 117
= 4848 4649
refl 4847
law 4850
subst 4849 767 4760 4817 4851
= 1 4848
* 4450 1
* 517 70
= 4854 4855
spec 4662 5 4663
spec 4856 17 4857
subst 4853 4847 4832 4858 4851
subst 4834 4847 4841 4852 4859
subst 4834 4841 4835 4846 4860
subst 4834 4835 4757 4840 4861
= 4586 1088
refl 4593
law 4864
subst 4863 69 4774 4786 4865
subst 4831 4832 4757 4862 4866
refl 4594
law 4868
subst 4830 4593 4757 4867 4869
subst 4599 4825 4758 4829 4870
subst 4599 4758 4600 4824 4871
subst 4599 4600 4596 4756 4872
mp 4597 4598 4873
intro 4874
mp 4591 4592 4875
intro 4876
mp 4585 1538 4877
intro 4878
gen 4879
mp 783 1538 4880
intro 4881
dne 4882
mp 4574 1538 4883
intro 4884
gen 4885
mp 786 1538 4886
intro 4887
dne 4888
intro 4889
gen 4890
gen 4891
gen 4892
gen 4893
mp 1178 4563 4894
intro 4895
+ 1179 4586
= 4897 4362
imp 4898 89
all 4899
imp 4900 89
spec 4378 69 1538
+ 151 4593
+ 353 4595
= 4903 4904
spec 4899 70 1538
= 4897 1
* 779 17
* 4601 117
= 4909 1
* 780 17
* 4605 117
= 4912 1
+ 946 4610
= 1 4914
= 4914 1
+ 1 4610
= 4914 4917
* 1 132
= 795 4919
spec 66 117 1538
spec 4920 17 4921
refl 4904
law 4923
subst 4918 353 1165 4922 4924
subst 4916 4596 4614 4680 4925
subst 4916 4614 4609 4619 4926
subst 4915 4904 4609 4927 4924
* 4683 17
* 4685 117
= 4930 1
+ 4639 353
* 4640 117
+ 4933 946
= 4934 1
+ 4608 353
* 117 517
* 5 4937
+ 4938 946
+ 4938 1
= 4939 4940
refl 4936
law 4942
subst 4941 353 1165 4922 4943
+ 1 946
= 4934 4945
= 4933 1
subst 4947 4627 4608 4637 4646
refl 4932
law 4949
subst 4946 4639 4608 4948 4950
subst 4935 4936 4609 4944 4951
* 4685 1
+ 4641 795
= 4953 4954
* 17 524
+ 4956 5
* 4957 1
* 4956 1
+ 4959 59
= 4958 4960
all 4961
spec 80 4638 1538
spec 4962 117 4963
spec 4955 17 4964
subst 4931 4932 4609 4952 4965
= 4912 4649
refl 4911
law 4968
subst 4967 780 4683 4746 4969
subst 4913 4929 4609 4966 4970
subst 4913 4609 4904 4928 4971
= 4909 4649
refl 4908
law 4974
subst 4973 779 780 1538 4975
subst 4910 4911 4904 4972 4976
= 1 4909
* 4761 17
* 4764 117
= 4980 1
+ 4841 151
* 4763 117
+ 4983 1179
= 4984 1
+ 4757 151
* 17 4937
+ 4987 1179
+ 4987 1
= 4988 4989
= 770 4638
spec 66 132 1538
spec 4991 17 4992
refl 4986
law 4994
subst 4990 151 1163 4993 4995
+ 1 1179
= 4984 4997
= 4983 1
subst 4999 4835 4757 4840 4846
refl 4982
law 5001
subst 4998 4841 4757 5000 5002
subst 4985 4986 4758 4996 5003
* 4764 1
+ 4842 770
= 5005 5006
* 117 524
+ 5008 5
* 5009 1
* 5008 1
+ 5011 59
= 5010 5012
all 5013
spec 80 4760 1538
spec 5014 132 5015
spec 5007 17 5016
subst 4981 4982 4758 5004 5017
subst 4973 779 4761 4821 4975
subst 4910 4979 4758 5018 5019
subst 4978 4908 4758 5020 4975
+ 1 4586
= 4897 5022
refl 4903
law 5024
subst 5023 151 1163 4993 5025
subst 4907 4594 4825 4870 5026
subst 4907 4825 4758 4829 5027
subst 4907 4758 4908 5021 5028
subst 4907 4908 4904 4977 5029
mp 4905 4906 5030
intro 5031
mp 4901 4902 5032
intro 5033
mp 4380 1538 5034
intro 5035
gen 5036
mp 783 1538 5037
intro 5038
dne 5039
mp 4369 1538 5040
intro 5041
gen 5042
mp 786 1538 5043
intro 5044
dne 5045
intro 5046
gen 5047
gen 5048
gen 5049
gen 5050
mp 1162 4896 5051
intro 5052
+ 3980 1086
= 5054 1134
imp 5055 89
all 5056
imp 5057 89
imp 5058 89
all 5059
imp 5060 89
+ 3980 1088
= 1133 5062
imp 5063 89
all 5064
imp 5065 89
imp 5066 89
all 5067
imp 5068 89
+ 517 132
+ 5070 1583
+ 369 132
+ 5072 1585
= 5071 5073
imp 5074 89
all 5075
imp 5076 89
imp 5077 89
all 5078
imp 5079 89
+ 5072 1583
= 5081 1959
imp 5082 89
all 5083
imp 5084 89
imp 5085 89
all 5086
imp 5087 89
= 5071 1959
imp 5089 89
all 5090
imp 5091 89
imp 5092 89
all 5093
imp 5094 89
imp 5088 5095
imp 5080 5096
+ 524 369
+ 5098 1642
= 5099 2942
imp 5100 89
all 5101
imp 5102 89
imp 5103 89
all 5104
imp 5105 89
= 5099 2108
imp 5107 89
all 5108
imp 5109 89
imp 5110 89
all 5111
imp 5112 89
imp 2115 5113
imp 5106 5114
all 5115
spec 4445 140 4446
spec 5116 18 5117
spec 5097 25 5118
+ 517 17
+ 5120 1583
+ 369 17
+ 5122 1585
= 5121 5123
imp 5124 89
all 5125
imp 5126 89
imp 5127 89
all 5128
imp 5129 89
imp 1593 5130
+ 524 17
+ 5132 1642
+ 825 1644
= 5133 5134
imp 5135 89
all 5136
imp 5137 89
imp 5138 89
all 5139
imp 5140 89
imp 4468 5141
all 5142
+ 138 1701
+ 825 1703
= 5144 5145
imp 5146 89
all 5147
imp 5148 89
imp 5149 89
all 5150
imp 5151 89
imp 4425 5152
all 5153
all 5154
spec 1121 132 1538
spec 5155 117 5156
spec 5143 17 5157
spec 5131 5 5158
mp 1096 5159 1538
mp 5069 5119 5160
+ 766 1583
+ 769 1585
= 5162 5163
imp 5164 89
all 5165
imp 5166 89
imp 5167 89
all 5168
imp 5169 89
imp 4506 5170
+ 17 369
+ 5172 1642
+ 769 1644
= 5173 5174
imp 5175 89
all 5176
imp 5177 89
imp 5178 89
all 5179
imp 5180 89
imp 4524 5181
all 5182
+ 766 1701
+ 769 1703
= 5184 5185
imp 5186 89
all 5187
imp 5188 89
imp 5189 89
all 5190
imp 5191 89
imp 4425 5192
all 5193
all 5194
spec 820 132 1538
spec 5195 5 5196
spec 5183 1 5197
spec 5171 17 5198
mp 1131 5199 1538
mp 5061 5161 5200
intro 5201
intro 5202
gen 5203
gen 5204
gen 5205
gen 5206
gen 5207
mp 1148 5053 5208
intro 5209
+ 1132 4450
= 5211 5062
imp 5212 89
all 5213
imp 5214 89
spec 5078 5 1538
spec 5213 1 1538
= 5211 1
+ 779 17
+ 4601 117
= 5220 1
+ 780 17
+ 4605 117
= 5223 1
+ 4638 769
= 1 5054
= 5054 1
+ 769 4638
+ 117 132
+ 5229 4640
= 5230 1
+ 17 4683
+ 117 4723
+ 4640 118
= 5233 5234
+ 132 8
+ 5 133
= 5236 5237
all 5238
spec 34 17 1538
spec 5239 4638 5240
spec 5235 117 5241
+ 17 4737
+ 132 4640
+ 117 5244
= 5245 118
refl 5243
law 5247
subst 5246 4737 4683 4741 5248
+ 5229 1
+ 117 133
= 5250 5251
+ 132 5
+ 5253 1
= 5254 5236
all 5255
spec 23 17 1538
spec 5256 117 5257
spec 5252 4638 5258
subst 5231 5243 5232 5249 5259
subst 5231 5232 5225 5242 5260
+ 5229 1086
= 5262 5250
refl 771
law 5264
subst 5263 770 4638 4651 5265
+ 1 1086
= 5054 5267
spec 4739 17 4740
refl 1110
law 5270
subst 5268 825 769 5269 5271
subst 5227 771 5228 5266 5272
subst 5227 5228 5225 5261 5273
subst 5226 1110 5225 5274 5271
+ 4683 17
+ 4685 117
= 5277 1
+ 4638 825
+ 4640 3980
= 5280 4723
refl 5279
law 5282
subst 5281 825 769 5269 5283
+ 4685 1
+ 4640 133
= 5285 5286
+ 4957 1
+ 4956 8
= 5288 5289
all 5290
spec 23 4638 1538
spec 5291 117 5292
spec 5287 17 5293
subst 5278 5279 5225 5284 5294
+ 1 117
= 5223 5296
refl 5222
law 5298
subst 5297 780 4683 4746 5299
subst 5224 5276 5225 5295 5300
subst 5224 5225 1110 5275 5301
= 5220 5296
refl 5219
law 5304
subst 5303 779 780 1538 5305
subst 5221 5222 1110 5302 5306
+ 4760 766
= 1 5220
+ 4761 17
+ 4764 117
= 5311 1
+ 4760 138
+ 4763 1132
= 5314 4802
spec 4813 17 4814
refl 5313
law 5317
subst 5315 138 766 5316 5318
+ 4764 1
+ 4763 4811
= 5320 5321
+ 5009 1
+ 5008 8
= 5323 5324
all 5325
spec 23 4760 1538
spec 5326 132 5327
spec 5322 17 5328
subst 5312 5313 5308 5319 5329
subst 5303 779 4761 4821 5305
subst 5221 5310 5308 5330 5331
subst 5309 5219 5308 5332 5305
+ 766 4760
+ 117 369
+ 5335 4763
= 5336 1
+ 17 4761
+ 117 4802
+ 4763 118
= 5339 5340
spec 5239 4760 5240
spec 5341 132 5342
+ 17 4810
+ 369 4763
+ 117 5345
= 5346 118
refl 5344
law 5348
subst 5347 4810 4761 4815 5349
+ 5335 1
+ 117 4811
= 5351 5352
spec 5256 132 5257
spec 5353 4760 5354
subst 5337 5344 5338 5350 5355
subst 5337 5338 5308 5343 5356
+ 5335 4450
= 5358 5351
refl 768
law 5360
subst 5359 767 4760 4817 5361
+ 1 4450
= 5211 5363
refl 1109
law 5365
subst 5364 138 766 5316 5366
subst 5218 768 5334 5362 5367
subst 5218 5334 5308 5357 5368
subst 5218 5308 5219 5333 5369
subst 5218 5219 1110 5307 5370
mp 1111 5217 5371
intro 5372
mp 5215 5216 5373
intro 5374
mp 5080 1538 5375
intro 5376
gen 5377
mp 783 1538 5378
intro 5379
dne 5380
mp 5069 1538 5381
intro 5382
gen 5383
mp 786 1538 5384
intro 5385
dne 5386
intro 5387
gen 5388
gen 5389
gen 5390
gen 5391
mp 1122 5210 5392
intro 5393
imp 1054 89
imp 1570 962
imp 1553 5396
imp 3199 5397
imp 1629 109
imp 1611 5399
imp 2115 5400
all 5401
spec 870 132 1538
spec 5402 5 5403
spec 5398 1 5404
= 1087 1124
imp 5406 89
all 5407
imp 5408 89
imp 5409 89
all 5410
imp 5411 89
+ 369 1088
= 1123 5413
imp 5414 89
all 5415
imp 5416 89
imp 5417 89
all 5418
imp 5419 89
+ 517 1585
= 3192 5421
imp 5422 89
all 5423
imp 5424 89
imp 5425 89
all 5426
imp 5427 89
imp 1966 3199
imp 5428 5429
= 4517 2108
imp 5431 89
all 5432
imp 5433 89
imp 5434 89
all 5435
imp 5436 89
imp 2115 5437
imp 4524 5438
all 5439
spec 4445 5 4446
spec 5440 117 5441
spec 5430 1 5442
imp 1543 1624
= 1571 369
imp 5445 89
all 5446
imp 5447 89
imp 5448 89
imp 1570 5449
imp 5450 89
imp 1549 5451
imp 5452 89
imp 5444 5453
imp 5454 89
= 2932 5421
imp 5456 89
all 5457
imp 5458 89
imp 5459 89
all 5460
imp 5461 89
imp 5455 5462
= 1 369
imp 909 5464
= 1003 517
imp 5466 89
all 5467
imp 5468 89
imp 5469 89
imp 384 5470
imp 5471 89
imp 230 5472
imp 5473 89
imp 5465 5474
imp 5475 89
+ 524 243
= 754 5477
imp 5478 89
all 5479
imp 5480 89
imp 5481 89
all 5482
imp 5483 89
imp 5476 5484
all 5485
spec 1025 117 1538
spec 5486 132 5487
spec 5463 5 5488
mp 1072 5489 1538
mp 5420 5443 5490
= 4605 1124
imp 5492 89
all 5493
imp 5494 89
imp 5495 89
all 5496
imp 5497 89
+ 369 1583
= 5499 1959
imp 5500 89
all 5501
imp 5502 89
imp 5503 89
all 5504
imp 5505 89
imp 5506 1966
imp 1593 5507
= 1643 2108
imp 5509 89
all 5510
imp 5511 89
imp 5512 89
all 5513
imp 5514 89
imp 2115 5515
imp 4468 5516
all 5517
spec 4445 117 4446
spec 5518 17 5519
spec 5508 1 5520
mp 1096 5521 1538
+ 17 1086
= 5523 1089
imp 5524 89
all 5525
imp 5526 89
imp 5527 89
all 5528
imp 5529 89
= 2932 4499
imp 5531 89
all 5532
imp 5533 89
imp 5534 89
all 5535
imp 5536 89
imp 3040 5537
spec 2951 1 2952
spec 5538 17 5539
= 2932 1586
imp 5541 89
all 5542
imp 5543 89
imp 5544 89
all 5545
imp 5546 89
imp 1582 5547
imp 909 1624
= 1003 369
imp 5550 89
all 5551
imp 5552 89
imp 5553 89
imp 384 5554
imp 5555 89
imp 230 5556
imp 5557 89
imp 5549 5558
imp 5559 89
+ 517 243
= 754 5561
imp 5562 89
all 5563
imp 5564 89
imp 5565 89
all 5566
imp 5567 89
imp 5560 5568
all 5569
spec 1025 17 1538
spec 5570 132 5571
spec 5548 1 5572
mp 1085 5573 1538
mp 5530 5540 5574
mp 5498 5522 5575
mp 5412 5491 5576
mp 1131 5405 5577
mp 1069 1538 1538
intro 5579
intro 5580
mp 1071 1538 5581
intro 5582
dne 5583
= 0 132
imp 5585 89
= 2 369
imp 5587 89
all 5588
imp 5589 89
imp 3212 89
imp 5591 234
imp 102 5592
spec 215 0 1538
spec 5593 132 5594
spec 102 132 1538
mp 5590 5595 5596
refl 0
law 5598
subst 196 0 132 1538 5599
mp 1054 1538 5600
intro 5601
mp 5586 5597 5602
mp 1060 5584 5603
mp 516 1538 1538
intro 5605
intro 5606
mp 1067 5604 5607
intro 5608
dne 5609
mp 516 5578 5610
mp 1082 1538 1538
intro 5612
intro 5613
mp 1084 1538 5614
intro 5615
dne 5616
mp 1060 5617 5603
mp 955 1538 1538
intro 5619
intro 5620
mp 1080 5618 5621
intro 5622
dne 5623
mp 955 5611 5624
mp 109 1538 5625
intro 5626
= 132 1
= 1 5
mp 1073 1538 1538
intro 5630
intro 5631
mp 1084 1538 5632
intro 5633
dne 5634
mp 1054 5635 1538
refl 1
law 5637
subst 5629 1 17 5636 5638
+ 369 1037
+ 132 48
= 5640 5641
imp 5642 89
all 5643
imp 5644 89
imp 5645 89
all 5646
imp 5647 89
= 117 17
imp 5648 5649
imp 5649 5648
imp 5651 89
imp 5650 5652
+ 517 1037
= 5654 1039
imp 5655 89
all 5656
imp 5657 89
imp 5658 89
all 5659
imp 5660 89
imp 5661 5628
imp 5628 5661
imp 5663 89
imp 5662 5664
imp 5665 89
spec 1052 117 1538
spec 5666 17 5667
mp 5650 1538 1538
intro 5669
intro 5670
mp 5653 5668 5671
intro 5672
dne 5673
+ 517 69
+ 369 70
= 5675 5676
imp 5677 89
all 5678
imp 5679 89
imp 5680 89
all 5681
imp 5682 89
subst 5683 132 0 1538 1538
mp 5648 5674 5684
subst 5628 17 1 5639 5685
mp 1056 1538 1538
intro 5687
intro 5688
mp 1071 1538 5689
intro 5690
dne 5691
mp 1054 5692 1538
subst 962 117 1 5686 5693
mp 109 1538 5694
intro 5695
mp 5395 5627 5696
intro 5697
dne 5698
intro 5699
mp 1097 1538 5700
= 1123 1089
imp 5702 89
all 5703
imp 5704 89
imp 5705 89
all 5706
imp 5707 89
+ 117 1088
= 1087 5709
imp 5710 89
all 5711
imp 5712 89
imp 5713 89
all 5714
imp 5715 89
+ 132 1585
= 1584 5717
imp 5718 89
all 5719
imp 5720 89
imp 5721 89
all 5722
imp 5723 89
imp 3199 1966
imp 5724 5725
spec 5518 5 5519
spec 5726 17 5727
= 2932 5717
imp 5729 89
all 5730
imp 5731 89
imp 5732 89
all 5733
imp 5734 89
imp 3199 5735
spec 2951 5 2952
spec 5736 117 5737
mp 5420 5738 5490
mp 5716 5728 5739
refl 5
law 5741
subst 1001 5 1 1538 5742
subst 5547 1 5 5743 5574
mp 5708 5740 5744
intro 5745
mp 1098 5701 5746
intro 5747
intro 5748
intro 5749
gen 5750
gen 5751
gen 5752
gen 5753
gen 5754
mp 1108 5394 5755
intro 5756
* 0 17
+ 132 5758
= 5759 1
= 1038 1
+ 17 0
add0 17
law 5763
= 1038 118
spec 49 1 1538
refl 1039
law 5767
subst 5765 48 0 5766 5768
subst 5761 5762 17 5764 5769
subst 5760 1039 17 5770 1538
= 1 5759
+ 117 0
add0 117
law 5774
= 5759 133
spec 49 5 1538
refl 1038
law 5778
subst 5776 1037 0 5777 5779
subst 5760 5773 117 5775 5780
subst 5772 1038 117 5781 5779
subst 5628 1038 17 5771 5782
mp 5649 1538 5783
intro 5784
gen 5785
mp 1042 1538 5786
intro 5787
dne 5788
mp 37 1538 5789
intro 5790
gen 5791
mp 1045 1538 5792
intro 5793
dne 5794
intro 5795
mp 1047 1538 5796
+ 132 1037
= 5798 1039
imp 5799 89
all 5800
imp 5801 89
imp 5802 89
all 5803
imp 5804 89
+ 17 1037
= 5806 1039
imp 5807 89
all 5808
imp 5809 89
imp 5810 89
all 5811
imp 5812 89
spec 1035 0 1538
spec 5813 5 5814
subst 5805 5 1 1538 5815
intro 5816
mp 1048 5797 5817
intro 5818
gen 5819
gen 5820
mp 1053 5757 5821
intro 5822
* 17 0
+ 5 5824
+ 5 70
= 5825 5826
imp 5827 89
all 5828
imp 5829 89
spec 1032 0 1538
* 5 0
+ 1 5832
= 5833 5833
spec 5828 0 1538
refl 5833
law 5836
mp 5834 5835 5837
intro 5838
mp 5830 5831 5839
intro 5840
gen 5841
gen 5842
mp 1036 5823 5843
intro 5844
imp 908 196
+ 153 1
= 5847 132
imp 5848 89
imp 914 5849
imp 5850 89
imp 5851 89
all 5852
imp 5853 89
imp 498 5854
imp 5855 89
imp 5846 5856
imp 5857 89
imp 5858 89
all 5859
= 894 369
imp 5861 89
imp 428 5862
imp 5863 89
imp 5864 89
all 5865
imp 5866 89
imp 230 5867
imp 5868 89
imp 932 5869
imp 5870 89
imp 5871 89
all 5872
imp 5873 89
spec 940 17 1538
spec 5874 5 5875
= 794 1349
imp 5877 89
all 5878
imp 5879 89
imp 5880 89
all 5881
imp 5882 89
spec 5881 1 1538
+ 117 5824
= 5826 5885
spec 1017 0 1538
= 754 1
+ 153 17
= 5889 1
* 117 0
+ 132 5891
= 1 5892
= 5892 1
= 5892 133
mul0 17
law 5896
refl 5885
law 5898
subst 5895 5824 0 5897 5899
subst 5894 5773 117 5775 5900
subst 5893 5885 117 5901 5899
imp 908 1055
+ 243 17
= 5904 132
imp 5905 89
all 5906
imp 5907 89
imp 5908 89
imp 865 5909
imp 5910 89
imp 498 5911
imp 5912 89
imp 5903 5913
imp 5914 89
= 117 0
imp 5916 909
= 152 369
imp 5918 89
imp 955 5919
imp 5920 89
imp 5921 89
all 5922
imp 5923 89
imp 364 5924
imp 5925 89
imp 5917 5926
imp 5927 89
imp 5916 1624
+ 795 5
= 5930 369
imp 5931 89
all 5932
imp 5933 89
imp 5934 89
imp 914 5935
imp 5936 89
imp 364 5937
imp 5938 89
imp 5929 5939
imp 5940 89
imp 5941 5848
imp 5928 5942
imp 1054 909
+ 4452 1
= 5945 517
imp 5946 89
imp 1570 5947
imp 5948 89
imp 5949 89
all 5950
imp 5951 89
imp 1060 5952
imp 5953 89
imp 5944 5954
imp 5955 89
imp 1054 5464
= 1074 517
imp 5958 89
all 5959
imp 5960 89
imp 5961 89
imp 955 5962
imp 5963 89
imp 1060 5964
imp 5965 89
imp 5957 5966
imp 5967 89
imp 5968 957
imp 5956 5969
all 5970
= 915 524
imp 5972 89
imp 914 5973
imp 5974 89
imp 5975 89
all 5976
imp 5977 89
imp 498 5978
imp 5979 89
imp 910 5980
imp 5981 89
= 1 517
imp 908 5983
= 976 524
imp 5985 89
all 5986
imp 5987 89
imp 5988 89
imp 428 5989
imp 5990 89
imp 498 5991
imp 5992 89
imp 5984 5993
imp 5994 89
= 894 517
imp 5995 5996
imp 5982 5997
all 5998
all 5999
spec 999 117 1538
spec 6000 17 6001
spec 5971 1 6002
spec 5943 5 6003
mp 5858 6004 1538
mp 5915 6005 1538
subst 5890 117 5885 5902 6006
+ 4622 5
= 1 5889
= 5889 42
refl 1003
law 6011
subst 6010 70 4622 4673 6012
subst 6009 1003 6008 6013 6012
+ 5 4622
= 25 42
spec 15 5 1538
spec 6016 4622 6017
= 754 25
refl 5826
law 6020
subst 6019 70 4622 4673 6021
subst 5888 6015 6008 6018 6022
subst 5888 6008 1003 6014 6023
subst 5888 1003 5885 6007 6024
mp 5886 5887 6025
intro 6026
mp 1019 5884 6027
intro 6028
mp 5883 1538 6029
intro 6030
gen 6031
mp 5860 5876 6032
intro 6033
dne 6034
intro 6035
gen 6036
gen 6037
gen 6038
mp 1026 5845 6039
intro 6040
imp 908 89
imp 5916 908
+ 946 1
= 6044 369
imp 6045 89
imp 955 6046
imp 6047 89
imp 6048 89
all 6049
imp 6050 89
imp 364 6051
imp 6052 89
imp 6043 6053
imp 6054 89
imp 5941 919
imp 6055 6056
imp 364 6057
imp 5968 960
imp 5956 6059
imp 1060 6060
all 6061
imp 5996 89
imp 428 6063
imp 6064 89
imp 5995 6065
imp 5982 6066
imp 498 6067
all 6068
all 6069
spec 993 117 1538
spec 6070 17 6071
spec 6062 5 6072
spec 6058 1 6073
= 0 17
imp 6075 89
= 2 117
imp 6077 89
all 6078
imp 6079 89
spec 5593 17 5594
spec 102 17 1538
mp 6080 6081 6082
subst 196 0 17 1538 5599
mp 908 1538 6084
intro 6085
mp 6076 6083 6086
mp 498 6074 6087
mp 926 6088 1538
mp 987 6089 1538
mp 895 1538 1538
intro 6091
intro 6092
mp 897 6090 6093
intro 6094
dne 6095
mp 895 1538 6096
intro 6097
= 450 1
mp 975 1538 1538
intro 6100
intro 6101
mp 986 1538 6102
intro 6103
dne 6104
mp 908 6105 1538
spec 3 1 1538
= 450 13
= 353 1
= 353 4622
refl 69
law 6111
subst 6110 17 0 1538 6112
subst 6109 1037 0 5777 6113
refl 894
law 6115
subst 6108 69 0 6114 6116
subst 6099 2 1 6107 6117
subst 6099 1 117 6106 6118
mp 895 1538 6119
intro 6120
mp 6042 6098 6121
intro 6122
dne 6123
intro 6124
intro 6125
gen 6126
gen 6127
gen 6128
gen 6129
mp 1000 6041 6130
intro 6131
mp 923 1538 1538
intro 6133
intro 6134
mp 925 1538 6135
intro 6136
dne 6137
mp 498 6138 1538
= 174 132
imp 6140 89
all 6141
imp 6142 89
= 450 132
imp 6144 89
imp 6143 6145
imp 6146 89
+ 795 17
= 6148 369
imp 6149 89
all 6150
imp 6151 89
imp 6152 89
imp 6143 6153
imp 6154 89
imp 945 6150
imp 6156 89
+ 4372 1
= 6158 517
imp 6159 89
imp 1570 6160
imp 6161 89
= 117 1
= 5 17
imp 6164 89
imp 6163 6165
+ 946 5
= 6167 369
imp 6168 89
imp 516 6169
imp 6170 89
+ 4372 17
= 6172 517
imp 6173 89
imp 1553 6174
imp 6175 89
+ 767 1
= 6177 517
imp 6178 89
imp 1570 6179
imp 6180 89
= 132 5
imp 6182 963
imp 6183 89
imp 6181 6184
imp 6176 6185
= 567 524
imp 6187 89
all 6188
imp 6189 89
* 517 369
+ 6191 117
= 6192 524
imp 6193 89
imp 6190 6194
imp 6195 89
+ 1086 1
= 6197 524
imp 6198 89
imp 1629 6199
imp 6200 89
= 369 5
imp 6163 89
imp 6202 6203
imp 6204 89
imp 6201 6205
imp 6196 6206
all 6207
= 670 695
imp 6209 89
all 6210
imp 6211 89
* 524 517
+ 6213 17
= 6214 695
imp 6215 89
imp 6212 6216
imp 6217 89
+ 1583 1
= 6219 695
imp 6220 89
imp 1688 6221
imp 6222 89
= 517 5
imp 6224 963
imp 6225 89
imp 6223 6226
imp 6218 6227
all 6228
all 6229
* 695 117
+ 6231 17
= 6232 1196
imp 6233 89
imp 1262 6234
imp 6235 89
+ 1642 1
= 6237 1196
imp 6238 89
imp 1747 6239
imp 6240 89
imp 6241 965
imp 6236 6242
all 6243
all 6244
all 6245
= 947 1203
imp 6247 89
imp 945 6248
imp 6249 89
= 956 1203
imp 6251 89
imp 955 6252
imp 6253 89
imp 6254 965
imp 6250 6255
all 6256
all 6257
all 6258
all 6259
spec 972 369 1538
spec 6260 132 6261
spec 6246 117 6262
spec 6230 5 6263
spec 6208 1 6264
spec 6186 17 6265
mp 6171 6266 1538
mp 6157 6267 1538
mp 6164 1538 1538
intro 6269
intro 6270
mp 6166 6268 6271
intro 6272
dne 6273
subst 6162 5 17 6274 1538
intro 6275
mp 945 1538 1538
mp 6149 6277 1538
intro 6278
mp 6157 6276 6279
mp 951 1538 6280
intro 6281
gen 6282
mp 6151 1538 6283
intro 6284
dne 6285
intro 6286
mp 6152 1538 1538
intro 6288
intro 6289
mp 6154 1538 6290
intro 6291
dne 6292
mp 6152 6287 6293
intro 6294
mp 6143 1538 1538
intro 6296
intro 6297
mp 6154 1538 6298
intro 6299
dne 6300
mp 6143 6295 6301
intro 6302
= 5 132
imp 5916 6304
imp 364 6155
imp 6306 89
imp 6305 6307
mp 6306 1538 1538
intro 6309
intro 6310
mp 6308 1538 6311
intro 6312
dne 6313
mp 364 6314 1538
mp 6155 6303 6315
intro 6316
mp 916 1538 1538
intro 6318
intro 6319
mp 918 1538 6320
intro 6321
dne 6322
mp 916 6317 6323
intro 6324
mp 914 1538 1538
intro 6326
intro 6327
mp 918 1538 6328
intro 6329
dne 6330
mp 914 6325 6331
intro 6332
mp 919 6333 1538
mp 6147 1538 6334
intro 6335
gen 6336
mp 921 6139 6337
intro 6338
dne 6339
intro 6340
intro 6341
intro 6342
gen 6343
gen 6344
gen 6345
gen 6346
mp 994 6132 6347
intro 6348
= 369 198
imp 6350 89
all 6351
spec 342 132 1538
= 221 288
imp 6354 89
all 6355
imp 6356 89
= 221 566
imp 6358 89
all 6359
imp 6360 89
= 567 5
imp 6362 89
all 6363
imp 6364 89
imp 6365 234
imp 6361 6366
imp 113 234
imp 230 6368
all 6369
spec 130 51 1538
spec 6370 173 6371
spec 6367 132 6372
imp 102 225
spec 180 0 1538
spec 6374 17 6375
mp 6080 6376 6082
mp 6357 6373 6377
intro 6277
intro 6379
mp 950 1538 6380
intro 6381
dne 6382
mp 945 6378 6383
mp 1060 6353 6384
= 132 17
imp 961 89
imp 6386 6387
imp 6388 89
= 567 6
imp 6390 89
all 6391
imp 6392 89
* 198 132
+ 6394 117
= 6395 517
imp 6396 89
imp 6393 6397
imp 6398 89
* 198 17
+ 6400 5
= 6401 517
imp 6402 89
imp 178 6403
imp 6404 89
= 118 369
imp 6406 89
all 6407
imp 6408 89
= 4811 117
imp 6410 89
all 6411
imp 6412 89
= 3107 5
imp 6414 89
all 6415
imp 6416 89
= 8 517
imp 6418 89
all 6419
imp 6420 89
= 369 1
imp 6421 6422
imp 6417 6423
spec 219 132 1538
spec 6424 17 6425
= 670 173
imp 6427 89
all 6428
imp 6429 89
* 6 117
+ 6431 17
= 6432 524
+ 58 132
= 6434 524
imp 6435 368
imp 6433 6436
imp 6430 6437
= 567 288
imp 6439 89
all 6440
imp 6441 89
* 173 5
+ 6443 117
= 6444 695
* 173 1
+ 6446 369
= 6447 695
imp 6448 209
imp 6445 6449
imp 6442 6450
all 6451
= 1833 566
imp 6453 89
all 6454
imp 6455 89
* 288 5
+ 6457 132
= 6458 1196
= 592 1196
imp 6460 209
imp 6459 6461
imp 6456 6462
all 6463
all 6464
= 574 1203
= 577 1203
imp 6467 209
imp 6466 6468
imp 572 6469
all 6470
all 6471
all 6472
= 574 1286
= 577 1286
imp 6475 209
imp 6474 6476
imp 572 6477
all 6478
all 6479
all 6480
all 6481
spec 586 517 1538
spec 6482 1 6483
spec 6473 5 6484
spec 6465 117 6485
spec 6452 17 6486
spec 6438 132 6487
mp 178 6488 1538
mp 6402 6489 1538
mp 6396 6490 1538
mp 6413 6426 6491
= 1833 173
imp 6493 89
all 6494
imp 6495 89
* 6 369
+ 6497 132
= 6498 524
+ 58 17
= 6500 524
imp 6501 6421
imp 6499 6502
imp 6496 6503
= 1501 288
imp 6505 89
all 6506
imp 6507 89
+ 6443 369
= 6509 695
+ 6446 117
= 6511 695
imp 6512 209
imp 6510 6513
imp 6508 6514
all 6515
= 3600 566
imp 6517 89
all 6518
imp 6519 89
+ 6457 517
= 6521 1196
imp 6522 6461
imp 6520 6523
all 6524
all 6525
spec 6473 117 6484
spec 6526 5 6527
spec 6516 132 6528
spec 6504 17 6529
mp 6393 6530 1538
mp 6396 6531 1538
mp 6402 6532 1538
mp 6409 6492 6533
mp 6386 1538 6534
+ 6394 5
= 6395 6536
= 4738 42
imp 6538 6386
= 4812 13
imp 6540 6202
all 6541
spec 46 117 1538
spec 6542 5 6543
spec 6539 6394 6544
= 6498 1
= 524 1
= 6432 6500
refl 132
law 6549
subst 5464 132 17 6534 6550
refl 6401
law 6552
subst 6548 17 132 6551 6553
= 1 6432
subst 6555 6401 517 1538 6553
subst 6547 6401 6536 6554 6556
subst 6546 517 6536 6557 1538
mp 6537 6545 6558
mp 961 6535 6559
intro 6560
intro 6561
mp 6402 1538 1538
intro 6563
intro 6564
mp 6404 1538 6565
intro 6566
dne 6567
mp 6402 6562 6568
intro 6569
mp 178 1538 1538
intro 6571
intro 6572
mp 6404 1538 6573
intro 6574
dne 6575
mp 178 6570 6576
intro 6577
= 670 5
imp 6579 89
all 6580
imp 6581 89
+ 4649 17
= 6583 524
imp 6584 89
imp 6582 6585
imp 6586 89
subst 6587 369 198 1538 1538
mp 6405 6578 6588
intro 6589
mp 6396 1538 1538
intro 6591
intro 6592
mp 6398 1538 6593
intro 6594
dne 6595
mp 6396 6590 6596
intro 6597
mp 6393 1538 1538
intro 6599
intro 6600
mp 6398 1538 6601
intro 6602
dne 6603
mp 6393 6598 6604
intro 6605
= 1833 5
imp 6607 89
all 6608
imp 6609 89
+ 4638 132
= 6611 524
imp 6612 89
imp 6610 6613
imp 6614 89
subst 6615 369 198 1538 1538
mp 6399 6606 6616
mp 6389 1538 6617
intro 6618
gen 6619
mp 6352 6385 6620
intro 6621
dne 6622
intro 6623
intro 6624
gen 6625
gen 6626
gen 6627
gen 6628
gen 6629
gen 6630
mp 973 6349 6631
intro 6632
= 894 132
imp 6634 89
imp 428 6635
imp 6636 89
imp 6637 89
all 6638
imp 6639 89
imp 6640 89
all 6641
imp 6642 89
imp 234 6643
spec 906 5 1538
spec 6644 1 6645
spec 5593 1 5594
spec 102 1 1538
mp 102 6647 6648
subst 196 0 1 1538 5599
mp 196 1538 6650
intro 6651
mp 5591 6649 6652
mp 234 6646 6653
imp 5860 89
imp 5916 196
imp 960 89
all 6657
imp 6658 89
imp 364 6659
imp 6660 89
imp 6656 6661
imp 6662 89
imp 6663 89
all 6664
imp 6665 89
spec 6664 5 1538
imp 919 6055
imp 960 5956
all 6669
imp 6065 5982
all 6671
all 6672
spec 930 117 1538
spec 6673 17 6674
spec 6670 5 6675
spec 6668 1 6676
mp 898 6677 1538
mp 926 6667 6678
intro 6679
mp 6666 1538 6680
intro 6681
gen 6682
mp 900 1538 6683
intro 6684
dne 6685
mp 6655 1538 6686
intro 6687
gen 6688
mp 903 6654 6689
intro 6690
dne 6691
mp 939 1538 6692
intro 6693
= 0 0
imp 196 6695
+ 5832 1
= 6697 17
imp 6698 89
imp 384 6699
imp 6700 89
imp 6701 89
all 6702
imp 6703 89
imp 234 6704
imp 6705 89
imp 6696 6706
imp 6707 89
spec 937 0 1538
intro 5599
mp 6696 1538 6710
imp 234 5591
spec 194 0 1538
spec 6712 1 6713
mp 234 6714 1538
subst 5629 1 0 1538 5638
mp 3212 6715 6716
intro 6717
dne 6718
intro 6719
mp 6705 6711 6720
intro 6721
mp 6708 6709 6722
intro 6723
mp 939 1538 6724
intro 6725
mp 197 6694 6726
intro 6727
dne 6728
gen 6729
gen 6730
mp 941 6633 6731
intro 6732
spec 6712 17 6713
= 221 173
imp 6735 89
all 6736
imp 6737 89
imp 191 234
imp 6738 6739
spec 6370 198 6371
spec 6740 17 6741
spec 6374 1 6375
mp 102 6743 6648
mp 225 6742 6744
mp 428 1538 1538
intro 6746
intro 6747
mp 897 1538 6748
intro 6749
dne 6750
mp 428 6745 6751
mp 498 6734 6752
refl 17
law 6754
subst 974 17 0 1538 6755
mp 6075 6753 6756
intro 6757
dne 6758
intro 6759
mp 910 1538 6760
spec 920 1 1538
mp 898 6762 1538
intro 6763
intro 6764
mp 923 6761 6765
intro 6766
intro 6767
gen 6768
gen 6769
gen 6770
gen 6771
mp 931 6733 6772
intro 6773
spec 342 1 1538
mp 234 6775 1538
imp 5854 89
all 6777
imp 6778 89
imp 5867 89
all 6780
imp 6781 89
subst 1001 5 198 1538 5742
= 7 173
imp 6784 89
all 6785
imp 6786 89
+ 6446 5
= 6788 132
imp 6789 89
all 6790
imp 6791 89
imp 6792 89
imp 6787 6793
imp 6794 89
imp 6795 89
all 6796
spec 305 1 1538
spec 304 17 6798
= 7 566
imp 6800 89
all 6801
imp 6802 89
+ 6457 1
= 6804 369
imp 6805 89
imp 6803 6806
imp 6807 89
imp 6808 89
all 6809
imp 6810 89
imp 6811 89
all 6812
imp 6813 89
= 7 568
imp 6815 89
all 6816
imp 6817 89
+ 573 1
= 6819 517
imp 6820 89
imp 6818 6821
imp 6822 89
imp 6823 89
all 6824
imp 6825 89
imp 6826 89
all 6827
imp 6828 89
spec 6827 1 1538
imp 591 6790
imp 6831 89
spec 6809 5 1538
mp 591 1538 1538
mp 6789 6834 1538
intro 6835
mp 6832 6833 6836
intro 6837
mp 6811 6830 6838
intro 6839
mp 6829 1538 6840
intro 6841
gen 6842
mp 6791 1538 6843
intro 6844
dne 6845
intro 6846
mp 6792 1538 1538
intro 6848
intro 6849
mp 6794 1538 6850
intro 6851
dne 6852
mp 6792 6847 6853
intro 6854
mp 6787 1538 1538
intro 6856
intro 6857
mp 6794 1538 6858
intro 6859
dne 6860
mp 6787 6855 6861
intro 6862
mp 6795 6863 1538
mp 6814 1538 6864
intro 6865
gen 6866
mp 6797 6799 6867
intro 6868
dne 6869
subst 6782 198 5 6783 6870
mp 6779 1538 6871
intro 6872
gen 6873
mp 201 6776 6874
intro 6875
dne 6876
intro 6877
gen 6878
gen 6879
mp 907 6774 6880
intro 6881
= 5499 5717
imp 6883 89
all 6884
imp 6885 89
imp 6886 89
all 6887
+ 369 1644
= 1643 6889
imp 6890 89
all 6891
imp 6892 89
imp 6893 89
all 6894
imp 6895 89
+ 517 1703
= 1702 6897
imp 6898 89
all 6899
imp 6900 89
imp 6901 89
all 6902
imp 6903 89
* 695 138
+ 524 6905
= 6906 6889
imp 6907 89
all 6908
imp 6909 89
spec 6902 140 1538
* 524 140
+ 517 6912
* 524 25
+ 132 6914
= 6913 6915
spec 6908 25 1538
= 6906 1
* 524 117
+ 517 6919
+ 6920 1583
* 695 132
+ 524 6922
+ 6923 1317
= 6924 1
+ 369 4469
+ 6926 1583
+ 517 6231
+ 6928 1317
= 6929 1
+ 5499 4469
+ 517 1317
+ 6932 6231
= 6933 1
+ 5717 4469
+ 4517 6231
= 6936 1
* 1 524
+ 4956 132
+ 6938 6939
* 695 140
+ 369 6941
= 1 6942
= 6942 1
+ 6938 4956
+ 132 6945
* 5 695
* 117 695
+ 6947 6948
+ 369 6949
= 6950 1
+ 132 4956
+ 6938 6952
+ 369 6948
+ 6947 6954
+ 6947 1
= 6955 6956
spec 4813 4956 4814
refl 6953
law 6959
subst 6957 6952 6939 6958 6960
+ 369 6956
+ 6947 4811
= 6962 6963
+ 517 8
+ 5 3107
= 6965 6966
all 6967
spec 34 132 1538
spec 6968 6938 6969
spec 6964 4956 6970
subst 6951 6953 6940 6961 6971
= 6942 4811
= 6941 1
* 524 42
* 695 852
= 6976 1
+ 1585 4469
+ 1642 6231
= 6979 1
+ 6938 4469
+ 6947 6231
= 6982 6956
* 1 695
= 1644 6984
spec 66 524 1538
spec 6985 17 6986
refl 6981
law 6988
subst 6983 4469 4956 6987 6989
+ 1 6231
= 6979 6991
spec 6985 1 6986
refl 6978
law 6994
subst 6992 1585 6938 6993 6995
subst 6980 6981 6945 6990 6996
* 695 8
+ 1642 1644
= 6998 6999
* 1196 8
+ 1701 1703
= 7001 7002
all 7003
spec 74 524 1538
spec 7004 1 7005
spec 7000 17 7006
subst 6977 6978 6945 6997 7007
= 6941 1644
= 118 5296
spec 15 17 1538
spec 7010 1 7011
refl 6914
law 7013
subst 7009 25 42 7012 7014
subst 6974 6975 6945 7008 7015
refl 6915
law 7017
subst 6973 6914 6945 7016 7018
subst 6944 6946 6940 6972 7019
subst 6943 6915 6940 7020 7018
+ 6938 132
+ 7022 4956
+ 6947 369
+ 7024 6948
= 7025 1
+ 7024 1
= 7027 6963
* 17 1196
+ 7029 5
+ 7030 1
+ 7029 8
= 7031 7032
all 7033
spec 23 6938 1538
spec 7034 132 7035
spec 7028 4956 7036
subst 7026 6953 6940 6961 7037
+ 7022 4469
+ 7024 6231
= 7040 7027
refl 7039
law 7042
subst 7041 4469 4956 6987 7043
= 6936 6991
= 4517 1
+ 132 6938
spec 4813 6938 4814
= 4517 4811
refl 5717
law 7050
subst 7049 1585 6938 6993 7051
subst 7046 7047 7022 7048 7052
refl 6935
law 7054
subst 7045 5717 7022 7053 7055
subst 6937 7039 7023 7044 7056
subst 6937 7023 6940 7038 7057
subst 6937 6940 6915 7021 7058
= 6933 6991
refl 6931
law 7061
subst 7060 5499 5717 1538 7062
subst 6934 6935 6915 7059 7063
* 5 524
+ 4956 369
+ 7065 7066
= 1 6933
+ 7065 369
+ 7069 4956
* 17 695
+ 7071 517
+ 7072 6948
= 7073 1
+ 369 4956
+ 7065 7075
+ 517 6948
+ 7071 7077
+ 7071 1
= 7078 7079
+ 1 517
= 3107 7081
spec 15 369 1538
spec 7082 4956 7083
refl 7076
law 7085
subst 7080 7075 7066 7084 7086
+ 7072 1
+ 7071 3107
= 7088 7089
* 117 1196
+ 7091 5
+ 7092 1
+ 7091 8
= 7093 7094
all 7095
spec 23 7065 1538
spec 7096 369 7097
spec 7090 4956 7098
subst 7074 7076 7067 7087 7099
+ 7069 4469
+ 7072 6231
= 7102 7088
refl 7101
law 7104
subst 7103 4469 4956 6987 7105
= 6932 1
+ 369 7065
spec 7082 7065 7083
= 6932 3107
spec 6985 5 6986
refl 5499
law 7112
subst 7110 1583 7065 7111 7113
subst 7107 7108 7069 7109 7114
subst 7060 5499 7069 7115 7062
subst 6934 7101 7070 7106 7116
subst 6934 7070 7067 7100 7117
subst 7068 6931 7067 7118 7062
+ 7066 7065
+ 6948 517
+ 7121 7071
= 7122 1
+ 4956 7069
+ 6948 7079
+ 6948 1
+ 7071 7126
= 7125 7127
* 132 1196
+ 7129 8
+ 7129 1
+ 5 7131
= 7130 7132
all 7133
spec 34 4956 1538
spec 7134 7065 7135
spec 7128 369 7136
+ 4956 7108
+ 517 7071
+ 6948 7139
= 7140 7126
refl 7138
law 7142
subst 7141 7108 7069 7109 7143
+ 7121 1
+ 6948 3107
= 7145 7146
+ 7129 5
+ 7148 1
= 7149 7130
all 7150
spec 23 4956 1538
spec 7151 369 7152
spec 7147 7065 7153
subst 7123 7138 7124 7144 7154
subst 7123 7124 7067 7137 7155
+ 7066 1583
+ 7121 1317
= 7158 7145
refl 7157
law 7160
subst 7159 1583 7065 7111 7161
+ 1 1317
= 6929 7163
= 6928 1
= 6928 3107
refl 6926
law 7167
subst 7166 4469 4956 6987 7168
subst 7165 7075 7066 7084 7169
refl 6927
law 7171
subst 7164 6926 7066 7170 7172
subst 6930 7157 7120 7162 7173
subst 6930 7120 7067 7156 7174
subst 6930 7067 6931 7119 7175
subst 6930 6931 6915 7064 7176
= 6924 7163
refl 6921
law 7179
subst 7178 6920 6926 1538 7180
subst 6925 6927 6915 7177 7181
+ 5008 517
+ 7065 7183
= 1 6924
+ 7183 7065
* 132 695
+ 7187 524
+ 7188 7071
= 7189 1
+ 7065 517
+ 5008 7191
+ 7187 7079
+ 7187 1
+ 7071 7194
= 7193 7195
* 369 1196
+ 7197 8
+ 7197 1
+ 5 7199
= 7198 7200
all 7201
spec 34 5008 1538
spec 7202 7065 7203
spec 7196 517 7204
+ 517 7065
+ 5008 7206
+ 524 7071
+ 7187 7208
= 7209 7194
+ 1 524
= 4249 7211
spec 15 517 1538
spec 7212 7065 7213
refl 7207
law 7215
subst 7210 7206 7191 7214 7216
+ 7188 1
+ 7187 4249
= 7218 7219
+ 7197 5
+ 7221 1
= 7222 7198
all 7223
spec 23 5008 1538
spec 7224 517 7225
spec 7220 7065 7226
subst 7190 7207 7192 7217 7227
subst 7190 7192 7184 7205 7228
+ 7183 1583
+ 7188 1317
= 7231 7218
refl 7230
law 7233
subst 7232 1583 7065 7111 7234
= 6923 1
+ 517 5008
spec 7212 5008 7213
= 6923 4249
spec 6985 117 6986
refl 6920
law 7241
subst 7239 6919 5008 7240 7242
subst 7236 7237 7183 7238 7243
subst 7178 6920 7183 7244 7180
subst 6925 7230 7186 7235 7245
subst 6925 7186 7184 7229 7246
subst 7185 6921 7184 7247 7180
+ 7065 5008
+ 517 7249
+ 7071 7187
+ 524 7251
= 7252 1
+ 7065 7237
+ 524 7187
+ 7071 7255
= 7256 7079
refl 7254
law 7258
subst 7257 7237 7183 7238 7259
+ 524 7079
+ 7071 4249
= 7261 7262
+ 695 8
+ 5 4264
= 7264 7265
all 7266
spec 34 517 1538
spec 7267 7065 7268
spec 7263 5008 7269
subst 7253 7254 7184 7260 7270
= 6906 4249
= 6905 1
* 524 852
* 695 766
= 7275 1
+ 1583 6919
+ 1317 6922
= 7278 1
+ 7065 6919
+ 7071 6922
= 7281 7079
refl 7280
law 7283
subst 7282 6919 5008 7240 7284
+ 1 6922
= 7278 7286
refl 7277
law 7288
subst 7287 1583 7065 7111 7289
subst 7279 7280 7249 7285 7290
* 695 25
+ 1317 1644
= 7292 7293
spec 7004 5 7005
spec 7294 117 7295
subst 7276 7277 7249 7291 7296
= 6905 1644
spec 4739 5 4740
refl 6912
law 7300
subst 7298 140 852 7299 7301
subst 7273 7274 7249 7297 7302
refl 6913
law 7304
subst 7272 6912 7249 7303 7305
subst 6918 7250 7184 7271 7306
subst 6918 7184 6921 7248 7307
subst 6918 6921 6915 7182 7308
mp 6916 6917 7309
intro 7310
mp 6910 6911 7311
intro 7312
mp 6904 1538 7313
intro 7314
gen 7315
mp 6885 1538 7316
intro 7317
dne 7318
mp 6896 1538 7319
intro 7320
gen 7321
mp 6888 1538 7322
intro 7323
dne 7324
mp 5724 1538 7325
intro 7326
gen 7327
mp 783 1538 7328
intro 7329
dne 7330
mp 5716 1538 7331
intro 7332
gen 7333
mp 786 1538 7334
intro 7335
dne 7336
intro 7337
intro 7338
gen 7339
gen 7340
gen 7341
gen 7342
mp 893 6882 7343
intro 7344
imp 269 962
imp 126 7346
spec 219 5 1538
spec 7347 1 7348
+ 5 132
= 670 7350
imp 7351 89
all 7352
imp 7353 89
imp 7354 126
imp 887 7355
+ 5 369
= 174 7357
imp 7358 89
all 7359
imp 7360 89
imp 7361 113
imp 1131 7362
all 7363
spec 860 17 1538
spec 7364 5 7365
spec 7356 1 7366
mp 803 7367 1538
= 118 852
imp 7369 89
all 7370
imp 7371 89
= 670 132
imp 7373 89
all 7374
imp 7375 89
imp 640 6582
imp 7376 7377
= 567 17
imp 7379 89
all 7380
imp 7381 89
imp 113 6365
imp 7382 7383
all 7384
spec 130 6 1538
spec 7385 17 7386
spec 7378 42 7387
mp 865 7388 1538
spec 7370 1 1538
mp 6016 7390 7012
intro 7391
mp 7372 7389 7392
mp 856 7368 7393
mp 113 7349 7394
= 7 769
imp 7396 89
all 7397
imp 7398 89
= 174 7350
imp 7400 89
all 7401
imp 7402 89
imp 7403 113
imp 880 7404
spec 7364 1 7365
spec 7405 5 7406
+ 17 767
+ 132 770
= 7408 7409
imp 7410 89
all 7411
imp 7412 89
imp 7413 89
all 7414
imp 7415 89
imp 887 7416
= 5523 5709
imp 7418 89
all 7419
imp 7420 89
imp 7421 89
all 7422
imp 7423 89
imp 1131 7424
all 7425
spec 815 17 1538
spec 7426 5 7427
spec 7417 1 7428
mp 803 7429 1538
mp 812 7407 7430
= 118 769
imp 7432 89
all 7433
imp 7434 89
imp 640 191
imp 6143 7436
+ 5 17
= 670 17
imp 7439 89
all 7440
imp 7441 89
imp 113 6582
imp 7442 7443
all 7444
spec 130 198 1538
spec 7445 17 7446
spec 7437 7438 7447
mp 428 7448 1538
= 18 7438
spec 7433 5 1538
spec 7010 5 7011
mp 7450 7451 7452
intro 7453
mp 7435 7449 7454
mp 7399 7431 7455
mp 209 7395 7456
intro 7457
intro 7458
intro 7459
gen 7460
gen 7461
gen 7462
mp 871 7345 7463
intro 7464
= 174 17
imp 7466 89
all 7467
imp 7468 89
spec 186 5 1538
+ 852 1
= 7471 17
imp 7472 89
all 7473
imp 7474 89
= 670 766
imp 7476 89
all 7477
imp 7478 89
+ 766 1
= 7480 5
imp 7481 89
all 7482
imp 7483 89
imp 7484 6582
imp 7479 7485
spec 7385 42 7386
spec 7486 5 7487
mp 856 7488 1538
imp 191 7484
imp 880 7490
+ 5172 1
= 7492 5
imp 7493 89
all 7494
imp 7495 89
imp 191 7496
imp 1131 7497
all 7498
spec 850 17 1538
spec 7499 1 7500
spec 7491 5 7501
mp 812 7502 7430
imp 277 428
spec 564 5 1538
spec 7504 1 7505
mp 205 7506 1538
mp 384 7503 7507
mp 7475 7489 7508
mp 7469 7470 7509
intro 7510
dne 7511
intro 7512
intro 7513
gen 7514
gen 7515
gen 7516
mp 861 7465 7517
intro 7518
= 25 173
imp 7520 89
all 7521
imp 7522 89
= 118 288
imp 7524 89
all 7525
imp 7526 89
imp 6582 126
imp 7527 7528
= 133 17
imp 7530 89
all 7531
imp 7532 89
imp 113 640
imp 7533 7534
all 7535
spec 130 5 1538
spec 7536 6 7537
spec 7529 1 7538
spec 107 5 1538
mp 7523 7539 7540
mp 191 7541 1538
= 5250 17
imp 7543 89
all 7544
imp 7545 89
= 164 17
imp 7547 89
all 7548
imp 7549 89
= 5250 140
imp 7551 89
all 7552
imp 7553 89
+ 132 369
+ 7555 1
= 7556 138
imp 7557 89
all 7558
imp 7559 89
= 139 5
imp 7561 89
all 7562
imp 7563 89
= 7556 5
imp 7565 89
all 7566
imp 7567 89
imp 7564 7568
imp 7560 7569
+ 369 517
+ 7571 1
= 7572 17
imp 7573 89
all 7574
imp 7575 89
= 7572 5
imp 7577 89
all 7578
imp 7579 89
imp 113 7580
imp 7576 7581
all 7582
spec 130 769 1538
spec 7583 25 7584
spec 7570 5 7585
= 118 117
imp 7587 89
all 7588
imp 7589 89
= 133 132
imp 7591 89
all 7592
imp 7593 89
= 4811 5
imp 7595 89
all 7596
imp 7597 89
= 7556 5253
imp 7599 89
all 7600
imp 7601 89
imp 7598 7602
imp 7594 7603
= 4811 369
imp 7605 89
all 7606
imp 7607 89
+ 5122 1
= 7609 480
imp 7610 89
all 7611
imp 7612 89
imp 113 7613
imp 7608 7614
all 7615
= 3107 117
imp 7617 89
all 7618
imp 7619 89
+ 5120 1
= 7621 140
imp 7622 89
all 7623
imp 7624 89
imp 113 7625
imp 7620 7626
all 7627
all 7628
spec 149 17 1538
spec 7629 17 7630
spec 7616 117 7631
spec 7604 1 7632
spec 97 17 1538
mp 7590 7633 7634
= 795 5
imp 7636 89
all 7637
imp 7638 89
= 770 5
imp 7640 89
all 7641
imp 7642 89
imp 197 7598
imp 7643 7644
spec 728 117 1538
spec 7645 1 7646
+ 138 770
= 779 7648
imp 7649 89
all 7650
imp 7651 89
imp 7652 89
all 7653
imp 7654 89
imp 7655 7639
imp 7639 7655
imp 7657 89
imp 7656 7658
+ 5122 1088
= 1087 7660
imp 7661 89
all 7662
imp 7663 89
imp 7664 89
all 7665
imp 7666 89
imp 7667 7643
imp 7643 7667
imp 7669 89
imp 7668 7670
imp 7671 89
+ 825 1585
= 3033 7673
imp 7674 89
all 7675
imp 7676 89
imp 7677 89
all 7678
imp 7679 89
= 1088 5
imp 7681 89
all 7682
imp 7683 89
imp 7680 7684
imp 7684 7680
imp 7686 89
imp 7685 7687
imp 7688 89
all 7689
spec 840 117 1538
spec 7690 17 7691
spec 7672 1 7692
mp 7656 1538 1538
intro 7694
intro 7695
mp 7659 7693 7696
intro 7697
dne 7698
= 1 140
refl 25
law 7701
subst 7700 25 5 1538 7702
subst 5412 5 25 7703 1538
mp 7655 7699 7704
mp 7639 7647 7705
mp 197 7706 1538
mp 640 7635 7707
mp 7554 7586 7708
= 140 1
imp 7710 7564
spec 115 25 1538
spec 7711 5 7712
mp 110 7713 1538
mp 7550 7709 7714
intro 7715
imp 6365 6203
spec 194 17 1538
spec 7717 5 7718
mp 7442 7719 1538
= 5773 1
= 5773 118
refl 5762
law 7723
subst 7722 0 1 6716 7724
subst 7721 25 5 1538 7725
= 1 5773
subst 7727 5762 17 5764 7724
subst 6163 5762 5 7726 7728
mp 37 7720 7729
intro 7730
mp 197 7716 7731
mp 7546 1538 7732
intro 7733
gen 7734
mp 112 7542 7735
intro 7736
dne 7737
intro 7738
intro 7739
gen 7740
gen 7741
gen 7742
mp 851 7519 7743
intro 7744
+ 0 795
= 804 7746
imp 7747 89
all 7748
imp 7749 89
imp 7750 89
all 7751
imp 7752 89
+ 0 770
= 7408 7754
imp 7755 89
all 7756
imp 7757 89
imp 7758 89
all 7759
imp 7760 89
imp 7761 7639
spec 764 17 1538
spec 7762 1 7763
+ 825 793
+ 5773 795
= 7765 7766
imp 7767 89
all 7768
imp 7769 89
imp 7770 89
all 7771
imp 7772 89
+ 769 767
+ 5762 770
= 7774 7775
imp 7776 89
all 7777
imp 7778 89
imp 7779 89
all 7780
imp 7781 89
= 872 7754
imp 7783 89
all 7784
imp 7785 89
imp 7786 89
all 7787
imp 7788 89
imp 7782 7789
+ 766 1086
+ 769 1088
= 7791 7792
imp 7793 89
all 7794
imp 7795 89
imp 7796 89
all 7797
imp 7798 89
= 4605 5709
imp 7800 89
all 7801
imp 7802 89
imp 7803 89
all 7804
imp 7805 89
imp 7799 7806
all 7807
imp 5170 4506
all 7809
all 7810
spec 791 17 1538
spec 7811 1 7812
spec 7808 0 7813
spec 7790 5 7814
+ 3980 767
= 7816 873
imp 7817 89
all 7818
imp 7819 89
imp 7820 89
all 7821
imp 7822 89
+ 5 0
= 1 5762
add0 5
law 7826
refl 7824
law 7828
subst 7825 7824 5 7827 7829
refl 8
law 7831
spec 7417 8 7428
mp 833 7833 1538
subst 7416 8 8 7832 7834
subst 7823 5 7824 7830 7835
mp 7773 7815 7836
mp 7753 7764 7837
intro 7838
mp 834 1538 7839
= 7765 805
imp 7841 89
all 7842
imp 7843 89
imp 7844 89
all 7845
imp 7846 89
+ 3980 770
= 7408 7848
imp 7849 89
all 7850
imp 7851 89
imp 7852 89
all 7853
imp 7854 89
imp 7823 7855
spec 7426 8 7427
spec 7856 5 7857
+ 132 0
+ 7859 770
= 7408 7860
imp 7861 89
all 7862
imp 7863 89
imp 7864 89
all 7865
imp 7866 89
imp 7789 7782
imp 7806 7799
all 7869
all 5171
all 7871
spec 820 17 1538
spec 7872 1 7873
spec 7870 0 7874
spec 7868 5 7875
imp 7639 7761
spec 823 17 1538
spec 7877 1 7878
mp 743 7879 1538
mp 7753 7876 7880
subst 7867 8 8 7832 7881
subst 7823 7824 5 7827 7882
mp 7847 7858 7883
intro 7884
mp 835 7840 7885
intro 7886
gen 7887
gen 7888
gen 7889
mp 841 7745 7890
intro 7891
= 794 7746
imp 7893 89
all 7894
imp 7895 89
imp 7896 89
all 7897
imp 7898 89
+ 17 5891
= 7900 755
imp 7901 89
all 7902
imp 7903 89
spec 7897 0 1538
+ 0 70
= 5825 7906
spec 7902 1 1538
= 7900 1
= 153 1
+ 0 153
= 1 7911
= 7911 1
+ 0 4622
spec 3 4622 1538
= 7911 2
refl 7906
law 7917
subst 7916 70 4622 4673 7918
subst 7913 7914 4622 7915 7919
subst 7912 7906 4622 7920 7918
subst 7910 4622 7906 7921 4673
= 1 153
refl 70
law 7924
subst 7923 70 5 1538 7925
subst 962 70 7906 7922 7926
= 7900 25
refl 5825
law 7929
subst 7928 5824 0 5897 7930
subst 7909 7824 5 7827 7931
subst 7909 5 7906 7927 7932
mp 7907 7908 7933
intro 7934
mp 7904 7905 7935
intro 7936
mp 7899 1538 7937
intro 7938
gen 7939
mp 724 1538 7940
intro 7941
dne 7942
intro 7943
gen 7944
gen 7945
mp 824 7892 7946
intro 7947
+ 5335 1086
+ 5229 1088
= 7949 7950
imp 7951 89
all 7952
imp 7953 89
imp 7954 89
all 7955
imp 7956 89
+ 132 517
+ 7958 1583
+ 7555 1585
= 7959 7960
imp 7961 89
all 7962
imp 7963 89
imp 7964 89
all 7965
imp 7966 89
= 5358 7950
imp 7968 89
all 7969
imp 7970 89
spec 7965 5 1538
spec 7969 1 1538
= 5358 1
+ 17 779
+ 117 4601
= 7976 1
+ 17 780
+ 117 4605
= 7979 1
= 1 5262
= 5262 1
subst 7982 5228 5225 5261 5266
subst 7981 771 5225 7983 5265
= 7979 118
refl 7978
law 7986
subst 7985 780 4683 4746 7987
subst 7980 5232 5225 5242 7988
subst 7980 5225 771 7984 7989
= 7976 118
refl 7975
law 7992
subst 7991 779 780 1538 7993
subst 7977 7978 771 7990 7994
= 1 7976
subst 7991 779 4761 4821 7993
subst 7977 5338 5308 5343 7997
subst 7996 7975 5308 7998 7993
subst 7974 5334 5308 5357 5362
subst 7974 5308 7975 7999 8000
subst 7974 7975 771 7995 8001
mp 772 7973 8002
intro 8003
mp 7971 7972 8004
intro 8005
mp 7967 1538 8006
intro 8007
gen 8008
mp 783 1538 8009
intro 8010
dne 8011
mp 7957 1538 8012
intro 8013
gen 8014
mp 786 1538 8015
intro 8016
dne 8017
intro 8018
gen 8019
gen 8020
gen 8021
gen 8022
mp 821 7948 8023
intro 8024
= 872 7409
imp 8026 89
all 8027
imp 8028 89
imp 8029 89
all 8030
imp 8031 89
= 4605 5413
imp 8033 89
all 8034
imp 8035 89
imp 8036 89
all 8037
imp 8038 89
spec 8037 1 1538
= 796 794
spec 8027 5 1538
+ 132 4452
= 1 8043
refl 794
law 8045
subst 8044 794 796 1538 8046
mp 8041 8042 8047
intro 8048
mp 8029 8040 8049
intro 8050
mp 8039 1538 8051
intro 8052
gen 8053
mp 799 1538 8054
intro 8055
dne 8056
mp 8032 1538 8057
intro 8058
gen 8059
mp 802 1538 8060
intro 8061
dne 8062
intro 8063
gen 8064
gen 8065
gen 8066
mp 816 8025 8067
intro 8068
= 4601 1089
imp 8070 89
all 8071
imp 8072 89
spec 1591 5 1538
spec 8071 1 1538
= 7975 7978
+ 1 4601
+ 1 4605
= 8077 8078
= 4601 4605
imp 8079 8080
+ 1 6920
= 8082 13
= 6920 5
imp 8083 8084
all 8085
spec 46 779 1538
spec 8086 780 8087
spec 8081 17 8088
= 1 7979
subst 8090 7978 5225 7989 7987
subst 7982 5225 7978 8091 7983
subst 7974 771 7978 8092 1538
= 1 5358
subst 8094 768 5308 8000 5361
subst 7977 5308 768 8095 7998
subst 7977 768 7978 8093 8096
mp 8076 8089 8097
mp 781 8075 8098
intro 8099
mp 8073 8074 8100
intro 8101
mp 1593 1538 8102
intro 8103
gen 8104
mp 774 1538 8105
intro 8106
dne 8107
mp 1096 1538 8108
intro 8109
gen 8110
mp 777 1538 8111
intro 8112
dne 8113
intro 8114
gen 8115
gen 8116
gen 8117
gen 8118
mp 792 8069 8119
intro 8120
= 795 117
imp 8122 89
all 8123
imp 8124 89
+ 117 151
= 795 8126
imp 8127 89
all 8128
imp 8129 89
= 795 151
imp 8131 89
all 8132
imp 8133 89
= 770 5253
imp 8135 89
all 8136
imp 8137 89
= 770 132
imp 8139 89
all 8140
imp 8141 89
imp 8138 8142
imp 7643 8143
= 1088 18
imp 8145 89
all 8146
imp 8147 89
= 1088 17
imp 8149 89
all 8150
imp 8151 89
imp 8148 8152
imp 7684 8153
all 8154
spec 752 117 1538
spec 8155 17 8156
spec 8144 153 8157
= 153 153
spec 8132 5 1538
refl 153
law 8161
mp 8159 8160 8162
intro 8163
mp 8134 8158 8164
= 243 754
spec 8128 1 1538
= 793 1
= 1 8126
refl 754
law 8170
subst 8169 754 755 1538 8171
+ 0 793
= 1 8173
= 8173 1
+ 0 4649
spec 3 4649 1538
= 8173 2
spec 4920 1 4921
refl 755
law 8180
subst 8178 243 4649 8179 8181
subst 8175 8176 4649 8177 8182
subst 8174 755 4649 8183 8181
subst 8168 4649 755 8184 8179
subst 8168 755 754 8172 8185
mp 8166 8167 8186
intro 8187
mp 8130 8165 8188
mp 8125 1538 8189
intro 8190
gen 8191
mp 758 1538 8192
intro 8193
dne 8194
mp 247 1538 8195
intro 8196
gen 8197
mp 761 1538 8198
intro 8199
dne 8200
intro 8201
gen 8202
gen 8203
mp 765 8121 8204
intro 8205
= 243 7438
imp 8207 89
all 8208
imp 8209 89
= 795 17
imp 8211 89
all 8212
imp 8213 89
= 795 18
imp 8215 89
all 8216
imp 8217 89
imp 8218 7639
imp 8214 8219
= 770 17
imp 8221 89
all 8222
imp 8223 89
= 770 18
imp 8225 89
all 8226
imp 8227 89
imp 8228 7643
imp 8224 8229
all 8230
spec 747 17 1538
spec 8231 1 8232
spec 8220 5 8233
mp 743 8234 1538
spec 6016 1 6017
subst 7639 8 13 8236 1538
mp 8210 8235 8237
intro 8238
intro 8239
gen 8240
gen 8241
gen 8242
mp 753 8206 8243
intro 8244
= 795 825
imp 8246 89
all 8247
= 770 117
imp 8249 89
all 8250
imp 8251 89
+ 3980 1
= 8253 132
imp 8254 89
all 8255
imp 8256 89
spec 92 132 1538
subst 7684 0 17 6756 8258
intro 8259
= 118 0
imp 8261 89
all 8262
imp 8263 89
spec 734 17 1538
+ 0 132
= 5250 8266
imp 8267 89
all 8268
imp 8269 89
+ 0 5
= 5254 8271
imp 8272 89
all 8273
imp 8274 89
= 133 0
imp 8276 89
all 8277
imp 8278 89
imp 8275 8279
+ 480 1
= 8281 18
imp 8282 89
all 8283
imp 8284 89
= 4811 17
imp 8286 89
all 8287
imp 8288 89
imp 8285 8289
all 8290
spec 171 17 1538
spec 8291 0 8292
spec 8280 117 8293
= 8253 8266
imp 8295 89
all 8296
imp 8297 89
= 5250 3980
imp 8299 89
all 8300
imp 8301 89
= 7556 5072
imp 8303 89
all 8304
imp 8305 89
+ 5072 1
= 8307 5
imp 8308 89
all 8309
imp 8310 89
imp 8311 7568
imp 8306 8312
+ 0 117
spec 7583 825 7584
spec 8313 8314 8315
= 769 825
= 5229 1
imp 8318 7568
spec 115 769 1538
spec 8319 825 8320
= 1 3980
refl 825
law 8323
subst 8322 825 769 5269 8324
mp 8317 8321 8325
mp 8302 8316 8326
= 133 8266
imp 8328 89
all 8329
imp 8330 89
= 8307 369
imp 8332 89
all 8333
imp 8334 89
imp 7598 8311
imp 8335 8336
+ 517 369
+ 8338 1
= 8339 17
imp 8340 89
all 8341
imp 8342 89
= 8339 5
imp 8344 89
all 8345
imp 8346 89
imp 113 8347
imp 8343 8348
all 8349
spec 130 825 1538
spec 8350 117 8351
spec 8337 8314 8352
mp 8257 8353 1538
= 117 8314
imp 5628 7598
spec 115 117 1538
spec 8356 8314 8357
= 1 8266
spec 3 117 1538
refl 8314
law 8361
subst 8359 8314 117 8360 8362
mp 8355 8358 8363
mp 8331 8354 8364
mp 8298 8327 8365
mp 8270 8294 8366
mp 8264 8265 8367
mp 908 8260 8368
intro 8369
= 6177 132
imp 8371 89
all 8372
imp 8373 89
= 8253 767
imp 8375 89
all 8376
imp 8377 89
= 8307 4450
imp 8379 89
all 8380
imp 8381 89
+ 4450 1
= 8383 5
imp 8384 89
all 8385
imp 8386 89
imp 8387 8311
imp 8382 8388
spec 8350 795 8351
spec 8389 117 8390
= 825 795
= 3980 1
imp 8393 8311
spec 115 825 1538
spec 8394 795 8395
= 1 767
refl 795
law 8398
subst 8397 795 825 1538 8399
mp 8392 8396 8400
mp 8378 8391 8401
= 5945 132
imp 8403 89
all 8404
imp 8405 89
= 6177 4452
imp 8407 89
all 8408
imp 8409 89
= 8383 4628
imp 8411 89
all 8412
imp 8413 89
+ 4628 1
= 8415 5
imp 8416 89
all 8417
imp 8418 89
imp 8419 8387
imp 8414 8420
+ 6919 1
= 8422 17
imp 8423 89
all 8424
imp 8425 89
= 8422 5
imp 8427 89
all 8428
imp 8429 89
imp 113 8430
imp 8426 8431
all 8432
spec 130 795 1538
spec 8433 793 8434
spec 8421 117 8435
= 8383 1086
imp 8437 89
all 8438
imp 8439 89
imp 113 8440
imp 3111 8441
= 4249 524
imp 8443 89
all 8444
imp 8445 89
+ 4469 1
= 8447 1583
imp 8448 89
all 8449
imp 8450 89
imp 113 8451
imp 8446 8452
all 8453
= 4264 117
imp 8455 89
all 8456
imp 8457 89
+ 1317 1
= 8459 153
imp 8460 89
all 8461
imp 8462 89
imp 113 8463
imp 8458 8464
all 8465
all 8466
spec 162 132 1538
spec 8467 132 8468
spec 8454 1 8469
spec 8442 5 8470
spec 97 132 1538
mp 7608 8471 8472
imp 277 269
spec 211 5 1538
spec 8474 1 8475
mp 205 8476 1538
mp 209 8473 8477
mp 8410 8436 8478
= 793 117
= 4452 1
imp 8481 8419
spec 115 793 1538
spec 8482 117 8483
mp 8480 8484 1538
mp 8406 8479 8485
mp 8374 8402 8486
mp 8257 8370 8487
mp 8252 1538 8488
intro 8489
= 1088 132
imp 8491 89
all 8492
imp 8493 89
spec 8492 1 1538
= 7409 3980
= 5267 4738
= 1086 132
imp 8497 8498
+ 1 4469
= 8500 13
= 4469 5
imp 8501 8502
all 8503
spec 46 770 1538
spec 8504 117 8505
spec 8499 132 8506
= 1087 1
+ 4452 770
+ 4628 1086
= 8510 1
* 369 25
* 517 140
= 8513 1
= 8513 1088
refl 8512
law 8516
subst 8515 25 5 1538 8517
subst 8514 767 3980 1538 8518
= 1 8513
* 517 118
+ 4628 1088
= 8521 8522
* 524 8
+ 1583 1585
= 8524 8525
all 8526
spec 74 369 1538
spec 8527 17 8528
spec 8523 1 8529
subst 8520 8512 8509 8530 8517
subst 8511 8512 3980 8519 8531
= 1087 5267
= 1 4628
refl 4452
law 8535
subst 8534 4452 132 1538 8536
refl 7409
law 8538
subst 8533 132 4452 8537 8539
subst 8508 8509 3980 8532 8540
mp 8496 8507 8541
mp 8249 8495 8542
intro 8543
mp 8494 1538 8544
intro 8545
gen 8546
mp 112 1538 8547
intro 8548
dne 8549
mp 8252 1538 8550
intro 8551
mp 205 8490 8552
intro 8553
dne 8554
mp 8252 1538 8555
intro 8556
gen 8557
mp 8248 1538 8558
intro 8559
dne 8560
mp 8214 1538 8561
intro 8562
gen 8563
mp 246 1538 8564
intro 8565
dne 8566
intro 8567
intro 8568
gen 8569
gen 8570
gen 8571
mp 748 8245 8572
intro 8573
spec 219 1 1538
spec 218 0 8575
mp 733 8576 1538
mp 102 8577 6648
intro 8578
gen 8579
mp 735 8574 8580
intro 8581
= 5847 17
imp 8583 89
all 8584
imp 8585 89
= 118 153
imp 8587 89
all 8588
imp 8589 89
= 133 151
imp 8591 89
all 8592
imp 8593 89
= 152 5
imp 8595 89
all 8596
imp 8597 89
imp 8598 640
imp 8594 8599
imp 113 7598
imp 8289 8601
all 8602
spec 130 17 1538
spec 8603 70 8604
spec 8600 5 8605
= 133 793
imp 8607 89
all 8608
imp 8609 89
imp 234 8610
spec 264 17 1538
spec 8611 1 8612
mp 234 8613 6653
mp 8590 8606 8614
imp 7910 8598
spec 115 70 1538
spec 8616 5 8617
mp 722 8618 1538
mp 8586 8615 8619
intro 8620
= 153 243
subst 8622 1 0 1538 7925
subst 7910 5824 0 5897 8623
subst 962 70 0 8624 7926
mp 909 1538 8625
intro 8626
mp 197 8621 8627
mp 122 1538 8628
intro 8629
gen 8630
mp 724 1538 8631
intro 8632
dne 8633
intro 8634
intro 8635
gen 8636
gen 8637
mp 729 8582 8638
intro 8639
imp 368 273
imp 234 8641
all 8642
= 7609 5
imp 8644 89
all 8645
imp 8646 89
imp 8647 89
imp 8643 8648
imp 8649 89
imp 8650 89
imp 234 8651
imp 8652 89
imp 8653 89
all 8654
+ 517 117
+ 8656 1
= 8657 5
imp 8658 89
all 8659
imp 8660 89
imp 8661 89
imp 276 8662
imp 8663 89
imp 8664 89
imp 234 8665
imp 8666 89
imp 8667 89
all 8668
imp 8669 89
spec 286 118 1538
spec 8670 5 8671
* 568 5
s 8673
= 567 8674
imp 8675 89
all 8676
imp 8677 89
* 1 8674
+ 8679 132
= 17 8680
imp 8681 89
all 8682
imp 8683 89
imp 8684 89
imp 8678 8685
imp 8686 89
* 173 695
s 8688
= 7 8689
imp 8690 89
all 8691
imp 8692 89
* 1 8689
+ 8694 5
= 1196 8695
imp 8696 89
all 8697
imp 8698 89
imp 8699 89
imp 8693 8700
imp 8701 89
imp 8702 330
imp 1611 8703
all 8704
all 8705
imp 8706 89
imp 8687 8707
imp 8708 89
imp 8709 89
all 8710
imp 8711 89
imp 8712 89
all 8713
imp 8714 89
imp 704 655
imp 688 8716
all 8717
all 8718
imp 8719 89
all 8720
= 8 369
imp 8722 89
all 8723
imp 8724 89
imp 8725 273
imp 234 8726
all 8727
imp 8702 655
imp 1611 8729
all 8730
all 8731
imp 8732 89
all 8733
imp 8734 89
imp 6417 8735
imp 8728 8736
imp 234 8737
* 173 1196
s 8739
= 7 8740
imp 8741 89
all 8742
imp 8743 89
* 1 8740
+ 8745 5
= 1203 8746
imp 8747 89
all 8748
imp 8749 89
imp 8750 89
imp 8744 8751
imp 8752 89
imp 8753 655
imp 516 8754
all 8755
all 8756
imp 8757 89
all 8758
imp 8759 89
imp 4261 8760
imp 276 8761
imp 234 8762
all 8763
= 1286 526
imp 8765 89
all 8766
imp 8767 89
imp 8768 89
imp 523 8769
imp 8770 89
imp 8771 655
imp 516 8772
all 8773
all 8774
imp 8775 89
all 8776
imp 8777 89
imp 4272 8778
imp 276 8779
imp 234 8780
all 8781
all 8782
spec 668 132 1538
spec 8783 117 8784
spec 8764 17 8785
spec 8738 1 8786
mp 234 8787 1538
mp 8643 8788 1538
= 4811 5122
imp 8790 89
all 8791
imp 8792 89
= 3107 8656
imp 8794 89
all 8795
imp 8796 89
imp 8661 6417
imp 8797 8798
= 4249 17
imp 8800 89
all 8801
imp 8802 89
imp 113 4261
imp 8803 8804
all 8805
spec 130 132 1538
spec 8806 5253 8807
spec 8799 1 8808
= 5253 5253
spec 8791 5 1538
refl 5253
law 8812
mp 8810 8811 8813
intro 8814
mp 8793 8809 8815
mp 8647 8816 1538
mp 7598 8789 8817
* 1228 5
s 8819
= 1833 8820
imp 8821 89
all 8822
imp 8823 89
* 1 8820
+ 8825 369
= 17 8826
imp 8827 89
all 8828
imp 8829 89
imp 8830 89
imp 8824 8831
imp 8832 89
imp 8753 330
imp 1671 8834
all 8835
all 8836
imp 8837 89
imp 8833 8838
imp 8839 89
imp 8840 89
all 8841
imp 8842 89
imp 8843 89
all 8844
imp 8845 89
* 568 117
s 8847
= 567 8848
imp 8849 89
all 8850
imp 8851 89
* 1 8848
+ 8853 132
= 5 8854
imp 8855 89
all 8856
imp 8857 89
imp 8858 89
imp 8852 8859
imp 8860 89
= 7 386
imp 8862 89
all 8863
imp 8864 89
* 1 386
+ 8866 5
= 132 8867
imp 8868 89
all 8869
imp 8870 89
imp 8871 89
imp 8865 8872
imp 8873 89
= 117 8867
imp 8875 89
all 8876
imp 8877 89
imp 8878 89
imp 8865 8879
imp 8880 89
imp 8874 8881
imp 1611 8882
all 8883
all 8884
imp 8885 89
imp 8861 8886
imp 8887 89
imp 8888 89
all 8889
imp 8725 421
imp 234 8891
all 8892
imp 6421 502
imp 234 8894
all 8895
* 1228 132
s 8897
= 174 8898
imp 8899 89
all 8900
imp 8901 89
* 1 8898
+ 8903 17
= 5 8904
imp 8905 89
all 8906
imp 8907 89
imp 8908 89
imp 8902 8909
imp 8910 89
= 369 526
imp 8912 89
all 8913
imp 8914 89
imp 8915 89
imp 523 8916
imp 8917 89
imp 8918 540
imp 1671 8919
all 8920
all 8921
imp 8922 89
imp 8911 8923
imp 8924 89
imp 8925 89
all 8926
imp 8927 89
imp 269 8928
imp 8896 8929
imp 498 8930
imp 269 373
imp 234 8932
all 8933
= 174 389
imp 8935 89
all 8936
imp 8937 89
* 1 389
+ 8939 17
= 5 8940
imp 8941 89
all 8942
imp 8943 89
imp 8944 89
imp 8938 8945
imp 8946 89
= 517 697
imp 8948 89
all 8949
imp 8950 89
imp 8951 89
imp 694 8952
imp 8953 89
= 117 697
imp 8955 89
all 8956
imp 8957 89
imp 8958 89
imp 694 8959
imp 8960 89
imp 8954 8961
imp 516 8962
all 8963
all 8964
imp 8965 89
imp 8947 8966
imp 8967 89
imp 8968 89
all 8969
imp 8970 89
imp 368 8971
imp 8934 8972
imp 364 8973
all 8974
spec 556 1 1538
spec 555 5 8976
spec 8975 117 8977
spec 8931 17 8978
mp 230 8979 1538
mp 8893 8980 1538
= 8657 17
imp 8982 89
all 8983
imp 8984 89
= 118 8656
imp 8986 89
all 8987
imp 8988 89
+ 524 132
= 133 8990
imp 8991 89
all 8992
imp 8993 89
+ 8990 1
= 8995 5
imp 8996 89
all 8997
imp 8998 89
imp 8999 640
imp 8994 9000
spec 8603 5122 8604
spec 9001 5 9002
= 5172 5122
spec 8987 369 1538
spec 7010 369 7011
mp 9004 9005 9006
intro 9007
mp 8989 9003 9008
mp 8985 9009 1538
mp 122 8981 9010
* 3047 5
s 9012
= 1501 9013
imp 9014 89
all 9015
imp 9016 89
* 1 9013
+ 9018 517
= 17 9019
imp 9020 89
all 9021
imp 9022 89
imp 9023 89
imp 9017 9024
imp 9025 89
* 173 1203
s 9027
= 7 9028
imp 9029 89
all 9030
imp 9031 89
* 1 9028
+ 9033 5
= 1286 9034
imp 9035 89
all 9036
imp 9037 89
imp 9038 89
imp 9032 9039
imp 9040 89
imp 9041 330
imp 1730 9042
all 9043
all 9044
imp 9045 89
imp 9026 9046
imp 9047 89
imp 9048 89
all 9049
imp 9050 89
imp 9051 89
all 9052
imp 9053 89
spec 9052 1 1538
imp 8702 8881
imp 1611 9056
all 9057
all 9058
imp 9059 89
imp 8861 9060
imp 9061 89
spec 8841 17 1538
mp 8861 1538 1538
* 288 517
s 9065
= 7 9066
imp 9067 89
all 9068
imp 9069 89
* 1 9066
+ 9071 5
= 369 9072
imp 9073 89
all 9074
imp 9075 89
imp 9076 89
imp 9070 9077
imp 9078 89
= 132 9072
imp 9080 89
all 9081
imp 9082 89
imp 9083 89
imp 9070 9084
imp 9085 89
imp 9079 9086
imp 6212 9087
= 369 697
imp 9089 89
all 9090
imp 9091 89
imp 9092 89
imp 694 9093
imp 9094 89
imp 8954 9095
imp 1730 9096
all 9097
spec 9098 5 1538
spec 9088 1 9099
mp 1611 9100 1538
* 288 1196
s 9102
= 7 9103
imp 9104 89
all 9105
imp 9106 89
* 1 9103
+ 9108 5
= 1203 9109
imp 9110 89
all 9111
imp 9112 89
imp 9113 89
imp 9107 9114
imp 9115 89
imp 9116 9079
imp 6212 9117
imp 9041 8954
imp 1730 9119
all 9120
spec 9121 5 1538
spec 9118 1 9122
mp 1611 9123 1538
mp 8702 9124 1538
mp 8874 9101 9125
intro 9126
intro 9127
gen 9128
gen 9129
mp 9059 9064 9130
intro 9131
mp 9062 9063 9132
intro 9133
mp 8843 9055 9134
intro 9135
intro 9136
mp 8885 1538 1538
intro 9138
intro 9139
mp 8887 1538 9140
intro 9141
dne 9142
mp 8885 9137 9143
intro 9144
intro 9064
intro 9146
mp 8887 1538 9147
intro 9148
dne 9149
mp 8861 9145 9150
intro 9151
mp 8888 9152 1538
mp 9054 1538 9153
intro 9154
gen 9155
mp 8890 9011 9156
intro 9157
dne 9158
mp 8846 1538 9159
intro 9160
gen 9161
mp 8721 8818 9162
intro 9163
dne 9164
intro 9165
mp 8647 1538 1538
intro 9167
intro 9168
mp 8649 1538 9169
intro 9170
dne 9171
mp 8647 9166 9172
intro 9173
mp 8643 1538 1538
intro 9175
intro 9176
mp 8649 1538 9177
intro 9178
dne 9179
mp 8643 9174 9180
intro 9181
mp 8650 1538 1538
intro 9183
intro 9184
mp 8652 1538 9185
intro 9186
dne 9187
mp 8650 9182 9188
intro 9189
mp 234 1538 1538
intro 9191
intro 9192
mp 8652 1538 9193
intro 9194
dne 9195
mp 234 9190 9196
intro 9197
mp 8653 9198 1538
mp 8715 1538 9199
intro 9200
gen 9201
mp 8655 8672 9202
intro 9203
dne 9204
gen 9205
gen 9206
gen 9207
gen 9208
mp 721 8640 9209
intro 9210
imp 704 8881
imp 6143 9212
all 9213
all 9214
imp 9215 89
all 9216
imp 9217 89
imp 269 9218
all 9219
= 25 17
imp 9221 89
all 9222
imp 9223 89
spec 9219 5 1538
spec 97 5 1538
mp 9224 9225 9226
intro 9227
= 174 566
imp 9229 89
all 9230
imp 9231 89
imp 9232 9212
all 9233
all 9234
imp 9235 89
all 9236
imp 9237 89
imp 428 9238
imp 9219 9239
all 9240
= 2 17
imp 9242 89
all 9243
imp 9244 89
= 174 0
imp 9246 89
all 9247
imp 9248 89
imp 9249 656
all 9250
all 9251
imp 9252 89
all 9253
imp 9254 89
imp 9245 9255
ind 9219
= 517 8867
imp 9258 89
all 9259
imp 9260 89
imp 9261 89
imp 8865 9262
imp 9263 89
= 0 323
imp 9265 89
all 9266
imp 9267 89
imp 9268 89
imp 312 9269
imp 9270 89
imp 9264 9271
imp 9249 9272
all 9273
all 9274
spec 9253 0 1538
= 670 0
imp 9277 89
all 9278
imp 9279 89
imp 102 6582
imp 9280 9281
spec 7385 0 7386
spec 9282 5 9283
mp 9249 9284 1538
spec 102 5 1538
mp 9245 9285 9286
mp 7469 7470 9287
intro 9288
dne 9289
intro 9290
intro 9291
gen 9292
gen 9293
mp 9275 9276 9294
intro 9295
intro 9296
mp 9256 9257 9297
mp 269 1538 1538
= 174 568
imp 9300 89
all 9301
imp 9302 89
imp 8702 540
imp 9303 9304
all 9305
all 9306
imp 9307 89
all 9308
imp 9309 89
= 524 9072
imp 9311 89
all 9312
imp 9313 89
imp 9314 89
imp 9070 9315
imp 9316 89
imp 9317 89
all 9318
imp 704 89
all 9320
imp 9321 89
= 1196 323
imp 9323 89
all 9324
imp 9325 89
imp 9326 89
imp 312 9327
imp 9328 89
imp 9329 89
all 9330
imp 9331 89
all 9332
spec 340 369 1538
spec 9333 132 9334
spec 9322 5 9335
= 174 1228
imp 9337 89
all 9338
imp 9339 89
imp 8753 8961
imp 9340 9341
all 9342
all 9343
imp 9344 89
all 9345
imp 9346 89
* 566 369
s 9348
= 174 9349
imp 9350 89
all 9351
imp 9352 89
* 1 9349
+ 9354 17
= 5 9355
imp 9356 89
all 9357
imp 9358 89
imp 9359 89
imp 9353 9360
imp 9361 89
imp 9095 8961
imp 688 9363
all 9364
all 9365
imp 9366 89
imp 9362 9367
imp 9368 89
imp 9369 89
all 9370
= 59 517
imp 9372 89
all 9373
imp 9374 89
imp 8725 9375
imp 234 9376
all 9377
* 568 517
s 9379
= 174 9380
imp 9381 89
all 9382
imp 9383 89
* 1 9380
+ 9385 17
= 5 9386
imp 9387 89
all 9388
imp 9389 89
imp 9390 89
imp 9384 9391
imp 9392 89
= 517 8695
imp 9394 89
all 9395
imp 9396 89
imp 9397 89
imp 8693 9398
imp 9399 89
= 117 8695
imp 9401 89
all 9402
imp 9403 89
imp 9404 89
imp 8693 9405
imp 9406 89
imp 9400 9407
imp 1611 9408
all 9409
all 9410
imp 9411 89
imp 9393 9412
imp 9413 89
imp 9414 89
all 9415
imp 9416 89
imp 8725 9417
imp 9378 9418
imp 1060 9419
= 59 524
imp 9421 89
all 9422
imp 9423 89
imp 269 9424
imp 234 9425
all 9426
* 288 524
s 9428
= 174 9429
imp 9430 89
all 9431
imp 9432 89
* 1 9429
+ 9434 17
= 5 9435
imp 9436 89
all 9437
imp 9438 89
imp 9439 89
imp 9433 9440
imp 9441 89
= 524 8746
imp 9443 89
all 9444
imp 9445 89
imp 9446 89
imp 8744 9447
imp 9448 89
= 117 8746
imp 9450 89
all 9451
imp 9452 89
imp 9453 89
imp 8744 9454
imp 9455 89
imp 9449 9456
imp 516 9457
all 9458
all 9459
imp 9460 89
imp 9442 9461
imp 9462 89
imp 9463 89
all 9464
imp 9465 89
imp 6421 9466
imp 9427 9467
imp 1549 9468
all 9469
= 695 526
imp 9471 89
all 9472
imp 9473 89
imp 9474 89
imp 523 9475
imp 9476 89
imp 9477 540
imp 516 9478
all 9479
all 9480
imp 9481 89
imp 512 9482
imp 9483 89
imp 9484 89
all 9485
imp 9486 89
imp 269 9487
imp 505 9488
imp 498 9489
all 9490
all 9491
spec 556 5 1538
spec 9492 117 9493
spec 9470 17 9494
spec 9420 1 9495
mp 364 9496 1538
imp 3032 9375
imp 234 9498
spec 9499 1 1538
mp 234 9500 1538
= 133 517
imp 9502 89
all 9503
imp 9504 89
= 25 369
imp 9506 89
all 9507
imp 9508 89
imp 7598 113
imp 9509 9510
spec 130 1 1538
spec 129 117 9512
spec 9511 369 9513
mp 368 9514 1538
mp 9505 9515 1538
mp 6421 9501 9516
intro 9517
intro 9518
gen 9519
mp 376 9497 9520
= 4249 132
imp 9522 89
all 9523
imp 9524 89
= 25 695
imp 9526 89
all 9527
imp 9528 89
imp 4272 113
imp 9529 9530
spec 129 517 9512
spec 9531 117 9532
* 566 524
s 9534
= 7 9535
imp 9536 89
all 9537
imp 9538 89
* 1 9535
+ 9540 5
= 695 9541
imp 9542 89
all 9543
imp 9544 89
imp 9545 89
imp 9539 9546
imp 9547 89
= 8 695
imp 9549 89
all 9550
imp 9551 89
imp 9548 9552
= 8 1196
imp 9554 89
all 9555
imp 9556 89
imp 8702 9557
all 9558
= 1203 323
imp 9560 89
all 9561
imp 9562 89
imp 9563 89
imp 312 9564
imp 9565 89
= 8 1203
imp 9567 89
all 9568
imp 9569 89
imp 9566 9570
all 9571
all 9572
spec 561 517 1538
spec 9573 369 9574
spec 9559 17 9575
spec 9553 1 9576
mp 9317 9577 1538
mp 3032 9533 9578
mp 9525 9579 1538
mp 368 9521 9580
= 174 3047
imp 9582 89
all 9583
imp 9584 89
imp 9041 9407
imp 9585 9586
all 9587
all 9588
imp 9589 89
all 9590
imp 9591 89
spec 9590 1 1538
imp 1602 89
= 670 524
imp 9595 89
all 9596
imp 9597 89
* 288 695
s 9599
= 7 9600
imp 9601 89
all 9602
imp 9603 89
* 1 9600
+ 9605 5
= 517 9606
imp 9607 89
all 9608
imp 9609 89
imp 9610 89
imp 9604 9611
imp 9612 89
= 132 9606
imp 9614 89
all 9615
imp 9616 89
imp 9617 89
imp 9604 9618
imp 9619 89
imp 9613 9620
imp 9598 9621
= 369 8746
imp 9623 89
all 9624
imp 9625 89
imp 9626 89
imp 8744 9627
imp 9628 89
imp 9449 9629
imp 1671 9630
all 9631
spec 9632 5 1538
spec 9622 1 9633
mp 688 9634 1538
imp 1295 9613
imp 9598 9636
* 173 1286
s 9638
= 7 9639
imp 9640 89
all 9641
imp 9642 89
* 1 9639
+ 9644 5
= 1263 9645
imp 9646 89
all 9647
imp 9648 89
imp 9649 89
imp 9643 9650
imp 9651 89
imp 9652 9449
imp 1671 9653
all 9654
spec 9655 5 1538
spec 9637 1 9656
mp 688 9657 1538
mp 8753 9658 1538
mp 9095 9635 9659
intro 9660
= 25 517
imp 9662 89
all 9663
imp 9664 89
imp 963 6582
imp 126 9666
spec 215 5 1538
spec 9667 369 9668
= 670 6
imp 9670 89
all 9671
imp 9672 89
imp 9673 126
spec 257 5 1538
spec 9674 369 9675
mp 9340 9676 1538
mp 9665 9669 9677
mp 9594 9678 1538
mp 688 9661 9679
mp 8961 1538 9680
intro 9681
* 6 695
s 9683
= 174 9684
imp 9685 89
all 9686
imp 9687 89
* 1 9684
+ 9689 17
= 132 9690
imp 9691 89
all 9692
imp 9693 89
imp 9694 89
imp 9688 9695
imp 9696 89
subst 1001 5 369 1538 5742
= 7 1230
imp 9699 89
all 9700
imp 9701 89
+ 1235 5
= 1203 9703
imp 9704 89
all 9705
imp 9706 89
imp 9707 89
imp 9702 9708
imp 9709 89
= 132 3070
imp 9711 89
all 9712
imp 9713 89
imp 9714 89
imp 3068 9715
imp 9716 89
= 567 1230
imp 9718 89
all 9719
imp 9720 89
+ 1235 132
= 1203 9722
imp 9723 89
all 9724
imp 9725 89
imp 9726 89
imp 9721 9727
imp 9728 89
= 1833 3049
imp 9730 89
all 9731
imp 9732 89
+ 3054 369
= 1286 9734
imp 9735 89
all 9736
imp 9737 89
imp 9738 89
imp 9733 9739
imp 9740 89
= 7 3049
imp 9742 89
all 9743
imp 9744 89
+ 3054 5
= 1286 9746
imp 9747 89
all 9748
imp 9749 89
imp 9750 89
imp 9745 9751
imp 9752 89
imp 9753 5628
imp 9741 9754
= 7 1390
imp 9756 89
all 9757
imp 9758 89
+ 1395 5
= 1263 9760
imp 9761 89
all 9762
imp 9763 89
imp 9764 89
imp 9759 9765
imp 9766 89
imp 9767 109
imp 3091 9768
all 9769
spec 3233 369 3254
spec 9770 117 9771
spec 9755 1 9772
mp 9729 9773 1538
mp 9710 9774 1538
subst 9717 117 1 9775 1538
intro 9776
* 6 1203
s 9778
= 174 9779
imp 9780 89
all 9781
imp 9782 89
* 1 9779
+ 9784 17
= 1286 9785
imp 9786 89
all 9787
imp 9788 89
imp 9789 89
imp 9783 9790
imp 9791 89
refl 369
law 9793
subst 5983 369 5 9698 9794
subst 9792 5 369 9795 1538
mp 9710 9777 9796
subst 9697 369 5 9698 9797
mp 8961 1538 9798
intro 9799
mp 9594 9682 9800
intro 9801
dne 9802
intro 9803
intro 9804
gen 9805
gen 9806
mp 9344 9593 9807
intro 9808
intro 9809
mp 9366 1538 1538
intro 9811
intro 9812
mp 9368 1538 9813
intro 9814
dne 9815
mp 9366 9810 9816
intro 9817
mp 9362 1538 1538
intro 9819
intro 9820
mp 9368 1538 9821
intro 9822
dne 9823
mp 9362 9818 9824
intro 9825
mp 9369 9826 1538
mp 9592 1538 9827
intro 9828
gen 9829
mp 9371 9581 9830
intro 9831
dne 9832
mp 9347 1538 9833
intro 9834
gen 9835
mp 9319 9336 9836
intro 9837
dne 9838
mp 9310 1538 9839
intro 9840
gen 9841
mp 9217 9299 9842
intro 9843
dne 9844
intro 9845
imp 191 113
imp 7523 9847
spec 129 198 9512
spec 9848 17 9849
spec 107 1 1538
mp 107 9850 9851
mp 428 9852 1538
mp 269 9846 9853
intro 9854
intro 9855
gen 9856
mp 9241 9298 9857
mp 9220 9228 9858
intro 9859
intro 9860
intro 9861
gen 9862
gen 9863
gen 9864
gen 9865
mp 669 9211 9866
intro 9867
+ 475 5
= 9869 369
imp 9870 89
all 9871
imp 9872 89
imp 9873 89
imp 621 9874
imp 9875 89
+ 475 17
= 9877 369
imp 9878 89
all 9879
imp 9880 89
imp 9881 89
imp 465 9882
imp 9883 89
= 670 9349
imp 9885 89
all 9886
imp 9887 89
* 9349 1
+ 9889 117
= 9890 517
imp 9891 89
all 9892
imp 9893 89
imp 9894 89
imp 9888 9895
imp 9896 89
= 7 9349
imp 9898 89
all 9899
imp 9900 89
+ 9889 5
= 9902 517
imp 9903 89
all 9904
imp 9905 89
imp 9906 89
imp 9901 9907
imp 9908 89
imp 9909 962
imp 9897 9910
* 9380 1
+ 9912 17
= 9913 524
imp 9914 89
all 9915
imp 9916 89
imp 9917 89
imp 9384 9918
imp 9919 89
= 7 9380
imp 9921 89
all 9922
imp 9923 89
+ 9912 5
= 9925 524
imp 9926 89
all 9927
imp 9928 89
imp 9929 89
imp 9924 9930
imp 9931 89
imp 9932 109
imp 9920 9933
all 9934
= 592 695
imp 9936 89
all 9937
imp 9938 89
imp 9939 89
imp 591 9940
imp 9941 89
= 294 695
imp 9943 89
all 9944
imp 9945 89
imp 9946 89
imp 292 9947
imp 9948 89
imp 9949 109
imp 9942 9950
all 9951
all 9952
spec 611 132 1538
spec 9953 307 9954
spec 9935 5 9955
spec 9911 1 9956
+ 9354 5
= 517 9958
imp 9959 89
all 9960
imp 9961 89
imp 9962 89
imp 9901 9963
imp 9964 89
imp 9965 9909
* 519 1
+ 9967 5
= 9968 524
imp 9969 89
all 9970
imp 9971 89
imp 9972 89
imp 523 9973
imp 9974 89
imp 533 9975
all 9976
= 695 323
imp 9978 89
all 9979
imp 9980 89
imp 9981 89
imp 312 9982
imp 9983 89
= 314 695
imp 9985 89
all 9986
imp 9987 89
imp 9988 89
imp 312 9989
imp 9990 89
imp 9984 9991
all 9992
all 9993
spec 616 132 1538
spec 9994 117 9995
spec 9977 17 9996
spec 9966 5 9997
mp 474 9998 1538
mp 9884 9957 9999
spec 9966 1 9997
mp 629 10001 1538
mp 9876 10000 10002
intro 10003
intro 10004
gen 10005
gen 10006
gen 10007
gen 10008
gen 10009
mp 636 9868 10010
intro 10011
mp 312 1538 1538
intro 10013
intro 10014
mp 329 1538 10015
intro 10016
dne 10017
mp 312 1538 10018
mp 327 1538 1538
intro 10020
intro 10021
mp 329 1538 10022
intro 10023
dne 10024
spec 9879 1 1538
* 433 5
+ 10027 17
= 10028 1
subst 5464 132 323 1538 6550
= 10028 42
= 475 466
spec 66 308 1538
spec 10032 1 10033
refl 314
law 10035
subst 10031 313 322 10034 10036
subst 10029 323 132 10030 10037
mp 315 10026 10038
intro 10039
mp 9881 1538 10040
intro 10041
gen 10042
mp 326 10025 10043
intro 10044
dne 10045
mp 318 10019 10046
intro 10047
intro 10048
gen 10049
gen 10050
gen 10051
gen 10052
mp 617 10012 10053
intro 10054
imp 578 89
all 10056
+ 573 17
= 574 10058
= 4738 5296
= 132 117
imp 10060 10061
spec 6542 17 6543
spec 10062 573 10063
* 568 17
+ 10065 132
= 10066 1
= 517 1
* 568 1
+ 10069 117
+ 10065 117
= 10070 10071
= 670 568
imp 10073 89
all 10074
imp 10075 89
= 567 1228
imp 10077 89
all 10078
imp 10079 89
+ 8673 117
= 10081 517
+ 10069 132
= 10083 517
imp 10084 209
imp 10082 10085
imp 10080 10086
= 1833 3047
imp 10088 89
all 10089
imp 10090 89
+ 8819 132
= 10092 524
* 1228 1
+ 10094 369
= 10095 524
imp 10096 209
imp 10093 10097
imp 10091 10098
all 10099
= 1501 1388
imp 10101 89
all 10102
imp 10103 89
+ 9012 369
= 10105 695
* 3047 1
+ 10107 17
= 10108 695
imp 10109 209
imp 10106 10110
imp 10104 10111
all 10112
all 10113
= 567 1834
imp 10115 89
all 10116
imp 10117 89
* 1388 5
+ 10119 117
= 10120 1196
* 1388 1
+ 10122 17
= 10123 1196
imp 10124 209
imp 10121 10125
imp 10118 10126
all 10127
all 10128
all 10129
all 6473
spec 586 369 1538
spec 10131 132 10132
spec 10130 17 10133
spec 10114 117 10134
spec 10100 1 10135
spec 10087 5 10136
mp 10076 10137 1538
mp 578 10138 1538
mp 575 10139 1538
mp 113 7349 10140
= 1833 1228
imp 10142 89
all 10143
imp 10144 89
= 10066 517
= 10070 517
imp 10147 269
imp 10146 10148
imp 10145 10149
= 1501 3047
imp 10151 89
all 10152
imp 10153 89
+ 8819 369
= 10155 524
+ 10094 132
= 10157 524
imp 10158 209
imp 10156 10159
imp 10154 10160
all 10161
= 3600 1388
imp 10163 89
all 10164
imp 10165 89
+ 9012 517
= 10167 695
imp 10168 10110
imp 10166 10169
all 10170
all 10171
spec 10130 117 10133
spec 10172 17 10173
spec 10162 5 10174
spec 10150 1 10175
mp 572 10176 1538
mp 575 10177 1538
mp 578 10178 1538
mp 209 10141 10179
subst 1001 5 1 10180 5742
subst 5629 1 5 10181 5638
refl 10058
law 10183
subst 10072 5 1 10182 10184
= 1 10081
refl 577
law 10187
subst 10186 577 369 1538 10188
subst 10068 577 10058 10185 10189
subst 10067 369 10058 10190 1538
mp 10059 10064 10191
mp 5649 1538 10192
intro 10193
gen 10194
mp 10057 1538 10195
intro 10196
dne 10197
mp 37 1538 10198
intro 10199
gen 10200
mp 595 1538 10201
intro 10202
dne 10203
intro 10204
mp 603 1538 1538
intro 10206
intro 10207
mp 605 1538 10208
intro 10209
dne 10210
mp 603 10205 10211
intro 10212
mp 292 1538 1538
intro 10214
intro 10215
mp 605 1538 10216
intro 10217
dne 10218
mp 292 10213 10219
intro 10220
mp 606 10221 1538
intro 10222
mp 596 1538 1538
intro 10224
intro 10225
mp 598 1538 10226
intro 10227
dne 10228
mp 596 10223 10229
intro 10230
intro 6834
intro 10232
mp 598 1538 10233
intro 10234
dne 10235
mp 591 10231 10236
intro 10237
mp 599 10238 1538
intro 10239
intro 10240
gen 10241
gen 10242
gen 10243
gen 10244
mp 612 10055 10245
intro 10246
s 10066
+ 10248 1
= 10249 10066
imp 10250 89
all 10251
imp 10252 89
spec 186 574 1538
+ 10081 1
= 10255 10066
imp 10256 89
all 10257
imp 10258 89
= 10249 10081
imp 10260 89
all 10261
imp 10262 89
* 1228 117
+ 10264 369
s 10265
+ 10266 1
* 1228 17
+ 10268 132
= 10267 10269
imp 10270 89
all 10271
imp 10272 89
+ 10269 1
= 10274 5
imp 10275 89
all 10276
imp 10277 89
= 10267 5
imp 10279 89
all 10280
imp 10281 89
imp 10278 10282
imp 10273 10283
* 3047 132
+ 10285 517
s 10286
+ 10287 1
= 10288 17
imp 10289 89
all 10290
imp 10291 89
= 10288 5
imp 10293 89
all 10294
imp 10295 89
imp 113 10296
imp 10292 10297
all 10298
s 574
spec 130 10300 1538
spec 10299 577 10301
spec 10284 574 10302
+ 10065 568
+ 10304 1
= 10305 10081
imp 10306 89
all 10307
imp 10308 89
= 10249 10304
imp 10310 89
all 10311
imp 10312 89
+ 10264 1228
= 10267 10314
imp 10315 89
all 10316
imp 10317 89
+ 10314 1
= 10319 5
imp 10320 89
all 10321
imp 10322 89
imp 10323 10282
imp 10318 10324
+ 573 566
spec 10299 10326 10301
spec 10325 577 10327
+ 10065 566
+ 10329 1
= 10330 10304
imp 10331 89
all 10332
imp 10333 89
= 10249 10329
imp 10335 89
all 10336
imp 10337 89
+ 10264 568
= 10267 10339
imp 10340 89
all 10341
imp 10342 89
+ 10339 1
= 10344 5
imp 10345 89
all 10346
imp 10347 89
imp 10348 10282
imp 10343 10349
+ 573 288
spec 10299 10351 10301
spec 10350 10326 10352
= 10300 10351
= 10248 1
imp 10355 10282
spec 115 10300 1538
spec 10356 10351 10357
= 1 10329
addS 573 117
law 10360
refl 10351
law 10362
subst 10359 10351 10300 10361 10363
mp 10354 10358 10364
mp 10338 10353 10365
+ 10065 1
= 10367 10065
imp 10368 89
all 10369
imp 10370 89
+ 10264 1
= 10372 10264
imp 10373 89
all 10374
imp 10375 89
+ 10264 5
= 10344 10377
imp 10378 89
all 10379
imp 10380 89
imp 6610 10381
imp 10376 10382
+ 10285 1
= 10384 10285
imp 10385 89
all 10386
imp 10387 89
+ 10285 17
+ 10389 1
+ 10285 5
= 10390 10391
imp 10392 89
all 10393
imp 10394 89
imp 113 10395
imp 10388 10396
all 10397
* 1388 369
+ 10399 1
= 10400 117
imp 10401 89
all 10402
imp 10403 89
+ 10399 17
+ 10405 1
= 10406 140
imp 10407 89
all 10408
imp 10409 89
imp 113 10410
imp 10404 10411
all 10412
all 10413
spec 149 573 1538
spec 10414 573 10415
spec 10398 288 10416
spec 10383 566 10417
spec 97 573 1538
mp 10371 10418 10419
mp 572 10420 1538
mp 10334 10366 10421
mp 10313 10328 10422
+ 8673 1
= 10424 10081
imp 10425 89
all 10426
imp 10427 89
= 10305 8673
imp 10429 89
all 10430
imp 10431 89
= 10319 10268
imp 10433 89
all 10434
imp 10435 89
+ 10268 1
= 10437 5
imp 10438 89
all 10439
imp 10440 89
imp 10441 10323
imp 10436 10442
+ 10285 3047
+ 10444 1
= 10445 17
imp 10446 89
all 10447
imp 10448 89
= 10445 5
imp 10450 89
all 10451
imp 10452 89
imp 113 10453
imp 10449 10454
all 10455
spec 130 10326 1538
spec 10456 576 10457
spec 10443 577 10458
* 568 173
+ 10460 1
= 10461 8673
imp 10462 89
all 10463
imp 10464 89
= 10305 10460
imp 10466 89
all 10467
imp 10468 89
* 1228 288
= 10319 10470
imp 10471 89
all 10472
imp 10473 89
+ 10470 1
= 10475 5
imp 10476 89
all 10477
imp 10478 89
imp 10479 10323
imp 10474 10480
* 566 6
spec 10456 10482 10457
spec 10481 576 10483
= 10326 10482
= 10304 1
imp 10486 10323
spec 115 10326 1538
spec 10487 10482 10488
= 1 10460
mulS 566 5
law 10491
refl 10482
law 10493
subst 10490 10482 10326 10492 10494
mp 10485 10489 10495
mp 10469 10484 10496
= 1833 568
imp 10498 89
all 10499
imp 10500 89
= 1501 1228
imp 10502 89
all 10503
imp 10504 89
= 10475 8819
imp 10506 89
all 10507
imp 10508 89
imp 6582 10509
imp 10505 10510
= 3600 3047
imp 10512 89
all 10513
imp 10514 89
* 3047 17
+ 10516 1
= 10517 9012
imp 10518 89
all 10519
imp 10520 89
imp 113 10521
imp 10515 10522
all 10523
+ 1388 1
= 10525 117
imp 10526 89
all 10527
imp 10528 89
* 1388 17
+ 10530 1
= 10531 153
imp 10532 89
all 10533
imp 10534 89
imp 113 10535
imp 10529 10536
all 10537
all 10538
spec 162 566 1538
spec 10539 566 10540
spec 10524 6 10541
spec 10511 1 10542
spec 97 566 1538
mp 10501 10543 10544
mp 191 10545 1538
mp 10465 10497 10546
mp 10432 10459 10547
= 577 577
spec 10426 17 1538
mp 10549 10550 10188
intro 10551
mp 10428 10548 10552
mp 10309 10423 10553
mp 10263 10303 10554
= 577 574
= 10081 1
imp 10557 10278
spec 115 577 1538
spec 10558 574 10559
= 1 10066
refl 574
law 10562
subst 10561 574 369 1538 10563
subst 10557 369 574 10564 1538
mp 10556 10560 10565
mp 10259 10555 10566
mp 10253 10254 10567
intro 10568
imp 209 89
spec 564 1 1538
spec 563 5 10571
mp 10570 10572 1538
mp 191 10569 10573
intro 10574
dne 10575
intro 10576
intro 10577
intro 10578
gen 10579
gen 10580
gen 10581
gen 10582
gen 10583
gen 10584
mp 587 10247 10585
intro 10586
imp 5629 89
spec 215 1 1538
spec 214 5 10589
mp 209 10590 8477
imp 962 126
spec 115 5 1538
spec 10592 1 10593
subst 5629 1 5 1538 5638
mp 109 10594 10595
mp 113 1538 10596
intro 10597
mp 10588 10591 10598
intro 10599
gen 10600
gen 10601
mp 565 10587 10602
intro 10603
+ 5 322
= 10605 132
spec 9507 322 1538
* 5 433
+ 17 10608
= 10609 1
spec 6016 322 6017
subst 10610 323 132 10030 10611
mp 10606 10607 10612
intro 10613
mp 9509 1538 10614
intro 10615
gen 10616
mp 326 10025 10617
intro 10618
dne 10619
intro 10620
gen 10621
gen 10622
gen 10623
gen 10624
mp 562 10604 10625
intro 10626
s 6497
* 10628 1
* 9349 17
s 10630
= 10629 10631
imp 10632 89
all 10633
imp 10634 89
imp 914 10635
all 10636
imp 10637 89
all 10638
imp 209 373
imp 234 10640
all 10641
* 6 517
s 10643
* 10644 1
* 9066 17
s 10646
= 10645 10647
imp 10648 89
all 10649
imp 10650 89
imp 428 10651
all 10652
imp 10653 89
all 10654
imp 10655 89
imp 10642 10656
imp 364 10657
spec 447 17 1538
spec 10658 5 10659
mp 498 10660 1538
mp 505 10661 1538
+ 9354 117
= 5 10663
imp 10664 89
all 10665
imp 10666 89
imp 10667 89
imp 9888 10668
imp 10669 89
imp 704 8961
imp 688 10671
all 10672
all 10673
imp 10674 89
imp 10670 10675
imp 10676 89
imp 10677 89
all 10678
imp 10679 89
s 10027
* 432 369
+ 10682 17
* 10681 10683
+ 369 10684
= 10685 467
imp 10686 89
all 10687
imp 10688 89
imp 10689 89
imp 465 10690
imp 10691 89
* 9380 117
s 10693
* 9379 524
+ 10695 132
* 10694 10696
+ 524 10697
= 10698 526
imp 10699 89
all 10700
imp 10701 89
imp 10702 89
imp 523 10703
imp 10704 89
imp 533 10705
imp 516 10706
all 10707
all 10708
imp 10709 89
imp 10692 10710
imp 10711 89
s 313
* 307 132
+ 10714 5
* 10713 10715
+ 132 10716
spec 10678 10717 1538
= 25 432
imp 10719 89
all 10720
imp 10721 89
imp 126 9673
spec 180 5 1538
spec 10723 307 10724
= 133 432
imp 10726 89
all 10727
imp 10728 89
= 25 132
imp 10730 89
all 10731
imp 10732 89
imp 7598 126
imp 6409 10734
spec 7536 117 7537
spec 10735 307 10736
mp 10733 10737 1538
* 51 132
+ 10739 1
= 10740 432
imp 10741 89
all 10742
imp 10743 89
= 133 10739
imp 10745 89
all 10746
imp 10747 89
* 51 369
= 4811 10749
imp 10750 89
all 10751
imp 10752 89
+ 10749 1
= 10754 5
imp 10755 89
all 10756
imp 10757 89
imp 10758 7598
imp 10753 10759
= 3107 17
imp 10761 89
all 10762
imp 10763 89
imp 113 6417
imp 10764 10765
all 10766
* 51 117
spec 130 117 1538
spec 10767 10768 10769
spec 10760 307 10770
= 117 10768
spec 8356 10768 8357
= 1 10739
spec 56 117 1538
refl 10768
law 10776
subst 10774 10768 117 10775 10777
mp 10772 10773 10778
mp 10748 10771 10779
= 10754 573
imp 10781 89
all 10782
imp 10783 89
imp 7598 10784
imp 6361 10785
= 221 568
imp 10787 89
all 10788
imp 10789 89
* 51 17
+ 10791 1
= 10792 8673
imp 10793 89
all 10794
imp 10795 89
imp 113 10796
imp 10790 10797
all 10798
= 10792 153
imp 10800 89
all 10801
imp 10802 89
imp 113 10803
imp 498 10804
all 10805
all 10806
spec 162 51 1538
spec 10807 173 10808
spec 10799 117 10809
spec 10786 117 10810
spec 225 17 1538
mp 6357 10811 10812
spec 97 117 1538
mp 7594 10813 10814
mp 10744 10780 10815
mp 10729 10738 10816
mp 10722 10725 10817
mp 465 1538 10818
* 1 10715
+ 10820 132
* 10821 308
+ 10822 5
= 10717 10823
spec 10687 10821 1538
s 475
* 10826 10683
+ 369 10827
* 1 10683
+ 10829 369
* 10830 433
+ 10831 17
= 10828 10832
s 9889
* 9348 517
+ 10835 5
* 10834 10836
+ 517 10837
* 1 10836
+ 10839 517
* 10840 9349
+ 10841 5
= 10838 10842
all 10843
s 9912
* 9379 17
+ 10846 5
* 10845 10847
+ 17 10848
* 1 10847
+ 10850 17
* 10851 9380
+ 10852 5
= 10849 10853
all 10854
all 10855
spec 460 307 1538
spec 10856 132 10857
spec 10844 5 10858
spec 10833 1 10859
mp 10824 10825 10860
intro 10861
mp 10689 10819 10862
intro 10863
mp 10692 1538 10864
= 9967 10697
imp 10866 89
all 10867
imp 10868 89
= 695 9435
imp 10870 89
all 10871
imp 10872 89
imp 10873 89
imp 9433 10874
imp 10875 89
* 9429 1
= 10877 5
imp 10878 89
all 10879
imp 10880 89
+ 695 5
= 10882 9435
imp 10883 89
all 10884
imp 10885 89
imp 10886 89
imp 9433 10887
imp 10888 89
imp 10881 10889
imp 10876 10890
+ 10835 117
* 10631 10892
* 566 695
s 10894
= 174 10895
imp 10896 89
all 10897
imp 10898 89
* 1 10895
+ 10900 17
= 1196 10901
imp 10902 89
all 10903
imp 10904 89
imp 10905 89
imp 10899 10906
imp 10907 89
* 10895 1
= 10909 5
imp 10910 89
all 10911
imp 10912 89
+ 1196 5
= 10914 10901
imp 10915 89
all 10916
imp 10917 89
imp 10918 89
imp 10899 10919
imp 10920 89
imp 10913 10921
imp 10908 10922
all 10923
= 174 9103
imp 10925 89
all 10926
imp 10927 89
+ 9108 17
= 1203 10929
imp 10930 89
all 10931
imp 10932 89
imp 10933 89
imp 10928 10934
imp 10935 89
* 9103 1
= 10937 5
imp 10938 89
all 10939
imp 10940 89
+ 1203 5
= 10942 10929
imp 10943 89
all 10944
imp 10945 89
imp 10946 89
imp 10928 10947
imp 10948 89
imp 10941 10949
imp 10936 10950
all 10951
all 10952
= 1286 467
imp 10954 89
all 10955
imp 10956 89
imp 10957 89
imp 465 10958
imp 10959 89
+ 1286 5
= 10961 467
imp 10962 89
all 10963
imp 10964 89
imp 10965 89
imp 465 10966
imp 10967 89
imp 479 10968
imp 10960 10969
all 10970
all 10971
all 10972
spec 493 517 1538
spec 10973 369 10974
spec 10953 5 10975
spec 10924 1 10976
spec 10891 10893 10977
mp 533 10978 1538
= 9967 10694
imp 10980 89
all 10981
imp 10982 89
* 1245 132
s 10984
= 10877 10985
imp 10986 89
all 10987
imp 10988 89
* 10985 5
= 10877 10990
imp 10991 89
all 10992
imp 10993 89
imp 10989 10994
= 10909 17
imp 10996 89
all 10997
imp 10998 89
= 10909 69
imp 11000 89
all 11001
imp 11002 89
imp 10999 11003
all 11004
spec 254 10628 1538
spec 11005 10631 11006
spec 10995 10892 11007
* 6 524
s 11009
* 11010 1
= 11011 10985
imp 11012 89
all 11013
imp 11014 89
imp 1570 11015
spec 11016 5 1538
mp 516 11017 1538
mp 10983 11008 11018
mp 10869 10979 11019
intro 11020
intro 11021
gen 11022
gen 11023
mp 10709 10865 11024
intro 11025
mp 10712 10718 11026
intro 11027
mp 10680 1538 11028
intro 11029
gen 11030
mp 10639 10662 11031
intro 11032
dne 11033
intro 11034
intro 11035
intro 11036
gen 11037
gen 11038
gen 11039
gen 11040
mp 557 10627 11041
intro 11042
mp 465 1538 1538
intro 11044
intro 11045
mp 473 1538 11046
intro 11047
dne 11048
mp 465 1538 11049
mp 471 1538 1538
intro 11051
intro 11052
mp 473 1538 11053
intro 11054
dne 11055
= 5120 10663
imp 11057 89
all 11058
imp 11059 89
= 9889 17
imp 11061 89
all 11062
+ 524 117
+ 9385 132
= 11064 11065
imp 11066 89
all 11067
imp 11068 89
* 8 9349
+ 11070 117
= 5120 11071
spec 11067 8 1538
* 18 9380
+ 11074 132
= 5296 11075
* 5 9349
+ 11077 117
refl 517
law 11079
subst 2955 517 11078 1538 11080
* 17 9380
+ 11082 132
+ 11083 1
= 11084 11075
* 9380 5
= 1 11086
refl 9889
law 11088
subst 11087 9889 17 1538 11089
subst 974 17 9889 11090 6755
+ 11083 11086
= 11092 1
* 1 4577
* 5 4577
+ 4760 117
+ 11095 11096
+ 5 11097
+ 4638 11098
+ 11094 11099
+ 1 11100
= 1 11075
= 11075 1
+ 11095 4760
+ 5 11104
+ 4638 11105
+ 11094 11106
+ 1 11107
+ 11108 117
* 369 517
* 5 11110
* 17 11110
+ 11112 4763
+ 17 11113
+ 4640 11114
+ 11111 11115
+ 5 11116
+ 11117 132
= 11118 1
+ 11107 117
+ 1 11120
+ 11116 132
+ 5 11122
= 11123 8
= 11122 1
+ 11106 117
+ 11094 11126
+ 11115 132
+ 11111 11128
+ 11111 1
= 11129 11130
= 11128 1
+ 11105 117
+ 4638 11133
+ 11114 132
+ 4640 11135
= 11136 4723
= 11135 1
+ 11104 117
+ 5 11139
+ 11113 132
+ 17 11141
= 11142 25
+ 11113 1
+ 11112 4802
= 11144 11145
* 517 524
* 117 11147
+ 11148 5
+ 11149 1
+ 11148 8
= 11150 11151
all 11152
spec 23 11095 1538
spec 11153 4760 11154
spec 11146 117 11155
refl 11140
law 11157
subst 11143 11139 11097 11156 11158
+ 11114 1
+ 17 11144
= 11160 11161
+ 117 8
= 164 11163
all 11164
spec 23 5 1538
spec 11165 11104 11166
spec 11162 117 11167
subst 11138 11140 11098 11159 11168
refl 11134
law 11170
subst 11137 11133 11098 11169 11171
+ 11115 1
+ 4640 11160
= 11173 11174
spec 5291 11105 5292
spec 11175 117 11176
subst 11132 11134 11099 11172 11177
refl 11127
law 11179
subst 11131 11126 11099 11178 11180
+ 11116 1
+ 11111 11173
= 11182 11183
* 17 11147
+ 11185 5
+ 11186 1
+ 11185 8
= 11187 11188
all 11189
spec 23 11094 1538
spec 11190 11106 11191
spec 11184 117 11192
subst 11125 11127 11100 11181 11193
refl 11121
law 11195
subst 11124 11120 11100 11194 11196
+ 11117 1
+ 5 11182
= 11198 11199
spec 23 1 1538
spec 22 11107 11201
spec 11200 117 11202
subst 11119 11121 11101 11197 11203
= 11075 4738
= 11074 1
+ 4577 369
+ 51 11207
* 13 11208
+ 11110 517
+ 51 11210
* 7438 11211
= 11212 1
+ 11094 4638
+ 1 11214
+ 11215 11105
+ 11111 4640
+ 5 11217
+ 11218 11114
= 11219 1
+ 11214 11105
+ 1 11221
+ 11217 11114
+ 5 11223
= 11224 8
+ 11217 1
+ 11111 4723
= 11226 11227
spec 11190 4638 11191
spec 11228 11105 11229
refl 11222
law 11231
subst 11225 11221 11107 11230 11232
+ 11218 1
+ 5 11226
= 11234 11235
spec 22 11214 11201
spec 11236 11105 11237
subst 11220 11222 11108 11233 11238
* 1 11208
* 5 11208
+ 11240 11241
* 5 11211
* 17 11211
+ 11243 11244
= 11245 1
+ 11215 11241
+ 11218 11244
= 11248 11234
= 11244 1
* 5 51
* 5 11207
+ 11251 11252
* 17 51
* 17 11210
+ 11254 11255
= 11256 1
+ 5 11252
+ 17 11255
= 11259 25
+ 11110 1
* 17 11261
+ 11112 70
= 11262 11263
* 117 8
+ 153 243
= 11265 11266
all 11267
spec 74 5 1538
spec 11268 4577 11269
spec 11264 369 11270
refl 11258
law 11272
subst 11260 11252 11104 11271 11273
+ 1 11255
= 11256 11275
spec 53 5 1538
refl 11253
law 11278
subst 11276 11251 5 11277 11279
subst 11257 11258 11105 11274 11280
* 17 221
+ 11254 70
= 11282 11283
spec 11268 51 11269
spec 11284 11207 11285
subst 11250 11253 11105 11281 11286
refl 11247
law 11288
subst 11249 11241 11105 11287 11289
+ 1 11244
= 11245 11291
= 11243 1
* 1 11207
+ 52 11294
* 5 11210
+ 11251 11296
= 11297 1
+ 1 11294
+ 5 11296
= 11300 8
* 5 11261
+ 11111 59
= 11302 11303
spec 74 1 1538
spec 73 4577 11305
spec 11304 369 11306
refl 11299
law 11308
subst 11301 11294 11214 11307 11309
+ 1 11296
= 11297 11311
spec 53 1 1538
refl 11295
law 11314
subst 11312 52 1 11313 11315
subst 11298 11299 11215 11310 11316
* 5 221
+ 11251 59
= 11318 11319
spec 73 51 11305
spec 11320 11207 11321
subst 11293 11295 11215 11317 11322
refl 11242
law 11324
subst 11292 11240 11215 11323 11325
subst 11246 11247 11216 11290 11326
* 7438 1
+ 59 70
= 11328 11329
spec 80 1 1538
spec 79 5 11331
spec 11330 11208 11332
subst 11213 11242 11216 11327 11333
subst 11213 11216 11108 11239 11334
* 13 9349
* 7438 9380
= 11337 11328
= 9380 1
+ 11207 51
+ 11210 51
= 11341 1
+ 51 369
+ 4577 11343
+ 11110 221
+ 51 11261
= 11345 11346
+ 11147 8
+ 11147 1
+ 5 11349
= 11348 11350
all 11351
spec 34 4577 1538
spec 11352 51 11353
spec 11347 369 11354
+ 369 51
+ 4577 11356
+ 517 51
+ 11110 11358
= 11359 11261
spec 7082 51 7083
refl 11357
law 11362
subst 11360 11356 11343 11361 11363
+ 11210 1
+ 11110 3107
= 11365 11366
+ 11147 5
+ 11368 1
= 11369 11348
all 11370
spec 23 4577 1538
spec 11371 369 11372
spec 11367 51 11373
subst 11342 11357 11344 11364 11374
subst 11342 11344 11208 11355 11375
s 11207
= 1 11341
+ 11207 0
s 11379
+ 11210 0
s 11381
= 11382 198
add0 11207
law 11384
refl 11380
law 11386
subst 11383 11379 11207 11385 11387
addS 11207 0
law 11389
subst 11342 11380 11377 11388 11390
refl 11340
law 11392
subst 11378 11340 11377 11391 11393
= 9380 198
= 9379 1
+ 51 132
* 11397 369
* 11343 517
= 11399 1
+ 369 4577
spec 7082 4577 7083
+ 10749 4577
* 51 517
+ 11404 11110
+ 1 11110
= 11405 11406
spec 56 369 1538
refl 11403
law 11409
subst 11407 10749 369 11408 11410
* 11343 1
+ 55 770
= 11412 11413
+ 51 5
* 11415 1
+ 55 59
= 11416 11417
all 11418
spec 80 51 1538
spec 11419 132 11420
spec 11414 369 11421
subst 11400 11403 11401 11411 11422
subst 11400 11401 11207 11402 11423
= 9379 4631
= 568 1
+ 132 51
spec 4813 51 4814
= 1 11356
= 11356 1
s 7859
+ 369 0
s 11432
= 11433 198
add0 132
law 11435
refl 11431
law 11437
subst 11434 7859 132 11436 11438
addS 132 0
law 11440
subst 11430 11431 566 11439 11441
refl 11427
law 11443
subst 11429 11427 566 11442 11444
subst 11426 11427 11397 11428 11445
refl 9348
law 11447
subst 11425 566 11397 11446 11448
subst 11396 11398 11207 11424 11449
refl 9349
law 11451
subst 11395 9348 11207 11450 11452
subst 11339 11377 11340 11394 11453
subst 11339 11340 11208 11376 11454
refl 11336
law 11456
subst 11338 9349 11208 11455 11457
= 11074 9385
refl 11070
law 11460
subst 11459 8 13 8236 11461
subst 11206 11336 11209 11458 11462
subst 11206 11209 11108 11335 11463
refl 11071
law 11465
subst 11205 11070 11108 11464 11466
subst 11103 11109 11101 11204 11467
subst 11102 11071 11101 11468 11466
+ 11098 11215
+ 4763 132
+ 11112 11471
+ 17 11472
+ 11473 11218
= 11474 1
+ 4638 11097
+ 11094 11476
+ 1 11477
+ 5 11478
+ 4640 11472
+ 11111 11480
+ 5 11481
+ 17 11482
= 11483 1
+ 5 11477
+ 1 11485
+ 17 11481
+ 5 11487
= 11488 8
= 11487 1
+ 5 11476
+ 11094 11491
+ 17 11480
+ 11111 11493
= 11494 11130
+ 17 4723
+ 4640 25
= 11496 11497
+ 5 118
= 11163 11499
all 11500
spec 34 5 1538
spec 11501 4638 11502
spec 11498 11097 11503
refl 11492
law 11505
subst 11495 11491 11099 11504 11506
+ 17 11130
+ 11111 25
= 11508 11509
spec 11501 11094 11502
spec 11510 11476 11511
subst 11490 11492 11100 11507 11512
refl 11486
law 11514
subst 11489 11485 11100 11513 11515
spec 11501 1 11502
spec 32 11477 11517
subst 11484 11486 11101 11516 11518
+ 11097 11215
+ 5 11520
+ 11472 11218
+ 17 11522
= 11523 25
= 11522 1
+ 4638 11096
+ 11094 11526
+ 1 11527
+ 11095 11528
+ 4640 11471
+ 11111 11530
+ 5 11531
+ 11112 11532
= 11533 1
+ 11095 11527
+ 1 11535
+ 11112 11531
+ 5 11537
= 11538 8
= 11537 1
+ 11095 11526
+ 11094 11541
+ 11112 11530
+ 11111 11543
= 11544 11130
+ 11112 4723
+ 11112 1
+ 4640 11547
= 11546 11548
+ 11148 1
+ 5 11550
= 11151 11551
all 11552
spec 34 11095 1538
spec 11553 4638 11554
spec 11549 11096 11555
refl 11542
law 11557
subst 11545 11541 11476 11556 11558
+ 11112 11130
+ 11111 11547
= 11560 11561
spec 11553 11094 11554
spec 11562 11526 11563
subst 11540 11542 11477 11559 11564
refl 11536
law 11566
subst 11539 11535 11477 11565 11567
+ 11112 8
+ 5 11547
= 11569 11570
spec 11553 1 11554
spec 11571 11527 11572
subst 11534 11536 11478 11568 11573
+ 11096 11215
+ 11095 11575
+ 11471 11218
+ 11112 11577
= 11578 11547
= 11577 1
+ 11094 4683
+ 1 11581
+ 4760 11582
+ 11111 4685
+ 5 11584
+ 4763 11585
= 11586 1
+ 4760 11581
+ 1 11588
+ 4763 11584
+ 5 11590
= 11591 8
= 11590 1
+ 4760 4683
+ 11094 11594
+ 4763 4685
+ 11111 11596
= 11597 11130
+ 4763 4723
+ 4640 4802
= 11599 11600
+ 5008 1
+ 5 11602
= 5324 11603
all 11604
spec 34 4760 1538
spec 11605 4638 11606
spec 11601 117 11607
refl 11595
law 11609
subst 11598 11594 11526 11608 11610
+ 4763 11130
+ 11111 4802
= 11612 11613
spec 11605 11094 11606
spec 11614 4683 11615
subst 11593 11595 11527 11611 11616
refl 11589
law 11618
subst 11592 11588 11527 11617 11619
+ 4763 8
+ 5 4802
= 11621 11622
spec 11605 1 11606
spec 11623 11581 11624
subst 11587 11589 11528 11620 11625
+ 117 11215
+ 4760 11627
+ 132 11218
+ 4763 11629
= 11630 4802
= 11629 1
+ 117 11214
+ 1 11633
+ 132 11217
+ 5 11635
= 11636 8
= 11635 1
+ 11094 4737
+ 11111 5244
= 11640 11130
refl 11639
law 11642
subst 11641 4737 4683 4741 11643
+ 132 11130
+ 11111 133
= 11645 11646
+ 369 8
+ 5 4811
= 11648 11649
all 11650
spec 34 117 1538
spec 11651 11094 11652
spec 11647 4638 11653
subst 11638 11639 11581 11644 11654
refl 11634
law 11656
subst 11637 11633 11581 11655 11657
spec 11651 1 11652
spec 5238 11214 11659
subst 11632 11634 11582 11658 11660
refl 11628
law 11662
subst 11631 11627 11582 11661 11663
+ 11471 1
+ 4763 133
= 11665 11666
spec 5326 117 5327
spec 11667 11215 11668
subst 11580 11628 11583 11664 11669
subst 11580 11583 11528 11626 11670
refl 11576
law 11672
subst 11579 11575 11528 11671 11673
+ 11472 1
+ 11112 11665
= 11675 11676
spec 11153 11096 11154
spec 11677 11215 11678
subst 11525 11576 11529 11674 11679
subst 11525 11529 11478 11574 11680
refl 11521
law 11682
subst 11524 11520 11478 11681 11683
+ 11473 1
+ 17 11675
= 11685 11686
spec 11165 11097 11166
spec 11687 11215 11688
subst 11475 11521 11479 11684 11689
subst 11475 11479 11101 11519 11690
+ 11098 9889
+ 11473 11086
= 11693 11685
= 11086 1
* 11208 1
* 11211 5
= 11697 1
* 11207 1
+ 55 11699
* 51 5
* 11210 5
+ 11701 11702
= 11703 1
+ 1 11699
+ 5 11702
= 11706 8
= 11702 1
* 4577 1
+ 11709 770
* 11110 5
+ 11711 1086
= 11712 1
+ 11094 770
+ 11111 1086
= 11715 11130
refl 11714
law 11717
subst 11716 770 4638 4651 11718
= 11712 5267
= 11711 1
* 132 4638
* 369 4640
= 11723 1
* 4919 369
* 4760 1
* 5 770
= 11726 11727
spec 85 132 4644
spec 11728 369 11729
* 795 369
* 767 517
= 11732 4631
spec 4991 1 4992
refl 11731
law 11735
subst 11733 795 4919 11734 11736
= 1 11732
* 767 1
* 369 59
= 11739 11740
all 4658
spec 86 132 1538
spec 11742 1 11743
spec 11741 369 11744
subst 11738 11731 11722 11745 11736
subst 11724 11731 11725 11737 11746
subst 11724 11725 11094 11730 11747
* 132 770
* 369 1086
= 11750 770
refl 11749
law 11752
subst 11751 770 4638 4651 11753
* 11110 1
* 369 1088
= 11755 11756
spec 11742 369 11743
spec 11757 1 11758
subst 11721 11749 11722 11754 11759
subst 11721 11722 11094 11748 11760
refl 11710
law 11762
subst 11720 11709 11094 11761 11763
subst 11713 11714 11214 11719 11764
* 11210 1
+ 11755 1088
= 11766 11767
* 11368 1
* 11147 1
+ 11770 59
= 11769 11771
all 11772
spec 80 4577 1538
spec 11773 369 11774
spec 11768 1 11775
subst 11708 11710 11214 11765 11776
refl 11705
law 11778
subst 11707 11699 11214 11777 11779
+ 1 11702
= 11703 11781
spec 56 1 1538
refl 11700
law 11784
subst 11782 55 1 11783 11785
subst 11704 11705 11215 11780 11786
* 11211 1
+ 55 11766
= 11788 11789
spec 11419 11207 11420
spec 11790 1 11791
subst 11698 11700 11215 11787 11792
= 11086 64
subst 11794 9349 11208 11455 11089
subst 11695 11696 11215 11793 11795
refl 11692
law 11797
subst 11694 9889 11215 11796 11798
+ 1 11086
= 11092 11800
= 11083 1
= 11083 4738
= 11082 1
= 11082 70
refl 11077
law 11806
subst 11805 9349 11208 11455 11807
subst 11804 11241 11105 11287 11808
refl 11078
law 11810
subst 11803 11077 11105 11809 11811
subst 11802 11133 11098 11169 11812
+ 11078 9889
refl 11814
law 11815
subst 11801 11078 11098 11813 11816
subst 11093 11692 11470 11799 11817
subst 11093 11470 11101 11691 11818
subst 11093 11101 11071 11469 11819
subst 11085 9889 17 11091 11820
subst 11076 11078 517 11081 11821
mp 11072 11073 11822
intro 11823
mp 11069 1538 11824
intro 11825
gen 11826
mp 11063 1538 11827
intro 11828
dne 11829
mp 11060 1538 11830
intro 11831
gen 11832
mp 470 11056 11833
intro 11834
dne 11835
mp 484 11050 11836
intro 11837
intro 11838
intro 11839
gen 11840
gen 11841
gen 11842
gen 11843
gen 11844
mp 494 11043 11845
intro 11846
* 671 947
+ 117 11848
= 11849 1
* 1 4624
* 1 1165
* 117 117
* 17 11853
* 1 11854
+ 17 1165
+ 5 11856
+ 11855 11857
+ 11852 11858
+ 11851 11859
+ 64 11860
* 5 947
+ 11862 117
* 11863 566
+ 11864 17
= 1 11865
= 11865 1
+ 11855 11856
+ 11852 11868
+ 11851 11869
+ 64 11870
+ 11871 5
* 5 1163
* 5 4566
* 132 132
* 117 11875
* 5 11876
+ 117 4566
+ 11877 11878
+ 11874 11879
+ 11873 11880
+ 4774 11881
+ 11882 17
= 11883 1
+ 11870 5
+ 64 11885
+ 11881 17
+ 4774 11887
+ 4774 1
= 11888 11889
= 11887 1
+ 11869 5
+ 11851 11892
+ 11880 17
+ 11873 11894
+ 11873 1
= 11895 11896
= 11894 1
+ 11868 5
+ 11852 11899
+ 11879 17
+ 11874 11901
+ 11874 1
= 11902 11903
= 11901 1
+ 11856 5
+ 11855 11906
+ 11878 17
+ 11877 11908
+ 11877 1
= 11909 11910
= 11908 1
+ 5 1165
+ 17 11913
+ 117 25
+ 17 118
= 11915 11916
spec 5239 5 5240
spec 11917 1165 11918
+ 1165 5
+ 17 11920
+ 4566 17
+ 117 11922
= 11923 118
spec 4617 5 4618
refl 11921
law 11926
subst 11924 11920 11913 11925 11927
+ 11878 1
+ 117 4615
= 11929 11930
spec 5256 1165 5257
spec 11931 5 11932
subst 11912 11921 11914 11928 11933
subst 11912 11914 11857 11919 11934
refl 11907
law 11936
subst 11911 11906 11857 11935 11937
+ 11879 1
+ 11877 11929
= 11939 11940
* 369 369
* 132 11942
* 17 11943
+ 11944 5
+ 11945 1
+ 11944 8
= 11946 11947
all 11948
spec 23 11855 1538
spec 11949 11856 11950
spec 11941 5 11951
subst 11905 11907 11858 11938 11952
refl 11900
law 11954
subst 11904 11899 11858 11953 11955
+ 11880 1
+ 11874 11939
= 11957 11958
* 17 4577
+ 11960 5
+ 11961 1
+ 11960 8
= 11962 11963
all 11964
spec 23 11852 1538
spec 11965 11868 11966
spec 11959 5 11967
subst 11898 11900 11859 11956 11968
refl 11893
law 11970
subst 11897 11892 11859 11969 11971
+ 11881 1
+ 11873 11957
= 11973 11974
* 17 4564
+ 11976 5
+ 11977 1
+ 11976 8
= 11978 11979
all 11980
spec 23 11851 1538
spec 11981 11869 11982
spec 11975 5 11983
subst 11891 11893 11860 11972 11984
refl 11886
law 11986
subst 11890 11885 11860 11985 11987
+ 11882 1
+ 4774 11973
= 11989 11990
+ 11920 1
+ 1165 8
= 11992 11993
all 11994
spec 23 64 1538
spec 11995 11870 11996
spec 11991 5 11997
subst 11884 11886 11861 11988 11998
= 11865 42
= 11864 1
+ 11852 17
+ 64 12002
+ 51 117
* 12003 12004
+ 11874 117
+ 4774 12006
* 12007 11397
= 12008 1
+ 64 11851
+ 12010 11869
+ 4774 11873
+ 12012 1
+ 4774 11896
= 12013 12014
spec 11995 11851 11996
spec 12015 11869 12016
* 64 12004
* 12002 12004
+ 12018 12019
* 4774 11397
* 12006 11397
+ 12021 12022
= 12023 1
+ 12010 12019
+ 12012 12022
= 12026 12013
= 12022 1
+ 11852 11855
+ 12029 11856
+ 11874 11877
+ 12031 1
+ 11874 11910
= 12032 12033
spec 11965 11855 11966
spec 12034 11856 12035
* 11852 12004
* 17 12004
+ 12037 12038
* 11874 11397
* 117 11397
+ 12040 12041
= 12042 1
+ 12029 12038
+ 12031 12041
= 12045 12032
= 12041 1
+ 11254 1165
* 117 51
+ 12049 4566
= 12050 4616
spec 53 17 1538
refl 12048
law 12053
subst 12051 11254 17 12052 12054
* 117 221
+ 12049 243
= 12056 12057
spec 4730 51 4731
spec 12058 117 12059
subst 12047 12048 11856 12055 12060
refl 12044
law 12062
subst 12046 12038 11856 12061 12063
+ 1 12041
= 12042 12065
= 12040 1
* 11852 51
* 11852 117
+ 12068 12069
* 11874 51
* 11874 132
+ 12071 12072
= 12073 1
+ 11852 12069
+ 11874 12072
= 12076 11903
= 12072 1
* 1165 117
* 1 12079
* 4566 132
* 5 12081
= 12082 59
* 4566 1
* 117 795
= 12084 12085
spec 4713 117 4714
spec 12086 117 12087
refl 12080
law 12089
subst 12083 12079 11854 12088 12090
* 11874 1
* 5 12084
= 12092 12093
spec 85 1165 4644
spec 12094 117 12095
subst 12078 12080 11855 12091 12096
refl 12075
law 12098
subst 12077 12069 11855 12097 12099
+ 1 12072
= 12073 12101
spec 53 11852 1538
refl 12070
law 12104
subst 12102 12068 11852 12103 12105
subst 12074 12075 12029 12100 12106
* 11874 221
+ 12071 12092
= 12108 12109
* 11960 8
* 11960 5
* 11960 1
+ 12112 12113
= 12111 12114
all 12115
spec 74 11852 1538
spec 12116 51 12117
spec 12110 117 12118
subst 12067 12070 12029 12107 12119
refl 12039
law 12121
subst 12066 12037 12029 12120 12122
subst 12043 12044 12030 12064 12123
* 12006 1
+ 12092 243
= 12125 12126
* 11961 1
+ 12113 59
= 12128 12129
all 12130
spec 80 11852 1538
spec 12131 17 12132
spec 12127 12004 12133
subst 12028 12039 12030 12124 12134
subst 12028 12030 11869 12036 12135
refl 12025
law 12137
subst 12027 12019 11869 12136 12138
+ 1 12022
= 12023 12140
= 12021 1
* 64 51
* 64 117
+ 12143 12144
* 4774 51
* 4774 132
+ 12146 12147
= 12148 1
+ 64 12144
+ 4774 12147
= 12151 11889
* 4774 1
* 5 70
= 12153 12154
spec 85 5 4644
spec 12155 117 12156
refl 12150
law 12158
subst 12152 12144 11851 12157 12159
+ 1 12147
= 12148 12161
spec 53 64 1538
refl 12145
law 12164
subst 12162 12143 64 12163 12165
subst 12149 12150 12010 12160 12166
* 4774 221
+ 12146 12153
= 12168 12169
* 1165 8
* 1165 5
+ 12172 4776
= 12171 12173
all 12174
spec 74 64 1538
spec 12175 51 12176
spec 12170 117 12177
subst 12142 12145 12010 12167 12178
refl 12020
law 12180
subst 12141 12018 12010 12179 12181
subst 12024 12025 12011 12139 12182
* 12007 1
+ 12153 12125
= 12184 12185
* 11920 1
+ 4776 59
= 12187 12188
all 12189
spec 80 64 1538
spec 12190 12002 12191
spec 12186 12004 12192
subst 12009 12020 12011 12183 12193
subst 12009 12011 11871 12017 12194
* 12003 288
* 12007 566
= 12197 12184
= 566 1
+ 117 51
spec 4739 51 4740
= 1 11427
= 11427 1
s 5773
= 11431 198
refl 12204
law 12206
subst 12205 5773 117 5775 12207
addS 117 0
law 12209
subst 12203 12204 288 12208 12210
refl 12200
law 12212
subst 12202 12200 288 12211 12213
subst 12199 12200 12004 12201 12214
refl 12196
law 12216
subst 12198 288 12004 12215 12217
* 1 566
= 11864 12219
= 11863 1
+ 64 11852
+ 12222 17
+ 4774 11874
+ 12224 1
+ 4774 11903
= 12225 12226
spec 11995 11852 11996
spec 12227 17 12228
= 11863 5296
= 11862 1
* 1 11913
* 5 25
+ 4774 59
= 12233 12234
spec 73 5 11305
spec 12235 1165 12236
= 11862 59
= 947 1
= 947 42
refl 450
law 12241
subst 12240 353 1165 4922 12242
subst 12239 11920 11913 11925 12243
refl 453
law 12245
subst 12238 450 11913 12244 12246
subst 12231 12232 12222 12237 12247
refl 454
law 12249
subst 12230 453 12222 12248 12250
subst 12221 12223 12003 12229 12251
refl 455
law 12253
subst 12220 454 12003 12252 12254
subst 12001 12196 12005 12218 12255
subst 12001 12005 11871 12195 12256
refl 456
law 12258
subst 12000 455 11871 12257 12259
subst 11867 11872 11861 11999 12260
subst 11866 456 11861 12261 12259
+ 11855 11913
+ 11852 12263
+ 11851 12264
+ 64 12265
+ 17 12266
+ 17 4566
+ 11877 12268
+ 11874 12269
+ 11873 12270
+ 4774 12271
+ 117 12272
= 12273 1
+ 17 12265
+ 64 12275
+ 117 12271
+ 4774 12277
= 12278 11889
= 12277 1
+ 17 12264
+ 11851 12281
+ 117 12270
+ 11873 12283
= 12284 11896
= 12283 1
+ 17 12263
+ 11852 12287
+ 117 12269
+ 11874 12289
= 12290 11903
= 12289 1
+ 11855 11914
+ 117 12268
+ 11877 12294
= 12295 11910
refl 12293
law 12297
subst 12296 11914 11857 11919 12298
+ 117 11910
+ 11877 118
= 12300 12301
spec 5239 11855 5240
spec 12302 11913 12303
subst 12292 12293 11858 12299 12304
refl 12288
law 12306
subst 12291 12287 11858 12305 12307
+ 117 11903
+ 11874 118
= 12309 12310
spec 5239 11852 5240
spec 12311 12263 12312
subst 12286 12288 11859 12308 12313
refl 12282
law 12315
subst 12285 12281 11859 12314 12316
+ 117 11896
+ 11873 118
= 12318 12319
spec 5239 11851 5240
spec 12320 12264 12321
subst 12280 12282 11860 12317 12322
refl 12276
law 12324
subst 12279 12275 11860 12323 12325
+ 117 11889
+ 4774 118
= 12327 12328
spec 5239 64 5240
spec 12329 12265 12330
subst 12274 12276 11861 12326 12331
= 11849 118
= 11848 1
+ 1 4649
+ 51 12335
* 12336 11913
* 5 132
+ 5 12338
+ 51 12339
* 12340 12268
= 12341 1
+ 11851 12029
+ 64 12343
+ 11913 12344
+ 11873 12031
+ 4774 12346
+ 12268 12347
= 12348 1
+ 11855 1165
+ 11852 12350
+ 11851 12351
+ 64 12352
+ 5 12353
+ 11877 4566
+ 11874 12355
+ 11873 12356
+ 4774 12357
+ 17 12358
= 12359 1
+ 5 12352
+ 64 12361
+ 17 12357
+ 4774 12363
= 12364 11889
= 12363 1
+ 5 12351
+ 11851 12367
+ 17 12356
+ 11873 12369
= 12370 11896
= 12369 1
+ 5 12350
+ 11852 12373
+ 17 12355
+ 11874 12375
= 12376 11903
+ 17 11910
+ 11877 25
= 12378 12379
spec 11501 11855 11502
spec 12380 1165 12381
refl 12374
law 12383
subst 12377 12373 12263 12382 12384
+ 17 11903
+ 11874 25
= 12386 12387
spec 11501 11852 11502
spec 12388 12350 12389
subst 12372 12374 12264 12385 12390
refl 12368
law 12392
subst 12371 12367 12264 12391 12393
+ 17 11896
+ 11873 25
= 12395 12396
spec 11501 11851 11502
spec 12397 12351 12398
subst 12366 12368 12265 12394 12399
refl 12362
law 12401
subst 12365 12361 12265 12400 12402
+ 17 11889
+ 4774 25
= 12404 12405
spec 11501 64 11502
spec 12406 12352 12407
subst 12360 12362 12266 12403 12408
+ 1165 12344
+ 5 12410
+ 4566 12347
+ 17 12412
= 12413 25
= 12412 1
+ 1165 12343
+ 64 12416
+ 4566 12346
+ 4774 12418
= 12419 11889
= 12418 1
+ 1165 12029
+ 11851 12422
+ 4566 12031
+ 11873 12424
= 12425 11896
= 12424 1
+ 1165 11855
+ 11852 12428
+ 4566 11877
+ 11874 12430
= 12431 11903
spec 4617 11855 4618
refl 12429
law 12434
subst 12432 12428 12350 12433 12435
+ 4566 11903
+ 11874 4615
= 12437 12438
+ 4577 8
+ 4577 1
+ 5 12441
= 12440 12442
all 12443
spec 34 1165 1538
spec 12444 11852 12445
spec 12439 11855 12446
subst 12427 12429 12351 12436 12447
refl 12423
law 12449
subst 12426 12422 12351 12448 12450
+ 4566 11896
+ 11873 4615
= 12452 12453
spec 12444 11851 12445
spec 12454 12029 12455
subst 12421 12423 12352 12451 12456
refl 12417
law 12458
subst 12420 12416 12352 12457 12459
+ 4566 11889
+ 4774 4615
= 12461 12462
spec 12444 64 12445
spec 12463 12343 12464
subst 12415 12417 12353 12460 12465
refl 12411
law 12467
subst 12414 12410 12353 12466 12468
+ 12268 1
+ 17 4615
= 12470 12471
spec 11165 1165 11166
spec 12472 12344 12473
subst 12349 12411 12354 12469 12474
subst 12349 12354 12266 12409 12475
* 51 11913
* 12335 11913
+ 12477 12478
* 51 12268
* 12339 12268
+ 12480 12481
= 12482 1
+ 11913 12478
+ 12268 12481
= 12485 12470
= 12481 1
+ 11851 11855
+ 12222 12488
+ 11873 11877
+ 12224 12490
= 12491 1
+ 11852 12488
+ 64 12493
+ 11874 12490
+ 4774 12495
= 12496 11889
+ 11874 11896
+ 11873 11903
= 12498 12499
+ 11960 1
+ 5 12501
= 11963 12502
all 12503
spec 34 11852 1538
spec 12504 11851 12505
spec 12500 11855 12506
refl 12494
law 12508
subst 12497 12493 12343 12507 12509
spec 12227 12488 12228
subst 12492 12494 12344 12510 12511
* 4649 11913
+ 12232 12513
* 5 12268
* 12338 12268
+ 12515 12516
= 12517 1
+ 12222 12513
+ 12224 12516
= 12520 12225
= 12516 1
* 4649 5
* 4649 1165
+ 12523 12524
* 12338 17
* 12338 4566
+ 12526 12527
= 12528 1
+ 11851 12524
+ 11873 12527
= 12531 11896
= 12527 1
* 117 1165
* 1 12534
* 132 4566
* 5 12536
= 12537 59
= 12536 1
* 353 117
* 946 132
= 12541 4919
refl 12540
law 12543
subst 12542 353 1165 4922 12544
= 1 12541
* 946 1
* 132 243
= 12547 12548
all 11741
spec 86 117 1538
spec 12550 17 12551
spec 12549 117 12552
subst 12546 12540 12534 12553 12544
subst 12539 12540 12079 12545 12554
subst 12539 12079 11854 12088 12555
refl 12535
law 12557
subst 12538 12534 11854 12556 12558
* 12338 1
* 5 795
= 12560 12561
spec 85 117 4644
spec 12562 1165 12563
subst 12533 12535 11855 12559 12564
refl 12530
law 12566
subst 12532 12524 11855 12565 12567
+ 1 12527
= 12528 12569
= 12526 1
* 1 153
* 5 151
= 12573 59
spec 4920 5 4921
refl 12572
law 12576
subst 12574 153 4624 12575 12577
spec 12562 5 12563
subst 12571 12572 11851 12578 12579
refl 12525
law 12581
subst 12570 12523 11851 12580 12582
subst 12529 12530 12488 12568 12583
* 12338 25
+ 12526 12560
= 12585 12586
* 4525 8
* 4525 5
* 4525 1
+ 12589 12590
= 12588 12591
all 12592
spec 74 4649 1538
spec 12593 5 12594
spec 12587 1165 12595
subst 12522 12525 12488 12584 12596
refl 12519
law 12598
subst 12521 12513 12488 12597 12599
+ 1 12516
= 12517 12601
refl 12514
law 12603
subst 12602 12232 12222 12237 12604
subst 12518 12519 12489 12600 12605
* 12339 1
+ 59 12560
= 12607 12608
spec 79 4649 11331
spec 12609 11913 12610
subst 12487 12514 12489 12606 12611
subst 12487 12489 12344 12512 12612
refl 12484
law 12614
subst 12486 12478 12344 12613 12615
+ 1 12481
= 12482 12617
= 12480 1
* 51 1165
+ 11701 12620
* 51 4566
+ 10791 12622
= 12623 1
+ 5 12620
+ 17 12622
= 12626 25
spec 56 1165 1538
refl 12625
law 12629
subst 12627 12620 1165 12628 12630
+ 1 12622
= 12623 12632
spec 56 5 1538
refl 12621
law 12635
subst 12633 11701 5 12634 12636
subst 12624 12625 11913 12631 12637
* 51 25
+ 10791 55
= 12639 12640
* 51 8
+ 11701 55
= 12642 12643
all 12644
spec 74 51 1538
spec 12645 5 12646
spec 12641 1165 12647
subst 12619 12621 11913 12638 12648
refl 12479
law 12650
subst 12618 12477 11913 12649 12651
subst 12483 12484 12345 12616 12652
* 12340 1
+ 55 12607
= 12654 12655
spec 11419 12335 11420
spec 12656 11913 12657
subst 12342 12479 12345 12653 12658
subst 12342 12345 12266 12476 12659
* 12336 450
* 12340 947
= 12662 12654
refl 12661
law 12664
subst 12663 450 11913 12244 12665
* 1 947
= 11848 12667
= 671 1
+ 12335 51
+ 12339 51
= 12671 1
+ 51 4649
+ 1 12673
+ 5 221
+ 51 8
= 12675 12676
spec 34 1 1538
spec 33 51 12678
spec 12677 4649 12679
+ 4649 51
+ 1 12681
+ 12338 51
+ 5 12683
= 12684 8
+ 12338 1
+ 1 12338
= 12686 12687
spec 15 4649 1538
spec 12688 51 12689
refl 12682
law 12691
subst 12685 12681 12673 12690 12692
+ 12339 1
+ 5 12686
= 12694 12695
spec 22 4649 11201
spec 12696 51 12697
subst 12672 12682 12674 12693 12698
subst 12672 12674 12336 12680 12699
s 12335
= 1 12671
+ 12335 0
s 12703
+ 12339 0
s 12705
= 12706 198
add0 12335
law 12708
refl 12704
law 12710
subst 12707 12703 12335 12709 12711
addS 12335 0
law 12713
subst 12672 12704 12701 12712 12714
refl 12670
law 12716
subst 12702 12670 12701 12715 12717
= 671 198
= 573 1
* 12004 1
* 11397 5
= 12722 1
+ 55 243
+ 11701 793
= 12725 1
+ 1 243
+ 5 793
= 12728 8
refl 12727
law 12730
subst 12729 243 4649 8179 12731
+ 1 793
= 12725 12733
refl 12724
law 12735
subst 12734 55 1 11783 12736
subst 12726 12727 12335 12732 12737
* 11397 1
+ 55 795
= 12739 12740
spec 11419 117 11420
spec 12741 1 12742
subst 12723 12724 12335 12738 12743
= 573 64
refl 293
law 12746
subst 12745 288 12004 12215 12747
subst 12720 12721 12335 12744 12748
refl 449
law 12750
subst 12719 293 12335 12749 12751
subst 12669 12701 12670 12718 12752
subst 12669 12670 12336 12700 12753
refl 451
law 12755
subst 12668 449 12336 12754 12756
subst 12334 12661 12337 12666 12757
subst 12334 12337 12266 12660 12758
refl 452
law 12760
subst 12333 451 12266 12759 12761
subst 11850 12267 11861 12332 12762
subst 11850 11861 456 12262 12763
gen 12764
gen 12765
gen 12766
gen 12767
mp 461 11847 12768
intro 12769
imp 428 10635
all 12771
imp 12772 89
all 12773
imp 12774 89
imp 209 12775
all 12776
spec 12776 1 1538
spec 97 1 1538
mp 97 12778 12779
intro 12780
imp 292 10635
all 12782
imp 12783 89
all 12784
imp 12785 89
imp 384 12786
imp 12776 12787
all 12788
= 7 0
imp 12790 89
all 12791
imp 12792 89
imp 12793 439
all 12794
imp 12795 89
all 12796
imp 12797 89
imp 102 12798
ind 12776
s 6431
* 12801 1
* 308 0
s 12803
= 12802 12804
imp 12805 89
all 12806
imp 12807 89
imp 12793 12808
all 12809
spec 12796 0 1538
spec 186 1 1538
imp 102 191
imp 9249 12813
spec 7445 0 7446
spec 12814 1 12815
mp 12793 12816 1538
mp 102 12817 6648
mp 185 12812 12818
intro 12819
dne 12820
intro 12821
gen 12822
mp 12810 12811 12823
intro 12824
intro 12825
mp 12799 12800 12826
spec 9848 5 9849
mp 107 12828 9851
mp 384 12829 1538
mp 209 1538 12830
* 9380 17
s 12832
= 10645 12833
imp 12834 89
all 12835
imp 12836 89
imp 6803 12837
all 12838
imp 12839 89
all 12840
imp 12841 89
* 389 5
= 12843 10834
imp 12844 89
all 12845
imp 12846 89
imp 12847 89
all 12848
* 519 5
= 12850 10845
imp 12851 89
all 12852
imp 12853 89
imp 12854 89
all 12855
imp 12856 89
imp 914 12857
imp 7594 12858
imp 9378 12859
imp 1060 12860
imp 6421 9424
imp 234 12862
all 12863
* 690 5
s 10877
= 12865 12866
imp 12867 89
all 12868
imp 12869 89
imp 12870 89
all 12871
imp 12872 89
imp 384 12873
imp 9509 12874
imp 12864 12875
imp 1549 12876
all 12877
= 59 695
imp 12879 89
all 12880
imp 12881 89
imp 368 12882
imp 234 12883
all 12884
* 8689 5
* 9600 1
s 12887
= 12886 12888
imp 12889 89
all 12890
imp 12891 89
imp 12892 89
all 12893
imp 12894 89
imp 384 12895
imp 380 12896
imp 12885 12897
imp 1607 12898
all 12899
all 12900
spec 405 117 1538
spec 12901 17 12902
spec 12878 17 12903
spec 12861 5 12904
mp 364 12905 1538
mp 376 12906 1538
mp 7590 12907 7634
mp 865 12908 1538
* 1245 17
s 12910
= 11011 12911
imp 12912 89
all 12913
imp 12914 89
imp 6818 12915
all 12916
imp 12917 89
all 12918
imp 12919 89
= 7 1228
imp 12921 89
all 12922
imp 12923 89
* 9684 1
* 3064 17
s 12926
= 12925 12927
imp 12928 89
all 12929
imp 12930 89
imp 12924 12931
all 12932
imp 12933 89
all 12934
imp 12935 89
* 132 12911
+ 12937 17
* 1245 12938
s 12939
= 11011 12940
imp 12941 89
all 12942
imp 12943 89
imp 6818 12944
all 12945
* 17 10834
+ 12947 1
spec 12934 12948 1538
* 8689 1
= 12950 5
imp 12951 89
all 12952
imp 12953 89
s 11086
* 10694 12955
* 117 12955
+ 12957 5
* 9380 12958
s 12959
= 1 12940
* 1245 1
s 12962
* 132 12963
+ 12964 1
* 1245 12965
s 12966
* 10985 12963
= 12967 12968
* 3064 1
s 12970
* 5 12971
+ 12972 1
* 3064 12973
s 12974
* 3064 5
s 12976
* 12977 12971
= 12975 12978
all 12979
spec 416 9380 1538
spec 12980 117 12981
spec 12969 5 12982
refl 12960
law 12984
subst 12961 12960 12956 12983 12985
imp 1624 89
* 10985 12911
= 11011 12988
imp 12989 89
all 12990
imp 12991 89
* 3064 369
s 12993
= 12950 12994
imp 12995 89
all 12996
imp 12997 89
* 12994 5
= 12950 12999
imp 13000 89
all 13001
imp 13002 89
imp 12998 13003
= 10937 17
imp 13005 89
all 13006
imp 13007 89
= 10937 69
imp 13009 89
all 13010
imp 13011 89
imp 13008 13012
all 13013
* 198 517
s 13015
spec 254 13016 1538
spec 13014 10694 13017
spec 13004 12955 13018
= 12925 12994
imp 13020 89
all 13021
imp 13022 89
imp 1570 13023
spec 13024 1 1538
spec 214 132 10589
spec 257 1 1538
spec 256 132 13027
mp 6818 13028 1538
mp 8725 13026 13029
mp 12987 13030 1538
mp 955 13025 13031
mp 11015 13019 13032
mp 12992 1538 13033
intro 13034
* 3064 117
s 13036
* 12994 13037
= 12925 13038
imp 13039 89
all 13040
imp 13041 89
subst 5629 1 132 1538 5638
* 1228 695
s 13044
* 13045 1
= 13046 5
imp 13047 89
all 13048
imp 13049 89
* 12955 10694
= 1 12988
* 10985 1
* 1 10985
= 13053 13054
spec 66 10694 1538
spec 13055 12955 13056
refl 12956
law 13058
subst 13052 12956 13051 13057 13059
* 568 524
s 13061
* 13062 1
= 13063 12911
imp 13064 89
all 13065
imp 13066 89
= 13046 13037
imp 13068 89
all 13069
imp 13070 89
* 13037 5
= 13046 13072
imp 13073 89
all 13074
imp 13075 89
imp 13071 13076
* 3047 1196
s 13078
* 13079 1
= 13080 17
imp 13081 89
all 13082
imp 13083 89
= 13080 69
imp 13085 89
all 13086
imp 13087 89
imp 13084 13088
all 13089
* 566 517
s 13091
spec 254 13092 1538
spec 13090 12955 13093
spec 13077 10694 13094
* 13092 17
= 13096 12955
spec 13065 17 1538
mp 13097 13098 1538
intro 13099
mp 13067 13095 13100
subst 13050 13051 12956 13060 13101
subst 13042 132 1 13043 13102
mp 12992 1538 13103
intro 13104
mp 12987 13035 13105
intro 13106
dne 13107
subst 12954 12956 12960 12986 13108
intro 13109
gen 13110
mp 12946 12949 13111
intro 13112
mp 12936 1538 13113
intro 13114
gen 13115
mp 12846 1538 13116
intro 13117
dne 13118
mp 12920 1538 13119
intro 13120
gen 13121
mp 12849 12909 13122
intro 13123
dne 13124
mp 12842 1538 13125
intro 13126
gen 13127
mp 12774 12831 13128
intro 13129
dne 13130
intro 13131
intro 13132
gen 13133
mp 12789 12827 13134
mp 12777 12781 13135
intro 13136
intro 13137
gen 13138
gen 13139
mp 448 12770 13140
intro 13141
s 153
* 17 13143
+ 13144 5
* 117 13145
s 13146
= 13147 1
* 17 17
* 5 13149
* 1 13150
+ 4622 4774
+ 13151 13152
+ 51 13153
s 353
* 13155 13143
= 1 13156
= 13156 1
+ 51 4774
+ 51 4622
* 13159 13160
+ 51 1165
+ 51 4624
* 13162 13163
= 13164 1
+ 13151 4774
+ 13160 13166
* 5 11854
+ 13168 1165
+ 13163 13169
= 13170 1
+ 4622 13166
+ 51 13172
+ 4624 13169
+ 51 13174
= 13175 221
+ 13168 1
+ 4624 13177
+ 4624 1
+ 13168 13179
= 13178 13180
+ 1163 8
+ 1163 1
+ 5 13183
= 13182 13184
all 13185
spec 34 4622 1538
spec 13186 13151 13187
spec 13181 4774 13188
refl 13173
law 13190
subst 13176 13172 13153 13189 13191
+ 13163 1
+ 51 13179
= 13193 13194
+ 11415 1
= 13196 12676
all 13197
spec 23 51 1538
spec 13198 4622 13199
spec 13195 13166 13200
subst 13171 13173 13154 13192 13201
* 51 13160
* 4774 13160
+ 13203 13204
* 51 13163
* 1165 13163
+ 13206 13207
= 13208 1
+ 13160 13204
+ 13163 13207
= 13211 13193
= 13207 1
+ 4774 13151
+ 1165 1
+ 1 1165
= 13215 13216
spec 15 4774 1538
spec 13217 13151 13218
* 4774 4622
+ 12146 13220
* 1165 51
* 1165 4624
+ 13222 13223
= 13224 1
+ 4774 13220
+ 1165 13223
= 13227 13215
= 13223 1
* 1 13149
* 5 13230
* 5 11853
* 17 13232
= 13233 1
* 64 13149
spec 12155 13149 12156
* 59 13149
* 69 11853
* 1 11853
= 13238 13239
= 70 4622
spec 66 5 1538
spec 13241 1 13242
refl 13237
law 13244
subst 13240 59 64 13243 13245
= 1 13238
spec 4779 1 4780
spec 84 13149 13248
subst 13247 13237 13231 13249 13245
subst 13234 13237 13235 13246 13250
subst 13234 13235 13151 13236 13251
* 17 4622
* 5 13253
* 117 4624
* 17 13255
= 13256 70
= 13255 1
* 4622 17
spec 4697 17 4698
* 70 17
* 153 117
= 13262 4649
refl 13261
law 13264
subst 13263 70 4622 4673 13265
= 1 13262
spec 4709 17 4715
subst 13267 13261 13253 13268 13265
subst 13258 13261 13259 13266 13269
subst 13258 13259 13230 13260 13270
refl 13254
law 13272
subst 13257 13253 13230 13271 13273
spec 4778 4622 4781
subst 13229 13254 13231 13274 13275
subst 13229 13231 13151 13252 13276
refl 13226
law 13278
subst 13228 13220 13151 13277 13279
+ 1 13223
= 13224 13281
spec 53 4774 1538
refl 13221
law 13284
subst 13282 12146 4774 13283 13285
subst 13225 13226 13214 13280 13286
* 1165 221
+ 13222 4776
= 13288 13289
* 4566 8
* 4566 5
+ 13292 12084
= 13291 13293
all 13294
spec 74 4774 1538
spec 13295 51 13296
spec 13290 4622 13297
subst 13213 13221 13214 13287 13298
subst 13213 13214 13166 13219 13299
refl 13210
law 13301
subst 13212 13204 13166 13300 13302
+ 1 13207
= 13208 13304
= 13206 1
* 51 51
* 51 4622
+ 13307 13308
* 51 4624
+ 13307 13310
= 13311 1
+ 51 13308
+ 51 13310
= 13314 221
spec 56 4622 1538
refl 13313
law 13317
subst 13315 13308 4622 13316 13318
+ 1 13310
= 13311 13320
spec 56 51 1538
refl 13309
law 13323
subst 13321 13307 51 13322 13324
subst 13312 13313 13160 13319 13325
* 51 221
+ 13307 55
= 13327 13328
spec 12645 51 12646
spec 13329 4622 13330
subst 13306 13309 13160 13326 13331
refl 13205
law 13333
subst 13305 13203 13160 13332 13334
subst 13209 13210 13167 13303 13335
* 13162 1
+ 55 4776
= 13337 13338
spec 11419 4774 11420
spec 13339 13160 13340
subst 13165 13205 13167 13336 13341
subst 13165 13167 13154 13202 13342
* 13159 407
* 13162 13143
= 13345 13337
= 13143 1
+ 4622 51
+ 1 4624
= 13179 13349
spec 15 4622 1538
spec 13350 51 13351
s 4622
+ 4624 51
= 1 13354
= 13354 1
+ 4622 0
s 13357
+ 4624 0
s 13359
= 13360 198
add0 4622
law 13362
refl 13358
law 13364
subst 13361 13357 4622 13363 13365
addS 4622 0
law 13367
subst 13356 13358 13353 13366 13368
refl 13348
law 13370
subst 13355 13348 13353 13369 13371
= 13143 198
refl 407
law 13374
subst 13373 70 4622 4673 13375
subst 13347 13353 13348 13372 13376
subst 13347 13348 13160 13352 13377
refl 13344
law 13379
subst 13346 407 13160 13378 13380
* 1 13143
= 13156 13382
= 13155 1
+ 4774 51
spec 13217 51 13218
s 4774
+ 1165 51
= 1 13388
= 13388 1
+ 4774 0
s 13391
+ 1165 0
s 13393
= 13394 198
add0 4774
law 13396
refl 13392
law 13398
subst 13395 13391 4774 13397 13399
addS 4774 0
law 13401
subst 13390 13392 13387 13400 13402
refl 13385
law 13404
subst 13389 13385 13387 13403 13405
= 13155 198
refl 412
law 13408
subst 13407 69 4774 4786 13409
subst 13384 13387 13385 13406 13410
subst 13384 13385 13159 13386 13411
refl 413
law 13413
subst 13383 412 13159 13412 13414
subst 13158 13344 13161 13381 13415
subst 13158 13161 13154 13343 13416
subst 13157 413 13154 13417 13414
+ 13153 51
+ 4624 1165
+ 13168 13420
+ 13421 51
= 13422 1
+ 51 13152
+ 13151 13424
+ 13168 221
+ 51 13177
= 13426 13427
* 17 11876
+ 13429 8
+ 13429 1
+ 5 13431
= 13430 13432
all 13433
spec 34 13151 1538
spec 13434 51 13435
spec 13428 13152 13436
+ 13152 51
+ 13151 13438
+ 13420 51
+ 13168 13440
= 13441 13177
= 13440 1
+ 4622 13159
+ 4624 221
= 13445 13194
spec 13186 51 13187
spec 13446 4774 13447
+ 4622 13385
+ 4624 13388
= 13450 13179
refl 13449
law 13452
subst 13451 13385 13159 13386 13453
+ 13420 1
+ 4624 13215
= 13455 13456
+ 1163 5
+ 13458 1
= 13459 13182
all 13460
spec 23 4622 1538
spec 13461 4774 13462
spec 13457 51 13463
subst 13443 13449 13444 13454 13464
subst 13443 13444 13424 13448 13465
refl 13439
law 13467
subst 13442 13438 13424 13466 13468
+ 13421 1
+ 13168 13455
= 13470 13471
+ 13429 5
+ 13473 1
= 13474 13430
all 13475
spec 23 13151 1538
spec 13476 13152 13477
spec 13472 51 13478
subst 13423 13439 13425 13469 13479
subst 13423 13425 13154 13437 13480
s 13153
= 1 13422
+ 13153 0
s 13484
+ 13421 0
s 13486
= 13487 198
add0 13153
law 13489
refl 13485
law 13491
subst 13488 13484 13153 13490 13492
addS 13153 0
law 13494
subst 13423 13485 13482 13493 13495
refl 13419
law 13497
subst 13483 13419 13482 13496 13498
= 13147 198
= 13146 1
* 1 4774
+ 13502 5
+ 1 13503
* 17 13504
* 5 1165
+ 13506 17
+ 5 13507
* 117 13508
= 13509 1
* 17 13503
+ 70 13511
* 117 13507
+ 153 13513
= 13514 1
+ 4622 13511
+ 4624 13513
= 13517 13179
= 13513 1
* 17 13502
+ 13520 69
* 117 13506
+ 13522 353
= 13523 1
+ 13151 69
+ 13168 353
= 13526 13177
refl 13525
law 13528
subst 13527 69 4774 4786 13529
+ 1 353
= 13523 13531
= 13522 1
* 17 4774
* 1 13534
* 5 12534
= 13536 59
= 12534 1
* 4774 17
spec 4778 17 4781
* 69 17
= 12540 4649
refl 13541
law 13543
subst 13542 69 4774 4786 13544
= 1 12540
spec 4793 17 4794
subst 13546 13541 13534 13547 13544
subst 13538 13541 13539 13545 13548
subst 13538 13539 13150 13540 13549
refl 13535
law 13551
subst 13537 13534 13150 13550 13552
* 4622 4774
spec 4697 4774 4698
* 70 4774
* 153 1165
= 13557 11852
refl 13556
law 13559
subst 13558 70 4622 4673 13560
= 1 13557
spec 4709 4774 4715
subst 13562 13556 13520 13563 13560
subst 13533 13556 13554 13561 13564
subst 13533 13554 13535 13555 13565
subst 13533 13535 13151 13553 13566
refl 13521
law 13568
subst 13532 13520 13151 13567 13569
subst 13524 13525 13166 13530 13570
+ 13506 1
* 117 13572
+ 13522 243
= 13573 13574
spec 4730 13502 4731
spec 13575 5 13576
subst 13519 13521 13166 13571 13577
refl 13516
law 13579
subst 13518 13511 13166 13578 13580
+ 1 13513
= 13514 13582
refl 13512
law 13584
subst 13583 70 4622 4673 13585
subst 13515 13516 13172 13581 13586
spec 4730 1 4731
spec 11267 13503 13588
subst 13510 13512 13172 13587 13589
subst 13510 13172 13153 13189 13590
= 13146 243
= 13145 1
+ 13503 1
+ 13507 5
= 13595 1
+ 13502 13
+ 13506 8
+ 5 13572
= 13598 13599
* 17 4566
+ 13601 8
+ 13601 1
+ 5 13603
= 13602 13604
all 13605
spec 34 13502 1538
spec 13606 1 13607
spec 13600 5 13608
+ 13502 8
+ 13506 18
= 13611 13572
refl 13610
law 13613
subst 13612 8 13 8236 13614
+ 13507 1
+ 13506 25
= 13616 13617
+ 13601 5
+ 13619 1
= 13620 13602
all 13621
spec 23 13502 1538
spec 13622 5 13623
spec 13618 1 13624
subst 13596 13610 13597 13615 13625
subst 13596 13597 13504 13609 13626
= 13145 13
= 13144 1
* 5 13160
* 17 13163
= 13631 1
+ 5 13502
spec 6016 13502 6017
* 5 4622
+ 11251 13635
* 17 4624
+ 11254 13637
= 13638 1
+ 5 13635
+ 17 13637
= 13641 25
= 13637 1
* 64 17
spec 12155 17 12156
* 59 17
* 69 117
= 13647 4649
refl 13646
law 13649
subst 13648 59 64 13243 13650
= 1 13647
spec 84 17 13248
subst 13652 13646 13635 13653 13650
subst 13643 13646 13644 13651 13654
subst 13643 13644 13502 13645 13655
refl 13640
law 13657
subst 13642 13635 13502 13656 13658
+ 1 13637
= 13638 13660
refl 13636
law 13662
subst 13661 11251 5 11277 13663
subst 13639 13640 13633 13659 13664
spec 11284 4622 11285
subst 13632 13636 13633 13665 13666
subst 13632 13633 13503 13634 13667
= 13144 70
refl 408
law 13670
subst 13669 407 13160 13378 13671
subst 13629 13630 13503 13668 13672
refl 409
law 13674
subst 13628 408 13503 13673 13675
subst 13593 13594 13504 13627 13676
refl 410
law 13678
subst 13592 409 13504 13677 13679
subst 13501 13505 13153 13591 13680
refl 411
law 13682
subst 13500 410 13153 13681 13683
subst 13148 13482 13419 13499 13684
subst 13148 13419 13154 13481 13685
subst 13148 13154 413 13418 13686
gen 13687
gen 13688
gen 13689
mp 417 13142 13690
intro 13691
* 9066 5
* 13092 1
s 13694
= 13693 13695
imp 13696 89
all 13697
imp 13698 89
imp 13699 89
all 13700
imp 13701 89
= 58 369
imp 13703 89
all 13704
spec 9377 198 1538
spec 225 1 1538
mp 225 13706 13707
= 118 132
imp 13709 89
all 13710
imp 13711 89
spec 7437 117 7447
+ 198 5
= 13714 17
spec 426 5 1538
+ 6 17
= 13717 1
+ 51 13
+ 173 5
= 1 13720
= 13720 1
+ 51 17
+ 13723 5
= 13724 1
+ 51 18
= 13726 221
refl 12676
law 13728
subst 13727 8 13 8236 13729
+ 13723 1
+ 51 25
= 13731 13732
spec 13198 5 13199
spec 13733 1 13734
subst 13725 12676 13719 13730 13735
= 13720 13
= 173 1
+ 5 51
spec 6016 51 6017
+ 17 51
= 1 13741
= 13741 1
s 7824
s 5762
= 13745 198
refl 13744
law 13747
subst 13746 7824 5 7827 13748
addS 5 0
law 13750
subst 13743 13744 6 13749 13751
refl 13739
law 13753
subst 13742 13739 6 13752 13754
subst 13738 13739 11415 13740 13755
refl 7
law 13757
subst 13737 6 11415 13756 13758
subst 13722 13196 13719 13736 13759
subst 13721 7 13719 13760 13758
+ 221 5
spec 13198 1 13199
spec 13197 5 13763
= 13717 42
= 6 1
+ 1 51
spec 15 1 1538
spec 14 51 13768
= 1 13739
= 13739 1
+ 1 0
s 13772
= 13744 198
add0 1
law 13775
refl 13773
law 13777
subst 13774 13772 1 13776 13778
addS 1 0
law 13780
subst 13771 13773 198 13779 13781
refl 13767
law 13783
subst 13770 13767 198 13782 13784
subst 13766 13767 221 13769 13785
refl 13714
law 13787
subst 13765 198 221 13786 13788
subst 13718 13762 13719 13764 13789
subst 13718 13719 7 13761 13790
subst 13718 7 17 1538 13791
mp 13715 13716 13792
intro 13793
mp 428 13713 13794
mp 13712 13795 1538
mp 914 13708 13796
* 9535 5
s 13063
= 13798 13799
imp 13800 89
all 13801
imp 13802 89
imp 13803 89
all 13804
imp 13805 89
* 9066 1
* 9065 9065
* 9065 13808
s 13809
= 13807 13810
imp 13811 89
all 13812
= 221 9065
imp 13814 89
all 13815
imp 13816 89
spec 351 385 1538
= 221 573
imp 13819 89
all 13820
imp 13821 89
imp 234 13822
imp 6361 13823
spec 241 173 1538
spec 13824 369 13825
mp 6357 13826 10812
mp 1549 13827 1538
mp 13817 13818 13828
* 568 695
s 13830
* 13831 5
s 13046
= 13832 13833
imp 13834 89
all 13835
imp 13836 89
imp 13837 89
all 13838
imp 13839 89
* 566 17
* 566 9534
* 13841 13842
+ 13843 5
* 9535 13844
= 13845 13799
imp 13846 89
all 13847
imp 13848 89
* 288 9065
* 6457 13850
+ 13851 1
spec 13838 13852 1538
* 9066 13852
* 13092 13851
s 13855
= 13854 13856
spec 13847 13851 1538
= 13845 1
* 9066 13851
+ 13860 13807
* 9535 13843
+ 13862 13798
= 13863 1
+ 13860 13810
* 9534 9534
* 9534 13866
s 13867
+ 13862 13868
= 13869 1
* 518 13851
s 13871
+ 13860 13872
* 9428 13843
s 13874
+ 13862 13875
= 13876 1
+ 9066 518
* 13878 13851
s 13879
+ 9535 9428
* 13881 13843
s 13882
* 1 13843
s 13884
= 13883 13885
= 1 13062
= 13062 1
+ 288 173
* 13889 517
s 13890
+ 566 288
* 13892 524
s 13893
= 13894 1
+ 9065 518
s 13896
= 1 13881
+ 9535 1
+ 9534 1
s 13900
= 13899 13901
spec 11 9065 1538
spec 13902 518 13903
refl 13878
law 13905
subst 13898 13878 13897 13904 13906
= 13894 198
* 13892 1
+ 576 293
= 13909 13910
+ 568 5
* 13912 1
+ 10069 59
= 13913 13914
all 13915
spec 80 288 1538
spec 13916 173 13917
spec 13911 517 13918
refl 13891
law 13920
subst 13908 13890 13896 13919 13921
subst 13895 13897 13878 13907 13922
s 6938
= 13062 13924
+ 288 17
s 13926
= 1 13892
addS 288 17
law 13929
refl 13889
law 13931
subst 13928 13889 13927 13930 13932
= 568 198
+ 566 117
= 1 13935
refl 13926
law 13937
subst 13936 13926 132 1538 13938
refl 566
law 13940
subst 13934 132 13926 13939 13941
subst 11426 13927 13889 13933 13942
refl 13092
law 13944
subst 13925 566 13889 13943 13945
subst 13888 13891 13878 13923 13946
subst 13887 13092 13878 13947 13945
refl 13880
law 13949
subst 13886 13878 13092 13948 13950
+ 13860 13871
s 13952
+ 13862 13874
s 13954
= 13955 198
= 1 13882
* 13881 1
* 9535 1
* 9428 1
+ 13959 13960
= 13958 13961
+ 13831 5
* 13963 1
* 13831 1
+ 13965 59
= 13964 13966
all 13967
spec 80 9066 1538
spec 13968 518 13969
spec 13962 13851 13970
refl 13879
law 13972
subst 13957 13879 13952 13971 13973
refl 13953
law 13975
subst 13956 13952 13879 13974 13976
addS 13860 13871
law 13978
subst 13877 13953 13880 13977 13979
subst 13877 13880 13856 13951 13980
+ 13862 198
= 13869 13982
= 1 13874
= 13874 1
* 173 6457
* 517 13850
* 13986 13987
* 524 13842
* 1 13989
= 13990 13867
* 288 13841
= 1 13992
= 13992 1
* 288 6443
* 288 17
* 566 13996
= 13997 576
refl 13995
law 13999
subst 13998 6443 517 1538 14000
+ 13506 4624
+ 4774 14002
+ 5 14003
= 1 13997
= 13997 1
+ 5 4774
* 12004 14007
* 11397 11856
= 14009 1
+ 14007 14002
+ 11856 1
+ 17 13215
= 14012 14013
spec 11165 4774 11166
spec 14014 14002 14015
* 51 14007
* 117 14007
+ 14017 14018
* 51 11856
* 132 11856
+ 14020 14021
= 14022 1
+ 14007 14018
+ 11856 14021
= 14025 14012
= 14021 1
+ 4624 13506
+ 1 1163
= 13183 14029
spec 15 4624 1538
spec 14030 13506 14031
* 117 4774
+ 153 14033
* 132 1165
+ 151 14035
= 14036 1
+ 4624 14033
+ 1163 14035
= 14039 13183
= 14035 1
* 5 353
* 17 946
= 14043 70
refl 14042
law 14045
subst 14044 353 1165 4922 14046
* 4624 17
* 1163 1
* 17 795
= 14049 14050
spec 4779 117 4780
spec 14051 17 14052
* 153 17
* 151 117
= 14055 4649
refl 14054
law 14057
subst 14056 153 4624 12575 14058
= 1 14055
* 151 1
* 132 70
= 14061 14062
spec 12550 5 12551
spec 14063 17 14064
subst 14060 14054 14033 14065 14058
subst 14041 14054 14048 14059 14066
subst 14041 14048 14042 14053 14067
subst 14041 14042 13506 14047 14068
refl 14038
law 14070
subst 14040 14033 13506 14069 14071
+ 1 14035
= 14036 14073
refl 14034
law 14075
subst 14074 153 4624 12575 14076
subst 14037 14038 14028 14072 14077
* 132 25
+ 151 795
= 14079 14080
* 369 8
+ 767 770
= 14082 14083
all 14084
spec 74 117 1538
spec 14085 5 14086
spec 14081 4774 14087
subst 14027 14034 14028 14078 14088
subst 14027 14028 14002 14032 14089
refl 14024
law 14091
subst 14026 14018 14002 14090 14092
+ 1 14021
= 14022 14094
= 14020 1
* 51 4774
+ 11701 14097
+ 10791 12620
= 14099 1
+ 5 14097
+ 17 12620
= 14102 25
spec 56 4774 1538
refl 14101
law 14105
subst 14103 14097 4774 14104 14106
+ 1 12620
= 14099 14108
refl 14098
law 14110
subst 14109 11701 5 12634 14111
subst 14100 14101 14007 14107 14112
spec 12641 4774 12647
subst 14096 14098 14007 14113 14114
refl 14019
law 14116
subst 14095 14017 14007 14115 14117
subst 14023 14024 14011 14093 14118
spec 12741 14007 12742
subst 14010 14019 14011 14119 14120
subst 14010 14011 14004 14016 14121
* 12004 6443
* 11397 13996
= 14124 12739
= 13996 1
* 13723 5
* 12004 17
= 14128 1
+ 11701 69
+ 10791 353
= 14131 1
+ 5 69
+ 17 353
= 14134 25
refl 14133
law 14136
subst 14135 69 4774 4786 14137
= 14131 13531
refl 14130
law 14140
subst 14139 11701 5 12634 14141
subst 14132 14133 14007 14138 14142
= 12721 12724
spec 11419 17 11420
spec 14144 5 14145
subst 14129 14130 14007 14143 14146
= 13996 4622
= 288 1
spec 7010 51 7011
= 1 12200
= 12200 1
= 12204 198
refl 13745
law 14154
subst 14153 5762 17 5764 14155
addS 17 0
law 14157
subst 14152 13745 173 14156 14158
refl 13741
law 14160
subst 14151 13741 173 14159 14161
subst 14149 13741 13723 14150 14162
refl 6443
law 14164
subst 14148 173 13723 14163 14165
subst 14126 14127 14007 14147 14166
refl 14123
law 14168
subst 14125 6443 14007 14167 14169
* 1 13996
= 13997 14171
subst 14172 288 12004 12215 14000
subst 14006 14123 14008 14170 14173
subst 14006 14008 14004 14122 14174
subst 14005 13995 14004 14175 14000
+ 5 4624
* 13723 14177
+ 17 1163
* 12004 14179
= 14180 1
+ 4774 13506
+ 14177 14182
+ 1165 13601
+ 14179 14184
= 14185 1
+ 4624 14182
+ 5 14187
+ 1163 14184
+ 17 14189
= 14190 25
= 14189 1
+ 4774 14028
+ 1163 13601
+ 1165 14194
= 14195 13215
refl 14193
law 14197
subst 14196 14028 14002 14032 14198
+ 1163 13215
+ 1165 13183
= 14200 14201
+ 4564 8
+ 5 4826
= 14203 14204
all 14205
spec 34 4624 1538
spec 14206 4774 14207
spec 14202 13506 14208
subst 14192 14193 14003 14199 14209
refl 14188
law 14211
subst 14191 14187 14003 14210 14212
+ 14179 1
+ 17 13183
= 14214 14215
spec 11165 4624 11166
spec 14216 14182 14217
subst 14186 14188 14004 14213 14218
* 51 14177
* 17 14177
+ 14220 14221
* 51 14179
* 117 14179
+ 14223 14224
= 14225 1
+ 14177 14221
+ 14179 14224
= 14228 14214
= 14224 1
+ 69 13637
* 117 1163
+ 353 14232
= 14233 1
+ 4774 13637
+ 1165 14232
= 14236 13215
= 14232 1
* 4774 117
spec 4778 117 4781
* 353 132
= 14241 4919
refl 13647
law 14243
subst 14242 69 4774 4786 14244
= 1 14241
spec 4793 117 4794
subst 14246 13647 13637 14247 14244
subst 14238 13647 14239 14245 14248
subst 14238 14239 13506 14240 14249
refl 14235
law 14251
subst 14237 13637 13506 14250 14252
+ 1 14232
= 14233 14254
refl 14231
law 14256
subst 14255 69 4774 4786 14257
subst 14234 14235 14182 14253 14258
* 117 25
+ 353 243
= 14260 14261
spec 4730 5 4731
spec 14262 4624 14263
subst 14230 14231 14182 14259 14264
refl 14227
law 14266
subst 14229 14221 14182 14265 14267
+ 1 14224
= 14225 14269
= 14223 1
+ 11701 13310
* 51 1163
+ 10791 14273
= 14274 1
+ 5 13310
+ 17 14273
= 14277 25
spec 56 4624 1538
refl 14276
law 14280
subst 14278 13310 4624 14279 14281
+ 1 14273
= 14274 14283
refl 14272
law 14285
subst 14284 11701 5 12634 14286
subst 14275 14276 14177 14282 14287
spec 12641 4624 12647
subst 14271 14272 14177 14288 14289
refl 14222
law 14291
subst 14270 14220 14177 14290 14292
subst 14226 14227 14183 14268 14293
spec 14144 14177 14145
subst 14181 14222 14183 14294 14295
subst 14181 14183 14004 14219 14296
* 13723 6457
* 12004 13841
= 14299 12721
= 13841 1
* 12004 5
* 11397 17
= 14303 1
+ 11701 153
+ 10791 151
= 14306 1
+ 5 153
+ 17 151
= 14309 25
refl 14308
law 14311
subst 14310 153 4624 12575 14312
+ 1 151
= 14306 14314
refl 14305
law 14316
subst 14315 11701 5 12634 14317
subst 14307 14308 14177 14313 14318
spec 12741 5 12742
subst 14304 14305 14177 14319 14320
= 13841 4622
refl 6457
law 14323
subst 14322 288 12004 12215 14324
subst 14301 14302 14177 14321 14325
refl 14298
law 14327
subst 14300 6457 14177 14326 14328
* 1 13841
= 13992 14330
refl 13986
law 14332
subst 14331 173 13723 14163 14333
subst 13994 14298 14178 14329 14334
subst 13994 14178 14004 14297 14335
subst 13994 14004 13995 14176 14336
subst 13994 13995 9065 14001 14337
subst 13993 13986 9065 14338 14333
* 9534 1
= 14340 13867
= 1 13989
= 13989 1
* 517 288
* 14344 9065
* 524 566
* 14346 9534
* 1 9534
= 14347 14348
= 1585 6938
spec 66 517 1538
spec 14350 288 14351
refl 14345
law 14353
subst 14349 14344 9065 14352 14354
= 1 14347
* 14346 1
* 524 576
= 14357 14358
* 1642 1
* 695 59
= 14360 14361
all 14362
spec 86 517 1538
spec 14363 288 14364
spec 14359 9065 14365
subst 14356 14345 13987 14366 14354
subst 14343 14345 13808 14355 14367
refl 13987
law 14369
subst 14342 13987 13808 14368 14370
refl 13809
law 14372
subst 14341 13808 13987 14371 14373
subst 13991 9065 13986 14339 14374
* 13841 1
* 9428 14376
* 13992 1585
= 14377 14378
* 10894 59
* 573 1644
= 14380 14381
all 14382
* 10065 59
* 8673 70
= 14384 14385
all 14386
all 14387
spec 359 173 1538
spec 14388 517 14389
spec 14383 6457 14390
spec 14379 13850 14391
subst 13985 13988 13809 14375 14392
refl 13871
law 14394
subst 13984 13871 13809 14393 14395
refl 13865
law 14397
subst 13983 13809 13871 14396 14398
subst 13870 13873 13856 13981 14399
+ 13862 1
= 13863 14401
refl 13861
law 14403
subst 14402 13807 13810 1538 14404
subst 13864 13865 13856 14400 14405
+ 13843 1
* 9535 14407
+ 13862 13959
= 14408 14409
* 13831 8
+ 13832 13965
= 14411 14412
all 14413
spec 74 9066 1538
spec 14414 13851 14415
spec 14410 1 14416
subst 13859 13861 13856 14406 14417
mp 13857 13858 14418
intro 14419
mp 13849 13853 14420
intro 14421
mp 13840 1538 14422
intro 14423
gen 14424
mp 13813 13829 14425
intro 14426
dne 14427
mp 13806 1538 14428
intro 14429
gen 14430
mp 13705 13797 14431
intro 14432
dne 14433
mp 13702 1538 14434
intro 14435
gen 14436
mp 383 1538 14437
intro 14438
dne 14439
intro 14440
intro 14441
intro 14442
intro 14443
gen 14444
gen 14445
gen 14446
gen 14447
mp 406 13692 14448
intro 14449
* 946 69
= 14451 1
* 117 83
* 117 69
* 132 14454
= 14455 1
* 117 12154
* 151 153
= 1 14458
spec 14063 70 14064
refl 355
law 14461
subst 14459 355 14457 14460 14462
= 14455 795
= 14454 1
* 17 153
= 1 14466
= 14466 1
= 14466 70
refl 12154
law 14470
subst 14469 70 4622 4673 14471
subst 14468 13635 13502 13656 14472
subst 14467 12154 13502 14473 14471
* 17 64
= 14033 1
* 1 69
= 14042 59
refl 14477
law 14479
subst 14478 69 4774 4786 14480
* 4622 5
spec 4697 5 4698
* 70 5
= 14054 4622
refl 14484
law 14486
subst 14485 70 4622 4673 14487
= 1 14054
spec 4709 5 4715
subst 14489 14484 14475 14490 14487
subst 14476 14484 14482 14488 14491
subst 14476 14482 14477 14483 14492
subst 14476 14477 13502 14481 14493
= 14454 243
refl 83
law 14496
subst 14495 59 64 13243 14497
subst 14465 14475 13502 14494 14498
subst 14465 13502 12154 14474 14499
refl 14453
law 14501
subst 14464 83 12154 14500 14502
subst 14456 14457 355 14463 14503
spec 12549 59 12552
subst 14452 14453 355 14504 14505
gen 14506
gen 14507
gen 14508
gen 14509
mp 360 14450 14510
intro 14511
* 17 13149
s 14513
= 6446 14514
imp 14515 89
all 14516
imp 14517 89
s 59
* 6 14519
= 14520 346
spec 14516 14519 1538
s 64
* 198 14523
* 1 1
* 1 14525
s 14526
= 14524 14527
s 6
* 6 5
s 14530
* 14529 14531
= 14532 1
+ 14525 14526
+ 14525 14534
+ 14525 14535
+ 1 14536
+ 1 14537
+ 1 14538
+ 51 14539
+ 51 14540
* 198 198
* 198 14542
s 14543
* 6 6
* 6 14545
s 14546
= 1 14547
= 14547 1
+ 14540 51
+ 344 345
+ 344 14551
+ 344 14552
+ 5 14553
+ 5 14554
+ 5 14555
+ 51 14556
+ 14557 51
= 14558 1
+ 14539 51
+ 51 14560
+ 14556 51
+ 51 14562
= 14563 221
= 14562 1
+ 51 14538
+ 1 14566
spec 12677 14538 12679
+ 14538 51
+ 1 14569
+ 14555 51
+ 5 14571
= 14572 8
= 14571 1
+ 51 14537
+ 1 14575
spec 12677 14537 12679
+ 14537 51
+ 1 14578
+ 14554 51
+ 5 14580
= 14581 8
= 14580 1
+ 51 14536
+ 1 14584
spec 12677 14536 12679
+ 14536 51
+ 1 14587
+ 14553 51
+ 5 14589
= 14590 8
= 14589 1
+ 51 14535
+ 14525 14593
+ 344 221
+ 344 1
+ 51 14596
= 14595 14597
+ 13149 8
+ 13149 1
+ 5 14600
= 14599 14601
all 14602
spec 34 14525 1538
spec 14603 51 14604
spec 14598 14535 14605
+ 14535 51
+ 14525 14607
+ 14552 51
+ 344 14609
= 14610 14596
= 14609 1
+ 51 14534
+ 14525 14613
spec 14598 14534 14605
+ 14534 51
+ 14525 14616
+ 14551 51
+ 344 14618
= 14619 14596
= 14618 1
+ 51 14526
+ 14525 14622
spec 14598 14526 14605
+ 14526 51
+ 14525 14625
+ 345 51
+ 344 14627
= 14628 14596
+ 345 1
+ 1 345
= 14630 14631
spec 15 14526 1538
spec 14632 51 14633
refl 14626
law 14635
subst 14629 14625 14622 14634 14636
+ 14551 1
+ 344 14630
= 14638 14639
+ 13149 5
+ 14641 1
= 14642 14599
all 14643
spec 23 14525 1538
spec 14644 14526 14645
spec 14640 51 14646
subst 14621 14626 14623 14637 14647
subst 14621 14623 14613 14624 14648
refl 14617
law 14650
subst 14620 14616 14613 14649 14651
+ 14552 1
+ 344 14638
= 14653 14654
spec 14644 14534 14645
spec 14655 51 14656
subst 14612 14617 14614 14652 14657
subst 14612 14614 14593 14615 14658
refl 14608
law 14660
subst 14611 14607 14593 14659 14661
+ 14553 1
+ 344 14653
= 14663 14664
spec 14644 14535 14645
spec 14665 51 14666
subst 14592 14608 14594 14662 14667
subst 14592 14594 14584 14606 14668
refl 14588
law 14670
subst 14591 14587 14584 14669 14671
+ 14554 1
+ 5 14663
= 14673 14674
spec 22 14536 11201
spec 14675 51 14676
subst 14583 14588 14585 14672 14677
subst 14583 14585 14575 14586 14678
refl 14579
law 14680
subst 14582 14578 14575 14679 14681
+ 14555 1
+ 5 14673
= 14683 14684
spec 22 14537 11201
spec 14685 51 14686
subst 14574 14579 14576 14682 14687
subst 14574 14576 14566 14577 14688
refl 14570
law 14690
subst 14573 14569 14566 14689 14691
+ 14556 1
+ 5 14683
= 14693 14694
spec 22 14538 11201
spec 14695 51 14696
subst 14565 14570 14567 14692 14697
subst 14565 14567 14540 14568 14698
refl 14561
law 14700
subst 14564 14560 14540 14699 14701
+ 14557 1
+ 51 14693
= 14703 14704
spec 13198 14539 13199
spec 14705 51 14706
subst 14559 14561 14541 14702 14707
s 14540
= 1 14558
+ 14540 0
s 14711
+ 14557 0
s 14713
= 14714 198
add0 14540
law 14716
refl 14712
law 14718
subst 14715 14711 14540 14717 14719
addS 14540 0
law 14721
subst 14559 14712 14709 14720 14722
refl 14550
law 14724
subst 14710 14550 14709 14723 14725
= 14547 198
= 14546 1
+ 1 14525
+ 1 14729
+ 51 14730
* 221 14731
+ 5 344
+ 5 14733
+ 51 14734
* 11415 14735
= 14736 1
+ 1 14535
+ 14731 14738
+ 5 14552
+ 14735 14740
= 14741 1
+ 14730 14738
+ 51 14743
+ 14734 14740
+ 51 14745
= 14746 221
= 14745 1
+ 14729 14738
+ 1 14749
+ 14733 14740
+ 5 14751
= 14752 8
= 14751 1
+ 14525 14738
+ 1 14755
+ 344 14740
+ 5 14757
= 14758 8
+ 344 8
+ 5 14596
= 14760 14761
spec 14603 1 14604
spec 14762 14535 14763
refl 14756
law 14765
subst 14759 14755 14537 14764 14766
+ 14733 1
= 14768 14761
spec 22 14525 11201
spec 14769 14738 14770
subst 14754 14756 14538 14767 14771
refl 14750
law 14773
subst 14753 14749 14538 14772 14774
+ 14734 1
+ 5 14768
= 14776 14777
spec 22 14729 11201
spec 14778 14738 14779
subst 14748 14750 14539 14775 14780
refl 14744
law 14782
subst 14747 14743 14539 14781 14783
+ 14735 1
+ 51 14776
= 14785 14786
spec 13198 14730 13199
spec 14787 14738 14788
subst 14742 14744 14540 14784 14789
* 51 14731
* 1 14731
+ 14791 14792
* 51 14735
* 5 14735
+ 14794 14795
= 14796 1
+ 14731 14792
+ 14735 14795
= 14799 14785
= 14795 1
* 1 14730
+ 52 14802
* 5 14734
+ 11251 14804
= 14805 1
+ 1 14802
+ 5 14804
= 14808 8
= 14804 1
* 1 14729
+ 14525 14811
* 5 14733
+ 344 14813
= 14814 14596
* 5 8
+ 344 59
= 14816 14817
spec 73 1 11305
spec 14818 14525 14819
refl 14812
law 14821
subst 14815 14811 14534 14820 14822
spec 14818 14729 14819
subst 14810 14812 14535 14823 14824
refl 14807
law 14826
subst 14809 14802 14535 14825 14827
+ 1 14804
= 14805 14829
refl 14803
law 14831
subst 14830 52 1 11313 14832
subst 14806 14807 14738 14828 14833
spec 11320 14730 11321
subst 14801 14803 14738 14834 14835
refl 14798
law 14837
subst 14800 14792 14738 14836 14838
+ 1 14795
= 14796 14840
= 14794 1
* 51 14730
+ 13307 14843
* 51 14734
+ 13307 14845
= 14846 1
+ 51 14843
+ 51 14845
= 14849 221
= 14845 1
* 51 14729
+ 55 14852
* 51 14733
+ 11701 14854
= 14855 1
+ 1 14852
+ 5 14854
= 14858 8
= 14854 1
* 51 14525
+ 55 14861
* 51 344
+ 11701 14863
= 14864 1
+ 1 14861
+ 5 14863
= 14867 8
spec 56 14525 1538
refl 14866
law 14870
subst 14868 14861 14525 14869 14871
+ 1 14863
= 14864 14873
refl 14862
law 14875
subst 14874 55 1 11783 14876
subst 14865 14866 14729 14872 14877
spec 12645 1 12646
spec 12644 14525 14879
subst 14860 14862 14729 14878 14880
refl 14857
law 14882
subst 14859 14852 14729 14881 14883
+ 1 14854
= 14855 14885
refl 14853
law 14887
subst 14886 55 1 11783 14888
subst 14856 14857 14730 14884 14889
spec 12644 14729 14879
subst 14851 14853 14730 14890 14891
refl 14848
law 14893
subst 14850 14843 14730 14892 14894
+ 1 14845
= 14846 14896
refl 14844
law 14898
subst 14897 13307 51 13322 14899
subst 14847 14848 14731 14895 14900
spec 13329 14730 13330
subst 14842 14844 14731 14901 14902
refl 14793
law 14904
subst 14841 14791 14731 14903 14905
subst 14797 14798 14739 14839 14906
spec 11419 1 11420
spec 11418 14731 14908
subst 14737 14793 14739 14907 14909
subst 14737 14739 14540 14790 14910
* 221 14542
* 11415 14545
= 14913 11416
= 14545 1
* 221 221
* 11415 11415
= 14917 1
+ 221 14729
spec 13197 14729 13763
* 1 221
+ 13327 14921
* 51 11415
* 5 11415
+ 14923 14924
= 14925 1
+ 221 14921
+ 11415 14924
= 14928 13196
= 14924 1
+ 52 14525
+ 11251 344
+ 1 344
= 14932 14933
refl 14931
law 14935
subst 14934 52 1 11313 14936
spec 11320 1 11321
subst 14930 14931 14729 14937 14938
refl 14927
law 14940
subst 14929 14921 14729 14939 14941
+ 1 14924
= 14925 14943
= 14923 1
+ 13307 11701
= 14946 1
+ 51 55
+ 51 11701
= 14949 221
refl 14948
law 14951
subst 14950 55 1 11783 14952
+ 1 11701
= 14946 14954
refl 13328
law 14956
subst 14955 13307 51 13322 14957
subst 14947 14948 221 14953 14958
spec 13329 1 13330
subst 14945 13328 221 14959 14960
refl 14922
law 14962
subst 14944 13327 221 14961 14963
subst 14926 14927 14919 14942 14964
spec 11418 221 14908
subst 14918 14922 14919 14965 14966
subst 14918 14919 14731 14920 14967
* 221 198
* 11415 6
= 14970 11416
refl 14969
law 14972
subst 14971 198 221 13786 14973
* 1 6
= 14545 14975
refl 14542
law 14977
subst 14976 198 221 13786 14978
subst 14915 14969 14916 14974 14979
subst 14915 14916 14731 14968 14980
refl 14912
law 14982
subst 14914 14542 14731 14981 14983
* 1 14545
= 14546 14985
refl 14543
law 14987
subst 14986 198 221 13786 14988
subst 14728 14912 14732 14984 14989
subst 14728 14732 14540 14911 14990
refl 14544
law 14992
subst 14727 14543 14540 14991 14993
subst 14549 14709 14550 14726 14994
subst 14549 14550 14541 14708 14995
subst 14548 14544 14541 14996 14993
+ 51 221
+ 51 14729
* 14998 14999
+ 51 11415
+ 51 14733
* 15001 15002
= 15003 1
+ 1 14738
+ 51 15005
+ 14999 15006
+ 5 14740
+ 51 15008
+ 15002 15009
= 15010 1
+ 14729 15006
+ 51 15012
+ 14733 15009
+ 51 15014
= 15015 221
= 15014 1
+ 14525 15006
+ 1 15018
+ 344 15009
+ 5 15020
= 15021 8
= 15020 1
+ 14525 15005
+ 51 15024
+ 344 15008
+ 51 15026
= 15027 221
= 15026 1
spec 14762 14738 14763
subst 15029 14756 14538 14767 15030
refl 15025
law 15032
subst 15028 15024 14538 15031 15033
spec 14598 15005 14605
subst 15023 15025 14566 15034 15035
refl 15019
law 15037
subst 15022 15018 14566 15036 15038
spec 14769 15006 14770
subst 15017 15019 14567 15039 15040
subst 15017 14567 14540 14568 15041
refl 15013
law 15043
subst 15016 15012 14540 15042 15044
+ 15002 1
+ 51 14768
= 15046 15047
spec 13198 14729 13199
spec 15048 15006 15049
subst 15011 15013 14541 15045 15050
* 51 14999
* 221 14999
+ 15052 15053
* 51 15002
* 11415 15002
+ 15055 15056
= 15057 1
+ 14999 15053
+ 15002 15056
= 15060 15046
= 15056 1
+ 1 14534
+ 14999 15063
+ 5 14551
+ 15002 15065
= 15066 1
+ 14729 15063
+ 51 15068
+ 14733 15065
+ 51 15070
= 15071 221
= 15070 1
+ 14525 15063
+ 1 15074
+ 344 15065
+ 5 15076
= 15077 8
spec 14762 14534 14763
refl 15075
law 15080
subst 15078 15074 14738 15079 15081
spec 14769 15063 14770
subst 15073 15075 15005 15082 15083
refl 15069
law 15085
subst 15072 15068 15005 15084 15086
spec 15048 15063 15049
subst 15067 15069 15006 15087 15088
* 1 14999
+ 15052 15090
* 5 15002
+ 15055 15092
= 15093 1
+ 14999 15090
+ 15002 15092
= 15096 15046
= 15092 1
+ 52 14811
+ 11251 14813
= 15100 1
+ 1 14811
+ 5 14813
= 15103 8
refl 15102
law 15105
subst 15104 14811 14534 14820 15106
+ 1 14813
= 15100 15108
refl 15099
law 15110
subst 15109 52 1 11313 15111
subst 15101 15102 15063 15107 15112
spec 11320 14729 11321
subst 15098 15099 15063 15113 15114
refl 15095
law 15116
subst 15097 15090 15063 15115 15117
+ 1 15092
= 15093 15119
= 15055 1
+ 13307 14852
+ 13307 14854
= 15123 1
+ 51 14852
+ 51 14854
= 15126 221
refl 15125
law 15128
subst 15127 14852 14729 14881 15129
= 15123 14885
refl 15122
law 15132
subst 15131 13307 51 13322 15133
subst 15124 15125 14999 15130 15134
spec 13329 14729 13330
subst 15121 15122 14999 15135 15136
refl 15091
law 15138
subst 15120 15052 14999 15137 15139
subst 15094 15095 15064 15118 15140
spec 11418 14999 14908
subst 15062 15091 15064 15141 15142
subst 15062 15064 15006 15089 15143
refl 15059
law 15145
subst 15061 15053 15006 15144 15146
+ 1 15056
= 15057 15148
refl 15054
law 15150
subst 15149 15052 14999 15137 15151
subst 15058 15059 15007 15147 15152
* 15001 1
+ 55 11416
= 15154 15155
spec 11419 221 11420
spec 15156 14999 15157
subst 15004 15054 15007 15153 15158
subst 15004 15007 14541 15051 15159
* 198 1
s 15161
* 14998 15162
* 15001 14531
= 15164 15154
= 14531 1
+ 14729 51
+ 14733 51
= 15168 1
+ 51 14525
+ 1 15170
spec 12677 14525 12679
+ 14525 51
+ 1 15173
+ 344 51
+ 5 15175
= 15176 8
= 14596 14933
spec 15 14525 1538
spec 15178 51 15179
refl 15174
law 15181
subst 15177 15173 15170 15180 15182
spec 14769 51 14770
subst 15169 15174 15171 15183 15184
subst 15169 15171 14999 15172 15185
s 14729
= 1 15168
+ 14729 0
s 15189
+ 14733 0
s 15191
= 15192 198
add0 14729
law 15194
refl 15190
law 15196
subst 15193 15189 14729 15195 15197
addS 14729 0
law 15199
subst 15169 15190 15187 15198 15200
refl 15167
law 15202
subst 15188 15167 15187 15201 15203
= 14531 198
= 14530 1
* 221 1
* 11415 5
= 15208 1
+ 55 14525
+ 11701 344
= 15211 14933
refl 15210
law 15213
subst 15212 55 1 11783 15214
spec 11418 1 14908
subst 15209 15210 14729 15215 15216
= 14530 64
refl 15161
law 15219
subst 15218 198 221 13786 15220
subst 15206 15207 14729 15217 15221
refl 15162
law 15223
subst 15205 15161 14729 15222 15224
subst 15166 15187 15167 15204 15225
subst 15166 15167 14999 15186 15226
refl 15163
law 15228
subst 15165 15162 14999 15227 15229
* 1 14531
= 14532 15231
s 198
= 14529 1
+ 221 51
+ 11415 51
= 15236 1
+ 51 13767
+ 51 13739
= 15239 221
refl 15238
law 15241
subst 15240 13767 221 13769 15242
spec 13197 51 13763
subst 15237 15238 14998 15243 15244
s 221
= 1 15236
+ 221 0
s 15248
+ 11415 0
s 15250
= 15251 198
add0 221
law 15253
refl 15249
law 15255
subst 15252 15248 221 15254 15256
addS 221 0
law 15258
subst 15237 15249 15246 15257 15259
refl 15235
law 15261
subst 15247 15235 15246 15260 15262
= 14529 198
refl 15233
law 15265
subst 15264 198 221 13786 15266
subst 15234 15246 15235 15263 15267
subst 15234 15235 14998 15245 15268
* 15233 15162
refl 15270
law 15271
subst 15232 15233 14998 15269 15272
subst 14533 15163 15000 15230 15273
subst 14533 15000 14541 15160 15274
subst 14533 14541 14544 14997 15275
subst 14528 198 5 6783 15276
mp 14521 14522 15277
intro 15278
mp 14518 1538 15279
intro 15280
gen 15281
mp 201 6776 15282
intro 15283
dne 15284
intro 15285
gen 15286
mp 352 14512 15287
intro 15288
spec 203 1 1538
mp 197 15290 6718
intro 15291
gen 15292
mp 343 15289 15293
intro 15294
imp 321 89
all 15296
= 9869 17
imp 15298 89
all 15299
imp 15300 89
imp 15301 89
imp 621 15302
imp 15303 89
imp 15304 89
all 15305
imp 15306 89
* 198 5
spec 305 15308 1538
spec 15307 17 15309
imp 629 89
all 15311
imp 15312 89
spec 15311 1 1538
imp 9876 629
* 386 1
+ 15316 5
= 15317 517
imp 15318 89
all 15319
imp 15320 89
imp 15321 89
imp 8865 15322
imp 15323 89
imp 15324 9264
all 15325
= 314 524
imp 15327 89
all 15328
imp 15329 89
imp 15330 89
imp 312 15331
imp 15332 89
= 524 323
imp 15334 89
all 15335
imp 15336 89
imp 15337 89
imp 312 15338
imp 15339 89
imp 15333 15340
all 15341
all 15342
spec 334 117 1538
spec 15343 17 15344
spec 15326 5 15345
spec 15315 1 15346
mp 321 15347 1538
mp 330 15314 15348
intro 15349
mp 15313 1538 15350
intro 15351
gen 15352
mp 15297 15310 15353
intro 15354
dne 15355
gen 15356
gen 15357
gen 15358
mp 341 15295 15359
intro 15360
mp 320 1538 10015
intro 15362
dne 15363
mp 312 1538 15364
mp 318 1538 1538
intro 15366
intro 15367
mp 320 1538 15368
intro 15369
dne 15370
spec 469 1 1538
= 1 10028
subst 15373 314 132 1538 10036
subst 6422 314 323 10037 15374
mp 324 15372 15375
intro 15376
mp 471 1538 15377
intro 15378
gen 15379
mp 317 15371 15380
intro 15381
dne 15382
mp 327 15365 15383
intro 15384
intro 15385
gen 15386
gen 15387
gen 15388
gen 15389
mp 335 15361 15390
intro 15391
= 294 173
imp 15393 89
all 15394
imp 15395 89
imp 15396 89
imp 292 15397
imp 15398 89
imp 15399 89
all 15400
imp 15401 89
imp 304 15402
all 15403
= 6788 0
imp 15405 89
all 15406
imp 15407 89
imp 15408 89
imp 6787 15409
imp 15410 89
imp 15411 89
all 15412
imp 15413 89
ind 304
+ 58 0
= 15416 0
imp 15417 89
all 15418
imp 15419 89
imp 15420 89
imp 225 15421
imp 15422 89
spec 15412 0 1538
mp 225 1538 13707
* 198 0
+ 15426 0
= 15427 0
spec 15418 0 1538
* 6 0
+ 15430 0
= 15431 1
mul0 198
law 15433
add0 15426
law 15435
subst 15432 15426 0 15434 15436
mp 15428 15429 15437
intro 15438
mp 15420 15425 15439
intro 15440
mp 15423 15424 15441
intro 15442
mp 15414 15415 15443
+ 576 5
= 15445 288
imp 15446 89
all 15447
imp 15448 89
imp 15449 89
imp 6803 15450
imp 15451 89
imp 15452 89
all 15453
imp 15454 89
mp 298 1538 1538
intro 15456
intro 15457
mp 300 1538 15458
intro 15459
dne 15460
+ 10069 5
= 15462 566
imp 15463 89
all 15464
imp 15465 89
imp 15466 89
imp 6818 15467
imp 15468 89
imp 15469 89
all 15470
imp 15471 89
= 6 288
imp 15473 89
s 173
+ 15475 1
= 15476 566
imp 15477 89
all 15478
imp 15479 89
+ 576 173
= 15481 288
imp 15482 89
all 15483
imp 15484 89
imp 15485 89
imp 15480 15486
imp 15487 89
spec 15470 6 1538
imp 13738 89
+ 3120 1
= 15491 5
imp 15492 89
all 15493
imp 15494 89
imp 15490 15495
imp 6582 15496
spec 215 6 1538
spec 15497 288 15498
mp 9232 15499 1538
mp 15474 15500 1538
mp 15480 1538 15501
+ 293 6
= 15503 173
spec 15483 1 1538
+ 573 173
= 15506 1
s 294
s 10058
= 15509 198
refl 15508
law 15511
subst 15510 294 17 1538 15512
addS 293 5
law 15514
subst 15507 15508 173 15513 15515
mp 15504 15505 15516
intro 15517
mp 15485 15502 15518
intro 15519
mp 15488 15489 15520
intro 15521
mp 15472 1538 15522
intro 15523
+ 576 0
= 15525 288
imp 15526 89
all 15527
imp 15528 89
imp 15529 89
imp 6361 15530
imp 15531 89
spec 15470 0 1538
spec 225 117 1538
mp 6361 1538 15534
* 288 198
+ 15536 0
= 15537 173
spec 15527 198 1538
+ 10482 0
= 15540 1
+ 293 288
= 10326 1
+ 64 1
+ 64 173
= 15544 15545
= 1 566
= 1 173
refl 6
law 15549
subst 15548 6 288 1538 15550
refl 288
law 15552
subst 15547 288 6 15551 15553
+ 58 6
refl 15555
law 15556
subst 15546 6 288 15554 15557
subst 15543 15503 173 15516 15558
mulS 288 1
law 15560
add0 15536
law 15562
subst 15541 15536 15542 15561 15563
subst 15541 15542 173 15559 15564
mp 15538 15539 15565
intro 15566
mp 15529 15535 15567
intro 15568
mp 15532 15533 15569
intro 15570
mp 15472 1538 15571
intro 15572
mp 15474 15524 15573
intro 15574
dne 15575
mp 15472 1538 15576
intro 15577
gen 15578
mp 297 15461 15579
intro 15580
dne 15581
intro 15582
mp 300 1538 10216
intro 15584
dne 15585
mp 292 15583 15586
mp 15455 1538 15587
intro 15588
gen 15589
mp 303 1538 15590
intro 15591
dne 15592
intro 15593
gen 15594
mp 15404 15444 15595
gen 15596
mp 306 15392 15597
intro 15598
= 8 288
imp 15600 89
all 15601
imp 15602 89
imp 15603 273
imp 234 15604
all 15605
imp 15606 277
imp 15607 89
imp 15608 89
imp 234 15609
imp 15610 89
imp 15611 89
all 15612
imp 15613 89
imp 285 15614
all 15615
imp 733 273
imp 234 15617
all 15618
imp 15619 205
imp 15620 89
imp 15621 89
imp 234 15622
imp 15623 89
imp 15624 89
all 15625
imp 15626 89
ind 285
= 59 173
imp 15629 89
all 15630
imp 15631 89
imp 733 15632
imp 234 15633
all 15634
imp 107 89
imp 15635 15636
imp 15637 89
imp 15638 89
imp 225 15639
imp 15640 89
spec 15625 198 1538
= 221 0
imp 15643 89
all 15644
imp 15645 89
spec 186 0 1538
spec 6370 1 6371
spec 6369 0 15648
mp 234 15649 1538
mp 733 15650 1538
mp 15646 15647 15651
intro 15652
dne 15653
intro 15654
intro 15655
gen 15656
mp 15635 1538 15657
mp 107 15658 9851
intro 15659
mp 15638 15425 15660
intro 15661
mp 15641 15642 15662
intro 15663
mp 15627 15628 15664
= 8 566
imp 15666 89
all 15667
imp 15668 89
imp 15669 273
imp 234 15670
all 15671
imp 640 89
imp 15672 15673
imp 15674 89
imp 15675 89
imp 234 15676
imp 15677 89
imp 15678 89
all 15679
imp 15680 89
* 5 173
= 221 15682
imp 15683 89
all 15684
imp 15685 89
* 17 288
= 59 15687
imp 15688 89
all 15689
imp 15690 89
imp 15603 15691
imp 234 15692
all 15693
= 118 15682
imp 15695 89
all 15696
imp 15697 89
imp 15698 89
imp 15694 15699
imp 15700 89
imp 15701 89
imp 15686 15702
imp 15703 89
spec 15679 14975 1538
spec 241 1 1538
spec 240 6 15706
mp 234 15707 1538
spec 225 5 1538
mp 6738 15708 15709
mp 15686 1538 15710
imp 15548 89
= 70 117
imp 15713 89
all 15714
imp 15715 89
= 70 153
imp 15717 89
all 15718
imp 15719 89
imp 15716 15720
spec 254 1 1538
spec 253 5 15722
spec 15721 173 15723
imp 368 421
imp 234 15725
spec 15726 1 1538
mp 234 15727 1538
spec 256 17 13027
spec 214 173 10589
mp 15603 15730 1538
mp 15712 15731 1538
mp 292 15729 15732
mp 269 15728 15733
mp 273 15724 15734
mp 15691 1538 15735
intro 15736
= 64 15682
spec 15689 5 1538
= 4622 15687
subst 5629 1 173 1538 5638
* 1 288
= 293 15742
spec 66 173 1538
spec 15743 5 15744
subst 15740 173 1 15741 15745
mp 15738 15739 15746
intro 15747
mp 15691 1538 15748
intro 15749
mp 15712 15737 15750
intro 15751
dne 15752
intro 15753
intro 15754
gen 15755
mp 15694 1538 15756
= 8 15682
imp 15758 89
all 15759
imp 15760 89
spec 8603 1 8604
spec 7535 14975 15762
mp 126 15763 1538
spec 264 1 1538
spec 263 6 15765
mp 6738 15766 15709
mp 15761 15764 15767
mp 15698 15757 15768
intro 15769
mp 15701 15711 15770
intro 15771
mp 15704 15705 15772
intro 15773
intro 15774
mp 126 1538 1538
intro 15776
intro 15777
mp 278 1538 15778
intro 15779
dne 15780
mp 126 15775 15781
intro 15782
mp 276 1538 1538
intro 15784
intro 15785
mp 278 1538 15786
intro 15787
dne 15788
mp 276 15783 15789
intro 15790
mp 279 1538 1538
intro 15792
intro 15793
mp 281 1538 15794
intro 15795
dne 15796
mp 279 15791 15797
intro 15798
mp 281 1538 9193
intro 15800
dne 15801
mp 234 15799 15802
intro 15803
mp 282 15804 1538
mp 15681 1538 15805
intro 15806
gen 15807
mp 284 1538 15808
intro 15809
dne 15810
intro 15811
gen 15812
mp 15616 15665 15813
gen 15814
mp 287 15599 15815
intro 15816
+ 11254 1
= 15818 69
imp 15819 89
all 15820
imp 15821 89
= 25 11254
imp 15823 89
all 15824
imp 15825 89
= 118 12049
imp 15827 89
all 15828
imp 15829 89
+ 12049 1
= 15831 5
imp 15832 89
all 15833
imp 15834 89
imp 15835 126
imp 15830 15836
spec 7536 11251 7537
spec 15837 59 15838
= 5 11251
spec 10592 11251 10593
= 1 11254
refl 11251
law 15843
subst 15842 11251 5 11277 15844
mp 15840 15841 15845
mp 15826 15839 15846
= 15831 153
imp 15848 89
all 15849
imp 15850 89
imp 234 15851
imp 7590 15852
= 152 793
imp 15854 89
all 15855
imp 15856 89
imp 113 15857
imp 7594 15858
all 15859
= 5945 153
imp 15861 89
all 15862
imp 15863 89
imp 113 15864
imp 6413 15865
all 15866
all 15867
spec 162 5 1538
spec 15868 5 15869
spec 15860 51 15870
spec 15853 1 15871
mp 9224 15872 9226
mp 234 15873 1538
mp 15822 15847 15874
intro 15875
gen 15876
gen 15877
mp 265 15817 15878
intro 15879
+ 13741 1
= 15881 13739
imp 15882 89
all 15883
imp 15884 89
= 5254 18
imp 15886 89
all 15887
imp 15888 89
imp 15889 7533
all 15890
spec 171 5 1538
spec 15891 1 15892
spec 169 51 15893
= 174 13739
imp 15895 89
all 15896
imp 15897 89
= 15881 173
imp 15899 89
all 15900
imp 15901 89
+ 12200 1
= 15903 288
imp 15904 89
all 15905
imp 15906 89
= 15903 5
imp 15908 89
all 15909
imp 15910 89
imp 6582 15911
imp 15907 15912
+ 11427 1
= 15914 17
imp 15915 89
all 15916
imp 15917 89
= 15914 5
imp 15919 89
all 15920
imp 15921 89
imp 113 15922
imp 15918 15923
all 15924
spec 130 13739 1538
spec 15925 6 15926
spec 15913 13767 15927
= 13739 6
imp 13743 15911
spec 115 13739 1538
spec 15930 6 15931
subst 15548 6 11415 13756 15550
subst 13743 11415 6 15933 13740
mp 15929 15932 15934
mp 15902 15928 15935
= 7 13739
imp 15937 89
all 15938
imp 15939 89
imp 191 6582
imp 6430 15941
spec 7385 198 7386
spec 15942 13767 15943
mp 178 15944 1538
= 198 13767
imp 13766 191
spec 115 198 1538
spec 15947 13767 15948
subst 13770 13767 221 13769 13784
subst 13766 221 13767 15950 13786
mp 15946 15949 15951
mp 15940 15945 15952
mp 15898 15936 15953
mp 15885 15894 15954
intro 15955
gen 15956
gen 15957
mp 258 15880 15958
intro 15959
= 795 353
imp 15961 89
all 15962
imp 15963 89
* 117 64
= 15965 69
spec 15962 64 1538
* 132 4774
= 15968 1
* 243 5
* 793 17
= 15971 4622
refl 15970
law 15973
subst 15972 243 17 1538 15974
= 1 15971
spec 12550 1 12551
spec 4712 5 15977
subst 15976 15970 15965 15978 15974
subst 15969 15970 69 15975 15979
mp 15966 15967 15980
intro 15981
mp 15964 1538 15982
intro 15983
gen 15984
mp 246 1538 15985
intro 15986
dne 15987
intro 15988
gen 15989
gen 15990
gen 15991
mp 255 15960 15992
intro 15993
+ 13307 1
= 15995 69
imp 15996 89
all 15997
imp 15998 89
= 221 13307
imp 16000 89
all 16001
imp 16002 89
= 15995 5
imp 16004 89
all 16005
imp 16006 89
imp 16007 234
imp 16003 16008
spec 6370 13307 6371
spec 16009 59 16010
= 51 13307
= 51 1
imp 16013 234
spec 115 51 1538
spec 16014 13307 16015
= 1 13307
refl 13307
law 16018
subst 16017 13307 51 13322 16019
mp 16012 16016 16020
mp 16003 16011 16021
= 15995 153
imp 16023 89
all 16024
imp 16025 89
imp 234 16026
imp 498 16027
= 10792 793
imp 16029 89
all 16030
imp 16031 89
imp 113 16032
imp 364 16033
all 16034
spec 10807 5 10808
spec 16035 51 16036
spec 16028 1 16037
mp 230 16038 1538
mp 234 16039 1538
mp 15999 16022 16040
intro 16041
intro 16042
gen 16043
gen 16044
mp 242 15994 16045
intro 16046
gen 6744
mp 226 16047 16048
intro 16049
spec 7385 1 7386
spec 7444 5 16051
spec 9667 1 9668
mp 113 16053 1538
mp 192 16054 1538
mp 191 16052 16055
mp 209 16056 1538
mp 7469 7470 16057
intro 16058
dne 16059
intro 16060
intro 16061
gen 16062
gen 16063
mp 220 16050 16064
intro 16065
mp 197 15290 1538
= 567 117
imp 16068 89
all 16069
imp 16070 89
spec 16069 1 1538
+ 566 5
= 16073 1
= 1 138
refl 140
law 16076
subst 16075 140 17 1538 16077
subst 974 17 140 16078 6755
= 16073 133
+ 51 5296
+ 117 198
+ 132 6
= 1 16083
= 16083 1
+ 117 221
+ 132 11415
= 16087 1
+ 51 118
+ 51 5253
= 16090 221
spec 4739 1 4740
refl 16089
law 16093
subst 16091 118 5296 16092 16094
+ 132 221
+ 51 133
= 16096 16097
spec 11651 51 11652
spec 16098 1 16099
subst 16088 16089 16081 16095 16100
= 16083 133
refl 16082
law 16103
subst 16102 198 221 13786 16104
subst 16085 16086 16081 16101 16105
subst 16084 16082 16081 16106 16104
+ 12004 1
+ 11397 5
= 16109 1
+ 11397 1
= 16111 16097
spec 13198 117 13199
spec 16112 1 16113
subst 16110 16089 16081 16095 16114
= 16073 13
refl 670
law 16117
subst 16116 288 12004 12215 16118
subst 16074 16108 16081 16115 16119
subst 16074 16081 16082 16107 16120
subst 16080 198 5 6783 16121
subst 16074 140 17 16079 16122
mp 7439 16072 16123
intro 16124
mp 16071 1538 16125
intro 16126
gen 16127
mp 201 16067 16128
intro 16129
dne 16130
mp 7442 1538 16131
intro 16132
= 117 118
subst 16134 0 1 6716 7728
subst 6163 25 5 1538 16135
mp 37 1538 16136
intro 16137
dne 16138
mp 7442 1538 16139
intro 16140
mp 197 16133 16141
intro 16142
dne 16143
mp 7442 1538 16144
intro 16145
gen 16146
mp 112 1538 16147
intro 16148
dne 16149
intro 16150
intro 16151
gen 16152
gen 16153
mp 216 16066 16154
intro 16155
imp 191 89
= 8 173
imp 16158 89
all 16159
imp 16160 89
imp 16157 16161
all 16162
imp 211 16163
all 16164
imp 102 89
imp 16166 733
all 16167
ind 211
mp 102 1538 6648
intro 16170
dne 16171
intro 16172
gen 16173
mp 16168 16169 16174
= 25 288
imp 16176 89
all 16177
imp 16178 89
spec 180 1 1538
spec 179 17 16180
imp 15673 368
spec 16182 1 1538
imp 640 6393
spec 180 17 1538
spec 16184 1 16185
mp 126 16186 1538
subst 6365 198 5 6783 16187
mp 7442 1538 16188
intro 16189
mp 277 16183 16190
mp 269 16181 16191
subst 15669 198 5 6783 16192
mp 16179 1538 16193
intro 16194
gen 16195
mp 201 16067 16196
intro 16197
dne 16198
mp 16161 1538 16199
intro 16200
spec 102 6 1538
subst 15603 0 1 6716 16202
mp 16161 1538 16203
intro 16204
mp 197 16201 16205
intro 16206
dne 16207
intro 16208
gen 16209
intro 16210
gen 16211
mp 16165 16175 16212
mp 212 16156 16213
intro 16214
= 198 0
imp 16216 89
= 6 198
imp 16218 89
all 16219
imp 16220 89
imp 16217 16221
imp 203 16222
all 16223
imp 6695 89
= 0 198
imp 16226 89
all 16227
imp 16228 89
imp 16225 16229
ind 203
mp 6695 1538 5599
intro 16232
dne 16233
intro 16234
mp 16230 16231 16235
= 198 198
spec 16219 1 1538
refl 198
law 16239
mp 16237 16238 16240
intro 16241
intro 16242
intro 16243
gen 16244
mp 16224 16236 16245
mp 204 16215 16246
intro 16247
mp 191 16052 1538
spec 115 1 1538
spec 114 5 16250
mp 5629 16251 5743
mp 209 16249 16252
mp 7469 7470 16253
intro 16254
intro 16255
gen 16256
gen 16257
mp 195 16248 16258
intro 16259
nz 1
law 16261
+ 5 198
= 16263 7824
+ 1 6
= 16265 13772
= 6 0
imp 16266 16267
+ 1 173
= 16269 13
= 173 5
imp 16270 16271
all 16272
spec 46 198 1538
spec 16273 0 16274
spec 16268 5 16275
+ 17 6
= 16277 1
subst 13722 5 7824 7830 1538
+ 17 11415
= 16280 1
+ 17 221
= 16282 13732
spec 11501 51 11502
spec 16283 1 16284
subst 16281 12676 13719 13730 16285
= 16277 25
refl 16263
law 16288
subst 16287 198 221 13786 16289
subst 16278 12675 13719 16286 16290
subst 16278 13719 7 13761 16291
subst 16278 7 7824 16279 16292
mp 16264 16276 16293
mp 16216 16262 16294
mp 89 1538 16295
intro 16296
gen 16297
mp 184 1538 16298
intro 16299
dne 16300
intro 16301
gen 16302
mp 187 16260 16303
intro 16304
spec 6428 1 1538
+ 288 5
= 16307 198
subst 1001 5 25 7703 5742
= 16307 1
+ 51 42
s 25
s 140
= 1 16313
= 16313 1
+ 42 51
+ 852 51
= 16317 1
+ 1 13723
spec 12677 17 12679
+ 1 13741
+ 5 12200
= 16322 8
refl 16321
law 16324
subst 16323 13741 13723 14150 16325
= 7471 11499
spec 22 17 11201
spec 16327 51 16328
subst 16318 16321 16319 16326 16329
subst 16318 16319 16311 16320 16330
s 42
= 1 16317
+ 42 0
s 16334
+ 852 0
s 16336
= 16337 198
add0 42
law 16339
refl 16335
law 16341
subst 16338 16334 42 16340 16342
addS 42 0
law 16344
subst 16318 16335 16332 16343 16345
refl 16316
law 16347
subst 16333 16316 16332 16346 16348
= 16313 198
refl 16312
law 16351
subst 16350 25 42 7012 16352
subst 16315 16332 16316 16349 16353
subst 16315 16316 16311 16331 16354
subst 16314 16312 16311 16355 16352
+ 12004 5
= 16357 1
+ 51 140
= 16359 221
refl 13732
law 16361
subst 16360 25 42 7012 16362
= 16108 16089
spec 13198 17 13199
spec 16364 1 16365
subst 16358 13732 16311 16363 16366
= 16307 13
refl 174
law 16369
subst 16368 173 13723 14163 16370
subst 16310 13731 16311 16367 16371
subst 16310 16311 16312 16356 16372
subst 16308 25 5 16309 16373
mp 175 16306 16374
intro 16375
mp 6430 1538 16376
intro 16377
gen 16378
mp 112 1538 16379
intro 16380
dne 16381
intro 16382
gen 16383
gen 16384
mp 181 16305 16385
intro 16386
spec 135 1 1538
+ 118 5
= 16389 18
= 5254 118
= 5253 117
imp 16391 16392
= 7609 8
= 5122 5
imp 16394 16395
all 16396
spec 40 118 1538
spec 16397 17 16398
spec 16393 5 16399
+ 5253 17
= 16401 1
+ 1 852
+ 138 5
= 1 16404
= 16404 1
+ 766 5
= 16407 1
+ 5 5296
spec 32 117 11517
+ 17 5253
= 16411 25
refl 11499
law 16413
subst 16412 118 5296 16092 16414
+ 17 133
= 7480 16416
spec 11165 117 11166
spec 16417 1 16418
subst 16408 11499 16409 16415 16419
subst 16408 16409 16403 16410 16420
= 16404 13
refl 164
law 16423
subst 16422 140 852 7299 16424
subst 16406 7471 16403 16421 16425
subst 16405 164 16403 16426 16424
+ 5296 5
+ 7350 17
= 16429 1
+ 1 140
+ 5 138
= 16432 8
refl 16431
law 16434
subst 16433 140 852 7299 16435
+ 7350 1
= 16437 5237
spec 22 117 11201
spec 16438 5 16439
subst 16430 16431 16403 16436 16440
= 16401 42
refl 16389
law 16443
subst 16442 118 5296 16092 16444
subst 16402 16428 16403 16441 16445
subst 16402 16403 164 16427 16446
subst 16402 164 18 1538 16447
mp 16390 16400 16448
mp 119 16388 16449
intro 16450
mp 137 1538 16451
intro 16452
gen 16453
mp 167 1538 16454
intro 16455
dne 16456
intro 16457
gen 16458
gen 16459
gen 16460
mp 172 16387 16461
intro 16462
+ 1179 1
= 16464 151
imp 16465 89
all 16466
imp 16467 89
+ 4370 1
= 16469 1179
imp 16470 89
all 16471
imp 16472 89
+ 4624 795
+ 1179 16474
= 16475 151
spec 16471 16474 1538
+ 1163 64
+ 4370 16478
= 16479 4649
= 1 5120
refl 480
law 16482
subst 16481 480 132 1538 16483
subst 5464 132 480 16484 6550
* 5120 5
+ 1163 16486
+ 4370 16487
* 5120 1
= 16488 16489
= 1 5253
refl 118
law 16492
subst 16491 118 17 1538 16493
subst 974 17 118 16494 6755
= 16488 1
+ 4624 4564
+ 4638 16497
+ 64 16498
* 480 118
* 5120 5253
= 1 16501
= 16501 1
* 7357 5296
+ 17 517
* 16505 7350
= 16506 1
+ 64 4624
+ 4638 4564
+ 16508 16509
+ 4774 1163
+ 4640 4575
+ 16511 16512
= 16513 1
+ 4624 16509
+ 64 16515
+ 1163 16512
+ 4774 16517
= 16518 11889
+ 1163 4723
+ 4640 13183
= 16520 16521
spec 14206 4638 14207
spec 16522 4564 16523
refl 16516
law 16525
subst 16519 16515 16498 16524 16526
+ 16511 1
+ 4774 13183
= 16528 16529
spec 11995 4624 11996
spec 16530 16509 16531
subst 16514 16516 16499 16527 16532
* 5 5296
* 369 5296
+ 16534 16535
* 17 7350
* 517 7350
+ 16537 16538
= 16539 1
+ 16508 16535
+ 16511 16538
= 16542 16528
= 16538 1
+ 770 1179
+ 1086 4370
= 16546 1
+ 4638 1179
+ 4640 4370
= 16549 4723
spec 4632 117 4633
refl 16548
law 16552
subst 16550 1179 4564 16551 16553
+ 1 4370
= 16546 16555
refl 16545
law 16557
subst 16556 770 4638 4651 16558
subst 16547 16548 16509 16554 16559
* 517 8
+ 1086 1088
= 16561 16562
spec 8527 1 8528
spec 16563 117 16564
subst 16544 16545 16509 16560 16565
refl 16541
law 16567
subst 16543 16535 16509 16566 16568
+ 1 16538
= 16539 16570
= 16537 1
+ 59 4624
+ 69 1163
= 16574 14029
refl 16573
law 16576
subst 16575 59 64 13243 16577
spec 11268 1 11269
spec 72 117 16579
subst 16572 16573 16508 16578 16580
refl 16536
law 16582
subst 16571 16534 16508 16581 16583
subst 16540 16541 16510 16569 16584
* 16505 1
+ 70 1088
= 16586 16587
* 140 1
+ 243 59
= 16589 16590
all 16591
spec 80 5 1538
spec 16592 369 16593
spec 16588 5296 16594
subst 16507 16536 16510 16585 16595
subst 16507 16510 16499 16533 16596
* 7357 118
* 16505 5253
= 16599 16586
refl 16598
law 16601
subst 16600 118 5296 16092 16602
* 1 5253
= 16501 16604
spec 7082 5 7083
refl 16500
law 16607
subst 16605 480 7357 16606 16608
subst 16503 16598 16504 16603 16609
subst 16503 16504 16499 16597 16610
subst 16502 16500 16499 16611 16608
+ 4638 4624
+ 64 16613
+ 4564 16614
+ 4640 1163
+ 4774 16616
+ 4575 16617
= 16618 1
+ 4564 16613
+ 64 16620
+ 4575 16616
+ 4774 16622
= 16623 11889
= 16622 1
+ 4564 4624
+ 4638 16626
+ 4575 1163
+ 4640 16628
= 16629 4723
+ 4575 1
+ 1 4575
= 16631 16632
spec 15 4564 1538
spec 16633 4624 16634
refl 16627
law 16636
subst 16630 16626 16497 16635 16637
+ 4575 4723
+ 4640 16631
= 16639 16640
* 369 524
+ 16642 8
+ 16642 1
+ 5 16644
= 16643 16645
all 16646
spec 34 4564 1538
spec 16647 4638 16648
spec 16641 4624 16649
subst 16625 16627 16498 16638 16650
refl 16621
law 16652
subst 16624 16620 16498 16651 16653
+ 4575 11889
+ 4774 16631
= 16655 16656
spec 16647 64 16648
spec 16657 16613 16658
subst 16619 16621 16499 16654 16659
* 480 1
+ 4624 16661
+ 4564 16662
+ 4575 16487
= 16664 16631
= 16487 1
+ 64 4638
+ 4624 16667
+ 4774 4640
+ 1163 16669
= 16670 1
+ 4624 4638
+ 64 16672
+ 1163 4640
+ 4774 16674
= 16675 11889
spec 14030 4638 14031
refl 16673
law 16678
subst 16676 16672 16613 16677 16679
+ 1163 11889
= 16681 16529
spec 14206 64 14207
spec 16682 4638 16683
subst 16671 16673 16614 16680 16684
= 16487 13183
= 16486 1
* 7357 1
* 16505 5
= 16689 1
+ 59 770
+ 69 1086
= 16692 1
+ 64 770
+ 4774 1086
= 16695 11889
refl 16694
law 16697
subst 16696 770 4638 4651 16698
= 16692 5267
refl 16691
law 16701
subst 16700 59 64 13243 16702
subst 16693 16694 16667 16699 16703
spec 16588 1 16594
subst 16690 16691 16667 16704 16705
= 16486 64
refl 16661
law 16708
subst 16707 480 7357 16606 16709
subst 16687 16688 16667 16706 16710
refl 16662
law 16712
subst 16686 16661 16667 16711 16713
subst 16666 16668 16614 16685 16714
refl 16663
law 16716
subst 16665 16662 16614 16715 16717
+ 1 16487
= 16488 16719
+ 1179 16662
refl 16721
law 16722
subst 16720 1179 4564 16551 16723
subst 16496 16663 16615 16718 16724
subst 16496 16615 16499 16660 16725
subst 16496 16499 16500 16612 16726
subst 16490 118 17 16495 16727
subst 16480 480 132 16485 16728
mp 16476 16477 16729
intro 16730
mp 16473 1538 16731
intro 16732
gen 16733
mp 121 1538 16734
intro 16735
dne 16736
mp 16468 1538 16737
intro 16738
gen 16739
mp 136 1538 16740
intro 16741
dne 16742
intro 16743
intro 16744
gen 16745
gen 16746
gen 16747
gen 16748
mp 163 16463 16749
intro 16750
+ 1132 1
= 16752 138
imp 16753 89
all 16754
imp 16755 89
+ 5070 1
= 16757 1132
imp 16758 89
all 16759
imp 16760 89
+ 1132 8
= 16762 138
spec 16759 8 1538
+ 5070 18
= 16765 5296
= 16765 7621
= 16765 1
+ 5 5335
+ 1 16769
+ 480 118
+ 5120 5253
= 1 16772
= 16772 1
+ 7357 5296
+ 16505 7350
= 16776 1
+ 1 5335
+ 5 16778
spec 32 5335 11517
+ 369 5296
+ 5 16781
+ 517 7350
+ 17 16783
= 16784 25
= 16783 1
+ 1 1132
+ 5 5070
= 16788 8
spec 7082 117 7083
refl 16787
law 16791
subst 16789 1132 5335 16790 16792
+ 524 8
+ 5 4249
= 16794 16795
all 16796
spec 34 369 1538
spec 16797 1 16798
spec 6967 117 16799
subst 16786 16787 16778 16793 16800
refl 16782
law 16802
subst 16785 16781 16778 16801 16803
+ 16505 1
+ 17 3107
= 16805 16806
spec 11165 369 11166
spec 16807 5296 16808
subst 16777 16782 16779 16804 16809
subst 16777 16779 16770 16780 16810
+ 7357 118
+ 16505 5253
= 16813 16805
refl 16812
law 16815
subst 16814 118 5296 16092 16816
+ 1 5253
= 16772 16818
refl 16771
law 16820
subst 16819 480 7357 16606 16821
subst 16774 16812 16775 16817 16822
subst 16774 16775 16770 16811 16823
subst 16773 16771 16770 16824 16821
+ 5335 13
+ 7958 7438
= 16827 1
+ 1 7357
+ 117 16829
+ 5 16505
+ 132 16831
= 16832 1
+ 117 7357
+ 1 16834
+ 132 16505
+ 5 16836
= 16837 8
+ 132 25
= 16839 16416
spec 11651 5 11652
spec 16840 369 16841
refl 16835
law 16843
subst 16838 16834 16769 16842 16844
spec 5238 7357 11659
subst 16833 16835 16770 16845 16846
+ 369 13
+ 117 16848
+ 517 7438
+ 132 16850
= 16851 133
= 16850 1
+ 1 480
+ 5 5120
= 16855 8
refl 16854
law 16857
subst 16856 480 7357 16606 16858
spec 6967 5 16799
subst 16853 16854 16829 16859 16860
refl 16849
law 16862
subst 16852 16848 16829 16861 16863
+ 7958 1
+ 132 3107
= 16865 16866
= 8281 11648
all 16868
spec 23 117 1538
spec 16869 369 16870
spec 16867 13 16871
subst 16828 16849 16830 16864 16872
subst 16828 16830 16770 16847 16873
+ 5335 8
+ 7958 18
= 16876 16865
refl 16875
law 16878
subst 16877 8 13 8236 16879
+ 1 18
= 16765 16881
refl 16762
law 16883
subst 16882 1132 5335 16790 16884
subst 16768 16875 16826 16880 16885
subst 16768 16826 16770 16874 16886
subst 16768 16770 16771 16825 16887
subst 16767 118 17 16495 16888
subst 16766 480 132 16485 16889
mp 16763 16764 16890
intro 16891
mp 16761 1538 16892
intro 16893
gen 16894
mp 121 1538 16895
intro 16896
dne 16897
mp 16756 1538 16898
intro 16899
gen 16900
mp 136 1538 16901
intro 16902
dne 16903
intro 16904
intro 16905
gen 16906
gen 16907
gen 16908
gen 16909
mp 150 16751 16910
intro 16911
= 5236 17
spec 6411 8 1538
+ 369 18
= 16915 1
= 16915 13
= 1 5122
subst 16918 5253 117 1538 8813
refl 117
law 16920
subst 1624 117 5253 16919 16921
+ 1 7350
+ 5122 5
= 1 16924
= 16924 1
+ 5172 5
= 16927 1
+ 5 4738
spec 32 132 11517
+ 17 480
= 16931 25
spec 4813 1 4814
refl 5237
law 16934
subst 16932 133 4738 16933 16935
+ 17 4811
= 7492 16937
spec 11165 132 11166
spec 16938 1 16939
subst 16928 5237 16929 16936 16940
subst 16928 16929 16923 16930 16941
= 16924 13
spec 4813 5 4814
refl 5254
law 16945
subst 16943 5253 7350 16944 16946
subst 16926 16437 16923 16942 16947
subst 16925 5254 16923 16948 16946
+ 132 13
+ 369 7438
= 16951 1
+ 5 5122
= 16953 8
refl 16818
law 16955
subst 16954 5253 7350 16944 16956
spec 6968 1 6969
spec 11650 5 16958
subst 16952 16818 16923 16957 16959
= 16915 4811
refl 5236
law 16962
subst 16961 8 13 8236 16963
subst 16916 16950 16923 16960 16964
subst 16916 16923 5254 16949 16965
subst 16917 5253 117 16922 16966
subst 16916 118 17 16495 16967
mp 16913 16914 16968
intro 16969
mp 6413 1538 16970
intro 16971
gen 16972
mp 121 1538 16973
intro 16974
dne 16975
mp 7533 1538 16976
intro 16977
gen 16978
mp 121 1538 16979
intro 16980
dne 16981
intro 16982
intro 16983
gen 16984
gen 16985
gen 16986
mp 131 16912 16987
intro 16988
= 7824 1
spec 111 0 1538
= 5762 1
subst 16992 5 1 1538 7827
mp 16990 16991 16993
intro 16994
intro 16995
gen 16996
gen 16997
mp 116 16989 16998
intro 16999
= 13767 198
spec 105 51 1538
= 1 6
subst 17003 198 221 13786 16240
subst 13771 221 198 17004 13769
mp 17001 17002 17005
intro 17006
gen 17007
mp 108 17000 17008
intro 17009
spec 100 1 1538
mp 3 17011 6107
intro 17012
gen 17013
mp 103 17010 17014
intro 17015
= 13772 1
spec 95 0 1538
mp 17017 17018 13776
intro 17019
gen 17020
mp 98 17016 17021
intro 17022
* 1 0
= 17024 0
spec 90 0 1538
mul0 1
law 17027
mp 17025 17026 17028
intro 17029
gen 17030
mp 93 17023 17031
intro 17032
* 69 198
* 5 198
* 17 17035
= 17034 17036
imp 84 17037
all 17038
* 59 0
* 5 17024
= 17040 17041
ind 84
* 69 0
= 17044 1
= 5824 70
= 1 5832
refl 17024
law 17048
subst 17047 17024 0 17028 17049
refl 5832
law 17051
subst 17046 0 17024 17050 17052
= 1 5824
mul0 5
law 17055
subst 17054 5832 0 17056 17052
subst 3212 5832 17041 17053 17057
mul0 59
law 17059
subst 17045 0 17041 17058 17060
mp 17042 17043 17061
* 353 6
= 17063 1
+ 82 69
* 353 5
+ 17066 353
= 17067 1
+ 83 69
+ 14454 353
= 17070 1
+ 59 5
* 17 17072
+ 69 17
* 117 17074
= 17075 243
* 17 6
= 1 17077
mulS 5 1
law 17079
refl 17035
law 17081
subst 17078 17035 17072 17080 17082
refl 17073
law 17084
subst 17076 17072 17035 17083 17085
= 1 17075
* 117 894
+ 14454 243
= 17088 17089
spec 4730 59 4731
spec 17090 5 17091
subst 17087 17073 17069 17092 17085
subst 17071 17073 17036 17086 17093
= 17067 13531
refl 17065
law 17096
subst 17095 82 83 1538 17097
subst 17068 17069 17036 17094 17098
mulS 69 1
law 17100
subst 17064 17065 17036 17099 17101
intro 17102
gen 17103
mp 17039 17062 17104
gen 17105
gen 17106
mp 87 17033 17107
intro 17108
* 825 5
= 17110 1
* 1 18
* 5 825
= 17113 1
+ 4622 64
+ 4624 4774
= 17116 1
+ 70 64
+ 153 4774
= 17119 5847
spec 66 1 1538
spec 65 5 17121
refl 17118
law 17123
subst 17120 64 59 17122 17124
+ 1 4774
= 17116 17126
spec 65 17 17121
refl 17115
law 17129
subst 17127 4622 70 17128 17130
subst 17117 17118 77 17125 17131
* 5 118
+ 4624 59
= 17133 17134
spec 73 17 11305
spec 17135 5 17136
subst 17114 17115 77 17132 17137
* 825 1
* 1 825
= 17139 17140
spec 66 18 1538
spec 17141 1 17142
subst 17111 17112 77 17138 17143
gen 17144
gen 17145
gen 17146
mp 81 17109 17147
intro 17148
* 17 16263
* 17 198
+ 69 17151
= 17150 17152
imp 72 17153
all 17154
* 5 13772
+ 59 5832
= 17156 17157
ind 72
* 17 7824
= 17160 1
= 69 1
+ 59 0
+ 69 0
= 17164 894
refl 17163
law 17166
subst 17165 0 5832 17057 17167
= 1 17164
add0 59
law 17170
subst 17169 17163 59 17171 17167
subst 17162 17163 17157 17168 17172
= 17160 70
refl 17156
law 17175
subst 17174 13772 1 13776 17176
subst 17161 59 17157 17173 17177
mp 17158 17159 17178
* 117 16277
= 17180 1
* 17 9
s 18
* 117 17183
= 17184 1
+ 68 17
* 117 18
+ 17187 117
= 17188 1
+ 71 17
+ 353 153
+ 17191 117
= 17192 1
+ 70 17
+ 69 17194
+ 153 117
+ 353 17196
= 17197 915
* 117 6
= 1 17199
mulS 17 1
law 17201
refl 17151
law 17203
subst 17200 17151 17194 17202 17204
refl 17195
law 17206
subst 17198 17194 17151 17205 17207
+ 17191 1
+ 353 5847
= 17209 17210
+ 6167 1
+ 946 8
= 17212 17213
all 17214
spec 23 69 1538
spec 17215 70 17216
spec 17211 17 17217
subst 17193 17195 17152 17208 17218
= 17188 5296
refl 17186
law 17221
subst 17220 68 71 1538 17222
subst 17189 17190 17152 17219 17223
mulS 17 8
law 17225
subst 17185 17186 17152 17224 17226
= 17180 243
addS 5 1
law 17229
refl 17150
law 17231
subst 17228 16263 9 17230 17232
subst 17181 17182 17152 17227 17233
intro 17234
gen 17235
mp 17155 17179 17236
gen 17237
gen 17238
mp 75 17149 17239
intro 17240
= 17035 15308
imp 65 17242
all 17243
= 17024 48
ind 65
= 5832 1
= 1 1037
refl 48
law 17249
subst 17248 48 0 5766 17250
subst 17247 0 48 17251 17028
mp 17245 17246 17252
= 17077 1
= 17074 1
+ 64 5
* 6 17
= 1 17257
spec 62 1 1538
spec 61 5 17259
refl 15308
law 17261
subst 17258 15308 17256 17260 17262
= 17074 42
refl 17072
law 17265
subst 17264 59 64 1538 17266
subst 17255 17256 15308 17263 17267
subst 17254 17072 15308 17268 17080
intro 17269
gen 17270
mp 17244 17253 17271
gen 17272
mp 67 17241 17273
intro 17274
* 6 198
+ 17035 198
= 17276 17277
imp 61 17278
all 17279
+ 17024 0
= 15426 17281
ind 61
= 15430 1
+ 5832 0
= 1 17285
add0 17024
law 17287
refl 17281
law 17289
subst 17286 17281 17024 17288 17290
subst 3212 17024 17281 17291 17050
subst 17284 0 17281 17292 15434
mp 17282 17283 17293
* 173 6
= 17295 1
+ 6443 173
= 17297 1
+ 60 6
+ 69 5
+ 17300 173
= 17301 1
+ 60 5
s 17303
+ 17300 17
s 17305
= 17306 1
+ 17072 1
s 17308
+ 17074 5
s 17310
= 17311 1
+ 17072 198
+ 17074 6
= 17314 16265
refl 17313
law 17316
subst 17315 17072 17035 17083 17317
= 1 17314
addS 17072 1
law 17320
subst 17319 17313 17309 17321 17317
subst 17312 17313 17277 17318 17322
= 17306 198
+ 17300 1
+ 894 5
= 17325 17326
+ 450 1
+ 915 5
= 17328 17329
all 17330
spec 29 59 1538
spec 17331 1 17332
spec 17327 5 17333
refl 17304
law 17335
subst 17324 17303 17308 17334 17336
subst 17307 17309 17277 17323 17337
addS 60 5
law 17339
subst 17302 17304 17277 17338 17340
= 17297 16269
subst 17342 58 60 1538 15557
subst 17298 17299 17277 17341 17343
mulS 6 1
law 17345
subst 17296 15555 17277 17344 17346
intro 17347
gen 17348
mp 17280 17294 17349
gen 17350
mp 63 17275 17351
intro 17352
* 51 198
= 17354 198
imp 56 17355
all 17356
* 51 0
= 17358 0
ind 56
mul0 51
law 17361
mp 17359 17360 17362
* 51 6
= 17364 1
+ 55 51
+ 11701 51
= 17367 1
+ 55 0
s 17369
+ 11701 0
s 17371
= 17372 1
s 55
s 11701
= 17375 198
refl 17374
law 17377
subst 17376 55 1 1538 17378
= 17372 198
add0 55
law 17381
refl 17370
law 17383
subst 17380 17369 55 17382 17384
subst 17373 17374 198 17379 17385
addS 55 0
law 17387
subst 17368 17370 198 17386 17388
mulS 51 1
law 17390
subst 17365 17366 198 17389 17391
intro 17392
gen 17393
mp 17357 17363 17394
mp 57 17353 17395
intro 17396
= 11251 1
+ 17024 1
+ 5832 5
= 17400 1
= 17400 13
refl 17399
law 17403
subst 17402 17024 0 17028 17404
subst 17401 2 1 6107 17405
mulS 1 0
law 17407
subst 17398 17399 1 17406 17408
gen 17409
mp 54 17397 17410
intro 17411
* 0 198
= 17413 0
imp 49 17414
all 17415
* 0 0
= 17417 0
ind 49
mul0 0
law 17420
mp 17418 17419 17421
* 0 6
= 17423 1
+ 48 0
+ 1037 0
= 17426 1
add0 48
law 17428
subst 17427 48 0 1538 17429
mulS 0 1
law 17431
subst 17424 17425 0 17430 17432
intro 17433
gen 17434
mp 17416 17422 17435
mp 50 17412 17436
intro 17437
= 118 25
imp 17439 5649
= 133 8
imp 17441 6182
all 17442
spec 40 17 1538
spec 17443 5 17444
spec 17440 1 17445
= 852 1
spec 14 5 13768
subst 17447 13 8 17448 1538
subst 7710 42 8 17449 7012
mp 36 17446 17450
intro 17451
gen 17452
gen 17453
gen 17454
mp 47 17438 17455
intro 17456
+ 17 198
= 17458 16263
imp 17459 37
imp 38 17460
all 17461
= 7824 13772
imp 17463 109
ind 38
subst 16992 13772 1 13776 1538
subst 962 7824 1 17466 7830
intro 17467
mp 17464 17465 17468
= 16312 9
inj 25 8
law 17471
+ 117 6
= 17473 1
subst 17474 16263 9 17230 1538
= 1 17473
addS 17 1
law 17477
refl 17458
law 17479
subst 17476 17458 16312 17478 17480
subst 16315 17458 9 17475 17481
mp 17470 17472 17482
mp 36 1538 17483
intro 17484
intro 17485
gen 17486
mp 17462 17469 17487
gen 17488
gen 17489
mp 41 17457 17490
intro 17491
+ 117 18
= 17493 1
+ 825 5
= 17495 1
+ 7438 1
= 842 11916
spec 11165 17 11166
spec 17498 1 17499
= 17495 13
refl 19
law 17502
subst 17501 18 7438 7452 17503
subst 17496 17497 31 17500 17504
= 1 17495
+ 825 1
= 17507 11915
spec 5256 5 5257
spec 17508 1 17509
subst 17506 19 20 17510 17503
subst 17494 19 31 17505 17511
gen 17512
gen 17513
gen 17514
mp 35 17492 17515
intro 17516
+ 17 13
+ 140 17
= 1 17519
spec 5256 1 5257
spec 11164 5 17521
refl 26
law 17523
subst 17520 26 17518 17522 17524
= 17493 118
refl 20
law 17527
subst 17526 8 13 8236 17528
subst 17494 17518 26 17525 17529
subst 17496 20 26 17530 17510
gen 17531
gen 17532
gen 17533
mp 30 17517 17534
intro 17535
+ 18 198
+ 17 16263
= 17537 17538
imp 21 17539
all 17540
+ 8 0
+ 5 13772
= 17542 17543
ind 21
+ 18 0
= 17546 1
= 18 25
= 1 7824
refl 13772
law 17550
subst 17549 13772 1 13776 17551
subst 17548 1 13772 17552 7832
add0 8
law 17554
subst 17547 8 17543 17553 17555
mp 17544 17545 17556
+ 825 6
= 17558 1
s 19
s 17495
= 17561 1
s 20
s 17493
= 17564 1
+ 17 9
+ 117 17183
= 17567 118
= 1 16277
subst 17569 16263 9 17230 16289
refl 17566
law 17571
subst 17568 9 16263 17570 17572
= 1 17567
addS 17 8
law 17575
subst 17574 17566 17563 17576 17572
subst 17565 17566 17538 17573 17577
= 17561 198
refl 17560
law 17580
subst 17579 19 20 1538 17581
subst 17562 17563 17538 17578 17582
addS 18 1
law 17584
subst 17559 17560 17538 17583 17585
intro 17586
gen 17587
mp 17541 17557 17588
gen 17589
gen 17590
mp 24 17536 17591
intro 17592
= 16263 13714
imp 14 17594
all 17595
= 13772 2
ind 14
= 1 8271
refl 2
law 17600
subst 17599 2 1 6107 17601
subst 16990 1 2 17602 13776
mp 17597 17598 17603
= 17183 1
s 13
= 1 13717
spec 11 1 1538
spec 10 5 17608
subst 17607 13714 17606 17609 13788
= 17183 198
refl 9
law 17612
subst 17611 8 13 1538 17613
subst 17605 17606 13714 17610 17614
subst 16278 9 13714 17615 17230
intro 17616
gen 17617
mp 17596 17604 17618
gen 17619
mp 16 17593 17620
intro 17621
+ 6 198
s 16263
= 17623 17624
imp 10 17625
all 17626
+ 198 0
= 17628 13773
ind 10
+ 6 0
= 17631 1
subst 16218 1 13772 17552 16240
add0 198
law 17634
subst 17632 198 13773 17633 17635
mp 17629 17630 17636
+ 173 6
= 17638 1
s 7
s 13720
= 17641 1
s 9
s 17183
= 17644 198
refl 17643
law 17646
subst 17645 9 16263 17570 17647
= 17641 198
refl 17640
law 17650
subst 17649 7 9 1538 17651
subst 17642 17643 17624 17648 17652
addS 6 1
law 17654
subst 17639 17640 17624 17653 17655
intro 17656
gen 17657
mp 17627 17637 17658
gen 17659
mp 12 17622 17660
intro 17661
+ 0 198
= 17663 198
imp 3 17664
all 17665
+ 0 0
= 17667 0
ind 3
add0 0
law 17670
mp 17668 17669 17671
+ 0 6
= 17673 1
s 2
s 8271
= 17676 198
refl 17675
law 17678
subst 17677 2 1 1538 17679
addS 0 1
law 17681
subst 17674 17675 198 17680 17682
intro 17683
gen 17684
mp 17666 17672 17685
mp 4 17662 17686"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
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
noncomputable def part7 := take Peanis.Theory.pa part6.rest 8
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 10
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 6
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 8
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 4
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 1 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 8 result7
    (link Peanis.Theory.pa target part7.rest 10 result8
    (link Peanis.Theory.pa target part8.rest 6 result9
    (link Peanis.Theory.pa target part9.rest 8 result10
    (link Peanis.Theory.pa target part10.rest 4 result11 bodyOk))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n4) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n4) * n3))) + n9)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n12) + n15) = n4) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n1))) → False)) → False) → (((∀ n15 : Nat, ((n0 = ((n15 * (Nat.succ ((Nat.succ n12) * n1))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n12) * n3))) → False)) → False) → (((∀ n15 : Nat, ((n2 = ((n15 * (Nat.succ ((Nat.succ n12) * n3))) + n14)) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (n15 + (n5 * n13))) + n16) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n1))) → False)) → False) → (((∀ n16 : Nat, ((n0 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n1))) + (n15 + (n5 * n13)))) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ (n15 + (n6 * n14))) + n16) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n3))) → False)) → False) → (((∀ n16 : Nat, ((n2 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n3))) + (n15 + (n6 * n14)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (((((n7 = 0) → (n6 = n5)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n7) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n6) + n12) = n7) → False)) → False) → (((∀ n12 : Nat, ((((n7 * n12) + n6) = n5) → False)) → False) → False)) → False)) → False)) → False) → (((((n7 = 0) → (n10 = n8)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n7) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n7) → False)) → False) → (((∀ n12 : Nat, ((((n7 * n12) + n10) = n8) → False)) → False) → False)) → False)) → False)) → False) → (((((n7 = 0) → (n11 = n9)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n7) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n7) → False)) → False) → (((∀ n12 : Nat, ((((n7 * n12) + n11) = n9) → False)) → False) → False)) → False)) → False)) → False) → (n10 = n11))))))))))))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n4) * n1))) + n8)))) → (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n4) * n3))) + n9)))) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n12) + n15) = n4)) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n1)))) ∧ (∃ n15 : Nat, (n0 = ((n15 * (Nat.succ ((Nat.succ n12) * n1))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n12) * n3)))) ∧ (∃ n15 : Nat, (n2 = ((n15 * (Nat.succ ((Nat.succ n12) * n3))) + n14)))) → (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (n15 + (n5 * n13))) + n16) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n1)))) ∧ (∃ n16 : Nat, (n0 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n1))) + (n15 + (n5 * n13)))))) ∧ ((∃ n16 : Nat, (((Nat.succ (n15 + (n6 * n14))) + n16) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n3)))) ∧ (∃ n16 : Nat, (n2 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n3))) + (n15 + (n6 * n14)))))))))))))) → ((((n7 = 0) → (n6 = n5)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n7)) → ((∃ n12 : Nat, (((Nat.succ n6) + n12) = n7)) ∧ (∃ n12 : Nat, (((n7 * n12) + n6) = n5))))) → ((((n7 = 0) → (n10 = n8)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n7)) → ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n7)) ∧ (∃ n12 : Nat, (((n7 * n12) + n10) = n8))))) → ((((n7 = 0) → (n11 = n9)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n7)) → ((∃ n12 : Nat, (((Nat.succ n11) + n12) = n7)) ∧ (∃ n12 : Nat, (((n7 * n12) + n11) = n9))))) → (n10 = n11)))))))))))))))))))))) :=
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
