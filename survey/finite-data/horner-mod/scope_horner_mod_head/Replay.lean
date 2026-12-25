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
z
= 0 1
v n1
v n3
v n2
* 0 5
+ 4 6
= 3 7
imp 2 8
s 1
v n0
+ 10 11
v n5
= 12 13
bot
imp 14 15
all 16
imp 17 15
s 5
+ 19 11
= 20 13
imp 21 15
all 22
imp 23 15
* 13 11
+ 25 5
* 13 4
+ 0 27
= 26 28
imp 29 15
all 30
imp 31 15
imp 32 15
imp 24 33
imp 34 15
imp 18 35
imp 36 15
imp 9 37
imp 38 15
= 11 4
imp 2 40
s 3
+ 42 11
= 43 13
imp 44 15
all 45
imp 46 15
+ 25 3
= 48 0
imp 49 15
all 50
imp 51 15
imp 52 15
imp 47 53
imp 54 15
imp 18 55
imp 56 15
imp 41 57
imp 58 15
= 3 11
imp 59 60
imp 39 61
all 62
all 63
all 64
all 65
all 66"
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
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
= 56 0
bot
imp 79 80
all 81
imp 82 80
all 83
= 8 5
imp 85 80
all 86
imp 87 80
all 88
= 2 5
imp 90 80
all 91
imp 92 80
all 93
= 8 6
imp 95 80
all 96
imp 97 80
all 98
= 5 1
= 25 5
imp 101 80
all 102
imp 103 80
imp 100 104
all 105
all 106
v n3
+ 108 1
= 109 17
imp 110 80
all 111
imp 112 80
= 109 5
imp 114 80
all 115
imp 116 80
imp 104 117
imp 113 118
all 119
all 120
all 121
v n4
+ 123 1
= 124 108
imp 125 80
all 126
imp 127 80
+ 123 17
+ 129 1
+ 108 5
= 130 131
imp 132 80
all 133
imp 134 80
imp 104 135
imp 128 136
all 137
all 138
all 139
all 140
* 123 17
+ 142 1
* 108 5
= 143 144
imp 145 80
all 146
imp 147 80
imp 104 148
imp 128 149
all 150
all 151
all 152
all 153
+ 131 1
= 155 18
imp 156 80
all 157
imp 158 80
imp 159 113
all 160
all 161
all 162
s 17
+ 164 1
= 165 6
imp 166 80
all 167
imp 168 80
imp 104 169
all 170
all 171
= 7 5
imp 173 80
all 174
imp 175 80
imp 176 80
all 177
= 165 5
imp 179 80
all 180
imp 181 80
imp 100 80
imp 182 183
all 184
all 185
= 1 0
imp 187 80
s 1
= 5 189
imp 190 80
all 191
imp 192 80
imp 188 193
all 194
imp 104 80
= 8 17
imp 197 80
all 198
imp 199 80
imp 196 200
all 201
all 202
imp 183 182
imp 104 204
all 205
all 206
imp 200 100
imp 104 208
all 209
all 210
+ 51 1
= 212 5
imp 213 80
all 214
imp 215 80
= 25 66
imp 217 80
all 218
imp 219 80
imp 216 220
all 221
all 222
= 67 5
imp 224 80
all 225
imp 226 80
imp 188 104
imp 227 228
all 229
all 230
= 8 0
imp 232 80
all 233
imp 234 80
imp 235 187
all 236
* 108 1
= 238 17
imp 239 80
all 240
imp 241 80
= 238 18
imp 243 80
all 244
imp 245 80
= 238 5
imp 247 80
all 248
imp 249 80
imp 246 250
imp 242 251
all 252
all 253
all 254
imp 246 242
imp 250 256
all 257
all 258
all 259
+ 17 144
+ 0 238
= 261 262
imp 263 80
all 264
imp 265 80
imp 266 80
all 267
imp 268 80
imp 269 227
all 270
all 271
+ 17 123
v n5
* 274 5
+ 273 275
+ 17 108
* 274 1
+ 277 278
= 276 279
imp 280 80
all 281
imp 282 80
imp 283 80
all 284
imp 285 80
+ 123 275
+ 108 278
= 287 288
imp 289 80
all 290
imp 291 80
imp 292 80
all 293
imp 294 80
imp 286 295
all 296
all 297
all 298
all 299
* 123 5
+ 108 301
* 123 1
+ 17 303
= 302 304
imp 305 80
all 306
imp 307 80
imp 308 80
all 309
imp 310 80
+ 17 301
+ 108 303
= 312 313
imp 314 80
all 315
imp 316 80
imp 317 80
all 318
imp 319 80
imp 311 320
all 321
all 322
all 323
imp 295 286
all 325
all 326
all 327
all 328
imp 227 269
all 330
all 331
+ 108 17
+ 333 303
= 302 334
imp 335 80
all 336
imp 337 80
imp 338 80
all 339
imp 340 80
imp 341 250
imp 250 341
imp 343 80
imp 342 344
imp 345 80
all 346
all 347
all 348
+ 277 1
= 350 5
imp 351 80
all 352
imp 353 80
imp 182 354
imp 311 355
all 356
all 357
all 358
= 7 17
imp 360 80
all 361
imp 362 80
imp 196 363
all 364
all 365
+ 5 108
= 165 367
imp 368 80
all 369
imp 370 80
imp 371 104
imp 311 372
all 373
all 374
all 375
= 165 108
imp 377 80
all 378
imp 379 80
= 7 108
imp 381 80
all 382
imp 383 80
imp 384 100
imp 380 385
imp 311 386
all 387
all 388
all 389
+ 108 275
+ 17 278
= 391 392
imp 393 80
all 394
imp 395 80
imp 396 80
all 397
imp 398 80
= 287 392
imp 400 80
all 401
imp 402 80
imp 403 80
all 404
imp 405 80
imp 399 406
imp 295 407
all 408
all 409
all 410
all 411
imp 216 193
all 413
= 212 6
imp 415 80
all 416
imp 417 80
all 418
s 108
= 7 420
imp 421 80
all 422
imp 423 80
* 420 1
+ 425 5
= 426 17
imp 427 80
all 428
imp 429 80
imp 430 80
imp 424 431
imp 432 80
imp 433 80
all 434
imp 435 80
all 436
all 437
+ 66 1
= 439 108
imp 440 80
imp 384 441
imp 442 80
imp 443 80
all 444
imp 445 80
imp 446 80
all 447
imp 448 80
imp 216 449
all 450
all 451
= 17 0
= 5 0
imp 453 454
= 212 108
imp 456 80
all 457
imp 458 80
= 7 123
imp 460 80
all 461
imp 462 80
* 108 17
+ 464 1
= 465 123
imp 466 80
imp 463 467
imp 468 80
imp 469 80
all 470
imp 471 80
imp 459 472
imp 473 80
imp 455 474
imp 475 80
imp 443 476
all 477
all 478
all 479
all 480
imp 454 187
= 212 17
imp 483 80
all 484
imp 485 80
imp 486 446
imp 487 80
imp 482 488
imp 489 80
imp 490 80
all 491
imp 492 80
all 493
all 494
s 123
+ 496 1
s 274
= 497 498
imp 499 80
all 500
imp 501 80
* 496 5
+ 503 108
= 504 274
* 496 1
+ 506 17
= 507 274
imp 508 200
imp 505 509
imp 502 510
all 511
all 512
all 513
all 514
all 515
all 516
+ 420 1
= 518 274
imp 519 80
all 520
imp 521 80
* 123 108
+ 523 17
= 524 274
imp 525 80
imp 522 526
imp 527 80
= 7 274
imp 529 80
all 530
imp 531 80
+ 301 1
= 533 274
imp 534 80
imp 532 535
imp 536 80
= 108 5
= 17 1
imp 539 80
imp 538 540
imp 541 80
imp 537 542
imp 528 543
all 544
all 545
all 546
all 547
all 548
all 549
= 1 108
imp 453 551
+ 238 5
= 553 123
imp 554 80
all 555
imp 556 80
imp 557 80
imp 384 558
imp 559 80
imp 459 560
imp 561 80
imp 552 562
imp 563 80
imp 564 443
imp 476 565
imp 459 566
all 567
all 568
all 569
all 570
imp 564 440
imp 476 572
all 573
all 574
all 575
all 576
= 1 17
imp 454 578
+ 67 5
= 580 108
imp 581 80
all 582
imp 583 80
imp 584 80
imp 363 585
imp 586 80
imp 486 587
imp 588 80
imp 579 589
imp 590 80
+ 123 238
= 261 592
imp 593 80
all 594
imp 595 80
imp 596 80
all 597
imp 598 80
imp 591 599
all 600
all 601
all 602
+ 17 238
= 261 604
imp 605 80
all 606
imp 607 80
imp 608 80
all 609
imp 610 80
all 611
all 612
* 0 5
+ 108 614
+ 17 48
= 615 616
imp 617 80
all 618
imp 619 80
imp 620 80
all 621
imp 622 80
imp 623 100
imp 100 623
imp 625 80
imp 624 626
imp 627 80
all 628
all 629
= 123 0
= 5 108
imp 631 632
= 212 274
imp 634 80
all 635
imp 636 80
= 165 274
imp 638 80
all 639
imp 640 80
+ 278 17
= 642 123
imp 643 80
all 644
imp 645 80
imp 646 80
imp 641 647
imp 648 80
imp 637 649
imp 650 80
imp 633 651
imp 652 80
imp 631 578
+ 278 5
= 655 108
imp 656 80
all 657
imp 658 80
imp 659 80
imp 532 660
imp 661 80
imp 637 662
imp 663 80
imp 654 664
imp 665 80
v n6
* 667 5
+ 274 668
* 667 1
+ 123 670
= 669 671
imp 672 80
all 673
imp 674 80
imp 675 80
all 676
imp 677 80
imp 678 100
imp 100 678
imp 680 80
imp 679 681
imp 682 80
imp 666 683
imp 653 684
all 685
all 686
all 687
all 688
all 689
+ 524 301
= 691 304
imp 692 80
all 693
imp 694 80
imp 695 80
all 696
imp 697 80
all 698
all 699
all 700
* 667 123
+ 274 702
+ 703 668
+ 274 670
= 704 705
imp 706 80
all 707
imp 708 80
imp 709 80
all 710
imp 711 80
imp 712 100
imp 100 712
imp 714 80
imp 713 715
imp 631 551
= 655 123
imp 718 80
all 719
imp 720 80
imp 721 80
imp 532 722
imp 723 80
imp 637 724
imp 725 80
imp 717 726
imp 727 80
+ 108 142
= 5 729
imp 631 730
* 274 108
+ 123 732
= 642 733
imp 734 80
all 735
imp 736 80
imp 737 80
imp 641 738
imp 739 80
imp 637 740
imp 741 80
imp 731 742
imp 743 80
= 274 0
= 17 733
imp 745 746
= 212 667
imp 748 80
all 749
imp 750 80
= 518 667
imp 752 80
all 753
imp 754 80
+ 670 108
= 756 703
imp 757 80
all 758
imp 759 80
imp 760 80
imp 755 761
imp 762 80
imp 751 763
imp 764 80
imp 747 765
imp 766 80
= 1 123
imp 745 768
= 7 667
imp 770 80
all 771
imp 772 80
+ 670 5
= 774 274
imp 775 80
all 776
imp 777 80
imp 778 80
imp 773 779
imp 780 80
imp 751 781
imp 782 80
imp 769 783
imp 784 80
v n7
* 786 274
+ 667 787
* 786 5
+ 788 789
* 786 1
+ 667 791
= 790 792
imp 793 80
all 794
imp 795 80
imp 796 80
all 797
imp 798 80
imp 799 539
imp 539 799
imp 801 80
imp 800 802
imp 803 80
imp 785 804
imp 767 805
= 667 0
= 5 703
imp 807 808
= 212 786
imp 810 80
all 811
imp 812 80
= 165 786
imp 814 80
all 815
imp 816 80
+ 791 17
= 818 788
imp 819 80
all 820
imp 821 80
imp 822 80
imp 817 823
imp 824 80
imp 813 825
imp 826 80
imp 809 827
imp 828 80
= 1 274
imp 807 830
= 7 786
imp 832 80
all 833
imp 834 80
+ 791 5
= 836 667
imp 837 80
all 838
imp 839 80
imp 840 80
imp 835 841
imp 842 80
imp 813 843
imp 844 80
imp 831 845
imp 846 80
v n8
* 848 667
+ 786 849
* 848 5
+ 850 851
* 848 1
+ 786 853
= 852 854
imp 855 80
all 856
imp 857 80
imp 858 80
all 859
imp 860 80
imp 861 100
imp 100 861
imp 863 80
imp 862 864
imp 865 80
imp 847 866
imp 829 867
all 868
= 786 0
= 5 788
imp 870 871
= 212 848
imp 873 80
all 874
imp 875 80
= 165 848
imp 877 80
all 878
imp 879 80
+ 853 17
= 881 850
imp 882 80
all 883
imp 884 80
imp 885 80
imp 880 886
imp 887 80
imp 876 888
imp 889 80
imp 872 890
imp 891 80
imp 870 578
= 7 848
imp 894 80
all 895
imp 896 80
+ 853 5
= 898 108
imp 899 80
all 900
imp 901 80
imp 902 80
imp 897 903
imp 904 80
imp 876 905
imp 906 80
imp 893 907
imp 908 80
v n9
* 910 786
+ 848 911
* 910 5
+ 912 913
* 910 1
+ 123 915
= 914 916
imp 917 80
all 918
imp 919 80
imp 920 80
all 921
imp 922 80
imp 923 100
imp 100 923
imp 925 80
imp 924 926
imp 927 80
imp 909 928
imp 892 929
all 930
all 931
= 848 0
imp 933 632
= 212 910
imp 935 80
all 936
imp 937 80
= 165 910
imp 939 80
all 940
imp 941 80
+ 915 17
= 943 123
imp 944 80
all 945
imp 946 80
imp 947 80
imp 942 948
imp 949 80
imp 938 950
imp 951 80
imp 934 952
imp 953 80
imp 933 578
= 7 910
imp 956 80
all 957
imp 958 80
+ 915 5
= 960 108
imp 961 80
all 962
imp 963 80
imp 964 80
imp 959 965
imp 966 80
imp 938 967
imp 968 80
imp 955 969
imp 970 80
v n10
* 972 5
+ 274 973
* 972 1
+ 123 975
= 974 976
imp 977 80
all 978
imp 979 80
imp 980 80
all 981
imp 982 80
imp 983 100
imp 100 983
imp 985 80
imp 984 986
imp 987 80
imp 971 988
imp 954 989
all 990
all 991
all 992
hyp
spec 689 123 994
spec 993 729 995
spec 932 108 996
spec 869 5 997
spec 806 1 998
mp 744 999 994
mp 728 1000 994
mp 713 994 994
intro 1002
intro 1003
mp 716 1001 1004
intro 1005
dne 1006
+ 17 789
= 1008 792
imp 1009 80
all 1010
imp 1011 80
imp 1012 80
all 1013
imp 1014 80
+ 142 108
+ 732 123
= 1017 1
* 17 123
+ 1019 108
= 1 733
= 733 1
+ 108 1019
+ 1 123
= 124 1024
spec 15 108 994
spec 1025 1019 1026
= 733 124
* 1 274
= 278 1029
spec 63 123 994
spec 1030 17 1031
refl 729
law 1033
subst 1028 142 1019 1032 1034
subst 1022 1023 1020 1027 1035
subst 1021 729 1020 1036 1034
= 1017 1024
refl 1016
law 1039
subst 1038 142 1019 1032 1040
subst 1018 1020 729 1037 1041
+ 787 17
+ 1043 789
+ 17 791
= 1044 1045
imp 1046 80
all 1047
imp 1048 80
imp 1049 80
all 1050
imp 1051 80
* 848 108
+ 1053 17
+ 1054 851
+ 17 853
= 1055 1056
imp 1057 80
all 1058
imp 1059 80
imp 1060 80
all 1061
imp 1062 80
all 1063
spec 700 123 994
spec 1064 17 1065
spec 1052 108 1066
subst 1015 1016 729 1042 1067
mp 712 1007 1068
intro 1069
intro 1070
gen 1071
gen 1072
gen 1073
gen 1074
gen 1075
intro 1076
+ 464 5
* 108 0
+ 1078 1079
+ 5 238
= 1080 1081
imp 1082 80
all 1083
imp 1084 80
spec 696 0 994
* 17 0
+ 439 1087
+ 1 66
= 1088 1089
spec 1083 5 994
= 1080 1
* 5 17
+ 1 1093
+ 5 464
= 1 1095
= 1095 8
* 1 108
= 238 1098
spec 63 17 994
spec 1099 5 1100
refl 1089
law 1102
subst 1097 66 1093 1101 1103
subst 1096 1089 1094 1104 1103
+ 1094 0
add0 1094
law 1107
+ 1094 1087
* 17 108
+ 5 1110
+ 1111 1079
+ 1111 1
= 1112 1113
mul0 17
law 1115
refl 1109
law 1117
subst 1114 1087 0 1116 1118
+ 1 1079
= 1080 1120
= 1078 1
+ 1093 1
+ 1110 1
+ 1 1110
= 1124 1125
spec 15 1093 994
spec 1126 1 1127
= 1078 13
refl 439
law 1130
subst 1129 66 1093 1101 1131
subst 1122 1123 1094 1128 1132
refl 1088
law 1134
subst 1121 439 1094 1133 1135
subst 1092 1109 1106 1119 1136
subst 1092 1106 1094 1108 1137
subst 1092 1094 1089 1105 1138
mp 1090 1091 1139
intro 1140
mp 1085 1086 1141
intro 1142
gen 1143
gen 1144
gen 1145
mp 701 1077 1146
intro 1147
imp 631 80
+ 108 668
+ 17 670
= 1150 1151
imp 1152 80
all 1153
imp 1154 80
imp 1155 80
all 1156
imp 1157 80
+ 123 789
= 1159 1045
imp 1160 80
all 1161
imp 1162 80
imp 1163 80
all 1164
imp 1165 80
imp 773 539
imp 755 1167
imp 1166 1168
+ 108 851
= 1170 1056
imp 1171 80
all 1172
imp 1173 80
imp 1174 80
all 1175
imp 1176 80
imp 835 100
imp 817 1178
imp 1177 1179
all 1180
spec 389 123 994
spec 1181 5 1182
spec 1169 1 1183
= 669 1151
imp 1185 80
all 1186
imp 1187 80
imp 1188 80
all 1189
imp 1190 80
= 1150 705
imp 1192 80
all 1193
imp 1194 80
imp 1195 80
all 1196
imp 1197 80
= 1159 792
imp 1199 80
all 1200
imp 1201 80
imp 1202 80
all 1203
imp 1204 80
+ 667 789
= 1206 1045
imp 1207 80
all 1208
imp 1209 80
imp 1210 80
all 1211
imp 1212 80
imp 1213 1166
imp 1205 1214
+ 274 851
+ 108 853
= 1216 1217
imp 1218 80
all 1219
imp 1220 80
imp 1221 80
all 1222
imp 1223 80
= 1216 1056
imp 1225 80
all 1226
imp 1227 80
imp 1228 80
all 1229
imp 1230 80
imp 1177 1231
imp 1224 1232
all 1233
+ 123 913
+ 108 915
= 1235 1236
imp 1237 80
all 1238
imp 1239 80
imp 1240 80
all 1241
imp 1242 80
+ 108 913
+ 17 915
= 1244 1245
imp 1246 80
all 1247
imp 1248 80
imp 1249 80
all 1250
imp 1251 80
= 1235 1245
imp 1253 80
all 1254
imp 1255 80
imp 1256 80
all 1257
imp 1258 80
imp 1252 1259
imp 1243 1260
all 1261
all 1262
spec 411 123 994
spec 1263 5 1264
spec 1234 108 1265
spec 1215 1 1266
imp 785 1015
imp 454 830
= 580 667
imp 1270 80
all 1271
imp 1272 80
imp 1273 80
imp 363 1274
imp 1275 80
imp 486 1276
imp 1277 80
imp 1269 1278
imp 1279 80
+ 786 238
= 261 1281
imp 1282 80
all 1283
imp 1284 80
imp 1285 80
all 1286
imp 1287 80
imp 1280 1288
all 1289
spec 602 108 994
spec 1290 123 1291
spec 1268 5 1292
mp 653 1293 994
mp 1198 1267 1294
+ 123 668
= 1296 1151
imp 1297 80
all 1298
imp 1299 80
imp 1300 80
all 1301
imp 1302 80
+ 274 791
= 1206 1304
imp 1305 80
all 1306
imp 1307 80
imp 1308 80
all 1309
imp 1310 80
+ 274 789
= 1312 1045
imp 1313 80
all 1314
imp 1315 80
imp 1316 80
all 1317
imp 1318 80
imp 1319 1213
imp 1311 1320
+ 786 851
= 1322 1217
imp 1323 80
all 1324
imp 1325 80
imp 1326 80
all 1327
imp 1328 80
= 1322 1056
imp 1330 80
all 1331
imp 1332 80
imp 1333 80
all 1334
imp 1335 80
imp 1177 1336
imp 1329 1337
all 1338
spec 1263 108 1264
spec 1339 17 1340
spec 1321 1 1341
mp 678 1342 994
+ 17 668
= 1344 671
imp 1345 80
all 1346
imp 1347 80
imp 1348 80
all 1349
imp 1350 80
+ 108 789
= 1352 1045
imp 1353 80
all 1354
imp 1355 80
imp 1356 80
all 1357
imp 1358 80
+ 108 791
= 1008 1360
imp 1361 80
all 1362
imp 1363 80
imp 1364 80
all 1365
imp 1366 80
imp 1359 1367
+ 17 851
= 1369 1217
imp 1370 80
all 1371
imp 1372 80
imp 1373 80
all 1374
imp 1375 80
imp 1177 1376
all 1377
spec 323 123 994
spec 1378 1 1379
spec 1368 17 1380
imp 745 551
= 774 123
imp 1383 80
all 1384
imp 1385 80
imp 1386 80
imp 773 1387
imp 1388 80
imp 751 1389
imp 1390 80
imp 1382 1391
imp 1392 80
= 1008 1304
imp 1394 80
all 1395
imp 1396 80
imp 1397 80
all 1398
imp 1399 80
imp 1393 1400
imp 454 768
= 580 274
imp 1403 80
all 1404
imp 1405 80
imp 1406 80
imp 363 1407
imp 1408 80
imp 486 1409
imp 1410 80
imp 1402 1411
imp 1412 80
+ 667 238
= 261 1414
imp 1415 80
all 1416
imp 1417 80
imp 1418 80
all 1419
imp 1420 80
imp 1413 1421
all 1422
spec 602 17 994
spec 1423 123 1424
spec 1401 1 1425
mp 666 1426 994
mp 1351 1381 1427
mp 1303 1343 1428
mp 1191 1295 1429
mp 1158 1184 1430
mp 650 994 994
intro 1432
intro 1433
mp 652 994 1434
intro 1435
dne 1436
= 0 123
imp 1438 80
= 2 274
imp 1440 80
all 1441
imp 1442 80
= 0 1
imp 1444 80
imp 1445 216
imp 93 1446
spec 206 0 994
spec 1447 123 1448
spec 93 123 994
mp 1443 1449 1450
refl 0
law 1452
subst 187 0 123 994 1453
mp 631 994 1454
intro 1455
mp 1439 1451 1456
mp 637 1437 1457
mp 641 994 994
intro 1459
intro 1460
mp 648 1458 1461
intro 1462
dne 1463
mp 641 1431 1464
mp 663 994 994
intro 1466
intro 1467
mp 665 994 1468
intro 1469
dne 1470
mp 637 1471 1457
mp 532 994 994
intro 1473
intro 1474
mp 661 1472 1475
intro 1476
dne 1477
mp 532 1465 1478
mp 100 994 1479
intro 1480
= 123 1
= 1 5
mp 654 994 994
intro 1484
intro 1485
mp 665 994 1486
intro 1487
dne 1488
mp 631 1489 994
refl 1
law 1491
subst 1483 1 17 1490 1492
+ 274 614
+ 123 48
= 1494 1495
imp 1496 80
all 1497
imp 1498 80
imp 1499 80
all 1500
imp 1501 80
= 108 17
imp 1502 1503
imp 1503 1502
imp 1505 80
imp 1504 1506
+ 667 614
= 1508 616
imp 1509 80
all 1510
imp 1511 80
imp 1512 80
all 1513
imp 1514 80
imp 1515 1482
imp 1482 1515
imp 1517 80
imp 1516 1518
imp 1519 80
spec 629 108 994
spec 1520 17 1521
mp 1504 994 994
intro 1523
intro 1524
mp 1507 1522 1525
intro 1526
dne 1527
+ 667 66
+ 274 67
= 1529 1530
imp 1531 80
all 1532
imp 1533 80
imp 1534 80
all 1535
imp 1536 80
subst 1537 123 0 994 994
mp 1502 1528 1538
subst 1482 17 1 1493 1539
mp 633 994 994
intro 1541
intro 1542
mp 652 994 1543
intro 1544
dne 1545
mp 631 1546 994
subst 539 108 1 1540 1547
mp 100 994 1548
intro 1549
mp 1149 1481 1550
intro 1551
dne 1552
intro 1553
mp 679 994 1554
= 1150 671
imp 1556 80
all 1557
imp 1558 80
imp 1559 80
all 1560
imp 1561 80
+ 108 670
= 669 1563
imp 1564 80
all 1565
imp 1566 80
imp 1567 80
all 1568
imp 1569 80
+ 123 791
= 1206 1571
imp 1572 80
all 1573
imp 1574 80
imp 1575 80
all 1576
imp 1577 80
imp 1166 1213
imp 1578 1579
spec 1339 5 1340
spec 1580 17 1581
= 1008 1571
imp 1583 80
all 1584
imp 1585 80
imp 1586 80
all 1587
imp 1588 80
imp 1166 1589
spec 1378 5 1379
spec 1590 108 1591
mp 1198 1592 1294
mp 1570 1582 1593
refl 5
law 1595
subst 578 5 1 994 1596
subst 1400 1 5 1597 1427
mp 1562 1594 1598
intro 1599
mp 680 1555 1600
intro 1601
intro 1602
intro 1603
gen 1604
gen 1605
gen 1606
gen 1607
gen 1608
mp 690 1148 1609
intro 1610
* 0 17
+ 123 1612
= 1613 1
= 615 1
+ 17 0
add0 17
law 1617
= 615 109
spec 49 1 994
refl 616
law 1621
subst 1619 48 0 1620 1622
subst 1615 1616 17 1618 1623
subst 1614 616 17 1624 994
= 1 1613
+ 108 0
add0 108
law 1628
= 1613 124
spec 49 5 994
refl 615
law 1632
subst 1630 614 0 1631 1633
subst 1614 1627 108 1629 1634
subst 1626 615 108 1635 1633
subst 1482 615 17 1625 1636
mp 1503 994 1637
intro 1638
gen 1639
mp 619 994 1640
intro 1641
dne 1642
mp 37 994 1643
intro 1644
gen 1645
mp 622 994 1646
intro 1647
dne 1648
intro 1649
mp 624 994 1650
+ 123 614
= 1652 616
imp 1653 80
all 1654
imp 1655 80
imp 1656 80
all 1657
imp 1658 80
+ 17 614
= 1660 616
imp 1661 80
all 1662
imp 1663 80
imp 1664 80
all 1665
imp 1666 80
spec 612 0 994
spec 1667 5 1668
subst 1659 5 1 994 1669
intro 1670
mp 625 1651 1671
intro 1672
gen 1673
gen 1674
mp 630 1611 1675
intro 1676
+ 5 1087
+ 5 67
= 1678 1679
imp 1680 80
all 1681
imp 1682 80
spec 609 0 994
* 5 0
+ 1 1685
= 1686 1686
spec 1681 0 994
refl 1686
law 1689
mp 1687 1688 1690
intro 1691
mp 1683 1684 1692
intro 1693
gen 1694
gen 1695
mp 613 1677 1696
intro 1697
imp 453 187
+ 144 1
= 1700 123
imp 1701 80
imp 463 1702
imp 1703 80
imp 1704 80
all 1705
imp 1706 80
imp 459 1707
imp 1708 80
imp 1699 1709
imp 1710 80
imp 1711 80
all 1712
= 439 274
imp 1714 80
imp 384 1715
imp 1716 80
imp 1717 80
all 1718
imp 1719 80
imp 486 1720
imp 1721 80
imp 482 1722
imp 1723 80
imp 1724 80
all 1725
imp 1726 80
spec 494 17 994
spec 1727 5 1728
+ 274 303
= 302 1730
imp 1731 80
all 1732
imp 1733 80
imp 1734 80
all 1735
imp 1736 80
spec 1735 1 994
+ 108 1087
= 1679 1739
spec 594 0 994
= 261 1
+ 144 17
= 1743 1
+ 123 1079
= 1 1745
= 1745 1
= 1745 124
refl 1739
law 1749
subst 1748 1087 0 1116 1750
subst 1747 1627 108 1629 1751
subst 1746 1739 108 1752 1750
imp 453 632
+ 238 17
= 1755 123
imp 1756 80
all 1757
imp 1758 80
imp 1759 80
imp 380 1760
imp 1761 80
imp 459 1762
imp 1763 80
imp 1754 1764
imp 1765 80
= 108 0
imp 1767 454
= 212 123
imp 1769 80
all 1770
imp 1771 80
= 143 274
imp 1773 80
imp 532 1774
imp 1775 80
imp 1776 80
all 1777
imp 1778 80
imp 1772 1779
imp 1780 80
imp 1768 1781
imp 1782 80
imp 1767 768
+ 303 5
= 1785 274
imp 1786 80
all 1787
imp 1788 80
imp 1789 80
imp 463 1790
imp 1791 80
imp 1772 1792
imp 1793 80
imp 1784 1794
imp 1795 80
imp 1796 1701
imp 1783 1797
imp 631 454
* 274 17
+ 1800 1
= 1801 667
imp 1802 80
imp 773 1803
imp 1804 80
imp 1805 80
all 1806
imp 1807 80
imp 637 1808
imp 1809 80
imp 1799 1810
imp 1811 80
imp 631 830
= 655 667
imp 1814 80
all 1815
imp 1816 80
imp 1817 80
imp 532 1818
imp 1819 80
imp 637 1820
imp 1821 80
imp 1813 1822
imp 1823 80
imp 1824 534
imp 1812 1825
all 1826
= 465 786
imp 1828 80
imp 463 1829
imp 1830 80
imp 1831 80
all 1832
imp 1833 80
imp 459 1834
imp 1835 80
imp 455 1836
imp 1837 80
= 1 667
imp 453 1839
= 553 786
imp 1841 80
all 1842
imp 1843 80
imp 1844 80
imp 384 1845
imp 1846 80
imp 459 1847
imp 1848 80
imp 1840 1849
imp 1850 80
= 439 667
imp 1851 1852
imp 1838 1853
all 1854
all 1855
spec 576 108 994
spec 1856 17 1857
spec 1827 1 1858
spec 1798 5 1859
mp 1711 1860 994
mp 1766 1861 994
subst 1744 108 1739 1753 1862
* 1 17
+ 1864 5
= 1 1743
= 1743 42
spec 1099 1 1100
refl 580
law 1869
subst 1867 67 1864 1868 1870
subst 1866 580 1865 1871 1870
+ 5 1864
= 25 42
spec 15 5 994
spec 1874 1864 1875
= 261 25
refl 1679
law 1878
subst 1877 67 1864 1868 1879
subst 1742 1873 1865 1876 1880
subst 1742 1865 580 1872 1881
subst 1742 580 1739 1863 1882
mp 1740 1741 1883
intro 1884
mp 596 1738 1885
intro 1886
mp 1737 994 1887
intro 1888
gen 1889
mp 1713 1729 1890
intro 1891
dne 1892
intro 1893
gen 1894
gen 1895
gen 1896
mp 603 1698 1897
intro 1898
imp 453 80
imp 1767 453
+ 523 1
= 1902 274
imp 1903 80
imp 532 1904
imp 1905 80
imp 1906 80
all 1907
imp 1908 80
imp 1772 1909
imp 1910 80
imp 1901 1911
imp 1912 80
imp 1796 469
imp 1913 1914
imp 1772 1915
imp 1824 537
imp 1812 1917
imp 637 1918
all 1919
imp 1852 80
imp 384 1921
imp 1922 80
imp 1851 1923
imp 1838 1924
imp 459 1925
all 1926
all 1927
spec 570 108 994
spec 1928 17 1929
spec 1920 5 1930
spec 1916 1 1931
= 0 17
imp 1933 80
= 2 108
imp 1935 80
all 1936
imp 1937 80
spec 1447 17 1448
spec 93 17 994
mp 1938 1939 1940
subst 187 0 17 994 1453
mp 453 994 1942
intro 1943
mp 1934 1941 1944
mp 459 1932 1945
mp 476 1946 994
mp 564 1947 994
mp 440 994 994
intro 1949
intro 1950
mp 442 1948 1951
intro 1952
dne 1953
mp 440 994 1954
intro 1955
mp 552 994 994
intro 1957
intro 1958
mp 563 994 1959
intro 1960
dne 1961
mp 453 1962 994
spec 3 1 994
= 464 1
= 464 1864
refl 66
law 1967
subst 1966 17 0 994 1968
subst 1965 614 0 1631 1969
subst 1129 66 0 1970 1131
subst 1122 2 1 1964 1971
subst 1122 1 108 1963 1972
mp 440 994 1973
intro 1974
mp 1900 1956 1975
intro 1976
dne 1977
intro 1978
intro 1979
gen 1980
gen 1981
gen 1982
gen 1983
mp 577 1899 1984
intro 1985
mp 473 994 994
intro 1987
intro 1988
mp 475 994 1989
intro 1990
dne 1991
mp 459 1992 994
= 165 123
imp 1994 80
all 1995
imp 1996 80
= 1078 123
imp 1998 80
imp 1997 1999
imp 2000 80
+ 303 17
= 2002 274
imp 2003 80
all 2004
imp 2005 80
imp 2006 80
imp 1997 2007
imp 2008 80
imp 522 2004
imp 2010 80
* 274 123
+ 2012 1
= 2013 667
imp 2014 80
imp 773 2015
imp 2016 80
= 108 1
= 5 17
imp 2019 80
imp 2018 2020
+ 523 5
= 2022 274
imp 2023 80
imp 641 2024
imp 2025 80
+ 2012 17
= 2027 667
imp 2028 80
imp 755 2029
imp 2030 80
+ 275 1
= 2032 667
imp 2033 80
imp 773 2034
imp 2035 80
= 123 5
imp 2037 540
imp 2038 80
imp 2036 2039
imp 2031 2040
= 497 786
imp 2042 80
all 2043
imp 2044 80
* 667 274
+ 2046 108
= 2047 786
imp 2048 80
imp 2045 2049
imp 2050 80
+ 668 1
= 2052 786
imp 2053 80
imp 835 2054
imp 2055 80
= 274 5
imp 2018 80
imp 2057 2058
imp 2059 80
imp 2056 2060
imp 2051 2061
all 2062
= 518 848
imp 2064 80
all 2065
imp 2066 80
* 786 667
+ 2068 17
= 2069 848
imp 2070 80
imp 2067 2071
imp 2072 80
+ 789 1
= 2074 848
imp 2075 80
imp 897 2076
imp 2077 80
= 667 5
imp 2079 540
imp 2080 80
imp 2078 2081
imp 2073 2082
all 2083
all 2084
= 518 910
imp 2086 80
all 2087
imp 2088 80
= 1054 910
imp 2090 80
imp 2089 2091
imp 2092 80
+ 851 1
= 2094 910
imp 2095 80
imp 959 2096
imp 2097 80
imp 2098 542
imp 2093 2099
all 2100
all 2101
all 2102
= 524 972
imp 2104 80
imp 522 2105
imp 2106 80
= 533 972
imp 2108 80
imp 532 2109
imp 2110 80
imp 2111 542
imp 2107 2112
all 2113
all 2114
all 2115
all 2116
spec 549 274 994
spec 2117 123 2118
spec 2103 108 2119
spec 2085 5 2120
spec 2063 1 2121
spec 2041 17 2122
mp 2026 2123 994
mp 2011 2124 994
mp 2019 994 994
intro 2126
intro 2127
mp 2021 2125 2128
intro 2129
dne 2130
subst 2017 5 17 2131 994
intro 2132
mp 522 994 994
mp 2003 2134 994
intro 2135
mp 2011 2133 2136
mp 528 994 2137
intro 2138
gen 2139
mp 2005 994 2140
intro 2141
dne 2142
intro 2143
mp 2006 994 994
intro 2145
intro 2146
mp 2008 994 2147
intro 2148
dne 2149
mp 2006 2144 2150
intro 2151
mp 1997 994 994
intro 2153
intro 2154
mp 2008 994 2155
intro 2156
dne 2157
mp 1997 2152 2158
intro 2159
= 5 123
imp 1767 2161
imp 1772 2009
imp 2163 80
imp 2162 2164
mp 2163 994 994
intro 2166
intro 2167
mp 2165 994 2168
intro 2169
dne 2170
mp 1772 2171 994
mp 2009 2160 2172
intro 2173
mp 466 994 994
intro 2175
intro 2176
mp 468 994 2177
intro 2178
dne 2179
mp 466 2174 2180
intro 2181
mp 463 994 994
intro 2183
intro 2184
mp 468 994 2185
intro 2186
dne 2187
mp 463 2182 2188
intro 2189
mp 469 2190 994
mp 2001 994 2191
intro 2192
gen 2193
mp 471 1993 2194
intro 2195
dne 2196
intro 2197
intro 2198
intro 2199
gen 2200
gen 2201
gen 2202
gen 2203
mp 571 1986 2204
intro 2205
= 274 189
imp 2207 80
all 2208
spec 413 123 994
= 212 420
imp 2211 80
all 2212
imp 2213 80
= 212 496
imp 2215 80
all 2216
imp 2217 80
= 497 5
imp 2219 80
all 2220
imp 2221 80
imp 2222 216
imp 2218 2223
imp 104 216
imp 486 2225
all 2226
spec 121 51 994
spec 2227 164 2228
spec 2224 123 2229
imp 93 418
spec 171 0 994
spec 2231 17 2232
mp 1938 2233 1940
mp 2214 2230 2234
intro 2134
intro 2236
mp 527 994 2237
intro 2238
dne 2239
mp 522 2235 2240
mp 637 2210 2241
= 123 17
imp 538 80
imp 2243 2244
imp 2245 80
= 497 6
imp 2247 80
all 2248
imp 2249 80
* 189 123
+ 2251 108
= 2252 667
imp 2253 80
imp 2250 2254
imp 2255 80
* 189 17
+ 2257 5
= 2258 667
imp 2259 80
imp 169 2260
imp 2261 80
= 109 274
imp 2263 80
all 2264
imp 2265 80
+ 274 1
= 2267 108
imp 2268 80
all 2269
imp 2270 80
+ 667 1
= 2272 5
imp 2273 80
all 2274
imp 2275 80
= 8 667
imp 2277 80
all 2278
imp 2279 80
= 274 1
imp 2280 2281
imp 2276 2282
spec 210 123 994
spec 2283 17 2284
= 518 164
imp 2286 80
all 2287
imp 2288 80
* 6 108
+ 2290 17
= 2291 786
+ 55 123
= 2293 786
= 8 123
imp 2295 80
all 2296
imp 2297 80
imp 2294 2298
imp 2292 2299
imp 2289 2300
= 497 420
imp 2302 80
all 2303
imp 2304 80
* 164 5
+ 2306 108
= 2307 848
* 164 1
+ 2309 274
= 2310 848
imp 2311 200
imp 2308 2312
imp 2305 2313
all 2314
+ 498 1
= 2316 496
imp 2317 80
all 2318
imp 2319 80
* 420 5
+ 2321 123
= 2322 910
+ 425 17
= 2324 910
imp 2325 200
imp 2323 2326
imp 2320 2327
all 2328
all 2329
= 504 972
= 507 972
imp 2332 200
imp 2331 2333
imp 502 2334
all 2335
all 2336
all 2337
v n11
= 504 2339
= 507 2339
imp 2341 200
imp 2340 2342
imp 502 2343
all 2344
all 2345
all 2346
all 2347
spec 516 667 994
spec 2348 1 2349
spec 2338 5 2350
spec 2330 108 2351
spec 2315 17 2352
spec 2301 123 2353
mp 169 2354 994
mp 2259 2355 994
mp 2253 2356 994
mp 2271 2285 2357
= 2316 164
imp 2359 80
all 2360
imp 2361 80
* 6 274
+ 2363 123
= 2364 786
+ 55 17
= 2366 786
imp 2367 2280
imp 2365 2368
imp 2362 2369
s 667
+ 2371 1
= 2372 420
imp 2373 80
all 2374
imp 2375 80
+ 2306 274
= 2377 848
+ 2309 108
= 2379 848
imp 2380 200
imp 2378 2381
imp 2376 2382
all 2383
s 786
+ 2385 1
= 2386 496
imp 2387 80
all 2388
imp 2389 80
+ 2321 667
= 2391 910
imp 2392 2326
imp 2390 2393
all 2394
all 2395
spec 2338 108 2350
spec 2396 5 2397
spec 2384 123 2398
spec 2370 17 2399
mp 2250 2400 994
mp 2253 2401 994
mp 2259 2402 994
mp 2266 2358 2403
mp 2243 994 2404
+ 2251 5
= 2252 2406
= 1024 42
imp 2408 2243
+ 1 274
= 2410 13
imp 2411 2057
all 2412
spec 46 108 994
spec 2413 5 2414
spec 2409 2251 2415
= 2364 1
= 786 1
= 2291 2366
refl 123
law 2420
subst 830 123 17 2404 2421
refl 2258
law 2423
subst 2419 17 123 2422 2424
= 1 2291
subst 2426 2258 667 994 2424
subst 2418 2258 2406 2425 2427
subst 2417 667 2406 2428 994
mp 2407 2416 2429
mp 538 2405 2430
intro 2431
intro 2432
mp 2259 994 994
intro 2434
intro 2435
mp 2261 994 2436
intro 2437
dne 2438
mp 2259 2433 2439
intro 2440
mp 169 994 994
intro 2442
intro 2443
mp 2261 994 2444
intro 2445
dne 2446
mp 169 2441 2447
intro 2448
= 518 5
imp 2450 80
all 2451
imp 2452 80
+ 1098 17
= 2454 786
imp 2455 80
imp 2453 2456
imp 2457 80
subst 2458 274 189 994 994
mp 2262 2449 2459
intro 2460
mp 2253 994 994
intro 2462
intro 2463
mp 2255 994 2464
intro 2465
dne 2466
mp 2253 2461 2467
intro 2468
mp 2250 994 994
intro 2470
intro 2471
mp 2255 994 2472
intro 2473
dne 2474
mp 2250 2469 2475
intro 2476
= 2316 5
imp 2478 80
all 2479
imp 2480 80
+ 1029 123
= 2482 786
imp 2483 80
imp 2481 2484
imp 2485 80
subst 2486 274 189 994 994
mp 2256 2477 2487
mp 2246 994 2488
intro 2489
gen 2490
mp 2209 2242 2491
intro 2492
dne 2493
intro 2494
intro 2495
gen 2496
gen 2497
gen 2498
gen 2499
gen 2500
gen 2501
mp 550 2206 2502
intro 2503
* 498 17
+ 2505 123
s 2506
+ 2507 1
= 2508 2506
imp 2509 80
all 2510
imp 2511 80
spec 177 504 994
* 498 5
+ 2514 108
+ 2515 1
= 2516 2506
imp 2517 80
all 2518
imp 2519 80
= 2508 2515
imp 2521 80
all 2522
imp 2523 80
* 2371 108
+ 2525 274
s 2526
+ 2527 1
* 2371 17
+ 2529 123
= 2528 2530
imp 2531 80
all 2532
imp 2533 80
+ 2530 1
= 2535 5
imp 2536 80
all 2537
imp 2538 80
= 2528 5
imp 2540 80
all 2541
imp 2542 80
imp 2539 2543
imp 2534 2544
* 2385 123
+ 2546 667
s 2547
+ 2548 1
= 2549 17
imp 2550 80
all 2551
imp 2552 80
= 2549 5
imp 2554 80
all 2555
imp 2556 80
imp 104 2557
imp 2553 2558
all 2559
s 504
spec 121 2561 994
spec 2560 507 2562
spec 2545 504 2563
+ 2505 498
+ 2565 1
= 2566 2515
imp 2567 80
all 2568
imp 2569 80
= 2508 2565
imp 2571 80
all 2572
imp 2573 80
+ 2525 2371
= 2528 2575
imp 2576 80
all 2577
imp 2578 80
+ 2575 1
= 2580 5
imp 2581 80
all 2582
imp 2583 80
imp 2584 2543
imp 2579 2585
+ 503 496
spec 2560 2587 2562
spec 2586 507 2588
+ 2505 496
+ 2590 1
= 2591 2565
imp 2592 80
all 2593
imp 2594 80
= 2508 2590
imp 2596 80
all 2597
imp 2598 80
+ 2525 498
= 2528 2600
imp 2601 80
all 2602
imp 2603 80
+ 2600 1
= 2605 5
imp 2606 80
all 2607
imp 2608 80
imp 2609 2543
imp 2604 2610
+ 503 420
spec 2560 2612 2562
spec 2611 2587 2613
= 2561 2612
= 2507 1
imp 2616 2543
spec 106 2561 994
spec 2617 2612 2618
= 1 2590
addS 503 108
law 2621
refl 2612
law 2623
subst 2620 2612 2561 2622 2624
mp 2615 2619 2625
mp 2599 2614 2626
+ 2505 1
= 2628 2505
imp 2629 80
all 2630
imp 2631 80
+ 2525 1
= 2633 2525
imp 2634 80
all 2635
imp 2636 80
+ 2525 5
= 2605 2638
imp 2639 80
all 2640
imp 2641 80
imp 2481 2642
imp 2637 2643
+ 2546 1
= 2645 2546
imp 2646 80
all 2647
imp 2648 80
+ 2546 17
+ 2650 1
+ 2546 5
= 2651 2652
imp 2653 80
all 2654
imp 2655 80
imp 104 2656
imp 2649 2657
all 2658
s 848
* 2660 274
+ 2661 1
= 2662 108
imp 2663 80
all 2664
imp 2665 80
+ 2661 17
+ 2667 1
= 2668 131
imp 2669 80
all 2670
imp 2671 80
imp 104 2672
imp 2666 2673
all 2674
all 2675
spec 140 503 994
spec 2676 503 2677
spec 2659 420 2678
spec 2644 496 2679
spec 88 503 994
mp 2632 2680 2681
mp 502 2682 994
mp 2595 2627 2683
mp 2574 2589 2684
+ 2514 1
= 2686 2515
imp 2687 80
all 2688
imp 2689 80
= 2566 2514
imp 2691 80
all 2692
imp 2693 80
= 2580 2529
imp 2695 80
all 2696
imp 2697 80
+ 2529 1
= 2699 5
imp 2700 80
all 2701
imp 2702 80
imp 2703 2584
imp 2698 2704
+ 2546 2385
+ 2706 1
= 2707 17
imp 2708 80
all 2709
imp 2710 80
= 2707 5
imp 2712 80
all 2713
imp 2714 80
imp 104 2715
imp 2711 2716
all 2717
spec 121 2587 994
spec 2718 506 2719
spec 2705 507 2720
* 498 164
+ 2722 1
= 2723 2514
imp 2724 80
all 2725
imp 2726 80
= 2566 2722
imp 2728 80
all 2729
imp 2730 80
* 2371 420
= 2580 2732
imp 2733 80
all 2734
imp 2735 80
+ 2732 1
= 2737 5
imp 2738 80
all 2739
imp 2740 80
imp 2741 2584
imp 2736 2742
* 496 6
spec 2718 2744 2719
spec 2743 506 2745
= 2587 2744
= 2565 1
imp 2748 2584
spec 106 2587 994
spec 2749 2744 2750
= 1 2722
mulS 496 5
law 2753
refl 2744
law 2755
subst 2752 2744 2587 2754 2756
mp 2747 2751 2757
mp 2731 2746 2758
= 2316 498
imp 2760 80
all 2761
imp 2762 80
= 2372 2371
imp 2764 80
all 2765
imp 2766 80
* 2371 5
= 2737 2768
imp 2769 80
all 2770
imp 2771 80
imp 2453 2772
imp 2767 2773
= 2386 2385
imp 2775 80
all 2776
imp 2777 80
* 2385 17
+ 2779 1
* 2385 5
= 2780 2781
imp 2782 80
all 2783
imp 2784 80
imp 104 2785
imp 2778 2786
all 2787
+ 2660 1
= 2789 108
imp 2790 80
all 2791
imp 2792 80
* 2660 17
+ 2794 1
= 2795 144
imp 2796 80
all 2797
imp 2798 80
imp 104 2799
imp 2793 2800
all 2801
all 2802
spec 153 496 994
spec 2803 496 2804
spec 2788 6 2805
spec 2774 1 2806
spec 88 496 994
mp 2763 2807 2808
mp 182 2809 994
mp 2727 2759 2810
mp 2694 2721 2811
= 507 507
spec 2688 17 994
refl 507
law 2815
mp 2813 2814 2816
intro 2817
mp 2690 2812 2818
mp 2570 2685 2819
mp 2524 2564 2820
= 507 504
= 2515 1
imp 2823 2539
spec 106 507 994
spec 2824 504 2825
= 1 2506
refl 504
law 2828
subst 2827 504 274 994 2829
subst 2823 274 504 2830 994
mp 2822 2826 2831
mp 2520 2821 2832
mp 2512 2513 2833
intro 2834
imp 200 80
spec 365 1 994
spec 364 5 2837
mp 2836 2838 994
mp 182 2835 2839
intro 2840
dne 2841
intro 2842
intro 2843
intro 2844
gen 2845
gen 2846
gen 2847
gen 2848
gen 2849
gen 2850
mp 517 2504 2851
intro 2852
= 439 123
imp 2854 80
imp 384 2855
imp 2856 80
imp 2857 80
all 2858
imp 2859 80
imp 2860 80
all 2861
imp 2862 80
imp 216 2863
spec 451 5 994
spec 2864 1 2865
spec 1447 1 1448
spec 93 1 994
mp 93 2867 2868
subst 187 0 1 994 1453
mp 187 994 2870
intro 2871
mp 1445 2869 2872
mp 216 2866 2873
imp 1713 80
imp 1767 187
imp 537 80
all 2877
imp 2878 80
imp 1772 2879
imp 2880 80
imp 2876 2881
imp 2882 80
imp 2883 80
all 2884
imp 2885 80
spec 2884 5 994
imp 469 1913
imp 537 1812
all 2889
imp 1923 1838
all 2891
all 2892
spec 480 108 994
spec 2893 17 2894
spec 2890 5 2895
spec 2888 1 2896
mp 443 2897 994
mp 476 2887 2898
intro 2899
mp 2886 994 2900
intro 2901
gen 2902
mp 445 994 2903
intro 2904
dne 2905
mp 2875 994 2906
intro 2907
gen 2908
mp 448 2874 2909
intro 2910
dne 2911
mp 493 994 2912
intro 2913
= 0 0
imp 187 2915
+ 1685 1
= 2917 17
imp 2918 80
imp 363 2919
imp 2920 80
imp 2921 80
all 2922
imp 2923 80
imp 216 2924
imp 2925 80
imp 2916 2926
imp 2927 80
spec 491 0 994
intro 1453
mp 2916 994 2930
imp 216 1445
spec 185 0 994
spec 2932 1 2933
mp 216 2934 994
subst 1483 1 0 994 1492
mp 1444 2935 2936
intro 2937
dne 2938
intro 2939
mp 2925 2931 2940
intro 2941
mp 2928 2929 2942
intro 2943
mp 493 994 2944
intro 2945
mp 188 2914 2946
intro 2947
dne 2948
gen 2949
gen 2950
mp 495 2853 2951
intro 2952
spec 2932 17 2933
= 212 164
imp 2955 80
all 2956
imp 2957 80
imp 182 216
imp 2958 2959
spec 2227 189 2228
spec 2960 17 2961
spec 2231 1 2232
mp 93 2963 2868
mp 418 2962 2964
mp 384 994 994
intro 2966
intro 2967
mp 442 994 2968
intro 2969
dne 2970
mp 384 2965 2971
mp 459 2954 2972
refl 17
law 2974
subst 551 17 0 994 2975
mp 1933 2973 2976
intro 2977
dne 2978
intro 2979
mp 455 994 2980
spec 470 1 994
mp 443 2982 994
intro 2983
intro 2984
mp 473 2981 2985
intro 2986
intro 2987
gen 2988
gen 2989
gen 2990
gen 2991
mp 481 2953 2992
intro 2993
spec 413 1 994
mp 216 2995 994
imp 1707 80
all 2997
imp 2998 80
imp 1720 80
all 3000
imp 3001 80
subst 578 5 189 994 1596
= 7 164
imp 3004 80
all 3005
imp 3006 80
+ 2309 5
= 3008 123
imp 3009 80
all 3010
imp 3011 80
imp 3012 80
imp 3007 3013
imp 3014 80
imp 3015 80
all 3016
spec 437 1 994
spec 436 17 3018
= 7 496
imp 3020 80
all 3021
imp 3022 80
+ 2321 1
= 3024 274
imp 3025 80
imp 3023 3026
imp 3027 80
imp 3028 80
all 3029
imp 3030 80
imp 3031 80
all 3032
imp 3033 80
= 7 498
imp 3035 80
all 3036
imp 3037 80
+ 503 1
= 3039 667
imp 3040 80
imp 3038 3041
imp 3042 80
imp 3043 80
all 3044
imp 3045 80
imp 3046 80
all 3047
imp 3048 80
spec 3047 1 994
= 165 420
imp 3051 80
all 3052
imp 3053 80
imp 3054 3010
imp 3055 80
spec 3029 5 994
mp 3054 994 994
mp 3009 3058 994
intro 3059
mp 3056 3057 3060
intro 3061
mp 3031 3050 3062
intro 3063
mp 3049 994 3064
intro 3065
gen 3066
mp 3011 994 3067
intro 3068
dne 3069
intro 3070
mp 3012 994 994
intro 3072
intro 3073
mp 3014 994 3074
intro 3075
dne 3076
mp 3012 3071 3077
intro 3078
mp 3007 994 994
intro 3080
intro 3081
mp 3014 994 3082
intro 3083
dne 3084
mp 3007 3079 3085
intro 3086
mp 3015 3087 994
mp 3034 994 3088
intro 3089
gen 3090
mp 3017 3019 3091
intro 3092
dne 3093
subst 3002 189 5 3003 3094
mp 2999 994 3095
intro 3096
gen 3097
mp 192 2996 3098
intro 3099
dne 3100
intro 3101
gen 3102
gen 3103
mp 452 2994 3104
intro 3105
= 426 164
imp 3107 80
all 3108
imp 3109 80
imp 3110 80
imp 424 3111
imp 3112 80
imp 3113 80
all 3114
imp 3115 80
imp 436 3116
all 3117
= 3008 0
imp 3119 80
all 3120
imp 3121 80
imp 3122 80
imp 3007 3123
imp 3124 80
imp 3125 80
all 3126
imp 3127 80
ind 436
+ 55 0
= 3130 0
imp 3131 80
all 3132
imp 3133 80
imp 3134 80
imp 418 3135
imp 3136 80
spec 3126 0 994
spec 418 1 994
mp 418 994 3139
* 189 0
+ 3141 0
= 3142 0
spec 3132 0 994
* 6 0
+ 3145 0
= 3146 1
mul0 189
law 3148
add0 3141
law 3150
subst 3147 3141 0 3149 3151
mp 3143 3144 3152
intro 3153
mp 3134 3140 3154
intro 3155
mp 3137 3138 3156
intro 3157
mp 3128 3129 3158
+ 506 5
= 3160 420
imp 3161 80
all 3162
imp 3163 80
imp 3164 80
imp 3023 3165
imp 3166 80
imp 3167 80
all 3168
imp 3169 80
mp 430 994 994
intro 3171
intro 3172
mp 432 994 3173
intro 3174
dne 3175
* 498 1
+ 3177 5
= 3178 496
imp 3179 80
all 3180
imp 3181 80
imp 3182 80
imp 3038 3183
imp 3184 80
imp 3185 80
all 3186
imp 3187 80
= 6 420
imp 3189 80
s 164
+ 3191 1
= 3192 496
imp 3193 80
all 3194
imp 3195 80
+ 506 164
= 3197 420
imp 3198 80
all 3199
imp 3200 80
imp 3201 80
imp 3196 3202
imp 3203 80
spec 3186 6 994
= 165 496
imp 3206 80
all 3207
imp 3208 80
= 164 1
imp 3210 80
s 420
+ 3212 1
= 3213 5
imp 3214 80
all 3215
imp 3216 80
imp 3211 3217
imp 2453 3218
spec 206 6 994
spec 3219 420 3220
mp 3209 3221 994
mp 3190 3222 994
mp 3196 994 3223
+ 425 6
= 3225 164
spec 3199 1 994
+ 503 164
= 3228 1
s 426
+ 503 17
s 3231
= 3232 189
refl 3230
law 3234
subst 3233 426 17 994 3235
addS 425 5
law 3237
subst 3229 3230 164 3236 3238
mp 3226 3227 3239
intro 3240
mp 3201 3224 3241
intro 3242
mp 3204 3205 3243
intro 3244
mp 3188 994 3245
intro 3246
+ 506 0
= 3248 420
imp 3249 80
all 3250
imp 3251 80
imp 3252 80
imp 2218 3253
imp 3254 80
spec 3186 0 994
spec 418 108 994
mp 2218 994 3257
* 420 189
+ 3259 0
= 3260 164
spec 3250 189 994
+ 2744 0
= 3263 1
+ 425 420
= 2587 1
+ 61 1
+ 61 164
= 3267 3268
= 1 496
= 1 164
refl 6
law 3272
subst 3271 6 420 994 3273
refl 420
law 3275
subst 3270 420 6 3274 3276
+ 55 6
refl 3278
law 3279
subst 3269 6 420 3277 3280
subst 3266 3225 164 3239 3281
mulS 420 1
law 3283
add0 3259
law 3285
subst 3264 3259 3265 3284 3286
subst 3264 3265 164 3282 3287
mp 3261 3262 3288
intro 3289
mp 3252 3258 3290
intro 3291
mp 3255 3256 3292
intro 3293
mp 3188 994 3294
intro 3295
mp 3190 3247 3296
intro 3297
dne 3298
mp 3188 994 3299
intro 3300
gen 3301
mp 429 3176 3302
intro 3303
dne 3304
intro 3305
mp 424 994 994
intro 3307
intro 3308
mp 432 994 3309
intro 3310
dne 3311
mp 424 3306 3312
mp 3170 994 3313
intro 3314
gen 3315
mp 435 994 3316
intro 3317
dne 3318
intro 3319
gen 3320
mp 3118 3159 3321
gen 3322
mp 438 3106 3323
intro 3324
gen 2964
mp 419 3325 3326
intro 3327
spec 194 1 994
mp 188 3329 2938
intro 3330
gen 3331
mp 414 3328 3332
intro 3333
= 1312 1571
imp 3335 80
all 3336
imp 3337 80
imp 3338 80
all 3339
+ 274 853
= 1322 3341
imp 3342 80
all 3343
imp 3344 80
imp 3345 80
all 3346
imp 3347 80
+ 848 913
+ 667 915
= 3349 3350
imp 3351 80
all 3352
imp 3353 80
imp 3354 80
all 3355
imp 3356 80
* 848 129
+ 786 3358
= 3359 3341
imp 3360 80
all 3361
imp 3362 80
spec 3355 131 994
* 786 131
+ 667 3365
* 786 25
+ 123 3367
= 3366 3368
spec 3361 25 994
= 3359 1
* 786 108
+ 667 3372
+ 3373 789
* 848 123
+ 786 3375
* 848 17
+ 3376 3377
= 3378 1
* 786 17
+ 274 3380
+ 3381 789
+ 667 1053
+ 3383 3377
= 3384 1
+ 1312 3380
+ 667 3377
+ 3387 1053
= 3388 1
+ 1571 3380
+ 1216 1053
= 3391 1
* 1 786
* 17 786
+ 3394 123
+ 3393 3395
* 848 131
+ 274 3397
= 1 3398
= 3398 1
+ 3393 3394
+ 123 3401
* 5 848
* 108 848
+ 3403 3404
+ 274 3405
= 3406 1
+ 123 3394
+ 3393 3408
+ 274 3404
+ 3403 3410
+ 3403 1
= 3411 3412
= 2267 2410
spec 15 123 994
spec 3414 3394 3415
refl 3409
law 3417
subst 3413 3408 3395 3416 3418
+ 274 3412
+ 3403 2267
= 3420 3421
+ 667 8
+ 5 2272
= 3423 3424
all 3425
spec 34 123 994
spec 3426 3393 3427
spec 3422 3394 3428
subst 3407 3409 3396 3419 3429
= 3398 2267
= 3397 1
* 786 42
* 848 367
= 3434 1
+ 791 3380
+ 851 1053
= 3437 1
+ 3393 3380
+ 3403 1053
= 3440 3412
* 1 848
= 853 3442
spec 63 786 994
spec 3443 17 3444
refl 3439
law 3446
subst 3441 3380 3394 3445 3447
+ 1 1053
= 3437 3449
spec 3443 1 3444
refl 3436
law 3452
subst 3450 791 3393 3451 3453
subst 3438 3439 3401 3448 3454
* 848 8
+ 851 853
= 3456 3457
* 910 8
+ 913 915
= 3459 3460
all 3461
spec 71 786 994
spec 3462 1 3463
spec 3458 17 3464
subst 3435 3436 3401 3455 3465
= 3397 853
+ 1 108
= 109 3468
spec 15 17 994
spec 3469 1 3470
refl 3367
law 3472
subst 3467 25 42 3471 3473
subst 3432 3433 3401 3466 3474
refl 3368
law 3476
subst 3431 3367 3401 3475 3477
subst 3400 3402 3396 3430 3478
subst 3399 3368 3396 3479 3477
+ 3393 123
+ 3481 3394
+ 3403 274
+ 3483 3404
= 3484 1
+ 3483 1
= 3486 3421
* 17 910
+ 3488 5
+ 3489 1
+ 3488 8
= 3490 3491
all 3492
spec 23 3393 994
spec 3493 123 3494
spec 3487 3394 3495
subst 3485 3409 3396 3419 3496
+ 3481 3380
+ 3483 1053
= 3499 3486
refl 3498
law 3501
subst 3500 3380 3394 3445 3502
= 3391 3449
= 1216 1
+ 123 3393
spec 3414 3393 3415
= 1216 2267
refl 1571
law 3509
subst 3508 791 3393 3451 3510
subst 3505 3506 3481 3507 3511
refl 3390
law 3513
subst 3504 1571 3481 3512 3514
subst 3392 3498 3482 3503 3515
subst 3392 3482 3396 3497 3516
subst 3392 3396 3368 3480 3517
= 3388 3449
refl 3386
law 3520
subst 3519 1312 1571 994 3521
subst 3389 3390 3368 3518 3522
* 5 786
+ 3394 274
+ 3524 3525
= 1 3388
+ 3524 274
+ 3528 3394
* 17 848
+ 3530 667
+ 3531 3404
= 3532 1
+ 274 3394
+ 3524 3534
+ 667 3404
+ 3530 3536
+ 3530 1
= 3537 3538
+ 1 667
= 2272 3540
spec 15 274 994
spec 3541 3394 3542
refl 3535
law 3544
subst 3539 3534 3525 3543 3545
+ 3531 1
+ 3530 2272
= 3547 3548
* 108 910
+ 3550 5
+ 3551 1
+ 3550 8
= 3552 3553
all 3554
spec 23 3524 994
spec 3555 274 3556
spec 3549 3394 3557
subst 3533 3535 3526 3546 3558
+ 3528 3380
+ 3531 1053
= 3561 3547
refl 3560
law 3563
subst 3562 3380 3394 3445 3564
= 3387 1
+ 274 3524
spec 3541 3524 3542
= 3387 2272
spec 3443 5 3444
refl 1312
law 3571
subst 3569 789 3524 3570 3572
subst 3566 3567 3528 3568 3573
subst 3519 1312 3528 3574 3521
subst 3389 3560 3529 3565 3575
subst 3389 3529 3526 3559 3576
subst 3527 3386 3526 3577 3521
+ 3525 3524
+ 3404 667
+ 3580 3530
= 3581 1
+ 3394 3528
+ 3404 3538
+ 3404 1
+ 3530 3585
= 3584 3586
* 123 910
+ 3588 8
+ 3588 1
+ 5 3590
= 3589 3591
all 3592
spec 34 3394 994
spec 3593 3524 3594
spec 3587 274 3595
+ 3394 3567
+ 667 3530
+ 3404 3598
= 3599 3585
refl 3597
law 3601
subst 3600 3567 3528 3568 3602
+ 3580 1
+ 3404 2272
= 3604 3605
+ 3588 5
+ 3607 1
= 3608 3589
all 3609
spec 23 3394 994
spec 3610 274 3611
spec 3606 3524 3612
subst 3582 3597 3583 3603 3613
subst 3582 3583 3526 3596 3614
+ 3525 789
+ 3580 3377
= 3617 3604
refl 3616
law 3619
subst 3618 789 3524 3570 3620
+ 1 3377
= 3384 3622
= 3383 1
= 3383 2272
refl 3381
law 3626
subst 3625 3380 3394 3445 3627
subst 3624 3534 3525 3543 3628
refl 3382
law 3630
subst 3623 3381 3525 3629 3631
subst 3385 3616 3579 3621 3632
subst 3385 3579 3526 3615 3633
subst 3385 3526 3386 3578 3634
subst 3385 3386 3368 3523 3635
= 3378 3622
refl 3374
law 3638
subst 3637 3373 3381 994 3639
subst 3379 3382 3368 3636 3640
* 108 786
+ 3642 667
+ 3524 3643
= 1 3378
+ 3643 3524
* 123 848
+ 3647 786
+ 3648 3530
= 3649 1
+ 3524 667
+ 3642 3651
+ 3647 3538
+ 3647 1
+ 3530 3654
= 3653 3655
* 274 910
+ 3657 8
+ 3657 1
+ 5 3659
= 3658 3660
all 3661
spec 34 3642 994
spec 3662 3524 3663
spec 3656 667 3664
+ 667 3524
+ 3642 3666
+ 786 3530
+ 3647 3668
= 3669 3654
+ 786 1
+ 1 786
= 3671 3672
spec 15 667 994
spec 3673 3524 3674
refl 3667
law 3676
subst 3670 3666 3651 3675 3677
+ 3648 1
+ 3647 3671
= 3679 3680
+ 3657 5
+ 3682 1
= 3683 3658
all 3684
spec 23 3642 994
spec 3685 667 3686
spec 3681 3524 3687
subst 3650 3667 3652 3678 3688
subst 3650 3652 3644 3665 3689
+ 3643 789
+ 3648 3377
= 3692 3679
refl 3691
law 3694
subst 3693 789 3524 3570 3695
= 3376 1
+ 667 3642
spec 3673 3642 3674
= 3376 3671
spec 3443 108 3444
refl 3373
law 3702
subst 3700 3372 3642 3701 3703
subst 3697 3698 3643 3699 3704
subst 3637 3373 3643 3705 3639
subst 3379 3691 3646 3696 3706
subst 3379 3646 3644 3690 3707
subst 3645 3374 3644 3708 3639
+ 3524 3642
+ 667 3710
+ 3530 3647
+ 786 3712
= 3713 1
+ 3524 3698
+ 786 3647
+ 3530 3716
= 3717 3538
refl 3715
law 3719
subst 3718 3698 3643 3699 3720
+ 786 3538
+ 3530 3671
= 3722 3723
+ 848 8
+ 848 1
+ 5 3726
= 3725 3727
all 3728
spec 34 667 994
spec 3729 3524 3730
spec 3724 3642 3731
subst 3714 3715 3644 3721 3732
= 3359 3671
= 3358 1
* 786 367
* 848 273
= 3737 1
+ 789 3372
+ 3377 3375
= 3740 1
+ 3524 3372
+ 3530 3375
= 3743 3538
refl 3742
law 3745
subst 3744 3372 3642 3701 3746
+ 1 3375
= 3740 3748
refl 3739
law 3750
subst 3749 789 3524 3570 3751
subst 3741 3742 3710 3747 3752
* 848 25
+ 3377 853
= 3754 3755
spec 3462 5 3463
spec 3756 108 3757
subst 3738 3739 3710 3753 3758
= 3358 853
spec 1025 5 1026
refl 3365
law 3762
subst 3760 131 367 3761 3763
subst 3735 3736 3710 3759 3764
refl 3366
law 3766
subst 3734 3365 3710 3765 3767
subst 3371 3711 3644 3733 3768
subst 3371 3644 3374 3709 3769
subst 3371 3374 3368 3641 3770
mp 3369 3370 3771
intro 3772
mp 3363 3364 3773
intro 3774
mp 3357 994 3775
intro 3776
gen 3777
mp 3337 994 3778
intro 3779
dne 3780
mp 3348 994 3781
intro 3782
gen 3783
mp 3340 994 3784
intro 3785
dne 3786
mp 1578 994 3787
intro 3788
gen 3789
mp 291 994 3790
intro 3791
dne 3792
mp 1570 994 3793
intro 3794
gen 3795
mp 294 994 3796
intro 3797
dne 3798
intro 3799
intro 3800
gen 3801
gen 3802
gen 3803
gen 3804
mp 412 3334 3805
intro 3806
= 8 108
imp 3808 80
all 3809
imp 3810 80
imp 3811 539
imp 117 3812
spec 210 5 994
spec 3813 1 3814
+ 5 123
= 518 3816
imp 3817 80
all 3818
imp 3819 80
imp 3820 117
imp 406 3821
+ 5 274
= 165 3823
imp 3824 80
all 3825
imp 3826 80
imp 3827 104
imp 1158 3828
all 3829
spec 375 17 994
spec 3830 5 3831
spec 3822 1 3832
mp 311 3833 994
= 109 367
imp 3835 80
all 3836
imp 3837 80
= 518 123
imp 3839 80
all 3840
imp 3841 80
= 124 5
imp 3843 80
all 3844
imp 3845 80
imp 3846 2453
imp 3842 3847
= 497 17
imp 3849 80
all 3850
imp 3851 80
imp 104 2222
imp 3852 3853
all 3854
spec 121 6 994
spec 3855 17 3856
spec 3848 42 3857
mp 380 3858 994
spec 3836 1 994
mp 1874 3860 3471
intro 3861
mp 3838 3859 3862
mp 371 3834 3863
mp 104 3815 3864
= 7 277
imp 3866 80
all 3867
imp 3868 80
= 165 3816
imp 3870 80
all 3871
imp 3872 80
imp 3873 104
imp 399 3874
spec 3830 1 3831
spec 3875 5 3876
+ 17 275
+ 123 278
= 3878 3879
imp 3880 80
all 3881
imp 3882 80
imp 3883 80
all 3884
imp 3885 80
imp 406 3886
= 1344 1563
imp 3888 80
all 3889
imp 3890 80
imp 3891 80
all 3892
imp 3893 80
imp 1158 3894
all 3895
spec 323 17 994
spec 3896 5 3897
spec 3887 1 3898
mp 311 3899 994
mp 320 3877 3900
= 109 277
imp 3902 80
all 3903
imp 3904 80
imp 3846 182
imp 1997 3906
+ 5 17
= 518 17
imp 3909 80
all 3910
imp 3911 80
imp 104 2453
imp 3912 3913
all 3914
spec 121 189 994
spec 3915 17 3916
spec 3907 3908 3917
mp 384 3918 994
= 18 3908
spec 3903 5 994
spec 3469 5 3470
mp 3920 3921 3922
intro 3923
mp 3905 3919 3924
mp 3869 3901 3925
mp 200 3865 3926
intro 3927
intro 3928
intro 3929
gen 3930
gen 3931
gen 3932
mp 390 3807 3933
intro 3934
= 165 17
imp 3936 80
all 3937
imp 3938 80
spec 177 5 994
+ 367 1
= 3941 17
imp 3942 80
all 3943
imp 3944 80
= 518 273
imp 3946 80
all 3947
imp 3948 80
+ 273 1
= 3950 5
imp 3951 80
all 3952
imp 3953 80
imp 3954 2453
imp 3949 3955
spec 3855 42 3856
spec 3956 5 3957
mp 371 3958 994
imp 182 3954
imp 399 3960
+ 17 274
+ 3962 1
= 3963 5
imp 3964 80
all 3965
imp 3966 80
imp 182 3967
imp 1158 3968
all 3969
spec 358 17 994
spec 3970 1 3971
spec 3961 5 3972
mp 320 3973 3900
imp 117 80
imp 3975 384
spec 365 5 994
spec 3976 1 3977
mp 196 3978 994
mp 363 3974 3979
mp 3945 3959 3980
mp 3939 3940 3981
intro 3982
dne 3983
intro 3984
intro 3985
gen 3986
gen 3987
gen 3988
mp 376 3935 3989
intro 3990
imp 1483 80
spec 206 1 994
spec 205 5 3993
imp 3975 3811
spec 202 5 994
spec 3995 1 3996
mp 196 3997 994
mp 200 3994 3998
imp 539 117
spec 106 5 994
spec 4000 1 4001
subst 1483 1 5 994 1492
mp 100 4002 4003
mp 104 994 4004
intro 4005
mp 3992 3999 4006
intro 4007
gen 4008
gen 4009
mp 366 3991 4010
intro 4011
= 25 164
imp 4013 80
all 4014
imp 4015 80
= 109 420
imp 4017 80
all 4018
imp 4019 80
imp 2453 117
imp 4020 4021
= 124 17
imp 4023 80
all 4024
imp 4025 80
imp 104 3846
imp 4026 4027
all 4028
spec 121 5 994
spec 4029 6 4030
spec 4022 1 4031
spec 98 5 994
mp 4016 4032 4033
mp 182 4034 994
+ 108 123
+ 4036 1
= 4037 17
imp 4038 80
all 4039
imp 4040 80
= 155 17
imp 4042 80
all 4043
imp 4044 80
= 4037 131
imp 4046 80
all 4047
imp 4048 80
+ 123 274
+ 4050 1
= 4051 129
imp 4052 80
all 4053
imp 4054 80
= 130 5
imp 4056 80
all 4057
imp 4058 80
= 4051 5
imp 4060 80
all 4061
imp 4062 80
imp 4059 4063
imp 4055 4064
+ 274 667
+ 4066 1
= 4067 17
imp 4068 80
all 4069
imp 4070 80
= 4067 5
imp 4072 80
all 4073
imp 4074 80
imp 104 4075
imp 4071 4076
all 4077
spec 121 277 994
spec 4078 25 4079
spec 4065 5 4080
= 109 108
imp 4082 80
all 4083
imp 4084 80
= 124 123
imp 4086 80
all 4087
imp 4088 80
= 2267 5
imp 4090 80
all 4091
imp 4092 80
+ 123 5
= 4051 4094
imp 4095 80
all 4096
imp 4097 80
imp 4093 4098
imp 4089 4099
= 2267 274
imp 4101 80
all 4102
imp 4103 80
+ 274 17
+ 4105 1
+ 274 5
= 4106 4107
imp 4108 80
all 4109
imp 4110 80
imp 104 4111
imp 4104 4112
all 4113
= 2272 108
imp 4115 80
all 4116
imp 4117 80
+ 667 17
+ 4119 1
= 4120 131
imp 4121 80
all 4122
imp 4123 80
imp 104 4124
imp 4118 4125
all 4126
all 4127
spec 140 17 994
spec 4128 17 4129
spec 4114 108 4130
spec 4100 1 4131
spec 88 17 994
mp 4085 4132 4133
= 303 5
imp 4135 80
all 4136
imp 4137 80
= 278 5
imp 4139 80
all 4140
imp 4141 80
imp 188 4093
imp 4142 4143
spec 230 108 994
spec 4144 1 4145
+ 129 278
= 287 4147
imp 4148 80
all 4149
imp 4150 80
imp 4151 80
all 4152
imp 4153 80
imp 4154 4138
imp 4138 4154
imp 4156 80
imp 4155 4157
+ 4105 670
= 669 4159
imp 4160 80
all 4161
imp 4162 80
imp 4163 80
all 4164
imp 4165 80
imp 4166 4142
imp 4142 4166
imp 4168 80
imp 4167 4169
imp 4170 80
+ 333 791
= 1352 4172
imp 4173 80
all 4174
imp 4175 80
imp 4176 80
all 4177
imp 4178 80
= 670 5
imp 4180 80
all 4181
imp 4182 80
imp 4179 4183
imp 4183 4179
imp 4185 80
imp 4184 4186
imp 4187 80
all 4188
spec 348 108 994
spec 4189 17 4190
spec 4171 1 4191
mp 4155 994 994
intro 4193
intro 4194
mp 4158 4192 4195
intro 4196
dne 4197
= 1 131
refl 25
law 4200
subst 4199 25 5 994 4201
subst 1191 5 25 4202 994
mp 4154 4198 4203
mp 4138 4146 4204
mp 188 4205 994
mp 3846 4134 4206
mp 4049 4081 4207
= 131 1
imp 4209 4059
spec 106 25 994
spec 4210 5 4211
mp 101 4212 994
mp 4045 4208 4213
intro 4214
imp 2222 2058
spec 185 17 994
spec 4216 5 4217
mp 3912 4218 994
= 1627 1
= 1627 109
refl 1616
law 4222
subst 4221 0 1 2936 4223
subst 4220 25 5 994 4224
= 1 1627
subst 4226 1616 17 1618 4223
subst 2018 1616 5 4225 4227
mp 37 4219 4228
intro 4229
mp 188 4215 4230
mp 4041 994 4231
intro 4232
gen 4233
mp 103 4035 4234
intro 4235
dne 4236
intro 4237
intro 4238
gen 4239
gen 4240
gen 4241
mp 359 4012 4242
intro 4243
+ 0 303
= 312 4245
imp 4246 80
all 4247
imp 4248 80
imp 4249 80
all 4250
imp 4251 80
+ 0 278
= 3878 4253
imp 4254 80
all 4255
imp 4256 80
imp 4257 80
all 4258
imp 4259 80
imp 4260 4138
spec 271 17 994
spec 4261 1 4262
+ 333 301
+ 1627 303
= 4264 4265
imp 4266 80
all 4267
imp 4268 80
imp 4269 80
all 4270
imp 4271 80
+ 277 275
+ 1616 278
= 4273 4274
imp 4275 80
all 4276
imp 4277 80
imp 4278 80
all 4279
imp 4280 80
= 391 4253
imp 4282 80
all 4283
imp 4284 80
imp 4285 80
all 4286
imp 4287 80
imp 4281 4288
+ 273 668
+ 277 670
= 4290 4291
imp 4292 80
all 4293
imp 4294 80
imp 4295 80
all 4296
imp 4297 80
= 1296 1563
imp 4299 80
all 4300
imp 4301 80
imp 4302 80
all 4303
imp 4304 80
imp 4298 4305
all 4306
+ 273 789
+ 277 791
= 4308 4309
imp 4310 80
all 4311
imp 4312 80
imp 4313 80
all 4314
imp 4315 80
= 1159 1360
imp 4317 80
all 4318
imp 4319 80
imp 4320 80
all 4321
imp 4322 80
imp 4316 4323
all 4324
all 4325
spec 299 17 994
spec 4326 1 4327
spec 4307 0 4328
spec 4289 5 4329
+ 123 108
+ 4331 275
= 4332 392
imp 4333 80
all 4334
imp 4335 80
imp 4336 80
all 4337
imp 4338 80
+ 5 0
= 1 1616
add0 5
law 4342
refl 4340
law 4344
subst 4341 4340 5 4343 4345
refl 8
law 4347
spec 3887 8 3898
mp 341 4349 994
subst 3886 8 8 4348 4350
subst 4339 5 4340 4346 4351
mp 4272 4330 4352
mp 4252 4263 4353
intro 4354
mp 342 994 4355
= 4264 313
imp 4357 80
all 4358
imp 4359 80
imp 4360 80
all 4361
imp 4362 80
+ 4331 278
= 3878 4364
imp 4365 80
all 4366
imp 4367 80
imp 4368 80
all 4369
imp 4370 80
imp 4339 4371
spec 3896 8 3897
spec 4372 5 4373
+ 123 0
+ 4375 278
= 3878 4376
imp 4377 80
all 4378
imp 4379 80
imp 4380 80
all 4381
imp 4382 80
imp 4288 4281
imp 4305 4298
all 4385
imp 4323 4316
all 4387
all 4388
spec 328 17 994
spec 4389 1 4390
spec 4386 0 4391
spec 4384 5 4392
imp 4138 4260
spec 331 17 994
spec 4394 1 4395
mp 250 4396 994
mp 4252 4393 4397
subst 4383 8 8 4348 4398
subst 4339 4340 5 4343 4399
mp 4363 4374 4400
intro 4401
mp 343 4356 4402
intro 4403
gen 4404
gen 4405
gen 4406
mp 349 4244 4407
intro 4408
= 302 4245
imp 4410 80
all 4411
imp 4412 80
imp 4413 80
all 4414
imp 4415 80
+ 17 1079
= 4417 262
imp 4418 80
all 4419
imp 4420 80
spec 4414 0 994
+ 0 67
= 1678 4423
spec 4419 1 994
= 4417 1
= 144 1
+ 0 144
= 1 4428
= 4428 1
+ 0 1864
spec 3 1864 994
= 4428 2
refl 4423
law 4434
subst 4433 67 1864 1868 4435
subst 4430 4431 1864 4432 4436
subst 4429 4423 1864 4437 4435
subst 4427 1864 4423 4438 1868
= 1 144
refl 67
law 4441
subst 4440 67 5 994 4442
subst 539 67 4423 4439 4443
= 4417 25
refl 1678
law 4446
subst 4445 1087 0 1116 4447
subst 4426 4340 5 4343 4448
subst 4426 5 4423 4444 4449
mp 4424 4425 4450
intro 4451
mp 4421 4422 4452
intro 4453
mp 4416 994 4454
intro 4455
gen 4456
mp 226 994 4457
intro 4458
dne 4459
intro 4460
gen 4461
gen 4462
mp 332 4409 4463
intro 4464
+ 108 274
+ 4466 668
+ 4036 670
= 4467 4468
imp 4469 80
all 4470
imp 4471 80
imp 4472 80
all 4473
imp 4474 80
+ 123 667
+ 4476 789
+ 4050 791
= 4477 4478
imp 4479 80
all 4480
imp 4481 80
imp 4482 80
all 4483
imp 4484 80
* 667 17
+ 4466 4486
= 4487 4468
imp 4488 80
all 4489
imp 4490 80
spec 4483 5 994
spec 4489 1 994
= 4487 1
+ 17 287
+ 274 4486
+ 108 4496
= 4497 1
+ 17 288
+ 108 1296
= 4500 1
+ 1029 277
+ 4036 668
= 1 4503
= 4503 1
+ 277 1029
* 5 667
+ 4036 4507
= 4508 1
+ 1029 108
+ 17 4510
+ 4507 1
+ 108 4512
+ 4507 109
= 4513 4514
+ 123 8
+ 5 124
= 4516 4517
all 4518
spec 34 17 994
spec 4519 1029 4520
spec 4515 108 4521
+ 108 1029
+ 17 4523
+ 123 4507
+ 108 4525
= 4526 109
spec 1025 1029 1026
refl 4524
law 4529
subst 4527 4523 4510 4528 4530
+ 108 124
= 4037 4532
+ 4094 1
= 4534 4516
all 4535
spec 23 17 994
spec 4536 108 4537
spec 4533 1029 4538
subst 4509 4524 4511 4531 4539
subst 4509 4511 4502 4522 4540
= 4503 4037
* 1 667
= 670 4543
spec 63 274 994
spec 4544 1 4545
refl 279
law 4547
subst 4542 278 1029 4546 4548
subst 4505 4506 4502 4541 4549
subst 4504 279 4502 4550 4548
= 4500 109
= 1296 1
= 1296 124
refl 288
law 4555
subst 4554 278 1029 4546 4556
subst 4553 4523 4510 4528 4557
refl 4499
law 4559
subst 4552 288 4510 4558 4560
subst 4501 4511 4502 4522 4561
subst 4501 4502 279 4551 4562
= 4497 109
refl 4495
law 4565
subst 4564 287 288 994 4566
subst 4498 4499 279 4563 4567
* 5 274
+ 4569 273
= 1 4497
+ 4569 123
+ 17 4572
* 17 667
+ 4574 1
+ 108 4575
+ 4574 109
= 4576 4577
spec 4519 4569 4520
spec 4578 123 4579
= 4496 1
+ 123 4569
spec 3414 4569 3415
= 4496 2267
spec 4544 5 4545
refl 287
law 4586
subst 4584 275 4569 4585 4587
subst 4581 4582 4572 4583 4588
subst 4564 287 4572 4589 4566
subst 4498 4573 4570 4580 4590
subst 4571 4495 4570 4591 4566
+ 273 4569
+ 4466 4574
= 4594 1
+ 17 4582
+ 274 4574
+ 108 4597
= 4598 109
refl 4596
law 4600
subst 4599 4582 4572 4583 4601
+ 4466 1
+ 108 2267
= 4603 4604
spec 4536 123 4537
spec 4605 4569 4606
subst 4595 4596 4573 4602 4607
subst 4595 4573 4570 4580 4608
= 4487 4603
refl 276
law 4611
subst 4610 275 4569 4585 4612
subst 4494 4593 4570 4609 4613
subst 4494 4570 4495 4592 4614
subst 4494 4495 279 4568 4615
mp 280 4493 4616
intro 4617
mp 4491 4492 4618
intro 4619
mp 4485 994 4620
intro 4621
gen 4622
mp 291 994 4623
intro 4624
dne 4625
mp 4475 994 4626
intro 4627
gen 4628
mp 294 994 4629
intro 4630
dne 4631
intro 4632
gen 4633
gen 4634
gen 4635
gen 4636
mp 329 4465 4637
intro 4638
= 391 3879
imp 4640 80
all 4641
imp 4642 80
imp 4643 80
all 4644
imp 4645 80
= 1296 705
imp 4647 80
all 4648
imp 4649 80
imp 4650 80
all 4651
imp 4652 80
spec 4651 1 994
= 304 302
spec 4641 5 994
+ 123 1800
= 1 4657
refl 302
law 4659
subst 4658 302 304 994 4660
mp 4655 4656 4661
intro 4662
mp 4643 4654 4663
intro 4664
mp 4653 994 4665
intro 4666
gen 4667
mp 307 994 4668
intro 4669
dne 4670
mp 4646 994 4671
intro 4672
gen 4673
mp 310 994 4674
intro 4675
dne 4676
intro 4677
gen 4678
gen 4679
gen 4680
mp 324 4639 4681
intro 4682
= 4496 671
imp 4684 80
all 4685
imp 4686 80
spec 1309 5 994
spec 4685 1 994
= 4495 4499
+ 1 4496
+ 1 1296
= 4691 4692
= 4496 1296
imp 4693 4694
+ 1 3373
= 4696 13
= 3373 5
imp 4697 4698
all 4699
spec 46 287 994
spec 4700 288 4701
spec 4695 17 4702
= 1 4500
subst 4704 4499 4502 4562 4560
subst 4505 4502 4499 4705 4550
subst 4494 279 4499 4706 994
= 1 4487
subst 4708 276 4570 4614 4612
subst 4498 4570 276 4709 4591
subst 4498 276 4499 4707 4710
mp 4690 4703 4711
mp 289 4689 4712
intro 4713
mp 4687 4688 4714
intro 4715
mp 1311 994 4716
intro 4717
gen 4718
mp 282 994 4719
intro 4720
dne 4721
mp 678 994 4722
intro 4723
gen 4724
mp 285 994 4725
intro 4726
dne 4727
intro 4728
gen 4729
gen 4730
gen 4731
gen 4732
mp 300 4683 4733
intro 4734
= 303 108
imp 4736 80
all 4737
imp 4738 80
= 303 729
imp 4740 80
all 4741
imp 4742 80
= 303 142
imp 4744 80
all 4745
imp 4746 80
= 278 4094
imp 4748 80
all 4749
imp 4750 80
= 278 123
imp 4752 80
all 4753
imp 4754 80
imp 4751 4755
imp 4142 4756
= 670 18
imp 4758 80
all 4759
imp 4760 80
= 670 17
imp 4762 80
all 4763
imp 4764 80
imp 4761 4765
imp 4183 4766
all 4767
spec 259 108 994
spec 4768 17 4769
spec 4757 144 4770
= 144 144
spec 4745 5 994
refl 144
law 4774
mp 4772 4773 4775
intro 4776
mp 4747 4771 4777
= 238 261
spec 4741 1 994
= 301 1
= 1 729
refl 261
law 4783
subst 4782 261 262 994 4784
+ 0 301
= 1 4786
= 4786 1
+ 0 1098
spec 3 1098 994
= 4786 2
* 1 123
= 303 4792
spec 63 108 994
spec 4793 1 4794
refl 262
law 4796
subst 4791 238 1098 4795 4797
subst 4788 4789 1098 4790 4798
subst 4787 262 1098 4799 4797
subst 4781 1098 262 4800 4795
subst 4781 262 261 4785 4801
mp 4779 4780 4802
intro 4803
mp 4743 4778 4804
mp 4739 994 4805
intro 4806
gen 4807
mp 265 994 4808
intro 4809
dne 4810
mp 242 994 4811
intro 4812
gen 4813
mp 268 994 4814
intro 4815
dne 4816
intro 4817
gen 4818
gen 4819
mp 272 4735 4820
intro 4821
= 238 3908
imp 4823 80
all 4824
imp 4825 80
= 303 17
imp 4827 80
all 4828
imp 4829 80
= 303 18
imp 4831 80
all 4832
imp 4833 80
imp 4834 4138
imp 4830 4835
= 278 17
imp 4837 80
all 4838
imp 4839 80
= 278 18
imp 4841 80
all 4842
imp 4843 80
imp 4844 4142
imp 4840 4845
all 4846
spec 254 17 994
spec 4847 1 4848
spec 4836 5 4849
mp 250 4850 994
spec 1874 1 1875
subst 4138 8 13 4852 994
mp 4826 4851 4853
intro 4854
intro 4855
gen 4856
gen 4857
gen 4858
mp 260 4822 4859
intro 4860
= 303 333
imp 4862 80
all 4863
= 278 108
imp 4865 80
all 4866
imp 4867 80
+ 4331 1
= 4869 123
imp 4870 80
all 4871
imp 4872 80
spec 83 123 994
subst 4183 0 17 2976 4874
intro 4875
= 109 0
imp 4877 80
all 4878
imp 4879 80
spec 236 17 994
+ 0 123
= 4037 4882
imp 4883 80
all 4884
imp 4885 80
+ 0 5
= 4534 4887
imp 4888 80
all 4889
imp 4890 80
= 124 0
imp 4892 80
all 4893
imp 4894 80
imp 4891 4895
+ 4107 1
= 4897 18
imp 4898 80
all 4899
imp 4900 80
= 2267 17
imp 4902 80
all 4903
imp 4904 80
imp 4901 4905
all 4906
spec 162 17 994
spec 4907 0 4908
spec 4896 108 4909
= 4869 4882
imp 4911 80
all 4912
imp 4913 80
= 4037 4331
imp 4915 80
all 4916
imp 4917 80
+ 274 123
= 4051 4919
imp 4920 80
all 4921
imp 4922 80
+ 4919 1
= 4924 5
imp 4925 80
all 4926
imp 4927 80
imp 4928 4063
imp 4923 4929
+ 0 108
spec 4078 333 4079
spec 4930 4931 4932
= 277 333
= 4036 1
imp 4935 4063
spec 106 277 994
spec 4936 333 4937
= 1 4331
spec 1025 17 1026
refl 333
law 4941
subst 4939 333 277 4940 4942
mp 4934 4938 4943
mp 4918 4933 4944
= 124 4882
imp 4946 80
all 4947
imp 4948 80
= 4924 274
imp 4950 80
all 4951
imp 4952 80
imp 4093 4928
imp 4953 4954
+ 667 274
+ 4956 1
= 4957 17
imp 4958 80
all 4959
imp 4960 80
= 4957 5
imp 4962 80
all 4963
imp 4964 80
imp 104 4965
imp 4961 4966
all 4967
spec 121 333 994
spec 4968 108 4969
spec 4955 4931 4970
mp 4873 4971 994
= 108 4931
imp 1482 4093
spec 106 108 994
spec 4974 4931 4975
= 1 4882
spec 3 108 994
refl 4931
law 4979
subst 4977 4931 108 4978 4980
mp 4973 4976 4981
mp 4949 4972 4982
mp 4914 4945 4983
mp 4886 4910 4984
mp 4880 4881 4985
mp 453 4876 4986
intro 4987
= 2032 123
imp 4989 80
all 4990
imp 4991 80
= 4869 275
imp 4993 80
all 4994
imp 4995 80
= 4924 4486
imp 4997 80
all 4998
imp 4999 80
+ 4486 1
= 5001 5
imp 5002 80
all 5003
imp 5004 80
imp 5005 4928
imp 5000 5006
spec 4968 303 4969
spec 5007 108 5008
= 333 303
= 4331 1
imp 5011 4928
spec 106 333 994
spec 5012 303 5013
= 1 275
refl 303
law 5016
subst 5015 303 333 994 5017
mp 5010 5014 5018
mp 4996 5009 5019
= 1801 123
imp 5021 80
all 5022
imp 5023 80
= 2032 1800
imp 5025 80
all 5026
imp 5027 80
* 667 108
= 5001 5029
imp 5030 80
all 5031
imp 5032 80
+ 5029 1
= 5034 5
imp 5035 80
all 5036
imp 5037 80
imp 5038 5005
imp 5033 5039
+ 3372 1
= 5041 17
imp 5042 80
all 5043
imp 5044 80
= 5041 5
imp 5046 80
all 5047
imp 5048 80
imp 104 5049
imp 5045 5050
all 5051
spec 121 303 994
spec 5052 301 5053
spec 5040 108 5054
= 2272 667
imp 5056 80
all 5057
imp 5058 80
= 5001 668
imp 5060 80
all 5061
imp 5062 80
imp 104 5063
imp 5059 5064
= 3671 786
imp 5066 80
all 5067
imp 5068 80
+ 3380 1
= 5070 789
imp 5071 80
all 5072
imp 5073 80
imp 104 5074
imp 5069 5075
all 5076
= 3726 108
imp 5078 80
all 5079
imp 5080 80
+ 3377 1
= 5082 144
imp 5083 80
all 5084
imp 5085 80
imp 104 5086
imp 5081 5087
all 5088
all 5089
spec 153 123 994
spec 5090 123 5091
spec 5077 1 5092
spec 5065 5 5093
spec 88 123 994
mp 4104 5094 5095
mp 200 5096 3998
mp 5028 5055 5097
= 301 108
= 1800 1
imp 5100 5038
spec 106 301 994
spec 5101 108 5102
mp 5099 5103 994
mp 5024 5098 5104
mp 4992 5020 5105
mp 4873 4988 5106
mp 4868 994 5107
intro 5108
= 670 123
imp 5110 80
all 5111
imp 5112 80
spec 5111 1 994
= 3879 4331
+ 1 668
= 5116 1024
= 668 123
imp 5117 5118
+ 1 3380
= 5120 13
= 3380 5
imp 5121 5122
all 5123
spec 46 278 994
spec 5124 108 5125
spec 5119 123 5126
= 669 1
+ 1800 278
+ 5029 668
= 5130 1
* 274 25
* 667 131
= 5133 1
= 5133 670
refl 5132
law 5136
subst 5135 25 5 994 5137
subst 5134 275 4331 994 5138
= 1 5133
* 667 109
+ 5029 670
= 5141 5142
* 786 8
+ 789 791
= 5144 5145
all 5146
spec 71 274 994
spec 5147 17 5148
spec 5143 1 5149
subst 5140 5132 5129 5150 5137
subst 5131 5132 4331 5139 5151
= 669 5116
= 1 5029
refl 1800
law 5155
subst 5154 1800 123 994 5156
refl 3879
law 5158
subst 5153 123 1800 5157 5159
subst 5128 5129 4331 5152 5160
mp 5115 5127 5161
mp 4865 5114 5162
intro 5163
mp 5113 994 5164
intro 5165
gen 5166
mp 103 994 5167
intro 5168
dne 5169
mp 4868 994 5170
intro 5171
mp 196 5109 5172
intro 5173
dne 5174
mp 4868 994 5175
intro 5176
gen 5177
mp 4864 994 5178
intro 5179
dne 5180
mp 4830 994 5181
intro 5182
gen 5183
mp 241 994 5184
intro 5185
dne 5186
intro 5187
intro 5188
gen 5189
gen 5190
gen 5191
mp 255 4861 5192
intro 5193
spec 210 1 994
spec 209 0 5195
mp 235 5196 994
mp 93 5197 2868
intro 5198
gen 5199
mp 237 5194 5200
intro 5201
= 1700 17
imp 5203 80
all 5204
imp 5205 80
= 109 144
imp 5207 80
all 5208
imp 5209 80
= 124 142
imp 5211 80
all 5212
imp 5213 80
= 143 5
imp 5215 80
all 5216
imp 5217 80
imp 5218 3846
imp 5214 5219
imp 104 4093
imp 4905 5221
all 5222
spec 121 17 994
spec 5223 67 5224
spec 5220 5 5225
= 124 301
imp 5227 80
all 5228
imp 5229 80
imp 216 5230
spec 222 17 994
spec 5231 1 5232
mp 216 5233 2873
mp 5210 5226 5234
imp 4427 5218
spec 106 67 994
spec 5236 5 5237
mp 224 5238 994
mp 5206 5235 5239
intro 5240
= 144 238
subst 5242 1 0 994 4442
subst 4427 1087 0 1116 5243
subst 539 67 0 5244 4443
mp 454 994 5245
intro 5246
mp 188 5241 5247
mp 113 994 5248
intro 5249
gen 5250
mp 226 994 5251
intro 5252
dne 5253
intro 5254
intro 5255
gen 5256
gen 5257
mp 231 5202 5258
intro 5259
* 17 51
+ 5261 1
= 5262 66
imp 5263 80
all 5264
imp 5265 80
= 25 5261
imp 5267 80
all 5268
imp 5269 80
* 108 51
= 109 5271
imp 5272 80
all 5273
imp 5274 80
+ 5271 1
= 5276 5
imp 5277 80
all 5278
imp 5279 80
imp 5280 117
imp 5275 5281
* 5 51
spec 4029 5283 4030
spec 5282 56 5284
= 5 5283
spec 4000 5283 4001
= 1 5261
spec 53 5 994
refl 5283
law 5290
subst 5288 5283 5 5289 5291
mp 5286 5287 5292
mp 5270 5285 5293
= 25 17
imp 5295 80
all 5296
imp 5297 80
= 5276 144
imp 5299 80
all 5300
imp 5301 80
imp 216 5302
imp 4085 5303
= 143 301
imp 5305 80
all 5306
imp 5307 80
imp 104 5308
imp 4089 5309
all 5310
= 1801 144
imp 5312 80
all 5313
imp 5314 80
imp 104 5315
imp 2271 5316
all 5317
all 5318
spec 153 5 994
spec 5319 5 5320
spec 5311 51 5321
spec 5304 1 5322
spec 88 5 994
mp 5298 5323 5324
mp 216 5325 994
mp 5266 5294 5326
intro 5327
gen 5328
gen 5329
mp 223 5260 5330
intro 5331
spec 3855 1 3856
spec 3914 5 5333
imp 540 2453
imp 117 5335
spec 206 5 994
spec 5336 1 5337
mp 104 5338 994
mp 183 5339 994
mp 182 5334 5340
mp 200 5341 994
mp 3939 3940 5342
intro 5343
dne 5344
intro 5345
intro 5346
gen 5347
gen 5348
mp 211 5332 5349
intro 5350
mp 188 3329 994
= 497 108
imp 5353 80
all 5354
imp 5355 80
spec 5354 1 994
+ 496 5
= 5358 1
= 1 129
refl 131
law 5361
subst 5360 131 17 994 5362
subst 551 17 131 5363 2975
= 5358 124
+ 51 3468
+ 108 189
+ 123 6
= 1 5368
= 5368 1
+ 108 212
+ 51 5
+ 123 5372
= 5373 1
+ 51 109
+ 51 4094
= 5376 212
spec 1025 1 1026
refl 5375
law 5379
subst 5377 109 3468 5378 5380
+ 123 212
+ 51 124
= 5382 5383
+ 274 8
+ 5 2267
= 5385 5386
all 5387
spec 34 108 994
spec 5388 51 5389
spec 5384 1 5390
subst 5374 5375 5366 5381 5391
= 5368 124
= 6 1
+ 1 51
spec 15 1 994
spec 14 51 5396
+ 5 51
= 1 5398
= 5398 1
+ 1 0
s 5401
s 4340
= 5403 189
add0 1
law 5405
refl 5402
law 5407
subst 5404 5401 1 5406 5408
addS 1 0
law 5410
subst 5400 5402 189 5409 5411
refl 5395
law 5413
subst 5399 5395 189 5412 5414
subst 5394 5395 212 5397 5415
refl 5367
law 5417
subst 5393 189 212 5416 5418
subst 5370 5371 5366 5392 5419
subst 5369 5367 5366 5420 5418
+ 51 108
+ 5422 1
+ 51 123
+ 5424 5
= 5425 1
+ 5424 1
= 5427 5383
+ 5372 1
+ 51 8
= 5429 5430
all 5431
spec 23 51 994
spec 5432 108 5433
spec 5428 1 5434
subst 5426 5375 5366 5381 5435
= 5358 13
= 496 1
+ 108 51
spec 1025 51 1026
+ 123 51
= 1 5441
= 5441 1
s 1627
s 4375
= 5445 189
refl 5444
law 5447
subst 5446 1627 108 1629 5448
addS 108 0
law 5450
subst 5443 5444 420 5449 5451
refl 5439
law 5453
subst 5442 5439 420 5452 5454
subst 5438 5439 5422 5440 5455
refl 518
law 5457
subst 5437 420 5422 5456 5458
subst 5359 5423 5366 5436 5459
subst 5359 5366 5367 5421 5460
subst 5365 189 5 3003 5461
subst 5359 131 17 5364 5462
mp 3909 5357 5463
intro 5464
mp 5356 994 5465
intro 5466
gen 5467
mp 192 5352 5468
intro 5469
dne 5470
mp 3912 994 5471
intro 5472
= 108 109
subst 5474 0 1 2936 4227
subst 2018 25 5 994 5475
mp 37 994 5476
intro 5477
dne 5478
mp 3912 994 5479
intro 5480
mp 188 5473 5481
intro 5482
dne 5483
mp 3912 994 5484
intro 5485
gen 5486
mp 103 994 5487
intro 5488
dne 5489
intro 5490
intro 5491
gen 5492
gen 5493
mp 207 5351 5494
intro 5495
imp 182 80
= 8 164
imp 5498 80
all 5499
imp 5500 80
imp 5497 5501
all 5502
imp 202 5503
all 5504
imp 93 80
imp 5506 235
all 5507
ind 202
mp 93 994 2868
intro 5510
dne 5511
intro 5512
gen 5513
mp 5508 5509 5514
= 25 420
imp 5516 80
all 5517
imp 5518 80
= 8 496
imp 5520 80
all 5521
imp 5522 80
spec 171 1 994
spec 170 17 5524
imp 3846 80
imp 5526 2298
spec 5527 1 994
imp 3846 2250
spec 171 17 994
spec 5529 1 5530
mp 117 5531 994
subst 2222 189 5 3003 5532
mp 3912 994 5533
intro 5534
mp 3975 5528 5535
mp 3811 5525 5536
subst 5523 189 5 3003 5537
mp 5519 994 5538
intro 5539
gen 5540
mp 192 5352 5541
intro 5542
dne 5543
mp 5501 994 5544
intro 5545
= 8 420
imp 5547 80
all 5548
imp 5549 80
spec 93 6 994
subst 5550 0 1 2936 5551
mp 5501 994 5552
intro 5553
mp 188 5546 5554
intro 5555
dne 5556
intro 5557
gen 5558
intro 5559
gen 5560
mp 5505 5515 5561
mp 203 5496 5562
intro 5563
= 189 0
imp 5565 80
= 6 189
imp 5567 80
all 5568
imp 5569 80
imp 5566 5570
imp 194 5571
all 5572
imp 2915 80
= 0 189
imp 5575 80
all 5576
imp 5577 80
imp 5574 5578
ind 194
mp 2915 994 1453
intro 5581
dne 5582
intro 5583
mp 5579 5580 5584
= 189 189
spec 5568 1 994
refl 189
law 5588
mp 5586 5587 5589
intro 5590
intro 5591
intro 5592
gen 5593
mp 5573 5585 5594
mp 195 5564 5595
intro 5596
mp 182 5334 994
spec 106 1 994
spec 105 5 5599
mp 1483 5600 1597
mp 200 5598 5601
mp 3939 3940 5602
intro 5603
intro 5604
gen 5605
gen 5606
mp 186 5597 5607
intro 5608
nz 1
law 5610
+ 5 189
= 5612 4340
+ 1 6
= 5614 5401
= 6 0
imp 5615 5616
+ 1 164
= 5618 13
= 164 5
imp 5619 5620
all 5621
spec 46 189 994
spec 5622 0 5623
spec 5617 5 5624
+ 17 6
= 5626 1
+ 164 5
= 5628 1
subst 5629 5 4340 4346 994
+ 51 13
= 1 5628
+ 51 17
+ 5633 5
= 5634 1
+ 51 18
= 5636 212
refl 5430
law 5638
subst 5637 8 13 4852 5639
+ 5633 1
+ 51 25
= 5641 5642
spec 5432 5 5433
spec 5643 1 5644
subst 5635 5430 5631 5640 5645
= 5628 13
spec 1874 51 1875
+ 17 51
= 1 5649
= 5649 1
s 1616
= 5652 189
refl 5403
law 5654
subst 5653 4340 5 4343 5655
addS 5 0
law 5657
subst 5651 5403 6 5656 5658
refl 5398
law 5660
subst 5650 5398 6 5659 5661
subst 3210 5398 5372 5648 5662
refl 7
law 5664
subst 5647 6 5372 5663 5665
subst 5629 5429 5631 5646 5666
subst 5632 7 5631 5667 5665
+ 5 212
+ 17 5372
= 5670 1
+ 17 212
= 5672 5642
+ 108 8
+ 5 109
= 5674 5675
all 5676
spec 34 5 994
spec 5677 51 5678
spec 5673 1 5679
subst 5671 5430 5631 5640 5680
= 5626 25
refl 5612
law 5683
subst 5682 189 212 5416 5684
subst 5627 5669 5631 5681 5685
subst 5627 5631 7 5668 5686
subst 5627 7 4340 5630 5687
mp 5613 5625 5688
mp 5565 5611 5689
mp 80 994 5690
intro 5691
gen 5692
mp 175 994 5693
intro 5694
dne 5695
intro 5696
gen 5697
mp 178 5609 5698
intro 5699
spec 2287 1 994
+ 420 5
= 5702 189
subst 578 5 25 4202 1596
= 5702 1
+ 51 42
s 25
s 131
= 1 5708
= 5708 1
+ 42 51
+ 367 51
= 5712 1
+ 1 5633
= 5669 5430
spec 34 1 994
spec 33 51 5716
spec 5715 17 5717
+ 1 5649
+ 5 5439
= 5720 8
spec 3469 51 3470
refl 5719
law 5723
subst 5721 5649 5633 5722 5724
= 3941 5675
spec 23 1 994
spec 22 17 5727
spec 5726 51 5728
subst 5713 5719 5714 5725 5729
subst 5713 5714 5706 5718 5730
s 42
= 1 5712
+ 42 0
s 5734
+ 367 0
s 5736
= 5737 189
add0 42
law 5739
refl 5735
law 5741
subst 5738 5734 42 5740 5742
addS 42 0
law 5744
subst 5713 5735 5732 5743 5745
refl 5711
law 5747
subst 5733 5711 5732 5746 5748
= 5708 189
refl 5707
law 5751
subst 5750 25 42 3471 5752
subst 5710 5732 5711 5749 5753
subst 5710 5711 5706 5731 5754
subst 5709 5707 5706 5755 5752
+ 5422 5
= 5757 1
+ 51 131
= 5759 212
refl 5642
law 5761
subst 5760 25 42 3471 5762
= 5423 5375
spec 5432 17 5433
spec 5764 1 5765
subst 5758 5642 5706 5763 5766
= 5702 13
= 420 1
= 1 5439
= 5439 1
= 5444 189
refl 5652
law 5773
subst 5772 1616 17 1618 5774
addS 17 0
law 5776
subst 5771 5652 164 5775 5777
refl 5649
law 5779
subst 5770 5649 164 5778 5780
subst 5769 5649 5633 5722 5781
refl 165
law 5783
subst 5768 164 5633 5782 5784
subst 5705 5641 5706 5767 5785
subst 5705 5706 5707 5756 5786
subst 5703 25 5 5704 5787
mp 166 5701 5788
intro 5789
mp 2289 994 5790
intro 5791
gen 5792
mp 103 994 5793
intro 5794
dne 5795
intro 5796
gen 5797
gen 5798
mp 172 5700 5799
intro 5800
spec 126 1 994
+ 109 5
= 5803 18
= 4534 109
= 4094 108
imp 5805 5806
= 4106 8
= 4105 5
imp 5808 5809
all 5810
spec 40 109 994
spec 5811 17 5812
spec 5807 5 5813
+ 4094 17
= 5815 1
+ 1 367
+ 129 5
= 1 5818
= 5818 1
+ 273 5
= 5821 1
+ 5 3468
spec 5677 1 5678
spec 32 108 5824
+ 17 4094
= 5826 25
refl 5675
law 5828
subst 5827 109 3468 5378 5829
+ 17 124
= 3950 5831
= 155 5674
all 5833
spec 23 5 994
spec 5834 108 5835
spec 5832 1 5836
subst 5822 5675 5823 5830 5837
subst 5822 5823 5817 5825 5838
= 5818 13
refl 155
law 5841
subst 5840 131 367 3761 5842
subst 5820 3941 5817 5839 5843
subst 5819 155 5817 5844 5842
+ 3468 5
+ 3816 17
= 5847 1
+ 1 131
+ 5 129
= 5850 8
refl 5849
law 5852
subst 5851 131 367 3761 5853
+ 3816 1
= 5855 4517
spec 22 108 5727
spec 5856 5 5857
subst 5848 5849 5817 5854 5858
= 5815 42
refl 5803
law 5861
subst 5860 109 3468 5378 5862
subst 5816 5846 5817 5859 5863
subst 5816 5817 155 5845 5864
subst 5816 155 18 994 5865
mp 5804 5814 5866
mp 110 5802 5867
intro 5868
mp 128 994 5869
intro 5870
gen 5871
mp 158 994 5872
intro 5873
dne 5874
intro 5875
gen 5876
gen 5877
gen 5878
mp 163 5801 5879
intro 5880
+ 732 1
= 5882 142
imp 5883 80
all 5884
imp 5885 80
+ 702 1
= 5887 732
imp 5888 80
all 5889
imp 5890 80
* 5 108
+ 5892 303
+ 732 5893
= 5894 142
spec 5889 5893 994
+ 1019 61
+ 702 5897
= 5898 1098
= 1 4119
refl 4107
law 5901
subst 5900 4107 123 994 5902
subst 830 123 4107 5903 2421
* 4119 5
+ 1019 5905
+ 702 5906
* 4119 1
= 5907 5908
= 1 4094
refl 109
law 5911
subst 5910 109 17 994 5912
subst 551 17 109 5913 2975
= 5907 1
* 108 274
+ 5892 5916
+ 1029 5917
+ 61 5918
* 4107 109
* 4119 4094
= 1 5921
= 5921 1
* 3823 3468
+ 17 667
* 5925 3816
= 5926 1
+ 61 5892
+ 1029 5916
+ 5928 5929
+ 1093 1019
* 123 667
+ 4507 5932
+ 5931 5933
= 5934 1
+ 5892 5929
+ 61 5936
+ 1019 5933
+ 1093 5938
= 5939 1123
+ 1019 4512
+ 1019 1
+ 4507 5942
= 5941 5943
+ 5916 8
+ 5916 1
+ 5 5946
= 5945 5947
all 5948
spec 34 5892 994
spec 5949 1029 5950
spec 5944 5916 5951
refl 5937
law 5953
subst 5940 5936 5918 5952 5954
+ 5931 1
+ 1093 5942
= 5956 5957
+ 1110 5
+ 5959 1
+ 1110 8
= 5960 5961
all 5962
spec 23 61 994
spec 5963 5892 5964
spec 5958 5929 5965
subst 5935 5937 5919 5955 5966
* 5 3468
* 274 3468
+ 5968 5969
* 17 3816
* 667 3816
+ 5971 5972
= 5973 1
+ 5928 5969
+ 5931 5972
= 5976 5956
= 5972 1
+ 278 732
+ 668 702
= 5980 1
+ 1029 732
+ 4507 702
= 5983 4512
spec 4544 108 4545
refl 5982
law 5986
subst 5984 732 5916 5985 5987
+ 1 702
= 5980 5989
refl 5979
law 5991
subst 5990 278 1029 4546 5992
subst 5981 5982 5929 5988 5993
* 667 8
+ 668 670
= 5995 5996
spec 5147 1 5148
spec 5997 108 5998
subst 5978 5979 5929 5994 5999
refl 5975
law 6001
subst 5977 5969 5929 6000 6002
+ 1 5972
= 5973 6004
= 5971 1
+ 56 5892
+ 66 1019
+ 1 1019
= 6008 6009
= 67 1864
spec 63 5 994
spec 6011 1 6012
refl 6007
law 6014
subst 6010 56 61 6013 6015
* 108 8
+ 144 238
= 6017 6018
all 6019
spec 71 5 994
spec 6020 1 6021
spec 69 108 6022
subst 6006 6007 5928 6016 6023
refl 5970
law 6025
subst 6005 5968 5928 6024 6026
subst 5974 5975 5930 6003 6027
* 5925 1
+ 67 670
= 6029 6030
* 131 1
+ 238 56
= 6032 6033
all 6034
spec 77 5 994
spec 6035 274 6036
spec 6031 3468 6037
subst 5927 5970 5930 6028 6038
subst 5927 5930 5919 5967 6039
* 3823 109
* 5925 4094
= 6042 6029
refl 6041
law 6044
subst 6043 109 3468 5378 6045
* 1 4094
= 5921 6047
spec 3541 5 3542
refl 5920
law 6050
subst 6048 4107 3823 6049 6051
subst 5923 6041 5924 6046 6052
subst 5923 5924 5919 6040 6053
subst 5922 5920 5919 6054 6051
+ 1029 5892
+ 61 6056
+ 5916 6057
+ 4507 1019
+ 1093 6059
+ 5932 6060
= 6061 1
+ 5916 6056
+ 61 6063
+ 5932 6059
+ 1093 6065
= 6066 1123
= 6065 1
+ 5916 5892
+ 1029 6069
+ 5932 1019
+ 4507 6071
= 6072 4512
+ 5932 1
+ 1 5932
= 6074 6075
spec 15 5916 994
spec 6076 5892 6077
refl 6070
law 6079
subst 6073 6069 5917 6078 6080
+ 5932 4512
+ 4507 6074
= 6082 6083
* 274 786
+ 6085 8
+ 6085 1
+ 5 6087
= 6086 6088
all 6089
spec 34 5916 994
spec 6090 1029 6091
spec 6084 5892 6092
subst 6068 6070 5918 6081 6093
refl 6064
law 6095
subst 6067 6063 5918 6094 6096
+ 5932 1123
+ 1093 6074
= 6098 6099
spec 6090 61 6091
spec 6100 6056 6101
subst 6062 6064 5919 6097 6102
* 4107 1
+ 5892 6104
+ 5916 6105
+ 5932 5906
= 6107 6074
= 5906 1
+ 61 1029
+ 5892 6110
+ 1093 4507
+ 1019 6112
= 6113 1
+ 5892 1029
+ 61 6115
+ 1019 4507
+ 1093 6117
= 6118 1123
= 5942 6009
spec 15 5892 994
spec 6120 1029 6121
refl 6116
law 6123
subst 6119 6115 6056 6122 6124
+ 1019 1123
= 6126 5957
spec 5949 61 5950
spec 6127 1029 6128
subst 6114 6116 6057 6125 6129
= 5906 5942
= 5905 1
* 3823 1
* 5925 5
= 6134 1
+ 56 278
+ 66 668
= 6137 1
+ 61 278
+ 1093 668
= 6140 1123
refl 6139
law 6142
subst 6141 278 1029 4546 6143
= 6137 5116
refl 6136
law 6146
subst 6145 56 61 6013 6147
subst 6138 6139 6110 6144 6148
spec 6031 1 6037
subst 6135 6136 6110 6149 6150
= 5905 61
refl 6104
law 6153
subst 6152 4107 3823 6049 6154
subst 6132 6133 6110 6151 6155
refl 6105
law 6157
subst 6131 6104 6110 6156 6158
subst 6109 6111 6057 6130 6159
refl 6106
law 6161
subst 6108 6105 6057 6160 6162
+ 1 5906
= 5907 6164
+ 732 6105
refl 6166
law 6167
subst 6165 732 5916 5985 6168
subst 5915 6106 6058 6163 6169
subst 5915 6058 5919 6103 6170
subst 5915 5919 5920 6055 6171
subst 5909 109 17 5914 6172
subst 5899 4107 123 5904 6173
mp 5895 5896 6174
intro 6175
mp 5891 994 6176
intro 6177
gen 6178
mp 112 994 6179
intro 6180
dne 6181
mp 5886 994 6182
intro 6183
gen 6184
mp 127 994 6185
intro 6186
dne 6187
intro 6188
intro 6189
gen 6190
gen 6191
gen 6192
gen 6193
mp 154 5881 6194
intro 6195
+ 274 108
+ 6197 1
= 6198 129
imp 6199 80
all 6200
imp 6201 80
+ 667 123
+ 6203 1
= 6204 6197
imp 6205 80
all 6206
imp 6207 80
+ 6197 8
= 6209 129
spec 6206 8 994
+ 6203 18
= 6212 3468
= 6212 4120
= 6212 1
+ 5 4466
+ 1 6216
+ 4107 109
+ 4119 4094
= 1 6219
= 6219 1
+ 3823 3468
+ 5925 3816
= 6223 1
+ 1 4466
+ 5 6225
spec 32 4466 5824
+ 274 3468
+ 5 6228
+ 667 3816
+ 17 6230
= 6231 25
= 6230 1
+ 1 6197
+ 5 6203
= 6235 8
spec 3541 108 3542
refl 6234
law 6238
subst 6236 6197 4466 6237 6239
+ 786 8
+ 5 3671
= 6241 6242
all 6243
spec 34 274 994
spec 6244 1 6245
spec 3425 108 6246
subst 6233 6234 6225 6240 6247
refl 6229
law 6249
subst 6232 6228 6225 6248 6250
+ 5925 1
+ 17 2272
= 6252 6253
spec 5834 274 5835
spec 6254 3468 6255
subst 6224 6229 6226 6251 6256
subst 6224 6226 6217 6227 6257
+ 3823 109
+ 5925 4094
= 6260 6252
refl 6259
law 6262
subst 6261 109 3468 5378 6263
+ 1 4094
= 6219 6265
refl 6218
law 6267
subst 6266 4107 3823 6049 6268
subst 6221 6259 6222 6264 6269
subst 6221 6222 6217 6258 6270
subst 6220 6218 6217 6271 6268
+ 4466 13
+ 4476 3908
= 6274 1
+ 1 3823
+ 108 6276
+ 5 5925
+ 123 6278
= 6279 1
+ 108 3823
+ 1 6281
+ 123 5925
+ 5 6283
= 6284 8
+ 123 25
= 6286 5831
spec 5388 5 5389
spec 6287 274 6288
refl 6282
law 6290
subst 6285 6281 6216 6289 6291
spec 5388 1 5389
spec 4518 3823 6293
subst 6280 6282 6217 6292 6294
+ 274 13
+ 108 6296
+ 667 3908
+ 123 6298
= 6299 124
= 6298 1
+ 1 4107
+ 5 4119
= 6303 8
refl 6302
law 6305
subst 6304 4107 3823 6049 6306
spec 3425 5 6246
subst 6301 6302 6276 6307 6308
refl 6297
law 6310
subst 6300 6296 6276 6309 6311
+ 4476 1
+ 123 2272
= 6313 6314
= 4897 5385
all 6316
spec 23 108 994
spec 6317 274 6318
spec 6315 13 6319
subst 6275 6297 6277 6312 6320
subst 6275 6277 6217 6295 6321
+ 4466 8
+ 4476 18
= 6324 6313
refl 6323
law 6326
subst 6325 8 13 4852 6327
+ 1 18
= 6212 6329
refl 6209
law 6331
subst 6330 6197 4466 6237 6332
subst 6215 6323 6273 6328 6333
subst 6215 6273 6217 6322 6334
subst 6215 6217 6218 6272 6335
subst 6214 109 17 5914 6336
subst 6213 4107 123 5904 6337
mp 6210 6211 6338
intro 6339
mp 6208 994 6340
intro 6341
gen 6342
mp 112 994 6343
intro 6344
dne 6345
mp 6202 994 6346
intro 6347
gen 6348
mp 127 994 6349
intro 6350
dne 6351
intro 6352
intro 6353
gen 6354
gen 6355
gen 6356
gen 6357
mp 141 6196 6358
intro 6359
= 4516 17
spec 2269 8 994
+ 274 18
= 6363 1
= 6363 13
= 1 4105
refl 4094
law 6367
subst 6366 4094 108 994 6368
refl 108
law 6370
subst 768 108 4094 6369 6371
+ 1 3816
+ 4105 5
= 1 6374
= 6374 1
+ 3962 5
= 6377 1
+ 5 1024
spec 32 123 5824
+ 17 4107
= 6381 25
spec 3414 1 3415
refl 4517
law 6384
subst 6382 124 1024 6383 6385
+ 17 2267
= 3963 6387
spec 5834 123 5835
spec 6388 1 6389
subst 6378 4517 6379 6386 6390
subst 6378 6379 6373 6380 6391
= 6374 13
spec 3414 5 3415
refl 4534
law 6395
subst 6393 4094 3816 6394 6396
subst 6376 5855 6373 6392 6397
subst 6375 4534 6373 6398 6396
+ 123 13
+ 274 3908
= 6401 1
+ 5 4105
= 6403 8
refl 6265
law 6405
subst 6404 4094 3816 6394 6406
spec 3426 1 3427
spec 5387 5 6408
subst 6402 6265 6373 6407 6409
= 6363 2267
refl 4516
law 6412
subst 6411 8 13 4852 6413
subst 6364 6400 6373 6410 6414
subst 6364 6373 4534 6399 6415
subst 6365 4094 108 6372 6416
subst 6364 109 17 5914 6417
mp 6361 6362 6418
intro 6419
mp 2271 994 6420
intro 6421
gen 6422
mp 112 994 6423
intro 6424
dne 6425
mp 4026 994 6426
intro 6427
gen 6428
mp 112 994 6429
intro 6430
dne 6431
intro 6432
intro 6433
gen 6434
gen 6435
gen 6436
mp 122 6360 6437
intro 6438
= 4340 1
spec 102 0 994
= 1616 1
subst 6442 5 1 994 4343
mp 6440 6441 6443
intro 6444
intro 6445
gen 6446
gen 6447
mp 107 6439 6448
intro 6449
= 5395 189
spec 96 51 994
= 1 6
subst 6453 189 212 5416 5589
subst 5400 212 189 6454 5397
mp 6451 6452 6455
intro 6456
gen 6457
mp 99 6450 6458
intro 6459
spec 91 1 994
mp 3 6461 1964
intro 6462
gen 6463
mp 94 6460 6464
intro 6465
= 5401 1
spec 86 0 994
mp 6467 6468 5406
intro 6469
gen 6470
mp 89 6466 6471
intro 6472
* 1 0
= 6474 0
spec 81 0 994
mul0 1
law 6477
mp 6475 6476 6478
intro 6479
gen 6480
mp 84 6473 6481
intro 6482
* 333 5
= 6484 1
* 1 18
* 5 333
= 6487 1
+ 1864 61
+ 5892 1093
= 6490 1
+ 67 61
+ 144 1093
= 6493 1700
spec 63 1 994
spec 62 5 6495
refl 6492
law 6497
subst 6494 61 56 6496 6498
= 6490 1094
spec 62 17 6495
refl 6489
law 6502
subst 6500 1864 67 6501 6503
subst 6491 6492 74 6499 6504
* 5 109
+ 5892 56
= 6506 6507
spec 71 1 994
spec 70 17 6509
spec 6508 5 6510
subst 6488 6489 74 6505 6511
* 333 1
* 1 333
= 6513 6514
spec 63 18 994
spec 6515 1 6516
subst 6485 6486 74 6512 6517
gen 6518
gen 6519
gen 6520
mp 78 6483 6521
intro 6522
* 17 5612
* 17 189
+ 66 6525
= 6524 6526
imp 69 6527
all 6528
* 5 5401
+ 56 1685
= 6530 6531
ind 69
* 17 4340
= 6534 1
= 66 1
+ 56 0
+ 66 0
= 6538 439
= 1 1087
mul0 5
law 6541
refl 1685
law 6543
subst 6540 1685 0 6542 6544
refl 6537
law 6546
subst 6539 0 1685 6545 6547
= 1 6538
add0 56
law 6550
subst 6549 6537 56 6551 6547
subst 6536 6537 6531 6548 6552
= 6534 67
refl 6530
law 6555
subst 6554 5401 1 5406 6556
subst 6535 56 6531 6553 6557
mp 6532 6533 6558
* 108 5626
= 6560 1
* 17 9
s 18
* 108 6563
= 6564 1
+ 65 17
* 108 18
+ 6567 108
= 6568 1
+ 68 17
+ 464 144
+ 6571 108
= 6572 1
+ 67 17
+ 66 6574
+ 144 108
+ 464 6576
= 6577 465
* 108 6
= 1 6579
mulS 17 1
law 6581
refl 6525
law 6583
subst 6580 6525 6574 6582 6584
refl 6575
law 6586
subst 6578 6574 6525 6585 6587
+ 6571 1
+ 464 1700
= 6589 6590
+ 2022 1
+ 523 8
= 6592 6593
all 6594
spec 23 66 994
spec 6595 67 6596
spec 6591 17 6597
subst 6573 6575 6526 6588 6598
= 6568 3468
refl 6566
law 6601
subst 6600 65 68 994 6602
subst 6569 6570 6526 6599 6603
mulS 17 8
law 6605
subst 6565 6566 6526 6604 6606
= 6560 238
addS 5 1
law 6609
refl 6524
law 6611
subst 6608 5612 9 6610 6612
subst 6561 6562 6526 6607 6613
intro 6614
gen 6615
mp 6529 6559 6616
gen 6617
gen 6618
mp 72 6523 6619
intro 6620
* 5 189
* 189 5
= 6622 6623
imp 62 6624
all 6625
= 6474 48
ind 62
= 1685 1
= 1 614
refl 48
law 6631
subst 6630 48 0 1620 6632
subst 6629 0 48 6633 6478
mp 6627 6628 6634
* 17 6
= 6636 1
+ 56 5
+ 66 17
= 6639 1
+ 61 5
* 6 17
= 1 6642
spec 59 1 994
spec 58 5 6644
refl 6623
law 6646
subst 6643 6623 6641 6645 6647
= 6639 42
refl 6638
law 6650
subst 6649 56 61 994 6651
subst 6640 6641 6623 6648 6652
mulS 5 1
law 6654
subst 6637 6638 6623 6653 6655
intro 6656
gen 6657
mp 6626 6635 6658
gen 6659
mp 64 6621 6660
intro 6661
* 6 189
+ 6622 189
= 6663 6664
imp 58 6665
all 6666
+ 6474 0
= 3141 6668
ind 58
= 3145 1
+ 1685 0
= 1 6672
add0 6474
law 6674
refl 6668
law 6676
subst 6673 6668 6474 6675 6677
= 1 1685
refl 6474
law 6680
subst 6679 6474 0 6478 6681
subst 1444 6474 6668 6678 6682
subst 6671 0 6668 6683 3149
mp 6669 6670 6684
* 164 6
= 6686 1
+ 2306 164
= 6688 1
+ 57 6
+ 66 5
+ 6691 164
= 6692 1
+ 57 5
s 6694
+ 6691 17
s 6696
= 6697 1
+ 6638 1
s 6699
+ 6639 5
s 6701
= 6702 1
+ 6638 189
+ 6639 6
= 6705 5614
= 1 6636
refl 6622
law 6708
subst 6707 6622 6638 6655 6709
refl 6704
law 6711
subst 6706 6638 6622 6710 6712
= 1 6705
addS 6638 1
law 6715
subst 6714 6704 6700 6716 6712
subst 6703 6704 6664 6713 6717
= 6697 189
+ 6691 1
+ 439 5
= 6720 6721
+ 1078 1
+ 465 5
= 6723 6724
all 6725
spec 29 56 994
spec 6726 1 6727
spec 6722 5 6728
refl 6695
law 6730
subst 6719 6694 6699 6729 6731
subst 6698 6700 6664 6718 6732
addS 57 5
law 6734
subst 6693 6695 6664 6733 6735
= 6688 5618
subst 6737 55 57 994 3280
subst 6689 6690 6664 6736 6738
mulS 6 1
law 6740
subst 6687 3278 6664 6739 6741
intro 6742
gen 6743
mp 6667 6685 6744
gen 6745
mp 60 6662 6746
intro 6747
= 5283 1
+ 6474 1
+ 1685 5
= 6751 1
= 6751 13
refl 6750
law 6754
subst 6753 6474 0 6478 6755
subst 6752 2 1 1964 6756
mulS 1 0
law 6758
subst 6749 6750 1 6757 6759
gen 6760
mp 54 6748 6761
intro 6762
* 0 189
= 6764 0
imp 49 6765
all 6766
* 0 0
= 6768 0
ind 49
mul0 0
law 6771
mp 6769 6770 6772
* 0 6
= 6774 1
+ 48 0
+ 614 0
= 6777 1
add0 48
law 6779
subst 6778 48 0 994 6780
mulS 0 1
law 6782
subst 6775 6776 0 6781 6783
intro 6784
gen 6785
mp 6767 6773 6786
mp 50 6763 6787
intro 6788
= 109 25
imp 6790 1503
= 124 8
imp 6792 2037
all 6793
spec 40 17 994
spec 6794 5 6795
spec 6791 1 6796
= 367 1
spec 14 5 5396
subst 6798 13 8 6799 994
subst 4209 42 8 6800 3471
mp 36 6797 6801
intro 6802
gen 6803
gen 6804
gen 6805
mp 47 6789 6806
intro 6807
+ 17 189
= 6809 5612
imp 6810 37
imp 38 6811
all 6812
= 4340 5401
imp 6814 100
ind 38
subst 6442 5401 1 5406 994
subst 539 4340 1 6817 4346
intro 6818
mp 6815 6816 6819
= 5707 9
inj 25 8
law 6822
+ 108 6
= 6824 1
subst 6825 5612 9 6610 994
= 1 6824
addS 17 1
law 6828
refl 6809
law 6830
subst 6827 6809 5707 6829 6831
subst 5710 6809 9 6826 6832
mp 6821 6823 6833
mp 36 994 6834
intro 6835
intro 6836
gen 6837
mp 6813 6820 6838
gen 6839
gen 6840
mp 41 6808 6841
intro 6842
+ 108 18
= 6844 1
+ 333 5
= 6846 1
+ 3908 1
+ 17 109
= 350 6849
spec 5834 17 5835
spec 6850 1 6851
= 6846 13
refl 19
law 6854
subst 6853 18 3908 3922 6855
subst 6847 6848 31 6852 6856
= 1 6846
+ 333 1
+ 108 25
= 6859 6860
spec 4536 5 4537
spec 6861 1 6862
subst 6858 19 20 6863 6855
subst 6845 19 31 6857 6864
gen 6865
gen 6866
gen 6867
mp 35 6843 6868
intro 6869
+ 17 13
+ 131 17
= 1 6872
spec 4536 1 4537
spec 5833 5 6874
refl 26
law 6876
subst 6873 26 6871 6875 6877
= 6844 109
refl 20
law 6880
subst 6879 8 13 4852 6881
subst 6845 6871 26 6878 6882
subst 6847 20 26 6883 6863
gen 6884
gen 6885
gen 6886
mp 30 6870 6887
intro 6888
+ 18 189
+ 17 5612
= 6890 6891
imp 21 6892
all 6893
+ 8 0
+ 5 5401
= 6895 6896
ind 21
+ 18 0
= 6899 1
= 18 25
= 1 4340
refl 5401
law 6903
subst 6902 5401 1 5406 6904
subst 6901 1 5401 6905 4348
add0 8
law 6907
subst 6900 8 6896 6906 6908
mp 6897 6898 6909
+ 333 6
= 6911 1
s 19
s 6846
= 6914 1
s 20
s 6844
= 6917 1
+ 17 9
+ 108 6563
= 6920 109
= 1 5626
subst 6922 5612 9 6610 5684
refl 6919
law 6924
subst 6921 9 5612 6923 6925
= 1 6920
addS 17 8
law 6928
subst 6927 6919 6916 6929 6925
subst 6918 6919 6891 6926 6930
= 6914 189
refl 6913
law 6933
subst 6932 19 20 994 6934
subst 6915 6916 6891 6931 6935
addS 18 1
law 6937
subst 6912 6913 6891 6936 6938
intro 6939
gen 6940
mp 6894 6910 6941
gen 6942
gen 6943
mp 24 6889 6944
intro 6945
+ 189 5
= 5612 6947
imp 14 6948
all 6949
= 5401 2
ind 14
= 1 4887
refl 2
law 6954
subst 6953 2 1 1964 6955
subst 6440 1 2 6956 5406
mp 6951 6952 6957
= 6563 1
s 13
+ 6 17
= 1 6961
spec 11 1 994
spec 10 5 6963
refl 6947
law 6965
subst 6962 6947 6960 6964 6966
= 6563 189
refl 9
law 6969
subst 6968 8 13 994 6970
subst 6959 6960 6947 6967 6971
subst 5627 9 6947 6972 6610
intro 6973
gen 6974
mp 6950 6958 6975
gen 6976
mp 16 6946 6977
intro 6978
+ 6 189
s 5612
= 6980 6981
imp 10 6982
all 6983
+ 189 0
= 6985 5402
ind 10
+ 6 0
= 6988 1
subst 5567 1 5401 6905 5589
add0 189
law 6991
subst 6989 189 5402 6990 6992
mp 6986 6987 6993
+ 164 6
= 6995 1
s 7
s 5628
= 6998 1
s 9
s 6563
= 7001 189
refl 7000
law 7003
subst 7002 9 5612 6923 7004
= 6998 189
refl 6997
law 7007
subst 7006 7 9 994 7008
subst 6999 7000 6981 7005 7009
addS 6 1
law 7011
subst 6996 6997 6981 7010 7012
intro 7013
gen 7014
mp 6984 6994 7015
gen 7016
mp 12 6979 7017
intro 7018
+ 0 189
= 7020 189
imp 3 7021
all 7022
+ 0 0
= 7024 0
ind 3
add0 0
law 7027
mp 7025 7026 7028
+ 0 6
= 7030 1
s 2
s 4887
= 7033 189
refl 7032
law 7035
subst 7034 2 1 994 7036
addS 0 1
law 7038
subst 7031 7032 189 7037 7039
intro 7040
gen 7041
mp 7023 7029 7042
mp 4 7019 7043"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 8
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 8
theorem result4 : part4.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part4.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 8 result3
    (link Peanis.Theory.pa target part3.rest 8 result4 bodyOk)))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((n0 = 0) → (n3 = (n1 + (n0 * n2)))) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((n0 * n5) + n3) = (n1 + (n0 * n2))) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n4 = n1)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((n0 * n5) + n4) = n1) → False)) → False) → False)) → False)) → False)) → False) → (n3 = n4)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((n0 = 0) → (n3 = (n1 + (n0 * n2)))) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ n3) + n5) = n0)) ∧ (∃ n5 : Nat, (((n0 * n5) + n3) = (n1 + (n0 * n2))))))) → ((((n0 = 0) → (n4 = n1)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n0)) ∧ (∃ n5 : Nat, (((n0 * n5) + n4) = n1))))) → (n3 = n4)))))))) :=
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
