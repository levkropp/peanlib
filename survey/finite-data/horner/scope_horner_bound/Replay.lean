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
* 83 33
s 85
= 84 86
imp 87 10
all 88
imp 89 10
* 2 86
+ 91 82
= 40 92
imp 93 10
all 94
imp 95 10
imp 96 10
imp 90 97
imp 98 10
s 83
+ 100 2
v n5
* 83 102
s 103
= 101 104
imp 105 10
all 106
imp 107 10
* 2 104
+ 109 83
= 26 110
imp 111 10
all 112
imp 113 10
imp 114 10
imp 108 115
imp 116 10
* 5 33
s 118
= 25 119
imp 120 10
all 121
imp 122 10
* 2 119
+ 124 14
= 40 125
imp 126 10
all 127
imp 128 10
imp 129 10
imp 123 130
imp 131 10
* 5 102
s 133
= 32 134
imp 135 10
all 136
imp 137 10
* 2 134
+ 139 6
= 26 140
imp 141 10
all 142
imp 143 10
imp 144 10
imp 138 145
imp 146 10
= 3 33
imp 148 10
all 149
imp 150 10
v n10
* 1 152
s 153
= 25 154
imp 155 10
all 156
imp 157 10
v n11
* 2 154
+ 160 14
= 159 161
imp 162 10
all 163
imp 164 10
imp 165 10
imp 158 166
imp 167 10
* 1 40
s 169
= 32 170
imp 171 10
all 172
imp 173 10
v n9
* 2 170
+ 176 6
= 175 177
imp 178 10
all 179
imp 180 10
imp 181 10
imp 174 182
imp 183 10
= 32 33
imp 185 10
all 186
imp 187 10
* 33 0
+ 6 189
s 190
+ 191 2
s 5
* 193 159
s 194
= 192 195
imp 196 10
all 197
imp 198 10
v n12
* 2 195
+ 201 190
= 200 202
imp 203 10
all 204
imp 205 10
imp 206 10
imp 199 207
imp 208 10
* 14 33
s 210
+ 211 2
* 193 175
s 213
= 212 214
imp 215 10
all 216
imp 217 10
* 2 214
+ 219 210
= 152 220
imp 221 10
all 222
imp 223 10
imp 224 10
imp 218 225
imp 226 10
imp 227 10
imp 209 228
imp 229 10
imp 230 10
imp 188 231
imp 232 10
imp 233 10
all 234
imp 235 10
imp 184 236
imp 168 237
imp 151 238
all 239
all 240
all 241
= 25 6
imp 243 10
all 244
imp 245 10
imp 242 246
imp 147 247
imp 132 248
imp 117 249
imp 99 250
all 251
all 252
all 253
all 254
all 255
all 256
all 257
all 258
imp 259 10
imp 81 260
imp 261 10"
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
s 133
+ 721 1
= 722 135
imp 723 89
all 724
imp 725 89
imp 108 726
imp 720 727
all 728
all 729
all 730
all 731
* 51 519
s 733
= 216 734
imp 735 89
all 736
imp 737 89
* 1 734
+ 739 0
= 690 740
imp 741 89
all 742
imp 743 89
imp 744 89
imp 738 745
imp 746 89
s 51
+ 748 1
* 51 364
s 750
= 749 751
imp 752 89
all 753
imp 754 89
* 1 751
+ 756 51
= 512 757
imp 758 89
all 759
imp 760 89
imp 761 89
imp 755 762
imp 763 89
* 561 519
s 765
= 169 766
imp 767 89
all 768
imp 769 89
* 1 766
+ 771 17
= 690 772
imp 773 89
all 774
imp 775 89
imp 776 89
imp 770 777
imp 778 89
* 561 364
s 780
= 7 781
imp 782 89
all 783
imp 784 89
* 1 781
+ 786 5
= 512 787
imp 788 89
all 789
imp 790 89
imp 791 89
imp 785 792
imp 793 89
= 665 519
imp 795 89
all 796
imp 797 89
v n10
* 283 799
s 800
= 169 801
imp 802 89
all 803
imp 804 89
v n11
* 1 801
+ 807 17
= 806 808
imp 809 89
all 810
imp 811 89
imp 812 89
imp 805 813
imp 814 89
* 283 690
s 816
= 7 817
imp 818 89
all 819
imp 820 89
v n9
* 1 817
+ 823 5
= 822 824
imp 825 89
all 826
imp 827 89
imp 828 89
imp 821 829
imp 830 89
= 7 519
imp 832 89
all 833
imp 834 89
* 519 112
+ 5 836
s 837
+ 838 1
s 561
* 840 806
s 841
= 839 842
imp 843 89
all 844
imp 845 89
v n12
* 1 842
+ 848 837
= 847 849
imp 850 89
all 851
imp 852 89
imp 853 89
imp 846 854
imp 855 89
* 17 519
s 857
+ 858 1
* 840 822
s 860
= 859 861
imp 862 89
all 863
imp 864 89
* 1 861
+ 866 857
= 799 867
imp 868 89
all 869
imp 870 89
imp 871 89
imp 865 872
imp 873 89
imp 874 89
imp 856 875
imp 876 89
imp 877 89
imp 835 878
imp 879 89
imp 880 89
all 881
imp 882 89
imp 831 883
imp 815 884
imp 798 885
all 886
all 887
all 888
imp 889 186
imp 794 890
imp 779 891
imp 764 892
imp 747 893
all 894
all 895
all 896
all 897
all 898
all 899
all 900
all 901
hyp
mp 716 903 903
mp 902 904 903
intro 905
intro 906
= 8 364
imp 908 89
all 909
imp 910 89
imp 831 186
imp 815 912
all 913
all 914
imp 911 915
all 916
* 563 690
s 918
= 665 919
imp 920 89
all 921
imp 922 89
* 1 919
+ 924 112
= 822 925
imp 926 89
all 927
imp 928 89
imp 929 89
imp 923 930
imp 931 89
* 563 512
s 933
= 7 934
imp 935 89
all 936
imp 937 89
* 1 934
+ 939 5
= 519 940
imp 941 89
all 942
imp 943 89
imp 944 89
imp 938 945
imp 946 89
= 665 5
imp 948 89
all 949
imp 950 89
imp 947 951
imp 932 952
s 512
* 954 822
s 955
= 169 956
imp 957 89
all 958
imp 959 89
* 1 956
+ 961 17
= 799 962
imp 963 89
all 964
imp 965 89
imp 966 89
imp 960 967
imp 968 89
* 954 519
s 970
= 7 971
imp 972 89
all 973
imp 974 89
* 1 971
+ 976 5
= 690 977
imp 978 89
all 979
imp 980 89
imp 981 89
imp 975 982
imp 983 89
imp 984 186
imp 969 985
all 986
= 128 127
imp 988 89
all 989
imp 990 89
spec 916 112 903
spec 92 112 903
mp 991 992 993
spec 987 5 994
spec 953 1 995
mp 779 996 903
mp 794 997 903
intro 998
= 7 364
imp 1000 89
all 1001
imp 1002 89
s 283
* 1004 799
s 1005
= 169 1006
imp 1007 89
all 1008
imp 1009 89
* 1 1006
+ 1011 17
= 806 1012
imp 1013 89
all 1014
imp 1015 89
imp 1016 89
imp 1010 1017
imp 1018 89
* 1004 690
s 1020
= 7 1021
imp 1022 89
all 1023
imp 1024 89
* 1 1021
+ 1026 5
= 822 1027
imp 1028 89
all 1029
imp 1030 89
imp 1031 89
imp 1025 1032
imp 1033 89
imp 1034 186
imp 1019 1035
all 1036
all 1037
imp 1003 1038
imp 916 1039
all 1040
= 2 127
imp 1042 89
all 1043
imp 1044 89
* 51 822
s 1046
= 169 1047
imp 1048 89
all 1049
imp 1050 89
* 1 1047
+ 1052 17
= 799 1053
imp 1054 89
all 1055
imp 1056 89
imp 1057 89
imp 1051 1058
imp 1059 89
= 7 734
imp 1061 89
all 1062
imp 1063 89
+ 739 5
= 690 1065
imp 1066 89
all 1067
imp 1068 89
imp 1069 89
imp 1064 1070
imp 1071 89
imp 1072 186
imp 1060 1073
all 1074
all 1075
imp 1045 1076
ind 916
= 749 734
imp 1079 89
all 1080
imp 1081 89
+ 739 51
= 690 1083
imp 1084 89
all 1085
imp 1086 89
imp 1087 89
imp 1082 1088
imp 1089 89
* 51 690
s 1091
= 749 1092
imp 1093 89
all 1094
imp 1095 89
* 1 1092
+ 1097 51
= 822 1098
imp 1099 89
all 1100
imp 1101 89
imp 1102 89
imp 1096 1103
imp 1104 89
= 7 1092
imp 1106 89
all 1107
imp 1108 89
+ 1097 5
= 822 1110
imp 1111 89
all 1112
imp 1113 89
imp 1114 89
imp 1109 1115
imp 1116 89
= 51 1
imp 1117 1118
imp 1105 1119
= 7 1047
imp 1121 89
all 1122
imp 1123 89
+ 1052 5
= 799 1125
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
imp 1124 1130
imp 1131 89
imp 1132 104
imp 1060 1133
all 1134
= 7 801
imp 1136 89
all 1137
imp 1138 89
+ 807 5
= 806 1140
imp 1141 89
all 1142
imp 1143 89
imp 1144 89
imp 1139 1145
imp 1146 89
imp 1147 104
imp 815 1148
all 1149
all 1150
= 847 462
imp 1152 89
all 1153
imp 1154 89
imp 1155 89
imp 460 1156
imp 1157 89
= 847 617
imp 1159 89
all 1160
imp 1161 89
imp 1162 89
imp 616 1163
imp 1164 89
imp 1165 104
imp 1158 1166
all 1167
all 1168
all 1169
spec 630 519 903
spec 1170 512 1171
spec 1151 0 1172
spec 1135 51 1173
spec 1120 1 1174
mp 1090 1175 903
mp 1072 1176 903
= 7 51
imp 1178 89
all 1179
imp 1180 89
= 216 1047
imp 1182 89
all 1183
imp 1184 89
+ 1052 0
= 799 1186
imp 1187 89
all 1188
imp 1189 89
imp 1190 89
imp 1185 1191
imp 1192 89
* 51 799
s 1194
= 216 1195
imp 1196 89
all 1197
imp 1198 89
* 1 1195
+ 1200 0
= 806 1201
imp 1202 89
all 1203
imp 1204 89
imp 1205 89
imp 1199 1206
imp 1207 89
= 7 1195
imp 1209 89
all 1210
imp 1211 89
+ 1200 5
= 806 1213
imp 1214 89
all 1215
imp 1216 89
imp 1217 89
imp 1212 1218
imp 1219 89
= 0 1
imp 1220 1221
imp 1208 1222
* 51 806
s 1224
= 169 1225
imp 1226 89
all 1227
imp 1228 89
* 1 1225
+ 1230 17
= 847 1231
imp 1232 89
all 1233
imp 1234 89
imp 1235 89
imp 1229 1236
imp 1237 89
= 7 1225
imp 1239 89
all 1240
imp 1241 89
+ 1230 5
= 847 1243
imp 1244 89
all 1245
imp 1246 89
imp 1247 89
imp 1242 1248
imp 1249 89
imp 1250 104
imp 1238 1251
all 1252
* 283 847
s 1254
= 169 1255
imp 1256 89
all 1257
imp 1258 89
v n13
* 1 1255
+ 1261 17
= 1260 1262
imp 1263 89
all 1264
imp 1265 89
imp 1266 89
imp 1259 1267
imp 1268 89
= 7 1255
imp 1270 89
all 1271
imp 1272 89
+ 1261 5
= 1260 1274
imp 1275 89
all 1276
imp 1277 89
imp 1278 89
imp 1273 1279
imp 1280 89
imp 1281 104
imp 1269 1282
all 1283
all 1284
v n14
= 1286 462
imp 1287 89
all 1288
imp 1289 89
imp 1290 89
imp 460 1291
imp 1292 89
= 1286 617
imp 1294 89
all 1295
imp 1296 89
imp 1297 89
imp 616 1298
imp 1299 89
imp 1300 104
imp 1293 1301
all 1302
all 1303
all 1304
spec 630 822 903
spec 1305 690 1306
spec 1285 0 1307
spec 1253 0 1308
spec 1223 5 1309
mp 1193 1310 903
mp 1060 1311 903
spec 220 0 903
subst 1181 0 5 1312 1313
subst 951 51 1 1177 1314
intro 1315
intro 1316
gen 1317
gen 1318
intro 1319
mp 1077 1078 1320
* 561 806
s 1322
= 7 1323
imp 1324 89
all 1325
imp 1326 89
* 1 1323
+ 1328 5
= 847 1329
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
imp 1327 1334
imp 1335 89
imp 1336 89
all 1337
* 168 847
s 1339
= 7 1340
imp 1341 89
all 1342
imp 1343 89
* 1 1340
+ 1345 5
= 1260 1346
imp 1347 89
all 1348
imp 1349 89
imp 1350 89
imp 1344 1351
imp 1352 89
imp 1353 89
all 1354
imp 1355 89
= 1286 318
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
imp 307 1361
imp 1362 89
imp 1363 89
all 1364
imp 1365 89
all 1366
spec 335 799 903
spec 1367 822 1368
spec 1356 17 1369
= 665 17
imp 1371 89
all 1372
imp 1373 89
* 563 799
s 1375
= 7 1376
imp 1377 89
all 1378
imp 1379 89
* 1 1376
+ 1381 5
= 806 1382
imp 1383 89
all 1384
imp 1385 89
imp 1386 89
imp 1380 1387
imp 1388 89
imp 1389 89
all 1390
* 168 806
s 1392
= 7 1393
imp 1394 89
all 1395
imp 1396 89
* 1 1393
+ 1398 5
= 847 1399
imp 1400 89
all 1401
imp 1402 89
imp 1403 89
imp 1397 1404
imp 1405 89
imp 1406 89
all 1407
imp 1408 89
= 1260 318
imp 1410 89
all 1411
imp 1412 89
imp 1413 89
imp 307 1414
imp 1415 89
imp 1416 89
all 1417
imp 1418 89
all 1419
spec 335 822 903
spec 1420 690 1421
spec 1409 112 1422
= 7 822
imp 1424 89
all 1425
imp 1426 89
* 822 112
+ 5 1428
s 1429
+ 1430 1
s 954
* 1432 1260
s 1433
= 1431 1434
imp 1435 89
all 1436
imp 1437 89
* 1 1434
+ 1439 1429
= 1286 1440
imp 1441 89
all 1442
imp 1443 89
imp 1444 89
imp 1438 1445
imp 1446 89
* 17 822
s 1448
+ 1449 1
* 1432 806
s 1451
= 1450 1452
imp 1453 89
all 1454
imp 1455 89
* 1 1452
+ 1457 1448
= 847 1458
imp 1459 89
all 1460
imp 1461 89
imp 1462 89
imp 1456 1463
imp 1464 89
imp 1465 89
imp 1447 1466
imp 1467 89
imp 1468 89
imp 1427 1469
imp 1470 89
imp 1471 89
all 1472
* 563 847
s 1474
= 169 1475
imp 1476 89
all 1477
imp 1478 89
* 1 1475
+ 1480 17
= 1260 1481
imp 1482 89
all 1483
imp 1484 89
imp 1485 89
imp 1479 1486
imp 1487 89
+ 563 1
= 1489 822
imp 1490 89
all 1491
imp 1492 89
+ 954 1
= 1494 799
imp 1495 89
all 1496
imp 1497 89
* 954 1260
s 1499
= 665 1500
imp 1501 89
all 1502
imp 1503 89
* 1 1500
+ 1505 112
= 1286 1506
imp 1507 89
all 1508
imp 1509 89
imp 1510 89
imp 1504 1511
imp 1512 89
* 954 806
s 1514
= 7 1515
imp 1516 89
all 1517
imp 1518 89
* 1 1515
+ 1520 5
= 847 1521
imp 1522 89
all 1523
imp 1524 89
imp 1525 89
imp 1519 1526
imp 1527 89
= 7 799
imp 1529 89
all 1530
imp 1531 89
* 799 127
+ 5 1533
s 1534
+ 1535 1
s 519
s 1537
* 1538 1286
s 1539
= 1536 1540
imp 1541 89
all 1542
imp 1543 89
v n15
* 1 1540
+ 1546 1534
= 1545 1547
imp 1548 89
all 1549
imp 1550 89
imp 1551 89
imp 1544 1552
imp 1553 89
* 17 799
s 1555
+ 1556 1
* 1538 847
s 1558
= 1557 1559
imp 1560 89
all 1561
imp 1562 89
* 1 1559
+ 1564 1555
= 1260 1565
imp 1566 89
all 1567
imp 1568 89
imp 1569 89
imp 1563 1570
imp 1571 89
imp 1572 89
imp 1554 1573
imp 1574 89
imp 1575 89
imp 1532 1576
imp 1577 89
imp 1578 89
all 1579
imp 1580 89
imp 1528 1581
imp 1513 1582
imp 1498 1583
+ 1537 1
= 1585 806
imp 1586 89
all 1587
imp 1588 89
* 1537 1286
s 1590
= 169 1591
imp 1592 89
all 1593
imp 1594 89
* 1 1591
+ 1596 17
= 1545 1597
imp 1598 89
all 1599
imp 1600 89
imp 1601 89
imp 1595 1602
imp 1603 89
* 1537 847
s 1605
= 7 1606
imp 1607 89
all 1608
imp 1609 89
* 1 1606
+ 1611 5
= 1260 1612
imp 1613 89
all 1614
imp 1615 89
imp 1616 89
imp 1610 1617
imp 1618 89
= 7 806
imp 1620 89
all 1621
imp 1622 89
* 806 112
+ 5 1624
s 1625
+ 1626 1
s 690
s 1628
* 1629 1545
s 1630
= 1627 1631
imp 1632 89
all 1633
imp 1634 89
v n16
* 1 1631
+ 1637 1625
= 1636 1638
imp 1639 89
all 1640
imp 1641 89
imp 1642 89
imp 1635 1643
imp 1644 89
* 17 806
s 1646
+ 1647 1
* 1629 1260
s 1649
= 1648 1650
imp 1651 89
all 1652
imp 1653 89
* 1 1650
+ 1655 1646
= 1286 1656
imp 1657 89
all 1658
imp 1659 89
imp 1660 89
imp 1654 1661
imp 1662 89
imp 1663 89
imp 1645 1664
imp 1665 89
imp 1666 89
imp 1623 1667
imp 1668 89
imp 1669 89
all 1670
imp 1671 89
imp 1619 1672
imp 1604 1673
imp 1589 1674
all 1675
= 665 847
imp 1677 89
all 1678
imp 1679 89
* 283 1545
s 1681
= 169 1682
imp 1683 89
all 1684
imp 1685 89
* 1 1682
+ 1687 17
= 1636 1688
imp 1689 89
all 1690
imp 1691 89
imp 1692 89
imp 1686 1693
imp 1694 89
* 283 1260
s 1696
= 7 1697
imp 1698 89
all 1699
imp 1700 89
* 1 1697
+ 1702 5
= 1286 1703
imp 1704 89
all 1705
imp 1706 89
imp 1707 89
imp 1701 1708
imp 1709 89
= 7 847
imp 1711 89
all 1712
imp 1713 89
* 847 112
+ 5 1715
s 1716
+ 1717 1
* 840 1636
s 1719
= 1718 1720
imp 1721 89
all 1722
imp 1723 89
v n17
* 1 1720
+ 1726 1716
= 1725 1727
imp 1728 89
all 1729
imp 1730 89
imp 1731 89
imp 1724 1732
imp 1733 89
* 17 847
s 1735
+ 1736 1
* 840 1286
s 1738
= 1737 1739
imp 1740 89
all 1741
imp 1742 89
* 1 1739
+ 1744 1735
= 1545 1745
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
imp 1743 1750
imp 1751 89
imp 1752 89
imp 1734 1753
imp 1754 89
imp 1755 89
imp 1714 1756
imp 1757 89
imp 1758 89
all 1759
imp 1760 89
imp 1710 1761
imp 1695 1762
imp 1680 1763
all 1764
all 1765
spec 1766 127 903
spec 1676 5 1767
spec 1584 1 1768
mp 1493 1769 903
mp 1488 1770 903
mp 1389 1771 903
= 1489 127
imp 1773 89
all 1774
imp 1775 89
= 1494 5
imp 1777 89
all 1778
imp 1779 89
* 5 690
= 562 1452
imp 1782 89
all 1783
imp 1784 89
+ 1457 127
= 847 1786
imp 1787 89
all 1788
imp 1789 89
imp 1790 89
imp 1785 1791
imp 1792 89
* 112 799
s 1794
+ 1795 1
= 1796 1559
imp 1797 89
all 1798
imp 1799 89
+ 1564 1794
= 1260 1801
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
imp 1800 1806
imp 1807 89
= 7 1559
imp 1809 89
all 1810
imp 1811 89
+ 1564 5
= 1260 1813
imp 1814 89
all 1815
imp 1816 89
imp 1817 89
imp 1812 1818
imp 1819 89
= 1448 1
imp 1820 1821
imp 1808 1822
= 169 1650
imp 1824 89
all 1825
imp 1826 89
+ 1655 17
= 1286 1828
imp 1829 89
all 1830
imp 1831 89
imp 1832 89
imp 1827 1833
imp 1834 89
= 7 1650
imp 1836 89
all 1837
imp 1838 89
+ 1655 5
= 1286 1840
imp 1841 89
all 1842
imp 1843 89
imp 1844 89
imp 1839 1845
imp 1846 89
imp 1847 104
imp 1835 1848
all 1849
* 283 1286
s 1851
= 169 1852
imp 1853 89
all 1854
imp 1855 89
* 1 1852
+ 1857 17
= 1545 1858
imp 1859 89
all 1860
imp 1861 89
imp 1862 89
imp 1856 1863
imp 1864 89
= 7 1852
imp 1866 89
all 1867
imp 1868 89
+ 1857 5
= 1545 1870
imp 1871 89
all 1872
imp 1873 89
imp 1874 89
imp 1869 1875
imp 1876 89
imp 1877 104
imp 1865 1878
all 1879
all 1880
= 1636 462
imp 1882 89
all 1883
imp 1884 89
imp 1885 89
imp 460 1886
imp 1887 89
= 1636 617
imp 1889 89
all 1890
imp 1891 89
imp 1892 89
imp 616 1893
imp 1894 89
imp 1895 104
imp 1888 1896
all 1897
all 1898
all 1899
spec 630 806 903
spec 1900 799 1901
spec 1881 563 1902
spec 1850 1781 1903
spec 1823 112 1904
mp 1465 1905 903
mp 1793 1906 903
= 7 1794
imp 1908 89
all 1909
imp 1910 89
* 690 17
+ 1 1912
= 1489 1434
imp 1914 89
all 1915
imp 1916 89
+ 1439 364
= 1286 1918
imp 1919 89
all 1920
imp 1921 89
imp 1922 89
imp 1917 1923
imp 1924 89
+ 17 1533
s 1926
+ 1927 1
= 1928 1540
imp 1929 89
all 1930
imp 1931 89
+ 1546 1926
= 1545 1933
imp 1934 89
all 1935
imp 1936 89
imp 1937 89
imp 1932 1938
imp 1939 89
= 7 1540
imp 1941 89
all 1942
imp 1943 89
+ 1546 5
= 1545 1945
imp 1946 89
all 1947
imp 1948 89
imp 1949 89
imp 1944 1950
imp 1951 89
= 1429 1
imp 1952 1953
imp 1940 1954
= 169 1631
imp 1956 89
all 1957
imp 1958 89
+ 1637 17
= 1636 1960
imp 1961 89
all 1962
imp 1963 89
imp 1964 89
imp 1959 1965
imp 1966 89
= 7 1631
imp 1968 89
all 1969
imp 1970 89
+ 1637 5
= 1636 1972
imp 1973 89
all 1974
imp 1975 89
imp 1976 89
imp 1971 1977
imp 1978 89
imp 1979 104
imp 1967 1980
all 1981
* 283 1636
s 1983
= 169 1984
imp 1985 89
all 1986
imp 1987 89
* 1 1984
+ 1989 17
= 1725 1990
imp 1991 89
all 1992
imp 1993 89
imp 1994 89
imp 1988 1995
imp 1996 89
= 7 1984
imp 1998 89
all 1999
imp 2000 89
+ 1989 5
= 1725 2002
imp 2003 89
all 2004
imp 2005 89
imp 2006 89
imp 2001 2007
imp 2008 89
imp 2009 104
imp 1997 2010
all 2011
all 2012
v n18
= 2014 462
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
imp 460 2019
imp 2020 89
= 2014 617
imp 2022 89
all 2023
imp 2024 89
imp 2025 89
imp 616 2026
imp 2027 89
imp 2028 104
imp 2021 2029
all 2030
all 2031
all 2032
spec 630 1260 903
spec 2033 847 2034
spec 2013 563 2035
spec 1982 1913 2036
spec 1955 127 2037
mp 1447 2038 903
mp 1925 2039 903
* 283 822
+ 2041 1
= 2042 1448
imp 2043 89
all 2044
imp 2045 89
= 1431 2041
imp 2047 89
all 2048
imp 2049 89
* 561 799
= 1928 2051
imp 2052 89
all 2053
imp 2054 89
+ 2051 1
= 2056 5
imp 2057 89
all 2058
imp 2059 89
= 1928 5
imp 2061 89
all 2062
imp 2063 89
imp 2060 2064
imp 2055 2065
* 806 364
+ 112 2067
s 2068
+ 2069 1
= 2070 17
imp 2071 89
all 2072
imp 2073 89
= 2070 5
imp 2075 89
all 2076
imp 2077 89
imp 108 2078
imp 2074 2079
all 2080
* 168 690
s 1913
spec 125 2083 903
spec 2081 2082 2084
spec 2066 1781 2085
= 1431 1430
imp 2087 89
all 2088
imp 2089 89
= 1928 1927
imp 2091 89
all 2092
imp 2093 89
imp 2064 2064
imp 2094 2095
spec 2081 2083 2084
spec 2096 2082 2097
= 2083 2083
= 1430 1
imp 2100 2064
spec 110 2083 903
spec 2101 2083 2102
refl 2083
law 2104
mp 2099 2103 2105
mp 2090 2098 2106
+ 822 1428
+ 2108 1
= 2109 2041
imp 2110 89
all 2111
imp 2112 89
= 1431 2108
imp 2114 89
all 2115
imp 2116 89
+ 799 1533
= 1928 2118
imp 2119 89
all 2120
imp 2121 89
+ 2118 1
= 2123 5
imp 2124 89
all 2125
imp 2126 89
imp 2127 2064
imp 2122 2128
+ 690 1912
spec 2081 2130 2084
spec 2129 2082 2131
+ 1428 1
= 2133 1428
imp 2134 89
all 2135
imp 2136 89
= 169 799
imp 2138 89
all 2139
imp 2140 89
+ 1533 1
= 2142 5
imp 2143 89
all 2144
imp 2145 89
+ 799 5
= 1928 2147
imp 2148 89
all 2149
imp 2150 89
imp 2146 2151
imp 2141 2152
= 665 806
imp 2154 89
all 2155
imp 2156 89
+ 112 17
s 2158
+ 2159 1
+ 806 5
= 2160 2161
imp 2162 89
all 2163
imp 2164 89
imp 108 2165
imp 2157 2166
all 2167
spec 731 1 903
spec 730 690 2169
spec 2168 1912 2170
spec 2153 1912 2171
mp 1427 2172 903
spec 92 1912 903
mp 2137 2173 2174
mp 2117 2132 2175
= 2130 2082
= 2108 1
imp 2178 2127
spec 110 2130 903
spec 2179 2082 2180
* 17 690
+ 2182 690
= 1 2041
= 2041 1
+ 51 17
* 2186 690
+ 51 112
* 2188 822
= 2189 1
+ 690 2182
+ 822 1
+ 1 822
= 2192 2193
spec 15 690 903
spec 2194 2182 2195
+ 1091 2182
* 112 822
+ 1046 2198
+ 1 2198
= 2199 2200
spec 56 690 903
refl 2197
law 2203
subst 2201 1091 690 2202 2204
* 2188 1
+ 55 238
= 2206 2207
+ 51 5
* 2209 1
+ 55 59
= 2210 2211
all 2212
spec 80 51 903
spec 2213 17 2214
spec 2208 690 2215
subst 2190 2197 2191 2205 2216
subst 2190 2191 2183 2196 2217
* 1 822
= 2041 2219
= 283 1
+ 17 51
+ 1 112
= 113 2223
spec 15 17 903
spec 2224 51 2225
+ 112 51
= 1 2227
= 2227 1
+ 17 0
s 2230
+ 112 0
s 2232
= 2233 193
add0 17
law 2235
refl 2231
law 2237
subst 2234 2230 17 2236 2238
addS 17 0
law 2240
subst 2229 2231 168 2239 2241
refl 2222
law 2243
subst 2228 2222 168 2242 2244
subst 2221 2222 2186 2226 2245
refl 2082
law 2247
subst 2220 168 2186 2246 2248
subst 2185 2187 2183 2218 2249
subst 2184 2082 2183 2250 2248
= 2108 2192
* 822 1
= 2253 2219
spec 66 690 903
spec 2254 17 2255
refl 2130
law 2257
subst 2252 1912 2182 2256 2258
subst 2178 2191 2183 2196 2259
subst 2178 2183 2082 2251 2260
mp 2177 2181 2261
mp 2113 2176 2262
mp 2050 2107 2263
mp 2050 2086 2264
= 2192 822
imp 2266 89
all 2267
imp 2268 89
+ 799 1
= 2270 5
imp 2271 89
all 2272
imp 2273 89
= 2056 148
imp 2275 89
all 2276
imp 2277 89
imp 2274 2278
imp 720 2279
* 563 17
+ 2281 1
* 127 5
= 2282 2283
imp 2284 89
all 2285
imp 2286 89
imp 108 2287
imp 1776 2288
all 2289
= 1494 112
imp 2291 89
all 2292
imp 2293 89
* 954 17
+ 2295 1
= 2296 148
imp 2297 89
all 2298
imp 2299 89
imp 108 2300
imp 2294 2301
all 2302
all 2303
spec 157 168 903
spec 2304 5 2305
spec 2290 690 2306
spec 2280 690 2307
= 169 1515
imp 2309 89
all 2310
imp 2311 89
+ 1520 17
= 847 2313
imp 2314 89
all 2315
imp 2316 89
imp 2317 89
imp 2312 2318
imp 2319 89
= 562 1591
imp 2321 89
all 2322
imp 2323 89
+ 1596 127
= 1545 2325
imp 2326 89
all 2327
imp 2328 89
imp 2329 89
imp 2324 2330
imp 2331 89
= 562 5
imp 2333 89
all 2334
imp 2335 89
imp 1619 2336
imp 2332 2337
* 1628 1545
s 2339
= 169 2340
imp 2341 89
all 2342
imp 2343 89
* 1 2340
+ 2345 17
= 1636 2346
imp 2347 89
all 2348
imp 2349 89
imp 2350 89
imp 2344 2351
imp 2352 89
* 1628 1260
s 2354
= 7 2355
imp 2356 89
all 2357
imp 2358 89
* 1 2355
+ 2360 5
= 1286 2361
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
imp 2359 2366
imp 2367 89
imp 2368 186
imp 2353 2369
all 2370
+ 512 1
= 2372 799
imp 2373 89
all 2374
imp 2375 89
= 2372 954
imp 2377 89
all 2378
imp 2379 89
+ 519 1
= 2381 1537
imp 2382 89
all 2383
imp 2384 89
= 1585 5
imp 2386 89
all 2387
imp 2388 89
= 2381 5
imp 2390 89
all 2391
imp 2392 89
imp 2389 2393
imp 2385 2394
+ 690 1
= 2396 17
imp 2397 89
all 2398
imp 2399 89
= 2396 5
imp 2401 89
all 2402
imp 2403 89
imp 108 2404
imp 2400 2405
all 2406
spec 125 364 903
spec 2407 563 2408
spec 2395 822 2409
spec 102 364 903
mp 2380 2410 2411
mp 1498 2412 903
mp 2376 903 2413
spec 2371 17 2414
spec 2338 5 2415
mp 1513 2416 903
mp 2320 2417 903
mp 1374 2308 2418
spec 92 690 903
mp 2269 2419 2420
mp 2046 2265 2421
subst 1911 1913 127 2040 2422
subst 1780 1781 112 1907 2423
intro 2424
mp 1465 903 903
intro 2426
intro 2427
mp 1467 903 2428
intro 2429
dne 2430
mp 1465 2425 2431
intro 2432
mp 1447 903 903
intro 2434
intro 2435
mp 1467 903 2436
intro 2437
dne 2438
mp 1447 2433 2439
intro 2440
mp 1468 903 903
intro 2442
intro 2443
mp 1470 903 2444
intro 2445
dne 2446
mp 1468 2441 2447
intro 2448
mp 1427 903 903
intro 2450
intro 2451
mp 1470 903 2452
intro 2453
dne 2454
mp 1427 2449 2455
intro 2456
mp 1471 2457 903
mp 1776 903 2458
intro 2459
gen 2460
mp 1473 1772 2461
intro 2462
dne 2463
mp 720 903 2464
intro 2465
gen 2466
mp 1391 1423 2467
intro 2468
dne 2469
mp 1374 903 2470
intro 2471
gen 2472
mp 1338 1370 2473
intro 2474
dne 2475
intro 2476
intro 2477
gen 2478
gen 2479
intro 2480
intro 2481
gen 2482
mp 1041 1321 2483
mp 917 999 2484
intro 2485
intro 2486
intro 2487
intro 2488
intro 2489
gen 2490
gen 2491
gen 2492
gen 2493
gen 2494
gen 2495
gen 2496
gen 2497
mp 902 907 2498
intro 2499
+ 561 17
+ 2501 1
= 2502 135
imp 2503 89
all 2504
imp 2505 89
= 722 2501
imp 2507 89
all 2508
imp 2509 89
+ 364 112
s 2511
+ 2512 1
+ 563 112
= 2513 2514
imp 2515 89
all 2516
imp 2517 89
+ 2514 1
= 2519 5
imp 2520 89
all 2521
imp 2522 89
= 2513 5
imp 2524 89
all 2525
imp 2526 89
imp 2523 2527
imp 2518 2528
+ 512 127
s 2530
+ 2531 1
= 2532 17
imp 2533 89
all 2534
imp 2535 89
= 2532 5
imp 2537 89
all 2538
imp 2539 89
imp 108 2540
imp 2536 2541
all 2542
+ 283 5
s 135
spec 125 2545 903
spec 2543 2544 2546
spec 2529 25 2547
= 2545 2544
= 721 1
imp 2550 2527
spec 110 2545 903
spec 2551 2544 2552
= 1 2501
s 128
= 562 2555
spec 11 112 903
spec 2556 5 2557
refl 2544
law 2559
subst 2554 2544 2545 2558 2560
mp 2549 2553 2561
mp 2510 2548 2562
+ 127 5
= 2519 2564
imp 2565 89
all 2566
imp 2567 89
imp 121 2568
imp 1776 2569
= 1494 364
imp 2571 89
all 2572
imp 2573 89
+ 954 17
+ 2575 1
= 2576 475
imp 2577 89
all 2578
imp 2579 89
imp 108 2580
imp 2574 2581
all 2582
= 1585 112
imp 2584 89
all 2585
imp 2586 89
+ 1537 17
+ 2588 1
= 2589 135
imp 2590 89
all 2591
imp 2592 89
imp 108 2593
imp 2587 2594
all 2595
all 2596
spec 144 283 903
spec 2597 17 2598
spec 2583 5 2599
spec 2570 1 2600
mp 720 2601 903
mp 108 2602 903
mp 2506 2563 2603
intro 2604
intro 2605
gen 2606
gen 2607
gen 2608
gen 2609
mp 732 2500 2610
intro 2611
imp 363 268
imp 229 2613
all 2614
+ 364 17
+ 2616 1
= 2617 5
imp 2618 89
all 2619
imp 2620 89
imp 2621 89
imp 2615 2622
imp 2623 89
imp 2624 89
imp 229 2625
imp 2626 89
imp 2627 89
all 2628
+ 512 112
+ 2630 1
= 2631 5
imp 2632 89
all 2633
imp 2634 89
imp 2635 89
imp 271 2636
imp 2637 89
imp 2638 89
imp 229 2639
imp 2640 89
imp 2641 89
all 2642
imp 2643 89
spec 281 113 903
spec 2644 5 2645
* 563 5
s 2647
= 562 2648
imp 2649 89
all 2650
imp 2651 89
* 1 2648
+ 2653 127
= 17 2654
imp 2655 89
all 2656
imp 2657 89
imp 2658 89
imp 2652 2659
imp 2660 89
= 169 519
imp 2662 89
all 2663
imp 2664 89
s 2082
= 7 2666
imp 2667 89
all 2668
imp 2669 89
* 1 2666
+ 2671 5
= 822 2672
imp 2673 89
all 2674
imp 2675 89
imp 2676 89
imp 2670 2677
imp 2678 89
imp 2679 325
imp 2665 2680
all 2681
all 2682
imp 2683 89
imp 2661 2684
imp 2685 89
imp 2686 89
all 2687
imp 2688 89
imp 2689 89
all 2690
imp 2691 89
imp 699 650
imp 683 2693
all 2694
all 2695
imp 2696 89
all 2697
+ 364 1
= 2699 5
imp 2700 89
all 2701
imp 2702 89
imp 911 268
imp 229 2704
all 2705
= 2372 5
imp 2707 89
all 2708
imp 2709 89
imp 2679 650
imp 2665 2711
all 2712
all 2713
imp 2714 89
all 2715
imp 2716 89
imp 2710 2717
imp 2706 2718
imp 229 2719
* 168 822
s 2721
= 7 2722
imp 2723 89
all 2724
imp 2725 89
* 1 2722
+ 2727 5
= 799 2728
imp 2729 89
all 2730
imp 2731 89
imp 2732 89
imp 2726 2733
imp 2734 89
imp 2735 650
imp 511 2736
all 2737
all 2738
imp 2739 89
all 2740
imp 2741 89
imp 2393 2742
imp 271 2743
imp 229 2744
all 2745
= 806 521
imp 2747 89
all 2748
imp 2749 89
imp 2750 89
imp 518 2751
imp 2752 89
imp 2753 650
imp 511 2754
all 2755
all 2756
imp 2757 89
all 2758
imp 2759 89
imp 2404 2760
imp 271 2761
imp 229 2762
all 2763
all 2764
spec 663 127 903
spec 2765 112 2766
spec 2746 17 2767
spec 2720 1 2768
mp 229 2769 903
mp 2615 2770 903
= 2699 2616
imp 2772 89
all 2773
imp 2774 89
= 2372 2630
imp 2776 89
all 2777
imp 2778 89
imp 2635 2710
imp 2779 2780
= 2381 17
imp 2782 89
all 2783
imp 2784 89
imp 108 2393
imp 2785 2786
all 2787
spec 125 127 903
spec 2788 2564 2789
spec 2781 1 2790
= 2564 2564
spec 2773 5 903
refl 2564
law 2794
mp 2792 2793 2795
intro 2796
mp 2775 2791 2797
mp 2621 2798 903
mp 2703 2771 2799
* 954 5
s 2801
= 1489 2802
imp 2803 89
all 2804
imp 2805 89
* 1 2802
+ 2807 364
= 17 2808
imp 2809 89
all 2810
imp 2811 89
imp 2812 89
imp 2806 2813
imp 2814 89
= 169 690
imp 2816 89
all 2817
imp 2818 89
imp 2735 325
imp 2819 2820
all 2821
all 2822
imp 2823 89
imp 2815 2824
imp 2825 89
imp 2826 89
all 2827
imp 2828 89
imp 2829 89
all 2830
imp 2831 89
* 563 112
s 2833
= 562 2834
imp 2835 89
all 2836
imp 2837 89
* 1 2834
+ 2839 127
= 5 2840
imp 2841 89
all 2842
imp 2843 89
imp 2844 89
imp 2838 2845
imp 2846 89
= 7 381
imp 2848 89
all 2849
imp 2850 89
* 1 381
+ 2852 5
= 127 2853
imp 2854 89
all 2855
imp 2856 89
imp 2857 89
imp 2851 2858
imp 2859 89
= 112 2853
imp 2861 89
all 2862
imp 2863 89
imp 2864 89
imp 2851 2865
imp 2866 89
imp 2860 2867
imp 2665 2868
all 2869
all 2870
imp 2871 89
imp 2847 2872
imp 2873 89
imp 2874 89
all 2875
imp 911 416
imp 229 2877
all 2878
= 8 512
imp 2880 89
all 2881
imp 2882 89
imp 2883 497
imp 229 2884
all 2885
* 954 127
s 2887
= 169 2888
imp 2889 89
all 2890
imp 2891 89
* 1 2888
+ 2893 17
= 5 2894
imp 2895 89
all 2896
imp 2897 89
imp 2898 89
imp 2892 2899
imp 2900 89
= 364 521
imp 2902 89
all 2903
imp 2904 89
imp 2905 89
imp 518 2906
imp 2907 89
imp 2908 535
imp 2819 2909
all 2910
all 2911
imp 2912 89
imp 2901 2913
imp 2914 89
imp 2915 89
all 2916
imp 2917 89
imp 264 2918
imp 2886 2919
imp 493 2920
imp 264 368
imp 229 2922
all 2923
= 169 384
imp 2925 89
all 2926
imp 2927 89
* 1 384
+ 2929 17
= 5 2930
imp 2931 89
all 2932
imp 2933 89
imp 2934 89
imp 2928 2935
imp 2936 89
= 512 692
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
imp 689 2942
imp 2943 89
= 112 692
imp 2945 89
all 2946
imp 2947 89
imp 2948 89
imp 689 2949
imp 2950 89
imp 2944 2951
imp 511 2952
all 2953
all 2954
imp 2955 89
imp 2937 2956
imp 2957 89
imp 2958 89
all 2959
imp 2960 89
imp 363 2961
imp 2924 2962
imp 359 2963
all 2964
spec 551 1 903
spec 550 5 2966
spec 2965 112 2967
spec 2921 17 2968
mp 225 2969 903
mp 2879 2970 903
= 2631 17
imp 2972 89
all 2973
imp 2974 89
= 113 2630
imp 2976 89
all 2977
imp 2978 89
+ 519 127
= 128 2980
imp 2981 89
all 2982
imp 2983 89
+ 2980 1
= 2985 5
imp 2986 89
all 2987
imp 2988 89
imp 2989 635
imp 2984 2990
= 2699 17
imp 2992 89
all 2993
imp 2994 89
imp 108 2703
imp 2995 2996
all 2997
spec 125 17 903
spec 2998 2616 2999
spec 2991 5 3000
+ 17 364
= 3002 2616
spec 2977 364 903
spec 2224 364 2225
mp 3003 3004 3005
intro 3006
mp 2979 3001 3007
mp 2975 3008 903
mp 117 2971 3009
* 1537 5
s 3011
= 1494 3012
imp 3013 89
all 3014
imp 3015 89
* 1 3012
+ 3017 512
= 17 3018
imp 3019 89
all 3020
imp 3021 89
imp 3022 89
imp 3016 3023
imp 3024 89
= 169 822
imp 3026 89
all 3027
imp 3028 89
* 168 799
s 3030
= 7 3031
imp 3032 89
all 3033
imp 3034 89
* 1 3031
+ 3036 5
= 806 3037
imp 3038 89
all 3039
imp 3040 89
imp 3041 89
imp 3035 3042
imp 3043 89
imp 3044 325
imp 3029 3045
all 3046
all 3047
imp 3048 89
imp 3025 3049
imp 3050 89
imp 3051 89
all 3052
imp 3053 89
imp 3054 89
all 3055
imp 3056 89
spec 3055 1 903
imp 2679 2867
imp 2665 3059
all 3060
all 3061
imp 3062 89
imp 2847 3063
imp 3064 89
spec 2827 17 903
mp 2847 903 903
= 665 690
imp 3068 89
all 3069
imp 3070 89
* 283 512
s 3072
= 7 3073
imp 3074 89
all 3075
imp 3076 89
* 1 3073
+ 3078 5
= 364 3079
imp 3080 89
all 3081
imp 3082 89
imp 3083 89
imp 3077 3084
imp 3085 89
= 127 3079
imp 3087 89
all 3088
imp 3089 89
imp 3090 89
imp 3077 3091
imp 3092 89
imp 3086 3093
imp 3071 3094
= 364 692
imp 3096 89
all 3097
imp 3098 89
imp 3099 89
imp 689 3100
imp 3101 89
imp 2944 3102
imp 3029 3103
all 3104
spec 3105 5 903
spec 3095 1 3106
mp 2665 3107 903
s 2041
= 7 3109
imp 3110 89
all 3111
imp 3112 89
* 1 3109
+ 3114 5
= 799 3115
imp 3116 89
all 3117
imp 3118 89
imp 3119 89
imp 3113 3120
imp 3121 89
imp 3122 3086
imp 3071 3123
imp 3044 2944
imp 3029 3125
all 3126
spec 3127 5 903
spec 3124 1 3128
mp 2665 3129 903
mp 2679 3130 903
mp 2860 3108 3131
intro 3132
intro 3133
gen 3134
gen 3135
mp 3062 3067 3136
intro 3137
mp 3065 3066 3138
intro 3139
mp 2829 3058 3140
intro 3141
intro 3142
mp 2871 903 903
intro 3144
intro 3145
mp 2873 903 3146
intro 3147
dne 3148
mp 2871 3143 3149
intro 3150
intro 3067
intro 3152
mp 2873 903 3153
intro 3154
dne 3155
mp 2847 3151 3156
intro 3157
mp 2874 3158 903
mp 3057 903 3159
intro 3160
gen 3161
mp 2876 3010 3162
intro 3163
dne 3164
mp 2832 903 3165
intro 3166
gen 3167
mp 2698 2800 3168
intro 3169
dne 3170
intro 3171
mp 2621 903 903
intro 3173
intro 3174
mp 2623 903 3175
intro 3176
dne 3177
mp 2621 3172 3178
intro 3179
mp 2615 903 903
intro 3181
intro 3182
mp 2623 903 3183
intro 3184
dne 3185
mp 2615 3180 3186
intro 3187
mp 2624 903 903
intro 3189
intro 3190
mp 2626 903 3191
intro 3192
dne 3193
mp 2624 3188 3194
intro 3195
mp 229 903 903
intro 3197
intro 3198
mp 2626 903 3199
intro 3200
dne 3201
mp 229 3196 3202
intro 3203
mp 2627 3204 903
mp 2692 903 3205
intro 3206
gen 3207
mp 2629 2646 3208
intro 3209
dne 3210
gen 3211
gen 3212
gen 3213
gen 3214
mp 716 2612 3215
intro 3216
= 169 127
imp 3218 89
all 3219
imp 3220 89
imp 699 2867
imp 3221 3222
all 3223
all 3224
imp 3225 89
all 3226
imp 3227 89
imp 264 3228
all 3229
= 25 17
imp 3231 89
all 3232
imp 3233 89
spec 3229 5 903
spec 92 5 903
mp 3234 3235 3236
intro 3237
= 169 561
imp 3239 89
all 3240
imp 3241 89
imp 3242 3222
all 3243
all 3244
imp 3245 89
all 3246
imp 3247 89
imp 423 3248
imp 3229 3249
all 3250
= 2 17
imp 3252 89
all 3253
imp 3254 89
= 169 0
imp 3256 89
all 3257
imp 3258 89
imp 3259 651
all 3260
all 3261
imp 3262 89
all 3263
imp 3264 89
imp 3255 3265
ind 3229
= 512 2853
imp 3268 89
all 3269
imp 3270 89
imp 3271 89
imp 2851 3272
imp 3273 89
= 0 318
imp 3275 89
all 3276
imp 3277 89
imp 3278 89
imp 307 3279
imp 3280 89
imp 3274 3281
imp 3259 3282
all 3283
all 3284
spec 3263 0 903
= 169 17
imp 3287 89
all 3288
imp 3289 89
spec 181 5 903
= 665 0
imp 3292 89
all 3293
imp 3294 89
imp 97 951
imp 3295 3296
= 562 17
imp 3298 89
all 3299
imp 3300 89
imp 108 2336
imp 3301 3302
all 3303
spec 125 6 903
spec 3304 0 3305
spec 3297 5 3306
mp 3259 3307 903
spec 97 5 903
mp 3255 3308 3309
mp 3290 3291 3310
intro 3311
dne 3312
intro 3313
intro 3314
gen 3315
gen 3316
mp 3285 3286 3317
intro 3318
intro 3319
mp 3266 3267 3320
mp 264 903 903
= 169 563
imp 3323 89
all 3324
imp 3325 89
imp 2679 535
imp 3326 3327
all 3328
all 3329
imp 3330 89
all 3331
imp 3332 89
= 519 3079
imp 3334 89
all 3335
imp 3336 89
imp 3337 89
imp 3077 3338
imp 3339 89
imp 3340 89
all 3341
imp 699 89
all 3343
imp 3344 89
= 822 318
imp 3346 89
all 3347
imp 3348 89
imp 3349 89
imp 307 3350
imp 3351 89
imp 3352 89
all 3353
imp 3354 89
all 3355
spec 335 364 903
spec 3356 127 3357
spec 3345 5 3358
= 169 954
imp 3360 89
all 3361
imp 3362 89
imp 2735 2951
imp 3363 3364
all 3365
all 3366
imp 3367 89
all 3368
imp 3369 89
= 169 781
imp 3371 89
all 3372
imp 3373 89
+ 786 17
= 5 3375
imp 3376 89
all 3377
imp 3378 89
imp 3379 89
imp 3374 3380
imp 3381 89
imp 3102 2951
imp 683 3383
all 3384
all 3385
imp 3386 89
imp 3382 3387
imp 3388 89
imp 3389 89
all 3390
= 216 364
imp 3392 89
all 3393
imp 3394 89
= 59 512
imp 3396 89
all 3397
imp 3398 89
imp 911 3399
imp 229 3400
all 3401
= 169 934
imp 3403 89
all 3404
imp 3405 89
+ 939 17
= 5 3407
imp 3408 89
all 3409
imp 3410 89
imp 3411 89
imp 3406 3412
imp 3413 89
= 512 2672
imp 3415 89
all 3416
imp 3417 89
imp 3418 89
imp 2670 3419
imp 3420 89
= 112 2672
imp 3422 89
all 3423
imp 3424 89
imp 3425 89
imp 2670 3426
imp 3427 89
imp 3421 3428
imp 2665 3429
all 3430
all 3431
imp 3432 89
imp 3414 3433
imp 3434 89
imp 3435 89
all 3436
imp 3437 89
imp 911 3438
imp 3402 3439
imp 3395 3440
= 216 512
imp 3442 89
all 3443
imp 3444 89
= 59 519
imp 3446 89
all 3447
imp 3448 89
imp 264 3449
imp 229 3450
all 3451
* 283 519
s 3453
= 169 3454
imp 3455 89
all 3456
imp 3457 89
* 1 3454
+ 3459 17
= 5 3460
imp 3461 89
all 3462
imp 3463 89
imp 3464 89
imp 3458 3465
imp 3466 89
= 519 2728
imp 3468 89
all 3469
imp 3470 89
imp 3471 89
imp 2726 3472
imp 3473 89
= 112 2728
imp 3475 89
all 3476
imp 3477 89
imp 3478 89
imp 2726 3479
imp 3480 89
imp 3474 3481
imp 511 3482
all 3483
all 3484
imp 3485 89
imp 3467 3486
imp 3487 89
imp 3488 89
all 3489
imp 3490 89
imp 2883 3491
imp 3452 3492
imp 3445 3493
all 3494
= 690 521
imp 3496 89
all 3497
imp 3498 89
imp 3499 89
imp 518 3500
imp 3501 89
imp 3502 535
imp 511 3503
all 3504
all 3505
imp 3506 89
imp 507 3507
imp 3508 89
imp 3509 89
all 3510
imp 3511 89
imp 264 3512
imp 500 3513
imp 493 3514
all 3515
all 3516
spec 551 5 903
spec 3517 112 3518
spec 3495 17 3519
spec 3441 1 3520
mp 359 3521 903
= 8 519
imp 3523 89
all 3524
imp 3525 89
imp 3526 3399
imp 229 3527
spec 3528 1 903
mp 229 3529 903
= 128 512
imp 3531 89
all 3532
imp 3533 89
= 25 364
imp 3535 89
all 3536
imp 3537 89
imp 2703 108
imp 3538 3539
spec 125 1 903
spec 124 112 3541
spec 3540 364 3542
mp 363 3543 903
mp 3534 3544 903
mp 2883 3530 3545
intro 3546
intro 3547
gen 3548
mp 371 3522 3549
= 2381 127
imp 3551 89
all 3552
imp 3553 89
= 25 690
imp 3555 89
all 3556
imp 3557 89
imp 2404 108
imp 3558 3559
spec 124 512 3541
spec 3560 112 3561
= 7 766
imp 3563 89
all 3564
imp 3565 89
+ 771 5
= 690 3567
imp 3568 89
all 3569
imp 3570 89
imp 3571 89
imp 3566 3572
imp 3573 89
= 8 690
imp 3575 89
all 3576
imp 3577 89
imp 3574 3578
= 8 822
imp 3580 89
all 3581
imp 3582 89
imp 2679 3583
all 3584
= 799 318
imp 3586 89
all 3587
imp 3588 89
imp 3589 89
imp 307 3590
imp 3591 89
= 8 799
imp 3593 89
all 3594
imp 3595 89
imp 3592 3596
all 3597
all 3598
spec 556 512 903
spec 3599 364 3600
spec 3585 17 3601
spec 3579 1 3602
mp 3340 3603 903
mp 3526 3562 3604
mp 3554 3605 903
mp 363 3550 3606
= 169 1537
imp 3608 89
all 3609
imp 3610 89
imp 3044 3428
imp 3611 3612
all 3613
all 3614
imp 3615 89
all 3616
imp 3617 89
spec 3616 1 903
= 5 364
imp 3620 89
= 512 824
imp 3622 89
all 3623
imp 3624 89
imp 3625 89
imp 821 3626
imp 3627 89
= 127 824
imp 3629 89
all 3630
imp 3631 89
imp 3632 89
imp 821 3633
imp 3634 89
imp 3628 3635
imp 798 3636
= 364 2728
imp 3638 89
all 3639
imp 3640 89
imp 3641 89
imp 2726 3642
imp 3643 89
imp 3474 3644
imp 2819 3645
all 3646
spec 3647 5 903
spec 3637 1 3648
mp 683 3649 903
imp 1147 3628
imp 798 3651
imp 1406 3474
imp 2819 3653
all 3654
spec 3655 5 903
spec 3652 1 3656
mp 683 3657 903
mp 2735 3658 903
mp 3102 3650 3659
intro 3660
= 25 512
imp 3662 89
all 3663
imp 3664 89
= 17 1
imp 3666 89
imp 3667 951
imp 121 3668
spec 210 5 903
spec 3669 364 3670
= 665 6
imp 3672 89
all 3673
imp 3674 89
imp 3675 121
spec 252 5 903
spec 3676 364 3677
mp 3363 3678 903
mp 3665 3671 3679
mp 3621 3680 903
mp 683 3661 3681
mp 2951 903 3682
intro 3683
* 6 690
s 3685
= 169 3686
imp 3687 89
all 3688
imp 3689 89
* 1 3686
+ 3691 17
= 127 3692
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
imp 3690 3697
imp 3698 89
= 1 17
refl 5
law 3701
subst 3700 5 364 903 3702
= 7 956
imp 3704 89
all 3705
imp 3706 89
+ 961 5
= 799 3708
imp 3709 89
all 3710
imp 3711 89
imp 3712 89
imp 3707 3713
imp 3714 89
* 1537 690
s 3716
= 7 3717
imp 3718 89
all 3719
imp 3720 89
* 1 3717
+ 3722 5
= 127 3723
imp 3724 89
all 3725
imp 3726 89
imp 3727 89
imp 3721 3728
imp 3729 89
= 562 956
imp 3731 89
all 3732
imp 3733 89
+ 961 127
= 799 3735
imp 3736 89
all 3737
imp 3738 89
imp 3739 89
imp 3734 3740
imp 3741 89
* 1537 799
s 3743
= 1489 3744
imp 3745 89
all 3746
imp 3747 89
* 1 3744
+ 3749 364
= 806 3750
imp 3751 89
all 3752
imp 3753 89
imp 3754 89
imp 3748 3755
imp 3756 89
= 7 3744
imp 3758 89
all 3759
imp 3760 89
+ 3749 5
= 806 3762
imp 3763 89
all 3764
imp 3765 89
imp 3766 89
imp 3761 3767
imp 3768 89
= 127 1
imp 3769 3770
imp 3757 3771
* 1628 806
s 3773
= 169 3774
imp 3775 89
all 3776
imp 3777 89
* 1 3774
+ 3779 17
= 847 3780
imp 3781 89
all 3782
imp 3783 89
imp 3784 89
imp 3778 3785
imp 3786 89
= 7 3774
imp 3788 89
all 3789
imp 3790 89
+ 3779 5
= 847 3792
imp 3793 89
all 3794
imp 3795 89
imp 3796 89
imp 3791 3797
imp 3798 89
imp 3799 104
imp 3787 3800
all 3801
spec 1285 364 1307
spec 3802 112 3803
spec 3772 1 3804
mp 3742 3805 903
mp 3715 3806 903
subst 3730 112 1 3807 903
intro 3808
* 6 799
s 3810
= 169 3811
imp 3812 89
all 3813
imp 3814 89
* 1 3811
+ 3816 17
= 806 3817
imp 3818 89
all 3819
imp 3820 89
imp 3821 89
imp 3815 3822
imp 3823 89
= 1 512
refl 364
law 3826
subst 3825 364 5 3703 3827
subst 3824 5 364 3828 903
mp 3715 3809 3829
subst 3699 364 5 3703 3830
mp 2951 903 3831
intro 3832
mp 3621 3684 3833
intro 3834
dne 3835
intro 3836
intro 3837
gen 3838
gen 3839
mp 3367 3619 3840
intro 3841
intro 3842
mp 3386 903 903
intro 3844
intro 3845
mp 3388 903 3846
intro 3847
dne 3848
mp 3386 3843 3849
intro 3850
mp 3382 903 903
intro 3852
intro 3853
mp 3388 903 3854
intro 3855
dne 3856
mp 3382 3851 3857
intro 3858
mp 3389 3859 903
mp 3618 903 3860
intro 3861
gen 3862
mp 3391 3607 3863
intro 3864
dne 3865
mp 3370 903 3866
intro 3867
gen 3868
mp 3342 3359 3869
intro 3870
dne 3871
mp 3333 903 3872
intro 3873
gen 3874
mp 3227 3322 3875
intro 3876
dne 3877
intro 3878
= 25 168
imp 3880 89
all 3881
imp 3882 89
imp 186 108
imp 3883 3884
spec 124 193 3541
spec 3885 17 3886
spec 102 1 903
mp 102 3887 3888
mp 423 3889 903
mp 264 3879 3890
intro 3891
intro 3892
gen 3893
mp 3251 3321 3894
mp 3230 3238 3895
intro 3896
intro 3897
intro 3898
gen 3899
gen 3900
gen 3901
gen 3902
mp 664 3217 3903
intro 3904
+ 470 5
= 3906 364
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
imp 616 3911
imp 3912 89
+ 470 17
= 3914 364
imp 3915 89
all 3916
imp 3917 89
imp 3918 89
imp 460 3919
imp 3920 89
= 665 781
imp 3922 89
all 3923
imp 3924 89
* 781 1
+ 3926 112
= 3927 512
imp 3928 89
all 3929
imp 3930 89
imp 3931 89
imp 3925 3932
imp 3933 89
+ 3926 5
= 3935 512
imp 3936 89
all 3937
imp 3938 89
imp 3939 89
imp 785 3940
imp 3941 89
imp 3942 3666
imp 3934 3943
* 934 1
+ 3945 17
= 3946 519
imp 3947 89
all 3948
imp 3949 89
imp 3950 89
imp 3406 3951
imp 3952 89
+ 3945 5
= 3954 519
imp 3955 89
all 3956
imp 3957 89
imp 3958 89
imp 938 3959
imp 3960 89
imp 3961 104
imp 3953 3962
all 3963
= 587 690
imp 3965 89
all 3966
imp 3967 89
imp 3968 89
imp 586 3969
imp 3970 89
= 289 690
imp 3972 89
all 3973
imp 3974 89
imp 3975 89
imp 287 3976
imp 3977 89
imp 3978 104
imp 3971 3979
all 3980
all 3981
spec 606 127 903
spec 3982 302 3983
spec 3964 5 3984
spec 3944 1 3985
imp 794 3942
* 514 1
+ 3988 5
= 3989 519
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
imp 518 3994
imp 3995 89
imp 528 3996
all 3997
= 690 318
imp 3999 89
all 4000
imp 4001 89
imp 4002 89
imp 307 4003
imp 4004 89
= 309 690
imp 4006 89
all 4007
imp 4008 89
imp 4009 89
imp 307 4010
imp 4011 89
imp 4005 4012
all 4013
all 4014
spec 611 127 903
spec 4015 112 4016
spec 3998 17 4017
spec 3987 5 4018
mp 469 4019 903
mp 3921 3986 4020
spec 3987 1 4018
mp 624 4022 903
mp 3913 4021 4023
intro 4024
intro 4025
gen 4026
gen 4027
gen 4028
gen 4029
gen 4030
mp 631 3905 4031
intro 4032
mp 307 903 903
intro 4034
intro 4035
mp 324 903 4036
intro 4037
dne 4038
mp 307 903 4039
mp 322 903 903
intro 4041
intro 4042
mp 324 903 4043
intro 4044
dne 4045
spec 3916 1 903
* 428 5
+ 4048 17
= 4049 1
= 1 364
refl 127
law 4052
subst 4051 127 318 903 4053
= 4049 42
= 470 461
spec 66 303 903
spec 4056 1 4057
refl 309
law 4059
subst 4055 308 317 4058 4060
subst 4050 318 127 4054 4061
mp 310 4047 4062
intro 4063
mp 3918 903 4064
intro 4065
gen 4066
mp 321 4046 4067
intro 4068
dne 4069
mp 313 4040 4070
intro 4071
intro 4072
gen 4073
gen 4074
gen 4075
gen 4076
mp 612 4033 4077
intro 4078
imp 573 89
all 4080
= 112 17
+ 568 17
= 569 4083
+ 1 127
= 4085 2223
= 127 112
imp 4086 4087
+ 1 364
= 4089 13
= 364 5
imp 4090 4091
all 4092
spec 46 112 903
spec 4093 17 4094
spec 4088 568 4095
+ 2281 127
= 4097 1
= 512 1
* 563 1
+ 4100 112
+ 2281 112
= 4101 4102
= 1 5
imp 264 3666
imp 121 4105
spec 214 5 903
spec 4106 1 4107
= 665 563
imp 4109 89
all 4110
imp 4111 89
= 562 954
imp 4113 89
all 4114
imp 4115 89
+ 2647 112
= 4117 512
+ 4100 127
= 4119 512
imp 4120 204
imp 4118 4121
imp 4116 4122
= 1489 1537
imp 4124 89
all 4125
imp 4126 89
+ 2801 127
= 4128 519
* 954 1
+ 4130 364
= 4131 519
imp 4132 204
imp 4129 4133
imp 4127 4134
all 4135
= 1494 1628
imp 4137 89
all 4138
imp 4139 89
+ 3011 364
= 4141 690
* 1537 1
+ 4143 17
= 4144 690
imp 4145 204
imp 4142 4146
imp 4140 4147
all 4148
all 4149
s 822
= 562 4151
imp 4152 89
all 4153
imp 4154 89
* 1628 5
+ 4156 112
= 4157 822
* 1628 1
+ 4159 17
= 4160 822
imp 4161 204
imp 4158 4162
imp 4155 4163
all 4164
all 4165
all 4166
= 569 799
= 572 799
imp 4169 204
imp 4168 4170
imp 567 4171
all 4172
all 4173
all 4174
all 4175
spec 581 364 903
spec 4176 127 4177
spec 4167 17 4178
spec 4150 112 4179
spec 4136 1 4180
spec 4123 5 4181
mp 4112 4182 903
mp 573 4183 903
mp 570 4184 903
mp 108 4108 4185
= 1489 954
imp 4187 89
all 4188
imp 4189 89
= 4097 512
= 4101 512
imp 4192 264
imp 4191 4193
imp 4190 4194
= 1494 1537
imp 4196 89
all 4197
imp 4198 89
+ 2801 364
= 4200 519
+ 4130 127
= 4202 519
imp 4203 204
imp 4201 4204
imp 4199 4205
all 4206
= 1585 1628
imp 4208 89
all 4209
imp 4210 89
+ 3011 512
= 4212 690
imp 4213 4146
imp 4211 4214
all 4215
all 4216
spec 4167 112 4178
spec 4217 17 4218
spec 4207 5 4219
spec 4195 1 4220
mp 567 4221 903
mp 570 4222 903
mp 573 4223 903
mp 204 4186 4224
subst 3700 5 1 4225 3702
refl 1
law 4227
subst 4104 1 5 4226 4228
refl 4083
law 4230
subst 4103 5 1 4229 4231
= 1 4117
refl 572
law 4234
subst 4233 572 364 903 4235
subst 4099 572 4083 4232 4236
subst 4098 364 4083 4237 903
mp 4084 4096 4238
mp 4082 903 4239
intro 4240
gen 4241
mp 4081 903 4242
intro 4243
dne 4244
mp 37 903 4245
intro 4246
gen 4247
mp 590 903 4248
intro 4249
dne 4250
intro 4251
mp 598 903 903
intro 4253
intro 4254
mp 600 903 4255
intro 4256
dne 4257
mp 598 4252 4258
intro 4259
mp 287 903 903
intro 4261
intro 4262
mp 600 903 4263
intro 4264
dne 4265
mp 287 4260 4266
intro 4267
mp 601 4268 903
intro 4269
mp 591 903 903
intro 4271
intro 4272
mp 593 903 4273
intro 4274
dne 4275
mp 591 4270 4276
intro 4277
mp 586 903 903
intro 4279
intro 4280
mp 593 903 4281
intro 4282
dne 4283
mp 586 4278 4284
intro 4285
mp 594 4286 903
intro 4287
intro 4288
gen 4289
gen 4290
gen 4291
gen 4292
mp 607 4079 4293
intro 4294
s 4097
+ 4296 1
= 4297 4097
imp 4298 89
all 4299
imp 4300 89
spec 181 569 903
+ 4117 1
= 4303 4097
imp 4304 89
all 4305
imp 4306 89
= 4297 4117
imp 4308 89
all 4309
imp 4310 89
* 954 112
+ 4312 364
s 4313
+ 4314 1
+ 2295 127
= 4315 4316
imp 4317 89
all 4318
imp 4319 89
+ 4316 1
= 4321 5
imp 4322 89
all 4323
imp 4324 89
= 4315 5
imp 4326 89
all 4327
imp 4328 89
imp 4325 4329
imp 4320 4330
* 1537 127
+ 4332 512
s 4333
+ 4334 1
= 4335 17
imp 4336 89
all 4337
imp 4338 89
= 4335 5
imp 4340 89
all 4341
imp 4342 89
imp 108 4343
imp 4339 4344
all 4345
s 569
spec 125 4347 903
spec 4346 572 4348
spec 4331 569 4349
+ 2281 563
+ 4351 1
= 4352 4117
imp 4353 89
all 4354
imp 4355 89
= 4297 4351
imp 4357 89
all 4358
imp 4359 89
+ 4312 954
= 4315 4361
imp 4362 89
all 4363
imp 4364 89
+ 4361 1
= 4366 5
imp 4367 89
all 4368
imp 4369 89
imp 4370 4329
imp 4365 4371
+ 568 561
spec 4346 4373 4348
spec 4372 572 4374
+ 2281 561
+ 4376 1
= 4377 4351
imp 4378 89
all 4379
imp 4380 89
= 4297 4376
imp 4382 89
all 4383
imp 4384 89
+ 4312 563
= 4315 4386
imp 4387 89
all 4388
imp 4389 89
+ 4386 1
= 4391 5
imp 4392 89
all 4393
imp 4394 89
imp 4395 4329
imp 4390 4396
+ 568 283
spec 4346 4398 4348
spec 4397 4373 4399
= 4347 4398
= 4296 1
imp 4402 4329
spec 110 4347 903
spec 4403 4398 4404
= 1 4376
addS 568 112
law 4407
refl 4398
law 4409
subst 4406 4398 4347 4408 4410
mp 4401 4405 4411
mp 4385 4400 4412
= 2282 2281
imp 4414 89
all 4415
imp 4416 89
+ 4312 1
= 4418 4312
imp 4419 89
all 4420
imp 4421 89
= 1489 5
imp 4423 89
all 4424
imp 4425 89
+ 4312 5
= 4391 4427
imp 4428 89
all 4429
imp 4430 89
imp 4426 4431
imp 4422 4432
+ 4332 1
= 4434 4332
imp 4435 89
all 4436
imp 4437 89
+ 4332 17
+ 4439 1
+ 4332 5
= 4440 4441
imp 4442 89
all 4443
imp 4444 89
imp 108 4445
imp 4438 4446
all 4447
* 1628 364
+ 4449 1
= 4450 112
imp 4451 89
all 4452
imp 4453 89
+ 4449 17
+ 4455 1
= 4456 135
imp 4457 89
all 4458
imp 4459 89
imp 108 4460
imp 4454 4461
all 4462
all 4463
spec 144 568 903
spec 4464 568 4465
spec 4448 283 4466
spec 4433 561 4467
spec 92 568 903
mp 4417 4468 4469
mp 567 4470 903
mp 4381 4413 4471
mp 4360 4375 4472
+ 2647 1
= 4474 4117
imp 4475 89
all 4476
imp 4477 89
= 4352 2647
imp 4479 89
all 4480
imp 4481 89
= 4366 2295
imp 4483 89
all 4484
imp 4485 89
= 2296 5
imp 4487 89
all 4488
imp 4489 89
imp 4490 4370
imp 4486 4491
+ 4332 1537
+ 4493 1
= 4494 17
imp 4495 89
all 4496
imp 4497 89
= 4494 5
imp 4499 89
all 4500
imp 4501 89
imp 108 4502
imp 4498 4503
all 4504
spec 125 4373 903
spec 4505 571 4506
spec 4492 572 4507
* 563 168
+ 4509 1
= 4510 2647
imp 4511 89
all 4512
imp 4513 89
= 4352 4509
imp 4515 89
all 4516
imp 4517 89
* 954 283
= 4366 4519
imp 4520 89
all 4521
imp 4522 89
+ 4519 1
= 4524 5
imp 4525 89
all 4526
imp 4527 89
imp 4528 4370
imp 4523 4529
* 561 6
spec 4505 4531 4506
spec 4530 571 4532
= 4373 4531
= 4351 1
imp 4535 4370
spec 110 4373 903
spec 4536 4531 4537
= 1 4509
mulS 561 5
law 4540
refl 4531
law 4542
subst 4539 4531 4373 4541 4543
mp 4534 4538 4544
mp 4518 4533 4545
= 1489 563
imp 4547 89
all 4548
imp 4549 89
= 1494 954
imp 4551 89
all 4552
imp 4553 89
= 4524 2801
imp 4555 89
all 4556
imp 4557 89
imp 951 4558
imp 4554 4559
= 1585 1537
imp 4561 89
all 4562
imp 4563 89
* 1537 17
+ 4565 1
= 4566 3011
imp 4567 89
all 4568
imp 4569 89
imp 108 4570
imp 4564 4571
all 4572
+ 1628 1
= 4574 112
imp 4575 89
all 4576
imp 4577 89
* 1628 17
+ 4579 1
= 4580 148
imp 4581 89
all 4582
imp 4583 89
imp 108 4584
imp 4578 4585
all 4586
all 4587
spec 157 561 903
spec 4588 561 4589
spec 4573 6 4590
spec 4560 1 4591
spec 92 561 903
mp 4550 4592 4593
mp 186 4594 903
mp 4514 4546 4595
mp 4482 4508 4596
= 572 572
spec 4476 17 903
mp 4598 4599 4235
intro 4600
mp 4478 4597 4601
mp 4356 4473 4602
mp 4311 4350 4603
= 572 569
= 4117 1
imp 4606 4325
spec 110 572 903
spec 4607 569 4608
= 1 4097
refl 569
law 4611
subst 4610 569 364 903 4612
subst 4606 364 569 4613 903
mp 4605 4609 4614
mp 4307 4604 4615
mp 4301 4302 4616
intro 4617
imp 204 89
spec 559 1 903
spec 558 5 4620
mp 4619 4621 903
mp 186 4618 4622
intro 4623
dne 4624
intro 4625
intro 4626
intro 4627
gen 4628
gen 4629
gen 4630
gen 4631
gen 4632
gen 4633
mp 582 4295 4634
intro 4635
imp 4104 89
spec 210 1 903
spec 209 5 4638
imp 272 264
spec 206 5 903
spec 4640 1 4641
mp 200 4642 903
mp 204 4639 4643
imp 3666 121
spec 110 5 903
spec 4645 1 4646
subst 4104 1 5 903 4228
mp 104 4647 4648
mp 108 903 4649
intro 4650
mp 4637 4644 4651
intro 4652
gen 4653
gen 4654
mp 560 4636 4655
intro 4656
+ 5 317
= 4658 127
spec 3536 317 903
* 5 428
+ 17 4661
= 4662 1
= 25 42
spec 15 5 903
spec 4664 317 4665
subst 4663 318 127 4054 4666
mp 4659 4660 4667
intro 4668
mp 3538 903 4669
intro 4670
gen 4671
mp 321 4046 4672
intro 4673
dne 4674
intro 4675
gen 4676
gen 4677
gen 4678
gen 4679
mp 557 4657 4680
intro 4681
= 7 127
imp 4683 89
all 4684
imp 4685 89
* 6 364
s 4687
* 4688 1
* 781 17
s 4690
= 4689 4691
imp 4692 89
all 4693
imp 4694 89
imp 4686 4695
all 4696
imp 4697 89
all 4698
imp 204 368
imp 229 4700
all 4701
* 6 512
s 4703
* 4704 1
* 3073 17
s 4706
= 4705 4707
imp 4708 89
all 4709
imp 4710 89
imp 423 4711
all 4712
imp 4713 89
all 4714
imp 4715 89
imp 4702 4716
imp 359 4717
spec 442 17 903
spec 4718 5 4719
mp 493 4720 903
mp 500 4721 903
+ 786 112
= 5 4723
imp 4724 89
all 4725
imp 4726 89
imp 4727 89
imp 3925 4728
imp 4729 89
imp 699 2951
imp 683 4731
all 4732
all 4733
imp 4734 89
imp 4730 4735
imp 4736 89
imp 4737 89
all 4738
imp 4739 89
s 4048
* 427 364
+ 4742 17
* 4741 4743
+ 364 4744
= 4745 462
imp 4746 89
all 4747
imp 4748 89
imp 4749 89
imp 460 4750
imp 4751 89
* 934 112
s 4753
* 933 519
+ 4755 127
* 4754 4756
+ 519 4757
= 4758 521
imp 4759 89
all 4760
imp 4761 89
imp 4762 89
imp 518 4763
imp 4764 89
imp 528 4765
imp 511 4766
all 4767
all 4768
imp 4769 89
imp 4752 4770
imp 4771 89
s 308
* 302 127
+ 4774 5
* 4773 4775
+ 127 4776
spec 4738 4777 903
= 25 427
imp 4779 89
all 4780
imp 4781 89
imp 121 3675
spec 175 5 903
spec 4783 302 4784
= 128 427
imp 4786 89
all 4787
imp 4788 89
= 25 127
imp 4790 89
all 4791
imp 4792 89
= 113 364
imp 4794 89
all 4795
imp 4796 89
imp 2703 121
imp 4797 4798
= 128 17
imp 4800 89
all 4801
imp 4802 89
imp 108 635
imp 4803 4804
all 4805
spec 125 5 903
spec 4806 112 4807
spec 4799 302 4808
mp 4793 4809 903
* 51 127
+ 4811 1
= 4812 427
imp 4813 89
all 4814
imp 4815 89
= 128 4811
imp 4817 89
all 4818
imp 4819 89
= 2699 750
imp 4821 89
all 4822
imp 4823 89
+ 750 1
= 4825 5
imp 4826 89
all 4827
imp 4828 89
imp 4829 2703
imp 4824 4830
= 2372 17
imp 4832 89
all 4833
imp 4834 89
imp 108 2710
imp 4835 4836
all 4837
* 51 112
spec 125 112 903
spec 4838 4839 4840
spec 4831 302 4841
= 112 4839
imp 3770 2703
spec 110 112 903
spec 4844 4839 4845
= 1 4811
spec 56 112 903
refl 4839
law 4849
subst 4847 4839 112 4848 4850
mp 4843 4846 4851
mp 4820 4842 4852
= 216 283
imp 4854 89
all 4855
imp 4856 89
= 216 561
imp 4858 89
all 4859
imp 4860 89
= 4825 568
imp 4862 89
all 4863
imp 4864 89
imp 2703 4865
imp 4861 4866
= 216 563
imp 4868 89
all 4869
imp 4870 89
* 51 17
+ 4872 1
= 4873 2647
imp 4874 89
all 4875
imp 4876 89
imp 108 4877
imp 4871 4878
all 4879
= 4873 148
imp 4881 89
all 4882
imp 4883 89
imp 108 4884
imp 493 4885
all 4886
all 4887
spec 157 51 903
spec 4888 168 4889
spec 4880 112 4890
spec 4867 112 4891
spec 220 17 903
mp 4857 4892 4893
mp 991 4894 993
mp 4816 4853 4895
mp 4789 4810 4896
mp 4782 4785 4897
mp 460 903 4898
* 1 4775
+ 4900 127
* 4901 303
+ 4902 5
= 4777 4903
spec 4747 4901 903
s 470
* 4906 4743
+ 364 4907
* 1 4743
+ 4909 364
* 4910 428
+ 4911 17
= 4908 4912
s 3926
* 780 512
+ 4915 5
* 4914 4916
+ 512 4917
* 1 4916
+ 4919 512
* 4920 781
+ 4921 5
= 4918 4922
all 4923
s 3945
* 933 17
+ 4926 5
* 4925 4927
+ 17 4928
* 1 4927
+ 4930 17
* 4931 934
+ 4932 5
= 4929 4933
all 4934
all 4935
spec 455 302 903
spec 4936 127 4937
spec 4924 5 4938
spec 4913 1 4939
mp 4904 4905 4940
intro 4941
mp 4749 4899 4942
intro 4943
mp 4752 903 4944
= 3988 4757
imp 4946 89
all 4947
imp 4948 89
= 690 3460
imp 4950 89
all 4951
imp 4952 89
imp 4953 89
imp 3458 4954
imp 4955 89
* 3454 1
= 4957 5
imp 4958 89
all 4959
imp 4960 89
+ 690 5
= 4962 3460
imp 4963 89
all 4964
imp 4965 89
imp 4966 89
imp 3458 4967
imp 4968 89
imp 4961 4969
imp 4956 4970
+ 4915 112
* 4691 4972
* 561 690
s 4974
= 169 4975
imp 4976 89
all 4977
imp 4978 89
* 1 4975
+ 4980 17
= 822 4981
imp 4982 89
all 4983
imp 4984 89
imp 4985 89
imp 4979 4986
imp 4987 89
* 4975 1
= 4989 5
imp 4990 89
all 4991
imp 4992 89
+ 822 5
= 4994 4981
imp 4995 89
all 4996
imp 4997 89
imp 4998 89
imp 4979 4999
imp 5000 89
imp 4993 5001
imp 4988 5002
all 5003
= 169 3109
imp 5005 89
all 5006
imp 5007 89
+ 3114 17
= 799 5009
imp 5010 89
all 5011
imp 5012 89
imp 5013 89
imp 5008 5014
imp 5015 89
* 3109 1
= 5017 5
imp 5018 89
all 5019
imp 5020 89
= 2147 5009
imp 5022 89
all 5023
imp 5024 89
imp 5025 89
imp 5008 5026
imp 5027 89
imp 5021 5028
imp 5016 5029
all 5030
all 5031
= 806 462
imp 5033 89
all 5034
imp 5035 89
imp 5036 89
imp 460 5037
imp 5038 89
= 2161 462
imp 5040 89
all 5041
imp 5042 89
imp 5043 89
imp 460 5044
imp 5045 89
imp 474 5046
imp 5039 5047
all 5048
all 5049
all 5050
spec 488 512 903
spec 5051 364 5052
spec 5032 5 5053
spec 5004 1 5054
spec 4971 4973 5055
mp 528 5056 903
= 3988 4754
imp 5058 89
all 5059
imp 5060 89
* 971 127
s 5062
= 4957 5063
imp 5064 89
all 5065
imp 5066 89
* 5063 5
= 4957 5068
imp 5069 89
all 5070
imp 5071 89
imp 5067 5072
= 4989 17
imp 5074 89
all 5075
imp 5076 89
= 4989 69
imp 5078 89
all 5079
imp 5080 89
imp 5077 5081
all 5082
spec 249 4688 903
spec 5083 4691 5084
spec 5073 4972 5085
= 7 512
imp 5087 89
all 5088
imp 5089 89
* 6 519
s 5091
* 5092 1
= 5093 5063
imp 5094 89
all 5095
imp 5096 89
imp 5090 5097
spec 5098 5 903
mp 511 5099 903
mp 5061 5086 5100
mp 4949 5057 5101
intro 5102
intro 5103
gen 5104
gen 5105
mp 4769 4945 5106
intro 5107
mp 4772 4778 5108
intro 5109
mp 4740 903 5110
intro 5111
gen 5112
mp 4699 4722 5113
intro 5114
dne 5115
intro 5116
intro 5117
intro 5118
gen 5119
gen 5120
gen 5121
gen 5122
mp 552 4682 5123
intro 5124
mp 460 903 903
intro 5126
intro 5127
mp 468 903 5128
intro 5129
dne 5130
mp 460 903 5131
mp 466 903 903
intro 5133
intro 5134
mp 468 903 5135
intro 5136
dne 5137
+ 512 17
= 5139 4723
imp 5140 89
all 5141
imp 5142 89
= 3926 17
imp 5144 89
all 5145
+ 519 112
+ 939 127
= 5147 5148
imp 5149 89
all 5150
imp 5151 89
* 8 781
+ 5153 112
= 5139 5154
spec 5150 8 903
* 18 934
+ 5157 127
= 2223 5158
* 5 781
+ 5160 112
= 1 519
refl 512
law 5163
subst 5162 512 5161 903 5164
* 17 934
+ 5166 127
+ 5167 1
= 5168 5158
= 1 112
* 934 5
= 1 5171
refl 3926
law 5173
subst 5172 3926 17 903 5174
refl 17
law 5176
subst 5170 17 3926 5175 5177
+ 5167 5171
= 5179 1
* 127 364
* 1 5181
* 1 364
* 5 5181
* 5 364
+ 5185 112
+ 5184 5186
+ 5 5187
+ 5183 5188
+ 5182 5189
+ 1 5190
= 1 5158
= 5158 1
+ 5184 5185
+ 5 5194
+ 5183 5195
+ 5182 5196
+ 1 5197
+ 5198 112
* 364 512
* 5 5200
* 5 512
* 17 5200
* 17 512
+ 5203 5204
+ 17 5205
+ 5202 5206
+ 5201 5207
+ 5 5208
+ 5209 127
= 5210 1
+ 5197 112
+ 1 5212
+ 5208 127
+ 5 5214
= 5215 8
= 5214 1
+ 5196 112
+ 5182 5218
+ 5207 127
+ 5201 5220
+ 5201 1
= 5221 5222
= 5220 1
+ 5195 112
+ 5183 5225
+ 5206 127
+ 5202 5227
+ 5202 1
= 5228 5229
= 5227 1
+ 5194 112
+ 5 5232
+ 5205 127
+ 17 5234
= 5235 25
+ 5205 1
+ 5204 1
+ 5203 5238
= 5237 5239
* 512 519
* 112 5241
+ 5242 5
+ 5243 1
+ 5242 8
= 5244 5245
all 5246
spec 23 5184 903
spec 5247 5185 5248
spec 5240 112 5249
refl 5233
law 5251
subst 5236 5232 5187 5250 5252
+ 5206 1
+ 17 5237
= 5254 5255
+ 112 8
= 159 5257
all 5258
spec 23 5 903
spec 5259 5194 5260
spec 5256 112 5261
subst 5231 5233 5188 5253 5262
refl 5226
law 5264
subst 5230 5225 5188 5263 5265
+ 5207 1
+ 5202 5254
= 5267 5268
+ 857 5
+ 5270 1
+ 857 8
= 5271 5272
all 5273
spec 23 5183 903
spec 5274 5195 5275
spec 5269 112 5276
subst 5224 5226 5189 5266 5277
refl 5219
law 5279
subst 5223 5218 5189 5278 5280
+ 5208 1
+ 5201 5267
= 5282 5283
* 17 5241
+ 5285 5
+ 5286 1
+ 5285 8
= 5287 5288
all 5289
spec 23 5182 903
spec 5290 5196 5291
spec 5284 112 5292
subst 5217 5219 5190 5281 5293
refl 5213
law 5295
subst 5216 5212 5190 5294 5296
+ 5209 1
+ 5 5282
= 5298 5299
spec 23 1 903
spec 22 5197 5301
spec 5300 112 5302
subst 5211 5213 5191 5297 5303
= 5158 4085
= 5157 1
+ 5181 364
+ 51 5307
* 13 5308
+ 5 17
+ 5200 512
+ 51 5311
* 5310 5312
= 5313 1
+ 5182 5183
+ 1 5315
+ 5316 5195
+ 5201 5202
+ 5 5318
+ 5319 5206
= 5320 1
+ 5315 5195
+ 1 5322
+ 5318 5206
+ 5 5324
= 5325 8
+ 5318 1
+ 5201 5229
= 5327 5328
spec 5290 5183 5291
spec 5329 5195 5330
refl 5323
law 5332
subst 5326 5322 5197 5331 5333
+ 5319 1
+ 5 5327
= 5335 5336
spec 22 5315 5301
spec 5337 5195 5338
subst 5321 5323 5198 5334 5339
* 1 5308
* 5 5308
+ 5341 5342
* 5 5312
* 17 5312
+ 5344 5345
= 5346 1
+ 5316 5342
+ 5319 5345
= 5349 5335
= 5345 1
* 5 51
* 5 5307
+ 5352 5353
* 17 51
* 17 5311
+ 5355 5356
= 5357 1
+ 5 5353
+ 17 5356
= 5360 25
+ 5200 1
* 17 5362
+ 5203 70
= 5363 5364
* 112 8
+ 148 238
= 5366 5367
all 5368
spec 74 5 903
spec 5369 5181 5370
spec 5365 364 5371
refl 5359
law 5373
subst 5361 5353 5194 5372 5374
+ 1 5356
= 5357 5376
spec 53 5 903
refl 5354
law 5379
subst 5377 5352 5 5378 5380
subst 5358 5359 5195 5375 5381
* 17 216
+ 5355 70
= 5383 5384
spec 5369 51 5370
spec 5385 5307 5386
subst 5351 5354 5195 5382 5387
refl 5348
law 5389
subst 5350 5342 5195 5388 5390
+ 1 5345
= 5346 5392
= 5344 1
* 1 5307
+ 52 5395
* 5 5311
+ 5352 5397
= 5398 1
+ 1 5395
+ 5 5397
= 5401 8
* 5 5362
+ 5201 59
= 5403 5404
spec 74 1 903
spec 73 5181 5406
spec 5405 364 5407
refl 5400
law 5409
subst 5402 5395 5315 5408 5410
+ 1 5397
= 5398 5412
spec 53 1 903
refl 5396
law 5415
subst 5413 52 1 5414 5416
subst 5399 5400 5316 5411 5417
* 5 216
+ 5352 59
= 5419 5420
spec 73 51 5406
spec 5421 5307 5422
subst 5394 5396 5316 5418 5423
refl 5343
law 5425
subst 5393 5341 5316 5424 5426
subst 5347 5348 5317 5391 5427
* 5310 1
+ 59 70
= 5429 5430
spec 80 1 903
spec 79 5 5432
spec 5431 5308 5433
subst 5314 5343 5317 5428 5434
subst 5314 5317 5198 5340 5435
* 13 781
* 5310 934
= 5438 5429
= 934 1
+ 5307 51
+ 5311 51
= 5442 1
+ 51 364
+ 5181 5444
+ 5200 216
+ 51 5362
= 5446 5447
+ 5241 8
+ 5241 1
+ 5 5450
= 5449 5451
all 5452
spec 34 5181 903
spec 5453 51 5454
spec 5448 364 5455
+ 364 51
+ 5181 5457
+ 512 51
+ 5200 5459
= 5460 5362
+ 1 512
= 2372 5462
spec 15 364 903
spec 5463 51 5464
refl 5458
law 5466
subst 5461 5457 5444 5465 5467
+ 5311 1
+ 5200 2372
= 5469 5470
+ 5241 5
+ 5472 1
= 5473 5449
all 5474
spec 23 5181 903
spec 5475 364 5476
spec 5471 51 5477
subst 5443 5458 5445 5468 5478
subst 5443 5445 5308 5456 5479
s 5307
= 1 5442
+ 5307 0
s 5483
+ 5311 0
s 5485
= 5486 193
add0 5307
law 5488
refl 5484
law 5490
subst 5487 5483 5307 5489 5491
addS 5307 0
law 5493
subst 5443 5484 5481 5492 5494
refl 5441
law 5496
subst 5482 5441 5481 5495 5497
= 934 193
= 933 1
+ 51 127
* 5501 364
* 5444 512
= 5503 1
+ 364 5181
spec 5463 5181 5464
+ 750 5181
* 51 512
+ 5508 5200
+ 1 5200
= 5509 5510
spec 56 364 903
refl 5507
law 5513
subst 5511 750 364 5512 5514
* 5444 1
* 364 1
+ 55 5517
= 5516 5518
spec 2213 127 2214
spec 5519 364 5520
subst 5504 5507 5505 5515 5521
subst 5504 5505 5307 5506 5522
* 1 512
= 933 5524
= 563 1
+ 127 51
= 2699 4089
spec 15 127 903
spec 5528 51 5529
= 1 5457
= 5457 1
+ 127 0
s 5533
+ 364 0
s 5535
= 5536 193
add0 127
law 5538
refl 5534
law 5540
subst 5537 5533 127 5539 5541
addS 127 0
law 5543
subst 5532 5534 561 5542 5544
refl 5527
law 5546
subst 5531 5527 561 5545 5547
subst 5526 5527 5501 5530 5548
refl 780
law 5550
subst 5525 561 5501 5549 5551
subst 5500 5502 5307 5523 5552
refl 781
law 5554
subst 5499 780 5307 5553 5555
subst 5440 5481 5441 5498 5556
subst 5440 5441 5308 5480 5557
refl 5437
law 5559
subst 5439 781 5308 5558 5560
= 5157 939
spec 4664 1 4665
refl 5153
law 5564
subst 5562 8 13 5563 5565
subst 5306 5437 5309 5561 5566
subst 5306 5309 5198 5436 5567
refl 5154
law 5569
subst 5305 5153 5198 5568 5570
subst 5193 5199 5191 5304 5571
subst 5192 5154 5191 5572 5570
+ 5188 5316
+ 5204 127
+ 5203 5575
+ 17 5576
+ 5577 5319
= 5578 1
+ 5183 5187
+ 5182 5580
+ 1 5581
+ 5 5582
+ 5202 5576
+ 5201 5584
+ 5 5585
+ 17 5586
= 5587 1
+ 5 5581
+ 1 5589
+ 17 5585
+ 5 5591
= 5592 8
= 5591 1
+ 5 5580
+ 5182 5595
+ 17 5584
+ 5201 5597
= 5598 5222
+ 17 5229
+ 5202 25
= 5600 5601
+ 5 113
= 5257 5603
all 5604
spec 34 5 903
spec 5605 5183 5606
spec 5602 5187 5607
refl 5596
law 5609
subst 5599 5595 5189 5608 5610
+ 17 5222
+ 5201 25
= 5612 5613
spec 5605 5182 5606
spec 5614 5580 5615
subst 5594 5596 5190 5611 5616
refl 5590
law 5618
subst 5593 5589 5190 5617 5619
spec 5605 1 5606
spec 32 5581 5621
subst 5588 5590 5191 5620 5622
+ 5187 5316
+ 5 5624
+ 5576 5319
+ 17 5626
= 5627 25
= 5626 1
+ 5183 5186
+ 5182 5630
+ 1 5631
+ 5184 5632
+ 5202 5575
+ 5201 5634
+ 5 5635
+ 5203 5636
= 5637 1
+ 5184 5631
+ 1 5639
+ 5203 5635
+ 5 5641
= 5642 8
= 5641 1
+ 5184 5630
+ 5182 5645
+ 5203 5634
+ 5201 5647
= 5648 5222
+ 5203 5229
+ 5203 1
+ 5202 5651
= 5650 5652
+ 5242 1
+ 5 5654
= 5245 5655
all 5656
spec 34 5184 903
spec 5657 5183 5658
spec 5653 5186 5659
refl 5646
law 5661
subst 5649 5645 5580 5660 5662
+ 5203 5222
+ 5201 5651
= 5664 5665
spec 5657 5182 5658
spec 5666 5630 5667
subst 5644 5646 5581 5663 5668
refl 5640
law 5670
subst 5643 5639 5581 5669 5671
+ 5203 8
+ 5 5651
= 5673 5674
spec 5657 1 5658
spec 5675 5631 5676
subst 5638 5640 5582 5672 5677
+ 5186 5316
+ 5184 5679
+ 5575 5319
+ 5203 5681
= 5682 5651
= 5681 1
+ 5183 112
+ 5182 5685
+ 1 5686
+ 5185 5687
+ 5202 127
+ 5201 5689
+ 5 5690
+ 5204 5691
= 5692 1
+ 5185 5686
+ 1 5694
+ 5204 5690
+ 5 5696
= 5697 8
= 5696 1
+ 5185 5685
+ 5182 5700
+ 5204 5689
+ 5201 5702
= 5703 5222
+ 5204 5229
+ 5202 5238
= 5705 5706
* 112 519
+ 5708 8
+ 5708 1
+ 5 5710
= 5709 5711
all 5712
spec 34 5185 903
spec 5713 5183 5714
spec 5707 112 5715
refl 5701
law 5717
subst 5704 5700 5630 5716 5718
+ 5204 5222
+ 5201 5238
= 5720 5721
spec 5713 5182 5714
spec 5722 5685 5723
subst 5699 5701 5631 5719 5724
refl 5695
law 5726
subst 5698 5694 5631 5725 5727
+ 5204 8
+ 5 5238
= 5729 5730
spec 5713 1 5714
spec 5731 5686 5732
subst 5693 5695 5632 5728 5733
+ 112 5316
+ 5185 5735
+ 127 5319
+ 5204 5737
= 5738 5238
= 5737 1
+ 112 5315
+ 1 5741
+ 127 5318
+ 5 5743
= 5744 8
= 5743 1
+ 112 5183
+ 5182 5747
+ 127 5202
+ 5201 5749
= 5750 5222
= 128 4085
spec 15 112 903
spec 5752 5183 5753
refl 5748
law 5755
subst 5751 5747 5685 5754 5756
+ 127 5222
+ 5201 128
= 5758 5759
+ 364 8
+ 5 2699
= 5761 5762
all 5763
spec 34 112 903
spec 5764 5182 5765
spec 5760 5183 5766
subst 5746 5748 5686 5757 5767
refl 5742
law 5769
subst 5745 5741 5686 5768 5770
+ 127 8
+ 5 128
= 5772 5773
spec 5764 1 5765
spec 5774 5315 5775
subst 5740 5742 5687 5771 5776
refl 5736
law 5778
subst 5739 5735 5687 5777 5779
+ 5575 1
+ 5204 128
= 5781 5782
+ 5708 5
+ 5784 1
= 5785 5709
all 5786
spec 23 5185 903
spec 5787 112 5788
spec 5783 5316 5789
subst 5684 5736 5688 5780 5790
subst 5684 5688 5632 5734 5791
refl 5680
law 5793
subst 5683 5679 5632 5792 5794
+ 5576 1
+ 5203 5781
= 5796 5797
spec 5247 5186 5248
spec 5798 5316 5799
subst 5629 5680 5633 5795 5800
subst 5629 5633 5582 5678 5801
refl 5625
law 5803
subst 5628 5624 5582 5802 5804
+ 5577 1
+ 17 5796
= 5806 5807
spec 5259 5187 5260
spec 5808 5316 5809
subst 5579 5625 5583 5805 5810
subst 5579 5583 5191 5623 5811
+ 5188 3926
+ 5577 5171
= 5814 5806
= 5171 1
* 5308 1
* 5312 5
= 5818 1
* 5307 1
+ 55 5820
* 51 5
* 5311 5
+ 5822 5823
= 5824 1
+ 1 5820
+ 5 5823
= 5827 8
= 5823 1
* 5181 1
+ 5830 5517
* 5200 5
* 512 5
+ 5832 5833
= 5834 1
+ 5182 5517
+ 5201 5833
= 5837 5222
* 512 1
= 5839 5524
spec 66 364 903
spec 5840 1 5841
refl 5836
law 5843
subst 5838 5517 5183 5842 5844
+ 1 5833
= 5834 5846
= 5832 1
* 127 5183
* 364 5202
= 5850 1
* 1 127
* 5852 364
* 5185 1
* 5 5517
= 5854 5855
spec 86 1 903
spec 85 127 5857
spec 5856 364 5858
* 127 1
* 5860 364
* 364 5
* 5862 512
= 5863 5524
= 5517 5183
spec 66 127 903
spec 5865 1 5866
refl 5861
law 5868
subst 5864 5860 5852 5867 5869
= 1 5863
* 5862 1
* 364 59
= 5872 5873
* 5833 1
* 512 59
= 5875 5876
all 5877
spec 86 127 903
spec 5878 1 5879
spec 5874 364 5880
subst 5871 5861 5849 5881 5869
subst 5851 5861 5853 5870 5882
subst 5851 5853 5182 5859 5883
* 127 5517
* 364 5833
= 5886 5517
refl 5885
law 5888
subst 5887 5517 5183 5842 5889
* 5200 1
* 364 5839
= 5891 5892
spec 5878 364 5879
spec 5893 1 5894
subst 5848 5885 5849 5890 5895
subst 5848 5849 5182 5884 5896
refl 5831
law 5898
subst 5847 5830 5182 5897 5899
subst 5835 5836 5315 5845 5900
* 5311 1
+ 5891 5839
= 5902 5903
* 5472 1
* 5241 1
+ 5906 59
= 5905 5907
all 5908
spec 80 5181 903
spec 5909 364 5910
spec 5904 1 5911
subst 5829 5831 5315 5901 5912
refl 5826
law 5914
subst 5828 5820 5315 5913 5915
+ 1 5823
= 5824 5917
spec 56 1 903
refl 5821
law 5920
subst 5918 55 1 5919 5921
subst 5825 5826 5316 5916 5922
* 5312 1
+ 55 5902
= 5924 5925
spec 2213 5307 2214
spec 5926 1 5927
subst 5819 5821 5316 5923 5928
= 5171 64
subst 5930 781 5308 5558 5174
subst 5816 5817 5316 5929 5931
refl 5813
law 5933
subst 5815 3926 5316 5932 5934
+ 1 5171
= 5179 5936
= 5167 1
= 5167 4085
= 5166 1
= 5166 70
refl 5160
law 5942
subst 5941 781 5308 5558 5943
subst 5940 5342 5195 5388 5944
refl 5161
law 5946
subst 5939 5160 5195 5945 5947
subst 5938 5225 5188 5263 5948
+ 5161 3926
refl 5950
law 5951
subst 5937 5161 5188 5949 5952
subst 5180 5813 5574 5935 5953
subst 5180 5574 5191 5812 5954
subst 5180 5191 5154 5573 5955
subst 5169 3926 17 5178 5956
subst 5159 5161 512 5165 5957
mp 5155 5156 5958
intro 5959
mp 5152 903 5960
intro 5961
gen 5962
mp 5146 903 5963
intro 5964
dne 5965
mp 5143 903 5966
intro 5967
gen 5968
mp 465 5138 5969
intro 5970
dne 5971
mp 479 5132 5972
intro 5973
intro 5974
intro 5975
gen 5976
gen 5977
gen 5978
gen 5979
gen 5980
mp 489 5125 5981
intro 5982
* 127 112
+ 5984 17
* 666 5985
+ 112 5986
= 5987 1
* 5 112
* 1 5989
* 17 112
* 1 5991
* 112 112
* 17 5993
* 1 5994
+ 17 5991
+ 5 5996
+ 5995 5997
+ 5992 5998
+ 5990 5999
+ 64 6000
* 5 5985
+ 6002 112
* 6003 561
+ 6004 17
= 1 6005
= 6005 1
+ 5995 5996
+ 5992 6008
+ 5990 6009
+ 64 6010
+ 6011 5
* 5 17
* 17 127
* 5 6014
* 112 127
* 5 6016
* 127 127
* 112 6018
* 5 6019
+ 112 6016
+ 6020 6021
+ 6017 6022
+ 6015 6023
+ 6013 6024
+ 6025 17
= 6026 1
+ 6010 5
+ 64 6028
+ 6024 17
+ 6013 6030
+ 6013 1
= 6031 6032
= 6030 1
+ 6009 5
+ 5990 6035
+ 6023 17
+ 6015 6037
+ 6015 1
= 6038 6039
= 6037 1
+ 6008 5
+ 5992 6042
+ 6022 17
+ 6017 6044
+ 6017 1
= 6045 6046
= 6044 1
+ 5996 5
+ 5995 6049
+ 6021 17
+ 6020 6051
+ 6020 1
= 6052 6053
= 6051 1
+ 5 5991
+ 17 6056
+ 112 25
+ 17 113
= 6058 6059
all 5774
spec 34 17 903
spec 6061 5 6062
spec 6060 5991 6063
+ 5991 5
+ 17 6065
+ 6016 17
+ 112 6067
= 6068 113
+ 6016 1
+ 1 6016
= 6070 6071
spec 15 5991 903
spec 6072 5 6073
refl 6066
law 6075
subst 6069 6065 6056 6074 6076
+ 6021 1
+ 112 6070
= 6078 6079
+ 2564 1
= 6081 5772
all 6082
spec 23 17 903
spec 6083 5991 6084
spec 6080 5 6085
subst 6055 6066 6057 6077 6086
subst 6055 6057 5997 6064 6087
refl 6050
law 6089
subst 6054 6049 5997 6088 6090
+ 6022 1
+ 6020 6078
= 6092 6093
* 364 364
* 127 6095
* 17 6096
+ 6097 5
+ 6098 1
+ 6097 8
= 6099 6100
all 6101
spec 23 5995 903
spec 6102 5996 6103
spec 6094 5 6104
subst 6048 6050 5998 6091 6105
refl 6043
law 6107
subst 6047 6042 5998 6106 6108
+ 6023 1
+ 6017 6092
= 6110 6111
* 17 5181
+ 6113 5
+ 6114 1
+ 6113 8
= 6115 6116
all 6117
spec 23 5992 903
spec 6118 6008 6119
spec 6112 5 6120
subst 6041 6043 5999 6109 6121
refl 6036
law 6123
subst 6040 6035 5999 6122 6124
+ 6024 1
+ 6015 6110
= 6126 6127
* 112 364
* 17 6129
+ 6130 5
+ 6131 1
+ 6130 8
= 6132 6133
all 6134
spec 23 5990 903
spec 6135 6009 6136
spec 6128 5 6137
subst 6034 6036 6000 6125 6138
refl 6029
law 6140
subst 6033 6028 6000 6139 6141
+ 6025 1
+ 6013 6126
= 6143 6144
+ 6065 1
+ 5991 8
= 6146 6147
all 6148
spec 23 64 903
spec 6149 6010 6150
spec 6145 5 6151
subst 6027 6029 6001 6142 6152
= 6005 42
= 6004 1
+ 5992 17
+ 64 6156
* 6157 2188
+ 6017 112
+ 6013 6159
* 6160 5501
= 6161 1
+ 64 5990
+ 6163 6009
+ 6013 6015
+ 6165 1
+ 6013 6039
= 6166 6167
spec 6149 5990 6150
spec 6168 6009 6169
* 64 2188
* 6156 2188
+ 6171 6172
* 6013 5501
* 6159 5501
+ 6174 6175
= 6176 1
+ 6163 6172
+ 6165 6175
= 6179 6166
= 6175 1
+ 5992 5995
+ 6182 5996
+ 6017 6020
+ 6184 1
+ 6017 6053
= 6185 6186
spec 6118 5995 6119
spec 6187 5996 6188
* 5992 2188
* 17 2188
+ 6190 6191
* 6017 5501
* 112 5501
+ 6193 6194
= 6195 1
+ 6182 6191
+ 6184 6194
= 6198 6185
= 6194 1
+ 5355 5991
* 112 51
+ 6202 6016
= 6203 6071
spec 53 17 903
refl 6201
law 6206
subst 6204 5355 17 6205 6207
* 112 216
+ 6202 238
= 6209 6210
* 127 8
+ 2283 5860
= 6212 6213
all 6214
spec 74 17 903
spec 6215 51 6216
spec 6211 112 6217
subst 6200 6201 5996 6208 6218
refl 6197
law 6220
subst 6199 6191 5996 6219 6221
+ 1 6194
= 6195 6223
= 6193 1
* 5992 51
* 5992 112
+ 6226 6227
* 6017 51
* 6017 127
+ 6229 6230
= 6231 1
+ 5992 6227
+ 6017 6230
= 6234 6046
= 6230 1
* 5991 112
* 1 6237
* 6016 127
* 5 6239
= 6240 59
* 6016 1
* 112 5860
= 6242 6243
* 2283 1
* 127 59
= 6245 6246
all 6247
spec 86 17 903
spec 6248 112 6249
spec 6244 112 6250
refl 6238
law 6252
subst 6241 6237 5994 6251 6253
* 6017 1
* 5 6242
= 6255 6256
spec 85 5991 5857
spec 6257 112 6258
subst 6236 6238 5995 6254 6259
refl 6233
law 6261
subst 6235 6227 5995 6260 6262
+ 1 6230
= 6231 6264
spec 53 5992 903
refl 6228
law 6267
subst 6265 6226 5992 6266 6268
subst 6232 6233 6182 6263 6269
* 6017 216
+ 6229 6255
= 6271 6272
* 6113 8
* 6113 5
* 6113 1
+ 6275 6276
= 6274 6277
all 6278
spec 74 5992 903
spec 6279 51 6280
spec 6273 112 6281
subst 6225 6228 6182 6270 6282
refl 6192
law 6284
subst 6224 6190 6182 6283 6285
subst 6196 6197 6183 6222 6286
* 6159 1
+ 6255 238
= 6288 6289
* 6114 1
+ 6276 59
= 6291 6292
all 6293
spec 80 5992 903
spec 6294 17 6295
spec 6290 2188 6296
subst 6181 6192 6183 6287 6297
subst 6181 6183 6009 6189 6298
refl 6178
law 6300
subst 6180 6172 6009 6299 6301
+ 1 6175
= 6176 6303
= 6174 1
* 64 51
* 64 112
+ 6306 6307
* 6013 51
* 6013 127
+ 6309 6310
= 6311 1
+ 64 6307
+ 6013 6310
= 6314 6032
* 6013 1
* 5 70
= 6316 6317
spec 85 5 5857
spec 6318 112 6319
refl 6313
law 6321
subst 6315 6307 5990 6320 6322
+ 1 6310
= 6311 6324
spec 53 64 903
refl 6308
law 6327
subst 6325 6306 64 6326 6328
subst 6312 6313 6163 6323 6329
* 6013 216
+ 6309 6316
= 6331 6332
* 5991 8
* 5991 5
* 5991 1
+ 6335 6336
= 6334 6337
all 6338
spec 74 64 903
spec 6339 51 6340
spec 6333 112 6341
subst 6305 6308 6163 6330 6342
refl 6173
law 6344
subst 6304 6171 6163 6343 6345
subst 6177 6178 6164 6302 6346
* 6160 1
+ 6316 6288
= 6348 6349
* 6065 1
+ 6336 59
= 6351 6352
all 6353
spec 80 64 903
spec 6354 6156 6355
spec 6350 2188 6356
subst 6162 6173 6164 6347 6357
subst 6162 6164 6011 6170 6358
* 6157 283
* 6160 561
= 6361 6348
= 561 1
spec 5752 51 5753
= 1 5527
= 5527 1
= 5534 193
add0 112
law 6368
refl 2233
law 6370
subst 6367 2232 112 6369 6371
addS 112 0
law 6373
subst 6366 2233 283 6372 6374
refl 2227
law 6376
subst 6365 2227 283 6375 6377
subst 6363 2227 2188 6364 6378
refl 6360
law 6380
subst 6362 283 2188 6379 6381
* 1 561
= 6004 6383
= 6003 1
+ 64 5992
+ 6386 17
+ 6013 6017
+ 6388 1
+ 6013 6046
= 6389 6390
spec 6149 5992 6150
spec 6391 17 6392
= 6003 2223
= 6002 1
* 1 6056
* 5 25
+ 6013 59
= 6397 6398
spec 73 5 5406
spec 6399 5991 6400
= 6002 59
= 5985 1
= 5985 42
= 5860 5852
spec 66 112 903
spec 6405 17 6406
refl 445
law 6408
subst 6404 348 5991 6407 6409
subst 6403 6065 6056 6074 6410
refl 448
law 6412
subst 6402 445 6056 6411 6413
subst 6395 6396 6386 6401 6414
refl 449
law 6416
subst 6394 448 6386 6415 6417
subst 6385 6387 6157 6393 6418
refl 450
law 6420
subst 6384 449 6157 6419 6421
subst 6155 6360 6158 6382 6422
subst 6155 6158 6011 6359 6423
refl 451
law 6425
subst 6154 450 6011 6424 6426
subst 6007 6012 6001 6153 6427
subst 6006 451 6001 6428 6426
+ 5995 6056
+ 5992 6430
+ 5990 6431
+ 64 6432
+ 17 6433
+ 17 6016
+ 6020 6435
+ 6017 6436
+ 6015 6437
+ 6013 6438
+ 112 6439
= 6440 1
+ 17 6432
+ 64 6442
+ 112 6438
+ 6013 6444
= 6445 6032
= 6444 1
+ 17 6431
+ 5990 6448
+ 112 6437
+ 6015 6450
= 6451 6039
= 6450 1
+ 17 6430
+ 5992 6454
+ 112 6436
+ 6017 6456
= 6457 6046
= 6456 1
+ 5995 6057
+ 112 6435
+ 6020 6461
= 6462 6053
refl 6460
law 6464
subst 6463 6057 5997 6064 6465
+ 112 6053
+ 6020 113
= 6467 6468
spec 6061 5995 6062
spec 6469 6056 6470
subst 6459 6460 5998 6466 6471
refl 6455
law 6473
subst 6458 6454 5998 6472 6474
+ 112 6046
+ 6017 113
= 6476 6477
spec 6061 5992 6062
spec 6478 6430 6479
subst 6453 6455 5999 6475 6480
refl 6449
law 6482
subst 6452 6448 5999 6481 6483
+ 112 6039
+ 6015 113
= 6485 6486
spec 6061 5990 6062
spec 6487 6431 6488
subst 6447 6449 6000 6484 6489
refl 6443
law 6491
subst 6446 6442 6000 6490 6492
+ 112 6032
+ 6013 113
= 6494 6495
spec 6061 64 6062
spec 6496 6432 6497
subst 6441 6443 6001 6493 6498
= 5987 113
= 5986 1
* 1 112
+ 1 6502
+ 51 6503
* 6504 6056
* 5 127
+ 5 6506
+ 51 6507
* 6508 6435
= 6509 1
+ 5990 6182
+ 64 6511
+ 6056 6512
+ 6015 6184
+ 6013 6514
+ 6435 6515
= 6516 1
+ 5995 5991
+ 5992 6518
+ 5990 6519
+ 64 6520
+ 5 6521
+ 6020 6016
+ 6017 6523
+ 6015 6524
+ 6013 6525
+ 17 6526
= 6527 1
+ 5 6520
+ 64 6529
+ 17 6525
+ 6013 6531
= 6532 6032
= 6531 1
+ 5 6519
+ 5990 6535
+ 17 6524
+ 6015 6537
= 6538 6039
= 6537 1
+ 5 6518
+ 5992 6541
+ 17 6523
+ 6017 6543
= 6544 6046
+ 17 6053
+ 6020 25
= 6546 6547
spec 5605 5995 5606
spec 6548 5991 6549
refl 6542
law 6551
subst 6545 6541 6430 6550 6552
+ 17 6046
+ 6017 25
= 6554 6555
spec 5605 5992 5606
spec 6556 6518 6557
subst 6540 6542 6431 6553 6558
refl 6536
law 6560
subst 6539 6535 6431 6559 6561
+ 17 6039
+ 6015 25
= 6563 6564
spec 5605 5990 5606
spec 6565 6519 6566
subst 6534 6536 6432 6562 6567
refl 6530
law 6569
subst 6533 6529 6432 6568 6570
+ 17 6032
+ 6013 25
= 6572 6573
spec 5605 64 5606
spec 6574 6520 6575
subst 6528 6530 6433 6571 6576
+ 5991 6512
+ 5 6578
+ 6016 6515
+ 17 6580
= 6581 25
= 6580 1
+ 5991 6511
+ 64 6584
+ 6016 6514
+ 6013 6586
= 6587 6032
= 6586 1
+ 5991 6182
+ 5990 6590
+ 6016 6184
+ 6015 6592
= 6593 6039
= 6592 1
+ 5991 5995
+ 5992 6596
+ 6016 6020
+ 6017 6598
= 6599 6046
spec 6072 5995 6073
refl 6597
law 6602
subst 6600 6596 6518 6601 6603
+ 6016 6046
+ 6017 6070
= 6605 6606
+ 5181 8
+ 5181 1
+ 5 6609
= 6608 6610
all 6611
spec 34 5991 903
spec 6612 5992 6613
spec 6607 5995 6614
subst 6595 6597 6519 6604 6615
refl 6591
law 6617
subst 6594 6590 6519 6616 6618
+ 6016 6039
+ 6015 6070
= 6620 6621
spec 6612 5990 6613
spec 6622 6182 6623
subst 6589 6591 6520 6619 6624
refl 6585
law 6626
subst 6588 6584 6520 6625 6627
+ 6016 6032
+ 6013 6070
= 6629 6630
spec 6612 64 6613
spec 6631 6511 6632
subst 6583 6585 6521 6628 6633
refl 6579
law 6635
subst 6582 6578 6521 6634 6636
+ 6435 1
+ 17 6070
= 6638 6639
spec 5259 5991 5260
spec 6640 6512 6641
subst 6517 6579 6522 6637 6642
subst 6517 6522 6433 6577 6643
* 51 6056
* 6503 6056
+ 6645 6646
* 51 6435
* 6507 6435
+ 6648 6649
= 6650 1
+ 6056 6646
+ 6435 6649
= 6653 6638
= 6649 1
+ 5990 5995
+ 6386 6656
+ 6015 6020
+ 6388 6658
= 6659 1
+ 5992 6656
+ 64 6661
+ 6017 6658
+ 6013 6663
= 6664 6032
+ 6017 6039
+ 6015 6046
= 6666 6667
+ 6113 1
+ 5 6669
= 6116 6670
all 6671
spec 34 5992 903
spec 6672 5990 6673
spec 6668 5995 6674
refl 6662
law 6676
subst 6665 6661 6511 6675 6677
spec 6391 6656 6392
subst 6660 6662 6512 6678 6679
* 6502 6056
+ 6396 6681
* 5 6435
* 6506 6435
+ 6683 6684
= 6685 1
+ 6386 6681
+ 6388 6684
= 6688 6389
= 6684 1
* 6502 5
* 6502 5991
+ 6691 6692
* 6506 17
* 6506 6016
+ 6694 6695
= 6696 1
+ 5990 6692
+ 6015 6695
= 6699 6039
= 6695 1
* 112 5991
* 1 6702
* 127 6016
* 5 6704
= 6705 59
= 6704 1
* 348 112
* 5984 127
= 6709 5852
refl 6708
law 6711
subst 6710 348 5991 6407 6712
= 1 6709
* 5984 1
* 127 238
= 6715 6716
all 5874
spec 86 112 903
spec 6718 17 6719
spec 6717 112 6720
subst 6714 6708 6702 6721 6712
subst 6707 6708 6237 6713 6722
subst 6707 6237 5994 6251 6723
refl 6703
law 6725
subst 6706 6702 5994 6724 6726
* 6506 1
* 5 5860
= 6728 6729
spec 85 112 5857
spec 6730 5991 6731
subst 6701 6703 5995 6727 6732
refl 6698
law 6734
subst 6700 6692 5995 6733 6735
+ 1 6695
= 6696 6737
= 6694 1
* 1 148
* 5 146
= 6741 59
spec 6405 5 6406
refl 6740
law 6744
subst 6742 148 5989 6743 6745
spec 6730 5 6731
subst 6739 6740 5990 6746 6747
refl 6693
law 6749
subst 6738 6691 5990 6748 6750
subst 6697 6698 6656 6736 6751
* 6506 25
+ 6694 6728
= 6753 6754
* 17 364
* 6756 8
* 6756 5
* 6756 1
+ 6758 6759
= 6757 6760
all 6761
spec 74 6502 903
spec 6762 5 6763
spec 6755 5991 6764
subst 6690 6693 6656 6752 6765
refl 6687
law 6767
subst 6689 6681 6656 6766 6768
+ 1 6684
= 6685 6770
refl 6682
law 6772
subst 6771 6396 6386 6401 6773
subst 6686 6687 6657 6769 6774
* 6507 1
+ 59 6728
= 6776 6777
spec 79 6502 5432
spec 6778 6056 6779
subst 6655 6682 6657 6775 6780
subst 6655 6657 6512 6680 6781
refl 6652
law 6783
subst 6654 6646 6512 6782 6784
+ 1 6649
= 6650 6786
= 6648 1
* 51 5991
+ 5822 6789
* 51 6016
+ 4872 6791
= 6792 1
+ 5 6789
+ 17 6791
= 6795 25
spec 56 5991 903
refl 6794
law 6798
subst 6796 6789 5991 6797 6799
+ 1 6791
= 6792 6801
spec 56 5 903
refl 6790
law 6804
subst 6802 5822 5 6803 6805
subst 6793 6794 6056 6800 6806
* 51 25
+ 4872 55
= 6808 6809
* 51 8
+ 5822 55
= 6811 6812
all 6813
spec 74 51 903
spec 6814 5 6815
spec 6810 5991 6816
subst 6788 6790 6056 6807 6817
refl 6647
law 6819
subst 6787 6645 6056 6818 6820
subst 6651 6652 6513 6785 6821
* 6508 1
+ 55 6776
= 6823 6824
spec 2213 6503 2214
spec 6825 6056 6826
subst 6510 6647 6513 6822 6827
subst 6510 6513 6433 6644 6828
* 6504 445
* 6508 5985
= 6831 6823
refl 6830
law 6833
subst 6832 445 6056 6411 6834
* 1 5985
= 5986 6836
= 666 1
+ 6503 51
+ 6507 51
= 6840 1
+ 51 6502
+ 1 6842
+ 5 216
+ 51 8
= 6844 6845
spec 34 1 903
spec 33 51 6847
spec 6846 6502 6848
+ 6502 51
+ 1 6850
+ 6506 51
+ 5 6852
= 6853 8
+ 6506 1
+ 1 6506
= 6855 6856
spec 15 6502 903
spec 6857 51 6858
refl 6851
law 6860
subst 6854 6850 6842 6859 6861
+ 6507 1
+ 5 6855
= 6863 6864
spec 22 6502 5301
spec 6865 51 6866
subst 6841 6851 6843 6862 6867
subst 6841 6843 6504 6849 6868
s 6503
= 1 6840
+ 6503 0
s 6872
+ 6507 0
s 6874
= 6875 193
add0 6503
law 6877
refl 6873
law 6879
subst 6876 6872 6503 6878 6880
addS 6503 0
law 6882
subst 6841 6873 6870 6881 6883
refl 6839
law 6885
subst 6871 6839 6870 6884 6886
= 666 193
= 568 1
* 5501 5
= 6890 1
+ 5822 2283
= 6892 1
+ 1 238
+ 5 2283
= 6895 8
spec 6405 1 6406
refl 6894
law 6898
subst 6896 238 6502 6897 6899
+ 1 2283
= 6892 6901
refl 2207
law 6903
subst 6902 55 1 5919 6904
subst 6893 6894 6503 6900 6905
* 5501 1
+ 55 5860
= 6907 6908
spec 2213 112 2214
spec 6909 1 6910
subst 6891 2207 6503 6906 6911
= 568 64
refl 288
law 6914
subst 6913 283 2188 6379 6915
subst 6889 2206 6503 6912 6916
refl 444
law 6918
subst 6888 288 6503 6917 6919
subst 6838 6870 6839 6887 6920
subst 6838 6839 6504 6869 6921
refl 446
law 6923
subst 6837 444 6504 6922 6924
subst 6501 6830 6505 6835 6925
subst 6501 6505 6433 6829 6926
refl 447
law 6928
subst 6500 446 6433 6927 6929
subst 5988 6434 6001 6499 6930
subst 5988 6001 451 6429 6931
gen 6932
gen 6933
gen 6934
gen 6935
mp 456 5983 6936
intro 6937
imp 423 4695
all 6939
imp 6940 89
all 6941
imp 6942 89
imp 204 6943
all 6944
spec 6944 1 903
spec 92 1 903
mp 92 6946 6947
intro 6948
imp 287 4695
all 6950
imp 6951 89
all 6952
imp 6953 89
imp 379 6954
imp 6944 6955
all 6956
= 7 0
imp 6958 89
all 6959
imp 6960 89
imp 6961 434
all 6962
imp 6963 89
all 6964
imp 6965 89
imp 97 6966
ind 6944
* 6 112
s 6969
* 6970 1
* 303 0
s 6972
= 6971 6973
imp 6974 89
all 6975
imp 6976 89
imp 6961 6977
all 6978
spec 6964 0 903
spec 181 1 903
imp 97 186
imp 3259 6982
imp 108 951
imp 1374 6984
all 6985
spec 125 193 903
spec 6986 0 6987
spec 6983 1 6988
mp 6961 6989 903
spec 97 1 903
mp 97 6990 6991
mp 180 6981 6992
intro 6993
dne 6994
intro 6995
gen 6996
mp 6979 6980 6997
intro 6998
intro 6999
mp 6967 6968 7000
spec 3885 5 3886
mp 102 7002 3888
mp 379 7003 903
mp 204 903 7004
= 7 561
imp 7006 89
all 7007
imp 7008 89
* 934 17
s 7010
= 4705 7011
imp 7012 89
all 7013
imp 7014 89
imp 7009 7015
all 7016
imp 7017 89
all 7018
imp 7019 89
* 384 5
= 7021 4914
imp 7022 89
all 7023
imp 7024 89
imp 7025 89
all 7026
= 169 112
imp 7028 89
all 7029
imp 7030 89
= 113 112
imp 7032 89
all 7033
imp 7034 89
* 514 5
= 7036 4925
imp 7037 89
all 7038
imp 7039 89
imp 7040 89
all 7041
imp 7042 89
imp 4686 7043
imp 991 7044
imp 3402 7045
imp 3395 7046
imp 2883 3449
imp 229 7048
all 7049
* 685 5
s 4957
= 7051 7052
imp 7053 89
all 7054
imp 7055 89
imp 7056 89
all 7057
imp 7058 89
imp 379 7059
imp 3538 7060
imp 7050 7061
imp 3445 7062
all 7063
= 216 519
imp 7065 89
all 7066
imp 7067 89
= 59 690
imp 7069 89
all 7070
imp 7071 89
imp 363 7072
imp 229 7073
all 7074
* 2666 5
* 817 1
s 7077
= 7076 7078
imp 7079 89
all 7080
imp 7081 89
imp 7082 89
all 7083
imp 7084 89
imp 379 7085
imp 375 7086
imp 7075 7087
imp 7068 7088
all 7089
all 7090
spec 400 112 903
spec 7091 17 7092
spec 7064 17 7093
spec 7047 5 7094
mp 359 7095 903
mp 371 7096 903
spec 92 17 903
mp 7035 7097 7098
mp 7031 7099 903
= 7 563
imp 7101 89
all 7102
imp 7103 89
* 971 17
s 7105
= 5093 7106
imp 7107 89
all 7108
imp 7109 89
imp 7104 7110
all 7111
imp 7112 89
all 7113
imp 7114 89
= 7 954
imp 7116 89
all 7117
imp 7118 89
* 3686 1
* 3717 17
s 7121
= 7120 7122
imp 7123 89
all 7124
imp 7125 89
imp 7119 7126
all 7127
imp 7128 89
all 7129
imp 7130 89
* 127 7106
+ 7132 17
* 971 7133
s 7134
= 5093 7135
imp 7136 89
all 7137
imp 7138 89
imp 7104 7139
all 7140
* 17 4914
+ 7142 1
spec 7129 7143 903
* 2666 1
= 7145 5
imp 7146 89
all 7147
imp 7148 89
s 5171
* 4754 7150
* 112 7150
+ 7152 5
* 934 7153
s 7154
= 1 7135
* 971 1
s 7157
* 127 7158
+ 7159 1
* 971 7160
s 7161
* 5063 7158
= 7162 7163
* 3717 1
s 7165
* 5 7166
+ 7167 1
* 3717 7168
s 7169
* 3717 5
s 7171
* 7172 7166
= 7170 7173
all 7174
spec 411 934 903
spec 7175 112 7176
spec 7164 5 7177
refl 7155
law 7179
subst 7156 7155 7151 7178 7180
= 1 127
imp 7182 89
* 5063 7106
= 5093 7184
imp 7185 89
all 7186
imp 7187 89
* 3717 364
s 7189
= 7145 7190
imp 7191 89
all 7192
imp 7193 89
* 7190 5
= 7145 7195
imp 7196 89
all 7197
imp 7198 89
imp 7194 7199
= 5017 17
imp 7201 89
all 7202
imp 7203 89
= 5017 69
imp 7205 89
all 7206
imp 7207 89
imp 7204 7208
all 7209
* 193 512
s 7211
spec 249 7212 903
spec 7210 4754 7213
spec 7200 7150 7214
= 7120 7190
imp 7216 89
all 7217
imp 7218 89
imp 5090 7219
spec 7220 1 903
spec 209 127 4638
spec 252 1 903
spec 251 127 7223
mp 7104 7224 903
mp 911 7222 7225
mp 7183 7226 903
mp 1003 7221 7227
mp 5097 7215 7228
mp 7188 903 7229
intro 7230
* 3717 112
s 7232
* 7190 7233
= 7120 7234
imp 7235 89
all 7236
imp 7237 89
subst 4104 1 127 903 4228
* 954 690
s 7240
* 7241 1
= 7242 5
imp 7243 89
all 7244
imp 7245 89
* 7150 4754
= 1 7184
* 5063 1
* 1 5063
= 7249 7250
spec 66 4754 903
spec 7251 7150 7252
refl 7151
law 7254
subst 7248 7151 7247 7253 7255
* 563 519
s 7257
* 7258 1
= 7259 7106
imp 7260 89
all 7261
imp 7262 89
= 7242 7233
imp 7264 89
all 7265
imp 7266 89
* 7233 5
= 7242 7268
imp 7269 89
all 7270
imp 7271 89
imp 7267 7272
* 1537 822
s 7274
* 7275 1
= 7276 17
imp 7277 89
all 7278
imp 7279 89
= 7276 69
imp 7281 89
all 7282
imp 7283 89
imp 7280 7284
all 7285
* 561 512
s 7287
spec 249 7288 903
spec 7286 7150 7289
spec 7273 4754 7290
* 7288 17
= 7292 7150
spec 7261 17 903
mp 7293 7294 903
intro 7295
mp 7263 7291 7296
subst 7246 7247 7151 7256 7297
subst 7238 127 1 7239 7298
mp 7188 903 7299
intro 7300
mp 7183 7231 7301
intro 7302
dne 7303
subst 7149 7151 7155 7181 7304
intro 7305
gen 7306
mp 7141 7144 7307
intro 7308
mp 7131 903 7309
intro 7310
gen 7311
mp 7024 903 7312
intro 7313
dne 7314
mp 7115 903 7315
intro 7316
gen 7317
mp 7027 7100 7318
intro 7319
dne 7320
mp 7020 903 7321
intro 7322
gen 7323
mp 6942 7005 7324
intro 7325
dne 7326
intro 7327
intro 7328
gen 7329
mp 6957 7001 7330
mp 6945 6949 7331
intro 7332
intro 7333
gen 7334
gen 7335
mp 443 6938 7336
intro 7337
s 148
* 17 7339
+ 7340 5
* 112 7341
s 7342
= 7343 1
* 17 17
* 5 7345
* 1 7346
* 1 17
+ 7348 6013
+ 7347 7349
+ 51 7350
s 348
* 7352 7339
= 1 7353
= 7353 1
+ 51 6013
+ 51 7348
* 7356 7357
+ 51 5991
+ 51 5989
* 7359 7360
= 7361 1
+ 7347 6013
+ 7357 7363
* 5 5994
+ 7365 5991
+ 7360 7366
= 7367 1
+ 7348 7363
+ 51 7369
+ 5989 7366
+ 51 7371
= 7372 216
+ 7365 1
+ 5989 7374
+ 5989 1
+ 7365 7376
= 7375 7377
+ 6014 8
+ 6014 1
+ 5 7380
= 7379 7381
all 7382
spec 34 7348 903
spec 7383 7347 7384
spec 7378 6013 7385
refl 7370
law 7387
subst 7373 7369 7350 7386 7388
+ 7360 1
+ 51 7376
= 7390 7391
+ 2209 1
= 7393 6845
all 7394
spec 23 51 903
spec 7395 7348 7396
spec 7392 7363 7397
subst 7368 7370 7351 7389 7398
* 51 7357
* 6013 7357
+ 7400 7401
* 51 7360
* 5991 7360
+ 7403 7404
= 7405 1
+ 7357 7401
+ 7360 7404
= 7408 7390
= 7404 1
+ 6013 7347
+ 5991 1
+ 1 5991
= 7412 7413
spec 15 6013 903
spec 7414 7347 7415
* 6013 7348
+ 6309 7417
* 5991 51
* 5991 5989
+ 7419 7420
= 7421 1
+ 6013 7417
+ 5991 7420
= 7424 7412
= 7420 1
* 1 7345
* 5 7427
* 5 5993
* 17 7429
= 7430 1
* 64 7345
spec 6318 7345 6319
* 59 7345
* 69 5993
* 1 5993
= 7435 7436
= 70 7348
spec 66 5 903
spec 7438 1 7439
refl 7434
law 7441
subst 7437 59 64 7440 7442
= 1 7435
* 148 1
* 112 59
= 7445 7446
all 7447
spec 86 5 903
spec 7448 1 7449
spec 84 7345 7450
subst 7444 7434 7428 7451 7442
subst 7431 7434 7432 7443 7452
subst 7431 7432 7347 7433 7453
* 17 7348
* 5 7455
* 112 5989
* 17 7457
= 7458 70
= 7457 1
* 7348 17
* 5989 1
* 5 238
= 7462 7463
spec 85 17 5857
spec 7464 17 7465
* 70 17
* 148 112
= 7468 6502
= 238 6502
spec 66 17 903
spec 7470 1 7471
refl 7467
law 7473
subst 7469 70 7348 7472 7474
= 1 7468
spec 6248 1 6249
spec 7447 17 7477
subst 7476 7467 7455 7478 7474
subst 7460 7467 7461 7475 7479
subst 7460 7461 7427 7466 7480
refl 7456
law 7482
subst 7459 7455 7427 7481 7483
* 17 238
= 6336 7485
spec 7448 17 7449
spec 7486 7348 7487
subst 7426 7456 7428 7484 7488
subst 7426 7428 7347 7454 7489
refl 7423
law 7491
subst 7425 7417 7347 7490 7492
+ 1 7420
= 7421 7494
spec 53 6013 903
refl 7418
law 7497
subst 7495 6309 6013 7496 7498
subst 7422 7423 7411 7493 7499
* 5991 216
+ 7419 6336
= 7501 7502
* 6016 8
* 6016 5
+ 7505 6242
= 7504 7506
all 7507
spec 74 6013 903
spec 7508 51 7509
spec 7503 7348 7510
subst 7410 7418 7411 7500 7511
subst 7410 7411 7363 7416 7512
refl 7407
law 7514
subst 7409 7401 7363 7513 7515
+ 1 7404
= 7405 7517
= 7403 1
* 51 51
* 51 7348
+ 7520 7521
* 51 5989
+ 7520 7523
= 7524 1
+ 51 7521
+ 51 7523
= 7527 216
spec 56 7348 903
refl 7526
law 7530
subst 7528 7521 7348 7529 7531
+ 1 7523
= 7524 7533
spec 56 51 903
refl 7522
law 7536
subst 7534 7520 51 7535 7537
subst 7525 7526 7357 7532 7538
* 51 216
+ 7520 55
= 7540 7541
spec 6814 51 6815
spec 7542 7348 7543
subst 7519 7522 7357 7539 7544
refl 7402
law 7546
subst 7518 7400 7357 7545 7547
subst 7406 7407 7364 7516 7548
* 7359 1
+ 55 6336
= 7550 7551
spec 2213 6013 2214
spec 7552 7357 7553
subst 7362 7402 7364 7549 7554
subst 7362 7364 7351 7399 7555
* 7356 402
* 7359 7339
= 7558 7550
= 7339 1
+ 7348 51
+ 1 5989
= 7376 7562
spec 15 7348 903
spec 7563 51 7564
s 7348
+ 5989 51
= 1 7567
= 7567 1
+ 7348 0
s 7570
+ 5989 0
s 7572
= 7573 193
add0 7348
law 7575
refl 7571
law 7577
subst 7574 7570 7348 7576 7578
addS 7348 0
law 7580
subst 7569 7571 7566 7579 7581
refl 7561
law 7583
subst 7568 7561 7566 7582 7584
= 7339 193
refl 402
law 7587
subst 7586 70 7348 7472 7588
subst 7560 7566 7561 7585 7589
subst 7560 7561 7357 7565 7590
refl 7557
law 7592
subst 7559 402 7357 7591 7593
* 1 7339
= 7353 7595
= 7352 1
+ 6013 51
spec 7414 51 7415
s 6013
+ 5991 51
= 1 7601
= 7601 1
+ 6013 0
s 7604
+ 5991 0
s 7606
= 7607 193
add0 6013
law 7609
refl 7605
law 7611
subst 7608 7604 6013 7610 7612
addS 6013 0
law 7614
subst 7603 7605 7600 7613 7615
refl 7598
law 7617
subst 7602 7598 7600 7616 7618
= 7352 193
spec 7470 5 7471
refl 407
law 7622
subst 7620 69 6013 7621 7623
subst 7597 7600 7598 7619 7624
subst 7597 7598 7356 7599 7625
refl 408
law 7627
subst 7596 407 7356 7626 7628
subst 7355 7557 7358 7594 7629
subst 7355 7358 7351 7556 7630
subst 7354 408 7351 7631 7628
+ 7350 51
+ 5989 5991
+ 7365 7634
+ 7635 51
= 7636 1
+ 51 7349
+ 7347 7638
+ 7365 216
+ 51 7374
= 7640 7641
* 17 6019
+ 7643 8
+ 7643 1
+ 5 7645
= 7644 7646
all 7647
spec 34 7347 903
spec 7648 51 7649
spec 7642 7349 7650
+ 7349 51
+ 7347 7652
+ 7634 51
+ 7365 7654
= 7655 7374
= 7654 1
+ 7348 7356
+ 5989 216
= 7659 7391
spec 7383 51 7384
spec 7660 6013 7661
+ 7348 7598
+ 5989 7601
= 7664 7376
refl 7663
law 7666
subst 7665 7598 7356 7599 7667
+ 7634 1
+ 5989 7412
= 7669 7670
+ 6014 5
+ 7672 1
= 7673 7379
all 7674
spec 23 7348 903
spec 7675 6013 7676
spec 7671 51 7677
subst 7657 7663 7658 7668 7678
subst 7657 7658 7638 7662 7679
refl 7653
law 7681
subst 7656 7652 7638 7680 7682
+ 7635 1
+ 7365 7669
= 7684 7685
+ 7643 5
+ 7687 1
= 7688 7644
all 7689
spec 23 7347 903
spec 7690 7349 7691
spec 7686 51 7692
subst 7637 7653 7639 7683 7693
subst 7637 7639 7351 7651 7694
s 7350
= 1 7636
+ 7350 0
s 7698
+ 7635 0
s 7700
= 7701 193
add0 7350
law 7703
refl 7699
law 7705
subst 7702 7698 7350 7704 7706
addS 7350 0
law 7708
subst 7637 7699 7696 7707 7709
refl 7633
law 7711
subst 7697 7633 7696 7710 7712
= 7343 193
= 7342 1
* 1 6013
+ 7716 5
+ 1 7717
* 17 7718
* 5 5991
+ 7720 17
+ 5 7721
* 112 7722
= 7723 1
* 17 7717
+ 70 7725
* 112 7721
+ 148 7727
= 7728 1
+ 7348 7725
+ 5989 7727
= 7731 7376
= 7727 1
* 17 7716
+ 7734 69
* 112 7720
+ 7736 348
= 7737 1
+ 7347 69
+ 7365 348
= 7740 7374
refl 7739
law 7742
subst 7741 69 6013 7621 7743
+ 1 348
= 7737 7745
= 7736 1
* 17 6013
* 1 7748
* 5 6702
= 7750 59
= 6702 1
* 6013 17
spec 7486 17 7487
* 69 17
= 6708 6502
refl 7755
law 7757
subst 7756 69 6013 7621 7758
= 1 6708
* 348 1
* 112 70
= 7761 7762
spec 6248 5 6249
spec 7763 17 7764
subst 7760 7755 7748 7765 7758
subst 7752 7755 7753 7759 7766
subst 7752 7753 7346 7754 7767
refl 7749
law 7769
subst 7751 7748 7346 7768 7770
* 7348 6013
spec 7464 6013 7465
* 70 6013
* 148 5991
= 7775 5992
refl 7774
law 7777
subst 7776 70 7348 7472 7778
= 1 7775
spec 7447 6013 7477
subst 7780 7774 7734 7781 7778
subst 7747 7774 7772 7779 7782
subst 7747 7772 7749 7773 7783
subst 7747 7749 7347 7771 7784
refl 7735
law 7786
subst 7746 7734 7347 7785 7787
subst 7738 7739 7363 7744 7788
+ 7720 1
* 112 7790
+ 7736 238
= 7791 7792
spec 6215 7716 6216
spec 7793 5 7794
subst 7733 7735 7363 7789 7795
refl 7730
law 7797
subst 7732 7725 7363 7796 7798
+ 1 7727
= 7728 7800
refl 7726
law 7802
subst 7801 70 7348 7472 7803
subst 7729 7730 7369 7799 7804
spec 6215 1 6216
spec 5368 7717 7806
subst 7724 7726 7369 7805 7807
subst 7724 7369 7350 7386 7808
= 7342 238
= 7341 1
+ 7717 1
+ 7721 5
= 7813 1
+ 7716 13
+ 7720 8
+ 5 7790
= 7816 7817
* 17 6016
+ 7819 8
+ 7819 1
+ 5 7821
= 7820 7822
all 7823
spec 34 7716 903
spec 7824 1 7825
spec 7818 5 7826
+ 7716 8
+ 7720 18
= 7829 7790
refl 7828
law 7831
subst 7830 8 13 5563 7832
+ 7721 1
+ 7720 25
= 7834 7835
+ 7819 5
+ 7837 1
= 7838 7820
all 7839
spec 23 7716 903
spec 7840 5 7841
spec 7836 1 7842
subst 7814 7828 7815 7833 7843
subst 7814 7815 7718 7827 7844
= 7341 13
= 7340 1
* 5 7357
* 17 7360
= 7849 1
+ 5 7716
spec 4664 7716 4665
* 5 7348
+ 5352 7853
* 17 5989
+ 5355 7855
= 7856 1
+ 5 7853
+ 17 7855
= 7859 25
= 7855 1
* 64 17
spec 6318 17 6319
* 59 17
* 69 112
= 7865 6502
refl 7864
law 7867
subst 7866 59 64 7440 7868
= 1 7865
spec 84 17 7450
subst 7870 7864 7853 7871 7868
subst 7861 7864 7862 7869 7872
subst 7861 7862 7716 7863 7873
refl 7858
law 7875
subst 7860 7853 7716 7874 7876
+ 1 7855
= 7856 7878
refl 7854
law 7880
subst 7879 5352 5 5378 7881
subst 7857 7858 7851 7877 7882
spec 5385 7348 5386
subst 7850 7854 7851 7883 7884
subst 7850 7851 7717 7852 7885
= 7340 70
refl 403
law 7888
subst 7887 402 7357 7591 7889
subst 7847 7848 7717 7886 7890
refl 404
law 7892
subst 7846 403 7717 7891 7893
subst 7811 7812 7718 7845 7894
refl 405
law 7896
subst 7810 404 7718 7895 7897
subst 7715 7719 7350 7809 7898
refl 406
law 7900
subst 7714 405 7350 7899 7901
subst 7344 7696 7633 7713 7902
subst 7344 7633 7351 7695 7903
subst 7344 7351 408 7632 7904
gen 7905
gen 7906
gen 7907
mp 412 7338 7908
intro 7909
* 3073 5
* 7288 1
s 7912
= 7911 7913
imp 7914 89
all 7915
imp 7916 89
imp 7917 89
all 7918
imp 7919 89
= 58 364
imp 7921 89
all 7922
spec 3401 193 903
spec 220 1 903
mp 220 7924 7925
= 113 127
imp 7927 89
all 7928
imp 7929 89
imp 635 186
imp 3221 7931
spec 6986 17 6987
spec 7932 112 7933
+ 193 5
= 7935 17
spec 421 5 903
+ 6 17
= 7938 1
+ 51 13
+ 168 5
= 1 7941
= 7941 1
+ 2186 5
= 7944 1
+ 51 18
= 7946 216
refl 6845
law 7948
subst 7947 8 13 5563 7949
+ 2186 1
+ 51 25
= 7951 7952
spec 7395 5 7396
spec 7953 1 7954
subst 7945 6845 7940 7950 7955
= 7941 13
= 168 1
+ 5 51
spec 4664 51 4665
= 1 2222
= 2222 1
+ 5 0
s 7963
= 2231 193
add0 5
law 7966
refl 7964
law 7968
subst 7965 7963 5 7967 7969
addS 5 0
law 7971
subst 7962 7964 6 7970 7972
refl 7959
law 7974
subst 7961 7959 6 7973 7975
subst 7958 7959 2209 7960 7976
refl 7
law 7978
subst 7957 6 2209 7977 7979
subst 7943 7393 7940 7956 7980
subst 7942 7 7940 7981 7979
+ 216 5
spec 7395 1 7396
spec 7394 5 7984
= 7938 42
= 6 1
+ 1 51
spec 15 1 903
spec 14 51 7989
= 1 7959
= 7959 1
+ 1 0
s 7993
= 7964 193
add0 1
law 7996
refl 7994
law 7998
subst 7995 7993 1 7997 7999
addS 1 0
law 8001
subst 7992 7994 193 8000 8002
refl 7988
law 8004
subst 7991 7988 193 8003 8005
subst 7987 7988 216 7990 8006
refl 7935
law 8008
subst 7986 193 216 8007 8009
subst 7939 7983 7940 7985 8010
subst 7939 7940 7 7982 8011
subst 7939 7 17 903 8012
mp 7936 7937 8013
intro 8014
mp 423 7934 8015
mp 7930 8016 903
mp 4686 7926 8017
* 766 5
s 7259
= 8019 8020
imp 8021 89
all 8022
imp 8023 89
imp 8024 89
all 8025
imp 8026 89
* 3073 1
* 3072 3072
* 3072 8029
s 8030
= 8028 8031
imp 8032 89
all 8033
= 216 3072
imp 8035 89
all 8036
imp 8037 89
spec 346 380 903
= 216 568
imp 8040 89
all 8041
imp 8042 89
imp 229 8043
imp 4861 8044
spec 236 168 903
spec 8045 364 8046
mp 4857 8047 4893
mp 3445 8048 903
mp 8038 8039 8049
* 919 5
s 7242
= 8051 8052
imp 8053 89
all 8054
imp 8055 89
imp 8056 89
all 8057
imp 8058 89
* 561 17
* 561 765
* 8060 8061
+ 8062 5
* 766 8063
= 8064 8020
imp 8065 89
all 8066
imp 8067 89
* 283 5
* 283 3072
* 8069 8070
+ 8071 1
spec 8057 8072 903
* 3073 8072
* 7288 8071
s 8075
= 8074 8076
spec 8066 8071 903
= 8064 1
* 3073 8071
+ 8080 8028
* 766 8062
+ 8082 8019
= 8083 1
+ 8080 8031
* 765 765
* 765 8086
s 8087
+ 8082 8088
= 8089 1
* 513 8071
s 8091
+ 8080 8092
* 3453 8062
s 8094
+ 8082 8095
= 8096 1
+ 3073 513
* 8098 8071
s 8099
+ 766 3453
* 8101 8062
s 8102
* 1 8062
s 8104
= 8103 8105
= 1 7258
= 7258 1
+ 283 168
* 8109 512
s 8110
+ 561 283
* 8112 519
s 8113
= 8114 1
+ 3072 513
s 8116
= 1 8101
+ 766 1
+ 765 1
s 8120
= 8119 8121
spec 11 3072 903
spec 8122 513 8123
refl 8098
law 8125
subst 8118 8098 8117 8124 8126
= 8114 193
* 8112 1
+ 571 288
= 8129 8130
+ 563 5
* 8132 1
+ 4100 59
= 8133 8134
all 8135
spec 80 283 903
spec 8136 168 8137
spec 8131 512 8138
refl 8111
law 8140
subst 8128 8110 8116 8139 8141
subst 8115 8117 8098 8127 8142
* 1 519
s 8144
= 7258 8145
+ 283 17
s 8147
= 1 8112
addS 283 17
law 8150
refl 8109
law 8152
subst 8149 8109 8148 8151 8153
= 563 193
+ 561 112
= 1 8156
refl 8147
law 8158
subst 8157 8147 127 903 8159
refl 561
law 8161
subst 8155 127 8147 8160 8162
subst 5526 8148 8109 8154 8163
refl 7288
law 8165
subst 8146 561 8109 8164 8166
subst 8108 8111 8098 8143 8167
subst 8107 7288 8098 8168 8166
refl 8100
law 8170
subst 8106 8098 7288 8169 8171
+ 8080 8091
s 8173
+ 8082 8094
s 8175
= 8176 193
= 1 8102
* 8101 1
* 766 1
* 3453 1
+ 8180 8181
= 8179 8182
+ 919 5
* 8184 1
* 919 1
+ 8186 59
= 8185 8187
all 8188
spec 80 3073 903
spec 8189 513 8190
spec 8183 8071 8191
refl 8099
law 8193
subst 8178 8099 8173 8192 8194
refl 8174
law 8196
subst 8177 8173 8099 8195 8197
addS 8080 8091
law 8199
subst 8097 8174 8100 8198 8200
subst 8097 8100 8076 8172 8201
+ 8082 193
= 8089 8203
= 1 8094
= 8094 1
* 168 8069
* 512 8070
* 8207 8208
* 519 8061
* 1 8210
= 8211 8087
* 283 8060
= 1 8213
= 8213 1
* 168 5
* 283 8216
* 283 17
* 561 8218
= 8219 571
refl 8217
law 8221
subst 8220 8216 512 903 8222
+ 7720 5989
+ 6013 8224
+ 5 8225
= 1 8219
= 8219 1
+ 5 6013
* 2188 8229
* 5501 5996
= 8231 1
+ 8229 8224
+ 5996 1
+ 17 7412
= 8234 8235
spec 5259 6013 5260
spec 8236 8224 8237
* 51 8229
* 112 8229
+ 8239 8240
* 51 5996
* 127 5996
+ 8242 8243
= 8244 1
+ 8229 8240
+ 5996 8243
= 8247 8234
= 8243 1
+ 5989 7720
+ 1 6014
= 7380 8251
spec 15 5989 903
spec 8252 7720 8253
* 112 6013
+ 148 8255
* 127 5991
+ 146 8257
= 8258 1
+ 5989 8255
+ 6014 8257
= 8261 7380
= 8257 1
* 5 348
* 17 5984
= 8265 70
refl 8264
law 8267
subst 8266 348 5991 6407 8268
* 5989 17
* 6014 1
* 17 5860
= 8271 8272
spec 7448 112 7449
spec 8273 17 8274
* 148 17
* 146 112
= 8277 6502
refl 8276
law 8279
subst 8278 148 5989 6743 8280
= 1 8277
* 146 1
* 127 70
= 8283 8284
spec 6718 5 6719
spec 8285 17 8286
subst 8282 8276 8255 8287 8280
subst 8263 8276 8270 8281 8288
subst 8263 8270 8264 8275 8289
subst 8263 8264 7720 8269 8290
refl 8260
law 8292
subst 8262 8255 7720 8291 8293
+ 1 8257
= 8258 8295
refl 8256
law 8297
subst 8296 148 5989 6743 8298
subst 8259 8260 8250 8294 8299
* 127 25
+ 146 5860
= 8301 8302
* 364 8
+ 5862 5517
= 8304 8305
all 8306
spec 74 112 903
spec 8307 5 8308
spec 8303 6013 8309
subst 8249 8256 8250 8300 8310
subst 8249 8250 8224 8254 8311
refl 8246
law 8313
subst 8248 8240 8224 8312 8314
+ 1 8243
= 8244 8316
= 8242 1
* 51 6013
+ 5822 8319
+ 4872 6789
= 8321 1
+ 5 8319
+ 17 6789
= 8324 25
spec 56 6013 903
refl 8323
law 8327
subst 8325 8319 6013 8326 8328
+ 1 6789
= 8321 8330
refl 8320
law 8332
subst 8331 5822 5 6803 8333
subst 8322 8323 8229 8329 8334
spec 6810 6013 6816
subst 8318 8320 8229 8335 8336
refl 8241
law 8338
subst 8317 8239 8229 8337 8339
subst 8245 8246 8233 8315 8340
spec 6909 8229 6910
subst 8232 8241 8233 8341 8342
subst 8232 8233 8226 8238 8343
* 2188 8216
* 5501 8218
= 8346 6907
= 8218 1
* 2186 5
* 2188 17
= 8350 1
+ 5822 69
+ 4872 348
= 8353 1
+ 5 69
+ 17 348
= 8356 25
refl 8355
law 8358
subst 8357 69 6013 7621 8359
= 8353 7745
refl 8352
law 8362
subst 8361 5822 5 6803 8363
subst 8354 8355 8229 8360 8364
spec 2208 5 2215
subst 8351 8352 8229 8365 8366
= 8218 7348
refl 8216
law 8369
subst 8368 168 2186 2246 8370
subst 8348 8349 8229 8367 8371
refl 8345
law 8373
subst 8347 8216 8229 8372 8374
* 1 8218
= 8219 8376
subst 8377 283 2188 6379 8222
subst 8228 8345 8230 8375 8378
subst 8228 8230 8226 8344 8379
subst 8227 8217 8226 8380 8222
+ 5 5989
* 2186 8382
+ 17 6014
* 2188 8384
= 8385 1
+ 6013 7720
+ 8382 8387
+ 5991 7819
+ 8384 8389
= 8390 1
+ 5989 8387
+ 5 8392
+ 6014 8389
+ 17 8394
= 8395 25
= 8394 1
+ 6013 8250
+ 6014 7819
+ 5991 8399
= 8400 7412
refl 8398
law 8402
subst 8401 8250 8224 8254 8403
+ 6014 7412
+ 5991 7380
= 8405 8406
+ 6129 8
+ 6129 1
+ 5 8409
= 8408 8410
all 8411
spec 34 5989 903
spec 8412 6013 8413
spec 8407 7720 8414
subst 8397 8398 8225 8404 8415
refl 8393
law 8417
subst 8396 8392 8225 8416 8418
+ 8384 1
+ 17 7380
= 8420 8421
spec 5259 5989 5260
spec 8422 8387 8423
subst 8391 8393 8226 8419 8424
* 51 8382
* 17 8382
+ 8426 8427
* 51 8384
* 112 8384
+ 8429 8430
= 8431 1
+ 8382 8427
+ 8384 8430
= 8434 8420
= 8430 1
+ 69 7855
* 112 6014
+ 348 8438
= 8439 1
+ 6013 7855
+ 5991 8438
= 8442 7412
= 8438 1
* 6013 112
spec 7486 112 7487
* 348 127
= 8447 5852
refl 7865
law 8449
subst 8448 69 6013 7621 8450
= 1 8447
spec 7763 112 7764
subst 8452 7865 7855 8453 8450
subst 8444 7865 8445 8451 8454
subst 8444 8445 7720 8446 8455
refl 8441
law 8457
subst 8443 7855 7720 8456 8458
+ 1 8438
= 8439 8460
refl 8437
law 8462
subst 8461 69 6013 7621 8463
subst 8440 8441 8387 8459 8464
* 112 25
+ 348 238
= 8466 8467
spec 6215 5 6216
spec 8468 5989 8469
subst 8436 8437 8387 8465 8470
refl 8433
law 8472
subst 8435 8427 8387 8471 8473
+ 1 8430
= 8431 8475
= 8429 1
+ 5822 7523
* 51 6014
+ 4872 8479
= 8480 1
+ 5 7523
+ 17 8479
= 8483 25
spec 56 5989 903
refl 8482
law 8486
subst 8484 7523 5989 8485 8487
+ 1 8479
= 8480 8489
refl 8478
law 8491
subst 8490 5822 5 6803 8492
subst 8481 8482 8382 8488 8493
spec 6810 5989 6816
subst 8477 8478 8382 8494 8495
refl 8428
law 8497
subst 8476 8426 8382 8496 8498
subst 8432 8433 8388 8474 8499
spec 2208 8382 2215
subst 8386 8428 8388 8500 8501
subst 8386 8388 8226 8425 8502
* 2186 8069
* 2188 8060
= 8505 2206
= 8060 1
* 2188 5
* 5501 17
= 8509 1
+ 5822 148
+ 4872 146
= 8512 1
+ 5 148
+ 17 146
= 8515 25
refl 8514
law 8517
subst 8516 148 5989 6743 8518
+ 1 146
= 8512 8520
refl 8511
law 8522
subst 8521 5822 5 6803 8523
subst 8513 8514 8382 8519 8524
spec 6909 5 6910
subst 8510 8511 8382 8525 8526
= 8060 7348
refl 8069
law 8529
subst 8528 283 2188 6379 8530
subst 8507 8508 8382 8527 8531
refl 8504
law 8533
subst 8506 8069 8382 8532 8534
* 1 8060
= 8213 8536
refl 8207
law 8538
subst 8537 168 2186 2246 8539
subst 8215 8504 8383 8535 8540
subst 8215 8383 8226 8503 8541
subst 8215 8226 8217 8381 8542
subst 8215 8217 3072 8223 8543
subst 8214 8207 3072 8544 8539
* 765 1
= 8546 8087
= 1 8210
= 8210 1
* 512 283
* 8550 3072
* 519 561
* 8552 765
* 1 765
= 8553 8554
* 519 1
= 8556 8144
spec 66 512 903
spec 8557 283 8558
refl 8551
law 8560
subst 8555 8550 3072 8559 8561
= 1 8553
* 8552 1
* 519 571
= 8564 8565
* 690 5
* 8567 1
* 690 59
= 8568 8569
all 8570
spec 86 512 903
spec 8571 283 8572
spec 8566 3072 8573
subst 8563 8551 8208 8574 8561
subst 8549 8551 8029 8562 8575
refl 8208
law 8577
subst 8548 8208 8029 8576 8578
refl 8030
law 8580
subst 8547 8029 8208 8579 8581
subst 8212 3072 8207 8545 8582
* 8060 1
* 3453 8584
* 8213 8556
= 8585 8586
* 4974 59
* 690 1
* 568 8589
= 8588 8590
all 8591
* 2281 59
* 2647 70
= 8593 8594
all 8595
all 8596
spec 354 168 903
spec 8597 512 8598
spec 8592 8069 8599
spec 8587 8070 8600
subst 8206 8209 8030 8583 8601
refl 8091
law 8603
subst 8205 8091 8030 8602 8604
refl 8085
law 8606
subst 8204 8030 8091 8605 8607
subst 8090 8093 8076 8202 8608
+ 8082 1
= 8083 8610
refl 8081
law 8612
subst 8611 8028 8031 903 8613
subst 8084 8085 8076 8609 8614
+ 8062 1
* 766 8616
+ 8082 8180
= 8617 8618
* 919 8
+ 8051 8186
= 8620 8621
all 8622
spec 74 3073 903
spec 8623 8071 8624
spec 8619 1 8625
subst 8079 8081 8076 8615 8626
mp 8077 8078 8627
intro 8628
mp 8068 8073 8629
intro 8630
mp 8059 903 8631
intro 8632
gen 8633
mp 8034 8050 8634
intro 8635
dne 8636
mp 8027 903 8637
intro 8638
gen 8639
mp 7923 8018 8640
intro 8641
dne 8642
mp 7920 903 8643
intro 8644
gen 8645
mp 378 903 8646
intro 8647
dne 8648
intro 8649
intro 8650
intro 8651
intro 8652
gen 8653
gen 8654
gen 8655
gen 8656
mp 401 7910 8657
intro 8658
* 5984 69
= 8660 1
* 112 83
* 112 69
* 127 8663
= 8664 1
* 112 6317
* 146 148
= 1 8667
spec 8285 70 8286
refl 350
law 8670
subst 8668 350 8666 8669 8671
= 8664 5860
= 8663 1
* 17 148
= 1 8675
= 8675 1
= 8675 70
refl 6317
law 8679
subst 8678 70 7348 7472 8680
subst 8677 7853 7716 7874 8681
subst 8676 6317 7716 8682 8680
* 17 64
= 8255 1
* 1 69
= 8264 59
refl 8686
law 8688
subst 8687 69 6013 7621 8689
* 7348 5
spec 7464 5 7465
* 70 5
= 8276 7348
refl 8693
law 8695
subst 8694 70 7348 7472 8696
= 1 8276
spec 7447 5 7477
subst 8698 8693 8684 8699 8696
subst 8685 8693 8691 8697 8700
subst 8685 8691 8686 8692 8701
subst 8685 8686 7716 8690 8702
= 8663 238
refl 83
law 8705
subst 8704 59 64 7440 8706
subst 8674 8684 7716 8703 8707
subst 8674 7716 6317 8683 8708
refl 8662
law 8710
subst 8673 83 6317 8709 8711
subst 8665 8666 350 8672 8712
spec 6717 59 6720
subst 8661 8662 350 8713 8714
gen 8715
gen 8716
gen 8717
gen 8718
mp 355 8659 8719
intro 8720
spec 337 1 903
mp 229 8722 903
* 168 1
* 17 7345
s 8725
= 8724 8726
imp 8727 89
all 8728
imp 8729 89
s 59
* 6 8731
= 8732 341
spec 8728 8731 903
s 64
* 193 8735
* 1 1
* 1 8737
s 8738
= 8736 8739
subst 3700 5 193 903 3702
s 6
* 6 5
s 8743
* 8742 8744
= 8745 1
+ 8737 8738
+ 8737 8747
+ 8737 8748
+ 1 8749
+ 1 8750
+ 1 8751
+ 51 8752
+ 51 8753
* 193 193
* 193 8755
s 8756
* 6 6
* 6 8758
s 8759
= 1 8760
= 8760 1
+ 8753 51
+ 339 340
+ 339 8764
+ 339 8765
+ 5 8766
+ 5 8767
+ 5 8768
+ 51 8769
+ 8770 51
= 8771 1
+ 8752 51
+ 51 8773
+ 8769 51
+ 51 8775
= 8776 216
= 8775 1
+ 51 8751
+ 1 8779
spec 6846 8751 6848
+ 8751 51
+ 1 8782
+ 8768 51
+ 5 8784
= 8785 8
= 8784 1
+ 51 8750
+ 1 8788
spec 6846 8750 6848
+ 8750 51
+ 1 8791
+ 8767 51
+ 5 8793
= 8794 8
= 8793 1
+ 51 8749
+ 1 8797
spec 6846 8749 6848
+ 8749 51
+ 1 8800
+ 8766 51
+ 5 8802
= 8803 8
= 8802 1
+ 51 8748
+ 8737 8806
+ 339 216
+ 339 1
+ 51 8809
= 8808 8810
+ 7345 8
+ 7345 1
+ 5 8813
= 8812 8814
all 8815
spec 34 8737 903
spec 8816 51 8817
spec 8811 8748 8818
+ 8748 51
+ 8737 8820
+ 8765 51
+ 339 8822
= 8823 8809
= 8822 1
+ 51 8747
+ 8737 8826
spec 8811 8747 8818
+ 8747 51
+ 8737 8829
+ 8764 51
+ 339 8831
= 8832 8809
= 8831 1
+ 51 8738
+ 8737 8835
spec 8811 8738 8818
+ 8738 51
+ 8737 8838
+ 340 51
+ 339 8840
= 8841 8809
+ 340 1
+ 1 340
= 8843 8844
spec 15 8738 903
spec 8845 51 8846
refl 8839
law 8848
subst 8842 8838 8835 8847 8849
+ 8764 1
+ 339 8843
= 8851 8852
+ 7345 5
+ 8854 1
= 8855 8812
all 8856
spec 23 8737 903
spec 8857 8738 8858
spec 8853 51 8859
subst 8834 8839 8836 8850 8860
subst 8834 8836 8826 8837 8861
refl 8830
law 8863
subst 8833 8829 8826 8862 8864
+ 8765 1
+ 339 8851
= 8866 8867
spec 8857 8747 8858
spec 8868 51 8869
subst 8825 8830 8827 8865 8870
subst 8825 8827 8806 8828 8871
refl 8821
law 8873
subst 8824 8820 8806 8872 8874
+ 8766 1
+ 339 8866
= 8876 8877
spec 8857 8748 8858
spec 8878 51 8879
subst 8805 8821 8807 8875 8880
subst 8805 8807 8797 8819 8881
refl 8801
law 8883
subst 8804 8800 8797 8882 8884
+ 8767 1
+ 5 8876
= 8886 8887
spec 22 8749 5301
spec 8888 51 8889
subst 8796 8801 8798 8885 8890
subst 8796 8798 8788 8799 8891
refl 8792
law 8893
subst 8795 8791 8788 8892 8894
+ 8768 1
+ 5 8886
= 8896 8897
spec 22 8750 5301
spec 8898 51 8899
subst 8787 8792 8789 8895 8900
subst 8787 8789 8779 8790 8901
refl 8783
law 8903
subst 8786 8782 8779 8902 8904
+ 8769 1
+ 5 8896
= 8906 8907
spec 22 8751 5301
spec 8908 51 8909
subst 8778 8783 8780 8905 8910
subst 8778 8780 8753 8781 8911
refl 8774
law 8913
subst 8777 8773 8753 8912 8914
+ 8770 1
+ 51 8906
= 8916 8917
spec 7395 8752 7396
spec 8918 51 8919
subst 8772 8774 8754 8915 8920
s 8753
= 1 8771
+ 8753 0
s 8924
+ 8770 0
s 8926
= 8927 193
add0 8753
law 8929
refl 8925
law 8931
subst 8928 8924 8753 8930 8932
addS 8753 0
law 8934
subst 8772 8925 8922 8933 8935
refl 8763
law 8937
subst 8923 8763 8922 8936 8938
= 8760 193
= 8759 1
+ 1 8737
+ 1 8942
+ 51 8943
* 216 8944
+ 5 339
+ 5 8946
+ 51 8947
* 2209 8948
= 8949 1
+ 1 8748
+ 8944 8951
+ 5 8765
+ 8948 8953
= 8954 1
+ 8943 8951
+ 51 8956
+ 8947 8953
+ 51 8958
= 8959 216
= 8958 1
+ 8942 8951
+ 1 8962
+ 8946 8953
+ 5 8964
= 8965 8
= 8964 1
+ 8737 8951
+ 1 8968
+ 339 8953
+ 5 8970
= 8971 8
+ 339 8
+ 5 8809
= 8973 8974
spec 8816 1 8817
spec 8975 8748 8976
refl 8969
law 8978
subst 8972 8968 8750 8977 8979
+ 8946 1
= 8981 8974
spec 22 8737 5301
spec 8982 8951 8983
subst 8967 8969 8751 8980 8984
refl 8963
law 8986
subst 8966 8962 8751 8985 8987
+ 8947 1
+ 5 8981
= 8989 8990
spec 22 8942 5301
spec 8991 8951 8992
subst 8961 8963 8752 8988 8993
refl 8957
law 8995
subst 8960 8956 8752 8994 8996
+ 8948 1
+ 51 8989
= 8998 8999
spec 7395 8943 7396
spec 9000 8951 9001
subst 8955 8957 8753 8997 9002
* 51 8944
* 1 8944
+ 9004 9005
* 51 8948
* 5 8948
+ 9007 9008
= 9009 1
+ 8944 9005
+ 8948 9008
= 9012 8998
= 9008 1
* 1 8943
+ 52 9015
* 5 8947
+ 5352 9017
= 9018 1
+ 1 9015
+ 5 9017
= 9021 8
= 9017 1
* 1 8942
+ 8737 9024
* 5 8946
+ 339 9026
= 9027 8809
* 5 8
+ 339 59
= 9029 9030
spec 73 1 5406
spec 9031 8737 9032
refl 9025
law 9034
subst 9028 9024 8747 9033 9035
spec 9031 8942 9032
subst 9023 9025 8748 9036 9037
refl 9020
law 9039
subst 9022 9015 8748 9038 9040
+ 1 9017
= 9018 9042
refl 9016
law 9044
subst 9043 52 1 5414 9045
subst 9019 9020 8951 9041 9046
spec 5421 8943 5422
subst 9014 9016 8951 9047 9048
refl 9011
law 9050
subst 9013 9005 8951 9049 9051
+ 1 9008
= 9009 9053
= 9007 1
* 51 8943
+ 7520 9056
* 51 8947
+ 7520 9058
= 9059 1
+ 51 9056
+ 51 9058
= 9062 216
= 9058 1
* 51 8942
+ 55 9065
* 51 8946
+ 5822 9067
= 9068 1
+ 1 9065
+ 5 9067
= 9071 8
= 9067 1
* 51 8737
+ 55 9074
* 51 339
+ 5822 9076
= 9077 1
+ 1 9074
+ 5 9076
= 9080 8
spec 56 8737 903
refl 9079
law 9083
subst 9081 9074 8737 9082 9084
+ 1 9076
= 9077 9086
refl 9075
law 9088
subst 9087 55 1 5919 9089
subst 9078 9079 8942 9085 9090
spec 6814 1 6815
spec 6813 8737 9092
subst 9073 9075 8942 9091 9093
refl 9070
law 9095
subst 9072 9065 8942 9094 9096
+ 1 9067
= 9068 9098
refl 9066
law 9100
subst 9099 55 1 5919 9101
subst 9069 9070 8943 9097 9102
spec 6813 8942 9092
subst 9064 9066 8943 9103 9104
refl 9061
law 9106
subst 9063 9056 8943 9105 9107
+ 1 9058
= 9059 9109
refl 9057
law 9111
subst 9110 7520 51 7535 9112
subst 9060 9061 8944 9108 9113
spec 7542 8943 7543
subst 9055 9057 8944 9114 9115
refl 9006
law 9117
subst 9054 9004 8944 9116 9118
subst 9010 9011 8952 9052 9119
spec 2213 1 2214
spec 2212 8944 9121
subst 8950 9006 8952 9120 9122
subst 8950 8952 8753 9003 9123
* 216 8755
* 2209 8758
= 9126 2210
= 8758 1
* 216 216
* 2209 2209
= 9130 1
+ 216 8942
spec 7394 8942 7984
* 1 216
+ 7540 9134
* 51 2209
* 5 2209
+ 9136 9137
= 9138 1
+ 216 9134
+ 2209 9137
= 9141 7393
= 9137 1
+ 52 8737
+ 5352 339
+ 1 339
= 9145 9146
refl 9144
law 9148
subst 9147 52 1 5414 9149
spec 5421 1 5422
subst 9143 9144 8942 9150 9151
refl 9140
law 9153
subst 9142 9134 8942 9152 9154
+ 1 9137
= 9138 9156
= 9136 1
+ 7520 5822
= 9159 1
+ 51 55
+ 51 5822
= 9162 216
refl 9161
law 9164
subst 9163 55 1 5919 9165
+ 1 5822
= 9159 9167
refl 7541
law 9169
subst 9168 7520 51 7535 9170
subst 9160 9161 216 9166 9171
spec 7542 1 7543
subst 9158 7541 216 9172 9173
refl 9135
law 9175
subst 9157 7540 216 9174 9176
subst 9139 9140 9132 9155 9177
spec 2212 216 9121
subst 9131 9135 9132 9178 9179
subst 9131 9132 8944 9133 9180
* 216 193
* 2209 6
= 9183 2210
refl 9182
law 9185
subst 9184 193 216 8007 9186
* 1 6
= 8758 9188
refl 8755
law 9190
subst 9189 193 216 8007 9191
subst 9128 9182 9129 9187 9192
subst 9128 9129 8944 9181 9193
refl 9125
law 9195
subst 9127 8755 8944 9194 9196
* 1 8758
= 8759 9198
refl 8756
law 9200
subst 9199 193 216 8007 9201
subst 8941 9125 8945 9197 9202
subst 8941 8945 8753 9124 9203
refl 8757
law 9205
subst 8940 8756 8753 9204 9206
subst 8762 8922 8763 8939 9207
subst 8762 8763 8754 8921 9208
subst 8761 8757 8754 9209 9206
+ 51 216
+ 51 8942
* 9211 9212
+ 51 2209
+ 51 8946
* 9214 9215
= 9216 1
+ 1 8951
+ 51 9218
+ 9212 9219
+ 5 8953
+ 51 9221
+ 9215 9222
= 9223 1
+ 8942 9219
+ 51 9225
+ 8946 9222
+ 51 9227
= 9228 216
= 9227 1
+ 8737 9219
+ 1 9231
+ 339 9222
+ 5 9233
= 9234 8
= 9233 1
+ 8737 9218
+ 51 9237
+ 339 9221
+ 51 9239
= 9240 216
= 9239 1
spec 8975 8951 8976
subst 9242 8969 8751 8980 9243
refl 9238
law 9245
subst 9241 9237 8751 9244 9246
spec 8811 9218 8818
subst 9236 9238 8779 9247 9248
refl 9232
law 9250
subst 9235 9231 8779 9249 9251
spec 8982 9219 8983
subst 9230 9232 8780 9252 9253
subst 9230 8780 8753 8781 9254
refl 9226
law 9256
subst 9229 9225 8753 9255 9257
+ 9215 1
+ 51 8981
= 9259 9260
spec 7395 8942 7396
spec 9261 9219 9262
subst 9224 9226 8754 9258 9263
* 51 9212
* 216 9212
+ 9265 9266
* 51 9215
* 2209 9215
+ 9268 9269
= 9270 1
+ 9212 9266
+ 9215 9269
= 9273 9259
= 9269 1
+ 1 8747
+ 9212 9276
+ 5 8764
+ 9215 9278
= 9279 1
+ 8942 9276
+ 51 9281
+ 8946 9278
+ 51 9283
= 9284 216
= 9283 1
+ 8737 9276
+ 1 9287
+ 339 9278
+ 5 9289
= 9290 8
spec 8975 8747 8976
refl 9288
law 9293
subst 9291 9287 8951 9292 9294
spec 8982 9276 8983
subst 9286 9288 9218 9295 9296
refl 9282
law 9298
subst 9285 9281 9218 9297 9299
spec 9261 9276 9262
subst 9280 9282 9219 9300 9301
* 1 9212
+ 9265 9303
* 5 9215
+ 9268 9305
= 9306 1
+ 9212 9303
+ 9215 9305
= 9309 9259
= 9305 1
+ 52 9024
+ 5352 9026
= 9313 1
+ 1 9024
+ 5 9026
= 9316 8
refl 9315
law 9318
subst 9317 9024 8747 9033 9319
+ 1 9026
= 9313 9321
refl 9312
law 9323
subst 9322 52 1 5414 9324
subst 9314 9315 9276 9320 9325
spec 5421 8942 5422
subst 9311 9312 9276 9326 9327
refl 9308
law 9329
subst 9310 9303 9276 9328 9330
+ 1 9305
= 9306 9332
= 9268 1
+ 7520 9065
+ 7520 9067
= 9336 1
+ 51 9065
+ 51 9067
= 9339 216
refl 9338
law 9341
subst 9340 9065 8942 9094 9342
= 9336 9098
refl 9335
law 9345
subst 9344 7520 51 7535 9346
subst 9337 9338 9212 9343 9347
spec 7542 8942 7543
subst 9334 9335 9212 9348 9349
refl 9304
law 9351
subst 9333 9265 9212 9350 9352
subst 9307 9308 9277 9331 9353
spec 2212 9212 9121
subst 9275 9304 9277 9354 9355
subst 9275 9277 9219 9302 9356
refl 9272
law 9358
subst 9274 9266 9219 9357 9359
+ 1 9269
= 9270 9361
refl 9267
law 9363
subst 9362 9265 9212 9350 9364
subst 9271 9272 9220 9360 9365
* 9214 1
+ 55 2210
= 9367 9368
spec 2213 216 2214
spec 9369 9212 9370
subst 9217 9267 9220 9366 9371
subst 9217 9220 8754 9264 9372
* 193 1
s 9374
* 9211 9375
* 9214 8744
= 9377 9367
= 8744 1
+ 8942 51
+ 8946 51
= 9381 1
+ 51 8737
+ 1 9383
spec 6846 8737 6848
+ 8737 51
+ 1 9386
+ 339 51
+ 5 9388
= 9389 8
= 8809 9146
spec 15 8737 903
spec 9391 51 9392
refl 9387
law 9394
subst 9390 9386 9383 9393 9395
spec 8982 51 8983
subst 9382 9387 9384 9396 9397
subst 9382 9384 9212 9385 9398
s 8942
= 1 9381
+ 8942 0
s 9402
+ 8946 0
s 9404
= 9405 193
add0 8942
law 9407
refl 9403
law 9409
subst 9406 9402 8942 9408 9410
addS 8942 0
law 9412
subst 9382 9403 9400 9411 9413
refl 9380
law 9415
subst 9401 9380 9400 9414 9416
= 8744 193
= 8743 1
* 216 1
* 2209 5
= 9421 1
+ 55 8737
+ 5822 339
= 9424 9146
refl 9423
law 9426
subst 9425 55 1 5919 9427
spec 2212 1 9121
subst 9422 9423 8942 9428 9429
= 8743 64
refl 9374
law 9432
subst 9431 193 216 8007 9433
subst 9419 9420 8942 9430 9434
refl 9375
law 9436
subst 9418 9374 8942 9435 9437
subst 9379 9400 9380 9417 9438
subst 9379 9380 9212 9399 9439
refl 9376
law 9441
subst 9378 9375 9212 9440 9442
* 1 8744
= 8745 9444
s 193
= 8742 1
+ 216 51
+ 2209 51
= 9449 1
+ 51 7988
+ 51 7959
= 9452 216
refl 9451
law 9454
subst 9453 7988 216 7990 9455
spec 7394 51 7984
subst 9450 9451 9211 9456 9457
s 216
= 1 9449
+ 216 0
s 9461
+ 2209 0
s 9463
= 9464 193
add0 216
law 9466
refl 9462
law 9468
subst 9465 9461 216 9467 9469
addS 216 0
law 9471
subst 9450 9462 9459 9470 9472
refl 9448
law 9474
subst 9460 9448 9459 9473 9475
= 8742 193
refl 9446
law 9478
subst 9477 193 216 8007 9479
subst 9447 9459 9448 9476 9480
subst 9447 9448 9211 9458 9481
* 9446 9375
refl 9483
law 9484
subst 9445 9446 9211 9482 9485
subst 8746 9376 9213 9443 9486
subst 8746 9213 8754 9373 9487
subst 8746 8754 8757 9210 9488
subst 8740 193 5 8741 9489
mp 8733 8734 9490
intro 9491
mp 8730 903 9492
intro 9493
gen 9494
mp 196 8723 9495
intro 9496
dne 9497
intro 9498
gen 9499
mp 347 8721 9500
intro 9501
spec 198 1 903
imp 1221 89
imp 229 9504
spec 189 0 903
spec 9505 1 9506
mp 229 9507 903
subst 4104 1 0 903 4228
mp 1221 9508 9509
intro 9510
mp 192 9503 9511
intro 9512
gen 9513
mp 338 9502 9514
intro 9515
imp 316 89
all 9517
= 3906 17
imp 9519 89
all 9520
imp 9521 89
imp 9522 89
imp 616 9523
imp 9524 89
imp 9525 89
all 9526
imp 9527 89
* 193 5
spec 300 9529 903
spec 9528 17 9530
imp 624 89
all 9532
imp 9533 89
spec 9532 1 903
imp 3913 624
* 381 1
+ 9537 5
= 9538 512
imp 9539 89
all 9540
imp 9541 89
imp 9542 89
imp 2851 9543
imp 9544 89
imp 9545 3274
all 9546
= 309 519
imp 9548 89
all 9549
imp 9550 89
imp 9551 89
imp 307 9552
imp 9553 89
= 519 318
imp 9555 89
all 9556
imp 9557 89
imp 9558 89
imp 307 9559
imp 9560 89
imp 9554 9561
all 9562
all 9563
spec 329 112 903
spec 9564 17 9565
spec 9547 5 9566
spec 9536 1 9567
mp 316 9568 903
mp 325 9535 9569
intro 9570
mp 9534 903 9571
intro 9572
gen 9573
mp 9518 9531 9574
intro 9575
dne 9576
gen 9577
gen 9578
gen 9579
mp 336 9516 9580
intro 9581
mp 315 903 4036
intro 9583
dne 9584
mp 307 903 9585
mp 313 903 903
intro 9587
intro 9588
mp 315 903 9589
intro 9590
dne 9591
spec 464 1 903
= 364 1
= 1 4049
subst 9595 309 127 903 4060
subst 9594 309 318 4061 9596
mp 319 9593 9597
intro 9598
mp 466 903 9599
intro 9600
gen 9601
mp 312 9592 9602
intro 9603
dne 9604
mp 322 9586 9605
intro 9606
intro 9607
gen 9608
gen 9609
gen 9610
gen 9611
mp 330 9582 9612
intro 9613
= 289 168
imp 9615 89
all 9616
imp 9617 89
imp 9618 89
imp 287 9619
imp 9620 89
imp 9621 89
all 9622
imp 9623 89
imp 299 9624
all 9625
= 7 168
imp 9627 89
all 9628
imp 9629 89
+ 8724 5
= 9631 0
imp 9632 89
all 9633
imp 9634 89
imp 9635 89
imp 9630 9636
imp 9637 89
imp 9638 89
all 9639
imp 9640 89
ind 299
+ 58 0
= 9643 0
imp 9644 89
all 9645
imp 9646 89
imp 9647 89
imp 220 9648
imp 9649 89
spec 9639 0 903
mp 220 903 7925
* 193 0
+ 9653 0
= 9654 0
spec 9645 0 903
* 6 0
+ 9657 0
= 9658 1
mul0 193
law 9660
add0 9653
law 9662
subst 9659 9653 0 9661 9663
mp 9655 9656 9664
intro 9665
mp 9647 9652 9666
intro 9667
mp 9650 9651 9668
intro 9669
mp 9641 9642 9670
+ 571 5
= 9672 283
imp 9673 89
all 9674
imp 9675 89
imp 9676 89
imp 7009 9677
imp 9678 89
imp 9679 89
all 9680
imp 9681 89
mp 293 903 903
intro 9683
intro 9684
mp 295 903 9685
intro 9686
dne 9687
+ 4100 5
= 9689 561
imp 9690 89
all 9691
imp 9692 89
imp 9693 89
imp 7104 9694
imp 9695 89
imp 9696 89
all 9697
imp 9698 89
= 6 283
imp 9700 89
s 168
+ 9702 1
= 9703 561
imp 9704 89
all 9705
imp 9706 89
+ 571 168
= 9708 283
imp 9709 89
all 9710
imp 9711 89
imp 9712 89
imp 9707 9713
imp 9714 89
spec 9697 6 903
imp 7958 89
+ 1004 1
= 9718 5
imp 9719 89
all 9720
imp 9721 89
imp 9717 9722
imp 951 9723
spec 210 6 903
spec 9724 283 9725
mp 3242 9726 903
mp 9701 9727 903
mp 9707 903 9728
+ 288 6
= 9730 168
spec 9710 1 903
+ 568 168
= 9733 1
s 289
s 4083
= 9736 193
refl 9735
law 9738
subst 9737 289 17 903 9739
addS 288 5
law 9741
subst 9734 9735 168 9740 9742
mp 9731 9732 9743
intro 9744
mp 9712 9729 9745
intro 9746
mp 9715 9716 9747
intro 9748
mp 9699 903 9749
intro 9750
+ 571 0
= 9752 283
imp 9753 89
all 9754
imp 9755 89
imp 9756 89
imp 4861 9757
imp 9758 89
spec 9697 0 903
spec 220 112 903
mp 4861 903 9761
* 283 193
+ 9763 0
= 9764 168
spec 9754 193 903
+ 4531 0
= 9767 1
+ 288 283
= 4373 1
+ 64 1
+ 64 168
= 9771 9772
= 1 561
= 1 168
refl 6
law 9776
subst 9775 6 283 903 9777
refl 283
law 9779
subst 9774 283 6 9778 9780
+ 58 6
refl 9782
law 9783
subst 9773 6 283 9781 9784
subst 9770 9730 168 9743 9785
mulS 283 1
law 9787
add0 9763
law 9789
subst 9768 9763 9769 9788 9790
subst 9768 9769 168 9786 9791
mp 9765 9766 9792
intro 9793
mp 9756 9762 9794
intro 9795
mp 9759 9760 9796
intro 9797
mp 9699 903 9798
intro 9799
mp 9701 9751 9800
intro 9801
dne 9802
mp 9699 903 9803
intro 9804
gen 9805
mp 292 9688 9806
intro 9807
dne 9808
intro 9809
mp 295 903 4263
intro 9811
dne 9812
mp 287 9810 9813
mp 9682 903 9814
intro 9815
gen 9816
mp 298 903 9817
intro 9818
dne 9819
intro 9820
gen 9821
mp 9626 9671 9822
gen 9823
mp 301 9614 9824
intro 9825
= 8 283
imp 9827 89
all 9828
imp 9829 89
imp 9830 268
imp 229 9831
all 9832
imp 9833 272
imp 9834 89
imp 9835 89
imp 229 9836
imp 9837 89
imp 9838 89
all 9839
imp 9840 89
imp 280 9841
all 9842
= 8 0
imp 9844 89
all 9845
imp 9846 89
imp 9847 268
imp 229 9848
all 9849
imp 9850 200
imp 9851 89
imp 9852 89
imp 229 9853
imp 9854 89
imp 9855 89
all 9856
imp 9857 89
ind 280
= 59 168
imp 9860 89
all 9861
imp 9862 89
imp 9847 9863
imp 229 9864
all 9865
imp 102 89
imp 9866 9867
imp 9868 89
imp 9869 89
imp 220 9870
imp 9871 89
spec 9856 193 903
= 216 0
imp 9874 89
all 9875
imp 9876 89
spec 181 0 903
imp 108 229
imp 225 9879
all 9880
spec 125 51 903
spec 9881 1 9882
spec 9880 0 9883
mp 229 9884 903
mp 9847 9885 903
mp 9877 9878 9886
intro 9887
dne 9888
intro 9889
intro 9890
gen 9891
mp 9866 903 9892
mp 102 9893 3888
intro 9894
mp 9869 9652 9895
intro 9896
mp 9872 9873 9897
intro 9898
mp 9858 9859 9899
= 8 561
imp 9901 89
all 9902
imp 9903 89
imp 9904 268
imp 229 9905
all 9906
imp 635 89
imp 9907 9908
imp 9909 89
imp 9910 89
imp 229 9911
imp 9912 89
imp 9913 89
all 9914
imp 9915 89
* 5 168
= 216 9917
imp 9918 89
all 9919
imp 9920 89
* 17 283
= 59 9922
imp 9923 89
all 9924
imp 9925 89
imp 9830 9926
imp 229 9927
all 9928
= 113 9917
imp 9930 89
all 9931
imp 9932 89
imp 9933 89
imp 9929 9934
imp 9935 89
imp 9936 89
imp 9921 9937
imp 9938 89
spec 9914 9188 903
= 216 168
imp 9941 89
all 9942
imp 9943 89
spec 236 1 903
spec 235 6 9945
mp 229 9946 903
spec 220 5 903
mp 9944 9947 9948
mp 9921 903 9949
imp 9775 89
= 70 112
imp 9952 89
all 9953
imp 9954 89
= 70 148
imp 9956 89
all 9957
imp 9958 89
imp 9955 9959
spec 249 1 903
spec 248 5 9961
spec 9960 168 9962
imp 363 416
imp 229 9964
spec 9965 1 903
mp 229 9966 903
spec 251 17 7223
spec 209 168 4638
mp 9830 9969 903
mp 9951 9970 903
mp 287 9968 9971
mp 264 9967 9972
mp 268 9963 9973
mp 9926 903 9974
intro 9975
= 64 9917
spec 9924 5 903
= 7348 9922
subst 4104 1 168 903 4228
* 1 283
= 288 9981
spec 66 168 903
spec 9982 5 9983
subst 9979 168 1 9980 9984
mp 9977 9978 9985
intro 9986
mp 9926 903 9987
intro 9988
mp 9951 9976 9989
intro 9990
dne 9991
intro 9992
intro 9993
gen 9994
mp 9929 903 9995
= 8 9917
imp 9997 89
all 9998
imp 9999 89
spec 2998 1 2999
spec 4805 9188 10001
mp 121 10002 903
spec 259 1 903
spec 258 6 10004
mp 9944 10005 9948
mp 10000 10003 10006
mp 9933 9996 10007
intro 10008
mp 9936 9950 10009
intro 10010
mp 9939 9940 10011
intro 10012
intro 10013
mp 121 903 903
intro 10015
intro 10016
mp 273 903 10017
intro 10018
dne 10019
mp 121 10014 10020
intro 10021
mp 271 903 903
intro 10023
intro 10024
mp 273 903 10025
intro 10026
dne 10027
mp 271 10022 10028
intro 10029
mp 274 903 903
intro 10031
intro 10032
mp 276 903 10033
intro 10034
dne 10035
mp 274 10030 10036
intro 10037
mp 276 903 3199
intro 10039
dne 10040
mp 229 10038 10041
intro 10042
mp 277 10043 903
mp 9916 903 10044
intro 10045
gen 10046
mp 279 903 10047
intro 10048
dne 10049
intro 10050
gen 10051
mp 9843 9900 10052
gen 10053
mp 282 9826 10054
intro 10055
+ 5355 1
= 10057 69
imp 10058 89
all 10059
imp 10060 89
= 25 5355
imp 10062 89
all 10063
imp 10064 89
= 113 6202
imp 10066 89
all 10067
imp 10068 89
+ 6202 1
= 10070 5
imp 10071 89
all 10072
imp 10073 89
imp 10074 121
imp 10069 10075
spec 4806 5352 4807
spec 10076 59 10077
= 5 5352
spec 4645 5352 4646
= 1 5355
refl 5352
law 10082
subst 10081 5352 5 5378 10083
mp 10079 10080 10084
mp 10065 10078 10085
= 10070 148
imp 10087 89
all 10088
imp 10089 89
imp 229 10090
imp 7035 10091
= 147 2283
imp 10093 89
all 10094
imp 10095 89
imp 108 10096
imp 991 10097
all 10098
= 2699 112
imp 10100 89
all 10101
imp 10102 89
* 364 17
+ 10104 1
= 10105 148
imp 10106 89
all 10107
imp 10108 89
imp 108 10109
imp 10103 10110
all 10111
all 10112
spec 157 5 903
spec 10113 5 10114
spec 10099 51 10115
spec 10092 1 10116
mp 3234 10117 3236
mp 229 10118 903
mp 10061 10086 10119
intro 10120
gen 10121
gen 10122
mp 260 10056 10123
intro 10124
+ 2222 1
= 10126 7959
imp 10127 89
all 10128
imp 10129 89
= 6081 18
imp 10131 89
all 10132
imp 10133 89
imp 10134 4803
all 10135
spec 166 5 903
spec 10136 1 10137
spec 164 51 10138
= 169 7959
imp 10140 89
all 10141
imp 10142 89
= 10126 168
imp 10144 89
all 10145
imp 10146 89
+ 2227 1
= 10148 283
imp 10149 89
all 10150
imp 10151 89
= 10148 5
imp 10153 89
all 10154
imp 10155 89
imp 951 10156
imp 10152 10157
+ 5527 1
= 10159 17
imp 10160 89
all 10161
imp 10162 89
= 10159 5
imp 10164 89
all 10165
imp 10166 89
imp 108 10167
imp 10163 10168
all 10169
spec 125 7959 903
spec 10170 6 10171
spec 10158 7988 10172
= 7959 6
imp 7962 10156
spec 110 7959 903
spec 10175 6 10176
subst 9775 6 2209 7977 9777
subst 7962 2209 6 10178 7960
mp 10174 10177 10179
mp 10147 10173 10180
= 7 7959
imp 10182 89
all 10183
imp 10184 89
= 665 168
imp 10186 89
all 10187
imp 10188 89
imp 186 951
imp 10189 10190
spec 3304 193 3305
spec 10191 7988 10192
mp 173 10193 903
= 193 7988
imp 7987 186
spec 110 193 903
spec 10196 7988 10197
subst 7991 7988 216 7990 8005
subst 7987 216 7988 10199 8007
mp 10195 10198 10200
mp 10185 10194 10201
mp 10143 10181 10202
mp 10130 10139 10203
intro 10204
gen 10205
gen 10206
mp 253 10125 10207
intro 10208
= 5860 348
imp 10210 89
all 10211
imp 10212 89
* 112 64
= 10214 69
spec 10211 64 903
* 127 6013
= 10217 1
* 238 5
* 2283 17
= 10220 7348
refl 10219
law 10222
subst 10221 238 17 903 10223
= 1 10220
spec 6718 1 6719
spec 6247 5 10226
subst 10225 10219 10214 10227 10223
subst 10218 10219 69 10224 10228
mp 10215 10216 10229
intro 10230
mp 10213 903 10231
intro 10232
gen 10233
mp 241 903 10234
intro 10235
dne 10236
intro 10237
gen 10238
gen 10239
gen 10240
mp 250 10209 10241
intro 10242
+ 7520 1
= 10244 69
imp 10245 89
all 10246
imp 10247 89
= 216 7520
imp 10249 89
all 10250
imp 10251 89
= 10244 5
imp 10253 89
all 10254
imp 10255 89
imp 10256 229
imp 10252 10257
spec 9881 7520 9882
spec 10258 59 10259
= 51 7520
imp 1118 229
spec 110 51 903
spec 10262 7520 10263
= 1 7520
refl 7520
law 10266
subst 10265 7520 51 7535 10267
mp 10261 10264 10268
mp 10252 10260 10269
= 10244 148
imp 10271 89
all 10272
imp 10273 89
imp 229 10274
imp 493 10275
= 4873 2283
imp 10277 89
all 10278
imp 10279 89
imp 108 10280
imp 359 10281
all 10282
spec 4888 5 4889
spec 10283 51 10284
spec 10276 1 10285
mp 225 10286 903
mp 229 10287 903
mp 10248 10270 10288
intro 10289
intro 10290
gen 10291
gen 10292
mp 237 10243 10293
intro 10294
imp 97 220
spec 175 0 903
spec 10296 1 10297
mp 97 10298 6991
gen 10299
mp 221 10295 10300
intro 10301
spec 3304 1 3305
spec 6985 5 10303
spec 3669 1 3670
mp 108 10305 903
mp 187 10306 903
mp 186 10304 10307
mp 204 10308 903
mp 3290 3291 10309
intro 10310
dne 10311
intro 10312
intro 10313
gen 10314
gen 10315
mp 215 10302 10316
intro 10317
mp 192 9503 903
spec 718 1 903
+ 561 5
= 10321 1
= 1 133
refl 135
law 10324
subst 10323 135 17 903 10325
subst 5170 17 135 10326 5177
= 10321 128
+ 51 2223
+ 112 193
+ 127 6
= 1 10331
= 10331 1
+ 112 216
+ 127 2209
= 10335 1
+ 51 113
+ 51 2564
= 10338 216
spec 5752 1 5753
refl 10337
law 10341
subst 10339 113 2223 10340 10342
+ 127 216
+ 51 128
= 10344 10345
spec 5764 51 5765
spec 10346 1 10347
subst 10336 10337 10329 10343 10348
= 10331 128
refl 10330
law 10351
subst 10350 193 216 8007 10352
subst 10333 10334 10329 10349 10353
subst 10332 10330 10329 10354 10352
+ 2188 1
+ 5501 5
= 10357 1
+ 5501 1
= 10359 10345
spec 7395 112 7396
spec 10360 1 10361
subst 10358 10337 10329 10343 10362
= 10321 13
refl 665
law 10365
subst 10364 283 2188 6379 10366
subst 10322 10356 10329 10363 10367
subst 10322 10329 10330 10355 10368
subst 10328 193 5 8741 10369
subst 10322 135 17 10327 10370
mp 1371 10320 10371
intro 10372
mp 720 903 10373
intro 10374
gen 10375
mp 196 10319 10376
intro 10377
dne 10378
mp 1374 903 10379
intro 10380
= 112 1
= 112 113
= 1 2232
refl 2230
law 10385
subst 10384 2230 17 2236 10386
subst 10383 0 1 9509 10387
subst 10382 25 5 903 10388
mp 37 903 10389
intro 10390
dne 10391
mp 1374 903 10392
intro 10393
mp 192 10381 10394
intro 10395
dne 10396
mp 1374 903 10397
intro 10398
gen 10399
mp 107 903 10400
intro 10401
dne 10402
intro 10403
intro 10404
gen 10405
gen 10406
mp 211 10318 10407
intro 10408
imp 186 89
= 8 168
imp 10411 89
all 10412
imp 10413 89
imp 10410 10414
all 10415
imp 206 10416
all 10417
imp 97 89
imp 10419 9847
all 10420
ind 206
mp 97 903 6991
intro 10423
dne 10424
intro 10425
gen 10426
mp 10421 10422 10427
= 25 283
imp 10429 89
all 10430
imp 10431 89
spec 175 1 903
spec 174 17 10433
imp 9908 363
spec 10435 1 903
= 562 6
imp 10437 89
all 10438
imp 10439 89
imp 635 10440
spec 175 17 903
spec 10441 1 10442
mp 121 10443 903
subst 2336 193 5 8741 10444
mp 1374 903 10445
intro 10446
mp 272 10436 10447
mp 264 10434 10448
subst 9904 193 5 8741 10449
mp 10432 903 10450
intro 10451
gen 10452
mp 196 10319 10453
intro 10454
dne 10455
mp 10414 903 10456
intro 10457
spec 97 6 903
subst 9830 0 1 9509 10459
mp 10414 903 10460
intro 10461
mp 192 10458 10462
intro 10463
dne 10464
intro 10465
gen 10466
intro 10467
gen 10468
mp 10418 10428 10469
mp 207 10409 10470
intro 10471
= 193 0
imp 10473 89
= 6 193
imp 10475 89
all 10476
imp 10477 89
imp 10474 10478
imp 198 10479
all 10480
= 0 0
imp 10482 89
= 0 193
imp 10484 89
all 10485
imp 10486 89
imp 10483 10487
ind 198
refl 0
law 10490
mp 10482 903 10491
intro 10492
dne 10493
intro 10494
mp 10488 10489 10495
= 193 193
spec 10476 1 903
refl 193
law 10499
mp 10497 10498 10500
intro 10501
intro 10502
intro 10503
gen 10504
mp 10481 10496 10505
mp 199 10472 10506
intro 10507
mp 186 10304 903
spec 110 1 903
spec 109 5 10510
subst 3700 5 1 903 3702
mp 4104 10511 10512
mp 204 10509 10513
mp 3290 3291 10514
intro 10515
intro 10516
gen 10517
gen 10518
mp 190 10508 10519
intro 10520
nz 1
law 10522
+ 5 193
= 10524 7963
+ 1 6
= 10526 7993
= 6 0
imp 10527 10528
+ 1 168
= 10530 13
= 168 5
imp 10531 10532
all 10533
spec 46 193 903
spec 10534 0 10535
spec 10529 5 10536
+ 17 6
= 10538 1
= 1 2230
refl 7963
law 10541
subst 10540 7963 5 7967 10542
subst 7943 5 7963 10543 903
+ 17 2209
= 10545 1
+ 17 216
= 10547 7952
spec 5605 51 5606
spec 10548 1 10549
subst 10546 6845 7940 7950 10550
= 10538 25
refl 10524
law 10553
subst 10552 193 216 8007 10554
subst 10539 6844 7940 10551 10555
subst 10539 7940 7 7982 10556
subst 10539 7 7963 10544 10557
mp 10525 10537 10558
mp 10473 10523 10559
mp 89 903 10560
intro 10561
gen 10562
mp 179 903 10563
intro 10564
dne 10565
intro 10566
gen 10567
mp 182 10521 10568
intro 10569
spec 10187 1 903
= 2544 193
= 1 135
refl 25
law 10574
subst 10573 25 5 903 10575
subst 3700 5 25 10576 3702
= 2544 1
+ 51 42
s 25
= 1 2545
= 2545 1
+ 42 51
+ 5 112
+ 10584 51
= 10585 1
+ 1 2186
spec 6846 17 6848
+ 1 2222
+ 5 2227
= 10590 8
refl 10589
law 10592
subst 10591 2222 2186 2226 10593
+ 10584 1
= 10595 5603
spec 22 17 5301
spec 10596 51 10597
subst 10586 10589 10587 10594 10598
subst 10586 10587 10579 10588 10599
s 42
= 1 10585
+ 42 0
s 10603
+ 10584 0
s 10605
= 10606 193
add0 42
law 10608
refl 10604
law 10610
subst 10607 10603 42 10609 10611
addS 42 0
law 10613
subst 10586 10604 10601 10612 10614
refl 10583
law 10616
subst 10602 10583 10601 10615 10617
= 2545 193
spec 2224 1 2225
refl 10580
law 10621
subst 10619 25 42 10620 10622
subst 10582 10601 10583 10618 10623
subst 10582 10583 10579 10600 10624
subst 10581 10580 10579 10625 10622
+ 2188 5
= 10627 1
+ 51 135
= 10629 216
refl 7952
law 10631
subst 10630 25 42 10620 10632
= 10356 10337
spec 7395 17 7396
spec 10634 1 10635
subst 10628 7952 10579 10633 10636
= 2544 13
refl 169
law 10639
subst 10638 168 2186 2246 10640
subst 10578 7951 10579 10637 10641
subst 10578 10579 10580 10626 10642
subst 10572 25 5 10577 10643
mp 170 10571 10644
intro 10645
mp 10189 903 10646
intro 10647
gen 10648
mp 107 903 10649
intro 10650
dne 10651
intro 10652
gen 10653
gen 10654
mp 176 10570 10655
intro 10656
spec 130 1 903
+ 113 5
= 10659 18
= 6081 113
= 2564 112
imp 10661 10662
= 2617 8
= 2616 5
imp 10664 10665
all 10666
spec 40 113 903
spec 10667 17 10668
spec 10663 5 10669
+ 2564 17
= 10671 1
+ 1 10584
+ 133 5
= 1 10674
= 10674 1
+ 17 127
+ 10677 5
= 10678 1
+ 5 2223
spec 32 112 5621
+ 17 2564
= 10682 25
refl 5603
law 10684
subst 10683 113 2223 10340 10685
+ 10677 1
+ 17 128
= 10687 10688
spec 5259 112 5260
spec 10689 1 10690
subst 10679 5603 10680 10686 10691
subst 10679 10680 10673 10681 10692
= 10674 13
spec 5752 5 5753
refl 159
law 10696
subst 10694 135 10584 10695 10697
subst 10676 10595 10673 10693 10698
subst 10675 159 10673 10699 10697
+ 2223 5
+ 5 127
+ 10702 17
= 10703 1
+ 1 135
+ 5 133
= 10706 8
refl 10705
law 10708
subst 10707 135 10584 10695 10709
+ 10702 1
= 10711 5773
spec 22 112 5301
spec 10712 5 10713
subst 10704 10705 10673 10710 10714
= 10671 42
refl 10659
law 10717
subst 10716 113 2223 10340 10718
subst 10672 10701 10673 10715 10719
subst 10672 10673 159 10700 10720
subst 10672 159 18 903 10721
mp 10660 10670 10722
mp 114 10658 10723
intro 10724
mp 132 903 10725
intro 10726
gen 10727
mp 162 903 10728
intro 10729
dne 10730
intro 10731
gen 10732
gen 10733
gen 10734
mp 167 10657 10735
intro 10736
* 364 112
+ 10738 1
= 10739 146
imp 10740 89
all 10741
imp 10742 89
* 512 127
+ 10744 1
= 10745 10738
imp 10746 89
all 10747
imp 10748 89
+ 5989 5860
+ 10738 10750
= 10751 146
spec 10747 10750 903
+ 6014 64
+ 10744 10754
= 10755 6502
= 1 5139
refl 475
law 10758
subst 10757 475 127 903 10759
subst 4051 127 475 10760 4053
* 5139 5
+ 6014 10762
+ 10744 10763
* 5139 1
= 10764 10765
= 1 2564
refl 113
law 10768
subst 10767 113 17 903 10769
subst 5170 17 113 10770 5177
= 10764 1
+ 5989 6129
+ 5183 10773
+ 64 10774
* 475 113
* 5139 2564
= 1 10777
= 10777 1
+ 5 364
* 10780 2223
+ 17 512
* 10782 10702
= 10783 1
+ 64 5989
+ 5183 6129
+ 10785 10786
+ 6013 6014
* 127 512
+ 5202 10789
+ 10788 10790
= 10791 1
+ 5989 10786
+ 64 10793
+ 6014 10790
+ 6013 10795
= 10796 6032
+ 6014 5229
+ 5202 7380
= 10798 10799
spec 8412 5183 8413
spec 10800 6129 10801
refl 10794
law 10803
subst 10797 10793 10774 10802 10804
+ 10788 1
+ 6013 7380
= 10806 10807
spec 6149 5989 6150
spec 10808 10786 10809
subst 10792 10794 10775 10805 10810
* 5 2223
* 364 2223
+ 10812 10813
* 17 10702
* 512 10702
+ 10815 10816
= 10817 1
+ 10785 10813
+ 10788 10816
= 10820 10806
= 10816 1
+ 5517 10738
+ 5833 10744
= 10824 1
+ 5183 10738
+ 5202 10744
= 10827 5229
spec 5840 112 5841
refl 10826
law 10830
subst 10828 10738 6129 10829 10831
+ 1 10744
= 10824 10833
refl 10823
law 10835
subst 10834 5517 5183 5842 10836
subst 10825 10826 10786 10832 10837
* 512 8
+ 5833 5839
= 10839 10840
* 519 8
* 519 5
+ 10843 8556
= 10842 10844
all 10845
spec 74 364 903
spec 10846 1 10847
spec 10841 112 10848
subst 10822 10823 10786 10838 10849
refl 10819
law 10851
subst 10821 10813 10786 10850 10852
+ 1 10816
= 10817 10854
= 10815 1
+ 59 5989
+ 69 6014
= 10858 8251
refl 10857
law 10860
subst 10859 59 64 7440 10861
spec 5369 1 5370
spec 72 112 10863
subst 10856 10857 10785 10862 10864
refl 10814
law 10866
subst 10855 10812 10785 10865 10867
subst 10818 10819 10787 10853 10868
* 10782 1
+ 70 5839
= 10870 10871
* 135 1
+ 238 59
= 10873 10874
all 10875
spec 80 5 903
spec 10876 364 10877
spec 10872 2223 10878
subst 10784 10814 10787 10869 10879
subst 10784 10787 10775 10811 10880
* 10780 113
* 10782 2564
= 10883 10870
refl 10882
law 10885
subst 10884 113 2223 10340 10886
* 1 2564
= 10777 10888
spec 5463 5 5464
refl 10776
law 10891
subst 10889 475 10780 10890 10892
subst 10779 10882 10781 10887 10893
subst 10779 10781 10775 10881 10894
subst 10778 10776 10775 10895 10892
+ 5183 5989
+ 64 10897
+ 6129 10898
+ 5202 6014
+ 6013 10900
+ 10789 10901
= 10902 1
+ 6129 10897
+ 64 10904
+ 10789 10900
+ 6013 10906
= 10907 6032
= 10906 1
+ 6129 5989
+ 5183 10910
+ 10789 6014
+ 5202 10912
= 10913 5229
+ 10789 1
+ 1 10789
= 10915 10916
spec 15 6129 903
spec 10917 5989 10918
refl 10911
law 10920
subst 10914 10910 10773 10919 10921
+ 10789 5229
+ 5202 10915
= 10923 10924
* 364 519
+ 10926 8
+ 10926 1
+ 5 10928
= 10927 10929
all 10930
spec 34 6129 903
spec 10931 5183 10932
spec 10925 5989 10933
subst 10909 10911 10774 10922 10934
refl 10905
law 10936
subst 10908 10904 10774 10935 10937
+ 10789 6032
+ 6013 10915
= 10939 10940
spec 10931 64 10932
spec 10941 10897 10942
subst 10903 10905 10775 10938 10943
* 475 1
+ 5989 10945
+ 6129 10946
+ 10789 10763
= 10948 10915
= 10763 1
+ 64 5183
+ 5989 10951
+ 6013 5202
+ 6014 10953
= 10954 1
+ 5989 5183
+ 64 10956
+ 6014 5202
+ 6013 10958
= 10959 6032
spec 8252 5183 8253
refl 10957
law 10962
subst 10960 10956 10897 10961 10963
+ 6014 6032
= 10965 10807
spec 8412 64 8413
spec 10966 5183 10967
subst 10955 10957 10898 10964 10968
= 10763 7380
= 10762 1
* 10780 1
* 10782 5
= 10973 1
+ 59 5517
+ 69 5833
= 10976 1
+ 64 5517
+ 6013 5833
= 10979 6032
refl 10978
law 10981
subst 10980 5517 5183 5842 10982
= 10976 5846
refl 10975
law 10985
subst 10984 59 64 7440 10986
subst 10977 10978 10951 10983 10987
spec 10872 1 10878
subst 10974 10975 10951 10988 10989
= 10762 64
refl 10945
law 10992
subst 10991 475 10780 10890 10993
subst 10971 10972 10951 10990 10994
refl 10946
law 10996
subst 10970 10945 10951 10995 10997
subst 10950 10952 10898 10969 10998
refl 10947
law 11000
subst 10949 10946 10898 10999 11001
+ 1 10763
= 10764 11003
+ 10738 10946
refl 11005
law 11006
subst 11004 10738 6129 10829 11007
subst 10772 10947 10899 11002 11008
subst 10772 10899 10775 10944 11009
subst 10772 10775 10776 10896 11010
subst 10766 113 17 10771 11011
subst 10756 475 127 10761 11012
mp 10752 10753 11013
intro 11014
mp 10749 903 11015
intro 11016
gen 11017
mp 116 903 11018
intro 11019
dne 11020
mp 10743 903 11021
intro 11022
gen 11023
mp 131 903 11024
intro 11025
dne 11026
intro 11027
intro 11028
gen 11029
gen 11030
gen 11031
gen 11032
mp 158 10737 11033
intro 11034
+ 2511 1
= 11036 133
imp 11037 89
all 11038
imp 11039 89
+ 2530 1
= 11041 2511
imp 11042 89
all 11043
imp 11044 89
+ 2511 8
= 11046 133
spec 11043 8 903
+ 2530 18
= 11049 2223
+ 5139 1
= 11049 11051
= 11049 1
+ 112 364
+ 5 11054
+ 1 11055
+ 475 113
+ 5139 2564
= 1 11058
= 11058 1
+ 10780 2223
+ 10782 10702
= 11062 1
+ 1 11054
+ 5 11064
spec 32 11054 5621
+ 364 2223
+ 5 11067
+ 512 10702
+ 17 11069
= 11070 25
= 11069 1
+ 1 2511
+ 5 2530
= 11074 8
spec 5463 112 5464
refl 11073
law 11077
subst 11075 2511 11054 11076 11078
+ 512 8
+ 5 2372
= 11080 11081
+ 519 8
+ 5 2381
= 11083 11084
all 11085
spec 34 364 903
spec 11086 1 11087
spec 11082 112 11088
subst 11072 11073 11064 11079 11089
refl 11068
law 11091
subst 11071 11067 11064 11090 11092
+ 10782 1
+ 17 2372
= 11094 11095
spec 5259 364 5260
spec 11096 2223 11097
subst 11063 11068 11065 11093 11098
subst 11063 11065 11056 11066 11099
+ 10780 113
+ 10782 2564
= 11102 11094
refl 11101
law 11104
subst 11103 113 2223 10340 11105
+ 1 2564
= 11058 11107
refl 11057
law 11109
subst 11108 475 10780 10890 11110
subst 11060 11101 11061 11106 11111
subst 11060 11061 11056 11100 11112
subst 11059 11057 11056 11113 11110
+ 11054 13
+ 127 512
+ 11116 5310
= 11117 1
+ 1 10780
+ 112 11119
+ 5 10782
+ 127 11121
= 11122 1
+ 112 10780
+ 1 11124
+ 127 10782
+ 5 11126
= 11127 8
+ 127 25
= 11129 10688
spec 5764 5 5765
spec 11130 364 11131
refl 11125
law 11133
subst 11128 11124 11055 11132 11134
spec 5774 10780 5775
subst 11123 11125 11056 11135 11136
+ 364 13
+ 112 11138
+ 512 5310
+ 127 11140
= 11141 128
= 11140 1
+ 1 475
+ 5 5139
= 11145 8
refl 11144
law 11147
subst 11146 475 10780 10890 11148
spec 11082 5 11088
subst 11143 11144 11119 11149 11150
refl 11139
law 11152
subst 11142 11138 11119 11151 11153
+ 11116 1
+ 127 2372
= 11155 11156
+ 475 1
= 11158 5761
all 11159
spec 23 112 903
spec 11160 364 11161
spec 11157 13 11162
subst 11118 11139 11120 11154 11163
subst 11118 11120 11056 11137 11164
+ 11054 8
+ 11116 18
= 11167 11155
refl 11166
law 11169
subst 11168 8 13 5563 11170
+ 1 18
= 11049 11172
refl 11046
law 11174
subst 11173 2511 11054 11076 11175
subst 11053 11166 11115 11171 11176
subst 11053 11115 11056 11165 11177
subst 11053 11056 11057 11114 11178
subst 11052 113 17 10771 11179
subst 11050 475 127 10761 11180
mp 11047 11048 11181
intro 11182
mp 11045 903 11183
intro 11184
gen 11185
mp 116 903 11186
intro 11187
dne 11188
mp 11040 903 11189
intro 11190
gen 11191
mp 131 903 11192
intro 11193
dne 11194
intro 11195
intro 11196
gen 11197
gen 11198
gen 11199
gen 11200
mp 145 11035 11201
intro 11202
= 5772 17
spec 10101 8 903
+ 364 18
= 11206 1
= 11206 13
= 1 2616
subst 11209 2564 112 903 2795
refl 112
law 11211
subst 7182 112 2564 11210 11212
+ 1 10702
+ 2616 5
= 1 11215
= 11215 1
+ 3002 5
= 11218 1
+ 5 4085
spec 32 127 5621
+ 17 475
= 11222 25
spec 5528 1 5529
refl 5773
law 11225
subst 11223 128 4085 11224 11226
+ 3002 1
+ 17 2699
= 11228 11229
spec 5259 127 5260
spec 11230 1 11231
subst 11219 5773 11220 11227 11232
subst 11219 11220 11214 11221 11233
= 11215 13
spec 5528 5 5529
refl 6081
law 11237
subst 11235 2564 10702 11236 11238
subst 11217 10711 11214 11234 11239
subst 11216 6081 11214 11240 11238
+ 127 13
+ 364 5310
= 11243 1
+ 5 2616
= 11245 8
refl 11107
law 11247
subst 11246 2564 10702 11236 11248
all 11082
spec 34 127 903
spec 11250 1 11251
spec 5763 5 11252
subst 11244 11107 11214 11249 11253
= 11206 2699
refl 5772
law 11256
subst 11255 8 13 5563 11257
subst 11207 11242 11214 11254 11258
subst 11207 11214 6081 11241 11259
subst 11208 2564 112 11213 11260
subst 11207 113 17 10771 11261
mp 11204 11205 11262
intro 11263
mp 10103 903 11264
intro 11265
gen 11266
mp 116 903 11267
intro 11268
dne 11269
mp 4803 903 11270
intro 11271
gen 11272
mp 116 903 11273
intro 11274
dne 11275
intro 11276
intro 11277
gen 11278
gen 11279
gen 11280
mp 126 11203 11281
intro 11282
= 7963 1
spec 106 0 903
= 2230 1
subst 11286 5 1 903 7967
mp 11284 11285 11287
intro 11288
intro 11289
gen 11290
gen 11291
mp 111 11283 11292
intro 11293
= 7988 193
spec 100 51 903
= 1 6
subst 11297 193 216 8007 10500
subst 7992 216 193 11298 7990
mp 11295 11296 11299
intro 11300
gen 11301
mp 103 11294 11302
intro 11303
spec 95 1 903
spec 3 1 903
mp 3 11305 11306
intro 11307
gen 11308
mp 98 11304 11309
intro 11310
= 7993 1
spec 90 0 903
mp 11312 11313 7997
intro 11314
gen 11315
mp 93 11311 11316
intro 11317
* 69 193
* 5 193
* 17 11320
= 11319 11321
imp 84 11322
all 11323
* 59 0
* 1 0
* 5 11326
= 11325 11327
ind 84
* 69 0
= 11330 1
* 5 0
* 17 0
= 11333 70
= 1 11332
mul0 1
law 11336
refl 11326
law 11338
subst 11335 11326 0 11337 11339
refl 11332
law 11341
subst 11334 0 11326 11340 11342
= 1 11333
mul0 5
law 11345
subst 11344 11332 0 11346 11342
subst 1221 11332 11327 11343 11347
mul0 59
law 11349
subst 11331 0 11327 11348 11350
mp 11328 11329 11351
* 348 6
= 11353 1
+ 82 69
* 348 5
+ 11356 348
= 11357 1
+ 83 69
+ 8663 348
= 11360 1
+ 59 5
* 17 11362
+ 69 17
* 112 11364
= 11365 238
* 17 6
= 1 11367
mulS 5 1
law 11369
refl 11320
law 11371
subst 11368 11320 11362 11370 11372
refl 11363
law 11374
subst 11366 11362 11320 11373 11375
= 1 11365
+ 69 1
* 112 11378
+ 8663 238
= 11379 11380
spec 6215 59 6216
spec 11381 5 11382
subst 11377 11363 11359 11383 11375
subst 11361 11363 11321 11376 11384
= 11357 7745
refl 11355
law 11387
subst 11386 82 83 903 11388
subst 11358 11359 11321 11385 11389
mulS 69 1
law 11391
subst 11354 11355 11321 11390 11392
intro 11393
gen 11394
mp 11324 11352 11395
gen 11396
gen 11397
mp 87 11318 11398
intro 11399
* 2158 5
= 11401 1
* 1 18
* 5 2158
= 11404 1
+ 7348 64
+ 5989 6013
= 11407 1
+ 70 64
+ 148 6013
+ 148 1
= 11410 11411
spec 66 1 903
spec 65 5 11413
refl 11409
law 11415
subst 11412 64 59 11414 11416
+ 1 6013
= 11407 11418
spec 65 17 11413
refl 11406
law 11421
subst 11419 7348 70 11420 11422
subst 11408 11409 77 11417 11423
* 5 113
+ 5989 59
= 11425 11426
spec 73 17 5406
spec 11427 5 11428
subst 11405 11406 77 11424 11429
* 2158 1
* 1 2158
= 11431 11432
spec 66 18 903
spec 11433 1 11434
subst 11402 11403 77 11430 11435
gen 11436
gen 11437
gen 11438
mp 81 11400 11439
intro 11440
* 17 10524
* 17 193
+ 69 11443
= 11442 11444
imp 72 11445
all 11446
* 5 7993
+ 59 11332
= 11448 11449
ind 72
* 17 7963
= 11452 1
= 69 1
+ 59 0
+ 69 0
= 11456 11378
refl 11455
law 11458
subst 11457 0 11332 11347 11459
= 1 11456
add0 59
law 11462
subst 11461 11455 59 11463 11459
subst 11454 11455 11449 11460 11464
= 11452 70
refl 11448
law 11467
subst 11466 7993 1 7997 11468
subst 11453 59 11449 11465 11469
mp 11450 11451 11470
* 112 10538
= 11472 1
* 17 9
s 18
* 112 11475
= 11476 1
+ 68 17
* 112 18
+ 11479 112
= 11480 1
+ 71 17
+ 348 148
+ 11483 112
= 11484 1
+ 70 17
+ 69 11486
+ 148 112
+ 348 11488
+ 348 1
= 11489 11490
* 112 6
= 1 11492
mulS 17 1
law 11494
refl 11443
law 11496
subst 11493 11443 11486 11495 11497
refl 11487
law 11499
subst 11491 11486 11443 11498 11500
+ 11483 1
+ 348 11411
= 11502 11503
+ 5984 5
+ 11505 1
+ 5984 8
= 11506 11507
all 11508
spec 23 69 903
spec 11509 70 11510
spec 11504 17 11511
subst 11485 11487 11444 11501 11512
= 11480 2223
refl 11478
law 11515
subst 11514 68 71 903 11516
subst 11481 11482 11444 11513 11517
mulS 17 8
law 11519
subst 11477 11478 11444 11518 11520
= 11472 238
addS 5 1
law 11523
refl 11442
law 11525
subst 11522 10524 9 11524 11526
subst 11473 11474 11444 11521 11527
intro 11528
gen 11529
mp 11447 11471 11530
gen 11531
gen 11532
mp 75 11441 11533
intro 11534
= 11320 9529
imp 65 11536
all 11537
= 11326 48
ind 65
= 11332 1
* 0 5
= 1 11542
spec 49 1 903
refl 48
law 11545
subst 11543 48 0 11544 11546
subst 11541 0 48 11547 11337
mp 11539 11540 11548
= 11367 1
= 11364 1
+ 64 5
* 6 17
= 1 11553
spec 62 1 903
spec 61 5 11555
refl 9529
law 11557
subst 11554 9529 11552 11556 11558
= 11364 42
refl 11362
law 11561
subst 11560 59 64 903 11562
subst 11551 11552 9529 11559 11563
subst 11550 11362 9529 11564 11370
intro 11565
gen 11566
mp 11538 11549 11567
gen 11568
mp 67 11535 11569
intro 11570
* 6 193
+ 11320 193
= 11572 11573
imp 61 11574
all 11575
+ 11326 0
= 9653 11577
ind 61
= 9657 1
+ 11332 0
= 1 11581
add0 11326
law 11583
refl 11577
law 11585
subst 11582 11577 11326 11584 11586
subst 1221 11326 11577 11587 11340
subst 11580 0 11577 11588 9661
mp 11578 11579 11589
* 168 6
= 11591 1
+ 8216 168
= 11593 1
+ 60 6
+ 69 5
+ 11596 168
= 11597 1
+ 60 5
s 11599
+ 11596 17
s 11601
= 11602 1
+ 11362 1
s 11604
+ 11364 5
s 11606
= 11607 1
+ 11362 193
+ 11364 6
= 11610 10526
refl 11609
law 11612
subst 11611 11362 11320 11373 11613
= 1 11610
addS 11362 1
law 11616
subst 11615 11609 11605 11617 11613
subst 11608 11609 11573 11614 11618
= 11602 193
+ 11596 1
+ 11378 5
= 11621 11622
+ 445 1
+ 11490 5
= 11624 11625
all 11626
spec 29 59 903
spec 11627 1 11628
spec 11623 5 11629
refl 11600
law 11631
subst 11620 11599 11604 11630 11632
subst 11603 11605 11573 11619 11633
addS 60 5
law 11635
subst 11598 11600 11573 11634 11636
= 11593 10530
subst 11638 58 60 903 9784
subst 11594 11595 11573 11637 11639
mulS 6 1
law 11641
subst 11592 9782 11573 11640 11642
intro 11643
gen 11644
mp 11576 11590 11645
gen 11646
mp 63 11571 11647
intro 11648
* 51 193
= 11650 193
imp 56 11651
all 11652
* 51 0
= 11654 0
ind 56
mul0 51
law 11657
mp 11655 11656 11658
* 51 6
= 11660 1
+ 55 51
+ 5822 51
= 11663 1
+ 55 0
s 11665
+ 5822 0
s 11667
= 11668 1
s 55
s 5822
= 11671 193
refl 11670
law 11673
subst 11672 55 1 903 11674
= 11668 193
add0 55
law 11677
refl 11666
law 11679
subst 11676 11665 55 11678 11680
subst 11669 11670 193 11675 11681
addS 55 0
law 11683
subst 11664 11666 193 11682 11684
mulS 51 1
law 11686
subst 11661 11662 193 11685 11687
intro 11688
gen 11689
mp 11653 11659 11690
mp 57 11649 11691
intro 11692
= 5352 1
+ 11326 1
+ 11332 5
= 11696 1
= 11696 13
refl 11695
law 11699
subst 11698 11326 0 11337 11700
subst 11697 2 1 11306 11701
mulS 1 0
law 11703
subst 11694 11695 1 11702 11704
gen 11705
mp 54 11693 11706
intro 11707
* 0 193
= 11709 0
imp 49 11710
all 11711
* 0 0
= 11713 0
ind 49
mul0 0
law 11716
mp 11714 11715 11717
* 0 6
= 11719 1
+ 48 0
+ 11542 0
= 11722 1
add0 48
law 11724
subst 11723 48 0 903 11725
mulS 0 1
law 11727
subst 11720 11721 0 11726 11728
intro 11729
gen 11730
mp 11712 11718 11731
mp 50 11708 11732
intro 11733
= 113 25
imp 11735 4082
= 128 8
= 127 5
imp 11737 11738
all 11739
spec 40 17 903
spec 11740 5 11741
spec 11736 1 11742
= 135 1
= 10584 1
spec 14 5 7989
subst 11745 13 8 11746 903
subst 11744 42 8 11747 10620
mp 36 11743 11748
intro 11749
gen 11750
gen 11751
gen 11752
mp 47 11734 11753
intro 11754
+ 17 193
= 11756 10524
imp 11757 37
imp 38 11758
all 11759
= 7963 7993
imp 11761 104
ind 38
subst 11286 7993 1 7997 903
subst 3666 7963 1 11764 10543
intro 11765
mp 11762 11763 11766
= 10580 9
inj 25 8
law 11769
+ 112 6
= 11771 1
subst 11772 10524 9 11524 903
= 1 11771
addS 17 1
law 11775
refl 11756
law 11777
subst 11774 11756 10580 11776 11778
subst 10582 11756 9 11773 11779
mp 11768 11770 11780
mp 36 903 11781
intro 11782
intro 11783
gen 11784
mp 11760 11767 11785
gen 11786
gen 11787
mp 41 11755 11788
intro 11789
+ 112 18
= 11791 1
+ 2158 5
= 11793 1
+ 5310 1
+ 17 112
+ 11796 1
= 11797 6059
spec 5259 17 5260
spec 11798 1 11799
= 11793 13
spec 2224 5 2225
refl 19
law 11803
subst 11801 18 5310 11802 11804
subst 11794 11795 31 11800 11805
= 1 11793
+ 2158 1
= 11808 6058
spec 6083 5 6084
spec 11809 1 11810
subst 11807 19 20 11811 11804
subst 11792 19 31 11806 11812
gen 11813
gen 11814
gen 11815
mp 35 11790 11816
intro 11817
+ 17 13
+ 135 17
= 1 11820
spec 6083 1 6084
spec 5258 5 11822
refl 26
law 11824
subst 11821 26 11819 11823 11825
= 11791 113
refl 20
law 11828
subst 11827 8 13 5563 11829
subst 11792 11819 26 11826 11830
subst 11794 20 26 11831 11811
gen 11832
gen 11833
gen 11834
mp 30 11818 11835
intro 11836
+ 18 193
+ 17 10524
= 11838 11839
imp 21 11840
all 11841
+ 8 0
+ 5 7993
= 11843 11844
ind 21
+ 18 0
= 11847 1
= 18 25
= 1 7963
refl 7993
law 11851
subst 11850 7993 1 7997 11852
refl 8
law 11854
subst 11849 1 7993 11853 11855
add0 8
law 11857
subst 11848 8 11844 11856 11858
mp 11845 11846 11859
+ 2158 6
= 11861 1
s 19
s 11793
= 11864 1
s 20
s 11791
= 11867 1
+ 17 9
+ 112 11475
= 11870 113
= 1 10538
subst 11872 10524 9 11524 10554
refl 11869
law 11874
subst 11871 9 10524 11873 11875
= 1 11870
addS 17 8
law 11878
subst 11877 11869 11866 11879 11875
subst 11868 11869 11839 11876 11880
= 11864 193
refl 11863
law 11883
subst 11882 19 20 903 11884
subst 11865 11866 11839 11881 11885
addS 18 1
law 11887
subst 11862 11863 11839 11886 11888
intro 11889
gen 11890
mp 11842 11860 11891
gen 11892
gen 11893
mp 24 11837 11894
intro 11895
= 10524 7935
imp 14 11897
all 11898
= 7993 2
ind 14
+ 0 5
= 1 11902
refl 2
law 11904
subst 11903 2 1 11306 11905
subst 11284 1 2 11906 7997
mp 11900 11901 11907
= 11475 1
s 13
= 1 7938
spec 11 1 903
spec 10 5 11912
subst 11911 7935 11910 11913 8009
= 11475 193
refl 9
law 11916
subst 11915 8 13 903 11917
subst 11909 11910 7935 11914 11918
subst 10539 9 7935 11919 11524
intro 11920
gen 11921
mp 11899 11908 11922
gen 11923
mp 16 11896 11924
intro 11925
+ 6 193
s 10524
= 11927 11928
imp 10 11929
all 11930
+ 193 0
= 11932 7994
ind 10
+ 6 0
= 11935 1
subst 10475 1 7993 11853 10500
add0 193
law 11938
subst 11936 193 7994 11937 11939
mp 11933 11934 11940
+ 168 6
= 11942 1
s 7
s 7941
= 11945 1
s 9
s 11475
= 11948 193
refl 11947
law 11950
subst 11949 9 10524 11873 11951
= 11945 193
refl 11944
law 11954
subst 11953 7 9 903 11955
subst 11946 11947 11928 11952 11956
addS 6 1
law 11958
subst 11943 11944 11928 11957 11959
intro 11960
gen 11961
mp 11931 11941 11962
gen 11963
mp 12 11926 11964
intro 11965
+ 0 193
= 11967 193
imp 3 11968
all 11969
+ 0 0
= 11971 0
ind 3
add0 0
law 11974
mp 11972 11973 11975
+ 0 6
= 11977 1
s 2
s 11902
= 11980 193
refl 11979
law 11982
subst 11981 2 1 903 11983
addS 0 1
law 11985
subst 11978 11979 193 11984 11986
intro 11987
gen 11988
mp 11970 11976 11989
mp 4 11966 11990"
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
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 1 result8 bodyOk)))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n5) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ (n11 + (n5 * n9))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + (n11 + (n5 * n9)))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 * n5)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + (n10 * n5))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → ((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n7) → False)) → False)))))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n7)))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n10)))) → (∃ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n11) + n12) = n5)) ∧ (((∃ n12 : Nat, (((Nat.succ (n11 + (n5 * n9))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + (n11 + (n5 * n9)))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 * n5)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + (n10 * n5)))))))))))))) → (∃ n8 : Nat, (((Nat.succ n6) + n8) = n7)))))))))))))))) :=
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
