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
* 83 26
s 85
= 84 86
imp 87 10
all 88
imp 89 10
* 2 86
+ 91 82
= 33 92
imp 93 10
all 94
imp 95 10
imp 96 10
imp 90 97
imp 98 10
* 83 4
s 100
= 84 101
imp 102 10
all 103
imp 104 10
v n5
* 2 101
+ 107 82
= 106 108
imp 109 10
all 110
imp 111 10
imp 112 10
imp 105 113
imp 114 10
* 1 26
s 116
= 25 117
imp 118 10
all 119
imp 120 10
* 2 117
+ 122 14
= 33 123
imp 124 10
all 125
imp 126 10
imp 127 10
imp 121 128
imp 129 10
* 1 4
s 131
= 32 132
imp 133 10
all 134
imp 135 10
* 2 132
+ 137 6
= 106 138
imp 139 10
all 140
imp 141 10
imp 142 10
imp 136 143
imp 144 10
= 3 26
imp 146 10
all 147
imp 148 10
v n9
* 1 150
s 151
= 25 152
imp 153 10
all 154
imp 155 10
v n10
* 2 152
+ 158 14
= 157 159
imp 160 10
all 161
imp 162 10
imp 163 10
imp 156 164
imp 165 10
* 1 33
s 167
= 32 168
imp 169 10
all 170
imp 171 10
* 2 168
+ 173 6
= 40 174
imp 175 10
all 176
imp 177 10
imp 178 10
imp 172 179
imp 180 10
* 83 0
+ 6 182
s 183
+ 184 2
s 5
* 186 157
s 187
= 185 188
imp 189 10
all 190
imp 191 10
v n11
* 2 188
+ 194 183
= 193 195
imp 196 10
all 197
imp 198 10
imp 199 10
imp 192 200
imp 201 10
+ 6 14
s 203
+ 204 2
* 186 40
s 206
= 205 207
imp 208 10
all 209
imp 210 10
* 2 207
+ 212 203
= 150 213
imp 214 10
all 215
imp 216 10
imp 217 10
imp 211 218
imp 219 10
imp 220 10
imp 202 221
imp 222 10
imp 223 10
all 224
imp 225 10
imp 181 226
imp 166 227
imp 149 228
all 229
all 230
all 231
= 6 2
imp 232 233
imp 145 234
imp 130 235
imp 115 236
imp 99 237
all 238
all 239
all 240
all 241
all 242
all 243
all 244
imp 245 10
imp 81 246
imp 247 10"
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
* 51 512
s 717
= 216 718
imp 719 89
all 720
imp 721 89
* 1 718
+ 723 0
= 519 724
imp 725 89
all 726
imp 727 89
imp 728 89
imp 722 729
imp 730 89
* 51 127
s 732
= 216 733
imp 734 89
all 735
imp 736 89
* 1 733
+ 738 0
= 364 739
imp 740 89
all 741
imp 742 89
imp 743 89
imp 737 744
imp 745 89
* 283 512
s 747
= 169 748
imp 749 89
all 750
imp 751 89
* 1 748
+ 753 17
= 519 754
imp 755 89
all 756
imp 757 89
imp 758 89
imp 752 759
imp 760 89
= 665 512
imp 762 89
all 763
imp 764 89
v n9
* 283 766
s 767
= 169 768
imp 769 89
all 770
imp 771 89
v n10
* 1 768
+ 774 17
= 773 775
imp 776 89
all 777
imp 778 89
imp 779 89
imp 772 780
imp 781 89
* 283 519
s 783
= 7 784
imp 785 89
all 786
imp 787 89
* 1 784
+ 789 5
= 690 790
imp 791 89
all 792
imp 793 89
imp 794 89
imp 788 795
imp 796 89
* 51 112
+ 5 798
s 799
+ 800 1
s 561
* 802 773
s 803
= 801 804
imp 805 89
all 806
imp 807 89
v n11
* 1 804
+ 810 799
= 809 811
imp 812 89
all 813
imp 814 89
imp 815 89
imp 808 816
imp 817 89
+ 5 17
s 819
+ 820 1
* 802 690
s 822
= 821 823
imp 824 89
all 825
imp 826 89
* 1 823
+ 828 819
= 766 829
imp 830 89
all 831
imp 832 89
imp 833 89
imp 827 834
imp 835 89
imp 836 89
imp 818 837
imp 838 89
imp 839 89
all 840
imp 841 89
imp 797 842
imp 782 843
imp 765 844
all 845
all 846
all 847
imp 848 104
imp 624 849
imp 761 850
imp 746 851
imp 731 852
all 853
all 854
all 855
all 856
all 857
all 858
all 859
hyp
mp 716 861 861
mp 860 862 861
intro 863
intro 864
imp 797 104
imp 782 866
all 867
all 868
imp 363 869
all 870
* 561 519
s 872
= 665 873
imp 874 89
all 875
imp 876 89
* 1 873
+ 878 112
= 690 879
imp 880 89
all 881
imp 882 89
imp 883 89
imp 877 884
imp 885 89
* 561 364
s 887
= 7 888
imp 889 89
all 890
imp 891 89
* 1 888
+ 893 5
= 512 894
imp 895 89
all 896
imp 897 89
imp 898 89
imp 892 899
imp 900 89
= 17 1
imp 901 902
imp 886 903
* 563 690
s 905
= 169 906
imp 907 89
all 908
imp 909 89
* 1 906
+ 911 17
= 766 912
imp 913 89
all 914
imp 915 89
imp 916 89
imp 910 917
imp 918 89
* 563 512
s 920
= 7 921
imp 922 89
all 923
imp 924 89
* 1 921
+ 926 5
= 519 927
imp 928 89
all 929
imp 930 89
imp 931 89
imp 925 932
imp 933 89
imp 934 104
imp 919 935
all 936
= 113 112
imp 938 89
all 939
imp 940 89
spec 870 17 861
spec 92 17 861
mp 941 942 943
spec 937 5 944
spec 904 1 945
mp 761 946 861
mp 624 947 861
intro 948
= 7 127
imp 950 89
all 951
imp 952 89
s 283
* 954 766
s 955
= 169 956
imp 957 89
all 958
imp 959 89
* 1 956
+ 961 17
= 773 962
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
imp 984 104
imp 969 985
all 986
all 987
imp 953 988
imp 870 989
all 990
= 2 112
imp 992 89
all 993
imp 994 89
* 51 690
s 996
= 169 997
imp 998 89
all 999
imp 1000 89
* 1 997
+ 1002 17
= 766 1003
imp 1004 89
all 1005
imp 1006 89
imp 1007 89
imp 1001 1008
imp 1009 89
= 7 718
imp 1011 89
all 1012
imp 1013 89
+ 723 5
= 519 1015
imp 1016 89
all 1017
imp 1018 89
imp 1019 89
imp 1014 1020
imp 1021 89
imp 1022 104
imp 1010 1023
all 1024
all 1025
imp 995 1026
ind 870
* 51 519
s 1029
= 216 1030
imp 1031 89
all 1032
imp 1033 89
* 1 1030
+ 1035 0
= 690 1036
imp 1037 89
all 1038
imp 1039 89
imp 1040 89
imp 1034 1041
imp 1042 89
= 7 1030
imp 1044 89
all 1045
imp 1046 89
+ 1035 5
= 690 1048
imp 1049 89
all 1050
imp 1051 89
imp 1052 89
imp 1047 1053
imp 1054 89
= 0 1
imp 1055 1056
imp 1043 1057
= 7 997
imp 1059 89
all 1060
imp 1061 89
+ 1002 5
= 766 1063
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
imp 1062 1068
imp 1069 89
imp 1070 104
imp 1010 1071
all 1072
= 7 768
imp 1074 89
all 1075
imp 1076 89
+ 774 5
= 773 1078
imp 1079 89
all 1080
imp 1081 89
imp 1082 89
imp 1077 1083
imp 1084 89
imp 1085 104
imp 782 1086
all 1087
all 1088
= 809 462
imp 1090 89
all 1091
imp 1092 89
imp 1093 89
imp 460 1094
imp 1095 89
= 809 617
imp 1097 89
all 1098
imp 1099 89
imp 1100 89
imp 616 1101
imp 1102 89
imp 1103 104
imp 1096 1104
all 1105
all 1106
all 1107
spec 630 512 861
spec 1108 364 1109
spec 1089 0 1110
spec 1073 0 1111
spec 1058 1 1112
mp 731 1113 861
mp 1022 1114 861
= 216 997
imp 1116 89
all 1117
imp 1118 89
+ 1002 0
= 766 1120
imp 1121 89
all 1122
imp 1123 89
imp 1124 89
imp 1119 1125
imp 1126 89
* 51 766
s 1128
= 216 1129
imp 1130 89
all 1131
imp 1132 89
* 1 1129
+ 1134 0
= 773 1135
imp 1136 89
all 1137
imp 1138 89
imp 1139 89
imp 1133 1140
imp 1141 89
= 7 1129
imp 1143 89
all 1144
imp 1145 89
+ 1134 5
= 773 1147
imp 1148 89
all 1149
imp 1150 89
imp 1151 89
imp 1146 1152
imp 1153 89
imp 1154 1056
imp 1142 1155
* 51 773
s 1157
= 169 1158
imp 1159 89
all 1160
imp 1161 89
* 1 1158
+ 1163 17
= 809 1164
imp 1165 89
all 1166
imp 1167 89
imp 1168 89
imp 1162 1169
imp 1170 89
= 7 1158
imp 1172 89
all 1173
imp 1174 89
+ 1163 5
= 809 1176
imp 1177 89
all 1178
imp 1179 89
imp 1180 89
imp 1175 1181
imp 1182 89
imp 1183 104
imp 1171 1184
all 1185
* 283 809
s 1187
= 169 1188
imp 1189 89
all 1190
imp 1191 89
v n12
* 1 1188
+ 1194 17
= 1193 1195
imp 1196 89
all 1197
imp 1198 89
imp 1199 89
imp 1192 1200
imp 1201 89
= 7 1188
imp 1203 89
all 1204
imp 1205 89
+ 1194 5
= 1193 1207
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
imp 1206 1212
imp 1213 89
imp 1214 104
imp 1202 1215
all 1216
all 1217
v n13
= 1219 462
imp 1220 89
all 1221
imp 1222 89
imp 1223 89
imp 460 1224
imp 1225 89
= 1219 617
imp 1227 89
all 1228
imp 1229 89
imp 1230 89
imp 616 1231
imp 1232 89
imp 1233 104
imp 1226 1234
all 1235
all 1236
all 1237
spec 630 690 861
spec 1238 519 1239
spec 1218 0 1240
spec 1186 0 1241
spec 1156 5 1242
mp 1127 1243 861
mp 1010 1244 861
refl 0
law 1246
subst 191 0 5 1245 1247
subst 902 0 1 1115 1248
intro 1249
intro 1250
gen 1251
gen 1252
intro 1253
mp 1027 1028 1254
* 561 773
s 1256
= 7 1257
imp 1258 89
all 1259
imp 1260 89
* 1 1257
+ 1262 5
= 809 1263
imp 1264 89
all 1265
imp 1266 89
imp 1267 89
imp 1261 1268
imp 1269 89
imp 1270 89
all 1271
* 168 809
s 1273
= 7 1274
imp 1275 89
all 1276
imp 1277 89
* 1 1274
+ 1279 5
= 1193 1280
imp 1281 89
all 1282
imp 1283 89
imp 1284 89
imp 1278 1285
imp 1286 89
imp 1287 89
all 1288
imp 1289 89
= 1219 318
imp 1291 89
all 1292
imp 1293 89
imp 1294 89
imp 307 1295
imp 1296 89
imp 1297 89
all 1298
imp 1299 89
all 1300
spec 335 766 861
spec 1301 690 1302
spec 1290 17 1303
* 563 766
s 1305
= 7 1306
imp 1307 89
all 1308
imp 1309 89
* 1 1306
+ 1311 5
= 773 1312
imp 1313 89
all 1314
imp 1315 89
imp 1316 89
imp 1310 1317
imp 1318 89
imp 1319 89
all 1320
* 168 773
s 1322
= 7 1323
imp 1324 89
all 1325
imp 1326 89
* 1 1323
+ 1328 5
= 809 1329
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
imp 1327 1334
imp 1335 89
imp 1336 89
all 1337
imp 1338 89
= 1193 318
imp 1340 89
all 1341
imp 1342 89
imp 1343 89
imp 307 1344
imp 1345 89
imp 1346 89
all 1347
imp 1348 89
all 1349
spec 335 690 861
spec 1350 519 1351
spec 1339 112 1352
= 112 17
s 512
s 1355
* 1356 1193
s 1357
= 801 1358
imp 1359 89
all 1360
imp 1361 89
* 1 1358
+ 1363 799
= 1219 1364
imp 1365 89
all 1366
imp 1367 89
imp 1368 89
imp 1362 1369
imp 1370 89
* 1356 773
s 1372
= 821 1373
imp 1374 89
all 1375
imp 1376 89
* 1 1373
+ 1378 819
= 809 1379
imp 1380 89
all 1381
imp 1382 89
imp 1383 89
imp 1377 1384
imp 1385 89
imp 1386 89
imp 1371 1387
imp 1388 89
imp 1389 89
all 1390
* 563 809
s 1392
= 169 1393
imp 1394 89
all 1395
imp 1396 89
* 1 1393
+ 1398 17
= 1193 1399
imp 1400 89
all 1401
imp 1402 89
imp 1403 89
imp 1397 1404
imp 1405 89
+ 563 1
= 1407 690
imp 1408 89
all 1409
imp 1410 89
+ 1355 1
= 1412 766
imp 1413 89
all 1414
imp 1415 89
* 1355 1193
s 1417
= 665 1418
imp 1419 89
all 1420
imp 1421 89
* 1 1418
+ 1423 112
= 1219 1424
imp 1425 89
all 1426
imp 1427 89
imp 1428 89
imp 1422 1429
imp 1430 89
* 1355 773
s 1432
= 7 1433
imp 1434 89
all 1435
imp 1436 89
* 1 1433
+ 1438 5
= 809 1439
imp 1440 89
all 1441
imp 1442 89
imp 1443 89
imp 1437 1444
imp 1445 89
+ 5 732
s 1447
+ 1448 1
s 519
s 1450
* 1451 1219
s 1452
= 1449 1453
imp 1454 89
all 1455
imp 1456 89
v n14
* 1 1453
+ 1459 1447
= 1458 1460
imp 1461 89
all 1462
imp 1463 89
imp 1464 89
imp 1457 1465
imp 1466 89
* 1451 809
s 1468
= 821 1469
imp 1470 89
all 1471
imp 1472 89
* 1 1469
+ 1474 819
= 1193 1475
imp 1476 89
all 1477
imp 1478 89
imp 1479 89
imp 1473 1480
imp 1481 89
imp 1482 89
imp 1467 1483
imp 1484 89
imp 1485 89
all 1486
imp 1487 89
imp 1446 1488
imp 1431 1489
imp 1416 1490
+ 1450 1
= 1492 773
imp 1493 89
all 1494
imp 1495 89
* 1450 1219
s 1497
= 169 1498
imp 1499 89
all 1500
imp 1501 89
* 1 1498
+ 1503 17
= 1458 1504
imp 1505 89
all 1506
imp 1507 89
imp 1508 89
imp 1502 1509
imp 1510 89
* 1450 809
s 1512
= 7 1513
imp 1514 89
all 1515
imp 1516 89
* 1 1513
+ 1518 5
= 1193 1519
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
imp 1517 1524
imp 1525 89
s 690
s 1527
* 1528 1458
s 1529
= 801 1530
imp 1531 89
all 1532
imp 1533 89
v n15
* 1 1530
+ 1536 799
= 1535 1537
imp 1538 89
all 1539
imp 1540 89
imp 1541 89
imp 1534 1542
imp 1543 89
* 1528 1193
s 1545
= 821 1546
imp 1547 89
all 1548
imp 1549 89
* 1 1546
+ 1551 819
= 1219 1552
imp 1553 89
all 1554
imp 1555 89
imp 1556 89
imp 1550 1557
imp 1558 89
imp 1559 89
imp 1544 1560
imp 1561 89
imp 1562 89
all 1563
imp 1564 89
imp 1526 1565
imp 1511 1566
imp 1496 1567
all 1568
= 665 809
imp 1570 89
all 1571
imp 1572 89
* 283 1458
s 1574
= 169 1575
imp 1576 89
all 1577
imp 1578 89
* 1 1575
+ 1580 17
= 1535 1581
imp 1582 89
all 1583
imp 1584 89
imp 1585 89
imp 1579 1586
imp 1587 89
* 283 1193
s 1589
= 7 1590
imp 1591 89
all 1592
imp 1593 89
* 1 1590
+ 1595 5
= 1219 1596
imp 1597 89
all 1598
imp 1599 89
imp 1600 89
imp 1594 1601
imp 1602 89
* 802 1535
s 1604
= 801 1605
imp 1606 89
all 1607
imp 1608 89
v n16
* 1 1605
+ 1611 799
= 1610 1612
imp 1613 89
all 1614
imp 1615 89
imp 1616 89
imp 1609 1617
imp 1618 89
* 802 1219
s 1620
= 821 1621
imp 1622 89
all 1623
imp 1624 89
* 1 1621
+ 1626 819
= 1458 1627
imp 1628 89
all 1629
imp 1630 89
imp 1631 89
imp 1625 1632
imp 1633 89
imp 1634 89
imp 1619 1635
imp 1636 89
imp 1637 89
all 1638
imp 1639 89
imp 1603 1640
imp 1588 1641
imp 1573 1642
all 1643
all 1644
spec 1645 127 861
spec 1569 5 1646
spec 1491 1 1647
mp 1411 1648 861
mp 1406 1649 861
mp 1319 1650 861
= 127 112
= 364 1
= 562 1373
imp 1654 89
all 1655
imp 1656 89
+ 1378 127
= 809 1658
imp 1659 89
all 1660
imp 1661 89
imp 1662 89
imp 1657 1663
imp 1664 89
+ 17 112
s 1666
+ 1667 1
= 1668 1469
imp 1669 89
all 1670
imp 1671 89
+ 1474 1666
= 1193 1673
imp 1674 89
all 1675
imp 1676 89
imp 1677 89
imp 1672 1678
imp 1679 89
= 7 1469
imp 1681 89
all 1682
imp 1683 89
+ 1474 5
= 1193 1685
imp 1686 89
all 1687
imp 1688 89
imp 1689 89
imp 1684 1690
imp 1691 89
= 819 1
imp 1692 1693
imp 1680 1694
= 169 1546
imp 1696 89
all 1697
imp 1698 89
+ 1551 17
= 1219 1700
imp 1701 89
all 1702
imp 1703 89
imp 1704 89
imp 1699 1705
imp 1706 89
= 7 1546
imp 1708 89
all 1709
imp 1710 89
+ 1551 5
= 1219 1712
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
imp 1711 1717
imp 1718 89
imp 1719 104
imp 1707 1720
all 1721
* 283 1219
s 1723
= 169 1724
imp 1725 89
all 1726
imp 1727 89
* 1 1724
+ 1729 17
= 1458 1730
imp 1731 89
all 1732
imp 1733 89
imp 1734 89
imp 1728 1735
imp 1736 89
= 7 1724
imp 1738 89
all 1739
imp 1740 89
+ 1729 5
= 1458 1742
imp 1743 89
all 1744
imp 1745 89
imp 1746 89
imp 1741 1747
imp 1748 89
imp 1749 104
imp 1737 1750
all 1751
all 1752
= 1535 462
imp 1754 89
all 1755
imp 1756 89
imp 1757 89
imp 460 1758
imp 1759 89
= 1535 617
imp 1761 89
all 1762
imp 1763 89
imp 1764 89
imp 616 1765
imp 1766 89
imp 1767 104
imp 1760 1768
all 1769
all 1770
all 1771
spec 630 773 861
spec 1772 766 1773
spec 1753 563 1774
spec 1722 13 1775
spec 1695 112 1776
mp 1386 1777 861
mp 1665 1778 861
= 1 819
* 51 17
+ 1 1781
= 1407 1358
imp 1783 89
all 1784
imp 1785 89
+ 1363 364
= 1219 1787
imp 1788 89
all 1789
imp 1790 89
imp 1791 89
imp 1786 1792
imp 1793 89
+ 17 732
s 1795
+ 1796 1
= 1797 1453
imp 1798 89
all 1799
imp 1800 89
+ 1459 1795
= 1458 1802
imp 1803 89
all 1804
imp 1805 89
imp 1806 89
imp 1801 1807
imp 1808 89
= 7 1453
imp 1810 89
all 1811
imp 1812 89
+ 1459 5
= 1458 1814
imp 1815 89
all 1816
imp 1817 89
imp 1818 89
imp 1813 1819
imp 1820 89
= 799 1
imp 1821 1822
imp 1809 1823
= 169 1530
imp 1825 89
all 1826
imp 1827 89
+ 1536 17
= 1535 1829
imp 1830 89
all 1831
imp 1832 89
imp 1833 89
imp 1828 1834
imp 1835 89
= 7 1530
imp 1837 89
all 1838
imp 1839 89
+ 1536 5
= 1535 1841
imp 1842 89
all 1843
imp 1844 89
imp 1845 89
imp 1840 1846
imp 1847 89
imp 1848 104
imp 1836 1849
all 1850
* 283 1535
s 1852
= 169 1853
imp 1854 89
all 1855
imp 1856 89
* 1 1853
+ 1858 17
= 1610 1859
imp 1860 89
all 1861
imp 1862 89
imp 1863 89
imp 1857 1864
imp 1865 89
= 7 1853
imp 1867 89
all 1868
imp 1869 89
+ 1858 5
= 1610 1871
imp 1872 89
all 1873
imp 1874 89
imp 1875 89
imp 1870 1876
imp 1877 89
imp 1878 104
imp 1866 1879
all 1880
all 1881
v n17
= 1883 462
imp 1884 89
all 1885
imp 1886 89
imp 1887 89
imp 460 1888
imp 1889 89
= 1883 617
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
imp 616 1895
imp 1896 89
imp 1897 104
imp 1890 1898
all 1899
all 1900
all 1901
spec 630 1193 861
spec 1902 809 1903
spec 1882 563 1904
spec 1851 1782 1905
spec 1824 127 1906
mp 1371 1907 861
mp 1794 1908 861
+ 5 55
= 1910 819
= 1 112
= 169 1433
imp 1913 89
all 1914
imp 1915 89
+ 1438 17
= 809 1917
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
imp 1916 1922
imp 1923 89
= 562 1498
imp 1925 89
all 1926
imp 1927 89
+ 1503 127
= 1458 1929
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
imp 1928 1934
imp 1935 89
= 112 1
imp 1526 1937
imp 1936 1938
* 1527 1458
s 1940
= 169 1941
imp 1942 89
all 1943
imp 1944 89
* 1 1941
+ 1946 17
= 1535 1947
imp 1948 89
all 1949
imp 1950 89
imp 1951 89
imp 1945 1952
imp 1953 89
* 1527 1193
s 1955
= 7 1956
imp 1957 89
all 1958
imp 1959 89
* 1 1956
+ 1961 5
= 1219 1962
imp 1963 89
all 1964
imp 1965 89
imp 1966 89
imp 1960 1967
imp 1968 89
imp 1969 104
imp 1954 1970
all 1971
+ 512 1
= 1973 766
imp 1974 89
all 1975
imp 1976 89
= 1973 1355
imp 1978 89
all 1979
imp 1980 89
+ 519 1
= 1982 1450
imp 1983 89
all 1984
imp 1985 89
= 1492 5
imp 1987 89
all 1988
imp 1989 89
= 1982 5
imp 1991 89
all 1992
imp 1993 89
imp 1990 1994
imp 1986 1995
+ 690 1
= 1997 17
imp 1998 89
all 1999
imp 2000 89
= 1997 5
imp 2002 89
all 2003
imp 2004 89
imp 108 2005
imp 2001 2006
all 2007
spec 125 364 861
spec 2008 563 2009
spec 1996 690 2010
spec 102 364 861
mp 1981 2011 2012
mp 1416 2013 861
mp 1977 861 2014
spec 1972 17 2015
spec 1939 5 2016
mp 1431 2017 861
mp 1924 2018 861
refl 17
law 2020
subst 1912 17 5 2019 2021
+ 5 1781
= 2023 8
* 51 5
spec 56 5 861
+ 1 2025
refl 2027
law 2028
subst 2024 2025 5 2026 2029
subst 1911 5 17 2022 2030
subst 1780 1782 127 1909 2031
subst 1653 13 112 1779 2032
intro 2033
mp 1386 861 861
intro 2035
intro 2036
mp 1388 861 2037
intro 2038
dne 2039
mp 1386 2034 2040
intro 2041
mp 1371 861 861
intro 2043
intro 2044
mp 1388 861 2045
intro 2046
dne 2047
mp 1371 2042 2048
intro 2049
mp 1389 2050 861
mp 1652 861 2051
intro 2052
gen 2053
mp 1391 1651 2054
intro 2055
dne 2056
mp 1354 861 2057
intro 2058
gen 2059
mp 1321 1353 2060
intro 2061
dne 2062
mp 37 861 2063
intro 2064
gen 2065
mp 1272 1304 2066
intro 2067
dne 2068
intro 2069
intro 2070
gen 2071
gen 2072
intro 2073
intro 2074
gen 2075
mp 991 1255 2076
mp 871 949 2077
intro 2078
intro 2079
intro 2080
intro 2081
intro 2082
gen 2083
gen 2084
gen 2085
gen 2086
gen 2087
gen 2088
gen 2089
mp 860 865 2090
intro 2091
imp 363 268
imp 229 2093
all 2094
+ 364 17
+ 2096 1
= 2097 5
imp 2098 89
all 2099
imp 2100 89
imp 2101 89
imp 2095 2102
imp 2103 89
imp 2104 89
imp 229 2105
imp 2106 89
imp 2107 89
all 2108
+ 512 112
+ 2110 1
= 2111 5
imp 2112 89
all 2113
imp 2114 89
imp 2115 89
imp 271 2116
imp 2117 89
imp 2118 89
imp 229 2119
imp 2120 89
imp 2121 89
all 2122
imp 2123 89
spec 281 113 861
spec 2124 5 2125
* 563 5
s 2127
= 562 2128
imp 2129 89
all 2130
imp 2131 89
* 1 2128
+ 2133 127
= 17 2134
imp 2135 89
all 2136
imp 2137 89
imp 2138 89
imp 2132 2139
imp 2140 89
= 169 519
imp 2142 89
all 2143
imp 2144 89
* 168 690
s 2146
= 7 2147
imp 2148 89
all 2149
imp 2150 89
* 1 2147
+ 2152 5
= 766 2153
imp 2154 89
all 2155
imp 2156 89
imp 2157 89
imp 2151 2158
imp 2159 89
imp 2160 325
imp 2145 2161
all 2162
all 2163
imp 2164 89
imp 2141 2165
imp 2166 89
imp 2167 89
all 2168
imp 2169 89
imp 2170 89
all 2171
imp 2172 89
imp 699 650
imp 683 2174
all 2175
all 2176
imp 2177 89
all 2178
+ 364 1
= 2180 5
imp 2181 89
all 2182
imp 2183 89
= 8 364
imp 2185 89
all 2186
imp 2187 89
imp 2188 268
imp 229 2189
all 2190
= 1973 5
imp 2192 89
all 2193
imp 2194 89
imp 2160 650
imp 2145 2196
all 2197
all 2198
imp 2199 89
all 2200
imp 2201 89
imp 2195 2202
imp 2191 2203
imp 229 2204
* 168 766
s 2206
= 7 2207
imp 2208 89
all 2209
imp 2210 89
* 1 2207
+ 2212 5
= 773 2213
imp 2214 89
all 2215
imp 2216 89
imp 2217 89
imp 2211 2218
imp 2219 89
imp 2220 650
imp 511 2221
all 2222
all 2223
imp 2224 89
all 2225
imp 2226 89
imp 1994 2227
imp 271 2228
imp 229 2229
all 2230
= 809 521
imp 2232 89
all 2233
imp 2234 89
imp 2235 89
imp 518 2236
imp 2237 89
imp 2238 650
imp 511 2239
all 2240
all 2241
imp 2242 89
all 2243
imp 2244 89
imp 2005 2245
imp 271 2246
imp 229 2247
all 2248
all 2249
spec 663 127 861
spec 2250 112 2251
spec 2231 17 2252
spec 2205 1 2253
mp 229 2254 861
mp 2095 2255 861
= 2180 2096
imp 2257 89
all 2258
imp 2259 89
= 1973 2110
imp 2261 89
all 2262
imp 2263 89
imp 2115 2195
imp 2264 2265
= 1982 17
imp 2267 89
all 2268
imp 2269 89
imp 108 1994
imp 2270 2271
all 2272
+ 127 5
spec 125 127 861
spec 2273 2274 2275
spec 2266 1 2276
= 2274 2274
spec 2258 5 861
refl 2274
law 2280
mp 2278 2279 2281
intro 2282
mp 2260 2277 2283
mp 2101 2284 861
mp 2184 2256 2285
* 1355 5
s 2287
= 1407 2288
imp 2289 89
all 2290
imp 2291 89
* 1 2288
+ 2293 364
= 17 2294
imp 2295 89
all 2296
imp 2297 89
imp 2298 89
imp 2292 2299
imp 2300 89
= 169 690
imp 2302 89
all 2303
imp 2304 89
imp 2220 325
imp 2305 2306
all 2307
all 2308
imp 2309 89
imp 2301 2310
imp 2311 89
imp 2312 89
all 2313
imp 2314 89
imp 2315 89
all 2316
imp 2317 89
* 563 112
s 2319
= 562 2320
imp 2321 89
all 2322
imp 2323 89
* 1 2320
+ 2325 127
= 5 2326
imp 2327 89
all 2328
imp 2329 89
imp 2330 89
imp 2324 2331
imp 2332 89
= 7 381
imp 2334 89
all 2335
imp 2336 89
* 1 381
+ 2338 5
= 127 2339
imp 2340 89
all 2341
imp 2342 89
imp 2343 89
imp 2337 2344
imp 2345 89
= 112 2339
imp 2347 89
all 2348
imp 2349 89
imp 2350 89
imp 2337 2351
imp 2352 89
imp 2346 2353
imp 2145 2354
all 2355
all 2356
imp 2357 89
imp 2333 2358
imp 2359 89
imp 2360 89
all 2361
imp 2188 416
imp 229 2363
all 2364
= 8 512
imp 2366 89
all 2367
imp 2368 89
imp 2369 497
imp 229 2370
all 2371
* 1355 127
s 2373
= 169 2374
imp 2375 89
all 2376
imp 2377 89
* 1 2374
+ 2379 17
= 5 2380
imp 2381 89
all 2382
imp 2383 89
imp 2384 89
imp 2378 2385
imp 2386 89
= 364 521
imp 2388 89
all 2389
imp 2390 89
imp 2391 89
imp 518 2392
imp 2393 89
imp 2394 535
imp 2305 2395
all 2396
all 2397
imp 2398 89
imp 2387 2399
imp 2400 89
imp 2401 89
all 2402
imp 2403 89
imp 264 2404
imp 2372 2405
imp 493 2406
imp 264 368
imp 229 2408
all 2409
= 169 384
imp 2411 89
all 2412
imp 2413 89
* 1 384
+ 2415 17
= 5 2416
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
imp 2414 2421
imp 2422 89
= 512 692
imp 2424 89
all 2425
imp 2426 89
imp 2427 89
imp 689 2428
imp 2429 89
= 112 692
imp 2431 89
all 2432
imp 2433 89
imp 2434 89
imp 689 2435
imp 2436 89
imp 2430 2437
imp 511 2438
all 2439
all 2440
imp 2441 89
imp 2423 2442
imp 2443 89
imp 2444 89
all 2445
imp 2446 89
imp 363 2447
imp 2410 2448
imp 359 2449
all 2450
spec 551 1 861
spec 550 5 2452
spec 2451 112 2453
spec 2407 17 2454
mp 225 2455 861
mp 2365 2456 861
= 2111 17
imp 2458 89
all 2459
imp 2460 89
= 113 2110
imp 2462 89
all 2463
imp 2464 89
+ 519 127
= 128 2466
imp 2467 89
all 2468
imp 2469 89
+ 2466 1
= 2471 5
imp 2472 89
all 2473
imp 2474 89
imp 2475 635
imp 2470 2476
= 2180 17
imp 2478 89
all 2479
imp 2480 89
imp 108 2184
imp 2481 2482
all 2483
spec 125 17 861
spec 2484 2096 2485
spec 2477 5 2486
+ 17 364
= 2488 2096
spec 2463 364 861
+ 1 112
= 113 2491
spec 15 17 861
spec 2492 364 2493
mp 2489 2490 2494
intro 2495
mp 2465 2487 2496
mp 2461 2497 861
mp 117 2457 2498
* 1450 5
s 2500
= 1412 2501
imp 2502 89
all 2503
imp 2504 89
* 1 2501
+ 2506 512
= 17 2507
imp 2508 89
all 2509
imp 2510 89
imp 2511 89
imp 2505 2512
imp 2513 89
= 169 766
imp 2515 89
all 2516
imp 2517 89
imp 1336 325
imp 2518 2519
all 2520
all 2521
imp 2522 89
imp 2514 2523
imp 2524 89
imp 2525 89
all 2526
imp 2527 89
imp 2528 89
all 2529
imp 2530 89
spec 2529 1 861
imp 2160 2353
imp 2145 2533
all 2534
all 2535
imp 2536 89
imp 2333 2537
imp 2538 89
spec 2313 17 861
mp 2333 861 861
= 665 690
imp 2542 89
all 2543
imp 2544 89
= 7 748
imp 2546 89
all 2547
imp 2548 89
+ 753 5
= 364 2550
imp 2551 89
all 2552
imp 2553 89
imp 2554 89
imp 2549 2555
imp 2556 89
= 127 2550
imp 2558 89
all 2559
imp 2560 89
imp 2561 89
imp 2549 2562
imp 2563 89
imp 2557 2564
imp 2545 2565
= 364 692
imp 2567 89
all 2568
imp 2569 89
imp 2570 89
imp 689 2571
imp 2572 89
imp 2430 2573
imp 2518 2574
all 2575
spec 2576 5 861
spec 2566 1 2577
mp 2145 2578 861
imp 1085 2557
imp 2545 2580
imp 1336 2430
imp 2518 2582
all 2583
spec 2584 5 861
spec 2581 1 2585
mp 2145 2586 861
mp 2160 2587 861
mp 2346 2579 2588
intro 2589
intro 2590
gen 2591
gen 2592
mp 2536 2541 2593
intro 2594
mp 2539 2540 2595
intro 2596
mp 2315 2532 2597
intro 2598
intro 2599
mp 2357 861 861
intro 2601
intro 2602
mp 2359 861 2603
intro 2604
dne 2605
mp 2357 2600 2606
intro 2607
intro 2541
intro 2609
mp 2359 861 2610
intro 2611
dne 2612
mp 2333 2608 2613
intro 2614
mp 2360 2615 861
mp 2531 861 2616
intro 2617
gen 2618
mp 2362 2499 2619
intro 2620
dne 2621
mp 2318 861 2622
intro 2623
gen 2624
mp 2179 2286 2625
intro 2626
dne 2627
intro 2628
mp 2101 861 861
intro 2630
intro 2631
mp 2103 861 2632
intro 2633
dne 2634
mp 2101 2629 2635
intro 2636
mp 2095 861 861
intro 2638
intro 2639
mp 2103 861 2640
intro 2641
dne 2642
mp 2095 2637 2643
intro 2644
mp 2104 861 861
intro 2646
intro 2647
mp 2106 861 2648
intro 2649
dne 2650
mp 2104 2645 2651
intro 2652
mp 229 861 861
intro 2654
intro 2655
mp 2106 861 2656
intro 2657
dne 2658
mp 229 2653 2659
intro 2660
mp 2107 2661 861
mp 2173 861 2662
intro 2663
gen 2664
mp 2109 2126 2665
intro 2666
dne 2667
gen 2668
gen 2669
gen 2670
gen 2671
mp 716 2092 2672
intro 2673
= 169 127
imp 2675 89
all 2676
imp 2677 89
imp 699 2353
imp 2678 2679
all 2680
all 2681
imp 2682 89
all 2683
imp 2684 89
imp 264 2685
all 2686
= 25 17
imp 2688 89
all 2689
imp 2690 89
spec 2686 5 861
spec 92 5 861
mp 2691 2692 2693
intro 2694
= 169 561
imp 2696 89
all 2697
imp 2698 89
imp 2699 2679
all 2700
all 2701
imp 2702 89
all 2703
imp 2704 89
imp 423 2705
imp 2686 2706
all 2707
= 2 17
imp 2709 89
all 2710
imp 2711 89
= 169 0
imp 2713 89
all 2714
imp 2715 89
imp 2716 651
all 2717
all 2718
imp 2719 89
all 2720
imp 2721 89
imp 2712 2722
ind 2686
= 512 2339
imp 2725 89
all 2726
imp 2727 89
imp 2728 89
imp 2337 2729
imp 2730 89
= 0 318
imp 2732 89
all 2733
imp 2734 89
imp 2735 89
imp 307 2736
imp 2737 89
imp 2731 2738
imp 2716 2739
all 2740
all 2741
spec 2720 0 861
= 169 17
imp 2744 89
all 2745
imp 2746 89
spec 181 5 861
= 665 0
imp 2749 89
all 2750
imp 2751 89
= 665 5
imp 2753 89
all 2754
imp 2755 89
imp 97 2756
imp 2752 2757
= 562 17
imp 2759 89
all 2760
imp 2761 89
= 562 5
imp 2763 89
all 2764
imp 2765 89
imp 108 2766
imp 2762 2767
all 2768
spec 125 6 861
spec 2769 0 2770
spec 2758 5 2771
mp 2716 2772 861
spec 97 5 861
mp 2712 2773 2774
mp 2747 2748 2775
intro 2776
dne 2777
intro 2778
intro 2779
gen 2780
gen 2781
mp 2742 2743 2782
intro 2783
intro 2784
mp 2723 2724 2785
mp 264 861 861
= 169 563
imp 2788 89
all 2789
imp 2790 89
imp 2160 535
imp 2791 2792
all 2793
all 2794
imp 2795 89
all 2796
imp 2797 89
= 519 2550
imp 2799 89
all 2800
imp 2801 89
imp 2802 89
imp 2549 2803
imp 2804 89
imp 2805 89
all 2806
imp 699 89
all 2808
imp 2809 89
= 766 318
imp 2811 89
all 2812
imp 2813 89
imp 2814 89
imp 307 2815
imp 2816 89
imp 2817 89
all 2818
imp 2819 89
all 2820
spec 335 364 861
spec 2821 127 2822
spec 2810 5 2823
= 169 1355
imp 2825 89
all 2826
imp 2827 89
imp 2220 2437
imp 2828 2829
all 2830
all 2831
imp 2832 89
all 2833
imp 2834 89
= 169 888
imp 2836 89
all 2837
imp 2838 89
+ 893 17
= 5 2840
imp 2841 89
all 2842
imp 2843 89
imp 2844 89
imp 2839 2845
imp 2846 89
imp 2573 2437
imp 683 2848
all 2849
all 2850
imp 2851 89
imp 2847 2852
imp 2853 89
imp 2854 89
all 2855
= 216 364
imp 2857 89
all 2858
imp 2859 89
= 59 512
imp 2861 89
all 2862
imp 2863 89
imp 2188 2864
imp 229 2865
all 2866
= 169 921
imp 2868 89
all 2869
imp 2870 89
+ 926 17
= 5 2872
imp 2873 89
all 2874
imp 2875 89
imp 2876 89
imp 2871 2877
imp 2878 89
= 512 2153
imp 2880 89
all 2881
imp 2882 89
imp 2883 89
imp 2151 2884
imp 2885 89
= 112 2153
imp 2887 89
all 2888
imp 2889 89
imp 2890 89
imp 2151 2891
imp 2892 89
imp 2886 2893
imp 2145 2894
all 2895
all 2896
imp 2897 89
imp 2879 2898
imp 2899 89
imp 2900 89
all 2901
imp 2902 89
imp 2188 2903
imp 2867 2904
imp 2860 2905
= 216 512
imp 2907 89
all 2908
imp 2909 89
= 59 519
imp 2911 89
all 2912
imp 2913 89
imp 264 2914
imp 229 2915
all 2916
= 169 784
imp 2918 89
all 2919
imp 2920 89
+ 789 17
= 5 2922
imp 2923 89
all 2924
imp 2925 89
imp 2926 89
imp 2921 2927
imp 2928 89
= 519 2213
imp 2930 89
all 2931
imp 2932 89
imp 2933 89
imp 2211 2934
imp 2935 89
= 112 2213
imp 2937 89
all 2938
imp 2939 89
imp 2940 89
imp 2211 2941
imp 2942 89
imp 2936 2943
imp 511 2944
all 2945
all 2946
imp 2947 89
imp 2929 2948
imp 2949 89
imp 2950 89
all 2951
imp 2952 89
imp 2369 2953
imp 2917 2954
imp 2910 2955
all 2956
= 690 521
imp 2958 89
all 2959
imp 2960 89
imp 2961 89
imp 518 2962
imp 2963 89
imp 2964 535
imp 511 2965
all 2966
all 2967
imp 2968 89
imp 507 2969
imp 2970 89
imp 2971 89
all 2972
imp 2973 89
imp 264 2974
imp 500 2975
imp 493 2976
all 2977
all 2978
spec 551 5 861
spec 2979 112 2980
spec 2957 17 2981
spec 2906 1 2982
mp 359 2983 861
= 8 519
imp 2985 89
all 2986
imp 2987 89
imp 2988 2864
imp 229 2989
spec 2990 1 861
mp 229 2991 861
= 128 512
imp 2993 89
all 2994
imp 2995 89
= 25 364
imp 2997 89
all 2998
imp 2999 89
imp 2184 108
imp 3000 3001
spec 125 1 861
spec 124 112 3003
spec 3002 364 3004
mp 363 3005 861
mp 2996 3006 861
mp 2369 2992 3007
intro 3008
intro 3009
gen 3010
mp 371 2984 3011
= 1982 127
imp 3013 89
all 3014
imp 3015 89
= 25 690
imp 3017 89
all 3018
imp 3019 89
imp 2005 108
imp 3020 3021
spec 124 512 3003
spec 3022 112 3023
= 7 873
imp 3025 89
all 3026
imp 3027 89
+ 878 5
= 690 3029
imp 3030 89
all 3031
imp 3032 89
imp 3033 89
imp 3028 3034
imp 3035 89
= 8 690
imp 3037 89
all 3038
imp 3039 89
imp 3036 3040
= 8 766
imp 3042 89
all 3043
imp 3044 89
imp 2160 3045
all 3046
= 773 318
imp 3048 89
all 3049
imp 3050 89
imp 3051 89
imp 307 3052
imp 3053 89
= 8 773
imp 3055 89
all 3056
imp 3057 89
imp 3054 3058
all 3059
all 3060
spec 556 512 861
spec 3061 364 3062
spec 3047 17 3063
spec 3041 1 3064
mp 2805 3065 861
mp 2988 3024 3066
mp 3016 3067 861
mp 363 3012 3068
= 169 1450
imp 3070 89
all 3071
imp 3072 89
imp 1336 2893
imp 3073 3074
all 3075
all 3076
imp 3077 89
all 3078
imp 3079 89
spec 3078 1 861
= 5 364
imp 3082 89
= 665 519
imp 3084 89
all 3085
imp 3086 89
* 283 690
s 3088
= 7 3089
imp 3090 89
all 3091
imp 3092 89
* 1 3089
+ 3094 5
= 512 3095
imp 3096 89
all 3097
imp 3098 89
imp 3099 89
imp 3093 3100
imp 3101 89
= 127 3095
imp 3103 89
all 3104
imp 3105 89
imp 3106 89
imp 3093 3107
imp 3108 89
imp 3102 3109
imp 3087 3110
= 364 2213
imp 3112 89
all 3113
imp 3114 89
imp 3115 89
imp 2211 3116
imp 3117 89
imp 2936 3118
imp 2305 3119
all 3120
spec 3121 5 861
spec 3111 1 3122
mp 683 3123 861
* 283 773
s 3125
= 7 3126
imp 3127 89
all 3128
imp 3129 89
* 1 3126
+ 3131 5
= 809 3132
imp 3133 89
all 3134
imp 3135 89
imp 3136 89
imp 3130 3137
imp 3138 89
imp 3139 3102
imp 3087 3140
imp 1287 2936
imp 2305 3142
all 3143
spec 3144 5 861
spec 3141 1 3145
mp 683 3146 861
mp 2220 3147 861
mp 2573 3124 3148
intro 3149
= 25 512
imp 3151 89
all 3152
imp 3153 89
imp 902 89
imp 3155 2756
imp 121 3156
spec 210 5 861
spec 3157 364 3158
= 665 6
imp 3160 89
all 3161
imp 3162 89
imp 3163 121
spec 252 5 861
spec 3164 364 3165
mp 2828 3166 861
mp 3154 3159 3167
mp 3083 3168 861
mp 683 3150 3169
mp 2437 861 3170
intro 3171
* 6 690
s 3173
= 169 3174
imp 3175 89
all 3176
imp 3177 89
* 1 3174
+ 3179 17
= 127 3180
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
imp 3178 3185
imp 3186 89
= 1 17
refl 5
law 3189
subst 3188 5 364 861 3190
* 1355 766
s 3192
= 7 3193
imp 3194 89
all 3195
imp 3196 89
* 1 3193
+ 3198 5
= 773 3199
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
imp 3197 3204
imp 3205 89
* 1450 690
s 3207
= 7 3208
imp 3209 89
all 3210
imp 3211 89
* 1 3208
+ 3213 5
= 127 3214
imp 3215 89
all 3216
imp 3217 89
imp 3218 89
imp 3212 3219
imp 3220 89
= 562 3193
imp 3222 89
all 3223
imp 3224 89
+ 3198 127
= 773 3226
imp 3227 89
all 3228
imp 3229 89
imp 3230 89
imp 3225 3231
imp 3232 89
* 1450 773
s 3234
= 1407 3235
imp 3236 89
all 3237
imp 3238 89
* 1 3235
+ 3240 364
= 809 3241
imp 3242 89
all 3243
imp 3244 89
imp 3245 89
imp 3239 3246
imp 3247 89
= 7 3235
imp 3249 89
all 3250
imp 3251 89
+ 3240 5
= 809 3253
imp 3254 89
all 3255
imp 3256 89
imp 3257 89
imp 3252 3258
imp 3259 89
= 127 1
imp 3260 3261
imp 3248 3262
* 1527 809
s 3264
= 169 3265
imp 3266 89
all 3267
imp 3268 89
* 1 3265
+ 3270 17
= 1193 3271
imp 3272 89
all 3273
imp 3274 89
imp 3275 89
imp 3269 3276
imp 3277 89
= 7 3265
imp 3279 89
all 3280
imp 3281 89
+ 3270 5
= 1193 3283
imp 3284 89
all 3285
imp 3286 89
imp 3287 89
imp 3282 3288
imp 3289 89
imp 3290 104
imp 3278 3291
all 3292
= 169 1590
imp 3294 89
all 3295
imp 3296 89
+ 1595 17
= 1219 3298
imp 3299 89
all 3300
imp 3301 89
imp 3302 89
imp 3297 3303
imp 3304 89
imp 1603 104
imp 3305 3306
all 3307
all 3308
= 1458 462
imp 3310 89
all 3311
imp 3312 89
imp 3313 89
imp 460 3314
imp 3315 89
= 1458 617
imp 3317 89
all 3318
imp 3319 89
imp 3320 89
imp 616 3321
imp 3322 89
imp 3323 104
imp 3316 3324
all 3325
all 3326
all 3327
spec 630 766 861
spec 3328 690 3329
spec 3309 364 3330
spec 3293 112 3331
spec 3263 1 3332
mp 3233 3333 861
mp 3206 3334 861
subst 3221 112 1 3335 861
intro 3336
* 6 773
s 3338
= 169 3339
imp 3340 89
all 3341
imp 3342 89
* 1 3339
+ 3344 17
= 809 3345
imp 3346 89
all 3347
imp 3348 89
imp 3349 89
imp 3343 3350
imp 3351 89
= 1 512
refl 364
law 3354
subst 3353 364 5 3191 3355
subst 3352 5 364 3356 861
mp 3206 3337 3357
subst 3187 364 5 3191 3358
mp 2437 861 3359
intro 3360
mp 3083 3172 3361
intro 3362
dne 3363
intro 3364
intro 3365
gen 3366
gen 3367
mp 2832 3081 3368
intro 3369
intro 3370
mp 2851 861 861
intro 3372
intro 3373
mp 2853 861 3374
intro 3375
dne 3376
mp 2851 3371 3377
intro 3378
mp 2847 861 861
intro 3380
intro 3381
mp 2853 861 3382
intro 3383
dne 3384
mp 2847 3379 3385
intro 3386
mp 2854 3387 861
mp 3080 861 3388
intro 3389
gen 3390
mp 2856 3069 3391
intro 3392
dne 3393
mp 2835 861 3394
intro 3395
gen 3396
mp 2807 2824 3397
intro 3398
dne 3399
mp 2798 861 3400
intro 3401
gen 3402
mp 2684 2787 3403
intro 3404
dne 3405
intro 3406
= 25 168
imp 3408 89
all 3409
imp 3410 89
imp 186 108
imp 3411 3412
spec 124 193 3003
spec 3413 17 3414
spec 102 1 861
mp 102 3415 3416
mp 423 3417 861
mp 264 3407 3418
intro 3419
intro 3420
gen 3421
mp 2708 2786 3422
mp 2687 2695 3423
intro 3424
intro 3425
intro 3426
gen 3427
gen 3428
gen 3429
gen 3430
mp 664 2674 3431
intro 3432
+ 470 5
= 3434 364
imp 3435 89
all 3436
imp 3437 89
imp 3438 89
imp 616 3439
imp 3440 89
+ 470 17
= 3442 364
imp 3443 89
all 3444
imp 3445 89
imp 3446 89
imp 460 3447
imp 3448 89
= 665 888
imp 3450 89
all 3451
imp 3452 89
* 888 1
+ 3454 112
= 3455 512
imp 3456 89
all 3457
imp 3458 89
imp 3459 89
imp 3453 3460
imp 3461 89
+ 3454 5
= 3463 512
imp 3464 89
all 3465
imp 3466 89
imp 3467 89
imp 892 3468
imp 3469 89
imp 3470 902
imp 3462 3471
* 921 1
+ 3473 17
= 3474 519
imp 3475 89
all 3476
imp 3477 89
imp 3478 89
imp 2871 3479
imp 3480 89
+ 3473 5
= 3482 519
imp 3483 89
all 3484
imp 3485 89
imp 3486 89
imp 925 3487
imp 3488 89
imp 3489 104
imp 3481 3490
all 3491
= 587 690
imp 3493 89
all 3494
imp 3495 89
imp 3496 89
imp 586 3497
imp 3498 89
= 289 690
imp 3500 89
all 3501
imp 3502 89
imp 3503 89
imp 287 3504
imp 3505 89
imp 3506 104
imp 3499 3507
all 3508
all 3509
spec 606 127 861
spec 3510 302 3511
spec 3492 5 3512
spec 3472 1 3513
imp 901 3470
* 514 1
+ 3516 5
= 3517 519
imp 3518 89
all 3519
imp 3520 89
imp 3521 89
imp 518 3522
imp 3523 89
imp 528 3524
all 3525
= 690 318
imp 3527 89
all 3528
imp 3529 89
imp 3530 89
imp 307 3531
imp 3532 89
= 309 690
imp 3534 89
all 3535
imp 3536 89
imp 3537 89
imp 307 3538
imp 3539 89
imp 3533 3540
all 3541
all 3542
spec 611 127 861
spec 3543 112 3544
spec 3526 17 3545
spec 3515 5 3546
mp 469 3547 861
mp 3449 3514 3548
spec 3515 1 3546
mp 624 3550 861
mp 3441 3549 3551
intro 3552
intro 3553
gen 3554
gen 3555
gen 3556
gen 3557
gen 3558
mp 631 3433 3559
intro 3560
mp 307 861 861
intro 3562
intro 3563
mp 324 861 3564
intro 3565
dne 3566
mp 307 861 3567
mp 322 861 861
intro 3569
intro 3570
mp 324 861 3571
intro 3572
dne 3573
spec 3444 1 861
* 428 5
+ 3576 17
= 3577 1
= 1 364
refl 127
law 3580
subst 3579 127 318 861 3581
= 3577 42
= 470 461
spec 66 303 861
spec 3584 1 3585
refl 309
law 3587
subst 3583 308 317 3586 3588
subst 3578 318 127 3582 3589
mp 310 3575 3590
intro 3591
mp 3446 861 3592
intro 3593
gen 3594
mp 321 3574 3595
intro 3596
dne 3597
mp 313 3568 3598
intro 3599
intro 3600
gen 3601
gen 3602
gen 3603
gen 3604
mp 612 3561 3605
intro 3606
imp 573 89
all 3608
+ 568 17
= 569 3610
+ 1 127
= 3612 2491
imp 3613 1652
+ 1 364
= 3615 13
= 364 5
imp 3616 3617
all 3618
spec 46 112 861
spec 3619 17 3620
spec 3614 568 3621
* 563 17
+ 3623 127
= 3624 1
= 512 1
* 563 1
+ 3627 112
+ 3623 112
= 3628 3629
= 1 5
imp 264 902
imp 121 3632
spec 214 5 861
spec 3633 1 3634
= 665 563
imp 3636 89
all 3637
imp 3638 89
= 562 1355
imp 3640 89
all 3641
imp 3642 89
+ 2127 112
= 3644 512
+ 3627 127
= 3646 512
imp 3647 204
imp 3645 3648
imp 3643 3649
= 1407 1450
imp 3651 89
all 3652
imp 3653 89
+ 2287 127
= 3655 519
* 1355 1
+ 3657 364
= 3658 519
imp 3659 204
imp 3656 3660
imp 3654 3661
all 3662
= 1412 1527
imp 3664 89
all 3665
imp 3666 89
+ 2500 364
= 3668 690
* 1450 1
+ 3670 17
= 3671 690
imp 3672 204
imp 3669 3673
imp 3667 3674
all 3675
all 3676
s 766
= 562 3678
imp 3679 89
all 3680
imp 3681 89
* 1527 5
+ 3683 112
= 3684 766
* 1527 1
+ 3686 17
= 3687 766
imp 3688 204
imp 3685 3689
imp 3682 3690
all 3691
all 3692
all 3693
= 569 773
= 572 773
imp 3696 204
imp 3695 3697
imp 567 3698
all 3699
all 3700
all 3701
all 3702
spec 581 364 861
spec 3703 127 3704
spec 3694 17 3705
spec 3677 112 3706
spec 3663 1 3707
spec 3650 5 3708
mp 3639 3709 861
mp 573 3710 861
mp 570 3711 861
mp 108 3635 3712
= 1407 1355
imp 3714 89
all 3715
imp 3716 89
= 3624 512
= 3628 512
imp 3719 264
imp 3718 3720
imp 3717 3721
= 1412 1450
imp 3723 89
all 3724
imp 3725 89
+ 2287 364
= 3727 519
+ 3657 127
= 3729 519
imp 3730 204
imp 3728 3731
imp 3726 3732
all 3733
= 1492 1527
imp 3735 89
all 3736
imp 3737 89
+ 2500 512
= 3739 690
imp 3740 3673
imp 3738 3741
all 3742
all 3743
spec 3694 112 3705
spec 3744 17 3745
spec 3734 5 3746
spec 3722 1 3747
mp 567 3748 861
mp 570 3749 861
mp 573 3750 861
mp 204 3713 3751
subst 3188 5 1 3752 3190
refl 1
law 3754
subst 3631 1 5 3753 3755
refl 3610
law 3757
subst 3630 5 1 3756 3758
= 1 3644
refl 572
law 3761
subst 3760 572 364 861 3762
subst 3626 572 3610 3759 3763
subst 3625 364 3610 3764 861
mp 3611 3622 3765
mp 1354 861 3766
intro 3767
gen 3768
mp 3609 861 3769
intro 3770
dne 3771
mp 37 861 3772
intro 3773
gen 3774
mp 590 861 3775
intro 3776
dne 3777
intro 3778
mp 598 861 861
intro 3780
intro 3781
mp 600 861 3782
intro 3783
dne 3784
mp 598 3779 3785
intro 3786
mp 287 861 861
intro 3788
intro 3789
mp 600 861 3790
intro 3791
dne 3792
mp 287 3787 3793
intro 3794
mp 601 3795 861
intro 3796
mp 591 861 861
intro 3798
intro 3799
mp 593 861 3800
intro 3801
dne 3802
mp 591 3797 3803
intro 3804
mp 586 861 861
intro 3806
intro 3807
mp 593 861 3808
intro 3809
dne 3810
mp 586 3805 3811
intro 3812
mp 594 3813 861
intro 3814
intro 3815
gen 3816
gen 3817
gen 3818
gen 3819
mp 607 3607 3820
intro 3821
s 3624
+ 3823 1
= 3824 3624
imp 3825 89
all 3826
imp 3827 89
spec 181 569 861
+ 3644 1
= 3830 3624
imp 3831 89
all 3832
imp 3833 89
= 3824 3644
imp 3835 89
all 3836
imp 3837 89
* 1355 112
+ 3839 364
s 3840
+ 3841 1
* 1355 17
+ 3843 127
= 3842 3844
imp 3845 89
all 3846
imp 3847 89
+ 3844 1
= 3849 5
imp 3850 89
all 3851
imp 3852 89
= 3842 5
imp 3854 89
all 3855
imp 3856 89
imp 3853 3857
imp 3848 3858
* 1450 127
+ 3860 512
s 3861
+ 3862 1
= 3863 17
imp 3864 89
all 3865
imp 3866 89
= 3863 5
imp 3868 89
all 3869
imp 3870 89
imp 108 3871
imp 3867 3872
all 3873
s 569
spec 125 3875 861
spec 3874 572 3876
spec 3859 569 3877
+ 3623 563
+ 3879 1
= 3880 3644
imp 3881 89
all 3882
imp 3883 89
= 3824 3879
imp 3885 89
all 3886
imp 3887 89
+ 3839 1355
= 3842 3889
imp 3890 89
all 3891
imp 3892 89
+ 3889 1
= 3894 5
imp 3895 89
all 3896
imp 3897 89
imp 3898 3857
imp 3893 3899
+ 568 561
spec 3874 3901 3876
spec 3900 572 3902
+ 3623 561
+ 3904 1
= 3905 3879
imp 3906 89
all 3907
imp 3908 89
= 3824 3904
imp 3910 89
all 3911
imp 3912 89
+ 3839 563
= 3842 3914
imp 3915 89
all 3916
imp 3917 89
+ 3914 1
= 3919 5
imp 3920 89
all 3921
imp 3922 89
imp 3923 3857
imp 3918 3924
+ 568 283
spec 3874 3926 3876
spec 3925 3901 3927
= 3875 3926
= 3823 1
imp 3930 3857
spec 110 3875 861
spec 3931 3926 3932
= 1 3904
addS 568 112
law 3935
refl 3926
law 3937
subst 3934 3926 3875 3936 3938
mp 3929 3933 3939
mp 3913 3928 3940
+ 3623 1
= 3942 3623
imp 3943 89
all 3944
imp 3945 89
+ 3839 1
= 3947 3839
imp 3948 89
all 3949
imp 3950 89
= 1407 5
imp 3952 89
all 3953
imp 3954 89
+ 3839 5
= 3919 3956
imp 3957 89
all 3958
imp 3959 89
imp 3955 3960
imp 3951 3961
+ 3860 1
= 3963 3860
imp 3964 89
all 3965
imp 3966 89
+ 3860 17
+ 3968 1
+ 3860 5
= 3969 3970
imp 3971 89
all 3972
imp 3973 89
imp 108 3974
imp 3967 3975
all 3976
* 1527 364
+ 3978 1
= 3979 112
imp 3980 89
all 3981
imp 3982 89
+ 3978 17
+ 3984 1
= 3985 135
imp 3986 89
all 3987
imp 3988 89
imp 108 3989
imp 3983 3990
all 3991
all 3992
spec 144 568 861
spec 3993 568 3994
spec 3977 283 3995
spec 3962 561 3996
spec 92 568 861
mp 3946 3997 3998
mp 567 3999 861
mp 3909 3941 4000
mp 3888 3903 4001
+ 2127 1
= 4003 3644
imp 4004 89
all 4005
imp 4006 89
= 3880 2127
imp 4008 89
all 4009
imp 4010 89
= 3894 3843
imp 4012 89
all 4013
imp 4014 89
+ 3843 1
= 4016 5
imp 4017 89
all 4018
imp 4019 89
imp 4020 3898
imp 4015 4021
+ 3860 1450
+ 4023 1
= 4024 17
imp 4025 89
all 4026
imp 4027 89
= 4024 5
imp 4029 89
all 4030
imp 4031 89
imp 108 4032
imp 4028 4033
all 4034
spec 125 3901 861
spec 4035 571 4036
spec 4022 572 4037
* 563 168
+ 4039 1
= 4040 2127
imp 4041 89
all 4042
imp 4043 89
= 3880 4039
imp 4045 89
all 4046
imp 4047 89
* 1355 283
= 3894 4049
imp 4050 89
all 4051
imp 4052 89
+ 4049 1
= 4054 5
imp 4055 89
all 4056
imp 4057 89
imp 4058 3898
imp 4053 4059
* 561 6
spec 4035 4061 4036
spec 4060 571 4062
= 3901 4061
= 3879 1
imp 4065 3898
spec 110 3901 861
spec 4066 4061 4067
= 1 4039
mulS 561 5
law 4070
refl 4061
law 4072
subst 4069 4061 3901 4071 4073
mp 4064 4068 4074
mp 4048 4063 4075
= 1407 563
imp 4077 89
all 4078
imp 4079 89
= 1412 1355
imp 4081 89
all 4082
imp 4083 89
= 4054 2287
imp 4085 89
all 4086
imp 4087 89
imp 2756 4088
imp 4084 4089
= 1492 1450
imp 4091 89
all 4092
imp 4093 89
* 1450 17
+ 4095 1
= 4096 2500
imp 4097 89
all 4098
imp 4099 89
imp 108 4100
imp 4094 4101
all 4102
+ 1527 1
= 4104 112
imp 4105 89
all 4106
imp 4107 89
* 1527 17
+ 4109 1
= 4110 148
imp 4111 89
all 4112
imp 4113 89
imp 108 4114
imp 4108 4115
all 4116
all 4117
spec 157 561 861
spec 4118 561 4119
spec 4103 6 4120
spec 4090 1 4121
spec 92 561 861
mp 4080 4122 4123
mp 186 4124 861
mp 4044 4076 4125
mp 4011 4038 4126
= 572 572
spec 4005 17 861
mp 4128 4129 3762
intro 4130
mp 4007 4127 4131
mp 3884 4002 4132
mp 3838 3878 4133
= 572 569
= 3644 1
imp 4136 3853
spec 110 572 861
spec 4137 569 4138
= 1 3624
refl 569
law 4141
subst 4140 569 364 861 4142
subst 4136 364 569 4143 861
mp 4135 4139 4144
mp 3834 4134 4145
mp 3828 3829 4146
intro 4147
imp 204 89
spec 559 1 861
spec 558 5 4150
mp 4149 4151 861
mp 186 4148 4152
intro 4153
dne 4154
intro 4155
intro 4156
intro 4157
gen 4158
gen 4159
gen 4160
gen 4161
gen 4162
gen 4163
mp 582 3822 4164
intro 4165
imp 3631 89
spec 210 1 861
spec 209 5 4168
imp 272 264
spec 206 5 861
spec 4170 1 4171
mp 200 4172 861
mp 204 4169 4173
imp 902 121
spec 110 5 861
spec 4175 1 4176
subst 3631 1 5 861 3755
mp 104 4177 4178
mp 108 861 4179
intro 4180
mp 4167 4174 4181
intro 4182
gen 4183
gen 4184
mp 560 4166 4185
intro 4186
+ 5 317
= 4188 127
spec 2998 317 861
* 5 428
+ 17 4191
= 4192 1
= 25 42
spec 15 5 861
spec 4194 317 4195
subst 4193 318 127 3582 4196
mp 4189 4190 4197
intro 4198
mp 3000 861 4199
intro 4200
gen 4201
mp 321 3574 4202
intro 4203
dne 4204
intro 4205
gen 4206
gen 4207
gen 4208
gen 4209
mp 557 4187 4210
intro 4211
* 6 364
s 4213
* 4214 1
* 888 17
s 4216
= 4215 4217
imp 4218 89
all 4219
imp 4220 89
imp 953 4221
all 4222
imp 4223 89
all 4224
imp 204 368
imp 229 4226
all 4227
* 6 512
s 4229
* 4230 1
* 748 17
s 4232
= 4231 4233
imp 4234 89
all 4235
imp 4236 89
imp 423 4237
all 4238
imp 4239 89
all 4240
imp 4241 89
imp 4228 4242
imp 359 4243
spec 442 17 861
spec 4244 5 4245
mp 493 4246 861
mp 500 4247 861
+ 893 112
= 5 4249
imp 4250 89
all 4251
imp 4252 89
imp 4253 89
imp 3453 4254
imp 4255 89
imp 699 2437
imp 683 4257
all 4258
all 4259
imp 4260 89
imp 4256 4261
imp 4262 89
imp 4263 89
all 4264
imp 4265 89
s 3576
* 427 364
+ 4268 17
* 4267 4269
+ 364 4270
= 4271 462
imp 4272 89
all 4273
imp 4274 89
imp 4275 89
imp 460 4276
imp 4277 89
* 921 112
s 4279
* 920 519
+ 4281 127
* 4280 4282
+ 519 4283
= 4284 521
imp 4285 89
all 4286
imp 4287 89
imp 4288 89
imp 518 4289
imp 4290 89
imp 528 4291
imp 511 4292
all 4293
all 4294
imp 4295 89
imp 4278 4296
imp 4297 89
s 308
* 302 127
+ 4300 5
* 4299 4301
+ 127 4302
spec 4264 4303 861
= 25 427
imp 4305 89
all 4306
imp 4307 89
imp 121 3163
spec 175 5 861
spec 4309 302 4310
= 128 427
imp 4312 89
all 4313
imp 4314 89
= 25 127
imp 4316 89
all 4317
imp 4318 89
= 113 364
imp 4320 89
all 4321
imp 4322 89
imp 2184 121
imp 4323 4324
= 128 17
imp 4326 89
all 4327
imp 4328 89
imp 108 635
imp 4329 4330
all 4331
spec 125 5 861
spec 4332 112 4333
spec 4325 302 4334
mp 4319 4335 861
+ 732 1
= 4337 427
imp 4338 89
all 4339
imp 4340 89
= 128 732
imp 4342 89
all 4343
imp 4344 89
* 51 364
= 2180 4346
imp 4347 89
all 4348
imp 4349 89
+ 4346 1
= 4351 5
imp 4352 89
all 4353
imp 4354 89
imp 4355 2184
imp 4350 4356
= 1973 17
imp 4358 89
all 4359
imp 4360 89
imp 108 2195
imp 4361 4362
all 4363
spec 125 112 861
spec 4364 798 4365
spec 4357 302 4366
= 112 798
imp 3261 2184
spec 110 112 861
spec 4369 798 4370
= 1 732
spec 56 112 861
refl 798
law 4374
subst 4372 798 112 4373 4375
mp 4368 4371 4376
mp 4345 4367 4377
= 128 127
imp 4379 89
all 4380
imp 4381 89
= 216 283
imp 4383 89
all 4384
imp 4385 89
= 216 561
imp 4387 89
all 4388
imp 4389 89
= 4351 568
imp 4391 89
all 4392
imp 4393 89
imp 2184 4394
imp 4390 4395
= 216 563
imp 4397 89
all 4398
imp 4399 89
+ 1781 1
= 4401 2127
imp 4402 89
all 4403
imp 4404 89
imp 108 4405
imp 4400 4406
all 4407
= 4401 148
imp 4409 89
all 4410
imp 4411 89
imp 108 4412
imp 493 4413
all 4414
all 4415
spec 157 51 861
spec 4416 168 4417
spec 4408 112 4418
spec 4396 112 4419
spec 220 17 861
mp 4386 4420 4421
spec 92 112 861
mp 4382 4422 4423
mp 4341 4378 4424
mp 4315 4336 4425
mp 4308 4311 4426
mp 460 861 4427
* 1 4301
+ 4429 127
* 4430 303
+ 4431 5
= 4303 4432
spec 4273 4430 861
s 470
* 4435 4269
+ 364 4436
* 1 4269
+ 4438 364
* 4439 428
+ 4440 17
= 4437 4441
s 3454
* 887 512
+ 4444 5
* 4443 4445
+ 512 4446
* 1 4445
+ 4448 512
* 4449 888
+ 4450 5
= 4447 4451
all 4452
s 3473
* 920 17
+ 4455 5
* 4454 4456
+ 17 4457
* 1 4456
+ 4459 17
* 4460 921
+ 4461 5
= 4458 4462
all 4463
all 4464
spec 455 302 861
spec 4465 127 4466
spec 4453 5 4467
spec 4442 1 4468
mp 4433 4434 4469
intro 4470
mp 4275 4428 4471
intro 4472
mp 4278 861 4473
= 3516 4283
imp 4475 89
all 4476
imp 4477 89
= 690 2922
imp 4479 89
all 4480
imp 4481 89
imp 4482 89
imp 2921 4483
imp 4484 89
* 784 1
= 4486 5
imp 4487 89
all 4488
imp 4489 89
+ 690 5
= 4491 2922
imp 4492 89
all 4493
imp 4494 89
imp 4495 89
imp 2921 4496
imp 4497 89
imp 4490 4498
imp 4485 4499
+ 4444 112
* 4217 4501
* 561 690
s 4503
= 169 4504
imp 4505 89
all 4506
imp 4507 89
* 1 4504
+ 4509 17
= 766 4510
imp 4511 89
all 4512
imp 4513 89
imp 4514 89
imp 4508 4515
imp 4516 89
* 4504 1
= 4518 5
imp 4519 89
all 4520
imp 4521 89
+ 766 5
= 4523 4510
imp 4524 89
all 4525
imp 4526 89
imp 4527 89
imp 4508 4528
imp 4529 89
imp 4522 4530
imp 4517 4531
all 4532
* 768 1
= 4534 5
imp 4535 89
all 4536
imp 4537 89
+ 773 5
= 4539 775
imp 4540 89
all 4541
imp 4542 89
imp 4543 89
imp 772 4544
imp 4545 89
imp 4538 4546
imp 782 4547
all 4548
all 4549
+ 809 5
= 4551 462
imp 4552 89
all 4553
imp 4554 89
imp 4555 89
imp 460 4556
imp 4557 89
imp 474 4558
imp 1096 4559
all 4560
all 4561
all 4562
spec 488 512 861
spec 4563 364 4564
spec 4550 5 4565
spec 4533 1 4566
spec 4500 4502 4567
mp 528 4568 861
= 3516 4280
imp 4570 89
all 4571
imp 4572 89
* 1355 519
s 4574
* 4575 127
s 4576
= 4486 4577
imp 4578 89
all 4579
imp 4580 89
* 4577 5
= 4486 4582
imp 4583 89
all 4584
imp 4585 89
imp 4581 4586
= 4518 17
imp 4588 89
all 4589
imp 4590 89
= 4518 69
imp 4592 89
all 4593
imp 4594 89
imp 4591 4595
all 4596
spec 249 4214 861
spec 4597 4217 4598
spec 4587 4501 4599
= 7 512
imp 4601 89
all 4602
imp 4603 89
* 6 519
s 4605
* 4606 1
= 4607 4577
imp 4608 89
all 4609
imp 4610 89
imp 4604 4611
spec 4612 5 861
mp 511 4613 861
mp 4573 4600 4614
mp 4478 4569 4615
intro 4616
intro 4617
gen 4618
gen 4619
mp 4295 4474 4620
intro 4621
mp 4298 4304 4622
intro 4623
mp 4266 861 4624
intro 4625
gen 4626
mp 4225 4248 4627
intro 4628
dne 4629
intro 4630
intro 4631
intro 4632
gen 4633
gen 4634
gen 4635
gen 4636
mp 552 4212 4637
intro 4638
mp 460 861 861
intro 4640
intro 4641
mp 468 861 4642
intro 4643
dne 4644
mp 460 861 4645
mp 466 861 861
intro 4647
intro 4648
mp 468 861 4649
intro 4650
dne 4651
+ 512 17
= 4653 4249
imp 4654 89
all 4655
imp 4656 89
= 3454 17
imp 4658 89
all 4659
+ 519 112
+ 926 127
= 4661 4662
imp 4663 89
all 4664
imp 4665 89
* 8 888
+ 4667 112
= 4653 4668
spec 4664 8 861
* 18 921
+ 4671 127
= 2491 4672
* 5 888
+ 4674 112
= 1 519
refl 512
law 4677
subst 4676 512 4675 861 4678
* 17 921
+ 4680 127
+ 4681 1
= 4682 4672
* 921 5
= 1 4684
refl 3454
law 4686
subst 4685 3454 17 861 4687
subst 1912 17 3454 4688 2021
+ 4681 4684
= 4690 1
* 127 364
* 1 4692
* 1 364
* 5 4692
* 5 364
+ 4696 112
+ 4695 4697
+ 5 4698
+ 4694 4699
+ 4693 4700
+ 1 4701
= 1 4672
= 4672 1
+ 4695 4696
+ 5 4705
+ 4694 4706
+ 4693 4707
+ 1 4708
+ 4709 112
* 364 512
* 5 4711
* 5 512
* 17 4711
* 17 512
+ 4714 4715
+ 17 4716
+ 4713 4717
+ 4712 4718
+ 5 4719
+ 4720 127
= 4721 1
+ 4708 112
+ 1 4723
+ 4719 127
+ 5 4725
= 4726 8
= 4725 1
+ 4707 112
+ 4693 4729
+ 4718 127
+ 4712 4731
+ 4712 1
= 4732 4733
= 4731 1
+ 4706 112
+ 4694 4736
+ 4717 127
+ 4713 4738
+ 4713 1
= 4739 4740
= 4738 1
+ 4705 112
+ 5 4743
+ 4716 127
+ 17 4745
= 4746 25
+ 4716 1
+ 4715 1
+ 4714 4749
= 4748 4750
* 512 519
* 112 4752
+ 4753 5
+ 4754 1
+ 4753 8
= 4755 4756
all 4757
spec 23 4695 861
spec 4758 4696 4759
spec 4751 112 4760
refl 4744
law 4762
subst 4747 4743 4698 4761 4763
+ 4717 1
+ 17 4748
= 4765 4766
+ 112 8
= 159 4768
all 4769
spec 23 5 861
spec 4770 4705 4771
spec 4767 112 4772
subst 4742 4744 4699 4764 4773
refl 4737
law 4775
subst 4741 4736 4699 4774 4776
+ 4718 1
+ 4713 4765
= 4778 4779
* 17 519
+ 4781 5
+ 4782 1
+ 4781 8
= 4783 4784
all 4785
spec 23 4694 861
spec 4786 4706 4787
spec 4780 112 4788
subst 4735 4737 4700 4777 4789
refl 4730
law 4791
subst 4734 4729 4700 4790 4792
+ 4719 1
+ 4712 4778
= 4794 4795
* 17 4752
+ 4797 5
+ 4798 1
+ 4797 8
= 4799 4800
all 4801
spec 23 4693 861
spec 4802 4707 4803
spec 4796 112 4804
subst 4728 4730 4701 4793 4805
refl 4724
law 4807
subst 4727 4723 4701 4806 4808
+ 4720 1
+ 5 4794
= 4810 4811
spec 23 1 861
spec 22 4708 4813
spec 4812 112 4814
subst 4722 4724 4702 4809 4815
= 4672 3612
= 4671 1
+ 4692 364
+ 51 4819
* 13 4820
+ 4711 512
+ 51 4822
* 819 4823
= 4824 1
+ 4693 4694
+ 1 4826
+ 4827 4706
+ 4712 4713
+ 5 4829
+ 4830 4717
= 4831 1
+ 4826 4706
+ 1 4833
+ 4829 4717
+ 5 4835
= 4836 8
+ 4829 1
+ 4712 4740
= 4838 4839
spec 4802 4694 4803
spec 4840 4706 4841
refl 4834
law 4843
subst 4837 4833 4708 4842 4844
+ 4830 1
+ 5 4838
= 4846 4847
spec 22 4826 4813
spec 4848 4706 4849
subst 4832 4834 4709 4845 4850
* 1 4820
* 5 4820
+ 4852 4853
* 5 4823
* 17 4823
+ 4855 4856
= 4857 1
+ 4827 4853
+ 4830 4856
= 4860 4846
= 4856 1
* 5 51
* 5 4819
+ 4863 4864
* 17 51
* 17 4822
+ 4866 4867
= 4868 1
+ 5 4864
+ 17 4867
= 4871 25
+ 4711 1
* 17 4873
+ 4714 70
= 4874 4875
* 112 8
+ 148 238
= 4877 4878
all 4879
spec 74 5 861
spec 4880 4692 4881
spec 4876 364 4882
refl 4870
law 4884
subst 4872 4864 4705 4883 4885
+ 1 4867
= 4868 4887
spec 53 5 861
refl 4865
law 4890
subst 4888 4863 5 4889 4891
subst 4869 4870 4706 4886 4892
* 17 216
+ 4866 70
= 4894 4895
spec 4880 51 4881
spec 4896 4819 4897
subst 4862 4865 4706 4893 4898
refl 4859
law 4900
subst 4861 4853 4706 4899 4901
+ 1 4856
= 4857 4903
= 4855 1
* 1 4819
+ 52 4906
* 5 4822
+ 4863 4908
= 4909 1
+ 1 4906
+ 5 4908
= 4912 8
* 5 4873
+ 4712 59
= 4914 4915
spec 74 1 861
spec 73 4692 4917
spec 4916 364 4918
refl 4911
law 4920
subst 4913 4906 4826 4919 4921
+ 1 4908
= 4909 4923
spec 53 1 861
refl 4907
law 4926
subst 4924 52 1 4925 4927
subst 4910 4911 4827 4922 4928
* 5 216
+ 4863 59
= 4930 4931
spec 73 51 4917
spec 4932 4819 4933
subst 4905 4907 4827 4929 4934
refl 4854
law 4936
subst 4904 4852 4827 4935 4937
subst 4858 4859 4828 4902 4938
* 819 1
+ 59 70
= 4940 4941
spec 80 1 861
spec 79 5 4943
spec 4942 4820 4944
subst 4825 4854 4828 4939 4945
subst 4825 4828 4709 4851 4946
* 13 888
* 819 921
= 4949 4940
= 921 1
+ 4819 51
+ 4822 51
= 4953 1
+ 51 364
+ 4692 4955
+ 4711 216
+ 51 4873
= 4957 4958
+ 4752 8
+ 4752 1
+ 5 4961
= 4960 4962
all 4963
spec 34 4692 861
spec 4964 51 4965
spec 4959 364 4966
+ 364 51
+ 4692 4968
+ 512 51
+ 4711 4970
= 4971 4873
+ 1 512
= 1973 4973
spec 15 364 861
spec 4974 51 4975
refl 4969
law 4977
subst 4972 4968 4955 4976 4978
+ 4822 1
+ 4711 1973
= 4980 4981
+ 4752 5
+ 4983 1
= 4984 4960
all 4985
spec 23 4692 861
spec 4986 364 4987
spec 4982 51 4988
subst 4954 4969 4956 4979 4989
subst 4954 4956 4820 4967 4990
s 4819
= 1 4953
+ 4819 0
s 4994
+ 4822 0
s 4996
= 4997 193
add0 4819
law 4999
refl 4995
law 5001
subst 4998 4994 4819 5000 5002
addS 4819 0
law 5004
subst 4954 4995 4992 5003 5005
refl 4952
law 5007
subst 4993 4952 4992 5006 5008
= 921 193
= 920 1
+ 51 127
* 5012 364
* 4955 512
= 5014 1
+ 364 4692
spec 4974 4692 4975
+ 4346 4692
+ 717 4711
+ 1 4711
= 5019 5020
spec 56 364 861
refl 5018
law 5023
subst 5021 4346 364 5022 5024
* 4955 1
* 364 1
+ 55 5027
= 5026 5028
+ 51 5
* 5030 1
+ 55 59
= 5031 5032
all 5033
spec 80 51 861
spec 5034 127 5035
spec 5029 364 5036
subst 5015 5018 5016 5025 5037
subst 5015 5016 4819 5017 5038
* 1 512
= 920 5040
= 563 1
+ 127 51
= 2180 3615
spec 15 127 861
spec 5044 51 5045
= 1 4968
= 4968 1
+ 127 0
s 5049
+ 364 0
s 5051
= 5052 193
add0 127
law 5054
refl 5050
law 5056
subst 5053 5049 127 5055 5057
addS 127 0
law 5059
subst 5048 5050 561 5058 5060
refl 5043
law 5062
subst 5047 5043 561 5061 5063
subst 5042 5043 5012 5046 5064
refl 887
law 5066
subst 5041 561 5012 5065 5067
subst 5011 5013 4819 5039 5068
refl 888
law 5070
subst 5010 887 4819 5069 5071
subst 4951 4992 4952 5009 5072
subst 4951 4952 4820 4991 5073
refl 4948
law 5075
subst 4950 888 4820 5074 5076
= 4671 926
spec 4194 1 4195
refl 4667
law 5080
subst 5078 8 13 5079 5081
subst 4818 4948 4821 5077 5082
subst 4818 4821 4709 4947 5083
refl 4668
law 5085
subst 4817 4667 4709 5084 5086
subst 4704 4710 4702 4816 5087
subst 4703 4668 4702 5088 5086
+ 4699 4827
+ 4715 127
+ 4714 5091
+ 17 5092
+ 5093 4830
= 5094 1
+ 4694 4698
+ 4693 5096
+ 1 5097
+ 5 5098
+ 4713 5092
+ 4712 5100
+ 5 5101
+ 17 5102
= 5103 1
+ 5 5097
+ 1 5105
+ 17 5101
+ 5 5107
= 5108 8
= 5107 1
+ 5 5096
+ 4693 5111
+ 17 5100
+ 4712 5113
= 5114 4733
+ 17 4740
+ 4713 25
= 5116 5117
+ 5 113
= 4768 5119
all 5120
spec 34 5 861
spec 5121 4694 5122
spec 5118 4698 5123
refl 5112
law 5125
subst 5115 5111 4700 5124 5126
+ 17 4733
+ 4712 25
= 5128 5129
spec 5121 4693 5122
spec 5130 5096 5131
subst 5110 5112 4701 5127 5132
refl 5106
law 5134
subst 5109 5105 4701 5133 5135
spec 5121 1 5122
spec 32 5097 5137
subst 5104 5106 4702 5136 5138
+ 4698 4827
+ 5 5140
+ 5092 4830
+ 17 5142
= 5143 25
= 5142 1
+ 4694 4697
+ 4693 5146
+ 1 5147
+ 4695 5148
+ 4713 5091
+ 4712 5150
+ 5 5151
+ 4714 5152
= 5153 1
+ 4695 5147
+ 1 5155
+ 4714 5151
+ 5 5157
= 5158 8
= 5157 1
+ 4695 5146
+ 4693 5161
+ 4714 5150
+ 4712 5163
= 5164 4733
+ 4714 4740
+ 4714 1
+ 4713 5167
= 5166 5168
+ 4753 1
+ 5 5170
= 4756 5171
all 5172
spec 34 4695 861
spec 5173 4694 5174
spec 5169 4697 5175
refl 5162
law 5177
subst 5165 5161 5096 5176 5178
+ 4714 4733
+ 4712 5167
= 5180 5181
spec 5173 4693 5174
spec 5182 5146 5183
subst 5160 5162 5097 5179 5184
refl 5156
law 5186
subst 5159 5155 5097 5185 5187
+ 4714 8
+ 5 5167
= 5189 5190
spec 5173 1 5174
spec 5191 5147 5192
subst 5154 5156 5098 5188 5193
+ 4697 4827
+ 4695 5195
+ 5091 4830
+ 4714 5197
= 5198 5167
= 5197 1
+ 4694 112
+ 4693 5201
+ 1 5202
+ 4696 5203
+ 4713 127
+ 4712 5205
+ 5 5206
+ 4715 5207
= 5208 1
+ 4696 5202
+ 1 5210
+ 4715 5206
+ 5 5212
= 5213 8
= 5212 1
+ 4696 5201
+ 4693 5216
+ 4715 5205
+ 4712 5218
= 5219 4733
+ 4715 4740
+ 4713 4749
= 5221 5222
* 112 519
+ 5224 8
+ 5224 1
+ 5 5226
= 5225 5227
all 5228
spec 34 4696 861
spec 5229 4694 5230
spec 5223 112 5231
refl 5217
law 5233
subst 5220 5216 5146 5232 5234
+ 4715 4733
+ 4712 4749
= 5236 5237
spec 5229 4693 5230
spec 5238 5201 5239
subst 5215 5217 5147 5235 5240
refl 5211
law 5242
subst 5214 5210 5147 5241 5243
+ 4715 8
+ 5 4749
= 5245 5246
spec 5229 1 5230
spec 5247 5202 5248
subst 5209 5211 5148 5244 5249
+ 112 4827
+ 4696 5251
+ 127 4830
+ 4715 5253
= 5254 4749
= 5253 1
+ 112 4826
+ 1 5257
+ 127 4829
+ 5 5259
= 5260 8
= 5259 1
+ 112 4694
+ 4693 5263
+ 127 4713
+ 4712 5265
= 5266 4733
= 128 3612
spec 15 112 861
spec 5268 4694 5269
refl 5264
law 5271
subst 5267 5263 5201 5270 5272
+ 127 4733
+ 4712 128
= 5274 5275
+ 364 8
+ 5 2180
= 5277 5278
all 5279
spec 34 112 861
spec 5280 4693 5281
spec 5276 4694 5282
subst 5262 5264 5202 5273 5283
refl 5258
law 5285
subst 5261 5257 5202 5284 5286
+ 127 8
+ 5 128
= 5288 5289
spec 5280 1 5281
spec 5290 4826 5291
subst 5256 5258 5203 5287 5292
refl 5252
law 5294
subst 5255 5251 5203 5293 5295
+ 5091 1
+ 4715 128
= 5297 5298
+ 5224 5
+ 5300 1
= 5301 5225
all 5302
spec 23 4696 861
spec 5303 112 5304
spec 5299 4827 5305
subst 5200 5252 5204 5296 5306
subst 5200 5204 5148 5250 5307
refl 5196
law 5309
subst 5199 5195 5148 5308 5310
+ 5092 1
+ 4714 5297
= 5312 5313
spec 4758 4697 4759
spec 5314 4827 5315
subst 5145 5196 5149 5311 5316
subst 5145 5149 5098 5194 5317
refl 5141
law 5319
subst 5144 5140 5098 5318 5320
+ 5093 1
+ 17 5312
= 5322 5323
spec 4770 4698 4771
spec 5324 4827 5325
subst 5095 5141 5099 5321 5326
subst 5095 5099 4702 5139 5327
+ 4699 3454
+ 5093 4684
= 5330 5322
= 4684 1
* 4820 1
* 4823 5
= 5334 1
* 4819 1
+ 55 5336
* 4822 5
+ 2025 5338
= 5339 1
+ 1 5336
+ 5 5338
= 5342 8
= 5338 1
* 4692 1
+ 5345 5027
* 4711 5
* 512 5
+ 5347 5348
= 5349 1
+ 4693 5027
+ 4712 5348
= 5352 4733
* 512 1
= 5354 5040
spec 66 364 861
spec 5355 1 5356
refl 5351
law 5358
subst 5353 5027 4694 5357 5359
+ 1 5348
= 5349 5361
= 5347 1
* 127 4694
* 364 4713
= 5365 1
* 1 127
* 5367 364
* 4696 1
* 5 5027
= 5369 5370
spec 86 1 861
spec 85 127 5372
spec 5371 364 5373
* 127 1
* 5375 364
* 364 5
* 5377 512
= 5378 5040
= 5027 4694
spec 66 127 861
spec 5380 1 5381
refl 5376
law 5383
subst 5379 5375 5367 5382 5384
= 1 5378
* 5377 1
* 364 59
= 5387 5388
* 5348 1
* 512 59
= 5390 5391
all 5392
spec 86 127 861
spec 5393 1 5394
spec 5389 364 5395
subst 5386 5376 5364 5396 5384
subst 5366 5376 5368 5385 5397
subst 5366 5368 4693 5374 5398
* 127 5027
* 364 5348
= 5401 5027
refl 5400
law 5403
subst 5402 5027 4694 5357 5404
* 4711 1
* 364 5354
= 5406 5407
spec 5393 364 5394
spec 5408 1 5409
subst 5363 5400 5364 5405 5410
subst 5363 5364 4693 5399 5411
refl 5346
law 5413
subst 5362 5345 4693 5412 5414
subst 5350 5351 4826 5360 5415
* 4822 1
+ 5406 5354
= 5417 5418
* 4983 1
* 4752 1
+ 5421 59
= 5420 5422
all 5423
spec 80 4692 861
spec 5424 364 5425
spec 5419 1 5426
subst 5344 5346 4826 5416 5427
refl 5341
law 5429
subst 5343 5336 4826 5428 5430
+ 1 5338
= 5339 5432
spec 56 1 861
refl 5337
law 5435
subst 5433 55 1 5434 5436
subst 5340 5341 4827 5431 5437
* 4823 1
+ 55 5417
= 5439 5440
spec 5034 4819 5035
spec 5441 1 5442
subst 5335 5337 4827 5438 5443
= 4684 64
subst 5445 888 4820 5074 4687
subst 5332 5333 4827 5444 5446
refl 5329
law 5448
subst 5331 3454 4827 5447 5449
+ 1 4684
= 4690 5451
= 4681 1
= 4681 3612
= 4680 1
= 4680 70
refl 4674
law 5457
subst 5456 888 4820 5074 5458
subst 5455 4853 4706 4899 5459
refl 4675
law 5461
subst 5454 4674 4706 5460 5462
subst 5453 4736 4699 4774 5463
+ 4675 3454
refl 5465
law 5466
subst 5452 4675 4699 5464 5467
subst 4691 5329 5090 5450 5468
subst 4691 5090 4702 5328 5469
subst 4691 4702 4668 5089 5470
subst 4683 3454 17 4689 5471
subst 4673 4675 512 4679 5472
mp 4669 4670 5473
intro 5474
mp 4666 861 5475
intro 5476
gen 5477
mp 4660 861 5478
intro 5479
dne 5480
mp 4657 861 5481
intro 5482
gen 5483
mp 465 4652 5484
intro 5485
dne 5486
mp 479 4646 5487
intro 5488
intro 5489
intro 5490
gen 5491
gen 5492
gen 5493
gen 5494
gen 5495
mp 489 4639 5496
intro 5497
* 127 112
+ 5499 17
* 666 5500
+ 112 5501
= 5502 1
* 5 112
* 1 5504
* 17 112
* 1 5506
* 112 112
* 17 5508
* 1 5509
+ 17 5506
+ 5 5511
+ 5510 5512
+ 5507 5513
+ 5505 5514
+ 64 5515
* 5 5500
+ 5517 112
* 5518 561
+ 5519 17
= 1 5520
= 5520 1
+ 5510 5511
+ 5507 5523
+ 5505 5524
+ 64 5525
+ 5526 5
* 5 17
* 17 127
* 5 5529
* 112 127
* 5 5531
* 127 127
* 112 5533
* 5 5534
+ 112 5531
+ 5535 5536
+ 5532 5537
+ 5530 5538
+ 5528 5539
+ 5540 17
= 5541 1
+ 5525 5
+ 64 5543
+ 5539 17
+ 5528 5545
+ 5528 1
= 5546 5547
= 5545 1
+ 5524 5
+ 5505 5550
+ 5538 17
+ 5530 5552
+ 5530 1
= 5553 5554
= 5552 1
+ 5523 5
+ 5507 5557
+ 5537 17
+ 5532 5559
+ 5532 1
= 5560 5561
= 5559 1
+ 5511 5
+ 5510 5564
+ 5536 17
+ 5535 5566
+ 5535 1
= 5567 5568
= 5566 1
+ 5 5506
+ 17 5571
+ 112 25
+ 17 113
= 5573 5574
all 5290
spec 34 17 861
spec 5576 5 5577
spec 5575 5506 5578
+ 5506 5
+ 17 5580
+ 5531 17
+ 112 5582
= 5583 113
+ 5531 1
+ 1 5531
= 5585 5586
spec 15 5506 861
spec 5587 5 5588
refl 5581
law 5590
subst 5584 5580 5571 5589 5591
+ 5536 1
+ 112 5585
= 5593 5594
+ 2274 1
= 5596 5288
all 5597
spec 23 17 861
spec 5598 5506 5599
spec 5595 5 5600
subst 5570 5581 5572 5592 5601
subst 5570 5572 5512 5579 5602
refl 5565
law 5604
subst 5569 5564 5512 5603 5605
+ 5537 1
+ 5535 5593
= 5607 5608
* 364 364
* 127 5610
* 17 5611
+ 5612 5
+ 5613 1
+ 5612 8
= 5614 5615
all 5616
spec 23 5510 861
spec 5617 5511 5618
spec 5609 5 5619
subst 5563 5565 5513 5606 5620
refl 5558
law 5622
subst 5562 5557 5513 5621 5623
+ 5538 1
+ 5532 5607
= 5625 5626
* 17 4692
+ 5628 5
+ 5629 1
+ 5628 8
= 5630 5631
all 5632
spec 23 5507 861
spec 5633 5523 5634
spec 5627 5 5635
subst 5556 5558 5514 5624 5636
refl 5551
law 5638
subst 5555 5550 5514 5637 5639
+ 5539 1
+ 5530 5625
= 5641 5642
* 112 364
* 17 5644
+ 5645 5
+ 5646 1
+ 5645 8
= 5647 5648
all 5649
spec 23 5505 861
spec 5650 5524 5651
spec 5643 5 5652
subst 5549 5551 5515 5640 5653
refl 5544
law 5655
subst 5548 5543 5515 5654 5656
+ 5540 1
+ 5528 5641
= 5658 5659
+ 5580 1
+ 5506 8
= 5661 5662
all 5663
spec 23 64 861
spec 5664 5525 5665
spec 5660 5 5666
subst 5542 5544 5516 5657 5667
= 5520 42
= 5519 1
+ 5507 17
+ 64 5671
+ 51 112
* 5672 5673
+ 5532 112
+ 5528 5675
* 5676 5012
= 5677 1
+ 64 5505
+ 5679 5524
+ 5528 5530
+ 5681 1
+ 5528 5554
= 5682 5683
spec 5664 5505 5665
spec 5684 5524 5685
* 64 5673
* 5671 5673
+ 5687 5688
* 5528 5012
* 5675 5012
+ 5690 5691
= 5692 1
+ 5679 5688
+ 5681 5691
= 5695 5682
= 5691 1
+ 5507 5510
+ 5698 5511
+ 5532 5535
+ 5700 1
+ 5532 5568
= 5701 5702
spec 5633 5510 5634
spec 5703 5511 5704
* 5507 5673
* 17 5673
+ 5706 5707
* 5532 5012
* 112 5012
+ 5709 5710
= 5711 1
+ 5698 5707
+ 5700 5710
= 5714 5701
= 5710 1
+ 4866 5506
* 112 51
+ 5718 5531
= 5719 5586
spec 53 17 861
refl 5717
law 5722
subst 5720 4866 17 5721 5723
* 112 216
+ 5718 238
= 5725 5726
* 127 8
* 127 5
+ 5729 5375
= 5728 5730
all 5731
spec 74 17 861
spec 5732 51 5733
spec 5727 112 5734
subst 5716 5717 5511 5724 5735
refl 5713
law 5737
subst 5715 5707 5511 5736 5738
+ 1 5710
= 5711 5740
= 5709 1
* 5507 51
* 5507 112
+ 5743 5744
* 5532 51
* 5532 127
+ 5746 5747
= 5748 1
+ 5507 5744
+ 5532 5747
= 5751 5561
= 5747 1
* 5506 112
* 1 5754
* 5531 127
* 5 5756
= 5757 59
* 5531 1
* 112 5375
= 5759 5760
* 5729 1
* 127 59
= 5762 5763
all 5764
spec 86 17 861
spec 5765 112 5766
spec 5761 112 5767
refl 5755
law 5769
subst 5758 5754 5509 5768 5770
* 5532 1
* 5 5759
= 5772 5773
spec 85 5506 5372
spec 5774 112 5775
subst 5753 5755 5510 5771 5776
refl 5750
law 5778
subst 5752 5744 5510 5777 5779
+ 1 5747
= 5748 5781
spec 53 5507 861
refl 5745
law 5784
subst 5782 5743 5507 5783 5785
subst 5749 5750 5698 5780 5786
* 5532 216
+ 5746 5772
= 5788 5789
* 5628 8
* 5628 5
* 5628 1
+ 5792 5793
= 5791 5794
all 5795
spec 74 5507 861
spec 5796 51 5797
spec 5790 112 5798
subst 5742 5745 5698 5787 5799
refl 5708
law 5801
subst 5741 5706 5698 5800 5802
subst 5712 5713 5699 5739 5803
* 5675 1
+ 5772 238
= 5805 5806
* 5629 1
+ 5793 59
= 5808 5809
all 5810
spec 80 5507 861
spec 5811 17 5812
spec 5807 5673 5813
subst 5697 5708 5699 5804 5814
subst 5697 5699 5524 5705 5815
refl 5694
law 5817
subst 5696 5688 5524 5816 5818
+ 1 5691
= 5692 5820
= 5690 1
* 64 51
* 64 112
+ 5823 5824
* 5528 51
* 5528 127
+ 5826 5827
= 5828 1
+ 64 5824
+ 5528 5827
= 5831 5547
* 5528 1
* 5 70
= 5833 5834
spec 85 5 5372
spec 5835 112 5836
refl 5830
law 5838
subst 5832 5824 5505 5837 5839
+ 1 5827
= 5828 5841
spec 53 64 861
refl 5825
law 5844
subst 5842 5823 64 5843 5845
subst 5829 5830 5679 5840 5846
* 5528 216
+ 5826 5833
= 5848 5849
* 5506 8
* 5506 5
* 5506 1
+ 5852 5853
= 5851 5854
all 5855
spec 74 64 861
spec 5856 51 5857
spec 5850 112 5858
subst 5822 5825 5679 5847 5859
refl 5689
law 5861
subst 5821 5687 5679 5860 5862
subst 5693 5694 5680 5819 5863
* 5676 1
+ 5833 5805
= 5865 5866
* 5580 1
+ 5853 59
= 5868 5869
all 5870
spec 80 64 861
spec 5871 5671 5872
spec 5867 5673 5873
subst 5678 5689 5680 5864 5874
subst 5678 5680 5526 5686 5875
* 5672 283
* 5676 561
= 5878 5865
= 561 1
+ 112 51
spec 5268 51 5269
= 1 5043
= 5043 1
+ 112 0
s 5885
= 5050 193
add0 112
law 5888
refl 5886
law 5890
subst 5887 5885 112 5889 5891
addS 112 0
law 5893
subst 5884 5886 283 5892 5894
refl 5881
law 5896
subst 5883 5881 283 5895 5897
subst 5880 5881 5673 5882 5898
refl 5877
law 5900
subst 5879 283 5673 5899 5901
* 1 561
= 5519 5903
= 5518 1
+ 64 5507
+ 5906 17
+ 5528 5532
+ 5908 1
+ 5528 5561
= 5909 5910
spec 5664 5507 5665
spec 5911 17 5912
= 5518 2491
= 5517 1
* 1 5571
* 5 25
+ 5528 59
= 5917 5918
spec 73 5 4917
spec 5919 5506 5920
= 5517 59
= 5500 1
= 5500 42
= 5375 5367
spec 66 112 861
spec 5925 17 5926
refl 445
law 5928
subst 5924 348 5506 5927 5929
subst 5923 5580 5571 5589 5930
refl 448
law 5932
subst 5922 445 5571 5931 5933
subst 5915 5916 5906 5921 5934
refl 449
law 5936
subst 5914 448 5906 5935 5937
subst 5905 5907 5672 5913 5938
refl 450
law 5940
subst 5904 449 5672 5939 5941
subst 5670 5877 5674 5902 5942
subst 5670 5674 5526 5876 5943
refl 451
law 5945
subst 5669 450 5526 5944 5946
subst 5522 5527 5516 5668 5947
subst 5521 451 5516 5948 5946
+ 5510 5571
+ 5507 5950
+ 5505 5951
+ 64 5952
+ 17 5953
+ 17 5531
+ 5535 5955
+ 5532 5956
+ 5530 5957
+ 5528 5958
+ 112 5959
= 5960 1
+ 17 5952
+ 64 5962
+ 112 5958
+ 5528 5964
= 5965 5547
= 5964 1
+ 17 5951
+ 5505 5968
+ 112 5957
+ 5530 5970
= 5971 5554
= 5970 1
+ 17 5950
+ 5507 5974
+ 112 5956
+ 5532 5976
= 5977 5561
= 5976 1
+ 5510 5572
+ 112 5955
+ 5535 5981
= 5982 5568
refl 5980
law 5984
subst 5983 5572 5512 5579 5985
+ 112 5568
+ 5535 113
= 5987 5988
spec 5576 5510 5577
spec 5989 5571 5990
subst 5979 5980 5513 5986 5991
refl 5975
law 5993
subst 5978 5974 5513 5992 5994
+ 112 5561
+ 5532 113
= 5996 5997
spec 5576 5507 5577
spec 5998 5950 5999
subst 5973 5975 5514 5995 6000
refl 5969
law 6002
subst 5972 5968 5514 6001 6003
+ 112 5554
+ 5530 113
= 6005 6006
spec 5576 5505 5577
spec 6007 5951 6008
subst 5967 5969 5515 6004 6009
refl 5963
law 6011
subst 5966 5962 5515 6010 6012
+ 112 5547
+ 5528 113
= 6014 6015
spec 5576 64 5577
spec 6016 5952 6017
subst 5961 5963 5516 6013 6018
= 5502 113
= 5501 1
* 1 112
+ 1 6022
+ 51 6023
* 6024 5571
* 5 127
+ 5 6026
+ 51 6027
* 6028 5955
= 6029 1
+ 5505 5698
+ 64 6031
+ 5571 6032
+ 5530 5700
+ 5528 6034
+ 5955 6035
= 6036 1
+ 5510 5506
+ 5507 6038
+ 5505 6039
+ 64 6040
+ 5 6041
+ 5535 5531
+ 5532 6043
+ 5530 6044
+ 5528 6045
+ 17 6046
= 6047 1
+ 5 6040
+ 64 6049
+ 17 6045
+ 5528 6051
= 6052 5547
= 6051 1
+ 5 6039
+ 5505 6055
+ 17 6044
+ 5530 6057
= 6058 5554
= 6057 1
+ 5 6038
+ 5507 6061
+ 17 6043
+ 5532 6063
= 6064 5561
+ 17 5568
+ 5535 25
= 6066 6067
spec 5121 5510 5122
spec 6068 5506 6069
refl 6062
law 6071
subst 6065 6061 5950 6070 6072
+ 17 5561
+ 5532 25
= 6074 6075
spec 5121 5507 5122
spec 6076 6038 6077
subst 6060 6062 5951 6073 6078
refl 6056
law 6080
subst 6059 6055 5951 6079 6081
+ 17 5554
+ 5530 25
= 6083 6084
spec 5121 5505 5122
spec 6085 6039 6086
subst 6054 6056 5952 6082 6087
refl 6050
law 6089
subst 6053 6049 5952 6088 6090
+ 17 5547
+ 5528 25
= 6092 6093
spec 5121 64 5122
spec 6094 6040 6095
subst 6048 6050 5953 6091 6096
+ 5506 6032
+ 5 6098
+ 5531 6035
+ 17 6100
= 6101 25
= 6100 1
+ 5506 6031
+ 64 6104
+ 5531 6034
+ 5528 6106
= 6107 5547
= 6106 1
+ 5506 5698
+ 5505 6110
+ 5531 5700
+ 5530 6112
= 6113 5554
= 6112 1
+ 5506 5510
+ 5507 6116
+ 5531 5535
+ 5532 6118
= 6119 5561
spec 5587 5510 5588
refl 6117
law 6122
subst 6120 6116 6038 6121 6123
+ 5531 5561
+ 5532 5585
= 6125 6126
+ 4692 8
+ 4692 1
+ 5 6129
= 6128 6130
all 6131
spec 34 5506 861
spec 6132 5507 6133
spec 6127 5510 6134
subst 6115 6117 6039 6124 6135
refl 6111
law 6137
subst 6114 6110 6039 6136 6138
+ 5531 5554
+ 5530 5585
= 6140 6141
spec 6132 5505 6133
spec 6142 5698 6143
subst 6109 6111 6040 6139 6144
refl 6105
law 6146
subst 6108 6104 6040 6145 6147
+ 5531 5547
+ 5528 5585
= 6149 6150
spec 6132 64 6133
spec 6151 6031 6152
subst 6103 6105 6041 6148 6153
refl 6099
law 6155
subst 6102 6098 6041 6154 6156
+ 5955 1
+ 17 5585
= 6158 6159
spec 4770 5506 4771
spec 6160 6032 6161
subst 6037 6099 6042 6157 6162
subst 6037 6042 5953 6097 6163
* 51 5571
* 6023 5571
+ 6165 6166
* 51 5955
* 6027 5955
+ 6168 6169
= 6170 1
+ 5571 6166
+ 5955 6169
= 6173 6158
= 6169 1
+ 5505 5510
+ 5906 6176
+ 5530 5535
+ 5908 6178
= 6179 1
+ 5507 6176
+ 64 6181
+ 5532 6178
+ 5528 6183
= 6184 5547
+ 5532 5554
+ 5530 5561
= 6186 6187
+ 5628 1
+ 5 6189
= 5631 6190
all 6191
spec 34 5507 861
spec 6192 5505 6193
spec 6188 5510 6194
refl 6182
law 6196
subst 6185 6181 6031 6195 6197
spec 5911 6176 5912
subst 6180 6182 6032 6198 6199
* 6022 5571
+ 5916 6201
* 5 5955
* 6026 5955
+ 6203 6204
= 6205 1
+ 5906 6201
+ 5908 6204
= 6208 5909
= 6204 1
* 6022 5
* 6022 5506
+ 6211 6212
* 6026 17
* 6026 5531
+ 6214 6215
= 6216 1
+ 5505 6212
+ 5530 6215
= 6219 5554
= 6215 1
* 112 5506
* 1 6222
* 127 5531
* 5 6224
= 6225 59
= 6224 1
* 348 112
* 5499 127
= 6229 5367
refl 6228
law 6231
subst 6230 348 5506 5927 6232
= 1 6229
* 5499 1
* 127 238
= 6235 6236
all 5389
spec 86 112 861
spec 6238 17 6239
spec 6237 112 6240
subst 6234 6228 6222 6241 6232
subst 6227 6228 5754 6233 6242
subst 6227 5754 5509 5768 6243
refl 6223
law 6245
subst 6226 6222 5509 6244 6246
* 6026 1
* 5 5375
= 6248 6249
spec 85 112 5372
spec 6250 5506 6251
subst 6221 6223 5510 6247 6252
refl 6218
law 6254
subst 6220 6212 5510 6253 6255
+ 1 6215
= 6216 6257
= 6214 1
* 1 148
* 5 146
= 6261 59
spec 5925 5 5926
refl 6260
law 6264
subst 6262 148 5504 6263 6265
spec 6250 5 6251
subst 6259 6260 5505 6266 6267
refl 6213
law 6269
subst 6258 6211 5505 6268 6270
subst 6217 6218 6176 6256 6271
* 6026 25
+ 6214 6248
= 6273 6274
* 17 364
* 6276 8
* 6276 5
* 6276 1
+ 6278 6279
= 6277 6280
all 6281
spec 74 6022 861
spec 6282 5 6283
spec 6275 5506 6284
subst 6210 6213 6176 6272 6285
refl 6207
law 6287
subst 6209 6201 6176 6286 6288
+ 1 6204
= 6205 6290
refl 6202
law 6292
subst 6291 5916 5906 5921 6293
subst 6206 6207 6177 6289 6294
* 6027 1
+ 59 6248
= 6296 6297
spec 79 6022 4943
spec 6298 5571 6299
subst 6175 6202 6177 6295 6300
subst 6175 6177 6032 6200 6301
refl 6172
law 6303
subst 6174 6166 6032 6302 6304
+ 1 6169
= 6170 6306
= 6168 1
* 51 5506
+ 2025 6309
* 51 5531
+ 1781 6311
= 6312 1
+ 5 6309
+ 17 6311
= 6315 25
spec 56 5506 861
refl 6314
law 6318
subst 6316 6309 5506 6317 6319
+ 1 6311
= 6312 6321
refl 6310
law 6323
subst 6322 2025 5 2026 6324
subst 6313 6314 5571 6320 6325
* 51 25
+ 1781 55
= 6327 6328
* 51 8
+ 2025 55
= 6330 6331
all 6332
spec 74 51 861
spec 6333 5 6334
spec 6329 5506 6335
subst 6308 6310 5571 6326 6336
refl 6167
law 6338
subst 6307 6165 5571 6337 6339
subst 6171 6172 6033 6305 6340
* 6028 1
+ 55 6296
= 6342 6343
spec 5034 6023 5035
spec 6344 5571 6345
subst 6030 6167 6033 6341 6346
subst 6030 6033 5953 6164 6347
* 6024 445
* 6028 5500
= 6350 6342
refl 6349
law 6352
subst 6351 445 5571 5931 6353
* 1 5500
= 5501 6355
= 666 1
+ 6023 51
+ 6027 51
= 6359 1
+ 51 6022
+ 1 6361
+ 5 216
+ 51 8
= 6363 6364
spec 34 1 861
spec 33 51 6366
spec 6365 6022 6367
+ 6022 51
+ 1 6369
+ 6026 51
+ 5 6371
= 6372 8
+ 6026 1
+ 1 6026
= 6374 6375
spec 15 6022 861
spec 6376 51 6377
refl 6370
law 6379
subst 6373 6369 6361 6378 6380
+ 6027 1
+ 5 6374
= 6382 6383
spec 22 6022 4813
spec 6384 51 6385
subst 6360 6370 6362 6381 6386
subst 6360 6362 6024 6368 6387
s 6023
= 1 6359
+ 6023 0
s 6391
+ 6027 0
s 6393
= 6394 193
add0 6023
law 6396
refl 6392
law 6398
subst 6395 6391 6023 6397 6399
addS 6023 0
law 6401
subst 6360 6392 6389 6400 6402
refl 6358
law 6404
subst 6390 6358 6389 6403 6405
= 666 193
= 568 1
* 5673 1
* 5012 5
= 6410 1
+ 55 238
+ 2025 5729
= 6413 1
+ 1 238
+ 5 5729
= 6416 8
spec 5925 1 5926
refl 6415
law 6419
subst 6417 238 6022 6418 6420
+ 1 5729
= 6413 6422
refl 6412
law 6424
subst 6423 55 1 5434 6425
subst 6414 6415 6023 6421 6426
* 5012 1
+ 55 5375
= 6428 6429
spec 5034 112 5035
spec 6430 1 6431
subst 6411 6412 6023 6427 6432
= 568 64
refl 288
law 6435
subst 6434 283 5673 5899 6436
subst 6408 6409 6023 6433 6437
refl 444
law 6439
subst 6407 288 6023 6438 6440
subst 6357 6389 6358 6406 6441
subst 6357 6358 6024 6388 6442
refl 446
law 6444
subst 6356 444 6024 6443 6445
subst 6021 6349 6025 6354 6446
subst 6021 6025 5953 6348 6447
refl 447
law 6449
subst 6020 446 5953 6448 6450
subst 5503 5954 5516 6019 6451
subst 5503 5516 451 5949 6452
gen 6453
gen 6454
gen 6455
gen 6456
mp 456 5498 6457
intro 6458
imp 423 4221
all 6460
imp 6461 89
all 6462
imp 6463 89
imp 204 6464
all 6465
spec 6465 1 861
spec 92 1 861
mp 92 6467 6468
intro 6469
imp 287 4221
all 6471
imp 6472 89
all 6473
imp 6474 89
imp 379 6475
imp 6465 6476
all 6477
= 7 0
imp 6479 89
all 6480
imp 6481 89
imp 6482 434
all 6483
imp 6484 89
all 6485
imp 6486 89
imp 97 6487
ind 6465
* 6 112
s 6490
* 6491 1
* 303 0
s 6493
= 6492 6494
imp 6495 89
all 6496
imp 6497 89
imp 6482 6498
all 6499
spec 6485 0 861
spec 181 1 861
imp 97 186
imp 2716 6503
= 665 17
imp 6505 89
all 6506
imp 6507 89
imp 108 2756
imp 6508 6509
all 6510
spec 125 193 861
spec 6511 0 6512
spec 6504 1 6513
mp 6482 6514 861
spec 97 1 861
mp 97 6515 6516
mp 180 6502 6517
intro 6518
dne 6519
intro 6520
gen 6521
mp 6500 6501 6522
intro 6523
intro 6524
mp 6488 6489 6525
spec 3413 5 3414
mp 102 6527 3416
mp 379 6528 861
mp 204 861 6529
= 7 561
imp 6531 89
all 6532
imp 6533 89
* 921 17
s 6535
= 4231 6536
imp 6537 89
all 6538
imp 6539 89
imp 6534 6540
all 6541
imp 6542 89
all 6543
imp 6544 89
* 384 5
= 6546 4443
imp 6547 89
all 6548
imp 6549 89
imp 6550 89
all 6551
= 169 112
imp 6553 89
all 6554
imp 6555 89
* 514 5
= 6557 4454
imp 6558 89
all 6559
imp 6560 89
imp 6561 89
all 6562
imp 6563 89
imp 953 6564
imp 4382 6565
imp 2867 6566
imp 2860 6567
imp 2369 2914
imp 229 6569
all 6570
* 685 5
s 4486
= 6572 6573
imp 6574 89
all 6575
imp 6576 89
imp 6577 89
all 6578
imp 6579 89
imp 379 6580
imp 3000 6581
imp 6571 6582
imp 2910 6583
all 6584
= 216 519
imp 6586 89
all 6587
imp 6588 89
= 59 690
imp 6590 89
all 6591
imp 6592 89
imp 363 6593
imp 229 6594
all 6595
* 2147 5
* 3089 1
s 6598
= 6597 6599
imp 6600 89
all 6601
imp 6602 89
imp 6603 89
all 6604
imp 6605 89
imp 379 6606
imp 375 6607
imp 6596 6608
imp 6589 6609
all 6610
all 6611
spec 400 112 861
spec 6612 17 6613
spec 6585 17 6614
spec 6568 5 6615
mp 359 6616 861
mp 371 6617 861
mp 941 6618 943
mp 6556 6619 861
= 7 563
imp 6621 89
all 6622
imp 6623 89
* 4575 17
s 6625
= 4607 6626
imp 6627 89
all 6628
imp 6629 89
imp 6624 6630
all 6631
imp 6632 89
all 6633
imp 6634 89
= 7 1355
imp 6636 89
all 6637
imp 6638 89
* 3174 1
* 3208 17
s 6641
= 6640 6642
imp 6643 89
all 6644
imp 6645 89
imp 6639 6646
all 6647
imp 6648 89
all 6649
imp 6650 89
* 127 6626
+ 6652 17
* 4575 6653
s 6654
= 4607 6655
imp 6656 89
all 6657
imp 6658 89
imp 6624 6659
all 6660
* 17 4443
+ 6662 1
spec 6649 6663 861
* 2147 1
= 6665 5
imp 6666 89
all 6667
imp 6668 89
s 4684
* 4280 6670
* 112 6670
+ 6672 5
* 921 6673
s 6674
= 1 6655
* 4575 1
s 6677
* 127 6678
+ 6679 1
* 4575 6680
s 6681
* 4577 6678
= 6682 6683
* 3208 1
s 6685
* 5 6686
+ 6687 1
* 3208 6688
s 6689
* 3208 5
s 6691
* 6692 6686
= 6690 6693
all 6694
spec 411 921 861
spec 6695 112 6696
spec 6684 5 6697
refl 6675
law 6699
subst 6676 6675 6671 6698 6700
= 1 127
imp 6702 89
* 4577 6626
= 4607 6704
imp 6705 89
all 6706
imp 6707 89
* 3208 364
s 6709
= 6665 6710
imp 6711 89
all 6712
imp 6713 89
* 6710 5
= 6665 6715
imp 6716 89
all 6717
imp 6718 89
imp 6714 6719
= 4534 17
imp 6721 89
all 6722
imp 6723 89
= 4534 69
imp 6725 89
all 6726
imp 6727 89
imp 6724 6728
all 6729
* 193 512
s 6731
spec 249 6732 861
spec 6730 4280 6733
spec 6720 6670 6734
= 7 364
imp 6736 89
all 6737
imp 6738 89
= 6640 6710
imp 6740 89
all 6741
imp 6742 89
imp 4604 6743
spec 6744 1 861
spec 209 127 4168
spec 252 1 861
spec 251 127 6747
mp 6624 6748 861
mp 2188 6746 6749
mp 6703 6750 861
mp 6739 6745 6751
mp 4611 6735 6752
mp 6708 861 6753
intro 6754
* 3208 112
s 6756
* 6710 6757
= 6640 6758
imp 6759 89
all 6760
imp 6761 89
subst 3631 1 127 861 3755
* 1355 690
s 6764
* 6765 1
= 6766 5
imp 6767 89
all 6768
imp 6769 89
* 6670 4280
= 1 6704
* 4577 1
* 1 4577
= 6773 6774
spec 66 4280 861
spec 6775 6670 6776
refl 6671
law 6778
subst 6772 6671 6771 6777 6779
* 563 519
s 6781
* 6782 1
= 6783 6626
imp 6784 89
all 6785
imp 6786 89
= 6766 6757
imp 6788 89
all 6789
imp 6790 89
* 6757 5
= 6766 6792
imp 6793 89
all 6794
imp 6795 89
imp 6791 6796
* 1450 766
s 6798
* 6799 1
= 6800 17
imp 6801 89
all 6802
imp 6803 89
= 6800 69
imp 6805 89
all 6806
imp 6807 89
imp 6804 6808
all 6809
* 561 512
s 6811
spec 249 6812 861
spec 6810 6670 6813
spec 6797 4280 6814
* 6812 17
= 6816 6670
spec 6785 17 861
mp 6817 6818 861
intro 6819
mp 6787 6815 6820
subst 6770 6771 6671 6780 6821
subst 6762 127 1 6763 6822
mp 6708 861 6823
intro 6824
mp 6703 6755 6825
intro 6826
dne 6827
subst 6669 6671 6675 6701 6828
intro 6829
gen 6830
mp 6661 6664 6831
intro 6832
mp 6651 861 6833
intro 6834
gen 6835
mp 6549 861 6836
intro 6837
dne 6838
mp 6635 861 6839
intro 6840
gen 6841
mp 6552 6620 6842
intro 6843
dne 6844
mp 6545 861 6845
intro 6846
gen 6847
mp 6463 6530 6848
intro 6849
dne 6850
intro 6851
intro 6852
gen 6853
mp 6478 6526 6854
mp 6466 6470 6855
intro 6856
intro 6857
gen 6858
gen 6859
mp 443 6459 6860
intro 6861
s 148
* 17 6863
+ 6864 5
* 112 6865
s 6866
= 6867 1
* 17 17
* 5 6869
* 1 6870
* 1 17
+ 6872 5528
+ 6871 6873
+ 51 6874
s 348
* 6876 6863
= 1 6877
= 6877 1
+ 51 5528
+ 51 6872
* 6880 6881
+ 51 5506
+ 51 5504
* 6883 6884
= 6885 1
+ 6871 5528
+ 6881 6887
* 5 5509
+ 6889 5506
+ 6884 6890
= 6891 1
+ 6872 6887
+ 51 6893
+ 5504 6890
+ 51 6895
= 6896 216
+ 6889 1
+ 5504 6898
+ 5504 1
+ 6889 6900
= 6899 6901
+ 5529 8
+ 5529 1
+ 5 6904
= 6903 6905
all 6906
spec 34 6872 861
spec 6907 6871 6908
spec 6902 5528 6909
refl 6894
law 6911
subst 6897 6893 6874 6910 6912
+ 6884 1
+ 51 6900
= 6914 6915
+ 5030 1
= 6917 6364
all 6918
spec 23 51 861
spec 6919 6872 6920
spec 6916 6887 6921
subst 6892 6894 6875 6913 6922
* 51 6881
* 5528 6881
+ 6924 6925
* 51 6884
* 5506 6884
+ 6927 6928
= 6929 1
+ 6881 6925
+ 6884 6928
= 6932 6914
= 6928 1
+ 5528 6871
+ 5506 1
+ 1 5506
= 6936 6937
spec 15 5528 861
spec 6938 6871 6939
* 5528 6872
+ 5826 6941
* 5506 51
* 5506 5504
+ 6943 6944
= 6945 1
+ 5528 6941
+ 5506 6944
= 6948 6936
= 6944 1
* 1 6869
* 5 6951
* 5 5508
* 17 6953
= 6954 1
* 64 6869
spec 5835 6869 5836
* 59 6869
* 69 5508
* 1 5508
= 6959 6960
= 70 6872
spec 66 5 861
spec 6962 1 6963
refl 6958
law 6965
subst 6961 59 64 6964 6966
= 1 6959
* 148 1
* 112 59
= 6969 6970
all 6971
spec 86 5 861
spec 6972 1 6973
spec 84 6869 6974
subst 6968 6958 6952 6975 6966
subst 6955 6958 6956 6967 6976
subst 6955 6956 6871 6957 6977
* 17 6872
* 5 6979
* 112 5504
* 17 6981
= 6982 70
= 6981 1
* 6872 17
* 5504 1
* 5 238
= 6986 6987
spec 85 17 5372
spec 6988 17 6989
* 70 17
* 148 112
= 6992 6022
= 238 6022
spec 66 17 861
spec 6994 1 6995
refl 6991
law 6997
subst 6993 70 6872 6996 6998
= 1 6992
spec 5765 1 5766
spec 6971 17 7001
subst 7000 6991 6979 7002 6998
subst 6984 6991 6985 6999 7003
subst 6984 6985 6951 6990 7004
refl 6980
law 7006
subst 6983 6979 6951 7005 7007
* 17 238
= 5853 7009
spec 6972 17 6973
spec 7010 6872 7011
subst 6950 6980 6952 7008 7012
subst 6950 6952 6871 6978 7013
refl 6947
law 7015
subst 6949 6941 6871 7014 7016
+ 1 6944
= 6945 7018
spec 53 5528 861
refl 6942
law 7021
subst 7019 5826 5528 7020 7022
subst 6946 6947 6935 7017 7023
* 5506 216
+ 6943 5853
= 7025 7026
* 5531 8
* 5531 5
+ 7029 5759
= 7028 7030
all 7031
spec 74 5528 861
spec 7032 51 7033
spec 7027 6872 7034
subst 6934 6942 6935 7024 7035
subst 6934 6935 6887 6940 7036
refl 6931
law 7038
subst 6933 6925 6887 7037 7039
+ 1 6928
= 6929 7041
= 6927 1
* 51 51
* 51 6872
+ 7044 7045
* 51 5504
+ 7044 7047
= 7048 1
+ 51 7045
+ 51 7047
= 7051 216
spec 56 6872 861
refl 7050
law 7054
subst 7052 7045 6872 7053 7055
+ 1 7047
= 7048 7057
spec 56 51 861
refl 7046
law 7060
subst 7058 7044 51 7059 7061
subst 7049 7050 6881 7056 7062
* 51 216
+ 7044 55
= 7064 7065
spec 6333 51 6334
spec 7066 6872 7067
subst 7043 7046 6881 7063 7068
refl 6926
law 7070
subst 7042 6924 6881 7069 7071
subst 6930 6931 6888 7040 7072
* 6883 1
+ 55 5853
= 7074 7075
spec 5034 5528 5035
spec 7076 6881 7077
subst 6886 6926 6888 7073 7078
subst 6886 6888 6875 6923 7079
* 6880 402
* 6883 6863
= 7082 7074
= 6863 1
+ 6872 51
+ 1 5504
= 6900 7086
spec 15 6872 861
spec 7087 51 7088
s 6872
+ 5504 51
= 1 7091
= 7091 1
+ 6872 0
s 7094
+ 5504 0
s 7096
= 7097 193
add0 6872
law 7099
refl 7095
law 7101
subst 7098 7094 6872 7100 7102
addS 6872 0
law 7104
subst 7093 7095 7090 7103 7105
refl 7085
law 7107
subst 7092 7085 7090 7106 7108
= 6863 193
refl 402
law 7111
subst 7110 70 6872 6996 7112
subst 7084 7090 7085 7109 7113
subst 7084 7085 6881 7089 7114
refl 7081
law 7116
subst 7083 402 6881 7115 7117
* 1 6863
= 6877 7119
= 6876 1
+ 5528 51
spec 6938 51 6939
s 5528
+ 5506 51
= 1 7125
= 7125 1
+ 5528 0
s 7128
+ 5506 0
s 7130
= 7131 193
add0 5528
law 7133
refl 7129
law 7135
subst 7132 7128 5528 7134 7136
addS 5528 0
law 7138
subst 7127 7129 7124 7137 7139
refl 7122
law 7141
subst 7126 7122 7124 7140 7142
= 6876 193
spec 6994 5 6995
refl 407
law 7146
subst 7144 69 5528 7145 7147
subst 7121 7124 7122 7143 7148
subst 7121 7122 6880 7123 7149
refl 408
law 7151
subst 7120 407 6880 7150 7152
subst 6879 7081 6882 7118 7153
subst 6879 6882 6875 7080 7154
subst 6878 408 6875 7155 7152
+ 6874 51
+ 5504 5506
+ 6889 7158
+ 7159 51
= 7160 1
+ 51 6873
+ 6871 7162
+ 6889 216
+ 51 6898
= 7164 7165
* 17 5534
+ 7167 8
+ 7167 1
+ 5 7169
= 7168 7170
all 7171
spec 34 6871 861
spec 7172 51 7173
spec 7166 6873 7174
+ 6873 51
+ 6871 7176
+ 7158 51
+ 6889 7178
= 7179 6898
= 7178 1
+ 6872 6880
+ 5504 216
= 7183 6915
spec 6907 51 6908
spec 7184 5528 7185
+ 6872 7122
+ 5504 7125
= 7188 6900
refl 7187
law 7190
subst 7189 7122 6880 7123 7191
+ 7158 1
+ 5504 6936
= 7193 7194
+ 5529 5
+ 7196 1
= 7197 6903
all 7198
spec 23 6872 861
spec 7199 5528 7200
spec 7195 51 7201
subst 7181 7187 7182 7192 7202
subst 7181 7182 7162 7186 7203
refl 7177
law 7205
subst 7180 7176 7162 7204 7206
+ 7159 1
+ 6889 7193
= 7208 7209
+ 7167 5
+ 7211 1
= 7212 7168
all 7213
spec 23 6871 861
spec 7214 6873 7215
spec 7210 51 7216
subst 7161 7177 7163 7207 7217
subst 7161 7163 6875 7175 7218
s 6874
= 1 7160
+ 6874 0
s 7222
+ 7159 0
s 7224
= 7225 193
add0 6874
law 7227
refl 7223
law 7229
subst 7226 7222 6874 7228 7230
addS 6874 0
law 7232
subst 7161 7223 7220 7231 7233
refl 7157
law 7235
subst 7221 7157 7220 7234 7236
= 6867 193
= 6866 1
* 1 5528
+ 7240 5
+ 1 7241
* 17 7242
* 5 5506
+ 7244 17
+ 5 7245
* 112 7246
= 7247 1
* 17 7241
+ 70 7249
* 112 7245
+ 148 7251
= 7252 1
+ 6872 7249
+ 5504 7251
= 7255 6900
= 7251 1
* 17 7240
+ 7258 69
* 112 7244
+ 7260 348
= 7261 1
+ 6871 69
+ 6889 348
= 7264 6898
refl 7263
law 7266
subst 7265 69 5528 7145 7267
+ 1 348
= 7261 7269
= 7260 1
* 17 5528
* 1 7272
* 5 6222
= 7274 59
= 6222 1
* 5528 17
spec 7010 17 7011
* 69 17
= 6228 6022
refl 7279
law 7281
subst 7280 69 5528 7145 7282
= 1 6228
* 348 1
* 112 70
= 7285 7286
spec 5765 5 5766
spec 7287 17 7288
subst 7284 7279 7272 7289 7282
subst 7276 7279 7277 7283 7290
subst 7276 7277 6870 7278 7291
refl 7273
law 7293
subst 7275 7272 6870 7292 7294
* 6872 5528
spec 6988 5528 6989
* 70 5528
* 148 5506
= 7299 5507
refl 7298
law 7301
subst 7300 70 6872 6996 7302
= 1 7299
spec 6971 5528 7001
subst 7304 7298 7258 7305 7302
subst 7271 7298 7296 7303 7306
subst 7271 7296 7273 7297 7307
subst 7271 7273 6871 7295 7308
refl 7259
law 7310
subst 7270 7258 6871 7309 7311
subst 7262 7263 6887 7268 7312
+ 7244 1
* 112 7314
+ 7260 238
= 7315 7316
spec 5732 7240 5733
spec 7317 5 7318
subst 7257 7259 6887 7313 7319
refl 7254
law 7321
subst 7256 7249 6887 7320 7322
+ 1 7251
= 7252 7324
refl 7250
law 7326
subst 7325 70 6872 6996 7327
subst 7253 7254 6893 7323 7328
spec 5732 1 5733
spec 4879 7241 7330
subst 7248 7250 6893 7329 7331
subst 7248 6893 6874 6910 7332
= 6866 238
= 6865 1
+ 7241 1
+ 7245 5
= 7337 1
+ 7240 13
+ 7244 8
+ 5 7314
= 7340 7341
* 17 5531
+ 7343 8
+ 7343 1
+ 5 7345
= 7344 7346
all 7347
spec 34 7240 861
spec 7348 1 7349
spec 7342 5 7350
+ 7240 8
+ 7244 18
= 7353 7314
refl 7352
law 7355
subst 7354 8 13 5079 7356
+ 7245 1
+ 7244 25
= 7358 7359
+ 7343 5
+ 7361 1
= 7362 7344
all 7363
spec 23 7240 861
spec 7364 5 7365
spec 7360 1 7366
subst 7338 7352 7339 7357 7367
subst 7338 7339 7242 7351 7368
= 6865 13
= 6864 1
* 5 6881
* 17 6884
= 7373 1
+ 5 7240
spec 4194 7240 4195
* 5 6872
+ 4863 7377
* 17 5504
+ 4866 7379
= 7380 1
+ 5 7377
+ 17 7379
= 7383 25
= 7379 1
* 64 17
spec 5835 17 5836
* 59 17
* 69 112
= 7389 6022
refl 7388
law 7391
subst 7390 59 64 6964 7392
= 1 7389
spec 84 17 6974
subst 7394 7388 7377 7395 7392
subst 7385 7388 7386 7393 7396
subst 7385 7386 7240 7387 7397
refl 7382
law 7399
subst 7384 7377 7240 7398 7400
+ 1 7379
= 7380 7402
refl 7378
law 7404
subst 7403 4863 5 4889 7405
subst 7381 7382 7375 7401 7406
spec 4896 6872 4897
subst 7374 7378 7375 7407 7408
subst 7374 7375 7241 7376 7409
= 6864 70
refl 403
law 7412
subst 7411 402 6881 7115 7413
subst 7371 7372 7241 7410 7414
refl 404
law 7416
subst 7370 403 7241 7415 7417
subst 7335 7336 7242 7369 7418
refl 405
law 7420
subst 7334 404 7242 7419 7421
subst 7239 7243 6874 7333 7422
refl 406
law 7424
subst 7238 405 6874 7423 7425
subst 6868 7220 7157 7237 7426
subst 6868 7157 6875 7219 7427
subst 6868 6875 408 7156 7428
gen 7429
gen 7430
gen 7431
mp 412 6862 7432
intro 7433
* 748 5
* 6812 1
s 7436
= 7435 7437
imp 7438 89
all 7439
imp 7440 89
imp 7441 89
all 7442
imp 7443 89
= 58 364
imp 7445 89
all 7446
spec 2866 193 861
spec 220 1 861
mp 220 7448 7449
= 113 127
imp 7451 89
all 7452
imp 7453 89
imp 635 186
imp 2678 7455
spec 6511 17 6512
spec 7456 112 7457
+ 193 5
= 7459 17
spec 421 5 861
+ 6 17
= 7462 1
+ 51 13
+ 168 5
= 1 7465
= 7465 1
+ 51 17
+ 7468 5
= 7469 1
+ 51 18
= 7471 216
refl 6364
law 7473
subst 7472 8 13 5079 7474
+ 7468 1
+ 51 25
= 7476 7477
spec 6919 5 6920
spec 7478 1 7479
subst 7470 6364 7464 7475 7480
= 7465 13
= 168 1
+ 5 51
spec 4194 51 4195
+ 17 51
= 1 7486
= 7486 1
+ 5 0
s 7489
+ 17 0
s 7491
= 7492 193
add0 5
law 7494
refl 7490
law 7496
subst 7493 7489 5 7495 7497
addS 5 0
law 7499
subst 7488 7490 6 7498 7500
refl 7484
law 7502
subst 7487 7484 6 7501 7503
subst 7483 7484 5030 7485 7504
refl 7
law 7506
subst 7482 6 5030 7505 7507
subst 7467 6917 7464 7481 7508
subst 7466 7 7464 7509 7507
+ 216 5
spec 6919 1 6920
spec 6918 5 7512
= 7462 42
= 6 1
+ 1 51
spec 15 1 861
spec 14 51 7517
= 1 7484
= 7484 1
+ 1 0
s 7521
= 7490 193
add0 1
law 7524
refl 7522
law 7526
subst 7523 7521 1 7525 7527
addS 1 0
law 7529
subst 7520 7522 193 7528 7530
refl 7516
law 7532
subst 7519 7516 193 7531 7533
subst 7515 7516 216 7518 7534
refl 7459
law 7536
subst 7514 193 216 7535 7537
subst 7463 7511 7464 7513 7538
subst 7463 7464 7 7510 7539
subst 7463 7 17 861 7540
mp 7460 7461 7541
intro 7542
mp 423 7458 7543
mp 7454 7544 861
mp 953 7450 7545
* 873 5
s 6783
= 7547 7548
imp 7549 89
all 7550
imp 7551 89
imp 7552 89
all 7553
imp 7554 89
* 748 1
* 747 747
* 747 7557
s 7558
= 7556 7559
imp 7560 89
all 7561
= 216 747
imp 7563 89
all 7564
imp 7565 89
spec 346 380 861
= 216 568
imp 7568 89
all 7569
imp 7570 89
imp 229 7571
imp 4390 7572
spec 236 168 861
spec 7573 364 7574
mp 4386 7575 4421
mp 2910 7576 861
mp 7566 7567 7577
* 906 5
s 6766
= 7579 7580
imp 7581 89
all 7582
imp 7583 89
imp 7584 89
all 7585
imp 7586 89
* 561 17
* 561 872
* 7588 7589
+ 7590 5
* 873 7591
= 7592 7548
imp 7593 89
all 7594
imp 7595 89
* 283 5
* 283 747
* 7597 7598
+ 7599 1
spec 7585 7600 861
* 748 7600
* 6812 7599
s 7603
= 7602 7604
spec 7594 7599 861
= 7592 1
* 748 7599
+ 7608 7556
* 873 7590
+ 7610 7547
= 7611 1
+ 7608 7559
* 872 872
* 872 7614
s 7615
+ 7610 7616
= 7617 1
* 513 7599
s 7619
+ 7608 7620
* 783 7590
s 7622
+ 7610 7623
= 7624 1
+ 748 513
* 7626 7599
s 7627
+ 873 783
* 7629 7590
s 7630
* 1 7590
s 7632
= 7631 7633
= 1 6782
= 6782 1
+ 283 168
* 7637 512
s 7638
+ 561 283
* 7640 519
s 7641
= 7642 1
+ 747 513
s 7644
= 1 7629
+ 873 1
+ 872 1
s 7648
= 7647 7649
spec 11 747 861
spec 7650 513 7651
refl 7626
law 7653
subst 7646 7626 7645 7652 7654
= 7642 193
* 7640 1
+ 571 288
= 7657 7658
+ 563 5
* 7660 1
+ 3627 59
= 7661 7662
all 7663
spec 80 283 861
spec 7664 168 7665
spec 7659 512 7666
refl 7639
law 7668
subst 7656 7638 7644 7667 7669
subst 7643 7645 7626 7655 7670
* 1 519
s 7672
= 6782 7673
+ 283 17
s 7675
= 1 7640
addS 283 17
law 7678
refl 7637
law 7680
subst 7677 7637 7676 7679 7681
= 563 193
+ 561 112
= 1 7684
refl 7675
law 7686
subst 7685 7675 127 861 7687
refl 561
law 7689
subst 7683 127 7675 7688 7690
subst 5042 7676 7637 7682 7691
refl 6812
law 7693
subst 7674 561 7637 7692 7694
subst 7636 7639 7626 7671 7695
subst 7635 6812 7626 7696 7694
refl 7628
law 7698
subst 7634 7626 6812 7697 7699
+ 7608 7619
s 7701
+ 7610 7622
s 7703
= 7704 193
= 1 7630
* 7629 1
* 873 1
* 783 1
+ 7708 7709
= 7707 7710
+ 906 5
* 7712 1
* 906 1
+ 7714 59
= 7713 7715
all 7716
spec 80 748 861
spec 7717 513 7718
spec 7711 7599 7719
refl 7627
law 7721
subst 7706 7627 7701 7720 7722
refl 7702
law 7724
subst 7705 7701 7627 7723 7725
addS 7608 7619
law 7727
subst 7625 7702 7628 7726 7728
subst 7625 7628 7604 7700 7729
+ 7610 193
= 7617 7731
= 1 7622
= 7622 1
* 168 7597
* 512 7598
* 7735 7736
* 519 7589
* 1 7738
= 7739 7615
* 283 7588
= 1 7741
= 7741 1
* 168 5
* 283 7744
* 283 17
* 561 7746
= 7747 571
refl 7745
law 7749
subst 7748 7744 512 861 7750
+ 7244 5504
+ 5528 7752
+ 5 7753
= 1 7747
= 7747 1
+ 5 5528
* 5673 7757
* 5012 5511
= 7759 1
+ 7757 7752
+ 5511 1
+ 17 6936
= 7762 7763
spec 4770 5528 4771
spec 7764 7752 7765
* 51 7757
* 112 7757
+ 7767 7768
* 51 5511
* 127 5511
+ 7770 7771
= 7772 1
+ 7757 7768
+ 5511 7771
= 7775 7762
= 7771 1
+ 5504 7244
+ 1 5529
= 6904 7779
spec 15 5504 861
spec 7780 7244 7781
* 112 5528
+ 148 7783
* 127 5506
+ 146 7785
= 7786 1
+ 5504 7783
+ 5529 7785
= 7789 6904
= 7785 1
* 5 348
* 17 5499
= 7793 70
refl 7792
law 7795
subst 7794 348 5506 5927 7796
* 5504 17
* 5529 1
* 17 5375
= 7799 7800
spec 6972 112 6973
spec 7801 17 7802
* 148 17
* 146 112
= 7805 6022
refl 7804
law 7807
subst 7806 148 5504 6263 7808
= 1 7805
* 146 1
* 127 70
= 7811 7812
spec 6238 5 6239
spec 7813 17 7814
subst 7810 7804 7783 7815 7808
subst 7791 7804 7798 7809 7816
subst 7791 7798 7792 7803 7817
subst 7791 7792 7244 7797 7818
refl 7788
law 7820
subst 7790 7783 7244 7819 7821
+ 1 7785
= 7786 7823
refl 7784
law 7825
subst 7824 148 5504 6263 7826
subst 7787 7788 7778 7822 7827
* 127 25
+ 146 5375
= 7829 7830
* 364 8
+ 5377 5027
= 7832 7833
all 7834
spec 74 112 861
spec 7835 5 7836
spec 7831 5528 7837
subst 7777 7784 7778 7828 7838
subst 7777 7778 7752 7782 7839
refl 7774
law 7841
subst 7776 7768 7752 7840 7842
+ 1 7771
= 7772 7844
= 7770 1
* 51 5528
+ 2025 7847
+ 1781 6309
= 7849 1
+ 5 7847
+ 17 6309
= 7852 25
spec 56 5528 861
refl 7851
law 7855
subst 7853 7847 5528 7854 7856
+ 1 6309
= 7849 7858
refl 7848
law 7860
subst 7859 2025 5 2026 7861
subst 7850 7851 7757 7857 7862
spec 6329 5528 6335
subst 7846 7848 7757 7863 7864
refl 7769
law 7866
subst 7845 7767 7757 7865 7867
subst 7773 7774 7761 7843 7868
spec 6430 7757 6431
subst 7760 7769 7761 7869 7870
subst 7760 7761 7754 7766 7871
* 5673 7744
* 5012 7746
= 7874 6428
= 7746 1
* 7468 5
* 5673 17
= 7878 1
+ 2025 69
+ 1781 348
= 7881 1
+ 5 69
+ 17 348
= 7884 25
refl 7883
law 7886
subst 7885 69 5528 7145 7887
= 7881 7269
refl 7880
law 7890
subst 7889 2025 5 2026 7891
subst 7882 7883 7757 7888 7892
= 6409 6412
spec 5034 17 5035
spec 7894 5 7895
subst 7879 7880 7757 7893 7896
= 7746 6872
= 283 1
spec 2492 51 2493
= 1 5881
= 5881 1
= 5886 193
add0 17
law 7904
refl 7492
law 7906
subst 7903 7491 17 7905 7907
addS 17 0
law 7909
subst 7902 7492 168 7908 7910
refl 7486
law 7912
subst 7901 7486 168 7911 7913
subst 7899 7486 7468 7900 7914
refl 7744
law 7916
subst 7898 168 7468 7915 7917
subst 7876 7877 7757 7897 7918
refl 7873
law 7920
subst 7875 7744 7757 7919 7921
* 1 7746
= 7747 7923
subst 7924 283 5673 5899 7750
subst 7756 7873 7758 7922 7925
subst 7756 7758 7754 7872 7926
subst 7755 7745 7754 7927 7750
+ 5 5504
* 7468 7929
+ 17 5529
* 5673 7931
= 7932 1
+ 5528 7244
+ 7929 7934
+ 5506 7343
+ 7931 7936
= 7937 1
+ 5504 7934
+ 5 7939
+ 5529 7936
+ 17 7941
= 7942 25
= 7941 1
+ 5528 7778
+ 5529 7343
+ 5506 7946
= 7947 6936
refl 7945
law 7949
subst 7948 7778 7752 7782 7950
+ 5529 6936
+ 5506 6904
= 7952 7953
+ 5644 8
+ 5644 1
+ 5 7956
= 7955 7957
all 7958
spec 34 5504 861
spec 7959 5528 7960
spec 7954 7244 7961
subst 7944 7945 7753 7951 7962
refl 7940
law 7964
subst 7943 7939 7753 7963 7965
+ 7931 1
+ 17 6904
= 7967 7968
spec 4770 5504 4771
spec 7969 7934 7970
subst 7938 7940 7754 7966 7971
* 51 7929
* 17 7929
+ 7973 7974
* 51 7931
* 112 7931
+ 7976 7977
= 7978 1
+ 7929 7974
+ 7931 7977
= 7981 7967
= 7977 1
+ 69 7379
* 112 5529
+ 348 7985
= 7986 1
+ 5528 7379
+ 5506 7985
= 7989 6936
= 7985 1
* 5528 112
spec 7010 112 7011
* 348 127
= 7994 5367
refl 7389
law 7996
subst 7995 69 5528 7145 7997
= 1 7994
spec 7287 112 7288
subst 7999 7389 7379 8000 7997
subst 7991 7389 7992 7998 8001
subst 7991 7992 7244 7993 8002
refl 7988
law 8004
subst 7990 7379 7244 8003 8005
+ 1 7985
= 7986 8007
refl 7984
law 8009
subst 8008 69 5528 7145 8010
subst 7987 7988 7934 8006 8011
* 112 25
+ 348 238
= 8013 8014
spec 5732 5 5733
spec 8015 5504 8016
subst 7983 7984 7934 8012 8017
refl 7980
law 8019
subst 7982 7974 7934 8018 8020
+ 1 7977
= 7978 8022
= 7976 1
+ 2025 7047
* 51 5529
+ 1781 8026
= 8027 1
+ 5 7047
+ 17 8026
= 8030 25
spec 56 5504 861
refl 8029
law 8033
subst 8031 7047 5504 8032 8034
+ 1 8026
= 8027 8036
refl 8025
law 8038
subst 8037 2025 5 2026 8039
subst 8028 8029 7929 8035 8040
spec 6329 5504 6335
subst 8024 8025 7929 8041 8042
refl 7975
law 8044
subst 8023 7973 7929 8043 8045
subst 7979 7980 7935 8021 8046
spec 7894 7929 7895
subst 7933 7975 7935 8047 8048
subst 7933 7935 7754 7972 8049
* 7468 7597
* 5673 7588
= 8052 6409
= 7588 1
* 5673 5
* 5012 17
= 8056 1
+ 2025 148
+ 1781 146
= 8059 1
+ 5 148
+ 17 146
= 8062 25
refl 8061
law 8064
subst 8063 148 5504 6263 8065
+ 1 146
= 8059 8067
refl 8058
law 8069
subst 8068 2025 5 2026 8070
subst 8060 8061 7929 8066 8071
spec 6430 5 6431
subst 8057 8058 7929 8072 8073
= 7588 6872
refl 7597
law 8076
subst 8075 283 5673 5899 8077
subst 8054 8055 7929 8074 8078
refl 8051
law 8080
subst 8053 7597 7929 8079 8081
* 1 7588
= 7741 8083
refl 7735
law 8085
subst 8084 168 7468 7915 8086
subst 7743 8051 7930 8082 8087
subst 7743 7930 7754 8050 8088
subst 7743 7754 7745 7928 8089
subst 7743 7745 747 7751 8090
subst 7742 7735 747 8091 8086
* 872 1
= 8093 7615
= 1 7738
= 7738 1
* 512 283
* 8097 747
* 519 561
* 8099 872
* 1 872
= 8100 8101
* 519 1
= 8103 7672
spec 66 512 861
spec 8104 283 8105
refl 8098
law 8107
subst 8102 8097 747 8106 8108
= 1 8100
* 8099 1
* 519 571
= 8111 8112
* 690 5
* 8114 1
* 690 59
= 8115 8116
all 8117
spec 86 512 861
spec 8118 283 8119
spec 8113 747 8120
subst 8110 8098 7736 8121 8108
subst 8096 8098 7557 8109 8122
refl 7736
law 8124
subst 8095 7736 7557 8123 8125
refl 7558
law 8127
subst 8094 7557 7736 8126 8128
subst 7740 747 7735 8092 8129
* 7588 1
* 783 8131
* 7741 8103
= 8132 8133
* 4503 59
* 690 1
* 568 8136
= 8135 8137
all 8138
* 3623 59
* 2127 70
= 8140 8141
all 8142
all 8143
spec 354 168 861
spec 8144 512 8145
spec 8139 7597 8146
spec 8134 7598 8147
subst 7734 7737 7558 8130 8148
refl 7619
law 8150
subst 7733 7619 7558 8149 8151
refl 7613
law 8153
subst 7732 7558 7619 8152 8154
subst 7618 7621 7604 7730 8155
+ 7610 1
= 7611 8157
refl 7609
law 8159
subst 8158 7556 7559 861 8160
subst 7612 7613 7604 8156 8161
+ 7590 1
* 873 8163
+ 7610 7708
= 8164 8165
* 906 8
+ 7579 7714
= 8167 8168
all 8169
spec 74 748 861
spec 8170 7599 8171
spec 8166 1 8172
subst 7607 7609 7604 8162 8173
mp 7605 7606 8174
intro 8175
mp 7596 7601 8176
intro 8177
mp 7587 861 8178
intro 8179
gen 8180
mp 7562 7578 8181
intro 8182
dne 8183
mp 7555 861 8184
intro 8185
gen 8186
mp 7447 7546 8187
intro 8188
dne 8189
mp 7444 861 8190
intro 8191
gen 8192
mp 378 861 8193
intro 8194
dne 8195
intro 8196
intro 8197
intro 8198
intro 8199
gen 8200
gen 8201
gen 8202
gen 8203
mp 401 7434 8204
intro 8205
* 5499 69
= 8207 1
* 112 83
* 112 69
* 127 8210
= 8211 1
* 112 5834
* 146 148
= 1 8214
spec 7813 70 7814
refl 350
law 8217
subst 8215 350 8213 8216 8218
= 8211 5375
= 8210 1
* 17 148
= 1 8222
= 8222 1
= 8222 70
refl 5834
law 8226
subst 8225 70 6872 6996 8227
subst 8224 7377 7240 7398 8228
subst 8223 5834 7240 8229 8227
* 17 64
= 7783 1
* 1 69
= 7792 59
refl 8233
law 8235
subst 8234 69 5528 7145 8236
* 6872 5
spec 6988 5 6989
* 70 5
= 7804 6872
refl 8240
law 8242
subst 8241 70 6872 6996 8243
= 1 7804
spec 6971 5 7001
subst 8245 8240 8231 8246 8243
subst 8232 8240 8238 8244 8247
subst 8232 8238 8233 8239 8248
subst 8232 8233 7240 8237 8249
= 8210 238
refl 83
law 8252
subst 8251 59 64 6964 8253
subst 8221 8231 7240 8250 8254
subst 8221 7240 5834 8230 8255
refl 8209
law 8257
subst 8220 83 5834 8256 8258
subst 8212 8213 350 8219 8259
spec 6237 59 6240
subst 8208 8209 350 8260 8261
gen 8262
gen 8263
gen 8264
gen 8265
mp 355 8206 8266
intro 8267
spec 337 1 861
mp 229 8269 861
* 168 1
* 17 6869
s 8272
= 8271 8273
imp 8274 89
all 8275
imp 8276 89
s 59
* 6 8278
= 8279 341
spec 8275 8278 861
s 64
* 193 8282
* 1 1
* 1 8284
s 8285
= 8283 8286
subst 3188 5 193 861 3190
s 6
* 6 5
s 8290
* 8289 8291
= 8292 1
+ 8284 8285
+ 8284 8294
+ 8284 8295
+ 1 8296
+ 1 8297
+ 1 8298
+ 51 8299
+ 51 8300
* 193 193
* 193 8302
s 8303
* 6 6
* 6 8305
s 8306
= 1 8307
= 8307 1
+ 8300 51
+ 339 340
+ 339 8311
+ 339 8312
+ 5 8313
+ 5 8314
+ 5 8315
+ 51 8316
+ 8317 51
= 8318 1
+ 8299 51
+ 51 8320
+ 8316 51
+ 51 8322
= 8323 216
= 8322 1
+ 51 8298
+ 1 8326
spec 6365 8298 6367
+ 8298 51
+ 1 8329
+ 8315 51
+ 5 8331
= 8332 8
= 8331 1
+ 51 8297
+ 1 8335
spec 6365 8297 6367
+ 8297 51
+ 1 8338
+ 8314 51
+ 5 8340
= 8341 8
= 8340 1
+ 51 8296
+ 1 8344
spec 6365 8296 6367
+ 8296 51
+ 1 8347
+ 8313 51
+ 5 8349
= 8350 8
= 8349 1
+ 51 8295
+ 8284 8353
+ 339 216
+ 339 1
+ 51 8356
= 8355 8357
+ 6869 8
+ 6869 1
+ 5 8360
= 8359 8361
all 8362
spec 34 8284 861
spec 8363 51 8364
spec 8358 8295 8365
+ 8295 51
+ 8284 8367
+ 8312 51
+ 339 8369
= 8370 8356
= 8369 1
+ 51 8294
+ 8284 8373
spec 8358 8294 8365
+ 8294 51
+ 8284 8376
+ 8311 51
+ 339 8378
= 8379 8356
= 8378 1
+ 51 8285
+ 8284 8382
spec 8358 8285 8365
+ 8285 51
+ 8284 8385
+ 340 51
+ 339 8387
= 8388 8356
+ 340 1
+ 1 340
= 8390 8391
spec 15 8285 861
spec 8392 51 8393
refl 8386
law 8395
subst 8389 8385 8382 8394 8396
+ 8311 1
+ 339 8390
= 8398 8399
+ 6869 5
+ 8401 1
= 8402 8359
all 8403
spec 23 8284 861
spec 8404 8285 8405
spec 8400 51 8406
subst 8381 8386 8383 8397 8407
subst 8381 8383 8373 8384 8408
refl 8377
law 8410
subst 8380 8376 8373 8409 8411
+ 8312 1
+ 339 8398
= 8413 8414
spec 8404 8294 8405
spec 8415 51 8416
subst 8372 8377 8374 8412 8417
subst 8372 8374 8353 8375 8418
refl 8368
law 8420
subst 8371 8367 8353 8419 8421
+ 8313 1
+ 339 8413
= 8423 8424
spec 8404 8295 8405
spec 8425 51 8426
subst 8352 8368 8354 8422 8427
subst 8352 8354 8344 8366 8428
refl 8348
law 8430
subst 8351 8347 8344 8429 8431
+ 8314 1
+ 5 8423
= 8433 8434
spec 22 8296 4813
spec 8435 51 8436
subst 8343 8348 8345 8432 8437
subst 8343 8345 8335 8346 8438
refl 8339
law 8440
subst 8342 8338 8335 8439 8441
+ 8315 1
+ 5 8433
= 8443 8444
spec 22 8297 4813
spec 8445 51 8446
subst 8334 8339 8336 8442 8447
subst 8334 8336 8326 8337 8448
refl 8330
law 8450
subst 8333 8329 8326 8449 8451
+ 8316 1
+ 5 8443
= 8453 8454
spec 22 8298 4813
spec 8455 51 8456
subst 8325 8330 8327 8452 8457
subst 8325 8327 8300 8328 8458
refl 8321
law 8460
subst 8324 8320 8300 8459 8461
+ 8317 1
+ 51 8453
= 8463 8464
spec 6919 8299 6920
spec 8465 51 8466
subst 8319 8321 8301 8462 8467
s 8300
= 1 8318
+ 8300 0
s 8471
+ 8317 0
s 8473
= 8474 193
add0 8300
law 8476
refl 8472
law 8478
subst 8475 8471 8300 8477 8479
addS 8300 0
law 8481
subst 8319 8472 8469 8480 8482
refl 8310
law 8484
subst 8470 8310 8469 8483 8485
= 8307 193
= 8306 1
+ 1 8284
+ 1 8489
+ 51 8490
* 216 8491
+ 5 339
+ 5 8493
+ 51 8494
* 5030 8495
= 8496 1
+ 1 8295
+ 8491 8498
+ 5 8312
+ 8495 8500
= 8501 1
+ 8490 8498
+ 51 8503
+ 8494 8500
+ 51 8505
= 8506 216
= 8505 1
+ 8489 8498
+ 1 8509
+ 8493 8500
+ 5 8511
= 8512 8
= 8511 1
+ 8284 8498
+ 1 8515
+ 339 8500
+ 5 8517
= 8518 8
+ 339 8
+ 5 8356
= 8520 8521
spec 8363 1 8364
spec 8522 8295 8523
refl 8516
law 8525
subst 8519 8515 8297 8524 8526
+ 8493 1
= 8528 8521
spec 22 8284 4813
spec 8529 8498 8530
subst 8514 8516 8298 8527 8531
refl 8510
law 8533
subst 8513 8509 8298 8532 8534
+ 8494 1
+ 5 8528
= 8536 8537
spec 22 8489 4813
spec 8538 8498 8539
subst 8508 8510 8299 8535 8540
refl 8504
law 8542
subst 8507 8503 8299 8541 8543
+ 8495 1
+ 51 8536
= 8545 8546
spec 6919 8490 6920
spec 8547 8498 8548
subst 8502 8504 8300 8544 8549
* 51 8491
* 1 8491
+ 8551 8552
* 51 8495
* 5 8495
+ 8554 8555
= 8556 1
+ 8491 8552
+ 8495 8555
= 8559 8545
= 8555 1
* 1 8490
+ 52 8562
* 5 8494
+ 4863 8564
= 8565 1
+ 1 8562
+ 5 8564
= 8568 8
= 8564 1
* 1 8489
+ 8284 8571
* 5 8493
+ 339 8573
= 8574 8356
* 5 8
+ 339 59
= 8576 8577
spec 73 1 4917
spec 8578 8284 8579
refl 8572
law 8581
subst 8575 8571 8294 8580 8582
spec 8578 8489 8579
subst 8570 8572 8295 8583 8584
refl 8567
law 8586
subst 8569 8562 8295 8585 8587
+ 1 8564
= 8565 8589
refl 8563
law 8591
subst 8590 52 1 4925 8592
subst 8566 8567 8498 8588 8593
spec 4932 8490 4933
subst 8561 8563 8498 8594 8595
refl 8558
law 8597
subst 8560 8552 8498 8596 8598
+ 1 8555
= 8556 8600
= 8554 1
* 51 8490
+ 7044 8603
* 51 8494
+ 7044 8605
= 8606 1
+ 51 8603
+ 51 8605
= 8609 216
= 8605 1
* 51 8489
+ 55 8612
* 51 8493
+ 2025 8614
= 8615 1
+ 1 8612
+ 5 8614
= 8618 8
= 8614 1
* 51 8284
+ 55 8621
* 51 339
+ 2025 8623
= 8624 1
+ 1 8621
+ 5 8623
= 8627 8
spec 56 8284 861
refl 8626
law 8630
subst 8628 8621 8284 8629 8631
+ 1 8623
= 8624 8633
refl 8622
law 8635
subst 8634 55 1 5434 8636
subst 8625 8626 8489 8632 8637
spec 6333 1 6334
spec 6332 8284 8639
subst 8620 8622 8489 8638 8640
refl 8617
law 8642
subst 8619 8612 8489 8641 8643
+ 1 8614
= 8615 8645
refl 8613
law 8647
subst 8646 55 1 5434 8648
subst 8616 8617 8490 8644 8649
spec 6332 8489 8639
subst 8611 8613 8490 8650 8651
refl 8608
law 8653
subst 8610 8603 8490 8652 8654
+ 1 8605
= 8606 8656
refl 8604
law 8658
subst 8657 7044 51 7059 8659
subst 8607 8608 8491 8655 8660
spec 7066 8490 7067
subst 8602 8604 8491 8661 8662
refl 8553
law 8664
subst 8601 8551 8491 8663 8665
subst 8557 8558 8499 8599 8666
spec 5034 1 5035
spec 5033 8491 8668
subst 8497 8553 8499 8667 8669
subst 8497 8499 8300 8550 8670
* 216 8302
* 5030 8305
= 8673 5031
= 8305 1
* 216 216
* 5030 5030
= 8677 1
+ 216 8489
spec 6918 8489 7512
* 1 216
+ 7064 8681
* 51 5030
* 5 5030
+ 8683 8684
= 8685 1
+ 216 8681
+ 5030 8684
= 8688 6917
= 8684 1
+ 52 8284
+ 4863 339
+ 1 339
= 8692 8693
refl 8691
law 8695
subst 8694 52 1 4925 8696
spec 4932 1 4933
subst 8690 8691 8489 8697 8698
refl 8687
law 8700
subst 8689 8681 8489 8699 8701
+ 1 8684
= 8685 8703
= 8683 1
+ 7044 2025
= 8706 1
+ 51 55
+ 51 2025
= 8709 216
refl 8708
law 8711
subst 8710 55 1 5434 8712
= 8706 2027
refl 7065
law 8715
subst 8714 7044 51 7059 8716
subst 8707 8708 216 8713 8717
spec 7066 1 7067
subst 8705 7065 216 8718 8719
refl 8682
law 8721
subst 8704 7064 216 8720 8722
subst 8686 8687 8679 8702 8723
spec 5033 216 8668
subst 8678 8682 8679 8724 8725
subst 8678 8679 8491 8680 8726
* 216 193
* 5030 6
= 8729 5031
refl 8728
law 8731
subst 8730 193 216 7535 8732
* 1 6
= 8305 8734
refl 8302
law 8736
subst 8735 193 216 7535 8737
subst 8675 8728 8676 8733 8738
subst 8675 8676 8491 8727 8739
refl 8672
law 8741
subst 8674 8302 8491 8740 8742
* 1 8305
= 8306 8744
refl 8303
law 8746
subst 8745 193 216 7535 8747
subst 8488 8672 8492 8743 8748
subst 8488 8492 8300 8671 8749
refl 8304
law 8751
subst 8487 8303 8300 8750 8752
subst 8309 8469 8310 8486 8753
subst 8309 8310 8301 8468 8754
subst 8308 8304 8301 8755 8752
+ 51 216
+ 51 8489
* 8757 8758
+ 51 5030
+ 51 8493
* 8760 8761
= 8762 1
+ 1 8498
+ 51 8764
+ 8758 8765
+ 5 8500
+ 51 8767
+ 8761 8768
= 8769 1
+ 8489 8765
+ 51 8771
+ 8493 8768
+ 51 8773
= 8774 216
= 8773 1
+ 8284 8765
+ 1 8777
+ 339 8768
+ 5 8779
= 8780 8
= 8779 1
+ 8284 8764
+ 51 8783
+ 339 8767
+ 51 8785
= 8786 216
= 8785 1
spec 8522 8498 8523
subst 8788 8516 8298 8527 8789
refl 8784
law 8791
subst 8787 8783 8298 8790 8792
spec 8358 8764 8365
subst 8782 8784 8326 8793 8794
refl 8778
law 8796
subst 8781 8777 8326 8795 8797
spec 8529 8765 8530
subst 8776 8778 8327 8798 8799
subst 8776 8327 8300 8328 8800
refl 8772
law 8802
subst 8775 8771 8300 8801 8803
+ 8761 1
+ 51 8528
= 8805 8806
spec 6919 8489 6920
spec 8807 8765 8808
subst 8770 8772 8301 8804 8809
* 51 8758
* 216 8758
+ 8811 8812
* 51 8761
* 5030 8761
+ 8814 8815
= 8816 1
+ 8758 8812
+ 8761 8815
= 8819 8805
= 8815 1
+ 1 8294
+ 8758 8822
+ 5 8311
+ 8761 8824
= 8825 1
+ 8489 8822
+ 51 8827
+ 8493 8824
+ 51 8829
= 8830 216
= 8829 1
+ 8284 8822
+ 1 8833
+ 339 8824
+ 5 8835
= 8836 8
spec 8522 8294 8523
refl 8834
law 8839
subst 8837 8833 8498 8838 8840
spec 8529 8822 8530
subst 8832 8834 8764 8841 8842
refl 8828
law 8844
subst 8831 8827 8764 8843 8845
spec 8807 8822 8808
subst 8826 8828 8765 8846 8847
* 1 8758
+ 8811 8849
* 5 8761
+ 8814 8851
= 8852 1
+ 8758 8849
+ 8761 8851
= 8855 8805
= 8851 1
+ 52 8571
+ 4863 8573
= 8859 1
+ 1 8571
+ 5 8573
= 8862 8
refl 8861
law 8864
subst 8863 8571 8294 8580 8865
+ 1 8573
= 8859 8867
refl 8858
law 8869
subst 8868 52 1 4925 8870
subst 8860 8861 8822 8866 8871
spec 4932 8489 4933
subst 8857 8858 8822 8872 8873
refl 8854
law 8875
subst 8856 8849 8822 8874 8876
+ 1 8851
= 8852 8878
= 8814 1
+ 7044 8612
+ 7044 8614
= 8882 1
+ 51 8612
+ 51 8614
= 8885 216
refl 8884
law 8887
subst 8886 8612 8489 8641 8888
= 8882 8645
refl 8881
law 8891
subst 8890 7044 51 7059 8892
subst 8883 8884 8758 8889 8893
spec 7066 8489 7067
subst 8880 8881 8758 8894 8895
refl 8850
law 8897
subst 8879 8811 8758 8896 8898
subst 8853 8854 8823 8877 8899
spec 5033 8758 8668
subst 8821 8850 8823 8900 8901
subst 8821 8823 8765 8848 8902
refl 8818
law 8904
subst 8820 8812 8765 8903 8905
+ 1 8815
= 8816 8907
refl 8813
law 8909
subst 8908 8811 8758 8896 8910
subst 8817 8818 8766 8906 8911
* 8760 1
+ 55 5031
= 8913 8914
spec 5034 216 5035
spec 8915 8758 8916
subst 8763 8813 8766 8912 8917
subst 8763 8766 8301 8810 8918
* 193 1
s 8920
* 8757 8921
* 8760 8291
= 8923 8913
= 8291 1
+ 8489 51
+ 8493 51
= 8927 1
+ 51 8284
+ 1 8929
spec 6365 8284 6367
+ 8284 51
+ 1 8932
+ 339 51
+ 5 8934
= 8935 8
= 8356 8693
spec 15 8284 861
spec 8937 51 8938
refl 8933
law 8940
subst 8936 8932 8929 8939 8941
spec 8529 51 8530
subst 8928 8933 8930 8942 8943
subst 8928 8930 8758 8931 8944
s 8489
= 1 8927
+ 8489 0
s 8948
+ 8493 0
s 8950
= 8951 193
add0 8489
law 8953
refl 8949
law 8955
subst 8952 8948 8489 8954 8956
addS 8489 0
law 8958
subst 8928 8949 8946 8957 8959
refl 8926
law 8961
subst 8947 8926 8946 8960 8962
= 8291 193
= 8290 1
* 216 1
* 5030 5
= 8967 1
+ 55 8284
+ 2025 339
= 8970 8693
refl 8969
law 8972
subst 8971 55 1 5434 8973
spec 5033 1 8668
subst 8968 8969 8489 8974 8975
= 8290 64
refl 8920
law 8978
subst 8977 193 216 7535 8979
subst 8965 8966 8489 8976 8980
refl 8921
law 8982
subst 8964 8920 8489 8981 8983
subst 8925 8946 8926 8963 8984
subst 8925 8926 8758 8945 8985
refl 8922
law 8987
subst 8924 8921 8758 8986 8988
* 1 8291
= 8292 8990
s 193
= 8289 1
+ 216 51
+ 5030 51
= 8995 1
+ 51 7516
+ 51 7484
= 8998 216
refl 8997
law 9000
subst 8999 7516 216 7518 9001
spec 6918 51 7512
subst 8996 8997 8757 9002 9003
s 216
= 1 8995
+ 216 0
s 9007
+ 5030 0
s 9009
= 9010 193
add0 216
law 9012
refl 9008
law 9014
subst 9011 9007 216 9013 9015
addS 216 0
law 9017
subst 8996 9008 9005 9016 9018
refl 8994
law 9020
subst 9006 8994 9005 9019 9021
= 8289 193
refl 8992
law 9024
subst 9023 193 216 7535 9025
subst 8993 9005 8994 9022 9026
subst 8993 8994 8757 9004 9027
* 8992 8921
refl 9029
law 9030
subst 8991 8992 8757 9028 9031
subst 8293 8922 8759 8989 9032
subst 8293 8759 8301 8919 9033
subst 8293 8301 8304 8756 9034
subst 8287 193 5 8288 9035
mp 8280 8281 9036
intro 9037
mp 8277 861 9038
intro 9039
gen 9040
mp 196 8270 9041
intro 9042
dne 9043
intro 9044
gen 9045
mp 347 8268 9046
intro 9047
spec 198 1 861
imp 1056 89
imp 229 9050
spec 189 0 861
spec 9051 1 9052
mp 229 9053 861
subst 3631 1 0 861 3755
mp 1056 9054 9055
intro 9056
mp 192 9049 9057
intro 9058
gen 9059
mp 338 9048 9060
intro 9061
imp 316 89
all 9063
= 3434 17
imp 9065 89
all 9066
imp 9067 89
imp 9068 89
imp 616 9069
imp 9070 89
imp 9071 89
all 9072
imp 9073 89
* 193 5
spec 300 9075 861
spec 9074 17 9076
imp 624 89
all 9078
imp 9079 89
spec 9078 1 861
imp 3441 624
* 381 1
+ 9083 5
= 9084 512
imp 9085 89
all 9086
imp 9087 89
imp 9088 89
imp 2337 9089
imp 9090 89
imp 9091 2731
all 9092
= 309 519
imp 9094 89
all 9095
imp 9096 89
imp 9097 89
imp 307 9098
imp 9099 89
= 519 318
imp 9101 89
all 9102
imp 9103 89
imp 9104 89
imp 307 9105
imp 9106 89
imp 9100 9107
all 9108
all 9109
spec 329 112 861
spec 9110 17 9111
spec 9093 5 9112
spec 9082 1 9113
mp 316 9114 861
mp 325 9081 9115
intro 9116
mp 9080 861 9117
intro 9118
gen 9119
mp 9064 9077 9120
intro 9121
dne 9122
gen 9123
gen 9124
gen 9125
mp 336 9062 9126
intro 9127
mp 315 861 3564
intro 9129
dne 9130
mp 307 861 9131
mp 313 861 861
intro 9133
intro 9134
mp 315 861 9135
intro 9136
dne 9137
spec 464 1 861
= 1 3577
subst 9140 309 127 861 3588
subst 1653 309 318 3589 9141
mp 319 9139 9142
intro 9143
mp 466 861 9144
intro 9145
gen 9146
mp 312 9138 9147
intro 9148
dne 9149
mp 322 9132 9150
intro 9151
intro 9152
gen 9153
gen 9154
gen 9155
gen 9156
mp 330 9128 9157
intro 9158
= 289 168
imp 9160 89
all 9161
imp 9162 89
imp 9163 89
imp 287 9164
imp 9165 89
imp 9166 89
all 9167
imp 9168 89
imp 299 9169
all 9170
= 7 168
imp 9172 89
all 9173
imp 9174 89
+ 8271 5
= 9176 0
imp 9177 89
all 9178
imp 9179 89
imp 9180 89
imp 9175 9181
imp 9182 89
imp 9183 89
all 9184
imp 9185 89
ind 299
+ 58 0
= 9188 0
imp 9189 89
all 9190
imp 9191 89
imp 9192 89
imp 220 9193
imp 9194 89
spec 9184 0 861
mp 220 861 7449
* 193 0
+ 9198 0
= 9199 0
spec 9190 0 861
* 6 0
+ 9202 0
= 9203 1
mul0 193
law 9205
add0 9198
law 9207
subst 9204 9198 0 9206 9208
mp 9200 9201 9209
intro 9210
mp 9192 9197 9211
intro 9212
mp 9195 9196 9213
intro 9214
mp 9186 9187 9215
+ 571 5
= 9217 283
imp 9218 89
all 9219
imp 9220 89
imp 9221 89
imp 6534 9222
imp 9223 89
imp 9224 89
all 9225
imp 9226 89
mp 293 861 861
intro 9228
intro 9229
mp 295 861 9230
intro 9231
dne 9232
+ 3627 5
= 9234 561
imp 9235 89
all 9236
imp 9237 89
imp 9238 89
imp 6624 9239
imp 9240 89
imp 9241 89
all 9242
imp 9243 89
= 6 283
imp 9245 89
s 168
+ 9247 1
= 9248 561
imp 9249 89
all 9250
imp 9251 89
+ 571 168
= 9253 283
imp 9254 89
all 9255
imp 9256 89
imp 9257 89
imp 9252 9258
imp 9259 89
spec 9242 6 861
imp 7483 89
+ 954 1
= 9263 5
imp 9264 89
all 9265
imp 9266 89
imp 9262 9267
imp 2756 9268
spec 210 6 861
spec 9269 283 9270
mp 2699 9271 861
mp 9246 9272 861
mp 9252 861 9273
+ 288 6
= 9275 168
spec 9255 1 861
+ 568 168
= 9278 1
s 289
s 3610
= 9281 193
refl 9280
law 9283
subst 9282 289 17 861 9284
addS 288 5
law 9286
subst 9279 9280 168 9285 9287
mp 9276 9277 9288
intro 9289
mp 9257 9274 9290
intro 9291
mp 9260 9261 9292
intro 9293
mp 9244 861 9294
intro 9295
+ 571 0
= 9297 283
imp 9298 89
all 9299
imp 9300 89
imp 9301 89
imp 4390 9302
imp 9303 89
spec 9242 0 861
spec 220 112 861
mp 4390 861 9306
* 283 193
+ 9308 0
= 9309 168
spec 9299 193 861
+ 4061 0
= 9312 1
+ 288 283
= 3901 1
+ 64 1
+ 64 168
= 9316 9317
= 1 561
= 1 168
refl 6
law 9321
subst 9320 6 283 861 9322
refl 283
law 9324
subst 9319 283 6 9323 9325
+ 58 6
refl 9327
law 9328
subst 9318 6 283 9326 9329
subst 9315 9275 168 9288 9330
mulS 283 1
law 9332
add0 9308
law 9334
subst 9313 9308 9314 9333 9335
subst 9313 9314 168 9331 9336
mp 9310 9311 9337
intro 9338
mp 9301 9307 9339
intro 9340
mp 9304 9305 9341
intro 9342
mp 9244 861 9343
intro 9344
mp 9246 9296 9345
intro 9346
dne 9347
mp 9244 861 9348
intro 9349
gen 9350
mp 292 9233 9351
intro 9352
dne 9353
intro 9354
mp 295 861 3790
intro 9356
dne 9357
mp 287 9355 9358
mp 9227 861 9359
intro 9360
gen 9361
mp 298 861 9362
intro 9363
dne 9364
intro 9365
gen 9366
mp 9171 9216 9367
gen 9368
mp 301 9159 9369
intro 9370
= 8 283
imp 9372 89
all 9373
imp 9374 89
imp 9375 268
imp 229 9376
all 9377
imp 9378 272
imp 9379 89
imp 9380 89
imp 229 9381
imp 9382 89
imp 9383 89
all 9384
imp 9385 89
imp 280 9386
all 9387
= 8 0
imp 9389 89
all 9390
imp 9391 89
imp 9392 268
imp 229 9393
all 9394
imp 9395 200
imp 9396 89
imp 9397 89
imp 229 9398
imp 9399 89
imp 9400 89
all 9401
imp 9402 89
ind 280
= 59 168
imp 9405 89
all 9406
imp 9407 89
imp 9392 9408
imp 229 9409
all 9410
imp 102 89
imp 9411 9412
imp 9413 89
imp 9414 89
imp 220 9415
imp 9416 89
spec 9401 193 861
= 216 0
imp 9419 89
all 9420
imp 9421 89
spec 181 0 861
imp 108 229
imp 225 9424
all 9425
spec 125 51 861
spec 9426 1 9427
spec 9425 0 9428
mp 229 9429 861
mp 9392 9430 861
mp 9422 9423 9431
intro 9432
dne 9433
intro 9434
intro 9435
gen 9436
mp 9411 861 9437
mp 102 9438 3416
intro 9439
mp 9414 9197 9440
intro 9441
mp 9417 9418 9442
intro 9443
mp 9403 9404 9444
= 8 561
imp 9446 89
all 9447
imp 9448 89
imp 9449 268
imp 229 9450
all 9451
imp 635 89
imp 9452 9453
imp 9454 89
imp 9455 89
imp 229 9456
imp 9457 89
imp 9458 89
all 9459
imp 9460 89
* 5 168
= 216 9462
imp 9463 89
all 9464
imp 9465 89
* 17 283
= 59 9467
imp 9468 89
all 9469
imp 9470 89
imp 9375 9471
imp 229 9472
all 9473
= 113 9462
imp 9475 89
all 9476
imp 9477 89
imp 9478 89
imp 9474 9479
imp 9480 89
imp 9481 89
imp 9466 9482
imp 9483 89
spec 9459 8734 861
= 216 168
imp 9486 89
all 9487
imp 9488 89
spec 236 1 861
spec 235 6 9490
mp 229 9491 861
spec 220 5 861
mp 9489 9492 9493
mp 9466 861 9494
imp 9320 89
= 70 112
imp 9497 89
all 9498
imp 9499 89
= 70 148
imp 9501 89
all 9502
imp 9503 89
imp 9500 9504
spec 249 1 861
spec 248 5 9506
spec 9505 168 9507
imp 363 416
imp 229 9509
spec 9510 1 861
mp 229 9511 861
spec 251 17 6747
spec 209 168 4168
mp 9375 9514 861
mp 9496 9515 861
mp 287 9513 9516
mp 264 9512 9517
mp 268 9508 9518
mp 9471 861 9519
intro 9520
= 64 9462
spec 9469 5 861
= 6872 9467
subst 3631 1 168 861 3755
* 1 283
= 288 9526
spec 66 168 861
spec 9527 5 9528
subst 9524 168 1 9525 9529
mp 9522 9523 9530
intro 9531
mp 9471 861 9532
intro 9533
mp 9496 9521 9534
intro 9535
dne 9536
intro 9537
intro 9538
gen 9539
mp 9474 861 9540
= 8 9462
imp 9542 89
all 9543
imp 9544 89
spec 2484 1 2485
spec 4331 8734 9546
mp 121 9547 861
spec 259 1 861
spec 258 6 9549
mp 9489 9550 9493
mp 9545 9548 9551
mp 9478 9541 9552
intro 9553
mp 9481 9495 9554
intro 9555
mp 9484 9485 9556
intro 9557
intro 9558
mp 121 861 861
intro 9560
intro 9561
mp 273 861 9562
intro 9563
dne 9564
mp 121 9559 9565
intro 9566
mp 271 861 861
intro 9568
intro 9569
mp 273 861 9570
intro 9571
dne 9572
mp 271 9567 9573
intro 9574
mp 274 861 861
intro 9576
intro 9577
mp 276 861 9578
intro 9579
dne 9580
mp 274 9575 9581
intro 9582
mp 276 861 2656
intro 9584
dne 9585
mp 229 9583 9586
intro 9587
mp 277 9588 861
mp 9461 861 9589
intro 9590
gen 9591
mp 279 861 9592
intro 9593
dne 9594
intro 9595
gen 9596
mp 9388 9445 9597
gen 9598
mp 282 9371 9599
intro 9600
+ 4866 1
= 9602 69
imp 9603 89
all 9604
imp 9605 89
= 25 4866
imp 9607 89
all 9608
imp 9609 89
= 113 5718
imp 9611 89
all 9612
imp 9613 89
+ 5718 1
= 9615 5
imp 9616 89
all 9617
imp 9618 89
imp 9619 121
imp 9614 9620
spec 4332 4863 4333
spec 9621 59 9622
= 5 4863
spec 4175 4863 4176
= 1 4866
refl 4863
law 9627
subst 9626 4863 5 4889 9628
mp 9624 9625 9629
mp 9610 9623 9630
= 9615 148
imp 9632 89
all 9633
imp 9634 89
imp 229 9635
imp 941 9636
= 147 5729
imp 9638 89
all 9639
imp 9640 89
imp 108 9641
imp 4382 9642
all 9643
= 2180 112
imp 9645 89
all 9646
imp 9647 89
* 364 17
+ 9649 1
= 9650 148
imp 9651 89
all 9652
imp 9653 89
imp 108 9654
imp 9648 9655
all 9656
all 9657
spec 157 5 861
spec 9658 5 9659
spec 9644 51 9660
spec 9637 1 9661
mp 2691 9662 2693
mp 229 9663 861
mp 9606 9631 9664
intro 9665
gen 9666
gen 9667
mp 260 9601 9668
intro 9669
+ 7486 1
= 9671 7484
imp 9672 89
all 9673
imp 9674 89
= 5596 18
imp 9676 89
all 9677
imp 9678 89
imp 9679 4329
all 9680
spec 166 5 861
spec 9681 1 9682
spec 164 51 9683
= 169 7484
imp 9685 89
all 9686
imp 9687 89
= 9671 168
imp 9689 89
all 9690
imp 9691 89
+ 5881 1
= 9693 283
imp 9694 89
all 9695
imp 9696 89
= 9693 5
imp 9698 89
all 9699
imp 9700 89
imp 2756 9701
imp 9697 9702
+ 5043 1
= 9704 17
imp 9705 89
all 9706
imp 9707 89
= 9704 5
imp 9709 89
all 9710
imp 9711 89
imp 108 9712
imp 9708 9713
all 9714
spec 125 7484 861
spec 9715 6 9716
spec 9703 7516 9717
= 7484 6
imp 7488 9701
spec 110 7484 861
spec 9720 6 9721
subst 9320 6 5030 7505 9322
subst 7488 5030 6 9723 7485
mp 9719 9722 9724
mp 9692 9718 9725
= 7 7484
imp 9727 89
all 9728
imp 9729 89
= 665 168
imp 9731 89
all 9732
imp 9733 89
imp 186 2756
imp 9734 9735
spec 2769 193 2770
spec 9736 7516 9737
mp 173 9738 861
= 193 7516
imp 7515 186
spec 110 193 861
spec 9741 7516 9742
subst 7519 7516 216 7518 7533
subst 7515 216 7516 9744 7535
mp 9740 9743 9745
mp 9730 9739 9746
mp 9688 9726 9747
mp 9675 9684 9748
intro 9749
gen 9750
gen 9751
mp 253 9670 9752
intro 9753
= 5375 348
imp 9755 89
all 9756
imp 9757 89
* 112 64
= 9759 69
spec 9756 64 861
* 127 5528
= 9762 1
* 238 5
* 5729 17
= 9765 6872
refl 9764
law 9767
subst 9766 238 17 861 9768
= 1 9765
spec 6238 1 6239
spec 5764 5 9771
subst 9770 9764 9759 9772 9768
subst 9763 9764 69 9769 9773
mp 9760 9761 9774
intro 9775
mp 9758 861 9776
intro 9777
gen 9778
mp 241 861 9779
intro 9780
dne 9781
intro 9782
gen 9783
gen 9784
gen 9785
mp 250 9754 9786
intro 9787
+ 7044 1
= 9789 69
imp 9790 89
all 9791
imp 9792 89
= 216 7044
imp 9794 89
all 9795
imp 9796 89
= 9789 5
imp 9798 89
all 9799
imp 9800 89
imp 9801 229
imp 9797 9802
spec 9426 7044 9427
spec 9803 59 9804
= 51 7044
= 51 1
imp 9807 229
spec 110 51 861
spec 9808 7044 9809
= 1 7044
refl 7044
law 9812
subst 9811 7044 51 7059 9813
mp 9806 9810 9814
mp 9797 9805 9815
= 9789 148
imp 9817 89
all 9818
imp 9819 89
imp 229 9820
imp 493 9821
= 4401 5729
imp 9823 89
all 9824
imp 9825 89
imp 108 9826
imp 359 9827
all 9828
spec 4416 5 4417
spec 9829 51 9830
spec 9822 1 9831
mp 225 9832 861
mp 229 9833 861
mp 9793 9816 9834
intro 9835
intro 9836
gen 9837
gen 9838
mp 237 9788 9839
intro 9840
imp 97 220
spec 175 0 861
spec 9842 1 9843
mp 97 9844 6516
gen 9845
mp 221 9841 9846
intro 9847
spec 2769 1 2770
spec 6510 5 9849
spec 3157 1 3158
mp 108 9851 861
mp 187 9852 861
mp 186 9850 9853
mp 204 9854 861
mp 2747 2748 9855
intro 9856
dne 9857
intro 9858
intro 9859
gen 9860
gen 9861
mp 215 9848 9862
intro 9863
mp 192 9049 861
= 562 112
imp 9866 89
all 9867
imp 9868 89
spec 9867 1 861
+ 561 5
= 9871 1
= 1 133
refl 135
law 9874
subst 9873 135 17 861 9875
subst 1912 17 135 9876 2021
= 9871 128
+ 51 2491
+ 112 193
+ 127 6
= 1 9881
= 9881 1
+ 112 216
+ 127 5030
= 9885 1
+ 51 113
+ 51 2274
= 9888 216
spec 5268 1 5269
refl 9887
law 9891
subst 9889 113 2491 9890 9892
+ 127 216
+ 51 128
= 9894 9895
spec 5280 51 5281
spec 9896 1 9897
subst 9886 9887 9879 9893 9898
= 9881 128
refl 9880
law 9901
subst 9900 193 216 7535 9902
subst 9883 9884 9879 9899 9903
subst 9882 9880 9879 9904 9902
+ 5673 1
+ 5012 5
= 9907 1
+ 5012 1
= 9909 9895
spec 6919 112 6920
spec 9910 1 9911
subst 9908 9887 9879 9893 9912
= 9871 13
refl 665
law 9915
subst 9914 283 5673 5899 9916
subst 9872 9906 9879 9913 9917
subst 9872 9879 9880 9905 9918
subst 9878 193 5 8288 9919
subst 9872 135 17 9877 9920
mp 6505 9870 9921
intro 9922
mp 9869 861 9923
intro 9924
gen 9925
mp 196 9865 9926
intro 9927
dne 9928
mp 6508 861 9929
intro 9930
= 112 113
= 1 5885
refl 7491
law 9934
subst 9933 7491 17 7905 9935
subst 9932 0 1 9055 9936
subst 1937 25 5 861 9937
mp 37 861 9938
intro 9939
dne 9940
mp 6508 861 9941
intro 9942
mp 192 9931 9943
intro 9944
dne 9945
mp 6508 861 9946
intro 9947
gen 9948
mp 107 861 9949
intro 9950
dne 9951
intro 9952
intro 9953
gen 9954
gen 9955
mp 211 9864 9956
intro 9957
imp 186 89
= 8 168
imp 9960 89
all 9961
imp 9962 89
imp 9959 9963
all 9964
imp 206 9965
all 9966
imp 97 89
imp 9968 9392
all 9969
ind 206
mp 97 861 6516
intro 9972
dne 9973
intro 9974
gen 9975
mp 9970 9971 9976
= 25 283
imp 9978 89
all 9979
imp 9980 89
spec 175 1 861
spec 174 17 9982
imp 9453 363
spec 9984 1 861
= 562 6
imp 9986 89
all 9987
imp 9988 89
imp 635 9989
spec 175 17 861
spec 9990 1 9991
mp 121 9992 861
subst 2766 193 5 8288 9993
mp 6508 861 9994
intro 9995
mp 272 9985 9996
mp 264 9983 9997
subst 9449 193 5 8288 9998
mp 9981 861 9999
intro 10000
gen 10001
mp 196 9865 10002
intro 10003
dne 10004
mp 9963 861 10005
intro 10006
spec 97 6 861
subst 9375 0 1 9055 10008
mp 9963 861 10009
intro 10010
mp 192 10007 10011
intro 10012
dne 10013
intro 10014
gen 10015
intro 10016
gen 10017
mp 9967 9977 10018
mp 207 9958 10019
intro 10020
= 193 0
imp 10022 89
= 6 193
imp 10024 89
all 10025
imp 10026 89
imp 10023 10027
imp 198 10028
all 10029
= 0 0
imp 10031 89
= 0 193
imp 10033 89
all 10034
imp 10035 89
imp 10032 10036
ind 198
mp 10031 861 1247
intro 10039
dne 10040
intro 10041
mp 10037 10038 10042
= 193 193
spec 10025 1 861
refl 193
law 10046
mp 10044 10045 10047
intro 10048
intro 10049
intro 10050
gen 10051
mp 10030 10043 10052
mp 199 10021 10053
intro 10054
mp 186 9850 861
spec 110 1 861
spec 109 5 10057
subst 3188 5 1 861 3190
mp 3631 10058 10059
mp 204 10056 10060
mp 2747 2748 10061
intro 10062
intro 10063
gen 10064
gen 10065
mp 190 10055 10066
intro 10067
nz 1
law 10069
+ 5 193
= 10071 7489
+ 1 6
= 10073 7521
= 6 0
imp 10074 10075
+ 1 168
= 10077 13
= 168 5
imp 10078 10079
all 10080
spec 46 193 861
spec 10081 0 10082
spec 10076 5 10083
+ 17 6
= 10085 1
= 1 7491
refl 7489
law 10088
subst 10087 7489 5 7495 10089
subst 7467 5 7489 10090 861
+ 17 5030
= 10092 1
+ 17 216
= 10094 7477
spec 5121 51 5122
spec 10095 1 10096
subst 10093 6364 7464 7475 10097
= 10085 25
refl 10071
law 10100
subst 10099 193 216 7535 10101
subst 10086 6363 7464 10098 10102
subst 10086 7464 7 7510 10103
subst 10086 7 7489 10091 10104
mp 10072 10084 10105
mp 10022 10070 10106
mp 89 861 10107
intro 10108
gen 10109
mp 179 861 10110
intro 10111
dne 10112
intro 10113
gen 10114
mp 182 10068 10115
intro 10116
spec 9732 1 861
+ 283 5
= 10119 193
= 1 135
refl 25
law 10122
subst 10121 25 5 861 10123
subst 3188 5 25 10124 3190
= 10119 1
+ 51 42
s 25
s 135
= 1 10129
= 10129 1
+ 42 51
+ 5 112
+ 10133 51
= 10134 1
+ 1 7468
spec 6365 17 6367
+ 1 7486
+ 5 5881
= 10139 8
refl 10138
law 10141
subst 10140 7486 7468 7900 10142
+ 10133 1
= 10144 5119
spec 22 17 4813
spec 10145 51 10146
subst 10135 10138 10136 10143 10147
subst 10135 10136 10127 10137 10148
s 42
= 1 10134
+ 42 0
s 10152
+ 10133 0
s 10154
= 10155 193
add0 42
law 10157
refl 10153
law 10159
subst 10156 10152 42 10158 10160
addS 42 0
law 10162
subst 10135 10153 10150 10161 10163
refl 10132
law 10165
subst 10151 10132 10150 10164 10166
= 10129 193
spec 2492 1 2493
refl 10128
law 10170
subst 10168 25 42 10169 10171
subst 10131 10150 10132 10167 10172
subst 10131 10132 10127 10149 10173
subst 10130 10128 10127 10174 10171
+ 5673 5
= 10176 1
+ 51 135
= 10178 216
refl 7477
law 10180
subst 10179 25 42 10169 10181
= 9906 9887
spec 6919 17 6920
spec 10183 1 10184
subst 10177 7477 10127 10182 10185
= 10119 13
refl 169
law 10188
subst 10187 168 7468 7915 10189
subst 10126 7476 10127 10186 10190
subst 10126 10127 10128 10175 10191
subst 10120 25 5 10125 10192
mp 170 10118 10193
intro 10194
mp 9734 861 10195
intro 10196
gen 10197
mp 107 861 10198
intro 10199
dne 10200
intro 10201
gen 10202
gen 10203
mp 176 10117 10204
intro 10205
spec 130 1 861
+ 113 5
= 10208 18
= 5596 113
= 2274 112
imp 10210 10211
= 2097 8
= 2096 5
imp 10213 10214
all 10215
spec 40 113 861
spec 10216 17 10217
spec 10212 5 10218
+ 2274 17
= 10220 1
+ 1 10133
+ 133 5
= 1 10223
= 10223 1
+ 17 127
+ 10226 5
= 10227 1
+ 5 2491
spec 32 112 5137
+ 17 2274
= 10231 25
refl 5119
law 10233
subst 10232 113 2491 9890 10234
+ 10226 1
+ 17 128
= 10236 10237
spec 4770 112 4771
spec 10238 1 10239
subst 10228 5119 10229 10235 10240
subst 10228 10229 10222 10230 10241
= 10223 13
spec 5268 5 5269
refl 159
law 10245
subst 10243 135 10133 10244 10246
subst 10225 10144 10222 10242 10247
subst 10224 159 10222 10248 10246
+ 2491 5
+ 5 127
+ 10251 17
= 10252 1
+ 1 135
+ 5 133
= 10255 8
refl 10254
law 10257
subst 10256 135 10133 10244 10258
+ 10251 1
= 10260 5289
spec 22 112 4813
spec 10261 5 10262
subst 10253 10254 10222 10259 10263
= 10220 42
refl 10208
law 10266
subst 10265 113 2491 9890 10267
subst 10221 10250 10222 10264 10268
subst 10221 10222 159 10249 10269
subst 10221 159 18 861 10270
mp 10209 10219 10271
mp 114 10207 10272
intro 10273
mp 132 861 10274
intro 10275
gen 10276
mp 162 861 10277
intro 10278
dne 10279
intro 10280
gen 10281
gen 10282
gen 10283
mp 167 10206 10284
intro 10285
* 364 112
+ 10287 1
= 10288 146
imp 10289 89
all 10290
imp 10291 89
* 512 127
+ 10293 1
= 10294 10287
imp 10295 89
all 10296
imp 10297 89
+ 5504 5375
+ 10287 10299
= 10300 146
spec 10296 10299 861
+ 5529 64
+ 10293 10303
= 10304 6022
= 1 4653
refl 475
law 10307
subst 10306 475 127 861 10308
subst 3579 127 475 10309 3581
* 4653 5
+ 5529 10311
+ 10293 10312
* 4653 1
= 10313 10314
= 1 2274
refl 113
law 10317
subst 10316 113 17 861 10318
subst 1912 17 113 10319 2021
= 10313 1
+ 5504 5644
+ 4694 10322
+ 64 10323
* 475 113
* 4653 2274
= 1 10326
= 10326 1
+ 5 364
* 10329 2491
+ 17 512
* 10331 10251
= 10332 1
+ 64 5504
+ 4694 5644
+ 10334 10335
+ 5528 5529
* 127 512
+ 4713 10338
+ 10337 10339
= 10340 1
+ 5504 10335
+ 64 10342
+ 5529 10339
+ 5528 10344
= 10345 5547
+ 5529 4740
+ 4713 6904
= 10347 10348
spec 7959 4694 7960
spec 10349 5644 10350
refl 10343
law 10352
subst 10346 10342 10323 10351 10353
+ 10337 1
+ 5528 6904
= 10355 10356
spec 5664 5504 5665
spec 10357 10335 10358
subst 10341 10343 10324 10354 10359
* 5 2491
* 364 2491
+ 10361 10362
* 17 10251
* 512 10251
+ 10364 10365
= 10366 1
+ 10334 10362
+ 10337 10365
= 10369 10355
= 10365 1
+ 5027 10287
+ 5348 10293
= 10373 1
+ 4694 10287
+ 4713 10293
= 10376 4740
spec 5355 112 5356
refl 10375
law 10379
subst 10377 10287 5644 10378 10380
+ 1 10293
= 10373 10382
refl 10372
law 10384
subst 10383 5027 4694 5357 10385
subst 10374 10375 10335 10381 10386
* 512 8
+ 5348 5354
= 10388 10389
* 519 8
* 519 5
+ 10392 8103
= 10391 10393
all 10394
spec 74 364 861
spec 10395 1 10396
spec 10390 112 10397
subst 10371 10372 10335 10387 10398
refl 10368
law 10400
subst 10370 10362 10335 10399 10401
+ 1 10365
= 10366 10403
= 10364 1
+ 59 5504
+ 69 5529
= 10407 7779
refl 10406
law 10409
subst 10408 59 64 6964 10410
spec 4880 1 4881
spec 72 112 10412
subst 10405 10406 10334 10411 10413
refl 10363
law 10415
subst 10404 10361 10334 10414 10416
subst 10367 10368 10336 10402 10417
* 10331 1
+ 70 5354
= 10419 10420
* 135 1
+ 238 59
= 10422 10423
all 10424
spec 80 5 861
spec 10425 364 10426
spec 10421 2491 10427
subst 10333 10363 10336 10418 10428
subst 10333 10336 10324 10360 10429
* 10329 113
* 10331 2274
= 10432 10419
refl 10431
law 10434
subst 10433 113 2491 9890 10435
* 1 2274
= 10326 10437
spec 4974 5 4975
refl 10325
law 10440
subst 10438 475 10329 10439 10441
subst 10328 10431 10330 10436 10442
subst 10328 10330 10324 10430 10443
subst 10327 10325 10324 10444 10441
+ 4694 5504
+ 64 10446
+ 5644 10447
+ 4713 5529
+ 5528 10449
+ 10338 10450
= 10451 1
+ 5644 10446
+ 64 10453
+ 10338 10449
+ 5528 10455
= 10456 5547
= 10455 1
+ 5644 5504
+ 4694 10459
+ 10338 5529
+ 4713 10461
= 10462 4740
+ 10338 1
+ 1 10338
= 10464 10465
spec 15 5644 861
spec 10466 5504 10467
refl 10460
law 10469
subst 10463 10459 10322 10468 10470
+ 10338 4740
+ 4713 10464
= 10472 10473
* 364 519
+ 10475 8
+ 10475 1
+ 5 10477
= 10476 10478
all 10479
spec 34 5644 861
spec 10480 4694 10481
spec 10474 5504 10482
subst 10458 10460 10323 10471 10483
refl 10454
law 10485
subst 10457 10453 10323 10484 10486
+ 10338 5547
+ 5528 10464
= 10488 10489
spec 10480 64 10481
spec 10490 10446 10491
subst 10452 10454 10324 10487 10492
* 475 1
+ 5504 10494
+ 5644 10495
+ 10338 10312
= 10497 10464
= 10312 1
+ 64 4694
+ 5504 10500
+ 5528 4713
+ 5529 10502
= 10503 1
+ 5504 4694
+ 64 10505
+ 5529 4713
+ 5528 10507
= 10508 5547
spec 7780 4694 7781
refl 10506
law 10511
subst 10509 10505 10446 10510 10512
+ 5529 5547
= 10514 10356
spec 7959 64 7960
spec 10515 4694 10516
subst 10504 10506 10447 10513 10517
= 10312 6904
= 10311 1
* 10329 1
* 10331 5
= 10522 1
+ 59 5027
+ 69 5348
= 10525 1
+ 64 5027
+ 5528 5348
= 10528 5547
refl 10527
law 10530
subst 10529 5027 4694 5357 10531
= 10525 5361
refl 10524
law 10534
subst 10533 59 64 6964 10535
subst 10526 10527 10500 10532 10536
spec 10421 1 10427
subst 10523 10524 10500 10537 10538
= 10311 64
refl 10494
law 10541
subst 10540 475 10329 10439 10542
subst 10520 10521 10500 10539 10543
refl 10495
law 10545
subst 10519 10494 10500 10544 10546
subst 10499 10501 10447 10518 10547
refl 10496
law 10549
subst 10498 10495 10447 10548 10550
+ 1 10312
= 10313 10552
+ 10287 10495
refl 10554
law 10555
subst 10553 10287 5644 10378 10556
subst 10321 10496 10448 10551 10557
subst 10321 10448 10324 10493 10558
subst 10321 10324 10325 10445 10559
subst 10315 113 17 10320 10560
subst 10305 475 127 10310 10561
mp 10301 10302 10562
intro 10563
mp 10298 861 10564
intro 10565
gen 10566
mp 116 861 10567
intro 10568
dne 10569
mp 10292 861 10570
intro 10571
gen 10572
mp 131 861 10573
intro 10574
dne 10575
intro 10576
intro 10577
gen 10578
gen 10579
gen 10580
gen 10581
mp 158 10286 10582
intro 10583
+ 364 112
+ 10585 1
= 10586 133
imp 10587 89
all 10588
imp 10589 89
+ 512 127
+ 10591 1
= 10592 10585
imp 10593 89
all 10594
imp 10595 89
+ 10585 8
= 10597 133
spec 10594 8 861
+ 10591 18
= 10600 2491
+ 4653 1
= 10600 10602
= 10600 1
+ 112 364
+ 5 10605
+ 1 10606
+ 475 113
+ 4653 2274
= 1 10609
= 10609 1
+ 10329 2491
+ 10331 10251
= 10613 1
+ 1 10605
+ 5 10615
spec 32 10605 5137
+ 364 2491
+ 5 10618
+ 512 10251
+ 17 10620
= 10621 25
= 10620 1
+ 1 10585
+ 5 10591
= 10625 8
spec 4974 112 4975
refl 10624
law 10628
subst 10626 10585 10605 10627 10629
+ 512 8
+ 5 1973
= 10631 10632
+ 519 8
+ 5 1982
= 10634 10635
all 10636
spec 34 364 861
spec 10637 1 10638
spec 10633 112 10639
subst 10623 10624 10615 10630 10640
refl 10619
law 10642
subst 10622 10618 10615 10641 10643
+ 10331 1
+ 17 1973
= 10645 10646
spec 4770 364 4771
spec 10647 2491 10648
subst 10614 10619 10616 10644 10649
subst 10614 10616 10607 10617 10650
+ 10329 113
+ 10331 2274
= 10653 10645
refl 10652
law 10655
subst 10654 113 2491 9890 10656
+ 1 2274
= 10609 10658
refl 10608
law 10660
subst 10659 475 10329 10439 10661
subst 10611 10652 10612 10657 10662
subst 10611 10612 10607 10651 10663
subst 10610 10608 10607 10664 10661
+ 10605 13
+ 127 512
+ 10667 819
= 10668 1
+ 1 10329
+ 112 10670
+ 5 10331
+ 127 10672
= 10673 1
+ 112 10329
+ 1 10675
+ 127 10331
+ 5 10677
= 10678 8
+ 127 25
= 10680 10237
spec 5280 5 5281
spec 10681 364 10682
refl 10676
law 10684
subst 10679 10675 10606 10683 10685
spec 5290 10329 5291
subst 10674 10676 10607 10686 10687
+ 364 13
+ 112 10689
+ 512 819
+ 127 10691
= 10692 128
= 10691 1
+ 1 475
+ 5 4653
= 10696 8
refl 10695
law 10698
subst 10697 475 10329 10439 10699
spec 10633 5 10639
subst 10694 10695 10670 10700 10701
refl 10690
law 10703
subst 10693 10689 10670 10702 10704
+ 10667 1
+ 127 1973
= 10706 10707
+ 475 1
= 10709 5277
all 10710
spec 23 112 861
spec 10711 364 10712
spec 10708 13 10713
subst 10669 10690 10671 10705 10714
subst 10669 10671 10607 10688 10715
+ 10605 8
+ 10667 18
= 10718 10706
refl 10717
law 10720
subst 10719 8 13 5079 10721
+ 1 18
= 10600 10723
refl 10597
law 10725
subst 10724 10585 10605 10627 10726
subst 10604 10717 10666 10722 10727
subst 10604 10666 10607 10716 10728
subst 10604 10607 10608 10665 10729
subst 10603 113 17 10320 10730
subst 10601 475 127 10310 10731
mp 10598 10599 10732
intro 10733
mp 10596 861 10734
intro 10735
gen 10736
mp 116 861 10737
intro 10738
dne 10739
mp 10590 861 10740
intro 10741
gen 10742
mp 131 861 10743
intro 10744
dne 10745
intro 10746
intro 10747
gen 10748
gen 10749
gen 10750
gen 10751
mp 145 10584 10752
intro 10753
= 5288 17
spec 9646 8 861
+ 364 18
= 10757 1
= 10757 13
= 1 2096
subst 10760 2274 112 861 2281
refl 112
law 10762
subst 6702 112 2274 10761 10763
+ 1 10251
+ 2096 5
= 1 10766
= 10766 1
+ 2488 5
= 10769 1
+ 5 3612
spec 32 127 5137
+ 17 475
= 10773 25
spec 5044 1 5045
refl 5289
law 10776
subst 10774 128 3612 10775 10777
+ 2488 1
+ 17 2180
= 10779 10780
spec 4770 127 4771
spec 10781 1 10782
subst 10770 5289 10771 10778 10783
subst 10770 10771 10765 10772 10784
= 10766 13
spec 5044 5 5045
refl 5596
law 10788
subst 10786 2274 10251 10787 10789
subst 10768 10260 10765 10785 10790
subst 10767 5596 10765 10791 10789
+ 127 13
+ 364 819
= 10794 1
+ 5 2096
= 10796 8
refl 10658
law 10798
subst 10797 2274 10251 10787 10799
all 10633
spec 34 127 861
spec 10801 1 10802
spec 5279 5 10803
subst 10795 10658 10765 10800 10804
= 10757 2180
refl 5288
law 10807
subst 10806 8 13 5079 10808
subst 10758 10793 10765 10805 10809
subst 10758 10765 5596 10792 10810
subst 10759 2274 112 10764 10811
subst 10758 113 17 10320 10812
mp 10755 10756 10813
intro 10814
mp 9648 861 10815
intro 10816
gen 10817
mp 116 861 10818
intro 10819
dne 10820
mp 4329 861 10821
intro 10822
gen 10823
mp 116 861 10824
intro 10825
dne 10826
intro 10827
intro 10828
gen 10829
gen 10830
gen 10831
mp 126 10754 10832
intro 10833
= 7489 1
spec 106 0 861
= 7491 1
subst 10837 5 1 861 7495
mp 10835 10836 10838
intro 10839
intro 10840
gen 10841
gen 10842
mp 111 10834 10843
intro 10844
= 7516 193
spec 100 51 861
= 1 6
subst 10848 193 216 7535 10047
subst 7520 216 193 10849 7518
mp 10846 10847 10850
intro 10851
gen 10852
mp 103 10845 10853
intro 10854
spec 95 1 861
spec 3 1 861
mp 3 10856 10857
intro 10858
gen 10859
mp 98 10855 10860
intro 10861
= 7521 1
spec 90 0 861
mp 10863 10864 7525
intro 10865
gen 10866
mp 93 10862 10867
intro 10868
* 69 193
* 5 193
* 17 10871
= 10870 10872
imp 84 10873
all 10874
* 59 0
* 1 0
* 5 10877
= 10876 10878
ind 84
* 69 0
= 10881 1
* 5 0
* 17 0
= 10884 70
= 1 10883
mul0 1
law 10887
refl 10877
law 10889
subst 10886 10877 0 10888 10890
refl 10883
law 10892
subst 10885 0 10877 10891 10893
= 1 10884
mul0 5
law 10896
subst 10895 10883 0 10897 10893
subst 1056 10883 10878 10894 10898
mul0 59
law 10900
subst 10882 0 10878 10899 10901
mp 10879 10880 10902
* 348 6
= 10904 1
+ 82 69
* 348 5
+ 10907 348
= 10908 1
+ 83 69
+ 8210 348
= 10911 1
+ 59 5
* 17 10913
+ 69 17
* 112 10915
= 10916 238
* 17 6
= 1 10918
mulS 5 1
law 10920
refl 10871
law 10922
subst 10919 10871 10913 10921 10923
refl 10914
law 10925
subst 10917 10913 10871 10924 10926
= 1 10916
+ 69 1
* 112 10929
+ 8210 238
= 10930 10931
spec 5732 59 5733
spec 10932 5 10933
subst 10928 10914 10910 10934 10926
subst 10912 10914 10872 10927 10935
= 10908 7269
refl 10906
law 10938
subst 10937 82 83 861 10939
subst 10909 10910 10872 10936 10940
mulS 69 1
law 10942
subst 10905 10906 10872 10941 10943
intro 10944
gen 10945
mp 10875 10903 10946
gen 10947
gen 10948
mp 87 10869 10949
intro 10950
+ 112 17
* 10952 5
= 10953 1
* 1 18
* 5 10952
= 10956 1
+ 6872 64
+ 5504 5528
= 10959 1
+ 70 64
+ 148 5528
+ 148 1
= 10962 10963
spec 66 1 861
spec 65 5 10965
refl 10961
law 10967
subst 10964 64 59 10966 10968
+ 1 5528
= 10959 10970
spec 65 17 10965
refl 10958
law 10973
subst 10971 6872 70 10972 10974
subst 10960 10961 77 10969 10975
* 5 113
+ 5504 59
= 10977 10978
spec 73 17 4917
spec 10979 5 10980
subst 10957 10958 77 10976 10981
* 10952 1
* 1 10952
= 10983 10984
spec 66 18 861
spec 10985 1 10986
subst 10954 10955 77 10982 10987
gen 10988
gen 10989
gen 10990
mp 81 10951 10991
intro 10992
* 17 10071
* 17 193
+ 69 10995
= 10994 10996
imp 72 10997
all 10998
* 5 7521
+ 59 10883
= 11000 11001
ind 72
* 17 7489
= 11004 1
= 69 1
+ 59 0
+ 69 0
= 11008 10929
refl 11007
law 11010
subst 11009 0 10883 10898 11011
= 1 11008
add0 59
law 11014
subst 11013 11007 59 11015 11011
subst 11006 11007 11001 11012 11016
= 11004 70
refl 11000
law 11019
subst 11018 7521 1 7525 11020
subst 11005 59 11001 11017 11021
mp 11002 11003 11022
* 112 10085
= 11024 1
* 17 9
s 18
* 112 11027
= 11028 1
+ 68 17
* 112 18
+ 11031 112
= 11032 1
+ 71 17
+ 348 148
+ 11035 112
= 11036 1
+ 70 17
+ 69 11038
+ 148 112
+ 348 11040
+ 348 1
= 11041 11042
* 112 6
= 1 11044
mulS 17 1
law 11046
refl 10995
law 11048
subst 11045 10995 11038 11047 11049
refl 11039
law 11051
subst 11043 11038 10995 11050 11052
+ 11035 1
+ 348 10963
= 11054 11055
+ 5499 5
+ 11057 1
+ 5499 8
= 11058 11059
all 11060
spec 23 69 861
spec 11061 70 11062
spec 11056 17 11063
subst 11037 11039 10996 11053 11064
= 11032 2491
refl 11030
law 11067
subst 11066 68 71 861 11068
subst 11033 11034 10996 11065 11069
mulS 17 8
law 11071
subst 11029 11030 10996 11070 11072
= 11024 238
addS 5 1
law 11075
refl 10994
law 11077
subst 11074 10071 9 11076 11078
subst 11025 11026 10996 11073 11079
intro 11080
gen 11081
mp 10999 11023 11082
gen 11083
gen 11084
mp 75 10993 11085
intro 11086
= 10871 9075
imp 65 11088
all 11089
= 10877 48
ind 65
= 10883 1
* 0 5
= 1 11094
spec 49 1 861
refl 48
law 11097
subst 11095 48 0 11096 11098
subst 11093 0 48 11099 10888
mp 11091 11092 11100
= 10918 1
= 10915 1
+ 64 5
* 6 17
= 1 11105
spec 62 1 861
spec 61 5 11107
refl 9075
law 11109
subst 11106 9075 11104 11108 11110
= 10915 42
refl 10913
law 11113
subst 11112 59 64 861 11114
subst 11103 11104 9075 11111 11115
subst 11102 10913 9075 11116 10921
intro 11117
gen 11118
mp 11090 11101 11119
gen 11120
mp 67 11087 11121
intro 11122
* 6 193
+ 10871 193
= 11124 11125
imp 61 11126
all 11127
+ 10877 0
= 9198 11129
ind 61
= 9202 1
+ 10883 0
= 1 11133
add0 10877
law 11135
refl 11129
law 11137
subst 11134 11129 10877 11136 11138
subst 1056 10877 11129 11139 10891
subst 11132 0 11129 11140 9206
mp 11130 11131 11141
* 168 6
= 11143 1
+ 7744 168
= 11145 1
+ 60 6
+ 69 5
+ 11148 168
= 11149 1
+ 60 5
s 11151
+ 11148 17
s 11153
= 11154 1
+ 10913 1
s 11156
+ 10915 5
s 11158
= 11159 1
+ 10913 193
+ 10915 6
= 11162 10073
refl 11161
law 11164
subst 11163 10913 10871 10924 11165
= 1 11162
addS 10913 1
law 11168
subst 11167 11161 11157 11169 11165
subst 11160 11161 11125 11166 11170
= 11154 193
+ 11148 1
+ 10929 5
= 11173 11174
+ 445 1
+ 11042 5
= 11176 11177
all 11178
spec 29 59 861
spec 11179 1 11180
spec 11175 5 11181
refl 11152
law 11183
subst 11172 11151 11156 11182 11184
subst 11155 11157 11125 11171 11185
addS 60 5
law 11187
subst 11150 11152 11125 11186 11188
= 11145 10077
subst 11190 58 60 861 9329
subst 11146 11147 11125 11189 11191
mulS 6 1
law 11193
subst 11144 9327 11125 11192 11194
intro 11195
gen 11196
mp 11128 11142 11197
gen 11198
mp 63 11123 11199
intro 11200
* 51 193
= 11202 193
imp 56 11203
all 11204
* 51 0
= 11206 0
ind 56
mul0 51
law 11209
mp 11207 11208 11210
* 51 6
= 11212 1
+ 55 51
+ 2025 51
= 11215 1
+ 55 0
s 11217
+ 2025 0
s 11219
= 11220 1
s 55
s 2025
= 11223 193
refl 11222
law 11225
subst 11224 55 1 861 11226
= 11220 193
add0 55
law 11229
refl 11218
law 11231
subst 11228 11217 55 11230 11232
subst 11221 11222 193 11227 11233
addS 55 0
law 11235
subst 11216 11218 193 11234 11236
mulS 51 1
law 11238
subst 11213 11214 193 11237 11239
intro 11240
gen 11241
mp 11205 11211 11242
mp 57 11201 11243
intro 11244
= 4863 1
+ 10877 1
+ 10883 5
= 11248 1
= 11248 13
refl 11247
law 11251
subst 11250 10877 0 10888 11252
subst 11249 2 1 10857 11253
mulS 1 0
law 11255
subst 11246 11247 1 11254 11256
gen 11257
mp 54 11245 11258
intro 11259
* 0 193
= 11261 0
imp 49 11262
all 11263
* 0 0
= 11265 0
ind 49
mul0 0
law 11268
mp 11266 11267 11269
* 0 6
= 11271 1
+ 48 0
+ 11094 0
= 11274 1
add0 48
law 11276
subst 11275 48 0 861 11277
mulS 0 1
law 11279
subst 11272 11273 0 11278 11280
intro 11281
gen 11282
mp 11264 11270 11283
mp 50 11260 11284
intro 11285
= 113 25
imp 11287 1354
= 128 8
= 127 5
imp 11289 11290
all 11291
spec 40 17 861
spec 11292 5 11293
spec 11288 1 11294
= 135 1
= 10133 1
spec 14 5 7517
subst 11297 13 8 11298 861
subst 11296 42 8 11299 10169
mp 36 11295 11300
intro 11301
gen 11302
gen 11303
gen 11304
mp 47 11286 11305
intro 11306
+ 17 193
= 11308 10071
imp 11309 37
imp 38 11310
all 11311
= 7489 7521
imp 11313 104
ind 38
subst 10837 7521 1 7525 861
subst 902 7489 1 11316 10090
intro 11317
mp 11314 11315 11318
= 10128 9
inj 25 8
law 11321
+ 112 6
= 11323 1
subst 11324 10071 9 11076 861
= 1 11323
addS 17 1
law 11327
refl 11308
law 11329
subst 11326 11308 10128 11328 11330
subst 10131 11308 9 11325 11331
mp 11320 11322 11332
mp 36 861 11333
intro 11334
intro 11335
gen 11336
mp 11312 11319 11337
gen 11338
gen 11339
mp 41 11307 11340
intro 11341
+ 112 18
= 11343 1
+ 10952 5
= 11345 1
+ 819 1
+ 1666 1
= 11348 5574
spec 4770 17 4771
spec 11349 1 11350
= 11345 13
spec 2492 5 2493
refl 19
law 11354
subst 11352 18 819 11353 11355
subst 11346 11347 31 11351 11356
= 1 11345
+ 10952 1
= 11359 5573
spec 5598 5 5599
spec 11360 1 11361
subst 11358 19 20 11362 11355
subst 11344 19 31 11357 11363
gen 11364
gen 11365
gen 11366
mp 35 11342 11367
intro 11368
+ 17 13
+ 135 17
= 1 11371
spec 5598 1 5599
spec 4769 5 11373
refl 26
law 11375
subst 11372 26 11370 11374 11376
= 11343 113
refl 20
law 11379
subst 11378 8 13 5079 11380
subst 11344 11370 26 11377 11381
subst 11346 20 26 11382 11362
gen 11383
gen 11384
gen 11385
mp 30 11369 11386
intro 11387
+ 18 193
+ 17 10071
= 11389 11390
imp 21 11391
all 11392
+ 8 0
+ 5 7521
= 11394 11395
ind 21
+ 18 0
= 11398 1
= 18 25
= 1 7489
refl 7521
law 11402
subst 11401 7521 1 7525 11403
refl 8
law 11405
subst 11400 1 7521 11404 11406
add0 8
law 11408
subst 11399 8 11395 11407 11409
mp 11396 11397 11410
+ 10952 6
= 11412 1
s 19
s 11345
= 11415 1
s 20
s 11343
= 11418 1
+ 17 9
+ 112 11027
= 11421 113
= 1 10085
subst 11423 10071 9 11076 10101
refl 11420
law 11425
subst 11422 9 10071 11424 11426
= 1 11421
addS 17 8
law 11429
subst 11428 11420 11417 11430 11426
subst 11419 11420 11390 11427 11431
= 11415 193
refl 11414
law 11434
subst 11433 19 20 861 11435
subst 11416 11417 11390 11432 11436
addS 18 1
law 11438
subst 11413 11414 11390 11437 11439
intro 11440
gen 11441
mp 11393 11411 11442
gen 11443
gen 11444
mp 24 11388 11445
intro 11446
= 10071 7459
imp 14 11448
all 11449
= 7521 2
ind 14
+ 0 5
= 1 11453
refl 2
law 11455
subst 11454 2 1 10857 11456
subst 10835 1 2 11457 7525
mp 11451 11452 11458
= 11027 1
s 13
= 1 7462
spec 11 1 861
spec 10 5 11463
subst 11462 7459 11461 11464 7537
= 11027 193
refl 9
law 11467
subst 11466 8 13 861 11468
subst 11460 11461 7459 11465 11469
subst 10086 9 7459 11470 11076
intro 11471
gen 11472
mp 11450 11459 11473
gen 11474
mp 16 11447 11475
intro 11476
+ 6 193
s 10071
= 11478 11479
imp 10 11480
all 11481
+ 193 0
= 11483 7522
ind 10
+ 6 0
= 11486 1
subst 10024 1 7521 11404 10047
add0 193
law 11489
subst 11487 193 7522 11488 11490
mp 11484 11485 11491
+ 168 6
= 11493 1
s 7
s 7465
= 11496 1
s 9
s 11027
= 11499 193
refl 11498
law 11501
subst 11500 9 10071 11424 11502
= 11496 193
refl 11495
law 11505
subst 11504 7 9 861 11506
subst 11497 11498 11479 11503 11507
addS 6 1
law 11509
subst 11494 11495 11479 11508 11510
intro 11511
gen 11512
mp 11482 11492 11513
gen 11514
mp 12 11477 11515
intro 11516
+ 0 193
= 11518 193
imp 3 11519
all 11520
+ 0 0
= 11522 0
ind 3
add0 0
law 11525
mp 11523 11524 11526
+ 0 6
= 11528 1
s 2
s 11453
= 11531 193
refl 11530
law 11533
subst 11532 2 1 861 11534
addS 0 1
law 11536
subst 11529 11530 193 11535 11537
intro 11538
gen 11539
mp 11521 11527 11540
mp 4 11517 11541"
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
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (n10 + ((Nat.succ 0) * n8))) + n11) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n10 + ((Nat.succ 0) * n8)))) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n10 + n9)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + (n10 + n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (n5 = n6))))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (n10 + ((Nat.succ 0) * n8))) + n11) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n10 + ((Nat.succ 0) * n8)))))) ∧ ((∃ n11 : Nat, (((Nat.succ (n10 + n9)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + (n10 + n9))))))))))))) → (n5 = n6)))))))))))))) :=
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
