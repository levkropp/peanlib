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
v n10
* 83 85
s 86
= 84 87
imp 88 10
all 89
imp 90 10
v n11
* 2 87
+ 93 82
= 92 94
imp 95 10
all 96
imp 97 10
imp 98 10
imp 91 99
imp 100 10
* 83 40
s 102
= 84 103
imp 104 10
all 105
imp 106 10
v n9
* 2 103
+ 109 82
= 108 110
imp 111 10
all 112
imp 113 10
imp 114 10
imp 107 115
imp 116 10
s 83
+ 118 2
* 83 26
s 120
= 119 121
imp 122 10
all 123
imp 124 10
* 2 121
+ 126 83
= 33 127
imp 128 10
all 129
imp 130 10
imp 131 10
imp 125 132
imp 133 10
v n5
s 135
* 136 85
s 137
= 3 138
imp 139 10
all 140
imp 141 10
* 2 138
+ 143 0
= 92 144
imp 145 10
all 146
imp 147 10
imp 148 10
imp 142 149
imp 150 10
* 136 40
s 152
= 25 153
imp 154 10
all 155
imp 156 10
* 2 153
+ 158 14
= 108 159
imp 160 10
all 161
imp 162 10
imp 163 10
imp 157 164
imp 165 10
* 136 26
s 167
= 32 168
imp 169 10
all 170
imp 171 10
* 2 168
+ 173 6
= 33 174
imp 175 10
all 176
imp 177 10
imp 178 10
imp 172 179
imp 180 10
+ 5 2
= 182 108
imp 183 10
all 184
imp 185 10
v n14
* 5 187
s 188
= 3 189
imp 190 10
all 191
imp 192 10
v n15
* 2 189
+ 195 0
= 194 196
imp 197 10
all 198
imp 199 10
imp 200 10
imp 193 201
imp 202 10
v n12
* 5 204
s 205
= 25 206
imp 207 10
all 208
imp 209 10
v n13
* 2 206
+ 212 14
= 211 213
imp 214 10
all 215
imp 216 10
imp 217 10
imp 210 218
imp 219 10
* 5 85
s 221
= 32 222
imp 223 10
all 224
imp 225 10
* 2 222
+ 227 6
= 92 228
imp 229 10
all 230
imp 231 10
imp 232 10
imp 226 233
imp 234 10
* 108 4
+ 6 236
s 237
+ 238 2
s 136
* 240 194
s 241
= 239 242
imp 243 10
all 244
imp 245 10
v n16
* 2 242
+ 248 237
= 247 249
imp 250 10
all 251
imp 252 10
imp 253 10
imp 246 254
imp 255 10
* 108 0
+ 6 257
s 258
+ 259 2
* 240 211
s 261
= 260 262
imp 263 10
all 264
imp 265 10
* 2 262
+ 267 258
= 187 268
imp 269 10
all 270
imp 271 10
imp 272 10
imp 266 273
imp 274 10
* 14 108
s 276
+ 277 2
* 240 92
s 279
= 278 280
imp 281 10
all 282
imp 283 10
* 2 280
+ 285 276
= 204 286
imp 287 10
all 288
imp 289 10
imp 290 10
imp 284 291
imp 292 10
imp 293 10
imp 275 294
imp 295 10
imp 296 10
imp 256 297
imp 298 10
imp 299 10
all 300
imp 301 10
imp 235 302
imp 220 303
imp 203 304
imp 186 305
all 306
all 307
all 308
all 309
= 14 6
imp 310 311
imp 181 312
imp 166 313
imp 151 314
imp 134 315
imp 117 316
imp 101 317
all 318
all 319
all 320
all 321
all 322
all 323
all 324
all 325
all 326
all 327
all 328
imp 329 10
imp 81 330
imp 331 10"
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
v n11
* 51 717
s 718
= 562 719
imp 720 89
all 721
imp 722 89
v n12
* 1 719
+ 725 127
= 724 726
imp 727 89
all 728
imp 729 89
imp 730 89
imp 723 731
imp 732 89
v n9
* 51 734
s 735
= 216 736
imp 737 89
all 738
imp 739 89
v n10
* 1 736
+ 742 0
= 741 743
imp 744 89
all 745
imp 746 89
imp 747 89
imp 740 748
imp 749 89
s 51
+ 751 1
* 51 519
s 753
= 752 754
imp 755 89
all 756
imp 757 89
* 1 754
+ 759 51
= 690 760
imp 761 89
all 762
imp 763 89
imp 764 89
imp 758 765
imp 766 89
s 512
* 768 717
s 769
= 665 770
imp 771 89
all 772
imp 773 89
* 1 770
+ 775 112
= 724 776
imp 777 89
all 778
imp 779 89
imp 780 89
imp 774 781
imp 782 89
* 768 734
s 784
= 169 785
imp 786 89
all 787
imp 788 89
* 1 785
+ 790 17
= 741 791
imp 792 89
all 793
imp 794 89
imp 795 89
imp 789 796
imp 797 89
* 768 519
s 799
= 7 800
imp 801 89
all 802
imp 803 89
* 1 800
+ 805 5
= 690 806
imp 807 89
all 808
imp 809 89
imp 810 89
imp 804 811
imp 812 89
= 562 741
imp 814 89
all 815
imp 816 89
v n15
* 561 818
s 819
= 665 820
imp 821 89
all 822
imp 823 89
v n16
* 1 820
+ 826 112
= 825 827
imp 828 89
all 829
imp 830 89
imp 831 89
imp 824 832
imp 833 89
v n13
* 561 835
s 836
= 169 837
imp 838 89
all 839
imp 840 89
v n14
* 1 837
+ 843 17
= 842 844
imp 845 89
all 846
imp 847 89
imp 848 89
imp 841 849
imp 850 89
* 561 717
s 852
= 7 853
imp 854 89
all 855
imp 856 89
* 1 853
+ 858 5
= 724 859
imp 860 89
all 861
imp 862 89
imp 863 89
imp 857 864
imp 865 89
* 741 127
+ 5 867
s 868
+ 869 1
s 563
* 871 825
s 872
= 870 873
imp 874 89
all 875
imp 876 89
v n17
* 1 873
+ 879 868
= 878 880
imp 881 89
all 882
imp 883 89
imp 884 89
imp 877 885
imp 886 89
* 741 112
+ 5 888
s 889
+ 890 1
* 871 842
s 892
= 891 893
imp 894 89
all 895
imp 896 89
* 1 893
+ 898 889
= 818 899
imp 900 89
all 901
imp 902 89
imp 903 89
imp 897 904
imp 905 89
* 17 741
s 907
+ 908 1
* 871 724
s 910
= 909 911
imp 912 89
all 913
imp 914 89
* 1 911
+ 916 907
= 835 917
imp 918 89
all 919
imp 920 89
imp 921 89
imp 915 922
imp 923 89
imp 924 89
imp 906 925
imp 926 89
imp 927 89
imp 887 928
imp 929 89
imp 930 89
all 931
imp 932 89
imp 866 933
imp 851 934
imp 834 935
imp 817 936
all 937
all 938
all 939
all 940
* 1 112
+ 5 942
= 17 943
imp 941 944
imp 813 945
imp 798 946
imp 783 947
imp 767 948
imp 750 949
imp 733 950
all 951
all 952
all 953
all 954
all 955
all 956
all 957
all 958
all 959
all 960
all 961
all 962
* 51 741
s 964
= 216 965
imp 966 89
all 967
imp 968 89
* 1 965
+ 970 0
= 717 971
imp 972 89
all 973
imp 974 89
imp 975 89
imp 969 976
imp 977 89
* 51 690
s 979
= 216 980
imp 981 89
all 982
imp 983 89
* 1 980
+ 985 0
= 734 986
imp 987 89
all 988
imp 989 89
imp 990 89
imp 984 991
imp 992 89
* 51 512
s 994
= 752 995
imp 996 89
all 997
imp 998 89
* 1 995
+ 1000 51
= 519 1001
imp 1002 89
all 1003
imp 1004 89
imp 1005 89
imp 999 1006
imp 1007 89
* 563 741
s 1009
= 665 1010
imp 1011 89
all 1012
imp 1013 89
* 1 1010
+ 1015 112
= 717 1016
imp 1017 89
all 1018
imp 1019 89
imp 1020 89
imp 1014 1021
imp 1022 89
* 563 690
s 1024
= 169 1025
imp 1026 89
all 1027
imp 1028 89
* 1 1025
+ 1030 17
= 734 1031
imp 1032 89
all 1033
imp 1034 89
imp 1035 89
imp 1029 1036
imp 1037 89
* 563 512
s 1039
= 7 1040
imp 1041 89
all 1042
imp 1043 89
* 1 1040
+ 1045 5
= 519 1046
imp 1047 89
all 1048
imp 1049 89
imp 1050 89
imp 1044 1051
imp 1052 89
= 562 734
imp 1054 89
all 1055
imp 1056 89
* 561 842
s 1058
= 665 1059
imp 1060 89
all 1061
imp 1062 89
* 1 1059
+ 1064 112
= 818 1065
imp 1066 89
all 1067
imp 1068 89
imp 1069 89
imp 1063 1070
imp 1071 89
* 561 724
s 1073
= 169 1074
imp 1075 89
all 1076
imp 1077 89
* 1 1074
+ 1079 17
= 835 1080
imp 1081 89
all 1082
imp 1083 89
imp 1084 89
imp 1078 1085
imp 1086 89
* 561 741
s 1088
= 7 1089
imp 1090 89
all 1091
imp 1092 89
* 1 1089
+ 1094 5
= 717 1095
imp 1096 89
all 1097
imp 1098 89
imp 1099 89
imp 1093 1100
imp 1101 89
* 734 127
+ 5 1103
s 1104
+ 1105 1
* 871 818
s 1107
= 1106 1108
imp 1109 89
all 1110
imp 1111 89
* 1 1108
+ 1113 1104
= 825 1114
imp 1115 89
all 1116
imp 1117 89
imp 1118 89
imp 1112 1119
imp 1120 89
* 734 112
+ 5 1122
s 1123
+ 1124 1
* 871 835
s 1126
= 1125 1127
imp 1128 89
all 1129
imp 1130 89
* 1 1127
+ 1132 1123
= 842 1133
imp 1134 89
all 1135
imp 1136 89
imp 1137 89
imp 1131 1138
imp 1139 89
* 17 734
s 1141
+ 1142 1
* 871 717
s 1144
= 1143 1145
imp 1146 89
all 1147
imp 1148 89
* 1 1145
+ 1150 1141
= 724 1151
imp 1152 89
all 1153
imp 1154 89
imp 1155 89
imp 1149 1156
imp 1157 89
imp 1158 89
imp 1140 1159
imp 1160 89
imp 1161 89
imp 1121 1162
imp 1163 89
imp 1164 89
all 1165
imp 1166 89
imp 1102 1167
imp 1087 1168
imp 1072 1169
imp 1057 1170
all 1171
all 1172
all 1173
all 1174
imp 1175 37
imp 1053 1176
imp 1038 1177
imp 1023 1178
imp 1008 1179
imp 993 1180
imp 978 1181
all 1182
all 1183
all 1184
all 1185
all 1186
all 1187
all 1188
all 1189
all 1190
all 1191
all 1192
hyp
mp 716 1194 1194
mp 1193 1195 1194
intro 1196
intro 1197
= 112 1
* 1 0
+ 5 1200
* 5 0
+ 17 1202
= 1203 1
+ 5 0
add0 5
law 1206
= 1203 25
mul0 1
law 1209
refl 1201
law 1211
subst 1208 1200 0 1210 1212
subst 1204 1205 5 1207 1213
= 216 719
imp 1215 89
all 1216
imp 1217 89
+ 725 0
= 724 1219
imp 1220 89
all 1221
imp 1222 89
imp 1223 89
imp 1218 1224
imp 1225 89
= 562 770
imp 1227 89
all 1228
imp 1229 89
+ 775 127
= 724 1231
imp 1232 89
all 1233
imp 1234 89
imp 1235 89
imp 1230 1236
imp 1237 89
= 665 785
imp 1239 89
all 1240
imp 1241 89
+ 790 112
= 741 1243
imp 1244 89
all 1245
imp 1246 89
imp 1247 89
imp 1242 1248
imp 1249 89
+ 17 1200
= 112 1251
imp 941 1252
imp 813 1253
imp 1250 1254
imp 1238 1255
imp 767 1256
imp 750 1257
imp 1226 1258
* 51 724
s 1260
= 216 1261
imp 1262 89
all 1263
imp 1264 89
* 1 1261
+ 1266 0
= 835 1267
imp 1268 89
all 1269
imp 1270 89
imp 1271 89
imp 1265 1272
imp 1273 89
= 752 980
imp 1275 89
all 1276
imp 1277 89
+ 985 51
= 734 1279
imp 1280 89
all 1281
imp 1282 89
imp 1283 89
imp 1278 1284
imp 1285 89
+ 563 1
s 519
* 1288 724
s 1289
= 1287 1290
imp 1291 89
all 1292
imp 1293 89
* 1 1290
+ 1295 364
= 835 1296
imp 1297 89
all 1298
imp 1299 89
imp 1300 89
imp 1294 1301
imp 1302 89
* 1288 741
s 1304
= 169 1305
imp 1306 89
all 1307
imp 1308 89
* 1 1305
+ 1310 17
= 717 1311
imp 1312 89
all 1313
imp 1314 89
imp 1315 89
imp 1309 1316
imp 1317 89
* 1288 690
s 1319
= 7 1320
imp 1321 89
all 1322
imp 1323 89
* 1 1320
+ 1325 5
= 734 1326
imp 1327 89
all 1328
imp 1329 89
imp 1330 89
imp 1324 1331
imp 1332 89
= 562 717
imp 1334 89
all 1335
imp 1336 89
* 561 825
s 1338
= 665 1339
imp 1340 89
all 1341
imp 1342 89
* 1 1339
+ 1344 112
= 878 1345
imp 1346 89
all 1347
imp 1348 89
imp 1349 89
imp 1343 1350
imp 1351 89
= 169 1059
imp 1353 89
all 1354
imp 1355 89
+ 1064 17
= 818 1357
imp 1358 89
all 1359
imp 1360 89
imp 1361 89
imp 1356 1362
imp 1363 89
= 7 1074
imp 1365 89
all 1366
imp 1367 89
+ 1079 5
= 835 1369
imp 1370 89
all 1371
imp 1372 89
imp 1373 89
imp 1368 1374
imp 1375 89
* 717 127
+ 5 1377
s 1378
+ 1379 1
* 871 878
s 1381
= 1380 1382
imp 1383 89
all 1384
imp 1385 89
v n18
* 1 1382
+ 1388 1378
= 1387 1389
imp 1390 89
all 1391
imp 1392 89
imp 1393 89
imp 1386 1394
imp 1395 89
* 717 112
+ 5 1397
s 1398
+ 1399 1
= 1400 1108
imp 1401 89
all 1402
imp 1403 89
+ 1113 1398
= 825 1405
imp 1406 89
all 1407
imp 1408 89
imp 1409 89
imp 1404 1410
imp 1411 89
* 17 717
s 1413
+ 1414 1
= 1415 1127
imp 1416 89
all 1417
imp 1418 89
+ 1132 1413
= 842 1420
imp 1421 89
all 1422
imp 1423 89
imp 1424 89
imp 1419 1425
imp 1426 89
imp 1427 89
imp 1412 1428
imp 1429 89
imp 1430 89
imp 1396 1431
imp 1432 89
imp 1433 89
all 1434
imp 1435 89
imp 1376 1436
imp 1364 1437
imp 1352 1438
imp 1337 1439
all 1440
all 1441
all 1442
all 1443
= 127 1201
imp 1444 1445
imp 1333 1446
imp 1318 1447
imp 1303 1448
imp 1286 1449
imp 978 1450
imp 1274 1451
all 1452
* 51 835
s 1454
= 216 1455
imp 1456 89
all 1457
imp 1458 89
* 1 1455
+ 1460 0
= 842 1461
imp 1462 89
all 1463
imp 1464 89
imp 1465 89
imp 1459 1466
imp 1467 89
= 752 736
imp 1469 89
all 1470
imp 1471 89
+ 742 51
= 741 1473
imp 1474 89
all 1475
imp 1476 89
imp 1477 89
imp 1472 1478
imp 1479 89
s 690
* 1481 835
s 1482
= 665 1483
imp 1484 89
all 1485
imp 1486 89
* 1 1483
+ 1488 112
= 842 1489
imp 1490 89
all 1491
imp 1492 89
imp 1493 89
imp 1487 1494
imp 1495 89
* 1481 717
s 1497
= 169 1498
imp 1499 89
all 1500
imp 1501 89
* 1 1498
+ 1503 17
= 724 1504
imp 1505 89
all 1506
imp 1507 89
imp 1508 89
imp 1502 1509
imp 1510 89
* 1481 734
s 1512
= 7 1513
imp 1514 89
all 1515
imp 1516 89
* 1 1513
+ 1518 5
= 741 1519
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
imp 1517 1524
imp 1525 89
= 562 724
imp 1527 89
all 1528
imp 1529 89
* 561 878
s 1531
= 665 1532
imp 1533 89
all 1534
imp 1535 89
* 1 1532
+ 1537 112
= 1387 1538
imp 1539 89
all 1540
imp 1541 89
imp 1542 89
imp 1536 1543
imp 1544 89
= 169 820
imp 1546 89
all 1547
imp 1548 89
+ 826 17
= 825 1550
imp 1551 89
all 1552
imp 1553 89
imp 1554 89
imp 1549 1555
imp 1556 89
= 7 837
imp 1558 89
all 1559
imp 1560 89
+ 843 5
= 842 1562
imp 1563 89
all 1564
imp 1565 89
imp 1566 89
imp 1561 1567
imp 1568 89
* 724 127
+ 5 1570
s 1571
+ 1572 1
* 871 1387
s 1574
= 1573 1575
imp 1576 89
all 1577
imp 1578 89
v n19
* 1 1575
+ 1581 1571
= 1580 1582
imp 1583 89
all 1584
imp 1585 89
imp 1586 89
imp 1579 1587
imp 1588 89
* 724 112
+ 5 1590
s 1591
+ 1592 1
= 1593 873
imp 1594 89
all 1595
imp 1596 89
+ 879 1591
= 878 1598
imp 1599 89
all 1600
imp 1601 89
imp 1602 89
imp 1597 1603
imp 1604 89
* 17 724
s 1606
+ 1607 1
= 1608 893
imp 1609 89
all 1610
imp 1611 89
+ 898 1606
= 818 1613
imp 1614 89
all 1615
imp 1616 89
imp 1617 89
imp 1612 1618
imp 1619 89
imp 1620 89
imp 1605 1621
imp 1622 89
imp 1623 89
imp 1589 1624
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
imp 1569 1629
imp 1557 1630
imp 1545 1631
imp 1530 1632
all 1633
all 1634
all 1635
all 1636
= 17 1201
imp 1637 1638
imp 1526 1639
imp 1511 1640
imp 1496 1641
imp 1480 1642
imp 1226 1643
imp 1468 1644
all 1645
all 1646
* 51 842
s 1648
= 562 1649
imp 1650 89
all 1651
imp 1652 89
* 1 1649
+ 1654 127
= 818 1655
imp 1656 89
all 1657
imp 1658 89
imp 1659 89
imp 1653 1660
imp 1661 89
= 752 965
imp 1663 89
all 1664
imp 1665 89
+ 970 51
= 717 1667
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
imp 1666 1672
imp 1673 89
s 734
* 1675 842
s 1676
= 665 1677
imp 1678 89
all 1679
imp 1680 89
* 1 1677
+ 1682 112
= 818 1683
imp 1684 89
all 1685
imp 1686 89
imp 1687 89
imp 1681 1688
imp 1689 89
* 1675 724
s 1691
= 169 1692
imp 1693 89
all 1694
imp 1695 89
* 1 1692
+ 1697 17
= 835 1698
imp 1699 89
all 1700
imp 1701 89
imp 1702 89
imp 1696 1703
imp 1704 89
* 1675 741
s 1706
= 7 1707
imp 1708 89
all 1709
imp 1710 89
* 1 1707
+ 1712 5
= 717 1713
imp 1714 89
all 1715
imp 1716 89
imp 1717 89
imp 1711 1718
imp 1719 89
= 562 835
imp 1721 89
all 1722
imp 1723 89
* 561 1387
s 1725
= 665 1726
imp 1727 89
all 1728
imp 1729 89
* 1 1726
+ 1731 112
= 1580 1732
imp 1733 89
all 1734
imp 1735 89
imp 1736 89
imp 1730 1737
imp 1738 89
= 169 1339
imp 1740 89
all 1741
imp 1742 89
+ 1344 17
= 878 1744
imp 1745 89
all 1746
imp 1747 89
imp 1748 89
imp 1743 1749
imp 1750 89
= 7 1059
imp 1752 89
all 1753
imp 1754 89
+ 1064 5
= 818 1756
imp 1757 89
all 1758
imp 1759 89
imp 1760 89
imp 1755 1761
imp 1762 89
* 835 127
+ 5 1764
s 1765
+ 1766 1
* 871 1580
s 1768
= 1767 1769
imp 1770 89
all 1771
imp 1772 89
v n20
* 1 1769
+ 1775 1765
= 1774 1776
imp 1777 89
all 1778
imp 1779 89
imp 1780 89
imp 1773 1781
imp 1782 89
* 835 112
+ 5 1784
s 1785
+ 1786 1
= 1787 1382
imp 1788 89
all 1789
imp 1790 89
+ 1388 1785
= 1387 1792
imp 1793 89
all 1794
imp 1795 89
imp 1796 89
imp 1791 1797
imp 1798 89
* 17 835
s 1800
+ 1801 1
= 1802 1108
imp 1803 89
all 1804
imp 1805 89
+ 1113 1800
= 825 1807
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
imp 1806 1812
imp 1813 89
imp 1814 89
imp 1799 1815
imp 1816 89
imp 1817 89
imp 1783 1818
imp 1819 89
imp 1820 89
all 1821
imp 1822 89
imp 1763 1823
imp 1751 1824
imp 1739 1825
imp 1724 1826
all 1827
all 1828
all 1829
all 1830
imp 1831 944
imp 1720 1832
imp 1705 1833
imp 1690 1834
imp 1674 1835
imp 1274 1836
imp 1662 1837
all 1838
all 1839
all 1840
* 51 818
s 1842
= 562 1843
imp 1844 89
all 1845
imp 1846 89
* 1 1843
+ 1848 127
= 825 1849
imp 1850 89
all 1851
imp 1852 89
imp 1853 89
imp 1847 1854
imp 1855 89
= 752 719
imp 1857 89
all 1858
imp 1859 89
+ 725 51
= 724 1861
imp 1862 89
all 1863
imp 1864 89
imp 1865 89
imp 1860 1866
imp 1867 89
s 741
* 1869 818
s 1870
= 665 1871
imp 1872 89
all 1873
imp 1874 89
* 1 1871
+ 1876 112
= 825 1877
imp 1878 89
all 1879
imp 1880 89
imp 1881 89
imp 1875 1882
imp 1883 89
* 1869 835
s 1885
= 169 1886
imp 1887 89
all 1888
imp 1889 89
* 1 1886
+ 1891 17
= 842 1892
imp 1893 89
all 1894
imp 1895 89
imp 1896 89
imp 1890 1897
imp 1898 89
* 1869 717
s 1900
= 7 1901
imp 1902 89
all 1903
imp 1904 89
* 1 1901
+ 1906 5
= 724 1907
imp 1908 89
all 1909
imp 1910 89
imp 1911 89
imp 1905 1912
imp 1913 89
= 562 842
imp 1915 89
all 1916
imp 1917 89
* 561 1580
s 1919
= 665 1920
imp 1921 89
all 1922
imp 1923 89
* 1 1920
+ 1925 112
= 1774 1926
imp 1927 89
all 1928
imp 1929 89
imp 1930 89
imp 1924 1931
imp 1932 89
= 169 1532
imp 1934 89
all 1935
imp 1936 89
+ 1537 17
= 1387 1938
imp 1939 89
all 1940
imp 1941 89
imp 1942 89
imp 1937 1943
imp 1944 89
= 7 820
imp 1946 89
all 1947
imp 1948 89
+ 826 5
= 825 1950
imp 1951 89
all 1952
imp 1953 89
imp 1954 89
imp 1949 1955
imp 1956 89
* 871 1774
s 1958
= 870 1959
imp 1960 89
all 1961
imp 1962 89
v n21
* 1 1959
+ 1965 868
= 1964 1966
imp 1967 89
all 1968
imp 1969 89
imp 1970 89
imp 1963 1971
imp 1972 89
= 891 1575
imp 1974 89
all 1975
imp 1976 89
+ 1581 889
= 1580 1978
imp 1979 89
all 1980
imp 1981 89
imp 1982 89
imp 1977 1983
imp 1984 89
= 909 873
imp 1986 89
all 1987
imp 1988 89
+ 879 907
= 878 1990
imp 1991 89
all 1992
imp 1993 89
imp 1994 89
imp 1989 1995
imp 1996 89
imp 1997 89
imp 1985 1998
imp 1999 89
imp 2000 89
imp 1973 2001
imp 2002 89
imp 2003 89
all 2004
imp 2005 89
imp 1957 2006
imp 1945 2007
imp 1933 2008
imp 1918 2009
all 2010
all 2011
all 2012
all 2013
imp 2014 944
imp 1914 2015
imp 1899 2016
imp 1884 2017
imp 1868 2018
imp 1468 2019
imp 1856 2020
all 2021
all 2022
all 2023
all 2024
* 51 825
s 2026
= 562 2027
imp 2028 89
all 2029
imp 2030 89
* 1 2027
+ 2032 127
= 878 2033
imp 2034 89
all 2035
imp 2036 89
imp 2037 89
imp 2031 2038
imp 2039 89
= 216 1649
imp 2041 89
all 2042
imp 2043 89
+ 1654 0
= 818 2045
imp 2046 89
all 2047
imp 2048 89
imp 2049 89
imp 2044 2050
imp 2051 89
= 752 1261
imp 2053 89
all 2054
imp 2055 89
+ 1266 51
= 835 2057
imp 2058 89
all 2059
imp 2060 89
imp 2061 89
imp 2056 2062
imp 2063 89
* 768 825
s 2065
= 665 2066
imp 2067 89
all 2068
imp 2069 89
* 1 2066
+ 2071 112
= 878 2072
imp 2073 89
all 2074
imp 2075 89
imp 2076 89
imp 2070 2077
imp 2078 89
* 768 842
s 2080
= 169 2081
imp 2082 89
all 2083
imp 2084 89
* 1 2081
+ 2086 17
= 818 2087
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
imp 2085 2092
imp 2093 89
* 768 724
s 2095
= 7 2096
imp 2097 89
all 2098
imp 2099 89
* 1 2096
+ 2101 5
= 835 2102
imp 2103 89
all 2104
imp 2105 89
imp 2106 89
imp 2100 2107
imp 2108 89
* 561 1774
s 2110
= 665 2111
imp 2112 89
all 2113
imp 2114 89
* 1 2111
+ 2116 112
= 1964 2117
imp 2118 89
all 2119
imp 2120 89
imp 2121 89
imp 2115 2122
imp 2123 89
= 169 1726
imp 2125 89
all 2126
imp 2127 89
+ 1731 17
= 1580 2129
imp 2130 89
all 2131
imp 2132 89
imp 2133 89
imp 2128 2134
imp 2135 89
= 7 1339
imp 2137 89
all 2138
imp 2139 89
+ 1344 5
= 878 2141
imp 2142 89
all 2143
imp 2144 89
imp 2145 89
imp 2140 2146
imp 2147 89
* 871 1964
s 2149
= 870 2150
imp 2151 89
all 2152
imp 2153 89
v n22
* 1 2150
+ 2156 868
= 2155 2157
imp 2158 89
all 2159
imp 2160 89
imp 2161 89
imp 2154 2162
imp 2163 89
= 891 1769
imp 2165 89
all 2166
imp 2167 89
+ 1775 889
= 1774 2169
imp 2170 89
all 2171
imp 2172 89
imp 2173 89
imp 2168 2174
imp 2175 89
= 909 1382
imp 2177 89
all 2178
imp 2179 89
+ 1388 907
= 1387 2181
imp 2182 89
all 2183
imp 2184 89
imp 2185 89
imp 2180 2186
imp 2187 89
imp 2188 89
imp 2176 2189
imp 2190 89
imp 2191 89
imp 2164 2192
imp 2193 89
imp 2194 89
all 2195
imp 2196 89
imp 2148 2197
imp 2136 2198
imp 2124 2199
imp 817 2200
all 2201
all 2202
all 2203
all 2204
imp 2205 944
imp 2109 2206
imp 2094 2207
imp 2079 2208
imp 2064 2209
imp 2052 2210
imp 2040 2211
all 2212
all 2213
all 2214
all 2215
all 2216
* 51 878
s 2218
= 562 2219
imp 2220 89
all 2221
imp 2222 89
* 1 2219
+ 2224 127
= 1387 2225
imp 2226 89
all 2227
imp 2228 89
imp 2229 89
imp 2223 2230
imp 2231 89
= 216 1843
imp 2233 89
all 2234
imp 2235 89
+ 1848 0
= 825 2237
imp 2238 89
all 2239
imp 2240 89
imp 2241 89
imp 2236 2242
imp 2243 89
= 842 760
imp 2245 89
all 2246
imp 2247 89
imp 2248 89
imp 758 2249
imp 2250 89
* 768 878
s 2252
= 665 2253
imp 2254 89
all 2255
imp 2256 89
* 1 2253
+ 2258 112
= 1387 2259
imp 2260 89
all 2261
imp 2262 89
imp 2263 89
imp 2257 2264
imp 2265 89
* 768 818
s 2267
= 169 2268
imp 2269 89
all 2270
imp 2271 89
* 1 2268
+ 2273 17
= 825 2274
imp 2275 89
all 2276
imp 2277 89
imp 2278 89
imp 2272 2279
imp 2280 89
= 842 806
imp 2282 89
all 2283
imp 2284 89
imp 2285 89
imp 804 2286
imp 2287 89
* 561 1964
s 2289
= 665 2290
imp 2291 89
all 2292
imp 2293 89
* 1 2290
+ 2295 112
= 2155 2296
imp 2297 89
all 2298
imp 2299 89
imp 2300 89
imp 2294 2301
imp 2302 89
= 169 1920
imp 2304 89
all 2305
imp 2306 89
+ 1925 17
= 1774 2308
imp 2309 89
all 2310
imp 2311 89
imp 2312 89
imp 2307 2313
imp 2314 89
= 1387 859
imp 2316 89
all 2317
imp 2318 89
imp 2319 89
imp 857 2320
imp 2321 89
* 871 2155
s 2323
= 870 2324
imp 2325 89
all 2326
imp 2327 89
v n23
* 1 2324
+ 2330 868
= 2329 2331
imp 2332 89
all 2333
imp 2334 89
imp 2335 89
imp 2328 2336
imp 2337 89
= 891 1959
imp 2339 89
all 2340
imp 2341 89
+ 1965 889
= 1964 2343
imp 2344 89
all 2345
imp 2346 89
imp 2347 89
imp 2342 2348
imp 2349 89
= 1580 917
imp 2351 89
all 2352
imp 2353 89
imp 2354 89
imp 915 2355
imp 2356 89
imp 2357 89
imp 2350 2358
imp 2359 89
imp 2360 89
imp 2338 2361
imp 2362 89
imp 2363 89
all 2364
imp 2365 89
imp 2322 2366
imp 2315 2367
imp 2303 2368
imp 817 2369
all 2370
all 2371
all 2372
all 2373
imp 2374 944
imp 2288 2375
imp 2281 2376
imp 2266 2377
imp 2251 2378
imp 2244 2379
imp 2232 2380
all 2381
all 2382
all 2383
all 2384
all 2385
all 2386
* 51 1387
s 2388
= 562 2389
imp 2390 89
all 2391
imp 2392 89
* 1 2389
+ 2394 127
= 1580 2395
imp 2396 89
all 2397
imp 2398 89
imp 2399 89
imp 2393 2400
imp 2401 89
= 216 2027
imp 2403 89
all 2404
imp 2405 89
+ 2032 0
= 878 2407
imp 2408 89
all 2409
imp 2410 89
imp 2411 89
imp 2406 2412
imp 2413 89
* 768 1387
s 2415
= 665 2416
imp 2417 89
all 2418
imp 2419 89
* 1 2416
+ 2421 112
= 1580 2422
imp 2423 89
all 2424
imp 2425 89
imp 2426 89
imp 2420 2427
imp 2428 89
= 169 2066
imp 2430 89
all 2431
imp 2432 89
+ 2071 17
= 878 2434
imp 2435 89
all 2436
imp 2437 89
imp 2438 89
imp 2433 2439
imp 2440 89
* 561 2155
s 2442
= 665 2443
imp 2444 89
all 2445
imp 2446 89
* 1 2443
+ 2448 112
= 2329 2449
imp 2450 89
all 2451
imp 2452 89
imp 2453 89
imp 2447 2454
imp 2455 89
= 169 2111
imp 2457 89
all 2458
imp 2459 89
+ 2116 17
= 1964 2461
imp 2462 89
all 2463
imp 2464 89
imp 2465 89
imp 2460 2466
imp 2467 89
* 871 2329
s 2469
= 870 2470
imp 2471 89
all 2472
imp 2473 89
v n24
* 1 2470
+ 2476 868
= 2475 2477
imp 2478 89
all 2479
imp 2480 89
imp 2481 89
imp 2474 2482
imp 2483 89
= 891 2150
imp 2485 89
all 2486
imp 2487 89
+ 2156 889
= 2155 2489
imp 2490 89
all 2491
imp 2492 89
imp 2493 89
imp 2488 2494
imp 2495 89
imp 2496 925
imp 2497 89
imp 2498 89
imp 2484 2499
imp 2500 89
imp 2501 89
all 2502
imp 2503 89
imp 866 2504
imp 2468 2505
imp 2456 2506
imp 817 2507
all 2508
all 2509
all 2510
all 2511
imp 2512 944
imp 813 2513
imp 2441 2514
imp 2429 2515
imp 767 2516
imp 2414 2517
imp 2402 2518
all 2519
all 2520
all 2521
all 2522
all 2523
all 2524
all 2525
* 51 1580
s 2527
= 562 2528
imp 2529 89
all 2530
imp 2531 89
* 1 2528
+ 2533 127
= 1774 2534
imp 2535 89
all 2536
imp 2537 89
imp 2538 89
imp 2532 2539
imp 2540 89
= 1387 743
imp 2542 89
all 2543
imp 2544 89
imp 2545 89
imp 740 2546
imp 2547 89
* 768 1580
s 2549
= 665 2550
imp 2551 89
all 2552
imp 2553 89
* 1 2550
+ 2555 112
= 1774 2556
imp 2557 89
all 2558
imp 2559 89
imp 2560 89
imp 2554 2561
imp 2562 89
= 1387 791
imp 2564 89
all 2565
imp 2566 89
imp 2567 89
imp 789 2568
imp 2569 89
* 561 2329
s 2571
= 665 2572
imp 2573 89
all 2574
imp 2575 89
* 1 2572
+ 2577 112
= 2475 2578
imp 2579 89
all 2580
imp 2581 89
imp 2582 89
imp 2576 2583
imp 2584 89
= 2155 844
imp 2586 89
all 2587
imp 2588 89
imp 2589 89
imp 841 2590
imp 2591 89
* 871 2475
s 2593
= 870 2594
imp 2595 89
all 2596
imp 2597 89
v n25
* 1 2594
+ 2600 868
= 2599 2601
imp 2602 89
all 2603
imp 2604 89
imp 2605 89
imp 2598 2606
imp 2607 89
= 2329 899
imp 2609 89
all 2610
imp 2611 89
imp 2612 89
imp 897 2613
imp 2614 89
imp 2615 925
imp 2616 89
imp 2617 89
imp 2608 2618
imp 2619 89
imp 2620 89
all 2621
imp 2622 89
imp 866 2623
imp 2592 2624
imp 2585 2625
imp 817 2626
all 2627
all 2628
all 2629
all 2630
imp 2631 944
imp 813 2632
imp 2570 2633
imp 2563 2634
imp 767 2635
imp 2548 2636
imp 2541 2637
all 2638
all 2639
all 2640
all 2641
all 2642
all 2643
all 2644
all 2645
* 51 1774
s 2647
= 562 2648
imp 2649 89
all 2650
imp 2651 89
* 1 2648
+ 2653 127
= 1964 2654
imp 2655 89
all 2656
imp 2657 89
imp 2658 89
imp 2652 2659
imp 2660 89
* 768 1774
s 2662
= 665 2663
imp 2664 89
all 2665
imp 2666 89
* 1 2663
+ 2668 112
= 1964 2669
imp 2670 89
all 2671
imp 2672 89
imp 2673 89
imp 2667 2674
imp 2675 89
* 561 2475
s 2677
= 665 2678
imp 2679 89
all 2680
imp 2681 89
* 1 2678
+ 2683 112
= 2599 2684
imp 2685 89
all 2686
imp 2687 89
imp 2688 89
imp 2682 2689
imp 2690 89
* 871 2599
s 2692
= 870 2693
imp 2694 89
all 2695
imp 2696 89
v n26
* 1 2693
+ 2699 868
= 2698 2700
imp 2701 89
all 2702
imp 2703 89
imp 2704 89
imp 2697 2705
imp 2706 89
imp 2707 928
imp 2708 89
imp 2709 89
all 2710
imp 2711 89
imp 866 2712
imp 851 2713
imp 2691 2714
imp 817 2715
all 2716
all 2717
all 2718
all 2719
imp 2720 944
imp 813 2721
imp 798 2722
imp 2676 2723
imp 767 2724
imp 750 2725
imp 2661 2726
all 2727
all 2728
all 2729
all 2730
all 2731
all 2732
all 2733
all 2734
all 2735
= 2155 726
imp 2737 89
all 2738
imp 2739 89
imp 2740 89
imp 723 2741
imp 2742 89
= 2155 776
imp 2744 89
all 2745
imp 2746 89
imp 2747 89
imp 774 2748
imp 2749 89
= 2698 827
imp 2751 89
all 2752
imp 2753 89
imp 2754 89
imp 824 2755
imp 2756 89
v n27
= 2758 880
imp 2759 89
all 2760
imp 2761 89
imp 2762 89
imp 877 2763
imp 2764 89
imp 2765 928
imp 2766 89
imp 2767 89
all 2768
imp 2769 89
imp 866 2770
imp 851 2771
imp 2757 2772
imp 817 2773
all 2774
all 2775
all 2776
all 2777
imp 2778 944
imp 813 2779
imp 798 2780
imp 2750 2781
imp 767 2782
imp 750 2783
imp 2743 2784
all 2785
all 2786
all 2787
all 2788
all 2789
all 2790
all 2791
all 2792
all 2793
all 2794
spec 962 741 1194
spec 2795 734 2796
spec 2736 690 2797
spec 2646 519 2798
spec 2526 512 2799
spec 2387 364 2800
spec 2217 127 2801
spec 2025 112 2802
spec 1841 0 2803
spec 1647 17 2804
spec 1453 5 2805
spec 1259 1 2806
mp 978 2807 1194
mp 993 2808 1194
mp 1008 2809 1194
mp 1023 2810 1194
mp 1038 2811 1194
mp 1053 2812 1194
mp 1175 2813 1194
subst 1199 1201 5 1214 2814
intro 2815
intro 2816
intro 2817
intro 2818
intro 2819
intro 2820
intro 2821
gen 2822
gen 2823
gen 2824
gen 2825
gen 2826
gen 2827
gen 2828
gen 2829
gen 2830
gen 2831
gen 2832
mp 1193 1198 2833
intro 2834
= 8 519
imp 2836 89
all 2837
imp 2838 89
* 1 519
+ 5 2840
= 17 2841
imp 866 2842
imp 851 2843
imp 834 2844
all 2845
all 2846
all 2847
imp 2839 2848
all 2849
= 562 1290
imp 2851 89
all 2852
imp 2853 89
+ 1295 127
= 835 2855
imp 2856 89
all 2857
imp 2858 89
imp 2859 89
imp 2854 2860
imp 2861 89
= 665 1305
imp 2863 89
all 2864
imp 2865 89
+ 1310 112
= 717 2867
imp 2868 89
all 2869
imp 2870 89
imp 2871 89
imp 2866 2872
imp 2873 89
* 1 127
+ 17 2875
= 112 2876
imp 1333 2877
imp 2874 2878
imp 2862 2879
= 1287 1483
imp 2881 89
all 2882
imp 2883 89
+ 1488 364
= 842 2885
imp 2886 89
all 2887
imp 2888 89
imp 2889 89
imp 2884 2890
imp 2891 89
* 1 364
+ 5 2893
= 127 2894
imp 1526 2895
imp 1511 2896
imp 2892 2897
all 2898
* 1 512
+ 5 2900
= 17 2901
imp 1720 2902
imp 1705 2903
imp 1690 2904
all 2905
all 2906
+ 512 1
= 2908 512
imp 2909 89
all 2910
imp 2911 89
spec 2849 364 1194
spec 92 364 1194
mp 2912 2913 2914
spec 2907 17 2915
spec 2899 5 2916
spec 2880 1 2917
mp 783 2918 1194
mp 798 2919 1194
mp 813 2920 1194
intro 2921
= 7 519
imp 2923 89
all 2924
imp 2925 89
s 561
* 2927 818
s 2928
= 665 2929
imp 2930 89
all 2931
imp 2932 89
* 1 2929
+ 2934 112
= 825 2935
imp 2936 89
all 2937
imp 2938 89
imp 2939 89
imp 2933 2940
imp 2941 89
* 2927 835
s 2943
= 169 2944
imp 2945 89
all 2946
imp 2947 89
* 1 2944
+ 2949 17
= 842 2950
imp 2951 89
all 2952
imp 2953 89
imp 2954 89
imp 2948 2955
imp 2956 89
* 2927 717
s 2958
= 7 2959
imp 2960 89
all 2961
imp 2962 89
* 1 2959
+ 2964 5
= 724 2965
imp 2966 89
all 2967
imp 2968 89
imp 2969 89
imp 2963 2970
imp 2971 89
imp 2972 2842
imp 2957 2973
imp 2942 2974
all 2975
all 2976
all 2977
imp 2926 2978
imp 2849 2979
all 2980
= 2 512
imp 2982 89
all 2983
imp 2984 89
= 665 1649
imp 2986 89
all 2987
imp 2988 89
+ 1654 112
= 818 2990
imp 2991 89
all 2992
imp 2993 89
imp 2994 89
imp 2989 2995
imp 2996 89
= 169 1261
imp 2998 89
all 2999
imp 3000 89
+ 1266 17
= 835 3002
imp 3003 89
all 3004
imp 3005 89
imp 3006 89
imp 3001 3007
imp 3008 89
= 7 965
imp 3010 89
all 3011
imp 3012 89
+ 970 5
= 717 3014
imp 3015 89
all 3016
imp 3017 89
imp 3018 89
imp 3013 3019
imp 3020 89
imp 3021 2902
imp 3009 3022
imp 2997 3023
all 3024
all 3025
all 3026
imp 2985 3027
ind 2849
+ 17 2840
= 112 3030
= 7 719
imp 3032 89
all 3033
imp 3034 89
+ 725 5
= 724 3036
imp 3037 89
all 3038
imp 3039 89
imp 3040 89
imp 3035 3041
imp 3042 89
= 51 1
imp 3043 3044
imp 1868 3045
= 7 1261
imp 3047 89
all 3048
imp 3049 89
+ 1266 5
= 835 3051
imp 3052 89
all 3053
imp 3054 89
imp 3055 89
imp 3050 3056
imp 3057 89
imp 3058 104
imp 3009 3059
all 3060
* 283 835
s 3062
= 169 3063
imp 3064 89
all 3065
imp 3066 89
* 1 3063
+ 3068 17
= 842 3069
imp 3070 89
all 3071
imp 3072 89
imp 3073 89
imp 3067 3074
imp 3075 89
= 7 3063
imp 3077 89
all 3078
imp 3079 89
+ 3068 5
= 842 3081
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
imp 3080 3086
imp 3087 89
imp 3088 104
imp 3076 3089
all 3090
all 3091
= 818 462
imp 3093 89
all 3094
imp 3095 89
imp 3096 89
imp 460 3097
imp 3098 89
= 818 617
imp 3100 89
all 3101
imp 3102 89
imp 3103 89
imp 616 3104
imp 3105 89
imp 3106 104
imp 3099 3107
all 3108
all 3109
all 3110
spec 630 741 1194
spec 3111 734 3112
spec 3092 0 3113
spec 3061 51 3114
spec 3046 1 3115
mp 1674 3116 1194
mp 3021 3117 1194
+ 1 753
= 112 3119
= 7 1455
imp 3121 89
all 3122
imp 3123 89
+ 1460 5
= 842 3125
imp 3126 89
all 3127
imp 3128 89
imp 3129 89
imp 3124 3130
imp 3131 89
= 0 1
imp 3132 3133
imp 1468 3134
= 169 1649
imp 3136 89
all 3137
imp 3138 89
+ 1654 17
= 818 3140
imp 3141 89
all 3142
imp 3143 89
imp 3144 89
imp 3139 3145
imp 3146 89
= 7 1649
imp 3148 89
all 3149
imp 3150 89
+ 1654 5
= 818 3152
imp 3153 89
all 3154
imp 3155 89
imp 3156 89
imp 3151 3157
imp 3158 89
imp 3159 104
imp 3147 3160
all 3161
* 283 818
s 3163
= 169 3164
imp 3165 89
all 3166
imp 3167 89
* 1 3164
+ 3169 17
= 825 3170
imp 3171 89
all 3172
imp 3173 89
imp 3174 89
imp 3168 3175
imp 3176 89
= 7 3164
imp 3178 89
all 3179
imp 3180 89
+ 3169 5
= 825 3182
imp 3183 89
all 3184
imp 3185 89
imp 3186 89
imp 3181 3187
imp 3188 89
imp 3189 104
imp 3177 3190
all 3191
all 3192
= 878 462
imp 3194 89
all 3195
imp 3196 89
imp 3197 89
imp 460 3198
imp 3199 89
= 878 617
imp 3201 89
all 3202
imp 3203 89
imp 3204 89
imp 616 3205
imp 3206 89
imp 3207 104
imp 3200 3208
all 3209
all 3210
all 3211
spec 630 724 1194
spec 3212 717 3213
spec 3193 0 3214
spec 3162 0 3215
spec 3135 5 3216
mp 1274 3217 1194
mp 3009 3218 1194
+ 0 753
= 1 3220
+ 1288 1
= 3222 1649
imp 3223 89
all 3224
imp 3225 89
+ 1654 519
= 818 3227
imp 3228 89
all 3229
imp 3230 89
imp 3231 89
imp 3226 3232
imp 3233 89
+ 1481 1
= 3235 1843
imp 3236 89
all 3237
imp 3238 89
+ 1848 690
= 825 3240
imp 3241 89
all 3242
imp 3243 89
imp 3244 89
imp 3239 3245
imp 3246 89
= 7 1843
imp 3248 89
all 3249
imp 3250 89
+ 1848 5
= 825 3252
imp 3253 89
all 3254
imp 3255 89
imp 3256 89
imp 3251 3257
imp 3258 89
= 519 1
imp 3259 3260
imp 3247 3261
= 169 2027
imp 3263 89
all 3264
imp 3265 89
+ 2032 17
= 878 3267
imp 3268 89
all 3269
imp 3270 89
imp 3271 89
imp 3266 3272
imp 3273 89
= 7 2027
imp 3275 89
all 3276
imp 3277 89
+ 2032 5
= 878 3279
imp 3280 89
all 3281
imp 3282 89
imp 3283 89
imp 3278 3284
imp 3285 89
imp 3286 104
imp 3274 3287
all 3288
* 283 878
s 3290
= 169 3291
imp 3292 89
all 3293
imp 3294 89
* 1 3291
+ 3296 17
= 1387 3297
imp 3298 89
all 3299
imp 3300 89
imp 3301 89
imp 3295 3302
imp 3303 89
= 7 3291
imp 3305 89
all 3306
imp 3307 89
+ 3296 5
= 1387 3309
imp 3310 89
all 3311
imp 3312 89
imp 3313 89
imp 3308 3314
imp 3315 89
imp 3316 104
imp 3304 3317
all 3318
all 3319
= 1580 462
imp 3321 89
all 3322
imp 3323 89
imp 3324 89
imp 460 3325
imp 3326 89
= 1580 617
imp 3328 89
all 3329
imp 3330 89
imp 3331 89
imp 616 3332
imp 3333 89
imp 3334 104
imp 3327 3335
all 3336
all 3337
all 3338
spec 630 842 1194
spec 3339 835 3340
spec 3320 0 3341
spec 3289 512 3342
spec 3262 17 3343
mp 3234 3344 1194
mp 2997 3345 1194
+ 0 994
= 3220 1
+ 0 512
spec 3 512 1194
= 3220 2
spec 56 512 1194
refl 3347
law 3353
subst 3351 994 512 3352 3354
subst 3348 3349 512 3350 3355
subst 3221 3347 512 3356 3354
subst 3221 512 17 3346 3357
subst 3120 0 5 3219 3358
subst 3031 51 1 3118 3359
intro 3360
intro 3361
intro 3362
gen 3363
gen 3364
gen 3365
intro 3366
mp 3028 3029 3367
* 563 825
s 3369
= 7 3370
imp 3371 89
all 3372
imp 3373 89
* 1 3370
+ 3375 5
= 878 3376
imp 3377 89
all 3378
imp 3379 89
imp 3380 89
imp 3374 3381
imp 3382 89
imp 3383 89
all 3384
* 168 878
s 3386
= 7 3387
imp 3388 89
all 3389
imp 3390 89
* 1 3387
+ 3392 5
= 1387 3393
imp 3394 89
all 3395
imp 3396 89
imp 3397 89
imp 3391 3398
imp 3399 89
imp 3400 89
all 3401
imp 3402 89
= 1580 318
imp 3404 89
all 3405
imp 3406 89
imp 3407 89
imp 307 3408
imp 3409 89
imp 3410 89
all 3411
imp 3412 89
all 3413
spec 335 818 1194
spec 3414 842 3415
spec 3403 112 3416
* 5 690
+ 17 3418
= 112 3419
= 7 2268
imp 3421 89
all 3422
imp 3423 89
+ 2273 5
= 825 3425
imp 3426 89
all 3427
imp 3428 89
imp 3429 89
imp 3424 3430
imp 3431 89
imp 3432 89
all 3433
* 168 825
s 3435
= 7 3436
imp 3437 89
all 3438
imp 3439 89
* 1 3436
+ 3441 5
= 878 3442
imp 3443 89
all 3444
imp 3445 89
imp 3446 89
imp 3440 3447
imp 3448 89
imp 3449 89
all 3450
imp 3451 89
= 1387 318
imp 3453 89
all 3454
imp 3455 89
imp 3456 89
imp 307 3457
imp 3458 89
imp 3459 89
all 3460
imp 3461 89
all 3462
spec 335 842 1194
spec 3463 835 3464
spec 3452 127 3465
+ 112 1141
= 127 3467
* 1288 842
s 3469
= 7 3470
imp 3471 89
all 3472
imp 3473 89
* 1 3470
+ 3475 5
= 818 3476
imp 3477 89
all 3478
imp 3479 89
imp 3480 89
imp 3474 3481
imp 3482 89
imp 3483 89
all 3484
* 168 818
s 3486
= 7 3487
imp 3488 89
all 3489
imp 3490 89
* 1 3487
+ 3492 5
= 825 3493
imp 3494 89
all 3495
imp 3496 89
imp 3497 89
imp 3491 3498
imp 3499 89
imp 3500 89
all 3501
imp 3502 89
= 878 318
imp 3504 89
all 3505
imp 3506 89
imp 3507 89
imp 307 3508
imp 3509 89
imp 3510 89
all 3511
imp 3512 89
all 3513
spec 335 835 1194
spec 3514 724 3515
spec 3503 364 3516
* 112 741
+ 127 3518
= 364 3519
s 1481
* 3521 1580
s 3522
= 1767 3523
imp 3524 89
all 3525
imp 3526 89
* 1 3523
+ 3528 1765
= 1774 3529
imp 3530 89
all 3531
imp 3532 89
imp 3533 89
imp 3527 3534
imp 3535 89
* 3521 878
s 3537
= 1787 3538
imp 3539 89
all 3540
imp 3541 89
* 1 3538
+ 3543 1785
= 1387 3544
imp 3545 89
all 3546
imp 3547 89
imp 3548 89
imp 3542 3549
imp 3550 89
* 3521 818
s 3552
= 1802 3553
imp 3554 89
all 3555
imp 3556 89
* 1 3553
+ 3558 1800
= 825 3559
imp 3560 89
all 3561
imp 3562 89
imp 3563 89
imp 3557 3564
imp 3565 89
imp 3566 89
imp 3551 3567
imp 3568 89
imp 3569 89
imp 3536 3570
imp 3571 89
imp 3572 89
all 3573
* 1288 825
s 3575
= 169 3576
imp 3577 89
all 3578
imp 3579 89
* 1 3576
+ 3581 17
= 878 3582
imp 3583 89
all 3584
imp 3585 89
imp 3586 89
imp 3580 3587
imp 3588 89
* 1288 1387
s 3590
= 665 3591
imp 3592 89
all 3593
imp 3594 89
* 1 3591
+ 3596 112
= 1580 3597
imp 3598 89
all 3599
imp 3600 89
imp 3601 89
imp 3595 3602
imp 3603 89
= 3222 835
imp 3605 89
all 3606
imp 3607 89
= 3235 842
imp 3609 89
all 3610
imp 3611 89
* 1481 1580
s 3613
= 562 3614
imp 3615 89
all 3616
imp 3617 89
* 1 3614
+ 3619 127
= 1774 3620
imp 3621 89
all 3622
imp 3623 89
imp 3624 89
imp 3618 3625
imp 3626 89
* 1481 878
s 3628
= 665 3629
imp 3630 89
all 3631
imp 3632 89
* 1 3629
+ 3634 112
= 1387 3635
imp 3636 89
all 3637
imp 3638 89
imp 3639 89
imp 3633 3640
imp 3641 89
* 1481 818
s 3643
= 7 3644
imp 3645 89
all 3646
imp 3647 89
* 1 3644
+ 3649 5
= 825 3650
imp 3651 89
all 3652
imp 3653 89
imp 3654 89
imp 3648 3655
imp 3656 89
* 842 364
+ 5 3658
s 3659
+ 3660 1
s 1675
* 3662 1774
s 3663
= 3661 3664
imp 3665 89
all 3666
imp 3667 89
* 1 3664
+ 3669 3659
= 1964 3670
imp 3671 89
all 3672
imp 3673 89
imp 3674 89
imp 3668 3675
imp 3676 89
* 842 127
+ 5 3678
s 3679
+ 3680 1
* 3662 1387
s 3682
= 3681 3683
imp 3684 89
all 3685
imp 3686 89
* 1 3683
+ 3688 3679
= 1580 3689
imp 3690 89
all 3691
imp 3692 89
imp 3693 89
imp 3687 3694
imp 3695 89
* 17 842
s 3697
+ 3698 1
* 3662 825
s 3700
= 3699 3701
imp 3702 89
all 3703
imp 3704 89
* 1 3701
+ 3706 3697
= 878 3707
imp 3708 89
all 3709
imp 3710 89
imp 3711 89
imp 3705 3712
imp 3713 89
imp 3714 89
imp 3696 3715
imp 3716 89
imp 3717 89
imp 3677 3718
imp 3719 89
imp 3720 89
all 3721
imp 3722 89
imp 3657 3723
imp 3642 3724
imp 3627 3725
imp 3612 3726
+ 1675 1
= 3728 818
imp 3729 89
all 3730
imp 3731 89
* 1675 1774
s 3733
= 1287 3734
imp 3735 89
all 3736
imp 3737 89
* 1 3734
+ 3739 364
= 1964 3740
imp 3741 89
all 3742
imp 3743 89
imp 3744 89
imp 3738 3745
imp 3746 89
* 1675 1387
s 3748
= 169 3749
imp 3750 89
all 3751
imp 3752 89
* 1 3749
+ 3754 17
= 1580 3755
imp 3756 89
all 3757
imp 3758 89
imp 3759 89
imp 3753 3760
imp 3761 89
* 1675 825
s 3763
= 7 3764
imp 3765 89
all 3766
imp 3767 89
* 1 3764
+ 3769 5
= 878 3770
imp 3771 89
all 3772
imp 3773 89
imp 3774 89
imp 3768 3775
imp 3776 89
* 818 512
+ 5 3778
s 3779
+ 3780 1
s 1869
* 3782 1964
s 3783
= 3781 3784
imp 3785 89
all 3786
imp 3787 89
* 1 3784
+ 3789 3779
= 2155 3790
imp 3791 89
all 3792
imp 3793 89
imp 3794 89
imp 3788 3795
imp 3796 89
* 818 112
+ 5 3798
s 3799
+ 3800 1
* 3782 1580
s 3802
= 3801 3803
imp 3804 89
all 3805
imp 3806 89
* 1 3803
+ 3808 3799
= 1774 3809
imp 3810 89
all 3811
imp 3812 89
imp 3813 89
imp 3807 3814
imp 3815 89
* 17 818
s 3817
+ 3818 1
* 3782 878
s 3820
= 3819 3821
imp 3822 89
all 3823
imp 3824 89
* 1 3821
+ 3826 3817
= 1387 3827
imp 3828 89
all 3829
imp 3830 89
imp 3831 89
imp 3825 3832
imp 3833 89
imp 3834 89
imp 3816 3835
imp 3836 89
imp 3837 89
imp 3797 3838
imp 3839 89
imp 3840 89
all 3841
imp 3842 89
imp 3777 3843
imp 3762 3844
imp 3747 3845
imp 3732 3846
all 3847
+ 1869 1
= 3849 825
imp 3850 89
all 3851
imp 3852 89
* 1869 1964
s 3854
= 665 3855
imp 3856 89
all 3857
imp 3858 89
* 1 3855
+ 3860 112
= 2155 3861
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
imp 3859 3866
imp 3867 89
* 1869 1580
s 3869
= 169 3870
imp 3871 89
all 3872
imp 3873 89
* 1 3870
+ 3875 17
= 1774 3876
imp 3877 89
all 3878
imp 3879 89
imp 3880 89
imp 3874 3881
imp 3882 89
* 1869 878
s 3884
= 7 3885
imp 3886 89
all 3887
imp 3888 89
* 1 3885
+ 3890 5
= 1387 3891
imp 3892 89
all 3893
imp 3894 89
imp 3895 89
imp 3889 3896
imp 3897 89
* 825 127
+ 5 3899
s 3900
+ 3901 1
s 717
s 3903
* 3904 2155
s 3905
= 3902 3906
imp 3907 89
all 3908
imp 3909 89
* 1 3906
+ 3911 3900
= 2329 3912
imp 3913 89
all 3914
imp 3915 89
imp 3916 89
imp 3910 3917
imp 3918 89
* 825 112
+ 5 3920
s 3921
+ 3922 1
* 3904 1774
s 3924
= 3923 3925
imp 3926 89
all 3927
imp 3928 89
* 1 3925
+ 3930 3921
= 1964 3931
imp 3932 89
all 3933
imp 3934 89
imp 3935 89
imp 3929 3936
imp 3937 89
* 17 825
s 3939
+ 3940 1
* 3904 1387
s 3942
= 3941 3943
imp 3944 89
all 3945
imp 3946 89
* 1 3943
+ 3948 3939
= 1580 3949
imp 3950 89
all 3951
imp 3952 89
imp 3953 89
imp 3947 3954
imp 3955 89
imp 3956 89
imp 3938 3957
imp 3958 89
imp 3959 89
imp 3919 3960
imp 3961 89
imp 3962 89
all 3963
imp 3964 89
imp 3898 3965
imp 3883 3966
imp 3868 3967
imp 3853 3968
all 3969
all 3970
= 562 878
imp 3972 89
all 3973
imp 3974 89
= 7 1726
imp 3976 89
all 3977
imp 3978 89
+ 1731 5
= 1580 3980
imp 3981 89
all 3982
imp 3983 89
imp 3984 89
imp 3979 3985
imp 3986 89
* 878 127
+ 5 3988
s 3989
+ 3990 1
= 3991 2470
imp 3992 89
all 3993
imp 3994 89
+ 2476 3989
= 2475 3996
imp 3997 89
all 3998
imp 3999 89
imp 4000 89
imp 3995 4001
imp 4002 89
* 878 112
+ 5 4004
s 4005
+ 4006 1
= 4007 2150
imp 4008 89
all 4009
imp 4010 89
+ 2156 4005
= 2155 4012
imp 4013 89
all 4014
imp 4015 89
imp 4016 89
imp 4011 4017
imp 4018 89
* 17 878
s 4020
+ 4021 1
= 4022 1769
imp 4023 89
all 4024
imp 4025 89
+ 1775 4020
= 1774 4027
imp 4028 89
all 4029
imp 4030 89
imp 4031 89
imp 4026 4032
imp 4033 89
imp 4034 89
imp 4019 4035
imp 4036 89
imp 4037 89
imp 4003 4038
imp 4039 89
imp 4040 89
all 4041
imp 4042 89
imp 3987 4043
imp 2468 4044
imp 2456 4045
imp 3975 4046
all 4047
all 4048
all 4049
spec 4050 512 1194
spec 3971 17 4051
spec 3848 5 4052
spec 3727 1 4053
mp 3608 4054 1194
mp 3604 4055 1194
mp 3589 4056 1194
mp 3483 4057 1194
* 127 717
+ 364 4059
= 512 4060
* 1 724
+ 512 4062
= 519 4063
* 5 724
= 1287 3553
imp 4066 89
all 4067
imp 4068 89
+ 3558 364
= 825 4070
imp 4071 89
all 4072
imp 4073 89
imp 4074 89
imp 4069 4075
imp 4076 89
* 112 842
s 4078
+ 4079 1
= 4080 3701
imp 4081 89
all 4082
imp 4083 89
+ 3706 4078
= 878 4085
imp 4086 89
all 4087
imp 4088 89
imp 4089 89
imp 4084 4090
imp 4091 89
= 7 3701
imp 4093 89
all 4094
imp 4095 89
+ 3706 5
= 878 4097
imp 4098 89
all 4099
imp 4100 89
imp 4101 89
imp 4096 4102
imp 4103 89
= 1800 1
imp 4104 4105
imp 4092 4106
= 169 3821
imp 4108 89
all 4109
imp 4110 89
+ 3826 17
= 1387 4112
imp 4113 89
all 4114
imp 4115 89
imp 4116 89
imp 4111 4117
imp 4118 89
= 7 3821
imp 4120 89
all 4121
imp 4122 89
+ 3826 5
= 1387 4124
imp 4125 89
all 4126
imp 4127 89
imp 4128 89
imp 4123 4129
imp 4130 89
imp 4131 104
imp 4119 4132
all 4133
* 283 1387
s 4135
= 169 4136
imp 4137 89
all 4138
imp 4139 89
* 1 4136
+ 4141 17
= 1580 4142
imp 4143 89
all 4144
imp 4145 89
imp 4146 89
imp 4140 4147
imp 4148 89
= 7 4136
imp 4150 89
all 4151
imp 4152 89
+ 4141 5
= 1580 4154
imp 4155 89
all 4156
imp 4157 89
imp 4158 89
imp 4153 4159
imp 4160 89
imp 4161 104
imp 4149 4162
all 4163
all 4164
= 1774 462
imp 4166 89
all 4167
imp 4168 89
imp 4169 89
imp 460 4170
imp 4171 89
= 1774 617
imp 4173 89
all 4174
imp 4175 89
imp 4176 89
imp 616 4177
imp 4178 89
imp 4179 104
imp 4172 4180
all 4181
all 4182
all 4183
spec 630 818 1194
spec 4184 842 4185
spec 4165 1288 4186
spec 4134 4065 4187
spec 4107 127 4188
mp 3566 4189 1194
mp 4077 4190 1194
* 1800 724
+ 1 4192
= 519 4193
* 724 17
+ 1 4195
+ 768 1
= 4197 3538
imp 4198 89
all 4199
imp 4200 89
+ 3543 512
= 1387 4202
imp 4203 89
all 4204
imp 4205 89
imp 4206 89
imp 4201 4207
imp 4208 89
+ 17 3678
s 4210
+ 4211 1
= 4212 3683
imp 4213 89
all 4214
imp 4215 89
+ 3688 4210
= 1580 4217
imp 4218 89
all 4219
imp 4220 89
imp 4221 89
imp 4216 4222
imp 4223 89
= 7 3683
imp 4225 89
all 4226
imp 4227 89
+ 3688 5
= 1580 4229
imp 4230 89
all 4231
imp 4232 89
imp 4233 89
imp 4228 4234
imp 4235 89
= 1785 1
imp 4236 4237
imp 4224 4238
= 169 3803
imp 4240 89
all 4241
imp 4242 89
+ 3808 17
= 1774 4244
imp 4245 89
all 4246
imp 4247 89
imp 4248 89
imp 4243 4249
imp 4250 89
= 7 3803
imp 4252 89
all 4253
imp 4254 89
+ 3808 5
= 1774 4256
imp 4257 89
all 4258
imp 4259 89
imp 4260 89
imp 4255 4261
imp 4262 89
imp 4263 104
imp 4251 4264
all 4265
* 283 1774
s 4267
= 169 4268
imp 4269 89
all 4270
imp 4271 89
* 1 4268
+ 4273 17
= 1964 4274
imp 4275 89
all 4276
imp 4277 89
imp 4278 89
imp 4272 4279
imp 4280 89
= 7 4268
imp 4282 89
all 4283
imp 4284 89
+ 4273 5
= 1964 4286
imp 4287 89
all 4288
imp 4289 89
imp 4290 89
imp 4285 4291
imp 4292 89
imp 4293 104
imp 4281 4294
all 4295
all 4296
= 2155 462
imp 4298 89
all 4299
imp 4300 89
imp 4301 89
imp 460 4302
imp 4303 89
= 2155 617
imp 4305 89
all 4306
imp 4307 89
imp 4308 89
imp 616 4309
imp 4310 89
imp 4311 104
imp 4304 4312
all 4313
all 4314
all 4315
spec 630 878 1194
spec 4316 825 4317
spec 4297 1288 4318
spec 4266 4196 4319
spec 4239 364 4320
mp 3551 4321 1194
mp 4209 4322 1194
+ 1785 4192
= 1 4324
+ 1 1590
= 3222 3523
imp 4327 89
all 4328
imp 4329 89
+ 3528 519
= 1774 4331
imp 4332 89
all 4333
imp 4334 89
imp 4335 89
imp 4330 4336
imp 4337 89
+ 17 3658
s 4339
+ 4340 1
= 4341 3664
imp 4342 89
all 4343
imp 4344 89
+ 3669 4339
= 1964 4346
imp 4347 89
all 4348
imp 4349 89
imp 4350 89
imp 4345 4351
imp 4352 89
= 7 3664
imp 4354 89
all 4355
imp 4356 89
+ 3669 5
= 1964 4358
imp 4359 89
all 4360
imp 4361 89
imp 4362 89
imp 4357 4363
imp 4364 89
= 1765 1
imp 4365 4366
imp 4353 4367
= 169 3784
imp 4369 89
all 4370
imp 4371 89
+ 3789 17
= 2155 4373
imp 4374 89
all 4375
imp 4376 89
imp 4377 89
imp 4372 4378
imp 4379 89
= 7 3784
imp 4381 89
all 4382
imp 4383 89
+ 3789 5
= 2155 4385
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
imp 4384 4390
imp 4391 89
imp 4392 104
imp 4380 4393
all 4394
* 283 2155
s 4396
= 169 4397
imp 4398 89
all 4399
imp 4400 89
* 1 4397
+ 4402 17
= 2329 4403
imp 4404 89
all 4405
imp 4406 89
imp 4407 89
imp 4401 4408
imp 4409 89
= 7 4397
imp 4411 89
all 4412
imp 4413 89
+ 4402 5
= 2329 4415
imp 4416 89
all 4417
imp 4418 89
imp 4419 89
imp 4414 4420
imp 4421 89
imp 4422 104
imp 4410 4423
all 4424
all 4425
= 2475 462
imp 4427 89
all 4428
imp 4429 89
imp 4430 89
imp 460 4431
imp 4432 89
= 2475 617
imp 4434 89
all 4435
imp 4436 89
imp 4437 89
imp 616 4438
imp 4439 89
imp 4440 104
imp 4433 4441
all 4442
all 4443
all 4444
spec 630 1580 1194
spec 4445 1387 4446
spec 4426 1288 4447
spec 4395 4326 4448
spec 4368 512 4449
mp 3536 4450 1194
mp 4338 4451 1194
* 835 1
+ 5 4453
= 4454 4324
* 5 717
+ 17 4456
= 1 127
= 169 3644
imp 4459 89
all 4460
imp 4461 89
+ 3649 17
= 825 4463
imp 4464 89
all 4465
imp 4466 89
imp 4467 89
imp 4462 4468
imp 4469 89
= 562 3749
imp 4471 89
all 4472
imp 4473 89
+ 3754 127
= 1580 4475
imp 4476 89
all 4477
imp 4478 89
imp 4479 89
imp 4474 4480
imp 4481 89
+ 112 4062
= 127 4483
imp 3777 4484
imp 4482 4485
imp 3747 4486
= 4197 3855
imp 4488 89
all 4489
imp 4490 89
+ 3860 512
= 2155 4492
imp 4493 89
all 4494
imp 4495 89
imp 4496 89
imp 4491 4497
imp 4498 89
* 1 835
+ 5 4500
= 364 4501
imp 3898 4502
imp 3883 4503
imp 4499 4504
all 4505
* 3903 2155
s 4507
= 665 4508
imp 4509 89
all 4510
imp 4511 89
* 1 4508
+ 4513 112
= 2329 4514
imp 4515 89
all 4516
imp 4517 89
imp 4518 89
imp 4512 4519
imp 4520 89
* 3903 1774
s 4522
= 169 4523
imp 4524 89
all 4525
imp 4526 89
* 1 4523
+ 4528 17
= 1964 4529
imp 4530 89
all 4531
imp 4532 89
imp 4533 89
imp 4527 4534
imp 4535 89
* 3903 1387
s 4537
= 7 4538
imp 4539 89
all 4540
imp 4541 89
* 1 4538
+ 4543 5
= 1580 4544
imp 4545 89
all 4546
imp 4547 89
imp 4548 89
imp 4542 4549
imp 4550 89
* 1 842
+ 5 4552
= 17 4553
imp 4551 4554
imp 4536 4555
imp 4521 4556
all 4557
all 4558
+ 690 1
= 4560 842
imp 4561 89
all 4562
imp 4563 89
= 4560 1481
imp 4565 89
all 4566
imp 4567 89
+ 734 1
= 4569 1675
imp 4570 89
all 4571
imp 4572 89
= 3728 5
imp 4574 89
all 4575
imp 4576 89
= 4569 5
imp 4578 89
all 4579
imp 4580 89
imp 4577 4581
imp 4573 4582
+ 741 1
= 4584 17
imp 4585 89
all 4586
imp 4587 89
= 4584 5
imp 4589 89
all 4590
imp 4591 89
imp 108 4592
imp 4588 4593
all 4594
spec 125 519 1194
spec 4595 1288 4596
spec 4583 835 4597
spec 102 519 1194
mp 4568 4598 4599
mp 3612 4600 1194
mp 4564 1194 4601
spec 4559 112 4602
spec 4506 17 4603
spec 4487 5 4604
mp 3627 4605 1194
mp 3642 4606 1194
mp 4470 4607 1194
refl 112
law 4609
subst 4458 112 4457 4608 4610
+ 112 1606
* 835 4612
+ 5 4613
= 4614 1
* 717 724
* 5 4616
+ 4617 1606
+ 1 4618
* 4065 717
+ 4196 4620
= 4324 1
+ 1 1606
+ 4623 4617
* 112 835
+ 5 4625
* 724 835
* 17 4627
+ 4626 4628
= 4629 1
+ 1606 4617
+ 1 4631
+ 4625 4628
+ 5 4633
= 4634 8
+ 4625 1
+ 1 4625
= 4636 4637
spec 15 1606 1194
spec 4638 4617 4639
refl 4632
law 4641
subst 4635 4631 4618 4640 4642
+ 4626 1
+ 5 4636
= 4644 4645
spec 23 1 1194
spec 22 1606 4647
spec 4646 4617 4648
subst 4630 4632 4619 4643 4649
+ 4623 4620
+ 4626 4192
= 4652 4644
= 4192 1
* 724 717
* 5 4655
* 835 724
* 17 4657
= 4658 70
= 4453 4500
spec 66 724 1194
spec 4660 717 4661
refl 4656
law 4663
subst 4659 4655 4616 4662 4664
* 1800 1
* 17 4453
= 4666 4667
* 148 1
* 112 59
= 4669 4670
all 4671
spec 86 5 1194
spec 4672 724 4673
spec 4668 717 4674
subst 4654 4656 4617 4665 4675
refl 4651
law 4677
subst 4653 4620 4617 4676 4678
= 4324 4193
= 1785 8
spec 4660 17 4661
refl 4196
law 4683
subst 4681 4195 1606 4682 4684
refl 4621
law 4686
subst 4680 4196 4623 4685 4687
subst 4622 4651 4624 4679 4688
subst 4622 4624 4619 4650 4689
subst 4325 4621 4619 4690 4687
= 4614 8
* 724 4457
= 4613 1
+ 4456 17
* 724 4695
+ 1606 112
* 835 4697
= 4698 1
* 724 4456
+ 4700 4195
* 835 1606
+ 4702 1784
= 4703 1
+ 4617 4195
+ 4628 1784
+ 4628 1
= 4706 4707
refl 4705
law 4709
subst 4708 4195 1606 4682 4710
+ 1 1784
= 4703 4712
= 4702 1
* 724 5
* 4715 717
* 835 17
* 4717 724
= 4718 4062
spec 4660 5 4661
refl 4716
law 4721
subst 4719 4715 4065 4720 4722
= 1 4718
* 4717 1
* 835 70
= 4725 4726
* 842 5
* 4728 1
* 842 59
= 4729 4730
all 4731
spec 86 724 1194
spec 4732 5 4733
spec 4727 717 4734
subst 4724 4716 4700 4735 4722
subst 4714 4716 4620 4723 4736
subst 4714 4620 4656 4675 4737
subst 4714 4656 4617 4665 4738
refl 4701
law 4740
subst 4713 4700 4617 4739 4741
subst 4704 4705 4618 4711 4742
+ 1606 1
* 835 4744
+ 4702 4453
= 4745 4746
* 842 8
* 842 1
+ 4728 4749
= 4748 4750
all 4751
spec 74 724 1194
spec 4752 4456 4753
spec 4747 17 4754
subst 4699 4701 4618 4743 4755
= 4613 4453
+ 1 112
= 113 4758
spec 15 17 1194
spec 4759 4456 4760
refl 4693
law 4762
subst 4757 4457 4695 4761 4763
subst 4694 4696 4618 4756 4764
+ 1 4693
refl 4766
law 4767
subst 4692 4693 4618 4765 4768
subst 4615 4619 4621 4691 4769
subst 4455 4457 112 4611 4770
subst 4325 4326 512 4452 4771
subst 4194 4196 364 4323 4772
subst 4064 4065 127 4191 4773
intro 4774
mp 3566 1194 1194
intro 4776
intro 4777
mp 3568 1194 4778
intro 4779
dne 4780
mp 3566 4775 4781
intro 4782
mp 3551 1194 1194
intro 4784
intro 4785
mp 3568 1194 4786
intro 4787
dne 4788
mp 3551 4783 4789
intro 4790
mp 3569 1194 1194
intro 4792
intro 4793
mp 3571 1194 4794
intro 4795
dne 4796
mp 3569 4791 4797
intro 4798
mp 3536 1194 1194
intro 4800
intro 4801
mp 3571 1194 4802
intro 4803
dne 4804
mp 3536 4799 4805
intro 4806
mp 3572 4807 1194
mp 4061 1194 4808
intro 4809
gen 4810
mp 3574 4058 4811
intro 4812
dne 4813
mp 3520 1194 4814
intro 4815
gen 4816
mp 3485 3517 4817
intro 4818
dne 4819
mp 3468 1194 4820
intro 4821
gen 4822
mp 3434 3466 4823
intro 4824
dne 4825
mp 3420 1194 4826
intro 4827
gen 4828
mp 3385 3417 4829
intro 4830
dne 4831
intro 4832
intro 4833
intro 4834
gen 4835
gen 4836
gen 4837
intro 4838
intro 4839
gen 4840
mp 2981 3368 4841
mp 2850 2922 4842
intro 4843
intro 4844
intro 4845
intro 4846
intro 4847
intro 4848
intro 4849
gen 4850
gen 4851
gen 4852
gen 4853
gen 4854
gen 4855
gen 4856
gen 4857
gen 4858
gen 4859
gen 4860
gen 4861
mp 963 2835 4862
intro 4863
imp 363 268
imp 229 4865
all 4866
+ 364 17
+ 4868 1
= 4869 5
imp 4870 89
all 4871
imp 4872 89
imp 4873 89
imp 4867 4874
imp 4875 89
imp 4876 89
imp 229 4877
imp 4878 89
imp 4879 89
all 4880
+ 512 112
+ 4882 1
= 4883 5
imp 4884 89
all 4885
imp 4886 89
imp 4887 89
imp 271 4888
imp 4889 89
imp 4890 89
imp 229 4891
imp 4892 89
imp 4893 89
all 4894
imp 4895 89
spec 281 113 1194
spec 4896 5 4897
* 563 5
s 4899
= 562 4900
imp 4901 89
all 4902
imp 4903 89
* 1 4900
+ 4905 127
= 17 4906
imp 4907 89
all 4908
imp 4909 89
imp 4910 89
imp 4904 4911
imp 4912 89
= 169 519
imp 4914 89
all 4915
imp 4916 89
* 168 690
s 4918
= 7 4919
imp 4920 89
all 4921
imp 4922 89
* 1 4919
+ 4924 5
= 734 4925
imp 4926 89
all 4927
imp 4928 89
imp 4929 89
imp 4923 4930
imp 4931 89
imp 4932 325
imp 4917 4933
all 4934
all 4935
imp 4936 89
imp 4913 4937
imp 4938 89
imp 4939 89
all 4940
imp 4941 89
imp 4942 89
all 4943
imp 4944 89
imp 699 650
imp 683 4946
all 4947
all 4948
imp 4949 89
all 4950
+ 364 1
= 4952 5
imp 4953 89
all 4954
imp 4955 89
= 8 364
imp 4957 89
all 4958
imp 4959 89
imp 4960 268
imp 229 4961
all 4962
= 2908 5
imp 4964 89
all 4965
imp 4966 89
imp 4932 650
imp 4917 4968
all 4969
all 4970
imp 4971 89
all 4972
imp 4973 89
imp 4967 4974
imp 4963 4975
imp 229 4976
+ 519 1
= 4978 5
imp 4979 89
all 4980
imp 4981 89
* 168 734
s 4983
= 7 4984
imp 4985 89
all 4986
imp 4987 89
* 1 4984
+ 4989 5
= 741 4990
imp 4991 89
all 4992
imp 4993 89
imp 4994 89
imp 4988 4995
imp 4996 89
imp 4997 650
imp 511 4998
all 4999
all 5000
imp 5001 89
all 5002
imp 5003 89
imp 4982 5004
imp 271 5005
imp 229 5006
all 5007
= 4560 5
imp 5009 89
all 5010
imp 5011 89
= 717 521
imp 5013 89
all 5014
imp 5015 89
imp 5016 89
imp 518 5017
imp 5018 89
imp 5019 650
imp 511 5020
all 5021
all 5022
imp 5023 89
all 5024
imp 5025 89
imp 5012 5026
imp 271 5027
imp 229 5028
all 5029
all 5030
spec 663 127 1194
spec 5031 112 5032
spec 5008 17 5033
spec 4977 1 5034
mp 229 5035 1194
mp 4867 5036 1194
= 4952 4868
imp 5038 89
all 5039
imp 5040 89
= 2908 4882
imp 5042 89
all 5043
imp 5044 89
imp 4887 4967
imp 5045 5046
= 4978 17
imp 5048 89
all 5049
imp 5050 89
imp 108 4982
imp 5051 5052
all 5053
+ 127 5
spec 125 127 1194
spec 5054 5055 5056
spec 5047 1 5057
= 5055 5055
spec 5039 5 1194
refl 5055
law 5061
mp 5059 5060 5062
intro 5063
mp 5041 5058 5064
mp 4873 5065 1194
mp 4956 5037 5066
* 768 5
s 5068
= 1287 5069
imp 5070 89
all 5071
imp 5072 89
* 1 5069
+ 5074 364
= 17 5075
imp 5076 89
all 5077
imp 5078 89
imp 5079 89
imp 5073 5080
imp 5081 89
= 169 690
imp 5083 89
all 5084
imp 5085 89
imp 4997 325
imp 5086 5087
all 5088
all 5089
imp 5090 89
imp 5082 5091
imp 5092 89
imp 5093 89
all 5094
imp 5095 89
imp 5096 89
all 5097
imp 5098 89
* 563 112
s 5100
= 562 5101
imp 5102 89
all 5103
imp 5104 89
* 1 5101
+ 5106 127
= 5 5107
imp 5108 89
all 5109
imp 5110 89
imp 5111 89
imp 5105 5112
imp 5113 89
= 7 381
imp 5115 89
all 5116
imp 5117 89
* 1 381
+ 5119 5
= 127 5120
imp 5121 89
all 5122
imp 5123 89
imp 5124 89
imp 5118 5125
imp 5126 89
= 112 5120
imp 5128 89
all 5129
imp 5130 89
imp 5131 89
imp 5118 5132
imp 5133 89
imp 5127 5134
imp 4917 5135
all 5136
all 5137
imp 5138 89
imp 5114 5139
imp 5140 89
imp 5141 89
all 5142
imp 4960 416
imp 229 5144
all 5145
= 8 512
imp 5147 89
all 5148
imp 5149 89
imp 5150 497
imp 229 5151
all 5152
* 768 127
s 5154
= 169 5155
imp 5156 89
all 5157
imp 5158 89
* 1 5155
+ 5160 17
= 5 5161
imp 5162 89
all 5163
imp 5164 89
imp 5165 89
imp 5159 5166
imp 5167 89
= 364 521
imp 5169 89
all 5170
imp 5171 89
imp 5172 89
imp 518 5173
imp 5174 89
imp 5175 535
imp 5086 5176
all 5177
all 5178
imp 5179 89
imp 5168 5180
imp 5181 89
imp 5182 89
all 5183
imp 5184 89
imp 264 5185
imp 5153 5186
imp 493 5187
imp 264 368
imp 229 5189
all 5190
= 169 384
imp 5192 89
all 5193
imp 5194 89
* 1 384
+ 5196 17
= 5 5197
imp 5198 89
all 5199
imp 5200 89
imp 5201 89
imp 5195 5202
imp 5203 89
= 512 692
imp 5205 89
all 5206
imp 5207 89
imp 5208 89
imp 689 5209
imp 5210 89
= 112 692
imp 5212 89
all 5213
imp 5214 89
imp 5215 89
imp 689 5216
imp 5217 89
imp 5211 5218
imp 511 5219
all 5220
all 5221
imp 5222 89
imp 5204 5223
imp 5224 89
imp 5225 89
all 5226
imp 5227 89
imp 363 5228
imp 5191 5229
imp 359 5230
all 5231
spec 551 1 1194
spec 550 5 5233
spec 5232 112 5234
spec 5188 17 5235
mp 225 5236 1194
mp 5146 5237 1194
= 4883 17
imp 5239 89
all 5240
imp 5241 89
= 113 4882
imp 5243 89
all 5244
imp 5245 89
+ 519 127
= 128 5247
imp 5248 89
all 5249
imp 5250 89
+ 5247 1
= 5252 5
imp 5253 89
all 5254
imp 5255 89
imp 5256 635
imp 5251 5257
= 4952 17
imp 5259 89
all 5260
imp 5261 89
imp 108 4956
imp 5262 5263
all 5264
spec 125 17 1194
spec 5265 4868 5266
spec 5258 5 5267
+ 17 364
= 5269 4868
spec 5244 364 1194
spec 4759 364 4760
mp 5270 5271 5272
intro 5273
mp 5246 5268 5274
mp 5242 5275 1194
mp 117 5238 5276
* 1288 5
s 5278
= 4197 5279
imp 5280 89
all 5281
imp 5282 89
* 1 5279
+ 5284 512
= 17 5285
imp 5286 89
all 5287
imp 5288 89
imp 5289 89
imp 5283 5290
imp 5291 89
= 169 734
imp 5293 89
all 5294
imp 5295 89
* 168 741
s 5297
= 7 5298
imp 5299 89
all 5300
imp 5301 89
* 1 5298
+ 5303 5
= 717 5304
imp 5305 89
all 5306
imp 5307 89
imp 5308 89
imp 5302 5309
imp 5310 89
imp 5311 325
imp 5296 5312
all 5313
all 5314
imp 5315 89
imp 5292 5316
imp 5317 89
imp 5318 89
all 5319
imp 5320 89
imp 5321 89
all 5322
imp 5323 89
spec 5322 1 1194
imp 4932 5134
imp 4917 5326
all 5327
all 5328
imp 5329 89
imp 5114 5330
imp 5331 89
spec 5094 17 1194
mp 5114 1194 1194
= 665 690
imp 5335 89
all 5336
imp 5337 89
* 283 512
s 5339
= 7 5340
imp 5341 89
all 5342
imp 5343 89
* 1 5340
+ 5345 5
= 364 5346
imp 5347 89
all 5348
imp 5349 89
imp 5350 89
imp 5344 5351
imp 5352 89
= 127 5346
imp 5354 89
all 5355
imp 5356 89
imp 5357 89
imp 5344 5358
imp 5359 89
imp 5353 5360
imp 5338 5361
= 364 692
imp 5363 89
all 5364
imp 5365 89
imp 5366 89
imp 689 5367
imp 5368 89
imp 5211 5369
imp 5296 5370
all 5371
spec 5372 5 1194
spec 5362 1 5373
mp 4917 5374 1194
* 283 734
s 5376
= 7 5377
imp 5378 89
all 5379
imp 5380 89
* 1 5377
+ 5382 5
= 741 5383
imp 5384 89
all 5385
imp 5386 89
imp 5387 89
imp 5381 5388
imp 5389 89
imp 5390 5353
imp 5338 5391
imp 5311 5211
imp 5296 5393
all 5394
spec 5395 5 1194
spec 5392 1 5396
mp 4917 5397 1194
mp 4932 5398 1194
mp 5127 5375 5399
intro 5400
intro 5401
gen 5402
gen 5403
mp 5329 5334 5404
intro 5405
mp 5332 5333 5406
intro 5407
mp 5096 5325 5408
intro 5409
intro 5410
mp 5138 1194 1194
intro 5412
intro 5413
mp 5140 1194 5414
intro 5415
dne 5416
mp 5138 5411 5417
intro 5418
intro 5334
intro 5420
mp 5140 1194 5421
intro 5422
dne 5423
mp 5114 5419 5424
intro 5425
mp 5141 5426 1194
mp 5324 1194 5427
intro 5428
gen 5429
mp 5143 5277 5430
intro 5431
dne 5432
mp 5099 1194 5433
intro 5434
gen 5435
mp 4951 5067 5436
intro 5437
dne 5438
intro 5439
mp 4873 1194 1194
intro 5441
intro 5442
mp 4875 1194 5443
intro 5444
dne 5445
mp 4873 5440 5446
intro 5447
mp 4867 1194 1194
intro 5449
intro 5450
mp 4875 1194 5451
intro 5452
dne 5453
mp 4867 5448 5454
intro 5455
mp 4876 1194 1194
intro 5457
intro 5458
mp 4878 1194 5459
intro 5460
dne 5461
mp 4876 5456 5462
intro 5463
mp 229 1194 1194
intro 5465
intro 5466
mp 4878 1194 5467
intro 5468
dne 5469
mp 229 5464 5470
intro 5471
mp 4879 5472 1194
mp 4945 1194 5473
intro 5474
gen 5475
mp 4881 4898 5476
intro 5477
dne 5478
gen 5479
gen 5480
gen 5481
gen 5482
mp 716 4864 5483
intro 5484
= 169 127
imp 5486 89
all 5487
imp 5488 89
imp 699 5134
imp 5489 5490
all 5491
all 5492
imp 5493 89
all 5494
imp 5495 89
imp 264 5496
all 5497
= 25 17
imp 5499 89
all 5500
imp 5501 89
spec 5497 5 1194
spec 92 5 1194
mp 5502 5503 5504
intro 5505
= 169 561
imp 5507 89
all 5508
imp 5509 89
imp 5510 5490
all 5511
all 5512
imp 5513 89
all 5514
imp 5515 89
imp 423 5516
imp 5497 5517
all 5518
= 2 17
imp 5520 89
all 5521
imp 5522 89
= 169 0
imp 5524 89
all 5525
imp 5526 89
imp 5527 651
all 5528
all 5529
imp 5530 89
all 5531
imp 5532 89
imp 5523 5533
ind 5497
= 512 5120
imp 5536 89
all 5537
imp 5538 89
imp 5539 89
imp 5118 5540
imp 5541 89
= 0 318
imp 5543 89
all 5544
imp 5545 89
imp 5546 89
imp 307 5547
imp 5548 89
imp 5542 5549
imp 5527 5550
all 5551
all 5552
spec 5531 0 1194
= 169 17
imp 5555 89
all 5556
imp 5557 89
spec 181 5 1194
= 665 0
imp 5560 89
all 5561
imp 5562 89
= 665 5
imp 5564 89
all 5565
imp 5566 89
imp 97 5567
imp 5563 5568
= 562 17
imp 5570 89
all 5571
imp 5572 89
= 562 5
imp 5574 89
all 5575
imp 5576 89
imp 108 5577
imp 5573 5578
all 5579
spec 125 6 1194
spec 5580 0 5581
spec 5569 5 5582
mp 5527 5583 1194
spec 97 5 1194
mp 5523 5584 5585
mp 5558 5559 5586
intro 5587
dne 5588
intro 5589
intro 5590
gen 5591
gen 5592
mp 5553 5554 5593
intro 5594
intro 5595
mp 5534 5535 5596
mp 264 1194 1194
= 169 563
imp 5599 89
all 5600
imp 5601 89
imp 4932 535
imp 5602 5603
all 5604
all 5605
imp 5606 89
all 5607
imp 5608 89
= 519 5346
imp 5610 89
all 5611
imp 5612 89
imp 5613 89
imp 5344 5614
imp 5615 89
imp 5616 89
all 5617
imp 699 89
all 5619
imp 5620 89
= 734 318
imp 5622 89
all 5623
imp 5624 89
imp 5625 89
imp 307 5626
imp 5627 89
imp 5628 89
all 5629
imp 5630 89
all 5631
spec 335 364 1194
spec 5632 127 5633
spec 5621 5 5634
= 169 768
imp 5636 89
all 5637
imp 5638 89
imp 4997 5218
imp 5639 5640
all 5641
all 5642
imp 5643 89
all 5644
imp 5645 89
* 561 364
s 5647
= 169 5648
imp 5649 89
all 5650
imp 5651 89
* 1 5648
+ 5653 17
= 5 5654
imp 5655 89
all 5656
imp 5657 89
imp 5658 89
imp 5652 5659
imp 5660 89
imp 5369 5218
imp 683 5662
all 5663
all 5664
imp 5665 89
imp 5661 5666
imp 5667 89
imp 5668 89
all 5669
= 216 364
imp 5671 89
all 5672
imp 5673 89
= 59 512
imp 5675 89
all 5676
imp 5677 89
imp 4960 5678
imp 229 5679
all 5680
= 169 1040
imp 5682 89
all 5683
imp 5684 89
+ 1045 17
= 5 5686
imp 5687 89
all 5688
imp 5689 89
imp 5690 89
imp 5685 5691
imp 5692 89
= 512 4925
imp 5694 89
all 5695
imp 5696 89
imp 5697 89
imp 4923 5698
imp 5699 89
= 112 4925
imp 5701 89
all 5702
imp 5703 89
imp 5704 89
imp 4923 5705
imp 5706 89
imp 5700 5707
imp 4917 5708
all 5709
all 5710
imp 5711 89
imp 5693 5712
imp 5713 89
imp 5714 89
all 5715
imp 5716 89
imp 4960 5717
imp 5681 5718
imp 5674 5719
= 216 512
imp 5721 89
all 5722
imp 5723 89
= 59 519
imp 5725 89
all 5726
imp 5727 89
imp 264 5728
imp 229 5729
all 5730
* 283 519
s 5732
= 169 5733
imp 5734 89
all 5735
imp 5736 89
* 1 5733
+ 5738 17
= 5 5739
imp 5740 89
all 5741
imp 5742 89
imp 5743 89
imp 5737 5744
imp 5745 89
= 519 4990
imp 5747 89
all 5748
imp 5749 89
imp 5750 89
imp 4988 5751
imp 5752 89
= 112 4990
imp 5754 89
all 5755
imp 5756 89
imp 5757 89
imp 4988 5758
imp 5759 89
imp 5753 5760
imp 511 5761
all 5762
all 5763
imp 5764 89
imp 5746 5765
imp 5766 89
imp 5767 89
all 5768
imp 5769 89
imp 5150 5770
imp 5731 5771
imp 5724 5772
all 5773
= 690 521
imp 5775 89
all 5776
imp 5777 89
imp 5778 89
imp 518 5779
imp 5780 89
imp 5781 535
imp 511 5782
all 5783
all 5784
imp 5785 89
imp 507 5786
imp 5787 89
imp 5788 89
all 5789
imp 5790 89
imp 264 5791
imp 500 5792
imp 493 5793
all 5794
all 5795
spec 551 5 1194
spec 5796 112 5797
spec 5774 17 5798
spec 5720 1 5799
mp 359 5800 1194
imp 2839 5678
imp 229 5802
spec 5803 1 1194
mp 229 5804 1194
= 128 512
imp 5806 89
all 5807
imp 5808 89
= 25 364
imp 5810 89
all 5811
imp 5812 89
imp 4956 108
imp 5813 5814
spec 125 1 1194
spec 124 112 5816
spec 5815 364 5817
mp 363 5818 1194
mp 5809 5819 1194
mp 5150 5805 5820
intro 5821
intro 5822
gen 5823
mp 371 5801 5824
= 4978 127
imp 5826 89
all 5827
imp 5828 89
= 25 690
imp 5830 89
all 5831
imp 5832 89
imp 5012 108
imp 5833 5834
spec 124 512 5816
spec 5835 112 5836
* 561 519
s 5838
= 7 5839
imp 5840 89
all 5841
imp 5842 89
* 1 5839
+ 5844 5
= 690 5845
imp 5846 89
all 5847
imp 5848 89
imp 5849 89
imp 5843 5850
imp 5851 89
= 8 690
imp 5853 89
all 5854
imp 5855 89
imp 5852 5856
= 8 734
imp 5858 89
all 5859
imp 5860 89
imp 4932 5861
all 5862
= 741 318
imp 5864 89
all 5865
imp 5866 89
imp 5867 89
imp 307 5868
imp 5869 89
= 8 741
imp 5871 89
all 5872
imp 5873 89
imp 5870 5874
all 5875
all 5876
spec 556 512 1194
spec 5877 364 5878
spec 5863 17 5879
spec 5857 1 5880
mp 5616 5881 1194
mp 2839 5837 5882
mp 5829 5883 1194
mp 363 5825 5884
= 169 1288
imp 5886 89
all 5887
imp 5888 89
imp 5311 5707
imp 5889 5890
all 5891
all 5892
imp 5893 89
all 5894
imp 5895 89
spec 5894 1 1194
= 5 364
imp 5898 89
= 665 519
imp 5900 89
all 5901
imp 5902 89
* 283 690
s 5904
= 7 5905
imp 5906 89
all 5907
imp 5908 89
* 1 5905
+ 5910 5
= 512 5911
imp 5912 89
all 5913
imp 5914 89
imp 5915 89
imp 5909 5916
imp 5917 89
= 127 5911
imp 5919 89
all 5920
imp 5921 89
imp 5922 89
imp 5909 5923
imp 5924 89
imp 5918 5925
imp 5903 5926
= 364 4990
imp 5928 89
all 5929
imp 5930 89
imp 5931 89
imp 4988 5932
imp 5933 89
imp 5753 5934
imp 5086 5935
all 5936
spec 5937 5 1194
spec 5927 1 5938
mp 683 5939 1194
* 283 741
s 5941
= 7 5942
imp 5943 89
all 5944
imp 5945 89
* 1 5942
+ 5947 5
= 717 5948
imp 5949 89
all 5950
imp 5951 89
imp 5952 89
imp 5946 5953
imp 5954 89
imp 5955 5918
imp 5903 5956
* 168 717
s 5958
= 7 5959
imp 5960 89
all 5961
imp 5962 89
* 1 5959
+ 5964 5
= 724 5965
imp 5966 89
all 5967
imp 5968 89
imp 5969 89
imp 5963 5970
imp 5971 89
imp 5972 5753
imp 5086 5973
all 5974
spec 5975 5 1194
spec 5957 1 5976
mp 683 5977 1194
mp 4997 5978 1194
mp 5369 5940 5979
intro 5980
= 25 512
imp 5982 89
all 5983
imp 5984 89
= 17 1
imp 5986 89
imp 5987 5567
imp 121 5988
spec 210 5 1194
spec 5989 364 5990
= 665 6
imp 5992 89
all 5993
imp 5994 89
imp 5995 121
spec 252 5 1194
spec 5996 364 5997
mp 5639 5998 1194
mp 5985 5991 5999
mp 5899 6000 1194
mp 683 5981 6001
mp 5218 1194 6002
intro 6003
* 6 690
s 6005
= 169 6006
imp 6007 89
all 6008
imp 6009 89
* 1 6006
+ 6011 17
= 127 6012
imp 6013 89
all 6014
imp 6015 89
imp 6016 89
imp 6010 6017
imp 6018 89
= 1 17
refl 5
law 6021
subst 6020 5 364 1194 6022
= 7 785
imp 6024 89
all 6025
imp 6026 89
+ 790 5
= 741 6028
imp 6029 89
all 6030
imp 6031 89
imp 6032 89
imp 6027 6033
imp 6034 89
= 127 1326
imp 6036 89
all 6037
imp 6038 89
imp 6039 89
imp 1324 6040
imp 6041 89
= 562 785
imp 6043 89
all 6044
imp 6045 89
+ 790 127
= 741 6047
imp 6048 89
all 6049
imp 6050 89
imp 6051 89
imp 6046 6052
imp 6053 89
= 1287 1305
imp 6055 89
all 6056
imp 6057 89
+ 1310 364
= 717 6059
imp 6060 89
all 6061
imp 6062 89
imp 6063 89
imp 6058 6064
imp 6065 89
= 7 1305
imp 6067 89
all 6068
imp 6069 89
+ 1310 5
= 717 6071
imp 6072 89
all 6073
imp 6074 89
imp 6075 89
imp 6070 6076
imp 6077 89
= 127 1
imp 6078 6079
imp 6066 6080
= 7 1498
imp 6082 89
all 6083
imp 6084 89
+ 1503 5
= 724 6086
imp 6087 89
all 6088
imp 6089 89
imp 6090 89
imp 6085 6091
imp 6092 89
imp 6093 104
imp 1511 6094
all 6095
* 283 724
s 6097
= 169 6098
imp 6099 89
all 6100
imp 6101 89
* 1 6098
+ 6103 17
= 835 6104
imp 6105 89
all 6106
imp 6107 89
imp 6108 89
imp 6102 6109
imp 6110 89
= 7 6098
imp 6112 89
all 6113
imp 6114 89
+ 6103 5
= 835 6116
imp 6117 89
all 6118
imp 6119 89
imp 6120 89
imp 6115 6121
imp 6122 89
imp 6123 104
imp 6111 6124
all 6125
all 6126
= 842 462
imp 6128 89
all 6129
imp 6130 89
imp 6131 89
imp 460 6132
imp 6133 89
= 842 617
imp 6135 89
all 6136
imp 6137 89
imp 6138 89
imp 616 6139
imp 6140 89
imp 6141 104
imp 6134 6142
all 6143
all 6144
all 6145
spec 630 734 1194
spec 6146 690 6147
spec 6127 364 6148
spec 6096 112 6149
spec 6081 1 6150
mp 6054 6151 1194
mp 6035 6152 1194
subst 6042 112 1 6153 1194
intro 6154
* 6 741
s 6156
= 169 6157
imp 6158 89
all 6159
imp 6160 89
* 1 6157
+ 6162 17
= 717 6163
imp 6164 89
all 6165
imp 6166 89
imp 6167 89
imp 6161 6168
imp 6169 89
= 1 512
refl 364
law 6172
subst 6171 364 5 6023 6173
subst 6170 5 364 6174 1194
mp 6035 6155 6175
subst 6019 364 5 6023 6176
mp 5218 1194 6177
intro 6178
mp 5899 6004 6179
intro 6180
dne 6181
intro 6182
intro 6183
gen 6184
gen 6185
mp 5643 5897 6186
intro 6187
intro 6188
mp 5665 1194 1194
intro 6190
intro 6191
mp 5667 1194 6192
intro 6193
dne 6194
mp 5665 6189 6195
intro 6196
mp 5661 1194 1194
intro 6198
intro 6199
mp 5667 1194 6200
intro 6201
dne 6202
mp 5661 6197 6203
intro 6204
mp 5668 6205 1194
mp 5896 1194 6206
intro 6207
gen 6208
mp 5670 5885 6209
intro 6210
dne 6211
mp 5646 1194 6212
intro 6213
gen 6214
mp 5618 5635 6215
intro 6216
dne 6217
mp 5609 1194 6218
intro 6219
gen 6220
mp 5495 5598 6221
intro 6222
dne 6223
intro 6224
= 25 168
imp 6226 89
all 6227
imp 6228 89
imp 186 108
imp 6229 6230
spec 124 193 5816
spec 6231 17 6232
spec 102 1 1194
mp 102 6233 6234
mp 423 6235 1194
mp 264 6225 6236
intro 6237
intro 6238
gen 6239
mp 5519 5597 6240
mp 5498 5506 6241
intro 6242
intro 6243
intro 6244
gen 6245
gen 6246
gen 6247
gen 6248
mp 664 5485 6249
intro 6250
+ 470 5
= 6252 364
imp 6253 89
all 6254
imp 6255 89
imp 6256 89
imp 616 6257
imp 6258 89
+ 470 17
= 6260 364
imp 6261 89
all 6262
imp 6263 89
imp 6264 89
imp 460 6265
imp 6266 89
= 665 5648
imp 6268 89
all 6269
imp 6270 89
* 5648 1
+ 6272 112
= 6273 512
imp 6274 89
all 6275
imp 6276 89
imp 6277 89
imp 6271 6278
imp 6279 89
= 7 5648
imp 6281 89
all 6282
imp 6283 89
+ 6272 5
= 6285 512
imp 6286 89
all 6287
imp 6288 89
imp 6289 89
imp 6284 6290
imp 6291 89
imp 6292 5986
imp 6280 6293
* 1040 1
+ 6295 17
= 6296 519
imp 6297 89
all 6298
imp 6299 89
imp 6300 89
imp 5685 6301
imp 6302 89
+ 6295 5
= 6304 519
imp 6305 89
all 6306
imp 6307 89
imp 6308 89
imp 1044 6309
imp 6310 89
imp 6311 104
imp 6303 6312
all 6313
= 587 690
imp 6315 89
all 6316
imp 6317 89
imp 6318 89
imp 586 6319
imp 6320 89
= 289 690
imp 6322 89
all 6323
imp 6324 89
imp 6325 89
imp 287 6326
imp 6327 89
imp 6328 104
imp 6321 6329
all 6330
all 6331
spec 606 127 1194
spec 6332 302 6333
spec 6314 5 6334
spec 6294 1 6335
+ 5653 5
= 512 6337
imp 6338 89
all 6339
imp 6340 89
imp 6341 89
imp 6284 6342
imp 6343 89
imp 6344 6292
* 514 1
+ 6346 5
= 6347 519
imp 6348 89
all 6349
imp 6350 89
imp 6351 89
imp 518 6352
imp 6353 89
imp 528 6354
all 6355
= 690 318
imp 6357 89
all 6358
imp 6359 89
imp 6360 89
imp 307 6361
imp 6362 89
= 309 690
imp 6364 89
all 6365
imp 6366 89
imp 6367 89
imp 307 6368
imp 6369 89
imp 6363 6370
all 6371
all 6372
spec 611 127 1194
spec 6373 112 6374
spec 6356 17 6375
spec 6345 5 6376
mp 469 6377 1194
mp 6267 6336 6378
spec 6345 1 6376
mp 624 6380 1194
mp 6259 6379 6381
intro 6382
intro 6383
gen 6384
gen 6385
gen 6386
gen 6387
gen 6388
mp 631 6251 6389
intro 6390
mp 307 1194 1194
intro 6392
intro 6393
mp 324 1194 6394
intro 6395
dne 6396
mp 307 1194 6397
mp 322 1194 1194
intro 6399
intro 6400
mp 324 1194 6401
intro 6402
dne 6403
spec 6262 1 1194
* 428 5
+ 6406 17
= 6407 1
= 1 364
refl 127
law 6410
subst 6409 127 318 1194 6411
= 6407 42
= 470 461
spec 66 303 1194
spec 6414 1 6415
refl 309
law 6417
subst 6413 308 317 6416 6418
subst 6408 318 127 6412 6419
mp 310 6405 6420
intro 6421
mp 6264 1194 6422
intro 6423
gen 6424
mp 321 6404 6425
intro 6426
dne 6427
mp 313 6398 6428
intro 6429
intro 6430
gen 6431
gen 6432
gen 6433
gen 6434
mp 612 6391 6435
intro 6436
imp 573 89
all 6438
= 112 17
+ 568 17
= 569 6441
+ 1 127
= 6443 4758
= 127 112
imp 6444 6445
+ 1 364
= 6447 13
= 364 5
imp 6448 6449
all 6450
spec 46 112 1194
spec 6451 17 6452
spec 6446 568 6453
* 563 17
+ 6455 127
= 6456 1
= 512 1
* 563 1
+ 6459 112
+ 6455 112
= 6460 6461
= 1 5
imp 264 5986
imp 121 6464
spec 214 5 1194
spec 6465 1 6466
= 665 563
imp 6468 89
all 6469
imp 6470 89
= 562 768
imp 6472 89
all 6473
imp 6474 89
+ 4899 112
= 6476 512
+ 6459 127
= 6478 512
imp 6479 204
imp 6477 6480
imp 6475 6481
= 1287 1288
imp 6483 89
all 6484
imp 6485 89
+ 5068 127
= 6487 519
* 768 1
+ 6489 364
= 6490 519
imp 6491 204
imp 6488 6492
imp 6486 6493
all 6494
= 4197 1481
imp 6496 89
all 6497
imp 6498 89
+ 5278 364
= 6500 690
* 1288 1
+ 6502 17
= 6503 690
imp 6504 204
imp 6501 6505
imp 6499 6506
all 6507
all 6508
= 562 1675
imp 6510 89
all 6511
imp 6512 89
* 1481 5
+ 6514 112
= 6515 734
* 1481 1
+ 6517 17
= 6518 734
imp 6519 204
imp 6516 6520
imp 6513 6521
all 6522
all 6523
all 6524
= 569 741
= 572 741
imp 6527 204
imp 6526 6528
imp 567 6529
all 6530
all 6531
all 6532
all 6533
spec 581 364 1194
spec 6534 127 6535
spec 6525 17 6536
spec 6509 112 6537
spec 6495 1 6538
spec 6482 5 6539
mp 6471 6540 1194
mp 573 6541 1194
mp 570 6542 1194
mp 108 6467 6543
= 1287 768
imp 6545 89
all 6546
imp 6547 89
= 6456 512
= 6460 512
imp 6550 264
imp 6549 6551
imp 6548 6552
= 4197 1288
imp 6554 89
all 6555
imp 6556 89
+ 5068 364
= 6558 519
+ 6489 127
= 6560 519
imp 6561 204
imp 6559 6562
imp 6557 6563
all 6564
= 3222 1481
imp 6566 89
all 6567
imp 6568 89
+ 5278 512
= 6570 690
imp 6571 6505
imp 6569 6572
all 6573
all 6574
spec 6525 112 6536
spec 6575 17 6576
spec 6565 5 6577
spec 6553 1 6578
mp 567 6579 1194
mp 570 6580 1194
mp 573 6581 1194
mp 204 6544 6582
subst 6020 5 1 6583 6022
refl 1
law 6585
subst 6463 1 5 6584 6586
refl 6441
law 6588
subst 6462 5 1 6587 6589
= 1 6476
refl 572
law 6592
subst 6591 572 364 1194 6593
subst 6458 572 6441 6590 6594
subst 6457 364 6441 6595 1194
mp 6442 6454 6596
mp 6440 1194 6597
intro 6598
gen 6599
mp 6439 1194 6600
intro 6601
dne 6602
mp 37 1194 6603
intro 6604
gen 6605
mp 590 1194 6606
intro 6607
dne 6608
intro 6609
mp 598 1194 1194
intro 6611
intro 6612
mp 600 1194 6613
intro 6614
dne 6615
mp 598 6610 6616
intro 6617
mp 287 1194 1194
intro 6619
intro 6620
mp 600 1194 6621
intro 6622
dne 6623
mp 287 6618 6624
intro 6625
mp 601 6626 1194
intro 6627
mp 591 1194 1194
intro 6629
intro 6630
mp 593 1194 6631
intro 6632
dne 6633
mp 591 6628 6634
intro 6635
mp 586 1194 1194
intro 6637
intro 6638
mp 593 1194 6639
intro 6640
dne 6641
mp 586 6636 6642
intro 6643
mp 594 6644 1194
intro 6645
intro 6646
gen 6647
gen 6648
gen 6649
gen 6650
mp 607 6437 6651
intro 6652
s 6456
+ 6654 1
= 6655 6456
imp 6656 89
all 6657
imp 6658 89
spec 181 569 1194
+ 6476 1
= 6661 6456
imp 6662 89
all 6663
imp 6664 89
= 6655 6476
imp 6666 89
all 6667
imp 6668 89
* 768 112
+ 6670 364
s 6671
+ 6672 1
* 768 17
+ 6674 127
= 6673 6675
imp 6676 89
all 6677
imp 6678 89
+ 6675 1
= 6680 5
imp 6681 89
all 6682
imp 6683 89
= 6673 5
imp 6685 89
all 6686
imp 6687 89
imp 6684 6688
imp 6679 6689
* 1288 127
+ 6691 512
s 6692
+ 6693 1
= 6694 17
imp 6695 89
all 6696
imp 6697 89
= 6694 5
imp 6699 89
all 6700
imp 6701 89
imp 108 6702
imp 6698 6703
all 6704
s 569
spec 125 6706 1194
spec 6705 572 6707
spec 6690 569 6708
+ 6455 563
+ 6710 1
= 6711 6476
imp 6712 89
all 6713
imp 6714 89
= 6655 6710
imp 6716 89
all 6717
imp 6718 89
+ 6670 768
= 6673 6720
imp 6721 89
all 6722
imp 6723 89
+ 6720 1
= 6725 5
imp 6726 89
all 6727
imp 6728 89
imp 6729 6688
imp 6724 6730
+ 568 561
spec 6705 6732 6707
spec 6731 572 6733
+ 6455 561
+ 6735 1
= 6736 6710
imp 6737 89
all 6738
imp 6739 89
= 6655 6735
imp 6741 89
all 6742
imp 6743 89
+ 6670 563
= 6673 6745
imp 6746 89
all 6747
imp 6748 89
+ 6745 1
= 6750 5
imp 6751 89
all 6752
imp 6753 89
imp 6754 6688
imp 6749 6755
+ 568 283
spec 6705 6757 6707
spec 6756 6732 6758
= 6706 6757
= 6654 1
imp 6761 6688
spec 110 6706 1194
spec 6762 6757 6763
= 1 6735
addS 568 112
law 6766
refl 6757
law 6768
subst 6765 6757 6706 6767 6769
mp 6760 6764 6770
mp 6744 6759 6771
+ 6455 1
= 6773 6455
imp 6774 89
all 6775
imp 6776 89
+ 6670 1
= 6778 6670
imp 6779 89
all 6780
imp 6781 89
= 1287 5
imp 6783 89
all 6784
imp 6785 89
+ 6670 5
= 6750 6787
imp 6788 89
all 6789
imp 6790 89
imp 6786 6791
imp 6782 6792
+ 6691 1
= 6794 6691
imp 6795 89
all 6796
imp 6797 89
+ 6691 17
+ 6799 1
+ 6691 5
= 6800 6801
imp 6802 89
all 6803
imp 6804 89
imp 108 6805
imp 6798 6806
all 6807
* 1481 364
+ 6809 1
= 6810 112
imp 6811 89
all 6812
imp 6813 89
+ 6809 17
+ 6815 1
= 6816 135
imp 6817 89
all 6818
imp 6819 89
imp 108 6820
imp 6814 6821
all 6822
all 6823
spec 144 568 1194
spec 6824 568 6825
spec 6808 283 6826
spec 6793 561 6827
spec 92 568 1194
mp 6777 6828 6829
mp 567 6830 1194
mp 6740 6772 6831
mp 6719 6734 6832
+ 4899 1
= 6834 6476
imp 6835 89
all 6836
imp 6837 89
= 6711 4899
imp 6839 89
all 6840
imp 6841 89
= 6725 6674
imp 6843 89
all 6844
imp 6845 89
+ 6674 1
= 6847 5
imp 6848 89
all 6849
imp 6850 89
imp 6851 6729
imp 6846 6852
+ 6691 1288
+ 6854 1
= 6855 17
imp 6856 89
all 6857
imp 6858 89
= 6855 5
imp 6860 89
all 6861
imp 6862 89
imp 108 6863
imp 6859 6864
all 6865
spec 125 6732 1194
spec 6866 571 6867
spec 6853 572 6868
* 563 168
+ 6870 1
= 6871 4899
imp 6872 89
all 6873
imp 6874 89
= 6711 6870
imp 6876 89
all 6877
imp 6878 89
* 768 283
= 6725 6880
imp 6881 89
all 6882
imp 6883 89
+ 6880 1
= 6885 5
imp 6886 89
all 6887
imp 6888 89
imp 6889 6729
imp 6884 6890
* 561 6
spec 6866 6892 6867
spec 6891 571 6893
= 6732 6892
= 6710 1
imp 6896 6729
spec 110 6732 1194
spec 6897 6892 6898
= 1 6870
mulS 561 5
law 6901
refl 6892
law 6903
subst 6900 6892 6732 6902 6904
mp 6895 6899 6905
mp 6879 6894 6906
= 1287 563
imp 6908 89
all 6909
imp 6910 89
= 4197 768
imp 6912 89
all 6913
imp 6914 89
= 6885 5068
imp 6916 89
all 6917
imp 6918 89
imp 5567 6919
imp 6915 6920
= 3222 1288
imp 6922 89
all 6923
imp 6924 89
* 1288 17
+ 6926 1
= 6927 5278
imp 6928 89
all 6929
imp 6930 89
imp 108 6931
imp 6925 6932
all 6933
= 3235 112
imp 6935 89
all 6936
imp 6937 89
* 1481 17
+ 6939 1
= 6940 148
imp 6941 89
all 6942
imp 6943 89
imp 108 6944
imp 6938 6945
all 6946
all 6947
spec 157 561 1194
spec 6948 561 6949
spec 6934 6 6950
spec 6921 1 6951
spec 92 561 1194
mp 6911 6952 6953
mp 186 6954 1194
mp 6875 6907 6955
mp 6842 6869 6956
= 572 572
spec 6836 17 1194
mp 6958 6959 6593
intro 6960
mp 6838 6957 6961
mp 6715 6833 6962
mp 6669 6709 6963
= 572 569
= 6476 1
imp 6966 6684
spec 110 572 1194
spec 6967 569 6968
= 1 6456
refl 569
law 6971
subst 6970 569 364 1194 6972
subst 6966 364 569 6973 1194
mp 6965 6969 6974
mp 6665 6964 6975
mp 6659 6660 6976
intro 6977
imp 204 89
spec 559 1 1194
spec 558 5 6980
mp 6979 6981 1194
mp 186 6978 6982
intro 6983
dne 6984
intro 6985
intro 6986
intro 6987
gen 6988
gen 6989
gen 6990
gen 6991
gen 6992
gen 6993
mp 582 6653 6994
intro 6995
imp 6463 89
spec 210 1 1194
spec 209 5 6998
imp 272 264
spec 206 5 1194
spec 7000 1 7001
mp 200 7002 1194
mp 204 6999 7003
imp 5986 121
spec 110 5 1194
spec 7005 1 7006
subst 6463 1 5 1194 6586
mp 104 7007 7008
mp 108 1194 7009
intro 7010
mp 6997 7004 7011
intro 7012
gen 7013
gen 7014
mp 560 6996 7015
intro 7016
+ 5 317
= 7018 127
spec 5811 317 1194
* 5 428
+ 17 7021
= 7022 1
= 25 42
spec 15 5 1194
spec 7024 317 7025
subst 7023 318 127 6412 7026
mp 7019 7020 7027
intro 7028
mp 5813 1194 7029
intro 7030
gen 7031
mp 321 6404 7032
intro 7033
dne 7034
intro 7035
gen 7036
gen 7037
gen 7038
gen 7039
mp 557 7017 7040
intro 7041
= 7 127
imp 7043 89
all 7044
imp 7045 89
* 6 364
s 7047
* 7048 1
* 5648 17
s 7050
= 7049 7051
imp 7052 89
all 7053
imp 7054 89
imp 7046 7055
all 7056
imp 7057 89
all 7058
imp 204 368
imp 229 7060
all 7061
* 6 512
s 7063
* 7064 1
* 5340 17
s 7066
= 7065 7067
imp 7068 89
all 7069
imp 7070 89
imp 423 7071
all 7072
imp 7073 89
all 7074
imp 7075 89
imp 7062 7076
imp 359 7077
spec 442 17 1194
spec 7078 5 7079
mp 493 7080 1194
mp 500 7081 1194
+ 5653 112
= 5 7083
imp 7084 89
all 7085
imp 7086 89
imp 7087 89
imp 6271 7088
imp 7089 89
imp 699 5218
imp 683 7091
all 7092
all 7093
imp 7094 89
imp 7090 7095
imp 7096 89
imp 7097 89
all 7098
imp 7099 89
s 6406
* 427 364
+ 7102 17
* 7101 7103
+ 364 7104
= 7105 462
imp 7106 89
all 7107
imp 7108 89
imp 7109 89
imp 460 7110
imp 7111 89
* 1040 112
s 7113
* 1039 519
+ 7115 127
* 7114 7116
+ 519 7117
= 7118 521
imp 7119 89
all 7120
imp 7121 89
imp 7122 89
imp 518 7123
imp 7124 89
imp 528 7125
imp 511 7126
all 7127
all 7128
imp 7129 89
imp 7112 7130
imp 7131 89
s 308
* 302 127
+ 7134 5
* 7133 7135
+ 127 7136
spec 7098 7137 1194
= 25 427
imp 7139 89
all 7140
imp 7141 89
imp 121 5995
spec 175 5 1194
spec 7143 302 7144
= 128 427
imp 7146 89
all 7147
imp 7148 89
= 25 127
imp 7150 89
all 7151
imp 7152 89
= 113 364
imp 7154 89
all 7155
imp 7156 89
imp 4956 121
imp 7157 7158
= 128 17
imp 7160 89
all 7161
imp 7162 89
imp 108 635
imp 7163 7164
all 7165
spec 125 5 1194
spec 7166 112 7167
spec 7159 302 7168
mp 7153 7169 1194
* 51 127
+ 7171 1
= 7172 427
imp 7173 89
all 7174
imp 7175 89
= 128 7171
imp 7177 89
all 7178
imp 7179 89
* 51 364
= 4952 7181
imp 7182 89
all 7183
imp 7184 89
+ 7181 1
= 7186 5
imp 7187 89
all 7188
imp 7189 89
imp 7190 4956
imp 7185 7191
= 2908 17
imp 7193 89
all 7194
imp 7195 89
imp 108 4967
imp 7196 7197
all 7198
* 51 112
spec 125 112 1194
spec 7199 7200 7201
spec 7192 302 7202
= 112 7200
imp 6079 4956
spec 110 112 1194
spec 7205 7200 7206
= 1 7171
spec 56 112 1194
refl 7200
law 7210
subst 7208 7200 112 7209 7211
mp 7204 7207 7212
mp 7180 7203 7213
= 128 127
imp 7215 89
all 7216
imp 7217 89
= 216 283
imp 7219 89
all 7220
imp 7221 89
= 216 561
imp 7223 89
all 7224
imp 7225 89
= 7186 568
imp 7227 89
all 7228
imp 7229 89
imp 4956 7230
imp 7226 7231
= 216 563
imp 7233 89
all 7234
imp 7235 89
* 51 17
+ 7237 1
= 7238 4899
imp 7239 89
all 7240
imp 7241 89
imp 108 7242
imp 7236 7243
all 7244
= 7238 148
imp 7246 89
all 7247
imp 7248 89
imp 108 7249
imp 493 7250
all 7251
all 7252
spec 157 51 1194
spec 7253 168 7254
spec 7245 112 7255
spec 7232 112 7256
spec 220 17 1194
mp 7222 7257 7258
spec 92 112 1194
mp 7218 7259 7260
mp 7176 7214 7261
mp 7149 7170 7262
mp 7142 7145 7263
mp 460 1194 7264
* 1 7135
+ 7266 127
* 7267 303
+ 7268 5
= 7137 7269
spec 7107 7267 1194
s 470
* 7272 7103
+ 364 7273
* 1 7103
+ 7275 364
* 7276 428
+ 7277 17
= 7274 7278
s 6272
* 5647 512
+ 7281 5
* 7280 7282
+ 512 7283
* 1 7282
+ 7285 512
* 7286 5648
+ 7287 5
= 7284 7288
all 7289
s 6295
* 1039 17
+ 7292 5
* 7291 7293
+ 17 7294
* 1 7293
+ 7296 17
* 7297 1040
+ 7298 5
= 7295 7299
all 7300
all 7301
spec 455 302 1194
spec 7302 127 7303
spec 7290 5 7304
spec 7279 1 7305
mp 7270 7271 7306
intro 7307
mp 7109 7265 7308
intro 7309
mp 7112 1194 7310
= 6346 7117
imp 7312 89
all 7313
imp 7314 89
= 690 5739
imp 7316 89
all 7317
imp 7318 89
imp 7319 89
imp 5737 7320
imp 7321 89
* 5733 1
= 7323 5
imp 7324 89
all 7325
imp 7326 89
+ 690 5
= 7328 5739
imp 7329 89
all 7330
imp 7331 89
imp 7332 89
imp 5737 7333
imp 7334 89
imp 7327 7335
imp 7322 7336
+ 7281 112
* 7051 7338
* 561 690
s 7340
= 169 7341
imp 7342 89
all 7343
imp 7344 89
* 1 7341
+ 7346 17
= 734 7347
imp 7348 89
all 7349
imp 7350 89
imp 7351 89
imp 7345 7352
imp 7353 89
* 7341 1
= 7355 5
imp 7356 89
all 7357
imp 7358 89
+ 734 5
= 7360 7347
imp 7361 89
all 7362
imp 7363 89
imp 7364 89
imp 7345 7365
imp 7366 89
imp 7359 7367
imp 7354 7368
all 7369
= 169 5377
imp 7371 89
all 7372
imp 7373 89
+ 5382 17
= 741 7375
imp 7376 89
all 7377
imp 7378 89
imp 7379 89
imp 7374 7380
imp 7381 89
* 5377 1
= 7383 5
imp 7384 89
all 7385
imp 7386 89
+ 741 5
= 7388 7375
imp 7389 89
all 7390
imp 7391 89
imp 7392 89
imp 7374 7393
imp 7394 89
imp 7387 7395
imp 7382 7396
all 7397
all 7398
= 717 462
imp 7400 89
all 7401
imp 7402 89
imp 7403 89
imp 460 7404
imp 7405 89
+ 717 5
= 7407 462
imp 7408 89
all 7409
imp 7410 89
imp 7411 89
imp 460 7412
imp 7413 89
imp 474 7414
imp 7406 7415
all 7416
all 7417
all 7418
spec 488 512 1194
spec 7419 364 7420
spec 7399 5 7421
spec 7370 1 7422
spec 7337 7339 7423
mp 528 7424 1194
= 6346 7114
imp 7426 89
all 7427
imp 7428 89
* 800 127
s 7430
= 7323 7431
imp 7432 89
all 7433
imp 7434 89
* 7431 5
= 7323 7436
imp 7437 89
all 7438
imp 7439 89
imp 7435 7440
= 7355 17
imp 7442 89
all 7443
imp 7444 89
= 7355 69
imp 7446 89
all 7447
imp 7448 89
imp 7445 7449
all 7450
spec 249 7048 1194
spec 7451 7051 7452
spec 7441 7338 7453
= 7 512
imp 7455 89
all 7456
imp 7457 89
* 6 519
s 7459
* 7460 1
= 7461 7431
imp 7462 89
all 7463
imp 7464 89
imp 7458 7465
spec 7466 5 1194
mp 511 7467 1194
mp 7429 7454 7468
mp 7315 7425 7469
intro 7470
intro 7471
gen 7472
gen 7473
mp 7129 7311 7474
intro 7475
mp 7132 7138 7476
intro 7477
mp 7100 1194 7478
intro 7479
gen 7480
mp 7059 7082 7481
intro 7482
dne 7483
intro 7484
intro 7485
intro 7486
gen 7487
gen 7488
gen 7489
gen 7490
mp 552 7042 7491
intro 7492
mp 460 1194 1194
intro 7494
intro 7495
mp 468 1194 7496
intro 7497
dne 7498
mp 460 1194 7499
mp 466 1194 1194
intro 7501
intro 7502
mp 468 1194 7503
intro 7504
dne 7505
+ 512 17
= 7507 7083
imp 7508 89
all 7509
imp 7510 89
= 6272 17
imp 7512 89
all 7513
+ 519 112
+ 1045 127
= 7515 7516
imp 7517 89
all 7518
imp 7519 89
* 8 5648
+ 7521 112
= 7507 7522
spec 7518 8 1194
* 18 1040
+ 7525 127
= 4758 7526
* 5 5648
+ 7528 112
= 1 519
refl 512
law 7531
subst 7530 512 7529 1194 7532
* 17 1040
+ 7534 127
+ 7535 1
= 7536 7526
= 1 112
* 1040 5
= 1 7539
refl 6272
law 7541
subst 7540 6272 17 1194 7542
refl 17
law 7544
subst 7538 17 6272 7543 7545
+ 7535 7539
= 7547 1
* 127 364
* 1 7549
* 5 7549
* 5 364
+ 7552 112
+ 7551 7553
+ 5 7554
+ 2893 7555
+ 7550 7556
+ 1 7557
= 1 7526
= 7526 1
+ 7551 7552
+ 5 7561
+ 2893 7562
+ 7550 7563
+ 1 7564
+ 7565 112
* 364 512
* 5 7567
* 5 512
* 17 7567
* 17 512
+ 7570 7571
+ 17 7572
+ 7569 7573
+ 7568 7574
+ 5 7575
+ 7576 127
= 7577 1
+ 7564 112
+ 1 7579
+ 7575 127
+ 5 7581
= 7582 8
= 7581 1
+ 7563 112
+ 7550 7585
+ 7574 127
+ 7568 7587
+ 7568 1
= 7588 7589
= 7587 1
+ 7562 112
+ 2893 7592
+ 7573 127
+ 7569 7594
+ 7569 1
= 7595 7596
= 7594 1
+ 7561 112
+ 5 7599
+ 7572 127
+ 17 7601
= 7602 25
+ 7572 1
+ 7571 1
+ 7570 7605
= 7604 7606
* 512 519
* 112 7608
+ 7609 5
+ 7610 1
+ 7609 8
= 7611 7612
all 7613
spec 23 7551 1194
spec 7614 7552 7615
spec 7607 112 7616
refl 7600
law 7618
subst 7603 7599 7554 7617 7619
+ 7573 1
+ 17 7604
= 7621 7622
+ 112 8
= 159 7624
all 7625
spec 23 5 1194
spec 7626 7561 7627
spec 7623 112 7628
subst 7598 7600 7555 7620 7629
refl 7593
law 7631
subst 7597 7592 7555 7630 7632
+ 7574 1
+ 7569 7621
= 7634 7635
* 17 519
+ 7637 5
+ 7638 1
+ 7637 8
= 7639 7640
all 7641
spec 23 2893 1194
spec 7642 7562 7643
spec 7636 112 7644
subst 7591 7593 7556 7633 7645
refl 7586
law 7647
subst 7590 7585 7556 7646 7648
+ 7575 1
+ 7568 7634
= 7650 7651
* 17 7608
+ 7653 5
+ 7654 1
+ 7653 8
= 7655 7656
all 7657
spec 23 7550 1194
spec 7658 7563 7659
spec 7652 112 7660
subst 7584 7586 7557 7649 7661
refl 7580
law 7663
subst 7583 7579 7557 7662 7664
+ 7576 1
+ 5 7650
= 7666 7667
spec 22 7564 4647
spec 7668 112 7669
subst 7578 7580 7558 7665 7670
= 7526 6443
= 7525 1
+ 7549 364
+ 51 7674
* 13 7675
+ 5 17
+ 7567 512
+ 51 7678
* 7677 7679
= 7680 1
+ 7550 2893
+ 1 7682
+ 7683 7562
+ 7568 7569
+ 5 7685
+ 7686 7573
= 7687 1
+ 7682 7562
+ 1 7689
+ 7685 7573
+ 5 7691
= 7692 8
+ 7685 1
+ 7568 7596
= 7694 7695
spec 7658 2893 7659
spec 7696 7562 7697
refl 7690
law 7699
subst 7693 7689 7564 7698 7700
+ 7686 1
+ 5 7694
= 7702 7703
spec 22 7682 4647
spec 7704 7562 7705
subst 7688 7690 7565 7701 7706
* 1 7675
* 5 7675
+ 7708 7709
* 5 7679
* 17 7679
+ 7711 7712
= 7713 1
+ 7683 7709
+ 7686 7712
= 7716 7702
= 7712 1
* 5 51
* 5 7674
+ 7719 7720
* 17 51
* 17 7678
+ 7722 7723
= 7724 1
+ 5 7720
+ 17 7723
= 7727 25
+ 7567 1
* 17 7729
+ 7570 70
= 7730 7731
* 112 8
+ 148 238
= 7733 7734
all 7735
spec 74 5 1194
spec 7736 7549 7737
spec 7732 364 7738
refl 7726
law 7740
subst 7728 7720 7561 7739 7741
+ 1 7723
= 7724 7743
spec 53 5 1194
refl 7721
law 7746
subst 7744 7719 5 7745 7747
subst 7725 7726 7562 7742 7748
* 17 216
+ 7722 70
= 7750 7751
spec 7736 51 7737
spec 7752 7674 7753
subst 7718 7721 7562 7749 7754
refl 7715
law 7756
subst 7717 7709 7562 7755 7757
+ 1 7712
= 7713 7759
= 7711 1
* 1 7674
+ 52 7762
* 5 7678
+ 7719 7764
= 7765 1
+ 1 7762
+ 5 7764
= 7768 8
* 5 7729
+ 7568 59
= 7770 7771
spec 74 1 1194
spec 73 7549 7773
spec 7772 364 7774
refl 7767
law 7776
subst 7769 7762 7682 7775 7777
+ 1 7764
= 7765 7779
spec 53 1 1194
refl 7763
law 7782
subst 7780 52 1 7781 7783
subst 7766 7767 7683 7778 7784
* 5 216
+ 7719 59
= 7786 7787
spec 73 51 7773
spec 7788 7674 7789
subst 7761 7763 7683 7785 7790
refl 7710
law 7792
subst 7760 7708 7683 7791 7793
subst 7714 7715 7684 7758 7794
* 7677 1
+ 59 70
= 7796 7797
spec 80 1 1194
spec 79 5 7799
spec 7798 7675 7800
subst 7681 7710 7684 7795 7801
subst 7681 7684 7565 7707 7802
* 13 5648
* 7677 1040
= 7805 7796
= 1040 1
+ 7674 51
+ 7678 51
= 7809 1
+ 51 364
+ 7549 7811
+ 7567 216
+ 51 7729
= 7813 7814
+ 7608 8
+ 7608 1
+ 5 7817
= 7816 7818
all 7819
spec 34 7549 1194
spec 7820 51 7821
spec 7815 364 7822
+ 364 51
+ 7549 7824
+ 512 51
+ 7567 7826
= 7827 7729
+ 1 512
= 2908 7829
spec 15 364 1194
spec 7830 51 7831
refl 7825
law 7833
subst 7828 7824 7811 7832 7834
+ 7678 1
+ 7567 2908
= 7836 7837
+ 7608 5
+ 7839 1
= 7840 7816
all 7841
spec 23 7549 1194
spec 7842 364 7843
spec 7838 51 7844
subst 7810 7825 7812 7835 7845
subst 7810 7812 7675 7823 7846
s 7674
= 1 7809
+ 7674 0
s 7850
+ 7678 0
s 7852
= 7853 193
add0 7674
law 7855
refl 7851
law 7857
subst 7854 7850 7674 7856 7858
addS 7674 0
law 7860
subst 7810 7851 7848 7859 7861
refl 7808
law 7863
subst 7849 7808 7848 7862 7864
= 1040 193
= 1039 1
+ 51 127
* 7868 364
* 7811 512
= 7870 1
+ 364 7549
spec 7830 7549 7831
+ 7181 7549
+ 994 7567
+ 1 7567
= 7875 7876
spec 56 364 1194
refl 7874
law 7879
subst 7877 7181 364 7878 7880
* 7811 1
* 364 1
+ 55 7883
= 7882 7884
+ 51 5
* 7886 1
+ 55 59
= 7887 7888
all 7889
spec 80 51 1194
spec 7890 127 7891
spec 7885 364 7892
subst 7871 7874 7872 7881 7893
subst 7871 7872 7674 7873 7894
= 1039 2900
= 563 1
+ 127 51
= 4952 6447
spec 15 127 1194
spec 7899 51 7900
= 1 7824
= 7824 1
+ 127 0
s 7904
+ 364 0
s 7906
= 7907 193
add0 127
law 7909
refl 7905
law 7911
subst 7908 7904 127 7910 7912
addS 127 0
law 7914
subst 7903 7905 561 7913 7915
refl 7898
law 7917
subst 7902 7898 561 7916 7918
subst 7897 7898 7868 7901 7919
refl 5647
law 7921
subst 7896 561 7868 7920 7922
subst 7867 7869 7674 7895 7923
refl 5648
law 7925
subst 7866 5647 7674 7924 7926
subst 7807 7848 7808 7865 7927
subst 7807 7808 7675 7847 7928
refl 7804
law 7930
subst 7806 5648 7675 7929 7931
= 7525 1045
spec 7024 1 7025
refl 7521
law 7935
subst 7933 8 13 7934 7936
subst 7673 7804 7676 7932 7937
subst 7673 7676 7565 7803 7938
refl 7522
law 7940
subst 7672 7521 7565 7939 7941
subst 7560 7566 7558 7671 7942
subst 7559 7522 7558 7943 7941
+ 7555 7683
+ 7571 127
+ 7570 7946
+ 17 7947
+ 7948 7686
= 7949 1
+ 2893 7554
+ 7550 7951
+ 1 7952
+ 5 7953
+ 7569 7947
+ 7568 7955
+ 5 7956
+ 17 7957
= 7958 1
+ 5 7952
+ 1 7960
+ 17 7956
+ 5 7962
= 7963 8
= 7962 1
+ 5 7951
+ 7550 7966
+ 17 7955
+ 7568 7968
= 7969 7589
+ 17 7596
+ 7569 25
= 7971 7972
+ 5 113
= 7624 7974
all 7975
spec 34 5 1194
spec 7976 2893 7977
spec 7973 7554 7978
refl 7967
law 7980
subst 7970 7966 7556 7979 7981
+ 17 7589
+ 7568 25
= 7983 7984
spec 7976 7550 7977
spec 7985 7951 7986
subst 7965 7967 7557 7982 7987
refl 7961
law 7989
subst 7964 7960 7557 7988 7990
spec 7976 1 7977
spec 32 7952 7992
subst 7959 7961 7558 7991 7993
+ 7554 7683
+ 5 7995
+ 7947 7686
+ 17 7997
= 7998 25
= 7997 1
+ 2893 7553
+ 7550 8001
+ 1 8002
+ 7551 8003
+ 7569 7946
+ 7568 8005
+ 5 8006
+ 7570 8007
= 8008 1
+ 7551 8002
+ 1 8010
+ 7570 8006
+ 5 8012
= 8013 8
= 8012 1
+ 7551 8001
+ 7550 8016
+ 7570 8005
+ 7568 8018
= 8019 7589
+ 7570 7596
+ 7570 1
+ 7569 8022
= 8021 8023
+ 7609 1
+ 5 8025
= 7612 8026
all 8027
spec 34 7551 1194
spec 8028 2893 8029
spec 8024 7553 8030
refl 8017
law 8032
subst 8020 8016 7951 8031 8033
+ 7570 7589
+ 7568 8022
= 8035 8036
spec 8028 7550 8029
spec 8037 8001 8038
subst 8015 8017 7952 8034 8039
refl 8011
law 8041
subst 8014 8010 7952 8040 8042
+ 7570 8
+ 5 8022
= 8044 8045
spec 8028 1 8029
spec 8046 8002 8047
subst 8009 8011 7953 8043 8048
+ 7553 7683
+ 7551 8050
+ 7946 7686
+ 7570 8052
= 8053 8022
= 8052 1
+ 2893 112
+ 7550 8056
+ 1 8057
+ 7552 8058
+ 7569 127
+ 7568 8060
+ 5 8061
+ 7571 8062
= 8063 1
+ 7552 8057
+ 1 8065
+ 7571 8061
+ 5 8067
= 8068 8
= 8067 1
+ 7552 8056
+ 7550 8071
+ 7571 8060
+ 7568 8073
= 8074 7589
+ 7571 7596
+ 7569 7605
= 8076 8077
* 112 519
+ 8079 8
+ 8079 1
+ 5 8081
= 8080 8082
all 8083
spec 34 7552 1194
spec 8084 2893 8085
spec 8078 112 8086
refl 8072
law 8088
subst 8075 8071 8001 8087 8089
+ 7571 7589
+ 7568 7605
= 8091 8092
spec 8084 7550 8085
spec 8093 8056 8094
subst 8070 8072 8002 8090 8095
refl 8066
law 8097
subst 8069 8065 8002 8096 8098
+ 7571 8
+ 5 7605
= 8100 8101
spec 8084 1 8085
spec 8102 8057 8103
subst 8064 8066 8003 8099 8104
+ 112 7683
+ 7552 8106
+ 127 7686
+ 7571 8108
= 8109 7605
= 8108 1
+ 112 7682
+ 1 8112
+ 127 7685
+ 5 8114
= 8115 8
= 8114 1
+ 112 2893
+ 7550 8118
+ 127 7569
+ 7568 8120
= 8121 7589
= 128 6443
spec 15 112 1194
spec 8123 2893 8124
refl 8119
law 8126
subst 8122 8118 8056 8125 8127
+ 127 7589
+ 7568 128
= 8129 8130
+ 364 8
+ 5 4952
= 8132 8133
all 8134
spec 34 112 1194
spec 8135 7550 8136
spec 8131 2893 8137
subst 8117 8119 8057 8128 8138
refl 8113
law 8140
subst 8116 8112 8057 8139 8141
+ 127 8
+ 5 128
= 8143 8144
spec 8135 1 8136
spec 8145 7682 8146
subst 8111 8113 8058 8142 8147
refl 8107
law 8149
subst 8110 8106 8058 8148 8150
+ 7946 1
+ 7571 128
= 8152 8153
+ 8079 5
+ 8155 1
= 8156 8080
all 8157
spec 23 7552 1194
spec 8158 112 8159
spec 8154 7683 8160
subst 8055 8107 8059 8151 8161
subst 8055 8059 8003 8105 8162
refl 8051
law 8164
subst 8054 8050 8003 8163 8165
+ 7947 1
+ 7570 8152
= 8167 8168
spec 7614 7553 7615
spec 8169 7683 8170
subst 8000 8051 8004 8166 8171
subst 8000 8004 7953 8049 8172
refl 7996
law 8174
subst 7999 7995 7953 8173 8175
+ 7948 1
+ 17 8167
= 8177 8178
spec 7626 7554 7627
spec 8179 7683 8180
subst 7950 7996 7954 8176 8181
subst 7950 7954 7558 7994 8182
+ 7555 6272
+ 7948 7539
= 8185 8177
= 7539 1
* 7675 1
* 7679 5
= 8189 1
* 7674 1
+ 55 8191
* 51 5
* 7678 5
+ 8193 8194
= 8195 1
+ 1 8191
+ 5 8194
= 8198 8
= 8194 1
* 7549 1
+ 8201 7883
* 7567 5
* 512 5
+ 8203 8204
= 8205 1
+ 7550 7883
+ 7568 8204
= 8208 7589
* 512 1
= 8210 2900
spec 66 364 1194
spec 8211 1 8212
refl 8207
law 8214
subst 8209 7883 2893 8213 8215
+ 1 8204
= 8205 8217
= 8203 1
* 127 2893
* 364 7569
= 8221 1
* 2875 364
* 7552 1
* 5 7883
= 8224 8225
spec 86 1 1194
spec 85 127 8227
spec 8226 364 8228
* 127 1
* 8230 364
* 364 5
* 8232 512
= 8233 2900
= 7883 2893
spec 66 127 1194
spec 8235 1 8236
refl 8231
law 8238
subst 8234 8230 2875 8237 8239
= 1 8233
* 8232 1
* 364 59
= 8242 8243
* 8204 1
* 512 59
= 8245 8246
all 8247
spec 86 127 1194
spec 8248 1 8249
spec 8244 364 8250
subst 8241 8231 8220 8251 8239
subst 8222 8231 8223 8240 8252
subst 8222 8223 7550 8229 8253
* 127 7883
* 364 8204
= 8256 7883
refl 8255
law 8258
subst 8257 7883 2893 8213 8259
* 7567 1
* 364 8210
= 8261 8262
spec 8248 364 8249
spec 8263 1 8264
subst 8219 8255 8220 8260 8265
subst 8219 8220 7550 8254 8266
refl 8202
law 8268
subst 8218 8201 7550 8267 8269
subst 8206 8207 7682 8216 8270
* 7678 1
+ 8261 8210
= 8272 8273
* 7839 1
* 7608 1
+ 8276 59
= 8275 8277
all 8278
spec 80 7549 1194
spec 8279 364 8280
spec 8274 1 8281
subst 8200 8202 7682 8271 8282
refl 8197
law 8284
subst 8199 8191 7682 8283 8285
+ 1 8194
= 8195 8287
spec 56 1 1194
refl 8192
law 8290
subst 8288 55 1 8289 8291
subst 8196 8197 7683 8286 8292
* 7679 1
+ 55 8272
= 8294 8295
spec 7890 7674 7891
spec 8296 1 8297
subst 8190 8192 7683 8293 8298
= 7539 64
subst 8300 5648 7675 7929 7542
subst 8187 8188 7683 8299 8301
refl 8184
law 8303
subst 8186 6272 7683 8302 8304
+ 1 7539
= 7547 8306
= 7535 1
= 7535 6443
= 7534 1
= 7534 70
refl 7528
law 8312
subst 8311 5648 7675 7929 8313
subst 8310 7709 7562 7755 8314
refl 7529
law 8316
subst 8309 7528 7562 8315 8317
subst 8308 7592 7555 7630 8318
+ 7529 6272
refl 8320
law 8321
subst 8307 7529 7555 8319 8322
subst 7548 8184 7945 8305 8323
subst 7548 7945 7558 8183 8324
subst 7548 7558 7522 7944 8325
subst 7537 6272 17 7546 8326
subst 7527 7529 512 7533 8327
mp 7523 7524 8328
intro 8329
mp 7520 1194 8330
intro 8331
gen 8332
mp 7514 1194 8333
intro 8334
dne 8335
mp 7511 1194 8336
intro 8337
gen 8338
mp 465 7506 8339
intro 8340
dne 8341
mp 479 7500 8342
intro 8343
intro 8344
intro 8345
gen 8346
gen 8347
gen 8348
gen 8349
gen 8350
mp 489 7493 8351
intro 8352
* 127 112
+ 8354 17
* 666 8355
+ 112 8356
= 8357 1
* 5 112
* 1 8359
* 17 112
* 1 8361
* 112 112
* 17 8363
* 1 8364
+ 17 8361
+ 5 8366
+ 8365 8367
+ 8362 8368
+ 8360 8369
+ 64 8370
* 5 8355
+ 8372 112
* 8373 561
+ 8374 17
= 1 8375
= 8375 1
+ 8365 8366
+ 8362 8378
+ 8360 8379
+ 64 8380
+ 8381 5
* 5 17
* 17 127
* 5 8384
* 112 127
* 5 8386
* 127 127
* 112 8388
* 5 8389
+ 112 8386
+ 8390 8391
+ 8387 8392
+ 8385 8393
+ 8383 8394
+ 8395 17
= 8396 1
+ 8380 5
+ 64 8398
+ 8394 17
+ 8383 8400
+ 8383 1
= 8401 8402
= 8400 1
+ 8379 5
+ 8360 8405
+ 8393 17
+ 8385 8407
+ 8385 1
= 8408 8409
= 8407 1
+ 8378 5
+ 8362 8412
+ 8392 17
+ 8387 8414
+ 8387 1
= 8415 8416
= 8414 1
+ 8366 5
+ 8365 8419
+ 8391 17
+ 8390 8421
+ 8390 1
= 8422 8423
= 8421 1
+ 5 8361
+ 17 8426
+ 112 25
+ 17 113
= 8428 8429
all 8145
spec 34 17 1194
spec 8431 5 8432
spec 8430 8361 8433
+ 8361 5
+ 17 8435
+ 8386 17
+ 112 8437
= 8438 113
+ 8386 1
+ 1 8386
= 8440 8441
spec 15 8361 1194
spec 8442 5 8443
refl 8436
law 8445
subst 8439 8435 8426 8444 8446
+ 8391 1
+ 112 8440
= 8448 8449
+ 5055 1
= 8451 8143
all 8452
spec 23 17 1194
spec 8453 8361 8454
spec 8450 5 8455
subst 8425 8436 8427 8447 8456
subst 8425 8427 8367 8434 8457
refl 8420
law 8459
subst 8424 8419 8367 8458 8460
+ 8392 1
+ 8390 8448
= 8462 8463
* 364 364
* 127 8465
* 17 8466
+ 8467 5
+ 8468 1
+ 8467 8
= 8469 8470
all 8471
spec 23 8365 1194
spec 8472 8366 8473
spec 8464 5 8474
subst 8418 8420 8368 8461 8475
refl 8413
law 8477
subst 8417 8412 8368 8476 8478
+ 8393 1
+ 8387 8462
= 8480 8481
* 17 7549
+ 8483 5
+ 8484 1
+ 8483 8
= 8485 8486
all 8487
spec 23 8362 1194
spec 8488 8378 8489
spec 8482 5 8490
subst 8411 8413 8369 8479 8491
refl 8406
law 8493
subst 8410 8405 8369 8492 8494
+ 8394 1
+ 8385 8480
= 8496 8497
* 112 364
* 17 8499
+ 8500 5
+ 8501 1
+ 8500 8
= 8502 8503
all 8504
spec 23 8360 1194
spec 8505 8379 8506
spec 8498 5 8507
subst 8404 8406 8370 8495 8508
refl 8399
law 8510
subst 8403 8398 8370 8509 8511
+ 8395 1
+ 8383 8496
= 8513 8514
+ 8435 1
+ 8361 8
= 8516 8517
all 8518
spec 23 64 1194
spec 8519 8380 8520
spec 8515 5 8521
subst 8397 8399 8371 8512 8522
= 8375 42
= 8374 1
+ 8362 17
+ 64 8526
+ 51 112
* 8527 8528
+ 8387 112
+ 8383 8530
* 8531 7868
= 8532 1
+ 64 8360
+ 8534 8379
+ 8383 8385
+ 8536 1
+ 8383 8409
= 8537 8538
spec 8519 8360 8520
spec 8539 8379 8540
* 64 8528
* 8526 8528
+ 8542 8543
* 8383 7868
* 8530 7868
+ 8545 8546
= 8547 1
+ 8534 8543
+ 8536 8546
= 8550 8537
= 8546 1
+ 8362 8365
+ 8553 8366
+ 8387 8390
+ 8555 1
+ 8387 8423
= 8556 8557
spec 8488 8365 8489
spec 8558 8366 8559
* 8362 8528
* 17 8528
+ 8561 8562
* 8387 7868
* 112 7868
+ 8564 8565
= 8566 1
+ 8553 8562
+ 8555 8565
= 8569 8556
= 8565 1
+ 7722 8361
* 112 51
+ 8573 8386
= 8574 8441
spec 53 17 1194
refl 8572
law 8577
subst 8575 7722 17 8576 8578
* 112 216
+ 8573 238
= 8580 8581
* 127 8
* 127 5
+ 8584 8230
= 8583 8585
all 8586
spec 74 17 1194
spec 8587 51 8588
spec 8582 112 8589
subst 8571 8572 8366 8579 8590
refl 8568
law 8592
subst 8570 8562 8366 8591 8593
+ 1 8565
= 8566 8595
= 8564 1
* 8362 51
* 8362 112
+ 8598 8599
* 8387 51
* 8387 127
+ 8601 8602
= 8603 1
+ 8362 8599
+ 8387 8602
= 8606 8416
= 8602 1
* 8361 112
* 1 8609
* 8386 127
* 5 8611
= 8612 59
* 8386 1
* 112 8230
= 8614 8615
* 8584 1
* 127 59
= 8617 8618
all 8619
spec 86 17 1194
spec 8620 112 8621
spec 8616 112 8622
refl 8610
law 8624
subst 8613 8609 8364 8623 8625
* 8387 1
* 5 8614
= 8627 8628
spec 85 8361 8227
spec 8629 112 8630
subst 8608 8610 8365 8626 8631
refl 8605
law 8633
subst 8607 8599 8365 8632 8634
+ 1 8602
= 8603 8636
spec 53 8362 1194
refl 8600
law 8639
subst 8637 8598 8362 8638 8640
subst 8604 8605 8553 8635 8641
* 8387 216
+ 8601 8627
= 8643 8644
* 8483 8
* 8483 5
* 8483 1
+ 8647 8648
= 8646 8649
all 8650
spec 74 8362 1194
spec 8651 51 8652
spec 8645 112 8653
subst 8597 8600 8553 8642 8654
refl 8563
law 8656
subst 8596 8561 8553 8655 8657
subst 8567 8568 8554 8594 8658
* 8530 1
+ 8627 238
= 8660 8661
* 8484 1
+ 8648 59
= 8663 8664
all 8665
spec 80 8362 1194
spec 8666 17 8667
spec 8662 8528 8668
subst 8552 8563 8554 8659 8669
subst 8552 8554 8379 8560 8670
refl 8549
law 8672
subst 8551 8543 8379 8671 8673
+ 1 8546
= 8547 8675
= 8545 1
* 64 51
* 64 112
+ 8678 8679
* 8383 51
* 8383 127
+ 8681 8682
= 8683 1
+ 64 8679
+ 8383 8682
= 8686 8402
* 8383 1
* 5 70
= 8688 8689
spec 85 5 8227
spec 8690 112 8691
refl 8685
law 8693
subst 8687 8679 8360 8692 8694
+ 1 8682
= 8683 8696
spec 53 64 1194
refl 8680
law 8699
subst 8697 8678 64 8698 8700
subst 8684 8685 8534 8695 8701
* 8383 216
+ 8681 8688
= 8703 8704
* 8361 8
* 8361 5
* 8361 1
+ 8707 8708
= 8706 8709
all 8710
spec 74 64 1194
spec 8711 51 8712
spec 8705 112 8713
subst 8677 8680 8534 8702 8714
refl 8544
law 8716
subst 8676 8542 8534 8715 8717
subst 8548 8549 8535 8674 8718
* 8531 1
+ 8688 8660
= 8720 8721
* 8435 1
+ 8708 59
= 8723 8724
all 8725
spec 80 64 1194
spec 8726 8526 8727
spec 8722 8528 8728
subst 8533 8544 8535 8719 8729
subst 8533 8535 8381 8541 8730
* 8527 283
* 8531 561
= 8733 8720
= 561 1
+ 112 51
spec 8123 51 8124
= 1 7898
= 7898 1
+ 112 0
s 8740
= 7905 193
add0 112
law 8743
refl 8741
law 8745
subst 8742 8740 112 8744 8746
addS 112 0
law 8748
subst 8739 8741 283 8747 8749
refl 8736
law 8751
subst 8738 8736 283 8750 8752
subst 8735 8736 8528 8737 8753
refl 8732
law 8755
subst 8734 283 8528 8754 8756
* 1 561
= 8374 8758
= 8373 1
+ 64 8362
+ 8761 17
+ 8383 8387
+ 8763 1
+ 8383 8416
= 8764 8765
spec 8519 8362 8520
spec 8766 17 8767
= 8373 4758
= 8372 1
* 1 8426
* 5 25
+ 8383 59
= 8772 8773
spec 73 5 7773
spec 8774 8361 8775
= 8372 59
= 8355 1
= 8355 42
= 8230 2875
spec 66 112 1194
spec 8780 17 8781
refl 445
law 8783
subst 8779 348 8361 8782 8784
subst 8778 8435 8426 8444 8785
refl 448
law 8787
subst 8777 445 8426 8786 8788
subst 8770 8771 8761 8776 8789
refl 449
law 8791
subst 8769 448 8761 8790 8792
subst 8760 8762 8527 8768 8793
refl 450
law 8795
subst 8759 449 8527 8794 8796
subst 8525 8732 8529 8757 8797
subst 8525 8529 8381 8731 8798
refl 451
law 8800
subst 8524 450 8381 8799 8801
subst 8377 8382 8371 8523 8802
subst 8376 451 8371 8803 8801
+ 8365 8426
+ 8362 8805
+ 8360 8806
+ 64 8807
+ 17 8808
+ 17 8386
+ 8390 8810
+ 8387 8811
+ 8385 8812
+ 8383 8813
+ 112 8814
= 8815 1
+ 17 8807
+ 64 8817
+ 112 8813
+ 8383 8819
= 8820 8402
= 8819 1
+ 17 8806
+ 8360 8823
+ 112 8812
+ 8385 8825
= 8826 8409
= 8825 1
+ 17 8805
+ 8362 8829
+ 112 8811
+ 8387 8831
= 8832 8416
= 8831 1
+ 8365 8427
+ 112 8810
+ 8390 8836
= 8837 8423
refl 8835
law 8839
subst 8838 8427 8367 8434 8840
+ 112 8423
+ 8390 113
= 8842 8843
spec 8431 8365 8432
spec 8844 8426 8845
subst 8834 8835 8368 8841 8846
refl 8830
law 8848
subst 8833 8829 8368 8847 8849
+ 112 8416
+ 8387 113
= 8851 8852
spec 8431 8362 8432
spec 8853 8805 8854
subst 8828 8830 8369 8850 8855
refl 8824
law 8857
subst 8827 8823 8369 8856 8858
+ 112 8409
+ 8385 113
= 8860 8861
spec 8431 8360 8432
spec 8862 8806 8863
subst 8822 8824 8370 8859 8864
refl 8818
law 8866
subst 8821 8817 8370 8865 8867
+ 112 8402
+ 8383 113
= 8869 8870
spec 8431 64 8432
spec 8871 8807 8872
subst 8816 8818 8371 8868 8873
= 8357 113
= 8356 1
+ 1 942
+ 51 8877
* 8878 8426
* 5 127
+ 5 8880
+ 51 8881
* 8882 8810
= 8883 1
+ 8360 8553
+ 64 8885
+ 8426 8886
+ 8385 8555
+ 8383 8888
+ 8810 8889
= 8890 1
+ 8365 8361
+ 8362 8892
+ 8360 8893
+ 64 8894
+ 5 8895
+ 8390 8386
+ 8387 8897
+ 8385 8898
+ 8383 8899
+ 17 8900
= 8901 1
+ 5 8894
+ 64 8903
+ 17 8899
+ 8383 8905
= 8906 8402
= 8905 1
+ 5 8893
+ 8360 8909
+ 17 8898
+ 8385 8911
= 8912 8409
= 8911 1
+ 5 8892
+ 8362 8915
+ 17 8897
+ 8387 8917
= 8918 8416
+ 17 8423
+ 8390 25
= 8920 8921
spec 7976 8365 7977
spec 8922 8361 8923
refl 8916
law 8925
subst 8919 8915 8805 8924 8926
+ 17 8416
+ 8387 25
= 8928 8929
spec 7976 8362 7977
spec 8930 8892 8931
subst 8914 8916 8806 8927 8932
refl 8910
law 8934
subst 8913 8909 8806 8933 8935
+ 17 8409
+ 8385 25
= 8937 8938
spec 7976 8360 7977
spec 8939 8893 8940
subst 8908 8910 8807 8936 8941
refl 8904
law 8943
subst 8907 8903 8807 8942 8944
+ 17 8402
+ 8383 25
= 8946 8947
spec 7976 64 7977
spec 8948 8894 8949
subst 8902 8904 8808 8945 8950
+ 8361 8886
+ 5 8952
+ 8386 8889
+ 17 8954
= 8955 25
= 8954 1
+ 8361 8885
+ 64 8958
+ 8386 8888
+ 8383 8960
= 8961 8402
= 8960 1
+ 8361 8553
+ 8360 8964
+ 8386 8555
+ 8385 8966
= 8967 8409
= 8966 1
+ 8361 8365
+ 8362 8970
+ 8386 8390
+ 8387 8972
= 8973 8416
spec 8442 8365 8443
refl 8971
law 8976
subst 8974 8970 8892 8975 8977
+ 8386 8416
+ 8387 8440
= 8979 8980
+ 7549 8
+ 7549 1
+ 5 8983
= 8982 8984
all 8985
spec 34 8361 1194
spec 8986 8362 8987
spec 8981 8365 8988
subst 8969 8971 8893 8978 8989
refl 8965
law 8991
subst 8968 8964 8893 8990 8992
+ 8386 8409
+ 8385 8440
= 8994 8995
spec 8986 8360 8987
spec 8996 8553 8997
subst 8963 8965 8894 8993 8998
refl 8959
law 9000
subst 8962 8958 8894 8999 9001
+ 8386 8402
+ 8383 8440
= 9003 9004
spec 8986 64 8987
spec 9005 8885 9006
subst 8957 8959 8895 9002 9007
refl 8953
law 9009
subst 8956 8952 8895 9008 9010
+ 8810 1
+ 17 8440
= 9012 9013
spec 7626 8361 7627
spec 9014 8886 9015
subst 8891 8953 8896 9011 9016
subst 8891 8896 8808 8951 9017
* 51 8426
* 8877 8426
+ 9019 9020
* 51 8810
* 8881 8810
+ 9022 9023
= 9024 1
+ 8426 9020
+ 8810 9023
= 9027 9012
= 9023 1
+ 8360 8365
+ 8761 9030
+ 8385 8390
+ 8763 9032
= 9033 1
+ 8362 9030
+ 64 9035
+ 8387 9032
+ 8383 9037
= 9038 8402
+ 8387 8409
+ 8385 8416
= 9040 9041
+ 8483 1
+ 5 9043
= 8486 9044
all 9045
spec 34 8362 1194
spec 9046 8360 9047
spec 9042 8365 9048
refl 9036
law 9050
subst 9039 9035 8885 9049 9051
spec 8766 9030 8767
subst 9034 9036 8886 9052 9053
* 942 8426
+ 8771 9055
* 5 8810
* 8880 8810
+ 9057 9058
= 9059 1
+ 8761 9055
+ 8763 9058
= 9062 8764
= 9058 1
* 942 5
* 942 8361
+ 9065 9066
* 8880 17
* 8880 8386
+ 9068 9069
= 9070 1
+ 8360 9066
+ 8385 9069
= 9073 8409
= 9069 1
* 112 8361
* 1 9076
* 127 8386
* 5 9078
= 9079 59
= 9078 1
* 348 112
* 8354 127
= 9083 2875
refl 9082
law 9085
subst 9084 348 8361 8782 9086
= 1 9083
* 8354 1
* 127 238
= 9089 9090
all 8244
spec 86 112 1194
spec 9092 17 9093
spec 9091 112 9094
subst 9088 9082 9076 9095 9086
subst 9081 9082 8609 9087 9096
subst 9081 8609 8364 8623 9097
refl 9077
law 9099
subst 9080 9076 8364 9098 9100
* 8880 1
* 5 8230
= 9102 9103
spec 85 112 8227
spec 9104 8361 9105
subst 9075 9077 8365 9101 9106
refl 9072
law 9108
subst 9074 9066 8365 9107 9109
+ 1 9069
= 9070 9111
= 9068 1
* 1 148
* 5 146
= 9115 59
spec 8780 5 8781
refl 9114
law 9118
subst 9116 148 8359 9117 9119
spec 9104 5 9105
subst 9113 9114 8360 9120 9121
refl 9067
law 9123
subst 9112 9065 8360 9122 9124
subst 9071 9072 9030 9110 9125
* 8880 25
+ 9068 9102
= 9127 9128
* 17 364
* 9130 8
* 9130 5
* 9130 1
+ 9132 9133
= 9131 9134
all 9135
spec 74 942 1194
spec 9136 5 9137
spec 9129 8361 9138
subst 9064 9067 9030 9126 9139
refl 9061
law 9141
subst 9063 9055 9030 9140 9142
+ 1 9058
= 9059 9144
refl 9056
law 9146
subst 9145 8771 8761 8776 9147
subst 9060 9061 9031 9143 9148
* 8881 1
+ 59 9102
= 9150 9151
spec 79 942 7799
spec 9152 8426 9153
subst 9029 9056 9031 9149 9154
subst 9029 9031 8886 9054 9155
refl 9026
law 9157
subst 9028 9020 8886 9156 9158
+ 1 9023
= 9024 9160
= 9022 1
* 51 8361
+ 8193 9163
* 51 8386
+ 7237 9165
= 9166 1
+ 5 9163
+ 17 9165
= 9169 25
spec 56 8361 1194
refl 9168
law 9172
subst 9170 9163 8361 9171 9173
+ 1 9165
= 9166 9175
spec 56 5 1194
refl 9164
law 9178
subst 9176 8193 5 9177 9179
subst 9167 9168 8426 9174 9180
* 51 25
+ 7237 55
= 9182 9183
* 51 8
+ 8193 55
= 9185 9186
all 9187
spec 74 51 1194
spec 9188 5 9189
spec 9184 8361 9190
subst 9162 9164 8426 9181 9191
refl 9021
law 9193
subst 9161 9019 8426 9192 9194
subst 9025 9026 8887 9159 9195
* 8882 1
+ 55 9150
= 9197 9198
spec 7890 8877 7891
spec 9199 8426 9200
subst 8884 9021 8887 9196 9201
subst 8884 8887 8808 9018 9202
* 8878 445
* 8882 8355
= 9205 9197
refl 9204
law 9207
subst 9206 445 8426 8786 9208
* 1 8355
= 8356 9210
= 666 1
+ 8877 51
+ 8881 51
= 9214 1
+ 51 942
+ 1 9216
+ 5 216
+ 51 8
= 9218 9219
spec 34 1 1194
spec 33 51 9221
spec 9220 942 9222
+ 942 51
+ 1 9224
+ 8880 51
+ 5 9226
= 9227 8
+ 8880 1
+ 1 8880
= 9229 9230
spec 15 942 1194
spec 9231 51 9232
refl 9225
law 9234
subst 9228 9224 9216 9233 9235
+ 8881 1
+ 5 9229
= 9237 9238
spec 22 942 4647
spec 9239 51 9240
subst 9215 9225 9217 9236 9241
subst 9215 9217 8878 9223 9242
s 8877
= 1 9214
+ 8877 0
s 9246
+ 8881 0
s 9248
= 9249 193
add0 8877
law 9251
refl 9247
law 9253
subst 9250 9246 8877 9252 9254
addS 8877 0
law 9256
subst 9215 9247 9244 9255 9257
refl 9213
law 9259
subst 9245 9213 9244 9258 9260
= 666 193
= 568 1
* 8528 1
* 7868 5
= 9265 1
+ 55 238
+ 8193 8584
= 9268 1
+ 1 238
+ 5 8584
= 9271 8
spec 8780 1 8781
refl 9270
law 9274
subst 9272 238 942 9273 9275
+ 1 8584
= 9268 9277
refl 9267
law 9279
subst 9278 55 1 8289 9280
subst 9269 9270 8877 9276 9281
* 7868 1
+ 55 8230
= 9283 9284
spec 7890 112 7891
spec 9285 1 9286
subst 9266 9267 8877 9282 9287
= 568 64
refl 288
law 9290
subst 9289 283 8528 8754 9291
subst 9263 9264 8877 9288 9292
refl 444
law 9294
subst 9262 288 8877 9293 9295
subst 9212 9244 9213 9261 9296
subst 9212 9213 8878 9243 9297
refl 446
law 9299
subst 9211 444 8878 9298 9300
subst 8876 9204 8879 9209 9301
subst 8876 8879 8808 9203 9302
refl 447
law 9304
subst 8875 446 8808 9303 9305
subst 8358 8809 8371 8874 9306
subst 8358 8371 451 8804 9307
gen 9308
gen 9309
gen 9310
gen 9311
mp 456 8353 9312
intro 9313
imp 423 7055
all 9315
imp 9316 89
all 9317
imp 9318 89
imp 204 9319
all 9320
spec 9320 1 1194
spec 92 1 1194
mp 92 9322 9323
intro 9324
imp 287 7055
all 9326
imp 9327 89
all 9328
imp 9329 89
imp 379 9330
imp 9320 9331
all 9332
= 7 0
imp 9334 89
all 9335
imp 9336 89
imp 9337 434
all 9338
imp 9339 89
all 9340
imp 9341 89
imp 97 9342
ind 9320
* 6 112
s 9345
* 9346 1
* 303 0
s 9348
= 9347 9349
imp 9350 89
all 9351
imp 9352 89
imp 9337 9353
all 9354
spec 9340 0 1194
spec 181 1 1194
imp 97 186
imp 5527 9358
= 665 17
imp 9360 89
all 9361
imp 9362 89
imp 108 5567
imp 9363 9364
all 9365
spec 125 193 1194
spec 9366 0 9367
spec 9359 1 9368
mp 9337 9369 1194
spec 97 1 1194
mp 97 9370 9371
mp 180 9357 9372
intro 9373
dne 9374
intro 9375
gen 9376
mp 9355 9356 9377
intro 9378
intro 9379
mp 9343 9344 9380
spec 6231 5 6232
mp 102 9382 6234
mp 379 9383 1194
mp 204 1194 9384
= 7 561
imp 9386 89
all 9387
imp 9388 89
* 1040 17
s 9390
= 7065 9391
imp 9392 89
all 9393
imp 9394 89
imp 9389 9395
all 9396
imp 9397 89
all 9398
imp 9399 89
* 384 5
= 9401 7280
imp 9402 89
all 9403
imp 9404 89
imp 9405 89
all 9406
= 169 112
imp 9408 89
all 9409
imp 9410 89
= 113 112
imp 9412 89
all 9413
imp 9414 89
* 514 5
= 9416 7291
imp 9417 89
all 9418
imp 9419 89
imp 9420 89
all 9421
imp 9422 89
imp 7046 9423
imp 7218 9424
imp 5681 9425
imp 5674 9426
imp 5150 5728
imp 229 9428
all 9429
* 685 5
s 7323
= 9431 9432
imp 9433 89
all 9434
imp 9435 89
imp 9436 89
all 9437
imp 9438 89
imp 379 9439
imp 5813 9440
imp 9430 9441
imp 5724 9442
all 9443
= 216 519
imp 9445 89
all 9446
imp 9447 89
= 59 690
imp 9449 89
all 9450
imp 9451 89
imp 363 9452
imp 229 9453
all 9454
* 4919 5
* 5905 1
s 9457
= 9456 9458
imp 9459 89
all 9460
imp 9461 89
imp 9462 89
all 9463
imp 9464 89
imp 379 9465
imp 375 9466
imp 9455 9467
imp 9448 9468
all 9469
all 9470
spec 400 112 1194
spec 9471 17 9472
spec 9444 17 9473
spec 9427 5 9474
mp 359 9475 1194
mp 371 9476 1194
spec 92 17 1194
mp 9415 9477 9478
mp 9411 9479 1194
= 7 563
imp 9481 89
all 9482
imp 9483 89
* 800 17
s 9485
= 7461 9486
imp 9487 89
all 9488
imp 9489 89
imp 9484 9490
all 9491
imp 9492 89
all 9493
imp 9494 89
= 7 768
imp 9496 89
all 9497
imp 9498 89
* 6006 1
* 1320 17
s 9501
= 9500 9502
imp 9503 89
all 9504
imp 9505 89
imp 9499 9506
all 9507
imp 9508 89
all 9509
imp 9510 89
* 127 9486
+ 9512 17
* 800 9513
s 9514
= 7461 9515
imp 9516 89
all 9517
imp 9518 89
imp 9484 9519
all 9520
* 17 7280
+ 9522 1
spec 9509 9523 1194
* 4919 1
= 9525 5
imp 9526 89
all 9527
imp 9528 89
s 7539
* 7114 9530
* 112 9530
+ 9532 5
* 1040 9533
s 9534
= 1 9515
* 800 1
s 9537
* 127 9538
+ 9539 1
* 800 9540
s 9541
* 7431 9538
= 9542 9543
* 1320 1
s 9545
* 5 9546
+ 9547 1
* 1320 9548
s 9549
* 1320 5
s 9551
* 9552 9546
= 9550 9553
all 9554
spec 411 1040 1194
spec 9555 112 9556
spec 9544 5 9557
refl 9535
law 9559
subst 9536 9535 9531 9558 9560
imp 4458 89
* 7431 9486
= 7461 9563
imp 9564 89
all 9565
imp 9566 89
* 1320 364
s 9568
= 9525 9569
imp 9570 89
all 9571
imp 9572 89
* 9569 5
= 9525 9574
imp 9575 89
all 9576
imp 9577 89
imp 9573 9578
= 7383 17
imp 9580 89
all 9581
imp 9582 89
= 7383 69
imp 9584 89
all 9585
imp 9586 89
imp 9583 9587
all 9588
* 193 512
s 9590
spec 249 9591 1194
spec 9589 7114 9592
spec 9579 9530 9593
= 7 364
imp 9595 89
all 9596
imp 9597 89
= 9500 9569
imp 9599 89
all 9600
imp 9601 89
imp 7458 9602
spec 9603 1 1194
spec 209 127 6998
spec 252 1 1194
spec 251 127 9606
mp 9484 9607 1194
mp 4960 9605 9608
mp 9562 9609 1194
mp 9598 9604 9610
mp 7465 9594 9611
mp 9567 1194 9612
intro 9613
* 1320 112
s 9615
* 9569 9616
= 9500 9617
imp 9618 89
all 9619
imp 9620 89
subst 6463 1 127 1194 6586
* 768 690
s 9623
* 9624 1
= 9625 5
imp 9626 89
all 9627
imp 9628 89
* 9530 7114
= 1 9563
* 7431 1
* 1 7431
= 9632 9633
spec 66 7114 1194
spec 9634 9530 9635
refl 9531
law 9637
subst 9631 9531 9630 9636 9638
* 563 519
s 9640
* 9641 1
= 9642 9486
imp 9643 89
all 9644
imp 9645 89
= 9625 9616
imp 9647 89
all 9648
imp 9649 89
* 9616 5
= 9625 9651
imp 9652 89
all 9653
imp 9654 89
imp 9650 9655
* 1288 734
s 9657
* 9658 1
= 9659 17
imp 9660 89
all 9661
imp 9662 89
= 9659 69
imp 9664 89
all 9665
imp 9666 89
imp 9663 9667
all 9668
* 561 512
s 9670
spec 249 9671 1194
spec 9669 9530 9672
spec 9656 7114 9673
* 9671 17
= 9675 9530
spec 9644 17 1194
mp 9676 9677 1194
intro 9678
mp 9646 9674 9679
subst 9629 9630 9531 9639 9680
subst 9621 127 1 9622 9681
mp 9567 1194 9682
intro 9683
mp 9562 9614 9684
intro 9685
dne 9686
subst 9529 9531 9535 9561 9687
intro 9688
gen 9689
mp 9521 9524 9690
intro 9691
mp 9511 1194 9692
intro 9693
gen 9694
mp 9404 1194 9695
intro 9696
dne 9697
mp 9495 1194 9698
intro 9699
gen 9700
mp 9407 9480 9701
intro 9702
dne 9703
mp 9400 1194 9704
intro 9705
gen 9706
mp 9318 9385 9707
intro 9708
dne 9709
intro 9710
intro 9711
gen 9712
mp 9333 9381 9713
mp 9321 9325 9714
intro 9715
intro 9716
gen 9717
gen 9718
mp 443 9314 9719
intro 9720
s 148
* 17 9722
+ 9723 5
* 112 9724
s 9725
= 9726 1
* 17 17
* 5 9728
* 1 9729
* 1 17
+ 9731 8383
+ 9730 9732
+ 51 9733
s 348
* 9735 9722
= 1 9736
= 9736 1
+ 51 8383
+ 51 9731
* 9739 9740
+ 51 8361
+ 51 8359
* 9742 9743
= 9744 1
+ 9730 8383
+ 9740 9746
* 5 8364
+ 9748 8361
+ 9743 9749
= 9750 1
+ 9731 9746
+ 51 9752
+ 8359 9749
+ 51 9754
= 9755 216
+ 9748 1
+ 8359 9757
+ 8359 1
+ 9748 9759
= 9758 9760
+ 8384 8
+ 8384 1
+ 5 9763
= 9762 9764
all 9765
spec 34 9731 1194
spec 9766 9730 9767
spec 9761 8383 9768
refl 9753
law 9770
subst 9756 9752 9733 9769 9771
+ 9743 1
+ 51 9759
= 9773 9774
+ 7886 1
= 9776 9219
all 9777
spec 23 51 1194
spec 9778 9731 9779
spec 9775 9746 9780
subst 9751 9753 9734 9772 9781
* 51 9740
* 8383 9740
+ 9783 9784
* 51 9743
* 8361 9743
+ 9786 9787
= 9788 1
+ 9740 9784
+ 9743 9787
= 9791 9773
= 9787 1
+ 8383 9730
+ 8361 1
+ 1 8361
= 9795 9796
spec 15 8383 1194
spec 9797 9730 9798
* 8383 9731
+ 8681 9800
* 8361 51
* 8361 8359
+ 9802 9803
= 9804 1
+ 8383 9800
+ 8361 9803
= 9807 9795
= 9803 1
* 1 9728
* 5 9810
* 5 8363
* 17 9812
= 9813 1
* 64 9728
spec 8690 9728 8691
* 59 9728
* 69 8363
* 1 8363
= 9818 9819
= 70 9731
spec 66 5 1194
spec 9821 1 9822
refl 9817
law 9824
subst 9820 59 64 9823 9825
= 1 9818
spec 4672 1 4673
spec 84 9728 9828
subst 9827 9817 9811 9829 9825
subst 9814 9817 9815 9826 9830
subst 9814 9815 9730 9816 9831
* 17 9731
* 5 9833
* 112 8359
* 17 9835
= 9836 70
= 9835 1
* 9731 17
* 8359 1
* 5 238
= 9840 9841
spec 85 17 8227
spec 9842 17 9843
* 70 17
* 148 112
= 9846 942
= 238 942
spec 66 17 1194
spec 9848 1 9849
refl 9845
law 9851
subst 9847 70 9731 9850 9852
= 1 9846
spec 8620 1 8621
spec 4671 17 9855
subst 9854 9845 9833 9856 9852
subst 9838 9845 9839 9853 9857
subst 9838 9839 9810 9844 9858
refl 9834
law 9860
subst 9837 9833 9810 9859 9861
* 17 238
= 8708 9863
spec 4672 17 4673
spec 9864 9731 9865
subst 9809 9834 9811 9862 9866
subst 9809 9811 9730 9832 9867
refl 9806
law 9869
subst 9808 9800 9730 9868 9870
+ 1 9803
= 9804 9872
spec 53 8383 1194
refl 9801
law 9875
subst 9873 8681 8383 9874 9876
subst 9805 9806 9794 9871 9877
* 8361 216
+ 9802 8708
= 9879 9880
* 8386 8
* 8386 5
+ 9883 8614
= 9882 9884
all 9885
spec 74 8383 1194
spec 9886 51 9887
spec 9881 9731 9888
subst 9793 9801 9794 9878 9889
subst 9793 9794 9746 9799 9890
refl 9790
law 9892
subst 9792 9784 9746 9891 9893
+ 1 9787
= 9788 9895
= 9786 1
* 51 51
* 51 9731
+ 9898 9899
* 51 8359
+ 9898 9901
= 9902 1
+ 51 9899
+ 51 9901
= 9905 216
spec 56 9731 1194
refl 9904
law 9908
subst 9906 9899 9731 9907 9909
+ 1 9901
= 9902 9911
spec 56 51 1194
refl 9900
law 9914
subst 9912 9898 51 9913 9915
subst 9903 9904 9740 9910 9916
* 51 216
+ 9898 55
= 9918 9919
spec 9188 51 9189
spec 9920 9731 9921
subst 9897 9900 9740 9917 9922
refl 9785
law 9924
subst 9896 9783 9740 9923 9925
subst 9789 9790 9747 9894 9926
* 9742 1
+ 55 8708
= 9928 9929
spec 7890 8383 7891
spec 9930 9740 9931
subst 9745 9785 9747 9927 9932
subst 9745 9747 9734 9782 9933
* 9739 402
* 9742 9722
= 9936 9928
= 9722 1
+ 9731 51
+ 1 8359
= 9759 9940
spec 15 9731 1194
spec 9941 51 9942
s 9731
+ 8359 51
= 1 9945
= 9945 1
+ 9731 0
s 9948
+ 8359 0
s 9950
= 9951 193
add0 9731
law 9953
refl 9949
law 9955
subst 9952 9948 9731 9954 9956
addS 9731 0
law 9958
subst 9947 9949 9944 9957 9959
refl 9939
law 9961
subst 9946 9939 9944 9960 9962
= 9722 193
refl 402
law 9965
subst 9964 70 9731 9850 9966
subst 9938 9944 9939 9963 9967
subst 9938 9939 9740 9943 9968
refl 9935
law 9970
subst 9937 402 9740 9969 9971
* 1 9722
= 9736 9973
= 9735 1
+ 8383 51
spec 9797 51 9798
s 8383
+ 8361 51
= 1 9979
= 9979 1
+ 8383 0
s 9982
+ 8361 0
s 9984
= 9985 193
add0 8383
law 9987
refl 9983
law 9989
subst 9986 9982 8383 9988 9990
addS 8383 0
law 9992
subst 9981 9983 9978 9991 9993
refl 9976
law 9995
subst 9980 9976 9978 9994 9996
= 9735 193
spec 9848 5 9849
refl 407
law 10000
subst 9998 69 8383 9999 10001
subst 9975 9978 9976 9997 10002
subst 9975 9976 9739 9977 10003
refl 408
law 10005
subst 9974 407 9739 10004 10006
subst 9738 9935 9741 9972 10007
subst 9738 9741 9734 9934 10008
subst 9737 408 9734 10009 10006
+ 9733 51
+ 8359 8361
+ 9748 10012
+ 10013 51
= 10014 1
+ 51 9732
+ 9730 10016
+ 9748 216
+ 51 9757
= 10018 10019
* 17 8389
+ 10021 8
+ 10021 1
+ 5 10023
= 10022 10024
all 10025
spec 34 9730 1194
spec 10026 51 10027
spec 10020 9732 10028
+ 9732 51
+ 9730 10030
+ 10012 51
+ 9748 10032
= 10033 9757
= 10032 1
+ 9731 9739
+ 8359 216
= 10037 9774
spec 9766 51 9767
spec 10038 8383 10039
+ 9731 9976
+ 8359 9979
= 10042 9759
refl 10041
law 10044
subst 10043 9976 9739 9977 10045
+ 10012 1
+ 8359 9795
= 10047 10048
+ 8384 5
+ 10050 1
= 10051 9762
all 10052
spec 23 9731 1194
spec 10053 8383 10054
spec 10049 51 10055
subst 10035 10041 10036 10046 10056
subst 10035 10036 10016 10040 10057
refl 10031
law 10059
subst 10034 10030 10016 10058 10060
+ 10013 1
+ 9748 10047
= 10062 10063
+ 10021 5
+ 10065 1
= 10066 10022
all 10067
spec 23 9730 1194
spec 10068 9732 10069
spec 10064 51 10070
subst 10015 10031 10017 10061 10071
subst 10015 10017 9734 10029 10072
s 9733
= 1 10014
+ 9733 0
s 10076
+ 10013 0
s 10078
= 10079 193
add0 9733
law 10081
refl 10077
law 10083
subst 10080 10076 9733 10082 10084
addS 9733 0
law 10086
subst 10015 10077 10074 10085 10087
refl 10011
law 10089
subst 10075 10011 10074 10088 10090
= 9726 193
= 9725 1
* 1 8383
+ 10094 5
+ 1 10095
* 17 10096
* 5 8361
+ 10098 17
+ 5 10099
* 112 10100
= 10101 1
* 17 10095
+ 70 10103
* 112 10099
+ 148 10105
= 10106 1
+ 9731 10103
+ 8359 10105
= 10109 9759
= 10105 1
* 17 10094
+ 10112 69
* 112 10098
+ 10114 348
= 10115 1
+ 9730 69
+ 9748 348
= 10118 9757
refl 10117
law 10120
subst 10119 69 8383 9999 10121
+ 1 348
= 10115 10123
= 10114 1
* 17 8383
* 1 10126
* 5 9076
= 10128 59
= 9076 1
* 8383 17
spec 9864 17 9865
* 69 17
= 9082 942
refl 10133
law 10135
subst 10134 69 8383 9999 10136
= 1 9082
* 348 1
* 112 70
= 10139 10140
spec 8620 5 8621
spec 10141 17 10142
subst 10138 10133 10126 10143 10136
subst 10130 10133 10131 10137 10144
subst 10130 10131 9729 10132 10145
refl 10127
law 10147
subst 10129 10126 9729 10146 10148
* 9731 8383
spec 9842 8383 9843
* 70 8383
* 148 8361
= 10153 8362
refl 10152
law 10155
subst 10154 70 9731 9850 10156
= 1 10153
spec 4671 8383 9855
subst 10158 10152 10112 10159 10156
subst 10125 10152 10150 10157 10160
subst 10125 10150 10127 10151 10161
subst 10125 10127 9730 10149 10162
refl 10113
law 10164
subst 10124 10112 9730 10163 10165
subst 10116 10117 9746 10122 10166
+ 10098 1
* 112 10168
+ 10114 238
= 10169 10170
spec 8587 10094 8588
spec 10171 5 10172
subst 10111 10113 9746 10167 10173
refl 10108
law 10175
subst 10110 10103 9746 10174 10176
+ 1 10105
= 10106 10178
refl 10104
law 10180
subst 10179 70 9731 9850 10181
subst 10107 10108 9752 10177 10182
spec 8587 1 8588
spec 7735 10095 10184
subst 10102 10104 9752 10183 10185
subst 10102 9752 9733 9769 10186
= 9725 238
= 9724 1
+ 10095 1
+ 10099 5
= 10191 1
+ 10094 13
+ 10098 8
+ 5 10168
= 10194 10195
* 17 8386
+ 10197 8
+ 10197 1
+ 5 10199
= 10198 10200
all 10201
spec 34 10094 1194
spec 10202 1 10203
spec 10196 5 10204
+ 10094 8
+ 10098 18
= 10207 10168
refl 10206
law 10209
subst 10208 8 13 7934 10210
+ 10099 1
+ 10098 25
= 10212 10213
+ 10197 5
+ 10215 1
= 10216 10198
all 10217
spec 23 10094 1194
spec 10218 5 10219
spec 10214 1 10220
subst 10192 10206 10193 10211 10221
subst 10192 10193 10096 10205 10222
= 9724 13
= 9723 1
* 5 9740
* 17 9743
= 10227 1
+ 5 10094
spec 7024 10094 7025
* 5 9731
+ 7719 10231
* 17 8359
+ 7722 10233
= 10234 1
+ 5 10231
+ 17 10233
= 10237 25
= 10233 1
* 64 17
spec 8690 17 8691
* 59 17
* 69 112
= 10243 942
refl 10242
law 10245
subst 10244 59 64 9823 10246
= 1 10243
spec 84 17 9828
subst 10248 10242 10231 10249 10246
subst 10239 10242 10240 10247 10250
subst 10239 10240 10094 10241 10251
refl 10236
law 10253
subst 10238 10231 10094 10252 10254
+ 1 10233
= 10234 10256
refl 10232
law 10258
subst 10257 7719 5 7745 10259
subst 10235 10236 10229 10255 10260
spec 7752 9731 7753
subst 10228 10232 10229 10261 10262
subst 10228 10229 10095 10230 10263
= 9723 70
refl 403
law 10266
subst 10265 402 9740 9969 10267
subst 10225 10226 10095 10264 10268
refl 404
law 10270
subst 10224 403 10095 10269 10271
subst 10189 10190 10096 10223 10272
refl 405
law 10274
subst 10188 404 10096 10273 10275
subst 10093 10097 9733 10187 10276
refl 406
law 10278
subst 10092 405 9733 10277 10279
subst 9727 10074 10011 10091 10280
subst 9727 10011 9734 10073 10281
subst 9727 9734 408 10010 10282
gen 10283
gen 10284
gen 10285
mp 412 9721 10286
intro 10287
* 5340 5
* 9671 1
s 10290
= 10289 10291
imp 10292 89
all 10293
imp 10294 89
imp 10295 89
all 10296
imp 10297 89
= 58 364
imp 10299 89
all 10300
spec 5680 193 1194
spec 220 1 1194
mp 220 10302 10303
= 113 127
imp 10305 89
all 10306
imp 10307 89
imp 635 186
imp 5489 10309
spec 9366 17 9367
spec 10310 112 10311
+ 193 5
= 10313 17
spec 421 5 1194
+ 6 17
= 10316 1
+ 51 13
+ 168 5
= 1 10319
= 10319 1
+ 51 17
+ 10322 5
= 10323 1
+ 51 18
= 10325 216
refl 9219
law 10327
subst 10326 8 13 7934 10328
+ 10322 1
+ 51 25
= 10330 10331
spec 9778 5 9779
spec 10332 1 10333
subst 10324 9219 10318 10329 10334
= 10319 13
= 168 1
+ 5 51
spec 7024 51 7025
+ 17 51
= 1 10340
= 10340 1
s 1205
+ 17 0
s 10344
= 10345 193
refl 10343
law 10347
subst 10346 1205 5 1207 10348
addS 5 0
law 10350
subst 10342 10343 6 10349 10351
refl 10338
law 10353
subst 10341 10338 6 10352 10354
subst 10337 10338 7886 10339 10355
refl 7
law 10357
subst 10336 6 7886 10356 10358
subst 10321 9776 10318 10335 10359
subst 10320 7 10318 10360 10358
+ 216 5
spec 9778 1 9779
spec 9777 5 10363
= 10316 42
= 6 1
+ 1 51
spec 15 1 1194
spec 14 51 10368
= 1 10338
= 10338 1
+ 1 0
s 10372
= 10343 193
add0 1
law 10375
refl 10373
law 10377
subst 10374 10372 1 10376 10378
addS 1 0
law 10380
subst 10371 10373 193 10379 10381
refl 10367
law 10383
subst 10370 10367 193 10382 10384
subst 10366 10367 216 10369 10385
refl 10313
law 10387
subst 10365 193 216 10386 10388
subst 10317 10362 10318 10364 10389
subst 10317 10318 7 10361 10390
subst 10317 7 17 1194 10391
mp 10314 10315 10392
intro 10393
mp 423 10312 10394
mp 10308 10395 1194
mp 7046 10304 10396
* 5839 5
s 9642
= 10398 10399
imp 10400 89
all 10401
imp 10402 89
imp 10403 89
all 10404
imp 10405 89
* 5340 1
* 5339 5339
* 5339 10408
s 10409
= 10407 10410
imp 10411 89
all 10412
= 216 5339
imp 10414 89
all 10415
imp 10416 89
spec 346 380 1194
= 216 568
imp 10419 89
all 10420
imp 10421 89
imp 229 10422
imp 7226 10423
spec 236 168 1194
spec 10424 364 10425
mp 7222 10426 7258
mp 5724 10427 1194
mp 10417 10418 10428
* 1025 5
s 9625
= 10430 10431
imp 10432 89
all 10433
imp 10434 89
imp 10435 89
all 10436
imp 10437 89
* 561 17
* 561 5838
* 10439 10440
+ 10441 5
* 5839 10442
= 10443 10399
imp 10444 89
all 10445
imp 10446 89
* 283 5
* 283 5339
* 10448 10449
+ 10450 1
spec 10436 10451 1194
* 5340 10451
* 9671 10450
s 10454
= 10453 10455
spec 10445 10450 1194
= 10443 1
* 5340 10450
+ 10459 10407
* 5839 10441
+ 10461 10398
= 10462 1
+ 10459 10410
* 5838 5838
* 5838 10465
s 10466
+ 10461 10467
= 10468 1
* 513 10450
s 10470
+ 10459 10471
* 5732 10441
s 10473
+ 10461 10474
= 10475 1
+ 5340 513
* 10477 10450
s 10478
+ 5839 5732
* 10480 10441
s 10481
* 1 10441
s 10483
= 10482 10484
= 1 9641
= 9641 1
+ 283 168
* 10488 512
s 10489
+ 561 283
* 10491 519
s 10492
= 10493 1
+ 5339 513
s 10495
= 1 10480
+ 5839 1
+ 5838 1
s 10499
= 10498 10500
spec 11 5339 1194
spec 10501 513 10502
refl 10477
law 10504
subst 10497 10477 10496 10503 10505
= 10493 193
* 10491 1
+ 571 288
= 10508 10509
+ 563 5
* 10511 1
+ 6459 59
= 10512 10513
all 10514
spec 80 283 1194
spec 10515 168 10516
spec 10510 512 10517
refl 10490
law 10519
subst 10507 10489 10495 10518 10520
subst 10494 10496 10477 10506 10521
s 2840
= 9641 10523
+ 283 17
s 10525
= 1 10491
addS 283 17
law 10528
refl 10488
law 10530
subst 10527 10488 10526 10529 10531
= 563 193
+ 561 112
= 1 10534
refl 10525
law 10536
subst 10535 10525 127 1194 10537
refl 561
law 10539
subst 10533 127 10525 10538 10540
subst 7897 10526 10488 10532 10541
refl 9671
law 10543
subst 10524 561 10488 10542 10544
subst 10487 10490 10477 10522 10545
subst 10486 9671 10477 10546 10544
refl 10479
law 10548
subst 10485 10477 9671 10547 10549
+ 10459 10470
s 10551
+ 10461 10473
s 10553
= 10554 193
= 1 10481
* 10480 1
* 5839 1
* 5732 1
+ 10558 10559
= 10557 10560
+ 1025 5
* 10562 1
* 1025 1
+ 10564 59
= 10563 10565
all 10566
spec 80 5340 1194
spec 10567 513 10568
spec 10561 10450 10569
refl 10478
law 10571
subst 10556 10478 10551 10570 10572
refl 10552
law 10574
subst 10555 10551 10478 10573 10575
addS 10459 10470
law 10577
subst 10476 10552 10479 10576 10578
subst 10476 10479 10455 10550 10579
+ 10461 193
= 10468 10581
= 1 10473
= 10473 1
* 168 10448
* 512 10449
* 10585 10586
* 519 10440
* 1 10588
= 10589 10466
* 283 10439
= 1 10591
= 10591 1
* 168 5
* 283 10594
* 283 17
* 561 10596
= 10597 571
refl 10595
law 10599
subst 10598 10594 512 1194 10600
+ 10098 8359
+ 8383 10602
+ 5 10603
= 1 10597
= 10597 1
+ 5 8383
* 8528 10607
* 7868 8366
= 10609 1
+ 10607 10602
+ 8366 1
+ 17 9795
= 10612 10613
spec 7626 8383 7627
spec 10614 10602 10615
* 51 10607
* 112 10607
+ 10617 10618
* 51 8366
* 127 8366
+ 10620 10621
= 10622 1
+ 10607 10618
+ 8366 10621
= 10625 10612
= 10621 1
+ 8359 10098
+ 1 8384
= 9763 10629
spec 15 8359 1194
spec 10630 10098 10631
* 112 8383
+ 148 10633
* 127 8361
+ 146 10635
= 10636 1
+ 8359 10633
+ 8384 10635
= 10639 9763
= 10635 1
* 5 348
* 17 8354
= 10643 70
refl 10642
law 10645
subst 10644 348 8361 8782 10646
* 8359 17
* 8384 1
* 17 8230
= 10649 10650
spec 4672 112 4673
spec 10651 17 10652
* 148 17
* 146 112
= 10655 942
refl 10654
law 10657
subst 10656 148 8359 9117 10658
= 1 10655
* 146 1
* 127 70
= 10661 10662
spec 9092 5 9093
spec 10663 17 10664
subst 10660 10654 10633 10665 10658
subst 10641 10654 10648 10659 10666
subst 10641 10648 10642 10653 10667
subst 10641 10642 10098 10647 10668
refl 10638
law 10670
subst 10640 10633 10098 10669 10671
+ 1 10635
= 10636 10673
refl 10634
law 10675
subst 10674 148 8359 9117 10676
subst 10637 10638 10628 10672 10677
* 127 25
+ 146 8230
= 10679 10680
* 364 8
+ 8232 7883
= 10682 10683
all 10684
spec 74 112 1194
spec 10685 5 10686
spec 10681 8383 10687
subst 10627 10634 10628 10678 10688
subst 10627 10628 10602 10632 10689
refl 10624
law 10691
subst 10626 10618 10602 10690 10692
+ 1 10621
= 10622 10694
= 10620 1
* 51 8383
+ 8193 10697
+ 7237 9163
= 10699 1
+ 5 10697
+ 17 9163
= 10702 25
spec 56 8383 1194
refl 10701
law 10705
subst 10703 10697 8383 10704 10706
+ 1 9163
= 10699 10708
refl 10698
law 10710
subst 10709 8193 5 9177 10711
subst 10700 10701 10607 10707 10712
spec 9184 8383 9190
subst 10696 10698 10607 10713 10714
refl 10619
law 10716
subst 10695 10617 10607 10715 10717
subst 10623 10624 10611 10693 10718
spec 9285 10607 9286
subst 10610 10619 10611 10719 10720
subst 10610 10611 10604 10616 10721
* 8528 10594
* 7868 10596
= 10724 9283
= 10596 1
* 10322 5
* 8528 17
= 10728 1
+ 8193 69
+ 7237 348
= 10731 1
+ 5 69
+ 17 348
= 10734 25
refl 10733
law 10736
subst 10735 69 8383 9999 10737
= 10731 10123
refl 10730
law 10740
subst 10739 8193 5 9177 10741
subst 10732 10733 10607 10738 10742
= 9264 9267
spec 7890 17 7891
spec 10744 5 10745
subst 10729 10730 10607 10743 10746
= 10596 9731
= 283 1
spec 4759 51 4760
= 1 8736
= 8736 1
= 8741 193
add0 17
law 10754
refl 10345
law 10756
subst 10753 10344 17 10755 10757
addS 17 0
law 10759
subst 10752 10345 168 10758 10760
refl 10340
law 10762
subst 10751 10340 168 10761 10763
subst 10749 10340 10322 10750 10764
refl 10594
law 10766
subst 10748 168 10322 10765 10767
subst 10726 10727 10607 10747 10768
refl 10723
law 10770
subst 10725 10594 10607 10769 10771
* 1 10596
= 10597 10773
subst 10774 283 8528 8754 10600
subst 10606 10723 10608 10772 10775
subst 10606 10608 10604 10722 10776
subst 10605 10595 10604 10777 10600
+ 5 8359
* 10322 10779
+ 17 8384
* 8528 10781
= 10782 1
+ 8383 10098
+ 10779 10784
+ 8361 10197
+ 10781 10786
= 10787 1
+ 8359 10784
+ 5 10789
+ 8384 10786
+ 17 10791
= 10792 25
= 10791 1
+ 8383 10628
+ 8384 10197
+ 8361 10796
= 10797 9795
refl 10795
law 10799
subst 10798 10628 10602 10632 10800
+ 8384 9795
+ 8361 9763
= 10802 10803
+ 8499 8
+ 8499 1
+ 5 10806
= 10805 10807
all 10808
spec 34 8359 1194
spec 10809 8383 10810
spec 10804 10098 10811
subst 10794 10795 10603 10801 10812
refl 10790
law 10814
subst 10793 10789 10603 10813 10815
+ 10781 1
+ 17 9763
= 10817 10818
spec 7626 8359 7627
spec 10819 10784 10820
subst 10788 10790 10604 10816 10821
* 51 10779
* 17 10779
+ 10823 10824
* 51 10781
* 112 10781
+ 10826 10827
= 10828 1
+ 10779 10824
+ 10781 10827
= 10831 10817
= 10827 1
+ 69 10233
* 112 8384
+ 348 10835
= 10836 1
+ 8383 10233
+ 8361 10835
= 10839 9795
= 10835 1
* 8383 112
spec 9864 112 9865
* 348 127
= 10844 2875
refl 10243
law 10846
subst 10845 69 8383 9999 10847
= 1 10844
spec 10141 112 10142
subst 10849 10243 10233 10850 10847
subst 10841 10243 10842 10848 10851
subst 10841 10842 10098 10843 10852
refl 10838
law 10854
subst 10840 10233 10098 10853 10855
+ 1 10835
= 10836 10857
refl 10834
law 10859
subst 10858 69 8383 9999 10860
subst 10837 10838 10784 10856 10861
* 112 25
+ 348 238
= 10863 10864
spec 8587 5 8588
spec 10865 8359 10866
subst 10833 10834 10784 10862 10867
refl 10830
law 10869
subst 10832 10824 10784 10868 10870
+ 1 10827
= 10828 10872
= 10826 1
+ 8193 9901
* 51 8384
+ 7237 10876
= 10877 1
+ 5 9901
+ 17 10876
= 10880 25
spec 56 8359 1194
refl 10879
law 10883
subst 10881 9901 8359 10882 10884
+ 1 10876
= 10877 10886
refl 10875
law 10888
subst 10887 8193 5 9177 10889
subst 10878 10879 10779 10885 10890
spec 9184 8359 9190
subst 10874 10875 10779 10891 10892
refl 10825
law 10894
subst 10873 10823 10779 10893 10895
subst 10829 10830 10785 10871 10896
spec 10744 10779 10745
subst 10783 10825 10785 10897 10898
subst 10783 10785 10604 10822 10899
* 10322 10448
* 8528 10439
= 10902 9264
= 10439 1
* 8528 5
* 7868 17
= 10906 1
+ 8193 148
+ 7237 146
= 10909 1
+ 5 148
+ 17 146
= 10912 25
refl 10911
law 10914
subst 10913 148 8359 9117 10915
+ 1 146
= 10909 10917
refl 10908
law 10919
subst 10918 8193 5 9177 10920
subst 10910 10911 10779 10916 10921
spec 9285 5 9286
subst 10907 10908 10779 10922 10923
= 10439 9731
refl 10448
law 10926
subst 10925 283 8528 8754 10927
subst 10904 10905 10779 10924 10928
refl 10901
law 10930
subst 10903 10448 10779 10929 10931
* 1 10439
= 10591 10933
refl 10585
law 10935
subst 10934 168 10322 10765 10936
subst 10593 10901 10780 10932 10937
subst 10593 10780 10604 10900 10938
subst 10593 10604 10595 10778 10939
subst 10593 10595 5339 10601 10940
subst 10592 10585 5339 10941 10936
* 5838 1
= 10943 10466
= 1 10588
= 10588 1
* 512 283
* 10947 5339
* 519 561
* 10949 5838
* 1 5838
= 10950 10951
* 519 1
= 10953 2840
spec 66 512 1194
spec 10954 283 10955
refl 10948
law 10957
subst 10952 10947 5339 10956 10958
= 1 10950
* 10949 1
* 519 571
= 10961 10962
* 690 5
* 10964 1
* 690 59
= 10965 10966
all 10967
spec 86 512 1194
spec 10968 283 10969
spec 10963 5339 10970
subst 10960 10948 10586 10971 10958
subst 10946 10948 10408 10959 10972
refl 10586
law 10974
subst 10945 10586 10408 10973 10975
refl 10409
law 10977
subst 10944 10408 10586 10976 10978
subst 10590 5339 10585 10942 10979
* 10439 1
* 5732 10981
* 10591 10953
= 10982 10983
* 7340 59
* 690 1
* 568 10986
= 10985 10987
all 10988
* 6455 59
* 4899 70
= 10990 10991
all 10992
all 10993
spec 354 168 1194
spec 10994 512 10995
spec 10989 10448 10996
spec 10984 10449 10997
subst 10584 10587 10409 10980 10998
refl 10470
law 11000
subst 10583 10470 10409 10999 11001
refl 10464
law 11003
subst 10582 10409 10470 11002 11004
subst 10469 10472 10455 10580 11005
+ 10461 1
= 10462 11007
refl 10460
law 11009
subst 11008 10407 10410 1194 11010
subst 10463 10464 10455 11006 11011
+ 10441 1
* 5839 11013
+ 10461 10558
= 11014 11015
* 1025 8
+ 10430 10564
= 11017 11018
all 11019
spec 74 5340 1194
spec 11020 10450 11021
spec 11016 1 11022
subst 10458 10460 10455 11012 11023
mp 10456 10457 11024
intro 11025
mp 10447 10452 11026
intro 11027
mp 10438 1194 11028
intro 11029
gen 11030
mp 10413 10429 11031
intro 11032
dne 11033
mp 10406 1194 11034
intro 11035
gen 11036
mp 10301 10397 11037
intro 11038
dne 11039
mp 10298 1194 11040
intro 11041
gen 11042
mp 378 1194 11043
intro 11044
dne 11045
intro 11046
intro 11047
intro 11048
intro 11049
gen 11050
gen 11051
gen 11052
gen 11053
mp 401 10288 11054
intro 11055
* 8354 69
= 11057 1
* 112 83
* 112 69
* 127 11060
= 11061 1
* 112 8689
* 146 148
= 1 11064
spec 10663 70 10664
refl 350
law 11067
subst 11065 350 11063 11066 11068
= 11061 8230
= 11060 1
* 17 148
= 1 11072
= 11072 1
= 11072 70
refl 8689
law 11076
subst 11075 70 9731 9850 11077
subst 11074 10231 10094 10252 11078
subst 11073 8689 10094 11079 11077
* 17 64
= 10633 1
* 1 69
= 10642 59
refl 11083
law 11085
subst 11084 69 8383 9999 11086
* 9731 5
spec 9842 5 9843
* 70 5
= 10654 9731
refl 11090
law 11092
subst 11091 70 9731 9850 11093
= 1 10654
spec 4671 5 9855
subst 11095 11090 11081 11096 11093
subst 11082 11090 11088 11094 11097
subst 11082 11088 11083 11089 11098
subst 11082 11083 10094 11087 11099
= 11060 238
refl 83
law 11102
subst 11101 59 64 9823 11103
subst 11071 11081 10094 11100 11104
subst 11071 10094 8689 11080 11105
refl 11059
law 11107
subst 11070 83 8689 11106 11108
subst 11062 11063 350 11069 11109
spec 9091 59 9094
subst 11058 11059 350 11110 11111
gen 11112
gen 11113
gen 11114
gen 11115
mp 355 11056 11116
intro 11117
spec 337 1 1194
mp 229 11119 1194
* 168 1
* 17 9728
s 11122
= 11121 11123
imp 11124 89
all 11125
imp 11126 89
s 59
* 6 11128
= 11129 341
spec 11125 11128 1194
s 64
* 193 11132
* 1 1
* 1 11134
s 11135
= 11133 11136
subst 6020 5 193 1194 6022
s 6
* 6 5
s 11140
* 11139 11141
= 11142 1
+ 11134 11135
+ 11134 11144
+ 11134 11145
+ 1 11146
+ 1 11147
+ 1 11148
+ 51 11149
+ 51 11150
* 193 193
* 193 11152
s 11153
* 6 6
* 6 11155
s 11156
= 1 11157
= 11157 1
+ 11150 51
+ 339 340
+ 339 11161
+ 339 11162
+ 5 11163
+ 5 11164
+ 5 11165
+ 51 11166
+ 11167 51
= 11168 1
+ 11149 51
+ 51 11170
+ 11166 51
+ 51 11172
= 11173 216
= 11172 1
+ 51 11148
+ 1 11176
spec 9220 11148 9222
+ 11148 51
+ 1 11179
+ 11165 51
+ 5 11181
= 11182 8
= 11181 1
+ 51 11147
+ 1 11185
spec 9220 11147 9222
+ 11147 51
+ 1 11188
+ 11164 51
+ 5 11190
= 11191 8
= 11190 1
+ 51 11146
+ 1 11194
spec 9220 11146 9222
+ 11146 51
+ 1 11197
+ 11163 51
+ 5 11199
= 11200 8
= 11199 1
+ 51 11145
+ 11134 11203
+ 339 216
+ 339 1
+ 51 11206
= 11205 11207
+ 9728 8
+ 9728 1
+ 5 11210
= 11209 11211
all 11212
spec 34 11134 1194
spec 11213 51 11214
spec 11208 11145 11215
+ 11145 51
+ 11134 11217
+ 11162 51
+ 339 11219
= 11220 11206
= 11219 1
+ 51 11144
+ 11134 11223
spec 11208 11144 11215
+ 11144 51
+ 11134 11226
+ 11161 51
+ 339 11228
= 11229 11206
= 11228 1
+ 51 11135
+ 11134 11232
spec 11208 11135 11215
+ 11135 51
+ 11134 11235
+ 340 51
+ 339 11237
= 11238 11206
+ 340 1
+ 1 340
= 11240 11241
spec 15 11135 1194
spec 11242 51 11243
refl 11236
law 11245
subst 11239 11235 11232 11244 11246
+ 11161 1
+ 339 11240
= 11248 11249
+ 9728 5
+ 11251 1
= 11252 11209
all 11253
spec 23 11134 1194
spec 11254 11135 11255
spec 11250 51 11256
subst 11231 11236 11233 11247 11257
subst 11231 11233 11223 11234 11258
refl 11227
law 11260
subst 11230 11226 11223 11259 11261
+ 11162 1
+ 339 11248
= 11263 11264
spec 11254 11144 11255
spec 11265 51 11266
subst 11222 11227 11224 11262 11267
subst 11222 11224 11203 11225 11268
refl 11218
law 11270
subst 11221 11217 11203 11269 11271
+ 11163 1
+ 339 11263
= 11273 11274
spec 11254 11145 11255
spec 11275 51 11276
subst 11202 11218 11204 11272 11277
subst 11202 11204 11194 11216 11278
refl 11198
law 11280
subst 11201 11197 11194 11279 11281
+ 11164 1
+ 5 11273
= 11283 11284
spec 22 11146 4647
spec 11285 51 11286
subst 11193 11198 11195 11282 11287
subst 11193 11195 11185 11196 11288
refl 11189
law 11290
subst 11192 11188 11185 11289 11291
+ 11165 1
+ 5 11283
= 11293 11294
spec 22 11147 4647
spec 11295 51 11296
subst 11184 11189 11186 11292 11297
subst 11184 11186 11176 11187 11298
refl 11180
law 11300
subst 11183 11179 11176 11299 11301
+ 11166 1
+ 5 11293
= 11303 11304
spec 22 11148 4647
spec 11305 51 11306
subst 11175 11180 11177 11302 11307
subst 11175 11177 11150 11178 11308
refl 11171
law 11310
subst 11174 11170 11150 11309 11311
+ 11167 1
+ 51 11303
= 11313 11314
spec 9778 11149 9779
spec 11315 51 11316
subst 11169 11171 11151 11312 11317
s 11150
= 1 11168
+ 11150 0
s 11321
+ 11167 0
s 11323
= 11324 193
add0 11150
law 11326
refl 11322
law 11328
subst 11325 11321 11150 11327 11329
addS 11150 0
law 11331
subst 11169 11322 11319 11330 11332
refl 11160
law 11334
subst 11320 11160 11319 11333 11335
= 11157 193
= 11156 1
+ 1 11134
+ 1 11339
+ 51 11340
* 216 11341
+ 5 339
+ 5 11343
+ 51 11344
* 7886 11345
= 11346 1
+ 1 11145
+ 11341 11348
+ 5 11162
+ 11345 11350
= 11351 1
+ 11340 11348
+ 51 11353
+ 11344 11350
+ 51 11355
= 11356 216
= 11355 1
+ 11339 11348
+ 1 11359
+ 11343 11350
+ 5 11361
= 11362 8
= 11361 1
+ 11134 11348
+ 1 11365
+ 339 11350
+ 5 11367
= 11368 8
+ 339 8
+ 5 11206
= 11370 11371
spec 11213 1 11214
spec 11372 11145 11373
refl 11366
law 11375
subst 11369 11365 11147 11374 11376
+ 11343 1
= 11378 11371
spec 22 11134 4647
spec 11379 11348 11380
subst 11364 11366 11148 11377 11381
refl 11360
law 11383
subst 11363 11359 11148 11382 11384
+ 11344 1
+ 5 11378
= 11386 11387
spec 22 11339 4647
spec 11388 11348 11389
subst 11358 11360 11149 11385 11390
refl 11354
law 11392
subst 11357 11353 11149 11391 11393
+ 11345 1
+ 51 11386
= 11395 11396
spec 9778 11340 9779
spec 11397 11348 11398
subst 11352 11354 11150 11394 11399
* 51 11341
* 1 11341
+ 11401 11402
* 51 11345
* 5 11345
+ 11404 11405
= 11406 1
+ 11341 11402
+ 11345 11405
= 11409 11395
= 11405 1
* 1 11340
+ 52 11412
* 5 11344
+ 7719 11414
= 11415 1
+ 1 11412
+ 5 11414
= 11418 8
= 11414 1
* 1 11339
+ 11134 11421
* 5 11343
+ 339 11423
= 11424 11206
* 5 8
+ 339 59
= 11426 11427
spec 73 1 7773
spec 11428 11134 11429
refl 11422
law 11431
subst 11425 11421 11144 11430 11432
spec 11428 11339 11429
subst 11420 11422 11145 11433 11434
refl 11417
law 11436
subst 11419 11412 11145 11435 11437
+ 1 11414
= 11415 11439
refl 11413
law 11441
subst 11440 52 1 7781 11442
subst 11416 11417 11348 11438 11443
spec 7788 11340 7789
subst 11411 11413 11348 11444 11445
refl 11408
law 11447
subst 11410 11402 11348 11446 11448
+ 1 11405
= 11406 11450
= 11404 1
* 51 11340
+ 9898 11453
* 51 11344
+ 9898 11455
= 11456 1
+ 51 11453
+ 51 11455
= 11459 216
= 11455 1
* 51 11339
+ 55 11462
* 51 11343
+ 8193 11464
= 11465 1
+ 1 11462
+ 5 11464
= 11468 8
= 11464 1
* 51 11134
+ 55 11471
* 51 339
+ 8193 11473
= 11474 1
+ 1 11471
+ 5 11473
= 11477 8
spec 56 11134 1194
refl 11476
law 11480
subst 11478 11471 11134 11479 11481
+ 1 11473
= 11474 11483
refl 11472
law 11485
subst 11484 55 1 8289 11486
subst 11475 11476 11339 11482 11487
spec 9188 1 9189
spec 9187 11134 11489
subst 11470 11472 11339 11488 11490
refl 11467
law 11492
subst 11469 11462 11339 11491 11493
+ 1 11464
= 11465 11495
refl 11463
law 11497
subst 11496 55 1 8289 11498
subst 11466 11467 11340 11494 11499
spec 9187 11339 11489
subst 11461 11463 11340 11500 11501
refl 11458
law 11503
subst 11460 11453 11340 11502 11504
+ 1 11455
= 11456 11506
refl 11454
law 11508
subst 11507 9898 51 9913 11509
subst 11457 11458 11341 11505 11510
spec 9920 11340 9921
subst 11452 11454 11341 11511 11512
refl 11403
law 11514
subst 11451 11401 11341 11513 11515
subst 11407 11408 11349 11449 11516
spec 7890 1 7891
spec 7889 11341 11518
subst 11347 11403 11349 11517 11519
subst 11347 11349 11150 11400 11520
* 216 11152
* 7886 11155
= 11523 7887
= 11155 1
* 216 216
* 7886 7886
= 11527 1
+ 216 11339
spec 9777 11339 10363
* 1 216
+ 9918 11531
* 51 7886
* 5 7886
+ 11533 11534
= 11535 1
+ 216 11531
+ 7886 11534
= 11538 9776
= 11534 1
+ 52 11134
+ 7719 339
+ 1 339
= 11542 11543
refl 11541
law 11545
subst 11544 52 1 7781 11546
spec 7788 1 7789
subst 11540 11541 11339 11547 11548
refl 11537
law 11550
subst 11539 11531 11339 11549 11551
+ 1 11534
= 11535 11553
= 11533 1
+ 9898 8193
= 11556 1
+ 51 55
+ 51 8193
= 11559 216
refl 11558
law 11561
subst 11560 55 1 8289 11562
+ 1 8193
= 11556 11564
refl 9919
law 11566
subst 11565 9898 51 9913 11567
subst 11557 11558 216 11563 11568
spec 9920 1 9921
subst 11555 9919 216 11569 11570
refl 11532
law 11572
subst 11554 9918 216 11571 11573
subst 11536 11537 11529 11552 11574
spec 7889 216 11518
subst 11528 11532 11529 11575 11576
subst 11528 11529 11341 11530 11577
* 216 193
* 7886 6
= 11580 7887
refl 11579
law 11582
subst 11581 193 216 10386 11583
* 1 6
= 11155 11585
refl 11152
law 11587
subst 11586 193 216 10386 11588
subst 11525 11579 11526 11584 11589
subst 11525 11526 11341 11578 11590
refl 11522
law 11592
subst 11524 11152 11341 11591 11593
* 1 11155
= 11156 11595
refl 11153
law 11597
subst 11596 193 216 10386 11598
subst 11338 11522 11342 11594 11599
subst 11338 11342 11150 11521 11600
refl 11154
law 11602
subst 11337 11153 11150 11601 11603
subst 11159 11319 11160 11336 11604
subst 11159 11160 11151 11318 11605
subst 11158 11154 11151 11606 11603
+ 51 216
+ 51 11339
* 11608 11609
+ 51 7886
+ 51 11343
* 11611 11612
= 11613 1
+ 1 11348
+ 51 11615
+ 11609 11616
+ 5 11350
+ 51 11618
+ 11612 11619
= 11620 1
+ 11339 11616
+ 51 11622
+ 11343 11619
+ 51 11624
= 11625 216
= 11624 1
+ 11134 11616
+ 1 11628
+ 339 11619
+ 5 11630
= 11631 8
= 11630 1
+ 11134 11615
+ 51 11634
+ 339 11618
+ 51 11636
= 11637 216
= 11636 1
spec 11372 11348 11373
subst 11639 11366 11148 11377 11640
refl 11635
law 11642
subst 11638 11634 11148 11641 11643
spec 11208 11615 11215
subst 11633 11635 11176 11644 11645
refl 11629
law 11647
subst 11632 11628 11176 11646 11648
spec 11379 11616 11380
subst 11627 11629 11177 11649 11650
subst 11627 11177 11150 11178 11651
refl 11623
law 11653
subst 11626 11622 11150 11652 11654
+ 11612 1
+ 51 11378
= 11656 11657
spec 9778 11339 9779
spec 11658 11616 11659
subst 11621 11623 11151 11655 11660
* 51 11609
* 216 11609
+ 11662 11663
* 51 11612
* 7886 11612
+ 11665 11666
= 11667 1
+ 11609 11663
+ 11612 11666
= 11670 11656
= 11666 1
+ 1 11144
+ 11609 11673
+ 5 11161
+ 11612 11675
= 11676 1
+ 11339 11673
+ 51 11678
+ 11343 11675
+ 51 11680
= 11681 216
= 11680 1
+ 11134 11673
+ 1 11684
+ 339 11675
+ 5 11686
= 11687 8
spec 11372 11144 11373
refl 11685
law 11690
subst 11688 11684 11348 11689 11691
spec 11379 11673 11380
subst 11683 11685 11615 11692 11693
refl 11679
law 11695
subst 11682 11678 11615 11694 11696
spec 11658 11673 11659
subst 11677 11679 11616 11697 11698
* 1 11609
+ 11662 11700
* 5 11612
+ 11665 11702
= 11703 1
+ 11609 11700
+ 11612 11702
= 11706 11656
= 11702 1
+ 52 11421
+ 7719 11423
= 11710 1
+ 1 11421
+ 5 11423
= 11713 8
refl 11712
law 11715
subst 11714 11421 11144 11430 11716
+ 1 11423
= 11710 11718
refl 11709
law 11720
subst 11719 52 1 7781 11721
subst 11711 11712 11673 11717 11722
spec 7788 11339 7789
subst 11708 11709 11673 11723 11724
refl 11705
law 11726
subst 11707 11700 11673 11725 11727
+ 1 11702
= 11703 11729
= 11665 1
+ 9898 11462
+ 9898 11464
= 11733 1
+ 51 11462
+ 51 11464
= 11736 216
refl 11735
law 11738
subst 11737 11462 11339 11491 11739
= 11733 11495
refl 11732
law 11742
subst 11741 9898 51 9913 11743
subst 11734 11735 11609 11740 11744
spec 9920 11339 9921
subst 11731 11732 11609 11745 11746
refl 11701
law 11748
subst 11730 11662 11609 11747 11749
subst 11704 11705 11674 11728 11750
spec 7889 11609 11518
subst 11672 11701 11674 11751 11752
subst 11672 11674 11616 11699 11753
refl 11669
law 11755
subst 11671 11663 11616 11754 11756
+ 1 11666
= 11667 11758
refl 11664
law 11760
subst 11759 11662 11609 11747 11761
subst 11668 11669 11617 11757 11762
* 11611 1
+ 55 7887
= 11764 11765
spec 7890 216 7891
spec 11766 11609 11767
subst 11614 11664 11617 11763 11768
subst 11614 11617 11151 11661 11769
* 193 1
s 11771
* 11608 11772
* 11611 11141
= 11774 11764
= 11141 1
+ 11339 51
+ 11343 51
= 11778 1
+ 51 11134
+ 1 11780
spec 9220 11134 9222
+ 11134 51
+ 1 11783
+ 339 51
+ 5 11785
= 11786 8
= 11206 11543
spec 15 11134 1194
spec 11788 51 11789
refl 11784
law 11791
subst 11787 11783 11780 11790 11792
spec 11379 51 11380
subst 11779 11784 11781 11793 11794
subst 11779 11781 11609 11782 11795
s 11339
= 1 11778
+ 11339 0
s 11799
+ 11343 0
s 11801
= 11802 193
add0 11339
law 11804
refl 11800
law 11806
subst 11803 11799 11339 11805 11807
addS 11339 0
law 11809
subst 11779 11800 11797 11808 11810
refl 11777
law 11812
subst 11798 11777 11797 11811 11813
= 11141 193
= 11140 1
* 216 1
* 7886 5
= 11818 1
+ 55 11134
+ 8193 339
= 11821 11543
refl 11820
law 11823
subst 11822 55 1 8289 11824
spec 7889 1 11518
subst 11819 11820 11339 11825 11826
= 11140 64
refl 11771
law 11829
subst 11828 193 216 10386 11830
subst 11816 11817 11339 11827 11831
refl 11772
law 11833
subst 11815 11771 11339 11832 11834
subst 11776 11797 11777 11814 11835
subst 11776 11777 11609 11796 11836
refl 11773
law 11838
subst 11775 11772 11609 11837 11839
* 1 11141
= 11142 11841
s 193
= 11139 1
+ 216 51
+ 7886 51
= 11846 1
+ 51 10367
+ 51 10338
= 11849 216
refl 11848
law 11851
subst 11850 10367 216 10369 11852
spec 9777 51 10363
subst 11847 11848 11608 11853 11854
s 216
= 1 11846
+ 216 0
s 11858
+ 7886 0
s 11860
= 11861 193
add0 216
law 11863
refl 11859
law 11865
subst 11862 11858 216 11864 11866
addS 216 0
law 11868
subst 11847 11859 11856 11867 11869
refl 11845
law 11871
subst 11857 11845 11856 11870 11872
= 11139 193
refl 11843
law 11875
subst 11874 193 216 10386 11876
subst 11844 11856 11845 11873 11877
subst 11844 11845 11608 11855 11878
* 11843 11772
refl 11880
law 11881
subst 11842 11843 11608 11879 11882
subst 11143 11773 11610 11840 11883
subst 11143 11610 11151 11770 11884
subst 11143 11151 11154 11607 11885
subst 11137 193 5 11138 11886
mp 11130 11131 11887
intro 11888
mp 11127 1194 11889
intro 11890
gen 11891
mp 196 11120 11892
intro 11893
dne 11894
intro 11895
gen 11896
mp 347 11118 11897
intro 11898
spec 198 1 1194
imp 3133 89
imp 229 11901
spec 189 0 1194
spec 11902 1 11903
mp 229 11904 1194
subst 6463 1 0 1194 6586
mp 3133 11905 11906
intro 11907
mp 192 11900 11908
intro 11909
gen 11910
mp 338 11899 11911
intro 11912
imp 316 89
all 11914
= 6252 17
imp 11916 89
all 11917
imp 11918 89
imp 11919 89
imp 616 11920
imp 11921 89
imp 11922 89
all 11923
imp 11924 89
* 193 5
spec 300 11926 1194
spec 11925 17 11927
imp 624 89
all 11929
imp 11930 89
spec 11929 1 1194
imp 6259 624
* 381 1
+ 11934 5
= 11935 512
imp 11936 89
all 11937
imp 11938 89
imp 11939 89
imp 5118 11940
imp 11941 89
imp 11942 5542
all 11943
= 309 519
imp 11945 89
all 11946
imp 11947 89
imp 11948 89
imp 307 11949
imp 11950 89
= 519 318
imp 11952 89
all 11953
imp 11954 89
imp 11955 89
imp 307 11956
imp 11957 89
imp 11951 11958
all 11959
all 11960
spec 329 112 1194
spec 11961 17 11962
spec 11944 5 11963
spec 11933 1 11964
mp 316 11965 1194
mp 325 11932 11966
intro 11967
mp 11931 1194 11968
intro 11969
gen 11970
mp 11915 11928 11971
intro 11972
dne 11973
gen 11974
gen 11975
gen 11976
mp 336 11913 11977
intro 11978
mp 315 1194 6394
intro 11980
dne 11981
mp 307 1194 11982
mp 313 1194 1194
intro 11984
intro 11985
mp 315 1194 11986
intro 11987
dne 11988
spec 464 1 1194
= 364 1
= 1 6407
subst 11992 309 127 1194 6418
subst 11991 309 318 6419 11993
mp 319 11990 11994
intro 11995
mp 466 1194 11996
intro 11997
gen 11998
mp 312 11989 11999
intro 12000
dne 12001
mp 322 11983 12002
intro 12003
intro 12004
gen 12005
gen 12006
gen 12007
gen 12008
mp 330 11979 12009
intro 12010
= 289 168
imp 12012 89
all 12013
imp 12014 89
imp 12015 89
imp 287 12016
imp 12017 89
imp 12018 89
all 12019
imp 12020 89
imp 299 12021
all 12022
= 7 168
imp 12024 89
all 12025
imp 12026 89
+ 11121 5
= 12028 0
imp 12029 89
all 12030
imp 12031 89
imp 12032 89
imp 12027 12033
imp 12034 89
imp 12035 89
all 12036
imp 12037 89
ind 299
+ 58 0
= 12040 0
imp 12041 89
all 12042
imp 12043 89
imp 12044 89
imp 220 12045
imp 12046 89
spec 12036 0 1194
mp 220 1194 10303
* 193 0
+ 12050 0
= 12051 0
spec 12042 0 1194
* 6 0
+ 12054 0
= 12055 1
mul0 193
law 12057
add0 12050
law 12059
subst 12056 12050 0 12058 12060
mp 12052 12053 12061
intro 12062
mp 12044 12049 12063
intro 12064
mp 12047 12048 12065
intro 12066
mp 12038 12039 12067
+ 571 5
= 12069 283
imp 12070 89
all 12071
imp 12072 89
imp 12073 89
imp 9389 12074
imp 12075 89
imp 12076 89
all 12077
imp 12078 89
mp 293 1194 1194
intro 12080
intro 12081
mp 295 1194 12082
intro 12083
dne 12084
+ 6459 5
= 12086 561
imp 12087 89
all 12088
imp 12089 89
imp 12090 89
imp 9484 12091
imp 12092 89
imp 12093 89
all 12094
imp 12095 89
= 6 283
imp 12097 89
s 168
+ 12099 1
= 12100 561
imp 12101 89
all 12102
imp 12103 89
+ 571 168
= 12105 283
imp 12106 89
all 12107
imp 12108 89
imp 12109 89
imp 12104 12110
imp 12111 89
spec 12094 6 1194
imp 10337 89
s 283
+ 12115 1
= 12116 5
imp 12117 89
all 12118
imp 12119 89
imp 12114 12120
imp 5567 12121
spec 210 6 1194
spec 12122 283 12123
mp 5510 12124 1194
mp 12098 12125 1194
mp 12104 1194 12126
+ 288 6
= 12128 168
spec 12107 1 1194
+ 568 168
= 12131 1
s 289
s 6441
= 12134 193
refl 12133
law 12136
subst 12135 289 17 1194 12137
addS 288 5
law 12139
subst 12132 12133 168 12138 12140
mp 12129 12130 12141
intro 12142
mp 12109 12127 12143
intro 12144
mp 12112 12113 12145
intro 12146
mp 12096 1194 12147
intro 12148
+ 571 0
= 12150 283
imp 12151 89
all 12152
imp 12153 89
imp 12154 89
imp 7226 12155
imp 12156 89
spec 12094 0 1194
spec 220 112 1194
mp 7226 1194 12159
* 283 193
+ 12161 0
= 12162 168
spec 12152 193 1194
+ 6892 0
= 12165 1
+ 288 283
= 6732 1
+ 64 1
+ 64 168
= 12169 12170
= 1 561
= 1 168
refl 6
law 12174
subst 12173 6 283 1194 12175
refl 283
law 12177
subst 12172 283 6 12176 12178
+ 58 6
refl 12180
law 12181
subst 12171 6 283 12179 12182
subst 12168 12128 168 12141 12183
mulS 283 1
law 12185
add0 12161
law 12187
subst 12166 12161 12167 12186 12188
subst 12166 12167 168 12184 12189
mp 12163 12164 12190
intro 12191
mp 12154 12160 12192
intro 12193
mp 12157 12158 12194
intro 12195
mp 12096 1194 12196
intro 12197
mp 12098 12149 12198
intro 12199
dne 12200
mp 12096 1194 12201
intro 12202
gen 12203
mp 292 12085 12204
intro 12205
dne 12206
intro 12207
mp 295 1194 6621
intro 12209
dne 12210
mp 287 12208 12211
mp 12079 1194 12212
intro 12213
gen 12214
mp 298 1194 12215
intro 12216
dne 12217
intro 12218
gen 12219
mp 12023 12068 12220
gen 12221
mp 301 12011 12222
intro 12223
= 8 283
imp 12225 89
all 12226
imp 12227 89
imp 12228 268
imp 229 12229
all 12230
imp 12231 272
imp 12232 89
imp 12233 89
imp 229 12234
imp 12235 89
imp 12236 89
all 12237
imp 12238 89
imp 280 12239
all 12240
= 8 0
imp 12242 89
all 12243
imp 12244 89
imp 12245 268
imp 229 12246
all 12247
imp 12248 200
imp 12249 89
imp 12250 89
imp 229 12251
imp 12252 89
imp 12253 89
all 12254
imp 12255 89
ind 280
= 59 168
imp 12258 89
all 12259
imp 12260 89
imp 12245 12261
imp 229 12262
all 12263
imp 102 89
imp 12264 12265
imp 12266 89
imp 12267 89
imp 220 12268
imp 12269 89
spec 12254 193 1194
= 216 0
imp 12272 89
all 12273
imp 12274 89
spec 181 0 1194
imp 108 229
imp 225 12277
all 12278
spec 125 51 1194
spec 12279 1 12280
spec 12278 0 12281
mp 229 12282 1194
mp 12245 12283 1194
mp 12275 12276 12284
intro 12285
dne 12286
intro 12287
intro 12288
gen 12289
mp 12264 1194 12290
mp 102 12291 6234
intro 12292
mp 12267 12049 12293
intro 12294
mp 12270 12271 12295
intro 12296
mp 12256 12257 12297
= 8 561
imp 12299 89
all 12300
imp 12301 89
imp 12302 268
imp 229 12303
all 12304
imp 635 89
imp 12305 12306
imp 12307 89
imp 12308 89
imp 229 12309
imp 12310 89
imp 12311 89
all 12312
imp 12313 89
* 5 168
= 216 12315
imp 12316 89
all 12317
imp 12318 89
* 17 283
= 59 12320
imp 12321 89
all 12322
imp 12323 89
imp 12228 12324
imp 229 12325
all 12326
= 113 12315
imp 12328 89
all 12329
imp 12330 89
imp 12331 89
imp 12327 12332
imp 12333 89
imp 12334 89
imp 12319 12335
imp 12336 89
spec 12312 11585 1194
= 216 168
imp 12339 89
all 12340
imp 12341 89
spec 236 1 1194
spec 235 6 12343
mp 229 12344 1194
spec 220 5 1194
mp 12342 12345 12346
mp 12319 1194 12347
imp 12173 89
= 70 112
imp 12350 89
all 12351
imp 12352 89
= 70 148
imp 12354 89
all 12355
imp 12356 89
imp 12353 12357
spec 249 1 1194
spec 248 5 12359
spec 12358 168 12360
imp 363 416
imp 229 12362
spec 12363 1 1194
mp 229 12364 1194
spec 251 17 9606
spec 209 168 6998
mp 12228 12367 1194
mp 12349 12368 1194
mp 287 12366 12369
mp 264 12365 12370
mp 268 12361 12371
mp 12324 1194 12372
intro 12373
= 64 12315
spec 12322 5 1194
= 9731 12320
subst 6463 1 168 1194 6586
* 1 283
= 288 12379
spec 66 168 1194
spec 12380 5 12381
subst 12377 168 1 12378 12382
mp 12375 12376 12383
intro 12384
mp 12324 1194 12385
intro 12386
mp 12349 12374 12387
intro 12388
dne 12389
intro 12390
intro 12391
gen 12392
mp 12327 1194 12393
= 8 12315
imp 12395 89
all 12396
imp 12397 89
spec 5265 1 5266
spec 7165 11585 12399
mp 121 12400 1194
spec 259 1 1194
spec 258 6 12402
mp 12342 12403 12346
mp 12398 12401 12404
mp 12331 12394 12405
intro 12406
mp 12334 12348 12407
intro 12408
mp 12337 12338 12409
intro 12410
intro 12411
mp 121 1194 1194
intro 12413
intro 12414
mp 273 1194 12415
intro 12416
dne 12417
mp 121 12412 12418
intro 12419
mp 271 1194 1194
intro 12421
intro 12422
mp 273 1194 12423
intro 12424
dne 12425
mp 271 12420 12426
intro 12427
mp 274 1194 1194
intro 12429
intro 12430
mp 276 1194 12431
intro 12432
dne 12433
mp 274 12428 12434
intro 12435
mp 276 1194 5467
intro 12437
dne 12438
mp 229 12436 12439
intro 12440
mp 277 12441 1194
mp 12314 1194 12442
intro 12443
gen 12444
mp 279 1194 12445
intro 12446
dne 12447
intro 12448
gen 12449
mp 12241 12298 12450
gen 12451
mp 282 12224 12452
intro 12453
+ 7722 1
= 12455 69
imp 12456 89
all 12457
imp 12458 89
= 25 7722
imp 12460 89
all 12461
imp 12462 89
= 113 8573
imp 12464 89
all 12465
imp 12466 89
+ 8573 1
= 12468 5
imp 12469 89
all 12470
imp 12471 89
imp 12472 121
imp 12467 12473
spec 7166 7719 7167
spec 12474 59 12475
= 5 7719
spec 7005 7719 7006
= 1 7722
refl 7719
law 12480
subst 12479 7719 5 7745 12481
mp 12477 12478 12482
mp 12463 12476 12483
= 12468 148
imp 12485 89
all 12486
imp 12487 89
imp 229 12488
imp 9415 12489
= 147 8584
imp 12491 89
all 12492
imp 12493 89
imp 108 12494
imp 7218 12495
all 12496
= 4952 112
imp 12498 89
all 12499
imp 12500 89
* 364 17
+ 12502 1
= 12503 148
imp 12504 89
all 12505
imp 12506 89
imp 108 12507
imp 12501 12508
all 12509
all 12510
spec 157 5 1194
spec 12511 5 12512
spec 12497 51 12513
spec 12490 1 12514
mp 5502 12515 5504
mp 229 12516 1194
mp 12459 12484 12517
intro 12518
gen 12519
gen 12520
mp 260 12454 12521
intro 12522
+ 10340 1
= 12524 10338
imp 12525 89
all 12526
imp 12527 89
= 8451 18
imp 12529 89
all 12530
imp 12531 89
imp 12532 7163
all 12533
spec 166 5 1194
spec 12534 1 12535
spec 164 51 12536
= 169 10338
imp 12538 89
all 12539
imp 12540 89
= 12524 168
imp 12542 89
all 12543
imp 12544 89
+ 8736 1
= 12546 283
imp 12547 89
all 12548
imp 12549 89
= 12546 5
imp 12551 89
all 12552
imp 12553 89
imp 5567 12554
imp 12550 12555
+ 7898 1
= 12557 17
imp 12558 89
all 12559
imp 12560 89
= 12557 5
imp 12562 89
all 12563
imp 12564 89
imp 108 12565
imp 12561 12566
all 12567
spec 125 10338 1194
spec 12568 6 12569
spec 12556 10367 12570
= 10338 6
imp 10342 12554
spec 110 10338 1194
spec 12573 6 12574
subst 12173 6 7886 10356 12175
subst 10342 7886 6 12576 10339
mp 12572 12575 12577
mp 12545 12571 12578
= 7 10338
imp 12580 89
all 12581
imp 12582 89
= 665 168
imp 12584 89
all 12585
imp 12586 89
imp 186 5567
imp 12587 12588
spec 5580 193 5581
spec 12589 10367 12590
mp 173 12591 1194
= 193 10367
imp 10366 186
spec 110 193 1194
spec 12594 10367 12595
subst 10370 10367 216 10369 10384
subst 10366 216 10367 12597 10386
mp 12593 12596 12598
mp 12583 12592 12599
mp 12541 12579 12600
mp 12528 12537 12601
intro 12602
gen 12603
gen 12604
mp 253 12523 12605
intro 12606
= 8230 348
imp 12608 89
all 12609
imp 12610 89
* 112 64
= 12612 69
spec 12609 64 1194
* 127 8383
= 12615 1
* 238 5
* 8584 17
= 12618 9731
refl 12617
law 12620
subst 12619 238 17 1194 12621
= 1 12618
spec 9092 1 9093
spec 8619 5 12624
subst 12623 12617 12612 12625 12621
subst 12616 12617 69 12622 12626
mp 12613 12614 12627
intro 12628
mp 12611 1194 12629
intro 12630
gen 12631
mp 241 1194 12632
intro 12633
dne 12634
intro 12635
gen 12636
gen 12637
gen 12638
mp 250 12607 12639
intro 12640
+ 9898 1
= 12642 69
imp 12643 89
all 12644
imp 12645 89
= 216 9898
imp 12647 89
all 12648
imp 12649 89
= 12642 5
imp 12651 89
all 12652
imp 12653 89
imp 12654 229
imp 12650 12655
spec 12279 9898 12280
spec 12656 59 12657
= 51 9898
imp 3044 229
spec 110 51 1194
spec 12660 9898 12661
= 1 9898
refl 9898
law 12664
subst 12663 9898 51 9913 12665
mp 12659 12662 12666
mp 12650 12658 12667
= 12642 148
imp 12669 89
all 12670
imp 12671 89
imp 229 12672
imp 493 12673
= 7238 8584
imp 12675 89
all 12676
imp 12677 89
imp 108 12678
imp 359 12679
all 12680
spec 7253 5 7254
spec 12681 51 12682
spec 12674 1 12683
mp 225 12684 1194
mp 229 12685 1194
mp 12646 12668 12686
intro 12687
intro 12688
gen 12689
gen 12690
mp 237 12641 12691
intro 12692
imp 97 220
spec 175 0 1194
spec 12694 1 12695
mp 97 12696 9371
gen 12697
mp 221 12693 12698
intro 12699
spec 5580 1 5581
spec 9365 5 12701
spec 5989 1 5990
mp 108 12703 1194
mp 187 12704 1194
mp 186 12702 12705
mp 204 12706 1194
mp 5558 5559 12707
intro 12708
dne 12709
intro 12710
intro 12711
gen 12712
gen 12713
mp 215 12700 12714
intro 12715
mp 192 11900 1194
= 562 112
imp 12718 89
all 12719
imp 12720 89
spec 12719 1 1194
+ 561 5
= 12723 1
= 1 133
refl 135
law 12726
subst 12725 135 17 1194 12727
subst 7538 17 135 12728 7545
= 12723 128
+ 51 4758
+ 112 193
+ 127 6
= 1 12733
= 12733 1
+ 112 216
+ 127 7886
= 12737 1
+ 51 113
+ 51 5055
= 12740 216
spec 8123 1 8124
refl 12739
law 12743
subst 12741 113 4758 12742 12744
+ 127 216
+ 51 128
= 12746 12747
spec 8135 51 8136
spec 12748 1 12749
subst 12738 12739 12731 12745 12750
= 12733 128
refl 12732
law 12753
subst 12752 193 216 10386 12754
subst 12735 12736 12731 12751 12755
subst 12734 12732 12731 12756 12754
+ 8528 1
+ 7868 5
= 12759 1
+ 7868 1
= 12761 12747
spec 9778 112 9779
spec 12762 1 12763
subst 12760 12739 12731 12745 12764
= 12723 13
refl 665
law 12767
subst 12766 283 8528 8754 12768
subst 12724 12758 12731 12765 12769
subst 12724 12731 12732 12757 12770
subst 12730 193 5 11138 12771
subst 12724 135 17 12729 12772
mp 9360 12722 12773
intro 12774
mp 12721 1194 12775
intro 12776
gen 12777
mp 196 12717 12778
intro 12779
dne 12780
mp 9363 1194 12781
intro 12782
= 112 113
= 1 8740
refl 10344
law 12786
subst 12785 10344 17 10755 12787
subst 12784 0 1 11906 12788
subst 1199 25 5 1194 12789
mp 37 1194 12790
intro 12791
dne 12792
mp 9363 1194 12793
intro 12794
mp 192 12783 12795
intro 12796
dne 12797
mp 9363 1194 12798
intro 12799
gen 12800
mp 107 1194 12801
intro 12802
dne 12803
intro 12804
intro 12805
gen 12806
gen 12807
mp 211 12716 12808
intro 12809
imp 186 89
= 8 168
imp 12812 89
all 12813
imp 12814 89
imp 12811 12815
all 12816
imp 206 12817
all 12818
imp 97 89
imp 12820 12245
all 12821
ind 206
mp 97 1194 9371
intro 12824
dne 12825
intro 12826
gen 12827
mp 12822 12823 12828
= 25 283
imp 12830 89
all 12831
imp 12832 89
spec 175 1 1194
spec 174 17 12834
imp 12306 363
spec 12836 1 1194
= 562 6
imp 12838 89
all 12839
imp 12840 89
imp 635 12841
spec 175 17 1194
spec 12842 1 12843
mp 121 12844 1194
subst 5577 193 5 11138 12845
mp 9363 1194 12846
intro 12847
mp 272 12837 12848
mp 264 12835 12849
subst 12302 193 5 11138 12850
mp 12833 1194 12851
intro 12852
gen 12853
mp 196 12717 12854
intro 12855
dne 12856
mp 12815 1194 12857
intro 12858
spec 97 6 1194
subst 12228 0 1 11906 12860
mp 12815 1194 12861
intro 12862
mp 192 12859 12863
intro 12864
dne 12865
intro 12866
gen 12867
intro 12868
gen 12869
mp 12819 12829 12870
mp 207 12810 12871
intro 12872
= 193 0
imp 12874 89
= 6 193
imp 12876 89
all 12877
imp 12878 89
imp 12875 12879
imp 198 12880
all 12881
= 0 0
imp 12883 89
= 0 193
imp 12885 89
all 12886
imp 12887 89
imp 12884 12888
ind 198
refl 0
law 12891
mp 12883 1194 12892
intro 12893
dne 12894
intro 12895
mp 12889 12890 12896
= 193 193
spec 12877 1 1194
refl 193
law 12900
mp 12898 12899 12901
intro 12902
intro 12903
intro 12904
gen 12905
mp 12882 12897 12906
mp 199 12873 12907
intro 12908
mp 186 12702 1194
spec 110 1 1194
spec 109 5 12911
subst 6020 5 1 1194 6022
mp 6463 12912 12913
mp 204 12910 12914
mp 5558 5559 12915
intro 12916
intro 12917
gen 12918
gen 12919
mp 190 12909 12920
intro 12921
nz 1
law 12923
+ 5 193
= 12925 1205
+ 1 6
= 12927 10372
= 6 0
imp 12928 12929
+ 1 168
= 12931 13
= 168 5
imp 12932 12933
all 12934
spec 46 193 1194
spec 12935 0 12936
spec 12930 5 12937
+ 17 6
= 12939 1
= 1 10344
refl 1205
law 12942
subst 12941 1205 5 1207 12943
subst 10321 5 1205 12944 1194
+ 17 7886
= 12946 1
+ 17 216
= 12948 10331
spec 7976 51 7977
spec 12949 1 12950
subst 12947 9219 10318 10329 12951
= 12939 25
refl 12925
law 12954
subst 12953 193 216 10386 12955
subst 12940 9218 10318 12952 12956
subst 12940 10318 7 10361 12957
subst 12940 7 1205 12945 12958
mp 12926 12938 12959
mp 12874 12924 12960
mp 89 1194 12961
intro 12962
gen 12963
mp 179 1194 12964
intro 12965
dne 12966
intro 12967
gen 12968
mp 182 12922 12969
intro 12970
spec 12585 1 1194
+ 283 5
= 12973 193
= 1 135
refl 25
law 12976
subst 12975 25 5 1194 12977
subst 6020 5 25 12978 6022
= 12973 1
+ 51 42
s 25
s 135
= 1 12983
= 12983 1
+ 42 51
+ 5 112
+ 12987 51
= 12988 1
+ 1 10322
spec 9220 17 9222
+ 1 10340
+ 5 8736
= 12993 8
refl 12992
law 12995
subst 12994 10340 10322 10750 12996
+ 12987 1
= 12998 7974
spec 22 17 4647
spec 12999 51 13000
subst 12989 12992 12990 12997 13001
subst 12989 12990 12981 12991 13002
s 42
= 1 12988
+ 42 0
s 13006
+ 12987 0
s 13008
= 13009 193
add0 42
law 13011
refl 13007
law 13013
subst 13010 13006 42 13012 13014
addS 42 0
law 13016
subst 12989 13007 13004 13015 13017
refl 12986
law 13019
subst 13005 12986 13004 13018 13020
= 12983 193
spec 4759 1 4760
refl 12982
law 13024
subst 13022 25 42 13023 13025
subst 12985 13004 12986 13021 13026
subst 12985 12986 12981 13003 13027
subst 12984 12982 12981 13028 13025
+ 8528 5
= 13030 1
+ 51 135
= 13032 216
refl 10331
law 13034
subst 13033 25 42 13023 13035
= 12758 12739
spec 9778 17 9779
spec 13037 1 13038
subst 13031 10331 12981 13036 13039
= 12973 13
refl 169
law 13042
subst 13041 168 10322 10765 13043
subst 12980 10330 12981 13040 13044
subst 12980 12981 12982 13029 13045
subst 12974 25 5 12979 13046
mp 170 12972 13047
intro 13048
mp 12587 1194 13049
intro 13050
gen 13051
mp 107 1194 13052
intro 13053
dne 13054
intro 13055
gen 13056
gen 13057
mp 176 12971 13058
intro 13059
spec 130 1 1194
+ 113 5
= 13062 18
= 8451 113
= 5055 112
imp 13064 13065
= 4869 8
= 4868 5
imp 13067 13068
all 13069
spec 40 113 1194
spec 13070 17 13071
spec 13066 5 13072
+ 5055 17
= 13074 1
+ 1 12987
+ 133 5
= 1 13077
= 13077 1
+ 17 127
+ 13080 5
= 13081 1
+ 5 4758
spec 32 112 7992
+ 17 5055
= 13085 25
refl 7974
law 13087
subst 13086 113 4758 12742 13088
+ 13080 1
+ 17 128
= 13090 13091
spec 7626 112 7627
spec 13092 1 13093
subst 13082 7974 13083 13089 13094
subst 13082 13083 13076 13084 13095
= 13077 13
spec 8123 5 8124
refl 159
law 13099
subst 13097 135 12987 13098 13100
subst 13079 12998 13076 13096 13101
subst 13078 159 13076 13102 13100
+ 4758 5
+ 5 127
+ 13105 17
= 13106 1
+ 1 135
+ 5 133
= 13109 8
refl 13108
law 13111
subst 13110 135 12987 13098 13112
+ 13105 1
= 13114 8144
spec 22 112 4647
spec 13115 5 13116
subst 13107 13108 13076 13113 13117
= 13074 42
refl 13062
law 13120
subst 13119 113 4758 12742 13121
subst 13075 13104 13076 13118 13122
subst 13075 13076 159 13103 13123
subst 13075 159 18 1194 13124
mp 13063 13073 13125
mp 114 13061 13126
intro 13127
mp 132 1194 13128
intro 13129
gen 13130
mp 162 1194 13131
intro 13132
dne 13133
intro 13134
gen 13135
gen 13136
gen 13137
mp 167 13060 13138
intro 13139
* 364 112
+ 13141 1
= 13142 146
imp 13143 89
all 13144
imp 13145 89
* 512 127
+ 13147 1
= 13148 13141
imp 13149 89
all 13150
imp 13151 89
+ 8359 8230
+ 13141 13153
= 13154 146
spec 13150 13153 1194
+ 8384 64
+ 13147 13157
= 13158 942
= 1 7507
refl 475
law 13161
subst 13160 475 127 1194 13162
subst 6409 127 475 13163 6411
* 7507 5
+ 8384 13165
+ 13147 13166
* 7507 1
= 13167 13168
= 1 5055
refl 113
law 13171
subst 13170 113 17 1194 13172
subst 7538 17 113 13173 7545
= 13167 1
+ 8359 8499
+ 2893 13176
+ 64 13177
* 475 113
* 7507 5055
= 1 13180
= 13180 1
+ 5 364
* 13183 4758
+ 17 512
* 13185 13105
= 13186 1
+ 64 8359
+ 2893 8499
+ 13188 13189
+ 8383 8384
* 127 512
+ 7569 13192
+ 13191 13193
= 13194 1
+ 8359 13189
+ 64 13196
+ 8384 13193
+ 8383 13198
= 13199 8402
+ 8384 7596
+ 7569 9763
= 13201 13202
spec 10809 2893 10810
spec 13203 8499 13204
refl 13197
law 13206
subst 13200 13196 13177 13205 13207
+ 13191 1
+ 8383 9763
= 13209 13210
spec 8519 8359 8520
spec 13211 13189 13212
subst 13195 13197 13178 13208 13213
* 5 4758
* 364 4758
+ 13215 13216
* 17 13105
* 512 13105
+ 13218 13219
= 13220 1
+ 13188 13216
+ 13191 13219
= 13223 13209
= 13219 1
+ 7883 13141
+ 8204 13147
= 13227 1
+ 2893 13141
+ 7569 13147
= 13230 7596
spec 8211 112 8212
refl 13229
law 13233
subst 13231 13141 8499 13232 13234
+ 1 13147
= 13227 13236
refl 13226
law 13238
subst 13237 7883 2893 8213 13239
subst 13228 13229 13189 13235 13240
* 512 8
+ 8204 8210
= 13242 13243
* 519 8
* 519 5
+ 13246 10953
= 13245 13247
all 13248
spec 74 364 1194
spec 13249 1 13250
spec 13244 112 13251
subst 13225 13226 13189 13241 13252
refl 13222
law 13254
subst 13224 13216 13189 13253 13255
+ 1 13219
= 13220 13257
= 13218 1
+ 59 8359
+ 69 8384
= 13261 10629
refl 13260
law 13263
subst 13262 59 64 9823 13264
spec 7736 1 7737
spec 72 112 13266
subst 13259 13260 13188 13265 13267
refl 13217
law 13269
subst 13258 13215 13188 13268 13270
subst 13221 13222 13190 13256 13271
* 13185 1
+ 70 8210
= 13273 13274
* 135 1
+ 238 59
= 13276 13277
all 13278
spec 80 5 1194
spec 13279 364 13280
spec 13275 4758 13281
subst 13187 13217 13190 13272 13282
subst 13187 13190 13178 13214 13283
* 13183 113
* 13185 5055
= 13286 13273
refl 13285
law 13288
subst 13287 113 4758 12742 13289
* 1 5055
= 13180 13291
spec 7830 5 7831
refl 13179
law 13294
subst 13292 475 13183 13293 13295
subst 13182 13285 13184 13290 13296
subst 13182 13184 13178 13284 13297
subst 13181 13179 13178 13298 13295
+ 2893 8359
+ 64 13300
+ 8499 13301
+ 7569 8384
+ 8383 13303
+ 13192 13304
= 13305 1
+ 8499 13300
+ 64 13307
+ 13192 13303
+ 8383 13309
= 13310 8402
= 13309 1
+ 8499 8359
+ 2893 13313
+ 13192 8384
+ 7569 13315
= 13316 7596
+ 13192 1
+ 1 13192
= 13318 13319
spec 15 8499 1194
spec 13320 8359 13321
refl 13314
law 13323
subst 13317 13313 13176 13322 13324
+ 13192 7596
+ 7569 13318
= 13326 13327
* 364 519
+ 13329 8
+ 13329 1
+ 5 13331
= 13330 13332
all 13333
spec 34 8499 1194
spec 13334 2893 13335
spec 13328 8359 13336
subst 13312 13314 13177 13325 13337
refl 13308
law 13339
subst 13311 13307 13177 13338 13340
+ 13192 8402
+ 8383 13318
= 13342 13343
spec 13334 64 13335
spec 13344 13300 13345
subst 13306 13308 13178 13341 13346
* 475 1
+ 8359 13348
+ 8499 13349
+ 13192 13166
= 13351 13318
= 13166 1
+ 64 2893
+ 8359 13354
+ 8383 7569
+ 8384 13356
= 13357 1
+ 8359 2893
+ 64 13359
+ 8384 7569
+ 8383 13361
= 13362 8402
spec 10630 2893 10631
refl 13360
law 13365
subst 13363 13359 13300 13364 13366
+ 8384 8402
= 13368 13210
spec 10809 64 10810
spec 13369 2893 13370
subst 13358 13360 13301 13367 13371
= 13166 9763
= 13165 1
* 13183 1
* 13185 5
= 13376 1
+ 59 7883
+ 69 8204
= 13379 1
+ 64 7883
+ 8383 8204
= 13382 8402
refl 13381
law 13384
subst 13383 7883 2893 8213 13385
= 13379 8217
refl 13378
law 13388
subst 13387 59 64 9823 13389
subst 13380 13381 13354 13386 13390
spec 13275 1 13281
subst 13377 13378 13354 13391 13392
= 13165 64
refl 13348
law 13395
subst 13394 475 13183 13293 13396
subst 13374 13375 13354 13393 13397
refl 13349
law 13399
subst 13373 13348 13354 13398 13400
subst 13353 13355 13301 13372 13401
refl 13350
law 13403
subst 13352 13349 13301 13402 13404
+ 1 13166
= 13167 13406
+ 13141 13349
refl 13408
law 13409
subst 13407 13141 8499 13232 13410
subst 13175 13350 13302 13405 13411
subst 13175 13302 13178 13347 13412
subst 13175 13178 13179 13299 13413
subst 13169 113 17 13174 13414
subst 13159 475 127 13164 13415
mp 13155 13156 13416
intro 13417
mp 13152 1194 13418
intro 13419
gen 13420
mp 116 1194 13421
intro 13422
dne 13423
mp 13146 1194 13424
intro 13425
gen 13426
mp 131 1194 13427
intro 13428
dne 13429
intro 13430
intro 13431
gen 13432
gen 13433
gen 13434
gen 13435
mp 158 13140 13436
intro 13437
+ 364 112
+ 13439 1
= 13440 133
imp 13441 89
all 13442
imp 13443 89
+ 512 127
+ 13445 1
= 13446 13439
imp 13447 89
all 13448
imp 13449 89
+ 13439 8
= 13451 133
spec 13448 8 1194
+ 13445 18
= 13454 4758
+ 7507 1
= 13454 13456
= 13454 1
+ 112 364
+ 5 13459
+ 1 13460
+ 475 113
+ 7507 5055
= 1 13463
= 13463 1
+ 13183 4758
+ 13185 13105
= 13467 1
+ 1 13459
+ 5 13469
spec 32 13459 7992
+ 364 4758
+ 5 13472
+ 512 13105
+ 17 13474
= 13475 25
= 13474 1
+ 1 13439
+ 5 13445
= 13479 8
spec 7830 112 7831
refl 13478
law 13482
subst 13480 13439 13459 13481 13483
+ 512 8
+ 5 2908
= 13485 13486
+ 519 8
+ 5 4978
= 13488 13489
all 13490
spec 34 364 1194
spec 13491 1 13492
spec 13487 112 13493
subst 13477 13478 13469 13484 13494
refl 13473
law 13496
subst 13476 13472 13469 13495 13497
+ 13185 1
+ 17 2908
= 13499 13500
spec 7626 364 7627
spec 13501 4758 13502
subst 13468 13473 13470 13498 13503
subst 13468 13470 13461 13471 13504
+ 13183 113
+ 13185 5055
= 13507 13499
refl 13506
law 13509
subst 13508 113 4758 12742 13510
+ 1 5055
= 13463 13512
refl 13462
law 13514
subst 13513 475 13183 13293 13515
subst 13465 13506 13466 13511 13516
subst 13465 13466 13461 13505 13517
subst 13464 13462 13461 13518 13515
+ 13459 13
+ 127 512
+ 13521 7677
= 13522 1
+ 1 13183
+ 112 13524
+ 5 13185
+ 127 13526
= 13527 1
+ 112 13183
+ 1 13529
+ 127 13185
+ 5 13531
= 13532 8
+ 127 25
= 13534 13091
spec 8135 5 8136
spec 13535 364 13536
refl 13530
law 13538
subst 13533 13529 13460 13537 13539
spec 8145 13183 8146
subst 13528 13530 13461 13540 13541
+ 364 13
+ 112 13543
+ 512 7677
+ 127 13545
= 13546 128
= 13545 1
+ 1 475
+ 5 7507
= 13550 8
refl 13549
law 13552
subst 13551 475 13183 13293 13553
spec 13487 5 13493
subst 13548 13549 13524 13554 13555
refl 13544
law 13557
subst 13547 13543 13524 13556 13558
+ 13521 1
+ 127 2908
= 13560 13561
+ 475 1
= 13563 8132
all 13564
spec 23 112 1194
spec 13565 364 13566
spec 13562 13 13567
subst 13523 13544 13525 13559 13568
subst 13523 13525 13461 13542 13569
+ 13459 8
+ 13521 18
= 13572 13560
refl 13571
law 13574
subst 13573 8 13 7934 13575
+ 1 18
= 13454 13577
refl 13451
law 13579
subst 13578 13439 13459 13481 13580
subst 13458 13571 13520 13576 13581
subst 13458 13520 13461 13570 13582
subst 13458 13461 13462 13519 13583
subst 13457 113 17 13174 13584
subst 13455 475 127 13164 13585
mp 13452 13453 13586
intro 13587
mp 13450 1194 13588
intro 13589
gen 13590
mp 116 1194 13591
intro 13592
dne 13593
mp 13444 1194 13594
intro 13595
gen 13596
mp 131 1194 13597
intro 13598
dne 13599
intro 13600
intro 13601
gen 13602
gen 13603
gen 13604
gen 13605
mp 145 13438 13606
intro 13607
= 8143 17
spec 12499 8 1194
+ 364 18
= 13611 1
= 13611 13
= 1 4868
subst 13614 5055 112 1194 5062
subst 4458 112 5055 13615 4610
+ 1 13105
+ 4868 5
= 1 13618
= 13618 1
+ 5269 5
= 13621 1
+ 5 6443
spec 32 127 7992
+ 17 475
= 13625 25
spec 7899 1 7900
refl 8144
law 13628
subst 13626 128 6443 13627 13629
+ 5269 1
+ 17 4952
= 13631 13632
spec 7626 127 7627
spec 13633 1 13634
subst 13622 8144 13623 13630 13635
subst 13622 13623 13617 13624 13636
= 13618 13
spec 7899 5 7900
refl 8451
law 13640
subst 13638 5055 13105 13639 13641
subst 13620 13114 13617 13637 13642
subst 13619 8451 13617 13643 13641
+ 127 13
+ 364 7677
= 13646 1
+ 5 4868
= 13648 8
refl 13512
law 13650
subst 13649 5055 13105 13639 13651
all 13487
spec 34 127 1194
spec 13653 1 13654
spec 8134 5 13655
subst 13647 13512 13617 13652 13656
= 13611 4952
refl 8143
law 13659
subst 13658 8 13 7934 13660
subst 13612 13645 13617 13657 13661
subst 13612 13617 8451 13644 13662
subst 13613 5055 112 13616 13663
subst 13612 113 17 13174 13664
mp 13609 13610 13665
intro 13666
mp 12501 1194 13667
intro 13668
gen 13669
mp 116 1194 13670
intro 13671
dne 13672
mp 7163 1194 13673
intro 13674
gen 13675
mp 116 1194 13676
intro 13677
dne 13678
intro 13679
intro 13680
gen 13681
gen 13682
gen 13683
mp 126 13608 13684
intro 13685
= 1205 1
spec 106 0 1194
= 10344 1
subst 13689 5 1 1194 1207
mp 13687 13688 13690
intro 13691
intro 13692
gen 13693
gen 13694
mp 111 13686 13695
intro 13696
= 10367 193
spec 100 51 1194
= 1 6
subst 13700 193 216 10386 12901
subst 10371 216 193 13701 10369
mp 13698 13699 13702
intro 13703
gen 13704
mp 103 13697 13705
intro 13706
spec 95 1 1194
spec 3 1 1194
mp 3 13708 13709
intro 13710
gen 13711
mp 98 13707 13712
intro 13713
= 10372 1
spec 90 0 1194
mp 13715 13716 10376
intro 13717
gen 13718
mp 93 13714 13719
intro 13720
* 69 193
* 5 193
* 17 13723
= 13722 13724
imp 84 13725
all 13726
* 59 0
* 5 1200
= 13728 13729
ind 84
* 69 0
= 13732 1
* 17 0
= 13734 70
= 1 1202
refl 1200
law 13737
subst 13736 1200 0 1210 13738
refl 1202
law 13740
subst 13735 0 1200 13739 13741
= 1 13734
mul0 5
law 13744
subst 13743 1202 0 13745 13741
subst 3133 1202 13729 13742 13746
mul0 59
law 13748
subst 13733 0 13729 13747 13749
mp 13730 13731 13750
* 348 6
= 13752 1
+ 82 69
* 348 5
+ 13755 348
= 13756 1
+ 83 69
+ 11060 348
= 13759 1
+ 59 5
* 17 13761
+ 69 17
* 112 13763
= 13764 238
* 17 6
= 1 13766
mulS 5 1
law 13768
refl 13723
law 13770
subst 13767 13723 13761 13769 13771
refl 13762
law 13773
subst 13765 13761 13723 13772 13774
= 1 13764
+ 69 1
* 112 13777
+ 11060 238
= 13778 13779
spec 8587 59 8588
spec 13780 5 13781
subst 13776 13762 13758 13782 13774
subst 13760 13762 13724 13775 13783
= 13756 10123
refl 13754
law 13786
subst 13785 82 83 1194 13787
subst 13757 13758 13724 13784 13788
mulS 69 1
law 13790
subst 13753 13754 13724 13789 13791
intro 13792
gen 13793
mp 13727 13751 13794
gen 13795
gen 13796
mp 87 13721 13797
intro 13798
+ 112 17
* 13800 5
= 13801 1
* 1 18
* 5 13800
= 13804 1
+ 9731 64
+ 8359 8383
= 13807 1
+ 70 64
+ 148 8383
+ 148 1
= 13810 13811
spec 66 1 1194
spec 65 5 13813
refl 13809
law 13815
subst 13812 64 59 13814 13816
+ 1 8383
= 13807 13818
spec 65 17 13813
refl 13806
law 13821
subst 13819 9731 70 13820 13822
subst 13808 13809 77 13817 13823
* 5 113
+ 8359 59
= 13825 13826
spec 73 17 7773
spec 13827 5 13828
subst 13805 13806 77 13824 13829
* 13800 1
* 1 13800
= 13831 13832
spec 66 18 1194
spec 13833 1 13834
subst 13802 13803 77 13830 13835
gen 13836
gen 13837
gen 13838
mp 81 13799 13839
intro 13840
* 17 12925
* 17 193
+ 69 13843
= 13842 13844
imp 72 13845
all 13846
* 5 10372
+ 59 1202
= 13848 13849
ind 72
* 17 1205
= 13852 1
= 69 1
+ 59 0
+ 69 0
= 13856 13777
refl 13855
law 13858
subst 13857 0 1202 13746 13859
= 1 13856
add0 59
law 13862
subst 13861 13855 59 13863 13859
subst 13854 13855 13849 13860 13864
= 13852 70
refl 13848
law 13867
subst 13866 10372 1 10376 13868
subst 13853 59 13849 13865 13869
mp 13850 13851 13870
* 112 12939
= 13872 1
* 17 9
s 18
* 112 13875
= 13876 1
+ 68 17
* 112 18
+ 13879 112
= 13880 1
+ 71 17
+ 348 148
+ 13883 112
= 13884 1
+ 70 17
+ 69 13886
+ 148 112
+ 348 13888
+ 348 1
= 13889 13890
* 112 6
= 1 13892
mulS 17 1
law 13894
refl 13843
law 13896
subst 13893 13843 13886 13895 13897
refl 13887
law 13899
subst 13891 13886 13843 13898 13900
+ 13883 1
+ 348 13811
= 13902 13903
+ 8354 5
+ 13905 1
+ 8354 8
= 13906 13907
all 13908
spec 23 69 1194
spec 13909 70 13910
spec 13904 17 13911
subst 13885 13887 13844 13901 13912
= 13880 4758
refl 13878
law 13915
subst 13914 68 71 1194 13916
subst 13881 13882 13844 13913 13917
mulS 17 8
law 13919
subst 13877 13878 13844 13918 13920
= 13872 238
addS 5 1
law 13923
refl 13842
law 13925
subst 13922 12925 9 13924 13926
subst 13873 13874 13844 13921 13927
intro 13928
gen 13929
mp 13847 13871 13930
gen 13931
gen 13932
mp 75 13841 13933
intro 13934
= 13723 11926
imp 65 13936
all 13937
= 1200 48
ind 65
= 1202 1
* 0 5
= 1 13942
spec 49 1 1194
refl 48
law 13945
subst 13943 48 0 13944 13946
subst 13941 0 48 13947 1210
mp 13939 13940 13948
= 13766 1
= 13763 1
+ 64 5
* 6 17
= 1 13953
spec 62 1 1194
spec 61 5 13955
refl 11926
law 13957
subst 13954 11926 13952 13956 13958
= 13763 42
refl 13761
law 13961
subst 13960 59 64 1194 13962
subst 13951 13952 11926 13959 13963
subst 13950 13761 11926 13964 13769
intro 13965
gen 13966
mp 13938 13949 13967
gen 13968
mp 67 13935 13969
intro 13970
* 6 193
+ 13723 193
= 13972 13973
imp 61 13974
all 13975
+ 1200 0
= 12050 13977
ind 61
= 12054 1
+ 1202 0
= 1 13981
add0 1200
law 13983
refl 13977
law 13985
subst 13982 13977 1200 13984 13986
subst 3133 1200 13977 13987 13739
subst 13980 0 13977 13988 12058
mp 13978 13979 13989
* 168 6
= 13991 1
+ 10594 168
= 13993 1
+ 60 6
+ 69 5
+ 13996 168
= 13997 1
+ 60 5
s 13999
+ 13996 17
s 14001
= 14002 1
+ 13761 1
s 14004
+ 13763 5
s 14006
= 14007 1
+ 13761 193
+ 13763 6
= 14010 12927
refl 14009
law 14012
subst 14011 13761 13723 13772 14013
= 1 14010
addS 13761 1
law 14016
subst 14015 14009 14005 14017 14013
subst 14008 14009 13973 14014 14018
= 14002 193
+ 13996 1
+ 13777 5
= 14021 14022
+ 445 1
+ 13890 5
= 14024 14025
all 14026
spec 29 59 1194
spec 14027 1 14028
spec 14023 5 14029
refl 14000
law 14031
subst 14020 13999 14004 14030 14032
subst 14003 14005 13973 14019 14033
addS 60 5
law 14035
subst 13998 14000 13973 14034 14036
= 13993 12931
subst 14038 58 60 1194 12182
subst 13994 13995 13973 14037 14039
mulS 6 1
law 14041
subst 13992 12180 13973 14040 14042
intro 14043
gen 14044
mp 13976 13990 14045
gen 14046
mp 63 13971 14047
intro 14048
* 51 193
= 14050 193
imp 56 14051
all 14052
* 51 0
= 14054 0
ind 56
mul0 51
law 14057
mp 14055 14056 14058
* 51 6
= 14060 1
+ 55 51
+ 8193 51
= 14063 1
+ 55 0
s 14065
+ 8193 0
s 14067
= 14068 1
s 55
s 8193
= 14071 193
refl 14070
law 14073
subst 14072 55 1 1194 14074
= 14068 193
add0 55
law 14077
refl 14066
law 14079
subst 14076 14065 55 14078 14080
subst 14069 14070 193 14075 14081
addS 55 0
law 14083
subst 14064 14066 193 14082 14084
mulS 51 1
law 14086
subst 14061 14062 193 14085 14087
intro 14088
gen 14089
mp 14053 14059 14090
mp 57 14049 14091
intro 14092
= 7719 1
+ 1200 1
+ 1202 5
= 14096 1
= 14096 13
refl 14095
law 14099
subst 14098 1200 0 1210 14100
subst 14097 2 1 13709 14101
mulS 1 0
law 14103
subst 14094 14095 1 14102 14104
gen 14105
mp 54 14093 14106
intro 14107
* 0 193
= 14109 0
imp 49 14110
all 14111
* 0 0
= 14113 0
ind 49
mul0 0
law 14116
mp 14114 14115 14117
* 0 6
= 14119 1
+ 48 0
+ 13942 0
= 14122 1
add0 48
law 14124
subst 14123 48 0 1194 14125
mulS 0 1
law 14127
subst 14120 14121 0 14126 14128
intro 14129
gen 14130
mp 14112 14118 14131
mp 50 14108 14132
intro 14133
= 113 25
imp 14135 6440
= 128 8
= 127 5
imp 14137 14138
all 14139
spec 40 17 1194
spec 14140 5 14141
spec 14136 1 14142
= 135 1
= 12987 1
spec 14 5 10368
subst 14145 13 8 14146 1194
subst 14144 42 8 14147 13023
mp 36 14143 14148
intro 14149
gen 14150
gen 14151
gen 14152
mp 47 14134 14153
intro 14154
+ 17 193
= 14156 12925
imp 14157 37
imp 38 14158
all 14159
= 1205 10372
imp 14161 104
ind 38
subst 13689 10372 1 10376 1194
subst 5986 1205 1 14164 12944
intro 14165
mp 14162 14163 14166
= 12982 9
inj 25 8
law 14169
+ 112 6
= 14171 1
subst 14172 12925 9 13924 1194
= 1 14171
addS 17 1
law 14175
refl 14156
law 14177
subst 14174 14156 12982 14176 14178
subst 12985 14156 9 14173 14179
mp 14168 14170 14180
mp 36 1194 14181
intro 14182
intro 14183
gen 14184
mp 14160 14167 14185
gen 14186
gen 14187
mp 41 14155 14188
intro 14189
+ 112 18
= 14191 1
+ 13800 5
= 14193 1
+ 7677 1
+ 17 112
+ 14196 1
= 14197 8429
spec 7626 17 7627
spec 14198 1 14199
= 14193 13
spec 4759 5 4760
refl 19
law 14203
subst 14201 18 7677 14202 14204
subst 14194 14195 31 14200 14205
= 1 14193
+ 13800 1
= 14208 8428
spec 8453 5 8454
spec 14209 1 14210
subst 14207 19 20 14211 14204
subst 14192 19 31 14206 14212
gen 14213
gen 14214
gen 14215
mp 35 14190 14216
intro 14217
+ 17 13
+ 135 17
= 1 14220
spec 8453 1 8454
spec 7625 5 14222
refl 26
law 14224
subst 14221 26 14219 14223 14225
= 14191 113
refl 20
law 14228
subst 14227 8 13 7934 14229
subst 14192 14219 26 14226 14230
subst 14194 20 26 14231 14211
gen 14232
gen 14233
gen 14234
mp 30 14218 14235
intro 14236
+ 18 193
+ 17 12925
= 14238 14239
imp 21 14240
all 14241
+ 8 0
+ 5 10372
= 14243 14244
ind 21
+ 18 0
= 14247 1
= 18 25
= 1 1205
refl 10372
law 14251
subst 14250 10372 1 10376 14252
refl 8
law 14254
subst 14249 1 10372 14253 14255
add0 8
law 14257
subst 14248 8 14244 14256 14258
mp 14245 14246 14259
+ 13800 6
= 14261 1
s 19
s 14193
= 14264 1
s 20
s 14191
= 14267 1
+ 17 9
+ 112 13875
= 14270 113
= 1 12939
subst 14272 12925 9 13924 12955
refl 14269
law 14274
subst 14271 9 12925 14273 14275
= 1 14270
addS 17 8
law 14278
subst 14277 14269 14266 14279 14275
subst 14268 14269 14239 14276 14280
= 14264 193
refl 14263
law 14283
subst 14282 19 20 1194 14284
subst 14265 14266 14239 14281 14285
addS 18 1
law 14287
subst 14262 14263 14239 14286 14288
intro 14289
gen 14290
mp 14242 14260 14291
gen 14292
gen 14293
mp 24 14237 14294
intro 14295
= 12925 10313
imp 14 14297
all 14298
= 10372 2
ind 14
+ 0 5
= 1 14302
refl 2
law 14304
subst 14303 2 1 13709 14305
subst 13687 1 2 14306 10376
mp 14300 14301 14307
= 13875 1
s 13
= 1 10316
spec 11 1 1194
spec 10 5 14312
subst 14311 10313 14310 14313 10388
= 13875 193
refl 9
law 14316
subst 14315 8 13 1194 14317
subst 14309 14310 10313 14314 14318
subst 12940 9 10313 14319 13924
intro 14320
gen 14321
mp 14299 14308 14322
gen 14323
mp 16 14296 14324
intro 14325
+ 6 193
s 12925
= 14327 14328
imp 10 14329
all 14330
+ 193 0
= 14332 10373
ind 10
+ 6 0
= 14335 1
subst 12876 1 10372 14253 12901
add0 193
law 14338
subst 14336 193 10373 14337 14339
mp 14333 14334 14340
+ 168 6
= 14342 1
s 7
s 10319
= 14345 1
s 9
s 13875
= 14348 193
refl 14347
law 14350
subst 14349 9 12925 14273 14351
= 14345 193
refl 14344
law 14354
subst 14353 7 9 1194 14355
subst 14346 14347 14328 14352 14356
addS 6 1
law 14358
subst 14343 14344 14328 14357 14359
intro 14360
gen 14361
mp 14331 14341 14362
gen 14363
mp 12 14326 14364
intro 14365
+ 0 193
= 14367 193
imp 3 14368
all 14369
+ 0 0
= 14371 0
ind 3
add0 0
law 14374
mp 14372 14373 14375
+ 0 6
= 14377 1
s 2
s 14302
= 14380 193
refl 14379
law 14382
subst 14381 2 1 1194 14383
addS 0 1
law 14385
subst 14378 14379 193 14384 14386
intro 14387
gen 14388
mp 14370 14376 14389
mp 4 14366 14390"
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 2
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
    (link Peanis.Theory.pa target part7.rest 2 result8 bodyOk)))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n6) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n6) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ n6) * n5))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n11) + n15) = n6) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n11) * n1))) → False)) → False) → (((∀ n15 : Nat, ((n0 = ((n15 * (Nat.succ ((Nat.succ n11) * n1))) + n12)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n11) * n3))) → False)) → False) → (((∀ n15 : Nat, ((n2 = ((n15 * (Nat.succ ((Nat.succ n11) * n3))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n11) * n5))) → False)) → False) → (((∀ n15 : Nat, ((n4 = ((n15 * (Nat.succ ((Nat.succ n11) * n5))) + n14)) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (n15 + (n7 * n12))) + n16) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n1))) → False)) → False) → (((∀ n16 : Nat, ((n0 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n1))) + (n15 + (n7 * n12)))) → False)) → False) → False)) → False) → (((((((∀ n16 : Nat, ((((Nat.succ (n15 + (n7 * n13))) + n16) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n3))) → False)) → False) → (((∀ n16 : Nat, ((n2 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n3))) + (n15 + (n7 * n13)))) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ (n14 * n7)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n5))) → False)) → False) → (((∀ n16 : Nat, ((n4 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n5))) + (n14 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))) → (n8 = n9))))))))))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) → (((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n6) * n1))) + n8)))) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n6) * n3))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ n6) * n5))) + n10)))) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n11) + n15) = n6)) → (((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n11) * n1)))) ∧ (∃ n15 : Nat, (n0 = ((n15 * (Nat.succ ((Nat.succ n11) * n1))) + n12)))) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n11) * n3)))) ∧ (∃ n15 : Nat, (n2 = ((n15 * (Nat.succ ((Nat.succ n11) * n3))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n11) * n5)))) ∧ (∃ n15 : Nat, (n4 = ((n15 * (Nat.succ ((Nat.succ n11) * n5))) + n14)))) → (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (n15 + (n7 * n12))) + n16) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n1)))) ∧ (∃ n16 : Nat, (n0 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n1))) + (n15 + (n7 * n12)))))) ∧ (((∃ n16 : Nat, (((Nat.succ (n15 + (n7 * n13))) + n16) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n3)))) ∧ (∃ n16 : Nat, (n2 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n3))) + (n15 + (n7 * n13)))))) ∧ ((∃ n16 : Nat, (((Nat.succ (n14 * n7)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n5)))) ∧ (∃ n16 : Nat, (n4 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n5))) + (n14 * n7)))))))))))))))) → (n8 = n9)))))))))))))))))))) :=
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
