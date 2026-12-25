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
v n5
* 83 100
s 101
= 84 102
imp 103 10
all 104
imp 105 10
* 2 102
+ 107 82
= 26 108
imp 109 10
all 110
imp 111 10
imp 112 10
imp 106 113
imp 114 10
* 5 33
s 116
= 25 117
imp 118 10
all 119
imp 120 10
* 2 117
+ 122 14
= 40 123
imp 124 10
all 125
imp 126 10
imp 127 10
imp 121 128
imp 129 10
* 5 100
s 131
= 32 132
imp 133 10
all 134
imp 135 10
* 2 132
+ 137 6
= 26 138
imp 139 10
all 140
imp 141 10
imp 142 10
imp 136 143
imp 144 10
= 3 33
imp 146 10
all 147
imp 148 10
v n10
* 1 150
s 151
= 25 152
imp 153 10
all 154
imp 155 10
v n11
* 2 152
+ 158 14
= 157 159
imp 160 10
all 161
imp 162 10
imp 163 10
imp 156 164
imp 165 10
* 1 40
s 167
= 32 168
imp 169 10
all 170
imp 171 10
v n9
* 2 168
+ 174 6
= 173 175
imp 176 10
all 177
imp 178 10
imp 179 10
imp 172 180
imp 181 10
+ 6 0
s 183
+ 184 2
s 5
* 186 157
s 187
= 185 188
imp 189 10
all 190
imp 191 10
v n12
* 2 188
+ 194 183
= 193 195
imp 196 10
all 197
imp 198 10
imp 199 10
imp 192 200
imp 201 10
* 33 14
+ 6 203
s 204
+ 205 2
* 186 173
s 207
= 206 208
imp 209 10
all 210
imp 211 10
* 2 208
+ 213 204
= 150 214
imp 215 10
all 216
imp 217 10
imp 218 10
imp 212 219
imp 220 10
imp 221 10
imp 202 222
imp 223 10
imp 224 10
all 225
imp 226 10
imp 182 227
imp 166 228
imp 149 229
all 230
all 231
all 232
= 84 0
imp 234 10
all 235
imp 236 10
+ 14 2
= 238 6
imp 239 10
all 240
imp 241 10
imp 237 242
imp 233 243
imp 145 244
imp 130 245
imp 115 246
imp 99 247
all 248
all 249
all 250
all 251
all 252
all 253
all 254
all 255
imp 256 10
imp 81 257
imp 258 10"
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
* 51 519
s 717
= 216 718
imp 719 89
all 720
imp 721 89
* 1 718
+ 723 0
= 690 724
imp 725 89
all 726
imp 727 89
imp 728 89
imp 722 729
imp 730 89
* 51 364
s 732
= 216 733
imp 734 89
all 735
imp 736 89
* 1 733
+ 738 0
= 512 739
imp 740 89
all 741
imp 742 89
imp 743 89
imp 737 744
imp 745 89
* 561 519
s 747
= 169 748
imp 749 89
all 750
imp 751 89
* 1 748
+ 753 17
= 690 754
imp 755 89
all 756
imp 757 89
imp 758 89
imp 752 759
imp 760 89
* 561 364
s 762
= 7 763
imp 764 89
all 765
imp 766 89
* 1 763
+ 768 5
= 512 769
imp 770 89
all 771
imp 772 89
imp 773 89
imp 767 774
imp 775 89
= 665 519
imp 777 89
all 778
imp 779 89
v n10
* 283 781
s 782
= 169 783
imp 784 89
all 785
imp 786 89
v n11
* 1 783
+ 789 17
= 788 790
imp 791 89
all 792
imp 793 89
imp 794 89
imp 787 795
imp 796 89
* 283 690
s 798
= 7 799
imp 800 89
all 801
imp 802 89
v n9
* 1 799
+ 805 5
= 804 806
imp 807 89
all 808
imp 809 89
imp 810 89
imp 803 811
imp 812 89
+ 5 112
s 814
+ 815 1
s 561
* 817 788
s 818
= 816 819
imp 820 89
all 821
imp 822 89
v n12
* 1 819
+ 825 814
= 824 826
imp 827 89
all 828
imp 829 89
imp 830 89
imp 823 831
imp 832 89
* 519 17
+ 5 834
s 835
+ 836 1
* 817 804
s 838
= 837 839
imp 840 89
all 841
imp 842 89
* 1 839
+ 844 835
= 781 845
imp 846 89
all 847
imp 848 89
imp 849 89
imp 843 850
imp 851 89
imp 852 89
imp 833 853
imp 854 89
imp 855 89
all 856
imp 857 89
imp 813 858
imp 797 859
imp 780 860
all 861
all 862
all 863
imp 493 108
imp 864 865
imp 776 866
imp 761 867
imp 746 868
imp 731 869
all 870
all 871
all 872
all 873
all 874
all 875
all 876
all 877
hyp
mp 716 879 879
mp 878 880 879
intro 881
intro 882
= 8 364
imp 884 89
all 885
imp 886 89
imp 813 108
imp 797 888
all 889
all 890
imp 887 891
all 892
* 563 690
s 894
= 665 895
imp 896 89
all 897
imp 898 89
* 1 895
+ 900 112
= 804 901
imp 902 89
all 903
imp 904 89
imp 905 89
imp 899 906
imp 907 89
* 563 512
s 909
= 7 910
imp 911 89
all 912
imp 913 89
* 1 910
+ 915 5
= 519 916
imp 917 89
all 918
imp 919 89
imp 920 89
imp 914 921
imp 922 89
imp 923 121
imp 908 924
s 512
* 926 804
s 927
= 169 928
imp 929 89
all 930
imp 931 89
* 1 928
+ 933 17
= 781 934
imp 935 89
all 936
imp 937 89
imp 938 89
imp 932 939
imp 940 89
* 926 519
s 942
= 7 943
imp 944 89
all 945
imp 946 89
* 1 943
+ 948 5
= 690 949
imp 950 89
all 951
imp 952 89
imp 953 89
imp 947 954
imp 955 89
imp 956 108
imp 941 957
all 958
= 128 127
imp 960 89
all 961
imp 962 89
spec 892 112 879
spec 92 112 879
mp 963 964 965
spec 959 5 966
spec 925 1 967
mp 761 968 879
mp 776 969 879
intro 970
= 7 364
imp 972 89
all 973
imp 974 89
s 283
* 976 781
s 977
= 169 978
imp 979 89
all 980
imp 981 89
* 1 978
+ 983 17
= 788 984
imp 985 89
all 986
imp 987 89
imp 988 89
imp 982 989
imp 990 89
* 976 690
s 992
= 7 993
imp 994 89
all 995
imp 996 89
* 1 993
+ 998 5
= 804 999
imp 1000 89
all 1001
imp 1002 89
imp 1003 89
imp 997 1004
imp 1005 89
imp 1006 108
imp 991 1007
all 1008
all 1009
imp 975 1010
imp 892 1011
all 1012
= 2 127
imp 1014 89
all 1015
imp 1016 89
* 51 804
s 1018
= 169 1019
imp 1020 89
all 1021
imp 1022 89
* 1 1019
+ 1024 17
= 781 1025
imp 1026 89
all 1027
imp 1028 89
imp 1029 89
imp 1023 1030
imp 1031 89
= 7 718
imp 1033 89
all 1034
imp 1035 89
+ 723 5
= 690 1037
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
imp 1036 1042
imp 1043 89
imp 1044 108
imp 1032 1045
all 1046
all 1047
imp 1017 1048
ind 892
* 51 690
s 1051
= 216 1052
imp 1053 89
all 1054
imp 1055 89
* 1 1052
+ 1057 0
= 804 1058
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
imp 1056 1063
imp 1064 89
= 7 1052
imp 1066 89
all 1067
imp 1068 89
+ 1057 5
= 804 1070
imp 1071 89
all 1072
imp 1073 89
imp 1074 89
imp 1069 1075
imp 1076 89
= 0 1
imp 1077 1078
imp 1065 1079
= 7 1019
imp 1081 89
all 1082
imp 1083 89
+ 1024 5
= 781 1085
imp 1086 89
all 1087
imp 1088 89
imp 1089 89
imp 1084 1090
imp 1091 89
imp 1092 104
imp 1032 1093
all 1094
= 7 783
imp 1096 89
all 1097
imp 1098 89
+ 789 5
= 788 1100
imp 1101 89
all 1102
imp 1103 89
imp 1104 89
imp 1099 1105
imp 1106 89
imp 1107 104
imp 797 1108
all 1109
all 1110
= 824 462
imp 1112 89
all 1113
imp 1114 89
imp 1115 89
imp 460 1116
imp 1117 89
= 824 617
imp 1119 89
all 1120
imp 1121 89
imp 1122 89
imp 616 1123
imp 1124 89
imp 1125 104
imp 1118 1126
all 1127
all 1128
all 1129
spec 630 519 879
spec 1130 512 1131
spec 1111 0 1132
spec 1095 0 1133
spec 1080 1 1134
mp 731 1135 879
mp 1044 1136 879
= 8 0
imp 1138 89
all 1139
imp 1140 89
= 216 1019
imp 1142 89
all 1143
imp 1144 89
+ 1024 0
= 781 1146
imp 1147 89
all 1148
imp 1149 89
imp 1150 89
imp 1145 1151
imp 1152 89
* 51 781
s 1154
= 216 1155
imp 1156 89
all 1157
imp 1158 89
* 1 1155
+ 1160 0
= 788 1161
imp 1162 89
all 1163
imp 1164 89
imp 1165 89
imp 1159 1166
imp 1167 89
= 7 1155
imp 1169 89
all 1170
imp 1171 89
+ 1160 5
= 788 1173
imp 1174 89
all 1175
imp 1176 89
imp 1177 89
imp 1172 1178
imp 1179 89
imp 1180 1078
imp 1168 1181
* 51 788
s 1183
= 169 1184
imp 1185 89
all 1186
imp 1187 89
* 1 1184
+ 1189 17
= 824 1190
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
imp 1188 1195
imp 1196 89
= 7 1184
imp 1198 89
all 1199
imp 1200 89
+ 1189 5
= 824 1202
imp 1203 89
all 1204
imp 1205 89
imp 1206 89
imp 1201 1207
imp 1208 89
imp 1209 104
imp 1197 1210
all 1211
* 283 824
s 1213
= 169 1214
imp 1215 89
all 1216
imp 1217 89
v n13
* 1 1214
+ 1220 17
= 1219 1221
imp 1222 89
all 1223
imp 1224 89
imp 1225 89
imp 1218 1226
imp 1227 89
= 7 1214
imp 1229 89
all 1230
imp 1231 89
+ 1220 5
= 1219 1233
imp 1234 89
all 1235
imp 1236 89
imp 1237 89
imp 1232 1238
imp 1239 89
imp 1240 104
imp 1228 1241
all 1242
all 1243
v n14
= 1245 462
imp 1246 89
all 1247
imp 1248 89
imp 1249 89
imp 460 1250
imp 1251 89
= 1245 617
imp 1253 89
all 1254
imp 1255 89
imp 1256 89
imp 616 1257
imp 1258 89
imp 1259 104
imp 1252 1260
all 1261
all 1262
all 1263
spec 630 804 879
spec 1264 690 1265
spec 1244 0 1266
spec 1212 0 1267
spec 1182 5 1268
mp 1153 1269 879
mp 1032 1270 879
spec 92 0 879
subst 1141 0 5 1271 1272
subst 121 0 1 1137 1273
intro 1274
intro 1275
gen 1276
gen 1277
intro 1278
mp 1049 1050 1279
* 561 788
s 1281
= 7 1282
imp 1283 89
all 1284
imp 1285 89
* 1 1282
+ 1287 5
= 824 1288
imp 1289 89
all 1290
imp 1291 89
imp 1292 89
imp 1286 1293
imp 1294 89
imp 1295 89
all 1296
* 168 824
s 1298
= 7 1299
imp 1300 89
all 1301
imp 1302 89
* 1 1299
+ 1304 5
= 1219 1305
imp 1306 89
all 1307
imp 1308 89
imp 1309 89
imp 1303 1310
imp 1311 89
imp 1312 89
all 1313
imp 1314 89
= 1245 318
imp 1316 89
all 1317
imp 1318 89
imp 1319 89
imp 307 1320
imp 1321 89
imp 1322 89
all 1323
imp 1324 89
all 1325
spec 335 781 879
spec 1326 804 1327
spec 1315 17 1328
* 563 781
s 1330
= 7 1331
imp 1332 89
all 1333
imp 1334 89
* 1 1331
+ 1336 5
= 788 1337
imp 1338 89
all 1339
imp 1340 89
imp 1341 89
imp 1335 1342
imp 1343 89
imp 1344 89
all 1345
* 168 788
s 1347
= 7 1348
imp 1349 89
all 1350
imp 1351 89
* 1 1348
+ 1353 5
= 824 1354
imp 1355 89
all 1356
imp 1357 89
imp 1358 89
imp 1352 1359
imp 1360 89
imp 1361 89
all 1362
imp 1363 89
= 1219 318
imp 1365 89
all 1366
imp 1367 89
imp 1368 89
imp 307 1369
imp 1370 89
imp 1371 89
all 1372
imp 1373 89
all 1374
spec 335 804 879
spec 1375 690 1376
spec 1364 112 1377
s 926
* 1379 1219
s 1380
= 816 1381
imp 1382 89
all 1383
imp 1384 89
* 1 1381
+ 1386 814
= 1245 1387
imp 1388 89
all 1389
imp 1390 89
imp 1391 89
imp 1385 1392
imp 1393 89
* 804 17
+ 5 1395
s 1396
+ 1397 1
* 1379 788
s 1399
= 1398 1400
imp 1401 89
all 1402
imp 1403 89
* 1 1400
+ 1405 1396
= 824 1406
imp 1407 89
all 1408
imp 1409 89
imp 1410 89
imp 1404 1411
imp 1412 89
imp 1413 89
imp 1394 1414
imp 1415 89
imp 1416 89
all 1417
* 563 824
s 1419
= 169 1420
imp 1421 89
all 1422
imp 1423 89
* 1 1420
+ 1425 17
= 1219 1426
imp 1427 89
all 1428
imp 1429 89
imp 1430 89
imp 1424 1431
imp 1432 89
+ 563 1
= 1434 804
imp 1435 89
all 1436
imp 1437 89
+ 926 1
= 1439 781
imp 1440 89
all 1441
imp 1442 89
* 926 1219
s 1444
= 665 1445
imp 1446 89
all 1447
imp 1448 89
* 1 1445
+ 1450 112
= 1245 1451
imp 1452 89
all 1453
imp 1454 89
imp 1455 89
imp 1449 1456
imp 1457 89
* 926 788
s 1459
= 7 1460
imp 1461 89
all 1462
imp 1463 89
* 1 1460
+ 1465 5
= 824 1466
imp 1467 89
all 1468
imp 1469 89
imp 1470 89
imp 1464 1471
imp 1472 89
+ 5 127
s 1474
+ 1475 1
s 519
s 1477
* 1478 1245
s 1479
= 1476 1480
imp 1481 89
all 1482
imp 1483 89
v n15
* 1 1480
+ 1486 1474
= 1485 1487
imp 1488 89
all 1489
imp 1490 89
imp 1491 89
imp 1484 1492
imp 1493 89
* 781 17
+ 5 1495
s 1496
+ 1497 1
* 1478 824
s 1499
= 1498 1500
imp 1501 89
all 1502
imp 1503 89
* 1 1500
+ 1505 1496
= 1219 1506
imp 1507 89
all 1508
imp 1509 89
imp 1510 89
imp 1504 1511
imp 1512 89
imp 1513 89
imp 1494 1514
imp 1515 89
imp 1516 89
all 1517
imp 1518 89
imp 1473 1519
imp 1458 1520
imp 1443 1521
+ 1477 1
= 1523 788
imp 1524 89
all 1525
imp 1526 89
* 1477 1245
s 1528
= 169 1529
imp 1530 89
all 1531
imp 1532 89
* 1 1529
+ 1534 17
= 1485 1535
imp 1536 89
all 1537
imp 1538 89
imp 1539 89
imp 1533 1540
imp 1541 89
* 1477 824
s 1543
= 7 1544
imp 1545 89
all 1546
imp 1547 89
* 1 1544
+ 1549 5
= 1219 1550
imp 1551 89
all 1552
imp 1553 89
imp 1554 89
imp 1548 1555
imp 1556 89
s 690
s 1558
* 1559 1485
s 1560
= 816 1561
imp 1562 89
all 1563
imp 1564 89
v n16
* 1 1561
+ 1567 814
= 1566 1568
imp 1569 89
all 1570
imp 1571 89
imp 1572 89
imp 1565 1573
imp 1574 89
* 788 17
+ 5 1576
s 1577
+ 1578 1
* 1559 1219
s 1580
= 1579 1581
imp 1582 89
all 1583
imp 1584 89
* 1 1581
+ 1586 1577
= 1245 1587
imp 1588 89
all 1589
imp 1590 89
imp 1591 89
imp 1585 1592
imp 1593 89
imp 1594 89
imp 1575 1595
imp 1596 89
imp 1597 89
all 1598
imp 1599 89
imp 1557 1600
imp 1542 1601
imp 1527 1602
all 1603
= 665 824
imp 1605 89
all 1606
imp 1607 89
* 283 1485
s 1609
= 169 1610
imp 1611 89
all 1612
imp 1613 89
* 1 1610
+ 1615 17
= 1566 1616
imp 1617 89
all 1618
imp 1619 89
imp 1620 89
imp 1614 1621
imp 1622 89
* 283 1219
s 1624
= 7 1625
imp 1626 89
all 1627
imp 1628 89
* 1 1625
+ 1630 5
= 1245 1631
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
imp 1629 1636
imp 1637 89
* 817 1566
s 1639
= 816 1640
imp 1641 89
all 1642
imp 1643 89
v n17
* 1 1640
+ 1646 814
= 1645 1647
imp 1648 89
all 1649
imp 1650 89
imp 1651 89
imp 1644 1652
imp 1653 89
* 824 17
+ 5 1655
s 1656
+ 1657 1
* 817 1245
s 1659
= 1658 1660
imp 1661 89
all 1662
imp 1663 89
* 1 1660
+ 1665 1656
= 1485 1666
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
imp 1664 1671
imp 1672 89
imp 1673 89
imp 1654 1674
imp 1675 89
imp 1676 89
all 1677
imp 1678 89
imp 1638 1679
imp 1623 1680
imp 1608 1681
all 1682
all 1683
spec 1684 127 879
spec 1604 5 1685
spec 1522 1 1686
mp 1438 1687 879
mp 1433 1688 879
mp 1344 1689 879
+ 364 1
= 1691 127
imp 1692 89
all 1693
imp 1694 89
+ 512 1
= 1696 5
imp 1697 89
all 1698
imp 1699 89
* 690 5
+ 1 1701
= 562 1400
imp 1703 89
all 1704
imp 1705 89
+ 1405 127
= 824 1707
imp 1708 89
all 1709
imp 1710 89
imp 1711 89
imp 1706 1712
imp 1713 89
* 781 112
+ 17 1715
s 1716
+ 1717 1
= 1718 1500
imp 1719 89
all 1720
imp 1721 89
+ 1505 1716
= 1219 1723
imp 1724 89
all 1725
imp 1726 89
imp 1727 89
imp 1722 1728
imp 1729 89
= 7 1500
imp 1731 89
all 1732
imp 1733 89
+ 1505 5
= 1219 1735
imp 1736 89
all 1737
imp 1738 89
imp 1739 89
imp 1734 1740
imp 1741 89
= 1396 1
imp 1742 1743
imp 1730 1744
= 169 1581
imp 1746 89
all 1747
imp 1748 89
+ 1586 17
= 1245 1750
imp 1751 89
all 1752
imp 1753 89
imp 1754 89
imp 1749 1755
imp 1756 89
= 7 1581
imp 1758 89
all 1759
imp 1760 89
+ 1586 5
= 1245 1762
imp 1763 89
all 1764
imp 1765 89
imp 1766 89
imp 1761 1767
imp 1768 89
imp 1769 104
imp 1757 1770
all 1771
* 283 1245
s 1773
= 169 1774
imp 1775 89
all 1776
imp 1777 89
* 1 1774
+ 1779 17
= 1485 1780
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
imp 1778 1785
imp 1786 89
= 7 1774
imp 1788 89
all 1789
imp 1790 89
+ 1779 5
= 1485 1792
imp 1793 89
all 1794
imp 1795 89
imp 1796 89
imp 1791 1797
imp 1798 89
imp 1799 104
imp 1787 1800
all 1801
all 1802
= 1566 462
imp 1804 89
all 1805
imp 1806 89
imp 1807 89
imp 460 1808
imp 1809 89
= 1566 617
imp 1811 89
all 1812
imp 1813 89
imp 1814 89
imp 616 1815
imp 1816 89
imp 1817 104
imp 1810 1818
all 1819
all 1820
all 1821
spec 630 788 879
spec 1822 781 1823
spec 1803 563 1824
spec 1772 1702 1825
spec 1745 112 1826
mp 1413 1827 879
mp 1714 1828 879
= 8 1716
imp 1830 89
all 1831
imp 1832 89
= 1434 1381
imp 1834 89
all 1835
imp 1836 89
+ 1386 364
= 1245 1838
imp 1839 89
all 1840
imp 1841 89
imp 1842 89
imp 1837 1843
imp 1844 89
+ 17 127
s 1846
+ 1847 1
= 1848 1480
imp 1849 89
all 1850
imp 1851 89
+ 1486 1846
= 1485 1853
imp 1854 89
all 1855
imp 1856 89
imp 1857 89
imp 1852 1858
imp 1859 89
= 7 1480
imp 1861 89
all 1862
imp 1863 89
+ 1486 5
= 1485 1865
imp 1866 89
all 1867
imp 1868 89
imp 1869 89
imp 1864 1870
imp 1871 89
= 814 1
imp 1872 1873
imp 1860 1874
= 169 1561
imp 1876 89
all 1877
imp 1878 89
+ 1567 17
= 1566 1880
imp 1881 89
all 1882
imp 1883 89
imp 1884 89
imp 1879 1885
imp 1886 89
= 7 1561
imp 1888 89
all 1889
imp 1890 89
+ 1567 5
= 1566 1892
imp 1893 89
all 1894
imp 1895 89
imp 1896 89
imp 1891 1897
imp 1898 89
imp 1899 104
imp 1887 1900
all 1901
* 283 1566
s 1903
= 169 1904
imp 1905 89
all 1906
imp 1907 89
* 1 1904
+ 1909 17
= 1645 1910
imp 1911 89
all 1912
imp 1913 89
imp 1914 89
imp 1908 1915
imp 1916 89
= 7 1904
imp 1918 89
all 1919
imp 1920 89
+ 1909 5
= 1645 1922
imp 1923 89
all 1924
imp 1925 89
imp 1926 89
imp 1921 1927
imp 1928 89
imp 1929 104
imp 1917 1930
all 1931
all 1932
v n18
= 1934 462
imp 1935 89
all 1936
imp 1937 89
imp 1938 89
imp 460 1939
imp 1940 89
= 1934 617
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
imp 616 1946
imp 1947 89
imp 1948 104
imp 1941 1949
all 1950
all 1951
all 1952
spec 630 1219 879
spec 1953 824 1954
spec 1933 563 1955
spec 1902 42 1956
spec 1875 127 1957
mp 1394 1958 879
mp 1845 1959 879
= 113 1395
imp 1961 89
all 1962
imp 1963 89
= 25 17
imp 1965 89
all 1966
imp 1967 89
+ 1846 1
= 1969 18
imp 1970 89
all 1971
imp 1972 89
imp 635 1973
imp 1968 1974
= 113 112
imp 1976 89
all 1977
imp 1978 89
+ 112 17
+ 1980 1
= 1981 135
imp 1982 89
all 1983
imp 1984 89
imp 108 1985
imp 1979 1986
all 1987
spec 144 1 879
spec 143 1 1989
spec 1988 17 1990
spec 1975 1701 1991
spec 92 1 879
mp 92 1992 1993
* 51 112
+ 1995 1
= 1996 1395
imp 1997 89
all 1998
imp 1999 89
= 113 1995
imp 2001 89
all 2002
imp 2003 89
* 51 127
= 128 2005
imp 2006 89
all 2007
imp 2008 89
+ 2005 1
= 2010 5
imp 2011 89
all 2012
imp 2013 89
imp 2014 635
imp 2009 2015
= 1691 17
imp 2017 89
all 2018
imp 2019 89
= 1691 5
imp 2021 89
all 2022
imp 2023 89
imp 108 2024
imp 2020 2025
all 2026
* 51 17
spec 125 17 879
spec 2027 2028 2029
spec 2016 1701 2030
= 17 2028
= 112 1
imp 2033 635
spec 110 17 879
spec 2034 2028 2035
= 1 1995
spec 56 17 879
refl 2028
law 2039
subst 2037 2028 17 2038 2040
mp 2032 2036 2041
mp 2004 2031 2042
+ 1395 1
= 2044 1395
imp 2045 89
all 2046
imp 2047 89
= 2010 1715
imp 2049 89
all 2050
imp 2051 89
+ 1715 1
= 2053 5
imp 2054 89
all 2055
imp 2056 89
imp 2057 2014
imp 2052 2058
+ 732 1
= 2060 17
imp 2061 89
all 2062
imp 2063 89
= 2060 5
imp 2065 89
all 2066
imp 2067 89
imp 108 2068
imp 2064 2069
all 2070
spec 125 2028 879
spec 2071 1701 2072
spec 2059 1701 2073
= 216 804
imp 2075 89
all 2076
imp 2077 89
= 216 781
imp 2079 89
all 2080
imp 2081 89
* 781 5
= 2010 2083
imp 2084 89
all 2085
imp 2086 89
imp 635 2087
imp 2082 2088
= 216 788
imp 2090 89
all 2091
imp 2092 89
+ 2028 1
* 788 5
= 2094 2095
imp 2096 89
all 2097
imp 2098 89
imp 108 2099
imp 2093 2100
all 2101
= 2094 148
imp 2103 89
all 2104
imp 2105 89
imp 108 2106
imp 493 2107
all 2108
all 2109
spec 157 51 879
spec 2110 690 2111
spec 2102 17 2112
spec 2089 5 2113
mp 2078 2114 879
= 169 1460
imp 2116 89
all 2117
imp 2118 89
+ 1465 17
= 824 2120
imp 2121 89
all 2122
imp 2123 89
imp 2124 89
imp 2119 2125
imp 2126 89
= 562 1529
imp 2128 89
all 2129
imp 2130 89
+ 1534 127
= 1485 2132
imp 2133 89
all 2134
imp 2135 89
imp 2136 89
imp 2131 2137
imp 2138 89
imp 1557 635
imp 2139 2140
* 1558 1485
s 2142
= 169 2143
imp 2144 89
all 2145
imp 2146 89
* 1 2143
+ 2148 17
= 1566 2149
imp 2150 89
all 2151
imp 2152 89
imp 2153 89
imp 2147 2154
imp 2155 89
* 1558 1219
s 2157
= 7 2158
imp 2159 89
all 2160
imp 2161 89
* 1 2158
+ 2163 5
= 1245 2164
imp 2165 89
all 2166
imp 2167 89
imp 2168 89
imp 2162 2169
imp 2170 89
imp 2171 108
imp 2156 2172
all 2173
= 1696 781
imp 2175 89
all 2176
imp 2177 89
= 1696 926
imp 2179 89
all 2180
imp 2181 89
+ 519 1
= 2183 1477
imp 2184 89
all 2185
imp 2186 89
= 1523 5
imp 2188 89
all 2189
imp 2190 89
= 2183 5
imp 2192 89
all 2193
imp 2194 89
imp 2191 2195
imp 2187 2196
+ 690 1
= 2198 17
imp 2199 89
all 2200
imp 2201 89
= 2198 5
imp 2203 89
all 2204
imp 2205 89
imp 108 2206
imp 2202 2207
all 2208
spec 125 364 879
spec 2209 563 2210
spec 2197 804 2211
spec 102 364 879
mp 2182 2212 2213
mp 1443 2214 879
mp 2178 879 2215
spec 2174 17 2216
spec 2141 5 2217
mp 1458 2218 879
mp 2127 2219 879
mp 117 2115 2220
mp 2000 2074 2221
= 1701 1701
= 1395 1
imp 2224 2057
spec 110 1701 879
spec 2225 1701 2226
refl 1701
law 2228
mp 2223 2227 2229
mp 2048 2222 2230
mp 2000 2043 2231
mp 1964 1994 2232
subst 1833 42 127 1960 2233
subst 1700 1702 112 1829 2234
intro 2235
mp 1413 879 879
intro 2237
intro 2238
mp 1415 879 2239
intro 2240
dne 2241
mp 1413 2236 2242
intro 2243
mp 1394 879 879
intro 2245
intro 2246
mp 1415 879 2247
intro 2248
dne 2249
mp 1394 2244 2250
intro 2251
mp 1416 2252 879
mp 1695 879 2253
intro 2254
gen 2255
mp 1418 1690 2256
intro 2257
dne 2258
mp 132 879 2259
intro 2260
gen 2261
mp 1346 1378 2262
intro 2263
dne 2264
mp 117 879 2265
intro 2266
gen 2267
mp 1297 1329 2268
intro 2269
dne 2270
intro 2271
intro 2272
gen 2273
gen 2274
intro 2275
intro 2276
gen 2277
mp 1013 1280 2278
mp 893 971 2279
intro 2280
intro 2281
intro 2282
intro 2283
intro 2284
intro 2285
gen 2286
gen 2287
gen 2288
gen 2289
gen 2290
gen 2291
gen 2292
gen 2293
mp 878 883 2294
intro 2295
imp 363 268
imp 229 2297
all 2298
+ 364 17
+ 2300 1
= 2301 5
imp 2302 89
all 2303
imp 2304 89
imp 2305 89
imp 2299 2306
imp 2307 89
imp 2308 89
imp 229 2309
imp 2310 89
imp 2311 89
all 2312
+ 512 112
+ 2314 1
= 2315 5
imp 2316 89
all 2317
imp 2318 89
imp 2319 89
imp 271 2320
imp 2321 89
imp 2322 89
imp 229 2323
imp 2324 89
imp 2325 89
all 2326
imp 2327 89
spec 281 113 879
spec 2328 5 2329
* 563 5
s 2331
= 562 2332
imp 2333 89
all 2334
imp 2335 89
* 1 2332
+ 2337 127
= 17 2338
imp 2339 89
all 2340
imp 2341 89
imp 2342 89
imp 2336 2343
imp 2344 89
= 169 519
imp 2346 89
all 2347
imp 2348 89
* 168 690
s 2350
= 7 2351
imp 2352 89
all 2353
imp 2354 89
* 1 2351
+ 2356 5
= 804 2357
imp 2358 89
all 2359
imp 2360 89
imp 2361 89
imp 2355 2362
imp 2363 89
imp 2364 325
imp 2349 2365
all 2366
all 2367
imp 2368 89
imp 2345 2369
imp 2370 89
imp 2371 89
all 2372
imp 2373 89
imp 2374 89
all 2375
imp 2376 89
imp 699 650
imp 683 2378
all 2379
all 2380
imp 2381 89
all 2382
imp 887 268
imp 229 2384
all 2385
imp 2364 650
imp 2349 2387
all 2388
all 2389
imp 2390 89
all 2391
imp 2392 89
imp 1700 2393
imp 2386 2394
imp 229 2395
* 168 804
s 2397
= 7 2398
imp 2399 89
all 2400
imp 2401 89
* 1 2398
+ 2403 5
= 781 2404
imp 2405 89
all 2406
imp 2407 89
imp 2408 89
imp 2402 2409
imp 2410 89
imp 2411 650
imp 511 2412
all 2413
all 2414
imp 2415 89
all 2416
imp 2417 89
imp 2195 2418
imp 271 2419
imp 229 2420
all 2421
= 788 521
imp 2423 89
all 2424
imp 2425 89
imp 2426 89
imp 518 2427
imp 2428 89
imp 2429 650
imp 511 2430
all 2431
all 2432
imp 2433 89
all 2434
imp 2435 89
imp 2206 2436
imp 271 2437
imp 229 2438
all 2439
all 2440
spec 663 127 879
spec 2441 112 2442
spec 2422 17 2443
spec 2396 1 2444
mp 229 2445 879
mp 2299 2446 879
= 1691 2300
imp 2448 89
all 2449
imp 2450 89
= 1696 2314
imp 2452 89
all 2453
imp 2454 89
imp 2319 1700
imp 2455 2456
= 2183 17
imp 2458 89
all 2459
imp 2460 89
imp 108 2195
imp 2461 2462
all 2463
+ 127 5
spec 125 127 879
spec 2464 2465 2466
spec 2457 1 2467
= 2465 2465
spec 2449 5 879
refl 2465
law 2471
mp 2469 2470 2472
intro 2473
mp 2451 2468 2474
mp 2305 2475 879
mp 2024 2447 2476
* 926 5
s 2478
= 1434 2479
imp 2480 89
all 2481
imp 2482 89
* 1 2479
+ 2484 364
= 17 2485
imp 2486 89
all 2487
imp 2488 89
imp 2489 89
imp 2483 2490
imp 2491 89
= 169 690
imp 2493 89
all 2494
imp 2495 89
imp 2411 325
imp 2496 2497
all 2498
all 2499
imp 2500 89
imp 2492 2501
imp 2502 89
imp 2503 89
all 2504
imp 2505 89
imp 2506 89
all 2507
imp 2508 89
* 563 112
s 2510
= 562 2511
imp 2512 89
all 2513
imp 2514 89
* 1 2511
+ 2516 127
= 5 2517
imp 2518 89
all 2519
imp 2520 89
imp 2521 89
imp 2515 2522
imp 2523 89
= 7 381
imp 2525 89
all 2526
imp 2527 89
* 1 381
+ 2529 5
= 127 2530
imp 2531 89
all 2532
imp 2533 89
imp 2534 89
imp 2528 2535
imp 2536 89
= 112 2530
imp 2538 89
all 2539
imp 2540 89
imp 2541 89
imp 2528 2542
imp 2543 89
imp 2537 2544
imp 2349 2545
all 2546
all 2547
imp 2548 89
imp 2524 2549
imp 2550 89
imp 2551 89
all 2552
imp 887 416
imp 229 2554
all 2555
= 8 512
imp 2557 89
all 2558
imp 2559 89
imp 2560 497
imp 229 2561
all 2562
* 926 127
s 2564
= 169 2565
imp 2566 89
all 2567
imp 2568 89
* 1 2565
+ 2570 17
= 5 2571
imp 2572 89
all 2573
imp 2574 89
imp 2575 89
imp 2569 2576
imp 2577 89
= 364 521
imp 2579 89
all 2580
imp 2581 89
imp 2582 89
imp 518 2583
imp 2584 89
imp 2585 535
imp 2496 2586
all 2587
all 2588
imp 2589 89
imp 2578 2590
imp 2591 89
imp 2592 89
all 2593
imp 2594 89
imp 264 2595
imp 2563 2596
imp 493 2597
imp 264 368
imp 229 2599
all 2600
= 169 384
imp 2602 89
all 2603
imp 2604 89
* 1 384
+ 2606 17
= 5 2607
imp 2608 89
all 2609
imp 2610 89
imp 2611 89
imp 2605 2612
imp 2613 89
= 512 692
imp 2615 89
all 2616
imp 2617 89
imp 2618 89
imp 689 2619
imp 2620 89
= 112 692
imp 2622 89
all 2623
imp 2624 89
imp 2625 89
imp 689 2626
imp 2627 89
imp 2621 2628
imp 511 2629
all 2630
all 2631
imp 2632 89
imp 2614 2633
imp 2634 89
imp 2635 89
all 2636
imp 2637 89
imp 363 2638
imp 2601 2639
imp 359 2640
all 2641
spec 551 1 879
spec 550 5 2643
spec 2642 112 2644
spec 2598 17 2645
mp 225 2646 879
mp 2556 2647 879
= 2315 17
imp 2649 89
all 2650
imp 2651 89
= 113 2314
imp 2653 89
all 2654
imp 2655 89
+ 519 127
= 128 2657
imp 2658 89
all 2659
imp 2660 89
+ 2657 1
= 2662 5
imp 2663 89
all 2664
imp 2665 89
imp 2666 635
imp 2661 2667
spec 2027 2300 2029
spec 2668 5 2669
+ 17 364
= 2671 2300
spec 2654 364 879
+ 1 112
= 113 2674
spec 15 17 879
spec 2675 364 2676
mp 2672 2673 2677
intro 2678
mp 2656 2670 2679
mp 2652 2680 879
mp 117 2648 2681
* 1477 5
s 2683
= 1439 2684
imp 2685 89
all 2686
imp 2687 89
* 1 2684
+ 2689 512
= 17 2690
imp 2691 89
all 2692
imp 2693 89
imp 2694 89
imp 2688 2695
imp 2696 89
= 169 804
imp 2698 89
all 2699
imp 2700 89
* 168 781
s 2702
= 7 2703
imp 2704 89
all 2705
imp 2706 89
* 1 2703
+ 2708 5
= 788 2709
imp 2710 89
all 2711
imp 2712 89
imp 2713 89
imp 2707 2714
imp 2715 89
imp 2716 325
imp 2701 2717
all 2718
all 2719
imp 2720 89
imp 2697 2721
imp 2722 89
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
all 2727
imp 2728 89
spec 2727 1 879
imp 2364 2544
imp 2349 2731
all 2732
all 2733
imp 2734 89
imp 2524 2735
imp 2736 89
spec 2504 17 879
mp 2524 879 879
= 665 690
imp 2740 89
all 2741
imp 2742 89
* 283 512
s 2744
= 7 2745
imp 2746 89
all 2747
imp 2748 89
* 1 2745
+ 2750 5
= 364 2751
imp 2752 89
all 2753
imp 2754 89
imp 2755 89
imp 2749 2756
imp 2757 89
= 127 2751
imp 2759 89
all 2760
imp 2761 89
imp 2762 89
imp 2749 2763
imp 2764 89
imp 2758 2765
imp 2743 2766
= 364 692
imp 2768 89
all 2769
imp 2770 89
imp 2771 89
imp 689 2772
imp 2773 89
imp 2621 2774
imp 2701 2775
all 2776
spec 2777 5 879
spec 2767 1 2778
mp 2349 2779 879
* 283 804
s 2781
= 7 2782
imp 2783 89
all 2784
imp 2785 89
* 1 2782
+ 2787 5
= 781 2788
imp 2789 89
all 2790
imp 2791 89
imp 2792 89
imp 2786 2793
imp 2794 89
imp 2795 2758
imp 2743 2796
imp 2716 2621
imp 2701 2798
all 2799
spec 2800 5 879
spec 2797 1 2801
mp 2349 2802 879
mp 2364 2803 879
mp 2537 2780 2804
intro 2805
intro 2806
gen 2807
gen 2808
mp 2734 2739 2809
intro 2810
mp 2737 2738 2811
intro 2812
mp 2506 2730 2813
intro 2814
intro 2815
mp 2548 879 879
intro 2817
intro 2818
mp 2550 879 2819
intro 2820
dne 2821
mp 2548 2816 2822
intro 2823
intro 2739
intro 2825
mp 2550 879 2826
intro 2827
dne 2828
mp 2524 2824 2829
intro 2830
mp 2551 2831 879
mp 2729 879 2832
intro 2833
gen 2834
mp 2553 2682 2835
intro 2836
dne 2837
mp 2509 879 2838
intro 2839
gen 2840
mp 2383 2477 2841
intro 2842
dne 2843
intro 2844
mp 2305 879 879
intro 2846
intro 2847
mp 2307 879 2848
intro 2849
dne 2850
mp 2305 2845 2851
intro 2852
mp 2299 879 879
intro 2854
intro 2855
mp 2307 879 2856
intro 2857
dne 2858
mp 2299 2853 2859
intro 2860
mp 2308 879 879
intro 2862
intro 2863
mp 2310 879 2864
intro 2865
dne 2866
mp 2308 2861 2867
intro 2868
mp 229 879 879
intro 2870
intro 2871
mp 2310 879 2872
intro 2873
dne 2874
mp 229 2869 2875
intro 2876
mp 2311 2877 879
mp 2377 879 2878
intro 2879
gen 2880
mp 2313 2330 2881
intro 2882
dne 2883
gen 2884
gen 2885
gen 2886
gen 2887
mp 716 2296 2888
intro 2889
= 169 127
imp 2891 89
all 2892
imp 2893 89
imp 699 2544
imp 2894 2895
all 2896
all 2897
imp 2898 89
all 2899
imp 2900 89
imp 264 2901
all 2902
spec 2902 5 879
spec 92 5 879
mp 1968 2904 2905
intro 2906
= 169 561
imp 2908 89
all 2909
imp 2910 89
imp 2911 2895
all 2912
all 2913
imp 2914 89
all 2915
imp 2916 89
imp 423 2917
imp 2902 2918
all 2919
= 2 17
imp 2921 89
all 2922
imp 2923 89
= 169 0
imp 2925 89
all 2926
imp 2927 89
imp 2928 651
all 2929
all 2930
imp 2931 89
all 2932
imp 2933 89
imp 2924 2934
ind 2902
= 512 2530
imp 2937 89
all 2938
imp 2939 89
imp 2940 89
imp 2528 2941
imp 2942 89
= 0 318
imp 2944 89
all 2945
imp 2946 89
imp 2947 89
imp 307 2948
imp 2949 89
imp 2943 2950
imp 2928 2951
all 2952
all 2953
spec 2932 0 879
= 169 17
imp 2956 89
all 2957
imp 2958 89
spec 181 5 879
= 665 0
imp 2961 89
all 2962
imp 2963 89
= 665 5
imp 2965 89
all 2966
imp 2967 89
imp 97 2968
imp 2964 2969
= 562 17
imp 2971 89
all 2972
imp 2973 89
= 562 5
imp 2975 89
all 2976
imp 2977 89
imp 108 2978
imp 2974 2979
all 2980
spec 125 6 879
spec 2981 0 2982
spec 2970 5 2983
mp 2928 2984 879
spec 97 5 879
mp 2924 2985 2986
mp 2959 2960 2987
intro 2988
dne 2989
intro 2990
intro 2991
gen 2992
gen 2993
mp 2954 2955 2994
intro 2995
intro 2996
mp 2935 2936 2997
mp 264 879 879
= 169 563
imp 3000 89
all 3001
imp 3002 89
imp 2364 535
imp 3003 3004
all 3005
all 3006
imp 3007 89
all 3008
imp 3009 89
= 519 2751
imp 3011 89
all 3012
imp 3013 89
imp 3014 89
imp 2749 3015
imp 3016 89
imp 3017 89
all 3018
imp 699 89
all 3020
imp 3021 89
= 804 318
imp 3023 89
all 3024
imp 3025 89
imp 3026 89
imp 307 3027
imp 3028 89
imp 3029 89
all 3030
imp 3031 89
all 3032
spec 335 364 879
spec 3033 127 3034
spec 3022 5 3035
= 169 926
imp 3037 89
all 3038
imp 3039 89
imp 2411 2628
imp 3040 3041
all 3042
all 3043
imp 3044 89
all 3045
imp 3046 89
= 169 763
imp 3048 89
all 3049
imp 3050 89
+ 768 17
= 5 3052
imp 3053 89
all 3054
imp 3055 89
imp 3056 89
imp 3051 3057
imp 3058 89
imp 2774 2628
imp 683 3060
all 3061
all 3062
imp 3063 89
imp 3059 3064
imp 3065 89
imp 3066 89
all 3067
= 216 364
imp 3069 89
all 3070
imp 3071 89
= 59 512
imp 3073 89
all 3074
imp 3075 89
imp 887 3076
imp 229 3077
all 3078
= 169 910
imp 3080 89
all 3081
imp 3082 89
+ 915 17
= 5 3084
imp 3085 89
all 3086
imp 3087 89
imp 3088 89
imp 3083 3089
imp 3090 89
= 512 2357
imp 3092 89
all 3093
imp 3094 89
imp 3095 89
imp 2355 3096
imp 3097 89
= 112 2357
imp 3099 89
all 3100
imp 3101 89
imp 3102 89
imp 2355 3103
imp 3104 89
imp 3098 3105
imp 2349 3106
all 3107
all 3108
imp 3109 89
imp 3091 3110
imp 3111 89
imp 3112 89
all 3113
imp 3114 89
imp 887 3115
imp 3079 3116
imp 3072 3117
= 216 512
imp 3119 89
all 3120
imp 3121 89
= 59 519
imp 3123 89
all 3124
imp 3125 89
imp 264 3126
imp 229 3127
all 3128
* 283 519
s 3130
= 169 3131
imp 3132 89
all 3133
imp 3134 89
* 1 3131
+ 3136 17
= 5 3137
imp 3138 89
all 3139
imp 3140 89
imp 3141 89
imp 3135 3142
imp 3143 89
= 519 2404
imp 3145 89
all 3146
imp 3147 89
imp 3148 89
imp 2402 3149
imp 3150 89
= 112 2404
imp 3152 89
all 3153
imp 3154 89
imp 3155 89
imp 2402 3156
imp 3157 89
imp 3151 3158
imp 511 3159
all 3160
all 3161
imp 3162 89
imp 3144 3163
imp 3164 89
imp 3165 89
all 3166
imp 3167 89
imp 2560 3168
imp 3129 3169
imp 3122 3170
all 3171
= 690 521
imp 3173 89
all 3174
imp 3175 89
imp 3176 89
imp 518 3177
imp 3178 89
imp 3179 535
imp 511 3180
all 3181
all 3182
imp 3183 89
imp 507 3184
imp 3185 89
imp 3186 89
all 3187
imp 3188 89
imp 264 3189
imp 500 3190
imp 493 3191
all 3192
all 3193
spec 551 5 879
spec 3194 112 3195
spec 3172 17 3196
spec 3118 1 3197
mp 359 3198 879
= 8 519
imp 3200 89
all 3201
imp 3202 89
imp 3203 3076
imp 229 3204
spec 3205 1 879
mp 229 3206 879
= 128 512
imp 3208 89
all 3209
imp 3210 89
= 25 364
imp 3212 89
all 3213
imp 3214 89
imp 2024 108
imp 3215 3216
spec 125 1 879
spec 124 112 3218
spec 3217 364 3219
mp 363 3220 879
mp 3211 3221 879
mp 2560 3207 3222
intro 3223
intro 3224
gen 3225
mp 371 3199 3226
= 2183 127
imp 3228 89
all 3229
imp 3230 89
= 25 690
imp 3232 89
all 3233
imp 3234 89
imp 2206 108
imp 3235 3236
spec 124 512 3218
spec 3237 112 3238
= 7 748
imp 3240 89
all 3241
imp 3242 89
+ 753 5
= 690 3244
imp 3245 89
all 3246
imp 3247 89
imp 3248 89
imp 3243 3249
imp 3250 89
= 8 690
imp 3252 89
all 3253
imp 3254 89
imp 3251 3255
= 8 804
imp 3257 89
all 3258
imp 3259 89
imp 2364 3260
all 3261
= 781 318
imp 3263 89
all 3264
imp 3265 89
imp 3266 89
imp 307 3267
imp 3268 89
= 8 781
imp 3270 89
all 3271
imp 3272 89
imp 3269 3273
all 3274
all 3275
spec 556 512 879
spec 3276 364 3277
spec 3262 17 3278
spec 3256 1 3279
mp 3017 3280 879
mp 3203 3239 3281
mp 3231 3282 879
mp 363 3227 3283
= 169 1477
imp 3285 89
all 3286
imp 3287 89
imp 2716 3105
imp 3288 3289
all 3290
all 3291
imp 3292 89
all 3293
imp 3294 89
spec 3293 1 879
= 5 364
imp 3297 89
= 512 806
imp 3299 89
all 3300
imp 3301 89
imp 3302 89
imp 803 3303
imp 3304 89
= 127 806
imp 3306 89
all 3307
imp 3308 89
imp 3309 89
imp 803 3310
imp 3311 89
imp 3305 3312
imp 780 3313
= 364 2404
imp 3315 89
all 3316
imp 3317 89
imp 3318 89
imp 2402 3319
imp 3320 89
imp 3151 3321
imp 2496 3322
all 3323
spec 3324 5 879
spec 3314 1 3325
mp 683 3326 879
imp 1107 3305
imp 780 3328
imp 1361 3151
imp 2496 3330
all 3331
spec 3332 5 879
spec 3329 1 3333
mp 683 3334 879
mp 2411 3335 879
mp 2774 3327 3336
intro 3337
= 25 512
imp 3339 89
all 3340
imp 3341 89
= 17 1
imp 3343 89
imp 3344 2968
imp 121 3345
spec 210 5 879
spec 3346 364 3347
= 665 6
imp 3349 89
all 3350
imp 3351 89
imp 3352 121
spec 252 5 879
spec 3353 364 3354
mp 3040 3355 879
mp 3342 3348 3356
mp 3298 3357 879
mp 683 3338 3358
mp 2628 879 3359
intro 3360
* 6 690
s 3362
= 169 3363
imp 3364 89
all 3365
imp 3366 89
* 1 3363
+ 3368 17
= 127 3369
imp 3370 89
all 3371
imp 3372 89
imp 3373 89
imp 3367 3374
imp 3375 89
= 1 17
refl 5
law 3378
subst 3377 5 364 879 3379
= 7 928
imp 3381 89
all 3382
imp 3383 89
+ 933 5
= 781 3385
imp 3386 89
all 3387
imp 3388 89
imp 3389 89
imp 3384 3390
imp 3391 89
* 1477 690
s 3393
= 7 3394
imp 3395 89
all 3396
imp 3397 89
* 1 3394
+ 3399 5
= 127 3400
imp 3401 89
all 3402
imp 3403 89
imp 3404 89
imp 3398 3405
imp 3406 89
= 562 928
imp 3408 89
all 3409
imp 3410 89
+ 933 127
= 781 3412
imp 3413 89
all 3414
imp 3415 89
imp 3416 89
imp 3411 3417
imp 3418 89
* 1477 781
s 3420
= 1434 3421
imp 3422 89
all 3423
imp 3424 89
* 1 3421
+ 3426 364
= 788 3427
imp 3428 89
all 3429
imp 3430 89
imp 3431 89
imp 3425 3432
imp 3433 89
= 7 3421
imp 3435 89
all 3436
imp 3437 89
+ 3426 5
= 788 3439
imp 3440 89
all 3441
imp 3442 89
imp 3443 89
imp 3438 3444
imp 3445 89
= 127 1
imp 3446 3447
imp 3434 3448
* 1558 788
s 3450
= 169 3451
imp 3452 89
all 3453
imp 3454 89
* 1 3451
+ 3456 17
= 824 3457
imp 3458 89
all 3459
imp 3460 89
imp 3461 89
imp 3455 3462
imp 3463 89
= 7 3451
imp 3465 89
all 3466
imp 3467 89
+ 3456 5
= 824 3469
imp 3470 89
all 3471
imp 3472 89
imp 3473 89
imp 3468 3474
imp 3475 89
imp 3476 104
imp 3464 3477
all 3478
spec 1244 364 1266
spec 3479 112 3480
spec 3449 1 3481
mp 3419 3482 879
mp 3392 3483 879
subst 3407 112 1 3484 879
intro 3485
* 6 781
s 3487
= 169 3488
imp 3489 89
all 3490
imp 3491 89
* 1 3488
+ 3493 17
= 788 3494
imp 3495 89
all 3496
imp 3497 89
imp 3498 89
imp 3492 3499
imp 3500 89
= 1 512
refl 364
law 3503
subst 3502 364 5 3380 3504
subst 3501 5 364 3505 879
mp 3392 3486 3506
subst 3376 364 5 3380 3507
mp 2628 879 3508
intro 3509
mp 3298 3361 3510
intro 3511
dne 3512
intro 3513
intro 3514
gen 3515
gen 3516
mp 3044 3296 3517
intro 3518
intro 3519
mp 3063 879 879
intro 3521
intro 3522
mp 3065 879 3523
intro 3524
dne 3525
mp 3063 3520 3526
intro 3527
mp 3059 879 879
intro 3529
intro 3530
mp 3065 879 3531
intro 3532
dne 3533
mp 3059 3528 3534
intro 3535
mp 3066 3536 879
mp 3295 879 3537
intro 3538
gen 3539
mp 3068 3284 3540
intro 3541
dne 3542
mp 3047 879 3543
intro 3544
gen 3545
mp 3019 3036 3546
intro 3547
dne 3548
mp 3010 879 3549
intro 3550
gen 3551
mp 2900 2999 3552
intro 3553
dne 3554
intro 3555
= 25 168
imp 3557 89
all 3558
imp 3559 89
imp 186 108
imp 3560 3561
spec 124 193 3218
spec 3562 17 3563
spec 102 1 879
mp 102 3564 3565
mp 423 3566 879
mp 264 3556 3567
intro 3568
intro 3569
gen 3570
mp 2920 2998 3571
mp 2903 2907 3572
intro 3573
intro 3574
intro 3575
gen 3576
gen 3577
gen 3578
gen 3579
mp 664 2890 3580
intro 3581
+ 470 5
= 3583 364
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
imp 616 3588
imp 3589 89
+ 470 17
= 3591 364
imp 3592 89
all 3593
imp 3594 89
imp 3595 89
imp 460 3596
imp 3597 89
= 665 763
imp 3599 89
all 3600
imp 3601 89
* 763 1
+ 3603 112
= 3604 512
imp 3605 89
all 3606
imp 3607 89
imp 3608 89
imp 3602 3609
imp 3610 89
+ 3603 5
= 3612 512
imp 3613 89
all 3614
imp 3615 89
imp 3616 89
imp 767 3617
imp 3618 89
imp 3619 3343
imp 3611 3620
* 910 1
+ 3622 17
= 3623 519
imp 3624 89
all 3625
imp 3626 89
imp 3627 89
imp 3083 3628
imp 3629 89
+ 3622 5
= 3631 519
imp 3632 89
all 3633
imp 3634 89
imp 3635 89
imp 914 3636
imp 3637 89
imp 3638 104
imp 3630 3639
all 3640
= 587 690
imp 3642 89
all 3643
imp 3644 89
imp 3645 89
imp 586 3646
imp 3647 89
= 289 690
imp 3649 89
all 3650
imp 3651 89
imp 3652 89
imp 287 3653
imp 3654 89
imp 3655 104
imp 3648 3656
all 3657
all 3658
spec 606 127 879
spec 3659 302 3660
spec 3641 5 3661
spec 3621 1 3662
imp 776 3619
* 514 1
+ 3665 5
= 3666 519
imp 3667 89
all 3668
imp 3669 89
imp 3670 89
imp 518 3671
imp 3672 89
imp 528 3673
all 3674
= 690 318
imp 3676 89
all 3677
imp 3678 89
imp 3679 89
imp 307 3680
imp 3681 89
= 309 690
imp 3683 89
all 3684
imp 3685 89
imp 3686 89
imp 307 3687
imp 3688 89
imp 3682 3689
all 3690
all 3691
spec 611 127 879
spec 3692 112 3693
spec 3675 17 3694
spec 3664 5 3695
mp 469 3696 879
mp 3598 3663 3697
spec 3664 1 3695
mp 624 3699 879
mp 3590 3698 3700
intro 3701
intro 3702
gen 3703
gen 3704
gen 3705
gen 3706
gen 3707
mp 631 3582 3708
intro 3709
mp 307 879 879
intro 3711
intro 3712
mp 324 879 3713
intro 3714
dne 3715
mp 307 879 3716
mp 322 879 879
intro 3718
intro 3719
mp 324 879 3720
intro 3721
dne 3722
spec 3593 1 879
* 428 5
+ 3725 17
= 3726 1
= 1 364
refl 127
law 3729
subst 3728 127 318 879 3730
= 3726 42
= 470 461
spec 66 303 879
spec 3733 1 3734
refl 309
law 3736
subst 3732 308 317 3735 3737
subst 3727 318 127 3731 3738
mp 310 3724 3739
intro 3740
mp 3595 879 3741
intro 3742
gen 3743
mp 321 3723 3744
intro 3745
dne 3746
mp 313 3717 3747
intro 3748
intro 3749
gen 3750
gen 3751
gen 3752
gen 3753
mp 612 3710 3754
intro 3755
imp 573 89
all 3757
= 112 17
+ 568 17
= 569 3760
+ 1 127
= 3762 2674
= 127 112
imp 3763 3764
+ 1 364
= 3766 13
= 364 5
imp 3767 3768
all 3769
spec 46 112 879
spec 3770 17 3771
spec 3765 568 3772
* 563 17
+ 3774 127
= 3775 1
= 512 1
* 563 1
+ 3778 112
+ 3774 112
= 3779 3780
= 1 5
imp 264 3343
imp 121 3783
spec 214 5 879
spec 3784 1 3785
= 665 563
imp 3787 89
all 3788
imp 3789 89
= 562 926
imp 3791 89
all 3792
imp 3793 89
+ 2331 112
= 3795 512
+ 3778 127
= 3797 512
imp 3798 204
imp 3796 3799
imp 3794 3800
= 1434 1477
imp 3802 89
all 3803
imp 3804 89
+ 2478 127
= 3806 519
* 926 1
+ 3808 364
= 3809 519
imp 3810 204
imp 3807 3811
imp 3805 3812
all 3813
= 1439 1558
imp 3815 89
all 3816
imp 3817 89
+ 2683 364
= 3819 690
* 1477 1
+ 3821 17
= 3822 690
imp 3823 204
imp 3820 3824
imp 3818 3825
all 3826
all 3827
s 804
= 562 3829
imp 3830 89
all 3831
imp 3832 89
* 1558 5
+ 3834 112
= 3835 804
* 1558 1
+ 3837 17
= 3838 804
imp 3839 204
imp 3836 3840
imp 3833 3841
all 3842
all 3843
all 3844
= 569 781
= 572 781
imp 3847 204
imp 3846 3848
imp 567 3849
all 3850
all 3851
all 3852
all 3853
spec 581 364 879
spec 3854 127 3855
spec 3845 17 3856
spec 3828 112 3857
spec 3814 1 3858
spec 3801 5 3859
mp 3790 3860 879
mp 573 3861 879
mp 570 3862 879
mp 108 3786 3863
= 1434 926
imp 3865 89
all 3866
imp 3867 89
= 3775 512
= 3779 512
imp 3870 264
imp 3869 3871
imp 3868 3872
= 1439 1477
imp 3874 89
all 3875
imp 3876 89
+ 2478 364
= 3878 519
+ 3808 127
= 3880 519
imp 3881 204
imp 3879 3882
imp 3877 3883
all 3884
= 1523 1558
imp 3886 89
all 3887
imp 3888 89
+ 2683 512
= 3890 690
imp 3891 3824
imp 3889 3892
all 3893
all 3894
spec 3845 112 3856
spec 3895 17 3896
spec 3885 5 3897
spec 3873 1 3898
mp 567 3899 879
mp 570 3900 879
mp 573 3901 879
mp 204 3864 3902
subst 3377 5 1 3903 3379
refl 1
law 3905
subst 3782 1 5 3904 3906
refl 3760
law 3908
subst 3781 5 1 3907 3909
= 1 3795
refl 572
law 3912
subst 3911 572 364 879 3913
subst 3777 572 3760 3910 3914
subst 3776 364 3760 3915 879
mp 3761 3773 3916
mp 3759 879 3917
intro 3918
gen 3919
mp 3758 879 3920
intro 3921
dne 3922
mp 37 879 3923
intro 3924
gen 3925
mp 590 879 3926
intro 3927
dne 3928
intro 3929
mp 598 879 879
intro 3931
intro 3932
mp 600 879 3933
intro 3934
dne 3935
mp 598 3930 3936
intro 3937
mp 287 879 879
intro 3939
intro 3940
mp 600 879 3941
intro 3942
dne 3943
mp 287 3938 3944
intro 3945
mp 601 3946 879
intro 3947
mp 591 879 879
intro 3949
intro 3950
mp 593 879 3951
intro 3952
dne 3953
mp 591 3948 3954
intro 3955
mp 586 879 879
intro 3957
intro 3958
mp 593 879 3959
intro 3960
dne 3961
mp 586 3956 3962
intro 3963
mp 594 3964 879
intro 3965
intro 3966
gen 3967
gen 3968
gen 3969
gen 3970
mp 607 3756 3971
intro 3972
s 3775
+ 3974 1
= 3975 3775
imp 3976 89
all 3977
imp 3978 89
spec 181 569 879
+ 3795 1
= 3981 3775
imp 3982 89
all 3983
imp 3984 89
= 3975 3795
imp 3986 89
all 3987
imp 3988 89
* 926 112
+ 3990 364
s 3991
+ 3992 1
* 926 17
+ 3994 127
= 3993 3995
imp 3996 89
all 3997
imp 3998 89
+ 3995 1
= 4000 5
imp 4001 89
all 4002
imp 4003 89
= 3993 5
imp 4005 89
all 4006
imp 4007 89
imp 4004 4008
imp 3999 4009
* 1477 127
+ 4011 512
s 4012
+ 4013 1
= 4014 17
imp 4015 89
all 4016
imp 4017 89
= 4014 5
imp 4019 89
all 4020
imp 4021 89
imp 108 4022
imp 4018 4023
all 4024
s 569
spec 125 4026 879
spec 4025 572 4027
spec 4010 569 4028
+ 3774 563
+ 4030 1
= 4031 3795
imp 4032 89
all 4033
imp 4034 89
= 3975 4030
imp 4036 89
all 4037
imp 4038 89
+ 3990 926
= 3993 4040
imp 4041 89
all 4042
imp 4043 89
+ 4040 1
= 4045 5
imp 4046 89
all 4047
imp 4048 89
imp 4049 4008
imp 4044 4050
+ 568 561
spec 4025 4052 4027
spec 4051 572 4053
+ 3774 561
+ 4055 1
= 4056 4030
imp 4057 89
all 4058
imp 4059 89
= 3975 4055
imp 4061 89
all 4062
imp 4063 89
+ 3990 563
= 3993 4065
imp 4066 89
all 4067
imp 4068 89
+ 4065 1
= 4070 5
imp 4071 89
all 4072
imp 4073 89
imp 4074 4008
imp 4069 4075
+ 568 283
spec 4025 4077 4027
spec 4076 4052 4078
= 4026 4077
= 3974 1
imp 4081 4008
spec 110 4026 879
spec 4082 4077 4083
= 1 4055
addS 568 112
law 4086
refl 4077
law 4088
subst 4085 4077 4026 4087 4089
mp 4080 4084 4090
mp 4064 4079 4091
+ 3774 1
= 4093 3774
imp 4094 89
all 4095
imp 4096 89
+ 3990 1
= 4098 3990
imp 4099 89
all 4100
imp 4101 89
= 1434 5
imp 4103 89
all 4104
imp 4105 89
+ 3990 5
= 4070 4107
imp 4108 89
all 4109
imp 4110 89
imp 4106 4111
imp 4102 4112
+ 4011 1
= 4114 4011
imp 4115 89
all 4116
imp 4117 89
+ 4011 17
+ 4119 1
+ 4011 5
= 4120 4121
imp 4122 89
all 4123
imp 4124 89
imp 108 4125
imp 4118 4126
all 4127
* 1558 364
+ 4129 1
= 4130 112
imp 4131 89
all 4132
imp 4133 89
+ 4129 17
+ 4135 1
= 4136 135
imp 4137 89
all 4138
imp 4139 89
imp 108 4140
imp 4134 4141
all 4142
all 4143
spec 144 568 879
spec 4144 568 4145
spec 4128 283 4146
spec 4113 561 4147
spec 92 568 879
mp 4097 4148 4149
mp 567 4150 879
mp 4060 4092 4151
mp 4039 4054 4152
+ 2331 1
= 4154 3795
imp 4155 89
all 4156
imp 4157 89
= 4031 2331
imp 4159 89
all 4160
imp 4161 89
= 4045 3994
imp 4163 89
all 4164
imp 4165 89
+ 3994 1
= 4167 5
imp 4168 89
all 4169
imp 4170 89
imp 4171 4049
imp 4166 4172
+ 4011 1477
+ 4174 1
= 4175 17
imp 4176 89
all 4177
imp 4178 89
= 4175 5
imp 4180 89
all 4181
imp 4182 89
imp 108 4183
imp 4179 4184
all 4185
spec 125 4052 879
spec 4186 571 4187
spec 4173 572 4188
* 563 168
+ 4190 1
= 4191 2331
imp 4192 89
all 4193
imp 4194 89
= 4031 4190
imp 4196 89
all 4197
imp 4198 89
* 926 283
= 4045 4200
imp 4201 89
all 4202
imp 4203 89
+ 4200 1
= 4205 5
imp 4206 89
all 4207
imp 4208 89
imp 4209 4049
imp 4204 4210
* 561 6
spec 4186 4212 4187
spec 4211 571 4213
= 4052 4212
= 4030 1
imp 4216 4049
spec 110 4052 879
spec 4217 4212 4218
= 1 4190
mulS 561 5
law 4221
refl 4212
law 4223
subst 4220 4212 4052 4222 4224
mp 4215 4219 4225
mp 4199 4214 4226
= 1434 563
imp 4228 89
all 4229
imp 4230 89
= 1439 926
imp 4232 89
all 4233
imp 4234 89
= 4205 2478
imp 4236 89
all 4237
imp 4238 89
imp 2968 4239
imp 4235 4240
= 1523 1477
imp 4242 89
all 4243
imp 4244 89
* 1477 17
+ 4246 1
= 4247 2683
imp 4248 89
all 4249
imp 4250 89
imp 108 4251
imp 4245 4252
all 4253
+ 1558 1
= 4255 112
imp 4256 89
all 4257
imp 4258 89
* 1558 17
+ 4260 1
= 4261 148
imp 4262 89
all 4263
imp 4264 89
imp 108 4265
imp 4259 4266
all 4267
all 4268
spec 157 561 879
spec 4269 561 4270
spec 4254 6 4271
spec 4241 1 4272
spec 92 561 879
mp 4231 4273 4274
mp 186 4275 879
mp 4195 4227 4276
mp 4162 4189 4277
= 572 572
spec 4156 17 879
mp 4279 4280 3913
intro 4281
mp 4158 4278 4282
mp 4035 4153 4283
mp 3989 4029 4284
= 572 569
= 3795 1
imp 4287 4004
spec 110 572 879
spec 4288 569 4289
= 1 3775
refl 569
law 4292
subst 4291 569 364 879 4293
subst 4287 364 569 4294 879
mp 4286 4290 4295
mp 3985 4285 4296
mp 3979 3980 4297
intro 4298
imp 204 89
spec 559 1 879
spec 558 5 4301
mp 4300 4302 879
mp 186 4299 4303
intro 4304
dne 4305
intro 4306
intro 4307
intro 4308
gen 4309
gen 4310
gen 4311
gen 4312
gen 4313
gen 4314
mp 582 3973 4315
intro 4316
imp 3782 89
spec 210 1 879
spec 209 5 4319
imp 272 264
spec 206 5 879
spec 4321 1 4322
mp 200 4323 879
mp 204 4320 4324
imp 3343 121
spec 110 5 879
spec 4326 1 4327
subst 3782 1 5 879 3906
mp 104 4328 4329
mp 108 879 4330
intro 4331
mp 4318 4325 4332
intro 4333
gen 4334
gen 4335
mp 560 4317 4336
intro 4337
+ 5 317
= 4339 127
spec 3213 317 879
* 5 428
+ 17 4342
= 4343 1
= 25 42
spec 15 5 879
spec 4345 317 4346
subst 4344 318 127 3731 4347
mp 4340 4341 4348
intro 4349
mp 3215 879 4350
intro 4351
gen 4352
mp 321 3723 4353
intro 4354
dne 4355
intro 4356
gen 4357
gen 4358
gen 4359
gen 4360
mp 557 4338 4361
intro 4362
= 7 127
imp 4364 89
all 4365
imp 4366 89
* 6 364
s 4368
* 4369 1
* 763 17
s 4371
= 4370 4372
imp 4373 89
all 4374
imp 4375 89
imp 4367 4376
all 4377
imp 4378 89
all 4379
imp 204 368
imp 229 4381
all 4382
* 6 512
s 4384
* 4385 1
* 2745 17
s 4387
= 4386 4388
imp 4389 89
all 4390
imp 4391 89
imp 423 4392
all 4393
imp 4394 89
all 4395
imp 4396 89
imp 4383 4397
imp 359 4398
spec 442 17 879
spec 4399 5 4400
mp 493 4401 879
mp 500 4402 879
+ 768 112
= 5 4404
imp 4405 89
all 4406
imp 4407 89
imp 4408 89
imp 3602 4409
imp 4410 89
imp 699 2628
imp 683 4412
all 4413
all 4414
imp 4415 89
imp 4411 4416
imp 4417 89
imp 4418 89
all 4419
imp 4420 89
s 3725
* 427 364
+ 4423 17
* 4422 4424
+ 364 4425
= 4426 462
imp 4427 89
all 4428
imp 4429 89
imp 4430 89
imp 460 4431
imp 4432 89
* 910 112
s 4434
* 909 519
+ 4436 127
* 4435 4437
+ 519 4438
= 4439 521
imp 4440 89
all 4441
imp 4442 89
imp 4443 89
imp 518 4444
imp 4445 89
imp 528 4446
imp 511 4447
all 4448
all 4449
imp 4450 89
imp 4433 4451
imp 4452 89
s 308
* 302 127
+ 4455 5
* 4454 4456
+ 127 4457
spec 4419 4458 879
= 25 427
imp 4460 89
all 4461
imp 4462 89
imp 121 3352
spec 175 5 879
spec 4464 302 4465
= 128 427
imp 4467 89
all 4468
imp 4469 89
= 25 127
imp 4471 89
all 4472
imp 4473 89
= 113 364
imp 4475 89
all 4476
imp 4477 89
imp 2024 121
imp 4478 4479
= 128 17
imp 4481 89
all 4482
imp 4483 89
imp 108 635
imp 4484 4485
all 4486
spec 125 5 879
spec 4487 112 4488
spec 4480 302 4489
mp 4474 4490 879
= 2010 427
imp 4492 89
all 4493
imp 4494 89
= 1691 732
imp 4496 89
all 4497
imp 4498 89
imp 2068 2024
imp 4499 4500
= 1696 17
imp 4502 89
all 4503
imp 4504 89
imp 108 1700
imp 4505 4506
all 4507
spec 125 112 879
spec 4508 1995 4509
spec 4501 302 4510
= 112 1995
imp 3447 2024
spec 110 112 879
spec 4513 1995 4514
= 1 2005
spec 56 112 879
refl 1995
law 4518
subst 4516 1995 112 4517 4519
mp 4512 4515 4520
mp 2009 4511 4521
= 216 283
imp 4523 89
all 4524
imp 4525 89
= 216 561
imp 4527 89
all 4528
imp 4529 89
= 2060 568
imp 4531 89
all 4532
imp 4533 89
imp 2024 4534
imp 4530 4535
= 216 563
imp 4537 89
all 4538
imp 4539 89
= 2094 2331
imp 4541 89
all 4542
imp 4543 89
imp 108 4544
imp 4540 4545
all 4546
spec 2110 168 2111
spec 4547 112 4548
spec 4536 112 4549
spec 220 17 879
mp 4526 4550 4551
mp 963 4552 965
mp 4495 4522 4553
mp 4470 4491 4554
mp 4463 4466 4555
mp 460 879 4556
* 1 4456
+ 4558 127
* 4559 303
+ 4560 5
= 4458 4561
spec 4428 4559 879
s 470
* 4564 4424
+ 364 4565
* 1 4424
+ 4567 364
* 4568 428
+ 4569 17
= 4566 4570
s 3603
* 762 512
+ 4573 5
* 4572 4574
+ 512 4575
* 1 4574
+ 4577 512
* 4578 763
+ 4579 5
= 4576 4580
all 4581
s 3622
* 909 17
+ 4584 5
* 4583 4585
+ 17 4586
* 1 4585
+ 4588 17
* 4589 910
+ 4590 5
= 4587 4591
all 4592
all 4593
spec 455 302 879
spec 4594 127 4595
spec 4582 5 4596
spec 4571 1 4597
mp 4562 4563 4598
intro 4599
mp 4430 4557 4600
intro 4601
mp 4433 879 4602
= 3665 4438
imp 4604 89
all 4605
imp 4606 89
= 690 3137
imp 4608 89
all 4609
imp 4610 89
imp 4611 89
imp 3135 4612
imp 4613 89
* 3131 1
= 4615 5
imp 4616 89
all 4617
imp 4618 89
+ 690 5
= 4620 3137
imp 4621 89
all 4622
imp 4623 89
imp 4624 89
imp 3135 4625
imp 4626 89
imp 4619 4627
imp 4614 4628
+ 4573 112
* 4372 4630
* 561 690
s 4632
= 169 4633
imp 4634 89
all 4635
imp 4636 89
* 1 4633
+ 4638 17
= 804 4639
imp 4640 89
all 4641
imp 4642 89
imp 4643 89
imp 4637 4644
imp 4645 89
* 4633 1
= 4647 5
imp 4648 89
all 4649
imp 4650 89
+ 804 5
= 4652 4639
imp 4653 89
all 4654
imp 4655 89
imp 4656 89
imp 4637 4657
imp 4658 89
imp 4651 4659
imp 4646 4660
all 4661
= 169 2782
imp 4663 89
all 4664
imp 4665 89
+ 2787 17
= 781 4667
imp 4668 89
all 4669
imp 4670 89
imp 4671 89
imp 4666 4672
imp 4673 89
* 2782 1
= 4675 5
imp 4676 89
all 4677
imp 4678 89
+ 781 5
= 4680 4667
imp 4681 89
all 4682
imp 4683 89
imp 4684 89
imp 4666 4685
imp 4686 89
imp 4679 4687
imp 4674 4688
all 4689
all 4690
= 788 462
imp 4692 89
all 4693
imp 4694 89
imp 4695 89
imp 460 4696
imp 4697 89
+ 788 5
= 4699 462
imp 4700 89
all 4701
imp 4702 89
imp 4703 89
imp 460 4704
imp 4705 89
imp 474 4706
imp 4698 4707
all 4708
all 4709
all 4710
spec 488 512 879
spec 4711 364 4712
spec 4691 5 4713
spec 4662 1 4714
spec 4629 4631 4715
mp 528 4716 879
= 3665 4435
imp 4718 89
all 4719
imp 4720 89
* 943 127
s 4722
= 4615 4723
imp 4724 89
all 4725
imp 4726 89
* 4723 5
= 4615 4728
imp 4729 89
all 4730
imp 4731 89
imp 4727 4732
= 4647 17
imp 4734 89
all 4735
imp 4736 89
= 4647 69
imp 4738 89
all 4739
imp 4740 89
imp 4737 4741
all 4742
spec 249 4369 879
spec 4743 4372 4744
spec 4733 4630 4745
= 7 512
imp 4747 89
all 4748
imp 4749 89
* 6 519
s 4751
* 4752 1
= 4753 4723
imp 4754 89
all 4755
imp 4756 89
imp 4750 4757
spec 4758 5 879
mp 511 4759 879
mp 4721 4746 4760
mp 4607 4717 4761
intro 4762
intro 4763
gen 4764
gen 4765
mp 4450 4603 4766
intro 4767
mp 4453 4459 4768
intro 4769
mp 4421 879 4770
intro 4771
gen 4772
mp 4380 4403 4773
intro 4774
dne 4775
intro 4776
intro 4777
intro 4778
gen 4779
gen 4780
gen 4781
gen 4782
mp 552 4363 4783
intro 4784
mp 460 879 879
intro 4786
intro 4787
mp 468 879 4788
intro 4789
dne 4790
mp 460 879 4791
mp 466 879 879
intro 4793
intro 4794
mp 468 879 4795
intro 4796
dne 4797
+ 512 17
= 4799 4404
imp 4800 89
all 4801
imp 4802 89
= 3603 17
imp 4804 89
all 4805
+ 519 112
+ 915 127
= 4807 4808
imp 4809 89
all 4810
imp 4811 89
* 8 763
+ 4813 112
= 4799 4814
spec 4810 8 879
* 18 910
+ 4817 127
= 2674 4818
* 5 763
+ 4820 112
= 1 519
refl 512
law 4823
subst 4822 512 4821 879 4824
* 17 910
+ 4826 127
+ 4827 1
= 4828 4818
= 1 112
* 910 5
= 1 4831
refl 3603
law 4833
subst 4832 3603 17 879 4834
refl 17
law 4836
subst 4830 17 3603 4835 4837
+ 4827 4831
= 4839 1
* 127 364
* 1 4841
* 1 364
* 5 4841
* 5 364
+ 4845 112
+ 4844 4846
+ 5 4847
+ 4843 4848
+ 4842 4849
+ 1 4850
= 1 4818
= 4818 1
+ 4844 4845
+ 5 4854
+ 4843 4855
+ 4842 4856
+ 1 4857
+ 4858 112
* 364 512
* 5 4860
* 5 512
* 17 4860
* 17 512
+ 4863 4864
+ 17 4865
+ 4862 4866
+ 4861 4867
+ 5 4868
+ 4869 127
= 4870 1
+ 4857 112
+ 1 4872
+ 4868 127
+ 5 4874
= 4875 8
= 4874 1
+ 4856 112
+ 4842 4878
+ 4867 127
+ 4861 4880
+ 4861 1
= 4881 4882
= 4880 1
+ 4855 112
+ 4843 4885
+ 4866 127
+ 4862 4887
+ 4862 1
= 4888 4889
= 4887 1
+ 4854 112
+ 5 4892
+ 4865 127
+ 17 4894
= 4895 25
+ 4865 1
+ 4864 1
+ 4863 4898
= 4897 4899
* 512 519
* 112 4901
+ 4902 5
+ 4903 1
+ 4902 8
= 4904 4905
all 4906
spec 23 4844 879
spec 4907 4845 4908
spec 4900 112 4909
refl 4893
law 4911
subst 4896 4892 4847 4910 4912
+ 4866 1
+ 17 4897
= 4914 4915
+ 112 8
= 159 4917
all 4918
spec 23 5 879
spec 4919 4854 4920
spec 4916 112 4921
subst 4891 4893 4848 4913 4922
refl 4886
law 4924
subst 4890 4885 4848 4923 4925
+ 4867 1
+ 4862 4914
= 4927 4928
* 17 519
+ 4930 5
+ 4931 1
+ 4930 8
= 4932 4933
all 4934
spec 23 4843 879
spec 4935 4855 4936
spec 4929 112 4937
subst 4884 4886 4849 4926 4938
refl 4879
law 4940
subst 4883 4878 4849 4939 4941
+ 4868 1
+ 4861 4927
= 4943 4944
* 17 4901
+ 4946 5
+ 4947 1
+ 4946 8
= 4948 4949
all 4950
spec 23 4842 879
spec 4951 4856 4952
spec 4945 112 4953
subst 4877 4879 4850 4942 4954
refl 4873
law 4956
subst 4876 4872 4850 4955 4957
+ 4869 1
+ 5 4943
= 4959 4960
spec 23 1 879
spec 22 4857 4962
spec 4961 112 4963
subst 4871 4873 4851 4958 4964
= 4818 3762
= 4817 1
+ 4841 364
+ 51 4968
* 13 4969
+ 5 17
+ 4860 512
+ 51 4972
* 4971 4973
= 4974 1
+ 4842 4843
+ 1 4976
+ 4977 4855
+ 4861 4862
+ 5 4979
+ 4980 4866
= 4981 1
+ 4976 4855
+ 1 4983
+ 4979 4866
+ 5 4985
= 4986 8
+ 4979 1
+ 4861 4889
= 4988 4989
spec 4951 4843 4952
spec 4990 4855 4991
refl 4984
law 4993
subst 4987 4983 4857 4992 4994
+ 4980 1
+ 5 4988
= 4996 4997
spec 22 4976 4962
spec 4998 4855 4999
subst 4982 4984 4858 4995 5000
* 1 4969
* 5 4969
+ 5002 5003
* 5 4973
* 17 4973
+ 5005 5006
= 5007 1
+ 4977 5003
+ 4980 5006
= 5010 4996
= 5006 1
* 5 51
* 5 4968
+ 5013 5014
* 17 51
* 17 4972
+ 5016 5017
= 5018 1
+ 5 5014
+ 17 5017
= 5021 25
+ 4860 1
* 17 5023
+ 4863 70
= 5024 5025
* 112 8
+ 148 238
= 5027 5028
all 5029
spec 74 5 879
spec 5030 4841 5031
spec 5026 364 5032
refl 5020
law 5034
subst 5022 5014 4854 5033 5035
+ 1 5017
= 5018 5037
spec 53 5 879
refl 5015
law 5040
subst 5038 5013 5 5039 5041
subst 5019 5020 4855 5036 5042
* 17 216
+ 5016 70
= 5044 5045
spec 5030 51 5031
spec 5046 4968 5047
subst 5012 5015 4855 5043 5048
refl 5009
law 5050
subst 5011 5003 4855 5049 5051
+ 1 5006
= 5007 5053
= 5005 1
* 1 4968
+ 52 5056
* 5 4972
+ 5013 5058
= 5059 1
+ 1 5056
+ 5 5058
= 5062 8
* 5 5023
+ 4861 59
= 5064 5065
spec 74 1 879
spec 73 4841 5067
spec 5066 364 5068
refl 5061
law 5070
subst 5063 5056 4976 5069 5071
+ 1 5058
= 5059 5073
spec 53 1 879
refl 5057
law 5076
subst 5074 52 1 5075 5077
subst 5060 5061 4977 5072 5078
* 5 216
+ 5013 59
= 5080 5081
spec 73 51 5067
spec 5082 4968 5083
subst 5055 5057 4977 5079 5084
refl 5004
law 5086
subst 5054 5002 4977 5085 5087
subst 5008 5009 4978 5052 5088
* 4971 1
+ 59 70
= 5090 5091
spec 80 1 879
spec 79 5 5093
spec 5092 4969 5094
subst 4975 5004 4978 5089 5095
subst 4975 4978 4858 5001 5096
* 13 763
* 4971 910
= 5099 5090
= 910 1
+ 4968 51
+ 4972 51
= 5103 1
+ 51 364
+ 4841 5105
+ 4860 216
+ 51 5023
= 5107 5108
+ 4901 8
+ 4901 1
+ 5 5111
= 5110 5112
all 5113
spec 34 4841 879
spec 5114 51 5115
spec 5109 364 5116
+ 364 51
+ 4841 5118
+ 512 51
+ 4860 5120
= 5121 5023
+ 1 512
= 1696 5123
spec 15 364 879
spec 5124 51 5125
refl 5119
law 5127
subst 5122 5118 5105 5126 5128
+ 4972 1
+ 4860 1696
= 5130 5131
+ 4901 5
+ 5133 1
= 5134 5110
all 5135
spec 23 4841 879
spec 5136 364 5137
spec 5132 51 5138
subst 5104 5119 5106 5129 5139
subst 5104 5106 4969 5117 5140
s 4968
= 1 5103
+ 4968 0
s 5144
+ 4972 0
s 5146
= 5147 193
add0 4968
law 5149
refl 5145
law 5151
subst 5148 5144 4968 5150 5152
addS 4968 0
law 5154
subst 5104 5145 5142 5153 5155
refl 5102
law 5157
subst 5143 5102 5142 5156 5158
= 910 193
= 909 1
+ 51 127
* 5162 364
* 5105 512
= 5164 1
+ 364 4841
spec 5124 4841 5125
+ 732 4841
* 51 512
+ 5169 4860
+ 1 4860
= 5170 5171
spec 56 364 879
refl 5168
law 5174
subst 5172 732 364 5173 5175
* 5105 1
* 364 1
+ 55 5178
= 5177 5179
+ 51 5
* 5181 1
+ 55 59
= 5182 5183
all 5184
spec 80 51 879
spec 5185 127 5186
spec 5180 364 5187
subst 5165 5168 5166 5176 5188
subst 5165 5166 4968 5167 5189
* 1 512
= 909 5191
= 563 1
+ 127 51
= 1691 3766
spec 15 127 879
spec 5195 51 5196
= 1 5118
= 5118 1
+ 127 0
s 5200
+ 364 0
s 5202
= 5203 193
add0 127
law 5205
refl 5201
law 5207
subst 5204 5200 127 5206 5208
addS 127 0
law 5210
subst 5199 5201 561 5209 5211
refl 5194
law 5213
subst 5198 5194 561 5212 5214
subst 5193 5194 5162 5197 5215
refl 762
law 5217
subst 5192 561 5162 5216 5218
subst 5161 5163 4968 5190 5219
refl 763
law 5221
subst 5160 762 4968 5220 5222
subst 5101 5142 5102 5159 5223
subst 5101 5102 4969 5141 5224
refl 5098
law 5226
subst 5100 763 4969 5225 5227
= 4817 915
spec 4345 1 4346
refl 4813
law 5231
subst 5229 8 13 5230 5232
subst 4967 5098 4970 5228 5233
subst 4967 4970 4858 5097 5234
refl 4814
law 5236
subst 4966 4813 4858 5235 5237
subst 4853 4859 4851 4965 5238
subst 4852 4814 4851 5239 5237
+ 4848 4977
+ 4864 127
+ 4863 5242
+ 17 5243
+ 5244 4980
= 5245 1
+ 4843 4847
+ 4842 5247
+ 1 5248
+ 5 5249
+ 4862 5243
+ 4861 5251
+ 5 5252
+ 17 5253
= 5254 1
+ 5 5248
+ 1 5256
+ 17 5252
+ 5 5258
= 5259 8
= 5258 1
+ 5 5247
+ 4842 5262
+ 17 5251
+ 4861 5264
= 5265 4882
+ 17 4889
+ 4862 25
= 5267 5268
+ 5 113
= 4917 5270
all 5271
spec 34 5 879
spec 5272 4843 5273
spec 5269 4847 5274
refl 5263
law 5276
subst 5266 5262 4849 5275 5277
+ 17 4882
+ 4861 25
= 5279 5280
spec 5272 4842 5273
spec 5281 5247 5282
subst 5261 5263 4850 5278 5283
refl 5257
law 5285
subst 5260 5256 4850 5284 5286
spec 5272 1 5273
spec 32 5248 5288
subst 5255 5257 4851 5287 5289
+ 4847 4977
+ 5 5291
+ 5243 4980
+ 17 5293
= 5294 25
= 5293 1
+ 4843 4846
+ 4842 5297
+ 1 5298
+ 4844 5299
+ 4862 5242
+ 4861 5301
+ 5 5302
+ 4863 5303
= 5304 1
+ 4844 5298
+ 1 5306
+ 4863 5302
+ 5 5308
= 5309 8
= 5308 1
+ 4844 5297
+ 4842 5312
+ 4863 5301
+ 4861 5314
= 5315 4882
+ 4863 4889
+ 4863 1
+ 4862 5318
= 5317 5319
+ 4902 1
+ 5 5321
= 4905 5322
all 5323
spec 34 4844 879
spec 5324 4843 5325
spec 5320 4846 5326
refl 5313
law 5328
subst 5316 5312 5247 5327 5329
+ 4863 4882
+ 4861 5318
= 5331 5332
spec 5324 4842 5325
spec 5333 5297 5334
subst 5311 5313 5248 5330 5335
refl 5307
law 5337
subst 5310 5306 5248 5336 5338
+ 4863 8
+ 5 5318
= 5340 5341
spec 5324 1 5325
spec 5342 5298 5343
subst 5305 5307 5249 5339 5344
+ 4846 4977
+ 4844 5346
+ 5242 4980
+ 4863 5348
= 5349 5318
= 5348 1
+ 4843 112
+ 4842 5352
+ 1 5353
+ 4845 5354
+ 4862 127
+ 4861 5356
+ 5 5357
+ 4864 5358
= 5359 1
+ 4845 5353
+ 1 5361
+ 4864 5357
+ 5 5363
= 5364 8
= 5363 1
+ 4845 5352
+ 4842 5367
+ 4864 5356
+ 4861 5369
= 5370 4882
+ 4864 4889
+ 4862 4898
= 5372 5373
* 112 519
+ 5375 8
+ 5375 1
+ 5 5377
= 5376 5378
all 5379
spec 34 4845 879
spec 5380 4843 5381
spec 5374 112 5382
refl 5368
law 5384
subst 5371 5367 5297 5383 5385
+ 4864 4882
+ 4861 4898
= 5387 5388
spec 5380 4842 5381
spec 5389 5352 5390
subst 5366 5368 5298 5386 5391
refl 5362
law 5393
subst 5365 5361 5298 5392 5394
+ 4864 8
+ 5 4898
= 5396 5397
spec 5380 1 5381
spec 5398 5353 5399
subst 5360 5362 5299 5395 5400
+ 112 4977
+ 4845 5402
+ 127 4980
+ 4864 5404
= 5405 4898
= 5404 1
+ 112 4976
+ 1 5408
+ 127 4979
+ 5 5410
= 5411 8
= 5410 1
+ 112 4843
+ 4842 5414
+ 127 4862
+ 4861 5416
= 5417 4882
= 128 3762
spec 15 112 879
spec 5419 4843 5420
refl 5415
law 5422
subst 5418 5414 5352 5421 5423
+ 127 4882
+ 4861 128
= 5425 5426
+ 364 8
+ 5 1691
= 5428 5429
all 5430
spec 34 112 879
spec 5431 4842 5432
spec 5427 4843 5433
subst 5413 5415 5353 5424 5434
refl 5409
law 5436
subst 5412 5408 5353 5435 5437
+ 127 8
+ 5 128
= 5439 5440
spec 5431 1 5432
spec 5441 4976 5442
subst 5407 5409 5354 5438 5443
refl 5403
law 5445
subst 5406 5402 5354 5444 5446
+ 5242 1
+ 4864 128
= 5448 5449
+ 5375 5
+ 5451 1
= 5452 5376
all 5453
spec 23 4845 879
spec 5454 112 5455
spec 5450 4977 5456
subst 5351 5403 5355 5447 5457
subst 5351 5355 5299 5401 5458
refl 5347
law 5460
subst 5350 5346 5299 5459 5461
+ 5243 1
+ 4863 5448
= 5463 5464
spec 4907 4846 4908
spec 5465 4977 5466
subst 5296 5347 5300 5462 5467
subst 5296 5300 5249 5345 5468
refl 5292
law 5470
subst 5295 5291 5249 5469 5471
+ 5244 1
+ 17 5463
= 5473 5474
spec 4919 4847 4920
spec 5475 4977 5476
subst 5246 5292 5250 5472 5477
subst 5246 5250 4851 5290 5478
+ 4848 3603
+ 5244 4831
= 5481 5473
= 4831 1
* 4969 1
* 4973 5
= 5485 1
* 4968 1
+ 55 5487
* 51 5
* 4972 5
+ 5489 5490
= 5491 1
+ 1 5487
+ 5 5490
= 5494 8
= 5490 1
* 4841 1
+ 5497 5178
* 4860 5
* 512 5
+ 5499 5500
= 5501 1
+ 4842 5178
+ 4861 5500
= 5504 4882
* 512 1
= 5506 5191
spec 66 364 879
spec 5507 1 5508
refl 5503
law 5510
subst 5505 5178 4843 5509 5511
+ 1 5500
= 5501 5513
= 5499 1
* 127 4843
* 364 4862
= 5517 1
* 1 127
* 5519 364
* 4845 1
* 5 5178
= 5521 5522
spec 86 1 879
spec 85 127 5524
spec 5523 364 5525
* 127 1
* 5527 364
* 364 5
* 5529 512
= 5530 5191
= 5178 4843
spec 66 127 879
spec 5532 1 5533
refl 5528
law 5535
subst 5531 5527 5519 5534 5536
= 1 5530
* 5529 1
* 364 59
= 5539 5540
* 5500 1
* 512 59
= 5542 5543
all 5544
spec 86 127 879
spec 5545 1 5546
spec 5541 364 5547
subst 5538 5528 5516 5548 5536
subst 5518 5528 5520 5537 5549
subst 5518 5520 4842 5526 5550
* 127 5178
* 364 5500
= 5553 5178
refl 5552
law 5555
subst 5554 5178 4843 5509 5556
* 4860 1
* 364 5506
= 5558 5559
spec 5545 364 5546
spec 5560 1 5561
subst 5515 5552 5516 5557 5562
subst 5515 5516 4842 5551 5563
refl 5498
law 5565
subst 5514 5497 4842 5564 5566
subst 5502 5503 4976 5512 5567
* 4972 1
+ 5558 5506
= 5569 5570
* 5133 1
* 4901 1
+ 5573 59
= 5572 5574
all 5575
spec 80 4841 879
spec 5576 364 5577
spec 5571 1 5578
subst 5496 5498 4976 5568 5579
refl 5493
law 5581
subst 5495 5487 4976 5580 5582
+ 1 5490
= 5491 5584
spec 56 1 879
refl 5488
law 5587
subst 5585 55 1 5586 5588
subst 5492 5493 4977 5583 5589
* 4973 1
+ 55 5569
= 5591 5592
spec 5185 4968 5186
spec 5593 1 5594
subst 5486 5488 4977 5590 5595
= 4831 64
subst 5597 763 4969 5225 4834
subst 5483 5484 4977 5596 5598
refl 5480
law 5600
subst 5482 3603 4977 5599 5601
+ 1 4831
= 4839 5603
= 4827 1
= 4827 3762
= 4826 1
= 4826 70
refl 4820
law 5609
subst 5608 763 4969 5225 5610
subst 5607 5003 4855 5049 5611
refl 4821
law 5613
subst 5606 4820 4855 5612 5614
subst 5605 4885 4848 4923 5615
+ 4821 3603
refl 5617
law 5618
subst 5604 4821 4848 5616 5619
subst 4840 5480 5241 5602 5620
subst 4840 5241 4851 5479 5621
subst 4840 4851 4814 5240 5622
subst 4829 3603 17 4838 5623
subst 4819 4821 512 4825 5624
mp 4815 4816 5625
intro 5626
mp 4812 879 5627
intro 5628
gen 5629
mp 4806 879 5630
intro 5631
dne 5632
mp 4803 879 5633
intro 5634
gen 5635
mp 465 4798 5636
intro 5637
dne 5638
mp 479 4792 5639
intro 5640
intro 5641
intro 5642
gen 5643
gen 5644
gen 5645
gen 5646
gen 5647
mp 489 4785 5648
intro 5649
* 127 112
+ 5651 17
* 666 5652
+ 112 5653
= 5654 1
* 5 112
* 1 5656
* 17 112
* 1 5658
* 112 112
* 17 5660
* 1 5661
+ 17 5658
+ 5 5663
+ 5662 5664
+ 5659 5665
+ 5657 5666
+ 64 5667
* 5 5652
+ 5669 112
* 5670 561
+ 5671 17
= 1 5672
= 5672 1
+ 5662 5663
+ 5659 5675
+ 5657 5676
+ 64 5677
+ 5678 5
* 5 17
* 17 127
* 5 5681
* 112 127
* 5 5683
* 127 127
* 112 5685
* 5 5686
+ 112 5683
+ 5687 5688
+ 5684 5689
+ 5682 5690
+ 5680 5691
+ 5692 17
= 5693 1
+ 5677 5
+ 64 5695
+ 5691 17
+ 5680 5697
+ 5680 1
= 5698 5699
= 5697 1
+ 5676 5
+ 5657 5702
+ 5690 17
+ 5682 5704
+ 5682 1
= 5705 5706
= 5704 1
+ 5675 5
+ 5659 5709
+ 5689 17
+ 5684 5711
+ 5684 1
= 5712 5713
= 5711 1
+ 5663 5
+ 5662 5716
+ 5688 17
+ 5687 5718
+ 5687 1
= 5719 5720
= 5718 1
+ 5 5658
+ 17 5723
+ 112 25
+ 17 113
= 5725 5726
all 5441
spec 34 17 879
spec 5728 5 5729
spec 5727 5658 5730
+ 5658 5
+ 17 5732
+ 5683 17
+ 112 5734
= 5735 113
+ 5683 1
+ 1 5683
= 5737 5738
spec 15 5658 879
spec 5739 5 5740
refl 5733
law 5742
subst 5736 5732 5723 5741 5743
+ 5688 1
+ 112 5737
= 5745 5746
+ 2465 1
= 5748 5439
all 5749
spec 23 17 879
spec 5750 5658 5751
spec 5747 5 5752
subst 5722 5733 5724 5744 5753
subst 5722 5724 5664 5731 5754
refl 5717
law 5756
subst 5721 5716 5664 5755 5757
+ 5689 1
+ 5687 5745
= 5759 5760
* 364 364
* 127 5762
* 17 5763
+ 5764 5
+ 5765 1
+ 5764 8
= 5766 5767
all 5768
spec 23 5662 879
spec 5769 5663 5770
spec 5761 5 5771
subst 5715 5717 5665 5758 5772
refl 5710
law 5774
subst 5714 5709 5665 5773 5775
+ 5690 1
+ 5684 5759
= 5777 5778
* 17 4841
+ 5780 5
+ 5781 1
+ 5780 8
= 5782 5783
all 5784
spec 23 5659 879
spec 5785 5675 5786
spec 5779 5 5787
subst 5708 5710 5666 5776 5788
refl 5703
law 5790
subst 5707 5702 5666 5789 5791
+ 5691 1
+ 5682 5777
= 5793 5794
* 112 364
* 17 5796
+ 5797 5
+ 5798 1
+ 5797 8
= 5799 5800
all 5801
spec 23 5657 879
spec 5802 5676 5803
spec 5795 5 5804
subst 5701 5703 5667 5792 5805
refl 5696
law 5807
subst 5700 5695 5667 5806 5808
+ 5692 1
+ 5680 5793
= 5810 5811
+ 5732 1
+ 5658 8
= 5813 5814
all 5815
spec 23 64 879
spec 5816 5677 5817
spec 5812 5 5818
subst 5694 5696 5668 5809 5819
= 5672 42
= 5671 1
+ 5659 17
+ 64 5823
+ 51 112
* 5824 5825
+ 5684 112
+ 5680 5827
* 5828 5162
= 5829 1
+ 64 5657
+ 5831 5676
+ 5680 5682
+ 5833 1
+ 5680 5706
= 5834 5835
spec 5816 5657 5817
spec 5836 5676 5837
* 64 5825
* 5823 5825
+ 5839 5840
* 5680 5162
* 5827 5162
+ 5842 5843
= 5844 1
+ 5831 5840
+ 5833 5843
= 5847 5834
= 5843 1
+ 5659 5662
+ 5850 5663
+ 5684 5687
+ 5852 1
+ 5684 5720
= 5853 5854
spec 5785 5662 5786
spec 5855 5663 5856
* 5659 5825
* 17 5825
+ 5858 5859
* 5684 5162
* 112 5162
+ 5861 5862
= 5863 1
+ 5850 5859
+ 5852 5862
= 5866 5853
= 5862 1
+ 5016 5658
* 112 51
+ 5870 5683
= 5871 5738
spec 53 17 879
refl 5869
law 5874
subst 5872 5016 17 5873 5875
* 112 216
+ 5870 238
= 5877 5878
* 127 8
* 127 5
+ 5881 5527
= 5880 5882
all 5883
spec 74 17 879
spec 5884 51 5885
spec 5879 112 5886
subst 5868 5869 5663 5876 5887
refl 5865
law 5889
subst 5867 5859 5663 5888 5890
+ 1 5862
= 5863 5892
= 5861 1
* 5659 51
* 5659 112
+ 5895 5896
* 5684 51
* 5684 127
+ 5898 5899
= 5900 1
+ 5659 5896
+ 5684 5899
= 5903 5713
= 5899 1
* 5658 112
* 1 5906
* 5683 127
* 5 5908
= 5909 59
* 5683 1
* 112 5527
= 5911 5912
* 5881 1
* 127 59
= 5914 5915
all 5916
spec 86 17 879
spec 5917 112 5918
spec 5913 112 5919
refl 5907
law 5921
subst 5910 5906 5661 5920 5922
* 5684 1
* 5 5911
= 5924 5925
spec 85 5658 5524
spec 5926 112 5927
subst 5905 5907 5662 5923 5928
refl 5902
law 5930
subst 5904 5896 5662 5929 5931
+ 1 5899
= 5900 5933
spec 53 5659 879
refl 5897
law 5936
subst 5934 5895 5659 5935 5937
subst 5901 5902 5850 5932 5938
* 5684 216
+ 5898 5924
= 5940 5941
* 5780 8
* 5780 5
* 5780 1
+ 5944 5945
= 5943 5946
all 5947
spec 74 5659 879
spec 5948 51 5949
spec 5942 112 5950
subst 5894 5897 5850 5939 5951
refl 5860
law 5953
subst 5893 5858 5850 5952 5954
subst 5864 5865 5851 5891 5955
* 5827 1
+ 5924 238
= 5957 5958
* 5781 1
+ 5945 59
= 5960 5961
all 5962
spec 80 5659 879
spec 5963 17 5964
spec 5959 5825 5965
subst 5849 5860 5851 5956 5966
subst 5849 5851 5676 5857 5967
refl 5846
law 5969
subst 5848 5840 5676 5968 5970
+ 1 5843
= 5844 5972
= 5842 1
* 64 51
* 64 112
+ 5975 5976
* 5680 51
* 5680 127
+ 5978 5979
= 5980 1
+ 64 5976
+ 5680 5979
= 5983 5699
* 5680 1
* 5 70
= 5985 5986
spec 85 5 5524
spec 5987 112 5988
refl 5982
law 5990
subst 5984 5976 5657 5989 5991
+ 1 5979
= 5980 5993
spec 53 64 879
refl 5977
law 5996
subst 5994 5975 64 5995 5997
subst 5981 5982 5831 5992 5998
* 5680 216
+ 5978 5985
= 6000 6001
* 5658 8
* 5658 5
* 5658 1
+ 6004 6005
= 6003 6006
all 6007
spec 74 64 879
spec 6008 51 6009
spec 6002 112 6010
subst 5974 5977 5831 5999 6011
refl 5841
law 6013
subst 5973 5839 5831 6012 6014
subst 5845 5846 5832 5971 6015
* 5828 1
+ 5985 5957
= 6017 6018
* 5732 1
+ 6005 59
= 6020 6021
all 6022
spec 80 64 879
spec 6023 5823 6024
spec 6019 5825 6025
subst 5830 5841 5832 6016 6026
subst 5830 5832 5678 5838 6027
* 5824 283
* 5828 561
= 6030 6017
= 561 1
+ 112 51
spec 5419 51 5420
= 1 5194
= 5194 1
+ 112 0
s 6037
= 5201 193
add0 112
law 6040
refl 6038
law 6042
subst 6039 6037 112 6041 6043
addS 112 0
law 6045
subst 6036 6038 283 6044 6046
refl 6033
law 6048
subst 6035 6033 283 6047 6049
subst 6032 6033 5825 6034 6050
refl 6029
law 6052
subst 6031 283 5825 6051 6053
* 1 561
= 5671 6055
= 5670 1
+ 64 5659
+ 6058 17
+ 5680 5684
+ 6060 1
+ 5680 5713
= 6061 6062
spec 5816 5659 5817
spec 6063 17 6064
= 5670 2674
= 5669 1
* 1 5723
* 5 25
+ 5680 59
= 6069 6070
spec 73 5 5067
spec 6071 5658 6072
= 5669 59
= 5652 1
= 5652 42
= 5527 5519
spec 66 112 879
spec 6077 17 6078
refl 445
law 6080
subst 6076 348 5658 6079 6081
subst 6075 5732 5723 5741 6082
refl 448
law 6084
subst 6074 445 5723 6083 6085
subst 6067 6068 6058 6073 6086
refl 449
law 6088
subst 6066 448 6058 6087 6089
subst 6057 6059 5824 6065 6090
refl 450
law 6092
subst 6056 449 5824 6091 6093
subst 5822 6029 5826 6054 6094
subst 5822 5826 5678 6028 6095
refl 451
law 6097
subst 5821 450 5678 6096 6098
subst 5674 5679 5668 5820 6099
subst 5673 451 5668 6100 6098
+ 5662 5723
+ 5659 6102
+ 5657 6103
+ 64 6104
+ 17 6105
+ 17 5683
+ 5687 6107
+ 5684 6108
+ 5682 6109
+ 5680 6110
+ 112 6111
= 6112 1
+ 17 6104
+ 64 6114
+ 112 6110
+ 5680 6116
= 6117 5699
= 6116 1
+ 17 6103
+ 5657 6120
+ 112 6109
+ 5682 6122
= 6123 5706
= 6122 1
+ 17 6102
+ 5659 6126
+ 112 6108
+ 5684 6128
= 6129 5713
= 6128 1
+ 5662 5724
+ 112 6107
+ 5687 6133
= 6134 5720
refl 6132
law 6136
subst 6135 5724 5664 5731 6137
+ 112 5720
+ 5687 113
= 6139 6140
spec 5728 5662 5729
spec 6141 5723 6142
subst 6131 6132 5665 6138 6143
refl 6127
law 6145
subst 6130 6126 5665 6144 6146
+ 112 5713
+ 5684 113
= 6148 6149
spec 5728 5659 5729
spec 6150 6102 6151
subst 6125 6127 5666 6147 6152
refl 6121
law 6154
subst 6124 6120 5666 6153 6155
+ 112 5706
+ 5682 113
= 6157 6158
spec 5728 5657 5729
spec 6159 6103 6160
subst 6119 6121 5667 6156 6161
refl 6115
law 6163
subst 6118 6114 5667 6162 6164
+ 112 5699
+ 5680 113
= 6166 6167
spec 5728 64 5729
spec 6168 6104 6169
subst 6113 6115 5668 6165 6170
= 5654 113
= 5653 1
* 1 112
+ 1 6174
+ 51 6175
* 6176 5723
* 5 127
+ 5 6178
+ 51 6179
* 6180 6107
= 6181 1
+ 5657 5850
+ 64 6183
+ 5723 6184
+ 5682 5852
+ 5680 6186
+ 6107 6187
= 6188 1
+ 5662 5658
+ 5659 6190
+ 5657 6191
+ 64 6192
+ 5 6193
+ 5687 5683
+ 5684 6195
+ 5682 6196
+ 5680 6197
+ 17 6198
= 6199 1
+ 5 6192
+ 64 6201
+ 17 6197
+ 5680 6203
= 6204 5699
= 6203 1
+ 5 6191
+ 5657 6207
+ 17 6196
+ 5682 6209
= 6210 5706
= 6209 1
+ 5 6190
+ 5659 6213
+ 17 6195
+ 5684 6215
= 6216 5713
+ 17 5720
+ 5687 25
= 6218 6219
spec 5272 5662 5273
spec 6220 5658 6221
refl 6214
law 6223
subst 6217 6213 6102 6222 6224
+ 17 5713
+ 5684 25
= 6226 6227
spec 5272 5659 5273
spec 6228 6190 6229
subst 6212 6214 6103 6225 6230
refl 6208
law 6232
subst 6211 6207 6103 6231 6233
+ 17 5706
+ 5682 25
= 6235 6236
spec 5272 5657 5273
spec 6237 6191 6238
subst 6206 6208 6104 6234 6239
refl 6202
law 6241
subst 6205 6201 6104 6240 6242
+ 17 5699
+ 5680 25
= 6244 6245
spec 5272 64 5273
spec 6246 6192 6247
subst 6200 6202 6105 6243 6248
+ 5658 6184
+ 5 6250
+ 5683 6187
+ 17 6252
= 6253 25
= 6252 1
+ 5658 6183
+ 64 6256
+ 5683 6186
+ 5680 6258
= 6259 5699
= 6258 1
+ 5658 5850
+ 5657 6262
+ 5683 5852
+ 5682 6264
= 6265 5706
= 6264 1
+ 5658 5662
+ 5659 6268
+ 5683 5687
+ 5684 6270
= 6271 5713
spec 5739 5662 5740
refl 6269
law 6274
subst 6272 6268 6190 6273 6275
+ 5683 5713
+ 5684 5737
= 6277 6278
+ 4841 8
+ 4841 1
+ 5 6281
= 6280 6282
all 6283
spec 34 5658 879
spec 6284 5659 6285
spec 6279 5662 6286
subst 6267 6269 6191 6276 6287
refl 6263
law 6289
subst 6266 6262 6191 6288 6290
+ 5683 5706
+ 5682 5737
= 6292 6293
spec 6284 5657 6285
spec 6294 5850 6295
subst 6261 6263 6192 6291 6296
refl 6257
law 6298
subst 6260 6256 6192 6297 6299
+ 5683 5699
+ 5680 5737
= 6301 6302
spec 6284 64 6285
spec 6303 6183 6304
subst 6255 6257 6193 6300 6305
refl 6251
law 6307
subst 6254 6250 6193 6306 6308
+ 6107 1
+ 17 5737
= 6310 6311
spec 4919 5658 4920
spec 6312 6184 6313
subst 6189 6251 6194 6309 6314
subst 6189 6194 6105 6249 6315
* 51 5723
* 6175 5723
+ 6317 6318
* 51 6107
* 6179 6107
+ 6320 6321
= 6322 1
+ 5723 6318
+ 6107 6321
= 6325 6310
= 6321 1
+ 5657 5662
+ 6058 6328
+ 5682 5687
+ 6060 6330
= 6331 1
+ 5659 6328
+ 64 6333
+ 5684 6330
+ 5680 6335
= 6336 5699
+ 5684 5706
+ 5682 5713
= 6338 6339
+ 5780 1
+ 5 6341
= 5783 6342
all 6343
spec 34 5659 879
spec 6344 5657 6345
spec 6340 5662 6346
refl 6334
law 6348
subst 6337 6333 6183 6347 6349
spec 6063 6328 6064
subst 6332 6334 6184 6350 6351
* 6174 5723
+ 6068 6353
* 5 6107
* 6178 6107
+ 6355 6356
= 6357 1
+ 6058 6353
+ 6060 6356
= 6360 6061
= 6356 1
* 6174 5
* 6174 5658
+ 6363 6364
* 6178 17
* 6178 5683
+ 6366 6367
= 6368 1
+ 5657 6364
+ 5682 6367
= 6371 5706
= 6367 1
* 112 5658
* 1 6374
* 127 5683
* 5 6376
= 6377 59
= 6376 1
* 348 112
* 5651 127
= 6381 5519
refl 6380
law 6383
subst 6382 348 5658 6079 6384
= 1 6381
* 5651 1
* 127 238
= 6387 6388
all 5541
spec 86 112 879
spec 6390 17 6391
spec 6389 112 6392
subst 6386 6380 6374 6393 6384
subst 6379 6380 5906 6385 6394
subst 6379 5906 5661 5920 6395
refl 6375
law 6397
subst 6378 6374 5661 6396 6398
* 6178 1
* 5 5527
= 6400 6401
spec 85 112 5524
spec 6402 5658 6403
subst 6373 6375 5662 6399 6404
refl 6370
law 6406
subst 6372 6364 5662 6405 6407
+ 1 6367
= 6368 6409
= 6366 1
* 1 148
* 5 146
= 6413 59
spec 6077 5 6078
refl 6412
law 6416
subst 6414 148 5656 6415 6417
spec 6402 5 6403
subst 6411 6412 5657 6418 6419
refl 6365
law 6421
subst 6410 6363 5657 6420 6422
subst 6369 6370 6328 6408 6423
* 6178 25
+ 6366 6400
= 6425 6426
* 17 364
* 6428 8
* 6428 5
* 6428 1
+ 6430 6431
= 6429 6432
all 6433
spec 74 6174 879
spec 6434 5 6435
spec 6427 5658 6436
subst 6362 6365 6328 6424 6437
refl 6359
law 6439
subst 6361 6353 6328 6438 6440
+ 1 6356
= 6357 6442
refl 6354
law 6444
subst 6443 6068 6058 6073 6445
subst 6358 6359 6329 6441 6446
* 6179 1
+ 59 6400
= 6448 6449
spec 79 6174 5093
spec 6450 5723 6451
subst 6327 6354 6329 6447 6452
subst 6327 6329 6184 6352 6453
refl 6324
law 6455
subst 6326 6318 6184 6454 6456
+ 1 6321
= 6322 6458
= 6320 1
* 51 5658
+ 5489 6461
* 51 5683
+ 2028 6463
= 6464 1
+ 5 6461
+ 17 6463
= 6467 25
spec 56 5658 879
refl 6466
law 6470
subst 6468 6461 5658 6469 6471
+ 1 6463
= 6464 6473
spec 56 5 879
refl 6462
law 6476
subst 6474 5489 5 6475 6477
subst 6465 6466 5723 6472 6478
* 51 25
+ 2028 55
= 6480 6481
* 51 8
+ 5489 55
= 6483 6484
all 6485
spec 74 51 879
spec 6486 5 6487
spec 6482 5658 6488
subst 6460 6462 5723 6479 6489
refl 6319
law 6491
subst 6459 6317 5723 6490 6492
subst 6323 6324 6185 6457 6493
* 6180 1
+ 55 6448
= 6495 6496
spec 5185 6175 5186
spec 6497 5723 6498
subst 6182 6319 6185 6494 6499
subst 6182 6185 6105 6316 6500
* 6176 445
* 6180 5652
= 6503 6495
refl 6502
law 6505
subst 6504 445 5723 6083 6506
* 1 5652
= 5653 6508
= 666 1
+ 6175 51
+ 6179 51
= 6512 1
+ 51 6174
+ 1 6514
+ 5 216
+ 51 8
= 6516 6517
spec 34 1 879
spec 33 51 6519
spec 6518 6174 6520
+ 6174 51
+ 1 6522
+ 6178 51
+ 5 6524
= 6525 8
+ 6178 1
+ 1 6178
= 6527 6528
spec 15 6174 879
spec 6529 51 6530
refl 6523
law 6532
subst 6526 6522 6514 6531 6533
+ 6179 1
+ 5 6527
= 6535 6536
spec 22 6174 4962
spec 6537 51 6538
subst 6513 6523 6515 6534 6539
subst 6513 6515 6176 6521 6540
s 6175
= 1 6512
+ 6175 0
s 6544
+ 6179 0
s 6546
= 6547 193
add0 6175
law 6549
refl 6545
law 6551
subst 6548 6544 6175 6550 6552
addS 6175 0
law 6554
subst 6513 6545 6542 6553 6555
refl 6511
law 6557
subst 6543 6511 6542 6556 6558
= 666 193
= 568 1
* 5825 1
* 5162 5
= 6563 1
+ 55 238
+ 5489 5881
= 6566 1
+ 1 238
+ 5 5881
= 6569 8
spec 6077 1 6078
refl 6568
law 6572
subst 6570 238 6174 6571 6573
+ 1 5881
= 6566 6575
refl 6565
law 6577
subst 6576 55 1 5586 6578
subst 6567 6568 6175 6574 6579
* 5162 1
+ 55 5527
= 6581 6582
spec 5185 112 5186
spec 6583 1 6584
subst 6564 6565 6175 6580 6585
= 568 64
refl 288
law 6588
subst 6587 283 5825 6051 6589
subst 6561 6562 6175 6586 6590
refl 444
law 6592
subst 6560 288 6175 6591 6593
subst 6510 6542 6511 6559 6594
subst 6510 6511 6176 6541 6595
refl 446
law 6597
subst 6509 444 6176 6596 6598
subst 6173 6502 6177 6507 6599
subst 6173 6177 6105 6501 6600
refl 447
law 6602
subst 6172 446 6105 6601 6603
subst 5655 6106 5668 6171 6604
subst 5655 5668 451 6101 6605
gen 6606
gen 6607
gen 6608
gen 6609
mp 456 5650 6610
intro 6611
imp 423 4376
all 6613
imp 6614 89
all 6615
imp 6616 89
imp 204 6617
all 6618
spec 6618 1 879
mp 92 6620 1993
intro 6621
imp 287 4376
all 6623
imp 6624 89
all 6625
imp 6626 89
imp 379 6627
imp 6618 6628
all 6629
= 7 0
imp 6631 89
all 6632
imp 6633 89
imp 6634 434
all 6635
imp 6636 89
all 6637
imp 6638 89
imp 97 6639
ind 6618
* 6 112
s 6642
* 6643 1
* 303 0
s 6645
= 6644 6646
imp 6647 89
all 6648
imp 6649 89
imp 6634 6650
all 6651
spec 6637 0 879
spec 181 1 879
imp 97 186
imp 2928 6655
= 665 17
imp 6657 89
all 6658
imp 6659 89
imp 108 2968
imp 6660 6661
all 6662
spec 125 193 879
spec 6663 0 6664
spec 6656 1 6665
mp 6634 6666 879
spec 97 1 879
mp 97 6667 6668
mp 180 6654 6669
intro 6670
dne 6671
intro 6672
gen 6673
mp 6652 6653 6674
intro 6675
intro 6676
mp 6640 6641 6677
spec 3562 5 3563
mp 102 6679 3565
mp 379 6680 879
mp 204 879 6681
= 7 561
imp 6683 89
all 6684
imp 6685 89
* 910 17
s 6687
= 4386 6688
imp 6689 89
all 6690
imp 6691 89
imp 6686 6692
all 6693
imp 6694 89
all 6695
imp 6696 89
* 384 5
= 6698 4572
imp 6699 89
all 6700
imp 6701 89
imp 6702 89
all 6703
= 169 112
imp 6705 89
all 6706
imp 6707 89
* 514 5
= 6709 4583
imp 6710 89
all 6711
imp 6712 89
imp 6713 89
all 6714
imp 6715 89
imp 4367 6716
imp 963 6717
imp 3079 6718
imp 3072 6719
imp 2560 3126
imp 229 6721
all 6722
* 685 5
s 4615
= 6724 6725
imp 6726 89
all 6727
imp 6728 89
imp 6729 89
all 6730
imp 6731 89
imp 379 6732
imp 3215 6733
imp 6723 6734
imp 3122 6735
all 6736
= 216 519
imp 6738 89
all 6739
imp 6740 89
= 59 690
imp 6742 89
all 6743
imp 6744 89
imp 363 6745
imp 229 6746
all 6747
* 2351 5
* 799 1
s 6750
= 6749 6751
imp 6752 89
all 6753
imp 6754 89
imp 6755 89
all 6756
imp 6757 89
imp 379 6758
imp 375 6759
imp 6748 6760
imp 6741 6761
all 6762
all 6763
spec 400 112 879
spec 6764 17 6765
spec 6737 17 6766
spec 6720 5 6767
mp 359 6768 879
mp 371 6769 879
spec 92 17 879
mp 1979 6770 6771
mp 6708 6772 879
= 7 563
imp 6774 89
all 6775
imp 6776 89
* 943 17
s 6778
= 4753 6779
imp 6780 89
all 6781
imp 6782 89
imp 6777 6783
all 6784
imp 6785 89
all 6786
imp 6787 89
= 7 926
imp 6789 89
all 6790
imp 6791 89
* 3363 1
* 3394 17
s 6794
= 6793 6795
imp 6796 89
all 6797
imp 6798 89
imp 6792 6799
all 6800
imp 6801 89
all 6802
imp 6803 89
* 127 6779
+ 6805 17
* 943 6806
s 6807
= 4753 6808
imp 6809 89
all 6810
imp 6811 89
imp 6777 6812
all 6813
* 17 4572
+ 6815 1
spec 6802 6816 879
* 2351 1
= 6818 5
imp 6819 89
all 6820
imp 6821 89
s 4831
* 4435 6823
* 112 6823
+ 6825 5
* 910 6826
s 6827
= 1 6808
* 943 1
s 6830
* 127 6831
+ 6832 1
* 943 6833
s 6834
* 4723 6831
= 6835 6836
* 3394 1
s 6838
* 5 6839
+ 6840 1
* 3394 6841
s 6842
* 3394 5
s 6844
* 6845 6839
= 6843 6846
all 6847
spec 411 910 879
spec 6848 112 6849
spec 6837 5 6850
refl 6828
law 6852
subst 6829 6828 6824 6851 6853
= 1 127
imp 6855 89
* 4723 6779
= 4753 6857
imp 6858 89
all 6859
imp 6860 89
* 3394 364
s 6862
= 6818 6863
imp 6864 89
all 6865
imp 6866 89
* 6863 5
= 6818 6868
imp 6869 89
all 6870
imp 6871 89
imp 6867 6872
= 4675 17
imp 6874 89
all 6875
imp 6876 89
= 4675 69
imp 6878 89
all 6879
imp 6880 89
imp 6877 6881
all 6882
* 193 512
s 6884
spec 249 6885 879
spec 6883 4435 6886
spec 6873 6823 6887
= 6793 6863
imp 6889 89
all 6890
imp 6891 89
imp 4750 6892
spec 6893 1 879
spec 209 127 4319
spec 252 1 879
spec 251 127 6896
mp 6777 6897 879
mp 887 6895 6898
mp 6856 6899 879
mp 975 6894 6900
mp 4757 6888 6901
mp 6861 879 6902
intro 6903
* 3394 112
s 6905
* 6863 6906
= 6793 6907
imp 6908 89
all 6909
imp 6910 89
subst 3782 1 127 879 3906
* 926 690
s 6913
* 6914 1
= 6915 5
imp 6916 89
all 6917
imp 6918 89
* 6823 4435
= 1 6857
* 4723 1
* 1 4723
= 6922 6923
spec 66 4435 879
spec 6924 6823 6925
refl 6824
law 6927
subst 6921 6824 6920 6926 6928
* 563 519
s 6930
* 6931 1
= 6932 6779
imp 6933 89
all 6934
imp 6935 89
= 6915 6906
imp 6937 89
all 6938
imp 6939 89
* 6906 5
= 6915 6941
imp 6942 89
all 6943
imp 6944 89
imp 6940 6945
* 1477 804
s 6947
* 6948 1
= 6949 17
imp 6950 89
all 6951
imp 6952 89
= 6949 69
imp 6954 89
all 6955
imp 6956 89
imp 6953 6957
all 6958
* 561 512
s 6960
spec 249 6961 879
spec 6959 6823 6962
spec 6946 4435 6963
* 6961 17
= 6965 6823
spec 6934 17 879
mp 6966 6967 879
intro 6968
mp 6936 6964 6969
subst 6919 6920 6824 6929 6970
subst 6911 127 1 6912 6971
mp 6861 879 6972
intro 6973
mp 6856 6904 6974
intro 6975
dne 6976
subst 6822 6824 6828 6854 6977
intro 6978
gen 6979
mp 6814 6817 6980
intro 6981
mp 6804 879 6982
intro 6983
gen 6984
mp 6701 879 6985
intro 6986
dne 6987
mp 6788 879 6988
intro 6989
gen 6990
mp 6704 6773 6991
intro 6992
dne 6993
mp 6697 879 6994
intro 6995
gen 6996
mp 6616 6682 6997
intro 6998
dne 6999
intro 7000
intro 7001
gen 7002
mp 6630 6678 7003
mp 6619 6622 7004
intro 7005
intro 7006
gen 7007
gen 7008
mp 443 6612 7009
intro 7010
s 148
* 17 7012
+ 7013 5
* 112 7014
s 7015
= 7016 1
* 17 17
* 5 7018
* 1 7019
* 1 17
+ 7021 5680
+ 7020 7022
+ 51 7023
s 348
* 7025 7012
= 1 7026
= 7026 1
+ 51 5680
+ 51 7021
* 7029 7030
+ 51 5658
+ 51 5656
* 7032 7033
= 7034 1
+ 7020 5680
+ 7030 7036
* 5 5661
+ 7038 5658
+ 7033 7039
= 7040 1
+ 7021 7036
+ 51 7042
+ 5656 7039
+ 51 7044
= 7045 216
+ 7038 1
+ 5656 7047
+ 5656 1
+ 7038 7049
= 7048 7050
+ 5681 8
+ 5681 1
+ 5 7053
= 7052 7054
all 7055
spec 34 7021 879
spec 7056 7020 7057
spec 7051 5680 7058
refl 7043
law 7060
subst 7046 7042 7023 7059 7061
+ 7033 1
+ 51 7049
= 7063 7064
+ 5181 1
= 7066 6517
all 7067
spec 23 51 879
spec 7068 7021 7069
spec 7065 7036 7070
subst 7041 7043 7024 7062 7071
* 51 7030
* 5680 7030
+ 7073 7074
* 51 7033
* 5658 7033
+ 7076 7077
= 7078 1
+ 7030 7074
+ 7033 7077
= 7081 7063
= 7077 1
+ 5680 7020
+ 5658 1
+ 1 5658
= 7085 7086
spec 15 5680 879
spec 7087 7020 7088
* 5680 7021
+ 5978 7090
* 5658 51
* 5658 5656
+ 7092 7093
= 7094 1
+ 5680 7090
+ 5658 7093
= 7097 7085
= 7093 1
* 1 7018
* 5 7100
* 5 5660
* 17 7102
= 7103 1
* 64 7018
spec 5987 7018 5988
* 59 7018
* 69 5660
* 1 5660
= 7108 7109
= 70 7021
spec 66 5 879
spec 7111 1 7112
refl 7107
law 7114
subst 7110 59 64 7113 7115
= 1 7108
* 148 1
* 112 59
= 7118 7119
all 7120
spec 86 5 879
spec 7121 1 7122
spec 84 7018 7123
subst 7117 7107 7101 7124 7115
subst 7104 7107 7105 7116 7125
subst 7104 7105 7020 7106 7126
* 17 7021
* 5 7128
* 112 5656
* 17 7130
= 7131 70
= 7130 1
* 7021 17
* 5656 1
* 5 238
= 7135 7136
spec 85 17 5524
spec 7137 17 7138
* 70 17
* 148 112
= 7141 6174
= 238 6174
spec 66 17 879
spec 7143 1 7144
refl 7140
law 7146
subst 7142 70 7021 7145 7147
= 1 7141
spec 5917 1 5918
spec 7120 17 7150
subst 7149 7140 7128 7151 7147
subst 7133 7140 7134 7148 7152
subst 7133 7134 7100 7139 7153
refl 7129
law 7155
subst 7132 7128 7100 7154 7156
* 17 238
= 6005 7158
spec 7121 17 7122
spec 7159 7021 7160
subst 7099 7129 7101 7157 7161
subst 7099 7101 7020 7127 7162
refl 7096
law 7164
subst 7098 7090 7020 7163 7165
+ 1 7093
= 7094 7167
spec 53 5680 879
refl 7091
law 7170
subst 7168 5978 5680 7169 7171
subst 7095 7096 7084 7166 7172
* 5658 216
+ 7092 6005
= 7174 7175
* 5683 8
* 5683 5
+ 7178 5911
= 7177 7179
all 7180
spec 74 5680 879
spec 7181 51 7182
spec 7176 7021 7183
subst 7083 7091 7084 7173 7184
subst 7083 7084 7036 7089 7185
refl 7080
law 7187
subst 7082 7074 7036 7186 7188
+ 1 7077
= 7078 7190
= 7076 1
* 51 51
* 51 7021
+ 7193 7194
* 51 5656
+ 7193 7196
= 7197 1
+ 51 7194
+ 51 7196
= 7200 216
spec 56 7021 879
refl 7199
law 7203
subst 7201 7194 7021 7202 7204
+ 1 7196
= 7197 7206
spec 56 51 879
refl 7195
law 7209
subst 7207 7193 51 7208 7210
subst 7198 7199 7030 7205 7211
* 51 216
+ 7193 55
= 7213 7214
spec 6486 51 6487
spec 7215 7021 7216
subst 7192 7195 7030 7212 7217
refl 7075
law 7219
subst 7191 7073 7030 7218 7220
subst 7079 7080 7037 7189 7221
* 7032 1
+ 55 6005
= 7223 7224
spec 5185 5680 5186
spec 7225 7030 7226
subst 7035 7075 7037 7222 7227
subst 7035 7037 7024 7072 7228
* 7029 402
* 7032 7012
= 7231 7223
= 7012 1
+ 7021 51
+ 1 5656
= 7049 7235
spec 15 7021 879
spec 7236 51 7237
s 7021
+ 5656 51
= 1 7240
= 7240 1
+ 7021 0
s 7243
+ 5656 0
s 7245
= 7246 193
add0 7021
law 7248
refl 7244
law 7250
subst 7247 7243 7021 7249 7251
addS 7021 0
law 7253
subst 7242 7244 7239 7252 7254
refl 7234
law 7256
subst 7241 7234 7239 7255 7257
= 7012 193
refl 402
law 7260
subst 7259 70 7021 7145 7261
subst 7233 7239 7234 7258 7262
subst 7233 7234 7030 7238 7263
refl 7230
law 7265
subst 7232 402 7030 7264 7266
* 1 7012
= 7026 7268
= 7025 1
+ 5680 51
spec 7087 51 7088
s 5680
+ 5658 51
= 1 7274
= 7274 1
+ 5680 0
s 7277
+ 5658 0
s 7279
= 7280 193
add0 5680
law 7282
refl 7278
law 7284
subst 7281 7277 5680 7283 7285
addS 5680 0
law 7287
subst 7276 7278 7273 7286 7288
refl 7271
law 7290
subst 7275 7271 7273 7289 7291
= 7025 193
spec 7143 5 7144
refl 407
law 7295
subst 7293 69 5680 7294 7296
subst 7270 7273 7271 7292 7297
subst 7270 7271 7029 7272 7298
refl 408
law 7300
subst 7269 407 7029 7299 7301
subst 7028 7230 7031 7267 7302
subst 7028 7031 7024 7229 7303
subst 7027 408 7024 7304 7301
+ 7023 51
+ 5656 5658
+ 7038 7307
+ 7308 51
= 7309 1
+ 51 7022
+ 7020 7311
+ 7038 216
+ 51 7047
= 7313 7314
* 17 5686
+ 7316 8
+ 7316 1
+ 5 7318
= 7317 7319
all 7320
spec 34 7020 879
spec 7321 51 7322
spec 7315 7022 7323
+ 7022 51
+ 7020 7325
+ 7307 51
+ 7038 7327
= 7328 7047
= 7327 1
+ 7021 7029
+ 5656 216
= 7332 7064
spec 7056 51 7057
spec 7333 5680 7334
+ 7021 7271
+ 5656 7274
= 7337 7049
refl 7336
law 7339
subst 7338 7271 7029 7272 7340
+ 7307 1
+ 5656 7085
= 7342 7343
+ 5681 5
+ 7345 1
= 7346 7052
all 7347
spec 23 7021 879
spec 7348 5680 7349
spec 7344 51 7350
subst 7330 7336 7331 7341 7351
subst 7330 7331 7311 7335 7352
refl 7326
law 7354
subst 7329 7325 7311 7353 7355
+ 7308 1
+ 7038 7342
= 7357 7358
+ 7316 5
+ 7360 1
= 7361 7317
all 7362
spec 23 7020 879
spec 7363 7022 7364
spec 7359 51 7365
subst 7310 7326 7312 7356 7366
subst 7310 7312 7024 7324 7367
s 7023
= 1 7309
+ 7023 0
s 7371
+ 7308 0
s 7373
= 7374 193
add0 7023
law 7376
refl 7372
law 7378
subst 7375 7371 7023 7377 7379
addS 7023 0
law 7381
subst 7310 7372 7369 7380 7382
refl 7306
law 7384
subst 7370 7306 7369 7383 7385
= 7016 193
= 7015 1
* 1 5680
+ 7389 5
+ 1 7390
* 17 7391
* 5 5658
+ 7393 17
+ 5 7394
* 112 7395
= 7396 1
* 17 7390
+ 70 7398
* 112 7394
+ 148 7400
= 7401 1
+ 7021 7398
+ 5656 7400
= 7404 7049
= 7400 1
* 17 7389
+ 7407 69
* 112 7393
+ 7409 348
= 7410 1
+ 7020 69
+ 7038 348
= 7413 7047
refl 7412
law 7415
subst 7414 69 5680 7294 7416
+ 1 348
= 7410 7418
= 7409 1
* 17 5680
* 1 7421
* 5 6374
= 7423 59
= 6374 1
* 5680 17
spec 7159 17 7160
* 69 17
= 6380 6174
refl 7428
law 7430
subst 7429 69 5680 7294 7431
= 1 6380
* 348 1
* 112 70
= 7434 7435
spec 5917 5 5918
spec 7436 17 7437
subst 7433 7428 7421 7438 7431
subst 7425 7428 7426 7432 7439
subst 7425 7426 7019 7427 7440
refl 7422
law 7442
subst 7424 7421 7019 7441 7443
* 7021 5680
spec 7137 5680 7138
* 70 5680
* 148 5658
= 7448 5659
refl 7447
law 7450
subst 7449 70 7021 7145 7451
= 1 7448
spec 7120 5680 7150
subst 7453 7447 7407 7454 7451
subst 7420 7447 7445 7452 7455
subst 7420 7445 7422 7446 7456
subst 7420 7422 7020 7444 7457
refl 7408
law 7459
subst 7419 7407 7020 7458 7460
subst 7411 7412 7036 7417 7461
+ 7393 1
* 112 7463
+ 7409 238
= 7464 7465
spec 5884 7389 5885
spec 7466 5 7467
subst 7406 7408 7036 7462 7468
refl 7403
law 7470
subst 7405 7398 7036 7469 7471
+ 1 7400
= 7401 7473
refl 7399
law 7475
subst 7474 70 7021 7145 7476
subst 7402 7403 7042 7472 7477
spec 5884 1 5885
spec 5029 7390 7479
subst 7397 7399 7042 7478 7480
subst 7397 7042 7023 7059 7481
= 7015 238
= 7014 1
+ 7390 1
+ 7394 5
= 7486 1
+ 7389 13
+ 7393 8
+ 5 7463
= 7489 7490
* 17 5683
+ 7492 8
+ 7492 1
+ 5 7494
= 7493 7495
all 7496
spec 34 7389 879
spec 7497 1 7498
spec 7491 5 7499
+ 7389 8
+ 7393 18
= 7502 7463
refl 7501
law 7504
subst 7503 8 13 5230 7505
+ 7394 1
+ 7393 25
= 7507 7508
+ 7492 5
+ 7510 1
= 7511 7493
all 7512
spec 23 7389 879
spec 7513 5 7514
spec 7509 1 7515
subst 7487 7501 7488 7506 7516
subst 7487 7488 7391 7500 7517
= 7014 13
= 7013 1
* 5 7030
* 17 7033
= 7522 1
+ 5 7389
spec 4345 7389 4346
* 5 7021
+ 5013 7526
* 17 5656
+ 5016 7528
= 7529 1
+ 5 7526
+ 17 7528
= 7532 25
= 7528 1
* 64 17
spec 5987 17 5988
* 59 17
* 69 112
= 7538 6174
refl 7537
law 7540
subst 7539 59 64 7113 7541
= 1 7538
spec 84 17 7123
subst 7543 7537 7526 7544 7541
subst 7534 7537 7535 7542 7545
subst 7534 7535 7389 7536 7546
refl 7531
law 7548
subst 7533 7526 7389 7547 7549
+ 1 7528
= 7529 7551
refl 7527
law 7553
subst 7552 5013 5 5039 7554
subst 7530 7531 7524 7550 7555
spec 5046 7021 5047
subst 7523 7527 7524 7556 7557
subst 7523 7524 7390 7525 7558
= 7013 70
refl 403
law 7561
subst 7560 402 7030 7264 7562
subst 7520 7521 7390 7559 7563
refl 404
law 7565
subst 7519 403 7390 7564 7566
subst 7484 7485 7391 7518 7567
refl 405
law 7569
subst 7483 404 7391 7568 7570
subst 7388 7392 7023 7482 7571
refl 406
law 7573
subst 7387 405 7023 7572 7574
subst 7017 7369 7306 7386 7575
subst 7017 7306 7024 7368 7576
subst 7017 7024 408 7305 7577
gen 7578
gen 7579
gen 7580
mp 412 7011 7581
intro 7582
* 2745 5
* 6961 1
s 7585
= 7584 7586
imp 7587 89
all 7588
imp 7589 89
imp 7590 89
all 7591
imp 7592 89
= 58 364
imp 7594 89
all 7595
spec 3078 193 879
spec 220 1 879
mp 220 7597 7598
= 113 127
imp 7600 89
all 7601
imp 7602 89
imp 635 186
imp 2894 7604
spec 6663 17 6664
spec 7605 112 7606
+ 193 5
= 7608 17
spec 421 5 879
+ 6 17
= 7611 1
+ 51 13
+ 168 5
= 1 7614
= 7614 1
+ 51 17
+ 7617 5
= 7618 1
+ 51 18
= 7620 216
refl 6517
law 7622
subst 7621 8 13 5230 7623
+ 7617 1
+ 51 25
= 7625 7626
spec 7068 5 7069
spec 7627 1 7628
subst 7619 6517 7613 7624 7629
= 7614 13
= 168 1
+ 5 51
spec 4345 51 4346
+ 17 51
= 1 7635
= 7635 1
+ 5 0
s 7638
+ 17 0
s 7640
= 7641 193
add0 5
law 7643
refl 7639
law 7645
subst 7642 7638 5 7644 7646
addS 5 0
law 7648
subst 7637 7639 6 7647 7649
refl 7633
law 7651
subst 7636 7633 6 7650 7652
subst 7632 7633 5181 7634 7653
refl 7
law 7655
subst 7631 6 5181 7654 7656
subst 7616 7066 7613 7630 7657
subst 7615 7 7613 7658 7656
+ 216 5
spec 7068 1 7069
spec 7067 5 7661
= 7611 42
= 6 1
+ 1 51
spec 15 1 879
spec 14 51 7666
= 1 7633
= 7633 1
+ 1 0
s 7670
= 7639 193
add0 1
law 7673
refl 7671
law 7675
subst 7672 7670 1 7674 7676
addS 1 0
law 7678
subst 7669 7671 193 7677 7679
refl 7665
law 7681
subst 7668 7665 193 7680 7682
subst 7664 7665 216 7667 7683
refl 7608
law 7685
subst 7663 193 216 7684 7686
subst 7612 7660 7613 7662 7687
subst 7612 7613 7 7659 7688
subst 7612 7 17 879 7689
mp 7609 7610 7690
intro 7691
mp 423 7607 7692
mp 7603 7693 879
mp 4367 7599 7694
* 748 5
s 6932
= 7696 7697
imp 7698 89
all 7699
imp 7700 89
imp 7701 89
all 7702
imp 7703 89
* 2745 1
* 2744 2744
* 2744 7706
s 7707
= 7705 7708
imp 7709 89
all 7710
= 216 2744
imp 7712 89
all 7713
imp 7714 89
spec 346 380 879
= 216 568
imp 7717 89
all 7718
imp 7719 89
imp 229 7720
imp 4530 7721
spec 236 168 879
spec 7722 364 7723
mp 4526 7724 4551
mp 3122 7725 879
mp 7715 7716 7726
* 895 5
s 6915
= 7728 7729
imp 7730 89
all 7731
imp 7732 89
imp 7733 89
all 7734
imp 7735 89
* 561 17
* 561 747
* 7737 7738
+ 7739 5
* 748 7740
= 7741 7697
imp 7742 89
all 7743
imp 7744 89
* 283 5
* 283 2744
* 7746 7747
+ 7748 1
spec 7734 7749 879
* 2745 7749
* 6961 7748
s 7752
= 7751 7753
spec 7743 7748 879
= 7741 1
* 2745 7748
+ 7757 7705
* 748 7739
+ 7759 7696
= 7760 1
+ 7757 7708
* 747 747
* 747 7763
s 7764
+ 7759 7765
= 7766 1
* 513 7748
s 7768
+ 7757 7769
* 3130 7739
s 7771
+ 7759 7772
= 7773 1
+ 2745 513
* 7775 7748
s 7776
+ 748 3130
* 7778 7739
s 7779
* 1 7739
s 7781
= 7780 7782
= 1 6931
= 6931 1
+ 283 168
* 7786 512
s 7787
+ 561 283
* 7789 519
s 7790
= 7791 1
+ 2744 513
s 7793
= 1 7778
+ 748 1
+ 747 1
s 7797
= 7796 7798
spec 11 2744 879
spec 7799 513 7800
refl 7775
law 7802
subst 7795 7775 7794 7801 7803
= 7791 193
* 7789 1
+ 571 288
= 7806 7807
+ 563 5
* 7809 1
+ 3778 59
= 7810 7811
all 7812
spec 80 283 879
spec 7813 168 7814
spec 7808 512 7815
refl 7788
law 7817
subst 7805 7787 7793 7816 7818
subst 7792 7794 7775 7804 7819
* 1 519
s 7821
= 6931 7822
+ 283 17
s 7824
= 1 7789
addS 283 17
law 7827
refl 7786
law 7829
subst 7826 7786 7825 7828 7830
= 563 193
+ 561 112
= 1 7833
refl 7824
law 7835
subst 7834 7824 127 879 7836
refl 561
law 7838
subst 7832 127 7824 7837 7839
subst 5193 7825 7786 7831 7840
refl 6961
law 7842
subst 7823 561 7786 7841 7843
subst 7785 7788 7775 7820 7844
subst 7784 6961 7775 7845 7843
refl 7777
law 7847
subst 7783 7775 6961 7846 7848
+ 7757 7768
s 7850
+ 7759 7771
s 7852
= 7853 193
= 1 7779
* 7778 1
* 748 1
* 3130 1
+ 7857 7858
= 7856 7859
+ 895 5
* 7861 1
* 895 1
+ 7863 59
= 7862 7864
all 7865
spec 80 2745 879
spec 7866 513 7867
spec 7860 7748 7868
refl 7776
law 7870
subst 7855 7776 7850 7869 7871
refl 7851
law 7873
subst 7854 7850 7776 7872 7874
addS 7757 7768
law 7876
subst 7774 7851 7777 7875 7877
subst 7774 7777 7753 7849 7878
+ 7759 193
= 7766 7880
= 1 7771
= 7771 1
* 168 7746
* 512 7747
* 7884 7885
* 519 7738
* 1 7887
= 7888 7764
* 283 7737
= 1 7890
= 7890 1
* 168 5
* 283 7893
* 283 17
* 561 7895
= 7896 571
refl 7894
law 7898
subst 7897 7893 512 879 7899
+ 7393 5656
+ 5680 7901
+ 5 7902
= 1 7896
= 7896 1
+ 5 5680
* 5825 7906
* 5162 5663
= 7908 1
+ 7906 7901
+ 5663 1
+ 17 7085
= 7911 7912
spec 4919 5680 4920
spec 7913 7901 7914
* 51 7906
* 112 7906
+ 7916 7917
* 51 5663
* 127 5663
+ 7919 7920
= 7921 1
+ 7906 7917
+ 5663 7920
= 7924 7911
= 7920 1
+ 5656 7393
+ 1 5681
= 7053 7928
spec 15 5656 879
spec 7929 7393 7930
* 112 5680
+ 148 7932
* 127 5658
+ 146 7934
= 7935 1
+ 5656 7932
+ 5681 7934
= 7938 7053
= 7934 1
* 5 348
* 17 5651
= 7942 70
refl 7941
law 7944
subst 7943 348 5658 6079 7945
* 5656 17
* 5681 1
* 17 5527
= 7948 7949
spec 7121 112 7122
spec 7950 17 7951
* 148 17
* 146 112
= 7954 6174
refl 7953
law 7956
subst 7955 148 5656 6415 7957
= 1 7954
* 146 1
* 127 70
= 7960 7961
spec 6390 5 6391
spec 7962 17 7963
subst 7959 7953 7932 7964 7957
subst 7940 7953 7947 7958 7965
subst 7940 7947 7941 7952 7966
subst 7940 7941 7393 7946 7967
refl 7937
law 7969
subst 7939 7932 7393 7968 7970
+ 1 7934
= 7935 7972
refl 7933
law 7974
subst 7973 148 5656 6415 7975
subst 7936 7937 7927 7971 7976
* 127 25
+ 146 5527
= 7978 7979
* 364 8
+ 5529 5178
= 7981 7982
all 7983
spec 74 112 879
spec 7984 5 7985
spec 7980 5680 7986
subst 7926 7933 7927 7977 7987
subst 7926 7927 7901 7931 7988
refl 7923
law 7990
subst 7925 7917 7901 7989 7991
+ 1 7920
= 7921 7993
= 7919 1
* 51 5680
+ 5489 7996
+ 2028 6461
= 7998 1
+ 5 7996
+ 17 6461
= 8001 25
spec 56 5680 879
refl 8000
law 8004
subst 8002 7996 5680 8003 8005
+ 1 6461
= 7998 8007
refl 7997
law 8009
subst 8008 5489 5 6475 8010
subst 7999 8000 7906 8006 8011
spec 6482 5680 6488
subst 7995 7997 7906 8012 8013
refl 7918
law 8015
subst 7994 7916 7906 8014 8016
subst 7922 7923 7910 7992 8017
spec 6583 7906 6584
subst 7909 7918 7910 8018 8019
subst 7909 7910 7903 7915 8020
* 5825 7893
* 5162 7895
= 8023 6581
= 7895 1
* 7617 5
* 5825 17
= 8027 1
+ 5489 69
+ 2028 348
= 8030 1
+ 5 69
+ 17 348
= 8033 25
refl 8032
law 8035
subst 8034 69 5680 7294 8036
= 8030 7418
refl 8029
law 8039
subst 8038 5489 5 6475 8040
subst 8031 8032 7906 8037 8041
= 6562 6565
spec 5185 17 5186
spec 8043 5 8044
subst 8028 8029 7906 8042 8045
= 7895 7021
= 283 1
spec 2675 51 2676
= 1 6033
= 6033 1
= 6038 193
add0 17
law 8053
refl 7641
law 8055
subst 8052 7640 17 8054 8056
addS 17 0
law 8058
subst 8051 7641 168 8057 8059
refl 7635
law 8061
subst 8050 7635 168 8060 8062
subst 8048 7635 7617 8049 8063
refl 7893
law 8065
subst 8047 168 7617 8064 8066
subst 8025 8026 7906 8046 8067
refl 8022
law 8069
subst 8024 7893 7906 8068 8070
* 1 7895
= 7896 8072
subst 8073 283 5825 6051 7899
subst 7905 8022 7907 8071 8074
subst 7905 7907 7903 8021 8075
subst 7904 7894 7903 8076 7899
+ 5 5656
* 7617 8078
+ 17 5681
* 5825 8080
= 8081 1
+ 5680 7393
+ 8078 8083
+ 5658 7492
+ 8080 8085
= 8086 1
+ 5656 8083
+ 5 8088
+ 5681 8085
+ 17 8090
= 8091 25
= 8090 1
+ 5680 7927
+ 5681 7492
+ 5658 8095
= 8096 7085
refl 8094
law 8098
subst 8097 7927 7901 7931 8099
+ 5681 7085
+ 5658 7053
= 8101 8102
+ 5796 8
+ 5796 1
+ 5 8105
= 8104 8106
all 8107
spec 34 5656 879
spec 8108 5680 8109
spec 8103 7393 8110
subst 8093 8094 7902 8100 8111
refl 8089
law 8113
subst 8092 8088 7902 8112 8114
+ 8080 1
+ 17 7053
= 8116 8117
spec 4919 5656 4920
spec 8118 8083 8119
subst 8087 8089 7903 8115 8120
* 51 8078
* 17 8078
+ 8122 8123
* 51 8080
* 112 8080
+ 8125 8126
= 8127 1
+ 8078 8123
+ 8080 8126
= 8130 8116
= 8126 1
+ 69 7528
* 112 5681
+ 348 8134
= 8135 1
+ 5680 7528
+ 5658 8134
= 8138 7085
= 8134 1
* 5680 112
spec 7159 112 7160
* 348 127
= 8143 5519
refl 7538
law 8145
subst 8144 69 5680 7294 8146
= 1 8143
spec 7436 112 7437
subst 8148 7538 7528 8149 8146
subst 8140 7538 8141 8147 8150
subst 8140 8141 7393 8142 8151
refl 8137
law 8153
subst 8139 7528 7393 8152 8154
+ 1 8134
= 8135 8156
refl 8133
law 8158
subst 8157 69 5680 7294 8159
subst 8136 8137 8083 8155 8160
* 112 25
+ 348 238
= 8162 8163
spec 5884 5 5885
spec 8164 5656 8165
subst 8132 8133 8083 8161 8166
refl 8129
law 8168
subst 8131 8123 8083 8167 8169
+ 1 8126
= 8127 8171
= 8125 1
+ 5489 7196
* 51 5681
+ 2028 8175
= 8176 1
+ 5 7196
+ 17 8175
= 8179 25
spec 56 5656 879
refl 8178
law 8182
subst 8180 7196 5656 8181 8183
+ 1 8175
= 8176 8185
refl 8174
law 8187
subst 8186 5489 5 6475 8188
subst 8177 8178 8078 8184 8189
spec 6482 5656 6488
subst 8173 8174 8078 8190 8191
refl 8124
law 8193
subst 8172 8122 8078 8192 8194
subst 8128 8129 8084 8170 8195
spec 8043 8078 8044
subst 8082 8124 8084 8196 8197
subst 8082 8084 7903 8121 8198
* 7617 7746
* 5825 7737
= 8201 6562
= 7737 1
* 5825 5
* 5162 17
= 8205 1
+ 5489 148
+ 2028 146
= 8208 1
+ 5 148
+ 17 146
= 8211 25
refl 8210
law 8213
subst 8212 148 5656 6415 8214
+ 1 146
= 8208 8216
refl 8207
law 8218
subst 8217 5489 5 6475 8219
subst 8209 8210 8078 8215 8220
spec 6583 5 6584
subst 8206 8207 8078 8221 8222
= 7737 7021
refl 7746
law 8225
subst 8224 283 5825 6051 8226
subst 8203 8204 8078 8223 8227
refl 8200
law 8229
subst 8202 7746 8078 8228 8230
* 1 7737
= 7890 8232
refl 7884
law 8234
subst 8233 168 7617 8064 8235
subst 7892 8200 8079 8231 8236
subst 7892 8079 7903 8199 8237
subst 7892 7903 7894 8077 8238
subst 7892 7894 2744 7900 8239
subst 7891 7884 2744 8240 8235
* 747 1
= 8242 7764
= 1 7887
= 7887 1
* 512 283
* 8246 2744
* 519 561
* 8248 747
* 1 747
= 8249 8250
* 519 1
= 8252 7821
spec 66 512 879
spec 8253 283 8254
refl 8247
law 8256
subst 8251 8246 2744 8255 8257
= 1 8249
* 8248 1
* 519 571
= 8260 8261
* 1701 1
* 690 59
= 8263 8264
all 8265
spec 86 512 879
spec 8266 283 8267
spec 8262 2744 8268
subst 8259 8247 7885 8269 8257
subst 8245 8247 7706 8258 8270
refl 7885
law 8272
subst 8244 7885 7706 8271 8273
refl 7707
law 8275
subst 8243 7706 7885 8274 8276
subst 7889 2744 7884 8241 8277
* 7737 1
* 3130 8279
* 7890 8252
= 8280 8281
* 4632 59
* 690 1
* 568 8284
= 8283 8285
all 8286
* 3774 59
* 2331 70
= 8288 8289
all 8290
all 8291
spec 354 168 879
spec 8292 512 8293
spec 8287 7746 8294
spec 8282 7747 8295
subst 7883 7886 7707 8278 8296
refl 7768
law 8298
subst 7882 7768 7707 8297 8299
refl 7762
law 8301
subst 7881 7707 7768 8300 8302
subst 7767 7770 7753 7879 8303
+ 7759 1
= 7760 8305
refl 7758
law 8307
subst 8306 7705 7708 879 8308
subst 7761 7762 7753 8304 8309
+ 7739 1
* 748 8311
+ 7759 7857
= 8312 8313
* 895 8
+ 7728 7863
= 8315 8316
all 8317
spec 74 2745 879
spec 8318 7748 8319
spec 8314 1 8320
subst 7756 7758 7753 8310 8321
mp 7754 7755 8322
intro 8323
mp 7745 7750 8324
intro 8325
mp 7736 879 8326
intro 8327
gen 8328
mp 7711 7727 8329
intro 8330
dne 8331
mp 7704 879 8332
intro 8333
gen 8334
mp 7596 7695 8335
intro 8336
dne 8337
mp 7593 879 8338
intro 8339
gen 8340
mp 378 879 8341
intro 8342
dne 8343
intro 8344
intro 8345
intro 8346
intro 8347
gen 8348
gen 8349
gen 8350
gen 8351
mp 401 7583 8352
intro 8353
* 5651 69
= 8355 1
* 112 83
* 112 69
* 127 8358
= 8359 1
* 112 5986
* 146 148
= 1 8362
spec 7962 70 7963
refl 350
law 8365
subst 8363 350 8361 8364 8366
= 8359 5527
= 8358 1
* 17 148
= 1 8370
= 8370 1
= 8370 70
refl 5986
law 8374
subst 8373 70 7021 7145 8375
subst 8372 7526 7389 7547 8376
subst 8371 5986 7389 8377 8375
* 17 64
= 7932 1
* 1 69
= 7941 59
refl 8381
law 8383
subst 8382 69 5680 7294 8384
* 7021 5
spec 7137 5 7138
* 70 5
= 7953 7021
refl 8388
law 8390
subst 8389 70 7021 7145 8391
= 1 7953
spec 7120 5 7150
subst 8393 8388 8379 8394 8391
subst 8380 8388 8386 8392 8395
subst 8380 8386 8381 8387 8396
subst 8380 8381 7389 8385 8397
= 8358 238
refl 83
law 8400
subst 8399 59 64 7113 8401
subst 8369 8379 7389 8398 8402
subst 8369 7389 5986 8378 8403
refl 8357
law 8405
subst 8368 83 5986 8404 8406
subst 8360 8361 350 8367 8407
spec 6389 59 6392
subst 8356 8357 350 8408 8409
gen 8410
gen 8411
gen 8412
gen 8413
mp 355 8354 8414
intro 8415
spec 337 1 879
mp 229 8417 879
* 168 1
* 17 7018
s 8420
= 8419 8421
imp 8422 89
all 8423
imp 8424 89
s 59
* 6 8426
= 8427 341
spec 8423 8426 879
s 64
* 193 8430
* 1 1
* 1 8432
s 8433
= 8431 8434
subst 3377 5 193 879 3379
s 6
* 6 5
s 8438
* 8437 8439
= 8440 1
+ 8432 8433
+ 8432 8442
+ 8432 8443
+ 1 8444
+ 1 8445
+ 1 8446
+ 51 8447
+ 51 8448
* 193 193
* 193 8450
s 8451
* 6 6
* 6 8453
s 8454
= 1 8455
= 8455 1
+ 8448 51
+ 339 340
+ 339 8459
+ 339 8460
+ 5 8461
+ 5 8462
+ 5 8463
+ 51 8464
+ 8465 51
= 8466 1
+ 8447 51
+ 51 8468
+ 8464 51
+ 51 8470
= 8471 216
= 8470 1
+ 51 8446
+ 1 8474
spec 6518 8446 6520
+ 8446 51
+ 1 8477
+ 8463 51
+ 5 8479
= 8480 8
= 8479 1
+ 51 8445
+ 1 8483
spec 6518 8445 6520
+ 8445 51
+ 1 8486
+ 8462 51
+ 5 8488
= 8489 8
= 8488 1
+ 51 8444
+ 1 8492
spec 6518 8444 6520
+ 8444 51
+ 1 8495
+ 8461 51
+ 5 8497
= 8498 8
= 8497 1
+ 51 8443
+ 8432 8501
+ 339 216
+ 339 1
+ 51 8504
= 8503 8505
+ 7018 8
+ 7018 1
+ 5 8508
= 8507 8509
all 8510
spec 34 8432 879
spec 8511 51 8512
spec 8506 8443 8513
+ 8443 51
+ 8432 8515
+ 8460 51
+ 339 8517
= 8518 8504
= 8517 1
+ 51 8442
+ 8432 8521
spec 8506 8442 8513
+ 8442 51
+ 8432 8524
+ 8459 51
+ 339 8526
= 8527 8504
= 8526 1
+ 51 8433
+ 8432 8530
spec 8506 8433 8513
+ 8433 51
+ 8432 8533
+ 340 51
+ 339 8535
= 8536 8504
+ 340 1
+ 1 340
= 8538 8539
spec 15 8433 879
spec 8540 51 8541
refl 8534
law 8543
subst 8537 8533 8530 8542 8544
+ 8459 1
+ 339 8538
= 8546 8547
+ 7018 5
+ 8549 1
= 8550 8507
all 8551
spec 23 8432 879
spec 8552 8433 8553
spec 8548 51 8554
subst 8529 8534 8531 8545 8555
subst 8529 8531 8521 8532 8556
refl 8525
law 8558
subst 8528 8524 8521 8557 8559
+ 8460 1
+ 339 8546
= 8561 8562
spec 8552 8442 8553
spec 8563 51 8564
subst 8520 8525 8522 8560 8565
subst 8520 8522 8501 8523 8566
refl 8516
law 8568
subst 8519 8515 8501 8567 8569
+ 8461 1
+ 339 8561
= 8571 8572
spec 8552 8443 8553
spec 8573 51 8574
subst 8500 8516 8502 8570 8575
subst 8500 8502 8492 8514 8576
refl 8496
law 8578
subst 8499 8495 8492 8577 8579
+ 8462 1
+ 5 8571
= 8581 8582
spec 22 8444 4962
spec 8583 51 8584
subst 8491 8496 8493 8580 8585
subst 8491 8493 8483 8494 8586
refl 8487
law 8588
subst 8490 8486 8483 8587 8589
+ 8463 1
+ 5 8581
= 8591 8592
spec 22 8445 4962
spec 8593 51 8594
subst 8482 8487 8484 8590 8595
subst 8482 8484 8474 8485 8596
refl 8478
law 8598
subst 8481 8477 8474 8597 8599
+ 8464 1
+ 5 8591
= 8601 8602
spec 22 8446 4962
spec 8603 51 8604
subst 8473 8478 8475 8600 8605
subst 8473 8475 8448 8476 8606
refl 8469
law 8608
subst 8472 8468 8448 8607 8609
+ 8465 1
+ 51 8601
= 8611 8612
spec 7068 8447 7069
spec 8613 51 8614
subst 8467 8469 8449 8610 8615
s 8448
= 1 8466
+ 8448 0
s 8619
+ 8465 0
s 8621
= 8622 193
add0 8448
law 8624
refl 8620
law 8626
subst 8623 8619 8448 8625 8627
addS 8448 0
law 8629
subst 8467 8620 8617 8628 8630
refl 8458
law 8632
subst 8618 8458 8617 8631 8633
= 8455 193
= 8454 1
+ 1 8432
+ 1 8637
+ 51 8638
* 216 8639
+ 5 339
+ 5 8641
+ 51 8642
* 5181 8643
= 8644 1
+ 1 8443
+ 8639 8646
+ 5 8460
+ 8643 8648
= 8649 1
+ 8638 8646
+ 51 8651
+ 8642 8648
+ 51 8653
= 8654 216
= 8653 1
+ 8637 8646
+ 1 8657
+ 8641 8648
+ 5 8659
= 8660 8
= 8659 1
+ 8432 8646
+ 1 8663
+ 339 8648
+ 5 8665
= 8666 8
+ 339 8
+ 5 8504
= 8668 8669
spec 8511 1 8512
spec 8670 8443 8671
refl 8664
law 8673
subst 8667 8663 8445 8672 8674
+ 8641 1
= 8676 8669
spec 22 8432 4962
spec 8677 8646 8678
subst 8662 8664 8446 8675 8679
refl 8658
law 8681
subst 8661 8657 8446 8680 8682
+ 8642 1
+ 5 8676
= 8684 8685
spec 22 8637 4962
spec 8686 8646 8687
subst 8656 8658 8447 8683 8688
refl 8652
law 8690
subst 8655 8651 8447 8689 8691
+ 8643 1
+ 51 8684
= 8693 8694
spec 7068 8638 7069
spec 8695 8646 8696
subst 8650 8652 8448 8692 8697
* 51 8639
* 1 8639
+ 8699 8700
* 51 8643
* 5 8643
+ 8702 8703
= 8704 1
+ 8639 8700
+ 8643 8703
= 8707 8693
= 8703 1
* 1 8638
+ 52 8710
* 5 8642
+ 5013 8712
= 8713 1
+ 1 8710
+ 5 8712
= 8716 8
= 8712 1
* 1 8637
+ 8432 8719
* 5 8641
+ 339 8721
= 8722 8504
* 5 8
+ 339 59
= 8724 8725
spec 73 1 5067
spec 8726 8432 8727
refl 8720
law 8729
subst 8723 8719 8442 8728 8730
spec 8726 8637 8727
subst 8718 8720 8443 8731 8732
refl 8715
law 8734
subst 8717 8710 8443 8733 8735
+ 1 8712
= 8713 8737
refl 8711
law 8739
subst 8738 52 1 5075 8740
subst 8714 8715 8646 8736 8741
spec 5082 8638 5083
subst 8709 8711 8646 8742 8743
refl 8706
law 8745
subst 8708 8700 8646 8744 8746
+ 1 8703
= 8704 8748
= 8702 1
* 51 8638
+ 7193 8751
* 51 8642
+ 7193 8753
= 8754 1
+ 51 8751
+ 51 8753
= 8757 216
= 8753 1
* 51 8637
+ 55 8760
* 51 8641
+ 5489 8762
= 8763 1
+ 1 8760
+ 5 8762
= 8766 8
= 8762 1
* 51 8432
+ 55 8769
* 51 339
+ 5489 8771
= 8772 1
+ 1 8769
+ 5 8771
= 8775 8
spec 56 8432 879
refl 8774
law 8778
subst 8776 8769 8432 8777 8779
+ 1 8771
= 8772 8781
refl 8770
law 8783
subst 8782 55 1 5586 8784
subst 8773 8774 8637 8780 8785
spec 6486 1 6487
spec 6485 8432 8787
subst 8768 8770 8637 8786 8788
refl 8765
law 8790
subst 8767 8760 8637 8789 8791
+ 1 8762
= 8763 8793
refl 8761
law 8795
subst 8794 55 1 5586 8796
subst 8764 8765 8638 8792 8797
spec 6485 8637 8787
subst 8759 8761 8638 8798 8799
refl 8756
law 8801
subst 8758 8751 8638 8800 8802
+ 1 8753
= 8754 8804
refl 8752
law 8806
subst 8805 7193 51 7208 8807
subst 8755 8756 8639 8803 8808
spec 7215 8638 7216
subst 8750 8752 8639 8809 8810
refl 8701
law 8812
subst 8749 8699 8639 8811 8813
subst 8705 8706 8647 8747 8814
spec 5185 1 5186
spec 5184 8639 8816
subst 8645 8701 8647 8815 8817
subst 8645 8647 8448 8698 8818
* 216 8450
* 5181 8453
= 8821 5182
= 8453 1
* 216 216
* 5181 5181
= 8825 1
+ 216 8637
spec 7067 8637 7661
* 1 216
+ 7213 8829
* 51 5181
* 5 5181
+ 8831 8832
= 8833 1
+ 216 8829
+ 5181 8832
= 8836 7066
= 8832 1
+ 52 8432
+ 5013 339
+ 1 339
= 8840 8841
refl 8839
law 8843
subst 8842 52 1 5075 8844
spec 5082 1 5083
subst 8838 8839 8637 8845 8846
refl 8835
law 8848
subst 8837 8829 8637 8847 8849
+ 1 8832
= 8833 8851
= 8831 1
+ 7193 5489
= 8854 1
+ 51 55
+ 51 5489
= 8857 216
refl 8856
law 8859
subst 8858 55 1 5586 8860
+ 1 5489
= 8854 8862
refl 7214
law 8864
subst 8863 7193 51 7208 8865
subst 8855 8856 216 8861 8866
spec 7215 1 7216
subst 8853 7214 216 8867 8868
refl 8830
law 8870
subst 8852 7213 216 8869 8871
subst 8834 8835 8827 8850 8872
spec 5184 216 8816
subst 8826 8830 8827 8873 8874
subst 8826 8827 8639 8828 8875
* 216 193
* 5181 6
= 8878 5182
refl 8877
law 8880
subst 8879 193 216 7684 8881
* 1 6
= 8453 8883
refl 8450
law 8885
subst 8884 193 216 7684 8886
subst 8823 8877 8824 8882 8887
subst 8823 8824 8639 8876 8888
refl 8820
law 8890
subst 8822 8450 8639 8889 8891
* 1 8453
= 8454 8893
refl 8451
law 8895
subst 8894 193 216 7684 8896
subst 8636 8820 8640 8892 8897
subst 8636 8640 8448 8819 8898
refl 8452
law 8900
subst 8635 8451 8448 8899 8901
subst 8457 8617 8458 8634 8902
subst 8457 8458 8449 8616 8903
subst 8456 8452 8449 8904 8901
+ 51 216
+ 51 8637
* 8906 8907
+ 51 5181
+ 51 8641
* 8909 8910
= 8911 1
+ 1 8646
+ 51 8913
+ 8907 8914
+ 5 8648
+ 51 8916
+ 8910 8917
= 8918 1
+ 8637 8914
+ 51 8920
+ 8641 8917
+ 51 8922
= 8923 216
= 8922 1
+ 8432 8914
+ 1 8926
+ 339 8917
+ 5 8928
= 8929 8
= 8928 1
+ 8432 8913
+ 51 8932
+ 339 8916
+ 51 8934
= 8935 216
= 8934 1
spec 8670 8646 8671
subst 8937 8664 8446 8675 8938
refl 8933
law 8940
subst 8936 8932 8446 8939 8941
spec 8506 8913 8513
subst 8931 8933 8474 8942 8943
refl 8927
law 8945
subst 8930 8926 8474 8944 8946
spec 8677 8914 8678
subst 8925 8927 8475 8947 8948
subst 8925 8475 8448 8476 8949
refl 8921
law 8951
subst 8924 8920 8448 8950 8952
+ 8910 1
+ 51 8676
= 8954 8955
spec 7068 8637 7069
spec 8956 8914 8957
subst 8919 8921 8449 8953 8958
* 51 8907
* 216 8907
+ 8960 8961
* 51 8910
* 5181 8910
+ 8963 8964
= 8965 1
+ 8907 8961
+ 8910 8964
= 8968 8954
= 8964 1
+ 1 8442
+ 8907 8971
+ 5 8459
+ 8910 8973
= 8974 1
+ 8637 8971
+ 51 8976
+ 8641 8973
+ 51 8978
= 8979 216
= 8978 1
+ 8432 8971
+ 1 8982
+ 339 8973
+ 5 8984
= 8985 8
spec 8670 8442 8671
refl 8983
law 8988
subst 8986 8982 8646 8987 8989
spec 8677 8971 8678
subst 8981 8983 8913 8990 8991
refl 8977
law 8993
subst 8980 8976 8913 8992 8994
spec 8956 8971 8957
subst 8975 8977 8914 8995 8996
* 1 8907
+ 8960 8998
* 5 8910
+ 8963 9000
= 9001 1
+ 8907 8998
+ 8910 9000
= 9004 8954
= 9000 1
+ 52 8719
+ 5013 8721
= 9008 1
+ 1 8719
+ 5 8721
= 9011 8
refl 9010
law 9013
subst 9012 8719 8442 8728 9014
+ 1 8721
= 9008 9016
refl 9007
law 9018
subst 9017 52 1 5075 9019
subst 9009 9010 8971 9015 9020
spec 5082 8637 5083
subst 9006 9007 8971 9021 9022
refl 9003
law 9024
subst 9005 8998 8971 9023 9025
+ 1 9000
= 9001 9027
= 8963 1
+ 7193 8760
+ 7193 8762
= 9031 1
+ 51 8760
+ 51 8762
= 9034 216
refl 9033
law 9036
subst 9035 8760 8637 8789 9037
= 9031 8793
refl 9030
law 9040
subst 9039 7193 51 7208 9041
subst 9032 9033 8907 9038 9042
spec 7215 8637 7216
subst 9029 9030 8907 9043 9044
refl 8999
law 9046
subst 9028 8960 8907 9045 9047
subst 9002 9003 8972 9026 9048
spec 5184 8907 8816
subst 8970 8999 8972 9049 9050
subst 8970 8972 8914 8997 9051
refl 8967
law 9053
subst 8969 8961 8914 9052 9054
+ 1 8964
= 8965 9056
refl 8962
law 9058
subst 9057 8960 8907 9045 9059
subst 8966 8967 8915 9055 9060
* 8909 1
+ 55 5182
= 9062 9063
spec 5185 216 5186
spec 9064 8907 9065
subst 8912 8962 8915 9061 9066
subst 8912 8915 8449 8959 9067
* 193 1
s 9069
* 8906 9070
* 8909 8439
= 9072 9062
= 8439 1
+ 8637 51
+ 8641 51
= 9076 1
+ 51 8432
+ 1 9078
spec 6518 8432 6520
+ 8432 51
+ 1 9081
+ 339 51
+ 5 9083
= 9084 8
= 8504 8841
spec 15 8432 879
spec 9086 51 9087
refl 9082
law 9089
subst 9085 9081 9078 9088 9090
spec 8677 51 8678
subst 9077 9082 9079 9091 9092
subst 9077 9079 8907 9080 9093
s 8637
= 1 9076
+ 8637 0
s 9097
+ 8641 0
s 9099
= 9100 193
add0 8637
law 9102
refl 9098
law 9104
subst 9101 9097 8637 9103 9105
addS 8637 0
law 9107
subst 9077 9098 9095 9106 9108
refl 9075
law 9110
subst 9096 9075 9095 9109 9111
= 8439 193
= 8438 1
* 216 1
* 5181 5
= 9116 1
+ 55 8432
+ 5489 339
= 9119 8841
refl 9118
law 9121
subst 9120 55 1 5586 9122
spec 5184 1 8816
subst 9117 9118 8637 9123 9124
= 8438 64
refl 9069
law 9127
subst 9126 193 216 7684 9128
subst 9114 9115 8637 9125 9129
refl 9070
law 9131
subst 9113 9069 8637 9130 9132
subst 9074 9095 9075 9112 9133
subst 9074 9075 8907 9094 9134
refl 9071
law 9136
subst 9073 9070 8907 9135 9137
* 1 8439
= 8440 9139
s 193
= 8437 1
+ 216 51
+ 5181 51
= 9144 1
+ 51 7665
+ 51 7633
= 9147 216
refl 9146
law 9149
subst 9148 7665 216 7667 9150
spec 7067 51 7661
subst 9145 9146 8906 9151 9152
s 216
= 1 9144
+ 216 0
s 9156
+ 5181 0
s 9158
= 9159 193
add0 216
law 9161
refl 9157
law 9163
subst 9160 9156 216 9162 9164
addS 216 0
law 9166
subst 9145 9157 9154 9165 9167
refl 9143
law 9169
subst 9155 9143 9154 9168 9170
= 8437 193
refl 9141
law 9173
subst 9172 193 216 7684 9174
subst 9142 9154 9143 9171 9175
subst 9142 9143 8906 9153 9176
* 9141 9070
refl 9178
law 9179
subst 9140 9141 8906 9177 9180
subst 8441 9071 8908 9138 9181
subst 8441 8908 8449 9068 9182
subst 8441 8449 8452 8905 9183
subst 8435 193 5 8436 9184
mp 8428 8429 9185
intro 9186
mp 8425 879 9187
intro 9188
gen 9189
mp 196 8418 9190
intro 9191
dne 9192
intro 9193
gen 9194
mp 347 8416 9195
intro 9196
spec 198 1 879
imp 1078 89
imp 229 9199
spec 189 0 879
spec 9200 1 9201
mp 229 9202 879
subst 3782 1 0 879 3906
mp 1078 9203 9204
intro 9205
mp 192 9198 9206
intro 9207
gen 9208
mp 338 9197 9209
intro 9210
imp 316 89
all 9212
= 3583 17
imp 9214 89
all 9215
imp 9216 89
imp 9217 89
imp 616 9218
imp 9219 89
imp 9220 89
all 9221
imp 9222 89
* 193 5
spec 300 9224 879
spec 9223 17 9225
imp 624 89
all 9227
imp 9228 89
spec 9227 1 879
imp 3590 624
* 381 1
+ 9232 5
= 9233 512
imp 9234 89
all 9235
imp 9236 89
imp 9237 89
imp 2528 9238
imp 9239 89
imp 9240 2943
all 9241
= 309 519
imp 9243 89
all 9244
imp 9245 89
imp 9246 89
imp 307 9247
imp 9248 89
= 519 318
imp 9250 89
all 9251
imp 9252 89
imp 9253 89
imp 307 9254
imp 9255 89
imp 9249 9256
all 9257
all 9258
spec 329 112 879
spec 9259 17 9260
spec 9242 5 9261
spec 9231 1 9262
mp 316 9263 879
mp 325 9230 9264
intro 9265
mp 9229 879 9266
intro 9267
gen 9268
mp 9213 9226 9269
intro 9270
dne 9271
gen 9272
gen 9273
gen 9274
mp 336 9211 9275
intro 9276
mp 315 879 3713
intro 9278
dne 9279
mp 307 879 9280
mp 313 879 879
intro 9282
intro 9283
mp 315 879 9284
intro 9285
dne 9286
spec 464 1 879
= 364 1
= 1 3726
subst 9290 309 127 879 3737
subst 9289 309 318 3738 9291
mp 319 9288 9292
intro 9293
mp 466 879 9294
intro 9295
gen 9296
mp 312 9287 9297
intro 9298
dne 9299
mp 322 9281 9300
intro 9301
intro 9302
gen 9303
gen 9304
gen 9305
gen 9306
mp 330 9277 9307
intro 9308
= 289 168
imp 9310 89
all 9311
imp 9312 89
imp 9313 89
imp 287 9314
imp 9315 89
imp 9316 89
all 9317
imp 9318 89
imp 299 9319
all 9320
= 7 168
imp 9322 89
all 9323
imp 9324 89
+ 8419 5
= 9326 0
imp 9327 89
all 9328
imp 9329 89
imp 9330 89
imp 9325 9331
imp 9332 89
imp 9333 89
all 9334
imp 9335 89
ind 299
+ 58 0
= 9338 0
imp 9339 89
all 9340
imp 9341 89
imp 9342 89
imp 220 9343
imp 9344 89
spec 9334 0 879
mp 220 879 7598
* 193 0
+ 9348 0
= 9349 0
spec 9340 0 879
* 6 0
+ 9352 0
= 9353 1
mul0 193
law 9355
add0 9348
law 9357
subst 9354 9348 0 9356 9358
mp 9350 9351 9359
intro 9360
mp 9342 9347 9361
intro 9362
mp 9345 9346 9363
intro 9364
mp 9336 9337 9365
+ 571 5
= 9367 283
imp 9368 89
all 9369
imp 9370 89
imp 9371 89
imp 6686 9372
imp 9373 89
imp 9374 89
all 9375
imp 9376 89
mp 293 879 879
intro 9378
intro 9379
mp 295 879 9380
intro 9381
dne 9382
+ 3778 5
= 9384 561
imp 9385 89
all 9386
imp 9387 89
imp 9388 89
imp 6777 9389
imp 9390 89
imp 9391 89
all 9392
imp 9393 89
= 6 283
imp 9395 89
s 168
+ 9397 1
= 9398 561
imp 9399 89
all 9400
imp 9401 89
+ 571 168
= 9403 283
imp 9404 89
all 9405
imp 9406 89
imp 9407 89
imp 9402 9408
imp 9409 89
spec 9392 6 879
imp 7632 89
+ 976 1
= 9413 5
imp 9414 89
all 9415
imp 9416 89
imp 9412 9417
imp 2968 9418
spec 210 6 879
spec 9419 283 9420
mp 2911 9421 879
mp 9396 9422 879
mp 9402 879 9423
+ 288 6
= 9425 168
spec 9405 1 879
+ 568 168
= 9428 1
s 289
s 3760
= 9431 193
refl 9430
law 9433
subst 9432 289 17 879 9434
addS 288 5
law 9436
subst 9429 9430 168 9435 9437
mp 9426 9427 9438
intro 9439
mp 9407 9424 9440
intro 9441
mp 9410 9411 9442
intro 9443
mp 9394 879 9444
intro 9445
+ 571 0
= 9447 283
imp 9448 89
all 9449
imp 9450 89
imp 9451 89
imp 4530 9452
imp 9453 89
spec 9392 0 879
spec 220 112 879
mp 4530 879 9456
* 283 193
+ 9458 0
= 9459 168
spec 9449 193 879
+ 4212 0
= 9462 1
+ 288 283
= 4052 1
+ 64 1
+ 64 168
= 9466 9467
= 1 561
= 1 168
refl 6
law 9471
subst 9470 6 283 879 9472
refl 283
law 9474
subst 9469 283 6 9473 9475
+ 58 6
refl 9477
law 9478
subst 9468 6 283 9476 9479
subst 9465 9425 168 9438 9480
mulS 283 1
law 9482
add0 9458
law 9484
subst 9463 9458 9464 9483 9485
subst 9463 9464 168 9481 9486
mp 9460 9461 9487
intro 9488
mp 9451 9457 9489
intro 9490
mp 9454 9455 9491
intro 9492
mp 9394 879 9493
intro 9494
mp 9396 9446 9495
intro 9496
dne 9497
mp 9394 879 9498
intro 9499
gen 9500
mp 292 9383 9501
intro 9502
dne 9503
intro 9504
mp 295 879 3941
intro 9506
dne 9507
mp 287 9505 9508
mp 9377 879 9509
intro 9510
gen 9511
mp 298 879 9512
intro 9513
dne 9514
intro 9515
gen 9516
mp 9321 9366 9517
gen 9518
mp 301 9309 9519
intro 9520
= 8 283
imp 9522 89
all 9523
imp 9524 89
imp 9525 268
imp 229 9526
all 9527
imp 9528 272
imp 9529 89
imp 9530 89
imp 229 9531
imp 9532 89
imp 9533 89
all 9534
imp 9535 89
imp 280 9536
all 9537
imp 1141 268
imp 229 9539
all 9540
imp 9541 200
imp 9542 89
imp 9543 89
imp 229 9544
imp 9545 89
imp 9546 89
all 9547
imp 9548 89
ind 280
= 59 168
imp 9551 89
all 9552
imp 9553 89
imp 1141 9554
imp 229 9555
all 9556
imp 102 89
imp 9557 9558
imp 9559 89
imp 9560 89
imp 220 9561
imp 9562 89
spec 9547 193 879
= 216 0
imp 9565 89
all 9566
imp 9567 89
spec 181 0 879
imp 108 229
imp 225 9570
all 9571
spec 125 51 879
spec 9572 1 9573
spec 9571 0 9574
mp 229 9575 879
mp 1141 9576 879
mp 9568 9569 9577
intro 9578
dne 9579
intro 9580
intro 9581
gen 9582
mp 9557 879 9583
mp 102 9584 3565
intro 9585
mp 9560 9347 9586
intro 9587
mp 9563 9564 9588
intro 9589
mp 9549 9550 9590
= 8 561
imp 9592 89
all 9593
imp 9594 89
imp 9595 268
imp 229 9596
all 9597
imp 635 89
imp 9598 9599
imp 9600 89
imp 9601 89
imp 229 9602
imp 9603 89
imp 9604 89
all 9605
imp 9606 89
* 5 168
= 216 9608
imp 9609 89
all 9610
imp 9611 89
* 17 283
= 59 9613
imp 9614 89
all 9615
imp 9616 89
imp 9525 9617
imp 229 9618
all 9619
= 113 9608
imp 9621 89
all 9622
imp 9623 89
imp 9624 89
imp 9620 9625
imp 9626 89
imp 9627 89
imp 9612 9628
imp 9629 89
spec 9605 8883 879
= 216 168
imp 9632 89
all 9633
imp 9634 89
spec 236 1 879
spec 235 6 9636
mp 229 9637 879
spec 220 5 879
mp 9635 9638 9639
mp 9612 879 9640
imp 9470 89
= 70 112
imp 9643 89
all 9644
imp 9645 89
= 70 148
imp 9647 89
all 9648
imp 9649 89
imp 9646 9650
spec 249 1 879
spec 248 5 9652
spec 9651 168 9653
imp 363 416
imp 229 9655
spec 9656 1 879
mp 229 9657 879
spec 251 17 6896
spec 209 168 4319
mp 9525 9660 879
mp 9642 9661 879
mp 287 9659 9662
mp 264 9658 9663
mp 268 9654 9664
mp 9617 879 9665
intro 9666
= 64 9608
spec 9615 5 879
= 7021 9613
subst 3782 1 168 879 3906
* 1 283
= 288 9672
spec 66 168 879
spec 9673 5 9674
subst 9670 168 1 9671 9675
mp 9668 9669 9676
intro 9677
mp 9617 879 9678
intro 9679
mp 9642 9667 9680
intro 9681
dne 9682
intro 9683
intro 9684
gen 9685
mp 9620 879 9686
= 8 9608
imp 9688 89
all 9689
imp 9690 89
spec 2027 1 2029
spec 4486 8883 9692
mp 121 9693 879
spec 259 1 879
spec 258 6 9695
mp 9635 9696 9639
mp 9691 9694 9697
mp 9624 9687 9698
intro 9699
mp 9627 9641 9700
intro 9701
mp 9630 9631 9702
intro 9703
intro 9704
mp 121 879 879
intro 9706
intro 9707
mp 273 879 9708
intro 9709
dne 9710
mp 121 9705 9711
intro 9712
mp 271 879 879
intro 9714
intro 9715
mp 273 879 9716
intro 9717
dne 9718
mp 271 9713 9719
intro 9720
mp 274 879 879
intro 9722
intro 9723
mp 276 879 9724
intro 9725
dne 9726
mp 274 9721 9727
intro 9728
mp 276 879 2872
intro 9730
dne 9731
mp 229 9729 9732
intro 9733
mp 277 9734 879
mp 9607 879 9735
intro 9736
gen 9737
mp 279 879 9738
intro 9739
dne 9740
intro 9741
gen 9742
mp 9538 9591 9743
gen 9744
mp 282 9521 9745
intro 9746
+ 5016 1
= 9748 69
imp 9749 89
all 9750
imp 9751 89
= 25 5016
imp 9753 89
all 9754
imp 9755 89
= 113 5870
imp 9757 89
all 9758
imp 9759 89
+ 5870 1
= 9761 5
imp 9762 89
all 9763
imp 9764 89
imp 9765 121
imp 9760 9766
spec 4487 5013 4488
spec 9767 59 9768
= 5 5013
spec 4326 5013 4327
= 1 5016
refl 5013
law 9773
subst 9772 5013 5 5039 9774
mp 9770 9771 9775
mp 9756 9769 9776
= 9761 148
imp 9778 89
all 9779
imp 9780 89
imp 229 9781
imp 1979 9782
= 147 5881
imp 9784 89
all 9785
imp 9786 89
imp 108 9787
imp 963 9788
all 9789
= 1691 112
imp 9791 89
all 9792
imp 9793 89
* 364 17
+ 9795 1
= 9796 148
imp 9797 89
all 9798
imp 9799 89
imp 108 9800
imp 9794 9801
all 9802
all 9803
spec 157 5 879
spec 9804 5 9805
spec 9790 51 9806
spec 9783 1 9807
mp 1968 9808 2905
mp 229 9809 879
mp 9752 9777 9810
intro 9811
gen 9812
gen 9813
mp 260 9747 9814
intro 9815
+ 7635 1
= 9817 7633
imp 9818 89
all 9819
imp 9820 89
= 5748 18
imp 9822 89
all 9823
imp 9824 89
imp 9825 4484
all 9826
spec 166 5 879
spec 9827 1 9828
spec 164 51 9829
= 169 7633
imp 9831 89
all 9832
imp 9833 89
= 9817 168
imp 9835 89
all 9836
imp 9837 89
+ 6033 1
= 9839 283
imp 9840 89
all 9841
imp 9842 89
= 9839 5
imp 9844 89
all 9845
imp 9846 89
imp 2968 9847
imp 9843 9848
+ 5194 1
= 9850 17
imp 9851 89
all 9852
imp 9853 89
= 9850 5
imp 9855 89
all 9856
imp 9857 89
imp 108 9858
imp 9854 9859
all 9860
spec 125 7633 879
spec 9861 6 9862
spec 9849 7665 9863
= 7633 6
imp 7637 9847
spec 110 7633 879
spec 9866 6 9867
subst 9470 6 5181 7654 9472
subst 7637 5181 6 9869 7634
mp 9865 9868 9870
mp 9838 9864 9871
= 7 7633
imp 9873 89
all 9874
imp 9875 89
= 665 168
imp 9877 89
all 9878
imp 9879 89
imp 186 2968
imp 9880 9881
spec 2981 193 2982
spec 9882 7665 9883
mp 173 9884 879
= 193 7665
imp 7664 186
spec 110 193 879
spec 9887 7665 9888
subst 7668 7665 216 7667 7682
subst 7664 216 7665 9890 7684
mp 9886 9889 9891
mp 9876 9885 9892
mp 9834 9872 9893
mp 9821 9830 9894
intro 9895
gen 9896
gen 9897
mp 253 9816 9898
intro 9899
= 5527 348
imp 9901 89
all 9902
imp 9903 89
* 112 64
= 9905 69
spec 9902 64 879
* 127 5680
= 9908 1
* 238 5
* 5881 17
= 9911 7021
refl 9910
law 9913
subst 9912 238 17 879 9914
= 1 9911
spec 6390 1 6391
spec 5916 5 9917
subst 9916 9910 9905 9918 9914
subst 9909 9910 69 9915 9919
mp 9906 9907 9920
intro 9921
mp 9904 879 9922
intro 9923
gen 9924
mp 241 879 9925
intro 9926
dne 9927
intro 9928
gen 9929
gen 9930
gen 9931
mp 250 9900 9932
intro 9933
+ 7193 1
= 9935 69
imp 9936 89
all 9937
imp 9938 89
= 216 7193
imp 9940 89
all 9941
imp 9942 89
= 9935 5
imp 9944 89
all 9945
imp 9946 89
imp 9947 229
imp 9943 9948
spec 9572 7193 9573
spec 9949 59 9950
= 51 7193
= 51 1
imp 9953 229
spec 110 51 879
spec 9954 7193 9955
= 1 7193
refl 7193
law 9958
subst 9957 7193 51 7208 9959
mp 9952 9956 9960
mp 9943 9951 9961
= 9935 148
imp 9963 89
all 9964
imp 9965 89
imp 229 9966
imp 493 9967
= 2094 5881
imp 9969 89
all 9970
imp 9971 89
imp 108 9972
imp 359 9973
all 9974
spec 2110 5 2111
spec 9975 51 9976
spec 9968 1 9977
mp 225 9978 879
mp 229 9979 879
mp 9939 9962 9980
intro 9981
intro 9982
gen 9983
gen 9984
mp 237 9934 9985
intro 9986
imp 97 220
spec 175 0 879
spec 9988 1 9989
mp 97 9990 6668
gen 9991
mp 221 9987 9992
intro 9993
spec 2981 1 2982
spec 6662 5 9995
spec 3346 1 3347
mp 108 9997 879
mp 187 9998 879
mp 186 9996 9999
mp 204 10000 879
mp 2959 2960 10001
intro 10002
dne 10003
intro 10004
intro 10005
gen 10006
gen 10007
mp 215 9994 10008
intro 10009
mp 192 9198 879
= 562 112
imp 10012 89
all 10013
imp 10014 89
spec 10013 1 879
+ 561 5
= 10017 1
= 1 133
refl 135
law 10020
subst 10019 135 17 879 10021
subst 4830 17 135 10022 4837
= 10017 128
+ 51 2674
+ 112 193
+ 127 6
= 1 10027
= 10027 1
+ 112 216
+ 127 5181
= 10031 1
+ 51 113
+ 51 2465
= 10034 216
spec 5419 1 5420
refl 10033
law 10037
subst 10035 113 2674 10036 10038
+ 127 216
+ 51 128
= 10040 10041
spec 5431 51 5432
spec 10042 1 10043
subst 10032 10033 10025 10039 10044
= 10027 128
refl 10026
law 10047
subst 10046 193 216 7684 10048
subst 10029 10030 10025 10045 10049
subst 10028 10026 10025 10050 10048
+ 5825 1
+ 5162 5
= 10053 1
+ 5162 1
= 10055 10041
spec 7068 112 7069
spec 10056 1 10057
subst 10054 10033 10025 10039 10058
= 10017 13
refl 665
law 10061
subst 10060 283 5825 6051 10062
subst 10018 10052 10025 10059 10063
subst 10018 10025 10026 10051 10064
subst 10024 193 5 8436 10065
subst 10018 135 17 10023 10066
mp 6657 10016 10067
intro 10068
mp 10015 879 10069
intro 10070
gen 10071
mp 196 10011 10072
intro 10073
dne 10074
mp 6660 879 10075
intro 10076
= 112 113
= 1 6037
refl 7640
law 10080
subst 10079 7640 17 8054 10081
subst 10078 0 1 9204 10082
subst 2033 25 5 879 10083
mp 37 879 10084
intro 10085
dne 10086
mp 6660 879 10087
intro 10088
mp 192 10077 10089
intro 10090
dne 10091
mp 6660 879 10092
intro 10093
gen 10094
mp 107 879 10095
intro 10096
dne 10097
intro 10098
intro 10099
gen 10100
gen 10101
mp 211 10010 10102
intro 10103
imp 186 89
= 8 168
imp 10106 89
all 10107
imp 10108 89
imp 10105 10109
all 10110
imp 206 10111
all 10112
imp 97 89
imp 10114 1141
all 10115
ind 206
mp 97 879 6668
intro 10118
dne 10119
intro 10120
gen 10121
mp 10116 10117 10122
= 25 283
imp 10124 89
all 10125
imp 10126 89
spec 175 1 879
spec 174 17 10128
imp 9599 363
spec 10130 1 879
= 562 6
imp 10132 89
all 10133
imp 10134 89
imp 635 10135
spec 175 17 879
spec 10136 1 10137
mp 121 10138 879
subst 2978 193 5 8436 10139
mp 6660 879 10140
intro 10141
mp 272 10131 10142
mp 264 10129 10143
subst 9595 193 5 8436 10144
mp 10127 879 10145
intro 10146
gen 10147
mp 196 10011 10148
intro 10149
dne 10150
mp 10109 879 10151
intro 10152
spec 97 6 879
subst 9525 0 1 9204 10154
mp 10109 879 10155
intro 10156
mp 192 10153 10157
intro 10158
dne 10159
intro 10160
gen 10161
intro 10162
gen 10163
mp 10113 10123 10164
mp 207 10104 10165
intro 10166
= 193 0
imp 10168 89
= 6 193
imp 10170 89
all 10171
imp 10172 89
imp 10169 10173
imp 198 10174
all 10175
= 0 0
imp 10177 89
= 0 193
imp 10179 89
all 10180
imp 10181 89
imp 10178 10182
ind 198
refl 0
law 10185
mp 10177 879 10186
intro 10187
dne 10188
intro 10189
mp 10183 10184 10190
= 193 193
spec 10171 1 879
refl 193
law 10194
mp 10192 10193 10195
intro 10196
intro 10197
intro 10198
gen 10199
mp 10176 10191 10200
mp 199 10167 10201
intro 10202
mp 186 9996 879
spec 110 1 879
spec 109 5 10205
subst 3377 5 1 879 3379
mp 3782 10206 10207
mp 204 10204 10208
mp 2959 2960 10209
intro 10210
intro 10211
gen 10212
gen 10213
mp 190 10203 10214
intro 10215
nz 1
law 10217
+ 5 193
= 10219 7638
+ 1 6
= 10221 7670
= 6 0
imp 10222 10223
+ 1 168
= 10225 13
= 168 5
imp 10226 10227
all 10228
spec 46 193 879
spec 10229 0 10230
spec 10224 5 10231
+ 17 6
= 10233 1
= 1 7640
refl 7638
law 10236
subst 10235 7638 5 7644 10237
subst 7616 5 7638 10238 879
+ 17 5181
= 10240 1
+ 17 216
= 10242 7626
spec 5272 51 5273
spec 10243 1 10244
subst 10241 6517 7613 7624 10245
= 10233 25
refl 10219
law 10248
subst 10247 193 216 7684 10249
subst 10234 6516 7613 10246 10250
subst 10234 7613 7 7659 10251
subst 10234 7 7638 10239 10252
mp 10220 10232 10253
mp 10168 10218 10254
mp 89 879 10255
intro 10256
gen 10257
mp 179 879 10258
intro 10259
dne 10260
intro 10261
gen 10262
mp 182 10216 10263
intro 10264
spec 9878 1 879
+ 283 5
= 10267 193
= 1 135
refl 25
law 10270
subst 10269 25 5 879 10271
subst 3377 5 25 10272 3379
= 10267 1
+ 51 42
s 25
s 135
= 1 10277
= 10277 1
+ 42 51
+ 814 51
= 10281 1
+ 1 7617
spec 6518 17 6520
+ 1 7635
+ 5 6033
= 10286 8
refl 10285
law 10288
subst 10287 7635 7617 8049 10289
+ 814 1
= 10291 5270
spec 22 17 4962
spec 10292 51 10293
subst 10282 10285 10283 10290 10294
subst 10282 10283 10275 10284 10295
s 42
= 1 10281
+ 42 0
s 10299
+ 814 0
s 10301
= 10302 193
add0 42
law 10304
refl 10300
law 10306
subst 10303 10299 42 10305 10307
addS 42 0
law 10309
subst 10282 10300 10297 10308 10310
refl 10280
law 10312
subst 10298 10280 10297 10311 10313
= 10277 193
spec 2675 1 2676
refl 10276
law 10317
subst 10315 25 42 10316 10318
subst 10279 10297 10280 10314 10319
subst 10279 10280 10275 10296 10320
subst 10278 10276 10275 10321 10318
+ 5825 5
= 10323 1
+ 51 135
= 10325 216
refl 7626
law 10327
subst 10326 25 42 10316 10328
= 10052 10033
spec 7068 17 7069
spec 10330 1 10331
subst 10324 7626 10275 10329 10332
= 10267 13
refl 169
law 10335
subst 10334 168 7617 8064 10336
subst 10274 7625 10275 10333 10337
subst 10274 10275 10276 10322 10338
subst 10268 25 5 10273 10339
mp 170 10266 10340
intro 10341
mp 9880 879 10342
intro 10343
gen 10344
mp 107 879 10345
intro 10346
dne 10347
intro 10348
gen 10349
gen 10350
mp 176 10265 10351
intro 10352
spec 130 1 879
+ 113 5
= 10355 18
= 5748 113
= 2465 112
imp 10357 10358
= 2301 8
= 2300 5
imp 10360 10361
all 10362
spec 40 113 879
spec 10363 17 10364
spec 10359 5 10365
+ 2465 17
= 10367 1
+ 1 814
+ 133 5
= 1 10370
= 10370 1
+ 1846 5
= 10373 1
+ 5 2674
spec 32 112 5288
+ 17 2465
= 10377 25
refl 5270
law 10379
subst 10378 113 2674 10036 10380
+ 17 128
= 1969 10382
spec 4919 112 4920
spec 10383 1 10384
subst 10374 5270 10375 10381 10385
subst 10374 10375 10369 10376 10386
= 10370 13
spec 5419 5 5420
refl 159
law 10390
subst 10388 135 814 10389 10391
subst 10372 10291 10369 10387 10392
subst 10371 159 10369 10393 10391
+ 2674 5
+ 1474 17
= 10396 1
+ 1 135
+ 5 133
= 10399 8
refl 10398
law 10401
subst 10400 135 814 10389 10402
+ 1474 1
= 10404 5440
spec 22 112 4962
spec 10405 5 10406
subst 10397 10398 10369 10403 10407
= 10367 42
refl 10355
law 10410
subst 10409 113 2674 10036 10411
subst 10368 10395 10369 10408 10412
subst 10368 10369 159 10394 10413
subst 10368 159 18 879 10414
mp 10356 10366 10415
mp 114 10354 10416
intro 10417
mp 132 879 10418
intro 10419
gen 10420
mp 162 879 10421
intro 10422
dne 10423
intro 10424
gen 10425
gen 10426
gen 10427
mp 167 10353 10428
intro 10429
* 364 112
+ 10431 1
= 10432 146
imp 10433 89
all 10434
imp 10435 89
* 512 127
+ 10437 1
= 10438 10431
imp 10439 89
all 10440
imp 10441 89
+ 5656 5527
+ 10431 10443
= 10444 146
spec 10440 10443 879
+ 5681 64
+ 10437 10447
= 10448 6174
= 1 4799
refl 475
law 10451
subst 10450 475 127 879 10452
subst 3728 127 475 10453 3730
* 4799 5
+ 5681 10455
+ 10437 10456
* 4799 1
= 10457 10458
= 1 2465
refl 113
law 10461
subst 10460 113 17 879 10462
subst 4830 17 113 10463 4837
= 10457 1
+ 5656 5796
+ 4843 10466
+ 64 10467
* 475 113
* 4799 2465
= 1 10470
= 10470 1
+ 5 364
* 10473 2674
+ 17 512
* 10475 1474
= 10476 1
+ 64 5656
+ 4843 5796
+ 10478 10479
+ 5680 5681
* 127 512
+ 4862 10482
+ 10481 10483
= 10484 1
+ 5656 10479
+ 64 10486
+ 5681 10483
+ 5680 10488
= 10489 5699
+ 5681 4889
+ 4862 7053
= 10491 10492
spec 8108 4843 8109
spec 10493 5796 10494
refl 10487
law 10496
subst 10490 10486 10467 10495 10497
+ 10481 1
+ 5680 7053
= 10499 10500
spec 5816 5656 5817
spec 10501 10479 10502
subst 10485 10487 10468 10498 10503
* 5 2674
* 364 2674
+ 10505 10506
* 17 1474
* 512 1474
+ 10508 10509
= 10510 1
+ 10478 10506
+ 10481 10509
= 10513 10499
= 10509 1
+ 5178 10431
+ 5500 10437
= 10517 1
+ 4843 10431
+ 4862 10437
= 10520 4889
spec 5507 112 5508
refl 10519
law 10523
subst 10521 10431 5796 10522 10524
+ 1 10437
= 10517 10526
refl 10516
law 10528
subst 10527 5178 4843 5509 10529
subst 10518 10519 10479 10525 10530
* 512 8
+ 5500 5506
= 10532 10533
* 519 8
* 519 5
+ 10536 8252
= 10535 10537
all 10538
spec 74 364 879
spec 10539 1 10540
spec 10534 112 10541
subst 10515 10516 10479 10531 10542
refl 10512
law 10544
subst 10514 10506 10479 10543 10545
+ 1 10509
= 10510 10547
= 10508 1
+ 59 5656
+ 69 5681
= 10551 7928
refl 10550
law 10553
subst 10552 59 64 7113 10554
spec 5030 1 5031
spec 72 112 10556
subst 10549 10550 10478 10555 10557
refl 10507
law 10559
subst 10548 10505 10478 10558 10560
subst 10511 10512 10480 10546 10561
* 10475 1
+ 70 5506
= 10563 10564
* 135 1
+ 238 59
= 10566 10567
all 10568
spec 80 5 879
spec 10569 364 10570
spec 10565 2674 10571
subst 10477 10507 10480 10562 10572
subst 10477 10480 10468 10504 10573
* 10473 113
* 10475 2465
= 10576 10563
refl 10575
law 10578
subst 10577 113 2674 10036 10579
* 1 2465
= 10470 10581
spec 5124 5 5125
refl 10469
law 10584
subst 10582 475 10473 10583 10585
subst 10472 10575 10474 10580 10586
subst 10472 10474 10468 10574 10587
subst 10471 10469 10468 10588 10585
+ 4843 5656
+ 64 10590
+ 5796 10591
+ 4862 5681
+ 5680 10593
+ 10482 10594
= 10595 1
+ 5796 10590
+ 64 10597
+ 10482 10593
+ 5680 10599
= 10600 5699
= 10599 1
+ 5796 5656
+ 4843 10603
+ 10482 5681
+ 4862 10605
= 10606 4889
+ 10482 1
+ 1 10482
= 10608 10609
spec 15 5796 879
spec 10610 5656 10611
refl 10604
law 10613
subst 10607 10603 10466 10612 10614
+ 10482 4889
+ 4862 10608
= 10616 10617
* 364 519
+ 10619 8
+ 10619 1
+ 5 10621
= 10620 10622
all 10623
spec 34 5796 879
spec 10624 4843 10625
spec 10618 5656 10626
subst 10602 10604 10467 10615 10627
refl 10598
law 10629
subst 10601 10597 10467 10628 10630
+ 10482 5699
+ 5680 10608
= 10632 10633
spec 10624 64 10625
spec 10634 10590 10635
subst 10596 10598 10468 10631 10636
* 475 1
+ 5656 10638
+ 5796 10639
+ 10482 10456
= 10641 10608
= 10456 1
+ 64 4843
+ 5656 10644
+ 5680 4862
+ 5681 10646
= 10647 1
+ 5656 4843
+ 64 10649
+ 5681 4862
+ 5680 10651
= 10652 5699
spec 7929 4843 7930
refl 10650
law 10655
subst 10653 10649 10590 10654 10656
+ 5681 5699
= 10658 10500
spec 8108 64 8109
spec 10659 4843 10660
subst 10648 10650 10591 10657 10661
= 10456 7053
= 10455 1
* 10473 1
* 10475 5
= 10666 1
+ 59 5178
+ 69 5500
= 10669 1
+ 64 5178
+ 5680 5500
= 10672 5699
refl 10671
law 10674
subst 10673 5178 4843 5509 10675
= 10669 5513
refl 10668
law 10678
subst 10677 59 64 7113 10679
subst 10670 10671 10644 10676 10680
spec 10565 1 10571
subst 10667 10668 10644 10681 10682
= 10455 64
refl 10638
law 10685
subst 10684 475 10473 10583 10686
subst 10664 10665 10644 10683 10687
refl 10639
law 10689
subst 10663 10638 10644 10688 10690
subst 10643 10645 10591 10662 10691
refl 10640
law 10693
subst 10642 10639 10591 10692 10694
+ 1 10456
= 10457 10696
+ 10431 10639
refl 10698
law 10699
subst 10697 10431 5796 10522 10700
subst 10465 10640 10592 10695 10701
subst 10465 10592 10468 10637 10702
subst 10465 10468 10469 10589 10703
subst 10459 113 17 10464 10704
subst 10449 475 127 10454 10705
mp 10445 10446 10706
intro 10707
mp 10442 879 10708
intro 10709
gen 10710
mp 116 879 10711
intro 10712
dne 10713
mp 10436 879 10714
intro 10715
gen 10716
mp 131 879 10717
intro 10718
dne 10719
intro 10720
intro 10721
gen 10722
gen 10723
gen 10724
gen 10725
mp 158 10430 10726
intro 10727
+ 364 112
+ 10729 1
= 10730 133
imp 10731 89
all 10732
imp 10733 89
+ 512 127
+ 10735 1
= 10736 10729
imp 10737 89
all 10738
imp 10739 89
+ 10729 8
= 10741 133
spec 10738 8 879
+ 10735 18
= 10744 2674
+ 4799 1
= 10744 10746
= 10744 1
+ 112 364
+ 5 10749
+ 1 10750
+ 475 113
+ 4799 2465
= 1 10753
= 10753 1
+ 10473 2674
+ 10475 1474
= 10757 1
+ 1 10749
+ 5 10759
spec 32 10749 5288
+ 364 2674
+ 5 10762
+ 512 1474
+ 17 10764
= 10765 25
= 10764 1
+ 1 10729
+ 5 10735
= 10769 8
spec 5124 112 5125
refl 10768
law 10772
subst 10770 10729 10749 10771 10773
+ 512 8
+ 5 1696
= 10775 10776
+ 519 8
+ 5 2183
= 10778 10779
all 10780
spec 34 364 879
spec 10781 1 10782
spec 10777 112 10783
subst 10767 10768 10759 10774 10784
refl 10763
law 10786
subst 10766 10762 10759 10785 10787
+ 10475 1
+ 17 1696
= 10789 10790
spec 4919 364 4920
spec 10791 2674 10792
subst 10758 10763 10760 10788 10793
subst 10758 10760 10751 10761 10794
+ 10473 113
+ 10475 2465
= 10797 10789
refl 10796
law 10799
subst 10798 113 2674 10036 10800
+ 1 2465
= 10753 10802
refl 10752
law 10804
subst 10803 475 10473 10583 10805
subst 10755 10796 10756 10801 10806
subst 10755 10756 10751 10795 10807
subst 10754 10752 10751 10808 10805
+ 10749 13
+ 127 512
+ 10811 4971
= 10812 1
+ 1 10473
+ 112 10814
+ 5 10475
+ 127 10816
= 10817 1
+ 112 10473
+ 1 10819
+ 127 10475
+ 5 10821
= 10822 8
+ 127 25
= 10824 10382
spec 5431 5 5432
spec 10825 364 10826
refl 10820
law 10828
subst 10823 10819 10750 10827 10829
spec 5441 10473 5442
subst 10818 10820 10751 10830 10831
+ 364 13
+ 112 10833
+ 512 4971
+ 127 10835
= 10836 128
= 10835 1
+ 1 475
+ 5 4799
= 10840 8
refl 10839
law 10842
subst 10841 475 10473 10583 10843
spec 10777 5 10783
subst 10838 10839 10814 10844 10845
refl 10834
law 10847
subst 10837 10833 10814 10846 10848
+ 10811 1
+ 127 1696
= 10850 10851
+ 475 1
= 10853 5428
all 10854
spec 23 112 879
spec 10855 364 10856
spec 10852 13 10857
subst 10813 10834 10815 10849 10858
subst 10813 10815 10751 10832 10859
+ 10749 8
+ 10811 18
= 10862 10850
refl 10861
law 10864
subst 10863 8 13 5230 10865
+ 1 18
= 10744 10867
refl 10741
law 10869
subst 10868 10729 10749 10771 10870
subst 10748 10861 10810 10866 10871
subst 10748 10810 10751 10860 10872
subst 10748 10751 10752 10809 10873
subst 10747 113 17 10464 10874
subst 10745 475 127 10454 10875
mp 10742 10743 10876
intro 10877
mp 10740 879 10878
intro 10879
gen 10880
mp 116 879 10881
intro 10882
dne 10883
mp 10734 879 10884
intro 10885
gen 10886
mp 131 879 10887
intro 10888
dne 10889
intro 10890
intro 10891
gen 10892
gen 10893
gen 10894
gen 10895
mp 145 10728 10896
intro 10897
= 5439 17
spec 9792 8 879
+ 364 18
= 10901 1
= 10901 13
= 1 2300
subst 10904 2465 112 879 2472
refl 112
law 10906
subst 6855 112 2465 10905 10907
+ 1 1474
+ 2300 5
= 1 10910
= 10910 1
+ 2671 5
= 10913 1
+ 5 3762
spec 32 127 5288
+ 17 475
= 10917 25
spec 5195 1 5196
refl 5440
law 10920
subst 10918 128 3762 10919 10921
+ 2671 1
+ 17 1691
= 10923 10924
spec 4919 127 4920
spec 10925 1 10926
subst 10914 5440 10915 10922 10927
subst 10914 10915 10909 10916 10928
= 10910 13
spec 5195 5 5196
refl 5748
law 10932
subst 10930 2465 1474 10931 10933
subst 10912 10404 10909 10929 10934
subst 10911 5748 10909 10935 10933
+ 127 13
+ 364 4971
= 10938 1
+ 5 2300
= 10940 8
refl 10802
law 10942
subst 10941 2465 1474 10931 10943
all 10777
spec 34 127 879
spec 10945 1 10946
spec 5430 5 10947
subst 10939 10802 10909 10944 10948
= 10901 1691
refl 5439
law 10951
subst 10950 8 13 5230 10952
subst 10902 10937 10909 10949 10953
subst 10902 10909 5748 10936 10954
subst 10903 2465 112 10908 10955
subst 10902 113 17 10464 10956
mp 10899 10900 10957
intro 10958
mp 9794 879 10959
intro 10960
gen 10961
mp 116 879 10962
intro 10963
dne 10964
mp 4484 879 10965
intro 10966
gen 10967
mp 116 879 10968
intro 10969
dne 10970
intro 10971
intro 10972
gen 10973
gen 10974
gen 10975
mp 126 10898 10976
intro 10977
= 7638 1
spec 106 0 879
= 7640 1
subst 10981 5 1 879 7644
mp 10979 10980 10982
intro 10983
intro 10984
gen 10985
gen 10986
mp 111 10978 10987
intro 10988
= 7665 193
spec 100 51 879
= 1 6
subst 10992 193 216 7684 10195
subst 7669 216 193 10993 7667
mp 10990 10991 10994
intro 10995
gen 10996
mp 103 10989 10997
intro 10998
spec 95 1 879
spec 3 1 879
mp 3 11000 11001
intro 11002
gen 11003
mp 98 10999 11004
intro 11005
= 7670 1
spec 90 0 879
mp 11007 11008 7674
intro 11009
gen 11010
mp 93 11006 11011
intro 11012
* 69 193
* 5 193
* 17 11015
= 11014 11016
imp 84 11017
all 11018
* 59 0
* 1 0
* 5 11021
= 11020 11022
ind 84
* 69 0
= 11025 1
* 5 0
* 17 0
= 11028 70
= 1 11027
mul0 1
law 11031
refl 11021
law 11033
subst 11030 11021 0 11032 11034
refl 11027
law 11036
subst 11029 0 11021 11035 11037
= 1 11028
mul0 5
law 11040
subst 11039 11027 0 11041 11037
subst 1078 11027 11022 11038 11042
mul0 59
law 11044
subst 11026 0 11022 11043 11045
mp 11023 11024 11046
* 348 6
= 11048 1
+ 82 69
* 348 5
+ 11051 348
= 11052 1
+ 83 69
+ 8358 348
= 11055 1
+ 59 5
* 17 11057
+ 69 17
* 112 11059
= 11060 238
* 17 6
= 1 11062
mulS 5 1
law 11064
refl 11015
law 11066
subst 11063 11015 11057 11065 11067
refl 11058
law 11069
subst 11061 11057 11015 11068 11070
= 1 11060
+ 69 1
* 112 11073
+ 8358 238
= 11074 11075
spec 5884 59 5885
spec 11076 5 11077
subst 11072 11058 11054 11078 11070
subst 11056 11058 11016 11071 11079
= 11052 7418
refl 11050
law 11082
subst 11081 82 83 879 11083
subst 11053 11054 11016 11080 11084
mulS 69 1
law 11086
subst 11049 11050 11016 11085 11087
intro 11088
gen 11089
mp 11019 11047 11090
gen 11091
gen 11092
mp 87 11013 11093
intro 11094
* 1980 5
= 11096 1
* 1 18
* 5 1980
= 11099 1
+ 7021 64
+ 5656 5680
= 11102 1
+ 70 64
+ 148 5680
+ 148 1
= 11105 11106
spec 66 1 879
spec 65 5 11108
refl 11104
law 11110
subst 11107 64 59 11109 11111
+ 1 5680
= 11102 11113
spec 65 17 11108
refl 11101
law 11116
subst 11114 7021 70 11115 11117
subst 11103 11104 77 11112 11118
* 5 113
+ 5656 59
= 11120 11121
spec 73 17 5067
spec 11122 5 11123
subst 11100 11101 77 11119 11124
* 1980 1
* 1 1980
= 11126 11127
spec 66 18 879
spec 11128 1 11129
subst 11097 11098 77 11125 11130
gen 11131
gen 11132
gen 11133
mp 81 11095 11134
intro 11135
* 17 10219
* 17 193
+ 69 11138
= 11137 11139
imp 72 11140
all 11141
* 5 7670
+ 59 11027
= 11143 11144
ind 72
* 17 7638
= 11147 1
= 69 1
+ 59 0
+ 69 0
= 11151 11073
refl 11150
law 11153
subst 11152 0 11027 11042 11154
= 1 11151
add0 59
law 11157
subst 11156 11150 59 11158 11154
subst 11149 11150 11144 11155 11159
= 11147 70
refl 11143
law 11162
subst 11161 7670 1 7674 11163
subst 11148 59 11144 11160 11164
mp 11145 11146 11165
* 112 10233
= 11167 1
* 17 9
s 18
* 112 11170
= 11171 1
+ 68 17
* 112 18
+ 11174 112
= 11175 1
+ 71 17
+ 348 148
+ 11178 112
= 11179 1
+ 70 17
+ 69 11181
+ 148 112
+ 348 11183
+ 348 1
= 11184 11185
* 112 6
= 1 11187
mulS 17 1
law 11189
refl 11138
law 11191
subst 11188 11138 11181 11190 11192
refl 11182
law 11194
subst 11186 11181 11138 11193 11195
+ 11178 1
+ 348 11106
= 11197 11198
+ 5651 5
+ 11200 1
+ 5651 8
= 11201 11202
all 11203
spec 23 69 879
spec 11204 70 11205
spec 11199 17 11206
subst 11180 11182 11139 11196 11207
= 11175 2674
refl 11173
law 11210
subst 11209 68 71 879 11211
subst 11176 11177 11139 11208 11212
mulS 17 8
law 11214
subst 11172 11173 11139 11213 11215
= 11167 238
addS 5 1
law 11218
refl 11137
law 11220
subst 11217 10219 9 11219 11221
subst 11168 11169 11139 11216 11222
intro 11223
gen 11224
mp 11142 11166 11225
gen 11226
gen 11227
mp 75 11136 11228
intro 11229
= 11015 9224
imp 65 11231
all 11232
= 11021 48
ind 65
= 11027 1
* 0 5
= 1 11237
spec 49 1 879
refl 48
law 11240
subst 11238 48 0 11239 11241
subst 11236 0 48 11242 11032
mp 11234 11235 11243
= 11062 1
= 11059 1
+ 64 5
* 6 17
= 1 11248
spec 62 1 879
spec 61 5 11250
refl 9224
law 11252
subst 11249 9224 11247 11251 11253
= 11059 42
refl 11057
law 11256
subst 11255 59 64 879 11257
subst 11246 11247 9224 11254 11258
subst 11245 11057 9224 11259 11065
intro 11260
gen 11261
mp 11233 11244 11262
gen 11263
mp 67 11230 11264
intro 11265
* 6 193
+ 11015 193
= 11267 11268
imp 61 11269
all 11270
+ 11021 0
= 9348 11272
ind 61
= 9352 1
+ 11027 0
= 1 11276
add0 11021
law 11278
refl 11272
law 11280
subst 11277 11272 11021 11279 11281
subst 1078 11021 11272 11282 11035
subst 11275 0 11272 11283 9356
mp 11273 11274 11284
* 168 6
= 11286 1
+ 7893 168
= 11288 1
+ 60 6
+ 69 5
+ 11291 168
= 11292 1
+ 60 5
s 11294
+ 11291 17
s 11296
= 11297 1
+ 11057 1
s 11299
+ 11059 5
s 11301
= 11302 1
+ 11057 193
+ 11059 6
= 11305 10221
refl 11304
law 11307
subst 11306 11057 11015 11068 11308
= 1 11305
addS 11057 1
law 11311
subst 11310 11304 11300 11312 11308
subst 11303 11304 11268 11309 11313
= 11297 193
+ 11291 1
+ 11073 5
= 11316 11317
+ 445 1
+ 11185 5
= 11319 11320
all 11321
spec 29 59 879
spec 11322 1 11323
spec 11318 5 11324
refl 11295
law 11326
subst 11315 11294 11299 11325 11327
subst 11298 11300 11268 11314 11328
addS 60 5
law 11330
subst 11293 11295 11268 11329 11331
= 11288 10225
subst 11333 58 60 879 9479
subst 11289 11290 11268 11332 11334
mulS 6 1
law 11336
subst 11287 9477 11268 11335 11337
intro 11338
gen 11339
mp 11271 11285 11340
gen 11341
mp 63 11266 11342
intro 11343
* 51 193
= 11345 193
imp 56 11346
all 11347
* 51 0
= 11349 0
ind 56
mul0 51
law 11352
mp 11350 11351 11353
* 51 6
= 11355 1
+ 55 51
+ 5489 51
= 11358 1
+ 55 0
s 11360
+ 5489 0
s 11362
= 11363 1
s 55
s 5489
= 11366 193
refl 11365
law 11368
subst 11367 55 1 879 11369
= 11363 193
add0 55
law 11372
refl 11361
law 11374
subst 11371 11360 55 11373 11375
subst 11364 11365 193 11370 11376
addS 55 0
law 11378
subst 11359 11361 193 11377 11379
mulS 51 1
law 11381
subst 11356 11357 193 11380 11382
intro 11383
gen 11384
mp 11348 11354 11385
mp 57 11344 11386
intro 11387
= 5013 1
+ 11021 1
+ 11027 5
= 11391 1
= 11391 13
refl 11390
law 11394
subst 11393 11021 0 11032 11395
subst 11392 2 1 11001 11396
mulS 1 0
law 11398
subst 11389 11390 1 11397 11399
gen 11400
mp 54 11388 11401
intro 11402
* 0 193
= 11404 0
imp 49 11405
all 11406
* 0 0
= 11408 0
ind 49
mul0 0
law 11411
mp 11409 11410 11412
* 0 6
= 11414 1
+ 48 0
+ 11237 0
= 11417 1
add0 48
law 11419
subst 11418 48 0 879 11420
mulS 0 1
law 11422
subst 11415 11416 0 11421 11423
intro 11424
gen 11425
mp 11407 11413 11426
mp 50 11403 11427
intro 11428
= 113 25
imp 11430 3759
= 128 8
= 127 5
imp 11432 11433
all 11434
spec 40 17 879
spec 11435 5 11436
spec 11431 1 11437
= 135 1
spec 14 5 7666
subst 1873 13 8 11440 879
subst 11439 42 8 11441 10316
mp 36 11438 11442
intro 11443
gen 11444
gen 11445
gen 11446
mp 47 11429 11447
intro 11448
+ 17 193
= 11450 10219
imp 11451 37
imp 38 11452
all 11453
= 7638 7670
imp 11455 104
ind 38
subst 10981 7670 1 7674 879
subst 3343 7638 1 11458 10238
intro 11459
mp 11456 11457 11460
= 10276 9
inj 25 8
law 11463
+ 112 6
= 11465 1
subst 11466 10219 9 11219 879
= 1 11465
addS 17 1
law 11469
refl 11450
law 11471
subst 11468 11450 10276 11470 11472
subst 10279 11450 9 11467 11473
mp 11462 11464 11474
mp 36 879 11475
intro 11476
intro 11477
gen 11478
mp 11454 11461 11479
gen 11480
gen 11481
mp 41 11449 11482
intro 11483
+ 112 18
= 11485 1
+ 1980 5
= 11487 1
+ 4971 1
+ 17 112
+ 11490 1
= 11491 5726
spec 4919 17 4920
spec 11492 1 11493
= 11487 13
spec 2675 5 2676
refl 19
law 11497
subst 11495 18 4971 11496 11498
subst 11488 11489 31 11494 11499
= 1 11487
= 1981 5725
spec 5750 5 5751
spec 11502 1 11503
subst 11501 19 20 11504 11498
subst 11486 19 31 11500 11505
gen 11506
gen 11507
gen 11508
mp 35 11484 11509
intro 11510
+ 17 13
+ 135 17
= 1 11513
spec 5750 1 5751
spec 4918 5 11515
refl 26
law 11517
subst 11514 26 11512 11516 11518
= 11485 113
refl 20
law 11521
subst 11520 8 13 5230 11522
subst 11486 11512 26 11519 11523
subst 11488 20 26 11524 11504
gen 11525
gen 11526
gen 11527
mp 30 11511 11528
intro 11529
+ 18 193
+ 17 10219
= 11531 11532
imp 21 11533
all 11534
+ 8 0
+ 5 7670
= 11536 11537
ind 21
+ 18 0
= 11540 1
= 18 25
= 1 7638
refl 7670
law 11544
subst 11543 7670 1 7674 11545
refl 8
law 11547
subst 11542 1 7670 11546 11548
add0 8
law 11550
subst 11541 8 11537 11549 11551
mp 11538 11539 11552
+ 1980 6
= 11554 1
s 19
s 11487
= 11557 1
s 20
s 11485
= 11560 1
+ 17 9
+ 112 11170
= 11563 113
= 1 10233
subst 11565 10219 9 11219 10249
refl 11562
law 11567
subst 11564 9 10219 11566 11568
= 1 11563
addS 17 8
law 11571
subst 11570 11562 11559 11572 11568
subst 11561 11562 11532 11569 11573
= 11557 193
refl 11556
law 11576
subst 11575 19 20 879 11577
subst 11558 11559 11532 11574 11578
addS 18 1
law 11580
subst 11555 11556 11532 11579 11581
intro 11582
gen 11583
mp 11535 11553 11584
gen 11585
gen 11586
mp 24 11530 11587
intro 11588
= 10219 7608
imp 14 11590
all 11591
= 7670 2
ind 14
+ 0 5
= 1 11595
refl 2
law 11597
subst 11596 2 1 11001 11598
subst 10979 1 2 11599 7674
mp 11593 11594 11600
= 11170 1
s 13
= 1 7611
spec 11 1 879
spec 10 5 11605
subst 11604 7608 11603 11606 7686
= 11170 193
refl 9
law 11609
subst 11608 8 13 879 11610
subst 11602 11603 7608 11607 11611
subst 10234 9 7608 11612 11219
intro 11613
gen 11614
mp 11592 11601 11615
gen 11616
mp 16 11589 11617
intro 11618
+ 6 193
s 10219
= 11620 11621
imp 10 11622
all 11623
+ 193 0
= 11625 7671
ind 10
+ 6 0
= 11628 1
subst 10170 1 7670 11546 10195
add0 193
law 11631
subst 11629 193 7671 11630 11632
mp 11626 11627 11633
+ 168 6
= 11635 1
s 7
s 7614
= 11638 1
s 9
s 11170
= 11641 193
refl 11640
law 11643
subst 11642 9 10219 11566 11644
= 11638 193
refl 11637
law 11647
subst 11646 7 9 879 11648
subst 11639 11640 11621 11645 11649
addS 6 1
law 11651
subst 11636 11637 11621 11650 11652
intro 11653
gen 11654
mp 11624 11634 11655
gen 11656
mp 12 11619 11657
intro 11658
+ 0 193
= 11660 193
imp 3 11661
all 11662
+ 0 0
= 11664 0
ind 3
add0 0
law 11667
mp 11665 11666 11668
+ 0 6
= 11670 1
s 2
s 11595
= 11673 193
refl 11672
law 11675
subst 11674 2 1 879 11676
addS 0 1
law 11678
subst 11671 11672 193 11677 11679
intro 11680
gen 11681
mp 11663 11669 11682
mp 4 11659 11683"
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
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (n11 + n9)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + (n11 + n9))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n11 + (n5 * n10))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + (n11 + (n5 * n10)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n5) → False)) → False) → ((∀ n8 : Nat, (((n6 + n8) = n7) → False)) → False))))))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n7)))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n10)))) → (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (n11 + n9)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + (n11 + n9))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n11 + (n5 * n10))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + (n11 + (n5 * n10)))))))))))))) → ((∃ n8 : Nat, (((Nat.succ 0) + n8) = n5)) → (∃ n8 : Nat, ((n6 + n8) = n7))))))))))))))))) :=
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
