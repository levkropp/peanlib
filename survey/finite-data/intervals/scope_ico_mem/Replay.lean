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
v n0
+ 0 1
v n3
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n1
+ 3 9
v n2
= 10 11
imp 8 12
+ 3 1
= 14 0
imp 15 5
all 16
imp 17 5
z
= 9 19
imp 18 20
imp 21 5
imp 13 22
imp 23 5
s 9
+ 25 1
= 26 3
imp 27 5
all 28
imp 29 5
= 9 2
imp 31 5
imp 30 32
imp 33 5
imp 34 5
all 35
imp 36 5
= 2 9
imp 38 5
all 39
imp 40 5
imp 30 5
imp 41 42
imp 43 5
imp 37 44
imp 44 37
imp 46 5
imp 45 47
imp 48 5
imp 24 49
all 50
all 51
all 52
all 53"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n0
z
+ 0 1
= 2 0
all 3
+ 1 0
= 5 0
all 6
v n1
s 8
+ 9 0
+ 8 0
s 11
= 10 12
all 13
all 14
+ 0 8
= 11 16
all 17
all 18
v n2
+ 20 8
+ 21 0
+ 20 11
= 22 23
all 24
all 25
all 26
+ 20 0
+ 28 8
= 22 29
all 30
all 31
all 32
+ 8 28
= 23 34
all 35
all 36
all 37
= 28 11
= 20 8
imp 39 40
all 41
all 42
all 43
+ 0 20
= 45 16
imp 46 40
all 47
all 48
all 49
* 1 0
= 51 1
all 52
s 1
* 54 0
= 55 0
all 56
* 9 0
* 8 0
+ 59 0
= 58 60
all 61
all 62
* 0 8
= 59 64
all 65
all 66
* 20 11
* 20 8
* 20 0
+ 69 70
= 68 71
all 72
all 73
all 74
* 21 0
+ 70 59
= 76 77
all 78
all 79
all 80
= 5 8
bot
imp 82 83
all 84
imp 85 83
all 86
= 11 9
imp 88 83
all 89
imp 90 83
all 91
= 8 0
= 28 8
imp 94 83
all 95
imp 96 83
imp 93 97
all 98
all 99
v n3
+ 101 0
= 102 20
imp 103 83
all 104
imp 105 83
= 102 8
imp 107 83
all 108
imp 109 83
imp 97 110
imp 106 111
all 112
all 113
all 114
v n4
+ 116 0
= 117 101
imp 118 83
all 119
imp 120 83
+ 116 20
+ 122 0
+ 101 8
= 123 124
imp 125 83
all 126
imp 127 83
imp 97 128
imp 121 129
all 130
all 131
all 132
all 133
s 20
+ 135 0
= 136 9
imp 137 83
all 138
imp 139 83
imp 97 140
all 141
all 142
= 10 8
imp 144 83
all 145
imp 146 83
imp 147 83
all 148
= 0 1
imp 150 83
s 0
= 8 152
imp 153 83
all 154
imp 155 83
imp 151 156
all 157
imp 97 83
= 11 20
imp 160 83
all 161
imp 162 83
imp 159 163
all 164
all 165
imp 93 83
= 136 8
imp 168 83
all 169
imp 170 83
imp 167 171
imp 97 172
all 173
all 174
= 28 101
imp 176 83
all 177
imp 178 83
imp 179 160
imp 106 150
imp 181 83
imp 180 182
imp 183 83
imp 184 180
all 185
all 186
all 187
= 10 20
imp 189 83
all 190
imp 191 83
imp 159 192
all 193
all 194
imp 171 83
imp 196 163
all 197
all 198
= 101 8
= 20 0
+ 101 20
= 202 11
imp 201 203
imp 200 204
all 205
all 206
all 207
all 208
+ 54 0
= 152 210
all 211
* 1 20
+ 213 0
= 8 214
imp 93 215
all 216
all 217
all 218
v n6
v n5
+ 220 221
= 222 20
+ 116 101
= 224 8
* 220 0
+ 226 116
* 221 0
+ 228 101
+ 227 229
+ 70 8
= 230 231
imp 225 232
imp 223 233
all 234
all 235
all 236
all 237
all 238
all 239
all 240
= 28 21
imp 242 83
all 243
imp 244 83
all 245
all 246
s 202
+ 248 0
= 249 124
imp 250 83
all 251
imp 252 83
imp 171 253
all 254
all 255
all 256
imp 184 181
all 258
all 259
all 260
imp 253 171
all 262
all 263
all 264
= 117 8
imp 266 83
all 267
imp 268 83
= 10 101
imp 270 83
all 271
imp 272 83
imp 273 83
imp 269 274
imp 275 83
= 8 117
imp 277 83
imp 273 278
imp 279 83
imp 280 83
all 281
imp 282 83
imp 276 283
imp 283 276
hyp
+ 221 0
= 287 20
imp 288 83
all 289
imp 290 83
= 136 116
imp 292 83
all 293
imp 294 83
imp 295 83
imp 291 296
imp 297 83
= 117 221
imp 299 83
all 300
imp 301 83
imp 302 83
= 122 101
+ 220 0
= 305 8
imp 306 83
all 307
imp 308 83
= 0 20
refl 8
law 311
subst 310 8 117 286 312
+ 220 8
= 305 314
imp 315 83
all 316
imp 317 83
spec 246 116 286
spec 318 0 319
subst 309 117 8 313 320
mp 291 286 321
s 101
+ 323 0
= 324 8
imp 325 83
all 326
imp 327 83
+ 220 116
= 10 329
imp 330 83
all 331
imp 332 83
+ 220 20
s 334
+ 335 0
= 336 314
imp 337 83
all 338
imp 339 83
imp 171 340
v n7
+ 342 20
s 343
+ 344 0
+ 342 8
= 345 346
imp 347 83
all 348
imp 349 83
imp 171 350
all 351
spec 256 116 286
spec 352 0 353
spec 341 20 354
mp 273 355 286
subst 333 117 8 313 356
subst 328 122 101 286 357
mp 295 322 358
intro 359
intro 360
= 287 116
imp 362 83
all 363
imp 364 83
imp 365 304
= 20 1
imp 302 367
imp 368 83
imp 366 369
imp 370 83
= 305 221
imp 372 83
all 373
imp 374 83
imp 375 362
= 287 220
imp 377 83
all 378
imp 379 83
imp 380 150
imp 381 83
imp 376 382
imp 383 83
imp 384 376
= 28 220
imp 386 83
all 387
imp 388 83
= 11 221
imp 389 390
= 305 20
imp 392 83
all 393
imp 394 83
imp 395 150
imp 396 83
imp 391 397
imp 398 83
imp 399 391
all 400
spec 187 101 286
spec 401 116 402
spec 385 20 403
mp 371 404 286
s 221
+ 406 0
= 407 116
imp 408 83
all 409
imp 410 83
= 287 406
imp 412 83
all 413
imp 414 83
s 220
= 305 416
imp 417 83
all 418
imp 419 83
+ 416 0
= 421 8
imp 422 83
all 423
imp 424 83
imp 425 309
imp 420 426
+ 342 0
= 428 20
imp 429 83
all 430
imp 431 83
= 428 8
imp 433 83
all 434
imp 435 83
imp 97 436
imp 432 437
all 438
s 116
spec 114 116 286
spec 439 440 441
spec 427 101 442
spec 91 116 286
mp 415 443 444
= 287 8
imp 446 83
all 447
imp 448 83
imp 449 83
= 10 221
imp 451 83
all 452
imp 453 83
imp 450 454
spec 194 101 286
spec 455 116 456
mp 303 457 286
mp 411 445 458
mp 365 405 459
mp 304 361 460
mp 298 286 461
intro 462
spec 148 0 286
= 10 1
imp 465 83
all 466
imp 467 83
= 136 1
imp 469 83
all 470
imp 471 83
imp 86 171
imp 472 473
= 324 20
imp 475 83
all 476
imp 477 83
imp 97 328
imp 478 479
all 480
spec 114 152 286
spec 481 1 482
spec 474 0 483
imp 384 381
imp 399 396
all 486
spec 260 101 286
spec 487 116 488
spec 485 20 489
mp 371 490 286
mp 302 491 286
subst 171 20 1 492 286
mp 468 484 493
spec 86 0 286
mp 86 494 495
mp 147 464 496
intro 497
dne 498
mp 298 286 499
intro 500
mp 303 463 501
intro 502
dne 503
intro 504
mp 277 286 286
intro 506
intro 507
mp 279 286 508
intro 509
dne 510
mp 277 505 511
intro 512
mp 273 286 286
intro 514
intro 515
mp 279 286 516
intro 517
dne 518
mp 273 513 519
mp 298 286 520
intro 521
gen 522
mp 282 286 523
intro 524
dne 525
intro 526
mp 285 286 527
= 124 20
= 10 116
imp 530 83
all 531
imp 532 83
= 20 287
imp 534 83
imp 533 535
imp 536 83
imp 537 83
all 538
imp 539 83
spec 538 0 286
+ 221 8
s 542
+ 543 0
+ 221 101
= 544 545
imp 546 83
all 547
imp 548 83
imp 340 171
imp 350 171
all 551
spec 264 116 286
spec 552 0 553
spec 550 20 554
= 336 8
imp 556 83
all 557
imp 558 83
= 0 545
refl 122
law 561
subst 560 122 101 286 562
= 0 542
refl 117
law 565
subst 564 117 8 286 566
subst 454 8 117 567 286
subst 559 101 122 563 568
mp 549 555 569
mp 273 286 570
mp 277 571 567
intro 572
mp 280 541 573
intro 574
mp 540 286 575
intro 576
gen 577
mp 268 286 578
intro 579
dne 580
intro 581
imp 121 529
= 102 116
imp 584 83
all 585
imp 586 83
= 8 1
imp 587 588
imp 589 83
imp 583 590
imp 591 83
imp 365 118
imp 302 150
imp 594 83
imp 593 595
imp 596 83
imp 597 593
= 28 221
imp 599 83
all 600
imp 601 83
= 11 116
imp 602 603
imp 291 150
imp 605 83
imp 604 606
imp 607 83
imp 608 604
all 609
spec 187 20 286
spec 610 101 611
spec 598 8 612
mp 592 613 286
+ 440 0
= 615 101
imp 616 83
all 617
imp 618 83
= 117 440
imp 620 83
all 621
imp 622 83
= 407 8
imp 624 83
all 625
imp 626 83
imp 627 449
imp 415 628
imp 97 309
imp 395 630
all 631
spec 114 101 286
spec 632 323 633
spec 629 20 634
spec 91 101 286
mp 623 635 636
= 615 9
imp 638 83
all 639
imp 640 83
= 407 135
imp 642 83
all 643
imp 644 83
imp 171 627
imp 645 646
= 421 20
imp 648 83
all 649
imp 650 83
imp 97 425
imp 651 652
all 653
spec 114 323 286
spec 654 152 655
spec 647 20 656
= 407 9
imp 658 83
all 659
imp 660 83
imp 449 661
spec 142 101 286
spec 662 0 663
mp 269 664 286
mp 641 657 665
mp 273 666 286
mp 619 637 667
mp 121 614 668
mp 529 582 669
intro 670
mp 275 286 516
intro 672
dne 673
mp 273 671 674
intro 675
mp 269 286 286
intro 677
intro 678
mp 275 286 679
intro 680
dne 681
mp 269 676 682
intro 683
mp 284 528 684
intro 685
intro 686
gen 687
gen 688
gen 689
gen 690
intro 691
imp 163 83
spec 194 0 286
spec 193 8 694
+ 124 20
s 696
+ 697 0
= 698 696
imp 699 83
all 700
imp 701 83
spec 148 29 286
+ 248 8
+ 704 0
= 705 696
imp 706 83
all 707
imp 708 83
= 698 704
imp 710 83
all 711
imp 712 83
+ 122 101
s 714
+ 715 0
s 224
+ 717 20
= 716 718
imp 719 83
all 720
imp 721 83
+ 718 0
= 723 8
imp 724 83
all 725
imp 726 83
= 716 8
imp 728 83
all 729
imp 730 83
imp 727 731
imp 722 732
+ 545 116
s 734
+ 735 0
= 736 20
imp 737 83
all 738
imp 739 83
= 736 8
imp 741 83
all 742
imp 743 83
imp 97 744
imp 740 745
all 746
s 21
+ 748 0
s 29
spec 114 750 286
spec 747 749 751
spec 733 29 752
+ 750 1
= 754 749
spec 711 1 286
+ 697 1
= 757 0
* 54 8
* 54 20
+ 760 54
+ 759 761
+ 55 762
= 0 704
= 704 0
+ 51 762
* 1 8
+ 213 1
+ 767 768
+ 55 769
+ 766 770
+ 762 769
= 772 762
+ 1 54
= 774 54
* 54 101
+ 776 54
+ 760 777
* 1 101
+ 779 1
+ 213 780
+ 778 781
= 782 778
+ 51 778
+ 55 781
+ 784 785
+ 55 778
= 786 787
imp 783 788
imp 775 789
* 54 116
+ 791 54
+ 776 792
* 1 116
+ 794 1
+ 779 795
+ 793 796
= 797 8
+ 51 793
+ 55 796
+ 799 800
+ 55 8
= 801 802
imp 798 803
imp 775 804
all 805
= 774 20
* 54 221
+ 808 54
+ 791 809
* 1 221
+ 811 1
+ 794 812
+ 810 813
= 814 8
+ 51 810
+ 55 813
+ 816 817
= 818 231
imp 815 819
imp 807 820
all 821
all 822
* 54 220
+ 824 54
+ 808 825
+ 826 101
= 827 8
+ 51 826
+ 55 101
+ 829 830
= 831 231
imp 828 832
imp 807 833
all 834
all 835
all 836
+ 51 116
+ 838 830
= 839 231
imp 225 840
imp 807 841
all 842
all 843
all 844
all 845
+ 1 221
= 847 20
+ 838 229
= 849 231
imp 225 850
imp 848 851
all 852
all 853
all 854
all 855
all 856
spec 240 1 286
spec 857 54 858
spec 846 762 859
spec 837 769 860
spec 823 54 861
spec 806 762 862
spec 790 0 863
spec 6 54 286
mp 775 864 865
+ 761 768
= 867 761
+ 54 1
= 869 54
+ 777 780
= 871 777
+ 55 777
+ 51 780
+ 873 874
= 875 873
imp 872 876
imp 870 877
+ 792 795
= 879 8
+ 55 792
+ 51 795
+ 881 882
= 883 802
imp 880 884
imp 870 885
all 886
= 869 20
+ 809 812
= 889 8
+ 55 809
+ 51 812
+ 891 892
= 893 231
imp 890 894
imp 888 895
all 896
all 897
+ 825 101
= 899 8
+ 55 825
+ 51 101
+ 901 902
= 903 231
imp 900 904
imp 888 905
all 906
all 907
all 908
+ 55 116
+ 910 902
= 911 231
imp 225 912
imp 888 913
all 914
all 915
all 916
all 917
+ 54 221
= 919 20
+ 910 229
= 921 231
imp 225 922
imp 920 923
all 924
all 925
all 926
all 927
all 928
spec 240 54 286
spec 929 1 930
spec 918 761 931
spec 909 768 932
spec 898 54 933
spec 887 761 934
spec 878 8 935
spec 3 54 286
mp 870 936 937
+ 55 54
+ 51 1
+ 939 940
= 941 939
imp 870 942
imp 870 943
= 869 8
= 941 802
imp 945 946
imp 870 947
all 948
= 941 231
imp 945 950
imp 888 951
all 952
all 953
+ 54 101
= 955 8
+ 939 902
= 957 231
imp 956 958
imp 888 959
all 960
all 961
all 962
spec 918 54 931
spec 963 1 964
spec 954 54 965
spec 949 54 966
spec 944 20 967
mp 870 968 937
mp 870 969 937
mp 868 938 970
mp 773 866 971
= 0 770
= 748 766
+ 767 778
= 248 975
+ 975 0
= 704 977
imp 93 978
imp 976 979
= 717 8
= 718 11
imp 201 982
imp 981 983
all 984
+ 221 116
s 986
= 987 8
+ 987 20
= 989 11
imp 201 990
imp 988 991
all 992
all 993
spec 208 748 286
spec 994 0 995
spec 985 766 996
spec 980 770 997
= 248 0
+ 54 21
+ 54 202
= 1001 0
+ 213 54
+ 767 1003
+ 51 1004
+ 760 1
+ 759 1006
+ 51 1007
+ 1005 1008
+ 1004 1007
= 1010 762
+ 1 1
= 1012 1
+ 779 54
+ 213 1014
+ 776 1
+ 760 1016
+ 1015 1017
= 1018 778
+ 51 1015
+ 51 1017
+ 1020 1021
= 1022 784
imp 1019 1023
imp 1013 1024
+ 794 54
+ 779 1026
+ 791 1
+ 776 1028
+ 1027 1029
= 1030 8
+ 51 1027
+ 51 1029
+ 1032 1033
+ 51 8
= 1034 1035
imp 1031 1036
imp 1013 1037
all 1038
= 1012 20
+ 811 54
+ 794 1041
+ 808 1
+ 791 1043
+ 1042 1044
= 1045 8
+ 51 1042
+ 51 1044
+ 1047 1048
= 1049 231
imp 1046 1050
imp 1040 1051
all 1052
all 1053
* 1 220
+ 1055 54
+ 811 1056
+ 1057 101
= 1058 8
+ 51 1057
+ 1060 902
= 1061 231
imp 1059 1062
imp 1040 1063
all 1064
all 1065
all 1066
+ 838 902
= 1068 231
imp 225 1069
imp 1040 1070
all 1071
all 1072
all 1073
all 1074
spec 857 1 858
spec 1075 1004 1076
spec 1067 1007 1077
spec 1054 1 1078
spec 1039 762 1079
spec 1025 0 1080
spec 3 1 286
mp 1013 1081 1082
+ 1003 1006
= 1084 761
+ 1014 1016
= 1086 777
+ 51 1014
+ 55 1016
+ 1088 1089
= 1090 873
imp 1087 1091
imp 775 1092
+ 1026 1028
= 1094 8
+ 51 1026
+ 55 1028
+ 1096 1097
= 1098 802
imp 1095 1099
imp 775 1100
all 1101
+ 1041 1043
= 1103 8
+ 51 1041
+ 55 1043
+ 1105 1106
= 1107 231
imp 1104 1108
imp 807 1109
all 1110
all 1111
+ 1056 101
= 1113 8
+ 51 1056
+ 1115 830
= 1116 231
imp 1114 1117
imp 807 1118
all 1119
all 1120
all 1121
spec 846 1003 859
spec 1122 1006 1123
spec 1112 54 1124
spec 1102 761 1125
spec 1093 8 1126
mp 775 1127 865
+ 51 54
+ 55 1
+ 1129 1130
= 1131 939
imp 870 1132
imp 775 1133
= 1131 802
imp 945 1135
imp 775 1136
all 1137
= 1131 231
imp 945 1139
imp 807 1140
all 1141
all 1142
+ 1129 830
= 1144 231
imp 956 1145
imp 807 1146
all 1147
all 1148
all 1149
spec 846 54 859
spec 1150 1 1151
spec 1143 54 1152
spec 1138 54 1153
spec 1134 20 1154
mp 775 1155 865
mp 870 1156 937
mp 1085 1128 1157
mp 1011 1083 1158
= 21 1008
= 54 1005
+ 767 1015
= 54 1162
= 202 0
+ 1162 0
= 1001 1165
imp 1164 1166
imp 1163 1167
= 54 8
= 224 0
+ 54 224
= 1171 11
imp 1170 1172
imp 1169 1173
all 1174
+ 54 20
= 1176 11
imp 201 1177
imp 1169 1178
all 1179
all 1180
spec 208 54 286
spec 1181 21 1182
spec 1175 1005 1183
spec 1168 1008 1184
= 54 1004
= 54 0
+ 767 0
= 54 1188
imp 1187 1189
spec 218 0 286
spec 217 54 1191
spec 1190 1004 1192
= 54 1003
= 54 214
imp 1187 1195
+ 779 0
= 8 1197
imp 93 1198
all 1199
spec 218 8 286
spec 1200 54 1201
spec 1196 1003 1202
= 54 54
= 54 1197
imp 1187 1205
+ 794 0
= 8 1207
imp 93 1208
all 1209
spec 218 20 286
spec 1210 54 1211
spec 1206 54 1212
refl 54
law 1214
mp 1204 1213 1215
mp 1194 1203 1216
mp 1186 1193 1217
mp 1161 1185 1218
+ 767 1006
+ 51 1220
+ 759 768
+ 51 1222
+ 1221 1223
+ 1220 1222
= 1225 1007
+ 213 1016
+ 760 780
+ 1227 1228
= 1229 1017
+ 51 1227
+ 51 1228
+ 1231 1232
= 1233 1021
imp 1230 1234
imp 1013 1235
+ 779 1028
+ 776 795
+ 1237 1238
= 1239 8
+ 51 1237
+ 51 1238
+ 1241 1242
= 1243 1035
imp 1240 1244
imp 1013 1245
all 1246
+ 794 1043
+ 791 812
+ 1248 1249
= 1250 8
+ 51 1248
+ 51 1249
+ 1252 1253
= 1254 231
imp 1251 1255
imp 1040 1256
all 1257
all 1258
+ 824 1
+ 811 1260
+ 1261 101
= 1262 8
+ 51 1261
+ 1264 902
= 1265 231
imp 1263 1266
imp 1040 1267
all 1268
all 1269
all 1270
spec 1075 1220 1076
spec 1271 1222 1272
spec 1259 1 1273
spec 1247 1007 1274
spec 1236 0 1275
mp 1013 1276 1082
+ 1006 768
= 1278 1006
+ 1016 780
= 1280 1016
+ 51 1016
+ 55 780
+ 1282 1283
= 1284 1089
imp 1281 1285
imp 775 1286
+ 1028 795
= 1288 8
+ 51 1028
+ 55 795
+ 1290 1291
= 1292 802
imp 1289 1293
imp 775 1294
all 1295
+ 1043 812
= 1297 8
+ 51 1043
+ 55 812
+ 1299 1300
= 1301 231
imp 1298 1302
imp 807 1303
all 1304
all 1305
+ 1260 101
= 1307 8
+ 51 1260
+ 1309 830
= 1310 231
imp 1308 1311
imp 807 1312
all 1313
all 1314
all 1315
spec 846 1006 859
spec 1316 768 1317
spec 1306 54 1318
spec 1296 1006 1319
spec 1287 8 1320
mp 775 1321 865
+ 1130 940
= 1323 1130
imp 1013 1324
imp 870 1325
= 1012 8
= 1323 802
imp 1327 1328
imp 870 1329
all 1330
= 1323 231
imp 1327 1332
imp 888 1333
all 1334
all 1335
+ 1 101
= 1337 8
+ 1130 902
= 1339 231
imp 1338 1340
imp 888 1341
all 1342
all 1343
all 1344
spec 918 1 931
spec 1345 1 1346
spec 1336 54 1347
spec 1331 1 1348
spec 1326 20 1349
mp 870 1350 937
mp 1013 1351 1082
mp 1279 1322 1352
mp 1226 1277 1353
= 8 1223
= 20 1221
+ 767 1227
= 101 1357
+ 1357 0
= 202 1359
imp 201 1360
imp 1358 1361
= 116 8
= 101 0
= 224 11
imp 1364 1365
imp 1363 1366
all 1367
= 221 8
+ 221 20
= 1370 11
imp 201 1371
imp 1369 1372
all 1373
all 1374
spec 208 20 286
spec 1375 8 1376
spec 1368 1221 1377
spec 1362 1223 1378
= 0 1357
= 1357 0
+ 1 20
spec 6 20 286
+ 1 1220
+ 1 1227
= 1385 5
= 1227 0
+ 1 1006
+ 1 1016
= 1389 5
= 1016 0
+ 20 1
add0 20
law 1393
= 1016 2
spec 56 20 286
refl 1006
law 1397
subst 1395 760 20 1396 1398
subst 1391 1392 20 1394 1399
refl 1388
law 1401
subst 1390 1006 20 1400 1402
+ 0 1016
= 1227 1404
spec 52 8 286
refl 1220
law 1407
subst 1405 767 1 1406 1408
subst 1387 1388 1382 1403 1409
subst 1387 1382 20 1383 1410
refl 1384
law 1412
subst 1386 1220 20 1411 1413
+ 0 1227
= 1357 1415
spec 52 0 286
refl 1221
law 1418
subst 1416 51 1 1417 1419
subst 1381 1384 1382 1414 1420
subst 1381 1382 20 1383 1421
subst 1380 1221 20 1422 1419
mp 1356 1379 1423
+ 767 1228
= 0 1425
= 1425 0
+ 1 8
spec 6 8 286
+ 1 1222
+ 1 1228
= 1431 5
= 1228 0
+ 8 1
add0 8
law 1435
+ 8 768
+ 20 780
= 1438 28
= 780 0
add0 1
law 1441
= 780 2
spec 52 20 286
refl 768
law 1445
subst 1443 213 1 1444 1446
subst 1440 1012 1 1442 1447
refl 1437
law 1449
subst 1439 768 1 1448 1450
+ 0 780
= 1228 1452
spec 56 8 286
refl 1222
law 1455
subst 1453 759 8 1454 1456
subst 1433 1437 1434 1451 1457
subst 1433 1434 8 1436 1458
refl 1430
law 1460
subst 1432 1222 8 1459 1461
+ 0 1228
= 1425 1463
refl 1223
law 1465
subst 1464 51 1 1417 1466
subst 1427 1430 1428 1462 1467
subst 1427 1428 8 1429 1468
subst 1426 1223 8 1469 1466
mp 1355 1424 1470
subst 1164 1224 1008 1354 1471
mp 1160 1219 1472
subst 1002 1009 766 1159 1473
spec 211 21 286
subst 999 1000 766 1474 1475
mp 974 998 1476
+ 759 781
= 0 1478
= 1478 0
add0 0
law 1481
+ 0 769
+ 8 781
= 1484 11
= 781 0
+ 1 768
+ 1 780
= 1488 5
refl 1487
law 1490
subst 1489 768 1 1448 1491
= 781 1452
refl 769
law 1494
subst 1493 767 1 1406 1495
subst 1486 1487 1012 1492 1496
subst 1486 1012 1 1442 1497
refl 1483
law 1499
subst 1485 769 1 1498 1500
+ 0 781
= 1478 1502
spec 56 0 286
refl 770
law 1505
subst 1503 55 0 1504 1506
subst 1480 1483 2 1501 1507
subst 1480 2 0 1482 1508
subst 1479 770 0 1509 1506
mp 973 1477 1510
subst 765 771 763 972 1511
refl 749
law 1513
subst 764 749 763 1512 1514
+ 51 769
+ 763 1516
+ 51 781
+ 787 1518
= 1519 787
imp 783 1520
imp 870 1521
+ 55 793
+ 51 796
+ 1523 1524
= 1525 802
imp 798 1526
imp 870 1527
all 1528
+ 55 810
+ 51 813
+ 1530 1531
= 1532 231
imp 815 1533
imp 888 1534
all 1535
all 1536
+ 55 826
+ 1538 902
= 1539 231
imp 828 1540
imp 888 1541
all 1542
all 1543
all 1544
spec 918 762 931
spec 1545 769 1546
spec 1537 54 1547
spec 1529 762 1548
spec 1522 0 1549
mp 870 1550 937
mp 773 1551 971
= 1 1516
= 750 763
+ 759 778
= 697 1555
= 1 0
+ 1555 0
= 757 1558
imp 1557 1559
imp 1556 1560
= 715 8
+ 715 1
= 1563 11
imp 1557 1564
imp 1562 1565
all 1566
= 735 8
+ 735 20
= 1569 11
imp 201 1570
imp 1568 1571
all 1572
all 1573
spec 208 750 286
spec 1574 1 1575
spec 1567 763 1576
spec 1561 1516 1577
= 697 0
+ 54 29
+ 54 696
= 1581 0
+ 55 1007
+ 1005 1583
+ 55 1017
+ 1020 1585
= 1586 787
imp 1019 1587
imp 775 1588
+ 55 1029
+ 1032 1590
= 1591 802
imp 1031 1592
imp 775 1593
all 1594
+ 55 1044
+ 1047 1596
= 1597 231
imp 1046 1598
imp 807 1599
all 1600
all 1601
+ 1060 830
= 1603 231
imp 1059 1604
imp 807 1605
all 1606
all 1607
all 1608
spec 846 1004 859
spec 1609 1007 1610
spec 1602 54 1611
spec 1595 762 1612
spec 1589 0 1613
mp 775 1614 865
mp 1011 1615 1158
= 29 1583
= 696 0
= 1581 1165
imp 1618 1619
imp 1163 1620
= 714 0
+ 54 714
= 1623 11
imp 1622 1624
imp 1169 1625
all 1626
spec 1181 29 1182
spec 1627 1005 1628
spec 1621 1583 1629
mp 1161 1630 1218
+ 55 1220
+ 1632 1223
+ 55 1227
+ 1634 1232
= 1635 1585
imp 1230 1636
imp 870 1637
+ 55 1237
+ 1639 1242
= 1640 802
imp 1240 1641
imp 870 1642
all 1643
+ 55 1248
+ 1645 1253
= 1646 231
imp 1251 1647
imp 888 1648
all 1649
all 1650
+ 55 1261
+ 1652 902
= 1653 231
imp 1263 1654
imp 888 1655
all 1656
all 1657
all 1658
spec 918 1220 931
spec 1659 1222 1660
spec 1651 54 1661
spec 1644 1007 1662
spec 1638 0 1663
mp 870 1664 937
mp 1226 1665 1353
= 28 1632
+ 759 1227
= 124 1668
+ 1668 0
= 696 1670
imp 201 1671
imp 1669 1672
= 122 8
= 714 11
imp 1364 1675
imp 1674 1676
all 1677
= 545 8
+ 545 20
= 1680 11
imp 201 1681
imp 1679 1682
all 1683
all 1684
spec 208 28 286
spec 1685 8 1686
spec 1678 1632 1687
spec 1673 1223 1688
= 124 0
+ 1221 770
+ 1220 769
= 1692 1220
+ 1227 781
= 1694 1227
+ 1231 785
= 1696 1634
imp 1695 1697
imp 775 1698
+ 1237 796
= 1700 8
+ 1241 800
= 1702 802
imp 1701 1703
imp 775 1704
all 1705
+ 1248 813
= 1707 8
+ 1252 817
= 1709 231
imp 1708 1710
imp 807 1711
all 1712
all 1713
+ 1264 830
= 1715 231
imp 1263 1716
imp 807 1717
all 1718
all 1719
all 1720
spec 846 1220 859
spec 1721 769 1722
spec 1714 54 1723
spec 1706 1220 1724
spec 1699 0 1725
mp 775 1726 865
+ 1282 874
= 1728 1282
imp 1281 1729
imp 1013 1730
+ 1290 882
= 1732 1035
imp 1289 1733
imp 1013 1734
all 1735
+ 1299 892
= 1737 231
imp 1298 1738
imp 1040 1739
all 1740
all 1741
+ 1309 902
= 1743 231
imp 1308 1744
imp 1040 1745
all 1746
all 1747
all 1748
spec 1075 1006 1076
spec 1749 768 1750
spec 1742 1 1751
spec 1736 1006 1752
spec 1731 8 1753
mp 1013 1754 1082
mp 1279 1755 1352
mp 1693 1727 1756
= 124 1359
imp 93 1758
imp 1358 1759
= 122 11
imp 201 1761
imp 1363 1762
all 1763
spec 1375 0 1376
spec 1764 1221 1765
spec 1760 770 1766
mp 1356 1767 1423
mp 973 1768 1510
subst 1690 1691 1632 1757 1769
mp 1667 1689 1770
mp 1355 1771 1470
subst 1618 1633 1583 1666 1772
mp 1617 1631 1773
subst 1582 1584 763 1616 1774
spec 211 29 286
subst 1579 1580 763 1775 1776
mp 1554 1578 1777
= 1 769
= 1 1188
imp 1557 1780
spec 217 1 1191
spec 1781 769 1782
= 1 768
= 1 214
imp 1557 1785
spec 1200 1 1201
spec 1786 768 1787
= 1 1
= 1 1197
imp 1557 1790
spec 1210 1 1211
spec 1791 1 1792
refl 1
law 1794
mp 1789 1793 1795
mp 1784 1788 1796
mp 1779 1783 1797
mp 1553 1778 1798
subst 758 1517 763 1552 1799
subst 758 763 749 1515 1800
mp 755 756 1801
intro 1802
mp 713 753 1803
+ 717 0
= 1805 122
imp 1806 83
all 1807
imp 1808 83
+ 122 8
= 723 1810
imp 1811 83
all 1812
imp 1813 83
imp 97 1814
imp 1809 1815
+ 987 0
= 1817 545
imp 1818 83
all 1819
imp 1820 83
+ 989 0
+ 545 8
= 1822 1823
imp 1824 83
all 1825
imp 1826 83
imp 97 1827
imp 1821 1828
all 1829
s 222
+ 1831 0
= 1832 101
imp 1833 83
all 1834
imp 1835 83
+ 1831 20
+ 1837 0
= 1838 124
imp 1839 83
all 1840
imp 1841 83
imp 97 1842
imp 1836 1843
all 1844
all 1845
spec 133 748 286
spec 1846 28 1847
spec 1830 0 1848
spec 1816 8 1849
mp 253 1850 286
mp 163 1851 286
mp 709 1804 1852
mp 702 703 1853
intro 1854
mp 693 695 1855
intro 1856
gen 1857
gen 1858
gen 1859
mp 265 692 1860
intro 1861
mp 181 286 286
intro 1863
intro 1864
mp 183 286 1865
intro 1866
dne 1867
mp 106 1868 286
intro 1869
intro 1870
gen 1871
gen 1872
gen 1873
mp 261 1862 1874
intro 1875
+ 124 0
= 1877 202
imp 1878 83
all 1879
imp 1880 83
imp 1881 83
= 123 8
imp 1883 83
all 1884
imp 1885 83
imp 1886 83
= 10 122
imp 1888 83
all 1889
imp 1890 83
imp 1887 1891
spec 194 28 286
spec 1892 21 1893
+ 8 202
s 1895
+ 1896 0
= 1897 1895
imp 1898 83
all 1899
imp 1900 83
+ 0 21
spec 148 1902 286
+ 135 124
+ 1904 0
= 1905 1895
imp 1906 83
all 1907
imp 1908 83
= 1897 1904
imp 1910 83
all 1911
imp 1912 83
+ 20 224
s 1914
+ 1915 0
+ 323 122
= 1916 1917
imp 1918 83
all 1919
imp 1920 83
+ 1917 0
= 1922 8
imp 1923 83
all 1924
imp 1925 83
= 1916 8
imp 1927 83
all 1928
imp 1929 83
imp 1926 1930
imp 1921 1931
+ 101 986
s 1933
+ 1934 0
= 1935 20
imp 1936 83
all 1937
imp 1938 83
= 1935 8
imp 1940 83
all 1941
imp 1942 83
imp 97 1943
imp 1939 1944
all 1945
+ 9 28
s 1902
spec 114 1948 286
spec 1946 1947 1949
spec 1932 1902 1950
+ 1948 1
= 1952 1947
spec 1911 1 286
+ 1896 1
= 1955 0
= 0 1904
= 1904 0
+ 759 1003
+ 51 1959
+ 1960 1632
+ 1959 1220
= 1962 762
+ 760 1014
+ 1964 1227
= 1965 778
+ 51 1964
+ 1967 1634
= 1968 787
imp 1966 1969
imp 775 1970
+ 776 1026
+ 1972 1237
= 1973 8
+ 51 1972
+ 1975 1639
= 1976 802
imp 1974 1977
imp 775 1978
all 1979
+ 791 1041
+ 1981 1248
= 1982 8
+ 51 1981
+ 1984 1645
= 1985 231
imp 1983 1986
imp 807 1987
all 1988
all 1989
+ 808 1056
+ 1991 101
= 1992 8
+ 51 1991
+ 1994 830
= 1995 231
imp 1993 1996
imp 807 1997
all 1998
all 1999
all 2000
spec 846 1959 859
spec 2001 1220 2002
spec 1990 54 2003
spec 1980 762 2004
spec 1971 0 2005
mp 775 2006 865
+ 55 1014
+ 2008 1282
= 2009 873
imp 1087 2010
imp 870 2011
+ 55 1026
+ 2013 1290
= 2014 802
imp 1095 2015
imp 870 2016
all 2017
+ 55 1041
+ 2019 1299
= 2020 231
imp 1104 2021
imp 888 2022
all 2023
all 2024
+ 55 1056
+ 2026 902
= 2027 231
imp 1114 2028
imp 888 2029
all 2030
all 2031
all 2032
spec 918 1003 931
spec 2033 1006 2034
spec 2025 54 2035
spec 2018 761 2036
spec 2012 8 2037
mp 870 2038 937
mp 1085 2039 1157
mp 1963 2007 2040
= 9 1960
+ 767 1964
= 135 2043
+ 2043 0
= 1904 2045
imp 1690 2046
imp 2044 2047
= 323 8
= 122 0
= 1917 11
imp 2050 2051
imp 2049 2052
all 2053
= 440 8
+ 440 20
= 2056 11
imp 201 2057
imp 2055 2058
all 2059
all 2060
spec 208 9 286
spec 2061 28 2062
spec 2054 1960 2063
spec 2048 1632 2064
= 135 0
+ 54 8
= 1176 0
+ 1005 1223
+ 1004 1222
= 2070 1959
+ 1015 1228
= 2072 1964
+ 1020 1232
= 2074 1967
imp 2073 2075
imp 1013 2076
+ 1027 1238
= 2078 8
+ 1032 1242
= 2080 1035
imp 2079 2081
imp 1013 2082
all 2083
+ 1042 1249
= 2085 8
+ 1047 1253
= 2087 231
imp 2086 2088
imp 1040 2089
all 2090
all 2091
spec 1067 1222 1077
spec 2092 1 2093
spec 2084 1959 2094
spec 2077 0 2095
mp 1013 2096 1082
+ 1003 768
= 2098 1003
+ 1014 780
= 2100 1014
+ 1088 1283
= 2102 2008
imp 2101 2103
imp 775 2104
+ 1026 795
= 2106 8
+ 1096 1291
= 2108 802
imp 2107 2109
imp 775 2110
all 2111
+ 1041 812
= 2113 8
+ 1105 1300
= 2115 231
imp 2114 2116
imp 807 2117
all 2118
all 2119
spec 1122 768 1123
spec 2120 54 2121
spec 2112 1003 2122
spec 2105 8 2123
mp 775 2124 865
+ 1129 940
= 2126 1129
imp 870 2127
imp 1013 2128
= 2126 1035
imp 945 2130
imp 1013 2131
all 2132
= 2126 231
imp 945 2134
imp 1040 2135
all 2136
all 2137
+ 1129 902
= 2139 231
imp 956 2140
imp 1040 2141
all 2142
all 2143
all 2144
spec 1075 54 1076
spec 2145 1 2146
spec 2138 1 2147
spec 2133 54 2148
spec 2129 20 2149
mp 1013 2150 1082
mp 870 2151 937
mp 2099 2125 2152
mp 2071 2097 2153
= 1176 1165
imp 201 2155
imp 1163 2156
= 955 11
imp 1364 2158
imp 1169 2159
all 2160
spec 1181 8 1182
spec 2161 1005 2162
spec 2157 1223 2163
mp 1161 2164 1218
mp 1355 2165 1470
subst 2068 2069 1960 2154 2166
spec 211 8 286
subst 2066 2067 1960 2167 2168
mp 2042 2065 2169
mp 1667 2170 1770
subst 1958 1961 763 2041 2171
refl 1947
law 2173
subst 1957 1947 763 2172 2174
= 1948 763
= 1896 1555
= 1955 1558
imp 1557 2178
imp 2177 2179
= 1915 8
+ 1915 1
= 2182 11
imp 1557 2183
imp 2181 2184
all 2185
= 1934 8
+ 1934 20
= 2188 11
imp 201 2189
imp 2187 2190
all 2191
all 2192
spec 208 1948 286
spec 2193 1 2194
spec 2186 763 2195
spec 2180 1516 2196
= 1896 0
+ 54 1902
+ 54 1895
= 2200 0
= 1902 1583
= 1895 0
= 2200 1165
imp 2203 2204
imp 1163 2205
= 1914 0
+ 54 1914
= 2208 11
imp 2207 2209
imp 1169 2210
all 2211
spec 1181 1902 1182
spec 2212 1005 2213
spec 2206 1583 2214
mp 1161 2215 1218
+ 770 1008
+ 769 1007
= 2218 1007
+ 781 1017
= 2220 1017
+ 785 1021
= 2222 1585
imp 2221 2223
imp 870 2224
+ 796 1029
= 2226 8
+ 800 1033
= 2228 802
imp 2227 2229
imp 870 2230
all 2231
+ 813 1044
= 2233 8
+ 817 1048
= 2235 231
imp 2234 2236
imp 888 2237
all 2238
all 2239
+ 1055 1
+ 811 2241
+ 2242 101
= 2243 8
+ 55 2242
+ 2245 902
= 2246 231
imp 2244 2247
imp 888 2248
all 2249
all 2250
all 2251
spec 918 769 931
spec 2252 1007 2253
spec 2240 54 2254
spec 2232 1007 2255
spec 2225 0 2256
mp 870 2257 937
+ 768 1006
= 2259 1006
+ 780 1016
= 2261 1016
+ 874 1089
= 2263 1089
imp 2262 2264
imp 775 2265
+ 795 1028
= 2267 8
+ 882 1097
= 2269 802
imp 2268 2270
imp 775 2271
all 2272
+ 812 1043
= 2274 8
+ 892 1106
= 2276 231
imp 2275 2277
imp 807 2278
all 2279
all 2280
+ 2241 101
= 2282 8
+ 51 2241
+ 2284 830
= 2285 231
imp 2283 2286
imp 807 2287
all 2288
all 2289
all 2290
spec 846 768 859
spec 2291 1006 2292
spec 2281 54 2293
spec 2273 1006 2294
spec 2266 8 2295
mp 775 2296 865
+ 940 1130
= 2298 1130
imp 1013 2299
imp 775 2300
= 2298 802
imp 1327 2302
imp 775 2303
all 2304
= 2298 231
imp 1327 2306
imp 807 2307
all 2308
all 2309
+ 940 830
= 2311 231
imp 1338 2312
imp 807 2313
all 2314
all 2315
all 2316
spec 846 1 859
spec 2317 1 2318
spec 2310 54 2319
spec 2305 1 2320
spec 2301 20 2321
mp 775 2322 865
mp 1013 2323 1082
mp 2260 2297 2324
mp 2219 2258 2325
= 8 1478
+ 1478 0
= 1895 2328
imp 1164 2329
imp 2327 2330
= 1914 11
imp 1170 2332
imp 40 2333
all 2334
spec 208 0 286
spec 207 21 2336
spec 2335 770 2337
spec 2331 1008 2338
mp 973 2339 1510
mp 1160 2340 1472
subst 2203 2217 1583 2326 2341
mp 2202 2216 2342
subst 2201 1584 763 1616 2343
spec 211 1902 286
subst 2198 2199 763 2344 2345
mp 2176 2197 2346
mp 1553 2347 1798
subst 1956 1517 763 1552 2348
subst 1956 763 1947 2175 2349
mp 1953 1954 2350
intro 2351
mp 1913 1951 2352
= 1922 21
imp 2354 83
all 2355
imp 2356 83
imp 1886 2357
imp 478 2358
+ 2056 0
= 2360 124
imp 2361 83
all 2362
imp 2363 83
imp 97 2364
imp 619 2365
all 2366
= 407 101
imp 2368 83
all 2369
imp 2370 83
+ 406 20
+ 2372 0
= 2373 124
imp 2374 83
all 2375
imp 2376 83
imp 97 2377
imp 2371 2378
all 2379
all 2380
spec 133 9 286
spec 2381 0 2382
spec 2367 28 2383
spec 2359 21 2384
mp 171 2385 286
mp 1881 2386 286
mp 1909 2353 2387
mp 1901 1903 2388
intro 2389
mp 1882 1894 2390
intro 2391
gen 2392
gen 2393
gen 2394
mp 257 1876 2395
intro 2396
= 749 20
imp 2398 83
all 2399
imp 2400 83
imp 2401 83
= 249 8
imp 2403 83
all 2404
imp 2405 83
imp 2406 83
= 11 202
imp 2408 83
all 2409
imp 2410 83
imp 2407 2411
spec 198 11 286
spec 2412 8 2413
= 136 20
imp 2415 83
all 2416
imp 2417 83
spec 148 8 286
= 136 748
imp 2420 83
all 2421
imp 2422 83
= 324 248
imp 2424 83
all 2425
imp 2426 83
imp 2406 328
imp 2427 2428
= 615 20
imp 2430 83
all 2431
imp 2432 83
= 615 8
imp 2434 83
all 2435
imp 2436 83
imp 97 2437
imp 2433 2438
all 2439
spec 114 9 286
spec 2440 12 2441
spec 2429 8 2442
spec 2421 0 286
+ 135 8
= 2445 0
+ 759 54
+ 55 2447
= 0 748
= 748 0
+ 54 11
= 1000 0
+ 767 54
+ 51 2453
+ 759 1
+ 55 2455
+ 2454 2456
+ 2453 2455
= 2458 2447
+ 51 1003
+ 55 1006
+ 2460 2461
+ 55 761
= 2462 2463
imp 1085 2464
imp 775 2465
= 1086 8
= 1090 802
imp 2467 2468
imp 775 2469
all 2470
= 1098 231
imp 1095 2472
imp 807 2473
all 2474
all 2475
+ 1041 101
= 2477 8
+ 1105 830
= 2479 231
imp 2478 2480
imp 807 2481
all 2482
all 2483
all 2484
spec 846 2453 859
spec 2485 2455 2486
spec 2476 54 2487
spec 2471 2447 2488
spec 2466 0 2489
mp 775 2490 865
spec 1134 8 1154
mp 775 2492 865
mp 870 2493 937
mp 2459 2491 2494
= 11 2456
= 54 2454
= 21 0
+ 1004 0
= 1000 2499
imp 2498 2500
imp 1186 2501
= 1001 11
imp 1164 2503
imp 1169 2504
all 2505
spec 1181 11 1182
spec 2506 2454 2507
spec 2502 2456 2508
= 54 2453
spec 1190 2453 1192
spec 1196 54 1202
mp 1204 2512 1215
mp 2510 2511 2513
mp 2497 2509 2514
+ 51 2455
+ 767 1
+ 55 2517
+ 2516 2518
+ 2455 2517
= 2520 2455
+ 51 1006
+ 55 768
+ 2522 2523
= 2524 2461
imp 1279 2525
imp 775 2526
= 1280 8
= 1284 802
imp 2528 2529
imp 775 2530
all 2531
= 1292 231
imp 1289 2533
imp 807 2534
all 2535
all 2536
+ 1043 101
= 2538 8
+ 1299 830
= 2540 231
imp 2539 2541
imp 807 2542
all 2543
all 2544
all 2545
spec 846 2455 859
spec 2546 2517 2547
spec 2537 54 2548
spec 2532 2455 2549
spec 2527 0 2550
mp 775 2551 865
spec 1326 8 1349
mp 870 2553 937
mp 1013 2554 1082
mp 2521 2552 2555
= 0 2518
= 8 2516
= 20 1220
+ 1220 0
= 21 2560
imp 93 2561
imp 2559 2562
all 1764
spec 208 8 286
spec 2564 0 2565
spec 206 2516 2566
spec 2563 2518 2567
= 0 1220
= 1220 0
+ 1 2455
= 1388 5
= 1006 0
= 1006 2
refl 2455
law 2575
subst 2574 759 8 1454 2576
subst 2573 1434 8 1436 2577
refl 2571
law 2579
subst 2572 2455 8 2578 2580
+ 0 1006
= 1220 2582
refl 2516
law 2584
subst 2583 51 1 1417 2585
subst 2570 2571 1428 2581 2586
subst 2570 1428 8 1429 2587
subst 2569 2516 8 2588 2585
mp 2558 2568 2589
= 0 1222
= 1222 0
+ 0 2517
= 1437 11
= 768 0
= 768 2
refl 2517
law 2597
subst 2596 767 1 1406 2598
subst 2595 1012 1 1442 2599
refl 2593
law 2601
subst 2594 2517 1 2600 2602
+ 0 768
= 1222 2604
refl 2518
law 2606
subst 2605 55 0 1504 2607
subst 2592 2593 2 2603 2608
subst 2592 2 0 1482 2609
subst 2591 2518 0 2610 2607
mp 2557 2590 2611
subst 2498 2519 2456 2556 2612
mp 2496 2515 2613
subst 2452 2457 2448 2495 2614
spec 211 11 286
subst 2450 2451 2448 2615 2616
refl 12
law 2618
subst 2449 12 2448 2617 2619
+ 51 2447
+ 2621 2518
+ 2447 2517
= 2623 2447
+ 51 761
+ 2625 2523
= 2626 2463
imp 868 2627
imp 775 2628
= 871 8
+ 51 777
+ 2631 1283
= 2632 802
imp 2630 2633
imp 775 2634
all 2635
+ 51 792
+ 2637 1291
= 2638 231
imp 880 2639
imp 807 2640
all 2641
all 2642
+ 809 101
= 2644 8
+ 51 809
+ 2646 830
= 2647 231
imp 2645 2648
imp 807 2649
all 2650
all 2651
all 2652
spec 846 2447 859
spec 2653 2517 2654
spec 2643 54 2655
spec 2636 2447 2656
spec 2629 0 2657
mp 775 2658 865
spec 944 8 967
mp 870 2660 937
mp 870 2661 937
mp 2624 2659 2662
= 9 2621
+ 767 761
= 135 2665
+ 2665 0
= 2445 2667
imp 93 2668
imp 2666 2669
+ 323 20
= 2671 11
imp 201 2672
imp 2049 2673
all 2674
spec 2061 0 2062
spec 2675 2621 2676
spec 2670 2518 2677
+ 2454 2516
+ 2460 2522
= 2680 2625
imp 1085 2681
imp 1013 2682
+ 1088 1282
= 2684 1035
imp 2467 2685
imp 1013 2686
all 2687
+ 1096 1290
= 2689 231
imp 1095 2690
imp 1040 2691
all 2692
all 2693
+ 1105 902
= 2695 231
imp 2478 2696
imp 1040 2697
all 2698
all 2699
all 2700
spec 1075 2453 1076
spec 2701 2455 2702
spec 2694 1 2703
spec 2688 2447 2704
spec 2683 0 2705
mp 1013 2706 1082
mp 2459 2707 2494
= 1176 2499
imp 201 2709
imp 1186 2710
spec 2161 2454 2162
spec 2711 2516 2712
mp 2497 2713 2514
mp 2558 2714 2589
subst 2068 2679 2621 2708 2715
subst 2066 2067 2621 2716 2168
mp 2664 2678 2717
mp 2557 2718 2611
subst 2446 2622 2448 2663 2719
subst 2446 2448 12 2620 2720
mp 13 2444 2721
intro 2722
mp 2423 2443 2723
mp 2401 2724 286
mp 2418 2419 2725
intro 2726
mp 2402 2414 2727
gen 2728
gen 2729
mp 247 2397 2730
intro 2731
* 342 8
+ 2733 221
* 220 8
+ 2735 116
+ 2734 2736
= 2737 0
* 222 0
+ 2739 224
+ 342 220
* 2741 8
+ 2742 986
= 2743 0
+ 70 224
* 101 8
+ 2746 986
+ 2746 0
= 2747 2748
refl 2745
law 2750
subst 2749 224 8 286 2751
+ 64 986
= 2743 2753
refl 2740
law 2755
subst 2754 222 20 286 2756
subst 2744 2745 231 2752 2757
* 0 221
* 0 220
+ 101 116
+ 2760 2761
+ 2759 2762
= 0 2743
+ 2759 2760
+ 2765 2761
* 8 220
* 8 342
+ 2767 2768
+ 2769 0
+ 2768 0
+ 2767 2771
= 2770 2772
* 20 342
+ 2774 8
+ 2775 0
+ 2774 11
= 2776 2777
all 2778
spec 26 2759 286
spec 2779 2760 2780
spec 2773 2761 2781
+ 2765 224
+ 2769 986
= 2784 2770
+ 0 221
= 287 2786
spec 18 116 286
spec 2787 101 2788
refl 2783
law 2790
subst 2785 224 2761 2789 2791
+ 0 986
= 2743 2793
= 2742 0
+ 221 220
* 2796 0
+ 220 342
* 2798 8
= 2799 0
+ 228 226
+ 2735 2733
= 2802 0
+ 2759 226
+ 2767 2733
+ 2767 0
= 2805 2806
* 342 0
* 0 342
= 2808 2809
spec 66 220 286
spec 2810 0 2811
refl 2804
law 2813
subst 2807 226 2760 2812 2814
+ 0 2733
= 2802 2816
= 226 2760
spec 66 221 286
spec 2818 0 2819
refl 2801
law 2821
subst 2817 228 2759 2820 2822
subst 2803 2804 2765 2815 2823
* 2798 0
+ 226 2808
= 2825 2826
* 346 0
+ 2808 59
= 2828 2829
all 2830
spec 80 221 286
spec 2831 220 2832
spec 2827 0 2833
subst 2800 2801 2765 2824 2834
= 2742 64
+ 0 342
= 428 2837
spec 18 220 286
spec 2838 221 2839
refl 2739
law 2841
subst 2836 222 2796 2840 2842
subst 2795 2797 2765 2835 2843
subst 2794 2739 2765 2844 2756
subst 2744 2783 2766 2792 2845
subst 2744 2766 2763 2782 2846
subst 2764 2740 2763 2847 2756
+ 2760 116
+ 2759 101
+ 2849 2850
+ 2768 221
+ 2767 116
+ 2852 2853
= 2854 0
+ 2759 2761
+ 2760 2856
+ 2768 2806
= 2858 2772
v n8
* 20 2860
+ 2861 11
+ 2861 0
+ 8 2863
= 2862 2864
all 2865
spec 37 2760 286
spec 2866 2759 2867
spec 2859 2761 2868
+ 116 2850
+ 2760 2870
+ 221 2853
+ 2768 2872
= 2873 2771
= 2872 0
+ 2759 224
+ 2767 986
= 2877 2806
refl 2876
law 2879
subst 2878 224 2761 2789 2880
+ 221 2806
+ 2767 287
= 2882 2883
+ 220 11
+ 8 305
= 2885 2886
all 2887
spec 37 116 286
spec 2888 2759 2889
spec 2884 101 2890
subst 2875 2876 2856 2881 2891
refl 2871
law 2893
subst 2874 2870 2856 2892 2894
+ 2852 0
+ 2768 287
= 2896 2897
+ 2861 8
+ 2899 0
= 2900 2862
all 2901
spec 26 2760 286
spec 2902 116 2903
spec 2898 2850 2904
subst 2855 2871 2857 2895 2905
subst 2855 2857 2763 2869 2906
+ 2849 229
+ 2852 2736
= 2909 2896
+ 0 116
= 2736 2911
refl 229
law 2913
subst 2912 228 2759 2820 2914
refl 2908
law 2916
subst 2910 229 2850 2915 2917
+ 0 2736
= 2737 2919
= 2734 2786
refl 227
law 2922
subst 2921 226 2760 2812 2923
refl 230
law 2925
subst 2920 227 2849 2924 2926
subst 2738 2908 2851 2918 2927
subst 2738 2851 2763 2907 2928
subst 2738 2763 2740 2848 2929
subst 2738 2740 231 2758 2930
intro 2931
intro 2932
gen 2933
gen 2934
gen 2935
gen 2936
gen 2937
gen 2938
gen 2939
mp 241 2732 2940
intro 2941
+ 779 8
= 0 2943
= 2943 0
spec 6 0 286
= 2943 16
refl 214
law 2948
subst 2947 213 1 1444 2949
subst 2945 5 0 2946 2950
subst 2944 214 0 2951 2949
subst 201 0 214 2952 286
intro 2953
gen 2954
gen 2955
gen 2956
mp 219 2942 2957
intro 2958
= 9 0
+ 0 54
spec 18 0 286
spec 17 54 2962
+ 8 54
= 0 2964
= 2964 0
s 2
s 1434
= 2968 152
refl 2967
law 2970
subst 2969 2 0 1482 2971
addS 0 1
law 2973
subst 2966 2967 152 2972 2974
refl 2961
law 2976
subst 2965 2961 152 2975 2977
subst 2960 2961 210 2963 2978
gen 2979
mp 212 2959 2980
intro 2981
+ 8 20
+ 20 101
= 2984 28
refl 2983
law 2986
subst 2985 20 0 286 2987
+ 0 101
= 224 2989
refl 202
law 2991
subst 2990 101 8 286 2992
subst 1170 2983 11 2988 2993
intro 2994
intro 2995
gen 2996
gen 2997
gen 2998
gen 2999
mp 209 2982 3000
intro 3001
mp 693 695 286
mp 171 286 3003
intro 3004
dne 3005
intro 3006
gen 3007
gen 3008
mp 199 3002 3009
intro 3010
= 0 8
imp 3012 83
spec 174 0 286
spec 173 8 3014
imp 110 83
= 11 101
imp 3017 83
all 3018
imp 3019 83
imp 3016 3020
spec 165 8 286
spec 3021 0 3022
mp 159 3023 286
mp 163 3015 3024
imp 201 110
spec 99 8 286
spec 3026 0 3027
refl 0
law 3029
subst 3012 0 8 286 3030
mp 93 3028 3031
mp 97 286 3032
intro 3033
mp 3013 3025 3034
intro 3035
gen 3036
gen 3037
mp 195 3011 3038
intro 3039
mp 180 286 286
intro 3041
intro 3042
mp 183 286 3043
intro 3044
dne 3045
mp 179 3046 286
intro 3047
intro 3048
gen 3049
gen 3050
gen 3051
mp 188 3040 3052
intro 3053
spec 157 0 286
mp 151 3055 286
spec 617 0 286
+ 440 8
= 3058 0
= 0 101
= 0 122
refl 124
law 3062
subst 3061 124 20 286 3063
refl 20
law 3065
subst 3060 20 124 3064 3066
= 3058 117
subst 310 8 152 286 312
+ 54 2989
+ 101 152
+ 116 9
= 0 3072
= 3072 0
+ 101 210
+ 116 2067
= 3076 0
+ 54 102
+ 116 8
+ 54 3079
= 3080 210
= 117 2911
spec 18 101 286
spec 3082 0 3083
refl 3078
law 3085
subst 3081 102 2989 3084 3086
+ 116 210
+ 54 117
= 3088 3089
+ 221 11
+ 8 287
= 3091 3092
all 3093
spec 37 101 286
spec 3094 54 3095
spec 3090 0 3096
subst 3077 3078 3070 3087 3097
= 3072 117
refl 3071
law 3100
subst 3099 152 210 2979 3101
subst 3074 3075 3070 3098 3102
subst 3073 3071 3070 3103 3101
+ 955 0
+ 54 116
+ 3106 8
= 3107 0
+ 3106 0
= 3109 3089
+ 2067 0
= 3111 2451
all 3112
spec 26 54 286
spec 3113 101 3114
spec 3110 0 3115
subst 3108 3078 3070 3087 3116
= 3058 16
= 440 0
+ 101 54
spec 3082 54 3083
+ 116 54
= 0 3122
= 3122 0
+ 101 1
s 3125
+ 116 1
s 3127
= 3128 152
add0 101
law 3130
refl 3126
law 3132
subst 3129 3125 101 3131 3133
addS 101 1
law 3135
subst 3124 3126 323 3134 3136
refl 3120
law 3138
subst 3123 3120 323 3137 3139
subst 3119 3120 955 3121 3140
refl 324
law 3142
subst 3118 323 955 3141 3143
subst 3059 3105 3070 3117 3144
subst 3059 3070 3071 3104 3145
subst 3068 152 8 3069 3146
subst 3059 124 20 3067 3147
mp 475 3057 3148
intro 3149
mp 619 286 3150
intro 3151
gen 3152
mp 155 3056 3153
intro 3154
dne 3155
mp 478 286 3156
intro 3157
= 101 102
subst 3012 0 1 286 3030
= 0 3125
refl 1392
law 3162
subst 3161 1392 20 1394 3163
subst 3159 1 0 3160 3164
subst 1364 28 8 286 3165
mp 40 286 3166
intro 3167
dne 3168
mp 478 286 3169
intro 3170
mp 151 3158 3171
intro 3172
dne 3173
mp 478 286 3174
intro 3175
gen 3176
mp 96 286 3177
intro 3178
dne 3179
intro 3180
intro 3181
gen 3182
gen 3183
mp 175 3054 3184
intro 3185
= 11 135
imp 3187 83
all 3188
imp 3189 83
imp 196 3190
all 3191
imp 165 3192
all 3193
imp 86 83
= 11 1
imp 3196 83
all 3197
imp 3198 83
imp 3195 3199
all 3200
ind 165
mp 86 286 495
intro 3203
dne 3204
intro 3205
gen 3206
mp 3201 3202 3207
= 28 323
imp 3209 83
all 3210
imp 3211 83
= 11 440
imp 3213 83
all 3214
imp 3215 83
spec 142 0 286
spec 141 20 3217
imp 269 83
imp 603 83
all 3220
imp 3221 83
imp 3219 3222
spec 3223 0 286
imp 269 641
spec 142 20 286
spec 3225 0 3226
mp 110 3227 286
subst 2437 152 8 3069 3228
mp 478 286 3229
intro 3230
mp 3016 3224 3231
mp 3020 3218 3232
subst 3216 152 8 3069 3233
mp 3212 286 3234
intro 3235
gen 3236
mp 155 3056 3237
intro 3238
dne 3239
mp 3190 286 3240
intro 3241
= 11 323
imp 3243 83
all 3244
imp 3245 83
spec 86 9 286
subst 3246 1 0 3160 3247
mp 3190 286 3248
intro 3249
mp 151 3242 3250
intro 3251
dne 3252
intro 3253
gen 3254
intro 3255
gen 3256
mp 3194 3208 3257
mp 166 3186 3258
intro 3259
= 152 1
imp 3261 83
= 9 152
imp 3263 83
all 3264
imp 3265 83
imp 3262 3266
imp 157 3267
all 3268
imp 1789 83
= 1 152
imp 3271 83
all 3272
imp 3273 83
imp 3270 3274
ind 157
mp 1789 286 1795
intro 3277
dne 3278
intro 3279
mp 3275 3276 3280
= 152 152
spec 3264 0 286
refl 152
law 3284
mp 3282 3283 3285
intro 3286
intro 3287
intro 3288
gen 3289
mp 3269 3281 3290
mp 158 3260 3291
intro 3292
nz 0
law 3294
+ 8 152
= 3296 1434
+ 0 9
= 3298 2
= 9 1
imp 3299 3300
+ 0 135
= 3302 16
= 135 8
imp 3303 3304
all 3305
spec 49 152 286
spec 3306 1 3307
spec 3301 8 3308
+ 20 9
= 3310 0
= 0 1392
refl 1434
law 3313
subst 3312 1434 8 1436 3314
subst 2446 8 1434 3315 286
+ 54 16
= 0 2445
+ 1176 8
= 3319 0
= 1000 210
= 28 45
spec 18 8 286
spec 3322 0 3323
refl 2451
law 3325
subst 3321 11 16 3324 3326
+ 1176 0
+ 54 28
= 3328 3329
spec 3113 8 3114
spec 3330 0 3331
subst 3320 2451 3317 3327 3332
= 2445 16
spec 3322 54 3323
+ 20 54
= 0 3336
= 3336 0
s 1392
= 3339 152
refl 2968
law 3341
subst 3340 1434 8 1436 3342
addS 8 1
law 3344
subst 3338 2968 9 3343 3345
refl 2964
law 3347
subst 3337 2964 9 3346 3348
subst 2066 2964 2067 3335 3349
refl 10
law 3351
subst 3334 9 2067 3350 3352
subst 2446 3111 3317 3333 3353
subst 3318 10 3317 3354 3352
+ 8 210
+ 20 2067
= 3357 0
+ 20 210
= 3359 3329
+ 101 11
+ 8 102
= 3361 3362
all 3363
spec 37 8 286
spec 3364 54 3365
spec 3360 0 3366
subst 3358 2451 3317 3327 3367
= 3310 28
refl 3296
law 3370
subst 3369 152 210 2979 3371
subst 3311 3356 3317 3368 3372
subst 3311 3317 10 3355 3373
subst 3311 10 1434 3316 3374
mp 3297 3309 3375
mp 3261 3295 3376
mp 83 286 3377
intro 3378
gen 3379
mp 146 286 3380
intro 3381
dne 3382
intro 3383
gen 3384
mp 149 3293 3385
intro 3386
= 324 135
imp 3388 83
all 3389
imp 3390 83
spec 3389 0 286
+ 323 8
= 3393 152
= 0 124
refl 28
law 3396
subst 3395 28 8 286 3397
subst 310 8 28 3398 312
= 3393 0
+ 54 45
s 28
s 124
= 0 3403
= 3403 0
+ 45 54
+ 8 101
+ 3407 54
= 3408 0
+ 0 1176
= 3356 2451
spec 37 0 286
spec 36 54 3412
spec 3411 20 3413
+ 0 3336
+ 8 3120
= 3416 11
= 102 2989
spec 18 20 286
spec 3418 54 3419
refl 3415
law 3421
subst 3417 3336 1176 3420 3422
+ 3407 0
= 3424 3362
spec 26 0 286
spec 25 20 3426
spec 3425 54 3427
subst 3409 3415 3410 3423 3428
subst 3409 3410 3401 3414 3429
s 45
= 0 3408
+ 45 1
s 3433
+ 3407 1
s 3435
= 3436 152
add0 45
law 3438
refl 3434
law 3440
subst 3437 3433 45 3439 3441
addS 45 1
law 3443
subst 3409 3434 3431 3442 3444
refl 3406
law 3446
subst 3432 3406 3431 3445 3447
= 3403 152
spec 3418 0 3419
refl 3402
law 3451
subst 3449 28 45 3450 3452
subst 3405 3431 3406 3448 3453
subst 3405 3406 3401 3430 3454
subst 3404 3402 3401 3455 3452
+ 955 8
= 3457 0
+ 54 124
= 3459 210
refl 3329
law 3461
subst 3460 28 45 3450 3462
= 3105 3078
spec 3113 20 3114
spec 3464 0 3465
subst 3458 3329 3401 3463 3466
= 3393 16
= 323 0
= 0 3120
= 3120 0
= 3126 152
refl 3339
law 3473
subst 3472 1392 20 1394 3474
addS 20 1
law 3476
subst 3471 3339 135 3475 3477
refl 3336
law 3479
subst 3470 3336 135 3478 3480
subst 3469 3336 1176 3420 3481
refl 136
law 3483
subst 3468 135 1176 3482 3484
subst 3400 3328 3401 3467 3485
subst 3400 3401 3402 3456 3486
subst 3394 28 8 3399 3487
mp 137 3392 3488
intro 3489
mp 3391 286 3490
intro 3491
gen 3492
mp 96 286 3493
intro 3494
dne 3495
intro 3496
gen 3497
gen 3498
mp 143 3387 3499
intro 3500
+ 545 0
= 3502 122
imp 3503 83
all 3504
imp 3505 83
+ 329 0
= 3507 545
imp 3508 83
all 3509
imp 3510 83
+ 545 11
= 3512 122
spec 3509 11 286
+ 329 21
= 3515 2989
= 0 221
= 0 334
refl 542
law 3519
subst 3518 542 116 286 3520
refl 116
law 3522
subst 3517 116 542 3521 3523
+ 334 0
= 3515 3525
= 0 3079
refl 102
law 3528
subst 3527 102 20 286 3529
subst 3060 20 102 3530 3066
= 3515 0
+ 101 221
+ 8 3533
+ 0 3534
+ 542 102
+ 334 3079
= 0 3537
= 3537 0
+ 8 221
+ 3540 2989
+ 20 220
+ 8 116
+ 3542 3543
= 3544 0
+ 0 3533
+ 8 3546
spec 3364 0 3365
spec 35 3533 3548
+ 221 2989
+ 8 3550
+ 220 3543
+ 20 3552
= 3553 28
= 3552 0
+ 0 545
+ 8 329
= 3557 11
+ 0 220
= 305 3559
spec 18 221 286
spec 3560 101 3561
refl 3556
law 3563
subst 3558 545 3533 3562 3564
+ 342 11
+ 8 428
= 3566 3567
all 3568
spec 37 221 286
spec 3569 0 3570
spec 2887 101 3571
subst 3555 3556 3546 3565 3572
refl 3551
law 3574
subst 3554 3550 3546 3573 3575
+ 3542 0
+ 20 305
= 3577 3578
= 1877 3361
all 3580
spec 26 8 286
spec 3581 221 3582
spec 3579 2989 3583
subst 3545 3551 3547 3576 3584
subst 3545 3547 3535 3549 3585
+ 3540 102
+ 3542 3079
= 3588 3577
refl 3587
law 3590
subst 3589 102 2989 3084 3591
+ 0 3079
= 3537 3593
spec 3560 8 3561
refl 3536
law 3596
subst 3594 542 3540 3595 3597
subst 3539 3587 3541 3592 3598
subst 3539 3541 3535 3586 3599
subst 3538 3536 3535 3600 3597
+ 3533 16
+ 116 220
+ 3603 2983
= 3604 0
+ 0 3540
+ 101 3606
+ 8 3542
+ 116 3608
= 3609 0
+ 101 3540
+ 0 3611
+ 116 3542
+ 8 3613
= 3614 11
+ 116 28
+ 20 117
= 3616 3617
spec 3094 8 3095
spec 3618 221 3619
refl 3612
law 3621
subst 3615 3611 3534 3620 3622
+ 116 11
+ 8 117
= 3624 3625
spec 3094 0 3095
spec 3626 3540 3627
subst 3610 3612 3535 3623 3628
+ 221 16
+ 101 3630
+ 220 2983
+ 116 3632
= 3633 117
= 3632 0
+ 0 542
+ 8 334
= 3637 11
refl 3636
law 3639
subst 3638 542 3540 3595 3640
spec 2887 8 3571
subst 3635 3636 3606 3641 3642
refl 3631
law 3644
subst 3634 3630 3606 3643 3645
+ 3603 0
+ 116 305
= 3647 3648
+ 542 0
= 3650 3091
all 3651
spec 26 101 286
spec 3652 221 3653
spec 3649 16 3654
subst 3605 3631 3607 3646 3655
subst 3605 3607 3535 3629 3656
+ 3533 11
+ 3603 21
= 3659 3647
refl 3658
law 3661
subst 3660 11 16 3324 3662
= 3515 1902
refl 3512
law 3665
subst 3664 545 3533 3562 3666
subst 3532 3658 3602 3663 3667
subst 3532 3602 3535 3657 3668
subst 3532 3535 3536 3601 3669
subst 3526 102 20 3531 3670
subst 3516 542 116 3524 3671
mp 3513 3514 3672
intro 3673
mp 3511 286 3674
intro 3675
gen 3676
mp 105 286 3677
intro 3678
dne 3679
mp 3506 286 3680
intro 3681
gen 3682
mp 120 286 3683
intro 3684
dne 3685
intro 3686
intro 3687
gen 3688
gen 3689
gen 3690
gen 3691
mp 134 3501 3692
intro 3693
= 117 20
imp 3695 83
all 3696
imp 3697 83
= 287 101
imp 3699 83
all 3700
imp 3701 83
= 3624 20
spec 3700 11 286
+ 221 21
= 3705 0
= 3705 16
= 0 116
= 0 1370
refl 3079
law 3710
subst 3709 3079 101 286 3711
refl 101
law 3713
subst 3708 101 3079 3712 3714
+ 0 3543
+ 3079 0
+ 1370 8
= 0 3718
= 3718 0
+ 3543 0
+ 20 221
+ 3722 8
= 3723 0
+ 8 2911
spec 35 116 3548
+ 20 542
= 3727 28
spec 2787 0 2788
refl 3625
law 3730
subst 3728 117 2911 3729 3731
+ 3722 0
+ 20 287
= 3733 3734
spec 3581 116 3582
spec 3735 0 3736
subst 3724 3625 3725 3732 3737
subst 3724 3725 3716 3726 3738
= 3718 16
spec 2787 8 2788
refl 3717
law 3742
subst 3740 3079 3543 3741 3743
subst 3720 3721 3716 3739 3744
subst 3719 3717 3716 3745 3743
+ 116 16
+ 221 2983
= 3748 0
+ 8 1370
= 3750 11
refl 3593
law 3752
subst 3751 3079 3543 3741 3753
spec 2888 0 2889
spec 3093 8 3755
subst 3749 3593 3716 3754 3756
= 3705 287
refl 3624
law 3759
subst 3758 11 16 3324 3760
subst 3706 3747 3716 3757 3761
subst 3706 3716 3717 3746 3762
subst 3707 3079 101 3715 3763
subst 3706 102 20 3531 3764
mp 3703 3704 3765
intro 3766
mp 3702 286 3767
intro 3768
gen 3769
mp 105 286 3770
intro 3771
dne 3772
mp 3698 286 3773
intro 3774
gen 3775
mp 105 286 3776
intro 3777
dne 3778
intro 3779
intro 3780
gen 3781
gen 3782
gen 3783
mp 115 3694 3784
intro 3785
= 1434 0
spec 95 1 286
= 1392 0
subst 3789 8 0 286 1436
mp 3787 3788 3790
intro 3791
intro 3792
gen 3793
gen 3794
mp 100 3786 3795
intro 3796
= 2961 152
spec 89 54 286
= 0 9
subst 3800 152 210 2979 3285
subst 2966 210 152 3801 2963
mp 3798 3799 3802
intro 3803
gen 3804
mp 92 3797 3805
intro 3806
spec 84 0 286
mp 6 3808 2946
intro 3809
gen 3810
mp 87 3807 3811
intro 3812
* 202 8
= 3814 0
* 0 21
* 8 202
= 3817 0
* 0 20
+ 3819 64
* 8 101
* 8 20
+ 3821 3822
= 3823 0
+ 70 64
+ 2746 3822
= 3826 2748
spec 66 0 286
spec 65 8 3828
refl 3825
law 3830
subst 3827 64 59 3829 3831
+ 0 3822
= 3823 3833
spec 65 20 3828
refl 3820
law 3836
subst 3834 3819 70 3835 3837
subst 3824 3825 77 3832 3838
* 8 102
+ 3821 59
= 3840 3841
spec 74 0 286
spec 73 20 3843
spec 3842 8 3844
subst 3818 3820 77 3839 3845
* 202 0
* 0 202
= 3847 3848
spec 66 21 286
spec 3849 0 3850
subst 3815 3816 77 3846 3851
gen 3852
gen 3853
gen 3854
mp 81 3813 3855
intro 3856
* 20 3296
* 20 152
+ 69 3859
= 3858 3860
imp 72 3861
all 3862
* 8 2
* 8 1
+ 59 3865
= 3864 3866
ind 72
* 20 1434
= 3869 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 3873 3874
* 20 1
= 0 3876
mul0 8
law 3878
refl 3865
law 3880
subst 3877 3865 1 3879 3881
refl 3872
law 3883
subst 3875 1 3865 3882 3884
= 0 3873
add0 59
law 3887
subst 3886 3872 59 3888 3884
subst 3871 3872 3866 3885 3889
= 3869 70
refl 3864
law 3892
subst 3891 2 0 1482 3893
subst 3870 59 3866 3890 3894
mp 3867 3868 3895
* 101 3310
= 3897 0
* 20 12
* 101 748
= 3900 0
+ 68 20
* 101 21
+ 3903 101
= 3904 0
+ 71 20
* 101 20
+ 3907 2746
+ 3908 101
= 3909 0
+ 70 20
+ 69 3911
+ 2746 101
+ 3907 3913
+ 3907 0
= 3914 3915
* 101 9
= 0 3917
mulS 20 0
law 3919
refl 3859
law 3921
subst 3918 3859 3911 3920 3922
refl 3912
law 3924
subst 3916 3911 3859 3923 3925
+ 3908 0
+ 3907 2748
= 3927 3928
* 116 101
+ 3930 8
+ 3931 0
+ 3930 11
= 3932 3933
all 3934
spec 26 69 286
spec 3935 70 3936
spec 3929 20 3937
subst 3910 3912 3860 3926 3938
= 3904 2989
refl 3902
law 3941
subst 3940 68 71 286 3942
subst 3905 3906 3860 3939 3943
mulS 20 11
law 3945
subst 3901 3902 3860 3944 3946
* 101 0
= 3897 3948
addS 8 0
law 3950
refl 3858
law 3952
subst 3949 3296 12 3951 3953
subst 3898 3899 3860 3947 3954
intro 3955
gen 3956
mp 3863 3896 3957
gen 3958
gen 3959
mp 75 3857 3960
intro 3961
* 8 152
* 152 8
= 3963 3964
imp 65 3965
all 3966
* 0 1
= 3968 51
ind 65
= 3865 0
= 0 767
refl 51
law 3973
subst 3972 51 1 1417 3974
mul0 0
law 3976
subst 3971 1 51 3975 3977
mp 3969 3970 3978
* 20 9
= 3980 0
+ 59 8
+ 69 20
= 3983 0
+ 64 8
* 9 20
= 0 3986
spec 62 0 286
spec 61 8 3988
refl 3964
law 3990
subst 3987 3964 3985 3989 3991
= 3983 45
refl 3982
law 3994
subst 3993 59 64 286 3995
subst 3984 3985 3964 3992 3996
mulS 8 0
law 3998
subst 3981 3982 3964 3997 3999
intro 4000
gen 4001
mp 3967 3979 4002
gen 4003
mp 67 3962 4004
intro 4005
* 9 152
+ 3963 152
= 4007 4008
imp 61 4009
all 4010
* 152 1
+ 3968 1
= 4012 4013
ind 61
* 9 1
= 4016 0
+ 3865 1
= 0 4018
add0 3968
law 4020
refl 4013
law 4022
subst 4019 4013 3968 4021 4023
= 0 3865
refl 3968
law 4026
subst 4025 3968 1 3977 4027
subst 1557 3968 4013 4024 4028
mul0 152
law 4030
subst 4017 1 4013 4029 4031
mp 4014 4015 4032
* 135 9
= 4034 0
+ 58 9
* 135 8
+ 4037 135
= 4038 0
+ 60 9
+ 69 8
+ 4041 135
= 4042 0
+ 60 8
s 4044
+ 4041 20
s 4046
= 4047 0
+ 3982 0
s 4049
+ 3983 8
s 4051
= 4052 0
+ 3982 152
+ 3983 9
= 4055 3298
= 0 3980
refl 3963
law 4058
subst 4057 3963 3982 3999 4059
refl 4054
law 4061
subst 4056 3982 3963 4060 4062
= 0 4055
addS 3982 0
law 4065
subst 4064 4054 4050 4066 4062
subst 4053 4054 4008 4063 4067
= 4047 152
+ 4041 0
+ 3874 8
= 4070 4071
+ 3907 8
+ 4073 0
+ 3915 8
= 4074 4075
all 4076
spec 32 59 286
spec 4077 0 4078
spec 4072 8 4079
refl 4045
law 4081
subst 4069 4044 4049 4080 4082
subst 4048 4050 4008 4068 4083
addS 60 8
law 4085
subst 4043 4045 4008 4084 4086
= 4038 3302
refl 4036
law 4089
subst 4088 58 60 286 4090
subst 4039 4040 4008 4087 4091
mulS 9 0
law 4093
subst 4035 4036 4008 4092 4094
intro 4095
gen 4096
mp 4011 4033 4097
gen 4098
mp 63 4006 4099
intro 4100
* 54 152
= 4102 152
imp 56 4103
all 4104
* 54 1
= 4106 1
ind 56
mul0 54
law 4109
mp 4107 4108 4110
* 54 9
= 4112 0
= 2447 0
s 1130
s 2455
= 4116 0
s 55
s 759
= 4119 152
refl 4118
law 4121
subst 4120 55 0 286 4122
= 4116 152
add0 55
law 4125
refl 4115
law 4127
subst 4124 1130 55 4126 4128
subst 4117 4118 152 4123 4129
addS 55 1
law 4131
subst 4114 4115 152 4130 4132
mulS 54 0
law 4134
subst 4113 939 152 4133 4135
intro 4136
gen 4137
mp 4105 4111 4138
mp 57 4101 4139
intro 4140
* 1 152
= 4142 1
imp 52 4143
all 4144
* 1 1
= 4146 1
ind 52
mul0 1
law 4149
mp 4147 4148 4150
* 1 9
= 4152 0
= 2517 0
add0 51
law 4155
subst 4154 51 1 286 4156
mulS 1 0
law 4158
subst 4153 940 1 4157 4159
intro 4160
gen 4161
mp 4145 4151 4162
mp 53 4141 4163
intro 4164
= 102 28
= 101 20
imp 4166 4167
= 117 11
imp 4169 1363
all 4170
spec 43 20 286
spec 4171 8 4172
spec 4168 0 4173
= 3407 0
spec 17 8 2962
subst 4175 16 11 4176 286
subst 1690 45 11 4177 3450
mp 39 4174 4178
intro 4179
gen 4180
gen 4181
gen 4182
mp 50 4165 4183
intro 4184
+ 20 152
= 4186 3296
imp 4187 40
imp 41 4188
all 4189
= 1434 2
imp 4191 93
ind 41
subst 3789 2 0 1482 286
subst 201 1434 0 4194 3315
intro 4195
mp 4192 4193 4196
= 3402 12
inj 28 11
law 4199
+ 101 9
= 4201 0
subst 4202 3296 12 3951 286
= 0 4201
addS 20 0
law 4205
refl 4186
law 4207
subst 4204 4186 3402 4206 4208
subst 3405 4186 12 4203 4209
mp 4198 4200 4210
mp 39 286 4211
intro 4212
intro 4213
gen 4214
mp 4190 4197 4215
gen 4216
gen 4217
mp 44 4185 4218
intro 4219
+ 101 21
= 4221 0
+ 202 8
= 4223 0
+ 2983 0
+ 2984 0
+ 20 102
= 4226 4227
spec 3581 20 3582
spec 4228 0 4229
= 4223 16
spec 3418 8 3419
refl 22
law 4233
subst 4231 21 2983 4232 4234
subst 4224 4225 34 4230 4235
= 0 4223
+ 202 0
+ 101 28
= 4238 4239
= 3717 3624
all 4241
spec 26 20 286
spec 4242 8 4243
spec 4240 0 4244
subst 4237 22 23 4245 4234
subst 4222 22 34 4236 4246
gen 4247
gen 4248
gen 4249
mp 38 4220 4250
intro 4251
+ 20 16
= 0 696
spec 4242 0 4243
spec 3580 8 4255
refl 29
law 4257
subst 4254 29 4253 4256 4258
= 4221 102
refl 23
law 4261
subst 4260 11 16 3324 4262
subst 4222 4253 29 4259 4263
subst 4224 23 29 4264 4245
gen 4265
gen 4266
gen 4267
mp 33 4252 4268
intro 4269
+ 21 152
+ 20 3296
= 4271 4272
imp 24 4273
all 4274
+ 11 1
+ 8 2
= 4276 4277
ind 24
+ 21 1
= 4280 0
= 21 28
= 0 1434
refl 2
law 4284
subst 4283 2 0 1482 4285
refl 11
law 4287
subst 4282 0 2 4286 4288
add0 11
law 4290
subst 4281 11 4277 4289 4291
mp 4278 4279 4292
+ 202 9
= 4294 0
s 22
s 4223
= 4297 0
s 23
s 4221
= 4300 0
+ 20 12
+ 101 748
= 4303 102
= 0 3310
subst 4305 3296 12 3951 3371
refl 4302
law 4307
subst 4304 12 3296 4306 4308
= 0 4303
addS 20 11
law 4311
subst 4310 4302 4299 4312 4308
subst 4301 4302 4272 4309 4313
= 4297 152
refl 4296
law 4316
subst 4315 22 23 286 4317
subst 4298 4299 4272 4314 4318
addS 21 0
law 4320
subst 4295 4296 4272 4319 4321
intro 4322
gen 4323
mp 4275 4293 4324
gen 4325
gen 4326
mp 27 4270 4327
intro 4328
+ 152 8
= 3296 4330
imp 17 4331
all 4332
= 2 5
ind 17
= 0 1428
refl 5
law 4337
subst 4336 5 0 2946 4338
subst 3787 0 5 4339 1482
mp 4334 4335 4340
s 16
+ 9 20
= 0 4343
spec 14 0 286
spec 13 8 4345
refl 4330
law 4347
subst 4344 4330 4342 4346 4348
= 748 152
subst 4350 11 16 286 2619
subst 2450 4342 4330 4349 4351
subst 3311 12 4330 4352 3951
intro 4353
gen 4354
mp 4333 4341 4355
gen 4356
mp 19 4329 4357
intro 4358
+ 9 152
s 3296
= 4360 4361
imp 13 4362
all 4363
+ 152 1
= 4365 2967
ind 13
+ 9 1
= 4368 0
subst 3263 0 2 4286 3285
add0 152
law 4371
subst 4369 152 2967 4370 4372
mp 4366 4367 4373
+ 135 9
= 4375 0
s 10
s 2445
= 4378 0
s 12
s 748
= 4381 152
refl 4380
law 4383
subst 4382 12 3296 4306 4384
= 4378 152
refl 4377
law 4387
subst 4386 10 12 286 4388
subst 4379 4380 4361 4385 4389
addS 9 0
law 4391
subst 4376 4377 4361 4390 4392
intro 4393
gen 4394
mp 4364 4374 4395
gen 4396
mp 15 4359 4397
intro 4398
+ 1 152
= 4400 152
imp 6 4401
all 4402
ind 6
mp 1013 4404 1442
+ 1 9
= 4406 0
s 5
s 1428
= 4409 152
refl 4408
law 4411
subst 4410 5 0 286 4412
addS 1 0
law 4414
subst 4407 4408 152 4413 4415
intro 4416
gen 4417
mp 4403 4405 4418
mp 7 4399 4419
intro 4420
gen 1482
mp 4 4421 4422"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 9
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 2
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 1
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 9 result1
    (link Peanis.Theory.pa target part1.rest 2 result2
    (link Peanis.Theory.pa target part2.rest 1 result3 bodyOk))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = n1) → False)) → False) → ((n0 + n2) = n1)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → (n2 = 0)) → False)) → False) → (((((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False) → ((n3 = (n0 + n4)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (((n0 + n4) = n3) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → False)) → False)) → ((((((∀ n4 : Nat, (((n0 + n4) = n3) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False) → ((n3 = (n0 + n4)) → False)) → False) → False)) → False)) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, ((n0 + n4) = n1)) → ((n0 + n2) = n1)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (n2 = 0))) → (((∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n2)) ∧ (n3 = (n0 + n4)))) → ((∃ n4 : Nat, ((n0 + n4) = n3)) ∧ (∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)))) ∧ (((∃ n4 : Nat, ((n0 + n4) = n3)) ∧ (∃ n4 : Nat, (((Nat.succ n3) + n4) = n1))) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n2)) ∧ (n3 = (n0 + n4))))))))))) :=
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
