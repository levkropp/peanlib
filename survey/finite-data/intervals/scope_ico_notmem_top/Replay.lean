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
v n0
+ 0 1
v n2
= 2 3
bot
imp 4 5
all 6
imp 7 5
+ 3 1
v n1
= 9 10
imp 8 11
= 9 0
imp 13 5
all 14
imp 15 5
z
= 1 17
imp 16 18
imp 19 5
imp 12 20
imp 21 5
s 10
+ 23 1
= 24 3
imp 25 5
all 26
imp 27 5
= 3 2
imp 29 5
imp 28 30
imp 31 5
imp 32 5
all 33
imp 34 5
imp 35 5
imp 22 36
all 37
all 38
all 39"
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
= 124 20
imp 121 266
= 102 116
imp 268 83
all 269
imp 270 83
= 8 1
imp 271 272
imp 273 83
imp 267 274
imp 275 83
= 10 101
imp 277 83
all 278
imp 279 83
= 8 117
imp 281 83
imp 280 282
imp 283 83
imp 284 83
all 285
imp 286 83
= 117 8
imp 288 83
all 289
imp 290 83
imp 280 83
imp 291 292
imp 293 83
imp 287 294
imp 294 287
imp 296 83
imp 295 297
imp 298 83
imp 276 299
all 300
all 301
all 302
all 303
= 136 20
imp 305 83
all 306
imp 307 83
hyp
spec 148 8 309
imp 308 83
imp 106 311
= 20 102
imp 313 83
imp 192 314
imp 315 83
imp 316 83
all 317
imp 318 83
imp 312 83
imp 319 320
imp 320 319
imp 322 83
imp 321 323
imp 106 94
imp 179 150
imp 326 83
imp 325 327
imp 328 83
+ 221 0
= 330 116
imp 331 83
all 332
imp 333 83
+ 116 8
= 335 101
imp 334 336
= 117 221
imp 338 83
all 339
imp 340 83
imp 341 272
imp 342 83
imp 337 343
imp 344 83
= 8 330
imp 346 83
imp 280 347
imp 348 83
imp 349 83
all 350
imp 351 83
= 330 8
imp 353 83
all 354
imp 355 83
= 10 116
imp 357 83
all 358
imp 359 83
imp 360 83
imp 356 361
imp 362 83
imp 352 363
imp 363 352
imp 365 83
imp 364 366
imp 367 83
imp 345 368
all 369
+ 220 0
= 371 101
imp 372 83
all 373
imp 374 83
+ 221 8
= 376 20
imp 375 377
= 102 220
imp 379 83
all 380
imp 381 83
imp 382 272
imp 383 83
imp 378 384
imp 385 83
= 8 371
imp 387 83
imp 280 388
imp 389 83
imp 390 83
all 391
imp 392 83
= 371 8
imp 394 83
all 395
imp 396 83
imp 397 292
imp 398 83
imp 393 399
imp 399 393
imp 401 83
imp 400 402
imp 403 83
imp 386 404
all 405
all 406
spec 303 20 309
spec 407 8 408
spec 370 0 409
spec 300 8 410
mp 329 411 309
mp 321 309 309
intro 413
intro 414
mp 324 412 415
intro 416
dne 417
mp 319 418 309
mp 308 309 309
intro 420
intro 421
mp 312 419 422
intro 423
dne 424
mp 308 310 425
intro 426
intro 427
gen 428
gen 429
gen 430
intro 431
= 330 20
imp 433 83
all 434
imp 435 83
= 136 116
imp 437 83
all 438
imp 439 83
imp 440 83
imp 436 441
imp 442 83
imp 341 83
= 122 101
= 0 20
refl 8
law 447
subst 446 8 117 309 448
+ 220 8
= 371 450
imp 451 83
all 452
imp 453 83
spec 246 116 309
spec 454 0 455
subst 397 117 8 449 456
mp 436 309 457
s 101
+ 459 0
= 460 8
imp 461 83
all 462
imp 463 83
+ 220 116
= 10 465
imp 466 83
all 467
imp 468 83
+ 220 20
s 470
+ 471 0
= 472 450
imp 473 83
all 474
imp 475 83
imp 171 476
v n7
+ 478 20
s 479
+ 480 0
+ 478 8
= 481 482
imp 483 83
all 484
imp 485 83
imp 171 486
all 487
spec 256 116 309
spec 488 0 489
spec 477 20 490
mp 280 491 309
subst 469 117 8 449 492
subst 464 122 101 309 493
mp 440 458 494
intro 495
intro 496
imp 334 445
= 20 1
imp 341 499
imp 500 83
imp 498 501
imp 502 83
= 371 221
imp 504 83
all 505
imp 506 83
imp 507 331
= 330 220
imp 509 83
all 510
imp 511 83
imp 512 150
imp 513 83
imp 508 514
imp 515 83
imp 516 508
= 28 220
imp 518 83
all 519
imp 520 83
= 11 221
imp 521 522
= 371 20
imp 524 83
all 525
imp 526 83
imp 527 150
imp 528 83
imp 523 529
imp 530 83
imp 531 523
all 532
spec 187 101 309
spec 533 116 534
spec 517 20 535
mp 503 536 309
s 221
+ 538 0
= 539 116
imp 540 83
all 541
imp 542 83
= 330 538
imp 544 83
all 545
imp 546 83
s 220
= 371 548
imp 549 83
all 550
imp 551 83
+ 548 0
= 553 8
imp 554 83
all 555
imp 556 83
imp 557 397
imp 552 558
+ 478 0
= 560 20
imp 561 83
all 562
imp 563 83
= 560 8
imp 565 83
all 566
imp 567 83
imp 97 568
imp 564 569
all 570
s 116
spec 114 116 309
spec 571 572 573
spec 559 101 574
spec 91 116 309
mp 547 575 576
imp 356 83
= 10 221
imp 579 83
all 580
imp 581 83
imp 578 582
spec 194 101 309
spec 583 116 584
mp 444 585 309
mp 543 577 586
mp 334 537 587
mp 445 497 588
mp 443 309 589
intro 590
spec 148 0 309
= 10 1
imp 593 83
all 594
imp 595 83
= 136 1
imp 597 83
all 598
imp 599 83
imp 86 171
imp 600 601
= 460 20
imp 603 83
all 604
imp 605 83
imp 97 464
imp 606 607
all 608
spec 114 152 309
spec 609 1 610
spec 602 0 611
imp 516 513
imp 531 528
all 614
spec 260 101 309
spec 615 116 616
spec 613 20 617
mp 503 618 309
mp 341 619 309
subst 171 20 1 620 309
mp 596 612 621
spec 86 0 309
mp 86 622 623
mp 147 592 624
intro 625
dne 626
mp 443 309 627
intro 628
mp 444 591 629
intro 630
dne 631
intro 632
mp 281 309 309
intro 634
intro 635
mp 283 309 636
intro 637
dne 638
mp 281 633 639
intro 640
mp 280 309 309
intro 642
intro 643
mp 283 309 644
intro 645
dne 646
mp 280 641 647
mp 443 309 648
intro 649
gen 650
mp 286 309 651
intro 652
dne 653
intro 654
mp 295 309 655
= 20 330
imp 657 83
imp 360 658
imp 659 83
imp 660 83
all 661
imp 662 83
spec 661 0 309
s 376
+ 665 0
+ 221 101
= 666 667
imp 668 83
all 669
imp 670 83
imp 476 171
imp 486 171
all 673
spec 264 116 309
spec 674 0 675
spec 672 20 676
= 472 8
imp 678 83
all 679
imp 680 83
= 0 667
refl 122
law 683
subst 682 122 101 309 684
= 0 376
refl 117
law 687
subst 686 117 8 309 688
subst 582 8 117 689 309
subst 681 101 122 685 690
mp 671 677 691
mp 280 309 692
mp 281 693 689
intro 694
mp 284 664 695
intro 696
mp 663 309 697
intro 698
gen 699
mp 290 309 700
intro 701
dne 702
intro 703
imp 334 118
imp 341 150
imp 706 83
imp 705 707
imp 708 83
imp 709 705
= 28 221
imp 711 83
all 712
imp 713 83
= 11 116
imp 714 715
imp 436 150
imp 717 83
imp 716 718
imp 719 83
imp 720 716
all 721
spec 187 20 309
spec 722 101 723
spec 710 8 724
mp 276 725 309
+ 572 0
= 727 101
imp 728 83
all 729
imp 730 83
= 117 572
imp 732 83
all 733
imp 734 83
= 539 8
imp 736 83
all 737
imp 738 83
imp 739 356
imp 547 740
imp 97 397
imp 527 742
all 743
spec 114 101 309
spec 744 459 745
spec 741 20 746
spec 91 101 309
mp 735 747 748
= 727 9
imp 750 83
all 751
imp 752 83
= 539 135
imp 754 83
all 755
imp 756 83
imp 171 739
imp 757 758
= 553 20
imp 760 83
all 761
imp 762 83
imp 97 557
imp 763 764
all 765
spec 114 459 309
spec 766 152 767
spec 759 20 768
= 539 9
imp 770 83
all 771
imp 772 83
imp 356 773
spec 142 101 309
spec 774 0 775
mp 291 776 309
mp 753 769 777
mp 280 778 309
mp 731 749 779
mp 121 726 780
mp 266 704 781
intro 782
mp 293 309 644
intro 784
dne 785
mp 280 783 786
intro 787
mp 291 309 309
intro 789
intro 790
mp 293 309 791
intro 792
dne 793
mp 291 788 794
intro 795
mp 296 656 796
intro 797
intro 798
gen 799
gen 800
gen 801
gen 802
mp 304 432 803
intro 804
imp 163 83
spec 194 0 309
spec 193 8 807
+ 124 20
s 809
+ 810 0
= 811 809
imp 812 83
all 813
imp 814 83
spec 148 29 309
+ 248 8
+ 817 0
= 818 809
imp 819 83
all 820
imp 821 83
= 811 817
imp 823 83
all 824
imp 825 83
+ 122 101
s 827
+ 828 0
s 224
+ 830 20
= 829 831
imp 832 83
all 833
imp 834 83
+ 831 0
= 836 8
imp 837 83
all 838
imp 839 83
= 829 8
imp 841 83
all 842
imp 843 83
imp 840 844
imp 835 845
+ 667 116
s 847
+ 848 0
= 849 20
imp 850 83
all 851
imp 852 83
= 849 8
imp 854 83
all 855
imp 856 83
imp 97 857
imp 853 858
all 859
s 21
+ 861 0
s 29
spec 114 863 309
spec 860 862 864
spec 846 29 865
+ 863 1
= 867 862
spec 824 1 309
+ 810 1
= 870 0
* 54 8
* 54 20
+ 873 54
+ 872 874
+ 55 875
= 0 817
= 817 0
+ 51 875
* 1 8
+ 213 1
+ 880 881
+ 55 882
+ 879 883
+ 875 882
= 885 875
+ 1 54
= 887 54
* 54 101
+ 889 54
+ 873 890
* 1 101
+ 892 1
+ 213 893
+ 891 894
= 895 891
+ 51 891
+ 55 894
+ 897 898
+ 55 891
= 899 900
imp 896 901
imp 888 902
* 54 116
+ 904 54
+ 889 905
* 1 116
+ 907 1
+ 892 908
+ 906 909
= 910 8
+ 51 906
+ 55 909
+ 912 913
+ 55 8
= 914 915
imp 911 916
imp 888 917
all 918
= 887 20
* 54 221
+ 921 54
+ 904 922
* 1 221
+ 924 1
+ 907 925
+ 923 926
= 927 8
+ 51 923
+ 55 926
+ 929 930
= 931 231
imp 928 932
imp 920 933
all 934
all 935
* 54 220
+ 937 54
+ 921 938
+ 939 101
= 940 8
+ 51 939
+ 55 101
+ 942 943
= 944 231
imp 941 945
imp 920 946
all 947
all 948
all 949
+ 51 116
+ 951 943
= 952 231
imp 225 953
imp 920 954
all 955
all 956
all 957
all 958
+ 1 221
= 960 20
+ 951 229
= 962 231
imp 225 963
imp 961 964
all 965
all 966
all 967
all 968
all 969
spec 240 1 309
spec 970 54 971
spec 959 875 972
spec 950 882 973
spec 936 54 974
spec 919 875 975
spec 903 0 976
spec 6 54 309
mp 888 977 978
+ 874 881
= 980 874
+ 54 1
= 982 54
+ 890 893
= 984 890
+ 55 890
+ 51 893
+ 986 987
= 988 986
imp 985 989
imp 983 990
+ 905 908
= 992 8
+ 55 905
+ 51 908
+ 994 995
= 996 915
imp 993 997
imp 983 998
all 999
= 982 20
+ 922 925
= 1002 8
+ 55 922
+ 51 925
+ 1004 1005
= 1006 231
imp 1003 1007
imp 1001 1008
all 1009
all 1010
+ 938 101
= 1012 8
+ 55 938
+ 51 101
+ 1014 1015
= 1016 231
imp 1013 1017
imp 1001 1018
all 1019
all 1020
all 1021
+ 55 116
+ 1023 1015
= 1024 231
imp 225 1025
imp 1001 1026
all 1027
all 1028
all 1029
all 1030
+ 54 221
= 1032 20
+ 1023 229
= 1034 231
imp 225 1035
imp 1033 1036
all 1037
all 1038
all 1039
all 1040
all 1041
spec 240 54 309
spec 1042 1 1043
spec 1031 874 1044
spec 1022 881 1045
spec 1011 54 1046
spec 1000 874 1047
spec 991 8 1048
spec 3 54 309
mp 983 1049 1050
+ 55 54
+ 51 1
+ 1052 1053
= 1054 1052
imp 983 1055
imp 983 1056
= 982 8
= 1054 915
imp 1058 1059
imp 983 1060
all 1061
= 1054 231
imp 1058 1063
imp 1001 1064
all 1065
all 1066
+ 54 101
= 1068 8
+ 1052 1015
= 1070 231
imp 1069 1071
imp 1001 1072
all 1073
all 1074
all 1075
spec 1031 54 1044
spec 1076 1 1077
spec 1067 54 1078
spec 1062 54 1079
spec 1057 20 1080
mp 983 1081 1050
mp 983 1082 1050
mp 981 1051 1083
mp 886 979 1084
= 0 883
= 861 879
+ 880 891
= 248 1088
+ 1088 0
= 817 1090
imp 93 1091
imp 1089 1092
= 830 8
= 831 11
imp 201 1095
imp 1094 1096
all 1097
+ 221 116
s 1099
= 1100 8
+ 1100 20
= 1102 11
imp 201 1103
imp 1101 1104
all 1105
all 1106
spec 208 861 309
spec 1107 0 1108
spec 1098 879 1109
spec 1093 883 1110
= 248 0
+ 54 21
+ 54 202
= 1114 0
+ 213 54
+ 880 1116
+ 51 1117
+ 873 1
+ 872 1119
+ 51 1120
+ 1118 1121
+ 1117 1120
= 1123 875
+ 1 1
= 1125 1
+ 892 54
+ 213 1127
+ 889 1
+ 873 1129
+ 1128 1130
= 1131 891
+ 51 1128
+ 51 1130
+ 1133 1134
= 1135 897
imp 1132 1136
imp 1126 1137
+ 907 54
+ 892 1139
+ 904 1
+ 889 1141
+ 1140 1142
= 1143 8
+ 51 1140
+ 51 1142
+ 1145 1146
+ 51 8
= 1147 1148
imp 1144 1149
imp 1126 1150
all 1151
= 1125 20
+ 924 54
+ 907 1154
+ 921 1
+ 904 1156
+ 1155 1157
= 1158 8
+ 51 1155
+ 51 1157
+ 1160 1161
= 1162 231
imp 1159 1163
imp 1153 1164
all 1165
all 1166
* 1 220
+ 1168 54
+ 924 1169
+ 1170 101
= 1171 8
+ 51 1170
+ 1173 1015
= 1174 231
imp 1172 1175
imp 1153 1176
all 1177
all 1178
all 1179
+ 951 1015
= 1181 231
imp 225 1182
imp 1153 1183
all 1184
all 1185
all 1186
all 1187
spec 970 1 971
spec 1188 1117 1189
spec 1180 1120 1190
spec 1167 1 1191
spec 1152 875 1192
spec 1138 0 1193
spec 3 1 309
mp 1126 1194 1195
+ 1116 1119
= 1197 874
+ 1127 1129
= 1199 890
+ 51 1127
+ 55 1129
+ 1201 1202
= 1203 986
imp 1200 1204
imp 888 1205
+ 1139 1141
= 1207 8
+ 51 1139
+ 55 1141
+ 1209 1210
= 1211 915
imp 1208 1212
imp 888 1213
all 1214
+ 1154 1156
= 1216 8
+ 51 1154
+ 55 1156
+ 1218 1219
= 1220 231
imp 1217 1221
imp 920 1222
all 1223
all 1224
+ 1169 101
= 1226 8
+ 51 1169
+ 1228 943
= 1229 231
imp 1227 1230
imp 920 1231
all 1232
all 1233
all 1234
spec 959 1116 972
spec 1235 1119 1236
spec 1225 54 1237
spec 1215 874 1238
spec 1206 8 1239
mp 888 1240 978
+ 51 54
+ 55 1
+ 1242 1243
= 1244 1052
imp 983 1245
imp 888 1246
= 1244 915
imp 1058 1248
imp 888 1249
all 1250
= 1244 231
imp 1058 1252
imp 920 1253
all 1254
all 1255
+ 1242 943
= 1257 231
imp 1069 1258
imp 920 1259
all 1260
all 1261
all 1262
spec 959 54 972
spec 1263 1 1264
spec 1256 54 1265
spec 1251 54 1266
spec 1247 20 1267
mp 888 1268 978
mp 983 1269 1050
mp 1198 1241 1270
mp 1124 1196 1271
= 21 1121
= 54 1118
+ 880 1128
= 54 1275
= 202 0
+ 1275 0
= 1114 1278
imp 1277 1279
imp 1276 1280
= 54 8
= 224 0
+ 54 224
= 1284 11
imp 1283 1285
imp 1282 1286
all 1287
+ 54 20
= 1289 11
imp 201 1290
imp 1282 1291
all 1292
all 1293
spec 208 54 309
spec 1294 21 1295
spec 1288 1118 1296
spec 1281 1121 1297
= 54 1117
= 54 0
+ 880 0
= 54 1301
imp 1300 1302
spec 218 0 309
spec 217 54 1304
spec 1303 1117 1305
= 54 1116
= 54 214
imp 1300 1308
+ 892 0
= 8 1310
imp 93 1311
all 1312
spec 218 8 309
spec 1313 54 1314
spec 1309 1116 1315
= 54 54
= 54 1310
imp 1300 1318
+ 907 0
= 8 1320
imp 93 1321
all 1322
spec 218 20 309
spec 1323 54 1324
spec 1319 54 1325
refl 54
law 1327
mp 1317 1326 1328
mp 1307 1316 1329
mp 1299 1306 1330
mp 1274 1298 1331
+ 880 1119
+ 51 1333
+ 872 881
+ 51 1335
+ 1334 1336
+ 1333 1335
= 1338 1120
+ 213 1129
+ 873 893
+ 1340 1341
= 1342 1130
+ 51 1340
+ 51 1341
+ 1344 1345
= 1346 1134
imp 1343 1347
imp 1126 1348
+ 892 1141
+ 889 908
+ 1350 1351
= 1352 8
+ 51 1350
+ 51 1351
+ 1354 1355
= 1356 1148
imp 1353 1357
imp 1126 1358
all 1359
+ 907 1156
+ 904 925
+ 1361 1362
= 1363 8
+ 51 1361
+ 51 1362
+ 1365 1366
= 1367 231
imp 1364 1368
imp 1153 1369
all 1370
all 1371
+ 937 1
+ 924 1373
+ 1374 101
= 1375 8
+ 51 1374
+ 1377 1015
= 1378 231
imp 1376 1379
imp 1153 1380
all 1381
all 1382
all 1383
spec 1188 1333 1189
spec 1384 1335 1385
spec 1372 1 1386
spec 1360 1120 1387
spec 1349 0 1388
mp 1126 1389 1195
+ 1119 881
= 1391 1119
+ 1129 893
= 1393 1129
+ 51 1129
+ 55 893
+ 1395 1396
= 1397 1202
imp 1394 1398
imp 888 1399
+ 1141 908
= 1401 8
+ 51 1141
+ 55 908
+ 1403 1404
= 1405 915
imp 1402 1406
imp 888 1407
all 1408
+ 1156 925
= 1410 8
+ 51 1156
+ 55 925
+ 1412 1413
= 1414 231
imp 1411 1415
imp 920 1416
all 1417
all 1418
+ 1373 101
= 1420 8
+ 51 1373
+ 1422 943
= 1423 231
imp 1421 1424
imp 920 1425
all 1426
all 1427
all 1428
spec 959 1119 972
spec 1429 881 1430
spec 1419 54 1431
spec 1409 1119 1432
spec 1400 8 1433
mp 888 1434 978
+ 1243 1053
= 1436 1243
imp 1126 1437
imp 983 1438
= 1125 8
= 1436 915
imp 1440 1441
imp 983 1442
all 1443
= 1436 231
imp 1440 1445
imp 1001 1446
all 1447
all 1448
+ 1 101
= 1450 8
+ 1243 1015
= 1452 231
imp 1451 1453
imp 1001 1454
all 1455
all 1456
all 1457
spec 1031 1 1044
spec 1458 1 1459
spec 1449 54 1460
spec 1444 1 1461
spec 1439 20 1462
mp 983 1463 1050
mp 1126 1464 1195
mp 1392 1435 1465
mp 1339 1390 1466
= 8 1336
= 20 1334
+ 880 1340
= 101 1470
+ 1470 0
= 202 1472
imp 201 1473
imp 1471 1474
= 116 8
= 101 0
= 224 11
imp 1477 1478
imp 1476 1479
all 1480
= 221 8
+ 221 20
= 1483 11
imp 201 1484
imp 1482 1485
all 1486
all 1487
spec 208 20 309
spec 1488 8 1489
spec 1481 1334 1490
spec 1475 1336 1491
= 0 1470
= 1470 0
+ 1 20
spec 6 20 309
+ 1 1333
+ 1 1340
= 1498 5
= 1340 0
+ 1 1119
+ 1 1129
= 1502 5
= 1129 0
+ 20 1
add0 20
law 1506
= 1129 2
spec 56 20 309
refl 1119
law 1510
subst 1508 873 20 1509 1511
subst 1504 1505 20 1507 1512
refl 1501
law 1514
subst 1503 1119 20 1513 1515
+ 0 1129
= 1340 1517
spec 52 8 309
refl 1333
law 1520
subst 1518 880 1 1519 1521
subst 1500 1501 1495 1516 1522
subst 1500 1495 20 1496 1523
refl 1497
law 1525
subst 1499 1333 20 1524 1526
+ 0 1340
= 1470 1528
spec 52 0 309
refl 1334
law 1531
subst 1529 51 1 1530 1532
subst 1494 1497 1495 1527 1533
subst 1494 1495 20 1496 1534
subst 1493 1334 20 1535 1532
mp 1469 1492 1536
+ 880 1341
= 0 1538
= 1538 0
+ 1 8
spec 6 8 309
+ 1 1335
+ 1 1341
= 1544 5
= 1341 0
+ 8 1
add0 8
law 1548
+ 8 881
+ 20 893
= 1551 28
= 893 0
add0 1
law 1554
= 893 2
spec 52 20 309
refl 881
law 1558
subst 1556 213 1 1557 1559
subst 1553 1125 1 1555 1560
refl 1550
law 1562
subst 1552 881 1 1561 1563
+ 0 893
= 1341 1565
spec 56 8 309
refl 1335
law 1568
subst 1566 872 8 1567 1569
subst 1546 1550 1547 1564 1570
subst 1546 1547 8 1549 1571
refl 1543
law 1573
subst 1545 1335 8 1572 1574
+ 0 1341
= 1538 1576
refl 1336
law 1578
subst 1577 51 1 1530 1579
subst 1540 1543 1541 1575 1580
subst 1540 1541 8 1542 1581
subst 1539 1336 8 1582 1579
mp 1468 1537 1583
subst 1277 1337 1121 1467 1584
mp 1273 1332 1585
subst 1115 1122 879 1272 1586
spec 211 21 309
subst 1112 1113 879 1587 1588
mp 1087 1111 1589
+ 872 894
= 0 1591
= 1591 0
add0 0
law 1594
+ 0 882
+ 8 894
= 1597 11
= 894 0
+ 1 881
+ 1 893
= 1601 5
refl 1600
law 1603
subst 1602 881 1 1561 1604
= 894 1565
refl 882
law 1607
subst 1606 880 1 1519 1608
subst 1599 1600 1125 1605 1609
subst 1599 1125 1 1555 1610
refl 1596
law 1612
subst 1598 882 1 1611 1613
+ 0 894
= 1591 1615
spec 56 0 309
refl 883
law 1618
subst 1616 55 0 1617 1619
subst 1593 1596 2 1614 1620
subst 1593 2 0 1595 1621
subst 1592 883 0 1622 1619
mp 1086 1590 1623
subst 878 884 876 1085 1624
refl 862
law 1626
subst 877 862 876 1625 1627
+ 51 882
+ 876 1629
+ 51 894
+ 900 1631
= 1632 900
imp 896 1633
imp 983 1634
+ 55 906
+ 51 909
+ 1636 1637
= 1638 915
imp 911 1639
imp 983 1640
all 1641
+ 55 923
+ 51 926
+ 1643 1644
= 1645 231
imp 928 1646
imp 1001 1647
all 1648
all 1649
+ 55 939
+ 1651 1015
= 1652 231
imp 941 1653
imp 1001 1654
all 1655
all 1656
all 1657
spec 1031 875 1044
spec 1658 882 1659
spec 1650 54 1660
spec 1642 875 1661
spec 1635 0 1662
mp 983 1663 1050
mp 886 1664 1084
= 1 1629
= 863 876
+ 872 891
= 810 1668
= 1 0
+ 1668 0
= 870 1671
imp 1670 1672
imp 1669 1673
= 828 8
+ 828 1
= 1676 11
imp 1670 1677
imp 1675 1678
all 1679
= 848 8
+ 848 20
= 1682 11
imp 201 1683
imp 1681 1684
all 1685
all 1686
spec 208 863 309
spec 1687 1 1688
spec 1680 876 1689
spec 1674 1629 1690
= 810 0
+ 54 29
+ 54 809
= 1694 0
+ 55 1120
+ 1118 1696
+ 55 1130
+ 1133 1698
= 1699 900
imp 1132 1700
imp 888 1701
+ 55 1142
+ 1145 1703
= 1704 915
imp 1144 1705
imp 888 1706
all 1707
+ 55 1157
+ 1160 1709
= 1710 231
imp 1159 1711
imp 920 1712
all 1713
all 1714
+ 1173 943
= 1716 231
imp 1172 1717
imp 920 1718
all 1719
all 1720
all 1721
spec 959 1117 972
spec 1722 1120 1723
spec 1715 54 1724
spec 1708 875 1725
spec 1702 0 1726
mp 888 1727 978
mp 1124 1728 1271
= 29 1696
= 809 0
= 1694 1278
imp 1731 1732
imp 1276 1733
= 827 0
+ 54 827
= 1736 11
imp 1735 1737
imp 1282 1738
all 1739
spec 1294 29 1295
spec 1740 1118 1741
spec 1734 1696 1742
mp 1274 1743 1331
+ 55 1333
+ 1745 1336
+ 55 1340
+ 1747 1345
= 1748 1698
imp 1343 1749
imp 983 1750
+ 55 1350
+ 1752 1355
= 1753 915
imp 1353 1754
imp 983 1755
all 1756
+ 55 1361
+ 1758 1366
= 1759 231
imp 1364 1760
imp 1001 1761
all 1762
all 1763
+ 55 1374
+ 1765 1015
= 1766 231
imp 1376 1767
imp 1001 1768
all 1769
all 1770
all 1771
spec 1031 1333 1044
spec 1772 1335 1773
spec 1764 54 1774
spec 1757 1120 1775
spec 1751 0 1776
mp 983 1777 1050
mp 1339 1778 1466
= 28 1745
+ 872 1340
= 124 1781
+ 1781 0
= 809 1783
imp 201 1784
imp 1782 1785
= 122 8
= 827 11
imp 1477 1788
imp 1787 1789
all 1790
= 667 8
+ 667 20
= 1793 11
imp 201 1794
imp 1792 1795
all 1796
all 1797
spec 208 28 309
spec 1798 8 1799
spec 1791 1745 1800
spec 1786 1336 1801
= 124 0
+ 1334 883
+ 1333 882
= 1805 1333
+ 1340 894
= 1807 1340
+ 1344 898
= 1809 1747
imp 1808 1810
imp 888 1811
+ 1350 909
= 1813 8
+ 1354 913
= 1815 915
imp 1814 1816
imp 888 1817
all 1818
+ 1361 926
= 1820 8
+ 1365 930
= 1822 231
imp 1821 1823
imp 920 1824
all 1825
all 1826
+ 1377 943
= 1828 231
imp 1376 1829
imp 920 1830
all 1831
all 1832
all 1833
spec 959 1333 972
spec 1834 882 1835
spec 1827 54 1836
spec 1819 1333 1837
spec 1812 0 1838
mp 888 1839 978
+ 1395 987
= 1841 1395
imp 1394 1842
imp 1126 1843
+ 1403 995
= 1845 1148
imp 1402 1846
imp 1126 1847
all 1848
+ 1412 1005
= 1850 231
imp 1411 1851
imp 1153 1852
all 1853
all 1854
+ 1422 1015
= 1856 231
imp 1421 1857
imp 1153 1858
all 1859
all 1860
all 1861
spec 1188 1119 1189
spec 1862 881 1863
spec 1855 1 1864
spec 1849 1119 1865
spec 1844 8 1866
mp 1126 1867 1195
mp 1392 1868 1465
mp 1806 1840 1869
= 124 1472
imp 93 1871
imp 1471 1872
= 122 11
imp 201 1874
imp 1476 1875
all 1876
spec 1488 0 1489
spec 1877 1334 1878
spec 1873 883 1879
mp 1469 1880 1536
mp 1086 1881 1623
subst 1803 1804 1745 1870 1882
mp 1780 1802 1883
mp 1468 1884 1583
subst 1731 1746 1696 1779 1885
mp 1730 1744 1886
subst 1695 1697 876 1729 1887
spec 211 29 309
subst 1692 1693 876 1888 1889
mp 1667 1691 1890
= 1 882
= 1 1301
imp 1670 1893
spec 217 1 1304
spec 1894 882 1895
= 1 881
= 1 214
imp 1670 1898
spec 1313 1 1314
spec 1899 881 1900
= 1 1
= 1 1310
imp 1670 1903
spec 1323 1 1324
spec 1904 1 1905
refl 1
law 1907
mp 1902 1906 1908
mp 1897 1901 1909
mp 1892 1896 1910
mp 1666 1891 1911
subst 871 1630 876 1665 1912
subst 871 876 862 1628 1913
mp 868 869 1914
intro 1915
mp 826 866 1916
+ 830 0
= 1918 122
imp 1919 83
all 1920
imp 1921 83
+ 122 8
= 836 1923
imp 1924 83
all 1925
imp 1926 83
imp 97 1927
imp 1922 1928
+ 1100 0
= 1930 667
imp 1931 83
all 1932
imp 1933 83
+ 1102 0
+ 667 8
= 1935 1936
imp 1937 83
all 1938
imp 1939 83
imp 97 1940
imp 1934 1941
all 1942
s 222
+ 1944 0
= 1945 101
imp 1946 83
all 1947
imp 1948 83
+ 1944 20
+ 1950 0
= 1951 124
imp 1952 83
all 1953
imp 1954 83
imp 97 1955
imp 1949 1956
all 1957
all 1958
spec 133 861 309
spec 1959 28 1960
spec 1943 0 1961
spec 1929 8 1962
mp 253 1963 309
mp 163 1964 309
mp 822 1917 1965
mp 815 816 1966
intro 1967
mp 806 808 1968
intro 1969
gen 1970
gen 1971
gen 1972
mp 265 805 1973
intro 1974
mp 181 309 309
intro 1976
intro 1977
mp 183 309 1978
intro 1979
dne 1980
mp 106 1981 309
intro 1982
intro 1983
gen 1984
gen 1985
gen 1986
mp 261 1975 1987
intro 1988
+ 124 0
= 1990 202
imp 1991 83
all 1992
imp 1993 83
imp 1994 83
= 123 8
imp 1996 83
all 1997
imp 1998 83
imp 1999 83
= 10 122
imp 2001 83
all 2002
imp 2003 83
imp 2000 2004
spec 194 28 309
spec 2005 21 2006
+ 8 202
s 2008
+ 2009 0
= 2010 2008
imp 2011 83
all 2012
imp 2013 83
+ 0 21
spec 148 2015 309
+ 135 124
+ 2017 0
= 2018 2008
imp 2019 83
all 2020
imp 2021 83
= 2010 2017
imp 2023 83
all 2024
imp 2025 83
+ 20 224
s 2027
+ 2028 0
+ 459 122
= 2029 2030
imp 2031 83
all 2032
imp 2033 83
+ 2030 0
= 2035 8
imp 2036 83
all 2037
imp 2038 83
= 2029 8
imp 2040 83
all 2041
imp 2042 83
imp 2039 2043
imp 2034 2044
+ 101 1099
s 2046
+ 2047 0
= 2048 20
imp 2049 83
all 2050
imp 2051 83
= 2048 8
imp 2053 83
all 2054
imp 2055 83
imp 97 2056
imp 2052 2057
all 2058
+ 9 28
s 2015
spec 114 2061 309
spec 2059 2060 2062
spec 2045 2015 2063
+ 2061 1
= 2065 2060
spec 2024 1 309
+ 2009 1
= 2068 0
= 0 2017
= 2017 0
+ 872 1116
+ 51 2072
+ 2073 1745
+ 2072 1333
= 2075 875
+ 873 1127
+ 2077 1340
= 2078 891
+ 51 2077
+ 2080 1747
= 2081 900
imp 2079 2082
imp 888 2083
+ 889 1139
+ 2085 1350
= 2086 8
+ 51 2085
+ 2088 1752
= 2089 915
imp 2087 2090
imp 888 2091
all 2092
+ 904 1154
+ 2094 1361
= 2095 8
+ 51 2094
+ 2097 1758
= 2098 231
imp 2096 2099
imp 920 2100
all 2101
all 2102
+ 921 1169
+ 2104 101
= 2105 8
+ 51 2104
+ 2107 943
= 2108 231
imp 2106 2109
imp 920 2110
all 2111
all 2112
all 2113
spec 959 2072 972
spec 2114 1333 2115
spec 2103 54 2116
spec 2093 875 2117
spec 2084 0 2118
mp 888 2119 978
+ 55 1127
+ 2121 1395
= 2122 986
imp 1200 2123
imp 983 2124
+ 55 1139
+ 2126 1403
= 2127 915
imp 1208 2128
imp 983 2129
all 2130
+ 55 1154
+ 2132 1412
= 2133 231
imp 1217 2134
imp 1001 2135
all 2136
all 2137
+ 55 1169
+ 2139 1015
= 2140 231
imp 1227 2141
imp 1001 2142
all 2143
all 2144
all 2145
spec 1031 1116 1044
spec 2146 1119 2147
spec 2138 54 2148
spec 2131 874 2149
spec 2125 8 2150
mp 983 2151 1050
mp 1198 2152 1270
mp 2076 2120 2153
= 9 2073
+ 880 2077
= 135 2156
+ 2156 0
= 2017 2158
imp 1803 2159
imp 2157 2160
= 459 8
= 122 0
= 2030 11
imp 2163 2164
imp 2162 2165
all 2166
= 572 8
+ 572 20
= 2169 11
imp 201 2170
imp 2168 2171
all 2172
all 2173
spec 208 9 309
spec 2174 28 2175
spec 2167 2073 2176
spec 2161 1745 2177
= 135 0
+ 54 8
= 1289 0
+ 1118 1336
+ 1117 1335
= 2183 2072
+ 1128 1341
= 2185 2077
+ 1133 1345
= 2187 2080
imp 2186 2188
imp 1126 2189
+ 1140 1351
= 2191 8
+ 1145 1355
= 2193 1148
imp 2192 2194
imp 1126 2195
all 2196
+ 1155 1362
= 2198 8
+ 1160 1366
= 2200 231
imp 2199 2201
imp 1153 2202
all 2203
all 2204
spec 1180 1335 1190
spec 2205 1 2206
spec 2197 2072 2207
spec 2190 0 2208
mp 1126 2209 1195
+ 1116 881
= 2211 1116
+ 1127 893
= 2213 1127
+ 1201 1396
= 2215 2121
imp 2214 2216
imp 888 2217
+ 1139 908
= 2219 8
+ 1209 1404
= 2221 915
imp 2220 2222
imp 888 2223
all 2224
+ 1154 925
= 2226 8
+ 1218 1413
= 2228 231
imp 2227 2229
imp 920 2230
all 2231
all 2232
spec 1235 881 1236
spec 2233 54 2234
spec 2225 1116 2235
spec 2218 8 2236
mp 888 2237 978
+ 1242 1053
= 2239 1242
imp 983 2240
imp 1126 2241
= 2239 1148
imp 1058 2243
imp 1126 2244
all 2245
= 2239 231
imp 1058 2247
imp 1153 2248
all 2249
all 2250
+ 1242 1015
= 2252 231
imp 1069 2253
imp 1153 2254
all 2255
all 2256
all 2257
spec 1188 54 1189
spec 2258 1 2259
spec 2251 1 2260
spec 2246 54 2261
spec 2242 20 2262
mp 1126 2263 1195
mp 983 2264 1050
mp 2212 2238 2265
mp 2184 2210 2266
= 1289 1278
imp 201 2268
imp 1276 2269
= 1068 11
imp 1477 2271
imp 1282 2272
all 2273
spec 1294 8 1295
spec 2274 1118 2275
spec 2270 1336 2276
mp 1274 2277 1331
mp 1468 2278 1583
subst 2181 2182 2073 2267 2279
spec 211 8 309
subst 2179 2180 2073 2280 2281
mp 2155 2178 2282
mp 1780 2283 1883
subst 2071 2074 876 2154 2284
refl 2060
law 2286
subst 2070 2060 876 2285 2287
= 2061 876
= 2009 1668
= 2068 1671
imp 1670 2291
imp 2290 2292
= 2028 8
+ 2028 1
= 2295 11
imp 1670 2296
imp 2294 2297
all 2298
= 2047 8
+ 2047 20
= 2301 11
imp 201 2302
imp 2300 2303
all 2304
all 2305
spec 208 2061 309
spec 2306 1 2307
spec 2299 876 2308
spec 2293 1629 2309
= 2009 0
+ 54 2015
+ 54 2008
= 2313 0
= 2015 1696
= 2008 0
= 2313 1278
imp 2316 2317
imp 1276 2318
= 2027 0
+ 54 2027
= 2321 11
imp 2320 2322
imp 1282 2323
all 2324
spec 1294 2015 1295
spec 2325 1118 2326
spec 2319 1696 2327
mp 1274 2328 1331
+ 883 1121
+ 882 1120
= 2331 1120
+ 894 1130
= 2333 1130
+ 898 1134
= 2335 1698
imp 2334 2336
imp 983 2337
+ 909 1142
= 2339 8
+ 913 1146
= 2341 915
imp 2340 2342
imp 983 2343
all 2344
+ 926 1157
= 2346 8
+ 930 1161
= 2348 231
imp 2347 2349
imp 1001 2350
all 2351
all 2352
+ 1168 1
+ 924 2354
+ 2355 101
= 2356 8
+ 55 2355
+ 2358 1015
= 2359 231
imp 2357 2360
imp 1001 2361
all 2362
all 2363
all 2364
spec 1031 882 1044
spec 2365 1120 2366
spec 2353 54 2367
spec 2345 1120 2368
spec 2338 0 2369
mp 983 2370 1050
+ 881 1119
= 2372 1119
+ 893 1129
= 2374 1129
+ 987 1202
= 2376 1202
imp 2375 2377
imp 888 2378
+ 908 1141
= 2380 8
+ 995 1210
= 2382 915
imp 2381 2383
imp 888 2384
all 2385
+ 925 1156
= 2387 8
+ 1005 1219
= 2389 231
imp 2388 2390
imp 920 2391
all 2392
all 2393
+ 2354 101
= 2395 8
+ 51 2354
+ 2397 943
= 2398 231
imp 2396 2399
imp 920 2400
all 2401
all 2402
all 2403
spec 959 881 972
spec 2404 1119 2405
spec 2394 54 2406
spec 2386 1119 2407
spec 2379 8 2408
mp 888 2409 978
+ 1053 1243
= 2411 1243
imp 1126 2412
imp 888 2413
= 2411 915
imp 1440 2415
imp 888 2416
all 2417
= 2411 231
imp 1440 2419
imp 920 2420
all 2421
all 2422
+ 1053 943
= 2424 231
imp 1451 2425
imp 920 2426
all 2427
all 2428
all 2429
spec 959 1 972
spec 2430 1 2431
spec 2423 54 2432
spec 2418 1 2433
spec 2414 20 2434
mp 888 2435 978
mp 1126 2436 1195
mp 2373 2410 2437
mp 2332 2371 2438
= 8 1591
+ 1591 0
= 2008 2441
imp 1277 2442
imp 2440 2443
= 2027 11
imp 1283 2445
imp 40 2446
all 2447
spec 208 0 309
spec 207 21 2449
spec 2448 883 2450
spec 2444 1121 2451
mp 1086 2452 1623
mp 1273 2453 1585
subst 2316 2330 1696 2439 2454
mp 2315 2329 2455
subst 2314 1697 876 1729 2456
spec 211 2015 309
subst 2311 2312 876 2457 2458
mp 2289 2310 2459
mp 1666 2460 1911
subst 2069 1630 876 1665 2461
subst 2069 876 2060 2288 2462
mp 2066 2067 2463
intro 2464
mp 2026 2064 2465
= 2035 21
imp 2467 83
all 2468
imp 2469 83
imp 1999 2470
imp 606 2471
+ 2169 0
= 2473 124
imp 2474 83
all 2475
imp 2476 83
imp 97 2477
imp 731 2478
all 2479
= 539 101
imp 2481 83
all 2482
imp 2483 83
+ 538 20
+ 2485 0
= 2486 124
imp 2487 83
all 2488
imp 2489 83
imp 97 2490
imp 2484 2491
all 2492
all 2493
spec 133 9 309
spec 2494 0 2495
spec 2480 28 2496
spec 2472 21 2497
mp 171 2498 309
mp 1994 2499 309
mp 2022 2466 2500
mp 2014 2016 2501
intro 2502
mp 1995 2007 2503
intro 2504
gen 2505
gen 2506
gen 2507
mp 257 1989 2508
intro 2509
= 862 20
imp 2511 83
all 2512
imp 2513 83
imp 2514 83
= 249 8
imp 2516 83
all 2517
imp 2518 83
imp 2519 83
= 11 202
imp 2521 83
all 2522
imp 2523 83
imp 2520 2524
spec 198 11 309
spec 2525 8 2526
= 136 861
imp 2528 83
all 2529
imp 2530 83
= 460 248
imp 2532 83
all 2533
imp 2534 83
imp 2519 464
imp 2535 2536
= 727 20
imp 2538 83
all 2539
imp 2540 83
= 727 8
imp 2542 83
all 2543
imp 2544 83
imp 97 2545
imp 2541 2546
all 2547
spec 114 9 309
spec 2548 12 2549
spec 2537 8 2550
spec 2529 0 309
+ 135 8
= 2553 0
+ 872 54
+ 55 2555
= 0 861
= 861 0
+ 54 11
= 1113 0
+ 880 54
+ 51 2561
+ 872 1
+ 55 2563
+ 2562 2564
+ 2561 2563
= 2566 2555
+ 51 1116
+ 55 1119
+ 2568 2569
+ 55 874
= 2570 2571
imp 1198 2572
imp 888 2573
= 1199 8
= 1203 915
imp 2575 2576
imp 888 2577
all 2578
= 1211 231
imp 1208 2580
imp 920 2581
all 2582
all 2583
+ 1154 101
= 2585 8
+ 1218 943
= 2587 231
imp 2586 2588
imp 920 2589
all 2590
all 2591
all 2592
spec 959 2561 972
spec 2593 2563 2594
spec 2584 54 2595
spec 2579 2555 2596
spec 2574 0 2597
mp 888 2598 978
spec 1247 8 1267
mp 888 2600 978
mp 983 2601 1050
mp 2567 2599 2602
= 11 2564
= 54 2562
= 21 0
+ 1117 0
= 1113 2607
imp 2606 2608
imp 1299 2609
= 1114 11
imp 1277 2611
imp 1282 2612
all 2613
spec 1294 11 1295
spec 2614 2562 2615
spec 2610 2564 2616
= 54 2561
spec 1303 2561 1305
spec 1309 54 1315
mp 1317 2620 1328
mp 2618 2619 2621
mp 2605 2617 2622
+ 51 2563
+ 880 1
+ 55 2625
+ 2624 2626
+ 2563 2625
= 2628 2563
+ 51 1119
+ 55 881
+ 2630 2631
= 2632 2569
imp 1392 2633
imp 888 2634
= 1393 8
= 1397 915
imp 2636 2637
imp 888 2638
all 2639
= 1405 231
imp 1402 2641
imp 920 2642
all 2643
all 2644
+ 1156 101
= 2646 8
+ 1412 943
= 2648 231
imp 2647 2649
imp 920 2650
all 2651
all 2652
all 2653
spec 959 2563 972
spec 2654 2625 2655
spec 2645 54 2656
spec 2640 2563 2657
spec 2635 0 2658
mp 888 2659 978
spec 1439 8 1462
mp 983 2661 1050
mp 1126 2662 1195
mp 2629 2660 2663
= 0 2626
= 8 2624
= 20 1333
+ 1333 0
= 21 2668
imp 93 2669
imp 2667 2670
all 1877
spec 208 8 309
spec 2672 0 2673
spec 206 2624 2674
spec 2671 2626 2675
= 0 1333
= 1333 0
+ 1 2563
= 1501 5
= 1119 0
= 1119 2
refl 2563
law 2683
subst 2682 872 8 1567 2684
subst 2681 1547 8 1549 2685
refl 2679
law 2687
subst 2680 2563 8 2686 2688
+ 0 1119
= 1333 2690
refl 2624
law 2692
subst 2691 51 1 1530 2693
subst 2678 2679 1541 2689 2694
subst 2678 1541 8 1542 2695
subst 2677 2624 8 2696 2693
mp 2666 2676 2697
= 0 1335
= 1335 0
+ 0 2625
= 1550 11
= 881 0
= 881 2
refl 2625
law 2705
subst 2704 880 1 1519 2706
subst 2703 1125 1 1555 2707
refl 2701
law 2709
subst 2702 2625 1 2708 2710
+ 0 881
= 1335 2712
refl 2626
law 2714
subst 2713 55 0 1617 2715
subst 2700 2701 2 2711 2716
subst 2700 2 0 1595 2717
subst 2699 2626 0 2718 2715
mp 2665 2698 2719
subst 2606 2627 2564 2664 2720
mp 2604 2623 2721
subst 2560 2565 2556 2603 2722
spec 211 11 309
subst 2558 2559 2556 2723 2724
refl 12
law 2726
subst 2557 12 2556 2725 2727
+ 51 2555
+ 2729 2626
+ 2555 2625
= 2731 2555
+ 51 874
+ 2733 2631
= 2734 2571
imp 981 2735
imp 888 2736
= 984 8
+ 51 890
+ 2739 1396
= 2740 915
imp 2738 2741
imp 888 2742
all 2743
+ 51 905
+ 2745 1404
= 2746 231
imp 993 2747
imp 920 2748
all 2749
all 2750
+ 922 101
= 2752 8
+ 51 922
+ 2754 943
= 2755 231
imp 2753 2756
imp 920 2757
all 2758
all 2759
all 2760
spec 959 2555 972
spec 2761 2625 2762
spec 2751 54 2763
spec 2744 2555 2764
spec 2737 0 2765
mp 888 2766 978
spec 1057 8 1080
mp 983 2768 1050
mp 983 2769 1050
mp 2732 2767 2770
= 9 2729
+ 880 874
= 135 2773
+ 2773 0
= 2553 2775
imp 93 2776
imp 2774 2777
+ 459 20
= 2779 11
imp 201 2780
imp 2162 2781
all 2782
spec 2174 0 2175
spec 2783 2729 2784
spec 2778 2626 2785
+ 2562 2624
+ 2568 2630
= 2788 2733
imp 1198 2789
imp 1126 2790
+ 1201 1395
= 2792 1148
imp 2575 2793
imp 1126 2794
all 2795
+ 1209 1403
= 2797 231
imp 1208 2798
imp 1153 2799
all 2800
all 2801
+ 1218 1015
= 2803 231
imp 2586 2804
imp 1153 2805
all 2806
all 2807
all 2808
spec 1188 2561 1189
spec 2809 2563 2810
spec 2802 1 2811
spec 2796 2555 2812
spec 2791 0 2813
mp 1126 2814 1195
mp 2567 2815 2602
= 1289 2607
imp 201 2817
imp 1299 2818
spec 2274 2562 2275
spec 2819 2624 2820
mp 2605 2821 2622
mp 2666 2822 2697
subst 2181 2787 2729 2816 2823
subst 2179 2180 2729 2824 2281
mp 2772 2786 2825
mp 2665 2826 2719
subst 2554 2730 2556 2771 2827
subst 2554 2556 12 2728 2828
mp 13 2552 2829
intro 2830
mp 2531 2551 2831
mp 2514 2832 309
mp 308 310 2833
intro 2834
mp 2515 2527 2835
gen 2836
gen 2837
mp 247 2510 2838
intro 2839
* 478 8
+ 2841 221
* 220 8
+ 2843 116
+ 2842 2844
= 2845 0
* 222 0
+ 2847 224
+ 478 220
* 2849 8
+ 2850 1099
= 2851 0
+ 70 224
* 101 8
+ 2854 1099
+ 2854 0
= 2855 2856
refl 2853
law 2858
subst 2857 224 8 309 2859
+ 64 1099
= 2851 2861
refl 2848
law 2863
subst 2862 222 20 309 2864
subst 2852 2853 231 2860 2865
* 0 221
* 0 220
+ 101 116
+ 2868 2869
+ 2867 2870
= 0 2851
+ 2867 2868
+ 2873 2869
* 8 220
* 8 478
+ 2875 2876
+ 2877 0
+ 2876 0
+ 2875 2879
= 2878 2880
* 20 478
+ 2882 8
+ 2883 0
+ 2882 11
= 2884 2885
all 2886
spec 26 2867 309
spec 2887 2868 2888
spec 2881 2869 2889
+ 2873 224
+ 2877 1099
= 2892 2878
+ 0 221
= 330 2894
spec 18 116 309
spec 2895 101 2896
refl 2891
law 2898
subst 2893 224 2869 2897 2899
+ 0 1099
= 2851 2901
= 2850 0
+ 221 220
* 2904 0
+ 220 478
* 2906 8
= 2907 0
+ 228 226
+ 2843 2841
= 2910 0
+ 2867 226
+ 2875 2841
+ 2875 0
= 2913 2914
* 478 0
* 0 478
= 2916 2917
spec 66 220 309
spec 2918 0 2919
refl 2912
law 2921
subst 2915 226 2868 2920 2922
+ 0 2841
= 2910 2924
= 226 2868
spec 66 221 309
spec 2926 0 2927
refl 2909
law 2929
subst 2925 228 2867 2928 2930
subst 2911 2912 2873 2923 2931
* 2906 0
+ 226 2916
= 2933 2934
* 482 0
+ 2916 59
= 2936 2937
all 2938
spec 80 221 309
spec 2939 220 2940
spec 2935 0 2941
subst 2908 2909 2873 2932 2942
= 2850 64
+ 0 478
= 560 2945
spec 18 220 309
spec 2946 221 2947
refl 2847
law 2949
subst 2944 222 2904 2948 2950
subst 2903 2905 2873 2943 2951
subst 2902 2847 2873 2952 2864
subst 2852 2891 2874 2900 2953
subst 2852 2874 2871 2890 2954
subst 2872 2848 2871 2955 2864
+ 2868 116
+ 2867 101
+ 2957 2958
+ 2876 221
+ 2875 116
+ 2960 2961
= 2962 0
+ 2867 2869
+ 2868 2964
+ 2876 2914
= 2966 2880
v n8
* 20 2968
+ 2969 11
+ 2969 0
+ 8 2971
= 2970 2972
all 2973
spec 37 2868 309
spec 2974 2867 2975
spec 2967 2869 2976
+ 116 2958
+ 2868 2978
+ 221 2961
+ 2876 2980
= 2981 2879
= 2980 0
+ 2867 224
+ 2875 1099
= 2985 2914
refl 2984
law 2987
subst 2986 224 2869 2897 2988
+ 221 2914
+ 2875 330
= 2990 2991
+ 220 11
+ 8 371
= 2993 2994
all 2995
spec 37 116 309
spec 2996 2867 2997
spec 2992 101 2998
subst 2983 2984 2964 2989 2999
refl 2979
law 3001
subst 2982 2978 2964 3000 3002
+ 2960 0
+ 2876 330
= 3004 3005
+ 2969 8
+ 3007 0
= 3008 2970
all 3009
spec 26 2868 309
spec 3010 116 3011
spec 3006 2958 3012
subst 2963 2979 2965 3003 3013
subst 2963 2965 2871 2977 3014
+ 2957 229
+ 2960 2844
= 3017 3004
+ 0 116
= 2844 3019
refl 229
law 3021
subst 3020 228 2867 2928 3022
refl 3016
law 3024
subst 3018 229 2958 3023 3025
+ 0 2844
= 2845 3027
= 2842 2894
refl 227
law 3030
subst 3029 226 2868 2920 3031
refl 230
law 3033
subst 3028 227 2957 3032 3034
subst 2846 3016 2959 3026 3035
subst 2846 2959 2871 3015 3036
subst 2846 2871 2848 2956 3037
subst 2846 2848 231 2866 3038
intro 3039
intro 3040
gen 3041
gen 3042
gen 3043
gen 3044
gen 3045
gen 3046
gen 3047
mp 241 2840 3048
intro 3049
+ 892 8
= 0 3051
= 3051 0
spec 6 0 309
= 3051 16
refl 214
law 3056
subst 3055 213 1 1557 3057
subst 3053 5 0 3054 3058
subst 3052 214 0 3059 3057
subst 201 0 214 3060 309
intro 3061
gen 3062
gen 3063
gen 3064
mp 219 3050 3065
intro 3066
= 9 0
+ 0 54
spec 18 0 309
spec 17 54 3070
+ 8 54
= 0 3072
= 3072 0
s 2
s 1547
= 3076 152
refl 3075
law 3078
subst 3077 2 0 1595 3079
addS 0 1
law 3081
subst 3074 3075 152 3080 3082
refl 3069
law 3084
subst 3073 3069 152 3083 3085
subst 3068 3069 210 3071 3086
gen 3087
mp 212 3067 3088
intro 3089
+ 8 20
+ 20 101
= 3092 28
refl 3091
law 3094
subst 3093 20 0 309 3095
+ 0 101
= 224 3097
refl 202
law 3099
subst 3098 101 8 309 3100
subst 1283 3091 11 3096 3101
intro 3102
intro 3103
gen 3104
gen 3105
gen 3106
gen 3107
mp 209 3090 3108
intro 3109
mp 806 808 309
mp 171 309 3111
intro 3112
dne 3113
intro 3114
gen 3115
gen 3116
mp 199 3110 3117
intro 3118
= 0 8
imp 3120 83
spec 174 0 309
spec 173 8 3122
imp 110 83
= 11 101
imp 3125 83
all 3126
imp 3127 83
imp 3124 3128
spec 165 8 309
spec 3129 0 3130
mp 159 3131 309
mp 163 3123 3132
imp 201 110
spec 99 8 309
spec 3134 0 3135
refl 0
law 3137
subst 3120 0 8 309 3138
mp 93 3136 3139
mp 97 309 3140
intro 3141
mp 3121 3133 3142
intro 3143
gen 3144
gen 3145
mp 195 3119 3146
intro 3147
mp 180 309 309
intro 3149
intro 3150
mp 183 309 3151
intro 3152
dne 3153
mp 179 3154 309
intro 3155
intro 3156
gen 3157
gen 3158
gen 3159
mp 188 3148 3160
intro 3161
spec 157 0 309
mp 151 3163 309
spec 729 0 309
+ 572 8
= 3166 0
= 0 101
= 0 122
refl 124
law 3170
subst 3169 124 20 309 3171
refl 20
law 3173
subst 3168 20 124 3172 3174
= 3166 117
subst 446 8 152 309 448
+ 54 3097
+ 101 152
+ 116 9
= 0 3180
= 3180 0
+ 101 210
+ 116 2180
= 3184 0
+ 54 102
+ 54 335
= 3187 210
= 117 3019
spec 18 101 309
spec 3189 0 3190
refl 3186
law 3192
subst 3188 102 3097 3191 3193
+ 116 210
+ 54 117
= 3195 3196
+ 221 11
+ 8 330
= 3198 3199
all 3200
spec 37 101 309
spec 3201 54 3202
spec 3197 0 3203
subst 3185 3186 3178 3194 3204
= 3180 117
refl 3179
law 3207
subst 3206 152 210 3087 3208
subst 3182 3183 3178 3205 3209
subst 3181 3179 3178 3210 3208
+ 1068 0
+ 54 116
+ 3213 8
= 3214 0
+ 3213 0
= 3216 3196
+ 2180 0
= 3218 2559
all 3219
spec 26 54 309
spec 3220 101 3221
spec 3217 0 3222
subst 3215 3186 3178 3194 3223
= 3166 16
= 572 0
+ 101 54
spec 3189 54 3190
+ 116 54
= 0 3229
= 3229 0
+ 101 1
s 3232
+ 116 1
s 3234
= 3235 152
add0 101
law 3237
refl 3233
law 3239
subst 3236 3232 101 3238 3240
addS 101 1
law 3242
subst 3231 3233 459 3241 3243
refl 3227
law 3245
subst 3230 3227 459 3244 3246
subst 3226 3227 1068 3228 3247
refl 460
law 3249
subst 3225 459 1068 3248 3250
subst 3167 3212 3178 3224 3251
subst 3167 3178 3179 3211 3252
subst 3176 152 8 3177 3253
subst 3167 124 20 3175 3254
mp 603 3165 3255
intro 3256
mp 731 309 3257
intro 3258
gen 3259
mp 155 3164 3260
intro 3261
dne 3262
mp 606 309 3263
intro 3264
= 101 102
subst 3120 0 1 309 3138
= 0 3232
refl 1505
law 3269
subst 3268 1505 20 1507 3270
subst 3266 1 0 3267 3271
subst 1477 28 8 309 3272
mp 40 309 3273
intro 3274
dne 3275
mp 606 309 3276
intro 3277
mp 151 3265 3278
intro 3279
dne 3280
mp 606 309 3281
intro 3282
gen 3283
mp 96 309 3284
intro 3285
dne 3286
intro 3287
intro 3288
gen 3289
gen 3290
mp 175 3162 3291
intro 3292
= 11 135
imp 3294 83
all 3295
imp 3296 83
imp 196 3297
all 3298
imp 165 3299
all 3300
imp 86 83
= 11 1
imp 3303 83
all 3304
imp 3305 83
imp 3302 3306
all 3307
ind 165
mp 86 309 623
intro 3310
dne 3311
intro 3312
gen 3313
mp 3308 3309 3314
= 28 459
imp 3316 83
all 3317
imp 3318 83
= 11 572
imp 3320 83
all 3321
imp 3322 83
spec 142 0 309
spec 141 20 3324
imp 291 83
imp 715 83
all 3327
imp 3328 83
imp 3326 3329
spec 3330 0 309
imp 291 753
spec 142 20 309
spec 3332 0 3333
mp 110 3334 309
subst 2545 152 8 3177 3335
mp 606 309 3336
intro 3337
mp 3124 3331 3338
mp 3128 3325 3339
subst 3323 152 8 3177 3340
mp 3319 309 3341
intro 3342
gen 3343
mp 155 3164 3344
intro 3345
dne 3346
mp 3297 309 3347
intro 3348
= 11 459
imp 3350 83
all 3351
imp 3352 83
spec 86 9 309
subst 3353 1 0 3267 3354
mp 3297 309 3355
intro 3356
mp 151 3349 3357
intro 3358
dne 3359
intro 3360
gen 3361
intro 3362
gen 3363
mp 3301 3315 3364
mp 166 3293 3365
intro 3366
= 152 1
imp 3368 83
= 9 152
imp 3370 83
all 3371
imp 3372 83
imp 3369 3373
imp 157 3374
all 3375
imp 1902 83
= 1 152
imp 3378 83
all 3379
imp 3380 83
imp 3377 3381
ind 157
mp 1902 309 1908
intro 3384
dne 3385
intro 3386
mp 3382 3383 3387
= 152 152
spec 3371 0 309
refl 152
law 3391
mp 3389 3390 3392
intro 3393
intro 3394
intro 3395
gen 3396
mp 3376 3388 3397
mp 158 3367 3398
intro 3399
nz 0
law 3401
+ 8 152
= 3403 1547
+ 0 9
= 3405 2
= 9 1
imp 3406 3407
+ 0 135
= 3409 16
= 135 8
imp 3410 3411
all 3412
spec 49 152 309
spec 3413 1 3414
spec 3408 8 3415
+ 20 9
= 3417 0
= 0 1505
refl 1547
law 3420
subst 3419 1547 8 1549 3421
subst 2554 8 1547 3422 309
+ 54 16
= 0 2553
+ 1289 8
= 3426 0
= 1113 210
= 28 45
spec 18 8 309
spec 3429 0 3430
refl 2559
law 3432
subst 3428 11 16 3431 3433
+ 1289 0
+ 54 28
= 3435 3436
spec 3220 8 3221
spec 3437 0 3438
subst 3427 2559 3424 3434 3439
= 2553 16
spec 3429 54 3430
+ 20 54
= 0 3443
= 3443 0
s 1505
= 3446 152
refl 3076
law 3448
subst 3447 1547 8 1549 3449
addS 8 1
law 3451
subst 3445 3076 9 3450 3452
refl 3072
law 3454
subst 3444 3072 9 3453 3455
subst 2179 3072 2180 3442 3456
refl 10
law 3458
subst 3441 9 2180 3457 3459
subst 2554 3218 3424 3440 3460
subst 3425 10 3424 3461 3459
+ 8 210
+ 20 2180
= 3464 0
+ 20 210
= 3466 3436
+ 101 11
+ 8 102
= 3468 3469
all 3470
spec 37 8 309
spec 3471 54 3472
spec 3467 0 3473
subst 3465 2559 3424 3434 3474
= 3417 28
refl 3403
law 3477
subst 3476 152 210 3087 3478
subst 3418 3463 3424 3475 3479
subst 3418 3424 10 3462 3480
subst 3418 10 1547 3423 3481
mp 3404 3416 3482
mp 3368 3402 3483
mp 83 309 3484
intro 3485
gen 3486
mp 146 309 3487
intro 3488
dne 3489
intro 3490
gen 3491
mp 149 3400 3492
intro 3493
= 460 135
imp 3495 83
all 3496
imp 3497 83
spec 3496 0 309
+ 459 8
= 3500 152
= 0 124
refl 28
law 3503
subst 3502 28 8 309 3504
subst 446 8 28 3505 448
= 3500 0
+ 54 45
s 28
s 124
= 0 3510
= 3510 0
+ 45 54
+ 8 101
+ 3514 54
= 3515 0
+ 0 1289
= 3463 2559
spec 37 0 309
spec 36 54 3519
spec 3518 20 3520
+ 0 3443
+ 8 3227
= 3523 11
= 102 3097
spec 18 20 309
spec 3525 54 3526
refl 3522
law 3528
subst 3524 3443 1289 3527 3529
+ 3514 0
= 3531 3469
spec 26 0 309
spec 25 20 3533
spec 3532 54 3534
subst 3516 3522 3517 3530 3535
subst 3516 3517 3508 3521 3536
s 45
= 0 3515
+ 45 1
s 3540
+ 3514 1
s 3542
= 3543 152
add0 45
law 3545
refl 3541
law 3547
subst 3544 3540 45 3546 3548
addS 45 1
law 3550
subst 3516 3541 3538 3549 3551
refl 3513
law 3553
subst 3539 3513 3538 3552 3554
= 3510 152
spec 3525 0 3526
refl 3509
law 3558
subst 3556 28 45 3557 3559
subst 3512 3538 3513 3555 3560
subst 3512 3513 3508 3537 3561
subst 3511 3509 3508 3562 3559
+ 1068 8
= 3564 0
+ 54 124
= 3566 210
refl 3436
law 3568
subst 3567 28 45 3557 3569
= 3212 3186
spec 3220 20 3221
spec 3571 0 3572
subst 3565 3436 3508 3570 3573
= 3500 16
= 459 0
= 0 3227
= 3227 0
= 3233 152
refl 3446
law 3580
subst 3579 1505 20 1507 3581
addS 20 1
law 3583
subst 3578 3446 135 3582 3584
refl 3443
law 3586
subst 3577 3443 135 3585 3587
subst 3576 3443 1289 3527 3588
refl 136
law 3590
subst 3575 135 1289 3589 3591
subst 3507 3435 3508 3574 3592
subst 3507 3508 3509 3563 3593
subst 3501 28 8 3506 3594
mp 137 3499 3595
intro 3596
mp 3498 309 3597
intro 3598
gen 3599
mp 96 309 3600
intro 3601
dne 3602
intro 3603
gen 3604
gen 3605
mp 143 3494 3606
intro 3607
+ 667 0
= 3609 122
imp 3610 83
all 3611
imp 3612 83
+ 465 0
= 3614 667
imp 3615 83
all 3616
imp 3617 83
+ 667 11
= 3619 122
spec 3616 11 309
+ 465 21
= 3622 3097
= 0 221
= 0 470
refl 376
law 3626
subst 3625 376 116 309 3627
refl 116
law 3629
subst 3624 116 376 3628 3630
+ 470 0
= 3622 3632
= 0 335
refl 102
law 3635
subst 3634 102 20 309 3636
subst 3168 20 102 3637 3174
= 3622 0
+ 101 221
+ 8 3640
+ 0 3641
+ 376 102
+ 470 335
= 0 3644
= 3644 0
+ 8 221
+ 3647 3097
+ 20 220
+ 8 116
+ 3649 3650
= 3651 0
+ 0 3640
+ 8 3653
spec 3471 0 3472
spec 35 3640 3655
+ 221 3097
+ 8 3657
+ 220 3650
+ 20 3659
= 3660 28
= 3659 0
+ 0 667
+ 8 465
= 3664 11
+ 0 220
= 371 3666
spec 18 221 309
spec 3667 101 3668
refl 3663
law 3670
subst 3665 667 3640 3669 3671
+ 478 11
+ 8 560
= 3673 3674
all 3675
spec 37 221 309
spec 3676 0 3677
spec 2995 101 3678
subst 3662 3663 3653 3672 3679
refl 3658
law 3681
subst 3661 3657 3653 3680 3682
+ 3649 0
+ 20 371
= 3684 3685
= 1990 3468
all 3687
spec 26 8 309
spec 3688 221 3689
spec 3686 3097 3690
subst 3652 3658 3654 3683 3691
subst 3652 3654 3642 3656 3692
+ 3647 102
+ 3649 335
= 3695 3684
refl 3694
law 3697
subst 3696 102 3097 3191 3698
+ 0 335
= 3644 3700
spec 3667 8 3668
refl 3643
law 3703
subst 3701 376 3647 3702 3704
subst 3646 3694 3648 3699 3705
subst 3646 3648 3642 3693 3706
subst 3645 3643 3642 3707 3704
+ 3640 16
+ 116 220
+ 3710 3091
= 3711 0
+ 0 3647
+ 101 3713
+ 8 3649
+ 116 3715
= 3716 0
+ 101 3647
+ 0 3718
+ 116 3649
+ 8 3720
= 3721 11
+ 116 28
+ 20 117
= 3723 3724
spec 3201 8 3202
spec 3725 221 3726
refl 3719
law 3728
subst 3722 3718 3641 3727 3729
+ 116 11
+ 8 117
= 3731 3732
spec 3201 0 3202
spec 3733 3647 3734
subst 3717 3719 3642 3730 3735
+ 221 16
+ 101 3737
+ 220 3091
+ 116 3739
= 3740 117
= 3739 0
+ 0 376
+ 8 470
= 3744 11
refl 3743
law 3746
subst 3745 376 3647 3702 3747
spec 2995 8 3678
subst 3742 3743 3713 3748 3749
refl 3738
law 3751
subst 3741 3737 3713 3750 3752
+ 3710 0
+ 116 371
= 3754 3755
+ 376 0
= 3757 3198
all 3758
spec 26 101 309
spec 3759 221 3760
spec 3756 16 3761
subst 3712 3738 3714 3753 3762
subst 3712 3714 3642 3736 3763
+ 3640 11
+ 3710 21
= 3766 3754
refl 3765
law 3768
subst 3767 11 16 3431 3769
= 3622 2015
refl 3619
law 3772
subst 3771 667 3640 3669 3773
subst 3639 3765 3709 3770 3774
subst 3639 3709 3642 3764 3775
subst 3639 3642 3643 3708 3776
subst 3633 102 20 3638 3777
subst 3623 376 116 3631 3778
mp 3620 3621 3779
intro 3780
mp 3618 309 3781
intro 3782
gen 3783
mp 105 309 3784
intro 3785
dne 3786
mp 3613 309 3787
intro 3788
gen 3789
mp 120 309 3790
intro 3791
dne 3792
intro 3793
intro 3794
gen 3795
gen 3796
gen 3797
gen 3798
mp 134 3608 3799
intro 3800
= 117 20
imp 3802 83
all 3803
imp 3804 83
= 330 101
imp 3806 83
all 3807
imp 3808 83
= 3731 20
spec 3807 11 309
+ 221 21
= 3812 0
= 3812 16
= 0 116
= 0 1483
refl 335
law 3817
subst 3816 335 101 309 3818
refl 101
law 3820
subst 3815 101 335 3819 3821
+ 0 3650
+ 335 0
+ 1483 8
= 0 3825
= 3825 0
+ 3650 0
+ 20 221
+ 3829 8
= 3830 0
+ 8 3019
spec 35 116 3655
+ 20 376
= 3834 28
spec 2895 0 2896
refl 3732
law 3837
subst 3835 117 3019 3836 3838
+ 3829 0
+ 20 330
= 3840 3841
spec 3688 116 3689
spec 3842 0 3843
subst 3831 3732 3832 3839 3844
subst 3831 3832 3823 3833 3845
= 3825 16
spec 2895 8 2896
refl 3824
law 3849
subst 3847 335 3650 3848 3850
subst 3827 3828 3823 3846 3851
subst 3826 3824 3823 3852 3850
+ 116 16
+ 221 3091
= 3855 0
+ 8 1483
= 3857 11
refl 3700
law 3859
subst 3858 335 3650 3848 3860
spec 2996 0 2997
spec 3200 8 3862
subst 3856 3700 3823 3861 3863
= 3812 330
refl 3731
law 3866
subst 3865 11 16 3431 3867
subst 3813 3854 3823 3864 3868
subst 3813 3823 3824 3853 3869
subst 3814 335 101 3822 3870
subst 3813 102 20 3638 3871
mp 3810 3811 3872
intro 3873
mp 3809 309 3874
intro 3875
gen 3876
mp 105 309 3877
intro 3878
dne 3879
mp 3805 309 3880
intro 3881
gen 3882
mp 105 309 3883
intro 3884
dne 3885
intro 3886
intro 3887
gen 3888
gen 3889
gen 3890
mp 115 3801 3891
intro 3892
= 1547 0
spec 95 1 309
= 1505 0
subst 3896 8 0 309 1549
mp 3894 3895 3897
intro 3898
intro 3899
gen 3900
gen 3901
mp 100 3893 3902
intro 3903
= 3069 152
spec 89 54 309
= 0 9
subst 3907 152 210 3087 3392
subst 3074 210 152 3908 3071
mp 3905 3906 3909
intro 3910
gen 3911
mp 92 3904 3912
intro 3913
spec 84 0 309
mp 6 3915 3054
intro 3916
gen 3917
mp 87 3914 3918
intro 3919
* 202 8
= 3921 0
* 0 21
* 8 202
= 3924 0
* 0 20
+ 3926 64
* 8 101
* 8 20
+ 3928 3929
= 3930 0
+ 70 64
+ 2854 3929
= 3933 2856
spec 66 0 309
spec 65 8 3935
refl 3932
law 3937
subst 3934 64 59 3936 3938
+ 0 3929
= 3930 3940
spec 65 20 3935
refl 3927
law 3943
subst 3941 3926 70 3942 3944
subst 3931 3932 77 3939 3945
* 8 102
+ 3928 59
= 3947 3948
spec 74 0 309
spec 73 20 3950
spec 3949 8 3951
subst 3925 3927 77 3946 3952
* 202 0
* 0 202
= 3954 3955
spec 66 21 309
spec 3956 0 3957
subst 3922 3923 77 3953 3958
gen 3959
gen 3960
gen 3961
mp 81 3920 3962
intro 3963
* 20 3403
* 20 152
+ 69 3966
= 3965 3967
imp 72 3968
all 3969
* 8 2
* 8 1
+ 59 3972
= 3971 3973
ind 72
* 20 1547
= 3976 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 3980 3981
* 20 1
= 0 3983
mul0 8
law 3985
refl 3972
law 3987
subst 3984 3972 1 3986 3988
refl 3979
law 3990
subst 3982 1 3972 3989 3991
= 0 3980
add0 59
law 3994
subst 3993 3979 59 3995 3991
subst 3978 3979 3973 3992 3996
= 3976 70
refl 3971
law 3999
subst 3998 2 0 1595 4000
subst 3977 59 3973 3997 4001
mp 3974 3975 4002
* 101 3417
= 4004 0
* 20 12
* 101 861
= 4007 0
+ 68 20
* 101 21
+ 4010 101
= 4011 0
+ 71 20
* 101 20
+ 4014 2854
+ 4015 101
= 4016 0
+ 70 20
+ 69 4018
+ 2854 101
+ 4014 4020
+ 4014 0
= 4021 4022
* 101 9
= 0 4024
mulS 20 0
law 4026
refl 3966
law 4028
subst 4025 3966 4018 4027 4029
refl 4019
law 4031
subst 4023 4018 3966 4030 4032
+ 4015 0
+ 4014 2856
= 4034 4035
* 116 101
+ 4037 8
+ 4038 0
+ 4037 11
= 4039 4040
all 4041
spec 26 69 309
spec 4042 70 4043
spec 4036 20 4044
subst 4017 4019 3967 4033 4045
= 4011 3097
refl 4009
law 4048
subst 4047 68 71 309 4049
subst 4012 4013 3967 4046 4050
mulS 20 11
law 4052
subst 4008 4009 3967 4051 4053
* 101 0
= 4004 4055
addS 8 0
law 4057
refl 3965
law 4059
subst 4056 3403 12 4058 4060
subst 4005 4006 3967 4054 4061
intro 4062
gen 4063
mp 3970 4003 4064
gen 4065
gen 4066
mp 75 3964 4067
intro 4068
* 8 152
* 152 8
= 4070 4071
imp 65 4072
all 4073
* 0 1
= 4075 51
ind 65
= 3972 0
= 0 880
refl 51
law 4080
subst 4079 51 1 1530 4081
mul0 0
law 4083
subst 4078 1 51 4082 4084
mp 4076 4077 4085
* 20 9
= 4087 0
+ 59 8
+ 69 20
= 4090 0
+ 64 8
* 9 20
= 0 4093
spec 62 0 309
spec 61 8 4095
refl 4071
law 4097
subst 4094 4071 4092 4096 4098
= 4090 45
refl 4089
law 4101
subst 4100 59 64 309 4102
subst 4091 4092 4071 4099 4103
mulS 8 0
law 4105
subst 4088 4089 4071 4104 4106
intro 4107
gen 4108
mp 4074 4086 4109
gen 4110
mp 67 4069 4111
intro 4112
* 9 152
+ 4070 152
= 4114 4115
imp 61 4116
all 4117
* 152 1
+ 4075 1
= 4119 4120
ind 61
* 9 1
= 4123 0
+ 3972 1
= 0 4125
add0 4075
law 4127
refl 4120
law 4129
subst 4126 4120 4075 4128 4130
= 0 3972
refl 4075
law 4133
subst 4132 4075 1 4084 4134
subst 1670 4075 4120 4131 4135
mul0 152
law 4137
subst 4124 1 4120 4136 4138
mp 4121 4122 4139
* 135 9
= 4141 0
+ 58 9
* 135 8
+ 4144 135
= 4145 0
+ 60 9
+ 69 8
+ 4148 135
= 4149 0
+ 60 8
s 4151
+ 4148 20
s 4153
= 4154 0
+ 4089 0
s 4156
+ 4090 8
s 4158
= 4159 0
+ 4089 152
+ 4090 9
= 4162 3405
= 0 4087
refl 4070
law 4165
subst 4164 4070 4089 4106 4166
refl 4161
law 4168
subst 4163 4089 4070 4167 4169
= 0 4162
addS 4089 0
law 4172
subst 4171 4161 4157 4173 4169
subst 4160 4161 4115 4170 4174
= 4154 152
+ 4148 0
+ 3981 8
= 4177 4178
+ 4014 8
+ 4180 0
+ 4022 8
= 4181 4182
all 4183
spec 32 59 309
spec 4184 0 4185
spec 4179 8 4186
refl 4152
law 4188
subst 4176 4151 4156 4187 4189
subst 4155 4157 4115 4175 4190
addS 60 8
law 4192
subst 4150 4152 4115 4191 4193
= 4145 3409
refl 4143
law 4196
subst 4195 58 60 309 4197
subst 4146 4147 4115 4194 4198
mulS 9 0
law 4200
subst 4142 4143 4115 4199 4201
intro 4202
gen 4203
mp 4118 4140 4204
gen 4205
mp 63 4113 4206
intro 4207
* 54 152
= 4209 152
imp 56 4210
all 4211
* 54 1
= 4213 1
ind 56
mul0 54
law 4216
mp 4214 4215 4217
* 54 9
= 4219 0
= 2555 0
s 1243
s 2563
= 4223 0
s 55
s 872
= 4226 152
refl 4225
law 4228
subst 4227 55 0 309 4229
= 4223 152
add0 55
law 4232
refl 4222
law 4234
subst 4231 1243 55 4233 4235
subst 4224 4225 152 4230 4236
addS 55 1
law 4238
subst 4221 4222 152 4237 4239
mulS 54 0
law 4241
subst 4220 1052 152 4240 4242
intro 4243
gen 4244
mp 4212 4218 4245
mp 57 4208 4246
intro 4247
* 1 152
= 4249 1
imp 52 4250
all 4251
* 1 1
= 4253 1
ind 52
mul0 1
law 4256
mp 4254 4255 4257
* 1 9
= 4259 0
= 2625 0
add0 51
law 4262
subst 4261 51 1 309 4263
mulS 1 0
law 4265
subst 4260 1053 1 4264 4266
intro 4267
gen 4268
mp 4252 4258 4269
mp 53 4248 4270
intro 4271
= 102 28
= 101 20
imp 4273 4274
= 117 11
imp 4276 1476
all 4277
spec 43 20 309
spec 4278 8 4279
spec 4275 0 4280
= 3514 0
spec 17 8 3070
subst 4282 16 11 4283 309
subst 1803 45 11 4284 3557
mp 39 4281 4285
intro 4286
gen 4287
gen 4288
gen 4289
mp 50 4272 4290
intro 4291
+ 20 152
= 4293 3403
imp 4294 40
imp 41 4295
all 4296
= 1547 2
imp 4298 93
ind 41
subst 3896 2 0 1595 309
subst 201 1547 0 4301 3422
intro 4302
mp 4299 4300 4303
= 3509 12
inj 28 11
law 4306
+ 101 9
= 4308 0
subst 4309 3403 12 4058 309
= 0 4308
addS 20 0
law 4312
refl 4293
law 4314
subst 4311 4293 3509 4313 4315
subst 3512 4293 12 4310 4316
mp 4305 4307 4317
mp 39 309 4318
intro 4319
intro 4320
gen 4321
mp 4297 4304 4322
gen 4323
gen 4324
mp 44 4292 4325
intro 4326
+ 101 21
= 4328 0
+ 202 8
= 4330 0
+ 3091 0
+ 3092 0
+ 20 102
= 4333 4334
spec 3688 20 3689
spec 4335 0 4336
= 4330 16
spec 3525 8 3526
refl 22
law 4340
subst 4338 21 3091 4339 4341
subst 4331 4332 34 4337 4342
= 0 4330
+ 202 0
+ 101 28
= 4345 4346
= 3824 3731
all 4348
spec 26 20 309
spec 4349 8 4350
spec 4347 0 4351
subst 4344 22 23 4352 4341
subst 4329 22 34 4343 4353
gen 4354
gen 4355
gen 4356
mp 38 4327 4357
intro 4358
+ 20 16
= 0 809
spec 4349 0 4350
spec 3687 8 4362
refl 29
law 4364
subst 4361 29 4360 4363 4365
= 4328 102
refl 23
law 4368
subst 4367 11 16 3431 4369
subst 4329 4360 29 4366 4370
subst 4331 23 29 4371 4352
gen 4372
gen 4373
gen 4374
mp 33 4359 4375
intro 4376
+ 21 152
+ 20 3403
= 4378 4379
imp 24 4380
all 4381
+ 11 1
+ 8 2
= 4383 4384
ind 24
+ 21 1
= 4387 0
= 21 28
= 0 1547
refl 2
law 4391
subst 4390 2 0 1595 4392
refl 11
law 4394
subst 4389 0 2 4393 4395
add0 11
law 4397
subst 4388 11 4384 4396 4398
mp 4385 4386 4399
+ 202 9
= 4401 0
s 22
s 4330
= 4404 0
s 23
s 4328
= 4407 0
+ 20 12
+ 101 861
= 4410 102
= 0 3417
subst 4412 3403 12 4058 3478
refl 4409
law 4414
subst 4411 12 3403 4413 4415
= 0 4410
addS 20 11
law 4418
subst 4417 4409 4406 4419 4415
subst 4408 4409 4379 4416 4420
= 4404 152
refl 4403
law 4423
subst 4422 22 23 309 4424
subst 4405 4406 4379 4421 4425
addS 21 0
law 4427
subst 4402 4403 4379 4426 4428
intro 4429
gen 4430
mp 4382 4400 4431
gen 4432
gen 4433
mp 27 4377 4434
intro 4435
+ 152 8
= 3403 4437
imp 17 4438
all 4439
= 2 5
ind 17
= 0 1541
refl 5
law 4444
subst 4443 5 0 3054 4445
subst 3894 0 5 4446 1595
mp 4441 4442 4447
s 16
+ 9 20
= 0 4450
spec 14 0 309
spec 13 8 4452
refl 4437
law 4454
subst 4451 4437 4449 4453 4455
= 861 152
subst 4457 11 16 309 2727
subst 2558 4449 4437 4456 4458
subst 3418 12 4437 4459 4058
intro 4460
gen 4461
mp 4440 4448 4462
gen 4463
mp 19 4436 4464
intro 4465
+ 9 152
s 3403
= 4467 4468
imp 13 4469
all 4470
+ 152 1
= 4472 3075
ind 13
+ 9 1
= 4475 0
subst 3370 0 2 4393 3392
add0 152
law 4478
subst 4476 152 3075 4477 4479
mp 4473 4474 4480
+ 135 9
= 4482 0
s 10
s 2553
= 4485 0
s 12
s 861
= 4488 152
refl 4487
law 4490
subst 4489 12 3403 4413 4491
= 4485 152
refl 4484
law 4494
subst 4493 10 12 309 4495
subst 4486 4487 4468 4492 4496
addS 9 0
law 4498
subst 4483 4484 4468 4497 4499
intro 4500
gen 4501
mp 4471 4481 4502
gen 4503
mp 15 4466 4504
intro 4505
+ 1 152
= 4507 152
imp 6 4508
all 4509
ind 6
mp 1126 4511 1555
+ 1 9
= 4513 0
s 5
s 1541
= 4516 152
refl 4515
law 4518
subst 4517 5 0 309 4519
addS 1 0
law 4521
subst 4514 4515 152 4520 4522
intro 4523
gen 4524
mp 4510 4512 4525
mp 7 4506 4526
intro 4527
gen 1595
mp 4 4528 4529"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 9
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 2
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 9 result1
    (link Peanis.Theory.pa target part1.rest 2 result2
    (link Peanis.Theory.pa target part2.rest 2 result3 bodyOk))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → ((n0 + n2) = n1)) → ((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → (n2 = 0)) → False)) → False) → (((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n2) → False)) → False) → ((n1 = (n0 + n3)) → False)) → False) → False)) → False) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, ((n0 + n3) = n1)) → ((n0 + n2) = n1)) ∧ ((∃ n3 : Nat, ((n1 + n3) = n0)) → (n2 = 0))) → ((∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n2)) ∧ (n1 = (n0 + n3)))) → False))))) :=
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
