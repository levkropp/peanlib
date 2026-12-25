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


namespace Replay
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n2
v n0
+ 0 1
s 0
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n1
+ 9 1
s 9
= 10 11
imp 8 12
+ 3 1
= 14 0
imp 15 5
all 16
imp 17 5
z
= 1 19
imp 18 20
imp 21 5
imp 13 22
imp 23 5
s 19
= 1 25
imp 24 26
all 27
all 28"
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
+ 5 25
= 20 26
all 27
all 28
all 29
= 25 8
= 17 5
imp 31 32
all 33
all 34
all 35
+ 1 17
= 37 13
imp 38 32
all 39
all 40
all 41
= 8 5
bot
imp 43 44
all 45
imp 46 44
all 47
= 2 5
imp 49 44
all 50
imp 51 44
all 52
v n3
+ 54 1
= 55 17
imp 56 44
all 57
imp 58 44
= 25 5
imp 60 44
all 61
imp 62 44
= 55 5
imp 64 44
all 65
imp 66 44
imp 63 67
imp 59 68
all 69
all 70
all 71
s 17
+ 73 1
= 74 6
imp 75 44
all 76
imp 77 44
imp 63 78
all 79
all 80
= 7 5
imp 82 44
all 83
imp 84 44
imp 85 44
all 86
= 1 0
imp 88 44
s 1
= 5 90
imp 91 44
all 92
imp 93 44
imp 89 94
all 95
imp 63 44
= 8 17
imp 98 44
all 99
imp 100 44
imp 97 101
all 102
all 103
v n4
= 55 105
imp 106 44
all 107
imp 108 44
= 18 54
imp 109 110
+ 105 1
= 112 54
imp 113 44
all 114
imp 115 44
= 5 0
imp 116 117
imp 118 44
imp 111 119
imp 120 44
= 25 54
imp 109 122
imp 116 88
imp 124 44
imp 123 125
imp 126 44
= 5 1
imp 127 128
imp 121 129
all 130
all 131
all 132
all 133
= 25 73
imp 135 44
all 136
imp 137 44
s 0
+ 5 139
= 140 6
imp 138 141
= 74 17
imp 143 44
all 144
imp 145 44
= 139 0
imp 146 147
imp 148 44
imp 142 149
imp 150 44
= 8 6
imp 138 152
imp 146 88
imp 154 44
imp 153 155
imp 156 44
s 54
= 55 158
imp 159 44
all 160
imp 161 44
= 18 73
imp 162 163
+ 158 1
= 165 54
imp 166 44
all 167
imp 168 44
imp 169 117
imp 170 44
imp 164 171
imp 172 44
imp 162 135
imp 169 88
imp 175 44
imp 174 176
imp 177 44
imp 178 128
imp 173 179
s 105
= 112 181
imp 182 44
all 183
imp 184 44
+ 54 5
= 186 158
imp 185 187
+ 181 1
= 189 105
imp 190 44
all 191
imp 192 44
imp 193 117
imp 194 44
imp 188 195
imp 196 44
imp 185 159
imp 193 88
imp 199 44
imp 198 200
imp 201 44
imp 202 128
imp 197 203
all 204
v n5
s 206
= 55 207
imp 208 44
all 209
imp 210 44
= 18 181
imp 211 212
+ 207 1
= 214 54
imp 215 44
all 216
imp 217 44
imp 218 117
imp 219 44
imp 213 220
imp 221 44
= 25 181
imp 211 223
imp 218 88
imp 225 44
imp 224 226
imp 227 44
imp 228 128
imp 222 229
all 230
all 231
hyp
spec 133 6 233
spec 232 5 234
spec 205 1 235
spec 180 139 236
mp 157 237 233
+ 17 139
= 239 1
+ 139 5
= 1 73
= 73 1
= 25 37
spec 15 5 233
spec 244 139 245
= 1 239
+ 5 0
s 248
+ 17 0
s 250
= 251 90
add0 5
law 253
refl 249
law 255
subst 252 248 5 254 256
addS 5 0
law 258
subst 240 249 6 257 259
refl 140
law 261
subst 247 140 6 260 262
subst 243 140 241 246 263
refl 6
law 265
subst 242 6 241 264 266
subst 240 241 6 267 246
intro 268
mp 142 233 269
spec 86 5 233
= 74 73
imp 272 44
all 273
imp 274 44
= 165 158
imp 276 44
all 277
imp 278 44
= 165 5
imp 280 44
all 281
imp 282 44
imp 283 283
imp 279 284
= 189 17
imp 286 44
all 287
imp 288 44
= 189 5
imp 290 44
all 291
imp 292 44
imp 63 293
imp 289 294
all 295
spec 71 6 233
spec 296 6 297
spec 285 5 298
spec 47 6 233
mp 275 299 300
mp 146 301 233
mp 146 271 302
intro 303
dne 304
intro 305
mp 148 270 306
intro 307
mp 151 238 308
intro 309
gen 310
gen 311
intro 312
imp 116 44
= 18 25
+ 1 54
= 316 13
= 54 5
imp 317 318
all 319
spec 41 5 233
spec 320 1 321
spec 39 17 322
+ 54 17
= 324 1
= 1 186
mp 123 233 233
intro 327
intro 328
mp 126 233 329
intro 330
dne 331
+ 206 1
= 333 5
imp 334 44
all 335
imp 336 44
imp 337 44
= 8 206
imp 339 44
all 340
imp 341 44
imp 338 342
spec 103 54 233
spec 343 17 344
mp 314 345 233
mp 109 332 346
refl 25
law 348
subst 326 25 54 347 349
mp 111 233 233
intro 351
intro 352
mp 120 233 353
intro 354
dne 355
mp 109 356 346
subst 325 54 25 350 357
mp 315 323 358
mp 128 233 359
intro 360
= 17 1
= 1 5
mp 124 233 233
intro 364
intro 365
mp 126 233 366
intro 367
dne 368
mp 116 369 233
refl 1
law 371
subst 363 1 0 370 372
mp 118 233 233
intro 374
intro 375
mp 120 233 376
intro 377
dne 378
mp 116 379 233
subst 362 0 1 373 380
mp 128 233 381
intro 382
mp 314 361 383
intro 384
dne 385
intro 386
intro 387
gen 388
gen 389
gen 390
gen 391
mp 134 313 392
intro 393
= 74 5
imp 395 44
all 396
imp 397 44
imp 398 44
= 8 73
imp 400 44
all 401
imp 402 44
imp 399 403
all 404
imp 103 405
all 406
imp 52 44
= 8 0
imp 409 44
all 410
imp 411 44
imp 408 412
all 413
ind 103
spec 52 1 233
mp 52 233 416
intro 417
dne 418
intro 419
gen 420
mp 414 415 421
spec 95 1 233
mp 89 423 233
= 25 158
imp 425 44
all 426
imp 427 44
= 8 181
imp 429 44
all 430
imp 431 44
= 1 17
refl 5
law 434
subst 433 5 90 233 435
= 8 54
imp 437 44
all 438
imp 439 44
spec 80 1 233
spec 79 17 441
imp 67 44
= 112 5
imp 444 44
all 445
imp 446 44
imp 447 44
= 8 105
imp 449 44
all 450
imp 451 44
imp 448 452
spec 453 1 233
= 165 17
imp 455 44
all 456
imp 457 44
= 189 6
imp 459 44
all 460
imp 461 44
imp 447 462
spec 80 17 233
spec 463 1 464
mp 67 465 233
subst 293 90 5 436 466
mp 458 233 467
intro 468
mp 443 454 469
mp 440 442 470
subst 432 90 5 436 471
mp 428 233 472
intro 473
gen 474
mp 93 424 475
intro 476
dne 477
mp 403 233 478
intro 479
= 8 158
imp 481 44
all 482
imp 483 44
subst 363 1 0 233 372
spec 52 6 233
subst 484 0 1 485 486
mp 403 233 487
intro 488
mp 89 480 489
intro 490
dne 491
intro 492
gen 493
intro 494
gen 495
mp 407 422 496
mp 104 394 497
intro 498
= 90 0
imp 500 44
= 6 90
imp 502 44
all 503
imp 504 44
imp 501 505
imp 95 506
all 507
= 0 0
imp 509 44
= 0 90
imp 511 44
all 512
imp 513 44
imp 510 514
ind 95
refl 0
law 517
mp 509 233 518
intro 519
dne 520
intro 521
mp 515 516 522
= 90 90
spec 503 1 233
refl 90
law 526
mp 524 525 527
intro 528
intro 529
intro 530
gen 531
mp 508 523 532
mp 96 499 533
intro 534
nz 1
law 536
+ 5 90
= 538 248
+ 1 6
+ 1 0
= 540 541
= 6 0
imp 542 543
+ 1 73
= 545 13
= 73 5
imp 546 547
all 548
spec 41 90 233
spec 549 0 550
spec 544 5 551
+ 17 6
= 553 1
+ 73 5
= 555 1
= 1 250
refl 248
law 558
subst 557 248 5 254 559
subst 556 5 248 560 233
+ 139 13
= 1 555
+ 241 1
+ 139 17
+ 565 5
= 566 1
+ 139 8
+ 139 18
+ 139 1
= 569 570
spec 244 1 245
refl 568
law 573
subst 571 8 13 572 574
+ 565 1
+ 139 25
= 576 577
= 564 568
all 579
spec 23 139 233
spec 580 5 581
spec 578 1 582
subst 567 568 562 575 583
= 555 13
refl 7
law 586
subst 585 6 241 264 587
subst 556 564 562 584 588
subst 563 7 562 589 587
+ 5 570
+ 17 241
= 592 1
+ 17 570
= 594 577
+ 54 8
+ 5 55
= 596 597
all 598
spec 29 5 233
spec 599 139 600
spec 595 1 601
subst 593 568 562 575 602
= 553 25
= 6 1
+ 1 139
spec 15 1 233
spec 14 139 607
= 1 140
= 140 1
s 541
= 249 90
add0 1
law 613
refl 611
law 615
subst 612 541 1 614 616
addS 1 0
law 618
subst 610 611 90 617 619
refl 606
law 621
subst 609 606 90 620 622
subst 605 606 570 608 623
refl 538
law 625
subst 604 90 570 624 626
subst 554 591 562 603 627
subst 554 562 7 590 628
subst 554 7 248 561 629
mp 539 552 630
mp 500 537 631
mp 44 233 632
intro 633
gen 634
mp 84 233 635
intro 636
dne 637
intro 638
gen 639
mp 87 535 640
intro 641
= 165 73
imp 643 44
all 644
imp 645 44
spec 644 1 233
+ 158 5
= 648 90
subst 326 25 5 233 349
subst 433 5 25 650 435
= 648 1
+ 139 37
s 25
s 186
= 1 655
= 655 1
+ 37 139
+ 5 54
+ 659 139
= 660 1
+ 1 565
= 591 568
spec 29 1 233
spec 28 139 664
spec 663 17 665
+ 1 239
+ 54 139
+ 5 668
= 669 8
= 55 316
spec 15 17 233
spec 671 139 672
refl 667
law 674
subst 670 239 565 673 675
+ 659 1
= 677 597
spec 23 1 233
spec 22 17 679
spec 678 139 680
subst 661 667 662 676 681
subst 661 662 653 666 682
s 37
= 1 660
+ 37 0
s 686
+ 659 0
s 688
= 689 90
add0 37
law 691
refl 687
law 693
subst 690 686 37 692 694
addS 37 0
law 696
subst 661 687 684 695 697
refl 658
law 699
subst 685 658 684 698 700
= 655 90
spec 671 1 672
refl 654
law 704
subst 702 25 37 703 705
subst 657 684 658 701 706
subst 657 658 653 683 707
subst 656 654 653 708 705
+ 139 54
+ 710 5
= 711 1
+ 139 186
= 713 570
refl 577
law 715
subst 714 25 37 703 716
+ 710 1
+ 139 55
= 718 719
spec 580 17 581
spec 720 1 721
subst 712 577 653 717 722
= 648 13
= 158 1
= 1 668
= 668 1
+ 54 0
s 728
= 729 90
add0 17
law 731
refl 251
law 733
subst 730 250 17 732 734
addS 17 0
law 736
subst 727 251 73 735 737
refl 239
law 739
subst 726 239 73 738 740
subst 725 239 565 673 741
refl 74
law 743
subst 724 73 565 742 744
subst 652 576 653 723 745
subst 652 653 654 709 746
subst 649 25 5 651 747
mp 75 647 748
intro 749
mp 646 233 750
intro 751
gen 752
mp 62 233 753
intro 754
dne 755
intro 756
gen 757
gen 758
mp 81 642 759
intro 760
= 112 17
imp 762 44
all 763
imp 764 44
= 333 54
imp 766 44
all 767
imp 768 44
+ 105 8
= 770 17
spec 767 8 233
+ 206 18
= 773 1
= 1 54
+ 105 5
= 1 776
refl 55
law 778
subst 777 55 17 233 779
refl 17
law 781
subst 775 17 55 780 782
= 773 13
= 1 105
+ 206 17
= 1 786
refl 776
law 788
subst 787 776 54 233 789
refl 54
law 791
subst 785 54 776 790 792
+ 5 105
+ 1 794
+ 776 1
+ 786 5
= 1 797
= 797 1
+ 794 1
+ 17 206
+ 801 5
= 802 1
+ 1 105
+ 5 804
spec 599 1 600
spec 27 105 806
+ 5 112
+ 206 5
+ 17 809
= 810 25
+ 1 206
= 333 812
spec 15 105 233
spec 813 1 814
refl 808
law 816
subst 811 112 804 815 817
+ 801 1
+ 17 333
= 819 820
+ 186 1
= 822 596
all 823
spec 23 5 233
spec 824 105 825
spec 821 1 826
subst 803 808 805 818 827
subst 803 805 795 807 828
= 797 13
spec 813 5 814
refl 796
law 832
subst 830 776 794 831 833
subst 799 800 795 829 834
subst 798 796 795 835 833
+ 105 13
+ 5 17
+ 206 838
= 839 1
+ 1 776
+ 5 786
= 842 8
refl 841
law 844
subst 843 776 794 831 845
+ 206 8
+ 5 333
= 847 848
v n6
+ 850 8
+ 850 1
+ 5 852
= 851 853
all 854
spec 29 105 233
spec 855 1 856
spec 849 5 857
subst 840 841 795 846 858
= 773 333
refl 770
law 861
subst 860 8 13 572 862
subst 774 837 795 859 863
subst 774 795 796 836 864
subst 784 776 54 793 865
subst 774 55 17 783 866
mp 771 772 867
intro 868
mp 769 233 869
intro 870
gen 871
mp 58 233 872
intro 873
dne 874
mp 765 233 875
intro 876
gen 877
mp 58 233 878
intro 879
dne 880
intro 881
intro 882
gen 883
gen 884
gen 885
mp 72 761 886
intro 887
spec 50 1 233
spec 3 1 233
mp 3 889 890
intro 891
gen 892
mp 53 888 893
intro 894
= 541 1
spec 45 0 233
mp 896 897 614
intro 898
gen 899
mp 48 895 900
intro 901
= 55 25
= 54 17
imp 903 904
= 112 8
= 105 5
imp 906 907
all 908
spec 35 17 233
spec 909 5 910
spec 905 1 911
= 186 1
= 659 1
spec 14 5 607
subst 914 13 8 915 233
subst 913 37 8 916 703
mp 31 912 917
intro 918
gen 919
gen 920
gen 921
mp 42 902 922
intro 923
+ 17 90
= 925 538
imp 926 32
imp 33 927
all 928
= 248 541
imp 930 128
ind 33
= 250 1
subst 933 541 1 614 233
subst 362 248 1 934 560
intro 935
mp 931 932 936
= 654 9
inj 25 8
law 939
+ 54 6
= 941 1
addS 5 1
law 943
subst 942 538 9 944 233
= 1 941
addS 17 1
law 947
refl 925
law 949
subst 946 925 654 948 950
subst 657 925 9 945 951
mp 938 940 952
mp 31 233 953
intro 954
intro 955
gen 956
mp 929 937 957
gen 958
gen 959
mp 36 924 960
intro 961
+ 54 18
= 963 1
+ 324 5
= 965 1
+ 838 1
+ 17 54
+ 968 1
+ 17 55
= 969 970
spec 824 17 825
spec 971 1 972
= 965 13
spec 671 5 672
refl 19
law 976
subst 974 18 838 975 977
subst 966 967 26 973 978
= 1 965
+ 324 1
+ 54 25
= 981 982
= 796 770
all 984
spec 23 17 233
spec 985 5 986
spec 983 1 987
subst 980 19 20 988 977
subst 964 19 26 979 989
gen 990
gen 991
gen 992
mp 30 962 993
intro 994
+ 18 90
+ 17 538
= 996 997
imp 21 998
all 999
+ 8 0
+ 5 541
= 1001 1002
ind 21
+ 18 0
= 1005 1
= 1 248
refl 541
law 1008
subst 1007 541 1 614 1009
refl 8
law 1011
subst 315 1 541 1010 1012
add0 8
law 1014
subst 1006 8 1002 1013 1015
mp 1003 1004 1016
+ 324 6
= 1018 1
s 19
s 965
= 1021 1
s 20
s 963
= 1024 1
+ 17 9
s 18
+ 54 1027
= 1028 55
= 1 553
subst 1030 538 9 944 626
refl 1026
law 1032
subst 1029 9 538 1031 1033
= 1 1028
addS 17 8
law 1036
subst 1035 1026 1023 1037 1033
subst 1025 1026 997 1034 1038
= 1021 90
refl 1020
law 1041
subst 1040 19 20 233 1042
subst 1022 1023 997 1039 1043
addS 18 1
law 1045
subst 1019 1020 997 1044 1046
intro 1047
gen 1048
mp 1000 1017 1049
gen 1050
gen 1051
mp 24 995 1052
intro 1053
+ 90 5
= 538 1055
imp 14 1056
all 1057
= 541 2
ind 14
= 248 1
+ 0 5
= 1 1062
refl 2
law 1064
subst 1063 2 1 890 1065
subst 1061 1 2 1066 614
mp 1059 1060 1067
= 1027 1
s 13
+ 6 17
= 1 1071
spec 11 1 233
spec 10 5 1073
refl 1055
law 1075
subst 1072 1055 1070 1074 1076
= 1027 90
refl 9
law 1079
subst 1078 8 13 233 1080
subst 1069 1070 1055 1077 1081
subst 554 9 1055 1082 944
intro 1083
gen 1084
mp 1058 1068 1085
gen 1086
mp 16 1054 1087
intro 1088
+ 6 90
s 538
= 1090 1091
imp 10 1092
all 1093
+ 90 0
= 1095 611
ind 10
+ 6 0
= 1098 1
subst 502 1 541 1010 527
add0 90
law 1101
subst 1099 90 611 1100 1102
mp 1096 1097 1103
+ 73 6
= 1105 1
s 7
s 555
= 1108 1
s 9
s 1027
= 1111 90
refl 1110
law 1113
subst 1112 9 538 1031 1114
= 1108 90
refl 1107
law 1117
subst 1116 7 9 233 1118
subst 1109 1110 1091 1115 1119
addS 6 1
law 1121
subst 1106 1107 1091 1120 1122
intro 1123
gen 1124
mp 1094 1104 1125
gen 1126
mp 12 1089 1127
intro 1128
+ 0 90
= 1130 90
imp 3 1131
all 1132
+ 0 0
= 1134 0
ind 3
add0 0
law 1137
mp 1135 1136 1138
+ 0 6
= 1140 1
s 2
s 1062
= 1143 90
refl 1142
law 1145
subst 1144 2 1 233 1146
addS 0 1
law 1148
subst 1141 1142 90 1147 1149
intro 1150
gen 1151
mp 1133 1139 1152
mp 4 1129 1153"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((((∀ n2 : Nat, (((n0 + n2) = (Nat.succ n0)) → False)) → False) → ((n0 + n1) = (Nat.succ n0))) → ((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n0) → False)) → False) → (n1 = 0)) → False)) → False) → (n1 = (Nat.succ 0))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∃ n2 : Nat, ((n0 + n2) = (Nat.succ n0))) → ((n0 + n1) = (Nat.succ n0))) ∧ ((∃ n2 : Nat, (((Nat.succ n0) + n2) = n0)) → (n1 = 0))) → (n1 = (Nat.succ 0))))) :=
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
