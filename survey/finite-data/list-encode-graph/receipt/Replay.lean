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
  peanis_table% "v n7
s 0
v n0
+ 1 2
v n6
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n4
v n5
* 11 11
+ 12 4
= 10 13
imp 9 14
+ 4 2
= 16 0
imp 17 6
all 18
imp 19 6
* 4 4
+ 21 4
+ 22 11
= 10 23
imp 20 24
imp 25 6
imp 15 26
imp 27 6
v n2
* 29 29
+ 30 2
= 31 11
imp 32 6
all 33
imp 34 6
s 11
+ 36 2
s 29
* 38 38
= 37 39
imp 40 6
all 41
imp 42 6
imp 43 6
imp 35 44
imp 45 6
v n1
* 47 47
+ 48 2
= 49 10
s 47
+ 51 2
= 52 29
imp 53 6
all 54
imp 55 6
v n3
= 57 2
= 29 47
imp 59 6
imp 58 60
imp 61 6
imp 56 62
+ 29 2
= 64 47
imp 65 6
all 66
imp 67 6
= 57 47
+ 47 29
= 70 2
imp 71 6
imp 69 72
imp 73 6
imp 68 74
imp 75 6
imp 63 76
imp 77 6
imp 78 6
imp 50 79
imp 80 6
imp 81 6
imp 46 82
imp 83 6
= 57 4
= 29 11
imp 86 6
imp 85 87
imp 88 6
imp 84 89
imp 28 90
all 91
all 92
all 93
all 94
all 95
all 96
all 97
* 57 57
+ 99 2
= 100 4
imp 101 6
all 102
imp 103 6
s 4
+ 105 2
s 57
* 107 107
= 106 108
imp 109 6
all 110
imp 111 6
imp 112 6
imp 104 113
imp 114 6
+ 30 47
= 116 11
+ 38 2
= 118 57
imp 119 6
all 120
imp 121 6
= 10 47
= 57 29
imp 124 6
imp 123 125
imp 126 6
imp 122 127
+ 57 2
= 129 29
imp 130 6
all 131
imp 132 6
= 10 29
+ 29 57
= 135 47
imp 136 6
imp 134 137
imp 138 6
imp 133 139
imp 140 6
imp 128 141
imp 142 6
imp 143 6
imp 117 144
imp 145 6
imp 146 6
imp 115 147
imp 148 6
= 37 10
imp 150 6
all 151
imp 152 6
+ 99 10
= 2 154
imp 153 155
+ 10 2
= 157 11
imp 158 6
all 159
imp 160 6
* 10 10
+ 162 10
+ 163 57
= 2 164
imp 161 165
imp 166 6
imp 156 167
imp 168 6
= 2 11
imp 169 170
imp 149 171
all 172
all 173
all 174
all 175
all 176
all 177
= 129 11
imp 179 6
all 180
imp 181 6
+ 10 57
+ 183 2
= 184 11
imp 185 6
all 186
imp 187 6
z
= 10 189
imp 190 6
s 10
+ 192 2
= 193 11
imp 194 6
all 195
imp 196 6
imp 191 197
= 57 189
= 29 189
imp 200 6
imp 199 201
imp 202 6
imp 190 203
imp 204 6
imp 198 205
imp 206 6
imp 207 6
imp 188 208
imp 209 6
imp 210 6
imp 182 211
imp 212 6
imp 213 6
imp 161 214
imp 215 6
imp 84 216
all 217
all 218
all 219
all 220
all 221
+ 107 2
= 223 29
imp 224 6
all 225
imp 226 6
+ 48 29
= 2 228
imp 227 229
= 64 57
imp 231 6
all 232
imp 233 6
+ 30 29
+ 235 47
= 2 236
imp 234 237
imp 238 6
imp 230 239
imp 240 6
= 129 47
imp 242 6
all 243
imp 244 6
+ 57 29
+ 246 2
= 247 47
imp 248 6
all 249
imp 250 6
imp 251 6
imp 68 252
imp 253 6
imp 254 6
imp 245 255
imp 256 6
imp 241 257
all 258
all 259
all 260
imp 261 6
imp 222 262
imp 263 6
imp 264 6
imp 178 265
imp 266 6
imp 267 6
imp 98 268
imp 269 6"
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
= 8 5
bot
imp 82 83
all 84
imp 85 83
all 86
= 2 5
imp 88 83
all 89
imp 90 83
all 91
= 8 6
imp 93 83
all 94
imp 95 83
all 96
= 5 1
= 25 5
imp 99 83
all 100
imp 101 83
imp 98 102
all 103
all 104
v n3
+ 106 1
= 107 17
imp 108 83
all 109
imp 110 83
= 107 5
imp 112 83
all 113
imp 114 83
imp 102 115
imp 111 116
all 117
all 118
all 119
v n4
+ 121 1
= 122 106
imp 123 83
all 124
imp 125 83
+ 121 17
+ 127 1
+ 106 5
= 128 129
imp 130 83
all 131
imp 132 83
imp 102 133
imp 126 134
all 135
all 136
all 137
all 138
* 121 17
+ 140 1
* 106 5
= 141 142
imp 143 83
all 144
imp 145 83
imp 102 146
imp 126 147
all 148
all 149
all 150
all 151
+ 129 1
= 153 18
imp 154 83
all 155
imp 156 83
imp 157 111
all 158
all 159
all 160
s 17
+ 162 1
= 163 6
imp 164 83
all 165
imp 166 83
imp 102 167
all 168
all 169
= 7 5
imp 171 83
all 172
imp 173 83
imp 174 83
all 175
= 1 0
imp 177 83
s 1
= 5 179
imp 180 83
all 181
imp 182 83
imp 178 183
all 184
imp 102 83
= 8 17
imp 187 83
all 188
imp 189 83
imp 186 190
all 191
all 192
imp 98 83
= 163 5
imp 195 83
all 196
imp 197 83
imp 194 198
imp 102 199
all 200
all 201
imp 190 98
imp 102 203
all 204
all 205
= 7 17
imp 207 83
all 208
imp 209 83
imp 186 210
all 211
all 212
imp 198 83
imp 214 190
all 215
all 216
* 17 17
+ 218 1
= 219 106
imp 220 83
all 221
imp 222 83
* 5 5
+ 224 1
= 225 106
imp 226 83
all 227
imp 228 83
s 106
+ 230 1
* 6 6
= 231 232
imp 233 83
all 234
imp 235 83
imp 236 83
imp 229 237
imp 238 83
imp 239 102
imp 223 240
all 241
all 242
all 243
* 162 162
= 231 245
imp 246 83
all 247
imp 248 83
imp 249 83
imp 223 250
imp 251 83
imp 239 98
imp 252 253
all 254
all 255
all 256
imp 167 102
all 258
all 259
= 8 224
imp 261 83
all 262
imp 263 83
all 264
= 8 0
imp 266 83
all 267
imp 268 83
imp 269 177
all 270
= 231 17
imp 272 83
all 273
imp 274 83
+ 224 17
= 1 276
imp 275 277
= 25 106
imp 279 83
all 280
imp 281 83
+ 218 17
+ 283 5
= 1 284
imp 282 285
imp 286 83
imp 278 287
imp 288 83
* 106 106
+ 290 1
= 291 5
imp 292 83
all 293
imp 294 83
* 230 230
= 7 296
imp 297 83
all 298
imp 299 83
imp 300 83
imp 295 301
imp 302 83
imp 282 303
imp 289 304
all 305
all 306
all 307
= 219 5
imp 309 83
all 310
imp 311 83
= 7 245
imp 313 83
all 314
imp 315 83
imp 316 83
imp 312 317
imp 318 83
imp 275 319
imp 289 320
all 321
all 322
all 323
v n5
s 325
+ 326 1
= 327 121
imp 328 83
all 329
imp 330 83
+ 290 121
= 1 332
imp 331 333
= 122 325
imp 335 83
all 336
imp 337 83
* 121 121
+ 339 121
+ 340 106
= 1 341
imp 338 342
imp 343 83
imp 334 344
imp 345 83
= 121 17
= 106 5
imp 348 83
imp 347 349
imp 350 83
imp 289 351
imp 346 352
all 353
all 354
all 355
all 356
all 357
= 219 325
imp 359 83
all 360
imp 361 83
= 327 245
imp 363 83
all 364
imp 365 83
imp 366 83
imp 362 367
imp 368 83
= 225 121
= 106 1
imp 37 83
imp 371 372
imp 373 83
imp 210 374
+ 5 17
= 376 1
imp 377 83
imp 348 378
imp 379 83
imp 102 380
imp 381 83
imp 375 382
imp 383 83
imp 384 83
imp 370 385
imp 386 83
imp 387 83
imp 369 388
imp 389 83
s 121
+ 391 1
= 392 106
imp 393 83
all 394
imp 395 83
+ 218 106
= 121 397
imp 396 398
= 107 121
imp 400 83
all 401
imp 402 83
+ 290 106
+ 404 17
= 121 405
imp 403 406
imp 407 83
imp 399 408
imp 409 83
imp 390 410
all 411
all 412
all 413
all 414
all 415
= 5 397
imp 396 417
= 5 405
imp 403 419
imp 420 83
imp 418 421
imp 422 83
= 1 397
imp 396 424
= 1 405
imp 403 426
imp 427 83
imp 425 428
imp 429 83
imp 430 98
imp 423 431
all 432
all 433
all 434
all 435
imp 289 115
all 437
all 438
all 439
imp 289 102
all 441
all 442
all 443
+ 106 17
+ 445 1
= 446 5
imp 447 83
all 448
imp 449 83
imp 289 450
all 451
all 452
all 453
= 231 5
imp 455 83
all 456
imp 457 83
imp 178 458
imp 289 459
all 460
all 461
all 462
* 1 1
+ 464 5
= 0 465
imp 198 466
+ 224 5
+ 468 1
= 0 469
imp 190 470
imp 471 83
imp 467 472
imp 473 83
= 5 0
imp 475 178
imp 476 83
imp 474 477
all 478
all 479
v n6
= 291 481
imp 482 83
all 483
imp 484 83
s 481
+ 486 1
= 487 296
imp 488 83
all 489
imp 490 83
imp 491 83
imp 485 492
imp 493 83
+ 218 5
= 495 325
= 163 106
imp 497 83
all 498
imp 499 83
= 121 5
= 106 17
imp 502 83
imp 501 503
imp 504 83
imp 500 505
+ 17 106
= 507 5
imp 508 83
imp 347 509
imp 510 83
imp 111 511
imp 512 83
imp 506 513
imp 514 83
imp 515 83
imp 496 516
imp 517 83
imp 518 83
imp 494 519
imp 520 83
= 1 325
imp 346 522
imp 521 523
all 524
all 525
all 526
all 527
all 528
all 529
= 107 325
imp 531 83
all 532
imp 533 83
+ 121 106
+ 535 1
= 536 325
imp 537 83
all 538
imp 539 83
= 121 0
imp 541 83
= 392 325
imp 543 83
all 544
imp 545 83
imp 542 546
= 106 0
= 17 0
imp 549 83
imp 548 550
imp 551 83
imp 541 552
imp 553 83
imp 547 554
imp 555 83
imp 556 83
imp 540 557
imp 558 83
imp 559 83
imp 534 560
imp 561 83
imp 562 83
imp 338 563
imp 564 83
imp 390 565
all 566
all 567
all 568
all 569
all 570
imp 450 83
imp 102 572
imp 573 83
imp 574 83
imp 115 575
imp 576 83
imp 289 577
all 578
all 579
all 580
imp 581 83
imp 571 582
imp 583 83
imp 584 83
imp 530 585
imp 586 83
v n7
s 588
+ 589 1
= 590 481
imp 591 83
all 592
imp 593 83
* 325 325
+ 595 481
= 121 596
imp 594 597
+ 481 1
= 599 588
imp 600 83
all 601
imp 602 83
* 481 481
+ 604 481
+ 605 325
= 121 606
imp 603 607
imp 608 83
imp 598 609
imp 610 83
= 106 481
= 17 325
imp 613 83
imp 612 614
imp 615 83
imp 390 616
imp 611 617
all 618
all 619
all 620
all 621
all 622
all 623
all 624
hyp
v n8
s 627
+ 628 1
= 629 588
imp 630 83
all 631
imp 632 83
+ 604 588
= 1 634
imp 633 635
+ 588 1
= 637 627
imp 638 83
all 639
imp 640 83
* 588 588
+ 642 588
+ 643 481
= 1 644
imp 641 645
imp 646 83
imp 636 647
imp 648 83
= 121 588
imp 612 83
imp 650 651
imp 652 83
imp 649 653
imp 346 654
= 487 325
imp 656 83
all 657
imp 658 83
+ 339 325
= 1 660
imp 659 661
+ 325 1
= 663 481
imp 664 83
all 665
imp 666 83
+ 595 325
+ 668 121
= 1 669
imp 667 670
imp 671 83
imp 662 672
imp 673 83
v n9
s 675
+ 676 1
= 677 17
imp 678 83
all 679
imp 680 83
+ 224 627
= 1 682
imp 681 683
= 25 675
imp 685 83
all 686
imp 687 83
* 627 627
+ 689 627
+ 690 5
= 1 691
imp 688 692
imp 693 83
imp 684 694
imp 695 83
= 325 627
imp 501 83
imp 697 698
imp 699 83
imp 696 700
imp 674 701
all 702
= 1 596
imp 594 704
= 1 606
imp 603 706
imp 707 83
imp 705 708
imp 709 83
= 481 17
= 325 5
imp 712 83
imp 711 713
imp 714 83
imp 289 715
imp 710 716
all 717
all 718
= 629 121
imp 720 83
all 721
imp 722 83
+ 290 588
= 1 724
imp 723 725
= 122 627
imp 727 83
all 728
imp 729 83
+ 643 106
= 1 731
imp 730 732
imp 733 83
imp 726 734
imp 735 83
= 588 17
imp 737 349
imp 738 83
imp 289 739
imp 736 740
all 741
all 742
all 743
spec 357 106 626
spec 744 17 745
spec 719 481 746
spec 703 325 747
spec 655 121 748
= 7 106
imp 750 83
all 751
imp 752 83
= 121 1
imp 754 503
imp 755 83
imp 753 756
= 507 1
imp 758 83
imp 347 759
imp 760 83
imp 115 761
imp 762 83
imp 757 763
imp 764 83
imp 765 83
imp 359 766
imp 767 83
imp 768 83
imp 494 769
imp 770 83
= 325 332
imp 331 772
= 325 341
imp 338 774
imp 775 83
imp 773 776
imp 777 83
imp 771 778
= 219 588
imp 780 83
all 781
imp 782 83
= 590 245
imp 784 83
all 785
imp 786 83
imp 787 83
imp 783 788
imp 789 83
= 225 481
= 325 1
imp 792 698
imp 793 83
imp 210 794
+ 5 121
= 796 1
imp 797 83
imp 712 798
imp 799 83
imp 102 800
imp 801 83
imp 795 802
imp 803 83
imp 804 83
imp 791 805
imp 806 83
imp 807 83
imp 790 808
imp 809 83
= 481 660
imp 659 811
= 481 669
imp 667 813
imp 814 83
imp 812 815
imp 816 83
imp 810 817
all 818
= 219 627
imp 820 83
all 821
imp 822 83
= 629 245
imp 824 83
all 825
imp 826 83
imp 827 83
imp 823 828
imp 829 83
= 225 588
= 481 1
imp 832 372
imp 833 83
imp 210 834
= 481 5
imp 836 378
imp 837 83
imp 102 838
imp 839 83
imp 835 840
imp 841 83
imp 842 83
imp 831 843
imp 844 83
imp 845 83
imp 830 846
imp 847 83
= 590 106
imp 849 83
all 850
imp 851 83
+ 218 481
= 588 853
imp 852 854
= 107 588
imp 856 83
all 857
imp 858 83
+ 605 17
= 588 860
imp 859 861
imp 862 83
imp 855 863
imp 864 83
imp 848 865
all 866
all 867
= 219 675
imp 869 83
all 870
imp 871 83
= 677 245
imp 873 83
all 874
imp 875 83
imp 876 83
imp 872 877
imp 878 83
= 225 627
imp 880 385
imp 881 83
imp 882 83
imp 879 883
imp 884 83
= 627 397
imp 396 886
= 627 405
imp 403 888
imp 889 83
imp 887 890
imp 891 83
imp 885 892
all 893
all 894
all 895
spec 415 121 626
spec 896 106 897
spec 868 17 898
spec 819 5 899
spec 779 1 900
mp 390 901 626
mp 410 749 902
mp 611 903 626
intro 904
intro 905
gen 906
gen 907
gen 908
gen 909
gen 910
gen 911
gen 912
mp 625 626 913
= 5 660
imp 659 915
= 5 669
imp 667 917
imp 918 83
imp 916 919
imp 920 83
imp 674 98
imp 921 922
= 5 596
imp 594 924
= 5 606
imp 603 926
imp 927 83
imp 925 928
imp 929 83
imp 710 98
imp 930 931
all 932
= 629 106
imp 934 83
all 935
imp 936 83
+ 218 588
= 5 938
imp 937 939
= 107 627
imp 941 83
all 942
imp 943 83
+ 643 17
= 5 945
imp 944 946
imp 947 83
imp 940 948
imp 949 83
= 1 938
imp 937 951
= 1 945
imp 944 953
imp 954 83
imp 952 955
imp 956 83
imp 957 98
imp 950 958
all 959
all 960
spec 435 121 626
spec 961 106 962
spec 933 1 963
spec 923 325 964
mp 346 965 626
+ 339 1
= 967 588
imp 968 83
all 969
imp 970 83
* 391 391
= 590 972
imp 973 83
all 974
imp 975 83
imp 976 83
imp 971 977
imp 978 83
= 7 121
imp 980 83
all 981
imp 982 83
= 121 106
imp 984 83
imp 792 985
imp 986 83
imp 983 987
= 122 5
imp 989 83
all 990
imp 991 83
= 325 106
+ 106 121
= 994 1
imp 995 83
imp 993 996
imp 997 83
imp 992 998
imp 999 83
imp 988 1000
imp 1001 83
imp 1002 83
imp 482 1003
imp 1004 83
imp 1005 83
imp 979 1006
imp 1007 83
imp 1008 817
imp 832 713
imp 1010 83
imp 210 1011
+ 5 325
= 1013 1
imp 1014 83
imp 836 1015
imp 1016 83
imp 102 1017
imp 1018 83
imp 1012 1019
imp 1020 83
imp 1021 83
imp 831 1022
imp 1023 83
imp 1024 83
imp 830 1025
imp 1026 83
= 588 596
imp 594 1028
= 588 606
imp 603 1030
imp 1031 83
imp 1029 1032
imp 1033 83
imp 1027 1034
all 1035
= 588 1
imp 1037 372
imp 1038 83
imp 210 1039
= 588 5
imp 1041 378
imp 1042 83
imp 102 1043
imp 1044 83
imp 1040 1045
imp 1046 83
imp 1047 83
imp 880 1048
imp 1049 83
imp 1050 83
imp 879 1051
imp 1052 83
= 627 938
imp 937 1054
= 627 945
imp 944 1056
imp 1057 83
imp 1055 1058
imp 1059 83
imp 1053 1060
all 1061
all 1062
v n10
= 219 1064
imp 1065 83
all 1066
imp 1067 83
s 1064
+ 1069 1
= 1070 245
imp 1071 83
all 1072
imp 1073 83
imp 1074 83
imp 1068 1075
imp 1076 83
= 225 675
imp 1078 385
imp 1079 83
imp 1080 83
imp 1077 1081
imp 1082 83
= 675 397
imp 396 1084
= 675 405
imp 403 1086
imp 1087 83
imp 1085 1088
imp 1089 83
imp 1083 1090
all 1091
all 1092
all 1093
spec 415 325 626
spec 1094 121 1095
spec 1063 106 1096
spec 1036 17 1097
spec 1009 5 1098
mp 521 1099 626
mp 778 966 1100
intro 1101
intro 1102
gen 1103
gen 1104
gen 1105
gen 1106
gen 1107
gen 1108
mp 530 626 1109
= 663 5
imp 1111 83
all 1112
imp 1113 83
imp 346 1114
= 487 17
imp 1116 83
all 1117
imp 1118 83
+ 224 325
= 1 1120
imp 1119 1121
= 25 481
imp 1123 83
all 1124
imp 1125 83
+ 668 5
= 1 1127
imp 1126 1128
imp 1129 83
imp 1122 1130
imp 1131 83
= 599 5
imp 1133 83
all 1134
imp 1135 83
imp 1132 1136
all 1137
spec 439 106 626
spec 1138 17 1139
spec 1115 121 1140
mp 410 1141 626
mp 338 626 1142
imp 346 992
imp 1132 102
all 1145
spec 443 106 626
spec 1146 17 1147
spec 1144 121 1148
mp 410 1149 626
mp 534 626 1150
+ 325 121
+ 1152 1
= 1153 5
imp 1154 83
all 1155
imp 1156 83
imp 346 1157
+ 481 17
+ 1159 1
= 1160 5
imp 1161 83
all 1162
imp 1163 83
imp 1132 1164
all 1165
spec 453 106 626
spec 1166 17 1167
spec 1158 121 1168
mp 410 1169 626
mp 540 626 1170
= 327 5
imp 1172 83
all 1173
imp 1174 83
imp 178 1175
imp 346 1176
= 487 5
imp 1178 83
all 1179
imp 1180 83
imp 178 1181
imp 1132 1182
all 1183
spec 462 106 626
spec 1184 17 1185
spec 1177 121 1186
mp 410 1187 626
mp 542 1188 626
intro 1189
mp 547 626 1190
= 0 397
imp 396 1192
= 0 405
imp 403 1194
imp 1195 83
imp 1193 1196
imp 1197 83
+ 464 121
= 0 1199
imp 1175 1200
= 8 325
imp 1202 83
all 1203
imp 1204 83
+ 340 1
= 0 1206
imp 1205 1207
imp 1208 83
imp 1201 1209
imp 1210 83
imp 541 178
imp 1212 83
imp 1211 1213
spec 479 106 626
spec 1214 17 1215
subst 346 121 0 626 626
mp 1198 1216 1217
intro 1218
mp 553 1191 1219
intro 1220
mp 556 1171 1221
intro 1222
mp 559 1151 1223
intro 1224
mp 562 1143 1225
intro 1226
intro 1227
mp 410 1228 902
intro 1229
gen 1230
gen 1231
gen 1232
gen 1233
gen 1234
mp 571 626 1235
imp 430 992
= 327 17
imp 1238 83
all 1239
imp 1240 83
+ 224 121
= 1 1242
imp 1241 1243
= 25 325
imp 1245 83
all 1246
imp 1247 83
+ 340 5
= 1 1249
imp 1248 1250
imp 1251 83
imp 1244 1252
imp 1253 83
imp 1254 1114
all 1255
spec 439 17 626
spec 1256 5 1257
spec 1237 1 1258
mp 289 1259 626
mp 115 626 1260
imp 430 115
imp 1254 102
all 1263
spec 443 17 626
spec 1264 5 1265
spec 1262 1 1266
mp 289 1267 626
mp 102 626 1268
= 536 5
imp 1270 83
all 1271
imp 1272 83
imp 430 1273
+ 325 17
+ 1275 1
= 1276 5
imp 1277 83
all 1278
imp 1279 83
imp 1254 1280
all 1281
spec 453 17 626
spec 1282 5 1283
spec 1274 1 1284
mp 289 1285 626
mp 450 1269 1286
intro 1287
mp 574 1261 1288
intro 1289
intro 1290
gen 1291
gen 1292
gen 1293
mp 581 1236 1294
intro 1295
mp 584 1110 1296
intro 1297
mp 587 914 1298
intro 1299
intro 1300
= 25 0
imp 1302 83
all 1303
imp 1304 83
spec 270 5 626
= 392 17
imp 1307 83
all 1308
imp 1309 83
+ 224 106
= 1 1311
imp 1310 1312
= 25 121
imp 1314 83
all 1315
imp 1316 83
+ 404 5
= 1 1318
imp 1317 1319
imp 1320 83
imp 1313 1321
imp 1322 83
imp 1323 992
all 1324
spec 439 5 626
spec 1325 1 1326
spec 437 0 1327
mp 474 1328 626
mp 1305 1306 1329
mp 475 626 1330
spec 270 1 626
imp 1323 102
all 1333
spec 443 5 626
spec 1334 1 1335
spec 441 0 1336
mp 474 1337 626
mp 269 1332 1338
mp 177 1331 1339
intro 1340
intro 1341
gen 1342
gen 1343
mp 480 1301 1344
intro 1345
imp 275 83
= 392 5
imp 1348 83
all 1349
imp 1350 83
= 1 5
mp 286 626 626
intro 1353
intro 1354
mp 288 626 1355
intro 1356
dne 1357
mp 282 1358 626
refl 1
law 1360
subst 1352 1 284 1359 1361
+ 51 106
+ 1363 1
= 1364 405
imp 1365 83
all 1366
imp 1367 83
= 231 1363
imp 1369 83
all 1370
imp 1371 83
+ 51 121
= 392 1373
imp 1374 83
all 1375
imp 1376 83
+ 1373 1
= 1378 5
imp 1379 83
all 1380
imp 1381 83
imp 1382 1351
imp 1377 1383
imp 102 1175
imp 1241 1385
all 1386
+ 51 17
spec 119 162 626
spec 1387 1388 1389
spec 1384 284 1390
= 162 1388
= 230 1
imp 1393 1351
spec 104 162 626
spec 1394 1388 1395
+ 17 51
+ 1 106
= 107 1398
spec 15 17 626
spec 1399 51 1400
+ 106 51
= 1 1402
= 1402 1
+ 17 0
s 1405
+ 106 0
s 1407
= 1408 179
add0 17
law 1410
refl 1406
law 1412
subst 1409 1405 17 1411 1413
addS 17 0
law 1415
subst 1404 1406 162 1414 1416
refl 1397
law 1418
subst 1403 1397 162 1417 1419
subst 1393 1397 1388 1401 1420
mp 1392 1396 1421
mp 1372 1391 1422
+ 290 445
+ 1424 1
= 1425 405
imp 1426 83
all 1427
imp 1428 83
= 1364 1424
imp 1430 83
all 1431
imp 1432 83
+ 339 535
= 1378 1434
imp 1435 83
all 1436
imp 1437 83
+ 1434 1
= 1439 5
imp 1440 83
all 1441
imp 1442 83
imp 1443 1382
imp 1438 1444
+ 51 325
+ 1446 1
= 1447 17
imp 1448 83
all 1449
imp 1450 83
= 1447 5
imp 1452 83
all 1453
imp 1454 83
imp 102 1455
imp 1451 1456
all 1457
+ 218 18
spec 119 1388 626
spec 1458 1459 1460
spec 1445 284 1461
= 107 445
imp 1463 83
all 1464
imp 1465 83
+ 51 1
= 1467 290
imp 1468 83
all 1469
imp 1470 83
= 1467 339
imp 1472 83
all 1473
imp 1474 83
+ 339 5
= 1378 1476
imp 1477 83
all 1478
imp 1479 83
imp 992 1480
imp 1475 1481
= 1467 595
imp 1483 83
all 1484
imp 1485 83
+ 1388 1
+ 595 5
= 1487 1488
imp 1489 83
all 1490
imp 1491 83
imp 102 1492
imp 1486 1493
all 1494
= 1467 106
imp 1496 83
all 1497
imp 1498 83
= 1487 129
imp 1500 83
all 1501
imp 1502 83
imp 102 1503
imp 1499 1504
all 1505
all 1506
spec 138 51 626
spec 1507 218 1508
spec 1495 17 1509
spec 1482 18 1510
= 107 290
imp 1512 83
all 1513
imp 1514 83
= 1467 121
imp 1516 83
all 1517
imp 1518 83
= 1467 5
imp 1520 83
all 1521
imp 1522 83
imp 992 1523
imp 1519 1524
= 1467 17
imp 1526 83
all 1527
imp 1528 83
imp 102 1523
imp 1529 1530
all 1531
spec 119 51 626
spec 1532 17 1533
spec 1525 218 1534
= 0 17
imp 1536 83
= 2 106
imp 1538 83
all 1539
imp 1540 83
= 0 1
imp 1542 83
imp 1543 1523
imp 91 1544
spec 201 0 626
spec 1545 17 1546
spec 91 17 626
mp 1541 1547 1548
+ 464 1
+ 1550 17
= 1551 0
= 1 106
refl 17
law 1554
subst 1553 17 0 626 1555
* 0 0
+ 1557 0
+ 1558 1
= 1559 0
= 1 17
subst 115 17 0 626 626
mp 1305 1306 1562
refl 5
law 1564
subst 1561 5 0 1563 1565
+ 1558 0
= 1567 1
+ 0 0
add0 0
law 1570
+ 1 0
= 1567 1572
= 1558 1
= 1558 1572
mul0 0
law 1576
refl 1558
law 1578
subst 1575 1557 0 1577 1579
subst 1574 1569 0 1571 1580
refl 1567
law 1582
subst 1573 1558 0 1581 1583
subst 1568 1569 0 1571 1584
subst 1560 0 5 1566 1585
subst 1552 0 17 1556 1586
subst 98 284 0 1587 1359
mp 177 626 1588
intro 1589
refl 0
law 1591
subst 177 0 17 626 1592
mp 549 1590 1593
intro 1594
mp 1537 1549 1595
mp 1499 1535 1596
spec 264 17 626
mp 1515 1597 1598
mp 1471 1511 1599
= 18 18
spec 1464 5 626
refl 18
law 1603
mp 1601 1602 1604
intro 1605
mp 1466 1600 1606
mp 1433 1462 1607
= 1459 284
= 1424 1
imp 1610 1443
spec 104 1459 626
spec 1611 284 1612
+ 17 218
+ 5 1614
= 405 1
+ 1614 5
+ 106 290
+ 1618 17
= 1619 1
+ 5 218
+ 17 1621
+ 106 25
+ 17 107
= 1623 1624
+ 121 8
+ 5 122
= 1626 1627
all 1628
spec 34 17 626
spec 1629 5 1630
spec 1625 218 1631
+ 17 495
+ 290 17
+ 106 1634
= 1635 107
+ 1 290
= 291 1637
spec 15 218 626
spec 1638 5 1639
refl 1633
law 1641
subst 1636 495 1621 1640 1642
+ 1618 1
+ 106 291
= 1644 1645
+ 121 5
+ 1647 1
= 1648 1626
all 1649
spec 23 17 626
spec 1650 218 1651
spec 1646 5 1652
subst 1620 1633 1622 1643 1653
subst 1620 1622 1615 1632 1654
= 405 42
spec 1638 17 1639
refl 284
law 1658
subst 1656 283 1614 1657 1659
subst 1616 1617 1615 1655 1660
subst 426 284 1615 1661 1659
+ 218 376
+ 290 507
= 1664 1
+ 5 283
+ 17 404
= 1667 25
refl 1666
law 1669
subst 1668 283 1614 1657 1670
+ 290 25
+ 17 291
= 1672 1673
+ 339 8
+ 5 967
= 1675 1676
all 1677
spec 34 218 626
spec 1678 5 1679
spec 1674 17 1680
subst 1665 1666 1615 1671 1681
= 1424 291
spec 1399 5 1400
refl 1459
law 1685
subst 1683 18 376 1684 1686
subst 1610 1663 1615 1682 1687
subst 1610 1615 284 1662 1688
mp 1609 1613 1689
mp 1429 1608 1690
mp 1368 1423 1691
subst 1351 284 1 1362 1692
intro 1693
imp 1351 83
= 8 121
imp 1696 83
all 1697
imp 1698 83
imp 1695 1699
spec 216 17 626
spec 1700 5 1701
mp 1347 1702 626
mp 282 1694 1703
mp 458 626 1704
intro 1705
mp 278 626 626
intro 1707
intro 1708
mp 288 626 1709
intro 1710
dne 1711
mp 275 1712 626
subst 1352 1 276 1713 1361
= 1364 397
imp 1715 83
all 1716
imp 1717 83
spec 1384 276 1390
mp 1372 1719 1422
+ 397 1
= 1721 397
imp 1722 83
all 1723
imp 1724 83
= 1378 332
imp 1726 83
all 1727
imp 1728 83
+ 332 1
= 1730 5
imp 1731 83
all 1732
imp 1733 83
imp 1734 1382
imp 1729 1735
spec 1458 276 1460
spec 1736 276 1737
= 107 106
imp 1739 83
all 1740
imp 1741 83
= 1467 218
imp 1743 83
all 1744
imp 1745 83
+ 290 5
= 1378 1747
imp 1748 83
all 1749
imp 1750 83
imp 992 1751
imp 1471 1752
= 1487 1476
imp 1754 83
all 1755
imp 1756 83
imp 102 1757
imp 1475 1758
all 1759
spec 1507 224 1508
spec 1760 17 1761
spec 1753 17 1762
= 25 218
imp 1764 83
all 1765
imp 1766 83
imp 115 1523
imp 1499 1768
spec 1532 5 1533
spec 1769 224 1770
= 0 5
imp 1772 83
= 2 17
imp 1774 83
all 1775
imp 1776 83
spec 1545 5 1546
spec 91 5 626
mp 1777 1778 1779
= 231 106
imp 1781 83
all 1782
imp 1783 83
spec 175 17 626
imp 115 1351
imp 396 1786
spec 1387 5 1389
spec 1787 17 1788
mp 275 1789 626
subst 1561 5 0 626 1565
subst 1699 0 5 1791 1548
mp 282 1790 1792
mp 1784 1785 1793
intro 1794
subst 177 0 5 626 1592
mp 475 1795 1796
intro 1797
mp 1773 1780 1798
mp 1529 1771 1799
spec 264 5 626
mp 1767 1800 1801
mp 1746 1763 1802
spec 86 17 626
mp 1742 1803 1804
mp 1718 1738 1805
= 276 276
= 397 1
imp 1808 1734
spec 104 276 626
spec 1809 276 1810
refl 276
law 1812
mp 1807 1811 1813
mp 1725 1806 1814
mp 1718 1720 1815
subst 1351 276 1 1714 1816
mp 458 626 1817
intro 1818
mp 1347 1706 1819
intro 1820
dne 1821
intro 1822
intro 1823
gen 1824
gen 1825
gen 1826
mp 463 1346 1827
intro 1828
= 446 405
imp 1830 83
all 1831
imp 1832 83
= 446 445
imp 1834 83
all 1835
imp 1836 83
= 536 535
imp 1838 83
all 1839
imp 1840 83
imp 1273 1273
imp 1841 1842
= 1153 17
imp 1844 83
all 1845
imp 1846 83
imp 102 1157
imp 1847 1848
all 1849
spec 119 18 626
spec 1850 18 1851
spec 1843 284 1852
= 445 1
imp 1854 1273
spec 104 18 626
spec 1855 18 1856
mp 1601 1857 1604
mp 1837 1853 1858
= 446 1424
imp 1860 83
all 1861
imp 1862 83
= 536 1434
imp 1864 83
all 1865
imp 1866 83
imp 1443 1273
imp 1867 1868
spec 1850 1459 1851
spec 1869 284 1870
+ 18 218
= 1872 1459
spec 1861 218 626
+ 445 290
= 1875 1
= 1 1424
subst 1877 1459 1615 1688 1686
+ 376 218
+ 507 1
= 1880 1624
+ 106 8
= 153 1882
all 1883
spec 23 5 626
spec 1884 17 1885
spec 1881 218 1886
= 1875 1637
refl 1872
law 1889
subst 1888 18 376 1684 1890
subst 1876 1879 1615 1887 1891
subst 1876 1615 1459 1878 1892
mp 1873 1874 1893
intro 1894
mp 1863 1871 1895
mp 1429 1896 1690
mp 1833 1859 1897
subst 1273 284 1 1362 1898
intro 1899
mp 282 1900 1703
mp 450 626 1901
intro 1902
= 1880 397
imp 1904 83
all 1905
imp 1906 83
= 446 507
imp 1908 83
all 1909
imp 1910 83
= 536 994
imp 1912 83
all 1913
imp 1914 83
+ 994 1
= 1916 5
imp 1917 83
all 1918
imp 1919 83
imp 1920 1273
imp 1915 1921
spec 1850 376 1851
spec 1922 276 1923
= 18 376
spec 1855 376 1856
mp 1925 1926 1684
mp 1911 1924 1927
= 1916 332
imp 1929 83
all 1930
imp 1931 83
imp 1734 1920
imp 1932 1933
+ 121 325
+ 1935 1
= 1936 17
imp 1937 83
all 1938
imp 1939 83
= 1936 5
imp 1941 83
all 1942
imp 1943 83
imp 102 1944
imp 1940 1945
all 1946
spec 119 376 626
spec 1947 276 1948
spec 1934 276 1949
= 1916 1747
imp 1951 83
all 1952
imp 1953 83
imp 992 1954
imp 1515 1955
= 122 339
imp 1957 83
all 1958
imp 1959 83
= 128 1476
imp 1961 83
all 1962
imp 1963 83
imp 102 1964
imp 1960 1965
all 1966
= 663 106
imp 1968 83
all 1969
imp 1970 83
= 1276 129
imp 1972 83
all 1973
imp 1974 83
imp 102 1975
imp 1971 1976
all 1977
all 1978
spec 138 5 626
spec 1979 224 1980
spec 1967 17 1981
spec 1956 17 1982
mp 1767 1983 1801
mp 1742 1984 1804
mp 1907 1950 1985
mp 1725 1986 1814
mp 1907 1928 1987
subst 1273 276 1 1714 1988
mp 450 626 1989
intro 1990
mp 1347 1903 1991
intro 1992
dne 1993
intro 1994
gen 1995
gen 1996
gen 1997
mp 454 1829 1998
intro 1999
= 1666 284
= 25 405
imp 2002 83
spec 2003 283 626
= 1667 1
subst 2005 1615 284 1662 1671
mp 2001 2004 2006
intro 2007
subst 115 284 1 1362 2008
intro 2009
mp 282 2010 1703
mp 102 626 2011
intro 2012
= 219 397
imp 2014 83
all 2015
imp 2016 83
imp 295 115
imp 1515 2018
= 122 17
imp 2020 83
all 2021
imp 2022 83
imp 102 992
imp 2023 2024
all 2025
spec 119 5 626
spec 2026 224 2027
spec 2019 276 2028
mp 1767 2029 1801
spec 2015 17 626
mp 1807 2031 1813
intro 2032
mp 2017 2030 2033
subst 115 276 1 1714 2034
mp 102 626 2035
intro 2036
mp 1347 2013 2037
intro 2038
dne 2039
intro 2040
gen 2041
gen 2042
gen 2043
mp 444 2000 2044
intro 2045
+ 404 1
= 2047 405
imp 2048 83
all 2049
imp 2050 83
= 107 404
imp 2052 83
all 2053
imp 2054 83
= 122 340
imp 2056 83
all 2057
imp 2058 83
= 1206 5
imp 2060 83
all 2061
imp 2062 83
imp 2063 992
imp 2059 2064
= 663 17
imp 2066 83
all 2067
imp 2068 83
imp 102 1114
imp 2069 2070
all 2071
spec 119 17 626
spec 2072 283 2073
spec 2065 284 2074
= 1614 283
spec 2053 218 626
= 1 404
refl 283
law 2079
subst 2078 283 1614 1657 2080
mp 2076 2077 2081
intro 2082
mp 2055 2075 2083
= 284 284
spec 2049 5 626
mp 2085 2086 1659
intro 2087
mp 2051 2084 2088
subst 992 284 1 1362 2089
intro 2090
mp 282 2091 1703
mp 115 626 2092
intro 2093
+ 17 224
= 2095 276
= 107 397
imp 2097 83
spec 2098 224 626
spec 1399 224 1400
mp 2096 2099 2100
intro 2101
subst 992 276 1 1714 2102
mp 115 626 2103
intro 2104
mp 1347 2094 2105
intro 2106
dne 2107
intro 2108
gen 2109
gen 2110
gen 2111
mp 440 2046 2112
intro 2113
imp 396 83
= 17 1
mp 427 626 626
intro 2117
intro 2118
mp 429 626 2119
intro 2120
dne 2121
mp 403 2122 626
subst 1352 1 405 2123 1361
mp 420 626 626
intro 2125
intro 2126
mp 422 626 2127
intro 2128
dne 2129
mp 403 2130 626
subst 2116 405 1 2124 2131
intro 2132
imp 1175 83
imp 2134 1205
spec 216 106 626
spec 2135 17 2136
mp 2115 2137 626
mp 403 2133 2138
mp 98 626 2139
intro 2140
mp 425 626 626
intro 2142
intro 2143
mp 429 626 2144
intro 2145
dne 2146
mp 396 2147 626
subst 1352 1 397 2148 1361
mp 418 626 626
intro 2150
intro 2151
mp 422 626 2152
intro 2153
dne 2154
mp 396 2155 626
subst 2116 397 1 2149 2156
mp 98 626 2157
intro 2158
mp 2115 2141 2159
intro 2160
dne 2161
intro 2162
intro 2163
gen 2164
gen 2165
gen 2166
gen 2167
mp 436 2114 2168
intro 2169
imp 210 83
= 392 121
imp 2172 83
all 2173
imp 2174 83
spec 175 106 626
imp 992 1175
imp 331 2177
imp 102 1181
imp 1119 2179
all 2180
spec 119 230 626
spec 2181 17 2182
spec 2178 106 2183
mp 396 2184 626
mp 403 2185 626
mp 2175 2176 2186
intro 2187
dne 2188
intro 2189
mp 399 626 2190
= 495 1
+ 224 376
+ 464 1398
= 2194 341
= 1 121
refl 106
law 2197
subst 2196 106 5 626 2198
subst 1561 5 106 2199 1565
= 1434 1
+ 17 1618
= 341 1
+ 121 339
+ 2204 106
= 2205 1
+ 17 290
+ 106 2207
+ 121 107
+ 106 122
= 2209 2210
+ 325 8
+ 5 663
= 2212 2213
all 2214
spec 34 106 626
spec 2215 17 2216
spec 2211 290 2217
+ 339 106
+ 121 2219
= 2220 122
+ 1 339
= 967 2222
spec 15 290 626
spec 2223 17 2224
refl 1635
law 2226
subst 2221 1634 2207 2225 2227
+ 2204 1
+ 121 967
= 2229 2230
+ 325 5
+ 2232 1
= 2233 2212
all 2234
spec 23 106 626
spec 2235 290 2236
spec 2231 17 2237
subst 2206 1635 2208 2228 2238
subst 2206 2208 2202 2218 2239
= 341 1398
spec 2223 106 2224
refl 405
law 2243
subst 2241 404 1618 2242 2244
subst 2203 1619 2202 2240 2245
subst 342 405 2202 2246 2244
+ 339 994
= 2248 1
+ 106 340
= 2250 107
refl 1667
law 2252
subst 2251 404 1618 2242 2253
+ 339 107
+ 106 967
= 2255 2256
+ 595 8
+ 595 1
+ 5 2259
= 2258 2260
all 2261
spec 34 290 626
spec 2262 17 2263
spec 2257 106 2264
subst 2249 1667 2202 2254 2265
= 1434 967
+ 1 121
= 122 2268
spec 15 106 626
spec 2269 17 2270
refl 1424
law 2272
subst 2267 445 507 2271 2273
subst 2201 1664 2202 2266 2274
subst 2201 2202 405 2247 2275
subst 2195 106 5 2200 2276
= 495 219
= 1 507
refl 376
law 2280
subst 2279 376 1 626 2281
refl 225
law 2283
subst 2278 1 376 2282 2284
subst 2192 2193 405 2277 2285
= 1 495
subst 2287 225 121 626 2284
subst 792 225 405 2286 2288
intro 2289
mp 407 2191 2290
intro 2291
intro 2292
+ 17 17
= 446 2294
imp 2295 83
all 2296
imp 2297 83
= 1648 129
imp 2299 83
all 2300
imp 2301 83
imp 2302 126
= 2233 18
imp 2304 83
all 2305
imp 2306 83
imp 2307 2069
all 2308
spec 160 17 626
spec 2309 5 2310
spec 2303 5 2311
= 8 2294
imp 2313 83
all 2314
imp 2315 83
= 536 17
imp 2317 83
all 2318
imp 2319 83
imp 102 1273
imp 2320 2321
+ 5 5
spec 1850 1 1851
spec 2322 2323 2324
= 18 1
spec 1855 1 1856
subst 1854 376 1 626 1684
mp 2326 2327 2328
mp 450 2325 2329
+ 2294 1
= 2331 2294
imp 2332 83
all 2333
imp 2334 83
+ 106 106
= 25 2336
imp 2337 83
all 2338
imp 2339 83
+ 2336 1
= 2341 5
imp 2342 83
all 2343
imp 2344 83
imp 2345 102
imp 2340 2346
spec 119 1 626
spec 118 2323 2348
spec 2347 2323 2349
+ 1621 1
+ 2294 218
= 2351 2352
imp 2353 83
all 2354
imp 2355 83
+ 2336 5
= 19 2357
imp 2358 83
all 2359
imp 2360 83
imp 2361 2340
spec 160 1 626
spec 159 2323 2363
spec 2362 224 2364
= 663 2352
imp 2366 83
all 2367
imp 2368 83
= 2351 325
imp 2370 83
all 2371
imp 2372 83
+ 2207 1
= 2374 481
imp 2375 83
all 2376
imp 2377 83
= 2374 5
imp 2379 83
all 2380
imp 2381 83
imp 1136 2382
imp 2378 2383
+ 2323 224
+ 106 339
+ 2386 1
= 2387 17
imp 2388 83
all 2389
imp 2390 83
= 2387 5
imp 2392 83
all 2393
imp 2394 83
imp 102 2395
imp 2391 2396
all 2397
+ 1 224
spec 119 2399 626
spec 2398 121 2400
spec 2384 2385 2401
= 2399 121
= 1621 1
imp 2404 2382
spec 104 2399 626
spec 2405 121 2406
+ 1 218
= 219 2408
spec 15 224 626
spec 2409 1 2410
subst 2287 225 2399 2411 2284
subst 2404 225 121 626 2412
mp 2403 2407 2413
mp 2373 2402 2414
+ 2352 1
= 2416 2352
imp 2417 83
all 2418
imp 2419 83
+ 2336 290
= 599 2421
imp 2422 83
all 2423
imp 2424 83
+ 2421 1
= 2426 5
imp 2427 83
all 2428
imp 2429 83
imp 2430 1136
imp 2425 2431
= 637 17
imp 2433 83
all 2434
imp 2435 83
= 637 5
imp 2437 83
all 2438
imp 2439 83
imp 102 2440
imp 2436 2441
all 2442
spec 119 121 626
spec 2443 2385 2444
spec 2432 2385 2445
s 2352
= 327 2447
imp 2448 83
all 2449
imp 2450 83
= 487 6
imp 2452 83
all 2453
imp 2454 83
imp 2455 1136
spec 259 121 626
spec 2456 2385 2457
= 327 326
imp 2459 83
all 2460
imp 2461 83
= 487 486
imp 2463 83
all 2464
imp 2465 83
imp 1181 1181
imp 2466 2467
s 2385
= 590 17
imp 2470 83
all 2471
imp 2472 83
= 590 5
imp 2474 83
all 2475
imp 2476 83
imp 102 2477
imp 2473 2478
all 2479
spec 119 391 626
spec 2480 391 2481
spec 2468 2469 2482
= 391 391
= 326 1
imp 2485 1181
spec 104 391 626
spec 2486 391 2487
refl 391
law 2489
mp 2484 2488 2490
mp 2462 2483 2491
+ 245 1
= 2493 2447
imp 2494 83
all 2495
imp 2496 83
+ 296 1
= 2498 5
imp 2499 83
all 2500
imp 2501 83
imp 2502 1181
imp 491 2503
spec 2480 232 2481
spec 2504 2469 2505
mp 366 626 626
intro 2507
intro 2508
mp 368 626 2509
intro 2510
dne 2511
mp 366 2506 2512
= 232 2469
= 245 1
imp 2515 2502
spec 104 232 626
spec 2516 2469 2517
+ 5 224
+ 5 2519
+ 51 2520
= 1 2447
= 2447 1
+ 2520 51
+ 17 1614
+ 2525 51
= 2526 1
+ 51 2519
+ 5 2528
+ 17 1467
+ 51 25
= 2530 2531
+ 5 107
= 1882 2533
all 2534
spec 34 5 626
spec 2535 51 2536
spec 2532 2519 2537
+ 2519 51
+ 5 2539
+ 1614 51
+ 17 2541
= 2542 25
= 2541 1
+ 51 224
+ 5 2545
spec 2532 224 2537
+ 224 51
+ 5 2548
+ 218 51
+ 17 2550
= 2551 25
spec 2409 51 2410
refl 2549
law 2554
subst 2552 2548 2545 2553 2555
+ 1614 1
+ 17 219
= 2557 2558
spec 1884 224 1885
spec 2559 51 2560
subst 2544 2549 2546 2556 2561
subst 2544 2546 2528 2547 2562
refl 2540
law 2564
subst 2543 2539 2528 2563 2565
+ 2525 1
+ 17 2557
= 2567 2568
spec 1884 2519 1885
spec 2569 51 2570
subst 2527 2540 2529 2566 2571
subst 2527 2529 2521 2538 2572
s 2520
= 1 2526
+ 2520 0
s 2576
+ 2525 0
s 2578
= 2579 179
add0 2520
law 2581
refl 2577
law 2583
subst 2580 2576 2520 2582 2584
addS 2520 0
law 2586
subst 2527 2577 2574 2585 2587
refl 2524
law 2589
subst 2575 2524 2574 2588 2590
= 2447 179
+ 17 25
= 2331 2593
spec 1884 5 1885
spec 2594 224 2595
refl 2469
law 2597
subst 2592 2385 2520 2596 2598
subst 2523 2574 2524 2591 2599
subst 2523 2524 2521 2573 2600
subst 2522 2469 2521 2601 2598
+ 51 5
* 2603 2603
* 1388 1388
= 2605 1
+ 2603 2519
= 1487 2531
+ 2603 1
+ 51 8
= 2609 2610
all 2611
spec 23 51 626
spec 2612 5 2613
spec 2608 2519 2614
* 51 2603
* 5 2603
+ 2616 2617
* 51 1388
* 17 1388
+ 2619 2620
= 2621 1
+ 2603 2617
+ 1388 2620
= 2624 1487
= 2620 1
* 5 51
+ 2627 224
* 17 51
+ 2629 218
= 2630 2408
spec 53 5 626
refl 2628
law 2633
subst 2631 2627 5 2632 2634
* 17 1467
+ 2629 70
= 2636 2637
* 106 8
* 106 1
+ 142 2640
= 2639 2641
all 2642
spec 74 5 626
spec 2643 51 2644
spec 2638 5 2645
subst 2626 2628 2519 2635 2646
refl 2623
law 2648
subst 2625 2617 2519 2647 2649
+ 1 2620
= 2621 2651
= 2619 1
* 51 51
* 51 5
+ 2654 2655
* 51 17
+ 2654 2657
= 2658 1
+ 51 2655
+ 51 2657
= 2661 1467
spec 56 5 626
refl 2660
law 2664
subst 2662 2655 5 2663 2665
+ 1 2657
= 2658 2667
spec 56 51 626
refl 2656
law 2670
subst 2668 2654 51 2669 2671
subst 2659 2660 2603 2666 2672
* 51 1467
+ 2654 55
= 2674 2675
* 51 8
+ 2655 55
= 2677 2678
all 2679
spec 74 51 626
spec 2680 51 2681
spec 2676 5 2682
subst 2653 2656 2603 2673 2683
refl 2618
law 2685
subst 2652 2616 2603 2684 2686
subst 2622 2623 2607 2650 2687
* 1388 1
+ 55 70
= 2689 2690
* 2603 1
+ 55 59
= 2692 2693
all 2694
spec 80 51 626
spec 2695 5 2696
spec 2691 2603 2697
subst 2606 2618 2607 2688 2698
subst 2606 2607 2521 2615 2699
* 2603 6
* 1388 162
= 2702 2689
= 162 1
+ 5 51
= 25 42
spec 15 5 626
spec 2706 51 2707
= 1 1397
= 1397 1
+ 5 0
s 2711
= 1406 179
add0 5
law 2714
refl 2712
law 2716
subst 2713 2711 5 2715 2717
addS 5 0
law 2719
subst 2710 2712 6 2718 2720
refl 2705
law 2722
subst 2709 2705 6 2721 2723
subst 2704 2705 2603 2708 2724
refl 2701
law 2726
subst 2703 6 2603 2725 2727
* 1 162
= 245 2729
refl 232
law 2731
subst 2730 6 2603 2725 2732
subst 2515 2701 2604 2728 2733
subst 2515 2604 2521 2700 2734
subst 2515 2521 2469 2602 2735
mp 2514 2518 2736
mp 2497 2513 2737
mp 2451 2492 2738
mp 2451 2458 2739
mp 2369 2446 2740
= 2385 2385
= 2352 1
imp 2743 2430
spec 104 2385 626
spec 2744 2385 2745
refl 2385
law 2747
mp 2742 2746 2748
mp 2420 2741 2749
mp 2369 2415 2750
mp 2356 2365 2751
mp 2316 2350 2752
= 2323 2323
= 2294 1
imp 2755 2345
spec 104 2323 626
spec 2756 2323 2757
refl 2323
law 2759
mp 2754 2758 2760
mp 2335 2753 2761
mp 2316 2330 2762
mp 2298 2312 2763
subst 992 5 106 2199 2764
mp 403 2293 2765
intro 2766
mp 377 626 626
intro 2768
intro 2769
mp 379 626 2770
intro 2771
dne 2772
mp 377 2767 2773
intro 2774
mp 348 626 626
intro 2776
intro 2777
mp 379 626 2778
intro 2779
dne 2780
mp 348 2775 2781
intro 2782
mp 102 626 626
mp 380 2783 2784
intro 2785
spec 216 1 626
spec 215 5 2787
mp 2171 2788 626
mp 102 2786 2789
mp 410 626 2790
intro 2791
= 465 332
subst 1553 17 5 626 1555
subst 1561 5 17 2794 1565
= 291 332
subst 2196 106 1 626 2198
subst 1352 1 106 2797 1361
refl 397
law 2799
subst 2796 106 1 2798 2800
subst 2793 17 5 2795 2801
subst 792 225 397 2802 2288
intro 2803
mp 399 626 2804
mp 407 2805 2190
intro 2806
intro 2807
subst 753 1 106 2797 626
subst 1175 5 17 2794 2809
mp 396 2808 2810
intro 2811
mp 37 626 626
intro 2813
intro 2814
mp 373 626 2815
intro 2816
dne 2817
mp 37 2812 2818
intro 2819
mp 371 626 626
intro 2821
intro 2822
mp 373 626 2823
intro 2824
dne 2825
mp 371 2820 2826
intro 2827
mp 210 626 626
mp 374 2828 2829
mp 410 626 2830
intro 2831
mp 2171 2792 2832
intro 2833
dne 2834
intro 2835
mp 381 626 626
intro 2837
intro 2838
mp 383 626 2839
intro 2840
dne 2841
mp 381 2836 2842
intro 2843
mp 375 626 626
intro 2845
intro 2846
mp 383 626 2847
intro 2848
dne 2849
mp 375 2844 2850
intro 2851
mp 384 626 626
intro 2853
intro 2854
mp 386 626 2855
intro 2856
dne 2857
mp 384 2852 2858
intro 2859
mp 370 626 626
intro 2861
intro 2862
mp 386 626 2863
intro 2864
dne 2865
mp 370 2860 2866
intro 2867
mp 387 626 626
intro 2869
intro 2870
mp 389 626 2871
intro 2872
dne 2873
mp 387 2868 2874
intro 2875
mp 369 626 626
intro 2877
intro 2878
mp 389 626 2879
intro 2880
dne 2881
mp 369 2876 2882
intro 2883
mp 390 2884 626
intro 2885
gen 2886
gen 2887
gen 2888
gen 2889
gen 2890
mp 416 2170 2891
intro 2892
imp 331 83
mp 347 626 626
= 341 1249
= 2268 42
imp 2897 347
+ 1 325
= 2899 13
imp 2900 712
all 2901
spec 46 106 626
spec 2902 5 2903
spec 2898 340 2904
= 669 1
+ 668 17
= 1551 2907
refl 121
law 2909
subst 522 121 17 626 2910
subst 1553 17 121 2911 1555
refl 1249
law 2913
subst 2908 121 17 2912 2914
subst 98 284 1249 2915 1359
mp 343 626 626
intro 2917
intro 2918
mp 345 626 2919
intro 2920
dne 2921
mp 338 2922 626
subst 1352 1 341 2923 1361
subst 2906 1 1249 2916 2924
mp 2896 2905 2925
mp 348 2895 2926
intro 2927
intro 2928
= 2259 5
imp 2930 83
all 2931
imp 2932 83
* 326 326
= 7 2934
imp 2935 83
all 2936
imp 2937 83
imp 2938 83
imp 2933 2939
imp 2940 83
+ 604 1
= 2942 17
imp 2943 83
all 2944
imp 2945 83
* 486 486
= 163 2947
imp 2948 83
all 2949
imp 2950 83
imp 2951 83
imp 2946 2952
imp 2953 83
= 225 17
imp 2955 83
all 2956
imp 2957 83
= 163 232
imp 2959 83
all 2960
imp 2961 83
imp 2962 83
imp 2958 2963
imp 2964 83
imp 2965 792
imp 2954 2966
spec 256 1 626
spec 255 121 2968
spec 2967 17 2969
= 2942 5
imp 2971 83
all 2972
imp 2973 83
= 7 2947
imp 2975 83
all 2976
imp 2977 83
imp 2978 83
imp 2974 2979
imp 2980 83
imp 667 2981
imp 674 2982
+ 224 481
= 1 2984
imp 2473 2985
= 25 588
imp 2987 83
all 2988
imp 2989 83
+ 605 5
= 1 2991
imp 2990 2992
imp 2993 83
imp 2986 2994
imp 2995 83
+ 642 1
= 2997 5
imp 2998 83
all 2999
imp 3000 83
* 589 589
= 7 3002
imp 3003 83
all 3004
imp 3005 83
imp 3006 83
imp 3001 3007
imp 3008 83
imp 2990 3009
imp 2996 3010
all 3011
spec 307 121 626
spec 3012 106 3013
spec 2983 1 3014
mp 346 3015 626
mp 338 3016 626
mp 2941 2970 3017
= 967 5
imp 3019 83
all 3020
imp 3021 83
= 7 972
imp 3023 83
all 3024
imp 3025 83
imp 3026 83
imp 3022 3027
imp 3028 83
imp 403 3029
imp 430 3030
imp 1248 2941
imp 1254 3032
all 3033
spec 307 17 626
spec 3034 5 3035
spec 3031 1 3036
mp 289 3037 626
mp 282 3038 626
mp 303 3018 3039
mp 347 2929 3040
intro 3041
mp 282 3042 1703
mp 351 626 3043
intro 3044
= 17 535
subst 1553 17 535 626 1555
= 535 535
= 663 1152
imp 3049 83
spec 3050 106 626
refl 535
law 3052
mp 3048 3051 3053
intro 3054
subst 1136 535 17 3047 3055
subst 1699 121 5 626 3056
mp 282 1790 3057
mp 1784 1785 3058
intro 3059
dne 3060
intro 3061
+ 339 17
= 3063 1434
+ 1 1152
= 1398 3065
= 106 1152
imp 3066 3067
= 2268 13
imp 3069 501
all 3070
spec 46 17 626
spec 3071 535 3072
spec 3068 339 3073
+ 595 106
= 3075 1
+ 106 2204
+ 595 1152
= 1 3078
= 3078 1
+ 595 1935
= 3081 1
+ 121 668
= 3083 122
+ 1 595
= 2259 3085
spec 15 339 626
spec 3086 121 3087
refl 2250
law 3089
subst 3084 340 2204 3088 3090
+ 595 122
+ 121 2259
= 3092 3093
+ 604 8
+ 5 2942
= 3095 3096
all 3097
spec 34 339 626
spec 3098 106 3099
spec 3094 121 3100
subst 3082 2250 3077 3091 3101
= 3078 2259
= 663 2899
spec 15 121 626
spec 3104 106 3105
refl 1434
law 3107
subst 3103 535 994 3106 3108
subst 3080 2248 3077 3102 3109
subst 3079 1434 3077 3110 3108
+ 325 595
+ 3112 121
= 3113 1
+ 121 2386
+ 325 122
+ 121 663
= 3116 3117
+ 481 8
+ 5 599
= 3119 3120
all 3121
spec 34 121 626
spec 3122 106 3123
spec 3118 339 3124
+ 595 121
+ 325 3126
= 3127 663
spec 3086 106 3087
refl 2220
law 3130
subst 3128 2219 2386 3129 3131
+ 3112 1
+ 325 2259
= 3133 3134
+ 481 5
+ 3136 1
= 3137 3119
all 3138
spec 23 121 626
spec 3139 339 3140
spec 3135 106 3141
subst 3114 2220 3115 3132 3142
subst 3114 3115 3077 3125 3143
= 669 2268
refl 341
law 3146
subst 3145 340 2204 3088 3147
subst 2906 2205 3077 3144 3148
subst 2906 3077 1434 3111 3149
subst 98 341 1434 3150 2923
subst 1808 1 1434 3151 1714
+ 464 106
= 3153 397
subst 522 121 5 626 2910
subst 3154 5 121 3155 1813
subst 3076 276 1434 3152 3156
mp 3064 3074 3157
mp 3046 3062 3158
intro 3159
spec 2967 5 2969
mp 2941 3161 3017
imp 396 303
imp 430 3163
imp 1241 319
imp 1254 3165
all 3166
spec 323 17 626
spec 3167 5 3168
spec 3164 1 3169
mp 289 3170 626
mp 275 3171 626
mp 319 3162 3172
mp 501 3160 3173
mp 351 626 3174
intro 3175
mp 1347 3045 3176
intro 3177
dne 3178
intro 3179
imp 1181 83
= 8 481
imp 3182 83
all 3183
imp 3184 83
imp 3181 3185
spec 216 121 626
spec 3186 106 3187
mp 2894 3188 626
mp 338 3180 3189
mp 351 626 3190
intro 3191
= 121 129
= 327 325
imp 3194 83
all 3195
imp 3196 83
spec 175 121 626
imp 1114 1181
imp 659 3199
spec 2480 106 2481
spec 3200 121 3201
mp 331 3202 626
subst 522 121 129 626 2910
= 129 129
= 122 127
imp 3206 83
spec 3207 5 626
refl 129
law 3209
mp 3205 3208 3210
intro 3211
subst 1114 129 121 3204 3212
mp 338 3203 3213
mp 3197 3198 3214
intro 3215
dne 3216
intro 3217
+ 290 129
= 332 3219
+ 1 127
= 2899 3221
= 325 127
imp 3222 3223
+ 1 481
= 3225 13
imp 3226 836
all 3227
spec 46 121 626
spec 3228 129 3229
spec 3224 290 3230
= 660 1
+ 339 127
= 1551 3233
subst 2196 106 17 626 2198
subst 1553 17 106 3235 1555
+ 340 17
= 3237 1
+ 5 1618
= 1 3233
= 3233 1
+ 5 106
+ 290 3242
+ 17 121
+ 339 3244
= 3245 1
+ 5 404
+ 17 340
= 3248 25
refl 3247
law 3250
subst 3249 404 1618 2242 3251
+ 339 25
+ 17 967
= 3253 3254
spec 2262 5 2263
spec 3255 106 3256
subst 3246 3247 3239 3252 3257
= 3233 967
spec 2269 5 2270
refl 3219
law 3261
subst 3259 129 3242 3260 3262
subst 3241 3243 3239 3258 3263
subst 3240 3219 3239 3264 3262
+ 1618 5
+ 2204 17
= 3267 1
+ 5 290
+ 106 3269
+ 121 25
+ 17 122
= 3271 3272
spec 2215 5 2216
spec 3273 290 3274
+ 106 1747
+ 121 3063
= 3277 122
spec 2223 5 2224
refl 3276
law 3280
subst 3278 1747 3269 3279 3281
spec 2231 5 2237
subst 3268 3276 3270 3282 3283
subst 3268 3270 3239 3275 3284
= 3237 42
refl 1318
law 3287
subst 3286 404 1618 2242 3288
subst 3238 3266 3239 3285 3289
subst 3238 3239 3219 3265 3290
subst 3234 106 17 3236 3291
subst 98 284 3219 3292 1359
mp 334 626 626
intro 3294
intro 3295
mp 345 626 3296
intro 3297
dne 3298
mp 331 3299 626
subst 1352 1 332 3300 1361
subst 3232 1 3219 3293 3301
mp 3220 3231 3302
mp 3193 3218 3303
intro 3304
= 2259 17
imp 3306 83
all 3307
imp 3308 83
= 163 2934
imp 3310 83
all 3311
imp 3312 83
imp 3313 83
imp 3309 3314
imp 3315 83
imp 2965 754
imp 3316 3317
spec 255 106 2968
spec 3318 17 3319
imp 659 2941
imp 674 3321
imp 2473 319
imp 2996 3323
all 3324
spec 323 121 626
spec 3325 106 3326
spec 3322 1 3327
mp 346 3328 626
mp 331 3329 626
mp 3029 3320 3330
mp 303 3331 3039
mp 502 3305 3332
intro 3333
mp 282 3334 1703
mp 351 626 3335
intro 3336
= 332 1634
= 2899 1398
imp 3339 993
spec 3228 17 3229
spec 3340 290 3341
= 3153 2219
refl 1634
law 3344
subst 3343 106 5 2200 3345
subst 98 276 1634 3346 1713
subst 3232 1 1634 3347 3301
mp 3338 3342 3348
mp 347 626 3349
mp 348 3350 626
intro 3351
intro 3352
spec 3318 5 3319
mp 3029 3354 3330
mp 319 3355 3172
mp 348 3353 3356
mp 351 626 3357
intro 3358
mp 1347 3337 3359
intro 3360
dne 3361
mp 351 626 3362
intro 3363
mp 2894 3192 3364
intro 3365
dne 3366
intro 3367
intro 3368
gen 3369
gen 3370
gen 3371
gen 3372
gen 3373
mp 358 2893 3374
intro 3375
subst 295 276 1 1714 2033
mp 312 626 3377
+ 218 2294
s 3379
+ 3380 1
= 3381 245
imp 3382 83
all 3383
imp 3384 83
s 397
+ 3386 1
= 3387 3380
imp 3388 83
all 3389
imp 3390 83
s 332
+ 3392 1
+ 290 2336
s 3394
= 3393 3395
imp 3396 83
all 3397
imp 3398 83
+ 3395 1
= 3400 5
imp 3401 83
all 3402
imp 3403 83
= 3393 5
imp 3405 83
all 3406
imp 3407 83
imp 3404 3408
imp 3399 3409
s 660
+ 3411 1
= 3412 17
imp 3413 83
all 3414
imp 3415 83
= 3412 5
imp 3417 83
all 3418
imp 3419 83
imp 102 3420
imp 3416 3421
all 3422
+ 224 2323
s 3424
s 276
spec 119 3426 626
spec 3423 3425 3427
spec 3410 232 3428
= 1721 3379
imp 3430 83
all 3431
imp 3432 83
= 3393 6
imp 3434 83
all 3435
imp 3436 83
imp 1734 3437
spec 169 276 626
spec 3438 3424 3439
= 107 2294
imp 3441 83
all 3442
imp 3443 83
= 219 218
imp 3445 83
all 3446
imp 3447 83
= 291 290
imp 3449 83
all 3450
imp 3451 83
= 1730 1747
imp 3453 83
all 3454
imp 3455 83
imp 992 3456
imp 3452 3457
= 967 339
imp 3459 83
all 3460
imp 3461 83
+ 3063 1
= 3463 1476
imp 3464 83
all 3465
imp 3466 83
imp 102 3467
imp 3462 3468
all 3469
= 2259 106
imp 3471 83
all 3472
imp 3473 83
+ 595 17
+ 3475 1
= 3476 129
imp 3477 83
all 3478
imp 3479 83
imp 102 3480
imp 3474 3481
all 3482
all 3483
spec 138 224 626
spec 3484 224 3485
spec 3470 17 3486
spec 3458 2323 3487
spec 86 224 626
mp 3448 3488 3489
= 25 2294
imp 3491 83
all 3492
imp 3493 83
imp 115 992
imp 126 3495
spec 2072 5 2073
spec 3496 2323 3497
= 107 230
imp 3499 83
all 3500
imp 3501 83
= 122 391
imp 3503 83
all 3504
imp 3505 83
imp 1351 992
imp 3506 3507
spec 2072 162 2073
spec 3508 5 3509
spec 96 17 626
mp 3502 3510 3511
mp 275 3512 626
mp 111 3498 3513
spec 3492 5 626
mp 2754 3515 2760
intro 3516
mp 3494 3514 3517
mp 3444 3490 3518
mp 3433 3440 3519
mp 3391 3429 3520
= 2493 245
imp 3522 83
all 3523
imp 3524 83
= 3400 296
imp 3526 83
all 3527
imp 3528 83
imp 2502 3404
imp 3529 3530
+ 121 121
+ 339 3532
s 3533
+ 3534 1
= 3535 17
imp 3536 83
all 3537
imp 3538 83
= 3535 5
imp 3540 83
all 3541
imp 3542 83
imp 102 3543
imp 3539 3544
all 3545
spec 119 3425 626
spec 3546 232 3547
spec 3531 232 3548
= 3425 232
= 3380 1
imp 3551 3404
spec 104 3425 626
spec 3552 232 3553
= 1 245
subst 3555 232 2521 2735 2732
= 3380 179
= 3379 1
+ 5 468
+ 17 283
= 3560 25
spec 2409 5 2410
refl 3559
law 3563
subst 3561 468 2519 3562 3564
+ 218 25
= 3566 2558
+ 290 8
+ 5 291
= 3568 3569
all 3570
spec 34 224 626
spec 3571 5 3572
spec 3567 5 3573
subst 3558 3559 2520 3565 3574
refl 3425
law 3576
subst 3557 3424 2520 3575 3577
subst 3551 2574 2524 2591 3578
subst 3551 2524 2521 2573 3579
subst 3551 2521 232 3556 3580
mp 3550 3554 3581
mp 3385 3549 3582
= 2498 296
imp 3584 83
all 3585
imp 3586 83
imp 2502 2502
imp 3587 3588
+ 972 1
= 3590 17
imp 3591 83
all 3592
imp 3593 83
= 3590 5
imp 3595 83
all 3596
imp 3597 83
imp 102 3598
imp 3594 3599
all 3600
spec 119 232 626
spec 3601 232 3602
spec 3589 232 3603
spec 86 232 626
mp 3525 3604 3605
= 232 232
spec 2516 232 2517
mp 3607 3608 2732
mp 3525 3606 3609
mp 3525 3583 3610
mp 3385 3521 3611
subst 300 276 1 1714 3612
mp 316 3378 3613
intro 3614
intro 3615
intro 3616
gen 3617
gen 3618
gen 3619
mp 324 3376 3620
intro 3621
= 291 404
imp 3623 83
all 3624
imp 3625 83
= 967 340
imp 3627 83
all 3628
imp 3629 83
imp 2063 3022
imp 3630 3631
imp 102 2933
imp 3309 3633
all 3634
spec 119 218 626
spec 3635 283 3636
spec 3632 284 3637
= 283 283
spec 3624 17 626
mp 3639 3640 2080
intro 3641
mp 3626 3638 3642
mp 2051 3643 2088
subst 3022 284 1 1362 3644
mp 295 626 3645
s 405
+ 3647 1
= 3648 3395
imp 3649 83
all 3650
imp 3651 83
s 341
+ 3653 1
= 3654 3534
imp 3655 83
all 3656
imp 3657 83
= 3654 5
imp 3659 83
all 3660
imp 3661 83
imp 3543 3662
imp 3658 3663
s 669
+ 3665 1
= 3666 17
imp 3667 83
all 3668
imp 3669 83
= 3666 5
imp 3671 83
all 3672
imp 3673 83
imp 102 3674
imp 3670 3675
all 3676
s 284
spec 119 3678 626
spec 3677 3380 3679
spec 3664 245 3680
+ 405 1
= 3682 3394
imp 3683 83
all 3684
imp 3685 83
+ 341 1
= 3687 5
imp 3688 83
all 3689
imp 3690 83
= 3654 6
imp 3692 83
all 3693
imp 3694 83
imp 3691 3695
spec 169 284 626
spec 3696 3379 3697
= 3682 405
imp 3699 83
all 3700
imp 3701 83
= 3687 341
imp 3703 83
all 3704
imp 3705 83
imp 3691 3691
imp 3706 3707
+ 669 1
= 3709 17
imp 3710 83
all 3711
imp 3712 83
= 3709 5
imp 3714 83
all 3715
imp 3716 83
imp 102 3717
imp 3713 3718
all 3719
spec 119 284 626
spec 3720 284 3721
spec 3708 3379 3722
imp 1616 3691
spec 104 284 626
spec 3724 284 3725
mp 2085 3726 1659
mp 3702 3723 3727
+ 404 106
+ 3729 1
= 3730 3394
imp 3731 83
all 3732
imp 3733 83
= 3682 3729
imp 3735 83
all 3736
imp 3737 83
+ 340 121
= 3687 3739
imp 3740 83
all 3741
imp 3742 83
+ 3739 1
= 3744 5
imp 3745 83
all 3746
imp 3747 83
imp 3748 3691
imp 3743 3749
+ 283 17
spec 3720 3751 3721
spec 3750 3379 3752
= 2047 404
imp 3754 83
all 3755
imp 3756 83
= 1206 340
imp 3758 83
all 3759
imp 3760 83
= 3687 1249
imp 3762 83
all 3763
imp 3764 83
imp 115 3765
imp 3761 3766
+ 668 1
= 3768 668
imp 3769 83
all 3770
imp 3771 83
+ 2907 1
= 3773 1127
imp 3774 83
all 3775
imp 3776 83
imp 102 3777
imp 3772 3778
all 3779
+ 605 1
= 3781 106
imp 3782 83
all 3783
imp 3784 83
+ 860 1
= 3786 129
imp 3787 83
all 3788
imp 3789 83
imp 102 3790
imp 3785 3791
all 3792
all 3793
spec 138 283 626
spec 3794 283 3795
spec 3780 5 3796
spec 3767 17 3797
spec 86 283 626
mp 3757 3798 3799
mp 282 3800 626
mp 3738 3753 3801
= 3751 3379
= 3729 1
imp 3804 3748
spec 104 3751 626
spec 3805 3379 3806
= 1 3394
= 3394 1
+ 106 404
= 3810 107
refl 3560
law 3812
subst 3811 283 1614 1657 3813
+ 290 107
= 3815 1645
spec 1678 17 1679
spec 3816 17 3817
subst 3809 3560 2525 3814 3818
refl 3379
law 3820
subst 3808 3379 2525 3819 3821
+ 1614 17
+ 1618 106
= 3824 1
spec 1646 17 1652
subst 3825 3560 2525 3814 3826
= 3729 1398
refl 3751
law 3829
subst 3828 283 1614 1657 3830
subst 3804 3823 2525 3827 3831
subst 3804 2525 3379 3822 3832
mp 3803 3807 3833
mp 3734 3802 3834
mp 3686 3728 3835
mp 3686 3698 3836
mp 3652 3681 3837
= 3535 972
imp 3839 83
all 3840
imp 3841 83
imp 3598 3543
imp 3842 3843
+ 325 325
+ 595 3845
s 3846
+ 3847 1
= 3848 17
imp 3849 83
all 3850
imp 3851 83
= 3848 5
imp 3853 83
all 3854
imp 3855 83
imp 102 3856
imp 3852 3857
all 3858
spec 119 3380 626
spec 3859 245 3860
spec 3844 245 3861
= 3380 245
= 3395 1
imp 3864 3543
spec 104 3380 626
spec 3865 245 3866
+ 51 2525
= 1 296
= 296 1
* 1363 1363
= 3871 1
+ 1388 1614
+ 51 107
= 1364 3874
spec 2612 17 2613
spec 3875 1614 3876
* 51 1363
* 106 1363
+ 3878 3879
= 3880 1
+ 1363 3879
= 3882 1364
= 3879 1
* 106 51
+ 3885 290
= 3886 1637
spec 53 17 626
refl 2630
law 3889
subst 3887 2629 17 3888 3890
* 106 1467
+ 3885 2640
= 3892 3893
* 121 8
* 121 5
* 121 1
+ 3896 3897
= 3895 3898
all 3899
spec 74 17 626
spec 3900 51 3901
spec 3894 17 3902
subst 3884 2630 1614 3891 3903
refl 2624
law 3905
subst 3883 2620 1614 3904 3906
+ 1 3879
= 3880 3908
= 3878 1
* 51 106
+ 2654 3911
= 3912 1
+ 51 3911
= 3914 1467
spec 56 17 626
refl 2661
law 3917
subst 3915 2657 17 3916 3918
+ 1 3911
= 3912 3920
refl 2658
law 3922
subst 3921 2654 51 2669 3923
subst 3913 2661 1388 3919 3924
spec 2676 17 2682
subst 3910 2658 1388 3925 3926
refl 2621
law 3928
subst 3909 2619 1388 3927 3929
subst 3881 2624 3873 3907 3930
* 1363 1
+ 55 2640
= 3932 3933
spec 2695 17 2696
spec 3934 1388 3935
subst 3872 2621 3873 3931 3936
subst 3872 3873 3868 3877 3937
* 1363 230
= 3939 3932
refl 2702
law 3941
subst 3940 162 1388 1421 3942
* 1 230
= 296 3944
refl 245
law 3946
subst 3945 162 1388 1421 3947
subst 3870 2702 2605 3943 3948
subst 3870 2605 3868 3938 3949
subst 3869 245 3868 3950 3947
+ 106 1618
+ 3952 51
= 3953 1
+ 51 1614
+ 17 3955
+ 106 1467
= 3957 3874
spec 1629 51 1630
spec 3958 1614 3959
+ 1618 51
+ 106 3961
= 3962 107
= 3961 1
+ 51 218
+ 17 3965
spec 3958 218 3959
+ 290 51
+ 106 3968
= 3969 107
spec 1638 51 1639
refl 2551
law 3972
subst 3970 2550 3965 3971 3973
spec 1646 51 1652
subst 3964 2551 3966 3974 3975
subst 3964 3966 3955 3967 3976
refl 2542
law 3978
subst 3963 2541 3955 3977 3979
+ 3952 1
+ 106 1644
= 3981 3982
spec 1650 1614 1651
spec 3983 51 3984
subst 3954 2542 3956 3980 3985
subst 3954 3956 3868 3960 3986
s 2525
= 1 3953
+ 3952 0
s 3990
= 3991 179
add0 2525
law 3993
refl 2579
law 3995
subst 3992 2578 2525 3994 3996
addS 2525 0
law 3998
subst 3954 2579 3988 3997 3999
refl 2526
law 4001
subst 3989 2526 3988 4000 4002
= 3395 179
refl 3380
law 4005
subst 4004 3379 2525 3819 4006
subst 3864 3988 2526 4003 4007
subst 3864 2526 3868 3987 4008
subst 3864 3868 245 3951 4009
mp 3863 3867 4010
mp 3529 3862 4011
= 3590 972
imp 4013 83
all 4014
imp 4015 83
imp 3598 3598
imp 4016 4017
+ 2934 1
= 4019 17
imp 4020 83
all 4021
imp 4022 83
= 4019 5
imp 4024 83
all 4025
imp 4026 83
imp 102 4027
imp 4023 4028
all 4029
spec 119 245 626
spec 4030 245 4031
spec 4018 245 4032
spec 86 245 626
mp 3587 4033 4034
= 245 245
imp 3870 3598
spec 104 245 626
spec 4037 245 4038
mp 4036 4039 3947
mp 3587 4035 4040
mp 3587 4012 4041
mp 3529 3838 4042
subst 3026 284 1 1362 4043
mp 300 3646 4044
intro 4045
intro 4046
intro 4047
gen 4048
gen 4049
gen 4050
mp 308 3622 4051
intro 4052
spec 205 1 626
spec 204 0 4054
mp 269 4055 626
spec 91 1 626
mp 91 4056 4057
intro 4058
gen 4059
mp 271 4053 4060
intro 4061
+ 2627 1
= 4063 224
imp 4064 83
all 4065
imp 4066 83
= 8 2627
imp 4068 83
all 4069
imp 4070 83
= 25 2629
imp 4072 83
all 4073
imp 4074 83
+ 2629 1
= 4076 5
imp 4077 83
all 4078
imp 4079 83
imp 4080 102
imp 4075 4081
spec 118 52 2348
spec 4082 464 4083
= 1 52
spec 104 1 626
spec 103 52 4086
= 1 2627
spec 53 1 626
refl 52
law 4090
subst 4088 52 1 4089 4091
mp 4085 4087 4092
mp 4071 4084 4093
= 225 224
imp 4095 83
all 4096
imp 4097 83
= 4076 218
imp 4099 83
all 4100
imp 4101 83
imp 312 4080
imp 4102 4103
+ 3885 1
= 4105 17
imp 4106 83
all 4107
imp 4108 83
= 4105 5
imp 4110 83
all 4111
imp 4112 83
imp 102 4113
imp 4109 4114
all 4115
spec 119 52 626
spec 4116 464 4117
spec 4104 464 4118
= 25 17
imp 4120 83
all 4121
imp 4122 83
= 4076 69
imp 4124 83
all 4125
imp 4126 83
imp 1523 4127
imp 4123 4128
* 106 17
+ 4130 1
= 4131 142
imp 4132 83
all 4133
imp 4134 83
imp 102 4135
imp 1742 4136
all 4137
spec 151 1 626
spec 150 1 4139
spec 4138 51 4140
spec 4129 1 4141
spec 86 1 626
mp 86 4142 4143
spec 1545 1 1546
mp 91 4145 4057
subst 177 0 1 626 1592
mp 177 626 4147
intro 4148
mp 1543 4146 4149
mp 1523 4144 4150
mp 4067 4119 4151
= 464 464
= 224 1
imp 4154 312
spec 104 464 626
spec 4155 464 4156
refl 464
law 4158
mp 4153 4157 4159
mp 4098 4152 4160
mp 4067 4094 4161
mp 264 626 4162
intro 4163
= 1 464
spec 103 464 4086
subst 1352 1 0 626 1361
= 1 1557
refl 1557
law 4169
subst 4168 1557 0 1577 4170
subst 4165 0 1 4167 4171
mp 4165 4166 4172
mp 264 626 4173
intro 4174
mp 178 4164 4175
intro 4176
dne 4177
gen 4178
mp 265 4062 4179
intro 4180
+ 1397 1
= 4182 2705
imp 4183 83
all 4184
imp 4185 83
= 1648 18
imp 4187 83
all 4188
imp 4189 83
imp 4190 2023
all 4191
spec 160 5 626
spec 4192 1 4193
spec 158 51 4194
= 163 2705
imp 4196 83
all 4197
imp 4198 83
= 4182 162
imp 4200 83
all 4201
imp 4202 83
+ 1402 1
= 4204 230
imp 4205 83
all 4206
imp 4207 83
= 4204 5
imp 4209 83
all 4210
imp 4211 83
imp 458 4212
imp 4208 4213
+ 1 51
+ 121 51
+ 4216 1
= 4217 17
imp 4218 83
all 4219
imp 4220 83
= 4217 5
imp 4222 83
all 4223
imp 4224 83
imp 102 4225
imp 4221 4226
all 4227
spec 119 2705 626
spec 4228 6 4229
spec 4214 4215 4230
= 2705 6
imp 2710 4212
spec 104 2705 626
spec 4233 6 4234
= 1 162
refl 6
law 4237
subst 4236 6 2603 2725 4238
subst 2710 2603 6 4239 2708
mp 4232 4235 4240
mp 4203 4231 4241
= 7 2705
imp 4243 83
all 4244
imp 4245 83
= 231 162
imp 4247 83
all 4248
imp 4249 83
imp 198 458
imp 4250 4251
imp 102 1351
imp 1310 4253
all 4254
spec 119 6 626
spec 4255 179 4256
spec 4252 4215 4257
mp 167 4258 626
= 179 4215
= 6 1
imp 4261 198
spec 104 179 626
spec 4262 4215 4263
= 1 2705
spec 15 1 626
spec 14 51 4266
refl 4215
law 4268
subst 4265 4215 1467 4267 4269
= 2705 1
s 1572
= 2712 179
add0 1
law 4274
refl 4272
law 4276
subst 4273 1572 1 4275 4277
addS 1 0
law 4279
subst 4271 4272 179 4278 4280
subst 4265 4215 179 4281 4269
subst 4261 4215 1467 4267 4282
subst 4261 1467 4215 4270 4283
mp 4260 4264 4284
mp 4246 4259 4285
mp 4199 4242 4286
mp 4186 4195 4287
intro 4288
gen 4289
gen 4290
mp 260 4181 4291
intro 4292
= 8 106
imp 4294 83
all 4295
imp 4296 83
imp 4297 2116
imp 115 4298
spec 205 5 626
spec 4299 1 4300
= 291 121
imp 4302 83
all 4303
imp 4304 83
imp 370 83
all 4306
imp 4307 83
= 392 232
imp 4309 83
all 4310
imp 4311 83
imp 4312 83
imp 4308 4313
imp 4314 83
imp 4315 115
imp 4305 4316
= 225 325
imp 4318 83
all 4319
imp 4320 83
= 327 232
imp 4322 83
all 4323
imp 4324 83
imp 4325 83
imp 4321 4326
imp 4327 83
imp 4328 102
imp 362 4329
all 4330
spec 243 17 626
spec 4331 5 4332
spec 4317 1 4333
mp 223 626 626
intro 4335
intro 4336
mp 251 626 4337
intro 4338
dne 4339
mp 223 4334 4340
mp 239 4341 626
mp 102 4301 4342
= 219 121
imp 4344 83
all 4345
imp 4346 83
imp 4315 102
imp 4347 4348
spec 4331 1 4332
spec 4349 5 4350
mp 229 626 626
intro 4352
intro 4353
mp 238 626 4354
intro 4355
dne 4356
mp 229 4351 4357
mp 252 4358 626
mp 190 4343 4359
intro 4360
intro 4361
gen 4362
gen 4363
gen 4364
mp 257 4293 4365
intro 4366
+ 232 1
= 4368 106
imp 4369 83
all 4370
imp 4371 83
= 392 245
imp 4373 83
all 4374
imp 4375 83
= 2493 5
imp 4377 83
all 4378
imp 4379 83
imp 4380 1351
imp 4376 4381
* 179 179
spec 1387 4383 1389
spec 4382 17 4384
mp 236 626 626
intro 4386
intro 4387
mp 238 626 4388
intro 4389
dne 4390
mp 236 4385 4391
= 4368 218
imp 4393 83
all 4394
imp 4395 83
= 2493 290
imp 4397 83
all 4398
imp 4399 83
imp 295 4380
imp 4400 4401
= 2498 17
imp 4403 83
all 4404
imp 4405 83
imp 102 2502
imp 4406 4407
all 4408
spec 119 4383 626
spec 4409 224 4410
spec 4402 17 4411
= 2493 142
imp 4413 83
all 4414
imp 4415 83
imp 198 4416
imp 500 4417
= 231 121
imp 4419 83
all 4420
imp 4421 83
* 230 17
+ 4423 1
= 4424 3896
imp 4425 83
all 4426
imp 4427 83
imp 102 4428
imp 4422 4429
all 4430
* 391 17
+ 4432 1
= 4433 142
imp 4434 83
all 4435
imp 4436 83
imp 102 4437
imp 396 4438
all 4439
all 4440
spec 151 179 626
spec 4441 5 4442
spec 4431 179 4443
spec 4418 5 4444
mp 210 4445 626
mp 210 4446 626
mp 4396 4412 4447
mp 223 4448 626
mp 4372 4392 4449
mp 1784 1785 4450
intro 4451
mp 2171 2788 4452
intro 4453
intro 4454
gen 4455
gen 4456
gen 4457
mp 244 4367 4458
intro 4459
imp 190 83
spec 212 1 626
spec 211 5 4462
mp 4461 4463 626
mp 198 626 4464
intro 4465
dne 4466
intro 4467
gen 4468
gen 4469
mp 217 4460 4470
intro 4471
imp 1352 83
spec 201 1 626
spec 200 5 4474
imp 115 83
imp 4476 4297
spec 192 5 626
spec 4477 1 4478
mp 186 4479 626
mp 190 4475 4480
imp 2116 115
spec 104 5 626
spec 4482 1 4483
subst 1352 1 5 626 1361
mp 98 4484 4485
mp 102 626 4486
intro 4487
mp 4473 4481 4488
intro 4489
gen 4490
gen 4491
mp 213 4472 4492
intro 4493
= 163 17
imp 4495 83
all 4496
imp 4497 83
spec 175 5 626
imp 102 458
imp 275 4500
spec 4255 1 4256
spec 4501 5 4502
imp 2116 83
imp 4504 458
imp 115 4505
spec 201 5 626
spec 4506 1 4507
mp 102 4508 626
mp 194 4509 626
mp 198 4503 4510
mp 190 4511 626
mp 4498 4499 4512
intro 4513
dne 4514
intro 4515
intro 4516
gen 4517
gen 4518
mp 206 4494 4519
intro 4520
spec 184 1 626
mp 178 4522 626
spec 394 1 626
+ 391 5
= 4525 1
= 1 127
subst 4527 129 17 626 3210
subst 1553 17 129 4528 1555
= 4525 122
subst 1561 5 179 626 1565
+ 51 1398
+ 106 179
+ 121 6
= 1 4534
= 4534 1
+ 121 2603
= 4537 1
+ 51 1647
= 4539 1467
spec 2269 1 2270
refl 3874
law 4542
subst 4540 107 1398 4541 4543
+ 121 1467
+ 51 122
= 4545 4546
spec 2215 51 2216
spec 4547 1 4548
subst 4538 3874 4532 4544 4549
= 4534 122
refl 4533
law 4552
subst 4551 179 1467 4283 4553
subst 4536 3957 4532 4550 4554
subst 4535 4533 4532 4555 4553
+ 1373 5
= 4557 1
= 1378 4546
spec 2612 106 2613
spec 4559 1 4560
subst 4558 3874 4532 4544 4561
= 4525 13
= 391 1
spec 2269 51 2270
= 1 4216
= 4216 1
+ 121 0
s 4568
= 4569 179
add0 106
law 4571
refl 1408
law 4573
subst 4570 1407 106 4572 4574
addS 106 0
law 4576
subst 4567 1408 230 4575 4577
refl 1402
law 4579
subst 4566 1402 230 4578 4580
subst 4564 1402 1363 4565 4581
refl 231
law 4583
subst 4563 230 1363 4582 4584
subst 4526 1364 4532 4562 4585
subst 4526 4532 4533 4556 4586
subst 4530 179 5 4531 4587
subst 4526 129 17 4529 4588
mp 272 4524 4589
intro 4590
mp 396 626 4591
intro 4592
gen 4593
mp 182 4523 4594
intro 4595
dne 4596
mp 275 626 4597
intro 4598
= 106 107
= 1 1407
refl 1405
law 4602
subst 4601 1405 17 1411 4603
subst 4600 0 1 4167 4604
subst 371 25 5 626 4605
mp 37 626 4606
intro 4607
dne 4608
mp 275 626 4609
intro 4610
mp 178 4599 4611
intro 4612
dne 4613
mp 275 626 4614
intro 4615
gen 4616
mp 101 626 4617
intro 4618
dne 4619
intro 4620
intro 4621
gen 4622
gen 4623
mp 202 4521 4624
intro 4625
= 8 162
imp 4627 83
all 4628
imp 4629 83
imp 214 4630
all 4631
imp 192 4632
all 4633
imp 91 83
imp 4635 269
all 4636
ind 192
mp 91 626 4057
intro 4639
dne 4640
intro 4641
gen 4642
mp 4637 4638 4643
= 25 230
imp 4645 83
all 4646
imp 4647 83
= 8 391
imp 4649 83
all 4650
imp 4651 83
spec 169 1 626
spec 168 17 4653
imp 992 83
imp 4655 1699
spec 4656 1 626
= 392 6
imp 4658 83
all 4659
imp 4660 83
imp 992 4661
spec 169 17 626
spec 4662 1 4663
mp 115 4664 626
subst 1351 179 5 4531 4665
mp 275 626 4666
intro 4667
mp 4476 4657 4668
mp 4297 4654 4669
subst 4652 179 5 4531 4670
mp 4648 626 4671
intro 4672
gen 4673
mp 182 4523 4674
intro 4675
dne 4676
mp 4630 626 4677
intro 4678
= 8 230
imp 4680 83
all 4681
imp 4682 83
spec 91 6 626
subst 4683 0 1 4167 4684
mp 4630 626 4685
intro 4686
mp 178 4679 4687
intro 4688
dne 4689
intro 4690
gen 4691
intro 4692
gen 4693
mp 4634 4644 4694
mp 193 4626 4695
intro 4696
= 179 0
imp 4698 83
= 6 179
imp 4700 83
all 4701
imp 4702 83
imp 4699 4703
imp 184 4704
all 4705
= 0 0
imp 4707 83
= 0 179
imp 4709 83
all 4710
imp 4711 83
imp 4708 4712
ind 184
mp 4707 626 1592
intro 4715
dne 4716
intro 4717
mp 4713 4714 4718
= 179 179
spec 4701 1 626
refl 179
law 4722
mp 4720 4721 4723
intro 4724
intro 4725
intro 4726
gen 4727
mp 4706 4719 4728
mp 185 4697 4729
intro 4730
nz 1
law 4732
+ 5 179
= 4734 2711
+ 1 6
= 4736 1572
= 6 0
imp 4737 4738
+ 1 162
= 4740 13
= 162 5
imp 4741 4742
all 4743
spec 46 179 626
spec 4744 0 4745
spec 4739 5 4746
+ 17 6
= 4748 1
+ 162 5
= 4750 1
= 1 1405
refl 2711
law 4753
subst 4752 2711 5 2715 4754
subst 4751 5 2711 4755 626
+ 51 13
= 1 4750
+ 1388 5
= 4759 1
+ 51 18
= 4761 1467
spec 2706 1 2707
refl 2610
law 4764
subst 4762 8 13 4763 4765
spec 2608 1 2614
subst 4760 2610 4757 4766 4767
= 4750 13
refl 7
law 4770
subst 4769 6 2603 2725 4771
subst 4751 2609 4757 4768 4772
subst 4758 7 4757 4773 4771
+ 5 1467
+ 17 2603
= 4776 1
spec 2532 1 2537
subst 4777 2610 4757 4766 4778
= 4748 25
refl 4734
law 4781
subst 4780 179 1467 4283 4782
subst 4749 4775 4757 4779 4783
subst 4749 4757 7 4774 4784
subst 4749 7 2711 4756 4785
mp 4735 4747 4786
mp 4698 4733 4787
mp 83 626 4788
intro 4789
gen 4790
mp 173 626 4791
intro 4792
dne 4793
intro 4794
gen 4795
mp 176 4731 4796
intro 4797
spec 4248 1 626
+ 230 5
= 4800 179
= 1 129
refl 25
law 4803
subst 4802 25 5 626 4804
subst 1561 5 25 4805 1565
= 4800 1
+ 51 42
s 25
s 129
= 1 4810
= 4810 1
+ 42 51
+ 3242 51
= 4814 1
+ 1 1388
= 4775 2610
spec 34 1 626
spec 33 51 4818
spec 4817 17 4819
+ 1 1397
+ 5 1402
= 4822 8
refl 4821
law 4824
subst 4823 1397 1388 1401 4825
+ 3242 1
= 4827 2533
spec 23 1 626
spec 22 17 4829
spec 4828 51 4830
subst 4815 4821 4816 4826 4831
subst 4815 4816 4808 4820 4832
s 42
= 1 4814
+ 42 0
s 4836
+ 3242 0
s 4838
= 4839 179
add0 42
law 4841
refl 4837
law 4843
subst 4840 4836 42 4842 4844
addS 42 0
law 4846
subst 4815 4837 4834 4845 4847
refl 4813
law 4849
subst 4835 4813 4834 4848 4850
= 4810 179
spec 1399 1 1400
refl 4809
law 4854
subst 4852 25 42 4853 4855
subst 4812 4834 4813 4851 4856
subst 4812 4813 4808 4833 4857
subst 4811 4809 4808 4858 4855
+ 1363 5
= 4860 1
+ 51 129
= 4862 1467
refl 2531
law 4864
subst 4863 25 42 4853 4865
spec 3875 1 3876
subst 4861 2531 4808 4866 4867
= 4800 13
refl 163
law 4870
subst 4869 162 1388 1421 4871
subst 4807 1487 4808 4868 4872
subst 4807 4808 4809 4859 4873
subst 4801 25 5 4806 4874
mp 164 4799 4875
intro 4876
mp 4250 626 4877
intro 4878
gen 4879
mp 101 626 4880
intro 4881
dne 4882
intro 4883
gen 4884
gen 4885
mp 170 4798 4886
intro 4887
spec 124 1 626
+ 107 5
= 4890 18
= 1648 107
= 1647 106
imp 4892 4893
= 1276 8
= 1275 5
imp 4895 4896
all 4897
spec 40 107 626
spec 4898 17 4899
spec 4894 5 4900
+ 1647 17
= 4902 1
+ 1 3242
+ 127 5
= 1 4905
= 4905 1
+ 3244 5
= 4908 1
+ 5 1398
spec 2535 1 2536
spec 32 106 4911
+ 17 1647
= 4913 25
refl 2533
law 4915
subst 4914 107 1398 4541 4916
+ 3244 1
= 4918 3272
spec 1884 106 1885
spec 4919 1 4920
subst 4909 2533 4910 4917 4921
subst 4909 4910 4904 4912 4922
= 4905 13
refl 153
law 4925
subst 4924 129 3242 3260 4926
subst 4907 4827 4904 4923 4927
subst 4906 153 4904 4928 4926
+ 1398 5
+ 796 17
= 4931 1
+ 1 129
+ 5 127
= 4934 8
refl 4933
law 4936
subst 4935 129 3242 3260 4937
+ 796 1
= 4939 1627
spec 22 106 4829
spec 4940 5 4941
subst 4932 4933 4904 4938 4942
= 4902 42
refl 4890
law 4945
subst 4944 107 1398 4541 4946
subst 4903 4930 4904 4943 4947
subst 4903 4904 153 4929 4948
subst 4903 153 18 626 4949
mp 4891 4901 4950
mp 108 4889 4951
intro 4952
mp 126 626 4953
intro 4954
gen 4955
mp 156 626 4956
intro 4957
dne 4958
intro 4959
gen 4960
gen 4961
gen 4962
mp 161 4888 4963
intro 4964
* 325 106
+ 4966 1
= 4967 140
imp 4968 83
all 4969
imp 4970 83
* 481 121
+ 4972 1
= 4973 4966
imp 4974 83
all 4975
imp 4976 83
* 5 106
+ 4978 3897
+ 4966 4979
= 4980 140
spec 4975 4979 626
* 17 121
+ 4983 64
+ 4972 4984
* 1 106
= 4985 4986
= 1 1159
refl 2232
law 4989
subst 4988 2232 121 626 4990
subst 522 121 2232 4991 2910
* 1159 5
+ 4983 4993
+ 4972 4994
* 1159 1
= 4995 4996
= 1 1647
refl 107
law 4999
subst 4998 107 17 626 5000
subst 1553 17 107 5001 1555
= 4995 1
* 1 325
* 106 325
+ 4978 5005
+ 5004 5006
+ 64 5007
* 2232 107
* 1159 1647
= 1 5010
= 5010 1
* 1013 1398
+ 17 481
* 5014 796
= 5015 1
+ 64 4978
+ 5004 5005
+ 5017 5018
* 5 17
+ 5020 4983
* 5 481
* 121 481
+ 5022 5023
+ 5021 5024
= 5025 1
+ 4978 5018
+ 64 5027
+ 4983 5024
+ 5020 5029
+ 5020 1
= 5030 5031
+ 5022 1
+ 4983 5033
+ 4983 1
+ 5022 5035
= 5034 5036
+ 5005 8
+ 5005 1
+ 5 5039
= 5038 5040
all 5041
spec 34 4978 626
spec 5042 5004 5043
spec 5037 5005 5044
refl 5028
law 5046
subst 5032 5027 5007 5045 5047
+ 5021 1
+ 5020 5035
= 5049 5050
* 17 106
+ 5052 5
+ 5053 1
+ 5052 8
= 5054 5055
all 5056
spec 23 64 626
spec 5057 4978 5058
spec 5051 5018 5059
subst 5026 5028 5008 5048 5060
* 5 1398
* 325 1398
+ 5062 5063
* 17 796
* 481 796
+ 5065 5066
= 5067 1
+ 5017 5063
+ 5021 5066
= 5070 5049
= 5066 1
* 325 1
+ 5073 4966
* 481 5
+ 5075 4972
= 5076 1
+ 5004 4966
+ 5022 4972
= 5079 5033
* 481 1
* 1 481
= 5081 5082
spec 66 325 626
spec 5083 106 5084
refl 5078
law 5086
subst 5080 4966 5005 5085 5087
+ 1 4972
= 5076 5089
spec 5083 1 5084
refl 5074
law 5092
subst 5090 5073 5004 5091 5093
subst 5077 5078 5018 5088 5094
* 481 8
+ 5075 5081
= 5096 5097
* 588 8
* 588 5
* 588 1
+ 5100 5101
= 5099 5102
all 5103
spec 74 325 626
spec 5104 1 5105
spec 5098 106 5106
subst 5072 5074 5018 5095 5107
refl 5069
law 5109
subst 5071 5063 5018 5108 5110
+ 1 5066
= 5067 5112
= 5065 1
+ 59 4978
+ 69 4983
+ 1 4983
= 5116 5117
* 1 17
= 70 5119
spec 66 5 626
spec 5120 1 5121
refl 5115
law 5123
subst 5118 59 64 5122 5124
spec 2643 1 2644
spec 72 106 5126
subst 5114 5115 5017 5125 5127
refl 5064
law 5129
subst 5113 5062 5017 5128 5130
subst 5068 5069 5019 5111 5131
* 5014 1
+ 70 5081
= 5133 5134
* 129 1
+ 2640 59
= 5136 5137
all 5138
spec 80 5 626
spec 5139 325 5140
spec 5135 1398 5141
subst 5016 5064 5019 5132 5142
subst 5016 5019 5008 5061 5143
* 1013 107
* 5014 1647
= 5146 5133
refl 5145
law 5148
subst 5147 107 1398 4541 5149
* 1 1647
= 5010 5151
= 599 3225
spec 15 325 626
spec 5153 5 5154
refl 5009
law 5156
subst 5152 2232 1013 5155 5157
subst 5012 5145 5013 5150 5158
subst 5012 5013 5008 5144 5159
subst 5011 5009 5008 5160 5157
+ 5004 4978
+ 64 5162
+ 5005 5163
+ 5022 4983
+ 5020 5165
+ 5023 5166
= 5167 1
+ 5005 5162
+ 64 5169
+ 5023 5165
+ 5020 5171
= 5172 5031
= 5171 1
+ 5005 4978
+ 5004 5175
+ 5023 4983
+ 5022 5177
= 5178 5033
+ 5023 1
+ 1 5023
= 5180 5181
spec 15 5005 626
spec 5182 4978 5183
refl 5176
law 5185
subst 5179 5175 5006 5184 5186
+ 5023 5033
+ 5022 5180
= 5188 5189
* 325 588
+ 5191 8
+ 5191 1
+ 5 5193
= 5192 5194
all 5195
spec 34 5005 626
spec 5196 5004 5197
spec 5190 4978 5198
subst 5174 5176 5007 5187 5199
refl 5170
law 5201
subst 5173 5169 5007 5200 5202
+ 5023 5031
+ 5020 5180
= 5204 5205
spec 5196 64 5197
spec 5206 5162 5207
subst 5168 5170 5008 5203 5208
* 2232 1
+ 4978 5210
+ 5005 5211
+ 5023 4994
= 5213 5180
= 4994 1
+ 64 5004
+ 4978 5216
+ 5020 5022
+ 4983 5218
= 5219 1
+ 4978 5004
+ 64 5221
+ 4983 5022
+ 5020 5223
= 5224 5031
= 5035 5117
spec 15 4978 626
spec 5226 5004 5227
refl 5222
law 5229
subst 5225 5221 5162 5228 5230
+ 4983 5031
= 5232 5050
spec 5042 64 5043
spec 5233 5004 5234
subst 5220 5222 5163 5231 5235
= 4994 5035
= 4993 1
* 1013 1
* 5014 5
= 5240 1
+ 59 5073
+ 69 5075
= 5243 1
+ 64 5073
+ 5020 5075
= 5246 5031
refl 5245
law 5248
subst 5247 5073 5004 5091 5249
+ 1 5075
= 5243 5251
refl 5242
law 5253
subst 5252 59 64 5122 5254
subst 5244 5245 5216 5250 5255
spec 5135 1 5141
subst 5241 5242 5216 5256 5257
= 4993 64
refl 5210
law 5260
subst 5259 2232 1013 5155 5261
subst 5238 5239 5216 5258 5262
refl 5211
law 5264
subst 5237 5210 5216 5263 5265
subst 5215 5217 5163 5236 5266
refl 5212
law 5268
subst 5214 5211 5163 5267 5269
+ 1 4994
= 4995 5271
+ 4966 5211
refl 5273
law 5274
subst 5272 4966 5005 5085 5275
subst 5003 5212 5164 5270 5276
subst 5003 5164 5008 5209 5277
subst 5003 5008 5009 5161 5278
subst 4997 107 17 5002 5279
subst 4987 2232 121 4992 5280
mp 4981 4982 5281
intro 5282
mp 4977 626 5283
intro 5284
gen 5285
mp 110 626 5286
intro 5287
dne 5288
mp 4971 626 5289
intro 5290
gen 5291
mp 125 626 5292
intro 5293
dne 5294
intro 5295
intro 5296
gen 5297
gen 5298
gen 5299
gen 5300
mp 152 4965 5301
intro 5302
+ 325 106
+ 5304 1
= 5305 127
imp 5306 83
all 5307
imp 5308 83
+ 481 121
+ 5310 1
= 5311 5304
imp 5312 83
all 5313
imp 5314 83
+ 5304 8
= 5316 127
spec 5313 8 626
+ 5310 18
= 5319 1398
= 5319 1160
= 5319 1
+ 106 325
+ 5 5323
+ 1 5324
+ 2232 107
+ 1159 1647
= 1 5327
= 5327 1
+ 1013 1398
+ 5014 796
= 5331 1
+ 1 5323
+ 5 5333
spec 32 5323 4911
+ 325 1398
+ 5 5336
+ 481 796
+ 17 5338
= 5339 25
= 5338 1
+ 1 5304
+ 5 5310
= 5343 8
spec 5153 106 5154
refl 5342
law 5346
subst 5344 5304 5323 5345 5347
+ 588 8
+ 5 637
= 5349 5350
all 5351
spec 34 325 626
spec 5352 1 5353
spec 3121 106 5354
subst 5341 5342 5333 5348 5355
refl 5337
law 5357
subst 5340 5336 5333 5356 5358
+ 5014 1
+ 17 599
= 5360 5361
spec 1884 325 1885
spec 5362 1398 5363
subst 5332 5337 5334 5359 5364
subst 5332 5334 5325 5335 5365
+ 1013 107
+ 5014 1647
= 5368 5360
refl 5367
law 5370
subst 5369 107 1398 4541 5371
+ 1 1647
= 5327 5373
refl 5326
law 5375
subst 5374 2232 1013 5155 5376
subst 5329 5367 5330 5372 5377
subst 5329 5330 5325 5366 5378
subst 5328 5326 5325 5379 5376
+ 5323 13
+ 121 481
+ 5382 376
= 5383 1
+ 1 1013
+ 106 5385
+ 5 5014
+ 121 5387
= 5388 1
+ 106 1013
+ 1 5390
+ 121 5014
+ 5 5392
= 5393 8
spec 3273 325 3274
refl 5391
law 5396
subst 5394 5390 5324 5395 5397
spec 2215 1 2216
spec 1628 1013 5399
subst 5389 5391 5325 5398 5400
+ 325 13
+ 106 5402
+ 481 376
+ 121 5404
= 5405 122
= 5404 1
+ 1 2232
+ 5 1159
= 5409 8
refl 5408
law 5411
subst 5410 2232 1013 5155 5412
spec 3121 5 5354
subst 5407 5408 5385 5413 5414
refl 5403
law 5416
subst 5406 5402 5385 5415 5417
+ 5382 1
+ 121 599
= 5419 5420
spec 2235 325 2236
spec 5421 13 5422
subst 5384 5403 5386 5418 5423
subst 5384 5386 5325 5401 5424
+ 5323 8
+ 5382 18
= 5427 5419
refl 5426
law 5429
subst 5428 8 13 4763 5430
+ 1 18
= 5319 5432
refl 5316
law 5434
subst 5433 5304 5323 5345 5435
subst 5322 5426 5381 5431 5436
subst 5322 5381 5325 5425 5437
subst 5322 5325 5326 5380 5438
subst 5321 107 17 5002 5439
subst 5320 2232 121 4992 5440
mp 5317 5318 5441
intro 5442
mp 5315 626 5443
intro 5444
gen 5445
mp 110 626 5446
intro 5447
dne 5448
mp 5309 626 5449
intro 5450
gen 5451
mp 125 626 5452
intro 5453
dne 5454
intro 5455
intro 5456
gen 5457
gen 5458
gen 5459
gen 5460
mp 139 5303 5461
intro 5462
= 1626 17
spec 1969 8 626
+ 325 18
= 5466 1
= 5466 13
= 1 1275
refl 1647
law 5470
subst 5469 1647 106 626 5471
subst 2196 106 1647 5472 2198
+ 1 796
+ 1275 5
= 1 5475
= 5475 1
+ 17 325
+ 5478 5
= 5479 1
+ 5 2268
spec 32 121 4911
+ 17 2232
= 5483 25
spec 3104 1 3105
refl 1627
law 5486
subst 5484 122 2268 5485 5487
+ 5478 1
+ 17 663
= 5489 5490
spec 1884 121 1885
spec 5491 1 5492
subst 5480 1627 5481 5488 5493
subst 5480 5481 5474 5482 5494
= 5475 13
spec 3104 5 3105
refl 1648
law 5498
subst 5496 1647 796 5497 5499
subst 5477 4939 5474 5495 5500
subst 5476 1648 5474 5501 5499
+ 121 13
+ 325 376
= 5504 1
+ 5 1275
= 5506 8
refl 5373
law 5508
subst 5507 1647 796 5497 5509
spec 3122 1 3123
spec 2214 5 5511
subst 5505 5373 5474 5510 5512
= 5466 663
refl 1626
law 5515
subst 5514 8 13 4763 5516
subst 5467 5503 5474 5513 5517
subst 5467 5474 1648 5502 5518
subst 5468 1647 106 5473 5519
subst 5467 107 17 5002 5520
mp 5464 5465 5521
intro 5522
mp 1971 626 5523
intro 5524
gen 5525
mp 110 626 5526
intro 5527
dne 5528
mp 2023 626 5529
intro 5530
gen 5531
mp 110 626 5532
intro 5533
dne 5534
intro 5535
intro 5536
gen 5537
gen 5538
gen 5539
mp 120 5463 5540
intro 5541
= 2711 1
spec 100 0 626
= 1405 1
subst 5545 5 1 626 2715
mp 5543 5544 5546
intro 5547
intro 5548
gen 5549
gen 5550
mp 105 5542 5551
intro 5552
= 4215 179
spec 94 51 626
= 1 6
subst 5556 179 1467 4283 4723
subst 4271 1467 179 5557 4267
mp 5554 5555 5558
intro 5559
gen 5560
mp 97 5553 5561
intro 5562
spec 89 1 626
spec 3 1 626
mp 3 5564 5565
intro 5566
gen 5567
mp 92 5563 5568
intro 5569
= 1572 1
spec 84 0 626
mp 5571 5572 4275
intro 5573
gen 5574
mp 87 5570 5575
intro 5576
* 445 5
= 5578 1
* 1 18
* 5 445
= 5581 1
+ 5119 64
+ 4978 5020
= 5584 1
+ 70 64
+ 142 5020
+ 142 1
= 5587 5588
spec 66 1 626
spec 65 5 5590
refl 5586
law 5592
subst 5589 64 59 5591 5593
+ 1 5020
= 5584 5595
spec 65 17 5590
refl 5583
law 5598
subst 5596 5119 70 5597 5599
subst 5585 5586 77 5594 5600
* 5 107
+ 4978 59
= 5602 5603
spec 74 1 626
spec 73 17 5605
spec 5604 5 5606
subst 5582 5583 77 5601 5607
* 445 1
* 1 445
= 5609 5610
spec 66 18 626
spec 5611 1 5612
subst 5579 5580 77 5608 5613
gen 5614
gen 5615
gen 5616
mp 81 5577 5617
intro 5618
* 17 4734
* 17 179
+ 69 5621
= 5620 5622
imp 72 5623
all 5624
* 5 1572
* 5 0
+ 59 5627
= 5626 5628
ind 72
* 17 2711
= 5631 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 5635 5636
* 17 0
= 1 5638
mul0 5
law 5640
refl 5627
law 5642
subst 5639 5627 0 5641 5643
refl 5634
law 5645
subst 5637 0 5627 5644 5646
= 1 5635
add0 59
law 5649
subst 5648 5634 59 5650 5646
subst 5633 5634 5628 5647 5651
= 5631 70
refl 5626
law 5654
subst 5653 1572 1 4275 5655
subst 5632 59 5628 5652 5656
mp 5629 5630 5657
* 106 4748
= 5659 1
* 17 9
s 18
* 106 5662
= 5663 1
+ 68 17
* 106 18
+ 5666 106
= 5667 1
+ 71 17
+ 4130 142
+ 5670 106
= 5671 1
+ 70 17
+ 69 5673
+ 142 106
+ 4130 5675
= 5676 4131
* 106 6
= 1 5678
mulS 17 1
law 5680
refl 5621
law 5682
subst 5679 5621 5673 5681 5683
refl 5674
law 5685
subst 5677 5673 5621 5684 5686
+ 5670 1
+ 4130 5588
= 5688 5689
* 121 106
+ 5691 5
+ 5692 1
+ 5691 8
= 5693 5694
all 5695
spec 23 69 626
spec 5696 70 5697
spec 5690 17 5698
subst 5672 5674 5622 5687 5699
= 5667 1398
refl 5665
law 5702
subst 5701 68 71 626 5703
subst 5668 5669 5622 5700 5704
mulS 17 8
law 5706
subst 5664 5665 5622 5705 5707
= 5659 2640
addS 5 1
law 5710
refl 5620
law 5712
subst 5709 4734 9 5711 5713
subst 5660 5661 5622 5708 5714
intro 5715
gen 5716
mp 5625 5658 5717
gen 5718
gen 5719
mp 75 5619 5720
intro 5721
* 5 179
* 179 5
= 5723 5724
imp 65 5725
all 5726
* 1 0
= 5728 48
ind 65
= 5627 1
* 0 5
= 1 5732
spec 49 1 626
refl 48
law 5735
subst 5733 48 0 5734 5736
mul0 1
law 5738
subst 5731 0 48 5737 5739
mp 5729 5730 5740
* 17 6
= 5742 1
+ 59 5
+ 69 17
= 5745 1
+ 64 5
* 6 17
= 1 5748
spec 62 1 626
spec 61 5 5750
refl 5724
law 5752
subst 5749 5724 5747 5751 5753
= 5745 42
refl 5744
law 5756
subst 5755 59 64 626 5757
subst 5746 5747 5724 5754 5758
mulS 5 1
law 5760
subst 5743 5744 5724 5759 5761
intro 5762
gen 5763
mp 5727 5741 5764
gen 5765
mp 67 5722 5766
intro 5767
* 6 179
+ 5723 179
= 5769 5770
imp 61 5771
all 5772
* 179 0
+ 5728 0
= 5774 5775
ind 61
* 6 0
= 5778 1
+ 5627 0
= 1 5780
add0 5728
law 5782
refl 5775
law 5784
subst 5781 5775 5728 5783 5785
= 1 5627
refl 5728
law 5788
subst 5787 5728 0 5739 5789
subst 1542 5728 5775 5786 5790
mul0 179
law 5792
subst 5779 0 5775 5791 5793
mp 5776 5777 5794
* 162 6
= 5796 1
+ 58 6
* 162 5
+ 5799 162
= 5800 1
+ 60 6
+ 69 5
+ 5803 162
= 5804 1
+ 60 5
s 5806
+ 5803 17
s 5808
= 5809 1
+ 5744 1
s 5811
+ 5745 5
s 5813
= 5814 1
+ 5744 179
+ 5745 6
= 5817 4736
= 1 5742
refl 5723
law 5820
subst 5819 5723 5744 5761 5821
refl 5816
law 5823
subst 5818 5744 5723 5822 5824
= 1 5817
addS 5744 1
law 5827
subst 5826 5816 5812 5828 5824
subst 5815 5816 5770 5825 5829
= 5809 179
+ 5803 1
+ 5636 5
= 5832 5833
+ 4130 5
+ 5835 1
+ 4131 5
= 5836 5837
all 5838
spec 29 59 626
spec 5839 1 5840
spec 5834 5 5841
refl 5807
law 5843
subst 5831 5806 5811 5842 5844
subst 5810 5812 5770 5830 5845
addS 60 5
law 5847
subst 5805 5807 5770 5846 5848
= 5800 4740
refl 5798
law 5851
subst 5850 58 60 626 5852
subst 5801 5802 5770 5849 5853
mulS 6 1
law 5855
subst 5797 5798 5770 5854 5856
intro 5857
gen 5858
mp 5773 5795 5859
gen 5860
mp 63 5768 5861
intro 5862
* 51 179
= 5864 179
imp 56 5865
all 5866
* 51 0
= 5868 0
ind 56
mul0 51
law 5871
mp 5869 5870 5872
* 51 6
= 5874 1
+ 55 51
+ 2655 51
= 5877 1
+ 55 0
s 5879
+ 2655 0
s 5881
= 5882 1
s 55
s 2655
= 5885 179
refl 5884
law 5887
subst 5886 55 1 626 5888
= 5882 179
add0 55
law 5891
refl 5880
law 5893
subst 5890 5879 55 5892 5894
subst 5883 5884 179 5889 5895
addS 55 0
law 5897
subst 5878 5880 179 5896 5898
mulS 51 1
law 5900
subst 5875 5876 179 5899 5901
intro 5902
gen 5903
mp 5867 5873 5904
mp 57 5863 5905
intro 5906
= 2627 1
+ 5728 1
+ 5627 5
= 5910 1
= 5910 13
refl 5909
law 5913
subst 5912 5728 0 5739 5914
subst 5911 2 1 5565 5915
mulS 1 0
law 5917
subst 5908 5909 1 5916 5918
gen 5919
mp 54 5907 5920
intro 5921
* 0 179
= 5923 0
imp 49 5924
all 5925
= 1557 0
ind 49
mp 5927 5928 1577
* 0 6
= 5930 1
+ 48 0
+ 5732 0
= 5933 1
add0 48
law 5935
subst 5934 48 0 626 5936
mulS 0 1
law 5938
subst 5931 5932 0 5937 5939
intro 5940
gen 5941
mp 5926 5929 5942
mp 50 5922 5943
intro 5944
= 107 25
imp 5946 502
= 122 8
imp 5948 501
all 5949
spec 40 17 626
spec 5950 5 5951
spec 5947 1 5952
= 129 1
= 3242 1
spec 14 5 4266
subst 5955 13 8 5956 626
subst 5954 42 8 5957 4853
mp 36 5953 5958
intro 5959
gen 5960
gen 5961
gen 5962
mp 47 5945 5963
intro 5964
+ 17 179
= 5966 4734
imp 5967 37
imp 38 5968
all 5969
= 2711 1572
imp 5971 98
ind 38
subst 5545 1572 1 4275 626
subst 2116 2711 1 5974 4755
intro 5975
mp 5972 5973 5976
= 4809 9
inj 25 8
law 5979
+ 106 6
= 5981 1
subst 5982 4734 9 5711 626
= 1 5981
addS 17 1
law 5985
refl 5966
law 5987
subst 5984 5966 4809 5986 5988
subst 4812 5966 9 5983 5989
mp 5978 5980 5990
mp 36 626 5991
intro 5992
intro 5993
gen 5994
mp 5970 5977 5995
gen 5996
gen 5997
mp 41 5965 5998
intro 5999
+ 106 18
= 6001 1
+ 445 5
= 6003 1
+ 376 1
spec 1881 1 1886
= 6003 13
refl 19
law 6008
subst 6007 18 376 1684 6009
subst 6004 6005 31 6006 6010
= 1 6003
= 446 1623
spec 1650 5 1651
spec 6013 1 6014
subst 6012 19 20 6015 6009
subst 6002 19 31 6011 6016
gen 6017
gen 6018
gen 6019
mp 35 6000 6020
intro 6021
+ 17 13
+ 129 17
= 1 6024
spec 1650 1 1651
spec 1883 5 6026
refl 26
law 6028
subst 6025 26 6023 6027 6029
= 6001 107
refl 20
law 6032
subst 6031 8 13 4763 6033
subst 6002 6023 26 6030 6034
subst 6004 20 26 6035 6015
gen 6036
gen 6037
gen 6038
mp 30 6022 6039
intro 6040
+ 18 179
+ 17 4734
= 6042 6043
imp 21 6044
all 6045
+ 8 0
+ 5 1572
= 6047 6048
ind 21
+ 18 0
= 6051 1
= 18 25
= 1 2711
refl 1572
law 6055
subst 6054 1572 1 4275 6056
refl 8
law 6058
subst 6053 1 1572 6057 6059
add0 8
law 6061
subst 6052 8 6048 6060 6062
mp 6049 6050 6063
+ 445 6
= 6065 1
s 19
s 6003
= 6068 1
s 20
s 6001
= 6071 1
+ 17 9
+ 106 5662
= 6074 107
= 1 4748
subst 6076 4734 9 5711 4782
refl 6073
law 6078
subst 6075 9 4734 6077 6079
= 1 6074
addS 17 8
law 6082
subst 6081 6073 6070 6083 6079
subst 6072 6073 6043 6080 6084
= 6068 179
refl 6067
law 6087
subst 6086 19 20 626 6088
subst 6069 6070 6043 6085 6089
addS 18 1
law 6091
subst 6066 6067 6043 6090 6092
intro 6093
gen 6094
mp 6046 6064 6095
gen 6096
gen 6097
mp 24 6041 6098
intro 6099
+ 179 5
= 4734 6101
imp 14 6102
all 6103
= 1572 2
ind 14
+ 0 5
= 1 6107
refl 2
law 6109
subst 6108 2 1 5565 6110
subst 5543 1 2 6111 4275
mp 6105 6106 6112
= 5662 1
s 13
+ 6 17
= 1 6116
spec 11 1 626
spec 10 5 6118
refl 6101
law 6120
subst 6117 6101 6115 6119 6121
= 5662 179
refl 9
law 6124
subst 6123 8 13 626 6125
subst 6114 6115 6101 6122 6126
subst 4749 9 6101 6127 5711
intro 6128
gen 6129
mp 6104 6113 6130
gen 6131
mp 16 6100 6132
intro 6133
+ 6 179
s 4734
= 6135 6136
imp 10 6137
all 6138
+ 179 0
= 6140 4272
ind 10
+ 6 0
= 6143 1
subst 4700 1 1572 6057 4723
add0 179
law 6146
subst 6144 179 4272 6145 6147
mp 6141 6142 6148
+ 162 6
= 6150 1
s 7
s 4750
= 6153 1
s 9
s 5662
= 6156 179
refl 6155
law 6158
subst 6157 9 4734 6077 6159
= 6153 179
refl 6152
law 6162
subst 6161 7 9 626 6163
subst 6154 6155 6136 6160 6164
addS 6 1
law 6166
subst 6151 6152 6136 6165 6167
intro 6168
gen 6169
mp 6139 6149 6170
gen 6171
mp 12 6134 6172
intro 6173
+ 0 179
= 6175 179
imp 3 6176
all 6177
= 1569 0
ind 3
mp 6179 6180 1571
+ 0 6
= 6182 1
s 2
s 6107
= 6185 179
refl 6184
law 6187
subst 6186 2 1 626 6188
addS 0 1
law 6190
subst 6183 6184 179 6189 6191
intro 6192
gen 6193
mp 6178 6181 6194
mp 4 6174 6195"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 2
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 1
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 4
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 3
theorem result5 : part5.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part5.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 2 result2
    (link Peanis.Theory.pa target part2.rest 1 result3
    (link Peanis.Theory.pa target part3.rest 4 result4
    (link Peanis.Theory.pa target part4.rest 3 result5 bodyOk))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((((∀ n7 : Nat, ((((Nat.succ n0) + n7) = n1) → False)) → False) → (n2 = ((n1 * n1) + n0))) → ((((∀ n7 : Nat, (((n1 + n7) = n0) → False)) → False) → (n2 = (((n0 * n0) + n0) + n1))) → False)) → False) → (((((((∀ n7 : Nat, ((((n5 * n5) + n7) = n2) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ n2) + n7) = ((Nat.succ n5) * (Nat.succ n5))) → False)) → False) → False)) → False) → ((((((n5 * n5) + n6) = n2) → ((((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n5) → False)) → False) → (((n3 = n6) → ((n4 = n5) → False)) → False)) → ((((∀ n7 : Nat, (((n5 + n7) = n6) → False)) → False) → (((n3 = n5) → (((n5 + n4) = n6) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → (((n3 = n0) → ((n4 = n1) → False)) → False)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((((∀ n6 : Nat, ((((n3 * n3) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n0) + n6) = ((Nat.succ n3) * (Nat.succ n3))) → False)) → False) → False)) → False) → ((((((n3 * n3) + n4) = n0) → ((((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n3) → False)) → False) → (((n1 = n4) → ((n2 = n3) → False)) → False)) → ((((∀ n6 : Nat, (((n3 + n6) = n4) → False)) → False) → (((n1 = n3) → (((n3 + n2) = n4) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ n1) + n6) = n2) → False)) → False) → (n5 = ((n2 * n2) + n1))) → ((((∀ n6 : Nat, (((n2 + n6) = n1) → False)) → False) → (n5 = (((n1 * n1) + n1) + n2))) → False)) → False) → (n5 = n0))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((((∀ n5 : Nat, ((((n3 * n3) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n0) + n5) = ((Nat.succ n3) * (Nat.succ n3))) → False)) → False) → False)) → False) → ((((((n3 * n3) + n4) = n0) → ((((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n3) → False)) → False) → (((n1 = n4) → ((n2 = n3) → False)) → False)) → ((((∀ n5 : Nat, (((n3 + n5) = n4) → False)) → False) → (((n1 = n3) → (((n3 + n2) = n4) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (((n1 + n5) = n0) → False)) → False) → (((((∀ n5 : Nat, (((n2 + n5) = n0) → False)) → False) → (((((∀ n5 : Nat, ((((n1 + n2) + n5) = n0) → False)) → False) → ((((((n0 = 0) → False) → ((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n0) → False)) → False)) → (((n0 = 0) → (((n1 = 0) → ((n2 = 0) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (n2 = ((n1 * n1) + n0))) → ((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → (n2 = (((n0 * n0) + n0) + n1))) → False)) → False) → ((((∀ n3 : Nat, (((n0 + n3) = n2) → False)) → False) → (((((∀ n3 : Nat, (((n1 + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((n0 + n1) + n3) = n2) → False)) → False) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((∃ n7 : Nat, (((Nat.succ n0) + n7) = n1)) → (n2 = ((n1 * n1) + n0))) ∧ ((∃ n7 : Nat, ((n1 + n7) = n0)) → (n2 = (((n0 * n0) + n0) + n1)))) → ((((∃ n7 : Nat, (((n5 * n5) + n7) = n2)) ∧ (∃ n7 : Nat, (((Nat.succ n2) + n7) = ((Nat.succ n5) * (Nat.succ n5))))) ∧ ((((n5 * n5) + n6) = n2) ∧ (((∃ n7 : Nat, (((Nat.succ n6) + n7) = n5)) → ((n3 = n6) ∧ (n4 = n5))) ∧ ((∃ n7 : Nat, ((n5 + n7) = n6)) → ((n3 = n5) ∧ ((n5 + n4) = n6)))))) → ((n3 = n0) ∧ (n4 = n1))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((∃ n6 : Nat, (((n3 * n3) + n6) = n0)) ∧ (∃ n6 : Nat, (((Nat.succ n0) + n6) = ((Nat.succ n3) * (Nat.succ n3))))) ∧ ((((n3 * n3) + n4) = n0) ∧ (((∃ n6 : Nat, (((Nat.succ n4) + n6) = n3)) → ((n1 = n4) ∧ (n2 = n3))) ∧ ((∃ n6 : Nat, ((n3 + n6) = n4)) → ((n1 = n3) ∧ ((n3 + n2) = n4)))))) → ((((∃ n6 : Nat, (((Nat.succ n1) + n6) = n2)) → (n5 = ((n2 * n2) + n1))) ∧ ((∃ n6 : Nat, ((n2 + n6) = n1)) → (n5 = (((n1 * n1) + n1) + n2)))) → (n5 = n0))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, (((n3 * n3) + n5) = n0)) ∧ (∃ n5 : Nat, (((Nat.succ n0) + n5) = ((Nat.succ n3) * (Nat.succ n3))))) ∧ ((((n3 * n3) + n4) = n0) ∧ (((∃ n5 : Nat, (((Nat.succ n4) + n5) = n3)) → ((n1 = n4) ∧ (n2 = n3))) ∧ ((∃ n5 : Nat, ((n3 + n5) = n4)) → ((n1 = n3) ∧ ((n3 + n2) = n4)))))) → ((∃ n5 : Nat, ((n1 + n5) = n0)) ∧ ((∃ n5 : Nat, ((n2 + n5) = n0)) ∧ ((∃ n5 : Nat, (((n1 + n2) + n5) = n0)) ∧ ((((n0 = 0) → False) → (∃ n5 : Nat, (((Nat.succ n1) + n5) = n0))) ∧ ((n0 = 0) → ((n1 = 0) ∧ (n2 = 0))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (n2 = ((n1 * n1) + n0))) ∧ ((∃ n3 : Nat, ((n1 + n3) = n0)) → (n2 = (((n0 * n0) + n0) + n1)))) → ((∃ n3 : Nat, ((n0 + n3) = n2)) ∧ ((∃ n3 : Nat, ((n1 + n3) = n2)) ∧ (∃ n3 : Nat, (((n0 + n1) + n3) = n2))))))))))) :=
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
