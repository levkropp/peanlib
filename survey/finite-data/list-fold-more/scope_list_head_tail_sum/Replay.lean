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
* 83 33
s 84
= 3 85
imp 86 10
all 87
imp 88 10
* 2 85
+ 90 0
= 40 91
imp 92 10
all 93
imp 94 10
imp 95 10
imp 89 96
imp 97 10
+ 83 2
v n5
* 83 100
s 101
= 99 102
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
+ 0 6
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
+ 14 6
s 203
+ 204 2
* 186 173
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
imp 182 226
imp 166 227
imp 149 228
all 229
all 230
all 231
+ 14 2
= 6 233
imp 232 234
imp 145 235
imp 130 236
imp 115 237
imp 98 238
all 239
all 240
all 241
all 242
all 243
all 244
all 245
all 246
imp 247 10
imp 81 248
imp 249 10"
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
= 665 718
imp 719 89
all 720
imp 721 89
* 1 718
+ 723 112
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
s 135
+ 814 1
s 561
* 816 788
s 817
= 815 818
imp 819 89
all 820
imp 821 89
v n12
* 1 818
+ 824 135
= 823 825
imp 826 89
all 827
imp 828 89
imp 829 89
imp 822 830
imp 831 89
s 18
+ 833 1
* 816 804
s 835
= 834 836
imp 837 89
all 838
imp 839 89
* 1 836
+ 841 18
= 781 842
imp 843 89
all 844
imp 845 89
imp 846 89
imp 840 847
imp 848 89
imp 849 89
imp 832 850
imp 851 89
imp 852 89
all 853
imp 854 89
imp 813 855
imp 797 856
imp 780 857
all 858
all 859
all 860
= 5 25
imp 861 862
imp 776 863
imp 761 864
imp 746 865
imp 731 866
all 867
all 868
all 869
all 870
all 871
all 872
all 873
all 874
hyp
mp 716 876 876
mp 875 877 876
intro 878
intro 879
= 8 364
imp 881 89
all 882
imp 883 89
+ 364 1
= 5 885
imp 813 886
imp 797 887
all 888
all 889
imp 884 890
all 891
* 563 690
s 893
= 665 894
imp 895 89
all 896
imp 897 89
* 1 894
+ 899 112
= 804 900
imp 901 89
all 902
imp 903 89
imp 904 89
imp 898 905
imp 906 89
* 563 512
s 908
= 7 909
imp 910 89
all 911
imp 912 89
* 1 909
+ 914 5
= 519 915
imp 916 89
all 917
imp 918 89
imp 919 89
imp 913 920
imp 921 89
= 17 113
imp 922 923
imp 907 924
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
= 5 128
imp 956 957
imp 941 958
all 959
= 128 127
imp 961 89
all 962
imp 963 89
spec 891 112 876
spec 92 112 876
mp 964 965 966
spec 960 5 967
spec 925 1 968
mp 761 969 876
mp 776 970 876
intro 971
= 7 364
imp 973 89
all 974
imp 975 89
s 283
* 977 781
s 978
= 169 979
imp 980 89
all 981
imp 982 89
* 1 979
+ 984 17
= 788 985
imp 986 89
all 987
imp 988 89
imp 989 89
imp 983 990
imp 991 89
* 977 690
s 993
= 7 994
imp 995 89
all 996
imp 997 89
* 1 994
+ 999 5
= 804 1000
imp 1001 89
all 1002
imp 1003 89
imp 1004 89
imp 998 1005
imp 1006 89
imp 1007 886
imp 992 1008
all 1009
all 1010
imp 976 1011
imp 891 1012
all 1013
= 2 127
imp 1015 89
all 1016
imp 1017 89
* 51 804
s 1019
= 169 1020
imp 1021 89
all 1022
imp 1023 89
* 1 1020
+ 1025 17
= 781 1026
imp 1027 89
all 1028
imp 1029 89
imp 1030 89
imp 1024 1031
imp 1032 89
= 7 718
imp 1034 89
all 1035
imp 1036 89
+ 723 5
= 690 1038
imp 1039 89
all 1040
imp 1041 89
imp 1042 89
imp 1037 1043
imp 1044 89
imp 1045 957
imp 1033 1046
all 1047
all 1048
imp 1018 1049
ind 891
= 17 1
= 364 1
+ 127 0
+ 364 0
= 1055 885
= 1 5
= 216 718
imp 1058 89
all 1059
imp 1060 89
+ 723 0
= 690 1062
imp 1063 89
all 1064
imp 1065 89
imp 1066 89
imp 1061 1067
imp 1068 89
* 51 690
s 1070
= 169 1071
imp 1072 89
all 1073
imp 1074 89
* 1 1071
+ 1076 17
= 804 1077
imp 1078 89
all 1079
imp 1080 89
imp 1081 89
imp 1075 1082
imp 1083 89
= 7 1071
imp 1085 89
all 1086
imp 1087 89
+ 1076 5
= 804 1089
imp 1090 89
all 1091
imp 1092 89
imp 1093 89
imp 1088 1094
imp 1095 89
imp 1096 104
imp 1084 1097
= 7 1020
imp 1099 89
all 1100
imp 1101 89
+ 1025 5
= 781 1103
imp 1104 89
all 1105
imp 1106 89
imp 1107 89
imp 1102 1108
imp 1109 89
imp 1110 104
imp 1033 1111
all 1112
= 7 783
imp 1114 89
all 1115
imp 1116 89
+ 789 5
= 788 1118
imp 1119 89
all 1120
imp 1121 89
imp 1122 89
imp 1117 1123
imp 1124 89
imp 1125 104
imp 797 1126
all 1127
all 1128
= 823 462
imp 1130 89
all 1131
imp 1132 89
imp 1133 89
imp 460 1134
imp 1135 89
= 823 617
imp 1137 89
all 1138
imp 1139 89
imp 1140 89
imp 616 1141
imp 1142 89
imp 1143 104
imp 1136 1144
all 1145
all 1146
all 1147
spec 630 519 876
spec 1148 512 1149
spec 1129 0 1150
spec 1113 1 1151
spec 1098 0 1152
mp 1045 1153 876
mp 1069 1154 876
refl 1
law 1156
subst 1057 1 0 1155 1157
refl 1054
law 1159
subst 1056 0 1 1158 1160
= 1 1055
add0 127
law 1163
subst 1162 1054 127 1164 1160
subst 1053 1054 128 1161 1165
+ 563 1
= 1167 1020
imp 1168 89
all 1169
imp 1170 89
+ 1025 364
= 781 1172
imp 1173 89
all 1174
imp 1175 89
imp 1176 89
imp 1171 1177
imp 1178 89
* 51 781
s 1180
= 665 1181
imp 1182 89
all 1183
imp 1184 89
* 1 1181
+ 1186 112
= 788 1187
imp 1188 89
all 1189
imp 1190 89
imp 1191 89
imp 1185 1192
imp 1193 89
= 7 1181
imp 1195 89
all 1196
imp 1197 89
+ 1186 5
= 788 1199
imp 1200 89
all 1201
imp 1202 89
imp 1203 89
imp 1198 1204
imp 1205 89
imp 1206 1052
imp 1194 1207
* 51 788
s 1209
= 169 1210
imp 1211 89
all 1212
imp 1213 89
* 1 1210
+ 1215 17
= 823 1216
imp 1217 89
all 1218
imp 1219 89
imp 1220 89
imp 1214 1221
imp 1222 89
= 7 1210
imp 1224 89
all 1225
imp 1226 89
+ 1215 5
= 823 1228
imp 1229 89
all 1230
imp 1231 89
imp 1232 89
imp 1227 1233
imp 1234 89
imp 1235 104
imp 1223 1236
all 1237
* 283 823
s 1239
= 169 1240
imp 1241 89
all 1242
imp 1243 89
v n13
* 1 1240
+ 1246 17
= 1245 1247
imp 1248 89
all 1249
imp 1250 89
imp 1251 89
imp 1244 1252
imp 1253 89
= 7 1240
imp 1255 89
all 1256
imp 1257 89
+ 1246 5
= 1245 1259
imp 1260 89
all 1261
imp 1262 89
imp 1263 89
imp 1258 1264
imp 1265 89
imp 1266 104
imp 1254 1267
all 1268
all 1269
v n14
= 1271 462
imp 1272 89
all 1273
imp 1274 89
imp 1275 89
imp 460 1276
imp 1277 89
= 1271 617
imp 1279 89
all 1280
imp 1281 89
imp 1282 89
imp 616 1283
imp 1284 89
imp 1285 104
imp 1278 1286
all 1287
all 1288
all 1289
spec 630 804 876
spec 1290 690 1291
spec 1270 0 1292
spec 1238 5 1293
spec 1208 127 1294
mp 1033 1295 876
mp 1179 1296 876
subst 1052 127 128 1166 1297
intro 1298
intro 1299
gen 1300
gen 1301
intro 1302
mp 1050 1051 1303
* 561 788
s 1305
= 7 1306
imp 1307 89
all 1308
imp 1309 89
* 1 1306
+ 1311 5
= 823 1312
imp 1313 89
all 1314
imp 1315 89
imp 1316 89
imp 1310 1317
imp 1318 89
imp 1319 89
all 1320
* 168 823
s 1322
= 7 1323
imp 1324 89
all 1325
imp 1326 89
* 1 1323
+ 1328 5
= 1245 1329
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
imp 1327 1334
imp 1335 89
imp 1336 89
all 1337
imp 1338 89
= 1271 318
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
spec 335 781 876
spec 1350 804 1351
spec 1339 17 1352
+ 512 5
= 17 1354
* 563 781
s 1356
= 7 1357
imp 1358 89
all 1359
imp 1360 89
* 1 1357
+ 1362 5
= 788 1363
imp 1364 89
all 1365
imp 1366 89
imp 1367 89
imp 1361 1368
imp 1369 89
imp 1370 89
all 1371
* 168 788
s 1373
= 7 1374
imp 1375 89
all 1376
imp 1377 89
* 1 1374
+ 1379 5
= 823 1380
imp 1381 89
all 1382
imp 1383 89
imp 1384 89
imp 1378 1385
imp 1386 89
imp 1387 89
all 1388
imp 1389 89
= 1245 318
imp 1391 89
all 1392
imp 1393 89
imp 1394 89
imp 307 1395
imp 1396 89
imp 1397 89
all 1398
imp 1399 89
all 1400
spec 335 804 876
spec 1401 690 1402
spec 1390 112 1403
+ 519 17
= 112 1405
s 926
* 1407 1245
s 1408
= 815 1409
imp 1410 89
all 1411
imp 1412 89
* 1 1409
+ 1414 135
= 1271 1415
imp 1416 89
all 1417
imp 1418 89
imp 1419 89
imp 1413 1420
imp 1421 89
* 1407 788
s 1423
= 834 1424
imp 1425 89
all 1426
imp 1427 89
* 1 1424
+ 1429 18
= 823 1430
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
imp 1428 1435
imp 1436 89
imp 1437 89
imp 1422 1438
imp 1439 89
imp 1440 89
all 1441
* 563 823
s 1443
= 169 1444
imp 1445 89
all 1446
imp 1447 89
* 1 1444
+ 1449 17
= 1245 1450
imp 1451 89
all 1452
imp 1453 89
imp 1454 89
imp 1448 1455
imp 1456 89
= 1167 804
imp 1458 89
all 1459
imp 1460 89
+ 926 1
= 1462 781
imp 1463 89
all 1464
imp 1465 89
* 926 1245
s 1467
= 665 1468
imp 1469 89
all 1470
imp 1471 89
* 1 1468
+ 1473 112
= 1271 1474
imp 1475 89
all 1476
imp 1477 89
imp 1478 89
imp 1472 1479
imp 1480 89
* 926 788
s 1482
= 7 1483
imp 1484 89
all 1485
imp 1486 89
* 1 1483
+ 1488 5
= 823 1489
imp 1490 89
all 1491
imp 1492 89
imp 1493 89
imp 1487 1494
imp 1495 89
+ 127 5
s 1497
+ 1498 1
s 519
s 1500
* 1501 1271
s 1502
= 1499 1503
imp 1504 89
all 1505
imp 1506 89
v n15
* 1 1503
+ 1509 1497
= 1508 1510
imp 1511 89
all 1512
imp 1513 89
imp 1514 89
imp 1507 1515
imp 1516 89
* 1501 823
s 1518
= 834 1519
imp 1520 89
all 1521
imp 1522 89
* 1 1519
+ 1524 18
= 1245 1525
imp 1526 89
all 1527
imp 1528 89
imp 1529 89
imp 1523 1530
imp 1531 89
imp 1532 89
imp 1517 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
imp 1496 1538
imp 1481 1539
imp 1466 1540
+ 1500 1
= 1542 788
imp 1543 89
all 1544
imp 1545 89
* 1500 1271
s 1547
= 169 1548
imp 1549 89
all 1550
imp 1551 89
* 1 1548
+ 1553 17
= 1508 1554
imp 1555 89
all 1556
imp 1557 89
imp 1558 89
imp 1552 1559
imp 1560 89
* 1500 823
s 1562
= 7 1563
imp 1564 89
all 1565
imp 1566 89
* 1 1563
+ 1568 5
= 1245 1569
imp 1570 89
all 1571
imp 1572 89
imp 1573 89
imp 1567 1574
imp 1575 89
s 690
s 1577
* 1578 1508
s 1579
= 815 1580
imp 1581 89
all 1582
imp 1583 89
v n16
* 1 1580
+ 1586 135
= 1585 1587
imp 1588 89
all 1589
imp 1590 89
imp 1591 89
imp 1584 1592
imp 1593 89
* 1578 1245
s 1595
= 834 1596
imp 1597 89
all 1598
imp 1599 89
* 1 1596
+ 1601 18
= 1271 1602
imp 1603 89
all 1604
imp 1605 89
imp 1606 89
imp 1600 1607
imp 1608 89
imp 1609 89
imp 1594 1610
imp 1611 89
imp 1612 89
all 1613
imp 1614 89
imp 1576 1615
imp 1561 1616
imp 1546 1617
all 1618
= 665 823
imp 1620 89
all 1621
imp 1622 89
* 283 1508
s 1624
= 169 1625
imp 1626 89
all 1627
imp 1628 89
* 1 1625
+ 1630 17
= 1585 1631
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
imp 1629 1636
imp 1637 89
* 283 1245
s 1639
= 7 1640
imp 1641 89
all 1642
imp 1643 89
* 1 1640
+ 1645 5
= 1271 1646
imp 1647 89
all 1648
imp 1649 89
imp 1650 89
imp 1644 1651
imp 1652 89
* 816 1585
s 1654
= 815 1655
imp 1656 89
all 1657
imp 1658 89
v n17
* 1 1655
+ 1661 135
= 1660 1662
imp 1663 89
all 1664
imp 1665 89
imp 1666 89
imp 1659 1667
imp 1668 89
* 816 1271
s 1670
= 834 1671
imp 1672 89
all 1673
imp 1674 89
* 1 1671
+ 1676 18
= 1508 1677
imp 1678 89
all 1679
imp 1680 89
imp 1681 89
imp 1675 1682
imp 1683 89
imp 1684 89
imp 1669 1685
imp 1686 89
imp 1687 89
all 1688
imp 1689 89
imp 1653 1690
imp 1638 1691
imp 1623 1692
all 1693
all 1694
spec 1695 127 876
spec 1619 5 1696
spec 1541 1 1697
mp 1461 1698 876
mp 1457 1699 876
mp 1370 1700 876
+ 690 112
= 127 1702
= 135 1
+ 690 5
+ 1705 1
+ 804 17
+ 1707 5
= 1708 1
+ 690 8
+ 804 1
+ 804 127
= 1711 1712
= 1 18
= 562 1424
imp 1715 89
all 1716
imp 1717 89
+ 1429 127
= 823 1719
imp 1720 89
all 1721
imp 1722 89
imp 1723 89
imp 1718 1724
imp 1725 89
+ 112 17
s 1727
+ 1728 1
= 1729 1519
imp 1730 89
all 1731
imp 1732 89
+ 1524 1727
= 1245 1734
imp 1735 89
all 1736
imp 1737 89
imp 1738 89
imp 1733 1739
imp 1740 89
= 7 1519
imp 1742 89
all 1743
imp 1744 89
+ 1524 5
= 1245 1746
imp 1747 89
all 1748
imp 1749 89
imp 1750 89
imp 1745 1751
imp 1752 89
= 18 1
imp 1753 1754
imp 1741 1755
= 169 1596
imp 1757 89
all 1758
imp 1759 89
+ 1601 17
= 1271 1761
imp 1762 89
all 1763
imp 1764 89
imp 1765 89
imp 1760 1766
imp 1767 89
= 7 1596
imp 1769 89
all 1770
imp 1771 89
+ 1601 5
= 1271 1773
imp 1774 89
all 1775
imp 1776 89
imp 1777 89
imp 1772 1778
imp 1779 89
imp 1780 104
imp 1768 1781
all 1782
* 283 1271
s 1784
= 169 1785
imp 1786 89
all 1787
imp 1788 89
* 1 1785
+ 1790 17
= 1508 1791
imp 1792 89
all 1793
imp 1794 89
imp 1795 89
imp 1789 1796
imp 1797 89
= 7 1785
imp 1799 89
all 1800
imp 1801 89
+ 1790 5
= 1508 1803
imp 1804 89
all 1805
imp 1806 89
imp 1807 89
imp 1802 1808
imp 1809 89
imp 1810 104
imp 1798 1811
all 1812
all 1813
= 1585 462
imp 1815 89
all 1816
imp 1817 89
imp 1818 89
imp 460 1819
imp 1820 89
= 1585 617
imp 1822 89
all 1823
imp 1824 89
imp 1825 89
imp 616 1826
imp 1827 89
imp 1828 104
imp 1821 1829
all 1830
all 1831
all 1832
spec 630 788 876
spec 1833 781 1834
spec 1814 563 1835
spec 1783 8 1836
spec 1756 112 1837
mp 1437 1838 876
mp 1726 1839 876
refl 8
law 1841
subst 1714 8 112 1840 1842
refl 1702
law 1844
subst 1713 112 8 1843 1845
+ 5 690
+ 1 1847
+ 804 18
= 1 1849
= 1849 1
+ 690 13
+ 5 17
+ 804 1853
= 1854 1
+ 1 1705
+ 5 1707
= 1857 8
+ 1 804
= 1711 1859
spec 15 690 876
spec 1860 5 1861
refl 1856
law 1863
subst 1858 1705 1847 1862 1864
+ 804 8
+ 5 1711
= 1866 1867
+ 781 8
+ 781 1
+ 5 1870
= 1869 1871
all 1872
spec 34 690 876
spec 1873 1 1874
spec 1868 5 1875
subst 1855 1856 1848 1865 1876
= 1849 1711
= 25 42
spec 15 5 876
spec 1879 1 1880
refl 1710
law 1882
subst 1878 8 13 1881 1883
subst 1851 1852 1848 1877 1884
subst 1850 1710 1848 1885 1883
+ 1847 1
+ 17 804
+ 1888 5
= 1889 1
+ 1 690
+ 5 1891
+ 112 8
+ 5 113
= 1893 1894
all 1895
spec 34 5 876
spec 1896 1 1897
spec 32 690 1898
+ 690 1
+ 5 1900
+ 804 5
+ 17 1902
= 1903 25
spec 1860 1 1861
refl 1901
law 1906
subst 1904 1900 1891 1905 1907
+ 1888 1
+ 17 1711
= 1909 1910
= 159 1893
all 1912
spec 23 5 876
spec 1913 690 1914
spec 1911 1 1915
subst 1890 1901 1892 1908 1916
subst 1890 1892 1848 1899 1917
= 1708 13
refl 1706
law 1920
subst 1919 1705 1847 1862 1921
subst 1709 1887 1848 1918 1922
subst 1709 1848 1710 1886 1923
subst 1709 1710 1702 1846 1924
= 13 1708
= 1 112
= 169 1483
imp 1928 89
all 1929
imp 1930 89
+ 1488 17
= 823 1932
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
imp 1931 1937
imp 1938 89
= 562 1548
imp 1940 89
all 1941
imp 1942 89
+ 1553 127
= 1508 1944
imp 1945 89
all 1946
imp 1947 89
imp 1948 89
imp 1943 1949
imp 1950 89
= 112 1711
imp 1576 1952
imp 1951 1953
* 1577 1508
s 1955
= 169 1956
imp 1957 89
all 1958
imp 1959 89
* 1 1956
+ 1961 17
= 1585 1962
imp 1963 89
all 1964
imp 1965 89
imp 1966 89
imp 1960 1967
imp 1968 89
* 1577 1245
s 1970
= 7 1971
imp 1972 89
all 1973
imp 1974 89
* 1 1971
+ 1976 5
= 1271 1977
imp 1978 89
all 1979
imp 1980 89
imp 1981 89
imp 1975 1982
imp 1983 89
= 5 1870
imp 1984 1985
imp 1969 1986
all 1987
+ 512 1
= 1989 781
imp 1990 89
all 1991
imp 1992 89
= 1989 926
imp 1994 89
all 1995
imp 1996 89
+ 519 1
= 1998 1500
imp 1999 89
all 2000
imp 2001 89
= 1542 5
imp 2003 89
all 2004
imp 2005 89
= 1998 5
imp 2007 89
all 2008
imp 2009 89
imp 2006 2010
imp 2002 2011
= 1900 17
imp 2013 89
all 2014
imp 2015 89
= 1900 5
imp 2017 89
all 2018
imp 2019 89
imp 108 2020
imp 2016 2021
all 2022
spec 125 364 876
spec 2023 563 2024
spec 2012 804 2025
spec 102 364 876
mp 1997 2026 2027
mp 1466 2028 876
mp 1993 876 2029
spec 1988 17 2030
spec 1954 5 2031
mp 1481 2032 876
mp 1939 2033 876
refl 17
law 2035
subst 1927 17 1705 2034 2036
subst 1926 1705 17 2037 1921
subst 1704 1706 1702 1925 2038
= 1167 1409
imp 2040 89
all 2041
imp 2042 89
+ 1414 364
= 1271 2044
imp 2045 89
all 2046
imp 2047 89
imp 2048 89
imp 2043 2049
imp 2050 89
= 1462 1503
imp 2052 89
all 2053
imp 2054 89
+ 1509 512
= 1508 2056
imp 2057 89
all 2058
imp 2059 89
imp 2060 89
imp 2055 2061
imp 2062 89
= 7 1503
imp 2064 89
all 2065
imp 2066 89
+ 1509 5
= 1508 2068
imp 2069 89
all 2070
imp 2071 89
imp 2072 89
imp 2067 2073
imp 2074 89
imp 2075 1053
imp 2063 2076
= 169 1580
imp 2078 89
all 2079
imp 2080 89
+ 1586 17
= 1585 2082
imp 2083 89
all 2084
imp 2085 89
imp 2086 89
imp 2081 2087
imp 2088 89
= 7 1580
imp 2090 89
all 2091
imp 2092 89
+ 1586 5
= 1585 2094
imp 2095 89
all 2096
imp 2097 89
imp 2098 89
imp 2093 2099
imp 2100 89
imp 2101 104
imp 2089 2102
all 2103
* 283 1585
s 2105
= 169 2106
imp 2107 89
all 2108
imp 2109 89
* 1 2106
+ 2111 17
= 1660 2112
imp 2113 89
all 2114
imp 2115 89
imp 2116 89
imp 2110 2117
imp 2118 89
= 7 2106
imp 2120 89
all 2121
imp 2122 89
+ 2111 5
= 1660 2124
imp 2125 89
all 2126
imp 2127 89
imp 2128 89
imp 2123 2129
imp 2130 89
imp 2131 104
imp 2119 2132
all 2133
all 2134
v n18
= 2136 462
imp 2137 89
all 2138
imp 2139 89
imp 2140 89
imp 460 2141
imp 2142 89
= 2136 617
imp 2144 89
all 2145
imp 2146 89
imp 2147 89
imp 616 2148
imp 2149 89
imp 2150 104
imp 2143 2151
all 2152
all 2153
all 2154
spec 630 1245 876
spec 2155 823 2156
spec 2135 563 2157
spec 2104 127 2158
spec 2077 25 2159
mp 2051 2160 876
mp 1422 2161 876
subst 1053 25 1702 2039 2162
intro 2163
mp 1437 876 876
intro 2165
intro 2166
mp 1439 876 2167
intro 2168
dne 2169
mp 1437 2164 2170
intro 2171
mp 1422 876 876
intro 2173
intro 2174
mp 1439 876 2175
intro 2176
dne 2177
mp 1422 2172 2178
intro 2179
mp 1440 2180 876
mp 1703 876 2181
intro 2182
gen 2183
mp 1442 1701 2184
intro 2185
dne 2186
mp 1406 876 2187
intro 2188
gen 2189
mp 1372 1404 2190
intro 2191
dne 2192
mp 1355 876 2193
intro 2194
gen 2195
mp 1321 1353 2196
intro 2197
dne 2198
intro 2199
intro 2200
gen 2201
gen 2202
intro 2203
intro 2204
gen 2205
mp 1014 1304 2206
mp 892 972 2207
intro 2208
intro 2209
intro 2210
intro 2211
intro 2212
gen 2213
gen 2214
gen 2215
gen 2216
gen 2217
gen 2218
gen 2219
gen 2220
mp 875 880 2221
intro 2222
imp 363 268
imp 229 2224
all 2225
+ 364 17
+ 2227 1
= 2228 5
imp 2229 89
all 2230
imp 2231 89
imp 2232 89
imp 2226 2233
imp 2234 89
imp 2235 89
imp 229 2236
imp 2237 89
imp 2238 89
all 2239
+ 512 112
+ 2241 1
= 2242 5
imp 2243 89
all 2244
imp 2245 89
imp 2246 89
imp 271 2247
imp 2248 89
imp 2249 89
imp 229 2250
imp 2251 89
imp 2252 89
all 2253
imp 2254 89
spec 281 113 876
spec 2255 5 2256
* 563 5
s 2258
= 562 2259
imp 2260 89
all 2261
imp 2262 89
* 1 2259
+ 2264 127
= 17 2265
imp 2266 89
all 2267
imp 2268 89
imp 2269 89
imp 2263 2270
imp 2271 89
= 169 519
imp 2273 89
all 2274
imp 2275 89
* 168 690
s 2277
= 7 2278
imp 2279 89
all 2280
imp 2281 89
* 1 2278
+ 2283 5
= 804 2284
imp 2285 89
all 2286
imp 2287 89
imp 2288 89
imp 2282 2289
imp 2290 89
imp 2291 325
imp 2276 2292
all 2293
all 2294
imp 2295 89
imp 2272 2296
imp 2297 89
imp 2298 89
all 2299
imp 2300 89
imp 2301 89
all 2302
imp 2303 89
imp 699 650
imp 683 2305
all 2306
all 2307
imp 2308 89
all 2309
= 885 5
imp 2311 89
all 2312
imp 2313 89
imp 884 268
imp 229 2315
all 2316
= 1989 5
imp 2318 89
all 2319
imp 2320 89
imp 2291 650
imp 2276 2322
all 2323
all 2324
imp 2325 89
all 2326
imp 2327 89
imp 2321 2328
imp 2317 2329
imp 229 2330
* 168 804
s 2332
= 7 2333
imp 2334 89
all 2335
imp 2336 89
* 1 2333
+ 2338 5
= 781 2339
imp 2340 89
all 2341
imp 2342 89
imp 2343 89
imp 2337 2344
imp 2345 89
imp 2346 650
imp 511 2347
all 2348
all 2349
imp 2350 89
all 2351
imp 2352 89
imp 2010 2353
imp 271 2354
imp 229 2355
all 2356
= 788 521
imp 2358 89
all 2359
imp 2360 89
imp 2361 89
imp 518 2362
imp 2363 89
imp 2364 650
imp 511 2365
all 2366
all 2367
imp 2368 89
all 2369
imp 2370 89
imp 2020 2371
imp 271 2372
imp 229 2373
all 2374
all 2375
spec 663 127 876
spec 2376 112 2377
spec 2357 17 2378
spec 2331 1 2379
mp 229 2380 876
mp 2226 2381 876
= 885 2227
imp 2383 89
all 2384
imp 2385 89
= 1989 2241
imp 2387 89
all 2388
imp 2389 89
imp 2246 2321
imp 2390 2391
= 1998 17
imp 2393 89
all 2394
imp 2395 89
imp 108 2010
imp 2396 2397
all 2398
spec 125 127 876
spec 2399 1497 2400
spec 2392 1 2401
= 1497 1497
spec 2384 5 876
refl 1497
law 2405
mp 2403 2404 2406
intro 2407
mp 2386 2402 2408
mp 2232 2409 876
mp 2314 2382 2410
* 926 5
s 2412
= 1167 2413
imp 2414 89
all 2415
imp 2416 89
* 1 2413
+ 2418 364
= 17 2419
imp 2420 89
all 2421
imp 2422 89
imp 2423 89
imp 2417 2424
imp 2425 89
= 169 690
imp 2427 89
all 2428
imp 2429 89
imp 2346 325
imp 2430 2431
all 2432
all 2433
imp 2434 89
imp 2426 2435
imp 2436 89
imp 2437 89
all 2438
imp 2439 89
imp 2440 89
all 2441
imp 2442 89
* 563 112
s 2444
= 562 2445
imp 2446 89
all 2447
imp 2448 89
* 1 2445
+ 2450 127
= 5 2451
imp 2452 89
all 2453
imp 2454 89
imp 2455 89
imp 2449 2456
imp 2457 89
= 7 381
imp 2459 89
all 2460
imp 2461 89
* 1 381
+ 2463 5
= 127 2464
imp 2465 89
all 2466
imp 2467 89
imp 2468 89
imp 2462 2469
imp 2470 89
= 112 2464
imp 2472 89
all 2473
imp 2474 89
imp 2475 89
imp 2462 2476
imp 2477 89
imp 2471 2478
imp 2276 2479
all 2480
all 2481
imp 2482 89
imp 2458 2483
imp 2484 89
imp 2485 89
all 2486
imp 884 416
imp 229 2488
all 2489
= 8 512
imp 2491 89
all 2492
imp 2493 89
imp 2494 497
imp 229 2495
all 2496
* 926 127
s 2498
= 169 2499
imp 2500 89
all 2501
imp 2502 89
* 1 2499
+ 2504 17
= 5 2505
imp 2506 89
all 2507
imp 2508 89
imp 2509 89
imp 2503 2510
imp 2511 89
= 364 521
imp 2513 89
all 2514
imp 2515 89
imp 2516 89
imp 518 2517
imp 2518 89
imp 2519 535
imp 2430 2520
all 2521
all 2522
imp 2523 89
imp 2512 2524
imp 2525 89
imp 2526 89
all 2527
imp 2528 89
imp 264 2529
imp 2497 2530
imp 493 2531
imp 264 368
imp 229 2533
all 2534
= 169 384
imp 2536 89
all 2537
imp 2538 89
* 1 384
+ 2540 17
= 5 2541
imp 2542 89
all 2543
imp 2544 89
imp 2545 89
imp 2539 2546
imp 2547 89
= 512 692
imp 2549 89
all 2550
imp 2551 89
imp 2552 89
imp 689 2553
imp 2554 89
= 112 692
imp 2556 89
all 2557
imp 2558 89
imp 2559 89
imp 689 2560
imp 2561 89
imp 2555 2562
imp 511 2563
all 2564
all 2565
imp 2566 89
imp 2548 2567
imp 2568 89
imp 2569 89
all 2570
imp 2571 89
imp 363 2572
imp 2535 2573
imp 359 2574
all 2575
spec 551 1 876
spec 550 5 2577
spec 2576 112 2578
spec 2532 17 2579
mp 225 2580 876
mp 2490 2581 876
= 2242 17
imp 2583 89
all 2584
imp 2585 89
= 113 2241
imp 2587 89
all 2588
imp 2589 89
+ 519 127
= 128 2591
imp 2592 89
all 2593
imp 2594 89
+ 2591 1
= 2596 5
imp 2597 89
all 2598
imp 2599 89
imp 2600 635
imp 2595 2601
= 885 17
imp 2603 89
all 2604
imp 2605 89
imp 108 2314
imp 2606 2607
all 2608
spec 125 17 876
spec 2609 2227 2610
spec 2602 5 2611
+ 17 364
= 2613 2227
spec 2588 364 876
+ 1 112
= 113 2616
spec 15 17 876
spec 2617 364 2618
mp 2614 2615 2619
intro 2620
mp 2590 2612 2621
mp 2586 2622 876
mp 117 2582 2623
* 1500 5
s 2625
= 1462 2626
imp 2627 89
all 2628
imp 2629 89
* 1 2626
+ 2631 512
= 17 2632
imp 2633 89
all 2634
imp 2635 89
imp 2636 89
imp 2630 2637
imp 2638 89
= 169 804
imp 2640 89
all 2641
imp 2642 89
* 168 781
s 2644
= 7 2645
imp 2646 89
all 2647
imp 2648 89
* 1 2645
+ 2650 5
= 788 2651
imp 2652 89
all 2653
imp 2654 89
imp 2655 89
imp 2649 2656
imp 2657 89
imp 2658 325
imp 2643 2659
all 2660
all 2661
imp 2662 89
imp 2639 2663
imp 2664 89
imp 2665 89
all 2666
imp 2667 89
imp 2668 89
all 2669
imp 2670 89
spec 2669 1 876
imp 2291 2478
imp 2276 2673
all 2674
all 2675
imp 2676 89
imp 2458 2677
imp 2678 89
spec 2438 17 876
mp 2458 876 876
= 665 690
imp 2682 89
all 2683
imp 2684 89
* 283 512
s 2686
= 7 2687
imp 2688 89
all 2689
imp 2690 89
* 1 2687
+ 2692 5
= 364 2693
imp 2694 89
all 2695
imp 2696 89
imp 2697 89
imp 2691 2698
imp 2699 89
= 127 2693
imp 2701 89
all 2702
imp 2703 89
imp 2704 89
imp 2691 2705
imp 2706 89
imp 2700 2707
imp 2685 2708
= 364 692
imp 2710 89
all 2711
imp 2712 89
imp 2713 89
imp 689 2714
imp 2715 89
imp 2555 2716
imp 2643 2717
all 2718
spec 2719 5 876
spec 2709 1 2720
mp 2276 2721 876
* 283 804
s 2723
= 7 2724
imp 2725 89
all 2726
imp 2727 89
* 1 2724
+ 2729 5
= 781 2730
imp 2731 89
all 2732
imp 2733 89
imp 2734 89
imp 2728 2735
imp 2736 89
imp 2737 2700
imp 2685 2738
imp 2658 2555
imp 2643 2740
all 2741
spec 2742 5 876
spec 2739 1 2743
mp 2276 2744 876
mp 2291 2745 876
mp 2471 2722 2746
intro 2747
intro 2748
gen 2749
gen 2750
mp 2676 2681 2751
intro 2752
mp 2679 2680 2753
intro 2754
mp 2440 2672 2755
intro 2756
intro 2757
mp 2482 876 876
intro 2759
intro 2760
mp 2484 876 2761
intro 2762
dne 2763
mp 2482 2758 2764
intro 2765
intro 2681
intro 2767
mp 2484 876 2768
intro 2769
dne 2770
mp 2458 2766 2771
intro 2772
mp 2485 2773 876
mp 2671 876 2774
intro 2775
gen 2776
mp 2487 2624 2777
intro 2778
dne 2779
mp 2443 876 2780
intro 2781
gen 2782
mp 2310 2411 2783
intro 2784
dne 2785
intro 2786
mp 2232 876 876
intro 2788
intro 2789
mp 2234 876 2790
intro 2791
dne 2792
mp 2232 2787 2793
intro 2794
mp 2226 876 876
intro 2796
intro 2797
mp 2234 876 2798
intro 2799
dne 2800
mp 2226 2795 2801
intro 2802
mp 2235 876 876
intro 2804
intro 2805
mp 2237 876 2806
intro 2807
dne 2808
mp 2235 2803 2809
intro 2810
mp 229 876 876
intro 2812
intro 2813
mp 2237 876 2814
intro 2815
dne 2816
mp 229 2811 2817
intro 2818
mp 2238 2819 876
mp 2304 876 2820
intro 2821
gen 2822
mp 2240 2257 2823
intro 2824
dne 2825
gen 2826
gen 2827
gen 2828
gen 2829
mp 716 2223 2830
intro 2831
= 169 127
imp 2833 89
all 2834
imp 2835 89
imp 699 2478
imp 2836 2837
all 2838
all 2839
imp 2840 89
all 2841
imp 2842 89
imp 264 2843
all 2844
= 25 17
imp 2846 89
all 2847
imp 2848 89
spec 2844 5 876
spec 92 5 876
mp 2849 2850 2851
intro 2852
= 169 561
imp 2854 89
all 2855
imp 2856 89
imp 2857 2837
all 2858
all 2859
imp 2860 89
all 2861
imp 2862 89
imp 423 2863
imp 2844 2864
all 2865
= 2 17
imp 2867 89
all 2868
imp 2869 89
= 169 0
imp 2871 89
all 2872
imp 2873 89
imp 2874 651
all 2875
all 2876
imp 2877 89
all 2878
imp 2879 89
imp 2870 2880
ind 2844
= 512 2464
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
imp 2462 2887
imp 2888 89
= 0 318
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
imp 307 2894
imp 2895 89
imp 2889 2896
imp 2874 2897
all 2898
all 2899
spec 2878 0 876
= 169 17
imp 2902 89
all 2903
imp 2904 89
spec 181 5 876
= 665 0
imp 2907 89
all 2908
imp 2909 89
= 665 5
imp 2911 89
all 2912
imp 2913 89
imp 97 2914
imp 2910 2915
= 562 17
imp 2917 89
all 2918
imp 2919 89
= 562 5
imp 2921 89
all 2922
imp 2923 89
imp 108 2924
imp 2920 2925
all 2926
spec 125 6 876
spec 2927 0 2928
spec 2916 5 2929
mp 2874 2930 876
spec 97 5 876
mp 2870 2931 2932
mp 2905 2906 2933
intro 2934
dne 2935
intro 2936
intro 2937
gen 2938
gen 2939
mp 2900 2901 2940
intro 2941
intro 2942
mp 2881 2882 2943
mp 264 876 876
= 169 563
imp 2946 89
all 2947
imp 2948 89
imp 2291 535
imp 2949 2950
all 2951
all 2952
imp 2953 89
all 2954
imp 2955 89
= 519 2693
imp 2957 89
all 2958
imp 2959 89
imp 2960 89
imp 2691 2961
imp 2962 89
imp 2963 89
all 2964
imp 699 89
all 2966
imp 2967 89
= 804 318
imp 2969 89
all 2970
imp 2971 89
imp 2972 89
imp 307 2973
imp 2974 89
imp 2975 89
all 2976
imp 2977 89
all 2978
spec 335 364 876
spec 2979 127 2980
spec 2968 5 2981
= 169 926
imp 2983 89
all 2984
imp 2985 89
imp 2346 2562
imp 2986 2987
all 2988
all 2989
imp 2990 89
all 2991
imp 2992 89
= 169 763
imp 2994 89
all 2995
imp 2996 89
+ 768 17
= 5 2998
imp 2999 89
all 3000
imp 3001 89
imp 3002 89
imp 2997 3003
imp 3004 89
imp 2716 2562
imp 683 3006
all 3007
all 3008
imp 3009 89
imp 3005 3010
imp 3011 89
imp 3012 89
all 3013
= 216 364
imp 3015 89
all 3016
imp 3017 89
= 59 512
imp 3019 89
all 3020
imp 3021 89
imp 884 3022
imp 229 3023
all 3024
= 169 909
imp 3026 89
all 3027
imp 3028 89
+ 914 17
= 5 3030
imp 3031 89
all 3032
imp 3033 89
imp 3034 89
imp 3029 3035
imp 3036 89
= 512 2284
imp 3038 89
all 3039
imp 3040 89
imp 3041 89
imp 2282 3042
imp 3043 89
= 112 2284
imp 3045 89
all 3046
imp 3047 89
imp 3048 89
imp 2282 3049
imp 3050 89
imp 3044 3051
imp 2276 3052
all 3053
all 3054
imp 3055 89
imp 3037 3056
imp 3057 89
imp 3058 89
all 3059
imp 3060 89
imp 884 3061
imp 3025 3062
imp 3018 3063
= 216 512
imp 3065 89
all 3066
imp 3067 89
= 59 519
imp 3069 89
all 3070
imp 3071 89
imp 264 3072
imp 229 3073
all 3074
* 283 519
s 3076
= 169 3077
imp 3078 89
all 3079
imp 3080 89
* 1 3077
+ 3082 17
= 5 3083
imp 3084 89
all 3085
imp 3086 89
imp 3087 89
imp 3081 3088
imp 3089 89
= 519 2339
imp 3091 89
all 3092
imp 3093 89
imp 3094 89
imp 2337 3095
imp 3096 89
= 112 2339
imp 3098 89
all 3099
imp 3100 89
imp 3101 89
imp 2337 3102
imp 3103 89
imp 3097 3104
imp 511 3105
all 3106
all 3107
imp 3108 89
imp 3090 3109
imp 3110 89
imp 3111 89
all 3112
imp 3113 89
imp 2494 3114
imp 3075 3115
imp 3068 3116
all 3117
= 690 521
imp 3119 89
all 3120
imp 3121 89
imp 3122 89
imp 518 3123
imp 3124 89
imp 3125 535
imp 511 3126
all 3127
all 3128
imp 3129 89
imp 507 3130
imp 3131 89
imp 3132 89
all 3133
imp 3134 89
imp 264 3135
imp 500 3136
imp 493 3137
all 3138
all 3139
spec 551 5 876
spec 3140 112 3141
spec 3118 17 3142
spec 3064 1 3143
mp 359 3144 876
= 8 519
imp 3146 89
all 3147
imp 3148 89
imp 3149 3022
imp 229 3150
spec 3151 1 876
mp 229 3152 876
= 128 512
imp 3154 89
all 3155
imp 3156 89
= 25 364
imp 3158 89
all 3159
imp 3160 89
imp 2314 108
imp 3161 3162
spec 125 1 876
spec 124 112 3164
spec 3163 364 3165
mp 363 3166 876
mp 3157 3167 876
mp 2494 3153 3168
intro 3169
intro 3170
gen 3171
mp 371 3145 3172
= 1998 127
imp 3174 89
all 3175
imp 3176 89
= 25 690
imp 3178 89
all 3179
imp 3180 89
imp 2020 108
imp 3181 3182
spec 124 512 3164
spec 3183 112 3184
= 7 748
imp 3186 89
all 3187
imp 3188 89
+ 753 5
= 690 3190
imp 3191 89
all 3192
imp 3193 89
imp 3194 89
imp 3189 3195
imp 3196 89
= 8 690
imp 3198 89
all 3199
imp 3200 89
imp 3197 3201
= 8 804
imp 3203 89
all 3204
imp 3205 89
imp 2291 3206
all 3207
= 781 318
imp 3209 89
all 3210
imp 3211 89
imp 3212 89
imp 307 3213
imp 3214 89
= 8 781
imp 3216 89
all 3217
imp 3218 89
imp 3215 3219
all 3220
all 3221
spec 556 512 876
spec 3222 364 3223
spec 3208 17 3224
spec 3202 1 3225
mp 2963 3226 876
mp 3149 3185 3227
mp 3177 3228 876
mp 363 3173 3229
= 169 1500
imp 3231 89
all 3232
imp 3233 89
imp 2658 3051
imp 3234 3235
all 3236
all 3237
imp 3238 89
all 3239
imp 3240 89
spec 3239 1 876
= 5 364
imp 3243 89
= 512 806
imp 3245 89
all 3246
imp 3247 89
imp 3248 89
imp 803 3249
imp 3250 89
= 127 806
imp 3252 89
all 3253
imp 3254 89
imp 3255 89
imp 803 3256
imp 3257 89
imp 3251 3258
imp 780 3259
= 364 2339
imp 3261 89
all 3262
imp 3263 89
imp 3264 89
imp 2337 3265
imp 3266 89
imp 3097 3267
imp 2430 3268
all 3269
spec 3270 5 876
spec 3260 1 3271
mp 683 3272 876
imp 1125 3251
imp 780 3274
imp 1387 3097
imp 2430 3276
all 3277
spec 3278 5 876
spec 3275 1 3279
mp 683 3280 876
mp 2346 3281 876
mp 2716 3273 3282
intro 3283
= 25 512
imp 3285 89
all 3286
imp 3287 89
imp 1052 89
imp 3289 2914
imp 121 3290
spec 210 5 876
spec 3291 364 3292
= 665 6
imp 3294 89
all 3295
imp 3296 89
imp 3297 121
spec 252 5 876
spec 3298 364 3299
mp 2986 3300 876
mp 3288 3293 3301
mp 3244 3302 876
mp 683 3284 3303
mp 2562 876 3304
intro 3305
* 6 690
s 3307
= 169 3308
imp 3309 89
all 3310
imp 3311 89
* 1 3308
+ 3313 17
= 127 3314
imp 3315 89
all 3316
imp 3317 89
imp 3318 89
imp 3312 3319
imp 3320 89
= 1 17
refl 5
law 3323
subst 3322 5 364 876 3324
= 7 928
imp 3326 89
all 3327
imp 3328 89
+ 933 5
= 781 3330
imp 3331 89
all 3332
imp 3333 89
imp 3334 89
imp 3329 3335
imp 3336 89
* 1500 690
s 3338
= 7 3339
imp 3340 89
all 3341
imp 3342 89
* 1 3339
+ 3344 5
= 127 3345
imp 3346 89
all 3347
imp 3348 89
imp 3349 89
imp 3343 3350
imp 3351 89
= 562 928
imp 3353 89
all 3354
imp 3355 89
+ 933 127
= 781 3357
imp 3358 89
all 3359
imp 3360 89
imp 3361 89
imp 3356 3362
imp 3363 89
* 1500 781
s 3365
= 1167 3366
imp 3367 89
all 3368
imp 3369 89
* 1 3366
+ 3371 364
= 788 3372
imp 3373 89
all 3374
imp 3375 89
imp 3376 89
imp 3370 3377
imp 3378 89
= 7 3366
imp 3380 89
all 3381
imp 3382 89
+ 3371 5
= 788 3384
imp 3385 89
all 3386
imp 3387 89
imp 3388 89
imp 3383 3389
imp 3390 89
= 127 1
imp 3391 3392
imp 3379 3393
* 1577 788
s 3395
= 169 3396
imp 3397 89
all 3398
imp 3399 89
* 1 3396
+ 3401 17
= 823 3402
imp 3403 89
all 3404
imp 3405 89
imp 3406 89
imp 3400 3407
imp 3408 89
= 7 3396
imp 3410 89
all 3411
imp 3412 89
+ 3401 5
= 823 3414
imp 3415 89
all 3416
imp 3417 89
imp 3418 89
imp 3413 3419
imp 3420 89
imp 3421 104
imp 3409 3422
all 3423
spec 1270 364 1292
spec 3424 112 3425
spec 3394 1 3426
mp 3364 3427 876
mp 3337 3428 876
subst 3352 112 1 3429 876
intro 3430
* 6 781
s 3432
= 169 3433
imp 3434 89
all 3435
imp 3436 89
* 1 3433
+ 3438 17
= 788 3439
imp 3440 89
all 3441
imp 3442 89
imp 3443 89
imp 3437 3444
imp 3445 89
= 1 512
refl 364
law 3448
subst 3447 364 5 3325 3449
subst 3446 5 364 3450 876
mp 3337 3431 3451
subst 3321 364 5 3325 3452
mp 2562 876 3453
intro 3454
mp 3244 3306 3455
intro 3456
dne 3457
intro 3458
intro 3459
gen 3460
gen 3461
mp 2990 3242 3462
intro 3463
intro 3464
mp 3009 876 876
intro 3466
intro 3467
mp 3011 876 3468
intro 3469
dne 3470
mp 3009 3465 3471
intro 3472
mp 3005 876 876
intro 3474
intro 3475
mp 3011 876 3476
intro 3477
dne 3478
mp 3005 3473 3479
intro 3480
mp 3012 3481 876
mp 3241 876 3482
intro 3483
gen 3484
mp 3014 3230 3485
intro 3486
dne 3487
mp 2993 876 3488
intro 3489
gen 3490
mp 2965 2982 3491
intro 3492
dne 3493
mp 2956 876 3494
intro 3495
gen 3496
mp 2842 2945 3497
intro 3498
dne 3499
intro 3500
= 25 168
imp 3502 89
all 3503
imp 3504 89
imp 186 108
imp 3505 3506
spec 124 193 3164
spec 3507 17 3508
spec 102 1 876
mp 102 3509 3510
mp 423 3511 876
mp 264 3501 3512
intro 3513
intro 3514
gen 3515
mp 2866 2944 3516
mp 2845 2853 3517
intro 3518
intro 3519
intro 3520
gen 3521
gen 3522
gen 3523
gen 3524
mp 664 2832 3525
intro 3526
+ 470 5
= 3528 364
imp 3529 89
all 3530
imp 3531 89
imp 3532 89
imp 616 3533
imp 3534 89
+ 470 17
= 3536 364
imp 3537 89
all 3538
imp 3539 89
imp 3540 89
imp 460 3541
imp 3542 89
= 665 763
imp 3544 89
all 3545
imp 3546 89
* 763 1
+ 3548 112
= 3549 512
imp 3550 89
all 3551
imp 3552 89
imp 3553 89
imp 3547 3554
imp 3555 89
+ 3548 5
= 3557 512
imp 3558 89
all 3559
imp 3560 89
imp 3561 89
imp 767 3562
imp 3563 89
imp 3564 1052
imp 3556 3565
* 909 1
+ 3567 17
= 3568 519
imp 3569 89
all 3570
imp 3571 89
imp 3572 89
imp 3029 3573
imp 3574 89
+ 3567 5
= 3576 519
imp 3577 89
all 3578
imp 3579 89
imp 3580 89
imp 913 3581
imp 3582 89
imp 3583 104
imp 3575 3584
all 3585
= 587 690
imp 3587 89
all 3588
imp 3589 89
imp 3590 89
imp 586 3591
imp 3592 89
= 289 690
imp 3594 89
all 3595
imp 3596 89
imp 3597 89
imp 287 3598
imp 3599 89
imp 3600 104
imp 3593 3601
all 3602
all 3603
spec 606 127 876
spec 3604 302 3605
spec 3586 5 3606
spec 3566 1 3607
imp 776 3564
* 514 1
+ 3610 5
= 3611 519
imp 3612 89
all 3613
imp 3614 89
imp 3615 89
imp 518 3616
imp 3617 89
imp 528 3618
all 3619
= 690 318
imp 3621 89
all 3622
imp 3623 89
imp 3624 89
imp 307 3625
imp 3626 89
= 309 690
imp 3628 89
all 3629
imp 3630 89
imp 3631 89
imp 307 3632
imp 3633 89
imp 3627 3634
all 3635
all 3636
spec 611 127 876
spec 3637 112 3638
spec 3620 17 3639
spec 3609 5 3640
mp 469 3641 876
mp 3543 3608 3642
spec 3609 1 3640
mp 624 3644 876
mp 3535 3643 3645
intro 3646
intro 3647
gen 3648
gen 3649
gen 3650
gen 3651
gen 3652
mp 631 3527 3653
intro 3654
mp 307 876 876
intro 3656
intro 3657
mp 324 876 3658
intro 3659
dne 3660
mp 307 876 3661
mp 322 876 876
intro 3663
intro 3664
mp 324 876 3665
intro 3666
dne 3667
spec 3538 1 876
* 428 5
+ 3670 17
= 3671 1
= 1 364
refl 127
law 3674
subst 3673 127 318 876 3675
= 3671 42
= 470 461
spec 66 303 876
spec 3678 1 3679
refl 309
law 3681
subst 3677 308 317 3680 3682
subst 3672 318 127 3676 3683
mp 310 3669 3684
intro 3685
mp 3540 876 3686
intro 3687
gen 3688
mp 321 3668 3689
intro 3690
dne 3691
mp 313 3662 3692
intro 3693
intro 3694
gen 3695
gen 3696
gen 3697
gen 3698
mp 612 3655 3699
intro 3700
imp 573 89
all 3702
= 112 17
+ 568 17
= 569 3705
+ 1 127
= 3707 2616
= 127 112
imp 3708 3709
+ 1 364
= 3711 13
= 364 5
imp 3712 3713
all 3714
spec 46 112 876
spec 3715 17 3716
spec 3710 568 3717
* 563 17
+ 3719 127
= 3720 1
= 512 1
* 563 1
+ 3723 112
+ 3719 112
= 3724 3725
imp 264 1052
imp 121 3727
spec 214 5 876
spec 3728 1 3729
= 665 563
imp 3731 89
all 3732
imp 3733 89
= 562 926
imp 3735 89
all 3736
imp 3737 89
+ 2258 112
= 3739 512
+ 3723 127
= 3741 512
imp 3742 204
imp 3740 3743
imp 3738 3744
= 1167 1500
imp 3746 89
all 3747
imp 3748 89
+ 2412 127
= 3750 519
* 926 1
+ 3752 364
= 3753 519
imp 3754 204
imp 3751 3755
imp 3749 3756
all 3757
= 1462 1577
imp 3759 89
all 3760
imp 3761 89
+ 2625 364
= 3763 690
* 1500 1
+ 3765 17
= 3766 690
imp 3767 204
imp 3764 3768
imp 3762 3769
all 3770
all 3771
s 804
= 562 3773
imp 3774 89
all 3775
imp 3776 89
* 1577 5
+ 3778 112
= 3779 804
* 1577 1
+ 3781 17
= 3782 804
imp 3783 204
imp 3780 3784
imp 3777 3785
all 3786
all 3787
all 3788
= 569 781
= 572 781
imp 3791 204
imp 3790 3792
imp 567 3793
all 3794
all 3795
all 3796
all 3797
spec 581 364 876
spec 3798 127 3799
spec 3789 17 3800
spec 3772 112 3801
spec 3758 1 3802
spec 3745 5 3803
mp 3734 3804 876
mp 573 3805 876
mp 570 3806 876
mp 108 3730 3807
= 1167 926
imp 3809 89
all 3810
imp 3811 89
= 3720 512
= 3724 512
imp 3814 264
imp 3813 3815
imp 3812 3816
= 1462 1500
imp 3818 89
all 3819
imp 3820 89
+ 2412 364
= 3822 519
+ 3752 127
= 3824 519
imp 3825 204
imp 3823 3826
imp 3821 3827
all 3828
= 1542 1577
imp 3830 89
all 3831
imp 3832 89
+ 2625 512
= 3834 690
imp 3835 3768
imp 3833 3836
all 3837
all 3838
spec 3789 112 3800
spec 3839 17 3840
spec 3829 5 3841
spec 3817 1 3842
mp 567 3843 876
mp 570 3844 876
mp 573 3845 876
mp 204 3808 3846
subst 3322 5 1 3847 3324
subst 1057 1 5 3848 1157
refl 3705
law 3850
subst 3726 5 1 3849 3851
= 1 3739
refl 572
law 3854
subst 3853 572 364 876 3855
subst 3722 572 3705 3852 3856
subst 3721 364 3705 3857 876
mp 3706 3718 3858
mp 3704 876 3859
intro 3860
gen 3861
mp 3703 876 3862
intro 3863
dne 3864
mp 37 876 3865
intro 3866
gen 3867
mp 590 876 3868
intro 3869
dne 3870
intro 3871
mp 598 876 876
intro 3873
intro 3874
mp 600 876 3875
intro 3876
dne 3877
mp 598 3872 3878
intro 3879
mp 287 876 876
intro 3881
intro 3882
mp 600 876 3883
intro 3884
dne 3885
mp 287 3880 3886
intro 3887
mp 601 3888 876
intro 3889
mp 591 876 876
intro 3891
intro 3892
mp 593 876 3893
intro 3894
dne 3895
mp 591 3890 3896
intro 3897
mp 586 876 876
intro 3899
intro 3900
mp 593 876 3901
intro 3902
dne 3903
mp 586 3898 3904
intro 3905
mp 594 3906 876
intro 3907
intro 3908
gen 3909
gen 3910
gen 3911
gen 3912
mp 607 3701 3913
intro 3914
s 3720
+ 3916 1
= 3917 3720
imp 3918 89
all 3919
imp 3920 89
spec 181 569 876
+ 3739 1
= 3923 3720
imp 3924 89
all 3925
imp 3926 89
= 3917 3739
imp 3928 89
all 3929
imp 3930 89
* 926 112
+ 3932 364
s 3933
+ 3934 1
* 926 17
+ 3936 127
= 3935 3937
imp 3938 89
all 3939
imp 3940 89
+ 3937 1
= 3942 5
imp 3943 89
all 3944
imp 3945 89
= 3935 5
imp 3947 89
all 3948
imp 3949 89
imp 3946 3950
imp 3941 3951
* 1500 127
+ 3953 512
s 3954
+ 3955 1
= 3956 17
imp 3957 89
all 3958
imp 3959 89
= 3956 5
imp 3961 89
all 3962
imp 3963 89
imp 108 3964
imp 3960 3965
all 3966
s 569
spec 125 3968 876
spec 3967 572 3969
spec 3952 569 3970
+ 3719 563
+ 3972 1
= 3973 3739
imp 3974 89
all 3975
imp 3976 89
= 3917 3972
imp 3978 89
all 3979
imp 3980 89
+ 3932 926
= 3935 3982
imp 3983 89
all 3984
imp 3985 89
+ 3982 1
= 3987 5
imp 3988 89
all 3989
imp 3990 89
imp 3991 3950
imp 3986 3992
+ 568 561
spec 3967 3994 3969
spec 3993 572 3995
+ 3719 561
+ 3997 1
= 3998 3972
imp 3999 89
all 4000
imp 4001 89
= 3917 3997
imp 4003 89
all 4004
imp 4005 89
+ 3932 563
= 3935 4007
imp 4008 89
all 4009
imp 4010 89
+ 4007 1
= 4012 5
imp 4013 89
all 4014
imp 4015 89
imp 4016 3950
imp 4011 4017
+ 568 283
spec 3967 4019 3969
spec 4018 3994 4020
= 3968 4019
= 3916 1
imp 4023 3950
spec 110 3968 876
spec 4024 4019 4025
= 1 3997
addS 568 112
law 4028
refl 4019
law 4030
subst 4027 4019 3968 4029 4031
mp 4022 4026 4032
mp 4006 4021 4033
+ 3719 1
= 4035 3719
imp 4036 89
all 4037
imp 4038 89
+ 3932 1
= 4040 3932
imp 4041 89
all 4042
imp 4043 89
= 1167 5
imp 4045 89
all 4046
imp 4047 89
+ 3932 5
= 4012 4049
imp 4050 89
all 4051
imp 4052 89
imp 4048 4053
imp 4044 4054
+ 3953 1
= 4056 3953
imp 4057 89
all 4058
imp 4059 89
+ 3953 17
+ 4061 1
+ 3953 5
= 4062 4063
imp 4064 89
all 4065
imp 4066 89
imp 108 4067
imp 4060 4068
all 4069
* 1577 364
+ 4071 1
= 4072 112
imp 4073 89
all 4074
imp 4075 89
+ 4071 17
+ 4077 1
= 4078 135
imp 4079 89
all 4080
imp 4081 89
imp 108 4082
imp 4076 4083
all 4084
all 4085
spec 144 568 876
spec 4086 568 4087
spec 4070 283 4088
spec 4055 561 4089
spec 92 568 876
mp 4039 4090 4091
mp 567 4092 876
mp 4002 4034 4093
mp 3981 3996 4094
+ 2258 1
= 4096 3739
imp 4097 89
all 4098
imp 4099 89
= 3973 2258
imp 4101 89
all 4102
imp 4103 89
= 3987 3936
imp 4105 89
all 4106
imp 4107 89
+ 3936 1
= 4109 5
imp 4110 89
all 4111
imp 4112 89
imp 4113 3991
imp 4108 4114
+ 3953 1500
+ 4116 1
= 4117 17
imp 4118 89
all 4119
imp 4120 89
= 4117 5
imp 4122 89
all 4123
imp 4124 89
imp 108 4125
imp 4121 4126
all 4127
spec 125 3994 876
spec 4128 571 4129
spec 4115 572 4130
* 563 168
+ 4132 1
= 4133 2258
imp 4134 89
all 4135
imp 4136 89
= 3973 4132
imp 4138 89
all 4139
imp 4140 89
* 926 283
= 3987 4142
imp 4143 89
all 4144
imp 4145 89
+ 4142 1
= 4147 5
imp 4148 89
all 4149
imp 4150 89
imp 4151 3991
imp 4146 4152
* 561 6
spec 4128 4154 4129
spec 4153 571 4155
= 3994 4154
= 3972 1
imp 4158 3991
spec 110 3994 876
spec 4159 4154 4160
= 1 4132
mulS 561 5
law 4163
refl 4154
law 4165
subst 4162 4154 3994 4164 4166
mp 4157 4161 4167
mp 4141 4156 4168
= 1167 563
imp 4170 89
all 4171
imp 4172 89
= 1462 926
imp 4174 89
all 4175
imp 4176 89
= 4147 2412
imp 4178 89
all 4179
imp 4180 89
imp 2914 4181
imp 4177 4182
= 1542 1500
imp 4184 89
all 4185
imp 4186 89
* 1500 17
+ 4188 1
= 4189 2625
imp 4190 89
all 4191
imp 4192 89
imp 108 4193
imp 4187 4194
all 4195
+ 1577 1
= 4197 112
imp 4198 89
all 4199
imp 4200 89
* 1577 17
+ 4202 1
= 4203 148
imp 4204 89
all 4205
imp 4206 89
imp 108 4207
imp 4201 4208
all 4209
all 4210
spec 157 561 876
spec 4211 561 4212
spec 4196 6 4213
spec 4183 1 4214
spec 92 561 876
mp 4173 4215 4216
mp 186 4217 876
mp 4137 4169 4218
mp 4104 4131 4219
= 572 572
spec 4098 17 876
mp 4221 4222 3855
intro 4223
mp 4100 4220 4224
mp 3977 4095 4225
mp 3931 3971 4226
= 572 569
= 3739 1
imp 4229 3946
spec 110 572 876
spec 4230 569 4231
= 1 3720
refl 569
law 4234
subst 4233 569 364 876 4235
subst 4229 364 569 4236 876
mp 4228 4232 4237
mp 3927 4227 4238
mp 3921 3922 4239
intro 4240
imp 204 89
spec 559 1 876
spec 558 5 4243
mp 4242 4244 876
mp 186 4241 4245
intro 4246
dne 4247
intro 4248
intro 4249
intro 4250
gen 4251
gen 4252
gen 4253
gen 4254
gen 4255
gen 4256
mp 582 3915 4257
intro 4258
imp 1057 89
spec 210 1 876
spec 209 5 4261
imp 272 264
spec 206 5 876
spec 4263 1 4264
mp 200 4265 876
mp 204 4262 4266
imp 1052 121
spec 110 5 876
spec 4268 1 4269
subst 1057 1 5 876 1157
mp 104 4270 4271
mp 108 876 4272
intro 4273
mp 4260 4267 4274
intro 4275
gen 4276
gen 4277
mp 560 4259 4278
intro 4279
+ 5 317
= 4281 127
spec 3159 317 876
* 5 428
+ 17 4284
= 4285 1
spec 1879 317 1880
subst 4286 318 127 3676 4287
mp 4282 4283 4288
intro 4289
mp 3161 876 4290
intro 4291
gen 4292
mp 321 3668 4293
intro 4294
dne 4295
intro 4296
gen 4297
gen 4298
gen 4299
gen 4300
mp 557 4280 4301
intro 4302
= 7 127
imp 4304 89
all 4305
imp 4306 89
* 6 364
s 4308
* 4309 1
* 763 17
s 4311
= 4310 4312
imp 4313 89
all 4314
imp 4315 89
imp 4307 4316
all 4317
imp 4318 89
all 4319
imp 204 368
imp 229 4321
all 4322
* 6 512
s 4324
* 4325 1
* 2687 17
s 4327
= 4326 4328
imp 4329 89
all 4330
imp 4331 89
imp 423 4332
all 4333
imp 4334 89
all 4335
imp 4336 89
imp 4323 4337
imp 359 4338
spec 442 17 876
spec 4339 5 4340
mp 493 4341 876
mp 500 4342 876
+ 768 112
= 5 4344
imp 4345 89
all 4346
imp 4347 89
imp 4348 89
imp 3547 4349
imp 4350 89
imp 699 2562
imp 683 4352
all 4353
all 4354
imp 4355 89
imp 4351 4356
imp 4357 89
imp 4358 89
all 4359
imp 4360 89
s 3670
* 427 364
+ 4363 17
* 4362 4364
+ 364 4365
= 4366 462
imp 4367 89
all 4368
imp 4369 89
imp 4370 89
imp 460 4371
imp 4372 89
* 909 112
s 4374
* 908 519
+ 4376 127
* 4375 4377
+ 519 4378
= 4379 521
imp 4380 89
all 4381
imp 4382 89
imp 4383 89
imp 518 4384
imp 4385 89
imp 528 4386
imp 511 4387
all 4388
all 4389
imp 4390 89
imp 4373 4391
imp 4392 89
s 308
* 302 127
+ 4395 5
* 4394 4396
+ 127 4397
spec 4359 4398 876
= 25 427
imp 4400 89
all 4401
imp 4402 89
imp 121 3297
spec 175 5 876
spec 4404 302 4405
= 128 427
imp 4407 89
all 4408
imp 4409 89
= 25 127
imp 4411 89
all 4412
imp 4413 89
= 113 364
imp 4415 89
all 4416
imp 4417 89
imp 2314 121
imp 4418 4419
= 128 17
imp 4421 89
all 4422
imp 4423 89
imp 108 635
imp 4424 4425
all 4426
spec 125 5 876
spec 4427 112 4428
spec 4420 302 4429
mp 4414 4430 876
* 51 127
+ 4432 1
= 4433 427
imp 4434 89
all 4435
imp 4436 89
= 128 4432
imp 4438 89
all 4439
imp 4440 89
= 885 732
imp 4442 89
all 4443
imp 4444 89
+ 732 1
= 4446 5
imp 4447 89
all 4448
imp 4449 89
imp 4450 2314
imp 4445 4451
= 1989 17
imp 4453 89
all 4454
imp 4455 89
imp 108 2321
imp 4456 4457
all 4458
* 51 112
spec 125 112 876
spec 4459 4460 4461
spec 4452 302 4462
= 112 4460
imp 3392 2314
spec 110 112 876
spec 4465 4460 4466
= 1 4432
spec 56 112 876
refl 4460
law 4470
subst 4468 4460 112 4469 4471
mp 4464 4467 4472
mp 4441 4463 4473
= 216 283
imp 4475 89
all 4476
imp 4477 89
= 216 561
imp 4479 89
all 4480
imp 4481 89
= 4446 568
imp 4483 89
all 4484
imp 4485 89
imp 2314 4486
imp 4482 4487
= 216 563
imp 4489 89
all 4490
imp 4491 89
* 51 17
+ 4493 1
= 4494 2258
imp 4495 89
all 4496
imp 4497 89
imp 108 4498
imp 4492 4499
all 4500
= 4494 148
imp 4502 89
all 4503
imp 4504 89
imp 108 4505
imp 493 4506
all 4507
all 4508
spec 157 51 876
spec 4509 168 4510
spec 4501 112 4511
spec 4488 112 4512
spec 220 17 876
mp 4478 4513 4514
mp 964 4515 966
mp 4437 4474 4516
mp 4410 4431 4517
mp 4403 4406 4518
mp 460 876 4519
* 1 4396
+ 4521 127
* 4522 303
+ 4523 5
= 4398 4524
spec 4368 4522 876
s 470
* 4527 4364
+ 364 4528
* 1 4364
+ 4530 364
* 4531 428
+ 4532 17
= 4529 4533
s 3548
* 762 512
+ 4536 5
* 4535 4537
+ 512 4538
* 1 4537
+ 4540 512
* 4541 763
+ 4542 5
= 4539 4543
all 4544
s 3567
* 908 17
+ 4547 5
* 4546 4548
+ 17 4549
* 1 4548
+ 4551 17
* 4552 909
+ 4553 5
= 4550 4554
all 4555
all 4556
spec 455 302 876
spec 4557 127 4558
spec 4545 5 4559
spec 4534 1 4560
mp 4525 4526 4561
intro 4562
mp 4370 4520 4563
intro 4564
mp 4373 876 4565
= 3610 4378
imp 4567 89
all 4568
imp 4569 89
= 690 3083
imp 4571 89
all 4572
imp 4573 89
imp 4574 89
imp 3081 4575
imp 4576 89
* 3077 1
= 4578 5
imp 4579 89
all 4580
imp 4581 89
= 1705 3083
imp 4583 89
all 4584
imp 4585 89
imp 4586 89
imp 3081 4587
imp 4588 89
imp 4582 4589
imp 4577 4590
+ 4536 112
* 4312 4592
* 561 690
s 4594
= 169 4595
imp 4596 89
all 4597
imp 4598 89
* 1 4595
+ 4600 17
= 804 4601
imp 4602 89
all 4603
imp 4604 89
imp 4605 89
imp 4599 4606
imp 4607 89
* 4595 1
= 4609 5
imp 4610 89
all 4611
imp 4612 89
= 1902 4601
imp 4614 89
all 4615
imp 4616 89
imp 4617 89
imp 4599 4618
imp 4619 89
imp 4613 4620
imp 4608 4621
all 4622
= 169 2724
imp 4624 89
all 4625
imp 4626 89
+ 2729 17
= 781 4628
imp 4629 89
all 4630
imp 4631 89
imp 4632 89
imp 4627 4633
imp 4634 89
* 2724 1
= 4636 5
imp 4637 89
all 4638
imp 4639 89
+ 781 5
= 4641 4628
imp 4642 89
all 4643
imp 4644 89
imp 4645 89
imp 4627 4646
imp 4647 89
imp 4640 4648
imp 4635 4649
all 4650
all 4651
= 788 462
imp 4653 89
all 4654
imp 4655 89
imp 4656 89
imp 460 4657
imp 4658 89
+ 788 5
= 4660 462
imp 4661 89
all 4662
imp 4663 89
imp 4664 89
imp 460 4665
imp 4666 89
imp 474 4667
imp 4659 4668
all 4669
all 4670
all 4671
spec 488 512 876
spec 4672 364 4673
spec 4652 5 4674
spec 4623 1 4675
spec 4591 4593 4676
mp 528 4677 876
= 3610 4375
imp 4679 89
all 4680
imp 4681 89
* 943 127
s 4683
= 4578 4684
imp 4685 89
all 4686
imp 4687 89
* 4684 5
= 4578 4689
imp 4690 89
all 4691
imp 4692 89
imp 4688 4693
= 4609 17
imp 4695 89
all 4696
imp 4697 89
= 4609 69
imp 4699 89
all 4700
imp 4701 89
imp 4698 4702
all 4703
spec 249 4309 876
spec 4704 4312 4705
spec 4694 4592 4706
= 7 512
imp 4708 89
all 4709
imp 4710 89
* 6 519
s 4712
* 4713 1
= 4714 4684
imp 4715 89
all 4716
imp 4717 89
imp 4711 4718
spec 4719 5 876
mp 511 4720 876
mp 4682 4707 4721
mp 4570 4678 4722
intro 4723
intro 4724
gen 4725
gen 4726
mp 4390 4566 4727
intro 4728
mp 4393 4399 4729
intro 4730
mp 4361 876 4731
intro 4732
gen 4733
mp 4320 4343 4734
intro 4735
dne 4736
intro 4737
intro 4738
intro 4739
gen 4740
gen 4741
gen 4742
gen 4743
mp 552 4303 4744
intro 4745
mp 460 876 876
intro 4747
intro 4748
mp 468 876 4749
intro 4750
dne 4751
mp 460 876 4752
mp 466 876 876
intro 4754
intro 4755
mp 468 876 4756
intro 4757
dne 4758
+ 512 17
= 4760 4344
imp 4761 89
all 4762
imp 4763 89
= 3548 17
imp 4765 89
all 4766
+ 519 112
+ 914 127
= 4768 4769
imp 4770 89
all 4771
imp 4772 89
* 8 763
+ 4774 112
= 4760 4775
spec 4771 8 876
* 18 909
+ 4778 127
= 2616 4779
* 5 763
+ 4781 112
= 1 519
refl 512
law 4784
subst 4783 512 4782 876 4785
* 17 909
+ 4787 127
+ 4788 1
= 4789 4779
* 909 5
= 1 4791
refl 3548
law 4793
subst 4792 3548 17 876 4794
subst 1927 17 3548 4795 2036
+ 4788 4791
= 4797 1
* 127 364
* 1 4799
* 1 364
* 5 4799
* 5 364
+ 4803 112
+ 4802 4804
+ 5 4805
+ 4801 4806
+ 4800 4807
+ 1 4808
= 1 4779
= 4779 1
+ 4802 4803
+ 5 4812
+ 4801 4813
+ 4800 4814
+ 1 4815
+ 4816 112
* 364 512
* 5 4818
* 5 512
* 17 4818
* 17 512
+ 4821 4822
+ 17 4823
+ 4820 4824
+ 4819 4825
+ 5 4826
+ 4827 127
= 4828 1
+ 4815 112
+ 1 4830
+ 4826 127
+ 5 4832
= 4833 8
= 4832 1
+ 4814 112
+ 4800 4836
+ 4825 127
+ 4819 4838
+ 4819 1
= 4839 4840
= 4838 1
+ 4813 112
+ 4801 4843
+ 4824 127
+ 4820 4845
+ 4820 1
= 4846 4847
= 4845 1
+ 4812 112
+ 5 4850
+ 4823 127
+ 17 4852
= 4853 25
+ 4823 1
+ 4822 1
+ 4821 4856
= 4855 4857
* 512 519
* 112 4859
+ 4860 5
+ 4861 1
+ 4860 8
= 4862 4863
all 4864
spec 23 4802 876
spec 4865 4803 4866
spec 4858 112 4867
refl 4851
law 4869
subst 4854 4850 4805 4868 4870
+ 4824 1
+ 17 4855
= 4872 4873
spec 1913 4812 1914
spec 4874 112 4875
subst 4849 4851 4806 4871 4876
refl 4844
law 4878
subst 4848 4843 4806 4877 4879
+ 4825 1
+ 4820 4872
= 4881 4882
* 17 519
+ 4884 5
+ 4885 1
+ 4884 8
= 4886 4887
all 4888
spec 23 4801 876
spec 4889 4813 4890
spec 4883 112 4891
subst 4842 4844 4807 4880 4892
refl 4837
law 4894
subst 4841 4836 4807 4893 4895
+ 4826 1
+ 4819 4881
= 4897 4898
* 17 4859
+ 4900 5
+ 4901 1
+ 4900 8
= 4902 4903
all 4904
spec 23 4800 876
spec 4905 4814 4906
spec 4899 112 4907
subst 4835 4837 4808 4896 4908
refl 4831
law 4910
subst 4834 4830 4808 4909 4911
+ 4827 1
+ 5 4897
= 4913 4914
spec 23 1 876
spec 22 4815 4916
spec 4915 112 4917
subst 4829 4831 4809 4912 4918
= 4779 3707
= 4778 1
+ 4799 364
+ 51 4922
* 13 4923
+ 4818 512
+ 51 4925
* 1853 4926
= 4927 1
+ 4800 4801
+ 1 4929
+ 4930 4813
+ 4819 4820
+ 5 4932
+ 4933 4824
= 4934 1
+ 4929 4813
+ 1 4936
+ 4932 4824
+ 5 4938
= 4939 8
+ 4932 1
+ 4819 4847
= 4941 4942
spec 4905 4801 4906
spec 4943 4813 4944
refl 4937
law 4946
subst 4940 4936 4815 4945 4947
+ 4933 1
+ 5 4941
= 4949 4950
spec 22 4929 4916
spec 4951 4813 4952
subst 4935 4937 4816 4948 4953
* 1 4923
* 5 4923
+ 4955 4956
* 5 4926
* 17 4926
+ 4958 4959
= 4960 1
+ 4930 4956
+ 4933 4959
= 4963 4949
= 4959 1
* 5 51
* 5 4922
+ 4966 4967
* 17 51
* 17 4925
+ 4969 4970
= 4971 1
+ 5 4967
+ 17 4970
= 4974 25
+ 4818 1
* 17 4976
+ 4821 70
= 4977 4978
* 112 8
+ 148 238
= 4980 4981
all 4982
spec 74 5 876
spec 4983 4799 4984
spec 4979 364 4985
refl 4973
law 4987
subst 4975 4967 4812 4986 4988
+ 1 4970
= 4971 4990
spec 53 5 876
refl 4968
law 4993
subst 4991 4966 5 4992 4994
subst 4972 4973 4813 4989 4995
* 17 216
+ 4969 70
= 4997 4998
spec 4983 51 4984
spec 4999 4922 5000
subst 4965 4968 4813 4996 5001
refl 4962
law 5003
subst 4964 4956 4813 5002 5004
+ 1 4959
= 4960 5006
= 4958 1
* 1 4922
+ 52 5009
* 5 4925
+ 4966 5011
= 5012 1
+ 1 5009
+ 5 5011
= 5015 8
* 5 4976
+ 4819 59
= 5017 5018
spec 74 1 876
spec 73 4799 5020
spec 5019 364 5021
refl 5014
law 5023
subst 5016 5009 4929 5022 5024
+ 1 5011
= 5012 5026
spec 53 1 876
refl 5010
law 5029
subst 5027 52 1 5028 5030
subst 5013 5014 4930 5025 5031
* 5 216
+ 4966 59
= 5033 5034
spec 73 51 5020
spec 5035 4922 5036
subst 5008 5010 4930 5032 5037
refl 4957
law 5039
subst 5007 4955 4930 5038 5040
subst 4961 4962 4931 5005 5041
* 1853 1
+ 59 70
= 5043 5044
spec 80 1 876
spec 79 5 5046
spec 5045 4923 5047
subst 4928 4957 4931 5042 5048
subst 4928 4931 4816 4954 5049
* 13 763
* 1853 909
= 5052 5043
= 909 1
+ 4922 51
+ 4925 51
= 5056 1
+ 51 364
+ 4799 5058
+ 4818 216
+ 51 4976
= 5060 5061
+ 4859 8
+ 4859 1
+ 5 5064
= 5063 5065
all 5066
spec 34 4799 876
spec 5067 51 5068
spec 5062 364 5069
+ 364 51
+ 4799 5071
+ 512 51
+ 4818 5073
= 5074 4976
+ 1 512
= 1989 5076
spec 15 364 876
spec 5077 51 5078
refl 5072
law 5080
subst 5075 5071 5058 5079 5081
+ 4925 1
+ 4818 1989
= 5083 5084
+ 4859 5
+ 5086 1
= 5087 5063
all 5088
spec 23 4799 876
spec 5089 364 5090
spec 5085 51 5091
subst 5057 5072 5059 5082 5092
subst 5057 5059 4923 5070 5093
s 4922
= 1 5056
+ 4922 0
s 5097
+ 4925 0
s 5099
= 5100 193
add0 4922
law 5102
refl 5098
law 5104
subst 5101 5097 4922 5103 5105
addS 4922 0
law 5107
subst 5057 5098 5095 5106 5108
refl 5055
law 5110
subst 5096 5055 5095 5109 5111
= 909 193
= 908 1
+ 51 127
* 5115 364
* 5058 512
= 5117 1
+ 364 4799
spec 5077 4799 5078
+ 732 4799
* 51 512
+ 5122 4818
+ 1 4818
= 5123 5124
spec 56 364 876
refl 5121
law 5127
subst 5125 732 364 5126 5128
* 5058 1
* 364 1
+ 55 5131
= 5130 5132
+ 51 5
* 5134 1
+ 55 59
= 5135 5136
all 5137
spec 80 51 876
spec 5138 127 5139
spec 5133 364 5140
subst 5118 5121 5119 5129 5141
subst 5118 5119 4922 5120 5142
* 1 512
= 908 5144
= 563 1
+ 127 51
= 885 3711
spec 15 127 876
spec 5148 51 5149
= 1 5071
= 5071 1
s 1054
s 1055
= 5154 193
refl 5153
law 5156
subst 5155 1054 127 1164 5157
addS 127 0
law 5159
subst 5152 5153 561 5158 5160
refl 5147
law 5162
subst 5151 5147 561 5161 5163
subst 5146 5147 5115 5150 5164
refl 762
law 5166
subst 5145 561 5115 5165 5167
subst 5114 5116 4922 5143 5168
refl 763
law 5170
subst 5113 762 4922 5169 5171
subst 5054 5095 5055 5112 5172
subst 5054 5055 4923 5094 5173
refl 5051
law 5175
subst 5053 763 4923 5174 5176
= 4778 914
refl 4774
law 5179
subst 5178 8 13 1881 5180
subst 4921 5051 4924 5177 5181
subst 4921 4924 4816 5050 5182
refl 4775
law 5184
subst 4920 4774 4816 5183 5185
subst 4811 4817 4809 4919 5186
subst 4810 4775 4809 5187 5185
+ 4806 4930
+ 4822 127
+ 4821 5190
+ 17 5191
+ 5192 4933
= 5193 1
+ 4801 4805
+ 4800 5195
+ 1 5196
+ 5 5197
+ 4820 5191
+ 4819 5199
+ 5 5200
+ 17 5201
= 5202 1
+ 5 5196
+ 1 5204
+ 17 5200
+ 5 5206
= 5207 8
= 5206 1
+ 5 5195
+ 4800 5210
+ 17 5199
+ 4819 5212
= 5213 4840
+ 17 4847
+ 4820 25
= 5215 5216
spec 1896 4801 1897
spec 5217 4805 5218
refl 5211
law 5220
subst 5214 5210 4807 5219 5221
+ 17 4840
+ 4819 25
= 5223 5224
spec 1896 4800 1897
spec 5225 5195 5226
subst 5209 5211 4808 5222 5227
refl 5205
law 5229
subst 5208 5204 4808 5228 5230
spec 32 5196 1898
subst 5203 5205 4809 5231 5232
+ 4805 4930
+ 5 5234
+ 5191 4933
+ 17 5236
= 5237 25
= 5236 1
+ 4801 4804
+ 4800 5240
+ 1 5241
+ 4802 5242
+ 4820 5190
+ 4819 5244
+ 5 5245
+ 4821 5246
= 5247 1
+ 4802 5241
+ 1 5249
+ 4821 5245
+ 5 5251
= 5252 8
= 5251 1
+ 4802 5240
+ 4800 5255
+ 4821 5244
+ 4819 5257
= 5258 4840
+ 4821 4847
+ 4821 1
+ 4820 5261
= 5260 5262
+ 4860 1
+ 5 5264
= 4863 5265
all 5266
spec 34 4802 876
spec 5267 4801 5268
spec 5263 4804 5269
refl 5256
law 5271
subst 5259 5255 5195 5270 5272
+ 4821 4840
+ 4819 5261
= 5274 5275
spec 5267 4800 5268
spec 5276 5240 5277
subst 5254 5256 5196 5273 5278
refl 5250
law 5280
subst 5253 5249 5196 5279 5281
+ 4821 8
+ 5 5261
= 5283 5284
spec 5267 1 5268
spec 5285 5241 5286
subst 5248 5250 5197 5282 5287
+ 4804 4930
+ 4802 5289
+ 5190 4933
+ 4821 5291
= 5292 5261
= 5291 1
+ 4801 112
+ 4800 5295
+ 1 5296
+ 4803 5297
+ 4820 127
+ 4819 5299
+ 5 5300
+ 4822 5301
= 5302 1
+ 4803 5296
+ 1 5304
+ 4822 5300
+ 5 5306
= 5307 8
= 5306 1
+ 4803 5295
+ 4800 5310
+ 4822 5299
+ 4819 5312
= 5313 4840
+ 4822 4847
+ 4820 4856
= 5315 5316
* 112 519
+ 5318 8
+ 5318 1
+ 5 5320
= 5319 5321
all 5322
spec 34 4803 876
spec 5323 4801 5324
spec 5317 112 5325
refl 5311
law 5327
subst 5314 5310 5240 5326 5328
+ 4822 4840
+ 4819 4856
= 5330 5331
spec 5323 4800 5324
spec 5332 5295 5333
subst 5309 5311 5241 5329 5334
refl 5305
law 5336
subst 5308 5304 5241 5335 5337
+ 4822 8
+ 5 4856
= 5339 5340
spec 5323 1 5324
spec 5341 5296 5342
subst 5303 5305 5242 5338 5343
+ 112 4930
+ 4803 5345
+ 127 4933
+ 4822 5347
= 5348 4856
= 5347 1
+ 112 4929
+ 1 5351
+ 127 4932
+ 5 5353
= 5354 8
= 5353 1
+ 112 4801
+ 4800 5357
+ 127 4820
+ 4819 5359
= 5360 4840
= 128 3707
spec 15 112 876
spec 5362 4801 5363
refl 5358
law 5365
subst 5361 5357 5295 5364 5366
+ 127 4840
+ 4819 128
= 5368 5369
+ 364 8
+ 5 885
= 5371 5372
all 5373
spec 34 112 876
spec 5374 4800 5375
spec 5370 4801 5376
subst 5356 5358 5296 5367 5377
refl 5352
law 5379
subst 5355 5351 5296 5378 5380
+ 127 8
+ 5 128
= 5382 5383
spec 5374 1 5375
spec 5384 4929 5385
subst 5350 5352 5297 5381 5386
refl 5346
law 5388
subst 5349 5345 5297 5387 5389
+ 5190 1
+ 4822 128
= 5391 5392
+ 5318 5
+ 5394 1
= 5395 5319
all 5396
spec 23 4803 876
spec 5397 112 5398
spec 5393 4930 5399
subst 5294 5346 5298 5390 5400
subst 5294 5298 5242 5344 5401
refl 5290
law 5403
subst 5293 5289 5242 5402 5404
+ 5191 1
+ 4821 5391
= 5406 5407
spec 4865 4804 4866
spec 5408 4930 5409
subst 5239 5290 5243 5405 5410
subst 5239 5243 5197 5288 5411
refl 5235
law 5413
subst 5238 5234 5197 5412 5414
+ 5192 1
+ 17 5406
= 5416 5417
spec 1913 4805 1914
spec 5418 4930 5419
subst 5194 5235 5198 5415 5420
subst 5194 5198 4809 5233 5421
+ 4806 3548
+ 5192 4791
= 5424 5416
= 4791 1
* 4923 1
* 4926 5
= 5428 1
* 4922 1
+ 55 5430
* 51 5
* 4925 5
+ 5432 5433
= 5434 1
+ 1 5430
+ 5 5433
= 5437 8
= 5433 1
* 4799 1
+ 5440 5131
* 4818 5
* 512 5
+ 5442 5443
= 5444 1
+ 4800 5131
+ 4819 5443
= 5447 4840
* 512 1
= 5449 5144
spec 66 364 876
spec 5450 1 5451
refl 5446
law 5453
subst 5448 5131 4801 5452 5454
+ 1 5443
= 5444 5456
= 5442 1
* 127 4801
* 364 4820
= 5460 1
* 1 127
* 5462 364
* 4803 1
* 5 5131
= 5464 5465
spec 86 1 876
spec 85 127 5467
spec 5466 364 5468
* 127 1
* 5470 364
* 364 5
* 5472 512
= 5473 5144
= 5131 4801
spec 66 127 876
spec 5475 1 5476
refl 5471
law 5478
subst 5474 5470 5462 5477 5479
= 1 5473
* 5472 1
* 364 59
= 5482 5483
* 5443 1
* 512 59
= 5485 5486
all 5487
spec 86 127 876
spec 5488 1 5489
spec 5484 364 5490
subst 5481 5471 5459 5491 5479
subst 5461 5471 5463 5480 5492
subst 5461 5463 4800 5469 5493
* 127 5131
* 364 5443
= 5496 5131
refl 5495
law 5498
subst 5497 5131 4801 5452 5499
* 4818 1
* 364 5449
= 5501 5502
spec 5488 364 5489
spec 5503 1 5504
subst 5458 5495 5459 5500 5505
subst 5458 5459 4800 5494 5506
refl 5441
law 5508
subst 5457 5440 4800 5507 5509
subst 5445 5446 4929 5455 5510
* 4925 1
+ 5501 5449
= 5512 5513
* 5086 1
* 4859 1
+ 5516 59
= 5515 5517
all 5518
spec 80 4799 876
spec 5519 364 5520
spec 5514 1 5521
subst 5439 5441 4929 5511 5522
refl 5436
law 5524
subst 5438 5430 4929 5523 5525
+ 1 5433
= 5434 5527
spec 56 1 876
refl 5431
law 5530
subst 5528 55 1 5529 5531
subst 5435 5436 4930 5526 5532
* 4926 1
+ 55 5512
= 5534 5535
spec 5138 4922 5139
spec 5536 1 5537
subst 5429 5431 4930 5533 5538
= 4791 64
subst 5540 763 4923 5174 4794
subst 5426 5427 4930 5539 5541
refl 5423
law 5543
subst 5425 3548 4930 5542 5544
+ 1 4791
= 4797 5546
= 4788 1
= 4788 3707
= 4787 1
= 4787 70
refl 4781
law 5552
subst 5551 763 4923 5174 5553
subst 5550 4956 4813 5002 5554
refl 4782
law 5556
subst 5549 4781 4813 5555 5557
subst 5548 4843 4806 4877 5558
+ 4782 3548
refl 5560
law 5561
subst 5547 4782 4806 5559 5562
subst 4798 5423 5189 5545 5563
subst 4798 5189 4809 5422 5564
subst 4798 4809 4775 5188 5565
subst 4790 3548 17 4796 5566
subst 4780 4782 512 4786 5567
mp 4776 4777 5568
intro 5569
mp 4773 876 5570
intro 5571
gen 5572
mp 4767 876 5573
intro 5574
dne 5575
mp 4764 876 5576
intro 5577
gen 5578
mp 465 4759 5579
intro 5580
dne 5581
mp 479 4753 5582
intro 5583
intro 5584
intro 5585
gen 5586
gen 5587
gen 5588
gen 5589
gen 5590
mp 489 4746 5591
intro 5592
* 127 112
+ 5594 17
* 666 5595
+ 112 5596
= 5597 1
* 5 112
* 1 5599
* 17 112
* 1 5601
* 112 112
* 17 5603
* 1 5604
+ 17 5601
+ 5 5606
+ 5605 5607
+ 5602 5608
+ 5600 5609
+ 64 5610
* 5 5595
+ 5612 112
* 5613 561
+ 5614 17
= 1 5615
= 5615 1
+ 5605 5606
+ 5602 5618
+ 5600 5619
+ 64 5620
+ 5621 5
* 5 17
* 17 127
* 5 5624
* 112 127
* 5 5626
* 127 127
* 112 5628
* 5 5629
+ 112 5626
+ 5630 5631
+ 5627 5632
+ 5625 5633
+ 5623 5634
+ 5635 17
= 5636 1
+ 5620 5
+ 64 5638
+ 5634 17
+ 5623 5640
+ 5623 1
= 5641 5642
= 5640 1
+ 5619 5
+ 5600 5645
+ 5633 17
+ 5625 5647
+ 5625 1
= 5648 5649
= 5647 1
+ 5618 5
+ 5602 5652
+ 5632 17
+ 5627 5654
+ 5627 1
= 5655 5656
= 5654 1
+ 5606 5
+ 5605 5659
+ 5631 17
+ 5630 5661
+ 5630 1
= 5662 5663
= 5661 1
+ 5 5601
+ 17 5666
+ 112 25
+ 17 113
= 5668 5669
all 5384
spec 34 17 876
spec 5671 5 5672
spec 5670 5601 5673
+ 5601 5
+ 17 5675
+ 5626 17
+ 112 5677
= 5678 113
+ 5626 1
+ 1 5626
= 5680 5681
spec 15 5601 876
spec 5682 5 5683
refl 5676
law 5685
subst 5679 5675 5666 5684 5686
+ 5631 1
+ 112 5680
= 5688 5689
+ 1497 1
= 5691 5382
all 5692
spec 23 17 876
spec 5693 5601 5694
spec 5690 5 5695
subst 5665 5676 5667 5687 5696
subst 5665 5667 5607 5674 5697
refl 5660
law 5699
subst 5664 5659 5607 5698 5700
+ 5632 1
+ 5630 5688
= 5702 5703
* 364 364
* 127 5705
* 17 5706
+ 5707 5
+ 5708 1
+ 5707 8
= 5709 5710
all 5711
spec 23 5605 876
spec 5712 5606 5713
spec 5704 5 5714
subst 5658 5660 5608 5701 5715
refl 5653
law 5717
subst 5657 5652 5608 5716 5718
+ 5633 1
+ 5627 5702
= 5720 5721
* 17 4799
+ 5723 5
+ 5724 1
+ 5723 8
= 5725 5726
all 5727
spec 23 5602 876
spec 5728 5618 5729
spec 5722 5 5730
subst 5651 5653 5609 5719 5731
refl 5646
law 5733
subst 5650 5645 5609 5732 5734
+ 5634 1
+ 5625 5720
= 5736 5737
* 112 364
* 17 5739
+ 5740 5
+ 5741 1
+ 5740 8
= 5742 5743
all 5744
spec 23 5600 876
spec 5745 5619 5746
spec 5738 5 5747
subst 5644 5646 5610 5735 5748
refl 5639
law 5750
subst 5643 5638 5610 5749 5751
+ 5635 1
+ 5623 5736
= 5753 5754
+ 5675 1
+ 5601 8
= 5756 5757
all 5758
spec 23 64 876
spec 5759 5620 5760
spec 5755 5 5761
subst 5637 5639 5611 5752 5762
= 5615 42
= 5614 1
+ 5602 17
+ 64 5766
+ 51 112
* 5767 5768
+ 5627 112
+ 5623 5770
* 5771 5115
= 5772 1
+ 64 5600
+ 5774 5619
+ 5623 5625
+ 5776 1
+ 5623 5649
= 5777 5778
spec 5759 5600 5760
spec 5779 5619 5780
* 64 5768
* 5766 5768
+ 5782 5783
* 5623 5115
* 5770 5115
+ 5785 5786
= 5787 1
+ 5774 5783
+ 5776 5786
= 5790 5777
= 5786 1
+ 5602 5605
+ 5793 5606
+ 5627 5630
+ 5795 1
+ 5627 5663
= 5796 5797
spec 5728 5605 5729
spec 5798 5606 5799
* 5602 5768
* 17 5768
+ 5801 5802
* 5627 5115
* 112 5115
+ 5804 5805
= 5806 1
+ 5793 5802
+ 5795 5805
= 5809 5796
= 5805 1
+ 4969 5601
* 112 51
+ 5813 5626
= 5814 5681
spec 53 17 876
refl 5812
law 5817
subst 5815 4969 17 5816 5818
* 112 216
+ 5813 238
= 5820 5821
* 127 8
* 127 5
+ 5824 5470
= 5823 5825
all 5826
spec 74 17 876
spec 5827 51 5828
spec 5822 112 5829
subst 5811 5812 5606 5819 5830
refl 5808
law 5832
subst 5810 5802 5606 5831 5833
+ 1 5805
= 5806 5835
= 5804 1
* 5602 51
* 5602 112
+ 5838 5839
* 5627 51
* 5627 127
+ 5841 5842
= 5843 1
+ 5602 5839
+ 5627 5842
= 5846 5656
= 5842 1
* 5601 112
* 1 5849
* 5626 127
* 5 5851
= 5852 59
* 5626 1
* 112 5470
= 5854 5855
* 5824 1
* 127 59
= 5857 5858
all 5859
spec 86 17 876
spec 5860 112 5861
spec 5856 112 5862
refl 5850
law 5864
subst 5853 5849 5604 5863 5865
* 5627 1
* 5 5854
= 5867 5868
spec 85 5601 5467
spec 5869 112 5870
subst 5848 5850 5605 5866 5871
refl 5845
law 5873
subst 5847 5839 5605 5872 5874
+ 1 5842
= 5843 5876
spec 53 5602 876
refl 5840
law 5879
subst 5877 5838 5602 5878 5880
subst 5844 5845 5793 5875 5881
* 5627 216
+ 5841 5867
= 5883 5884
* 5723 8
* 5723 5
* 5723 1
+ 5887 5888
= 5886 5889
all 5890
spec 74 5602 876
spec 5891 51 5892
spec 5885 112 5893
subst 5837 5840 5793 5882 5894
refl 5803
law 5896
subst 5836 5801 5793 5895 5897
subst 5807 5808 5794 5834 5898
* 5770 1
+ 5867 238
= 5900 5901
* 5724 1
+ 5888 59
= 5903 5904
all 5905
spec 80 5602 876
spec 5906 17 5907
spec 5902 5768 5908
subst 5792 5803 5794 5899 5909
subst 5792 5794 5619 5800 5910
refl 5789
law 5912
subst 5791 5783 5619 5911 5913
+ 1 5786
= 5787 5915
= 5785 1
* 64 51
* 64 112
+ 5918 5919
* 5623 51
* 5623 127
+ 5921 5922
= 5923 1
+ 64 5919
+ 5623 5922
= 5926 5642
* 5623 1
* 5 70
= 5928 5929
spec 85 5 5467
spec 5930 112 5931
refl 5925
law 5933
subst 5927 5919 5600 5932 5934
+ 1 5922
= 5923 5936
spec 53 64 876
refl 5920
law 5939
subst 5937 5918 64 5938 5940
subst 5924 5925 5774 5935 5941
* 5623 216
+ 5921 5928
= 5943 5944
* 5601 8
* 5601 5
* 5601 1
+ 5947 5948
= 5946 5949
all 5950
spec 74 64 876
spec 5951 51 5952
spec 5945 112 5953
subst 5917 5920 5774 5942 5954
refl 5784
law 5956
subst 5916 5782 5774 5955 5957
subst 5788 5789 5775 5914 5958
* 5771 1
+ 5928 5900
= 5960 5961
* 5675 1
+ 5948 59
= 5963 5964
all 5965
spec 80 64 876
spec 5966 5766 5967
spec 5962 5768 5968
subst 5773 5784 5775 5959 5969
subst 5773 5775 5621 5781 5970
* 5767 283
* 5771 561
= 5973 5960
= 561 1
+ 112 51
spec 5362 51 5363
= 1 5147
= 5147 1
+ 112 0
s 5980
= 5153 193
add0 112
law 5983
refl 5981
law 5985
subst 5982 5980 112 5984 5986
addS 112 0
law 5988
subst 5979 5981 283 5987 5989
refl 5976
law 5991
subst 5978 5976 283 5990 5992
subst 5975 5976 5768 5977 5993
refl 5972
law 5995
subst 5974 283 5768 5994 5996
* 1 561
= 5614 5998
= 5613 1
+ 64 5602
+ 6001 17
+ 5623 5627
+ 6003 1
+ 5623 5656
= 6004 6005
spec 5759 5602 5760
spec 6006 17 6007
= 5613 2616
= 5612 1
* 1 5666
* 5 25
+ 5623 59
= 6012 6013
spec 73 5 5020
spec 6014 5601 6015
= 5612 59
= 5595 1
= 5595 42
= 5470 5462
spec 66 112 876
spec 6020 17 6021
refl 445
law 6023
subst 6019 348 5601 6022 6024
subst 6018 5675 5666 5684 6025
refl 448
law 6027
subst 6017 445 5666 6026 6028
subst 6010 6011 6001 6016 6029
refl 449
law 6031
subst 6009 448 6001 6030 6032
subst 6000 6002 5767 6008 6033
refl 450
law 6035
subst 5999 449 5767 6034 6036
subst 5765 5972 5769 5997 6037
subst 5765 5769 5621 5971 6038
refl 451
law 6040
subst 5764 450 5621 6039 6041
subst 5617 5622 5611 5763 6042
subst 5616 451 5611 6043 6041
+ 5605 5666
+ 5602 6045
+ 5600 6046
+ 64 6047
+ 17 6048
+ 17 5626
+ 5630 6050
+ 5627 6051
+ 5625 6052
+ 5623 6053
+ 112 6054
= 6055 1
+ 17 6047
+ 64 6057
+ 112 6053
+ 5623 6059
= 6060 5642
= 6059 1
+ 17 6046
+ 5600 6063
+ 112 6052
+ 5625 6065
= 6066 5649
= 6065 1
+ 17 6045
+ 5602 6069
+ 112 6051
+ 5627 6071
= 6072 5656
= 6071 1
+ 5605 5667
+ 112 6050
+ 5630 6076
= 6077 5663
refl 6075
law 6079
subst 6078 5667 5607 5674 6080
+ 112 5663
+ 5630 113
= 6082 6083
spec 5671 5605 5672
spec 6084 5666 6085
subst 6074 6075 5608 6081 6086
refl 6070
law 6088
subst 6073 6069 5608 6087 6089
+ 112 5656
+ 5627 113
= 6091 6092
spec 5671 5602 5672
spec 6093 6045 6094
subst 6068 6070 5609 6090 6095
refl 6064
law 6097
subst 6067 6063 5609 6096 6098
+ 112 5649
+ 5625 113
= 6100 6101
spec 5671 5600 5672
spec 6102 6046 6103
subst 6062 6064 5610 6099 6104
refl 6058
law 6106
subst 6061 6057 5610 6105 6107
+ 112 5642
+ 5623 113
= 6109 6110
spec 5671 64 5672
spec 6111 6047 6112
subst 6056 6058 5611 6108 6113
= 5597 113
= 5596 1
* 1 112
+ 1 6117
+ 51 6118
* 6119 5666
* 5 127
+ 5 6121
+ 51 6122
* 6123 6050
= 6124 1
+ 5600 5793
+ 64 6126
+ 5666 6127
+ 5625 5795
+ 5623 6129
+ 6050 6130
= 6131 1
+ 5605 5601
+ 5602 6133
+ 5600 6134
+ 64 6135
+ 5 6136
+ 5630 5626
+ 5627 6138
+ 5625 6139
+ 5623 6140
+ 17 6141
= 6142 1
+ 5 6135
+ 64 6144
+ 17 6140
+ 5623 6146
= 6147 5642
= 6146 1
+ 5 6134
+ 5600 6150
+ 17 6139
+ 5625 6152
= 6153 5649
= 6152 1
+ 5 6133
+ 5602 6156
+ 17 6138
+ 5627 6158
= 6159 5656
+ 17 5663
+ 5630 25
= 6161 6162
spec 1896 5605 1897
spec 6163 5601 6164
refl 6157
law 6166
subst 6160 6156 6045 6165 6167
+ 17 5656
+ 5627 25
= 6169 6170
spec 1896 5602 1897
spec 6171 6133 6172
subst 6155 6157 6046 6168 6173
refl 6151
law 6175
subst 6154 6150 6046 6174 6176
+ 17 5649
+ 5625 25
= 6178 6179
spec 1896 5600 1897
spec 6180 6134 6181
subst 6149 6151 6047 6177 6182
refl 6145
law 6184
subst 6148 6144 6047 6183 6185
+ 17 5642
+ 5623 25
= 6187 6188
spec 1896 64 1897
spec 6189 6135 6190
subst 6143 6145 6048 6186 6191
+ 5601 6127
+ 5 6193
+ 5626 6130
+ 17 6195
= 6196 25
= 6195 1
+ 5601 6126
+ 64 6199
+ 5626 6129
+ 5623 6201
= 6202 5642
= 6201 1
+ 5601 5793
+ 5600 6205
+ 5626 5795
+ 5625 6207
= 6208 5649
= 6207 1
+ 5601 5605
+ 5602 6211
+ 5626 5630
+ 5627 6213
= 6214 5656
spec 5682 5605 5683
refl 6212
law 6217
subst 6215 6211 6133 6216 6218
+ 5626 5656
+ 5627 5680
= 6220 6221
+ 4799 8
+ 4799 1
+ 5 6224
= 6223 6225
all 6226
spec 34 5601 876
spec 6227 5602 6228
spec 6222 5605 6229
subst 6210 6212 6134 6219 6230
refl 6206
law 6232
subst 6209 6205 6134 6231 6233
+ 5626 5649
+ 5625 5680
= 6235 6236
spec 6227 5600 6228
spec 6237 5793 6238
subst 6204 6206 6135 6234 6239
refl 6200
law 6241
subst 6203 6199 6135 6240 6242
+ 5626 5642
+ 5623 5680
= 6244 6245
spec 6227 64 6228
spec 6246 6126 6247
subst 6198 6200 6136 6243 6248
refl 6194
law 6250
subst 6197 6193 6136 6249 6251
+ 6050 1
+ 17 5680
= 6253 6254
spec 1913 5601 1914
spec 6255 6127 6256
subst 6132 6194 6137 6252 6257
subst 6132 6137 6048 6192 6258
* 51 5666
* 6118 5666
+ 6260 6261
* 51 6050
* 6122 6050
+ 6263 6264
= 6265 1
+ 5666 6261
+ 6050 6264
= 6268 6253
= 6264 1
+ 5600 5605
+ 6001 6271
+ 5625 5630
+ 6003 6273
= 6274 1
+ 5602 6271
+ 64 6276
+ 5627 6273
+ 5623 6278
= 6279 5642
+ 5627 5649
+ 5625 5656
= 6281 6282
+ 5723 1
+ 5 6284
= 5726 6285
all 6286
spec 34 5602 876
spec 6287 5600 6288
spec 6283 5605 6289
refl 6277
law 6291
subst 6280 6276 6126 6290 6292
spec 6006 6271 6007
subst 6275 6277 6127 6293 6294
* 6117 5666
+ 6011 6296
* 5 6050
* 6121 6050
+ 6298 6299
= 6300 1
+ 6001 6296
+ 6003 6299
= 6303 6004
= 6299 1
* 6117 5
* 6117 5601
+ 6306 6307
* 6121 17
* 6121 5626
+ 6309 6310
= 6311 1
+ 5600 6307
+ 5625 6310
= 6314 5649
= 6310 1
* 112 5601
* 1 6317
* 127 5626
* 5 6319
= 6320 59
= 6319 1
* 348 112
* 5594 127
= 6324 5462
refl 6323
law 6326
subst 6325 348 5601 6022 6327
= 1 6324
* 5594 1
* 127 238
= 6330 6331
all 5484
spec 86 112 876
spec 6333 17 6334
spec 6332 112 6335
subst 6329 6323 6317 6336 6327
subst 6322 6323 5849 6328 6337
subst 6322 5849 5604 5863 6338
refl 6318
law 6340
subst 6321 6317 5604 6339 6341
* 6121 1
* 5 5470
= 6343 6344
spec 85 112 5467
spec 6345 5601 6346
subst 6316 6318 5605 6342 6347
refl 6313
law 6349
subst 6315 6307 5605 6348 6350
+ 1 6310
= 6311 6352
= 6309 1
* 1 148
* 5 146
= 6356 59
spec 6020 5 6021
refl 6355
law 6359
subst 6357 148 5599 6358 6360
spec 6345 5 6346
subst 6354 6355 5600 6361 6362
refl 6308
law 6364
subst 6353 6306 5600 6363 6365
subst 6312 6313 6271 6351 6366
* 6121 25
+ 6309 6343
= 6368 6369
* 17 364
* 6371 8
* 6371 5
* 6371 1
+ 6373 6374
= 6372 6375
all 6376
spec 74 6117 876
spec 6377 5 6378
spec 6370 5601 6379
subst 6305 6308 6271 6367 6380
refl 6302
law 6382
subst 6304 6296 6271 6381 6383
+ 1 6299
= 6300 6385
refl 6297
law 6387
subst 6386 6011 6001 6016 6388
subst 6301 6302 6272 6384 6389
* 6122 1
+ 59 6343
= 6391 6392
spec 79 6117 5046
spec 6393 5666 6394
subst 6270 6297 6272 6390 6395
subst 6270 6272 6127 6295 6396
refl 6267
law 6398
subst 6269 6261 6127 6397 6399
+ 1 6264
= 6265 6401
= 6263 1
* 51 5601
+ 5432 6404
* 51 5626
+ 4493 6406
= 6407 1
+ 5 6404
+ 17 6406
= 6410 25
spec 56 5601 876
refl 6409
law 6413
subst 6411 6404 5601 6412 6414
+ 1 6406
= 6407 6416
spec 56 5 876
refl 6405
law 6419
subst 6417 5432 5 6418 6420
subst 6408 6409 5666 6415 6421
* 51 25
+ 4493 55
= 6423 6424
* 51 8
+ 5432 55
= 6426 6427
all 6428
spec 74 51 876
spec 6429 5 6430
spec 6425 5601 6431
subst 6403 6405 5666 6422 6432
refl 6262
law 6434
subst 6402 6260 5666 6433 6435
subst 6266 6267 6128 6400 6436
* 6123 1
+ 55 6391
= 6438 6439
spec 5138 6118 5139
spec 6440 5666 6441
subst 6125 6262 6128 6437 6442
subst 6125 6128 6048 6259 6443
* 6119 445
* 6123 5595
= 6446 6438
refl 6445
law 6448
subst 6447 445 5666 6026 6449
* 1 5595
= 5596 6451
= 666 1
+ 6118 51
+ 6122 51
= 6455 1
+ 51 6117
+ 1 6457
+ 5 216
+ 51 8
= 6459 6460
spec 34 1 876
spec 33 51 6462
spec 6461 6117 6463
+ 6117 51
+ 1 6465
+ 6121 51
+ 5 6467
= 6468 8
+ 6121 1
+ 1 6121
= 6470 6471
spec 15 6117 876
spec 6472 51 6473
refl 6466
law 6475
subst 6469 6465 6457 6474 6476
+ 6122 1
+ 5 6470
= 6478 6479
spec 22 6117 4916
spec 6480 51 6481
subst 6456 6466 6458 6477 6482
subst 6456 6458 6119 6464 6483
s 6118
= 1 6455
+ 6118 0
s 6487
+ 6122 0
s 6489
= 6490 193
add0 6118
law 6492
refl 6488
law 6494
subst 6491 6487 6118 6493 6495
addS 6118 0
law 6497
subst 6456 6488 6485 6496 6498
refl 6454
law 6500
subst 6486 6454 6485 6499 6501
= 666 193
= 568 1
* 5768 1
* 5115 5
= 6506 1
+ 55 238
+ 5432 5824
= 6509 1
+ 1 238
+ 5 5824
= 6512 8
spec 6020 1 6021
refl 6511
law 6515
subst 6513 238 6117 6514 6516
+ 1 5824
= 6509 6518
refl 6508
law 6520
subst 6519 55 1 5529 6521
subst 6510 6511 6118 6517 6522
* 5115 1
+ 55 5470
= 6524 6525
spec 5138 112 5139
spec 6526 1 6527
subst 6507 6508 6118 6523 6528
= 568 64
refl 288
law 6531
subst 6530 283 5768 5994 6532
subst 6504 6505 6118 6529 6533
refl 444
law 6535
subst 6503 288 6118 6534 6536
subst 6453 6485 6454 6502 6537
subst 6453 6454 6119 6484 6538
refl 446
law 6540
subst 6452 444 6119 6539 6541
subst 6116 6445 6120 6450 6542
subst 6116 6120 6048 6444 6543
refl 447
law 6545
subst 6115 446 6048 6544 6546
subst 5598 6049 5611 6114 6547
subst 5598 5611 451 6044 6548
gen 6549
gen 6550
gen 6551
gen 6552
mp 456 5593 6553
intro 6554
imp 423 4316
all 6556
imp 6557 89
all 6558
imp 6559 89
imp 204 6560
all 6561
spec 6561 1 876
spec 92 1 876
mp 92 6563 6564
intro 6565
imp 287 4316
all 6567
imp 6568 89
all 6569
imp 6570 89
imp 379 6571
imp 6561 6572
all 6573
= 7 0
imp 6575 89
all 6576
imp 6577 89
imp 6578 434
all 6579
imp 6580 89
all 6581
imp 6582 89
imp 97 6583
ind 6561
* 6 112
s 6586
* 6587 1
* 303 0
s 6589
= 6588 6590
imp 6591 89
all 6592
imp 6593 89
imp 6578 6594
all 6595
spec 6581 0 876
spec 181 1 876
imp 97 186
imp 2874 6599
= 665 17
imp 6601 89
all 6602
imp 6603 89
imp 108 2914
imp 6604 6605
all 6606
spec 125 193 876
spec 6607 0 6608
spec 6600 1 6609
mp 6578 6610 876
spec 97 1 876
mp 97 6611 6612
mp 180 6598 6613
intro 6614
dne 6615
intro 6616
gen 6617
mp 6596 6597 6618
intro 6619
intro 6620
mp 6584 6585 6621
spec 3507 5 3508
mp 102 6623 3510
mp 379 6624 876
mp 204 876 6625
= 7 561
imp 6627 89
all 6628
imp 6629 89
* 909 17
s 6631
= 4326 6632
imp 6633 89
all 6634
imp 6635 89
imp 6630 6636
all 6637
imp 6638 89
all 6639
imp 6640 89
* 384 5
= 6642 4535
imp 6643 89
all 6644
imp 6645 89
imp 6646 89
all 6647
= 169 112
imp 6649 89
all 6650
imp 6651 89
= 113 112
imp 6653 89
all 6654
imp 6655 89
* 514 5
= 6657 4546
imp 6658 89
all 6659
imp 6660 89
imp 6661 89
all 6662
imp 6663 89
imp 4307 6664
imp 964 6665
imp 3025 6666
imp 3018 6667
imp 2494 3072
imp 229 6669
all 6670
* 685 5
s 4578
= 6672 6673
imp 6674 89
all 6675
imp 6676 89
imp 6677 89
all 6678
imp 6679 89
imp 379 6680
imp 3161 6681
imp 6671 6682
imp 3068 6683
all 6684
= 216 519
imp 6686 89
all 6687
imp 6688 89
= 59 690
imp 6690 89
all 6691
imp 6692 89
imp 363 6693
imp 229 6694
all 6695
* 2278 5
* 799 1
s 6698
= 6697 6699
imp 6700 89
all 6701
imp 6702 89
imp 6703 89
all 6704
imp 6705 89
imp 379 6706
imp 375 6707
imp 6696 6708
imp 6689 6709
all 6710
all 6711
spec 400 112 876
spec 6712 17 6713
spec 6685 17 6714
spec 6668 5 6715
mp 359 6716 876
mp 371 6717 876
spec 92 17 876
mp 6656 6718 6719
mp 6652 6720 876
= 7 563
imp 6722 89
all 6723
imp 6724 89
* 943 17
s 6726
= 4714 6727
imp 6728 89
all 6729
imp 6730 89
imp 6725 6731
all 6732
imp 6733 89
all 6734
imp 6735 89
= 7 926
imp 6737 89
all 6738
imp 6739 89
* 3308 1
* 3339 17
s 6742
= 6741 6743
imp 6744 89
all 6745
imp 6746 89
imp 6740 6747
all 6748
imp 6749 89
all 6750
imp 6751 89
* 127 6727
+ 6753 17
* 943 6754
s 6755
= 4714 6756
imp 6757 89
all 6758
imp 6759 89
imp 6725 6760
all 6761
* 17 4535
+ 6763 1
spec 6750 6764 876
* 2278 1
= 6766 5
imp 6767 89
all 6768
imp 6769 89
s 4791
* 4375 6771
* 112 6771
+ 6773 5
* 909 6774
s 6775
= 1 6756
* 943 1
s 6778
* 127 6779
+ 6780 1
* 943 6781
s 6782
* 4684 6779
= 6783 6784
* 3339 1
s 6786
* 5 6787
+ 6788 1
* 3339 6789
s 6790
* 3339 5
s 6792
* 6793 6787
= 6791 6794
all 6795
spec 411 909 876
spec 6796 112 6797
spec 6785 5 6798
refl 6776
law 6800
subst 6777 6776 6772 6799 6801
= 1 127
imp 6803 89
* 4684 6727
= 4714 6805
imp 6806 89
all 6807
imp 6808 89
* 3339 364
s 6810
= 6766 6811
imp 6812 89
all 6813
imp 6814 89
* 6811 5
= 6766 6816
imp 6817 89
all 6818
imp 6819 89
imp 6815 6820
= 4636 17
imp 6822 89
all 6823
imp 6824 89
= 4636 69
imp 6826 89
all 6827
imp 6828 89
imp 6825 6829
all 6830
* 193 512
s 6832
spec 249 6833 876
spec 6831 4375 6834
spec 6821 6771 6835
= 6741 6811
imp 6837 89
all 6838
imp 6839 89
imp 4711 6840
spec 6841 1 876
spec 209 127 4261
spec 252 1 876
spec 251 127 6844
mp 6725 6845 876
mp 884 6843 6846
mp 6804 6847 876
mp 976 6842 6848
mp 4718 6836 6849
mp 6809 876 6850
intro 6851
* 3339 112
s 6853
* 6811 6854
= 6741 6855
imp 6856 89
all 6857
imp 6858 89
subst 1057 1 127 876 1157
* 926 690
s 6861
* 6862 1
= 6863 5
imp 6864 89
all 6865
imp 6866 89
* 6771 4375
= 1 6805
* 4684 1
* 1 4684
= 6870 6871
spec 66 4375 876
spec 6872 6771 6873
refl 6772
law 6875
subst 6869 6772 6868 6874 6876
* 563 519
s 6878
* 6879 1
= 6880 6727
imp 6881 89
all 6882
imp 6883 89
= 6863 6854
imp 6885 89
all 6886
imp 6887 89
* 6854 5
= 6863 6889
imp 6890 89
all 6891
imp 6892 89
imp 6888 6893
* 1500 804
s 6895
* 6896 1
= 6897 17
imp 6898 89
all 6899
imp 6900 89
= 6897 69
imp 6902 89
all 6903
imp 6904 89
imp 6901 6905
all 6906
* 561 512
s 6908
spec 249 6909 876
spec 6907 6771 6910
spec 6894 4375 6911
* 6909 17
= 6913 6771
spec 6882 17 876
mp 6914 6915 876
intro 6916
mp 6884 6912 6917
subst 6867 6868 6772 6877 6918
subst 6859 127 1 6860 6919
mp 6809 876 6920
intro 6921
mp 6804 6852 6922
intro 6923
dne 6924
subst 6770 6772 6776 6802 6925
intro 6926
gen 6927
mp 6762 6765 6928
intro 6929
mp 6752 876 6930
intro 6931
gen 6932
mp 6645 876 6933
intro 6934
dne 6935
mp 6736 876 6936
intro 6937
gen 6938
mp 6648 6721 6939
intro 6940
dne 6941
mp 6641 876 6942
intro 6943
gen 6944
mp 6559 6626 6945
intro 6946
dne 6947
intro 6948
intro 6949
gen 6950
mp 6574 6622 6951
mp 6562 6566 6952
intro 6953
intro 6954
gen 6955
gen 6956
mp 443 6555 6957
intro 6958
s 148
* 17 6960
+ 6961 5
* 112 6962
s 6963
= 6964 1
* 17 17
* 5 6966
* 1 6967
* 1 17
+ 6969 5623
+ 6968 6970
+ 51 6971
s 348
* 6973 6960
= 1 6974
= 6974 1
+ 51 5623
+ 51 6969
* 6977 6978
+ 51 5601
+ 51 5599
* 6980 6981
= 6982 1
+ 6968 5623
+ 6978 6984
* 5 5604
+ 6986 5601
+ 6981 6987
= 6988 1
+ 6969 6984
+ 51 6990
+ 5599 6987
+ 51 6992
= 6993 216
+ 6986 1
+ 5599 6995
+ 5599 1
+ 6986 6997
= 6996 6998
+ 5624 8
+ 5624 1
+ 5 7001
= 7000 7002
all 7003
spec 34 6969 876
spec 7004 6968 7005
spec 6999 5623 7006
refl 6991
law 7008
subst 6994 6990 6971 7007 7009
+ 6981 1
+ 51 6997
= 7011 7012
+ 5134 1
= 7014 6460
all 7015
spec 23 51 876
spec 7016 6969 7017
spec 7013 6984 7018
subst 6989 6991 6972 7010 7019
* 51 6978
* 5623 6978
+ 7021 7022
* 51 6981
* 5601 6981
+ 7024 7025
= 7026 1
+ 6978 7022
+ 6981 7025
= 7029 7011
= 7025 1
+ 5623 6968
+ 5601 1
+ 1 5601
= 7033 7034
spec 15 5623 876
spec 7035 6968 7036
* 5623 6969
+ 5921 7038
* 5601 51
* 5601 5599
+ 7040 7041
= 7042 1
+ 5623 7038
+ 5601 7041
= 7045 7033
= 7041 1
* 1 6966
* 5 7048
* 5 5603
* 17 7050
= 7051 1
* 64 6966
spec 5930 6966 5931
* 59 6966
* 69 5603
* 1 5603
= 7056 7057
= 70 6969
spec 66 5 876
spec 7059 1 7060
refl 7055
law 7062
subst 7058 59 64 7061 7063
= 1 7056
* 148 1
* 112 59
= 7066 7067
all 7068
spec 86 5 876
spec 7069 1 7070
spec 84 6966 7071
subst 7065 7055 7049 7072 7063
subst 7052 7055 7053 7064 7073
subst 7052 7053 6968 7054 7074
* 17 6969
* 5 7076
* 112 5599
* 17 7078
= 7079 70
= 7078 1
* 6969 17
* 5599 1
* 5 238
= 7083 7084
spec 85 17 5467
spec 7085 17 7086
* 70 17
* 148 112
= 7089 6117
= 238 6117
spec 66 17 876
spec 7091 1 7092
refl 7088
law 7094
subst 7090 70 6969 7093 7095
= 1 7089
spec 5860 1 5861
spec 7068 17 7098
subst 7097 7088 7076 7099 7095
subst 7081 7088 7082 7096 7100
subst 7081 7082 7048 7087 7101
refl 7077
law 7103
subst 7080 7076 7048 7102 7104
* 17 238
= 5948 7106
spec 7069 17 7070
spec 7107 6969 7108
subst 7047 7077 7049 7105 7109
subst 7047 7049 6968 7075 7110
refl 7044
law 7112
subst 7046 7038 6968 7111 7113
+ 1 7041
= 7042 7115
spec 53 5623 876
refl 7039
law 7118
subst 7116 5921 5623 7117 7119
subst 7043 7044 7032 7114 7120
* 5601 216
+ 7040 5948
= 7122 7123
* 5626 8
* 5626 5
+ 7126 5854
= 7125 7127
all 7128
spec 74 5623 876
spec 7129 51 7130
spec 7124 6969 7131
subst 7031 7039 7032 7121 7132
subst 7031 7032 6984 7037 7133
refl 7028
law 7135
subst 7030 7022 6984 7134 7136
+ 1 7025
= 7026 7138
= 7024 1
* 51 51
* 51 6969
+ 7141 7142
* 51 5599
+ 7141 7144
= 7145 1
+ 51 7142
+ 51 7144
= 7148 216
spec 56 6969 876
refl 7147
law 7151
subst 7149 7142 6969 7150 7152
+ 1 7144
= 7145 7154
spec 56 51 876
refl 7143
law 7157
subst 7155 7141 51 7156 7158
subst 7146 7147 6978 7153 7159
* 51 216
+ 7141 55
= 7161 7162
spec 6429 51 6430
spec 7163 6969 7164
subst 7140 7143 6978 7160 7165
refl 7023
law 7167
subst 7139 7021 6978 7166 7168
subst 7027 7028 6985 7137 7169
* 6980 1
+ 55 5948
= 7171 7172
spec 5138 5623 5139
spec 7173 6978 7174
subst 6983 7023 6985 7170 7175
subst 6983 6985 6972 7020 7176
* 6977 402
* 6980 6960
= 7179 7171
= 6960 1
+ 6969 51
+ 1 5599
= 6997 7183
spec 15 6969 876
spec 7184 51 7185
s 6969
+ 5599 51
= 1 7188
= 7188 1
+ 6969 0
s 7191
+ 5599 0
s 7193
= 7194 193
add0 6969
law 7196
refl 7192
law 7198
subst 7195 7191 6969 7197 7199
addS 6969 0
law 7201
subst 7190 7192 7187 7200 7202
refl 7182
law 7204
subst 7189 7182 7187 7203 7205
= 6960 193
refl 402
law 7208
subst 7207 70 6969 7093 7209
subst 7181 7187 7182 7206 7210
subst 7181 7182 6978 7186 7211
refl 7178
law 7213
subst 7180 402 6978 7212 7214
* 1 6960
= 6974 7216
= 6973 1
+ 5623 51
spec 7035 51 7036
s 5623
+ 5601 51
= 1 7222
= 7222 1
+ 5623 0
s 7225
+ 5601 0
s 7227
= 7228 193
add0 5623
law 7230
refl 7226
law 7232
subst 7229 7225 5623 7231 7233
addS 5623 0
law 7235
subst 7224 7226 7221 7234 7236
refl 7219
law 7238
subst 7223 7219 7221 7237 7239
= 6973 193
spec 7091 5 7092
refl 407
law 7243
subst 7241 69 5623 7242 7244
subst 7218 7221 7219 7240 7245
subst 7218 7219 6977 7220 7246
refl 408
law 7248
subst 7217 407 6977 7247 7249
subst 6976 7178 6979 7215 7250
subst 6976 6979 6972 7177 7251
subst 6975 408 6972 7252 7249
+ 6971 51
+ 5599 5601
+ 6986 7255
+ 7256 51
= 7257 1
+ 51 6970
+ 6968 7259
+ 6986 216
+ 51 6995
= 7261 7262
* 17 5629
+ 7264 8
+ 7264 1
+ 5 7266
= 7265 7267
all 7268
spec 34 6968 876
spec 7269 51 7270
spec 7263 6970 7271
+ 6970 51
+ 6968 7273
+ 7255 51
+ 6986 7275
= 7276 6995
= 7275 1
+ 6969 6977
+ 5599 216
= 7280 7012
spec 7004 51 7005
spec 7281 5623 7282
+ 6969 7219
+ 5599 7222
= 7285 6997
refl 7284
law 7287
subst 7286 7219 6977 7220 7288
+ 7255 1
+ 5599 7033
= 7290 7291
+ 5624 5
+ 7293 1
= 7294 7000
all 7295
spec 23 6969 876
spec 7296 5623 7297
spec 7292 51 7298
subst 7278 7284 7279 7289 7299
subst 7278 7279 7259 7283 7300
refl 7274
law 7302
subst 7277 7273 7259 7301 7303
+ 7256 1
+ 6986 7290
= 7305 7306
+ 7264 5
+ 7308 1
= 7309 7265
all 7310
spec 23 6968 876
spec 7311 6970 7312
spec 7307 51 7313
subst 7258 7274 7260 7304 7314
subst 7258 7260 6972 7272 7315
s 6971
= 1 7257
+ 6971 0
s 7319
+ 7256 0
s 7321
= 7322 193
add0 6971
law 7324
refl 7320
law 7326
subst 7323 7319 6971 7325 7327
addS 6971 0
law 7329
subst 7258 7320 7317 7328 7330
refl 7254
law 7332
subst 7318 7254 7317 7331 7333
= 6964 193
= 6963 1
* 1 5623
+ 7337 5
+ 1 7338
* 17 7339
* 5 5601
+ 7341 17
+ 5 7342
* 112 7343
= 7344 1
* 17 7338
+ 70 7346
* 112 7342
+ 148 7348
= 7349 1
+ 6969 7346
+ 5599 7348
= 7352 6997
= 7348 1
* 17 7337
+ 7355 69
* 112 7341
+ 7357 348
= 7358 1
+ 6968 69
+ 6986 348
= 7361 6995
refl 7360
law 7363
subst 7362 69 5623 7242 7364
+ 1 348
= 7358 7366
= 7357 1
* 17 5623
* 1 7369
* 5 6317
= 7371 59
= 6317 1
* 5623 17
spec 7107 17 7108
* 69 17
= 6323 6117
refl 7376
law 7378
subst 7377 69 5623 7242 7379
= 1 6323
* 348 1
* 112 70
= 7382 7383
spec 5860 5 5861
spec 7384 17 7385
subst 7381 7376 7369 7386 7379
subst 7373 7376 7374 7380 7387
subst 7373 7374 6967 7375 7388
refl 7370
law 7390
subst 7372 7369 6967 7389 7391
* 6969 5623
spec 7085 5623 7086
* 70 5623
* 148 5601
= 7396 5602
refl 7395
law 7398
subst 7397 70 6969 7093 7399
= 1 7396
spec 7068 5623 7098
subst 7401 7395 7355 7402 7399
subst 7368 7395 7393 7400 7403
subst 7368 7393 7370 7394 7404
subst 7368 7370 6968 7392 7405
refl 7356
law 7407
subst 7367 7355 6968 7406 7408
subst 7359 7360 6984 7365 7409
+ 7341 1
* 112 7411
+ 7357 238
= 7412 7413
spec 5827 7337 5828
spec 7414 5 7415
subst 7354 7356 6984 7410 7416
refl 7351
law 7418
subst 7353 7346 6984 7417 7419
+ 1 7348
= 7349 7421
refl 7347
law 7423
subst 7422 70 6969 7093 7424
subst 7350 7351 6990 7420 7425
spec 5827 1 5828
spec 4982 7338 7427
subst 7345 7347 6990 7426 7428
subst 7345 6990 6971 7007 7429
= 6963 238
= 6962 1
+ 7338 1
+ 7342 5
= 7434 1
+ 7337 13
+ 7341 8
+ 5 7411
= 7437 7438
* 17 5626
+ 7440 8
+ 7440 1
+ 5 7442
= 7441 7443
all 7444
spec 34 7337 876
spec 7445 1 7446
spec 7439 5 7447
+ 7337 8
+ 7341 18
= 7450 7411
refl 7449
law 7452
subst 7451 8 13 1881 7453
+ 7342 1
+ 7341 25
= 7455 7456
+ 7440 5
+ 7458 1
= 7459 7441
all 7460
spec 23 7337 876
spec 7461 5 7462
spec 7457 1 7463
subst 7435 7449 7436 7454 7464
subst 7435 7436 7339 7448 7465
= 6962 13
= 6961 1
* 5 6978
* 17 6981
= 7470 1
+ 5 7337
spec 1879 7337 1880
* 5 6969
+ 4966 7474
* 17 5599
+ 4969 7476
= 7477 1
+ 5 7474
+ 17 7476
= 7480 25
= 7476 1
* 64 17
spec 5930 17 5931
* 59 17
* 69 112
= 7486 6117
refl 7485
law 7488
subst 7487 59 64 7061 7489
= 1 7486
spec 84 17 7071
subst 7491 7485 7474 7492 7489
subst 7482 7485 7483 7490 7493
subst 7482 7483 7337 7484 7494
refl 7479
law 7496
subst 7481 7474 7337 7495 7497
+ 1 7476
= 7477 7499
refl 7475
law 7501
subst 7500 4966 5 4992 7502
subst 7478 7479 7472 7498 7503
spec 4999 6969 5000
subst 7471 7475 7472 7504 7505
subst 7471 7472 7338 7473 7506
= 6961 70
refl 403
law 7509
subst 7508 402 6978 7212 7510
subst 7468 7469 7338 7507 7511
refl 404
law 7513
subst 7467 403 7338 7512 7514
subst 7432 7433 7339 7466 7515
refl 405
law 7517
subst 7431 404 7339 7516 7518
subst 7336 7340 6971 7430 7519
refl 406
law 7521
subst 7335 405 6971 7520 7522
subst 6965 7317 7254 7334 7523
subst 6965 7254 6972 7316 7524
subst 6965 6972 408 7253 7525
gen 7526
gen 7527
gen 7528
mp 412 6959 7529
intro 7530
* 2687 5
* 6909 1
s 7533
= 7532 7534
imp 7535 89
all 7536
imp 7537 89
imp 7538 89
all 7539
imp 7540 89
= 58 364
imp 7542 89
all 7543
spec 3024 193 876
spec 220 1 876
mp 220 7545 7546
= 113 127
imp 7548 89
all 7549
imp 7550 89
imp 635 186
imp 2836 7552
spec 6607 17 6608
spec 7553 112 7554
+ 193 5
= 7556 17
spec 421 5 876
+ 6 17
= 7559 1
+ 51 13
+ 168 5
= 1 7562
= 7562 1
+ 51 17
+ 7565 5
= 7566 1
+ 51 18
= 7568 216
refl 6460
law 7570
subst 7569 8 13 1881 7571
+ 7565 1
+ 51 25
= 7573 7574
spec 7016 5 7017
spec 7575 1 7576
subst 7567 6460 7561 7572 7577
= 7562 13
= 168 1
+ 5 51
spec 1879 51 1880
+ 17 51
= 1 7583
= 7583 1
+ 5 0
s 7586
+ 17 0
s 7588
= 7589 193
add0 5
law 7591
refl 7587
law 7593
subst 7590 7586 5 7592 7594
addS 5 0
law 7596
subst 7585 7587 6 7595 7597
refl 7581
law 7599
subst 7584 7581 6 7598 7600
subst 7580 7581 5134 7582 7601
refl 7
law 7603
subst 7579 6 5134 7602 7604
subst 7564 7014 7561 7578 7605
subst 7563 7 7561 7606 7604
+ 216 5
spec 7016 1 7017
spec 7015 5 7609
= 7559 42
= 6 1
+ 1 51
spec 15 1 876
spec 14 51 7614
= 1 7581
= 7581 1
+ 1 0
s 7618
= 7587 193
add0 1
law 7621
refl 7619
law 7623
subst 7620 7618 1 7622 7624
addS 1 0
law 7626
subst 7617 7619 193 7625 7627
refl 7613
law 7629
subst 7616 7613 193 7628 7630
subst 7612 7613 216 7615 7631
refl 7556
law 7633
subst 7611 193 216 7632 7634
subst 7560 7608 7561 7610 7635
subst 7560 7561 7 7607 7636
subst 7560 7 17 876 7637
mp 7557 7558 7638
intro 7639
mp 423 7555 7640
mp 7551 7641 876
mp 4307 7547 7642
* 748 5
s 6880
= 7644 7645
imp 7646 89
all 7647
imp 7648 89
imp 7649 89
all 7650
imp 7651 89
* 2687 1
* 2686 2686
* 2686 7654
s 7655
= 7653 7656
imp 7657 89
all 7658
= 216 2686
imp 7660 89
all 7661
imp 7662 89
spec 346 380 876
= 216 568
imp 7665 89
all 7666
imp 7667 89
imp 229 7668
imp 4482 7669
spec 236 168 876
spec 7670 364 7671
mp 4478 7672 4514
mp 3068 7673 876
mp 7663 7664 7674
* 894 5
s 6863
= 7676 7677
imp 7678 89
all 7679
imp 7680 89
imp 7681 89
all 7682
imp 7683 89
* 561 17
* 561 747
* 7685 7686
+ 7687 5
* 748 7688
= 7689 7645
imp 7690 89
all 7691
imp 7692 89
* 283 5
* 283 2686
* 7694 7695
+ 7696 1
spec 7682 7697 876
* 2687 7697
* 6909 7696
s 7700
= 7699 7701
spec 7691 7696 876
= 7689 1
* 2687 7696
+ 7705 7653
* 748 7687
+ 7707 7644
= 7708 1
+ 7705 7656
* 747 747
* 747 7711
s 7712
+ 7707 7713
= 7714 1
* 513 7696
s 7716
+ 7705 7717
* 3076 7687
s 7719
+ 7707 7720
= 7721 1
+ 2687 513
* 7723 7696
s 7724
+ 748 3076
* 7726 7687
s 7727
* 1 7687
s 7729
= 7728 7730
= 1 6879
= 6879 1
+ 283 168
* 7734 512
s 7735
+ 561 283
* 7737 519
s 7738
= 7739 1
+ 2686 513
s 7741
= 1 7726
+ 748 1
+ 747 1
s 7745
= 7744 7746
spec 11 2686 876
spec 7747 513 7748
refl 7723
law 7750
subst 7743 7723 7742 7749 7751
= 7739 193
* 7737 1
+ 571 288
= 7754 7755
+ 563 5
* 7757 1
+ 3723 59
= 7758 7759
all 7760
spec 80 283 876
spec 7761 168 7762
spec 7756 512 7763
refl 7736
law 7765
subst 7753 7735 7741 7764 7766
subst 7740 7742 7723 7752 7767
* 1 519
s 7769
= 6879 7770
+ 283 17
s 7772
= 1 7737
addS 283 17
law 7775
refl 7734
law 7777
subst 7774 7734 7773 7776 7778
= 563 193
+ 561 112
= 1 7781
refl 7772
law 7783
subst 7782 7772 127 876 7784
refl 561
law 7786
subst 7780 127 7772 7785 7787
subst 5146 7773 7734 7779 7788
refl 6909
law 7790
subst 7771 561 7734 7789 7791
subst 7733 7736 7723 7768 7792
subst 7732 6909 7723 7793 7791
refl 7725
law 7795
subst 7731 7723 6909 7794 7796
+ 7705 7716
s 7798
+ 7707 7719
s 7800
= 7801 193
= 1 7727
* 7726 1
* 748 1
* 3076 1
+ 7805 7806
= 7804 7807
+ 894 5
* 7809 1
* 894 1
+ 7811 59
= 7810 7812
all 7813
spec 80 2687 876
spec 7814 513 7815
spec 7808 7696 7816
refl 7724
law 7818
subst 7803 7724 7798 7817 7819
refl 7799
law 7821
subst 7802 7798 7724 7820 7822
addS 7705 7716
law 7824
subst 7722 7799 7725 7823 7825
subst 7722 7725 7701 7797 7826
+ 7707 193
= 7714 7828
= 1 7719
= 7719 1
* 168 7694
* 512 7695
* 7832 7833
* 519 7686
* 1 7835
= 7836 7712
* 283 7685
= 1 7838
= 7838 1
* 168 5
* 283 7841
* 283 17
* 561 7843
= 7844 571
refl 7842
law 7846
subst 7845 7841 512 876 7847
+ 7341 5599
+ 5623 7849
+ 5 7850
= 1 7844
= 7844 1
+ 5 5623
* 5768 7854
* 5115 5606
= 7856 1
+ 7854 7849
+ 5606 1
+ 17 7033
= 7859 7860
spec 1913 5623 1914
spec 7861 7849 7862
* 51 7854
* 112 7854
+ 7864 7865
* 51 5606
* 127 5606
+ 7867 7868
= 7869 1
+ 7854 7865
+ 5606 7868
= 7872 7859
= 7868 1
+ 5599 7341
+ 1 5624
= 7001 7876
spec 15 5599 876
spec 7877 7341 7878
* 112 5623
+ 148 7880
* 127 5601
+ 146 7882
= 7883 1
+ 5599 7880
+ 5624 7882
= 7886 7001
= 7882 1
* 5 348
* 17 5594
= 7890 70
refl 7889
law 7892
subst 7891 348 5601 6022 7893
* 5599 17
* 5624 1
* 17 5470
= 7896 7897
spec 7069 112 7070
spec 7898 17 7899
* 148 17
* 146 112
= 7902 6117
refl 7901
law 7904
subst 7903 148 5599 6358 7905
= 1 7902
* 146 1
* 127 70
= 7908 7909
spec 6333 5 6334
spec 7910 17 7911
subst 7907 7901 7880 7912 7905
subst 7888 7901 7895 7906 7913
subst 7888 7895 7889 7900 7914
subst 7888 7889 7341 7894 7915
refl 7885
law 7917
subst 7887 7880 7341 7916 7918
+ 1 7882
= 7883 7920
refl 7881
law 7922
subst 7921 148 5599 6358 7923
subst 7884 7885 7875 7919 7924
* 127 25
+ 146 5470
= 7926 7927
* 364 8
+ 5472 5131
= 7929 7930
all 7931
spec 74 112 876
spec 7932 5 7933
spec 7928 5623 7934
subst 7874 7881 7875 7925 7935
subst 7874 7875 7849 7879 7936
refl 7871
law 7938
subst 7873 7865 7849 7937 7939
+ 1 7868
= 7869 7941
= 7867 1
* 51 5623
+ 5432 7944
+ 4493 6404
= 7946 1
+ 5 7944
+ 17 6404
= 7949 25
spec 56 5623 876
refl 7948
law 7952
subst 7950 7944 5623 7951 7953
+ 1 6404
= 7946 7955
refl 7945
law 7957
subst 7956 5432 5 6418 7958
subst 7947 7948 7854 7954 7959
spec 6425 5623 6431
subst 7943 7945 7854 7960 7961
refl 7866
law 7963
subst 7942 7864 7854 7962 7964
subst 7870 7871 7858 7940 7965
spec 6526 7854 6527
subst 7857 7866 7858 7966 7967
subst 7857 7858 7851 7863 7968
* 5768 7841
* 5115 7843
= 7971 6524
= 7843 1
* 7565 5
* 5768 17
= 7975 1
+ 5432 69
+ 4493 348
= 7978 1
+ 5 69
+ 17 348
= 7981 25
refl 7980
law 7983
subst 7982 69 5623 7242 7984
= 7978 7366
refl 7977
law 7987
subst 7986 5432 5 6418 7988
subst 7979 7980 7854 7985 7989
= 6505 6508
spec 5138 17 5139
spec 7991 5 7992
subst 7976 7977 7854 7990 7993
= 7843 6969
= 283 1
spec 2617 51 2618
= 1 5976
= 5976 1
= 5981 193
add0 17
law 8001
refl 7589
law 8003
subst 8000 7588 17 8002 8004
addS 17 0
law 8006
subst 7999 7589 168 8005 8007
refl 7583
law 8009
subst 7998 7583 168 8008 8010
subst 7996 7583 7565 7997 8011
refl 7841
law 8013
subst 7995 168 7565 8012 8014
subst 7973 7974 7854 7994 8015
refl 7970
law 8017
subst 7972 7841 7854 8016 8018
* 1 7843
= 7844 8020
subst 8021 283 5768 5994 7847
subst 7853 7970 7855 8019 8022
subst 7853 7855 7851 7969 8023
subst 7852 7842 7851 8024 7847
+ 5 5599
* 7565 8026
+ 17 5624
* 5768 8028
= 8029 1
+ 5623 7341
+ 8026 8031
+ 5601 7440
+ 8028 8033
= 8034 1
+ 5599 8031
+ 5 8036
+ 5624 8033
+ 17 8038
= 8039 25
= 8038 1
+ 5623 7875
+ 5624 7440
+ 5601 8043
= 8044 7033
refl 8042
law 8046
subst 8045 7875 7849 7879 8047
+ 5624 7033
+ 5601 7001
= 8049 8050
+ 5739 8
+ 5739 1
+ 5 8053
= 8052 8054
all 8055
spec 34 5599 876
spec 8056 5623 8057
spec 8051 7341 8058
subst 8041 8042 7850 8048 8059
refl 8037
law 8061
subst 8040 8036 7850 8060 8062
+ 8028 1
+ 17 7001
= 8064 8065
spec 1913 5599 1914
spec 8066 8031 8067
subst 8035 8037 7851 8063 8068
* 51 8026
* 17 8026
+ 8070 8071
* 51 8028
* 112 8028
+ 8073 8074
= 8075 1
+ 8026 8071
+ 8028 8074
= 8078 8064
= 8074 1
+ 69 7476
* 112 5624
+ 348 8082
= 8083 1
+ 5623 7476
+ 5601 8082
= 8086 7033
= 8082 1
* 5623 112
spec 7107 112 7108
* 348 127
= 8091 5462
refl 7486
law 8093
subst 8092 69 5623 7242 8094
= 1 8091
spec 7384 112 7385
subst 8096 7486 7476 8097 8094
subst 8088 7486 8089 8095 8098
subst 8088 8089 7341 8090 8099
refl 8085
law 8101
subst 8087 7476 7341 8100 8102
+ 1 8082
= 8083 8104
refl 8081
law 8106
subst 8105 69 5623 7242 8107
subst 8084 8085 8031 8103 8108
* 112 25
+ 348 238
= 8110 8111
spec 5827 5 5828
spec 8112 5599 8113
subst 8080 8081 8031 8109 8114
refl 8077
law 8116
subst 8079 8071 8031 8115 8117
+ 1 8074
= 8075 8119
= 8073 1
+ 5432 7144
* 51 5624
+ 4493 8123
= 8124 1
+ 5 7144
+ 17 8123
= 8127 25
spec 56 5599 876
refl 8126
law 8130
subst 8128 7144 5599 8129 8131
+ 1 8123
= 8124 8133
refl 8122
law 8135
subst 8134 5432 5 6418 8136
subst 8125 8126 8026 8132 8137
spec 6425 5599 6431
subst 8121 8122 8026 8138 8139
refl 8072
law 8141
subst 8120 8070 8026 8140 8142
subst 8076 8077 8032 8118 8143
spec 7991 8026 7992
subst 8030 8072 8032 8144 8145
subst 8030 8032 7851 8069 8146
* 7565 7694
* 5768 7685
= 8149 6505
= 7685 1
* 5768 5
* 5115 17
= 8153 1
+ 5432 148
+ 4493 146
= 8156 1
+ 5 148
+ 17 146
= 8159 25
refl 8158
law 8161
subst 8160 148 5599 6358 8162
+ 1 146
= 8156 8164
refl 8155
law 8166
subst 8165 5432 5 6418 8167
subst 8157 8158 8026 8163 8168
spec 6526 5 6527
subst 8154 8155 8026 8169 8170
= 7685 6969
refl 7694
law 8173
subst 8172 283 5768 5994 8174
subst 8151 8152 8026 8171 8175
refl 8148
law 8177
subst 8150 7694 8026 8176 8178
* 1 7685
= 7838 8180
refl 7832
law 8182
subst 8181 168 7565 8012 8183
subst 7840 8148 8027 8179 8184
subst 7840 8027 7851 8147 8185
subst 7840 7851 7842 8025 8186
subst 7840 7842 2686 7848 8187
subst 7839 7832 2686 8188 8183
* 747 1
= 8190 7712
= 1 7835
= 7835 1
* 512 283
* 8194 2686
* 519 561
* 8196 747
* 1 747
= 8197 8198
* 519 1
= 8200 7769
spec 66 512 876
spec 8201 283 8202
refl 8195
law 8204
subst 8199 8194 2686 8203 8205
= 1 8197
* 8196 1
* 519 571
= 8208 8209
* 690 5
* 8211 1
* 690 59
= 8212 8213
all 8214
spec 86 512 876
spec 8215 283 8216
spec 8210 2686 8217
subst 8207 8195 7833 8218 8205
subst 8193 8195 7654 8206 8219
refl 7833
law 8221
subst 8192 7833 7654 8220 8222
refl 7655
law 8224
subst 8191 7654 7833 8223 8225
subst 7837 2686 7832 8189 8226
* 7685 1
* 3076 8228
* 7838 8200
= 8229 8230
* 4594 59
* 690 1
* 568 8233
= 8232 8234
all 8235
* 3719 59
* 2258 70
= 8237 8238
all 8239
all 8240
spec 354 168 876
spec 8241 512 8242
spec 8236 7694 8243
spec 8231 7695 8244
subst 7831 7834 7655 8227 8245
refl 7716
law 8247
subst 7830 7716 7655 8246 8248
refl 7710
law 8250
subst 7829 7655 7716 8249 8251
subst 7715 7718 7701 7827 8252
+ 7707 1
= 7708 8254
refl 7706
law 8256
subst 8255 7653 7656 876 8257
subst 7709 7710 7701 8253 8258
+ 7687 1
* 748 8260
+ 7707 7805
= 8261 8262
* 894 8
+ 7676 7811
= 8264 8265
all 8266
spec 74 2687 876
spec 8267 7696 8268
spec 8263 1 8269
subst 7704 7706 7701 8259 8270
mp 7702 7703 8271
intro 8272
mp 7693 7698 8273
intro 8274
mp 7684 876 8275
intro 8276
gen 8277
mp 7659 7675 8278
intro 8279
dne 8280
mp 7652 876 8281
intro 8282
gen 8283
mp 7544 7643 8284
intro 8285
dne 8286
mp 7541 876 8287
intro 8288
gen 8289
mp 378 876 8290
intro 8291
dne 8292
intro 8293
intro 8294
intro 8295
intro 8296
gen 8297
gen 8298
gen 8299
gen 8300
mp 401 7531 8301
intro 8302
* 5594 69
= 8304 1
* 112 83
* 112 69
* 127 8307
= 8308 1
* 112 5929
* 146 148
= 1 8311
spec 7910 70 7911
refl 350
law 8314
subst 8312 350 8310 8313 8315
= 8308 5470
= 8307 1
* 17 148
= 1 8319
= 8319 1
= 8319 70
refl 5929
law 8323
subst 8322 70 6969 7093 8324
subst 8321 7474 7337 7495 8325
subst 8320 5929 7337 8326 8324
* 17 64
= 7880 1
* 1 69
= 7889 59
refl 8330
law 8332
subst 8331 69 5623 7242 8333
* 6969 5
spec 7085 5 7086
* 70 5
= 7901 6969
refl 8337
law 8339
subst 8338 70 6969 7093 8340
= 1 7901
spec 7068 5 7098
subst 8342 8337 8328 8343 8340
subst 8329 8337 8335 8341 8344
subst 8329 8335 8330 8336 8345
subst 8329 8330 7337 8334 8346
= 8307 238
refl 83
law 8349
subst 8348 59 64 7061 8350
subst 8318 8328 7337 8347 8351
subst 8318 7337 5929 8327 8352
refl 8306
law 8354
subst 8317 83 5929 8353 8355
subst 8309 8310 350 8316 8356
spec 6332 59 6335
subst 8305 8306 350 8357 8358
gen 8359
gen 8360
gen 8361
gen 8362
mp 355 8303 8363
intro 8364
spec 337 1 876
mp 229 8366 876
* 168 1
* 17 6966
s 8369
= 8368 8370
imp 8371 89
all 8372
imp 8373 89
s 59
* 6 8375
= 8376 341
spec 8372 8375 876
s 64
* 193 8379
* 1 1
* 1 8381
s 8382
= 8380 8383
subst 3322 5 193 876 3324
s 6
* 6 5
s 8387
* 8386 8388
= 8389 1
+ 8381 8382
+ 8381 8391
+ 8381 8392
+ 1 8393
+ 1 8394
+ 1 8395
+ 51 8396
+ 51 8397
* 193 193
* 193 8399
s 8400
* 6 6
* 6 8402
s 8403
= 1 8404
= 8404 1
+ 8397 51
+ 339 340
+ 339 8408
+ 339 8409
+ 5 8410
+ 5 8411
+ 5 8412
+ 51 8413
+ 8414 51
= 8415 1
+ 8396 51
+ 51 8417
+ 8413 51
+ 51 8419
= 8420 216
= 8419 1
+ 51 8395
+ 1 8423
spec 6461 8395 6463
+ 8395 51
+ 1 8426
+ 8412 51
+ 5 8428
= 8429 8
= 8428 1
+ 51 8394
+ 1 8432
spec 6461 8394 6463
+ 8394 51
+ 1 8435
+ 8411 51
+ 5 8437
= 8438 8
= 8437 1
+ 51 8393
+ 1 8441
spec 6461 8393 6463
+ 8393 51
+ 1 8444
+ 8410 51
+ 5 8446
= 8447 8
= 8446 1
+ 51 8392
+ 8381 8450
+ 339 216
+ 339 1
+ 51 8453
= 8452 8454
+ 6966 8
+ 6966 1
+ 5 8457
= 8456 8458
all 8459
spec 34 8381 876
spec 8460 51 8461
spec 8455 8392 8462
+ 8392 51
+ 8381 8464
+ 8409 51
+ 339 8466
= 8467 8453
= 8466 1
+ 51 8391
+ 8381 8470
spec 8455 8391 8462
+ 8391 51
+ 8381 8473
+ 8408 51
+ 339 8475
= 8476 8453
= 8475 1
+ 51 8382
+ 8381 8479
spec 8455 8382 8462
+ 8382 51
+ 8381 8482
+ 340 51
+ 339 8484
= 8485 8453
+ 340 1
+ 1 340
= 8487 8488
spec 15 8382 876
spec 8489 51 8490
refl 8483
law 8492
subst 8486 8482 8479 8491 8493
+ 8408 1
+ 339 8487
= 8495 8496
+ 6966 5
+ 8498 1
= 8499 8456
all 8500
spec 23 8381 876
spec 8501 8382 8502
spec 8497 51 8503
subst 8478 8483 8480 8494 8504
subst 8478 8480 8470 8481 8505
refl 8474
law 8507
subst 8477 8473 8470 8506 8508
+ 8409 1
+ 339 8495
= 8510 8511
spec 8501 8391 8502
spec 8512 51 8513
subst 8469 8474 8471 8509 8514
subst 8469 8471 8450 8472 8515
refl 8465
law 8517
subst 8468 8464 8450 8516 8518
+ 8410 1
+ 339 8510
= 8520 8521
spec 8501 8392 8502
spec 8522 51 8523
subst 8449 8465 8451 8519 8524
subst 8449 8451 8441 8463 8525
refl 8445
law 8527
subst 8448 8444 8441 8526 8528
+ 8411 1
+ 5 8520
= 8530 8531
spec 22 8393 4916
spec 8532 51 8533
subst 8440 8445 8442 8529 8534
subst 8440 8442 8432 8443 8535
refl 8436
law 8537
subst 8439 8435 8432 8536 8538
+ 8412 1
+ 5 8530
= 8540 8541
spec 22 8394 4916
spec 8542 51 8543
subst 8431 8436 8433 8539 8544
subst 8431 8433 8423 8434 8545
refl 8427
law 8547
subst 8430 8426 8423 8546 8548
+ 8413 1
+ 5 8540
= 8550 8551
spec 22 8395 4916
spec 8552 51 8553
subst 8422 8427 8424 8549 8554
subst 8422 8424 8397 8425 8555
refl 8418
law 8557
subst 8421 8417 8397 8556 8558
+ 8414 1
+ 51 8550
= 8560 8561
spec 7016 8396 7017
spec 8562 51 8563
subst 8416 8418 8398 8559 8564
s 8397
= 1 8415
+ 8397 0
s 8568
+ 8414 0
s 8570
= 8571 193
add0 8397
law 8573
refl 8569
law 8575
subst 8572 8568 8397 8574 8576
addS 8397 0
law 8578
subst 8416 8569 8566 8577 8579
refl 8407
law 8581
subst 8567 8407 8566 8580 8582
= 8404 193
= 8403 1
+ 1 8381
+ 1 8586
+ 51 8587
* 216 8588
+ 5 339
+ 5 8590
+ 51 8591
* 5134 8592
= 8593 1
+ 1 8392
+ 8588 8595
+ 5 8409
+ 8592 8597
= 8598 1
+ 8587 8595
+ 51 8600
+ 8591 8597
+ 51 8602
= 8603 216
= 8602 1
+ 8586 8595
+ 1 8606
+ 8590 8597
+ 5 8608
= 8609 8
= 8608 1
+ 8381 8595
+ 1 8612
+ 339 8597
+ 5 8614
= 8615 8
+ 339 8
+ 5 8453
= 8617 8618
spec 8460 1 8461
spec 8619 8392 8620
refl 8613
law 8622
subst 8616 8612 8394 8621 8623
+ 8590 1
= 8625 8618
spec 22 8381 4916
spec 8626 8595 8627
subst 8611 8613 8395 8624 8628
refl 8607
law 8630
subst 8610 8606 8395 8629 8631
+ 8591 1
+ 5 8625
= 8633 8634
spec 22 8586 4916
spec 8635 8595 8636
subst 8605 8607 8396 8632 8637
refl 8601
law 8639
subst 8604 8600 8396 8638 8640
+ 8592 1
+ 51 8633
= 8642 8643
spec 7016 8587 7017
spec 8644 8595 8645
subst 8599 8601 8397 8641 8646
* 51 8588
* 1 8588
+ 8648 8649
* 51 8592
* 5 8592
+ 8651 8652
= 8653 1
+ 8588 8649
+ 8592 8652
= 8656 8642
= 8652 1
* 1 8587
+ 52 8659
* 5 8591
+ 4966 8661
= 8662 1
+ 1 8659
+ 5 8661
= 8665 8
= 8661 1
* 1 8586
+ 8381 8668
* 5 8590
+ 339 8670
= 8671 8453
* 5 8
+ 339 59
= 8673 8674
spec 73 1 5020
spec 8675 8381 8676
refl 8669
law 8678
subst 8672 8668 8391 8677 8679
spec 8675 8586 8676
subst 8667 8669 8392 8680 8681
refl 8664
law 8683
subst 8666 8659 8392 8682 8684
+ 1 8661
= 8662 8686
refl 8660
law 8688
subst 8687 52 1 5028 8689
subst 8663 8664 8595 8685 8690
spec 5035 8587 5036
subst 8658 8660 8595 8691 8692
refl 8655
law 8694
subst 8657 8649 8595 8693 8695
+ 1 8652
= 8653 8697
= 8651 1
* 51 8587
+ 7141 8700
* 51 8591
+ 7141 8702
= 8703 1
+ 51 8700
+ 51 8702
= 8706 216
= 8702 1
* 51 8586
+ 55 8709
* 51 8590
+ 5432 8711
= 8712 1
+ 1 8709
+ 5 8711
= 8715 8
= 8711 1
* 51 8381
+ 55 8718
* 51 339
+ 5432 8720
= 8721 1
+ 1 8718
+ 5 8720
= 8724 8
spec 56 8381 876
refl 8723
law 8727
subst 8725 8718 8381 8726 8728
+ 1 8720
= 8721 8730
refl 8719
law 8732
subst 8731 55 1 5529 8733
subst 8722 8723 8586 8729 8734
spec 6429 1 6430
spec 6428 8381 8736
subst 8717 8719 8586 8735 8737
refl 8714
law 8739
subst 8716 8709 8586 8738 8740
+ 1 8711
= 8712 8742
refl 8710
law 8744
subst 8743 55 1 5529 8745
subst 8713 8714 8587 8741 8746
spec 6428 8586 8736
subst 8708 8710 8587 8747 8748
refl 8705
law 8750
subst 8707 8700 8587 8749 8751
+ 1 8702
= 8703 8753
refl 8701
law 8755
subst 8754 7141 51 7156 8756
subst 8704 8705 8588 8752 8757
spec 7163 8587 7164
subst 8699 8701 8588 8758 8759
refl 8650
law 8761
subst 8698 8648 8588 8760 8762
subst 8654 8655 8596 8696 8763
spec 5138 1 5139
spec 5137 8588 8765
subst 8594 8650 8596 8764 8766
subst 8594 8596 8397 8647 8767
* 216 8399
* 5134 8402
= 8770 5135
= 8402 1
* 216 216
* 5134 5134
= 8774 1
+ 216 8586
spec 7015 8586 7609
* 1 216
+ 7161 8778
* 51 5134
* 5 5134
+ 8780 8781
= 8782 1
+ 216 8778
+ 5134 8781
= 8785 7014
= 8781 1
+ 52 8381
+ 4966 339
+ 1 339
= 8789 8790
refl 8788
law 8792
subst 8791 52 1 5028 8793
spec 5035 1 5036
subst 8787 8788 8586 8794 8795
refl 8784
law 8797
subst 8786 8778 8586 8796 8798
+ 1 8781
= 8782 8800
= 8780 1
+ 7141 5432
= 8803 1
+ 51 55
+ 51 5432
= 8806 216
refl 8805
law 8808
subst 8807 55 1 5529 8809
+ 1 5432
= 8803 8811
refl 7162
law 8813
subst 8812 7141 51 7156 8814
subst 8804 8805 216 8810 8815
spec 7163 1 7164
subst 8802 7162 216 8816 8817
refl 8779
law 8819
subst 8801 7161 216 8818 8820
subst 8783 8784 8776 8799 8821
spec 5137 216 8765
subst 8775 8779 8776 8822 8823
subst 8775 8776 8588 8777 8824
* 216 193
* 5134 6
= 8827 5135
refl 8826
law 8829
subst 8828 193 216 7632 8830
* 1 6
= 8402 8832
refl 8399
law 8834
subst 8833 193 216 7632 8835
subst 8772 8826 8773 8831 8836
subst 8772 8773 8588 8825 8837
refl 8769
law 8839
subst 8771 8399 8588 8838 8840
* 1 8402
= 8403 8842
refl 8400
law 8844
subst 8843 193 216 7632 8845
subst 8585 8769 8589 8841 8846
subst 8585 8589 8397 8768 8847
refl 8401
law 8849
subst 8584 8400 8397 8848 8850
subst 8406 8566 8407 8583 8851
subst 8406 8407 8398 8565 8852
subst 8405 8401 8398 8853 8850
+ 51 216
+ 51 8586
* 8855 8856
+ 51 5134
+ 51 8590
* 8858 8859
= 8860 1
+ 1 8595
+ 51 8862
+ 8856 8863
+ 5 8597
+ 51 8865
+ 8859 8866
= 8867 1
+ 8586 8863
+ 51 8869
+ 8590 8866
+ 51 8871
= 8872 216
= 8871 1
+ 8381 8863
+ 1 8875
+ 339 8866
+ 5 8877
= 8878 8
= 8877 1
+ 8381 8862
+ 51 8881
+ 339 8865
+ 51 8883
= 8884 216
= 8883 1
spec 8619 8595 8620
subst 8886 8613 8395 8624 8887
refl 8882
law 8889
subst 8885 8881 8395 8888 8890
spec 8455 8862 8462
subst 8880 8882 8423 8891 8892
refl 8876
law 8894
subst 8879 8875 8423 8893 8895
spec 8626 8863 8627
subst 8874 8876 8424 8896 8897
subst 8874 8424 8397 8425 8898
refl 8870
law 8900
subst 8873 8869 8397 8899 8901
+ 8859 1
+ 51 8625
= 8903 8904
spec 7016 8586 7017
spec 8905 8863 8906
subst 8868 8870 8398 8902 8907
* 51 8856
* 216 8856
+ 8909 8910
* 51 8859
* 5134 8859
+ 8912 8913
= 8914 1
+ 8856 8910
+ 8859 8913
= 8917 8903
= 8913 1
+ 1 8391
+ 8856 8920
+ 5 8408
+ 8859 8922
= 8923 1
+ 8586 8920
+ 51 8925
+ 8590 8922
+ 51 8927
= 8928 216
= 8927 1
+ 8381 8920
+ 1 8931
+ 339 8922
+ 5 8933
= 8934 8
spec 8619 8391 8620
refl 8932
law 8937
subst 8935 8931 8595 8936 8938
spec 8626 8920 8627
subst 8930 8932 8862 8939 8940
refl 8926
law 8942
subst 8929 8925 8862 8941 8943
spec 8905 8920 8906
subst 8924 8926 8863 8944 8945
* 1 8856
+ 8909 8947
* 5 8859
+ 8912 8949
= 8950 1
+ 8856 8947
+ 8859 8949
= 8953 8903
= 8949 1
+ 52 8668
+ 4966 8670
= 8957 1
+ 1 8668
+ 5 8670
= 8960 8
refl 8959
law 8962
subst 8961 8668 8391 8677 8963
+ 1 8670
= 8957 8965
refl 8956
law 8967
subst 8966 52 1 5028 8968
subst 8958 8959 8920 8964 8969
spec 5035 8586 5036
subst 8955 8956 8920 8970 8971
refl 8952
law 8973
subst 8954 8947 8920 8972 8974
+ 1 8949
= 8950 8976
= 8912 1
+ 7141 8709
+ 7141 8711
= 8980 1
+ 51 8709
+ 51 8711
= 8983 216
refl 8982
law 8985
subst 8984 8709 8586 8738 8986
= 8980 8742
refl 8979
law 8989
subst 8988 7141 51 7156 8990
subst 8981 8982 8856 8987 8991
spec 7163 8586 7164
subst 8978 8979 8856 8992 8993
refl 8948
law 8995
subst 8977 8909 8856 8994 8996
subst 8951 8952 8921 8975 8997
spec 5137 8856 8765
subst 8919 8948 8921 8998 8999
subst 8919 8921 8863 8946 9000
refl 8916
law 9002
subst 8918 8910 8863 9001 9003
+ 1 8913
= 8914 9005
refl 8911
law 9007
subst 9006 8909 8856 8994 9008
subst 8915 8916 8864 9004 9009
* 8858 1
+ 55 5135
= 9011 9012
spec 5138 216 5139
spec 9013 8856 9014
subst 8861 8911 8864 9010 9015
subst 8861 8864 8398 8908 9016
* 193 1
s 9018
* 8855 9019
* 8858 8388
= 9021 9011
= 8388 1
+ 8586 51
+ 8590 51
= 9025 1
+ 51 8381
+ 1 9027
spec 6461 8381 6463
+ 8381 51
+ 1 9030
+ 339 51
+ 5 9032
= 9033 8
= 8453 8790
spec 15 8381 876
spec 9035 51 9036
refl 9031
law 9038
subst 9034 9030 9027 9037 9039
spec 8626 51 8627
subst 9026 9031 9028 9040 9041
subst 9026 9028 8856 9029 9042
s 8586
= 1 9025
+ 8586 0
s 9046
+ 8590 0
s 9048
= 9049 193
add0 8586
law 9051
refl 9047
law 9053
subst 9050 9046 8586 9052 9054
addS 8586 0
law 9056
subst 9026 9047 9044 9055 9057
refl 9024
law 9059
subst 9045 9024 9044 9058 9060
= 8388 193
= 8387 1
* 216 1
* 5134 5
= 9065 1
+ 55 8381
+ 5432 339
= 9068 8790
refl 9067
law 9070
subst 9069 55 1 5529 9071
spec 5137 1 8765
subst 9066 9067 8586 9072 9073
= 8387 64
refl 9018
law 9076
subst 9075 193 216 7632 9077
subst 9063 9064 8586 9074 9078
refl 9019
law 9080
subst 9062 9018 8586 9079 9081
subst 9023 9044 9024 9061 9082
subst 9023 9024 8856 9043 9083
refl 9020
law 9085
subst 9022 9019 8856 9084 9086
* 1 8388
= 8389 9088
s 193
= 8386 1
+ 216 51
+ 5134 51
= 9093 1
+ 51 7613
+ 51 7581
= 9096 216
refl 9095
law 9098
subst 9097 7613 216 7615 9099
spec 7015 51 7609
subst 9094 9095 8855 9100 9101
s 216
= 1 9093
+ 216 0
s 9105
+ 5134 0
s 9107
= 9108 193
add0 216
law 9110
refl 9106
law 9112
subst 9109 9105 216 9111 9113
addS 216 0
law 9115
subst 9094 9106 9103 9114 9116
refl 9092
law 9118
subst 9104 9092 9103 9117 9119
= 8386 193
refl 9090
law 9122
subst 9121 193 216 7632 9123
subst 9091 9103 9092 9120 9124
subst 9091 9092 8855 9102 9125
* 9090 9019
refl 9127
law 9128
subst 9089 9090 8855 9126 9129
subst 8390 9020 8857 9087 9130
subst 8390 8857 8398 9017 9131
subst 8390 8398 8401 8854 9132
subst 8384 193 5 8385 9133
mp 8377 8378 9134
intro 9135
mp 8374 876 9136
intro 9137
gen 9138
mp 196 8367 9139
intro 9140
dne 9141
intro 9142
gen 9143
mp 347 8365 9144
intro 9145
spec 198 1 876
= 0 1
imp 9148 89
imp 229 9149
spec 189 0 876
spec 9150 1 9151
mp 229 9152 876
subst 1057 1 0 876 1157
mp 9148 9153 9154
intro 9155
mp 192 9147 9156
intro 9157
gen 9158
mp 338 9146 9159
intro 9160
imp 316 89
all 9162
= 3528 17
imp 9164 89
all 9165
imp 9166 89
imp 9167 89
imp 616 9168
imp 9169 89
imp 9170 89
all 9171
imp 9172 89
* 193 5
spec 300 9174 876
spec 9173 17 9175
imp 624 89
all 9177
imp 9178 89
spec 9177 1 876
imp 3535 624
* 381 1
+ 9182 5
= 9183 512
imp 9184 89
all 9185
imp 9186 89
imp 9187 89
imp 2462 9188
imp 9189 89
imp 9190 2889
all 9191
= 309 519
imp 9193 89
all 9194
imp 9195 89
imp 9196 89
imp 307 9197
imp 9198 89
= 519 318
imp 9200 89
all 9201
imp 9202 89
imp 9203 89
imp 307 9204
imp 9205 89
imp 9199 9206
all 9207
all 9208
spec 329 112 876
spec 9209 17 9210
spec 9192 5 9211
spec 9181 1 9212
mp 316 9213 876
mp 325 9180 9214
intro 9215
mp 9179 876 9216
intro 9217
gen 9218
mp 9163 9176 9219
intro 9220
dne 9221
gen 9222
gen 9223
gen 9224
mp 336 9161 9225
intro 9226
mp 315 876 3658
intro 9228
dne 9229
mp 307 876 9230
mp 313 876 876
intro 9232
intro 9233
mp 315 876 9234
intro 9235
dne 9236
spec 464 1 876
= 1 3671
subst 9239 309 127 876 3682
subst 1053 309 318 3683 9240
mp 319 9238 9241
intro 9242
mp 466 876 9243
intro 9244
gen 9245
mp 312 9237 9246
intro 9247
dne 9248
mp 322 9231 9249
intro 9250
intro 9251
gen 9252
gen 9253
gen 9254
gen 9255
mp 330 9227 9256
intro 9257
= 289 168
imp 9259 89
all 9260
imp 9261 89
imp 9262 89
imp 287 9263
imp 9264 89
imp 9265 89
all 9266
imp 9267 89
imp 299 9268
all 9269
= 7 168
imp 9271 89
all 9272
imp 9273 89
+ 8368 5
= 9275 0
imp 9276 89
all 9277
imp 9278 89
imp 9279 89
imp 9274 9280
imp 9281 89
imp 9282 89
all 9283
imp 9284 89
ind 299
+ 58 0
= 9287 0
imp 9288 89
all 9289
imp 9290 89
imp 9291 89
imp 220 9292
imp 9293 89
spec 9283 0 876
mp 220 876 7546
* 193 0
+ 9297 0
= 9298 0
spec 9289 0 876
* 6 0
+ 9301 0
= 9302 1
mul0 193
law 9304
add0 9297
law 9306
subst 9303 9297 0 9305 9307
mp 9299 9300 9308
intro 9309
mp 9291 9296 9310
intro 9311
mp 9294 9295 9312
intro 9313
mp 9285 9286 9314
+ 571 5
= 9316 283
imp 9317 89
all 9318
imp 9319 89
imp 9320 89
imp 6630 9321
imp 9322 89
imp 9323 89
all 9324
imp 9325 89
mp 293 876 876
intro 9327
intro 9328
mp 295 876 9329
intro 9330
dne 9331
+ 3723 5
= 9333 561
imp 9334 89
all 9335
imp 9336 89
imp 9337 89
imp 6725 9338
imp 9339 89
imp 9340 89
all 9341
imp 9342 89
= 6 283
imp 9344 89
s 168
+ 9346 1
= 9347 561
imp 9348 89
all 9349
imp 9350 89
+ 571 168
= 9352 283
imp 9353 89
all 9354
imp 9355 89
imp 9356 89
imp 9351 9357
imp 9358 89
spec 9341 6 876
imp 7580 89
+ 977 1
= 9362 5
imp 9363 89
all 9364
imp 9365 89
imp 9361 9366
imp 2914 9367
spec 210 6 876
spec 9368 283 9369
mp 2857 9370 876
mp 9345 9371 876
mp 9351 876 9372
+ 288 6
= 9374 168
spec 9354 1 876
+ 568 168
= 9377 1
s 289
s 3705
= 9380 193
refl 9379
law 9382
subst 9381 289 17 876 9383
addS 288 5
law 9385
subst 9378 9379 168 9384 9386
mp 9375 9376 9387
intro 9388
mp 9356 9373 9389
intro 9390
mp 9359 9360 9391
intro 9392
mp 9343 876 9393
intro 9394
+ 571 0
= 9396 283
imp 9397 89
all 9398
imp 9399 89
imp 9400 89
imp 4482 9401
imp 9402 89
spec 9341 0 876
spec 220 112 876
mp 4482 876 9405
* 283 193
+ 9407 0
= 9408 168
spec 9398 193 876
+ 4154 0
= 9411 1
+ 288 283
= 3994 1
+ 64 1
+ 64 168
= 9415 9416
= 1 561
= 1 168
refl 6
law 9420
subst 9419 6 283 876 9421
refl 283
law 9423
subst 9418 283 6 9422 9424
+ 58 6
refl 9426
law 9427
subst 9417 6 283 9425 9428
subst 9414 9374 168 9387 9429
mulS 283 1
law 9431
add0 9407
law 9433
subst 9412 9407 9413 9432 9434
subst 9412 9413 168 9430 9435
mp 9409 9410 9436
intro 9437
mp 9400 9406 9438
intro 9439
mp 9403 9404 9440
intro 9441
mp 9343 876 9442
intro 9443
mp 9345 9395 9444
intro 9445
dne 9446
mp 9343 876 9447
intro 9448
gen 9449
mp 292 9332 9450
intro 9451
dne 9452
intro 9453
mp 295 876 3883
intro 9455
dne 9456
mp 287 9454 9457
mp 9326 876 9458
intro 9459
gen 9460
mp 298 876 9461
intro 9462
dne 9463
intro 9464
gen 9465
mp 9270 9315 9466
gen 9467
mp 301 9258 9468
intro 9469
= 8 283
imp 9471 89
all 9472
imp 9473 89
imp 9474 268
imp 229 9475
all 9476
imp 9477 272
imp 9478 89
imp 9479 89
imp 229 9480
imp 9481 89
imp 9482 89
all 9483
imp 9484 89
imp 280 9485
all 9486
= 8 0
imp 9488 89
all 9489
imp 9490 89
imp 9491 268
imp 229 9492
all 9493
imp 9494 200
imp 9495 89
imp 9496 89
imp 229 9497
imp 9498 89
imp 9499 89
all 9500
imp 9501 89
ind 280
= 59 168
imp 9504 89
all 9505
imp 9506 89
imp 9491 9507
imp 229 9508
all 9509
imp 102 89
imp 9510 9511
imp 9512 89
imp 9513 89
imp 220 9514
imp 9515 89
spec 9500 193 876
= 216 0
imp 9518 89
all 9519
imp 9520 89
spec 181 0 876
imp 108 229
imp 225 9523
all 9524
spec 125 51 876
spec 9525 1 9526
spec 9524 0 9527
mp 229 9528 876
mp 9491 9529 876
mp 9521 9522 9530
intro 9531
dne 9532
intro 9533
intro 9534
gen 9535
mp 9510 876 9536
mp 102 9537 3510
intro 9538
mp 9513 9296 9539
intro 9540
mp 9516 9517 9541
intro 9542
mp 9502 9503 9543
= 8 561
imp 9545 89
all 9546
imp 9547 89
imp 9548 268
imp 229 9549
all 9550
imp 635 89
imp 9551 9552
imp 9553 89
imp 9554 89
imp 229 9555
imp 9556 89
imp 9557 89
all 9558
imp 9559 89
* 5 168
= 216 9561
imp 9562 89
all 9563
imp 9564 89
* 17 283
= 59 9566
imp 9567 89
all 9568
imp 9569 89
imp 9474 9570
imp 229 9571
all 9572
= 113 9561
imp 9574 89
all 9575
imp 9576 89
imp 9577 89
imp 9573 9578
imp 9579 89
imp 9580 89
imp 9565 9581
imp 9582 89
spec 9558 8832 876
= 216 168
imp 9585 89
all 9586
imp 9587 89
spec 236 1 876
spec 235 6 9589
mp 229 9590 876
spec 220 5 876
mp 9588 9591 9592
mp 9565 876 9593
imp 9419 89
= 70 112
imp 9596 89
all 9597
imp 9598 89
= 70 148
imp 9600 89
all 9601
imp 9602 89
imp 9599 9603
spec 249 1 876
spec 248 5 9605
spec 9604 168 9606
imp 363 416
imp 229 9608
spec 9609 1 876
mp 229 9610 876
spec 251 17 6844
spec 209 168 4261
mp 9474 9613 876
mp 9595 9614 876
mp 287 9612 9615
mp 264 9611 9616
mp 268 9607 9617
mp 9570 876 9618
intro 9619
= 64 9561
spec 9568 5 876
= 6969 9566
subst 1057 1 168 876 1157
* 1 283
= 288 9625
spec 66 168 876
spec 9626 5 9627
subst 9623 168 1 9624 9628
mp 9621 9622 9629
intro 9630
mp 9570 876 9631
intro 9632
mp 9595 9620 9633
intro 9634
dne 9635
intro 9636
intro 9637
gen 9638
mp 9573 876 9639
= 8 9561
imp 9641 89
all 9642
imp 9643 89
spec 2609 1 2610
spec 4426 8832 9645
mp 121 9646 876
spec 259 1 876
spec 258 6 9648
mp 9588 9649 9592
mp 9644 9647 9650
mp 9577 9640 9651
intro 9652
mp 9580 9594 9653
intro 9654
mp 9583 9584 9655
intro 9656
intro 9657
mp 121 876 876
intro 9659
intro 9660
mp 273 876 9661
intro 9662
dne 9663
mp 121 9658 9664
intro 9665
mp 271 876 876
intro 9667
intro 9668
mp 273 876 9669
intro 9670
dne 9671
mp 271 9666 9672
intro 9673
mp 274 876 876
intro 9675
intro 9676
mp 276 876 9677
intro 9678
dne 9679
mp 274 9674 9680
intro 9681
mp 276 876 2814
intro 9683
dne 9684
mp 229 9682 9685
intro 9686
mp 277 9687 876
mp 9560 876 9688
intro 9689
gen 9690
mp 279 876 9691
intro 9692
dne 9693
intro 9694
gen 9695
mp 9487 9544 9696
gen 9697
mp 282 9470 9698
intro 9699
+ 4969 1
= 9701 69
imp 9702 89
all 9703
imp 9704 89
= 25 4969
imp 9706 89
all 9707
imp 9708 89
= 113 5813
imp 9710 89
all 9711
imp 9712 89
+ 5813 1
= 9714 5
imp 9715 89
all 9716
imp 9717 89
imp 9718 121
imp 9713 9719
spec 4427 4966 4428
spec 9720 59 9721
= 5 4966
spec 4268 4966 4269
= 1 4969
refl 4966
law 9726
subst 9725 4966 5 4992 9727
mp 9723 9724 9728
mp 9709 9722 9729
= 9714 148
imp 9731 89
all 9732
imp 9733 89
imp 229 9734
imp 6656 9735
= 147 5824
imp 9737 89
all 9738
imp 9739 89
imp 108 9740
imp 964 9741
all 9742
= 885 112
imp 9744 89
all 9745
imp 9746 89
* 364 17
+ 9748 1
= 9749 148
imp 9750 89
all 9751
imp 9752 89
imp 108 9753
imp 9747 9754
all 9755
all 9756
spec 157 5 876
spec 9757 5 9758
spec 9743 51 9759
spec 9736 1 9760
mp 2849 9761 2851
mp 229 9762 876
mp 9705 9730 9763
intro 9764
gen 9765
gen 9766
mp 260 9700 9767
intro 9768
+ 7583 1
= 9770 7581
imp 9771 89
all 9772
imp 9773 89
= 5691 18
imp 9775 89
all 9776
imp 9777 89
imp 9778 4424
all 9779
spec 166 5 876
spec 9780 1 9781
spec 164 51 9782
= 169 7581
imp 9784 89
all 9785
imp 9786 89
= 9770 168
imp 9788 89
all 9789
imp 9790 89
+ 5976 1
= 9792 283
imp 9793 89
all 9794
imp 9795 89
= 9792 5
imp 9797 89
all 9798
imp 9799 89
imp 2914 9800
imp 9796 9801
+ 5147 1
= 9803 17
imp 9804 89
all 9805
imp 9806 89
= 9803 5
imp 9808 89
all 9809
imp 9810 89
imp 108 9811
imp 9807 9812
all 9813
spec 125 7581 876
spec 9814 6 9815
spec 9802 7613 9816
= 7581 6
imp 7585 9800
spec 110 7581 876
spec 9819 6 9820
subst 9419 6 5134 7602 9421
subst 7585 5134 6 9822 7582
mp 9818 9821 9823
mp 9791 9817 9824
= 7 7581
imp 9826 89
all 9827
imp 9828 89
= 665 168
imp 9830 89
all 9831
imp 9832 89
imp 186 2914
imp 9833 9834
spec 2927 193 2928
spec 9835 7613 9836
mp 173 9837 876
= 193 7613
imp 7612 186
spec 110 193 876
spec 9840 7613 9841
subst 7616 7613 216 7615 7630
subst 7612 216 7613 9843 7632
mp 9839 9842 9844
mp 9829 9838 9845
mp 9787 9825 9846
mp 9774 9783 9847
intro 9848
gen 9849
gen 9850
mp 253 9769 9851
intro 9852
= 5470 348
imp 9854 89
all 9855
imp 9856 89
* 112 64
= 9858 69
spec 9855 64 876
* 127 5623
= 9861 1
* 238 5
* 5824 17
= 9864 6969
refl 9863
law 9866
subst 9865 238 17 876 9867
= 1 9864
spec 6333 1 6334
spec 5859 5 9870
subst 9869 9863 9858 9871 9867
subst 9862 9863 69 9868 9872
mp 9859 9860 9873
intro 9874
mp 9857 876 9875
intro 9876
gen 9877
mp 241 876 9878
intro 9879
dne 9880
intro 9881
gen 9882
gen 9883
gen 9884
mp 250 9853 9885
intro 9886
+ 7141 1
= 9888 69
imp 9889 89
all 9890
imp 9891 89
= 216 7141
imp 9893 89
all 9894
imp 9895 89
= 9888 5
imp 9897 89
all 9898
imp 9899 89
imp 9900 229
imp 9896 9901
spec 9525 7141 9526
spec 9902 59 9903
= 51 7141
= 51 1
imp 9906 229
spec 110 51 876
spec 9907 7141 9908
= 1 7141
refl 7141
law 9911
subst 9910 7141 51 7156 9912
mp 9905 9909 9913
mp 9896 9904 9914
= 9888 148
imp 9916 89
all 9917
imp 9918 89
imp 229 9919
imp 493 9920
= 4494 5824
imp 9922 89
all 9923
imp 9924 89
imp 108 9925
imp 359 9926
all 9927
spec 4509 5 4510
spec 9928 51 9929
spec 9921 1 9930
mp 225 9931 876
mp 229 9932 876
mp 9892 9915 9933
intro 9934
intro 9935
gen 9936
gen 9937
mp 237 9887 9938
intro 9939
imp 97 220
spec 175 0 876
spec 9941 1 9942
mp 97 9943 6612
gen 9944
mp 221 9940 9945
intro 9946
spec 2927 1 2928
spec 6606 5 9948
spec 3291 1 3292
mp 108 9950 876
mp 187 9951 876
mp 186 9949 9952
mp 204 9953 876
mp 2905 2906 9954
intro 9955
dne 9956
intro 9957
intro 9958
gen 9959
gen 9960
mp 215 9947 9961
intro 9962
mp 192 9147 876
= 562 112
imp 9965 89
all 9966
imp 9967 89
spec 9966 1 876
+ 561 5
= 9970 1
= 1 133
refl 135
law 9973
subst 9972 135 17 876 9974
subst 1927 17 135 9975 2036
= 9970 128
+ 51 2616
+ 112 193
+ 127 6
= 1 9980
= 9980 1
+ 112 216
+ 127 5134
= 9984 1
+ 51 113
+ 51 1497
= 9987 216
spec 5362 1 5363
refl 9986
law 9990
subst 9988 113 2616 9989 9991
+ 127 216
+ 51 128
= 9993 9994
spec 5374 51 5375
spec 9995 1 9996
subst 9985 9986 9978 9992 9997
= 9980 128
refl 9979
law 10000
subst 9999 193 216 7632 10001
subst 9982 9983 9978 9998 10002
subst 9981 9979 9978 10003 10001
+ 5768 1
+ 5115 5
= 10006 1
+ 5115 1
= 10008 9994
spec 7016 112 7017
spec 10009 1 10010
subst 10007 9986 9978 9992 10011
= 9970 13
refl 665
law 10014
subst 10013 283 5768 5994 10015
subst 9971 10005 9978 10012 10016
subst 9971 9978 9979 10004 10017
subst 9977 193 5 8385 10018
subst 9971 135 17 9976 10019
mp 6601 9969 10020
intro 10021
mp 9968 876 10022
intro 10023
gen 10024
mp 196 9964 10025
intro 10026
dne 10027
mp 6604 876 10028
intro 10029
= 112 1
= 112 113
= 1 5980
refl 7588
law 10034
subst 10033 7588 17 8002 10035
subst 10032 0 1 9154 10036
subst 10031 25 5 876 10037
mp 37 876 10038
intro 10039
dne 10040
mp 6604 876 10041
intro 10042
mp 192 10030 10043
intro 10044
dne 10045
mp 6604 876 10046
intro 10047
gen 10048
mp 107 876 10049
intro 10050
dne 10051
intro 10052
intro 10053
gen 10054
gen 10055
mp 211 9963 10056
intro 10057
imp 186 89
= 8 168
imp 10060 89
all 10061
imp 10062 89
imp 10059 10063
all 10064
imp 206 10065
all 10066
imp 97 89
imp 10068 9491
all 10069
ind 206
mp 97 876 6612
intro 10072
dne 10073
intro 10074
gen 10075
mp 10070 10071 10076
= 25 283
imp 10078 89
all 10079
imp 10080 89
spec 175 1 876
spec 174 17 10082
imp 9552 363
spec 10084 1 876
= 562 6
imp 10086 89
all 10087
imp 10088 89
imp 635 10089
spec 175 17 876
spec 10090 1 10091
mp 121 10092 876
subst 2924 193 5 8385 10093
mp 6604 876 10094
intro 10095
mp 272 10085 10096
mp 264 10083 10097
subst 9548 193 5 8385 10098
mp 10081 876 10099
intro 10100
gen 10101
mp 196 9964 10102
intro 10103
dne 10104
mp 10063 876 10105
intro 10106
spec 97 6 876
subst 9474 0 1 9154 10108
mp 10063 876 10109
intro 10110
mp 192 10107 10111
intro 10112
dne 10113
intro 10114
gen 10115
intro 10116
gen 10117
mp 10067 10077 10118
mp 207 10058 10119
intro 10120
= 193 0
imp 10122 89
= 6 193
imp 10124 89
all 10125
imp 10126 89
imp 10123 10127
imp 198 10128
all 10129
= 0 0
imp 10131 89
= 0 193
imp 10133 89
all 10134
imp 10135 89
imp 10132 10136
ind 198
refl 0
law 10139
mp 10131 876 10140
intro 10141
dne 10142
intro 10143
mp 10137 10138 10144
= 193 193
spec 10125 1 876
refl 193
law 10148
mp 10146 10147 10149
intro 10150
intro 10151
intro 10152
gen 10153
mp 10130 10145 10154
mp 199 10121 10155
intro 10156
mp 186 9949 876
spec 110 1 876
spec 109 5 10159
subst 3322 5 1 876 3324
mp 1057 10160 10161
mp 204 10158 10162
mp 2905 2906 10163
intro 10164
intro 10165
gen 10166
gen 10167
mp 190 10157 10168
intro 10169
nz 1
law 10171
+ 5 193
= 10173 7586
+ 1 6
= 10175 7618
= 6 0
imp 10176 10177
+ 1 168
= 10179 13
= 168 5
imp 10180 10181
all 10182
spec 46 193 876
spec 10183 0 10184
spec 10178 5 10185
+ 17 6
= 10187 1
= 1 7588
refl 7586
law 10190
subst 10189 7586 5 7592 10191
subst 7564 5 7586 10192 876
+ 17 5134
= 10194 1
+ 17 216
= 10196 7574
spec 1896 51 1897
spec 10197 1 10198
subst 10195 6460 7561 7572 10199
= 10187 25
refl 10173
law 10202
subst 10201 193 216 7632 10203
subst 10188 6459 7561 10200 10204
subst 10188 7561 7 7607 10205
subst 10188 7 7586 10193 10206
mp 10174 10186 10207
mp 10122 10172 10208
mp 89 876 10209
intro 10210
gen 10211
mp 179 876 10212
intro 10213
dne 10214
intro 10215
gen 10216
mp 182 10170 10217
intro 10218
spec 9831 1 876
+ 283 5
= 10221 193
= 1 135
refl 25
law 10224
subst 10223 25 5 876 10225
subst 3322 5 25 10226 3324
= 10221 1
+ 51 42
s 25
= 1 814
= 814 1
+ 42 51
+ 5 112
+ 10234 51
= 10235 1
+ 1 7565
spec 6461 17 6463
+ 1 7583
+ 5 5976
= 10240 8
refl 10239
law 10242
subst 10241 7583 7565 7997 10243
+ 10234 1
= 10245 1894
spec 22 17 4916
spec 10246 51 10247
subst 10236 10239 10237 10244 10248
subst 10236 10237 10229 10238 10249
s 42
= 1 10235
+ 42 0
s 10253
+ 10234 0
s 10255
= 10256 193
add0 42
law 10258
refl 10254
law 10260
subst 10257 10253 42 10259 10261
addS 42 0
law 10263
subst 10236 10254 10251 10262 10264
refl 10233
law 10266
subst 10252 10233 10251 10265 10267
= 814 193
spec 2617 1 2618
refl 10230
law 10271
subst 10269 25 42 10270 10272
subst 10232 10251 10233 10268 10273
subst 10232 10233 10229 10250 10274
subst 10231 10230 10229 10275 10272
+ 5768 5
= 10277 1
+ 51 135
= 10279 216
refl 7574
law 10281
subst 10280 25 42 10270 10282
= 10005 9986
spec 7016 17 7017
spec 10284 1 10285
subst 10278 7574 10229 10283 10286
= 10221 13
refl 169
law 10289
subst 10288 168 7565 8012 10290
subst 10228 7573 10229 10287 10291
subst 10228 10229 10230 10276 10292
subst 10222 25 5 10227 10293
mp 170 10220 10294
intro 10295
mp 9833 876 10296
intro 10297
gen 10298
mp 107 876 10299
intro 10300
dne 10301
intro 10302
gen 10303
gen 10304
mp 176 10219 10305
intro 10306
spec 130 1 876
+ 113 5
= 10309 18
= 5691 113
= 1497 112
imp 10311 10312
= 2228 8
= 2227 5
imp 10314 10315
all 10316
spec 40 113 876
spec 10317 17 10318
spec 10313 5 10319
+ 1497 17
= 10321 1
+ 1 10234
+ 133 5
= 1 10324
= 10324 1
+ 17 127
+ 10327 5
= 10328 1
+ 5 2616
spec 32 112 1898
+ 17 1497
= 10332 25
refl 1894
law 10334
subst 10333 113 2616 9989 10335
+ 10327 1
+ 17 128
= 10337 10338
spec 1913 112 1914
spec 10339 1 10340
subst 10329 1894 10330 10336 10341
subst 10329 10330 10323 10331 10342
= 10324 13
spec 5362 5 5363
refl 159
law 10346
subst 10344 135 10234 10345 10347
subst 10326 10245 10323 10343 10348
subst 10325 159 10323 10349 10347
+ 2616 5
+ 5 127
+ 10352 17
= 10353 1
+ 1 135
+ 5 133
= 10356 8
refl 10355
law 10358
subst 10357 135 10234 10345 10359
+ 10352 1
= 10361 5383
spec 22 112 4916
spec 10362 5 10363
subst 10354 10355 10323 10360 10364
= 10321 42
refl 10309
law 10367
subst 10366 113 2616 9989 10368
subst 10322 10351 10323 10365 10369
subst 10322 10323 159 10350 10370
subst 10322 159 18 876 10371
mp 10310 10320 10372
mp 114 10308 10373
intro 10374
mp 132 876 10375
intro 10376
gen 10377
mp 162 876 10378
intro 10379
dne 10380
intro 10381
gen 10382
gen 10383
gen 10384
mp 167 10307 10385
intro 10386
* 364 112
+ 10388 1
= 10389 146
imp 10390 89
all 10391
imp 10392 89
* 512 127
+ 10394 1
= 10395 10388
imp 10396 89
all 10397
imp 10398 89
+ 5599 5470
+ 10388 10400
= 10401 146
spec 10397 10400 876
+ 5624 64
+ 10394 10404
= 10405 6117
= 1 4760
refl 475
law 10408
subst 10407 475 127 876 10409
subst 3673 127 475 10410 3675
* 4760 5
+ 5624 10412
+ 10394 10413
* 4760 1
= 10414 10415
= 1 1497
refl 113
law 10418
subst 10417 113 17 876 10419
subst 1927 17 113 10420 2036
= 10414 1
+ 5599 5739
+ 4801 10423
+ 64 10424
* 475 113
* 4760 1497
= 1 10427
= 10427 1
+ 5 364
* 10430 2616
+ 17 512
* 10432 10352
= 10433 1
+ 64 5599
+ 4801 5739
+ 10435 10436
+ 5623 5624
* 127 512
+ 4820 10439
+ 10438 10440
= 10441 1
+ 5599 10436
+ 64 10443
+ 5624 10440
+ 5623 10445
= 10446 5642
+ 5624 4847
+ 4820 7001
= 10448 10449
spec 8056 4801 8057
spec 10450 5739 10451
refl 10444
law 10453
subst 10447 10443 10424 10452 10454
+ 10438 1
+ 5623 7001
= 10456 10457
spec 5759 5599 5760
spec 10458 10436 10459
subst 10442 10444 10425 10455 10460
* 5 2616
* 364 2616
+ 10462 10463
* 17 10352
* 512 10352
+ 10465 10466
= 10467 1
+ 10435 10463
+ 10438 10466
= 10470 10456
= 10466 1
+ 5131 10388
+ 5443 10394
= 10474 1
+ 4801 10388
+ 4820 10394
= 10477 4847
spec 5450 112 5451
refl 10476
law 10480
subst 10478 10388 5739 10479 10481
+ 1 10394
= 10474 10483
refl 10473
law 10485
subst 10484 5131 4801 5452 10486
subst 10475 10476 10436 10482 10487
* 512 8
+ 5443 5449
= 10489 10490
* 519 8
* 519 5
+ 10493 8200
= 10492 10494
all 10495
spec 74 364 876
spec 10496 1 10497
spec 10491 112 10498
subst 10472 10473 10436 10488 10499
refl 10469
law 10501
subst 10471 10463 10436 10500 10502
+ 1 10466
= 10467 10504
= 10465 1
+ 59 5599
+ 69 5624
= 10508 7876
refl 10507
law 10510
subst 10509 59 64 7061 10511
spec 4983 1 4984
spec 72 112 10513
subst 10506 10507 10435 10512 10514
refl 10464
law 10516
subst 10505 10462 10435 10515 10517
subst 10468 10469 10437 10503 10518
* 10432 1
+ 70 5449
= 10520 10521
* 135 1
+ 238 59
= 10523 10524
all 10525
spec 80 5 876
spec 10526 364 10527
spec 10522 2616 10528
subst 10434 10464 10437 10519 10529
subst 10434 10437 10425 10461 10530
* 10430 113
* 10432 1497
= 10533 10520
refl 10532
law 10535
subst 10534 113 2616 9989 10536
* 1 1497
= 10427 10538
spec 5077 5 5078
refl 10426
law 10541
subst 10539 475 10430 10540 10542
subst 10429 10532 10431 10537 10543
subst 10429 10431 10425 10531 10544
subst 10428 10426 10425 10545 10542
+ 4801 5599
+ 64 10547
+ 5739 10548
+ 4820 5624
+ 5623 10550
+ 10439 10551
= 10552 1
+ 5739 10547
+ 64 10554
+ 10439 10550
+ 5623 10556
= 10557 5642
= 10556 1
+ 5739 5599
+ 4801 10560
+ 10439 5624
+ 4820 10562
= 10563 4847
+ 10439 1
+ 1 10439
= 10565 10566
spec 15 5739 876
spec 10567 5599 10568
refl 10561
law 10570
subst 10564 10560 10423 10569 10571
+ 10439 4847
+ 4820 10565
= 10573 10574
* 364 519
+ 10576 8
+ 10576 1
+ 5 10578
= 10577 10579
all 10580
spec 34 5739 876
spec 10581 4801 10582
spec 10575 5599 10583
subst 10559 10561 10424 10572 10584
refl 10555
law 10586
subst 10558 10554 10424 10585 10587
+ 10439 5642
+ 5623 10565
= 10589 10590
spec 10581 64 10582
spec 10591 10547 10592
subst 10553 10555 10425 10588 10593
* 475 1
+ 5599 10595
+ 5739 10596
+ 10439 10413
= 10598 10565
= 10413 1
+ 64 4801
+ 5599 10601
+ 5623 4820
+ 5624 10603
= 10604 1
+ 5599 4801
+ 64 10606
+ 5624 4820
+ 5623 10608
= 10609 5642
spec 7877 4801 7878
refl 10607
law 10612
subst 10610 10606 10547 10611 10613
+ 5624 5642
= 10615 10457
spec 8056 64 8057
spec 10616 4801 10617
subst 10605 10607 10548 10614 10618
= 10413 7001
= 10412 1
* 10430 1
* 10432 5
= 10623 1
+ 59 5131
+ 69 5443
= 10626 1
+ 64 5131
+ 5623 5443
= 10629 5642
refl 10628
law 10631
subst 10630 5131 4801 5452 10632
= 10626 5456
refl 10625
law 10635
subst 10634 59 64 7061 10636
subst 10627 10628 10601 10633 10637
spec 10522 1 10528
subst 10624 10625 10601 10638 10639
= 10412 64
refl 10595
law 10642
subst 10641 475 10430 10540 10643
subst 10621 10622 10601 10640 10644
refl 10596
law 10646
subst 10620 10595 10601 10645 10647
subst 10600 10602 10548 10619 10648
refl 10597
law 10650
subst 10599 10596 10548 10649 10651
+ 1 10413
= 10414 10653
+ 10388 10596
refl 10655
law 10656
subst 10654 10388 5739 10479 10657
subst 10422 10597 10549 10652 10658
subst 10422 10549 10425 10594 10659
subst 10422 10425 10426 10546 10660
subst 10416 113 17 10421 10661
subst 10406 475 127 10411 10662
mp 10402 10403 10663
intro 10664
mp 10399 876 10665
intro 10666
gen 10667
mp 116 876 10668
intro 10669
dne 10670
mp 10393 876 10671
intro 10672
gen 10673
mp 131 876 10674
intro 10675
dne 10676
intro 10677
intro 10678
gen 10679
gen 10680
gen 10681
gen 10682
mp 158 10387 10683
intro 10684
+ 364 112
+ 10686 1
= 10687 133
imp 10688 89
all 10689
imp 10690 89
+ 512 127
+ 10692 1
= 10693 10686
imp 10694 89
all 10695
imp 10696 89
+ 10686 8
= 10698 133
spec 10695 8 876
+ 10692 18
= 10701 2616
+ 4760 1
= 10701 10703
= 10701 1
+ 112 364
+ 5 10706
+ 1 10707
+ 475 113
+ 4760 1497
= 1 10710
= 10710 1
+ 10430 2616
+ 10432 10352
= 10714 1
+ 1 10706
+ 5 10716
spec 32 10706 1898
+ 364 2616
+ 5 10719
+ 512 10352
+ 17 10721
= 10722 25
= 10721 1
+ 1 10686
+ 5 10692
= 10726 8
spec 5077 112 5078
refl 10725
law 10729
subst 10727 10686 10706 10728 10730
+ 512 8
+ 5 1989
= 10732 10733
+ 519 8
+ 5 1998
= 10735 10736
all 10737
spec 34 364 876
spec 10738 1 10739
spec 10734 112 10740
subst 10724 10725 10716 10731 10741
refl 10720
law 10743
subst 10723 10719 10716 10742 10744
+ 10432 1
+ 17 1989
= 10746 10747
spec 1913 364 1914
spec 10748 2616 10749
subst 10715 10720 10717 10745 10750
subst 10715 10717 10708 10718 10751
+ 10430 113
+ 10432 1497
= 10754 10746
refl 10753
law 10756
subst 10755 113 2616 9989 10757
+ 1 1497
= 10710 10759
refl 10709
law 10761
subst 10760 475 10430 10540 10762
subst 10712 10753 10713 10758 10763
subst 10712 10713 10708 10752 10764
subst 10711 10709 10708 10765 10762
+ 10706 13
+ 127 512
+ 10768 1853
= 10769 1
+ 1 10430
+ 112 10771
+ 5 10432
+ 127 10773
= 10774 1
+ 112 10430
+ 1 10776
+ 127 10432
+ 5 10778
= 10779 8
+ 127 25
= 10781 10338
spec 5374 5 5375
spec 10782 364 10783
refl 10777
law 10785
subst 10780 10776 10707 10784 10786
spec 5384 10430 5385
subst 10775 10777 10708 10787 10788
+ 364 13
+ 112 10790
+ 512 1853
+ 127 10792
= 10793 128
= 10792 1
+ 1 475
+ 5 4760
= 10797 8
refl 10796
law 10799
subst 10798 475 10430 10540 10800
spec 10734 5 10740
subst 10795 10796 10771 10801 10802
refl 10791
law 10804
subst 10794 10790 10771 10803 10805
+ 10768 1
+ 127 1989
= 10807 10808
+ 475 1
= 10810 5371
all 10811
spec 23 112 876
spec 10812 364 10813
spec 10809 13 10814
subst 10770 10791 10772 10806 10815
subst 10770 10772 10708 10789 10816
+ 10706 8
+ 10768 18
= 10819 10807
refl 10818
law 10821
subst 10820 8 13 1881 10822
+ 1 18
= 10701 10824
refl 10698
law 10826
subst 10825 10686 10706 10728 10827
subst 10705 10818 10767 10823 10828
subst 10705 10767 10708 10817 10829
subst 10705 10708 10709 10766 10830
subst 10704 113 17 10421 10831
subst 10702 475 127 10411 10832
mp 10699 10700 10833
intro 10834
mp 10697 876 10835
intro 10836
gen 10837
mp 116 876 10838
intro 10839
dne 10840
mp 10691 876 10841
intro 10842
gen 10843
mp 131 876 10844
intro 10845
dne 10846
intro 10847
intro 10848
gen 10849
gen 10850
gen 10851
gen 10852
mp 145 10685 10853
intro 10854
= 5382 17
spec 9745 8 876
+ 364 18
= 10858 1
= 10858 13
= 1 2227
subst 10861 1497 112 876 2406
refl 112
law 10863
subst 6803 112 1497 10862 10864
+ 1 10352
+ 2227 5
= 1 10867
= 10867 1
+ 2613 5
= 10870 1
+ 5 3707
spec 32 127 1898
+ 17 475
= 10874 25
spec 5148 1 5149
refl 5383
law 10877
subst 10875 128 3707 10876 10878
+ 2613 1
+ 17 885
= 10880 10881
spec 1913 127 1914
spec 10882 1 10883
subst 10871 5383 10872 10879 10884
subst 10871 10872 10866 10873 10885
= 10867 13
spec 5148 5 5149
refl 5691
law 10889
subst 10887 1497 10352 10888 10890
subst 10869 10361 10866 10886 10891
subst 10868 5691 10866 10892 10890
+ 127 13
+ 364 1853
= 10895 1
+ 5 2227
= 10897 8
refl 10759
law 10899
subst 10898 1497 10352 10888 10900
all 10734
spec 34 127 876
spec 10902 1 10903
spec 5373 5 10904
subst 10896 10759 10866 10901 10905
= 10858 885
refl 5382
law 10908
subst 10907 8 13 1881 10909
subst 10859 10894 10866 10906 10910
subst 10859 10866 5691 10893 10911
subst 10860 1497 112 10865 10912
subst 10859 113 17 10421 10913
mp 10856 10857 10914
intro 10915
mp 9747 876 10916
intro 10917
gen 10918
mp 116 876 10919
intro 10920
dne 10921
mp 4424 876 10922
intro 10923
gen 10924
mp 116 876 10925
intro 10926
dne 10927
intro 10928
intro 10929
gen 10930
gen 10931
gen 10932
mp 126 10855 10933
intro 10934
= 7586 1
spec 106 0 876
= 7588 1
subst 10938 5 1 876 7592
mp 10936 10937 10939
intro 10940
intro 10941
gen 10942
gen 10943
mp 111 10935 10944
intro 10945
= 7613 193
spec 100 51 876
= 1 6
subst 10949 193 216 7632 10149
subst 7617 216 193 10950 7615
mp 10947 10948 10951
intro 10952
gen 10953
mp 103 10946 10954
intro 10955
spec 95 1 876
spec 3 1 876
mp 3 10957 10958
intro 10959
gen 10960
mp 98 10956 10961
intro 10962
= 7618 1
spec 90 0 876
mp 10964 10965 7622
intro 10966
gen 10967
mp 93 10963 10968
intro 10969
* 69 193
* 5 193
* 17 10972
= 10971 10973
imp 84 10974
all 10975
* 59 0
* 1 0
* 5 10978
= 10977 10979
ind 84
* 69 0
= 10982 1
* 5 0
* 17 0
= 10985 70
= 1 10984
mul0 1
law 10988
refl 10978
law 10990
subst 10987 10978 0 10989 10991
refl 10984
law 10993
subst 10986 0 10978 10992 10994
= 1 10985
mul0 5
law 10997
subst 10996 10984 0 10998 10994
subst 9148 10984 10979 10995 10999
mul0 59
law 11001
subst 10983 0 10979 11000 11002
mp 10980 10981 11003
* 348 6
= 11005 1
+ 82 69
* 348 5
+ 11008 348
= 11009 1
+ 83 69
+ 8307 348
= 11012 1
+ 59 5
* 17 11014
+ 69 17
* 112 11016
= 11017 238
* 17 6
= 1 11019
mulS 5 1
law 11021
refl 10972
law 11023
subst 11020 10972 11014 11022 11024
refl 11015
law 11026
subst 11018 11014 10972 11025 11027
= 1 11017
+ 69 1
* 112 11030
+ 8307 238
= 11031 11032
spec 5827 59 5828
spec 11033 5 11034
subst 11029 11015 11011 11035 11027
subst 11013 11015 10973 11028 11036
= 11009 7366
refl 11007
law 11039
subst 11038 82 83 876 11040
subst 11010 11011 10973 11037 11041
mulS 69 1
law 11043
subst 11006 11007 10973 11042 11044
intro 11045
gen 11046
mp 10976 11004 11047
gen 11048
gen 11049
mp 87 10970 11050
intro 11051
* 1727 5
= 11053 1
* 1 18
* 5 1727
= 11056 1
+ 6969 64
+ 5599 5623
= 11059 1
+ 70 64
+ 148 5623
+ 148 1
= 11062 11063
spec 66 1 876
spec 65 5 11065
refl 11061
law 11067
subst 11064 64 59 11066 11068
+ 1 5623
= 11059 11070
spec 65 17 11065
refl 11058
law 11073
subst 11071 6969 70 11072 11074
subst 11060 11061 77 11069 11075
* 5 113
+ 5599 59
= 11077 11078
spec 73 17 5020
spec 11079 5 11080
subst 11057 11058 77 11076 11081
* 1727 1
* 1 1727
= 11083 11084
spec 66 18 876
spec 11085 1 11086
subst 11054 11055 77 11082 11087
gen 11088
gen 11089
gen 11090
mp 81 11052 11091
intro 11092
* 17 10173
* 17 193
+ 69 11095
= 11094 11096
imp 72 11097
all 11098
* 5 7618
+ 59 10984
= 11100 11101
ind 72
* 17 7586
= 11104 1
= 69 1
+ 59 0
+ 69 0
= 11108 11030
refl 11107
law 11110
subst 11109 0 10984 10999 11111
= 1 11108
add0 59
law 11114
subst 11113 11107 59 11115 11111
subst 11106 11107 11101 11112 11116
= 11104 70
refl 11100
law 11119
subst 11118 7618 1 7622 11120
subst 11105 59 11101 11117 11121
mp 11102 11103 11122
* 112 10187
= 11124 1
* 17 9
* 112 833
= 11127 1
+ 68 17
* 112 18
+ 11130 112
= 11131 1
+ 71 17
+ 348 148
+ 11134 112
= 11135 1
+ 70 17
+ 69 11137
+ 148 112
+ 348 11139
+ 348 1
= 11140 11141
* 112 6
= 1 11143
mulS 17 1
law 11145
refl 11095
law 11147
subst 11144 11095 11137 11146 11148
refl 11138
law 11150
subst 11142 11137 11095 11149 11151
+ 11134 1
+ 348 11063
= 11153 11154
+ 5594 5
+ 11156 1
+ 5594 8
= 11157 11158
all 11159
spec 23 69 876
spec 11160 70 11161
spec 11155 17 11162
subst 11136 11138 11096 11152 11163
= 11131 2616
refl 11129
law 11166
subst 11165 68 71 876 11167
subst 11132 11133 11096 11164 11168
mulS 17 8
law 11170
subst 11128 11129 11096 11169 11171
= 11124 238
addS 5 1
law 11174
refl 11094
law 11176
subst 11173 10173 9 11175 11177
subst 11125 11126 11096 11172 11178
intro 11179
gen 11180
mp 11099 11123 11181
gen 11182
gen 11183
mp 75 11093 11184
intro 11185
= 10972 9174
imp 65 11187
all 11188
= 10978 48
ind 65
= 10984 1
* 0 5
= 1 11193
spec 49 1 876
refl 48
law 11196
subst 11194 48 0 11195 11197
subst 11192 0 48 11198 10989
mp 11190 11191 11199
= 11019 1
= 11016 1
+ 64 5
* 6 17
= 1 11204
spec 62 1 876
spec 61 5 11206
refl 9174
law 11208
subst 11205 9174 11203 11207 11209
= 11016 42
refl 11014
law 11212
subst 11211 59 64 876 11213
subst 11202 11203 9174 11210 11214
subst 11201 11014 9174 11215 11022
intro 11216
gen 11217
mp 11189 11200 11218
gen 11219
mp 67 11186 11220
intro 11221
* 6 193
+ 10972 193
= 11223 11224
imp 61 11225
all 11226
+ 10978 0
= 9297 11228
ind 61
= 9301 1
+ 10984 0
= 1 11232
add0 10978
law 11234
refl 11228
law 11236
subst 11233 11228 10978 11235 11237
subst 9148 10978 11228 11238 10992
subst 11231 0 11228 11239 9305
mp 11229 11230 11240
* 168 6
= 11242 1
+ 7841 168
= 11244 1
+ 60 6
+ 69 5
+ 11247 168
= 11248 1
+ 60 5
s 11250
+ 11247 17
s 11252
= 11253 1
+ 11014 1
s 11255
+ 11016 5
s 11257
= 11258 1
+ 11014 193
+ 11016 6
= 11261 10175
refl 11260
law 11263
subst 11262 11014 10972 11025 11264
= 1 11261
addS 11014 1
law 11267
subst 11266 11260 11256 11268 11264
subst 11259 11260 11224 11265 11269
= 11253 193
+ 11247 1
+ 11030 5
= 11272 11273
+ 445 1
+ 11141 5
= 11275 11276
all 11277
spec 29 59 876
spec 11278 1 11279
spec 11274 5 11280
refl 11251
law 11282
subst 11271 11250 11255 11281 11283
subst 11254 11256 11224 11270 11284
addS 60 5
law 11286
subst 11249 11251 11224 11285 11287
= 11244 10179
subst 11289 58 60 876 9428
subst 11245 11246 11224 11288 11290
mulS 6 1
law 11292
subst 11243 9426 11224 11291 11293
intro 11294
gen 11295
mp 11227 11241 11296
gen 11297
mp 63 11222 11298
intro 11299
* 51 193
= 11301 193
imp 56 11302
all 11303
* 51 0
= 11305 0
ind 56
mul0 51
law 11308
mp 11306 11307 11309
* 51 6
= 11311 1
+ 55 51
+ 5432 51
= 11314 1
+ 55 0
s 11316
+ 5432 0
s 11318
= 11319 1
s 55
s 5432
= 11322 193
refl 11321
law 11324
subst 11323 55 1 876 11325
= 11319 193
add0 55
law 11328
refl 11317
law 11330
subst 11327 11316 55 11329 11331
subst 11320 11321 193 11326 11332
addS 55 0
law 11334
subst 11315 11317 193 11333 11335
mulS 51 1
law 11337
subst 11312 11313 193 11336 11338
intro 11339
gen 11340
mp 11304 11310 11341
mp 57 11300 11342
intro 11343
= 4966 1
+ 10978 1
+ 10984 5
= 11347 1
= 11347 13
refl 11346
law 11350
subst 11349 10978 0 10989 11351
subst 11348 2 1 10958 11352
mulS 1 0
law 11354
subst 11345 11346 1 11353 11355
gen 11356
mp 54 11344 11357
intro 11358
* 0 193
= 11360 0
imp 49 11361
all 11362
* 0 0
= 11364 0
ind 49
mul0 0
law 11367
mp 11365 11366 11368
* 0 6
= 11370 1
+ 48 0
+ 11193 0
= 11373 1
add0 48
law 11375
subst 11374 48 0 876 11376
mulS 0 1
law 11378
subst 11371 11372 0 11377 11379
intro 11380
gen 11381
mp 11363 11369 11382
mp 50 11359 11383
intro 11384
= 113 25
imp 11386 3704
= 128 8
= 127 5
imp 11388 11389
all 11390
spec 40 17 876
spec 11391 5 11392
spec 11387 1 11393
= 10234 1
spec 14 5 7614
subst 11395 13 8 11396 876
subst 1704 42 8 11397 10270
mp 36 11394 11398
intro 11399
gen 11400
gen 11401
gen 11402
mp 47 11385 11403
intro 11404
+ 17 193
= 11406 10173
imp 11407 37
imp 38 11408
all 11409
= 7586 7618
imp 11411 104
ind 38
subst 10938 7618 1 7622 876
subst 1052 7586 1 11414 10192
intro 11415
mp 11412 11413 11416
= 10230 9
inj 25 8
law 11419
+ 112 6
= 11421 1
subst 11422 10173 9 11175 876
= 1 11421
addS 17 1
law 11425
refl 11406
law 11427
subst 11424 11406 10230 11426 11428
subst 10232 11406 9 11423 11429
mp 11418 11420 11430
mp 36 876 11431
intro 11432
intro 11433
gen 11434
mp 11410 11417 11435
gen 11436
gen 11437
mp 41 11405 11438
intro 11439
+ 112 18
= 11441 1
+ 1727 5
= 11443 1
+ 1853 1
+ 17 112
+ 11446 1
= 11447 5669
spec 1913 17 1914
spec 11448 1 11449
= 11443 13
spec 2617 5 2618
refl 19
law 11453
subst 11451 18 1853 11452 11454
subst 11444 11445 31 11450 11455
= 1 11443
+ 1727 1
= 11458 5668
spec 5693 5 5694
spec 11459 1 11460
subst 11457 19 20 11461 11454
subst 11442 19 31 11456 11462
gen 11463
gen 11464
gen 11465
mp 35 11440 11466
intro 11467
+ 17 13
+ 135 17
= 1 11470
spec 5693 1 5694
spec 1912 5 11472
refl 26
law 11474
subst 11471 26 11469 11473 11475
= 11441 113
refl 20
law 11478
subst 11477 8 13 1881 11479
subst 11442 11469 26 11476 11480
subst 11444 20 26 11481 11461
gen 11482
gen 11483
gen 11484
mp 30 11468 11485
intro 11486
+ 18 193
+ 17 10173
= 11488 11489
imp 21 11490
all 11491
+ 8 0
+ 5 7618
= 11493 11494
ind 21
+ 18 0
= 11497 1
= 18 25
= 1 7586
refl 7618
law 11501
subst 11500 7618 1 7622 11502
subst 11499 1 7618 11503 1842
add0 8
law 11505
subst 11498 8 11494 11504 11506
mp 11495 11496 11507
+ 1727 6
= 11509 1
s 19
s 11443
= 11512 1
s 20
s 11441
= 11515 1
+ 17 9
+ 112 833
= 11518 113
= 1 10187
subst 11520 10173 9 11175 10203
refl 11517
law 11522
subst 11519 9 10173 11521 11523
= 1 11518
addS 17 8
law 11526
subst 11525 11517 11514 11527 11523
subst 11516 11517 11489 11524 11528
= 11512 193
refl 11511
law 11531
subst 11530 19 20 876 11532
subst 11513 11514 11489 11529 11533
addS 18 1
law 11535
subst 11510 11511 11489 11534 11536
intro 11537
gen 11538
mp 11492 11508 11539
gen 11540
gen 11541
mp 24 11487 11542
intro 11543
= 10173 7556
imp 14 11545
all 11546
= 7618 2
ind 14
+ 0 5
= 1 11550
refl 2
law 11552
subst 11551 2 1 10958 11553
subst 10936 1 2 11554 7622
mp 11548 11549 11555
= 833 1
s 13
= 1 7559
spec 11 1 876
spec 10 5 11560
subst 11559 7556 11558 11561 7634
= 833 193
refl 9
law 11564
subst 11563 8 13 876 11565
subst 11557 11558 7556 11562 11566
subst 10188 9 7556 11567 11175
intro 11568
gen 11569
mp 11547 11556 11570
gen 11571
mp 16 11544 11572
intro 11573
+ 6 193
s 10173
= 11575 11576
imp 10 11577
all 11578
+ 193 0
= 11580 7619
ind 10
+ 6 0
= 11583 1
subst 10124 1 7618 11503 10149
add0 193
law 11586
subst 11584 193 7619 11585 11587
mp 11581 11582 11588
+ 168 6
= 11590 1
s 7
s 7562
= 11593 1
s 9
s 833
= 11596 193
refl 11595
law 11598
subst 11597 9 10173 11521 11599
= 11593 193
refl 11592
law 11602
subst 11601 7 9 876 11603
subst 11594 11595 11576 11600 11604
addS 6 1
law 11606
subst 11591 11592 11576 11605 11607
intro 11608
gen 11609
mp 11579 11589 11610
gen 11611
mp 12 11574 11612
intro 11613
+ 0 193
= 11615 193
imp 3 11616
all 11617
+ 0 0
= 11619 0
ind 3
add0 0
law 11622
mp 11620 11621 11623
+ 0 6
= 11625 1
s 2
s 11550
= 11628 193
refl 11627
law 11630
subst 11629 2 1 876 11631
addS 0 1
law 11633
subst 11626 11627 193 11632 11634
intro 11635
gen 11636
mp 11618 11624 11637
mp 4 11614 11638"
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
    (link Peanis.Theory.pa target part6.rest 5 result7
    (link Peanis.Theory.pa target part7.rest 1 result8 bodyOk)))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (n9 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + (n9 + n11))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + (n10 + n11))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (n6 = (n5 + n7))))))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + n5)))) → (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n7)))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n10)))) → (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (n9 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + (n9 + n11))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + (n10 + n11))))))))))))) → (n6 = (n5 + n7)))))))))))))))) :=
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
