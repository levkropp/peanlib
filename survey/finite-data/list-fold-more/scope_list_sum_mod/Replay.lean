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
v n9
* 83 85
s 86
= 84 87
imp 88 10
all 89
imp 90 10
v n10
* 2 87
+ 93 82
= 92 94
imp 95 10
all 96
imp 97 10
imp 98 10
imp 91 99
imp 100 10
* 83 33
s 102
= 84 103
imp 104 10
all 105
imp 106 10
* 2 103
+ 108 82
= 40 109
imp 110 10
all 111
imp 112 10
imp 113 10
imp 107 114
imp 115 10
+ 5 2
s 26
* 118 85
s 119
= 117 120
imp 121 10
all 122
imp 123 10
* 2 120
+ 125 4
= 92 126
imp 127 10
all 128
imp 129 10
imp 130 10
imp 124 131
imp 132 10
* 118 33
s 134
= 3 135
imp 136 10
all 137
imp 138 10
* 2 135
+ 140 0
= 40 141
imp 142 10
all 143
imp 144 10
imp 145 10
imp 139 146
imp 147 10
= 3 85
imp 149 10
all 150
imp 151 10
v n12
* 1 153
s 154
= 25 155
imp 156 10
all 157
imp 158 10
v n13
* 2 155
+ 161 14
= 160 162
imp 163 10
all 164
imp 165 10
imp 166 10
imp 159 167
imp 168 10
* 1 92
s 170
= 32 171
imp 172 10
all 173
imp 174 10
v n11
* 2 171
+ 177 6
= 176 178
imp 179 10
all 180
imp 181 10
imp 182 10
imp 175 183
imp 184 10
= 85 82
= 2 6
imp 186 187
= 84 92
imp 189 10
all 190
imp 191 10
= 32 92
imp 193 10
all 194
imp 195 10
* 92 2
+ 197 6
= 198 14
imp 199 10
all 200
imp 201 10
imp 202 10
imp 196 203
imp 204 10
imp 192 205
imp 206 10
imp 188 207
imp 208 10
+ 4 14
s 210
+ 211 2
v n5
s 213
s 214
v n14
* 215 216
s 217
= 212 218
imp 219 10
all 220
imp 221 10
v n15
* 2 218
+ 224 210
= 223 225
imp 226 10
all 227
imp 228 10
imp 229 10
imp 222 230
imp 231 10
+ 0 6
s 233
+ 234 2
* 215 153
s 236
= 235 237
imp 238 10
all 239
imp 240 10
* 2 237
+ 242 233
= 160 243
imp 244 10
all 245
imp 246 10
imp 247 10
imp 241 248
imp 249 10
imp 250 10
imp 232 251
imp 252 10
imp 253 10
imp 209 254
imp 255 10
imp 256 10
all 257
imp 258 10
imp 259 10
all 260
imp 261 10
imp 185 262
imp 169 263
imp 152 264
all 265
all 266
all 267
= 4 82
= 6 0
imp 269 270
= 84 213
imp 272 10
all 273
imp 274 10
= 25 213
imp 276 10
all 277
imp 278 10
* 213 2
+ 280 14
= 281 4
imp 282 10
all 283
imp 284 10
imp 285 10
imp 279 286
imp 287 10
imp 275 288
imp 289 10
imp 271 290
imp 291 10
= 2 14
imp 269 293
= 32 213
imp 295 10
all 296
imp 297 10
+ 280 6
= 299 0
imp 300 10
all 301
imp 302 10
imp 303 10
imp 298 304
imp 305 10
imp 275 306
imp 307 10
imp 294 308
imp 309 10
= 6 2
imp 310 311
imp 292 312
imp 268 313
imp 148 314
imp 133 315
imp 116 316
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
imp 328 10
imp 81 329
imp 330 10"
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
= 59 0
bot
imp 88 89
all 90
imp 91 89
all 92
= 8 5
imp 94 89
all 95
imp 96 89
all 97
= 2 5
imp 99 89
all 100
imp 101 89
all 102
= 8 6
imp 104 89
all 105
imp 106 89
all 107
= 5 1
= 25 5
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 1
= 118 17
imp 119 89
all 120
imp 121 89
= 118 5
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
v n4
+ 132 1
= 133 117
imp 134 89
all 135
imp 136 89
+ 132 17
+ 138 1
+ 117 5
= 139 140
imp 141 89
all 142
imp 143 89
imp 113 144
imp 137 145
all 146
all 147
all 148
all 149
* 132 17
+ 151 1
* 117 5
= 152 153
imp 154 89
all 155
imp 156 89
imp 113 157
imp 137 158
all 159
all 160
all 161
all 162
+ 140 1
= 164 18
imp 165 89
all 166
imp 167 89
imp 168 122
all 169
all 170
all 171
s 17
+ 173 1
= 174 6
imp 175 89
all 176
imp 177 89
imp 113 178
all 179
all 180
= 7 5
imp 182 89
all 183
imp 184 89
imp 185 89
all 186
= 174 5
imp 188 89
all 189
imp 190 89
imp 109 89
imp 191 192
all 193
all 194
= 1 0
imp 196 89
s 1
= 5 198
imp 199 89
all 200
imp 201 89
imp 197 202
all 203
imp 113 89
= 8 17
imp 206 89
all 207
imp 208 89
imp 205 209
all 210
all 211
imp 192 191
imp 113 213
all 214
all 215
imp 209 109
imp 113 217
all 218
all 219
+ 51 1
= 221 6
imp 222 89
all 223
imp 224 89
all 225
= 221 17
imp 227 89
all 228
imp 229 89
= 221 5
imp 231 89
all 232
imp 233 89
= 221 69
imp 235 89
all 236
imp 237 89
imp 234 238
imp 230 239
all 240
all 241
* 117 1
= 243 17
imp 244 89
all 245
imp 246 89
= 243 69
imp 248 89
all 249
imp 250 89
imp 247 251
all 252
all 253
all 254
imp 178 113
all 256
all 257
= 25 69
imp 259 89
all 260
imp 261 89
imp 234 262
all 263
all 264
= 8 117
imp 266 89
all 267
imp 268 89
= 59 17
imp 270 89
all 271
imp 272 89
imp 269 273
imp 234 274
all 275
imp 126 89
imp 276 277
imp 278 89
imp 279 89
imp 234 280
imp 281 89
imp 282 89
all 283
imp 284 89
all 285
all 286
s 117
= 7 288
imp 289 89
all 290
imp 291 89
* 288 1
+ 293 5
= 294 17
imp 295 89
all 296
imp 297 89
imp 298 89
imp 292 299
imp 300 89
imp 301 89
all 302
imp 303 89
all 304
all 305
* 173 117
s 307
= 7 308
imp 309 89
all 310
imp 311 89
* 308 1
+ 313 5
= 314 132
imp 315 89
all 316
imp 317 89
imp 318 89
imp 312 319
imp 320 89
* 1 308
+ 322 5
= 132 323
imp 324 89
all 325
imp 326 89
imp 327 89
imp 312 328
imp 329 89
imp 321 330
all 331
all 332
all 333
all 334
imp 330 89
all 336
imp 337 89
all 338
all 339
all 340
imp 234 202
all 342
* 5 5
* 5 344
s 345
= 58 346
imp 347 89
all 348
imp 349 89
imp 234 350
all 351
* 117 17
* 353 59
* 153 70
= 354 355
all 356
all 357
all 358
all 359
= 221 132
imp 361 89
all 362
imp 363 89
= 8 132
imp 365 89
all 366
imp 367 89
v n5
= 59 369
imp 370 89
all 371
imp 372 89
imp 368 373
imp 234 374
all 375
= 25 117
imp 377 89
all 378
imp 379 89
= 7 17
imp 381 89
all 382
imp 383 89
* 173 369
s 385
* 386 5
* 288 369
s 388
* 389 1
s 390
= 387 391
imp 392 89
all 393
imp 394 89
imp 395 89
all 396
imp 397 89
imp 384 398
imp 380 399
imp 376 400
imp 364 401
all 402
all 403
all 404
all 405
s 70
* 5 407
+ 408 1
* 17 409
s 410
s 69
* 412 407
= 411 413
all 414
all 415
all 416
= 59 117
imp 418 89
all 419
imp 420 89
imp 209 421
imp 234 422
all 423
= 7 117
imp 425 89
all 426
imp 427 89
* 6 132
s 429
* 430 1
* 288 132
s 432
* 433 17
s 434
= 431 435
imp 436 89
all 437
imp 438 89
imp 428 439
all 440
imp 441 89
all 442
imp 443 89
imp 424 444
imp 230 445
all 446
all 447
s 293
+ 353 5
* 449 450
+ 17 451
* 1 450
+ 453 17
* 454 288
+ 455 5
= 452 456
all 457
all 458
all 459
all 460
= 174 433
imp 462 89
all 463
imp 464 89
* 1 433
+ 466 17
= 369 467
imp 468 89
all 469
imp 470 89
imp 471 89
imp 465 472
imp 473 89
* 433 1
= 475 5
imp 476 89
all 477
imp 478 89
+ 369 5
= 480 467
imp 481 89
all 482
imp 483 89
imp 484 89
imp 465 485
imp 486 89
imp 479 487
imp 474 488
all 489
all 490
all 491
all 492
all 493
= 221 117
imp 495 89
all 496
imp 497 89
= 59 132
imp 499 89
all 500
imp 501 89
imp 269 502
imp 234 503
all 504
= 5 467
imp 506 89
all 507
imp 508 89
imp 509 89
imp 465 510
imp 511 89
= 174 369
imp 513 89
all 514
imp 515 89
v n6
* 173 517
s 518
= 7 519
imp 520 89
all 521
imp 522 89
v n7
* 1 519
+ 525 5
= 524 526
imp 527 89
all 528
imp 529 89
imp 530 89
imp 523 531
imp 532 89
= 117 526
imp 534 89
all 535
imp 536 89
imp 537 89
imp 523 538
imp 539 89
imp 533 540
imp 516 541
all 542
all 543
imp 544 89
imp 512 545
imp 546 89
imp 547 89
all 548
imp 549 89
imp 269 550
imp 505 551
imp 498 552
all 553
all 554
all 555
all 556
imp 330 368
all 558
all 559
all 560
all 561
imp 205 384
all 563
all 564
s 132
+ 566 1
s 369
= 567 568
imp 569 89
all 570
imp 571 89
* 566 5
+ 573 117
= 574 369
* 566 1
+ 576 17
= 577 369
imp 578 209
imp 575 579
imp 572 580
all 581
all 582
all 583
all 584
all 585
all 586
= 174 288
imp 588 89
all 589
imp 590 89
+ 293 17
= 592 132
imp 593 89
all 594
imp 595 89
imp 596 89
imp 591 597
imp 598 89
= 294 132
imp 600 89
all 601
imp 602 89
imp 603 89
imp 292 604
imp 605 89
imp 606 109
imp 599 607
all 608
all 609
all 610
all 611
imp 330 321
all 613
all 614
all 615
all 616
= 7 433
imp 618 89
all 619
imp 620 89
+ 466 5
= 369 622
imp 623 89
all 624
imp 625 89
imp 626 89
imp 621 627
imp 628 89
imp 629 109
imp 474 630
all 631
all 632
all 633
all 634
all 635
= 133 5
imp 637 89
all 638
imp 639 89
* 173 132
s 641
= 7 642
imp 643 89
all 644
imp 645 89
* 1 642
+ 647 5
= 117 648
imp 649 89
all 650
imp 651 89
imp 652 89
imp 646 653
imp 654 89
imp 533 655
imp 516 656
all 657
all 658
imp 659 89
all 660
imp 661 89
imp 640 662
imp 276 663
imp 234 664
all 665
all 666
all 667
all 668
+ 288 1
s 573
= 670 671
imp 672 89
all 673
imp 674 89
* 1 671
+ 676 117
= 17 677
imp 678 89
all 679
imp 680 89
imp 681 89
imp 675 682
imp 683 89
= 174 517
imp 685 89
all 686
imp 687 89
* 173 524
s 689
= 7 690
imp 691 89
all 692
imp 693 89
v n8
* 1 690
+ 696 5
= 695 697
imp 698 89
all 699
imp 700 89
imp 701 89
imp 694 702
imp 703 89
imp 704 330
imp 688 705
all 706
all 707
imp 708 89
imp 684 709
imp 710 89
imp 711 89
all 712
imp 713 89
imp 714 89
all 715
imp 716 89
all 717
all 718
all 719
all 720
= 70 5
imp 722 89
all 723
imp 724 89
imp 197 113
imp 725 726
all 727
all 728
= 8 0
imp 730 89
all 731
imp 732 89
imp 733 196
all 734
= 243 18
imp 736 89
all 737
imp 738 89
= 243 5
imp 740 89
all 741
imp 742 89
imp 739 743
imp 247 744
all 745
all 746
all 747
imp 739 247
imp 743 749
all 750
all 751
all 752
+ 17 153
+ 0 243
= 754 755
imp 756 89
all 757
imp 758 89
imp 759 89
all 760
imp 761 89
imp 762 725
all 763
all 764
+ 17 132
* 369 5
+ 766 767
+ 17 117
* 369 1
+ 769 770
= 768 771
imp 772 89
all 773
imp 774 89
imp 775 89
all 776
imp 777 89
+ 132 767
+ 117 770
= 779 780
imp 781 89
all 782
imp 783 89
imp 784 89
all 785
imp 786 89
imp 778 787
all 788
all 789
all 790
all 791
* 132 5
+ 117 793
* 132 1
+ 17 795
= 794 796
imp 797 89
all 798
imp 799 89
imp 800 89
all 801
imp 802 89
+ 17 793
+ 117 795
= 804 805
imp 806 89
all 807
imp 808 89
imp 809 89
all 810
imp 811 89
imp 803 812
all 813
all 814
all 815
imp 787 778
all 817
all 818
all 819
all 820
imp 725 762
all 822
all 823
+ 117 17
+ 825 795
= 794 826
imp 827 89
all 828
imp 829 89
imp 830 89
all 831
imp 832 89
imp 833 743
imp 743 833
imp 835 89
imp 834 836
imp 837 89
all 838
all 839
all 840
+ 769 1
= 842 5
imp 843 89
all 844
imp 845 89
imp 191 846
imp 803 847
all 848
all 849
all 850
+ 5 117
= 174 852
imp 853 89
all 854
imp 855 89
imp 856 113
imp 803 857
all 858
all 859
all 860
= 174 117
imp 862 89
all 863
imp 864 89
imp 428 109
imp 865 866
imp 803 867
all 868
all 869
all 870
+ 117 767
+ 17 770
= 872 873
imp 874 89
all 875
imp 876 89
imp 877 89
all 878
imp 879 89
= 779 873
imp 881 89
all 882
imp 883 89
imp 884 89
all 885
imp 886 89
imp 880 887
imp 787 888
all 889
all 890
all 891
all 892
+ 69 1
= 894 117
imp 895 89
imp 428 896
imp 897 89
imp 898 89
all 899
imp 900 89
imp 901 89
all 902
imp 903 89
imp 234 904
all 905
all 906
= 17 0
= 5 0
imp 908 909
= 7 132
imp 911 89
all 912
imp 913 89
+ 353 1
= 915 132
imp 916 89
imp 914 917
imp 918 89
imp 919 89
all 920
imp 921 89
imp 498 922
imp 923 89
imp 910 924
imp 925 89
imp 898 926
all 927
all 928
all 929
all 930
imp 909 196
imp 230 901
imp 933 89
imp 932 934
imp 935 89
imp 936 89
all 937
imp 938 89
all 939
all 940
= 670 369
imp 942 89
all 943
imp 944 89
* 132 117
+ 946 17
= 947 369
imp 948 89
imp 945 949
imp 950 89
= 7 369
imp 952 89
all 953
imp 954 89
+ 793 1
= 956 369
imp 957 89
imp 955 958
imp 959 89
= 117 5
= 17 1
imp 962 89
imp 961 963
imp 964 89
imp 960 965
imp 951 966
all 967
all 968
all 969
all 970
all 971
all 972
= 1 117
imp 908 974
+ 243 5
= 976 132
imp 977 89
all 978
imp 979 89
imp 980 89
imp 428 981
imp 982 89
imp 498 983
imp 984 89
imp 975 985
imp 986 89
imp 987 898
imp 926 988
imp 498 989
all 990
all 991
all 992
all 993
imp 987 895
imp 926 995
all 996
all 997
all 998
all 999
= 1 17
imp 909 1001
+ 70 5
= 1003 117
imp 1004 89
all 1005
imp 1006 89
imp 1007 89
imp 384 1008
imp 1009 89
imp 230 1010
imp 1011 89
imp 1002 1012
imp 1013 89
+ 132 243
= 754 1015
imp 1016 89
all 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
imp 1014 1022
all 1023
all 1024
all 1025
+ 17 243
= 754 1027
imp 1028 89
all 1029
imp 1030 89
imp 1031 89
all 1032
imp 1033 89
all 1034
all 1035
* 0 5
+ 117 1037
+ 17 48
= 1038 1039
imp 1040 89
all 1041
imp 1042 89
imp 1043 89
all 1044
imp 1045 89
imp 1046 109
imp 109 1046
imp 1048 89
imp 1047 1049
imp 1050 89
all 1051
all 1052
= 132 0
= 5 117
imp 1054 1055
= 221 369
imp 1057 89
all 1058
imp 1059 89
+ 770 17
= 1061 132
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
imp 516 1066
imp 1067 89
imp 1060 1068
imp 1069 89
imp 1056 1070
imp 1071 89
imp 1054 1001
+ 770 5
= 1074 117
imp 1075 89
all 1076
imp 1077 89
imp 1078 89
imp 955 1079
imp 1080 89
imp 1060 1081
imp 1082 89
imp 1073 1083
imp 1084 89
* 517 5
+ 369 1086
* 517 1
+ 132 1088
= 1087 1089
imp 1090 89
all 1091
imp 1092 89
imp 1093 89
all 1094
imp 1095 89
imp 1096 109
imp 109 1096
imp 1098 89
imp 1097 1099
imp 1100 89
imp 1085 1101
imp 1072 1102
all 1103
all 1104
all 1105
all 1106
all 1107
+ 138 767
+ 825 770
= 1109 1110
imp 1111 89
all 1112
imp 1113 89
imp 1114 89
all 1115
imp 1116 89
imp 787 1117
all 1118
all 1119
all 1120
all 1121
+ 117 1086
+ 17 1088
= 1123 1124
imp 1125 89
all 1126
imp 1127 89
imp 1128 89
all 1129
imp 1130 89
+ 369 117
+ 1132 1086
+ 138 1088
= 1133 1134
imp 1135 89
all 1136
imp 1137 89
imp 1138 89
all 1139
imp 1140 89
imp 1131 1141
imp 1096 1142
all 1143
all 1144
all 1145
all 1146
all 1147
* 51 524
s 1149
= 221 1150
imp 1151 89
all 1152
imp 1153 89
* 1 1150
+ 1155 0
= 695 1156
imp 1157 89
all 1158
imp 1159 89
imp 1160 89
imp 1154 1161
imp 1162 89
* 51 369
s 1164
= 221 1165
imp 1166 89
all 1167
imp 1168 89
* 1 1165
+ 1170 0
= 517 1171
imp 1172 89
all 1173
imp 1174 89
imp 1175 89
imp 1169 1176
imp 1177 89
* 566 524
s 1179
= 174 1180
imp 1181 89
all 1182
imp 1183 89
* 1 1180
+ 1185 17
= 695 1186
imp 1187 89
all 1188
imp 1189 89
imp 1190 89
imp 1184 1191
imp 1192 89
* 566 369
s 1194
= 7 1195
imp 1196 89
all 1197
imp 1198 89
* 1 1195
+ 1200 5
= 517 1201
imp 1202 89
all 1203
imp 1204 89
imp 1205 89
imp 1199 1206
imp 1207 89
= 670 524
imp 1209 89
all 1210
imp 1211 89
v n10
* 288 1213
s 1214
= 174 1215
imp 1216 89
all 1217
imp 1218 89
v n11
* 1 1215
+ 1221 17
= 1220 1222
imp 1223 89
all 1224
imp 1225 89
imp 1226 89
imp 1219 1227
imp 1228 89
* 288 695
s 1230
= 7 1231
imp 1232 89
all 1233
imp 1234 89
v n9
* 1 1231
+ 1237 5
= 1236 1238
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
imp 1235 1243
imp 1244 89
= 524 0
= 1 5
imp 1246 1247
= 221 695
imp 1249 89
all 1250
imp 1251 89
= 7 695
imp 1253 89
all 1254
imp 1255 89
* 695 1
+ 1257 5
= 1258 17
imp 1259 89
all 1260
imp 1261 89
imp 1262 89
imp 1256 1263
imp 1264 89
imp 1252 1265
imp 1266 89
imp 1248 1267
imp 1268 89
s 138
+ 1270 1
s 568
v n12
* 1272 1273
s 1274
= 1271 1275
imp 1276 89
all 1277
imp 1278 89
v n13
* 1 1275
+ 1281 138
= 1280 1282
imp 1283 89
all 1284
imp 1285 89
imp 1286 89
imp 1279 1287
imp 1288 89
s 140
+ 1290 1
* 1272 1213
s 1292
= 1291 1293
imp 1294 89
all 1295
imp 1296 89
* 1 1293
+ 1298 140
= 1220 1299
imp 1300 89
all 1301
imp 1302 89
imp 1303 89
imp 1297 1304
imp 1305 89
imp 1306 89
imp 1289 1307
imp 1308 89
imp 1309 89
imp 1269 1310
imp 1311 89
imp 1312 89
all 1313
imp 1314 89
imp 1315 89
all 1316
imp 1317 89
imp 1245 1318
imp 1229 1319
imp 1212 1320
all 1321
all 1322
all 1323
imp 1324 803
imp 1208 1325
imp 1193 1326
imp 1178 1327
imp 1163 1328
all 1329
all 1330
all 1331
all 1332
all 1333
all 1334
all 1335
all 1336
* 51 1236
s 1338
= 221 1339
imp 1340 89
all 1341
imp 1342 89
* 1 1339
+ 1344 0
= 1213 1345
imp 1346 89
all 1347
imp 1348 89
imp 1349 89
imp 1343 1350
imp 1351 89
s 517
* 1353 1236
s 1354
= 567 1355
imp 1356 89
all 1357
imp 1358 89
* 1 1355
+ 1360 132
= 1213 1361
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
imp 1359 1366
imp 1367 89
* 1353 524
s 1369
= 670 1370
imp 1371 89
all 1372
imp 1373 89
* 1 1370
+ 1375 117
= 695 1376
imp 1377 89
all 1378
imp 1379 89
imp 1380 89
imp 1374 1381
imp 1382 89
= 670 1236
imp 1384 89
all 1385
imp 1386 89
* 288 1273
s 1388
= 174 1389
imp 1390 89
all 1391
imp 1392 89
* 1 1389
+ 1394 17
= 1280 1395
imp 1396 89
all 1397
imp 1398 89
imp 1399 89
imp 1393 1400
imp 1401 89
= 7 1215
imp 1403 89
all 1404
imp 1405 89
+ 1221 5
= 1220 1407
imp 1408 89
all 1409
imp 1410 89
imp 1411 89
imp 1406 1412
imp 1413 89
= 1236 0
imp 1415 1247
= 221 1213
imp 1417 89
all 1418
imp 1419 89
= 7 1213
imp 1421 89
all 1422
imp 1423 89
* 1213 1
+ 1425 5
= 1426 17
imp 1427 89
all 1428
imp 1429 89
imp 1430 89
imp 1424 1431
imp 1432 89
imp 1420 1433
imp 1434 89
imp 1416 1435
imp 1436 89
v n14
* 1272 1438
s 1439
= 1271 1440
imp 1441 89
all 1442
imp 1443 89
v n15
* 1 1440
+ 1446 138
= 1445 1447
imp 1448 89
all 1449
imp 1450 89
imp 1451 89
imp 1444 1452
imp 1453 89
= 1291 1275
imp 1455 89
all 1456
imp 1457 89
+ 1281 140
= 1280 1459
imp 1460 89
all 1461
imp 1462 89
imp 1463 89
imp 1458 1464
imp 1465 89
imp 1466 89
imp 1454 1467
imp 1468 89
imp 1469 89
imp 1437 1470
imp 1471 89
imp 1472 89
all 1473
imp 1474 89
imp 1475 89
all 1476
imp 1477 89
imp 1414 1478
imp 1402 1479
imp 1387 1480
all 1481
all 1482
all 1483
imp 1085 109
imp 1072 1485
imp 1484 1486
imp 1383 1487
imp 1368 1488
imp 1163 1489
imp 1352 1490
all 1491
all 1492
all 1493
all 1494
all 1495
all 1496
all 1497
all 1498
all 1499
all 1500
hyp
mp 721 1502 1502
mp 1501 1503 1502
intro 1504
intro 1505
= 369 0
= 17 132
imp 1507 1508
= 221 517
imp 1510 89
all 1511
imp 1512 89
= 670 517
imp 1514 89
all 1515
imp 1516 89
+ 1088 117
= 1518 369
imp 1519 89
all 1520
imp 1521 89
imp 1522 89
imp 1517 1523
imp 1524 89
imp 1513 1525
imp 1526 89
imp 1509 1527
imp 1528 89
imp 1507 974
= 7 517
imp 1531 89
all 1532
imp 1533 89
+ 1088 5
= 1535 132
imp 1536 89
all 1537
imp 1538 89
imp 1539 89
imp 1534 1540
imp 1541 89
imp 1513 1542
imp 1543 89
imp 1530 1544
imp 1545 89
* 524 5
+ 517 1547
* 524 1
+ 369 1549
= 1548 1550
imp 1551 89
all 1552
imp 1553 89
imp 1554 89
all 1555
imp 1556 89
imp 1557 962
imp 962 1557
imp 1559 89
imp 1558 1560
imp 1561 89
imp 1546 1562
imp 1529 1563
= 517 0
= 5 369
imp 1565 1566
= 221 524
imp 1568 89
all 1569
imp 1570 89
= 174 524
imp 1572 89
all 1573
imp 1574 89
+ 1549 17
= 1576 517
imp 1577 89
all 1578
imp 1579 89
imp 1580 89
imp 1575 1581
imp 1582 89
imp 1571 1583
imp 1584 89
imp 1567 1585
imp 1586 89
= 1 132
imp 1565 1588
= 7 524
imp 1590 89
all 1591
imp 1592 89
+ 1549 5
= 1594 369
imp 1595 89
all 1596
imp 1597 89
imp 1598 89
imp 1593 1599
imp 1600 89
imp 1571 1601
imp 1602 89
imp 1589 1603
imp 1604 89
* 695 5
+ 524 1606
+ 517 1257
= 1607 1608
imp 1609 89
all 1610
imp 1611 89
imp 1612 89
all 1613
imp 1614 89
imp 1615 109
imp 109 1615
imp 1617 89
imp 1616 1618
imp 1619 89
imp 1605 1620
imp 1587 1621
all 1622
= 5 517
imp 1246 1624
= 174 695
imp 1626 89
all 1627
imp 1628 89
+ 1257 17
= 1630 524
imp 1631 89
all 1632
imp 1633 89
imp 1634 89
imp 1629 1635
imp 1636 89
imp 1252 1637
imp 1638 89
imp 1625 1639
imp 1640 89
imp 1246 1001
= 1258 117
imp 1643 89
all 1644
imp 1645 89
imp 1646 89
imp 1256 1647
imp 1648 89
imp 1252 1649
imp 1650 89
imp 1642 1651
imp 1652 89
* 1236 5
+ 695 1654
* 1236 1
+ 132 1656
= 1655 1657
imp 1658 89
all 1659
imp 1660 89
imp 1661 89
all 1662
imp 1663 89
imp 1664 109
imp 109 1664
imp 1666 89
imp 1665 1667
imp 1668 89
imp 1653 1669
imp 1641 1670
all 1671
all 1672
= 695 0
imp 1674 1055
= 221 1236
imp 1676 89
all 1677
imp 1678 89
= 174 1236
imp 1680 89
all 1681
imp 1682 89
+ 1656 17
= 1684 132
imp 1685 89
all 1686
imp 1687 89
imp 1688 89
imp 1683 1689
imp 1690 89
imp 1679 1691
imp 1692 89
imp 1675 1693
imp 1694 89
imp 1674 1001
= 7 1236
imp 1697 89
all 1698
imp 1699 89
+ 1656 5
= 1701 117
imp 1702 89
all 1703
imp 1704 89
imp 1705 89
imp 1700 1706
imp 1707 89
imp 1679 1708
imp 1709 89
imp 1696 1710
imp 1711 89
* 1213 5
+ 369 1713
+ 132 1425
= 1714 1715
imp 1716 89
all 1717
imp 1718 89
imp 1719 89
all 1720
imp 1721 89
imp 1722 109
imp 109 1722
imp 1724 89
imp 1723 1725
imp 1726 89
imp 1712 1727
imp 1695 1728
all 1729
all 1730
all 1731
spec 1107 132 1502
spec 1732 117 1733
spec 1673 17 1734
spec 1623 5 1735
spec 1564 1 1736
mp 1072 1737 1502
mp 1085 1738 1502
mp 1097 1502 1502
intro 1740
intro 1741
mp 1100 1739 1742
intro 1743
dne 1744
* 51 1213
s 1746
= 221 1747
imp 1748 89
all 1749
imp 1750 89
* 1 1747
+ 1752 0
= 1220 1753
imp 1754 89
all 1755
imp 1756 89
imp 1757 89
imp 1751 1758
imp 1759 89
* 51 695
s 1761
= 221 1762
imp 1763 89
all 1764
imp 1765 89
* 1 1762
+ 1767 0
= 1236 1768
imp 1769 89
all 1770
imp 1771 89
imp 1772 89
imp 1766 1773
imp 1774 89
+ 568 1
s 524
* 1777 1213
s 1778
= 1776 1779
imp 1780 89
all 1781
imp 1782 89
* 1 1779
+ 1784 369
= 1220 1785
imp 1786 89
all 1787
imp 1788 89
imp 1789 89
imp 1783 1790
imp 1791 89
* 1777 695
s 1793
= 7 1794
imp 1795 89
all 1796
imp 1797 89
* 1 1794
+ 1799 5
= 1236 1800
imp 1801 89
all 1802
imp 1803 89
imp 1804 89
imp 1798 1805
imp 1806 89
= 670 1213
imp 1808 89
all 1809
imp 1810 89
* 288 1280
s 1812
= 174 1813
imp 1814 89
all 1815
imp 1816 89
* 1 1813
+ 1818 17
= 1438 1819
imp 1820 89
all 1821
imp 1822 89
imp 1823 89
imp 1817 1824
imp 1825 89
* 288 1220
s 1827
= 7 1828
imp 1829 89
all 1830
imp 1831 89
* 1 1828
+ 1833 5
= 1273 1834
imp 1835 89
all 1836
imp 1837 89
imp 1838 89
imp 1832 1839
imp 1840 89
= 1213 0
imp 1842 1247
= 221 1220
imp 1844 89
all 1845
imp 1846 89
= 7 1220
imp 1848 89
all 1849
imp 1850 89
* 1220 1
+ 1852 5
= 1853 17
imp 1854 89
all 1855
imp 1856 89
imp 1857 89
imp 1851 1858
imp 1859 89
imp 1847 1860
imp 1861 89
imp 1843 1862
imp 1863 89
* 1272 1445
s 1865
= 1271 1866
imp 1867 89
all 1868
imp 1869 89
v n16
* 1 1866
+ 1872 138
= 1871 1873
imp 1874 89
all 1875
imp 1876 89
imp 1877 89
imp 1870 1878
imp 1879 89
* 1272 1280
s 1881
= 1291 1882
imp 1883 89
all 1884
imp 1885 89
* 1 1882
+ 1887 140
= 1438 1888
imp 1889 89
all 1890
imp 1891 89
imp 1892 89
imp 1886 1893
imp 1894 89
imp 1895 89
imp 1880 1896
imp 1897 89
imp 1898 89
imp 1864 1899
imp 1900 89
imp 1901 89
all 1902
imp 1903 89
imp 1904 89
all 1905
imp 1906 89
imp 1841 1907
imp 1826 1908
imp 1811 1909
all 1910
all 1911
all 1912
+ 17 1549
= 1548 1914
imp 1915 89
all 1916
imp 1917 89
imp 1918 89
all 1919
imp 1920 89
imp 1913 1921
imp 1807 1922
imp 1792 1923
imp 1775 1924
imp 1760 1925
* 51 1220
s 1927
= 221 1928
imp 1929 89
all 1930
imp 1931 89
* 1 1928
+ 1933 0
= 1273 1934
imp 1935 89
all 1936
imp 1937 89
imp 1938 89
imp 1932 1939
imp 1940 89
s 695
* 1942 1220
s 1943
= 174 1944
imp 1945 89
all 1946
imp 1947 89
* 1 1944
+ 1949 17
= 1273 1950
imp 1951 89
all 1952
imp 1953 89
imp 1954 89
imp 1948 1955
imp 1956 89
* 1942 1236
s 1958
= 7 1959
imp 1960 89
all 1961
imp 1962 89
* 1 1959
+ 1964 5
= 1213 1965
imp 1966 89
all 1967
imp 1968 89
imp 1969 89
imp 1963 1970
imp 1971 89
= 670 1220
imp 1973 89
all 1974
imp 1975 89
* 288 1438
s 1977
= 174 1978
imp 1979 89
all 1980
imp 1981 89
* 1 1978
+ 1983 17
= 1445 1984
imp 1985 89
all 1986
imp 1987 89
imp 1988 89
imp 1982 1989
imp 1990 89
= 7 1389
imp 1992 89
all 1993
imp 1994 89
+ 1394 5
= 1280 1996
imp 1997 89
all 1998
imp 1999 89
imp 2000 89
imp 1995 2001
imp 2002 89
= 1220 0
imp 2004 1247
= 221 1273
imp 2006 89
all 2007
imp 2008 89
= 7 1273
imp 2010 89
all 2011
imp 2012 89
* 1273 1
+ 2014 5
= 2015 17
imp 2016 89
all 2017
imp 2018 89
imp 2019 89
imp 2013 2020
imp 2021 89
imp 2009 2022
imp 2023 89
imp 2005 2024
imp 2025 89
* 1272 1871
s 2027
= 1271 2028
imp 2029 89
all 2030
imp 2031 89
v n17
* 1 2028
+ 2034 138
= 2033 2035
imp 2036 89
all 2037
imp 2038 89
imp 2039 89
imp 2032 2040
imp 2041 89
= 1291 1440
imp 2043 89
all 2044
imp 2045 89
+ 1446 140
= 1445 2047
imp 2048 89
all 2049
imp 2050 89
imp 2051 89
imp 2046 2052
imp 2053 89
imp 2054 89
imp 2042 2055
imp 2056 89
imp 2057 89
imp 2026 2058
imp 2059 89
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
all 2064
imp 2065 89
imp 2003 2066
imp 1991 2067
imp 1976 2068
all 2069
all 2070
all 2071
+ 117 1606
+ 17 1257
= 2073 2074
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
all 2079
imp 2080 89
imp 2072 2081
imp 1972 2082
imp 1957 2083
imp 1352 2084
imp 1941 2085
all 2086
* 51 1273
s 2088
= 221 2089
imp 2090 89
all 2091
imp 2092 89
* 1 2089
+ 2094 0
= 1280 2095
imp 2096 89
all 2097
imp 2098 89
imp 2099 89
imp 2093 2100
imp 2101 89
s 1236
* 2103 1273
s 2104
= 174 2105
imp 2106 89
all 2107
imp 2108 89
* 1 2105
+ 2110 17
= 1280 2111
imp 2112 89
all 2113
imp 2114 89
imp 2115 89
imp 2109 2116
imp 2117 89
* 2103 1213
s 2119
= 7 2120
imp 2121 89
all 2122
imp 2123 89
* 1 2120
+ 2125 5
= 1220 2126
imp 2127 89
all 2128
imp 2129 89
imp 2130 89
imp 2124 2131
imp 2132 89
= 670 1273
imp 2134 89
all 2135
imp 2136 89
* 288 1445
s 2138
= 174 2139
imp 2140 89
all 2141
imp 2142 89
* 1 2139
+ 2144 17
= 1871 2145
imp 2146 89
all 2147
imp 2148 89
imp 2149 89
imp 2143 2150
imp 2151 89
= 7 1813
imp 2153 89
all 2154
imp 2155 89
+ 1818 5
= 1438 2157
imp 2158 89
all 2159
imp 2160 89
imp 2161 89
imp 2156 2162
imp 2163 89
* 1272 2033
s 2165
= 1271 2166
imp 2167 89
all 2168
imp 2169 89
v n18
* 1 2166
+ 2172 138
= 2171 2173
imp 2174 89
all 2175
imp 2176 89
imp 2177 89
imp 2170 2178
imp 2179 89
= 1291 1866
imp 2181 89
all 2182
imp 2183 89
+ 1872 140
= 1871 2185
imp 2186 89
all 2187
imp 2188 89
imp 2189 89
imp 2184 2190
imp 2191 89
imp 2192 89
imp 2180 2193
imp 2194 89
imp 2195 89
imp 1269 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
all 2202
imp 2203 89
imp 2164 2204
imp 2152 2205
imp 2137 2206
all 2207
all 2208
all 2209
imp 2210 803
imp 2133 2211
imp 2118 2212
imp 1760 2213
imp 2102 2214
all 2215
all 2216
* 51 1280
s 2218
= 221 2219
imp 2220 89
all 2221
imp 2222 89
* 1 2219
+ 2224 0
= 1438 2225
imp 2226 89
all 2227
imp 2228 89
imp 2229 89
imp 2223 2230
imp 2231 89
* 566 1280
s 2233
= 174 2234
imp 2235 89
all 2236
imp 2237 89
* 1 2234
+ 2239 17
= 1438 2240
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
imp 2238 2245
imp 2246 89
* 566 1220
s 2248
= 7 2249
imp 2250 89
all 2251
imp 2252 89
* 1 2249
+ 2254 5
= 1273 2255
imp 2256 89
all 2257
imp 2258 89
imp 2259 89
imp 2253 2260
imp 2261 89
* 288 1871
s 2263
= 174 2264
imp 2265 89
all 2266
imp 2267 89
* 1 2264
+ 2269 17
= 2033 2270
imp 2271 89
all 2272
imp 2273 89
imp 2274 89
imp 2268 2275
imp 2276 89
= 7 1978
imp 2278 89
all 2279
imp 2280 89
+ 1983 5
= 1445 2282
imp 2283 89
all 2284
imp 2285 89
imp 2286 89
imp 2281 2287
imp 2288 89
* 1272 2171
s 2290
= 1271 2291
imp 2292 89
all 2293
imp 2294 89
v n19
* 1 2291
+ 2297 138
= 2296 2298
imp 2299 89
all 2300
imp 2301 89
imp 2302 89
imp 2295 2303
imp 2304 89
= 1291 2028
imp 2306 89
all 2307
imp 2308 89
+ 2034 140
= 2033 2310
imp 2311 89
all 2312
imp 2313 89
imp 2314 89
imp 2309 2315
imp 2316 89
imp 2317 89
imp 2305 2318
imp 2319 89
imp 2320 89
imp 1269 2321
imp 2322 89
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
all 2327
imp 2328 89
imp 2289 2329
imp 2277 2330
imp 1212 2331
all 2332
all 2333
all 2334
imp 2335 803
imp 2262 2336
imp 2247 2337
imp 1941 2338
imp 2232 2339
all 2340
all 2341
all 2342
* 51 1438
s 2344
= 221 2345
imp 2346 89
all 2347
imp 2348 89
* 1 2345
+ 2350 0
= 1445 2351
imp 2352 89
all 2353
imp 2354 89
imp 2355 89
imp 2349 2356
imp 2357 89
= 1280 1171
imp 2359 89
all 2360
imp 2361 89
imp 2362 89
imp 1169 2363
imp 2364 89
* 566 1438
s 2366
= 174 2367
imp 2368 89
all 2369
imp 2370 89
* 1 2367
+ 2372 17
= 1445 2373
imp 2374 89
all 2375
imp 2376 89
imp 2377 89
imp 2371 2378
imp 2379 89
= 1280 1201
imp 2381 89
all 2382
imp 2383 89
imp 2384 89
imp 1199 2385
imp 2386 89
* 288 2033
s 2388
= 174 2389
imp 2390 89
all 2391
imp 2392 89
* 1 2389
+ 2394 17
= 2171 2395
imp 2396 89
all 2397
imp 2398 89
imp 2399 89
imp 2393 2400
imp 2401 89
= 1871 1238
imp 2403 89
all 2404
imp 2405 89
imp 2406 89
imp 1235 2407
imp 2408 89
* 1272 2296
s 2410
= 1271 2411
imp 2412 89
all 2413
imp 2414 89
v n20
* 1 2411
+ 2417 138
= 2416 2418
imp 2419 89
all 2420
imp 2421 89
imp 2422 89
imp 2415 2423
imp 2424 89
= 2171 1299
imp 2426 89
all 2427
imp 2428 89
imp 2429 89
imp 1297 2430
imp 2431 89
imp 2432 89
imp 2425 2433
imp 2434 89
imp 2435 89
imp 1269 2436
imp 2437 89
imp 2438 89
all 2439
imp 2440 89
imp 2441 89
all 2442
imp 2443 89
imp 2409 2444
imp 2402 2445
imp 1212 2446
all 2447
all 2448
all 2449
imp 2450 803
imp 2387 2451
imp 2380 2452
imp 2365 2453
imp 2358 2454
all 2455
all 2456
all 2457
all 2458
* 51 1445
s 2460
= 221 2461
imp 2462 89
all 2463
imp 2464 89
* 1 2461
+ 2466 0
= 1871 2467
imp 2468 89
all 2469
imp 2470 89
imp 2471 89
imp 2465 2472
imp 2473 89
* 566 1445
s 2475
= 174 2476
imp 2477 89
all 2478
imp 2479 89
* 1 2476
+ 2481 17
= 1871 2482
imp 2483 89
all 2484
imp 2485 89
imp 2486 89
imp 2480 2487
imp 2488 89
* 288 2171
s 2490
= 174 2491
imp 2492 89
all 2493
imp 2494 89
* 1 2491
+ 2496 17
= 2296 2497
imp 2498 89
all 2499
imp 2500 89
imp 2501 89
imp 2495 2502
imp 2503 89
* 1272 2416
s 2505
= 1271 2506
imp 2507 89
all 2508
imp 2509 89
v n21
* 1 2506
+ 2512 138
= 2511 2513
imp 2514 89
all 2515
imp 2516 89
imp 2517 89
imp 2510 2518
imp 2519 89
imp 2520 1307
imp 2521 89
imp 2522 89
imp 1269 2523
imp 2524 89
imp 2525 89
all 2526
imp 2527 89
imp 2528 89
all 2529
imp 2530 89
imp 1245 2531
imp 2504 2532
imp 1212 2533
all 2534
all 2535
all 2536
imp 2537 803
imp 1208 2538
imp 2489 2539
imp 1178 2540
imp 2474 2541
all 2542
all 2543
all 2544
all 2545
all 2546
= 2033 1156
imp 2548 89
all 2549
imp 2550 89
imp 2551 89
imp 1154 2552
imp 2553 89
= 2033 1186
imp 2555 89
all 2556
imp 2557 89
imp 2558 89
imp 1184 2559
imp 2560 89
= 2416 1222
imp 2562 89
all 2563
imp 2564 89
imp 2565 89
imp 1219 2566
imp 2567 89
v n22
= 2569 1282
imp 2570 89
all 2571
imp 2572 89
imp 2573 89
imp 1279 2574
imp 2575 89
imp 2576 1307
imp 2577 89
imp 2578 89
imp 1269 2579
imp 2580 89
imp 2581 89
all 2582
imp 2583 89
imp 2584 89
all 2585
imp 2586 89
imp 1245 2587
imp 2568 2588
imp 1212 2589
all 2590
all 2591
all 2592
imp 2593 803
imp 1208 2594
imp 2561 2595
imp 1178 2596
imp 2554 2597
all 2598
all 2599
all 2600
all 2601
all 2602
all 2603
spec 1336 1236 1502
spec 2604 695 2605
spec 2547 524 2606
spec 2459 517 2607
spec 2343 369 2608
spec 2217 132 2609
spec 2087 117 2610
spec 1926 17 2611
mp 1352 2612 1502
mp 1163 2613 1502
mp 1368 2614 1502
mp 1383 2615 1502
mp 1484 2616 1502
mp 1096 1745 2617
intro 2618
intro 2619
intro 2620
intro 2621
intro 2622
intro 2623
intro 2624
gen 2625
gen 2626
gen 2627
gen 2628
gen 2629
gen 2630
gen 2631
gen 2632
gen 2633
gen 2634
mp 1501 1506 2635
intro 2636
= 8 369
imp 2638 89
all 2639
imp 2640 89
+ 117 1547
= 2642 1914
imp 2643 89
all 2644
imp 2645 89
imp 2646 89
all 2647
imp 2648 89
imp 1245 2649
imp 1229 2650
all 2651
all 2652
imp 2641 2653
all 2654
* 568 695
s 2656
= 670 2657
imp 2658 89
all 2659
imp 2660 89
* 1 2657
+ 2662 117
= 1236 2663
imp 2664 89
all 2665
imp 2666 89
imp 2667 89
imp 2661 2668
imp 2669 89
* 568 517
s 2671
= 7 2672
imp 2673 89
all 2674
imp 2675 89
* 1 2672
+ 2677 5
= 524 2678
imp 2679 89
all 2680
imp 2681 89
imp 2682 89
imp 2676 2683
imp 2684 89
imp 2685 887
imp 2670 2686
= 174 1355
imp 2688 89
all 2689
imp 2690 89
+ 1360 17
= 1213 2692
imp 2693 89
all 2694
imp 2695 89
imp 2696 89
imp 2691 2697
imp 2698 89
= 7 1370
imp 2700 89
all 2701
imp 2702 89
+ 1375 5
= 695 2704
imp 2705 89
all 2706
imp 2707 89
imp 2708 89
imp 2703 2709
imp 2710 89
imp 2711 1131
imp 2699 2712
all 2713
= 133 132
imp 2715 89
all 2716
imp 2717 89
spec 2654 117 1502
spec 97 117 1502
mp 2718 2719 2720
spec 2714 5 2721
spec 2687 1 2722
mp 1193 2723 1502
mp 1208 2724 1502
intro 2725
s 288
* 2727 1213
s 2728
= 174 2729
imp 2730 89
all 2731
imp 2732 89
* 1 2729
+ 2734 17
= 1220 2735
imp 2736 89
all 2737
imp 2738 89
imp 2739 89
imp 2733 2740
imp 2741 89
* 2727 695
s 2743
= 7 2744
imp 2745 89
all 2746
imp 2747 89
* 1 2744
+ 2749 5
= 1236 2750
imp 2751 89
all 2752
imp 2753 89
imp 2754 89
imp 2748 2755
imp 2756 89
imp 2757 2649
imp 2742 2758
all 2759
all 2760
imp 955 2761
imp 2654 2762
all 2763
= 2 132
imp 2765 89
all 2766
imp 2767 89
= 174 1339
imp 2769 89
all 2770
imp 2771 89
+ 1344 17
= 1213 2773
imp 2774 89
all 2775
imp 2776 89
imp 2777 89
imp 2772 2778
imp 2779 89
= 7 1150
imp 2781 89
all 2782
imp 2783 89
+ 1155 5
= 695 2785
imp 2786 89
all 2787
imp 2788 89
imp 2789 89
imp 2784 2790
imp 2791 89
imp 2792 1131
imp 2780 2793
all 2794
all 2795
imp 2768 2796
ind 2654
+ 17 1547
+ 117 1549
= 2799 2800
imp 2801 89
all 2802
imp 2803 89
imp 2804 89
all 2805
imp 2806 89
= 670 1747
imp 2808 89
all 2809
imp 2810 89
+ 1752 117
= 1220 2812
imp 2813 89
all 2814
imp 2815 89
imp 2816 89
imp 2811 2817
imp 2818 89
= 7 1747
imp 2820 89
all 2821
imp 2822 89
+ 1752 5
= 1220 2824
imp 2825 89
all 2826
imp 2827 89
imp 2828 89
imp 2823 2829
imp 2830 89
imp 2831 962
imp 2819 2832
= 174 1928
imp 2834 89
all 2835
imp 2836 89
+ 1933 17
= 1273 2838
imp 2839 89
all 2840
imp 2841 89
imp 2842 89
imp 2837 2843
imp 2844 89
= 7 1928
imp 2846 89
all 2847
imp 2848 89
+ 1933 5
= 1273 2850
imp 2851 89
all 2852
imp 2853 89
imp 2854 89
imp 2849 2855
imp 2856 89
imp 2857 109
imp 2845 2858
all 2859
imp 2003 109
imp 1402 2861
all 2862
all 2863
= 1438 467
imp 2865 89
all 2866
imp 2867 89
imp 2868 89
imp 465 2869
imp 2870 89
= 1438 622
imp 2872 89
all 2873
imp 2874 89
imp 2875 89
imp 621 2876
imp 2877 89
imp 2878 109
imp 2871 2879
all 2880
all 2881
all 2882
spec 635 1236 1502
spec 2883 695 2884
spec 2864 0 2885
spec 2860 5 2886
spec 2833 0 2887
mp 2780 2888 1502
mp 1352 2889 1502
refl 5
law 2891
subst 1001 5 0 2890 2892
+ 0 1547
= 2894 1914
imp 2895 89
all 2896
imp 2897 89
imp 2898 89
all 2899
imp 2900 89
= 174 1762
imp 2902 89
all 2903
imp 2904 89
+ 1767 17
= 1236 2906
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
imp 2905 2911
imp 2912 89
= 7 1762
imp 2914 89
all 2915
imp 2916 89
+ 1767 5
= 1236 2918
imp 2919 89
all 2920
imp 2921 89
imp 2922 89
imp 2917 2923
imp 2924 89
imp 2925 109
imp 2913 2926
= 7 1339
imp 2928 89
all 2929
imp 2930 89
+ 1344 5
= 1213 2932
imp 2933 89
all 2934
imp 2935 89
imp 2936 89
imp 2931 2937
imp 2938 89
imp 2939 109
imp 2780 2940
all 2941
imp 1414 109
imp 1229 2943
all 2944
all 2945
= 1273 467
imp 2947 89
all 2948
imp 2949 89
imp 2950 89
imp 465 2951
imp 2952 89
= 1273 622
imp 2954 89
all 2955
imp 2956 89
imp 2957 89
imp 621 2958
imp 2959 89
imp 2960 109
imp 2953 2961
all 2962
all 2963
all 2964
spec 635 524 1502
spec 2965 517 2966
spec 2946 0 2967
spec 2942 1 2968
spec 2927 0 2969
mp 2792 2970 1502
mp 1163 2971 1502
refl 1
law 2973
subst 1247 1 0 2972 2974
= 2799 1914
imp 2976 89
all 2977
imp 2978 89
imp 2979 89
all 2980
imp 2981 89
spec 1035 132 1502
spec 2982 0 2983
subst 2901 0 1 2975 2984
subst 2807 0 5 2893 2985
intro 2986
intro 2987
gen 2988
gen 2989
intro 2990
mp 2797 2798 2991
imp 2262 89
all 2993
* 173 1273
s 2995
= 7 2996
imp 2997 89
all 2998
imp 2999 89
* 1 2996
+ 3001 5
= 1280 3002
imp 3003 89
all 3004
imp 3005 89
imp 3006 89
imp 3000 3007
imp 3008 89
imp 3009 89
all 3010
imp 3011 89
= 1438 323
imp 3013 89
all 3014
imp 3015 89
imp 3016 89
imp 312 3017
imp 3018 89
imp 3019 89
all 3020
imp 3021 89
all 3022
spec 340 1213 1502
spec 3023 1236 3024
spec 3012 17 3025
+ 132 1606
+ 117 1257
= 3027 3028
imp 3029 89
all 3030
imp 3031 89
imp 3032 89
all 3033
imp 3034 89
* 568 1213
s 3036
= 7 3037
imp 3038 89
all 3039
imp 3040 89
* 1 3037
+ 3042 5
= 1220 3043
imp 3044 89
all 3045
imp 3046 89
imp 3047 89
imp 3041 3048
imp 3049 89
imp 3050 89
all 3051
* 173 1220
s 3053
= 7 3054
imp 3055 89
all 3056
imp 3057 89
* 1 3054
+ 3059 5
= 1273 3060
imp 3061 89
all 3062
imp 3063 89
imp 3064 89
imp 3058 3065
imp 3066 89
imp 3067 89
all 3068
imp 3069 89
= 1280 323
imp 3071 89
all 3072
imp 3073 89
imp 3074 89
imp 312 3075
imp 3076 89
imp 3077 89
all 3078
imp 3079 89
all 3080
spec 340 1236 1502
spec 3081 695 3082
spec 3070 117 3083
+ 369 1654
= 3085 1657
imp 3086 89
all 3087
imp 3088 89
imp 3089 89
all 3090
imp 3091 89
s 1777
* 3093 1438
s 3094
= 1271 3095
imp 3096 89
all 3097
imp 3098 89
* 1 3095
+ 3100 138
= 1445 3101
imp 3102 89
all 3103
imp 3104 89
imp 3105 89
imp 3099 3106
imp 3107 89
* 3093 1273
s 3109
= 1291 3110
imp 3111 89
all 3112
imp 3113 89
* 1 3110
+ 3115 140
= 1280 3116
imp 3117 89
all 3118
imp 3119 89
imp 3120 89
imp 3114 3121
imp 3122 89
imp 3123 89
imp 3108 3124
imp 3125 89
imp 3126 89
imp 1437 3127
imp 3128 89
imp 3129 89
all 3130
imp 3131 89
imp 3132 89
all 3133
* 568 1273
s 3135
= 174 3136
imp 3137 89
all 3138
imp 3139 89
* 1 3136
+ 3141 17
= 1280 3142
imp 3143 89
all 3144
imp 3145 89
imp 3146 89
imp 3140 3147
imp 3148 89
= 1776 1236
imp 3150 89
all 3151
imp 3152 89
+ 1353 1
= 3154 1213
imp 3155 89
all 3156
imp 3157 89
* 1353 1280
s 3159
= 670 3160
imp 3161 89
all 3162
imp 3163 89
* 1 3160
+ 3165 117
= 1438 3166
imp 3167 89
all 3168
imp 3169 89
imp 3170 89
imp 3164 3171
imp 3172 89
* 1353 1220
s 3174
= 7 3175
imp 3176 89
all 3177
imp 3178 89
* 1 3175
+ 3180 5
= 1273 3181
imp 3182 89
all 3183
imp 3184 89
imp 3185 89
imp 3179 3186
imp 3187 89
+ 369 17
s 3189
+ 3190 1
s 1942
* 3192 1445
s 3193
= 3191 3194
imp 3195 89
all 3196
imp 3197 89
* 1 3194
+ 3199 3189
= 1871 3200
imp 3201 89
all 3202
imp 3203 89
imp 3204 89
imp 3198 3205
imp 3206 89
* 3192 1280
s 3208
= 1291 3209
imp 3210 89
all 3211
imp 3212 89
* 1 3209
+ 3214 140
= 1438 3215
imp 3216 89
all 3217
imp 3218 89
imp 3219 89
imp 3213 3220
imp 3221 89
imp 3222 89
imp 3207 3223
imp 3224 89
imp 3225 89
imp 1864 3226
imp 3227 89
imp 3228 89
all 3229
imp 3230 89
imp 3231 89
all 3232
imp 3233 89
imp 3188 3234
imp 3173 3235
imp 3158 3236
+ 1777 1
= 3238 1220
imp 3239 89
all 3240
imp 3241 89
* 1777 1438
s 3243
= 174 3244
imp 3245 89
all 3246
imp 3247 89
* 1 3244
+ 3249 17
= 1445 3250
imp 3251 89
all 3252
imp 3253 89
imp 3254 89
imp 3248 3255
imp 3256 89
* 1777 1273
s 3258
= 7 3259
imp 3260 89
all 3261
imp 3262 89
* 1 3259
+ 3264 5
= 1280 3265
imp 3266 89
all 3267
imp 3268 89
imp 3269 89
imp 3263 3270
imp 3271 89
s 2103
* 3273 1871
s 3274
= 1271 3275
imp 3276 89
all 3277
imp 3278 89
* 1 3275
+ 3280 138
= 2033 3281
imp 3282 89
all 3283
imp 3284 89
imp 3285 89
imp 3279 3286
imp 3287 89
* 3273 1438
s 3289
= 1291 3290
imp 3291 89
all 3292
imp 3293 89
* 1 3290
+ 3295 140
= 1445 3296
imp 3297 89
all 3298
imp 3299 89
imp 3300 89
imp 3294 3301
imp 3302 89
imp 3303 89
imp 3288 3304
imp 3305 89
imp 3306 89
imp 2026 3307
imp 3308 89
imp 3309 89
all 3310
imp 3311 89
imp 3312 89
all 3313
imp 3314 89
imp 3272 3315
imp 3257 3316
imp 3242 3317
all 3318
= 1273 0
imp 3320 1247
= 221 1280
imp 3322 89
all 3323
imp 3324 89
= 7 1280
imp 3326 89
all 3327
imp 3328 89
* 1280 1
+ 3330 5
= 3331 17
imp 3332 89
all 3333
imp 3334 89
imp 3335 89
imp 3329 3336
imp 3337 89
imp 3325 3338
imp 3339 89
imp 3321 3340
imp 3341 89
imp 3342 2196
imp 3343 89
imp 3344 89
all 3345
imp 3346 89
imp 3347 89
all 3348
imp 3349 89
imp 2164 3350
imp 2152 3351
imp 2137 3352
all 3353
all 3354
spec 3355 132 1502
spec 3319 5 3356
spec 3237 1 3357
mp 3153 3358 1502
mp 3149 3359 1502
mp 3050 3360 1502
+ 517 1713
+ 369 1425
= 3362 3363
imp 3364 89
all 3365
imp 3366 89
imp 3367 89
all 3368
imp 3369 89
* 1220 5
+ 524 3371
+ 517 1852
= 3372 3373
imp 3374 89
all 3375
imp 3376 89
imp 3377 89
all 3378
imp 3379 89
* 1273 5
+ 17 3381
+ 524 2014
= 3382 3383
imp 3384 89
all 3385
imp 3386 89
imp 3387 89
all 3388
imp 3389 89
= 3154 3095
imp 3391 89
all 3392
imp 3393 89
+ 3100 517
= 1445 3395
imp 3396 89
all 3397
imp 3398 89
imp 3399 89
imp 3394 3400
imp 3401 89
s 1132
+ 3403 1
= 3404 3194
imp 3405 89
all 3406
imp 3407 89
+ 3199 1132
= 1871 3409
imp 3410 89
all 3411
imp 3412 89
imp 3413 89
imp 3408 3414
imp 3415 89
= 7 3194
imp 3417 89
all 3418
imp 3419 89
+ 3199 5
= 1871 3421
imp 3422 89
all 3423
imp 3424 89
imp 3425 89
imp 3420 3426
imp 3427 89
= 138 1
imp 3428 3429
imp 3416 3430
= 174 3275
imp 3432 89
all 3433
imp 3434 89
+ 3280 17
= 2033 3436
imp 3437 89
all 3438
imp 3439 89
imp 3440 89
imp 3435 3441
imp 3442 89
= 7 3275
imp 3444 89
all 3445
imp 3446 89
+ 3280 5
= 2033 3448
imp 3449 89
all 3450
imp 3451 89
imp 3452 89
imp 3447 3453
imp 3454 89
imp 3455 109
imp 3443 3456
all 3457
= 7 2389
imp 3459 89
all 3460
imp 3461 89
+ 2394 5
= 2171 3463
imp 3464 89
all 3465
imp 3466 89
imp 3467 89
imp 3462 3468
imp 3469 89
imp 3470 109
imp 2402 3471
all 3472
all 3473
= 2296 467
imp 3475 89
all 3476
imp 3477 89
imp 3478 89
imp 465 3479
imp 3480 89
= 2296 622
imp 3482 89
all 3483
imp 3484 89
imp 3485 89
imp 621 3486
imp 3487 89
imp 3488 109
imp 3481 3489
all 3490
all 3491
all 3492
spec 635 1438 1502
spec 3493 1280 3494
spec 3474 1353 3495
spec 3458 140 3496
spec 3431 369 3497
mp 3108 3498 1502
mp 3402 3499 1502
+ 517 132
+ 3501 3381
+ 17 2014
= 3502 3503
imp 3504 89
all 3505
imp 3506 89
imp 3507 89
all 3508
imp 3509 89
= 1776 3110
imp 3511 89
all 3512
imp 3513 89
+ 3115 369
= 1280 3515
imp 3516 89
all 3517
imp 3518 89
imp 3519 89
imp 3514 3520
imp 3521 89
= 1271 3209
imp 3523 89
all 3524
imp 3525 89
+ 3214 138
= 1438 3527
imp 3528 89
all 3529
imp 3530 89
imp 3531 89
imp 3526 3532
imp 3533 89
= 7 3209
imp 3535 89
all 3536
imp 3537 89
+ 3214 5
= 1438 3539
imp 3540 89
all 3541
imp 3542 89
imp 3543 89
imp 3538 3544
imp 3545 89
= 140 1
imp 3546 3547
imp 3534 3548
= 174 3290
imp 3550 89
all 3551
imp 3552 89
+ 3295 17
= 1445 3554
imp 3555 89
all 3556
imp 3557 89
imp 3558 89
imp 3553 3559
imp 3560 89
= 7 3290
imp 3562 89
all 3563
imp 3564 89
+ 3295 5
= 1445 3566
imp 3567 89
all 3568
imp 3569 89
imp 3570 89
imp 3565 3571
imp 3572 89
imp 3573 109
imp 3561 3574
all 3575
= 7 2139
imp 3577 89
all 3578
imp 3579 89
+ 2144 5
= 1871 3581
imp 3582 89
all 3583
imp 3584 89
imp 3585 89
imp 3580 3586
imp 3587 89
imp 3588 109
imp 2152 3589
all 3590
all 3591
= 2033 467
imp 3593 89
all 3594
imp 3595 89
imp 3596 89
imp 465 3597
imp 3598 89
= 2033 622
imp 3600 89
all 3601
imp 3602 89
imp 3603 89
imp 621 3604
imp 3605 89
imp 3606 109
imp 3599 3607
all 3608
all 3609
all 3610
spec 635 1273 1502
spec 3611 1220 3612
spec 3592 1353 3613
spec 3576 25 3614
spec 3549 132 3615
mp 3123 3616 1502
mp 3522 3617 1502
+ 117 3371
+ 17 1852
= 3619 3620
imp 3621 89
all 3622
imp 3623 89
imp 3624 89
all 3625
imp 3626 89
+ 369 3371
+ 132 1852
= 3628 3629
imp 3630 89
all 3631
imp 3632 89
imp 3633 89
all 3634
imp 3635 89
+ 517 3381
+ 369 2014
= 3637 3638
imp 3639 89
all 3640
imp 3641 89
imp 3642 89
all 3643
imp 3644 89
+ 132 3381
= 3646 3503
imp 3647 89
all 3648
imp 3649 89
imp 3650 89
all 3651
imp 3652 89
+ 3189 2014
= 3502 3654
imp 3655 89
all 3656
imp 3657 89
imp 3658 89
all 3659
imp 3660 89
imp 3653 3661
imp 3645 3662
* 1280 5
+ 524 3664
+ 517 3330
= 3665 3666
imp 3667 89
all 3668
imp 3669 89
imp 3670 89
all 3671
imp 3672 89
+ 117 3664
+ 17 3330
= 3674 3675
imp 3676 89
all 3677
imp 3678 89
imp 3679 89
all 3680
imp 3681 89
+ 524 117
+ 3683 3664
+ 517 17
+ 3685 3330
= 3684 3686
imp 3687 89
all 3688
imp 3689 89
imp 3690 89
all 3691
imp 3692 89
imp 3682 3693
imp 3673 3694
all 3695
* 1438 5
+ 695 3697
* 1438 1
+ 132 3699
= 3698 3700
imp 3701 89
all 3702
imp 3703 89
imp 3704 89
all 3705
imp 3706 89
+ 117 3697
+ 17 3699
= 3708 3709
imp 3710 89
all 3711
imp 3712 89
imp 3713 89
all 3714
imp 3715 89
+ 695 117
+ 3717 3697
+ 138 3699
= 3718 3719
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
all 3724
imp 3725 89
imp 3716 3726
imp 3707 3727
all 3728
all 3729
* 1445 5
+ 369 3731
* 1445 1
+ 132 3733
= 3732 3734
imp 3735 89
all 3736
imp 3737 89
imp 3738 89
all 3739
imp 3740 89
+ 117 3731
+ 17 3733
= 3742 3743
imp 3744 89
all 3745
imp 3746 89
imp 3747 89
all 3748
imp 3749 89
+ 1132 3731
+ 138 3733
= 3751 3752
imp 3753 89
all 3754
imp 3755 89
imp 3756 89
all 3757
imp 3758 89
imp 3750 3759
imp 3741 3760
all 3761
all 3762
all 3763
spec 1147 1236 1502
spec 3764 117 3765
spec 3730 17 3766
spec 3696 5 3767
spec 3663 1 3768
= 670 3259
imp 3770 89
all 3771
imp 3772 89
+ 3264 117
= 1280 3774
imp 3775 89
all 3776
imp 3777 89
imp 3778 89
imp 3773 3779
imp 3780 89
= 567 3244
imp 3782 89
all 3783
imp 3784 89
+ 3249 132
= 1445 3786
imp 3787 89
all 3788
imp 3789 89
imp 3790 89
imp 3785 3791
imp 3792 89
* 1942 1445
s 3794
= 1776 3795
imp 3796 89
all 3797
imp 3798 89
* 1 3795
+ 3800 369
= 1871 3801
imp 3802 89
all 3803
imp 3804 89
imp 3805 89
imp 3799 3806
imp 3807 89
* 1942 1280
s 3809
= 7 3810
imp 3811 89
all 3812
imp 3813 89
* 1 3810
+ 3815 5
= 1438 3816
imp 3817 89
all 3818
imp 3819 89
imp 3820 89
imp 3814 3821
imp 3822 89
= 3637 3503
imp 3824 89
all 3825
imp 3826 89
imp 3827 89
all 3828
imp 3829 89
imp 3823 3830
imp 3808 3831
* 2103 1871
s 3833
= 174 3834
imp 3835 89
all 3836
imp 3837 89
* 1 3834
+ 3839 17
= 2033 3840
imp 3841 89
all 3842
imp 3843 89
imp 3844 89
imp 3838 3845
imp 3846 89
* 2103 1438
s 3848
= 7 3849
imp 3850 89
all 3851
imp 3852 89
* 1 3849
+ 3854 5
= 1445 3855
imp 3856 89
all 3857
imp 3858 89
imp 3859 89
imp 3853 3860
imp 3861 89
imp 3862 3682
imp 3847 3863
all 3864
+ 524 1
= 3866 1220
imp 3867 89
all 3868
imp 3869 89
= 3866 1777
imp 3871 89
all 3872
imp 3873 89
+ 695 1
= 3875 1942
imp 3876 89
all 3877
imp 3878 89
+ 1942 1
= 3880 5
imp 3881 89
all 3882
imp 3883 89
= 3875 5
imp 3885 89
all 3886
imp 3887 89
imp 3884 3888
imp 3879 3889
+ 1236 1
= 3891 17
imp 3892 89
all 3893
imp 3894 89
= 3891 5
imp 3896 89
all 3897
imp 3898 89
imp 113 3899
imp 3895 3900
all 3901
spec 130 517 1502
spec 3902 1353 3903
spec 3890 1213 3904
spec 107 517 1502
mp 3874 3905 3906
mp 3242 3907 1502
mp 3870 1502 3908
spec 3865 117 3909
spec 3832 17 3910
mp 3793 3911 1502
mp 3781 3912 1502
mp 3636 3769 3913
+ 17 3371
+ 117 1852
= 3915 3916
imp 3917 89
all 3918
imp 3919 89
imp 3920 89
all 3921
imp 3922 89
+ 117 3381
= 3924 3503
imp 3925 89
all 3926
imp 3927 89
imp 3928 89
all 3929
imp 3930 89
+ 117 2014
= 3382 3932
imp 3933 89
all 3934
imp 3935 89
imp 3936 89
all 3937
imp 3938 89
imp 3931 3939
+ 17 3664
+ 117 3330
= 3941 3942
imp 3943 89
all 3944
imp 3945 89
imp 3946 89
all 3947
imp 3948 89
imp 3682 3949
all 3950
spec 815 1236 1502
spec 3951 1 3952
spec 3940 5 3953
imp 1842 1001
= 1853 117
imp 3956 89
all 3957
imp 3958 89
imp 3959 89
imp 1851 3960
imp 3961 89
imp 1847 3962
imp 3963 89
imp 3955 3964
imp 3965 89
+ 132 2014
= 3382 3967
imp 3968 89
all 3969
imp 3970 89
imp 3971 89
all 3972
imp 3973 89
imp 3966 3974
imp 909 974
= 1003 132
imp 3977 89
all 3978
imp 3979 89
imp 3980 89
imp 384 3981
imp 3982 89
imp 230 3983
imp 3984 89
imp 3976 3985
imp 3986 89
+ 369 243
= 754 3988
imp 3989 89
all 3990
imp 3991 89
imp 3992 89
all 3993
imp 3994 89
imp 3987 3995
all 3996
spec 1025 5 1502
spec 3997 1236 3998
spec 3975 1 3999
mp 1437 4000 1502
mp 3923 3954 4001
mp 3627 3914 4002
subst 3510 25 132 3618 4003
subst 3390 140 369 3500 4004
intro 4005
mp 3123 1502 1502
intro 4007
intro 4008
mp 3125 1502 4009
intro 4010
dne 4011
mp 3123 4006 4012
intro 4013
mp 3108 1502 1502
intro 4015
intro 4016
mp 3125 1502 4017
intro 4018
dne 4019
mp 3108 4014 4020
intro 4021
mp 3126 1502 1502
intro 4023
intro 4024
mp 3128 1502 4025
intro 4026
dne 4027
mp 3126 4022 4028
intro 4029
mp 1437 1502 1502
intro 4031
intro 4032
mp 3128 1502 4033
intro 4034
dne 4035
mp 1437 4030 4036
intro 4037
mp 3129 4038 1502
mp 3380 1502 4039
intro 4040
gen 4041
mp 3131 1502 4042
intro 4043
dne 4044
mp 3370 1502 4045
intro 4046
gen 4047
mp 3134 3361 4048
intro 4049
dne 4050
mp 3092 1502 4051
intro 4052
gen 4053
mp 3052 3084 4054
intro 4055
dne 4056
mp 3035 1502 4057
intro 4058
gen 4059
mp 2994 3026 4060
intro 4061
dne 4062
intro 4063
intro 4064
gen 4065
gen 4066
intro 4067
intro 4068
gen 4069
mp 2764 2992 4070
mp 2655 2726 4071
intro 4072
intro 4073
intro 4074
intro 4075
intro 4076
gen 4077
gen 4078
gen 4079
gen 4080
gen 4081
gen 4082
gen 4083
gen 4084
mp 1337 2637 4085
intro 4086
+ 132 117
+ 4088 1086
= 4089 1134
imp 4090 89
all 4091
imp 4092 89
imp 4093 89
all 4094
imp 4095 89
+ 4088 1088
= 1133 4097
imp 4098 89
all 4099
imp 4100 89
imp 4101 89
all 4102
imp 4103 89
+ 3501 1547
+ 369 132
+ 4106 1549
= 4105 4107
imp 4108 89
all 4109
imp 4110 89
imp 4111 89
all 4112
imp 4113 89
+ 4106 1547
= 4115 1914
imp 4116 89
all 4117
imp 4118 89
imp 4119 89
all 4120
imp 4121 89
= 4105 1914
imp 4123 89
all 4124
imp 4125 89
imp 4126 89
all 4127
imp 4128 89
imp 4122 4129
imp 4114 4130
+ 524 369
+ 4132 1606
= 4133 3028
imp 4134 89
all 4135
imp 4136 89
imp 4137 89
all 4138
imp 4139 89
= 4133 2074
imp 4141 89
all 4142
imp 4143 89
imp 4144 89
all 4145
imp 4146 89
imp 2081 4147
imp 4140 4148
all 4149
+ 132 1654
+ 117 1656
= 4151 4152
imp 4153 89
all 4154
imp 4155 89
imp 4156 89
all 4157
imp 4158 89
+ 117 1654
+ 17 1656
= 4160 4161
imp 4162 89
all 4163
imp 4164 89
imp 4165 89
all 4166
imp 4167 89
= 4151 4161
imp 4169 89
all 4170
imp 4171 89
imp 4172 89
all 4173
imp 4174 89
imp 4168 4175
imp 4159 4176
all 4177
all 4178
spec 892 132 1502
spec 4179 140 4180
spec 4150 18 4181
spec 4131 25 4182
+ 3685 1547
+ 3189 1549
= 4184 4185
imp 4186 89
all 4187
imp 4188 89
imp 4189 89
all 4190
imp 4191 89
imp 1557 4192
= 1607 3028
imp 4194 89
all 4195
imp 4196 89
imp 4197 89
all 4198
imp 4199 89
+ 524 17
+ 4201 1606
+ 825 1257
= 4202 4203
imp 4204 89
all 4205
imp 4206 89
imp 4207 89
all 4208
imp 4209 89
imp 4200 4210
all 4211
+ 138 1654
+ 825 1656
= 4213 4214
imp 4215 89
all 4216
imp 4217 89
imp 4218 89
all 4219
imp 4220 89
imp 4159 4221
all 4222
all 4223
spec 1121 132 1502
spec 4224 117 4225
spec 4212 17 4226
spec 4193 5 4227
mp 1096 4228 1502
mp 4104 4183 4229
+ 132 1547
= 4231 2800
imp 4232 89
all 4233
imp 4234 89
imp 4235 89
all 4236
imp 4237 89
+ 766 1547
+ 769 1549
= 4239 4240
imp 4241 89
all 4242
imp 4243 89
imp 4244 89
all 4245
imp 4246 89
imp 4238 4247
+ 369 1606
= 4249 3028
imp 4250 89
all 4251
imp 4252 89
imp 4253 89
all 4254
imp 4255 89
+ 17 369
+ 4257 1606
+ 769 1257
= 4258 4259
imp 4260 89
all 4261
imp 4262 89
imp 4263 89
all 4264
imp 4265 89
imp 4256 4266
all 4267
+ 766 1654
+ 769 1656
= 4269 4270
imp 4271 89
all 4272
imp 4273 89
imp 4274 89
all 4275
imp 4276 89
imp 4159 4277
all 4278
all 4279
spec 820 132 1502
spec 4280 5 4281
spec 4268 1 4282
spec 4248 17 4283
mp 1131 4284 1502
mp 4096 4230 4285
intro 4286
intro 4287
gen 4288
gen 4289
gen 4290
gen 4291
gen 4292
mp 1148 4087 4293
intro 4294
* 517 17
+ 1132 4296
= 4297 4097
imp 4298 89
all 4299
imp 4300 89
spec 4112 5 1502
spec 4299 1 1502
= 4297 1
+ 779 17
+ 369 4296
+ 4306 117
= 4307 1
+ 780 17
+ 132 1086
+ 4310 117
= 4311 1
* 1 369
+ 4313 769
= 1 4089
= 4089 1
+ 769 4313
+ 117 132
* 5 517
+ 4318 4319
= 4320 1
+ 4313 117
+ 17 4322
+ 4319 1
+ 117 4324
+ 4319 118
= 4325 4326
+ 132 8
+ 5 133
= 4328 4329
all 4330
spec 34 17 1502
spec 4331 4313 4332
spec 4327 117 4333
+ 117 4313
+ 17 4335
+ 132 4319
+ 117 4337
= 4338 118
+ 1 132
= 133 4340
spec 15 117 1502
spec 4341 4313 4342
refl 4336
law 4344
subst 4339 4335 4322 4343 4345
+ 4318 1
+ 117 133
= 4347 4348
+ 132 5
+ 4350 1
= 4351 4328
all 4352
spec 23 17 1502
spec 4353 117 4354
spec 4349 4313 4355
subst 4321 4336 4323 4346 4356
subst 4321 4323 4314 4334 4357
+ 4318 1086
= 4359 4347
* 1 517
= 1088 4361
spec 66 369 1502
spec 4362 1 4363
refl 771
law 4365
subst 4360 770 4313 4364 4366
+ 1 1086
= 4089 4368
spec 4341 17 4342
refl 1110
law 4371
subst 4369 825 769 4370 4372
subst 4316 771 4317 4367 4373
subst 4316 4317 4314 4358 4374
subst 4315 1110 4314 4375 4372
+ 4322 17
+ 4319 132
+ 4378 117
= 4379 1
+ 4313 825
+ 4319 4088
= 4382 4324
refl 4381
law 4384
subst 4383 825 769 4370 4385
+ 4378 1
+ 4319 133
= 4387 4388
* 17 524
+ 4390 5
+ 4391 1
+ 4390 8
= 4392 4393
all 4394
spec 23 4313 1502
spec 4395 117 4396
spec 4389 17 4397
subst 4380 4381 4314 4386 4398
+ 1 117
= 4311 4400
= 4310 1
= 4310 133
refl 780
law 4404
subst 4403 770 4313 4364 4405
subst 4402 4335 4322 4343 4406
refl 4309
law 4408
subst 4401 780 4322 4407 4409
subst 4312 4377 4314 4399 4410
subst 4312 4314 1110 4376 4411
= 4307 4400
refl 4305
law 4414
subst 4413 779 780 1502 4415
subst 4308 4309 1110 4412 4416
* 5 369
+ 4418 766
= 1 4307
+ 4418 132
+ 4421 17
* 17 517
+ 4423 369
+ 4424 117
= 4425 1
+ 4418 138
+ 4423 1132
+ 4423 1
= 4428 4429
+ 369 1
+ 1 369
= 4431 4432
spec 15 132 1502
spec 4433 17 4434
refl 4427
law 4436
subst 4430 138 766 4435 4437
+ 4424 1
+ 4423 4431
= 4439 4440
* 117 524
+ 4442 5
+ 4443 1
+ 4442 8
= 4444 4445
all 4446
spec 23 4418 1502
spec 4447 132 4448
spec 4441 17 4449
subst 4426 4427 4419 4438 4450
= 4306 1
+ 132 4418
spec 4433 4418 4434
= 4306 4431
spec 4362 5 4363
refl 779
law 4457
subst 4455 767 4418 4456 4458
subst 4452 4453 4421 4454 4459
subst 4413 779 4421 4460 4415
subst 4308 4422 4419 4451 4461
subst 4420 4305 4419 4462 4415
+ 766 4418
+ 117 369
+ 4465 4423
= 4466 1
+ 17 4421
+ 117 4429
+ 4423 118
= 4469 4470
spec 4331 4418 4332
spec 4471 132 4472
+ 17 4453
+ 369 4423
+ 117 4475
= 4476 118
refl 4474
law 4478
subst 4477 4453 4421 4454 4479
+ 4465 1
+ 117 4431
= 4481 4482
spec 4353 132 4354
spec 4483 4418 4484
subst 4467 4474 4468 4480 4485
subst 4467 4468 4419 4473 4486
+ 4465 4296
= 4488 4481
refl 768
law 4490
subst 4489 767 4418 4456 4491
+ 1 4296
= 4297 4493
refl 1109
law 4495
subst 4494 138 766 4435 4496
subst 4304 768 4464 4492 4497
subst 4304 4464 4419 4487 4498
subst 4304 4419 4305 4463 4499
subst 4304 4305 1110 4417 4500
mp 1111 4303 4501
intro 4502
mp 4301 4302 4503
intro 4504
mp 4114 1502 4505
intro 4506
gen 4507
mp 783 1502 4508
intro 4509
dne 4510
mp 4104 1502 4511
intro 4512
gen 4513
mp 786 1502 4514
intro 4515
dne 4516
intro 4517
gen 4518
gen 4519
gen 4520
gen 4521
mp 1122 4295 4522
intro 4523
imp 1054 89
= 4231 1914
imp 4526 89
all 4527
imp 4528 89
imp 4529 89
all 4530
imp 4531 89
imp 1534 962
imp 1517 4533
imp 4532 4534
imp 1593 109
imp 1575 4536
imp 2081 4537
all 4538
spec 870 132 1502
spec 4539 5 4540
spec 4535 1 4541
= 1087 1124
imp 4543 89
all 4544
imp 4545 89
imp 4546 89
all 4547
imp 4548 89
+ 369 1088
= 1123 4550
imp 4551 89
all 4552
imp 4553 89
imp 4554 89
all 4555
imp 4556 89
+ 517 1549
= 4231 4558
imp 4559 89
all 4560
imp 4561 89
imp 4562 89
all 4563
imp 4564 89
imp 1921 4532
imp 4565 4566
= 4249 2074
imp 4568 89
all 4569
imp 4570 89
imp 4571 89
all 4572
imp 4573 89
imp 2081 4574
imp 4256 4575
all 4576
spec 4179 5 4180
spec 4577 117 4578
spec 4567 1 4579
imp 1507 1588
= 1535 369
imp 4582 89
all 4583
imp 4584 89
imp 4585 89
imp 1534 4586
imp 4587 89
imp 1513 4588
imp 4589 89
imp 4581 4590
imp 4591 89
= 2799 4558
imp 4593 89
all 4594
imp 4595 89
imp 4596 89
all 4597
imp 4598 89
imp 4592 4599
= 1 369
imp 909 4601
= 1003 517
imp 4603 89
all 4604
imp 4605 89
imp 4606 89
imp 384 4607
imp 4608 89
imp 230 4609
imp 4610 89
imp 4602 4611
imp 4612 89
+ 524 243
= 754 4614
imp 4615 89
all 4616
imp 4617 89
imp 4618 89
all 4619
imp 4620 89
imp 4613 4621
all 4622
spec 1025 117 1502
spec 4623 132 4624
spec 4600 5 4625
mp 1072 4626 1502
mp 4557 4580 4627
= 4310 1124
imp 4629 89
all 4630
imp 4631 89
imp 4632 89
all 4633
imp 4634 89
+ 369 1547
= 4636 1914
imp 4637 89
all 4638
imp 4639 89
imp 4640 89
all 4641
imp 4642 89
imp 4643 1921
imp 1557 4644
= 1607 2074
imp 4646 89
all 4647
imp 4648 89
imp 4649 89
all 4650
imp 4651 89
imp 2081 4652
imp 4200 4653
all 4654
spec 4179 117 4180
spec 4655 17 4656
spec 4645 1 4657
mp 1096 4658 1502
+ 17 1086
= 4660 1089
imp 4661 89
all 4662
imp 4663 89
imp 4664 89
all 4665
imp 4666 89
imp 2649 2807
+ 17 1606
= 4669 3028
imp 4670 89
all 4671
imp 4672 89
imp 4673 89
all 4674
imp 4675 89
imp 2081 4676
all 4677
spec 815 132 1502
spec 4678 1 4679
spec 4668 17 4680
= 2799 1550
imp 4682 89
all 4683
imp 4684 89
imp 4685 89
all 4686
imp 4687 89
imp 1546 4688
imp 909 1588
= 1003 369
imp 4691 89
all 4692
imp 4693 89
imp 4694 89
imp 384 4695
imp 4696 89
imp 230 4697
imp 4698 89
imp 4690 4699
imp 4700 89
+ 517 243
= 754 4702
imp 4703 89
all 4704
imp 4705 89
imp 4706 89
all 4707
imp 4708 89
imp 4701 4709
all 4710
spec 1025 17 1502
spec 4711 132 4712
spec 4689 1 4713
mp 1085 4714 1502
mp 4667 4681 4715
mp 4635 4659 4716
mp 4549 4628 4717
mp 1131 4542 4718
mp 1069 1502 1502
intro 4720
intro 4721
mp 1071 1502 4722
intro 4723
dne 4724
= 0 132
imp 4726 89
= 2 369
imp 4728 89
all 4729
imp 4730 89
= 0 1
imp 4732 89
imp 4733 234
imp 102 4734
spec 215 0 1502
spec 4735 132 4736
spec 102 132 1502
mp 4731 4737 4738
refl 0
law 4740
subst 196 0 132 1502 4741
mp 1054 1502 4742
intro 4743
mp 4727 4739 4744
mp 1060 4725 4745
mp 516 1502 1502
intro 4747
intro 4748
mp 1067 4746 4749
intro 4750
dne 4751
mp 516 4719 4752
mp 1082 1502 1502
intro 4754
intro 4755
mp 1084 1502 4756
intro 4757
dne 4758
mp 1060 4759 4745
mp 955 1502 1502
intro 4761
intro 4762
mp 1080 4760 4763
intro 4764
dne 4765
mp 955 4753 4766
mp 109 1502 4767
intro 4768
= 132 1
mp 1073 1502 1502
intro 4771
intro 4772
mp 1084 1502 4773
intro 4774
dne 4775
mp 1054 4776 1502
subst 1247 1 17 4777 2974
+ 369 1037
+ 132 48
= 4779 4780
imp 4781 89
all 4782
imp 4783 89
imp 4784 89
all 4785
imp 4786 89
= 117 17
imp 4787 4788
imp 4788 4787
imp 4790 89
imp 4789 4791
+ 517 1037
= 4793 1039
imp 4794 89
all 4795
imp 4796 89
imp 4797 89
all 4798
imp 4799 89
imp 4800 4770
imp 4770 4800
imp 4802 89
imp 4801 4803
imp 4804 89
spec 1052 117 1502
spec 4805 17 4806
mp 4789 1502 1502
intro 4808
intro 4809
mp 4792 4807 4810
intro 4811
dne 4812
+ 517 69
+ 369 70
= 4814 4815
imp 4816 89
all 4817
imp 4818 89
imp 4819 89
all 4820
imp 4821 89
subst 4822 132 0 1502 1502
mp 4787 4813 4823
subst 4770 17 1 4778 4824
mp 1056 1502 1502
intro 4826
intro 4827
mp 1071 1502 4828
intro 4829
dne 4830
mp 1054 4831 1502
subst 962 117 1 4825 4832
mp 109 1502 4833
intro 4834
mp 4525 4769 4835
intro 4836
dne 4837
intro 4838
mp 1097 1502 4839
= 1123 1089
imp 4841 89
all 4842
imp 4843 89
imp 4844 89
all 4845
imp 4846 89
+ 117 1088
= 1087 4848
imp 4849 89
all 4850
imp 4851 89
imp 4852 89
all 4853
imp 4854 89
+ 132 1549
= 1548 4856
imp 4857 89
all 4858
imp 4859 89
imp 4860 89
all 4861
imp 4862 89
imp 4532 1921
imp 4863 4864
spec 4655 5 4656
spec 4865 17 4866
= 2799 4856
imp 4868 89
all 4869
imp 4870 89
imp 4871 89
all 4872
imp 4873 89
imp 4532 4874
spec 4678 5 4679
spec 4875 117 4876
mp 4557 4877 4627
mp 4855 4867 4878
subst 1001 5 1 1502 2892
subst 4688 1 5 4880 4715
mp 4847 4879 4881
intro 4882
mp 1098 4840 4883
intro 4884
intro 4885
intro 4886
gen 4887
gen 4888
gen 4889
gen 4890
gen 4891
mp 1108 4524 4892
intro 4893
* 0 17
+ 132 4895
= 4896 1
= 1038 1
+ 17 0
add0 17
law 4900
= 1038 118
spec 49 1 1502
refl 1039
law 4904
subst 4902 48 0 4903 4905
subst 4898 4899 17 4901 4906
subst 4897 1039 17 4907 1502
= 1 4896
+ 117 0
add0 117
law 4911
= 4896 133
spec 49 5 1502
refl 1038
law 4915
subst 4913 1037 0 4914 4916
subst 4897 4910 117 4912 4917
subst 4909 1038 117 4918 4916
subst 4770 1038 17 4908 4919
mp 4788 1502 4920
intro 4921
gen 4922
mp 1042 1502 4923
intro 4924
dne 4925
mp 37 1502 4926
intro 4927
gen 4928
mp 1045 1502 4929
intro 4930
dne 4931
intro 4932
mp 1047 1502 4933
+ 132 1037
= 4935 1039
imp 4936 89
all 4937
imp 4938 89
imp 4939 89
all 4940
imp 4941 89
+ 17 1037
= 4943 1039
imp 4944 89
all 4945
imp 4946 89
imp 4947 89
all 4948
imp 4949 89
spec 1035 0 1502
spec 4950 5 4951
subst 4942 5 1 1502 4952
intro 4953
mp 1048 4934 4954
intro 4955
gen 4956
gen 4957
mp 1053 4894 4958
intro 4959
* 17 0
+ 5 4961
+ 5 70
= 4962 4963
imp 4964 89
all 4965
imp 4966 89
spec 1032 0 1502
* 5 0
+ 1 4969
= 4970 4970
spec 4965 0 1502
refl 4970
law 4973
mp 4971 4972 4974
intro 4975
mp 4967 4968 4976
intro 4977
gen 4978
gen 4979
mp 1036 4960 4980
intro 4981
imp 908 196
+ 153 1
= 4984 132
imp 4985 89
imp 914 4986
imp 4987 89
imp 4988 89
all 4989
imp 4990 89
imp 498 4991
imp 4992 89
imp 4983 4993
imp 4994 89
imp 4995 89
all 4996
= 894 369
imp 4998 89
imp 428 4999
imp 5000 89
imp 5001 89
all 5002
imp 5003 89
imp 230 5004
imp 5005 89
imp 932 5006
imp 5007 89
imp 5008 89
all 5009
imp 5010 89
spec 940 17 1502
spec 5011 5 5012
+ 369 795
= 794 5014
imp 5015 89
all 5016
imp 5017 89
imp 5018 89
all 5019
imp 5020 89
spec 5019 1 1502
+ 117 4961
= 4963 5023
spec 1017 0 1502
= 754 1
+ 153 17
= 5027 1
* 117 0
+ 132 5029
= 1 5030
= 5030 1
= 5030 133
mul0 17
law 5034
refl 5023
law 5036
subst 5033 4961 0 5035 5037
subst 5032 4910 117 4912 5038
subst 5031 5023 117 5039 5037
imp 908 1055
+ 243 17
= 5042 132
imp 5043 89
all 5044
imp 5045 89
imp 5046 89
imp 865 5047
imp 5048 89
imp 498 5049
imp 5050 89
imp 5041 5051
imp 5052 89
= 117 0
imp 5054 909
= 152 369
imp 5056 89
imp 955 5057
imp 5058 89
imp 5059 89
all 5060
imp 5061 89
imp 364 5062
imp 5063 89
imp 5055 5064
imp 5065 89
imp 5054 1588
+ 795 5
= 5068 369
imp 5069 89
all 5070
imp 5071 89
imp 5072 89
imp 914 5073
imp 5074 89
imp 364 5075
imp 5076 89
imp 5067 5077
imp 5078 89
imp 5079 4985
imp 5066 5080
imp 1054 909
* 369 17
+ 5083 1
= 5084 517
imp 5085 89
imp 1534 5086
imp 5087 89
imp 5088 89
all 5089
imp 5090 89
imp 1060 5091
imp 5092 89
imp 5082 5093
imp 5094 89
imp 1054 4601
= 1074 517
imp 5097 89
all 5098
imp 5099 89
imp 5100 89
imp 955 5101
imp 5102 89
imp 1060 5103
imp 5104 89
imp 5096 5105
imp 5106 89
imp 5107 957
imp 5095 5108
all 5109
= 915 524
imp 5111 89
imp 914 5112
imp 5113 89
imp 5114 89
all 5115
imp 5116 89
imp 498 5117
imp 5118 89
imp 910 5119
imp 5120 89
= 1 517
imp 908 5122
= 976 524
imp 5124 89
all 5125
imp 5126 89
imp 5127 89
imp 428 5128
imp 5129 89
imp 498 5130
imp 5131 89
imp 5123 5132
imp 5133 89
= 894 517
imp 5134 5135
imp 5121 5136
all 5137
all 5138
spec 999 117 1502
spec 5139 17 5140
spec 5110 1 5141
spec 5081 5 5142
mp 4995 5143 1502
mp 5053 5144 1502
subst 5028 117 5023 5040 5145
* 1 17
+ 5147 5
= 1 5027
= 5027 42
* 1 117
= 243 5151
spec 66 17 1502
spec 5152 1 5153
refl 1003
law 5155
subst 5150 70 5147 5154 5156
subst 5149 1003 5148 5157 5156
+ 5 5147
= 25 42
spec 15 5 1502
spec 5160 5147 5161
= 754 25
refl 4963
law 5164
subst 5163 70 5147 5154 5165
subst 5026 5159 5148 5162 5166
subst 5026 5148 1003 5158 5167
subst 5026 1003 5023 5146 5168
mp 5024 5025 5169
intro 5170
mp 1019 5022 5171
intro 5172
mp 5021 1502 5173
intro 5174
gen 5175
mp 4997 5013 5176
intro 5177
dne 5178
intro 5179
gen 5180
gen 5181
gen 5182
mp 1026 4982 5183
intro 5184
imp 908 89
imp 5054 908
+ 946 1
= 5188 369
imp 5189 89
imp 955 5190
imp 5191 89
imp 5192 89
all 5193
imp 5194 89
imp 364 5195
imp 5196 89
imp 5187 5197
imp 5198 89
imp 5079 919
imp 5199 5200
imp 364 5201
imp 5107 960
imp 5095 5203
imp 1060 5204
all 5205
imp 5135 89
imp 428 5207
imp 5208 89
imp 5134 5209
imp 5121 5210
imp 498 5211
all 5212
all 5213
spec 993 117 1502
spec 5214 17 5215
spec 5206 5 5216
spec 5202 1 5217
= 0 17
imp 5219 89
= 2 117
imp 5221 89
all 5222
imp 5223 89
spec 4735 17 4736
spec 102 17 1502
mp 5224 5225 5226
subst 196 0 17 1502 4741
mp 908 1502 5228
intro 5229
mp 5220 5227 5230
mp 498 5218 5231
mp 926 5232 1502
mp 987 5233 1502
mp 895 1502 1502
intro 5235
intro 5236
mp 897 5234 5237
intro 5238
dne 5239
mp 895 1502 5240
intro 5241
= 450 1
mp 975 1502 1502
intro 5244
intro 5245
mp 986 1502 5246
intro 5247
dne 5248
mp 908 5249 1502
spec 3 1 1502
= 450 13
= 353 1
= 353 5147
refl 69
law 5255
subst 5254 17 0 1502 5256
subst 5253 1037 0 4914 5257
refl 894
law 5259
subst 5252 69 0 5258 5260
subst 5243 2 1 5251 5261
subst 5243 1 117 5250 5262
mp 895 1502 5263
intro 5264
mp 5186 5242 5265
intro 5266
dne 5267
intro 5268
intro 5269
gen 5270
gen 5271
gen 5272
gen 5273
mp 1000 5185 5274
intro 5275
mp 923 1502 1502
intro 5277
intro 5278
mp 925 1502 5279
intro 5280
dne 5281
mp 498 5282 1502
= 174 132
imp 5284 89
all 5285
imp 5286 89
= 450 132
imp 5288 89
imp 5287 5289
imp 5290 89
+ 795 17
= 5292 369
imp 5293 89
all 5294
imp 5295 89
imp 5296 89
imp 5287 5297
imp 5298 89
imp 945 5294
imp 5300 89
* 369 132
+ 5302 1
= 5303 517
imp 5304 89
imp 1534 5305
imp 5306 89
= 117 1
= 5 17
imp 5309 89
imp 5308 5310
+ 946 5
= 5312 369
imp 5313 89
imp 516 5314
imp 5315 89
+ 5302 17
= 5317 517
imp 5318 89
imp 1517 5319
imp 5320 89
+ 767 1
= 5322 517
imp 5323 89
imp 1534 5324
imp 5325 89
= 132 5
imp 5327 963
imp 5328 89
imp 5326 5329
imp 5321 5330
= 567 524
imp 5332 89
all 5333
imp 5334 89
* 517 369
+ 5336 117
= 5337 524
imp 5338 89
imp 5335 5339
imp 5340 89
+ 1086 1
= 5342 524
imp 5343 89
imp 1593 5344
imp 5345 89
= 369 5
imp 5308 89
imp 5347 5348
imp 5349 89
imp 5346 5350
imp 5341 5351
all 5352
= 670 695
imp 5354 89
all 5355
imp 5356 89
* 524 517
+ 5358 17
= 5359 695
imp 5360 89
imp 5357 5361
imp 5362 89
+ 1547 1
= 5364 695
imp 5365 89
imp 1256 5366
imp 5367 89
= 517 5
imp 5369 963
imp 5370 89
imp 5368 5371
imp 5363 5372
all 5373
all 5374
* 695 117
+ 5376 17
= 5377 1236
imp 5378 89
imp 1387 5379
imp 5380 89
+ 1606 1
= 5382 1236
imp 5383 89
imp 1700 5384
imp 5385 89
imp 5386 965
imp 5381 5387
all 5388
all 5389
all 5390
= 947 1213
imp 5392 89
imp 945 5393
imp 5394 89
= 956 1213
imp 5396 89
imp 955 5397
imp 5398 89
imp 5399 965
imp 5395 5400
all 5401
all 5402
all 5403
all 5404
spec 972 369 1502
spec 5405 132 5406
spec 5391 117 5407
spec 5375 5 5408
spec 5353 1 5409
spec 5331 17 5410
mp 5316 5411 1502
mp 5301 5412 1502
mp 5309 1502 1502
intro 5414
intro 5415
mp 5311 5413 5416
intro 5417
dne 5418
subst 5307 5 17 5419 1502
intro 5420
mp 945 1502 1502
mp 5293 5422 1502
intro 5423
mp 5301 5421 5424
mp 951 1502 5425
intro 5426
gen 5427
mp 5295 1502 5428
intro 5429
dne 5430
intro 5431
mp 5296 1502 1502
intro 5433
intro 5434
mp 5298 1502 5435
intro 5436
dne 5437
mp 5296 5432 5438
intro 5439
mp 5287 1502 1502
intro 5441
intro 5442
mp 5298 1502 5443
intro 5444
dne 5445
mp 5287 5440 5446
intro 5447
= 5 132
imp 5054 5449
imp 364 5299
imp 5451 89
imp 5450 5452
mp 5451 1502 1502
intro 5454
intro 5455
mp 5453 1502 5456
intro 5457
dne 5458
mp 364 5459 1502
mp 5299 5448 5460
intro 5461
mp 916 1502 1502
intro 5463
intro 5464
mp 918 1502 5465
intro 5466
dne 5467
mp 916 5462 5468
intro 5469
mp 914 1502 1502
intro 5471
intro 5472
mp 918 1502 5473
intro 5474
dne 5475
mp 914 5470 5476
intro 5477
mp 919 5478 1502
mp 5291 1502 5479
intro 5480
gen 5481
mp 921 5283 5482
intro 5483
dne 5484
intro 5485
intro 5486
intro 5487
gen 5488
gen 5489
gen 5490
gen 5491
mp 994 5276 5492
intro 5493
= 369 198
imp 5495 89
all 5496
spec 342 132 1502
= 221 288
imp 5499 89
all 5500
imp 5501 89
= 221 566
imp 5503 89
all 5504
imp 5505 89
= 567 5
imp 5507 89
all 5508
imp 5509 89
imp 5510 234
imp 5506 5511
imp 113 234
imp 230 5513
all 5514
spec 130 51 1502
spec 5515 173 5516
spec 5512 132 5517
imp 102 225
spec 180 0 1502
spec 5519 17 5520
mp 5224 5521 5226
mp 5502 5518 5522
intro 5422
intro 5524
mp 950 1502 5525
intro 5526
dne 5527
mp 945 5523 5528
mp 1060 5498 5529
= 132 17
imp 961 89
imp 5531 5532
imp 5533 89
= 567 6
imp 5535 89
all 5536
imp 5537 89
* 198 132
+ 5539 117
= 5540 517
imp 5541 89
imp 5538 5542
imp 5543 89
* 198 17
+ 5545 5
= 5546 517
imp 5547 89
imp 178 5548
imp 5549 89
= 118 369
imp 5551 89
all 5552
imp 5553 89
= 4431 117
imp 5555 89
all 5556
imp 5557 89
+ 517 1
= 5559 5
imp 5560 89
all 5561
imp 5562 89
= 8 517
imp 5564 89
all 5565
imp 5566 89
= 369 1
imp 5567 5568
imp 5563 5569
spec 219 132 1502
spec 5570 17 5571
= 670 173
imp 5573 89
all 5574
imp 5575 89
* 6 117
+ 5577 17
= 5578 524
+ 58 132
= 5580 524
imp 5581 368
imp 5579 5582
imp 5576 5583
= 567 288
imp 5585 89
all 5586
imp 5587 89
* 173 5
+ 5589 117
= 5590 695
* 173 1
+ 5592 369
= 5593 695
imp 5594 209
imp 5591 5595
imp 5588 5596
all 5597
= 1776 566
imp 5599 89
all 5600
imp 5601 89
* 288 5
+ 5603 132
= 5604 1236
= 592 1236
imp 5606 209
imp 5605 5607
imp 5602 5608
all 5609
all 5610
= 574 1213
= 577 1213
imp 5613 209
imp 5612 5614
imp 572 5615
all 5616
all 5617
all 5618
= 574 1220
= 577 1220
imp 5621 209
imp 5620 5622
imp 572 5623
all 5624
all 5625
all 5626
all 5627
spec 586 517 1502
spec 5628 1 5629
spec 5619 5 5630
spec 5611 117 5631
spec 5598 17 5632
spec 5584 132 5633
mp 178 5634 1502
mp 5547 5635 1502
mp 5541 5636 1502
mp 5558 5572 5637
= 1776 173
imp 5639 89
all 5640
imp 5641 89
* 6 369
+ 5643 132
= 5644 524
+ 58 17
= 5646 524
imp 5647 5567
imp 5645 5648
imp 5642 5649
= 3154 288
imp 5651 89
all 5652
imp 5653 89
+ 5589 369
= 5655 695
+ 5592 117
= 5657 695
imp 5658 209
imp 5656 5659
imp 5654 5660
all 5661
= 3238 566
imp 5663 89
all 5664
imp 5665 89
+ 5603 517
= 5667 1236
imp 5668 5607
imp 5666 5669
all 5670
all 5671
spec 5619 117 5630
spec 5672 5 5673
spec 5662 132 5674
spec 5650 17 5675
mp 5538 5676 1502
mp 5541 5677 1502
mp 5547 5678 1502
mp 5554 5638 5679
mp 5531 1502 5680
+ 5539 5
= 5540 5682
= 4340 42
imp 5684 5531
= 4432 13
imp 5686 5347
all 5687
spec 46 117 1502
spec 5688 5 5689
spec 5685 5539 5690
= 5644 1
= 524 1
= 5578 5646
refl 132
law 5695
subst 4601 132 17 5680 5696
refl 5546
law 5698
subst 5694 17 132 5697 5699
= 1 5578
subst 5701 5546 517 1502 5699
subst 5693 5546 5682 5700 5702
subst 5692 517 5682 5703 1502
mp 5683 5691 5704
mp 961 5681 5705
intro 5706
intro 5707
mp 5547 1502 1502
intro 5709
intro 5710
mp 5549 1502 5711
intro 5712
dne 5713
mp 5547 5708 5714
intro 5715
mp 178 1502 1502
intro 5717
intro 5718
mp 5549 1502 5719
intro 5720
dne 5721
mp 178 5716 5722
intro 5723
= 670 5
imp 5725 89
all 5726
imp 5727 89
+ 5151 17
= 5729 524
imp 5730 89
imp 5728 5731
imp 5732 89
subst 5733 369 198 1502 1502
mp 5550 5724 5734
intro 5735
mp 5541 1502 1502
intro 5737
intro 5738
mp 5543 1502 5739
intro 5740
dne 5741
mp 5541 5736 5742
intro 5743
mp 5538 1502 1502
intro 5745
intro 5746
mp 5543 1502 5747
intro 5748
dne 5749
mp 5538 5744 5750
intro 5751
= 1776 5
imp 5753 89
all 5754
imp 5755 89
+ 4313 132
= 5757 524
imp 5758 89
imp 5756 5759
imp 5760 89
subst 5761 369 198 1502 1502
mp 5544 5752 5762
mp 5534 1502 5763
intro 5764
gen 5765
mp 5497 5530 5766
intro 5767
dne 5768
intro 5769
intro 5770
gen 5771
gen 5772
gen 5773
gen 5774
gen 5775
gen 5776
mp 973 5494 5777
intro 5778
= 894 132
imp 5780 89
imp 428 5781
imp 5782 89
imp 5783 89
all 5784
imp 5785 89
imp 5786 89
all 5787
imp 5788 89
imp 234 5789
spec 906 5 1502
spec 5790 1 5791
spec 4735 1 4736
spec 102 1 1502
mp 102 5793 5794
subst 196 0 1 1502 4741
mp 196 1502 5796
intro 5797
mp 4733 5795 5798
mp 234 5792 5799
imp 4997 89
imp 5054 196
imp 960 89
all 5803
imp 5804 89
imp 364 5805
imp 5806 89
imp 5802 5807
imp 5808 89
imp 5809 89
all 5810
imp 5811 89
spec 5810 5 1502
imp 919 5199
imp 960 5095
all 5815
imp 5209 5121
all 5817
all 5818
spec 930 117 1502
spec 5819 17 5820
spec 5816 5 5821
spec 5814 1 5822
mp 898 5823 1502
mp 926 5813 5824
intro 5825
mp 5812 1502 5826
intro 5827
gen 5828
mp 900 1502 5829
intro 5830
dne 5831
mp 5801 1502 5832
intro 5833
gen 5834
mp 903 5800 5835
intro 5836
dne 5837
mp 939 1502 5838
intro 5839
= 0 0
imp 196 5841
+ 4969 1
= 5843 17
imp 5844 89
imp 384 5845
imp 5846 89
imp 5847 89
all 5848
imp 5849 89
imp 234 5850
imp 5851 89
imp 5842 5852
imp 5853 89
spec 937 0 1502
intro 4741
mp 5842 1502 5856
imp 234 4733
spec 194 0 1502
spec 5858 1 5859
mp 234 5860 1502
subst 1247 1 0 1502 2974
mp 4732 5861 5862
intro 5863
dne 5864
intro 5865
mp 5851 5857 5866
intro 5867
mp 5854 5855 5868
intro 5869
mp 939 1502 5870
intro 5871
mp 197 5840 5872
intro 5873
dne 5874
gen 5875
gen 5876
mp 941 5779 5877
intro 5878
spec 5858 17 5859
= 221 173
imp 5881 89
all 5882
imp 5883 89
imp 191 234
imp 5884 5885
spec 5515 198 5516
spec 5886 17 5887
spec 5519 1 5520
mp 102 5889 5794
mp 225 5888 5890
mp 428 1502 1502
intro 5892
intro 5893
mp 897 1502 5894
intro 5895
dne 5896
mp 428 5891 5897
mp 498 5880 5898
refl 17
law 5900
subst 974 17 0 1502 5901
mp 5219 5899 5902
intro 5903
dne 5904
intro 5905
mp 910 1502 5906
spec 920 1 1502
mp 898 5908 1502
intro 5909
intro 5910
mp 923 5907 5911
intro 5912
intro 5913
gen 5914
gen 5915
gen 5916
gen 5917
mp 931 5879 5918
intro 5919
spec 342 1 1502
mp 234 5921 1502
imp 4991 89
all 5923
imp 5924 89
imp 5004 89
all 5926
imp 5927 89
subst 1001 5 198 1502 2892
= 7 173
imp 5930 89
all 5931
imp 5932 89
+ 5592 5
= 5934 132
imp 5935 89
all 5936
imp 5937 89
imp 5938 89
imp 5933 5939
imp 5940 89
imp 5941 89
all 5942
spec 305 1 1502
spec 304 17 5944
= 7 566
imp 5946 89
all 5947
imp 5948 89
+ 5603 1
= 5950 369
imp 5951 89
imp 5949 5952
imp 5953 89
imp 5954 89
all 5955
imp 5956 89
imp 5957 89
all 5958
imp 5959 89
= 7 568
imp 5961 89
all 5962
imp 5963 89
+ 573 1
= 5965 517
imp 5966 89
imp 5964 5967
imp 5968 89
imp 5969 89
all 5970
imp 5971 89
imp 5972 89
all 5973
imp 5974 89
spec 5973 1 1502
imp 591 5936
imp 5977 89
spec 5955 5 1502
mp 591 1502 1502
mp 5935 5980 1502
intro 5981
mp 5978 5979 5982
intro 5983
mp 5957 5976 5984
intro 5985
mp 5975 1502 5986
intro 5987
gen 5988
mp 5937 1502 5989
intro 5990
dne 5991
intro 5992
mp 5938 1502 1502
intro 5994
intro 5995
mp 5940 1502 5996
intro 5997
dne 5998
mp 5938 5993 5999
intro 6000
mp 5933 1502 1502
intro 6002
intro 6003
mp 5940 1502 6004
intro 6005
dne 6006
mp 5933 6001 6007
intro 6008
mp 5941 6009 1502
mp 5960 1502 6010
intro 6011
gen 6012
mp 5943 5945 6013
intro 6014
dne 6015
subst 5928 198 5 5929 6016
mp 5925 1502 6017
intro 6018
gen 6019
mp 201 5922 6020
intro 6021
dne 6022
intro 6023
gen 6024
gen 6025
mp 907 5920 6026
intro 6027
= 4636 4856
imp 6029 89
all 6030
imp 6031 89
imp 6032 89
all 6033
+ 369 1257
= 1607 6035
imp 6036 89
all 6037
imp 6038 89
imp 6039 89
all 6040
imp 6041 89
+ 517 1656
= 1655 6043
imp 6044 89
all 6045
imp 6046 89
imp 6047 89
all 6048
imp 6049 89
* 695 138
+ 524 6051
= 6052 6035
imp 6053 89
all 6054
imp 6055 89
spec 6048 140 1502
* 524 140
+ 517 6058
* 524 25
+ 132 6060
= 6059 6061
spec 6054 25 1502
= 6052 1
* 524 117
+ 517 6065
+ 6066 1547
* 695 132
+ 524 6068
* 695 17
+ 6069 6070
= 6071 1
* 524 17
+ 369 6073
+ 6074 1547
+ 517 5376
+ 6076 6070
= 6077 1
+ 4636 6073
+ 517 6070
+ 6080 5376
= 6081 1
+ 4856 6073
+ 4249 5376
= 6084 1
* 1 524
+ 4390 132
+ 6086 6087
* 695 140
+ 369 6089
= 1 6090
= 6090 1
+ 6086 4390
+ 132 6093
* 5 695
* 117 695
+ 6095 6096
+ 369 6097
= 6098 1
+ 132 4390
+ 6086 6100
+ 369 6096
+ 6095 6102
+ 6095 1
= 6103 6104
spec 4433 4390 4434
refl 6101
law 6107
subst 6105 6100 6087 6106 6108
+ 369 6104
+ 6095 4431
= 6110 6111
+ 517 8
+ 5 5559
= 6113 6114
all 6115
spec 34 132 1502
spec 6116 6086 6117
spec 6112 4390 6118
subst 6099 6101 6088 6109 6119
= 6090 4431
= 6089 1
* 524 42
* 695 852
= 6124 1
+ 1549 6073
+ 1606 5376
= 6127 1
+ 6086 6073
+ 6095 5376
= 6130 6104
* 1 695
= 1257 6132
spec 66 524 1502
spec 6133 17 6134
refl 6129
law 6136
subst 6131 6073 4390 6135 6137
+ 1 5376
= 6127 6139
spec 6133 1 6134
refl 6126
law 6142
subst 6140 1549 6086 6141 6143
subst 6128 6129 6093 6138 6144
* 695 8
+ 1606 1257
= 6146 6147
* 1236 8
+ 1654 1656
= 6149 6150
all 6151
spec 74 524 1502
spec 6152 1 6153
spec 6148 17 6154
subst 6125 6126 6093 6145 6155
= 6089 1257
= 118 4400
spec 15 17 1502
spec 6158 1 6159
refl 6060
law 6161
subst 6157 25 42 6160 6162
subst 6122 6123 6093 6156 6163
refl 6061
law 6165
subst 6121 6060 6093 6164 6166
subst 6092 6094 6088 6120 6167
subst 6091 6061 6088 6168 6166
+ 6086 132
+ 6170 4390
+ 6095 369
+ 6172 6096
= 6173 1
+ 6172 1
= 6175 6111
* 17 1236
+ 6177 5
+ 6178 1
+ 6177 8
= 6179 6180
all 6181
spec 23 6086 1502
spec 6182 132 6183
spec 6176 4390 6184
subst 6174 6101 6088 6109 6185
+ 6170 6073
+ 6172 5376
= 6188 6175
refl 6187
law 6190
subst 6189 6073 4390 6135 6191
= 6084 6139
= 4249 1
+ 132 6086
spec 4433 6086 4434
= 4249 4431
refl 4856
law 6198
subst 6197 1549 6086 6141 6199
subst 6194 6195 6170 6196 6200
refl 6083
law 6202
subst 6193 4856 6170 6201 6203
subst 6085 6187 6171 6192 6204
subst 6085 6171 6088 6186 6205
subst 6085 6088 6061 6169 6206
= 6081 6139
refl 6079
law 6209
subst 6208 4636 4856 1502 6210
subst 6082 6083 6061 6207 6211
* 5 524
+ 4390 369
+ 6213 6214
= 1 6081
+ 6213 369
+ 6217 4390
* 17 695
+ 6219 517
+ 6220 6096
= 6221 1
+ 369 4390
+ 6213 6223
+ 517 6096
+ 6219 6225
+ 6219 1
= 6226 6227
+ 1 517
= 5559 6229
spec 15 369 1502
spec 6230 4390 6231
refl 6224
law 6233
subst 6228 6223 6214 6232 6234
+ 6220 1
+ 6219 5559
= 6236 6237
* 117 1236
+ 6239 5
+ 6240 1
+ 6239 8
= 6241 6242
all 6243
spec 23 6213 1502
spec 6244 369 6245
spec 6238 4390 6246
subst 6222 6224 6215 6235 6247
+ 6217 6073
+ 6220 5376
= 6250 6236
refl 6249
law 6252
subst 6251 6073 4390 6135 6253
= 6080 1
+ 369 6213
spec 6230 6213 6231
= 6080 5559
spec 6133 5 6134
refl 4636
law 6260
subst 6258 1547 6213 6259 6261
subst 6255 6256 6217 6257 6262
subst 6208 4636 6217 6263 6210
subst 6082 6249 6218 6254 6264
subst 6082 6218 6215 6248 6265
subst 6216 6079 6215 6266 6210
+ 6214 6213
+ 6096 517
+ 6269 6219
= 6270 1
+ 4390 6217
+ 6096 6227
+ 6096 1
+ 6219 6274
= 6273 6275
* 132 1236
+ 6277 8
+ 6277 1
+ 5 6279
= 6278 6280
all 6281
spec 34 4390 1502
spec 6282 6213 6283
spec 6276 369 6284
+ 4390 6256
+ 517 6219
+ 6096 6287
= 6288 6274
refl 6286
law 6290
subst 6289 6256 6217 6257 6291
+ 6269 1
+ 6096 5559
= 6293 6294
+ 6277 5
+ 6296 1
= 6297 6278
all 6298
spec 23 4390 1502
spec 6299 369 6300
spec 6295 6213 6301
subst 6271 6286 6272 6292 6302
subst 6271 6272 6215 6285 6303
+ 6214 1547
+ 6269 6070
= 6306 6293
refl 6305
law 6308
subst 6307 1547 6213 6259 6309
+ 1 6070
= 6077 6311
= 6076 1
= 6076 5559
refl 6074
law 6315
subst 6314 6073 4390 6135 6316
subst 6313 6223 6214 6232 6317
refl 6075
law 6319
subst 6312 6074 6214 6318 6320
subst 6078 6305 6268 6310 6321
subst 6078 6268 6215 6304 6322
subst 6078 6215 6079 6267 6323
subst 6078 6079 6061 6212 6324
= 6071 6311
refl 6067
law 6327
subst 6326 6066 6074 1502 6328
subst 6072 6075 6061 6325 6329
+ 4442 517
+ 6213 6331
= 1 6071
+ 6331 6213
* 132 695
+ 6335 524
+ 6336 6219
= 6337 1
+ 6213 517
+ 4442 6339
+ 6335 6227
+ 6335 1
+ 6219 6342
= 6341 6343
* 369 1236
+ 6345 8
+ 6345 1
+ 5 6347
= 6346 6348
all 6349
spec 34 4442 1502
spec 6350 6213 6351
spec 6344 517 6352
+ 517 6213
+ 4442 6354
+ 524 6219
+ 6335 6356
= 6357 6342
+ 1 524
= 3866 6359
spec 15 517 1502
spec 6360 6213 6361
refl 6355
law 6363
subst 6358 6354 6339 6362 6364
+ 6336 1
+ 6335 3866
= 6366 6367
+ 6345 5
+ 6369 1
= 6370 6346
all 6371
spec 23 4442 1502
spec 6372 517 6373
spec 6368 6213 6374
subst 6338 6355 6340 6365 6375
subst 6338 6340 6332 6353 6376
+ 6331 1547
+ 6336 6070
= 6379 6366
refl 6378
law 6381
subst 6380 1547 6213 6259 6382
= 6069 1
+ 517 4442
spec 6360 4442 6361
= 6069 3866
spec 6133 117 6134
refl 6066
law 6389
subst 6387 6065 4442 6388 6390
subst 6384 6385 6331 6386 6391
subst 6326 6066 6331 6392 6328
subst 6072 6378 6334 6383 6393
subst 6072 6334 6332 6377 6394
subst 6333 6067 6332 6395 6328
+ 6213 4442
+ 517 6397
+ 6219 6335
+ 524 6399
= 6400 1
+ 6213 6385
+ 524 6335
+ 6219 6403
= 6404 6227
refl 6402
law 6406
subst 6405 6385 6331 6386 6407
+ 524 6227
+ 6219 3866
= 6409 6410
+ 695 8
+ 5 3875
= 6412 6413
all 6414
spec 34 517 1502
spec 6415 6213 6416
spec 6411 4442 6417
subst 6401 6402 6332 6408 6418
= 6052 3866
= 6051 1
* 524 852
* 695 766
= 6423 1
+ 1547 6065
+ 6070 6068
= 6426 1
+ 6213 6065
+ 6219 6068
= 6429 6227
refl 6428
law 6431
subst 6430 6065 4442 6388 6432
+ 1 6068
= 6426 6434
refl 6425
law 6436
subst 6435 1547 6213 6259 6437
subst 6427 6428 6397 6433 6438
* 695 25
+ 6070 1257
= 6440 6441
spec 6152 5 6153
spec 6442 117 6443
subst 6424 6425 6397 6439 6444
= 6051 1257
spec 4341 5 4342
refl 6058
law 6448
subst 6446 140 852 6447 6449
subst 6421 6422 6397 6445 6450
refl 6059
law 6452
subst 6420 6058 6397 6451 6453
subst 6064 6398 6332 6419 6454
subst 6064 6332 6067 6396 6455
subst 6064 6067 6061 6330 6456
mp 6062 6063 6457
intro 6458
mp 6056 6057 6459
intro 6460
mp 6050 1502 6461
intro 6462
gen 6463
mp 6031 1502 6464
intro 6465
dne 6466
mp 6042 1502 6467
intro 6468
gen 6469
mp 6034 1502 6470
intro 6471
dne 6472
mp 4863 1502 6473
intro 6474
gen 6475
mp 783 1502 6476
intro 6477
dne 6478
mp 4855 1502 6479
intro 6480
gen 6481
mp 786 1502 6482
intro 6483
dne 6484
intro 6485
intro 6486
gen 6487
gen 6488
gen 6489
gen 6490
mp 893 6028 6491
intro 6492
imp 269 962
imp 126 6494
spec 219 5 1502
spec 6495 1 6496
+ 5 132
= 670 6498
imp 6499 89
all 6500
imp 6501 89
imp 6502 126
imp 887 6503
+ 5 369
= 174 6505
imp 6506 89
all 6507
imp 6508 89
imp 6509 113
imp 1131 6510
all 6511
spec 860 17 1502
spec 6512 5 6513
spec 6504 1 6514
mp 803 6515 1502
= 118 852
imp 6517 89
all 6518
imp 6519 89
= 670 132
imp 6521 89
all 6522
imp 6523 89
imp 640 5728
imp 6524 6525
= 567 17
imp 6527 89
all 6528
imp 6529 89
imp 113 5510
imp 6530 6531
all 6532
spec 130 6 1502
spec 6533 17 6534
spec 6526 42 6535
mp 865 6536 1502
spec 6518 1 1502
mp 5160 6538 6160
intro 6539
mp 6520 6537 6540
mp 856 6516 6541
mp 113 6497 6542
= 7 769
imp 6544 89
all 6545
imp 6546 89
= 174 6498
imp 6548 89
all 6549
imp 6550 89
imp 6551 113
imp 880 6552
spec 6512 1 6513
spec 6553 5 6554
+ 17 767
+ 132 770
= 6556 6557
imp 6558 89
all 6559
imp 6560 89
imp 6561 89
all 6562
imp 6563 89
imp 887 6564
= 4660 4848
imp 6566 89
all 6567
imp 6568 89
imp 6569 89
all 6570
imp 6571 89
imp 1131 6572
all 6573
spec 815 17 1502
spec 6574 5 6575
spec 6565 1 6576
mp 803 6577 1502
mp 812 6555 6578
= 118 769
imp 6580 89
all 6581
imp 6582 89
imp 640 191
imp 5287 6584
+ 5 17
= 670 17
imp 6587 89
all 6588
imp 6589 89
imp 113 5728
imp 6590 6591
all 6592
spec 130 198 1502
spec 6593 17 6594
spec 6585 6586 6595
mp 428 6596 1502
= 18 6586
spec 6581 5 1502
spec 6158 5 6159
mp 6598 6599 6600
intro 6601
mp 6583 6597 6602
mp 6547 6579 6603
mp 209 6543 6604
intro 6605
intro 6606
intro 6607
gen 6608
gen 6609
gen 6610
mp 871 6493 6611
intro 6612
= 174 17
imp 6614 89
all 6615
imp 6616 89
spec 186 5 1502
+ 852 1
= 6619 17
imp 6620 89
all 6621
imp 6622 89
= 670 766
imp 6624 89
all 6625
imp 6626 89
+ 766 1
= 6628 5
imp 6629 89
all 6630
imp 6631 89
imp 6632 5728
imp 6627 6633
spec 6533 42 6534
spec 6634 5 6635
mp 856 6636 1502
imp 191 6632
imp 880 6638
+ 4257 1
= 6640 5
imp 6641 89
all 6642
imp 6643 89
imp 191 6644
imp 1131 6645
all 6646
spec 850 17 1502
spec 6647 1 6648
spec 6639 5 6649
mp 812 6650 6578
imp 277 428
spec 564 5 1502
spec 6652 1 6653
mp 205 6654 1502
mp 384 6651 6655
mp 6623 6637 6656
mp 6617 6618 6657
intro 6658
dne 6659
intro 6660
intro 6661
gen 6662
gen 6663
gen 6664
mp 861 6613 6665
intro 6666
= 25 173
imp 6668 89
all 6669
imp 6670 89
= 118 288
imp 6672 89
all 6673
imp 6674 89
imp 5728 126
imp 6675 6676
= 133 17
imp 6678 89
all 6679
imp 6680 89
imp 113 640
imp 6681 6682
all 6683
spec 130 5 1502
spec 6684 6 6685
spec 6677 1 6686
spec 107 5 1502
mp 6671 6687 6688
mp 191 6689 1502
= 4347 17
imp 6691 89
all 6692
imp 6693 89
= 164 17
imp 6695 89
all 6696
imp 6697 89
= 4347 140
imp 6699 89
all 6700
imp 6701 89
+ 132 369
+ 6703 1
= 6704 138
imp 6705 89
all 6706
imp 6707 89
= 139 5
imp 6709 89
all 6710
imp 6711 89
= 6704 5
imp 6713 89
all 6714
imp 6715 89
imp 6712 6716
imp 6708 6717
+ 369 517
+ 6719 1
= 6720 17
imp 6721 89
all 6722
imp 6723 89
= 6720 5
imp 6725 89
all 6726
imp 6727 89
imp 113 6728
imp 6724 6729
all 6730
spec 130 769 1502
spec 6731 25 6732
spec 6718 5 6733
= 118 117
imp 6735 89
all 6736
imp 6737 89
= 4431 5
imp 6739 89
all 6740
imp 6741 89
= 6704 4350
imp 6743 89
all 6744
imp 6745 89
imp 6742 6746
imp 2718 6747
= 4431 369
imp 6749 89
all 6750
imp 6751 89
+ 3189 1
= 6753 480
imp 6754 89
all 6755
imp 6756 89
imp 113 6757
imp 6752 6758
all 6759
= 5559 117
imp 6761 89
all 6762
imp 6763 89
+ 3685 1
= 6765 140
imp 6766 89
all 6767
imp 6768 89
imp 113 6769
imp 6764 6770
all 6771
all 6772
spec 149 17 1502
spec 6773 17 6774
spec 6760 117 6775
spec 6748 1 6776
spec 97 17 1502
mp 6738 6777 6778
= 795 5
imp 6780 89
all 6781
imp 6782 89
= 770 5
imp 6784 89
all 6785
imp 6786 89
imp 197 6742
imp 6787 6788
spec 728 117 1502
spec 6789 1 6790
+ 138 770
= 779 6792
imp 6793 89
all 6794
imp 6795 89
imp 6796 89
all 6797
imp 6798 89
imp 6799 6783
imp 6783 6799
imp 6801 89
imp 6800 6802
+ 3189 1088
= 1087 6804
imp 6805 89
all 6806
imp 6807 89
imp 6808 89
all 6809
imp 6810 89
imp 6811 6787
imp 6787 6811
imp 6813 89
imp 6812 6814
imp 6815 89
+ 825 1549
= 2642 6817
imp 6818 89
all 6819
imp 6820 89
imp 6821 89
all 6822
imp 6823 89
= 1088 5
imp 6825 89
all 6826
imp 6827 89
imp 6824 6828
imp 6828 6824
imp 6830 89
imp 6829 6831
imp 6832 89
all 6833
spec 840 117 1502
spec 6834 17 6835
spec 6816 1 6836
mp 6800 1502 1502
intro 6838
intro 6839
mp 6803 6837 6840
intro 6841
dne 6842
= 1 140
refl 25
law 6845
subst 6844 25 5 1502 6846
subst 4549 5 25 6847 1502
mp 6799 6843 6848
mp 6783 6791 6849
mp 197 6850 1502
mp 640 6779 6851
mp 6702 6734 6852
imp 3547 6712
spec 115 25 1502
spec 6854 5 6855
mp 110 6856 1502
mp 6698 6853 6857
intro 6858
imp 5510 5348
spec 194 17 1502
spec 6860 5 6861
mp 6590 6862 1502
= 4910 1
= 4910 118
refl 4899
law 6866
subst 6865 0 1 5862 6867
subst 6864 25 5 1502 6868
= 1 4910
subst 6870 4899 17 4901 6867
subst 5308 4899 5 6869 6871
mp 37 6863 6872
intro 6873
mp 197 6859 6874
mp 6694 1502 6875
intro 6876
gen 6877
mp 112 6690 6878
intro 6879
dne 6880
intro 6881
intro 6882
gen 6883
gen 6884
gen 6885
mp 851 6667 6886
intro 6887
+ 0 795
= 804 6889
imp 6890 89
all 6891
imp 6892 89
imp 6893 89
all 6894
imp 6895 89
+ 0 770
= 6556 6897
imp 6898 89
all 6899
imp 6900 89
imp 6901 89
all 6902
imp 6903 89
imp 6904 6783
spec 764 17 1502
spec 6905 1 6906
+ 825 793
+ 4910 795
= 6908 6909
imp 6910 89
all 6911
imp 6912 89
imp 6913 89
all 6914
imp 6915 89
+ 769 767
+ 4899 770
= 6917 6918
imp 6919 89
all 6920
imp 6921 89
imp 6922 89
all 6923
imp 6924 89
= 872 6897
imp 6926 89
all 6927
imp 6928 89
imp 6929 89
all 6930
imp 6931 89
imp 6925 6932
+ 766 1086
+ 769 1088
= 6934 6935
imp 6936 89
all 6937
imp 6938 89
imp 6939 89
all 6940
imp 6941 89
= 4310 4848
imp 6943 89
all 6944
imp 6945 89
imp 6946 89
all 6947
imp 6948 89
imp 6942 6949
all 6950
imp 4247 4238
all 6952
all 6953
spec 791 17 1502
spec 6954 1 6955
spec 6951 0 6956
spec 6933 5 6957
+ 4088 767
= 6959 873
imp 6960 89
all 6961
imp 6962 89
imp 6963 89
all 6964
imp 6965 89
+ 5 0
= 1 4899
add0 5
law 6969
refl 6967
law 6971
subst 6968 6967 5 6970 6972
refl 8
law 6974
spec 6565 8 6576
mp 833 6976 1502
subst 6564 8 8 6975 6977
subst 6966 5 6967 6973 6978
mp 6916 6958 6979
mp 6896 6907 6980
intro 6981
mp 834 1502 6982
= 6908 805
imp 6984 89
all 6985
imp 6986 89
imp 6987 89
all 6988
imp 6989 89
+ 4088 770
= 6556 6991
imp 6992 89
all 6993
imp 6994 89
imp 6995 89
all 6996
imp 6997 89
imp 6966 6998
spec 6574 8 6575
spec 6999 5 7000
+ 132 0
+ 7002 770
= 6556 7003
imp 7004 89
all 7005
imp 7006 89
imp 7007 89
all 7008
imp 7009 89
imp 6932 6925
imp 6949 6942
all 7012
all 4248
all 7014
spec 820 17 1502
spec 7015 1 7016
spec 7013 0 7017
spec 7011 5 7018
imp 6783 6904
spec 823 17 1502
spec 7020 1 7021
mp 743 7022 1502
mp 6896 7019 7023
subst 7010 8 8 6975 7024
subst 6966 6967 5 6970 7025
mp 6990 7001 7026
intro 7027
mp 835 6983 7028
intro 7029
gen 7030
gen 7031
gen 7032
mp 841 6888 7033
intro 7034
= 794 6889
imp 7036 89
all 7037
imp 7038 89
imp 7039 89
all 7040
imp 7041 89
+ 17 5029
= 7043 755
imp 7044 89
all 7045
imp 7046 89
spec 7040 0 1502
+ 0 70
= 4962 7049
spec 7045 1 1502
= 7043 1
= 153 1
+ 0 153
= 1 7054
= 7054 1
+ 0 5147
spec 3 5147 1502
= 7054 2
refl 7049
law 7060
subst 7059 70 5147 5154 7061
subst 7056 7057 5147 7058 7062
subst 7055 7049 5147 7063 7061
subst 7053 5147 7049 7064 5154
= 1 153
refl 70
law 7067
subst 7066 70 5 1502 7068
subst 962 70 7049 7065 7069
= 7043 25
refl 4962
law 7072
subst 7071 4961 0 5035 7073
subst 7052 6967 5 6970 7074
subst 7052 5 7049 7070 7075
mp 7050 7051 7076
intro 7077
mp 7047 7048 7078
intro 7079
mp 7042 1502 7080
intro 7081
gen 7082
mp 724 1502 7083
intro 7084
dne 7085
intro 7086
gen 7087
gen 7088
mp 824 7035 7089
intro 7090
+ 4465 1086
+ 4318 1088
= 7092 7093
imp 7094 89
all 7095
imp 7096 89
imp 7097 89
all 7098
imp 7099 89
+ 132 517
+ 7101 1547
+ 6703 1549
= 7102 7103
imp 7104 89
all 7105
imp 7106 89
imp 7107 89
all 7108
imp 7109 89
= 4488 7093
imp 7111 89
all 7112
imp 7113 89
spec 7108 5 1502
spec 7112 1 1502
= 4488 1
+ 17 779
+ 117 4306
= 7119 1
+ 17 780
+ 117 4310
= 7122 1
= 1 4359
= 4359 1
subst 7125 4317 4314 4358 4367
subst 7124 771 4314 7126 4366
= 7122 118
refl 7121
law 7129
subst 7128 780 4322 4407 7130
subst 7123 4323 4314 4334 7131
subst 7123 4314 771 7127 7132
= 7119 118
refl 7118
law 7135
subst 7134 779 780 1502 7136
subst 7120 7121 771 7133 7137
= 1 7119
subst 7134 779 4421 4460 7136
subst 7120 4468 4419 4473 7140
subst 7139 7118 4419 7141 7136
subst 7117 4464 4419 4487 4492
subst 7117 4419 7118 7142 7143
subst 7117 7118 771 7138 7144
mp 772 7116 7145
intro 7146
mp 7114 7115 7147
intro 7148
mp 7110 1502 7149
intro 7150
gen 7151
mp 783 1502 7152
intro 7153
dne 7154
mp 7100 1502 7155
intro 7156
gen 7157
mp 786 1502 7158
intro 7159
dne 7160
intro 7161
gen 7162
gen 7163
gen 7164
gen 7165
mp 821 7091 7166
intro 7167
= 872 6557
imp 7169 89
all 7170
imp 7171 89
imp 7172 89
all 7173
imp 7174 89
= 4310 4550
imp 7176 89
all 7177
imp 7178 89
imp 7179 89
all 7180
imp 7181 89
spec 7180 1 1502
= 796 794
spec 7170 5 1502
+ 132 5083
= 1 7186
refl 794
law 7188
subst 7187 794 796 1502 7189
mp 7184 7185 7190
intro 7191
mp 7172 7183 7192
intro 7193
mp 7182 1502 7194
intro 7195
gen 7196
mp 799 1502 7197
intro 7198
dne 7199
mp 7175 1502 7200
intro 7201
gen 7202
mp 802 1502 7203
intro 7204
dne 7205
intro 7206
gen 7207
gen 7208
gen 7209
mp 816 7168 7210
intro 7211
= 4306 1089
imp 7213 89
all 7214
imp 7215 89
spec 1555 5 1502
spec 7214 1 1502
= 7118 7121
+ 1 4306
+ 1 4310
= 7220 7221
= 4306 4310
imp 7222 7223
+ 1 6066
= 7225 13
= 6066 5
imp 7226 7227
all 7228
spec 46 779 1502
spec 7229 780 7230
spec 7224 17 7231
= 1 7122
subst 7233 7121 4314 7132 7130
subst 7125 4314 7121 7234 7126
subst 7117 771 7121 7235 1502
= 1 4488
subst 7237 768 4419 7143 4491
subst 7120 4419 768 7238 7141
subst 7120 768 7121 7236 7239
mp 7219 7232 7240
mp 781 7218 7241
intro 7242
mp 7216 7217 7243
intro 7244
mp 1557 1502 7245
intro 7246
gen 7247
mp 774 1502 7248
intro 7249
dne 7250
mp 1096 1502 7251
intro 7252
gen 7253
mp 777 1502 7254
intro 7255
dne 7256
intro 7257
gen 7258
gen 7259
gen 7260
gen 7261
mp 792 7212 7262
intro 7263
= 795 117
imp 7265 89
all 7266
imp 7267 89
+ 117 151
= 795 7269
imp 7270 89
all 7271
imp 7272 89
= 795 151
imp 7274 89
all 7275
imp 7276 89
= 770 4350
imp 7278 89
all 7279
imp 7280 89
= 770 132
imp 7282 89
all 7283
imp 7284 89
imp 7281 7285
imp 6787 7286
= 1088 18
imp 7288 89
all 7289
imp 7290 89
= 1088 17
imp 7292 89
all 7293
imp 7294 89
imp 7291 7295
imp 6828 7296
all 7297
spec 752 117 1502
spec 7298 17 7299
spec 7287 153 7300
= 153 153
spec 7275 5 1502
refl 153
law 7304
mp 7302 7303 7305
intro 7306
mp 7277 7301 7307
= 243 754
spec 7271 1 1502
= 793 1
= 1 7269
refl 754
law 7313
subst 7312 754 755 1502 7314
+ 0 793
= 1 7316
= 7316 1
+ 0 5151
spec 3 5151 1502
= 7316 2
* 1 132
= 795 7322
spec 66 117 1502
spec 7323 1 7324
refl 755
law 7326
subst 7321 243 5151 7325 7327
subst 7318 7319 5151 7320 7328
subst 7317 755 5151 7329 7327
subst 7311 5151 755 7330 7325
subst 7311 755 754 7315 7331
mp 7309 7310 7332
intro 7333
mp 7273 7308 7334
mp 7268 1502 7335
intro 7336
gen 7337
mp 758 1502 7338
intro 7339
dne 7340
mp 247 1502 7341
intro 7342
gen 7343
mp 761 1502 7344
intro 7345
dne 7346
intro 7347
gen 7348
gen 7349
mp 765 7264 7350
intro 7351
= 243 6586
imp 7353 89
all 7354
imp 7355 89
= 795 17
imp 7357 89
all 7358
imp 7359 89
= 795 18
imp 7361 89
all 7362
imp 7363 89
imp 7364 6783
imp 7360 7365
= 770 17
imp 7367 89
all 7368
imp 7369 89
= 770 18
imp 7371 89
all 7372
imp 7373 89
imp 7374 6787
imp 7370 7375
all 7376
spec 747 17 1502
spec 7377 1 7378
spec 7366 5 7379
mp 743 7380 1502
spec 5160 1 5161
subst 6783 8 13 7382 1502
mp 7356 7381 7383
intro 7384
intro 7385
gen 7386
gen 7387
gen 7388
mp 753 7352 7389
intro 7390
= 795 825
imp 7392 89
all 7393
= 770 117
imp 7395 89
all 7396
imp 7397 89
+ 4088 1
= 7399 132
imp 7400 89
all 7401
imp 7402 89
spec 92 132 1502
subst 6828 0 17 5902 7404
intro 7405
= 118 0
imp 7407 89
all 7408
imp 7409 89
spec 734 17 1502
+ 0 132
= 4347 7412
imp 7413 89
all 7414
imp 7415 89
+ 0 5
= 4351 7417
imp 7418 89
all 7419
imp 7420 89
= 133 0
imp 7422 89
all 7423
imp 7424 89
imp 7421 7425
+ 480 1
= 7427 18
imp 7428 89
all 7429
imp 7430 89
= 4431 17
imp 7432 89
all 7433
imp 7434 89
imp 7431 7435
all 7436
spec 171 17 1502
spec 7437 0 7438
spec 7426 117 7439
= 7399 7412
imp 7441 89
all 7442
imp 7443 89
= 4347 4088
imp 7445 89
all 7446
imp 7447 89
= 6704 4106
imp 7449 89
all 7450
imp 7451 89
+ 4106 1
= 7453 5
imp 7454 89
all 7455
imp 7456 89
imp 7457 6716
imp 7452 7458
+ 0 117
spec 6731 825 6732
spec 7459 7460 7461
= 769 825
= 4318 1
imp 7464 6716
spec 115 769 1502
spec 7465 825 7466
= 1 4088
refl 825
law 7469
subst 7468 825 769 4370 7470
mp 7463 7467 7471
mp 7448 7462 7472
= 133 7412
imp 7474 89
all 7475
imp 7476 89
= 7453 369
imp 7478 89
all 7479
imp 7480 89
imp 6742 7457
imp 7481 7482
+ 517 369
+ 7484 1
= 7485 17
imp 7486 89
all 7487
imp 7488 89
= 7485 5
imp 7490 89
all 7491
imp 7492 89
imp 113 7493
imp 7489 7494
all 7495
spec 130 825 1502
spec 7496 117 7497
spec 7483 7460 7498
mp 7403 7499 1502
= 117 7460
imp 4770 6742
spec 115 117 1502
spec 7502 7460 7503
= 1 7412
spec 3 117 1502
refl 7460
law 7507
subst 7505 7460 117 7506 7508
mp 7501 7504 7509
mp 7477 7500 7510
mp 7444 7473 7511
mp 7416 7440 7512
mp 7410 7411 7513
mp 908 7406 7514
intro 7515
= 5322 132
imp 7517 89
all 7518
imp 7519 89
= 7399 767
imp 7521 89
all 7522
imp 7523 89
= 7453 4296
imp 7525 89
all 7526
imp 7527 89
+ 4296 1
= 7529 5
imp 7530 89
all 7531
imp 7532 89
imp 7533 7457
imp 7528 7534
spec 7496 795 7497
spec 7535 117 7536
= 825 795
= 4088 1
imp 7539 7457
spec 115 825 1502
spec 7540 795 7541
= 1 767
refl 795
law 7544
subst 7543 795 825 1502 7545
mp 7538 7542 7546
mp 7524 7537 7547
= 5084 132
imp 7549 89
all 7550
imp 7551 89
= 5322 5083
imp 7553 89
all 7554
imp 7555 89
* 517 117
= 7529 7557
imp 7558 89
all 7559
imp 7560 89
+ 7557 1
= 7562 5
imp 7563 89
all 7564
imp 7565 89
imp 7566 7533
imp 7561 7567
+ 6065 1
= 7569 17
imp 7570 89
all 7571
imp 7572 89
= 7569 5
imp 7574 89
all 7575
imp 7576 89
imp 113 7577
imp 7573 7578
all 7579
spec 130 795 1502
spec 7580 793 7581
spec 7568 117 7582
= 5559 517
imp 7584 89
all 7585
imp 7586 89
= 7529 1086
imp 7588 89
all 7589
imp 7590 89
imp 113 7591
imp 7587 7592
= 3866 524
imp 7594 89
all 7595
imp 7596 89
+ 6073 1
= 7598 1547
imp 7599 89
all 7600
imp 7601 89
imp 113 7602
imp 7597 7603
all 7604
= 3875 117
imp 7606 89
all 7607
imp 7608 89
+ 6070 1
= 7610 153
imp 7611 89
all 7612
imp 7613 89
imp 113 7614
imp 7609 7615
all 7616
all 7617
spec 162 132 1502
spec 7618 132 7619
spec 7605 1 7620
spec 7593 5 7621
spec 97 132 1502
mp 6752 7622 7623
imp 277 269
spec 211 5 1502
spec 7625 1 7626
mp 205 7627 1502
mp 209 7624 7628
mp 7556 7583 7629
= 793 117
= 5083 1
imp 7632 7566
spec 115 793 1502
spec 7633 117 7634
mp 7631 7635 1502
mp 7552 7630 7636
mp 7520 7548 7637
mp 7403 7516 7638
mp 7398 1502 7639
intro 7640
= 1088 132
imp 7642 89
all 7643
imp 7644 89
spec 7643 1 1502
= 6557 4088
= 4368 4340
= 1086 132
imp 7648 7649
+ 1 6073
= 7651 13
= 6073 5
imp 7652 7653
all 7654
spec 46 770 1502
spec 7655 117 7656
spec 7650 132 7657
= 1087 1
+ 5083 770
+ 7557 1086
= 7661 1
* 369 25
* 517 140
= 7664 1
= 7664 1088
refl 7663
law 7667
subst 7666 25 5 1502 7668
subst 7665 767 4088 1502 7669
= 1 7664
* 517 118
+ 7557 1088
= 7672 7673
* 524 8
+ 1547 1549
= 7675 7676
all 7677
spec 74 369 1502
spec 7678 17 7679
spec 7674 1 7680
subst 7671 7663 7660 7681 7668
subst 7662 7663 4088 7670 7682
= 1087 4368
= 1 7557
refl 5083
law 7686
subst 7685 5083 132 1502 7687
refl 6557
law 7689
subst 7684 132 5083 7688 7690
subst 7659 7660 4088 7683 7691
mp 7647 7658 7692
mp 7395 7646 7693
intro 7694
mp 7645 1502 7695
intro 7696
gen 7697
mp 112 1502 7698
intro 7699
dne 7700
mp 7398 1502 7701
intro 7702
mp 205 7641 7703
intro 7704
dne 7705
mp 7398 1502 7706
intro 7707
gen 7708
mp 7394 1502 7709
intro 7710
dne 7711
mp 7360 1502 7712
intro 7713
gen 7714
mp 246 1502 7715
intro 7716
dne 7717
intro 7718
intro 7719
gen 7720
gen 7721
gen 7722
mp 748 7391 7723
intro 7724
spec 219 1 1502
spec 218 0 7726
mp 733 7727 1502
mp 102 7728 5794
intro 7729
gen 7730
mp 735 7725 7731
intro 7732
= 4984 17
imp 7734 89
all 7735
imp 7736 89
= 118 153
imp 7738 89
all 7739
imp 7740 89
= 133 151
imp 7742 89
all 7743
imp 7744 89
= 152 5
imp 7746 89
all 7747
imp 7748 89
imp 7749 640
imp 7745 7750
imp 113 6742
imp 7435 7752
all 7753
spec 130 17 1502
spec 7754 70 7755
spec 7751 5 7756
= 133 793
imp 7758 89
all 7759
imp 7760 89
imp 234 7761
spec 264 17 1502
spec 7762 1 7763
mp 234 7764 5799
mp 7741 7757 7765
imp 7053 7749
spec 115 70 1502
spec 7767 5 7768
mp 722 7769 1502
mp 7737 7766 7770
intro 7771
= 153 243
subst 7773 1 0 1502 7068
subst 7053 4961 0 5035 7774
subst 962 70 0 7775 7069
mp 909 1502 7776
intro 7777
mp 197 7772 7778
mp 122 1502 7779
intro 7780
gen 7781
mp 724 1502 7782
intro 7783
dne 7784
intro 7785
intro 7786
gen 7787
gen 7788
mp 729 7733 7789
intro 7790
imp 368 273
imp 234 7792
all 7793
= 6753 5
imp 7795 89
all 7796
imp 7797 89
imp 7798 89
imp 7794 7799
imp 7800 89
imp 7801 89
imp 234 7802
imp 7803 89
imp 7804 89
all 7805
+ 517 117
+ 7807 1
= 7808 5
imp 7809 89
all 7810
imp 7811 89
imp 7812 89
imp 276 7813
imp 7814 89
imp 7815 89
imp 234 7816
imp 7817 89
imp 7818 89
all 7819
imp 7820 89
spec 286 118 1502
spec 7821 5 7822
* 568 5
s 7824
= 567 7825
imp 7826 89
all 7827
imp 7828 89
* 1 7825
+ 7830 132
= 17 7831
imp 7832 89
all 7833
imp 7834 89
imp 7835 89
imp 7829 7836
imp 7837 89
* 173 695
s 7839
= 7 7840
imp 7841 89
all 7842
imp 7843 89
* 1 7840
+ 7845 5
= 1236 7846
imp 7847 89
all 7848
imp 7849 89
imp 7850 89
imp 7844 7851
imp 7852 89
imp 7853 330
imp 1575 7854
all 7855
all 7856
imp 7857 89
imp 7838 7858
imp 7859 89
imp 7860 89
all 7861
imp 7862 89
imp 7863 89
all 7864
imp 7865 89
imp 704 655
imp 688 7867
all 7868
all 7869
imp 7870 89
all 7871
imp 2641 273
imp 234 7873
all 7874
imp 7853 655
imp 1575 7876
all 7877
all 7878
imp 7879 89
all 7880
imp 7881 89
imp 5563 7882
imp 7875 7883
imp 234 7884
= 3866 5
imp 7886 89
all 7887
imp 7888 89
* 173 1236
s 7890
= 7 7891
imp 7892 89
all 7893
imp 7894 89
* 1 7891
+ 7896 5
= 1213 7897
imp 7898 89
all 7899
imp 7900 89
imp 7901 89
imp 7895 7902
imp 7903 89
imp 7904 655
imp 516 7905
all 7906
all 7907
imp 7908 89
all 7909
imp 7910 89
imp 7889 7911
imp 276 7912
imp 234 7913
all 7914
= 1220 526
imp 7916 89
all 7917
imp 7918 89
imp 7919 89
imp 523 7920
imp 7921 89
imp 7922 655
imp 516 7923
all 7924
all 7925
imp 7926 89
all 7927
imp 7928 89
imp 3888 7929
imp 276 7930
imp 234 7931
all 7932
all 7933
spec 668 132 1502
spec 7934 117 7935
spec 7915 17 7936
spec 7885 1 7937
mp 234 7938 1502
mp 7794 7939 1502
= 4431 3189
imp 7941 89
all 7942
imp 7943 89
= 5559 7807
imp 7945 89
all 7946
imp 7947 89
imp 7812 5563
imp 7948 7949
= 3866 17
imp 7951 89
all 7952
imp 7953 89
imp 113 7889
imp 7954 7955
all 7956
spec 130 132 1502
spec 7957 4350 7958
spec 7950 1 7959
= 4350 4350
spec 7942 5 1502
refl 4350
law 7963
mp 7961 7962 7964
intro 7965
mp 7944 7960 7966
mp 7798 7967 1502
mp 6742 7940 7968
* 1353 5
s 7970
= 1776 7971
imp 7972 89
all 7973
imp 7974 89
* 1 7971
+ 7976 369
= 17 7977
imp 7978 89
all 7979
imp 7980 89
imp 7981 89
imp 7975 7982
imp 7983 89
imp 7904 330
imp 1629 7985
all 7986
all 7987
imp 7988 89
imp 7984 7989
imp 7990 89
imp 7991 89
all 7992
imp 7993 89
imp 7994 89
all 7995
imp 7996 89
* 568 117
s 7998
= 567 7999
imp 8000 89
all 8001
imp 8002 89
* 1 7999
+ 8004 132
= 5 8005
imp 8006 89
all 8007
imp 8008 89
imp 8009 89
imp 8003 8010
imp 8011 89
= 7 386
imp 8013 89
all 8014
imp 8015 89
* 1 386
+ 8017 5
= 132 8018
imp 8019 89
all 8020
imp 8021 89
imp 8022 89
imp 8016 8023
imp 8024 89
= 117 8018
imp 8026 89
all 8027
imp 8028 89
imp 8029 89
imp 8016 8030
imp 8031 89
imp 8025 8032
imp 1575 8033
all 8034
all 8035
imp 8036 89
imp 8012 8037
imp 8038 89
imp 8039 89
all 8040
imp 2641 421
imp 234 8042
all 8043
imp 5567 502
imp 234 8045
all 8046
* 1353 132
s 8048
= 174 8049
imp 8050 89
all 8051
imp 8052 89
* 1 8049
+ 8054 17
= 5 8055
imp 8056 89
all 8057
imp 8058 89
imp 8059 89
imp 8053 8060
imp 8061 89
= 369 526
imp 8063 89
all 8064
imp 8065 89
imp 8066 89
imp 523 8067
imp 8068 89
imp 8069 540
imp 1629 8070
all 8071
all 8072
imp 8073 89
imp 8062 8074
imp 8075 89
imp 8076 89
all 8077
imp 8078 89
imp 269 8079
imp 8047 8080
imp 498 8081
imp 269 373
imp 234 8083
all 8084
= 174 389
imp 8086 89
all 8087
imp 8088 89
* 1 389
+ 8090 17
= 5 8091
imp 8092 89
all 8093
imp 8094 89
imp 8095 89
imp 8089 8096
imp 8097 89
= 517 697
imp 8099 89
all 8100
imp 8101 89
imp 8102 89
imp 694 8103
imp 8104 89
= 117 697
imp 8106 89
all 8107
imp 8108 89
imp 8109 89
imp 694 8110
imp 8111 89
imp 8105 8112
imp 516 8113
all 8114
all 8115
imp 8116 89
imp 8098 8117
imp 8118 89
imp 8119 89
all 8120
imp 8121 89
imp 368 8122
imp 8085 8123
imp 364 8124
all 8125
spec 556 1 1502
spec 555 5 8127
spec 8126 117 8128
spec 8082 17 8129
mp 230 8130 1502
mp 8044 8131 1502
= 7808 17
imp 8133 89
all 8134
imp 8135 89
= 118 7807
imp 8137 89
all 8138
imp 8139 89
+ 524 132
= 133 8141
imp 8142 89
all 8143
imp 8144 89
+ 8141 1
= 8146 5
imp 8147 89
all 8148
imp 8149 89
imp 8150 640
imp 8145 8151
spec 7754 3189 7755
spec 8152 5 8153
= 4257 3189
spec 8138 369 1502
spec 6158 369 6159
mp 8155 8156 8157
intro 8158
mp 8140 8154 8159
mp 8136 8160 1502
mp 122 8132 8161
* 1777 5
s 8163
= 3154 8164
imp 8165 89
all 8166
imp 8167 89
* 1 8164
+ 8169 517
= 17 8170
imp 8171 89
all 8172
imp 8173 89
imp 8174 89
imp 8168 8175
imp 8176 89
* 173 1213
s 8178
= 7 8179
imp 8180 89
all 8181
imp 8182 89
* 1 8179
+ 8184 5
= 1220 8185
imp 8186 89
all 8187
imp 8188 89
imp 8189 89
imp 8183 8190
imp 8191 89
imp 8192 330
imp 1683 8193
all 8194
all 8195
imp 8196 89
imp 8177 8197
imp 8198 89
imp 8199 89
all 8200
imp 8201 89
imp 8202 89
all 8203
imp 8204 89
spec 8203 1 1502
imp 7853 8032
imp 1575 8207
all 8208
all 8209
imp 8210 89
imp 8012 8211
imp 8212 89
spec 7992 17 1502
mp 8012 1502 1502
* 288 517
s 8216
= 7 8217
imp 8218 89
all 8219
imp 8220 89
* 1 8217
+ 8222 5
= 369 8223
imp 8224 89
all 8225
imp 8226 89
imp 8227 89
imp 8221 8228
imp 8229 89
= 132 8223
imp 8231 89
all 8232
imp 8233 89
imp 8234 89
imp 8221 8235
imp 8236 89
imp 8230 8237
imp 5357 8238
= 369 697
imp 8240 89
all 8241
imp 8242 89
imp 8243 89
imp 694 8244
imp 8245 89
imp 8105 8246
imp 1683 8247
all 8248
spec 8249 5 1502
spec 8239 1 8250
mp 1575 8251 1502
* 288 1236
s 8253
= 7 8254
imp 8255 89
all 8256
imp 8257 89
* 1 8254
+ 8259 5
= 1213 8260
imp 8261 89
all 8262
imp 8263 89
imp 8264 89
imp 8258 8265
imp 8266 89
imp 8267 8230
imp 5357 8268
imp 8192 8105
imp 1683 8270
all 8271
spec 8272 5 1502
spec 8269 1 8273
mp 1575 8274 1502
mp 7853 8275 1502
mp 8025 8252 8276
intro 8277
intro 8278
gen 8279
gen 8280
mp 8210 8215 8281
intro 8282
mp 8213 8214 8283
intro 8284
mp 7994 8206 8285
intro 8286
intro 8287
mp 8036 1502 1502
intro 8289
intro 8290
mp 8038 1502 8291
intro 8292
dne 8293
mp 8036 8288 8294
intro 8295
intro 8215
intro 8297
mp 8038 1502 8298
intro 8299
dne 8300
mp 8012 8296 8301
intro 8302
mp 8039 8303 1502
mp 8205 1502 8304
intro 8305
gen 8306
mp 8041 8162 8307
intro 8308
dne 8309
mp 7997 1502 8310
intro 8311
gen 8312
mp 7872 7969 8313
intro 8314
dne 8315
intro 8316
mp 7798 1502 1502
intro 8318
intro 8319
mp 7800 1502 8320
intro 8321
dne 8322
mp 7798 8317 8323
intro 8324
mp 7794 1502 1502
intro 8326
intro 8327
mp 7800 1502 8328
intro 8329
dne 8330
mp 7794 8325 8331
intro 8332
mp 7801 1502 1502
intro 8334
intro 8335
mp 7803 1502 8336
intro 8337
dne 8338
mp 7801 8333 8339
intro 8340
mp 234 1502 1502
intro 8342
intro 8343
mp 7803 1502 8344
intro 8345
dne 8346
mp 234 8341 8347
intro 8348
mp 7804 8349 1502
mp 7866 1502 8350
intro 8351
gen 8352
mp 7806 7823 8353
intro 8354
dne 8355
gen 8356
gen 8357
gen 8358
gen 8359
mp 721 7791 8360
intro 8361
imp 704 8032
imp 5287 8363
all 8364
all 8365
imp 8366 89
all 8367
imp 8368 89
imp 269 8369
all 8370
= 25 17
imp 8372 89
all 8373
imp 8374 89
spec 8370 5 1502
spec 97 5 1502
mp 8375 8376 8377
intro 8378
= 174 566
imp 8380 89
all 8381
imp 8382 89
imp 8383 8363
all 8384
all 8385
imp 8386 89
all 8387
imp 8388 89
imp 428 8389
imp 8370 8390
all 8391
= 2 17
imp 8393 89
all 8394
imp 8395 89
= 174 0
imp 8397 89
all 8398
imp 8399 89
imp 8400 656
all 8401
all 8402
imp 8403 89
all 8404
imp 8405 89
imp 8396 8406
ind 8370
= 517 8018
imp 8409 89
all 8410
imp 8411 89
imp 8412 89
imp 8016 8413
imp 8414 89
= 0 323
imp 8416 89
all 8417
imp 8418 89
imp 8419 89
imp 312 8420
imp 8421 89
imp 8415 8422
imp 8400 8423
all 8424
all 8425
spec 8404 0 1502
= 670 0
imp 8428 89
all 8429
imp 8430 89
imp 102 5728
imp 8431 8432
spec 6533 0 6534
spec 8433 5 8434
mp 8400 8435 1502
spec 102 5 1502
mp 8396 8436 8437
mp 6617 6618 8438
intro 8439
dne 8440
intro 8441
intro 8442
gen 8443
gen 8444
mp 8426 8427 8445
intro 8446
intro 8447
mp 8407 8408 8448
mp 269 1502 1502
= 174 568
imp 8451 89
all 8452
imp 8453 89
imp 7853 540
imp 8454 8455
all 8456
all 8457
imp 8458 89
all 8459
imp 8460 89
= 524 8223
imp 8462 89
all 8463
imp 8464 89
imp 8465 89
imp 8221 8466
imp 8467 89
imp 8468 89
all 8469
imp 704 89
all 8471
imp 8472 89
= 1236 323
imp 8474 89
all 8475
imp 8476 89
imp 8477 89
imp 312 8478
imp 8479 89
imp 8480 89
all 8481
imp 8482 89
all 8483
spec 340 369 1502
spec 8484 132 8485
spec 8473 5 8486
= 174 1353
imp 8488 89
all 8489
imp 8490 89
imp 7904 8112
imp 8491 8492
all 8493
all 8494
imp 8495 89
all 8496
imp 8497 89
= 174 1195
imp 8499 89
all 8500
imp 8501 89
+ 1200 17
= 5 8503
imp 8504 89
all 8505
imp 8506 89
imp 8507 89
imp 8502 8508
imp 8509 89
imp 8246 8112
imp 688 8511
all 8512
all 8513
imp 8514 89
imp 8510 8515
imp 8516 89
imp 8517 89
all 8518
= 59 517
imp 8520 89
all 8521
imp 8522 89
imp 2641 8523
imp 234 8524
all 8525
= 174 2672
imp 8527 89
all 8528
imp 8529 89
+ 2677 17
= 5 8531
imp 8532 89
all 8533
imp 8534 89
imp 8535 89
imp 8530 8536
imp 8537 89
= 517 7846
imp 8539 89
all 8540
imp 8541 89
imp 8542 89
imp 7844 8543
imp 8544 89
= 117 7846
imp 8546 89
all 8547
imp 8548 89
imp 8549 89
imp 7844 8550
imp 8551 89
imp 8545 8552
imp 1575 8553
all 8554
all 8555
imp 8556 89
imp 8538 8557
imp 8558 89
imp 8559 89
all 8560
imp 8561 89
imp 2641 8562
imp 8526 8563
imp 1060 8564
= 59 524
imp 8566 89
all 8567
imp 8568 89
imp 269 8569
imp 234 8570
all 8571
* 288 524
s 8573
= 174 8574
imp 8575 89
all 8576
imp 8577 89
* 1 8574
+ 8579 17
= 5 8580
imp 8581 89
all 8582
imp 8583 89
imp 8584 89
imp 8578 8585
imp 8586 89
= 524 7897
imp 8588 89
all 8589
imp 8590 89
imp 8591 89
imp 7895 8592
imp 8593 89
= 117 7897
imp 8595 89
all 8596
imp 8597 89
imp 8598 89
imp 7895 8599
imp 8600 89
imp 8594 8601
imp 516 8602
all 8603
all 8604
imp 8605 89
imp 8587 8606
imp 8607 89
imp 8608 89
all 8609
imp 8610 89
imp 5567 8611
imp 8572 8612
imp 1513 8613
all 8614
= 695 526
imp 8616 89
all 8617
imp 8618 89
imp 8619 89
imp 523 8620
imp 8621 89
imp 8622 540
imp 516 8623
all 8624
all 8625
imp 8626 89
imp 512 8627
imp 8628 89
imp 8629 89
all 8630
imp 8631 89
imp 269 8632
imp 505 8633
imp 498 8634
all 8635
all 8636
spec 556 5 1502
spec 8637 117 8638
spec 8615 17 8639
spec 8565 1 8640
mp 364 8641 1502
= 8 524
imp 8643 89
all 8644
imp 8645 89
imp 8646 8523
imp 234 8647
spec 8648 1 1502
mp 234 8649 1502
= 133 517
imp 8651 89
all 8652
imp 8653 89
= 25 369
imp 8655 89
all 8656
imp 8657 89
imp 6742 113
imp 8658 8659
spec 130 1 1502
spec 129 117 8661
spec 8660 369 8662
mp 368 8663 1502
mp 8654 8664 1502
mp 5567 8650 8665
intro 8666
intro 8667
gen 8668
mp 376 8642 8669
= 3866 132
imp 8671 89
all 8672
imp 8673 89
= 25 695
imp 8675 89
all 8676
imp 8677 89
imp 3888 113
imp 8678 8679
spec 129 517 8661
spec 8680 117 8681
= 7 1180
imp 8683 89
all 8684
imp 8685 89
+ 1185 5
= 695 8687
imp 8688 89
all 8689
imp 8690 89
imp 8691 89
imp 8686 8692
imp 8693 89
= 8 695
imp 8695 89
all 8696
imp 8697 89
imp 8694 8698
= 8 1236
imp 8700 89
all 8701
imp 8702 89
imp 7853 8703
all 8704
= 1213 323
imp 8706 89
all 8707
imp 8708 89
imp 8709 89
imp 312 8710
imp 8711 89
= 8 1213
imp 8713 89
all 8714
imp 8715 89
imp 8712 8716
all 8717
all 8718
spec 561 517 1502
spec 8719 369 8720
spec 8705 17 8721
spec 8699 1 8722
mp 8468 8723 1502
mp 8646 8682 8724
mp 8674 8725 1502
mp 368 8670 8726
= 174 1777
imp 8728 89
all 8729
imp 8730 89
imp 8192 8552
imp 8731 8732
all 8733
all 8734
imp 8735 89
all 8736
imp 8737 89
spec 8736 1 1502
imp 1566 89
= 517 1238
imp 8741 89
all 8742
imp 8743 89
imp 8744 89
imp 1235 8745
imp 8746 89
= 132 1238
imp 8748 89
all 8749
imp 8750 89
imp 8751 89
imp 1235 8752
imp 8753 89
imp 8747 8754
imp 1212 8755
= 369 7897
imp 8757 89
all 8758
imp 8759 89
imp 8760 89
imp 7895 8761
imp 8762 89
imp 8594 8763
imp 1629 8764
all 8765
spec 8766 5 1502
spec 8756 1 8767
mp 688 8768 1502
imp 1414 8747
imp 1212 8770
imp 3067 8594
imp 1629 8772
all 8773
spec 8774 5 1502
spec 8771 1 8775
mp 688 8776 1502
mp 7904 8777 1502
mp 8246 8769 8778
intro 8779
= 25 517
imp 8781 89
all 8782
imp 8783 89
imp 963 5728
imp 126 8785
spec 215 5 1502
spec 8786 369 8787
= 670 6
imp 8789 89
all 8790
imp 8791 89
imp 8792 126
spec 257 5 1502
spec 8793 369 8794
mp 8491 8795 1502
mp 8784 8788 8796
mp 8740 8797 1502
mp 688 8780 8798
mp 8112 1502 8799
intro 8800
* 6 695
s 8802
= 174 8803
imp 8804 89
all 8805
imp 8806 89
* 1 8803
+ 8808 17
= 132 8809
imp 8810 89
all 8811
imp 8812 89
imp 8813 89
imp 8807 8814
imp 8815 89
subst 1001 5 369 1502 2892
= 7 1355
imp 8818 89
all 8819
imp 8820 89
+ 1360 5
= 1213 8822
imp 8823 89
all 8824
imp 8825 89
imp 8826 89
imp 8821 8827
imp 8828 89
= 132 1800
imp 8830 89
all 8831
imp 8832 89
imp 8833 89
imp 1798 8834
imp 8835 89
= 7 1779
imp 8837 89
all 8838
imp 8839 89
+ 1784 5
= 1220 8841
imp 8842 89
all 8843
imp 8844 89
imp 8845 89
imp 8840 8846
imp 8847 89
imp 8848 4770
imp 1792 8849
= 7 1944
imp 8851 89
all 8852
imp 8853 89
+ 1949 5
= 1273 8855
imp 8856 89
all 8857
imp 8858 89
imp 8859 89
imp 8854 8860
imp 8861 89
imp 8862 109
imp 1957 8863
all 8864
spec 2864 369 2885
spec 8865 117 8866
spec 8850 1 8867
mp 1368 8868 1502
mp 8829 8869 1502
subst 8836 117 1 8870 1502
intro 8871
* 6 1213
s 8873
= 174 8874
imp 8875 89
all 8876
imp 8877 89
* 1 8874
+ 8879 17
= 1220 8880
imp 8881 89
all 8882
imp 8883 89
imp 8884 89
imp 8878 8885
imp 8886 89
refl 369
law 8888
subst 5122 369 5 8817 8889
subst 8887 5 369 8890 1502
mp 8829 8872 8891
subst 8816 369 5 8817 8892
mp 8112 1502 8893
intro 8894
mp 8740 8801 8895
intro 8896
dne 8897
intro 8898
intro 8899
gen 8900
gen 8901
mp 8495 8739 8902
intro 8903
intro 8904
mp 8514 1502 1502
intro 8906
intro 8907
mp 8516 1502 8908
intro 8909
dne 8910
mp 8514 8905 8911
intro 8912
mp 8510 1502 1502
intro 8914
intro 8915
mp 8516 1502 8916
intro 8917
dne 8918
mp 8510 8913 8919
intro 8920
mp 8517 8921 1502
mp 8738 1502 8922
intro 8923
gen 8924
mp 8519 8727 8925
intro 8926
dne 8927
mp 8498 1502 8928
intro 8929
gen 8930
mp 8470 8487 8931
intro 8932
dne 8933
mp 8461 1502 8934
intro 8935
gen 8936
mp 8368 8450 8937
intro 8938
dne 8939
intro 8940
imp 191 113
imp 6671 8942
spec 129 198 8661
spec 8943 17 8944
spec 107 1 1502
mp 107 8945 8946
mp 428 8947 1502
mp 269 8941 8948
intro 8949
intro 8950
gen 8951
mp 8392 8449 8952
mp 8371 8379 8953
intro 8954
intro 8955
intro 8956
gen 8957
gen 8958
gen 8959
gen 8960
mp 669 8362 8961
intro 8962
+ 475 5
= 8964 369
imp 8965 89
all 8966
imp 8967 89
imp 8968 89
imp 621 8969
imp 8970 89
+ 475 17
= 8972 369
imp 8973 89
all 8974
imp 8975 89
imp 8976 89
imp 465 8977
imp 8978 89
= 670 1195
imp 8980 89
all 8981
imp 8982 89
* 1195 1
+ 8984 117
= 8985 517
imp 8986 89
all 8987
imp 8988 89
imp 8989 89
imp 8983 8990
imp 8991 89
+ 8984 5
= 8993 517
imp 8994 89
all 8995
imp 8996 89
imp 8997 89
imp 1199 8998
imp 8999 89
imp 9000 962
imp 8992 9001
* 2672 1
+ 9003 17
= 9004 524
imp 9005 89
all 9006
imp 9007 89
imp 9008 89
imp 8530 9009
imp 9010 89
+ 9003 5
= 9012 524
imp 9013 89
all 9014
imp 9015 89
imp 9016 89
imp 2676 9017
imp 9018 89
imp 9019 109
imp 9011 9020
all 9021
= 592 695
imp 9023 89
all 9024
imp 9025 89
imp 9026 89
imp 591 9027
imp 9028 89
= 294 695
imp 9030 89
all 9031
imp 9032 89
imp 9033 89
imp 292 9034
imp 9035 89
imp 9036 109
imp 9029 9037
all 9038
all 9039
spec 611 132 1502
spec 9040 307 9041
spec 9022 5 9042
spec 9002 1 9043
imp 1208 9000
* 519 1
+ 9046 5
= 9047 524
imp 9048 89
all 9049
imp 9050 89
imp 9051 89
imp 523 9052
imp 9053 89
imp 533 9054
all 9055
= 695 323
imp 9057 89
all 9058
imp 9059 89
imp 9060 89
imp 312 9061
imp 9062 89
= 314 695
imp 9064 89
all 9065
imp 9066 89
imp 9067 89
imp 312 9068
imp 9069 89
imp 9063 9070
all 9071
all 9072
spec 616 132 1502
spec 9073 117 9074
spec 9056 17 9075
spec 9045 5 9076
mp 474 9077 1502
mp 8979 9044 9078
spec 9045 1 9076
mp 629 9080 1502
mp 8971 9079 9081
intro 9082
intro 9083
gen 9084
gen 9085
gen 9086
gen 9087
gen 9088
mp 636 8963 9089
intro 9090
mp 312 1502 1502
intro 9092
intro 9093
mp 329 1502 9094
intro 9095
dne 9096
mp 312 1502 9097
mp 327 1502 1502
intro 9099
intro 9100
mp 329 1502 9101
intro 9102
dne 9103
spec 8974 1 1502
* 433 5
+ 9106 17
= 9107 1
subst 4601 132 323 1502 5696
= 9107 42
= 475 466
spec 66 308 1502
spec 9111 1 9112
refl 314
law 9114
subst 9110 313 322 9113 9115
subst 9108 323 132 9109 9116
mp 315 9105 9117
intro 9118
mp 8976 1502 9119
intro 9120
gen 9121
mp 326 9104 9122
intro 9123
dne 9124
mp 318 9098 9125
intro 9126
intro 9127
gen 9128
gen 9129
gen 9130
gen 9131
mp 617 9091 9132
intro 9133
imp 578 89
all 9135
+ 573 17
= 574 9137
= 4340 4400
= 132 117
imp 9139 9140
spec 5688 17 5689
spec 9141 573 9142
* 568 17
+ 9144 132
= 9145 1
= 517 1
* 568 1
+ 9148 117
+ 9144 117
= 9149 9150
= 670 568
imp 9152 89
all 9153
imp 9154 89
= 567 1353
imp 9156 89
all 9157
imp 9158 89
+ 7824 117
= 9160 517
+ 9148 132
= 9162 517
imp 9163 209
imp 9161 9164
imp 9159 9165
= 1776 1777
imp 9167 89
all 9168
imp 9169 89
+ 7970 132
= 9171 524
* 1353 1
+ 9173 369
= 9174 524
imp 9175 209
imp 9172 9176
imp 9170 9177
all 9178
= 3154 1942
imp 9180 89
all 9181
imp 9182 89
+ 8163 369
= 9184 695
* 1777 1
+ 9186 17
= 9187 695
imp 9188 209
imp 9185 9189
imp 9183 9190
all 9191
all 9192
= 567 2103
imp 9194 89
all 9195
imp 9196 89
* 1942 5
+ 9198 117
= 9199 1236
* 1942 1
+ 9201 17
= 9202 1236
imp 9203 209
imp 9200 9204
imp 9197 9205
all 9206
all 9207
all 9208
all 5619
spec 586 369 1502
spec 9210 132 9211
spec 9209 17 9212
spec 9193 117 9213
spec 9179 1 9214
spec 9166 5 9215
mp 9155 9216 1502
mp 578 9217 1502
mp 575 9218 1502
mp 113 6497 9219
= 1776 1353
imp 9221 89
all 9222
imp 9223 89
= 9145 517
= 9149 517
imp 9226 269
imp 9225 9227
imp 9224 9228
= 3154 1777
imp 9230 89
all 9231
imp 9232 89
+ 7970 369
= 9234 524
+ 9173 132
= 9236 524
imp 9237 209
imp 9235 9238
imp 9233 9239
all 9240
= 3238 1942
imp 9242 89
all 9243
imp 9244 89
+ 8163 517
= 9246 695
imp 9247 9189
imp 9245 9248
all 9249
all 9250
spec 9209 117 9212
spec 9251 17 9252
spec 9241 5 9253
spec 9229 1 9254
mp 572 9255 1502
mp 575 9256 1502
mp 578 9257 1502
mp 209 9220 9258
subst 1001 5 1 9259 2892
subst 1247 1 5 9260 2974
refl 9137
law 9262
subst 9151 5 1 9261 9263
= 1 9160
refl 577
law 9266
subst 9265 577 369 1502 9267
subst 9147 577 9137 9264 9268
subst 9146 369 9137 9269 1502
mp 9138 9143 9270
mp 4788 1502 9271
intro 9272
gen 9273
mp 9136 1502 9274
intro 9275
dne 9276
mp 37 1502 9277
intro 9278
gen 9279
mp 595 1502 9280
intro 9281
dne 9282
intro 9283
mp 603 1502 1502
intro 9285
intro 9286
mp 605 1502 9287
intro 9288
dne 9289
mp 603 9284 9290
intro 9291
mp 292 1502 1502
intro 9293
intro 9294
mp 605 1502 9295
intro 9296
dne 9297
mp 292 9292 9298
intro 9299
mp 606 9300 1502
intro 9301
mp 596 1502 1502
intro 9303
intro 9304
mp 598 1502 9305
intro 9306
dne 9307
mp 596 9302 9308
intro 9309
intro 5980
intro 9311
mp 598 1502 9312
intro 9313
dne 9314
mp 591 9310 9315
intro 9316
mp 599 9317 1502
intro 9318
intro 9319
gen 9320
gen 9321
gen 9322
gen 9323
mp 612 9134 9324
intro 9325
s 9145
+ 9327 1
= 9328 9145
imp 9329 89
all 9330
imp 9331 89
spec 186 574 1502
+ 9160 1
= 9334 9145
imp 9335 89
all 9336
imp 9337 89
= 9328 9160
imp 9339 89
all 9340
imp 9341 89
* 1353 117
+ 9343 369
s 9344
+ 9345 1
* 1353 17
+ 9347 132
= 9346 9348
imp 9349 89
all 9350
imp 9351 89
+ 9348 1
= 9353 5
imp 9354 89
all 9355
imp 9356 89
= 9346 5
imp 9358 89
all 9359
imp 9360 89
imp 9357 9361
imp 9352 9362
* 1777 132
+ 9364 517
s 9365
+ 9366 1
= 9367 17
imp 9368 89
all 9369
imp 9370 89
= 9367 5
imp 9372 89
all 9373
imp 9374 89
imp 113 9375
imp 9371 9376
all 9377
s 574
spec 130 9379 1502
spec 9378 577 9380
spec 9363 574 9381
+ 9144 568
+ 9383 1
= 9384 9160
imp 9385 89
all 9386
imp 9387 89
= 9328 9383
imp 9389 89
all 9390
imp 9391 89
+ 9343 1353
= 9346 9393
imp 9394 89
all 9395
imp 9396 89
+ 9393 1
= 9398 5
imp 9399 89
all 9400
imp 9401 89
imp 9402 9361
imp 9397 9403
+ 573 566
spec 9378 9405 9380
spec 9404 577 9406
+ 9144 566
+ 9408 1
= 9409 9383
imp 9410 89
all 9411
imp 9412 89
= 9328 9408
imp 9414 89
all 9415
imp 9416 89
+ 9343 568
= 9346 9418
imp 9419 89
all 9420
imp 9421 89
+ 9418 1
= 9423 5
imp 9424 89
all 9425
imp 9426 89
imp 9427 9361
imp 9422 9428
+ 573 288
spec 9378 9430 9380
spec 9429 9405 9431
= 9379 9430
= 9327 1
imp 9434 9361
spec 115 9379 1502
spec 9435 9430 9436
= 1 9408
addS 573 117
law 9439
refl 9430
law 9441
subst 9438 9430 9379 9440 9442
mp 9433 9437 9443
mp 9417 9432 9444
+ 9144 1
= 9446 9144
imp 9447 89
all 9448
imp 9449 89
+ 9343 1
= 9451 9343
imp 9452 89
all 9453
imp 9454 89
+ 9343 5
= 9423 9456
imp 9457 89
all 9458
imp 9459 89
imp 5756 9460
imp 9455 9461
+ 9364 1
= 9463 9364
imp 9464 89
all 9465
imp 9466 89
+ 9364 17
+ 9468 1
+ 9364 5
= 9469 9470
imp 9471 89
all 9472
imp 9473 89
imp 113 9474
imp 9467 9475
all 9476
* 1942 369
+ 9478 1
= 9479 117
imp 9480 89
all 9481
imp 9482 89
+ 9478 17
+ 9484 1
= 9485 140
imp 9486 89
all 9487
imp 9488 89
imp 113 9489
imp 9483 9490
all 9491
all 9492
spec 149 573 1502
spec 9493 573 9494
spec 9477 288 9495
spec 9462 566 9496
spec 97 573 1502
mp 9450 9497 9498
mp 572 9499 1502
mp 9413 9445 9500
mp 9392 9407 9501
+ 7824 1
= 9503 9160
imp 9504 89
all 9505
imp 9506 89
= 9384 7824
imp 9508 89
all 9509
imp 9510 89
= 9398 9347
imp 9512 89
all 9513
imp 9514 89
+ 9347 1
= 9516 5
imp 9517 89
all 9518
imp 9519 89
imp 9520 9402
imp 9515 9521
+ 9364 1777
+ 9523 1
= 9524 17
imp 9525 89
all 9526
imp 9527 89
= 9524 5
imp 9529 89
all 9530
imp 9531 89
imp 113 9532
imp 9528 9533
all 9534
spec 130 9405 1502
spec 9535 576 9536
spec 9522 577 9537
* 568 173
+ 9539 1
= 9540 7824
imp 9541 89
all 9542
imp 9543 89
= 9384 9539
imp 9545 89
all 9546
imp 9547 89
* 1353 288
= 9398 9549
imp 9550 89
all 9551
imp 9552 89
+ 9549 1
= 9554 5
imp 9555 89
all 9556
imp 9557 89
imp 9558 9402
imp 9553 9559
* 566 6
spec 9535 9561 9536
spec 9560 576 9562
= 9405 9561
= 9383 1
imp 9565 9402
spec 115 9405 1502
spec 9566 9561 9567
= 1 9539
mulS 566 5
law 9570
refl 9561
law 9572
subst 9569 9561 9405 9571 9573
mp 9564 9568 9574
mp 9548 9563 9575
= 1776 568
imp 9577 89
all 9578
imp 9579 89
= 3154 1353
imp 9581 89
all 9582
imp 9583 89
= 9554 7970
imp 9585 89
all 9586
imp 9587 89
imp 5728 9588
imp 9584 9589
= 3238 1777
imp 9591 89
all 9592
imp 9593 89
* 1777 17
+ 9595 1
= 9596 8163
imp 9597 89
all 9598
imp 9599 89
imp 113 9600
imp 9594 9601
all 9602
= 3880 117
imp 9604 89
all 9605
imp 9606 89
* 1942 17
+ 9608 1
= 9609 153
imp 9610 89
all 9611
imp 9612 89
imp 113 9613
imp 9607 9614
all 9615
all 9616
spec 162 566 1502
spec 9617 566 9618
spec 9603 6 9619
spec 9590 1 9620
spec 97 566 1502
mp 9580 9621 9622
mp 191 9623 1502
mp 9544 9576 9624
mp 9511 9538 9625
= 577 577
spec 9505 17 1502
mp 9627 9628 9267
intro 9629
mp 9507 9626 9630
mp 9388 9502 9631
mp 9342 9382 9632
= 577 574
= 9160 1
imp 9635 9357
spec 115 577 1502
spec 9636 574 9637
= 1 9145
refl 574
law 9640
subst 9639 574 369 1502 9641
subst 9635 369 574 9642 1502
mp 9634 9638 9643
mp 9338 9633 9644
mp 9332 9333 9645
intro 9646
imp 209 89
spec 564 1 1502
spec 563 5 9649
mp 9648 9650 1502
mp 191 9647 9651
intro 9652
dne 9653
intro 9654
intro 9655
intro 9656
gen 9657
gen 9658
gen 9659
gen 9660
gen 9661
gen 9662
mp 587 9326 9663
intro 9664
imp 1247 89
spec 215 1 1502
spec 214 5 9667
mp 209 9668 7628
imp 962 126
spec 115 5 1502
spec 9670 1 9671
subst 1247 1 5 1502 2974
mp 109 9672 9673
mp 113 1502 9674
intro 9675
mp 9666 9669 9676
intro 9677
gen 9678
gen 9679
mp 565 9665 9680
intro 9681
+ 5 322
= 9683 132
spec 8656 322 1502
* 5 433
+ 17 9686
= 9687 1
spec 5160 322 5161
subst 9688 323 132 9109 9689
mp 9684 9685 9690
intro 9691
mp 8658 1502 9692
intro 9693
gen 9694
mp 326 9104 9695
intro 9696
dne 9697
intro 9698
gen 9699
gen 9700
gen 9701
gen 9702
mp 562 9682 9703
intro 9704
s 5643
* 9706 1
* 1195 17
s 9708
= 9707 9709
imp 9710 89
all 9711
imp 9712 89
imp 914 9713
all 9714
imp 9715 89
all 9716
imp 209 373
imp 234 9718
all 9719
* 6 517
s 9721
* 9722 1
* 8217 17
s 9724
= 9723 9725
imp 9726 89
all 9727
imp 9728 89
imp 428 9729
all 9730
imp 9731 89
all 9732
imp 9733 89
imp 9720 9734
imp 364 9735
spec 447 17 1502
spec 9736 5 9737
mp 498 9738 1502
mp 505 9739 1502
+ 1200 117
= 5 9741
imp 9742 89
all 9743
imp 9744 89
imp 9745 89
imp 8983 9746
imp 9747 89
imp 704 8112
imp 688 9749
all 9750
all 9751
imp 9752 89
imp 9748 9753
imp 9754 89
imp 9755 89
all 9756
imp 9757 89
s 9106
* 432 369
+ 9760 17
* 9759 9761
+ 369 9762
= 9763 467
imp 9764 89
all 9765
imp 9766 89
imp 9767 89
imp 465 9768
imp 9769 89
* 2672 117
s 9771
* 2671 524
+ 9773 132
* 9772 9774
+ 524 9775
= 9776 526
imp 9777 89
all 9778
imp 9779 89
imp 9780 89
imp 523 9781
imp 9782 89
imp 533 9783
imp 516 9784
all 9785
all 9786
imp 9787 89
imp 9770 9788
imp 9789 89
s 313
* 307 132
+ 9792 5
* 9791 9793
+ 132 9794
spec 9756 9795 1502
= 25 432
imp 9797 89
all 9798
imp 9799 89
imp 126 8792
spec 180 5 1502
spec 9801 307 9802
= 133 432
imp 9804 89
all 9805
imp 9806 89
= 25 132
imp 9808 89
all 9809
imp 9810 89
imp 6742 126
imp 5554 9812
spec 6684 117 6685
spec 9813 307 9814
mp 9811 9815 1502
* 51 132
+ 9817 1
= 9818 432
imp 9819 89
all 9820
imp 9821 89
= 133 9817
imp 9823 89
all 9824
imp 9825 89
= 4431 1164
imp 9827 89
all 9828
imp 9829 89
+ 1164 1
= 9831 5
imp 9832 89
all 9833
imp 9834 89
imp 9835 6742
imp 9830 9836
= 5559 17
imp 9838 89
all 9839
imp 9840 89
imp 113 5563
imp 9841 9842
all 9843
* 51 117
spec 130 117 1502
spec 9844 9845 9846
spec 9837 307 9847
= 117 9845
spec 7502 9845 7503
= 1 9817
spec 56 117 1502
refl 9845
law 9853
subst 9851 9845 117 9852 9854
mp 9849 9850 9855
mp 9826 9848 9856
= 9831 573
imp 9858 89
all 9859
imp 9860 89
imp 6742 9861
imp 5506 9862
= 221 568
imp 9864 89
all 9865
imp 9866 89
* 51 17
+ 9868 1
= 9869 7824
imp 9870 89
all 9871
imp 9872 89
imp 113 9873
imp 9867 9874
all 9875
= 9869 153
imp 9877 89
all 9878
imp 9879 89
imp 113 9880
imp 498 9881
all 9882
all 9883
spec 162 51 1502
spec 9884 173 9885
spec 9876 117 9886
spec 9863 117 9887
spec 225 17 1502
mp 5502 9888 9889
mp 2718 9890 2720
mp 9822 9857 9891
mp 9807 9816 9892
mp 9800 9803 9893
mp 465 1502 9894
* 1 9793
+ 9896 132
* 9897 308
+ 9898 5
= 9795 9899
spec 9765 9897 1502
s 475
* 9902 9761
+ 369 9903
* 1 9761
+ 9905 369
* 9906 433
+ 9907 17
= 9904 9908
s 8984
* 1194 517
+ 9911 5
* 9910 9912
+ 517 9913
* 1 9912
+ 9915 517
* 9916 1195
+ 9917 5
= 9914 9918
all 9919
s 9003
* 2671 17
+ 9922 5
* 9921 9923
+ 17 9924
* 1 9923
+ 9926 17
* 9927 2672
+ 9928 5
= 9925 9929
all 9930
all 9931
spec 460 307 1502
spec 9932 132 9933
spec 9920 5 9934
spec 9909 1 9935
mp 9900 9901 9936
intro 9937
mp 9767 9895 9938
intro 9939
mp 9770 1502 9940
= 9046 9775
imp 9942 89
all 9943
imp 9944 89
= 695 8580
imp 9946 89
all 9947
imp 9948 89
imp 9949 89
imp 8578 9950
imp 9951 89
* 8574 1
= 9953 5
imp 9954 89
all 9955
imp 9956 89
+ 695 5
= 9958 8580
imp 9959 89
all 9960
imp 9961 89
imp 9962 89
imp 8578 9963
imp 9964 89
imp 9957 9965
imp 9952 9966
+ 9911 117
* 9709 9968
* 566 695
s 9970
= 174 9971
imp 9972 89
all 9973
imp 9974 89
* 1 9971
+ 9976 17
= 1236 9977
imp 9978 89
all 9979
imp 9980 89
imp 9981 89
imp 9975 9982
imp 9983 89
* 9971 1
= 9985 5
imp 9986 89
all 9987
imp 9988 89
+ 1236 5
= 9990 9977
imp 9991 89
all 9992
imp 9993 89
imp 9994 89
imp 9975 9995
imp 9996 89
imp 9989 9997
imp 9984 9998
all 9999
= 174 8254
imp 10001 89
all 10002
imp 10003 89
+ 8259 17
= 1213 10005
imp 10006 89
all 10007
imp 10008 89
imp 10009 89
imp 10004 10010
imp 10011 89
* 8254 1
= 10013 5
imp 10014 89
all 10015
imp 10016 89
+ 1213 5
= 10018 10005
imp 10019 89
all 10020
imp 10021 89
imp 10022 89
imp 10004 10023
imp 10024 89
imp 10017 10025
imp 10012 10026
all 10027
all 10028
= 1220 467
imp 10030 89
all 10031
imp 10032 89
imp 10033 89
imp 465 10034
imp 10035 89
+ 1220 5
= 10037 467
imp 10038 89
all 10039
imp 10040 89
imp 10041 89
imp 465 10042
imp 10043 89
imp 479 10044
imp 10036 10045
all 10046
all 10047
all 10048
spec 493 517 1502
spec 10049 369 10050
spec 10029 5 10051
spec 10000 1 10052
spec 9967 9969 10053
mp 533 10054 1502
= 9046 9772
imp 10056 89
all 10057
imp 10058 89
* 1370 132
s 10060
= 9953 10061
imp 10062 89
all 10063
imp 10064 89
* 10061 5
= 9953 10066
imp 10067 89
all 10068
imp 10069 89
imp 10065 10070
= 9985 17
imp 10072 89
all 10073
imp 10074 89
= 9985 69
imp 10076 89
all 10077
imp 10078 89
imp 10075 10079
all 10080
spec 254 9706 1502
spec 10081 9709 10082
spec 10071 9968 10083
* 6 524
s 10085
* 10086 1
= 10087 10061
imp 10088 89
all 10089
imp 10090 89
imp 1534 10091
spec 10092 5 1502
mp 516 10093 1502
mp 10059 10084 10094
mp 9945 10055 10095
intro 10096
intro 10097
gen 10098
gen 10099
mp 9787 9941 10100
intro 10101
mp 9790 9796 10102
intro 10103
mp 9758 1502 10104
intro 10105
gen 10106
mp 9717 9740 10107
intro 10108
dne 10109
intro 10110
intro 10111
intro 10112
gen 10113
gen 10114
gen 10115
gen 10116
mp 557 9705 10117
intro 10118
mp 465 1502 1502
intro 10120
intro 10121
mp 473 1502 10122
intro 10123
dne 10124
mp 465 1502 10125
mp 471 1502 1502
intro 10127
intro 10128
mp 473 1502 10129
intro 10130
dne 10131
= 3685 9741
imp 10133 89
all 10134
imp 10135 89
= 8984 17
imp 10137 89
all 10138
+ 2677 132
= 3683 10140
imp 10141 89
all 10142
imp 10143 89
* 8 1195
+ 10145 117
= 3685 10146
spec 10142 8 1502
* 18 2672
+ 10149 132
= 4400 10150
* 5 1195
+ 10152 117
= 1 524
refl 517
law 10155
subst 10154 517 10153 1502 10156
* 17 2672
+ 10158 132
+ 10159 1
= 10160 10150
* 2672 5
= 1 10162
refl 8984
law 10164
subst 10163 8984 17 1502 10165
subst 974 17 8984 10166 5901
+ 10159 10162
= 10168 1
* 132 369
* 1 10170
* 5 10170
+ 4418 117
+ 10172 10173
+ 5 10174
+ 4313 10175
+ 10171 10176
+ 1 10177
= 1 10150
= 10150 1
+ 10172 4418
+ 5 10181
+ 4313 10182
+ 10171 10183
+ 1 10184
+ 10185 117
* 369 517
* 5 10187
* 17 10187
+ 10189 4423
+ 17 10190
+ 4319 10191
+ 10188 10192
+ 5 10193
+ 10194 132
= 10195 1
+ 10184 117
+ 1 10197
+ 10193 132
+ 5 10199
= 10200 8
= 10199 1
+ 10183 117
+ 10171 10203
+ 10192 132
+ 10188 10205
+ 10188 1
= 10206 10207
= 10205 1
+ 10182 117
+ 4313 10210
+ 10191 132
+ 4319 10212
= 10213 4324
= 10212 1
+ 10181 117
+ 5 10216
+ 10190 132
+ 17 10218
= 10219 25
+ 10190 1
+ 10189 4429
= 10221 10222
* 517 524
* 117 10224
+ 10225 5
+ 10226 1
+ 10225 8
= 10227 10228
all 10229
spec 23 10172 1502
spec 10230 4418 10231
spec 10223 117 10232
refl 10217
law 10234
subst 10220 10216 10174 10233 10235
+ 10191 1
+ 17 10221
= 10237 10238
+ 117 8
= 164 10240
all 10241
spec 23 5 1502
spec 10242 10181 10243
spec 10239 117 10244
subst 10215 10217 10175 10236 10245
refl 10211
law 10247
subst 10214 10210 10175 10246 10248
+ 10192 1
+ 4319 10237
= 10250 10251
spec 4395 10182 4396
spec 10252 117 10253
subst 10209 10211 10176 10249 10254
refl 10204
law 10256
subst 10208 10203 10176 10255 10257
+ 10193 1
+ 10188 10250
= 10259 10260
* 17 10224
+ 10262 5
+ 10263 1
+ 10262 8
= 10264 10265
all 10266
spec 23 10171 1502
spec 10267 10183 10268
spec 10261 117 10269
subst 10202 10204 10177 10258 10270
refl 10198
law 10272
subst 10201 10197 10177 10271 10273
+ 10194 1
+ 5 10259
= 10275 10276
spec 23 1 1502
spec 22 10184 10278
spec 10277 117 10279
subst 10196 10198 10178 10274 10280
= 10150 4340
= 10149 1
+ 10170 369
+ 51 10284
* 13 10285
+ 10187 517
+ 51 10287
* 6586 10288
= 10289 1
+ 10171 4313
+ 1 10291
+ 10292 10182
+ 10188 4319
+ 5 10294
+ 10295 10191
= 10296 1
+ 10291 10182
+ 1 10298
+ 10294 10191
+ 5 10300
= 10301 8
+ 10294 1
+ 10188 4324
= 10303 10304
spec 10267 4313 10268
spec 10305 10182 10306
refl 10299
law 10308
subst 10302 10298 10184 10307 10309
+ 10295 1
+ 5 10303
= 10311 10312
spec 22 10291 10278
spec 10313 10182 10314
subst 10297 10299 10185 10310 10315
* 1 10285
* 5 10285
+ 10317 10318
* 5 10288
* 17 10288
+ 10320 10321
= 10322 1
+ 10292 10318
+ 10295 10321
= 10325 10311
= 10321 1
* 5 51
* 5 10284
+ 10328 10329
* 17 51
* 17 10287
+ 10331 10332
= 10333 1
+ 5 10329
+ 17 10332
= 10336 25
+ 10187 1
* 17 10338
+ 10189 70
= 10339 10340
* 117 8
+ 153 243
= 10342 10343
all 10344
spec 74 5 1502
spec 10345 10170 10346
spec 10341 369 10347
refl 10335
law 10349
subst 10337 10329 10181 10348 10350
+ 1 10332
= 10333 10352
spec 53 5 1502
refl 10330
law 10355
subst 10353 10328 5 10354 10356
subst 10334 10335 10182 10351 10357
* 17 221
+ 10331 70
= 10359 10360
spec 10345 51 10346
spec 10361 10284 10362
subst 10327 10330 10182 10358 10363
refl 10324
law 10365
subst 10326 10318 10182 10364 10366
+ 1 10321
= 10322 10368
= 10320 1
* 1 10284
+ 52 10371
* 5 10287
+ 10328 10373
= 10374 1
+ 1 10371
+ 5 10373
= 10377 8
* 5 10338
+ 10188 59
= 10379 10380
spec 74 1 1502
spec 73 10170 10382
spec 10381 369 10383
refl 10376
law 10385
subst 10378 10371 10291 10384 10386
+ 1 10373
= 10374 10388
spec 53 1 1502
refl 10372
law 10391
subst 10389 52 1 10390 10392
subst 10375 10376 10292 10387 10393
* 5 221
+ 10328 59
= 10395 10396
spec 73 51 10382
spec 10397 10284 10398
subst 10370 10372 10292 10394 10399
refl 10319
law 10401
subst 10369 10317 10292 10400 10402
subst 10323 10324 10293 10367 10403
* 6586 1
+ 59 70
= 10405 10406
spec 80 1 1502
spec 79 5 10408
spec 10407 10285 10409
subst 10290 10319 10293 10404 10410
subst 10290 10293 10185 10316 10411
* 13 1195
* 6586 2672
= 10414 10405
= 2672 1
+ 10284 51
+ 10287 51
= 10418 1
+ 51 369
+ 10170 10420
+ 10187 221
+ 51 10338
= 10422 10423
+ 10224 8
+ 10224 1
+ 5 10426
= 10425 10427
all 10428
spec 34 10170 1502
spec 10429 51 10430
spec 10424 369 10431
+ 369 51
+ 10170 10433
+ 517 51
+ 10187 10435
= 10436 10338
spec 6230 51 6231
refl 10434
law 10439
subst 10437 10433 10420 10438 10440
+ 10287 1
+ 10187 5559
= 10442 10443
+ 10224 5
+ 10445 1
= 10446 10425
all 10447
spec 23 10170 1502
spec 10448 369 10449
spec 10444 51 10450
subst 10419 10434 10421 10441 10451
subst 10419 10421 10285 10432 10452
s 10284
= 1 10418
+ 10284 0
s 10456
+ 10287 0
s 10458
= 10459 198
add0 10284
law 10461
refl 10457
law 10463
subst 10460 10456 10284 10462 10464
addS 10284 0
law 10466
subst 10419 10457 10454 10465 10467
refl 10417
law 10469
subst 10455 10417 10454 10468 10470
= 2672 198
= 2671 1
+ 51 132
* 10474 369
* 10420 517
= 10476 1
+ 369 10170
spec 6230 10170 6231
+ 1164 10170
* 51 517
+ 10481 10187
+ 1 10187
= 10482 10483
spec 56 369 1502
refl 10480
law 10486
subst 10484 1164 369 10485 10487
* 10420 1
+ 55 770
= 10489 10490
+ 51 5
* 10492 1
+ 55 59
= 10493 10494
all 10495
spec 80 51 1502
spec 10496 132 10497
spec 10491 369 10498
subst 10477 10480 10478 10488 10499
subst 10477 10478 10284 10479 10500
= 2671 4361
= 568 1
+ 132 51
spec 4433 51 4434
= 1 10433
= 10433 1
s 7002
+ 369 0
s 10509
= 10510 198
add0 132
law 10512
refl 10508
law 10514
subst 10511 7002 132 10513 10515
addS 132 0
law 10517
subst 10507 10508 566 10516 10518
refl 10504
law 10520
subst 10506 10504 566 10519 10521
subst 10503 10504 10474 10505 10522
refl 1194
law 10524
subst 10502 566 10474 10523 10525
subst 10473 10475 10284 10501 10526
refl 1195
law 10528
subst 10472 1194 10284 10527 10529
subst 10416 10454 10417 10471 10530
subst 10416 10417 10285 10453 10531
refl 10413
law 10533
subst 10415 1195 10285 10532 10534
= 10149 2677
refl 10145
law 10537
subst 10536 8 13 7382 10538
subst 10283 10413 10286 10535 10539
subst 10283 10286 10185 10412 10540
refl 10146
law 10542
subst 10282 10145 10185 10541 10543
subst 10180 10186 10178 10281 10544
subst 10179 10146 10178 10545 10543
+ 10175 10292
+ 4423 132
+ 10189 10548
+ 17 10549
+ 10550 10295
= 10551 1
+ 4313 10174
+ 10171 10553
+ 1 10554
+ 5 10555
+ 4319 10549
+ 10188 10557
+ 5 10558
+ 17 10559
= 10560 1
+ 5 10554
+ 1 10562
+ 17 10558
+ 5 10564
= 10565 8
= 10564 1
+ 5 10553
+ 10171 10568
+ 17 10557
+ 10188 10570
= 10571 10207
+ 17 4324
+ 4319 25
= 10573 10574
+ 5 118
= 10240 10576
all 10577
spec 34 5 1502
spec 10578 4313 10579
spec 10575 10174 10580
refl 10569
law 10582
subst 10572 10568 10176 10581 10583
+ 17 10207
+ 10188 25
= 10585 10586
spec 10578 10171 10579
spec 10587 10553 10588
subst 10567 10569 10177 10584 10589
refl 10563
law 10591
subst 10566 10562 10177 10590 10592
spec 10578 1 10579
spec 32 10554 10594
subst 10561 10563 10178 10593 10595
+ 10174 10292
+ 5 10597
+ 10549 10295
+ 17 10599
= 10600 25
= 10599 1
+ 4313 10173
+ 10171 10603
+ 1 10604
+ 10172 10605
+ 4319 10548
+ 10188 10607
+ 5 10608
+ 10189 10609
= 10610 1
+ 10172 10604
+ 1 10612
+ 10189 10608
+ 5 10614
= 10615 8
= 10614 1
+ 10172 10603
+ 10171 10618
+ 10189 10607
+ 10188 10620
= 10621 10207
+ 10189 4324
+ 10189 1
+ 4319 10624
= 10623 10625
+ 10225 1
+ 5 10627
= 10228 10628
all 10629
spec 34 10172 1502
spec 10630 4313 10631
spec 10626 10173 10632
refl 10619
law 10634
subst 10622 10618 10553 10633 10635
+ 10189 10207
+ 10188 10624
= 10637 10638
spec 10630 10171 10631
spec 10639 10603 10640
subst 10617 10619 10554 10636 10641
refl 10613
law 10643
subst 10616 10612 10554 10642 10644
+ 10189 8
+ 5 10624
= 10646 10647
spec 10630 1 10631
spec 10648 10604 10649
subst 10611 10613 10555 10645 10650
+ 10173 10292
+ 10172 10652
+ 10548 10295
+ 10189 10654
= 10655 10624
= 10654 1
+ 10171 4322
+ 1 10658
+ 4418 10659
+ 10188 4378
+ 5 10661
+ 4423 10662
= 10663 1
+ 4418 10658
+ 1 10665
+ 4423 10661
+ 5 10667
= 10668 8
= 10667 1
+ 4418 4322
+ 10171 10671
+ 4423 4378
+ 10188 10673
= 10674 10207
+ 4423 4324
+ 4319 4429
= 10676 10677
+ 4442 1
+ 5 10679
= 4445 10680
all 10681
spec 34 4418 1502
spec 10682 4313 10683
spec 10678 117 10684
refl 10672
law 10686
subst 10675 10671 10603 10685 10687
+ 4423 10207
+ 10188 4429
= 10689 10690
spec 10682 10171 10683
spec 10691 4322 10692
subst 10670 10672 10604 10688 10693
refl 10666
law 10695
subst 10669 10665 10604 10694 10696
+ 4423 8
+ 5 4429
= 10698 10699
spec 10682 1 10683
spec 10700 10658 10701
subst 10664 10666 10605 10697 10702
+ 117 10292
+ 4418 10704
+ 132 10295
+ 4423 10706
= 10707 4429
= 10706 1
+ 117 10291
+ 1 10710
+ 132 10294
+ 5 10712
= 10713 8
= 10712 1
+ 10171 4335
+ 10188 4337
= 10717 10207
refl 10716
law 10719
subst 10718 4335 4322 4343 10720
+ 132 10207
+ 10188 133
= 10722 10723
+ 369 8
+ 5 4431
= 10725 10726
all 10727
spec 34 117 1502
spec 10728 10171 10729
spec 10724 4313 10730
subst 10715 10716 10658 10721 10731
refl 10711
law 10733
subst 10714 10710 10658 10732 10734
spec 10728 1 10729
spec 4330 10291 10736
subst 10709 10711 10659 10735 10737
refl 10705
law 10739
subst 10708 10704 10659 10738 10740
+ 10548 1
+ 4423 133
= 10742 10743
spec 4447 117 4448
spec 10744 10292 10745
subst 10657 10705 10660 10741 10746
subst 10657 10660 10605 10703 10747
refl 10653
law 10749
subst 10656 10652 10605 10748 10750
+ 10549 1
+ 10189 10742
= 10752 10753
spec 10230 10173 10231
spec 10754 10292 10755
subst 10602 10653 10606 10751 10756
subst 10602 10606 10555 10651 10757
refl 10598
law 10759
subst 10601 10597 10555 10758 10760
+ 10550 1
+ 17 10752
= 10762 10763
spec 10242 10174 10243
spec 10764 10292 10765
subst 10552 10598 10556 10761 10766
subst 10552 10556 10178 10596 10767
+ 10175 8984
+ 10550 10162
= 10770 10762
= 10162 1
* 10285 1
* 10288 5
= 10774 1
* 10284 1
+ 55 10776
* 51 5
* 10287 5
+ 10778 10779
= 10780 1
+ 1 10776
+ 5 10779
= 10783 8
= 10779 1
* 10170 1
+ 10786 770
* 10187 5
+ 10788 1086
= 10789 1
+ 10171 770
+ 10188 1086
= 10792 10207
refl 10791
law 10794
subst 10793 770 4313 4364 10795
= 10789 4368
= 10788 1
* 132 4313
* 369 4319
= 10800 1
* 7322 369
* 4418 1
* 5 770
= 10803 10804
spec 86 1 1502
spec 85 132 10806
spec 10805 369 10807
* 795 369
* 767 517
= 10810 4361
= 770 4313
spec 66 132 1502
spec 10812 1 10813
refl 10809
law 10815
subst 10811 795 7322 10814 10816
= 1 10810
* 767 1
* 369 59
= 10819 10820
* 1086 1
* 517 59
= 10822 10823
all 10824
spec 86 132 1502
spec 10825 1 10826
spec 10821 369 10827
subst 10818 10809 10799 10828 10816
subst 10801 10809 10802 10817 10829
subst 10801 10802 10171 10808 10830
* 132 770
* 369 1086
= 10833 770
refl 10832
law 10835
subst 10834 770 4313 4364 10836
* 10187 1
* 369 1088
= 10838 10839
spec 10825 369 10826
spec 10840 1 10841
subst 10798 10832 10799 10837 10842
subst 10798 10799 10171 10831 10843
refl 10787
law 10845
subst 10797 10786 10171 10844 10846
subst 10790 10791 10291 10796 10847
* 10287 1
+ 10838 1088
= 10849 10850
* 10445 1
* 10224 1
+ 10853 59
= 10852 10854
all 10855
spec 80 10170 1502
spec 10856 369 10857
spec 10851 1 10858
subst 10785 10787 10291 10848 10859
refl 10782
law 10861
subst 10784 10776 10291 10860 10862
+ 1 10779
= 10780 10864
spec 56 1 1502
refl 10777
law 10867
subst 10865 55 1 10866 10868
subst 10781 10782 10292 10863 10869
* 10288 1
+ 55 10849
= 10871 10872
spec 10496 10284 10497
spec 10873 1 10874
subst 10775 10777 10292 10870 10875
= 10162 64
subst 10877 1195 10285 10532 10165
subst 10772 10773 10292 10876 10878
refl 10769
law 10880
subst 10771 8984 10292 10879 10881
+ 1 10162
= 10168 10883
= 10159 1
= 10159 4340
= 10158 1
= 10158 70
refl 10152
law 10889
subst 10888 1195 10285 10532 10890
subst 10887 10318 10182 10364 10891
refl 10153
law 10893
subst 10886 10152 10182 10892 10894
subst 10885 10210 10175 10246 10895
+ 10153 8984
refl 10897
law 10898
subst 10884 10153 10175 10896 10899
subst 10169 10769 10547 10882 10900
subst 10169 10547 10178 10768 10901
subst 10169 10178 10146 10546 10902
subst 10161 8984 17 10167 10903
subst 10151 10153 517 10157 10904
mp 10147 10148 10905
intro 10906
mp 10144 1502 10907
intro 10908
gen 10909
mp 10139 1502 10910
intro 10911
dne 10912
mp 10136 1502 10913
intro 10914
gen 10915
mp 470 10132 10916
intro 10917
dne 10918
mp 484 10126 10919
intro 10920
intro 10921
intro 10922
gen 10923
gen 10924
gen 10925
gen 10926
gen 10927
mp 494 10119 10928
intro 10929
* 671 947
+ 117 10931
= 10932 1
* 5 117
* 1 10934
* 17 117
* 1 10936
* 117 117
* 17 10938
* 1 10939
+ 17 10936
+ 5 10941
+ 10940 10942
+ 10937 10943
+ 10935 10944
+ 64 10945
* 5 947
+ 10947 117
* 10948 566
+ 10949 17
= 1 10950
= 10950 1
+ 10940 10941
+ 10937 10953
+ 10935 10954
+ 64 10955
+ 10956 5
* 5 17
* 17 132
* 5 10959
* 117 132
* 5 10961
* 132 132
* 117 10963
* 5 10964
+ 117 10961
+ 10965 10966
+ 10962 10967
+ 10960 10968
+ 10958 10969
+ 10970 17
= 10971 1
+ 10955 5
+ 64 10973
+ 10969 17
+ 10958 10975
+ 10958 1
= 10976 10977
= 10975 1
+ 10954 5
+ 10935 10980
+ 10968 17
+ 10960 10982
+ 10960 1
= 10983 10984
= 10982 1
+ 10953 5
+ 10937 10987
+ 10967 17
+ 10962 10989
+ 10962 1
= 10990 10991
= 10989 1
+ 10941 5
+ 10940 10994
+ 10966 17
+ 10965 10996
+ 10965 1
= 10997 10998
= 10996 1
+ 5 10936
+ 17 11001
+ 117 25
+ 17 118
= 11003 11004
spec 4331 5 4332
spec 11005 10936 11006
+ 10936 5
+ 17 11008
+ 10961 17
+ 117 11010
= 11011 118
+ 10961 1
+ 1 10961
= 11013 11014
spec 15 10936 1502
spec 11015 5 11016
refl 11009
law 11018
subst 11012 11008 11001 11017 11019
+ 10966 1
+ 117 11013
= 11021 11022
spec 4353 10936 4354
spec 11023 5 11024
subst 11000 11009 11002 11020 11025
subst 11000 11002 10942 11007 11026
refl 10995
law 11028
subst 10999 10994 10942 11027 11029
+ 10967 1
+ 10965 11021
= 11031 11032
* 369 369
* 132 11034
* 17 11035
+ 11036 5
+ 11037 1
+ 11036 8
= 11038 11039
all 11040
spec 23 10940 1502
spec 11041 10941 11042
spec 11033 5 11043
subst 10993 10995 10943 11030 11044
refl 10988
law 11046
subst 10992 10987 10943 11045 11047
+ 10968 1
+ 10962 11031
= 11049 11050
* 17 10170
+ 11052 5
+ 11053 1
+ 11052 8
= 11054 11055
all 11056
spec 23 10937 1502
spec 11057 10953 11058
spec 11051 5 11059
subst 10986 10988 10944 11048 11060
refl 10981
law 11062
subst 10985 10980 10944 11061 11063
+ 10969 1
+ 10960 11049
= 11065 11066
* 117 369
* 17 11068
+ 11069 5
+ 11070 1
+ 11069 8
= 11071 11072
all 11073
spec 23 10935 1502
spec 11074 10954 11075
spec 11067 5 11076
subst 10979 10981 10945 11064 11077
refl 10974
law 11079
subst 10978 10973 10945 11078 11080
+ 10970 1
+ 10958 11065
= 11082 11083
+ 11008 1
+ 10936 8
= 11085 11086
all 11087
spec 23 64 1502
spec 11088 10955 11089
spec 11084 5 11090
subst 10972 10974 10946 11081 11091
= 10950 42
= 10949 1
+ 10937 17
+ 64 11095
+ 51 117
* 11096 11097
+ 10962 117
+ 10958 11099
* 11100 10474
= 11101 1
+ 64 10935
+ 11103 10954
+ 10958 10960
+ 11105 1
+ 10958 10984
= 11106 11107
spec 11088 10935 11089
spec 11108 10954 11109
* 64 11097
* 11095 11097
+ 11111 11112
* 10958 10474
* 11099 10474
+ 11114 11115
= 11116 1
+ 11103 11112
+ 11105 11115
= 11119 11106
= 11115 1
+ 10937 10940
+ 11122 10941
+ 10962 10965
+ 11124 1
+ 10962 10998
= 11125 11126
spec 11057 10940 11058
spec 11127 10941 11128
* 10937 11097
* 17 11097
+ 11130 11131
* 10962 10474
* 117 10474
+ 11133 11134
= 11135 1
+ 11122 11131
+ 11124 11134
= 11138 11125
= 11134 1
+ 10331 10936
* 117 51
+ 11142 10961
= 11143 11014
spec 53 17 1502
refl 11141
law 11146
subst 11144 10331 17 11145 11147
* 117 221
+ 11142 243
= 11149 11150
* 132 8
+ 793 795
= 11152 11153
all 11154
spec 74 17 1502
spec 11155 51 11156
spec 11151 117 11157
subst 11140 11141 10941 11148 11158
refl 11137
law 11160
subst 11139 11131 10941 11159 11161
+ 1 11134
= 11135 11163
= 11133 1
* 10937 51
* 10937 117
+ 11166 11167
* 10962 51
* 10962 132
+ 11169 11170
= 11171 1
+ 10937 11167
+ 10962 11170
= 11174 10991
= 11170 1
* 10936 117
* 1 11177
* 10961 132
* 5 11179
= 11180 59
* 10961 1
* 117 795
= 11182 11183
* 793 1
* 132 59
= 11185 11186
all 11187
spec 86 17 1502
spec 11188 117 11189
spec 11184 117 11190
refl 11178
law 11192
subst 11181 11177 10939 11191 11193
* 10962 1
* 5 11182
= 11195 11196
spec 85 10936 10806
spec 11197 117 11198
subst 11176 11178 10940 11194 11199
refl 11173
law 11201
subst 11175 11167 10940 11200 11202
+ 1 11170
= 11171 11204
spec 53 10937 1502
refl 11168
law 11207
subst 11205 11166 10937 11206 11208
subst 11172 11173 11122 11203 11209
* 10962 221
+ 11169 11195
= 11211 11212
* 11052 8
* 11052 5
* 11052 1
+ 11215 11216
= 11214 11217
all 11218
spec 74 10937 1502
spec 11219 51 11220
spec 11213 117 11221
subst 11165 11168 11122 11210 11222
refl 11132
law 11224
subst 11164 11130 11122 11223 11225
subst 11136 11137 11123 11162 11226
* 11099 1
+ 11195 243
= 11228 11229
* 11053 1
+ 11216 59
= 11231 11232
all 11233
spec 80 10937 1502
spec 11234 17 11235
spec 11230 11097 11236
subst 11121 11132 11123 11227 11237
subst 11121 11123 10954 11129 11238
refl 11118
law 11240
subst 11120 11112 10954 11239 11241
+ 1 11115
= 11116 11243
= 11114 1
* 64 51
* 64 117
+ 11246 11247
* 10958 51
* 10958 132
+ 11249 11250
= 11251 1
+ 64 11247
+ 10958 11250
= 11254 10977
* 10958 1
* 5 70
= 11256 11257
spec 85 5 10806
spec 11258 117 11259
refl 11253
law 11261
subst 11255 11247 10935 11260 11262
+ 1 11250
= 11251 11264
spec 53 64 1502
refl 11248
law 11267
subst 11265 11246 64 11266 11268
subst 11252 11253 11103 11263 11269
* 10958 221
+ 11249 11256
= 11271 11272
* 10936 8
* 10936 5
* 10936 1
+ 11275 11276
= 11274 11277
all 11278
spec 74 64 1502
spec 11279 51 11280
spec 11273 117 11281
subst 11245 11248 11103 11270 11282
refl 11113
law 11284
subst 11244 11111 11103 11283 11285
subst 11117 11118 11104 11242 11286
* 11100 1
+ 11256 11228
= 11288 11289
* 11008 1
+ 11276 59
= 11291 11292
all 11293
spec 80 64 1502
spec 11294 11095 11295
spec 11290 11097 11296
subst 11102 11113 11104 11287 11297
subst 11102 11104 10956 11110 11298
* 11096 288
* 11100 566
= 11301 11288
= 566 1
+ 117 51
spec 4341 51 4342
= 1 10504
= 10504 1
s 4910
= 10508 198
refl 11308
law 11310
subst 11309 4910 117 4912 11311
addS 117 0
law 11313
subst 11307 11308 288 11312 11314
refl 11304
law 11316
subst 11306 11304 288 11315 11317
subst 11303 11304 11097 11305 11318
refl 11300
law 11320
subst 11302 288 11097 11319 11321
* 1 566
= 10949 11323
= 10948 1
+ 64 10937
+ 11326 17
+ 10958 10962
+ 11328 1
+ 10958 10991
= 11329 11330
spec 11088 10937 11089
spec 11331 17 11332
= 10948 4400
= 10947 1
* 1 11001
* 5 25
+ 10958 59
= 11337 11338
spec 73 5 10382
spec 11339 10936 11340
= 10947 59
= 947 1
= 947 42
spec 7323 17 7324
refl 450
law 11346
subst 11344 353 10936 11345 11347
subst 11343 11008 11001 11017 11348
refl 453
law 11350
subst 11342 450 11001 11349 11351
subst 11335 11336 11326 11341 11352
refl 454
law 11354
subst 11334 453 11326 11353 11355
subst 11325 11327 11096 11333 11356
refl 455
law 11358
subst 11324 454 11096 11357 11359
subst 11094 11300 11098 11322 11360
subst 11094 11098 10956 11299 11361
refl 456
law 11363
subst 11093 455 10956 11362 11364
subst 10952 10957 10946 11092 11365
subst 10951 456 10946 11366 11364
+ 10940 11001
+ 10937 11368
+ 10935 11369
+ 64 11370
+ 17 11371
+ 17 10961
+ 10965 11373
+ 10962 11374
+ 10960 11375
+ 10958 11376
+ 117 11377
= 11378 1
+ 17 11370
+ 64 11380
+ 117 11376
+ 10958 11382
= 11383 10977
= 11382 1
+ 17 11369
+ 10935 11386
+ 117 11375
+ 10960 11388
= 11389 10984
= 11388 1
+ 17 11368
+ 10937 11392
+ 117 11374
+ 10962 11394
= 11395 10991
= 11394 1
+ 10940 11002
+ 117 11373
+ 10965 11399
= 11400 10998
refl 11398
law 11402
subst 11401 11002 10942 11007 11403
+ 117 10998
+ 10965 118
= 11405 11406
spec 4331 10940 4332
spec 11407 11001 11408
subst 11397 11398 10943 11404 11409
refl 11393
law 11411
subst 11396 11392 10943 11410 11412
+ 117 10991
+ 10962 118
= 11414 11415
spec 4331 10937 4332
spec 11416 11368 11417
subst 11391 11393 10944 11413 11418
refl 11387
law 11420
subst 11390 11386 10944 11419 11421
+ 117 10984
+ 10960 118
= 11423 11424
spec 4331 10935 4332
spec 11425 11369 11426
subst 11385 11387 10945 11422 11427
refl 11381
law 11429
subst 11384 11380 10945 11428 11430
+ 117 10977
+ 10958 118
= 11432 11433
spec 4331 64 4332
spec 11434 11370 11435
subst 11379 11381 10946 11431 11436
= 10932 118
= 10931 1
+ 1 5151
+ 51 11440
* 11441 11001
* 5 132
+ 5 11443
+ 51 11444
* 11445 11373
= 11446 1
+ 10935 11122
+ 64 11448
+ 11001 11449
+ 10960 11124
+ 10958 11451
+ 11373 11452
= 11453 1
+ 10940 10936
+ 10937 11455
+ 10935 11456
+ 64 11457
+ 5 11458
+ 10965 10961
+ 10962 11460
+ 10960 11461
+ 10958 11462
+ 17 11463
= 11464 1
+ 5 11457
+ 64 11466
+ 17 11462
+ 10958 11468
= 11469 10977
= 11468 1
+ 5 11456
+ 10935 11472
+ 17 11461
+ 10960 11474
= 11475 10984
= 11474 1
+ 5 11455
+ 10937 11478
+ 17 11460
+ 10962 11480
= 11481 10991
+ 17 10998
+ 10965 25
= 11483 11484
spec 10578 10940 10579
spec 11485 10936 11486
refl 11479
law 11488
subst 11482 11478 11368 11487 11489
+ 17 10991
+ 10962 25
= 11491 11492
spec 10578 10937 10579
spec 11493 11455 11494
subst 11477 11479 11369 11490 11495
refl 11473
law 11497
subst 11476 11472 11369 11496 11498
+ 17 10984
+ 10960 25
= 11500 11501
spec 10578 10935 10579
spec 11502 11456 11503
subst 11471 11473 11370 11499 11504
refl 11467
law 11506
subst 11470 11466 11370 11505 11507
+ 17 10977
+ 10958 25
= 11509 11510
spec 10578 64 10579
spec 11511 11457 11512
subst 11465 11467 11371 11508 11513
+ 10936 11449
+ 5 11515
+ 10961 11452
+ 17 11517
= 11518 25
= 11517 1
+ 10936 11448
+ 64 11521
+ 10961 11451
+ 10958 11523
= 11524 10977
= 11523 1
+ 10936 11122
+ 10935 11527
+ 10961 11124
+ 10960 11529
= 11530 10984
= 11529 1
+ 10936 10940
+ 10937 11533
+ 10961 10965
+ 10962 11535
= 11536 10991
spec 11015 10940 11016
refl 11534
law 11539
subst 11537 11533 11455 11538 11540
+ 10961 10991
+ 10962 11013
= 11542 11543
+ 10170 8
+ 10170 1
+ 5 11546
= 11545 11547
all 11548
spec 34 10936 1502
spec 11549 10937 11550
spec 11544 10940 11551
subst 11532 11534 11456 11541 11552
refl 11528
law 11554
subst 11531 11527 11456 11553 11555
+ 10961 10984
+ 10960 11013
= 11557 11558
spec 11549 10935 11550
spec 11559 11122 11560
subst 11526 11528 11457 11556 11561
refl 11522
law 11563
subst 11525 11521 11457 11562 11564
+ 10961 10977
+ 10958 11013
= 11566 11567
spec 11549 64 11550
spec 11568 11448 11569
subst 11520 11522 11458 11565 11570
refl 11516
law 11572
subst 11519 11515 11458 11571 11573
+ 11373 1
+ 17 11013
= 11575 11576
spec 10242 10936 10243
spec 11577 11449 11578
subst 11454 11516 11459 11574 11579
subst 11454 11459 11371 11514 11580
* 51 11001
* 11440 11001
+ 11582 11583
* 51 11373
* 11444 11373
+ 11585 11586
= 11587 1
+ 11001 11583
+ 11373 11586
= 11590 11575
= 11586 1
+ 10935 10940
+ 11326 11593
+ 10960 10965
+ 11328 11595
= 11596 1
+ 10937 11593
+ 64 11598
+ 10962 11595
+ 10958 11600
= 11601 10977
+ 10962 10984
+ 10960 10991
= 11603 11604
+ 11052 1
+ 5 11606
= 11055 11607
all 11608
spec 34 10937 1502
spec 11609 10935 11610
spec 11605 10940 11611
refl 11599
law 11613
subst 11602 11598 11448 11612 11614
spec 11331 11593 11332
subst 11597 11599 11449 11615 11616
* 5151 11001
+ 11336 11618
* 5 11373
* 11443 11373
+ 11620 11621
= 11622 1
+ 11326 11618
+ 11328 11621
= 11625 11329
= 11621 1
* 5151 5
* 5151 10936
+ 11628 11629
* 11443 17
* 11443 10961
+ 11631 11632
= 11633 1
+ 10935 11629
+ 10960 11632
= 11636 10984
= 11632 1
* 117 10936
* 1 11639
* 132 10961
* 5 11641
= 11642 59
= 11641 1
* 353 117
* 946 132
= 11646 7322
refl 11645
law 11648
subst 11647 353 10936 11345 11649
= 1 11646
* 946 1
* 132 243
= 11652 11653
all 10821
spec 86 117 1502
spec 11655 17 11656
spec 11654 117 11657
subst 11651 11645 11639 11658 11649
subst 11644 11645 11177 11650 11659
subst 11644 11177 10939 11191 11660
refl 11640
law 11662
subst 11643 11639 10939 11661 11663
* 11443 1
* 5 795
= 11665 11666
spec 85 117 10806
spec 11667 10936 11668
subst 11638 11640 10940 11664 11669
refl 11635
law 11671
subst 11637 11629 10940 11670 11672
+ 1 11632
= 11633 11674
= 11631 1
* 1 153
* 5 151
= 11678 59
spec 7323 5 7324
refl 11677
law 11681
subst 11679 153 10934 11680 11682
spec 11667 5 11668
subst 11676 11677 10935 11683 11684
refl 11630
law 11686
subst 11675 11628 10935 11685 11687
subst 11634 11635 11593 11673 11688
* 11443 25
+ 11631 11665
= 11690 11691
* 17 369
* 11693 8
* 11693 5
* 11693 1
+ 11695 11696
= 11694 11697
all 11698
spec 74 5151 1502
spec 11699 5 11700
spec 11692 10936 11701
subst 11627 11630 11593 11689 11702
refl 11624
law 11704
subst 11626 11618 11593 11703 11705
+ 1 11621
= 11622 11707
refl 11619
law 11709
subst 11708 11336 11326 11341 11710
subst 11623 11624 11594 11706 11711
* 11444 1
+ 59 11665
= 11713 11714
spec 79 5151 10408
spec 11715 11001 11716
subst 11592 11619 11594 11712 11717
subst 11592 11594 11449 11617 11718
refl 11589
law 11720
subst 11591 11583 11449 11719 11721
+ 1 11586
= 11587 11723
= 11585 1
* 51 10936
+ 10778 11726
* 51 10961
+ 9868 11728
= 11729 1
+ 5 11726
+ 17 11728
= 11732 25
spec 56 10936 1502
refl 11731
law 11735
subst 11733 11726 10936 11734 11736
+ 1 11728
= 11729 11738
spec 56 5 1502
refl 11727
law 11741
subst 11739 10778 5 11740 11742
subst 11730 11731 11001 11737 11743
* 51 25
+ 9868 55
= 11745 11746
* 51 8
+ 10778 55
= 11748 11749
all 11750
spec 74 51 1502
spec 11751 5 11752
spec 11747 10936 11753
subst 11725 11727 11001 11744 11754
refl 11584
law 11756
subst 11724 11582 11001 11755 11757
subst 11588 11589 11450 11722 11758
* 11445 1
+ 55 11713
= 11760 11761
spec 10496 11440 10497
spec 11762 11001 11763
subst 11447 11584 11450 11759 11764
subst 11447 11450 11371 11581 11765
* 11441 450
* 11445 947
= 11768 11760
refl 11767
law 11770
subst 11769 450 11001 11349 11771
* 1 947
= 10931 11773
= 671 1
+ 11440 51
+ 11444 51
= 11777 1
+ 51 5151
+ 1 11779
+ 5 221
+ 51 8
= 11781 11782
spec 34 1 1502
spec 33 51 11784
spec 11783 5151 11785
+ 5151 51
+ 1 11787
+ 11443 51
+ 5 11789
= 11790 8
+ 11443 1
+ 1 11443
= 11792 11793
spec 15 5151 1502
spec 11794 51 11795
refl 11788
law 11797
subst 11791 11787 11779 11796 11798
+ 11444 1
+ 5 11792
= 11800 11801
spec 22 5151 10278
spec 11802 51 11803
subst 11778 11788 11780 11799 11804
subst 11778 11780 11441 11786 11805
s 11440
= 1 11777
+ 11440 0
s 11809
+ 11444 0
s 11811
= 11812 198
add0 11440
law 11814
refl 11810
law 11816
subst 11813 11809 11440 11815 11817
addS 11440 0
law 11819
subst 11778 11810 11807 11818 11820
refl 11776
law 11822
subst 11808 11776 11807 11821 11823
= 671 198
= 573 1
* 11097 1
* 10474 5
= 11828 1
+ 55 243
+ 10778 793
= 11831 1
+ 1 243
+ 5 793
= 11834 8
refl 11833
law 11836
subst 11835 243 5151 7325 11837
+ 1 793
= 11831 11839
refl 11830
law 11841
subst 11840 55 1 10866 11842
subst 11832 11833 11440 11838 11843
* 10474 1
+ 55 795
= 11845 11846
spec 10496 117 10497
spec 11847 1 11848
subst 11829 11830 11440 11844 11849
= 573 64
refl 293
law 11852
subst 11851 288 11097 11319 11853
subst 11826 11827 11440 11850 11854
refl 449
law 11856
subst 11825 293 11440 11855 11857
subst 11775 11807 11776 11824 11858
subst 11775 11776 11441 11806 11859
refl 451
law 11861
subst 11774 449 11441 11860 11862
subst 11439 11767 11442 11772 11863
subst 11439 11442 11371 11766 11864
refl 452
law 11866
subst 11438 451 11371 11865 11867
subst 10933 11372 10946 11437 11868
subst 10933 10946 456 11367 11869
gen 11870
gen 11871
gen 11872
gen 11873
mp 461 10930 11874
intro 11875
imp 428 9713
all 11877
imp 11878 89
all 11879
imp 11880 89
imp 209 11881
all 11882
spec 11882 1 1502
spec 97 1 1502
mp 97 11884 11885
intro 11886
imp 292 9713
all 11888
imp 11889 89
all 11890
imp 11891 89
imp 384 11892
imp 11882 11893
all 11894
= 7 0
imp 11896 89
all 11897
imp 11898 89
imp 11899 439
all 11900
imp 11901 89
all 11902
imp 11903 89
imp 102 11904
ind 11882
s 5577
* 11907 1
* 308 0
s 11909
= 11908 11910
imp 11911 89
all 11912
imp 11913 89
imp 11899 11914
all 11915
spec 11902 0 1502
spec 186 1 1502
imp 102 191
imp 8400 11919
spec 6593 0 6594
spec 11920 1 11921
mp 11899 11922 1502
mp 102 11923 5794
mp 185 11918 11924
intro 11925
dne 11926
intro 11927
gen 11928
mp 11916 11917 11929
intro 11930
intro 11931
mp 11905 11906 11932
spec 8943 5 8944
mp 107 11934 8946
mp 384 11935 1502
mp 209 1502 11936
* 2672 17
s 11938
= 9723 11939
imp 11940 89
all 11941
imp 11942 89
imp 5949 11943
all 11944
imp 11945 89
all 11946
imp 11947 89
* 389 5
= 11949 9910
imp 11950 89
all 11951
imp 11952 89
imp 11953 89
all 11954
* 519 5
= 11956 9921
imp 11957 89
all 11958
imp 11959 89
imp 11960 89
all 11961
imp 11962 89
imp 914 11963
imp 2718 11964
imp 8526 11965
imp 1060 11966
imp 5567 8569
imp 234 11968
all 11969
* 690 5
s 9953
= 11971 11972
imp 11973 89
all 11974
imp 11975 89
imp 11976 89
all 11977
imp 11978 89
imp 384 11979
imp 8658 11980
imp 11970 11981
imp 1513 11982
all 11983
= 59 695
imp 11985 89
all 11986
imp 11987 89
imp 368 11988
imp 234 11989
all 11990
* 7840 5
* 1231 1
s 11993
= 11992 11994
imp 11995 89
all 11996
imp 11997 89
imp 11998 89
all 11999
imp 12000 89
imp 384 12001
imp 380 12002
imp 11991 12003
imp 1571 12004
all 12005
all 12006
spec 405 117 1502
spec 12007 17 12008
spec 11984 17 12009
spec 11967 5 12010
mp 364 12011 1502
mp 376 12012 1502
mp 6738 12013 6778
mp 865 12014 1502
* 1370 17
s 12016
= 10087 12017
imp 12018 89
all 12019
imp 12020 89
imp 5964 12021
all 12022
imp 12023 89
all 12024
imp 12025 89
= 7 1353
imp 12027 89
all 12028
imp 12029 89
* 8803 1
* 1794 17
s 12032
= 12031 12033
imp 12034 89
all 12035
imp 12036 89
imp 12030 12037
all 12038
imp 12039 89
all 12040
imp 12041 89
* 132 12017
+ 12043 17
* 1370 12044
s 12045
= 10087 12046
imp 12047 89
all 12048
imp 12049 89
imp 5964 12050
all 12051
* 17 9910
+ 12053 1
spec 12040 12054 1502
* 7840 1
= 12056 5
imp 12057 89
all 12058
imp 12059 89
s 10162
* 9772 12061
* 117 12061
+ 12063 5
* 2672 12064
s 12065
= 1 12046
* 1370 1
s 12068
* 132 12069
+ 12070 1
* 1370 12071
s 12072
* 10061 12069
= 12073 12074
* 1794 1
s 12076
* 5 12077
+ 12078 1
* 1794 12079
s 12080
* 1794 5
s 12082
* 12083 12077
= 12081 12084
all 12085
spec 416 2672 1502
spec 12086 117 12087
spec 12075 5 12088
refl 12066
law 12090
subst 12067 12066 12062 12089 12091
imp 1588 89
* 10061 12017
= 10087 12094
imp 12095 89
all 12096
imp 12097 89
* 1794 369
s 12099
= 12056 12100
imp 12101 89
all 12102
imp 12103 89
* 12100 5
= 12056 12105
imp 12106 89
all 12107
imp 12108 89
imp 12104 12109
= 10013 17
imp 12111 89
all 12112
imp 12113 89
= 10013 69
imp 12115 89
all 12116
imp 12117 89
imp 12114 12118
all 12119
* 198 517
s 12121
spec 254 12122 1502
spec 12120 9772 12123
spec 12110 12061 12124
= 12031 12100
imp 12126 89
all 12127
imp 12128 89
imp 1534 12129
spec 12130 1 1502
spec 214 132 9667
spec 257 1 1502
spec 256 132 12133
mp 5964 12134 1502
mp 2641 12132 12135
mp 12093 12136 1502
mp 955 12131 12137
mp 10091 12125 12138
mp 12098 1502 12139
intro 12140
* 1794 117
s 12142
* 12100 12143
= 12031 12144
imp 12145 89
all 12146
imp 12147 89
subst 1247 1 132 1502 2974
* 1353 695
s 12150
* 12151 1
= 12152 5
imp 12153 89
all 12154
imp 12155 89
* 12061 9772
= 1 12094
* 10061 1
* 1 10061
= 12159 12160
spec 66 9772 1502
spec 12161 12061 12162
refl 12062
law 12164
subst 12158 12062 12157 12163 12165
* 568 524
s 12167
* 12168 1
= 12169 12017
imp 12170 89
all 12171
imp 12172 89
= 12152 12143
imp 12174 89
all 12175
imp 12176 89
* 12143 5
= 12152 12178
imp 12179 89
all 12180
imp 12181 89
imp 12177 12182
* 1777 1236
s 12184
* 12185 1
= 12186 17
imp 12187 89
all 12188
imp 12189 89
= 12186 69
imp 12191 89
all 12192
imp 12193 89
imp 12190 12194
all 12195
* 566 517
s 12197
spec 254 12198 1502
spec 12196 12061 12199
spec 12183 9772 12200
* 12198 17
= 12202 12061
spec 12171 17 1502
mp 12203 12204 1502
intro 12205
mp 12173 12201 12206
subst 12156 12157 12062 12166 12207
subst 12148 132 1 12149 12208
mp 12098 1502 12209
intro 12210
mp 12093 12141 12211
intro 12212
dne 12213
subst 12060 12062 12066 12092 12214
intro 12215
gen 12216
mp 12052 12055 12217
intro 12218
mp 12042 1502 12219
intro 12220
gen 12221
mp 11952 1502 12222
intro 12223
dne 12224
mp 12026 1502 12225
intro 12226
gen 12227
mp 11955 12015 12228
intro 12229
dne 12230
mp 11948 1502 12231
intro 12232
gen 12233
mp 11880 11937 12234
intro 12235
dne 12236
intro 12237
intro 12238
gen 12239
mp 11895 11933 12240
mp 11883 11887 12241
intro 12242
intro 12243
gen 12244
gen 12245
mp 448 11876 12246
intro 12247
s 153
* 17 12249
+ 12250 5
* 117 12251
s 12252
= 12253 1
* 17 17
* 5 12255
* 1 12256
+ 5147 10958
+ 12257 12258
+ 51 12259
s 353
* 12261 12249
= 1 12262
= 12262 1
+ 51 10958
+ 51 5147
* 12265 12266
+ 51 10936
+ 51 10934
* 12268 12269
= 12270 1
+ 12257 10958
+ 12266 12272
* 5 10939
+ 12274 10936
+ 12269 12275
= 12276 1
+ 5147 12272
+ 51 12278
+ 10934 12275
+ 51 12280
= 12281 221
+ 12274 1
+ 10934 12283
+ 10934 1
+ 12274 12285
= 12284 12286
+ 10959 8
+ 10959 1
+ 5 12289
= 12288 12290
all 12291
spec 34 5147 1502
spec 12292 12257 12293
spec 12287 10958 12294
refl 12279
law 12296
subst 12282 12278 12259 12295 12297
+ 12269 1
+ 51 12285
= 12299 12300
+ 10492 1
= 12302 11782
all 12303
spec 23 51 1502
spec 12304 5147 12305
spec 12301 12272 12306
subst 12277 12279 12260 12298 12307
* 51 12266
* 10958 12266
+ 12309 12310
* 51 12269
* 10936 12269
+ 12312 12313
= 12314 1
+ 12266 12310
+ 12269 12313
= 12317 12299
= 12313 1
+ 10958 12257
+ 10936 1
+ 1 10936
= 12321 12322
spec 15 10958 1502
spec 12323 12257 12324
* 10958 5147
+ 11249 12326
* 10936 51
* 10936 10934
+ 12328 12329
= 12330 1
+ 10958 12326
+ 10936 12329
= 12333 12321
= 12329 1
* 1 12255
* 5 12336
* 5 10938
* 17 12338
= 12339 1
* 64 12255
spec 11258 12255 11259
* 59 12255
* 69 10938
* 1 10938
= 12344 12345
= 70 5147
spec 66 5 1502
spec 12347 1 12348
refl 12343
law 12350
subst 12346 59 64 12349 12351
= 1 12344
* 153 1
* 117 59
= 12354 12355
all 12356
spec 86 5 1502
spec 12357 1 12358
spec 84 12255 12359
subst 12353 12343 12337 12360 12351
subst 12340 12343 12341 12352 12361
subst 12340 12341 12257 12342 12362
* 17 5147
* 5 12364
* 117 10934
* 17 12366
= 12367 70
= 12366 1
* 5147 17
* 10934 1
* 5 243
= 12371 12372
spec 85 17 10806
spec 12373 17 12374
* 70 17
* 153 117
= 12377 5151
refl 12376
law 12379
subst 12378 70 5147 5154 12380
= 1 12377
spec 11188 1 11189
spec 12356 17 12383
subst 12382 12376 12364 12384 12380
subst 12369 12376 12370 12381 12385
subst 12369 12370 12336 12375 12386
refl 12365
law 12388
subst 12368 12364 12336 12387 12389
* 17 243
= 11276 12391
spec 12357 17 12358
spec 12392 5147 12393
subst 12335 12365 12337 12390 12394
subst 12335 12337 12257 12363 12395
refl 12332
law 12397
subst 12334 12326 12257 12396 12398
+ 1 12329
= 12330 12400
spec 53 10958 1502
refl 12327
law 12403
subst 12401 11249 10958 12402 12404
subst 12331 12332 12320 12399 12405
* 10936 221
+ 12328 11276
= 12407 12408
* 10961 8
* 10961 5
+ 12411 11182
= 12410 12412
all 12413
spec 74 10958 1502
spec 12414 51 12415
spec 12409 5147 12416
subst 12319 12327 12320 12406 12417
subst 12319 12320 12272 12325 12418
refl 12316
law 12420
subst 12318 12310 12272 12419 12421
+ 1 12313
= 12314 12423
= 12312 1
* 51 51
* 51 5147
+ 12426 12427
* 51 10934
+ 12426 12429
= 12430 1
+ 51 12427
+ 51 12429
= 12433 221
spec 56 5147 1502
refl 12432
law 12436
subst 12434 12427 5147 12435 12437
+ 1 12429
= 12430 12439
spec 56 51 1502
refl 12428
law 12442
subst 12440 12426 51 12441 12443
subst 12431 12432 12266 12438 12444
* 51 221
+ 12426 55
= 12446 12447
spec 11751 51 11752
spec 12448 5147 12449
subst 12425 12428 12266 12445 12450
refl 12311
law 12452
subst 12424 12309 12266 12451 12453
subst 12315 12316 12273 12422 12454
* 12268 1
+ 55 11276
= 12456 12457
spec 10496 10958 10497
spec 12458 12266 12459
subst 12271 12311 12273 12455 12460
subst 12271 12273 12260 12308 12461
* 12265 407
* 12268 12249
= 12464 12456
= 12249 1
+ 5147 51
+ 1 10934
= 12285 12468
spec 15 5147 1502
spec 12469 51 12470
s 5147
+ 10934 51
= 1 12473
= 12473 1
+ 5147 0
s 12476
+ 10934 0
s 12478
= 12479 198
add0 5147
law 12481
refl 12477
law 12483
subst 12480 12476 5147 12482 12484
addS 5147 0
law 12486
subst 12475 12477 12472 12485 12487
refl 12467
law 12489
subst 12474 12467 12472 12488 12490
= 12249 198
refl 407
law 12493
subst 12492 70 5147 5154 12494
subst 12466 12472 12467 12491 12495
subst 12466 12467 12266 12471 12496
refl 12463
law 12498
subst 12465 407 12266 12497 12499
* 1 12249
= 12262 12501
= 12261 1
+ 10958 51
spec 12323 51 12324
s 10958
+ 10936 51
= 1 12507
= 12507 1
+ 10958 0
s 12510
+ 10936 0
s 12512
= 12513 198
add0 10958
law 12515
refl 12511
law 12517
subst 12514 12510 10958 12516 12518
addS 10958 0
law 12520
subst 12509 12511 12506 12519 12521
refl 12504
law 12523
subst 12508 12504 12506 12522 12524
= 12261 198
spec 5152 5 5153
refl 412
law 12528
subst 12526 69 10958 12527 12529
subst 12503 12506 12504 12525 12530
subst 12503 12504 12265 12505 12531
refl 413
law 12533
subst 12502 412 12265 12532 12534
subst 12264 12463 12267 12500 12535
subst 12264 12267 12260 12462 12536
subst 12263 413 12260 12537 12534
+ 12259 51
+ 10934 10936
+ 12274 12540
+ 12541 51
= 12542 1
+ 51 12258
+ 12257 12544
+ 12274 221
+ 51 12283
= 12546 12547
* 17 10964
+ 12549 8
+ 12549 1
+ 5 12551
= 12550 12552
all 12553
spec 34 12257 1502
spec 12554 51 12555
spec 12548 12258 12556
+ 12258 51
+ 12257 12558
+ 12540 51
+ 12274 12560
= 12561 12283
= 12560 1
+ 5147 12265
+ 10934 221
= 12565 12300
spec 12292 51 12293
spec 12566 10958 12567
+ 5147 12504
+ 10934 12507
= 12570 12285
refl 12569
law 12572
subst 12571 12504 12265 12505 12573
+ 12540 1
+ 10934 12321
= 12575 12576
+ 10959 5
+ 12578 1
= 12579 12288
all 12580
spec 23 5147 1502
spec 12581 10958 12582
spec 12577 51 12583
subst 12563 12569 12564 12574 12584
subst 12563 12564 12544 12568 12585
refl 12559
law 12587
subst 12562 12558 12544 12586 12588
+ 12541 1
+ 12274 12575
= 12590 12591
+ 12549 5
+ 12593 1
= 12594 12550
all 12595
spec 23 12257 1502
spec 12596 12258 12597
spec 12592 51 12598
subst 12543 12559 12545 12589 12599
subst 12543 12545 12260 12557 12600
s 12259
= 1 12542
+ 12259 0
s 12604
+ 12541 0
s 12606
= 12607 198
add0 12259
law 12609
refl 12605
law 12611
subst 12608 12604 12259 12610 12612
addS 12259 0
law 12614
subst 12543 12605 12602 12613 12615
refl 12539
law 12617
subst 12603 12539 12602 12616 12618
= 12253 198
= 12252 1
* 1 10958
+ 12622 5
+ 1 12623
* 17 12624
* 5 10936
+ 12626 17
+ 5 12627
* 117 12628
= 12629 1
* 17 12623
+ 70 12631
* 117 12627
+ 153 12633
= 12634 1
+ 5147 12631
+ 10934 12633
= 12637 12285
= 12633 1
* 17 12622
+ 12640 69
* 117 12626
+ 12642 353
= 12643 1
+ 12257 69
+ 12274 353
= 12646 12283
refl 12645
law 12648
subst 12647 69 10958 12527 12649
+ 1 353
= 12643 12651
= 12642 1
* 17 10958
* 1 12654
* 5 11639
= 12656 59
= 11639 1
* 10958 17
spec 12392 17 12393
* 69 17
= 11645 5151
refl 12661
law 12663
subst 12662 69 10958 12527 12664
= 1 11645
* 353 1
* 117 70
= 12667 12668
spec 11188 5 11189
spec 12669 17 12670
subst 12666 12661 12654 12671 12664
subst 12658 12661 12659 12665 12672
subst 12658 12659 12256 12660 12673
refl 12655
law 12675
subst 12657 12654 12256 12674 12676
* 5147 10958
spec 12373 10958 12374
* 70 10958
* 153 10936
= 12681 10937
refl 12680
law 12683
subst 12682 70 5147 5154 12684
= 1 12681
spec 12356 10958 12383
subst 12686 12680 12640 12687 12684
subst 12653 12680 12678 12685 12688
subst 12653 12678 12655 12679 12689
subst 12653 12655 12257 12677 12690
refl 12641
law 12692
subst 12652 12640 12257 12691 12693
subst 12644 12645 12272 12650 12694
+ 12626 1
* 117 12696
+ 12642 243
= 12697 12698
spec 11155 12622 11156
spec 12699 5 12700
subst 12639 12641 12272 12695 12701
refl 12636
law 12703
subst 12638 12631 12272 12702 12704
+ 1 12633
= 12634 12706
refl 12632
law 12708
subst 12707 70 5147 5154 12709
subst 12635 12636 12278 12705 12710
spec 11155 1 11156
spec 10344 12623 12712
subst 12630 12632 12278 12711 12713
subst 12630 12278 12259 12295 12714
= 12252 243
= 12251 1
+ 12623 1
+ 12627 5
= 12719 1
+ 12622 13
+ 12626 8
+ 5 12696
= 12722 12723
* 17 10961
+ 12725 8
+ 12725 1
+ 5 12727
= 12726 12728
all 12729
spec 34 12622 1502
spec 12730 1 12731
spec 12724 5 12732
+ 12622 8
+ 12626 18
= 12735 12696
refl 12734
law 12737
subst 12736 8 13 7382 12738
+ 12627 1
+ 12626 25
= 12740 12741
+ 12725 5
+ 12743 1
= 12744 12726
all 12745
spec 23 12622 1502
spec 12746 5 12747
spec 12742 1 12748
subst 12720 12734 12721 12739 12749
subst 12720 12721 12624 12733 12750
= 12251 13
= 12250 1
* 5 12266
* 17 12269
= 12755 1
+ 5 12622
spec 5160 12622 5161
* 5 5147
+ 10328 12759
* 17 10934
+ 10331 12761
= 12762 1
+ 5 12759
+ 17 12761
= 12765 25
= 12761 1
* 64 17
spec 11258 17 11259
* 59 17
* 69 117
= 12771 5151
refl 12770
law 12773
subst 12772 59 64 12349 12774
= 1 12771
spec 84 17 12359
subst 12776 12770 12759 12777 12774
subst 12767 12770 12768 12775 12778
subst 12767 12768 12622 12769 12779
refl 12764
law 12781
subst 12766 12759 12622 12780 12782
+ 1 12761
= 12762 12784
refl 12760
law 12786
subst 12785 10328 5 10354 12787
subst 12763 12764 12757 12783 12788
spec 10361 5147 10362
subst 12756 12760 12757 12789 12790
subst 12756 12757 12623 12758 12791
= 12250 70
refl 408
law 12794
subst 12793 407 12266 12497 12795
subst 12753 12754 12623 12792 12796
refl 409
law 12798
subst 12752 408 12623 12797 12799
subst 12717 12718 12624 12751 12800
refl 410
law 12802
subst 12716 409 12624 12801 12803
subst 12621 12625 12259 12715 12804
refl 411
law 12806
subst 12620 410 12259 12805 12807
subst 12254 12602 12539 12619 12808
subst 12254 12539 12260 12601 12809
subst 12254 12260 413 12538 12810
gen 12811
gen 12812
gen 12813
mp 417 12248 12814
intro 12815
* 8217 5
* 12198 1
s 12818
= 12817 12819
imp 12820 89
all 12821
imp 12822 89
imp 12823 89
all 12824
imp 12825 89
= 58 369
imp 12827 89
all 12828
spec 8525 198 1502
spec 225 1 1502
mp 225 12830 12831
= 118 132
imp 12833 89
all 12834
imp 12835 89
spec 6585 117 6595
+ 198 5
= 12838 17
spec 426 5 1502
+ 6 17
= 12841 1
+ 51 13
+ 173 5
= 1 12844
= 12844 1
+ 51 17
+ 12847 5
= 12848 1
+ 51 18
= 12850 221
refl 11782
law 12852
subst 12851 8 13 7382 12853
+ 12847 1
+ 51 25
= 12855 12856
spec 12304 5 12305
spec 12857 1 12858
subst 12849 11782 12843 12854 12859
= 12844 13
= 173 1
+ 5 51
spec 5160 51 5161
+ 17 51
= 1 12865
= 12865 1
s 6967
s 4899
= 12869 198
refl 12868
law 12871
subst 12870 6967 5 6970 12872
addS 5 0
law 12874
subst 12867 12868 6 12873 12875
refl 12863
law 12877
subst 12866 12863 6 12876 12878
subst 12862 12863 10492 12864 12879
refl 7
law 12881
subst 12861 6 10492 12880 12882
subst 12846 12302 12843 12860 12883
subst 12845 7 12843 12884 12882
+ 221 5
spec 12304 1 12305
spec 12303 5 12887
= 12841 42
= 6 1
+ 1 51
spec 15 1 1502
spec 14 51 12892
= 1 12863
= 12863 1
+ 1 0
s 12896
= 12868 198
add0 1
law 12899
refl 12897
law 12901
subst 12898 12896 1 12900 12902
addS 1 0
law 12904
subst 12895 12897 198 12903 12905
refl 12891
law 12907
subst 12894 12891 198 12906 12908
subst 12890 12891 221 12893 12909
refl 12838
law 12911
subst 12889 198 221 12910 12912
subst 12842 12886 12843 12888 12913
subst 12842 12843 7 12885 12914
subst 12842 7 17 1502 12915
mp 12839 12840 12916
intro 12917
mp 428 12837 12918
mp 12836 12919 1502
mp 914 12832 12920
* 1180 5
s 12169
= 12922 12923
imp 12924 89
all 12925
imp 12926 89
imp 12927 89
all 12928
imp 12929 89
* 8217 1
* 8216 8216
* 8216 12932
s 12933
= 12931 12934
imp 12935 89
all 12936
= 221 8216
imp 12938 89
all 12939
imp 12940 89
spec 351 385 1502
= 221 573
imp 12943 89
all 12944
imp 12945 89
imp 234 12946
imp 5506 12947
spec 241 173 1502
spec 12948 369 12949
mp 5502 12950 9889
mp 1513 12951 1502
mp 12941 12942 12952
* 2657 5
s 12152
= 12954 12955
imp 12956 89
all 12957
imp 12958 89
imp 12959 89
all 12960
imp 12961 89
* 566 17
* 566 1179
* 12963 12964
+ 12965 5
* 1180 12966
= 12967 12923
imp 12968 89
all 12969
imp 12970 89
* 288 8216
* 5603 12972
+ 12973 1
spec 12960 12974 1502
* 8217 12974
* 12198 12973
s 12977
= 12976 12978
spec 12969 12973 1502
= 12967 1
* 8217 12973
+ 12982 12931
* 1180 12965
+ 12984 12922
= 12985 1
+ 12982 12934
* 1179 1179
* 1179 12988
s 12989
+ 12984 12990
= 12991 1
* 518 12973
s 12993
+ 12982 12994
* 8573 12965
s 12996
+ 12984 12997
= 12998 1
+ 8217 518
* 13000 12973
s 13001
+ 1180 8573
* 13003 12965
s 13004
* 1 12965
s 13006
= 13005 13007
= 1 12168
= 12168 1
+ 288 173
* 13011 517
s 13012
+ 566 288
* 13014 524
s 13015
= 13016 1
+ 8216 518
s 13018
= 1 13003
+ 1180 1
+ 1179 1
s 13022
= 13021 13023
spec 11 8216 1502
spec 13024 518 13025
refl 13000
law 13027
subst 13020 13000 13019 13026 13028
= 13016 198
* 13014 1
+ 576 293
= 13031 13032
+ 568 5
* 13034 1
+ 9148 59
= 13035 13036
all 13037
spec 80 288 1502
spec 13038 173 13039
spec 13033 517 13040
refl 13013
law 13042
subst 13030 13012 13018 13041 13043
subst 13017 13019 13000 13029 13044
s 6086
= 12168 13046
+ 288 17
s 13048
= 1 13014
addS 288 17
law 13051
refl 13011
law 13053
subst 13050 13011 13049 13052 13054
= 568 198
+ 566 117
= 1 13057
refl 13048
law 13059
subst 13058 13048 132 1502 13060
refl 566
law 13062
subst 13056 132 13048 13061 13063
subst 10503 13049 13011 13055 13064
refl 12198
law 13066
subst 13047 566 13011 13065 13067
subst 13010 13013 13000 13045 13068
subst 13009 12198 13000 13069 13067
refl 13002
law 13071
subst 13008 13000 12198 13070 13072
+ 12982 12993
s 13074
+ 12984 12996
s 13076
= 13077 198
= 1 13004
* 13003 1
* 1180 1
* 8573 1
+ 13081 13082
= 13080 13083
+ 2657 5
* 13085 1
* 2657 1
+ 13087 59
= 13086 13088
all 13089
spec 80 8217 1502
spec 13090 518 13091
spec 13084 12973 13092
refl 13001
law 13094
subst 13079 13001 13074 13093 13095
refl 13075
law 13097
subst 13078 13074 13001 13096 13098
addS 12982 12993
law 13100
subst 12999 13075 13002 13099 13101
subst 12999 13002 12978 13073 13102
+ 12984 198
= 12991 13104
= 1 12996
= 12996 1
* 173 5603
* 517 12972
* 13108 13109
* 524 12964
* 1 13111
= 13112 12989
* 288 12963
= 1 13114
= 13114 1
* 288 5589
* 288 17
* 566 13118
= 13119 576
refl 13117
law 13121
subst 13120 5589 517 1502 13122
+ 12626 10934
+ 10958 13124
+ 5 13125
= 1 13119
= 13119 1
+ 5 10958
* 11097 13129
* 10474 10941
= 13131 1
+ 13129 13124
+ 10941 1
+ 17 12321
= 13134 13135
spec 10242 10958 10243
spec 13136 13124 13137
* 51 13129
* 117 13129
+ 13139 13140
* 51 10941
* 132 10941
+ 13142 13143
= 13144 1
+ 13129 13140
+ 10941 13143
= 13147 13134
= 13143 1
+ 10934 12626
+ 1 10959
= 12289 13151
spec 15 10934 1502
spec 13152 12626 13153
* 117 10958
+ 153 13155
* 132 10936
+ 151 13157
= 13158 1
+ 10934 13155
+ 10959 13157
= 13161 12289
= 13157 1
* 5 353
* 17 946
= 13165 70
refl 13164
law 13167
subst 13166 353 10936 11345 13168
* 10934 17
* 10959 1
* 17 795
= 13171 13172
spec 12357 117 12358
spec 13173 17 13174
* 153 17
* 151 117
= 13177 5151
refl 13176
law 13179
subst 13178 153 10934 11680 13180
= 1 13177
* 151 1
* 132 70
= 13183 13184
spec 11655 5 11656
spec 13185 17 13186
subst 13182 13176 13155 13187 13180
subst 13163 13176 13170 13181 13188
subst 13163 13170 13164 13175 13189
subst 13163 13164 12626 13169 13190
refl 13160
law 13192
subst 13162 13155 12626 13191 13193
+ 1 13157
= 13158 13195
refl 13156
law 13197
subst 13196 153 10934 11680 13198
subst 13159 13160 13150 13194 13199
* 132 25
+ 151 795
= 13201 13202
* 369 8
+ 767 770
= 13204 13205
all 13206
spec 74 117 1502
spec 13207 5 13208
spec 13203 10958 13209
subst 13149 13156 13150 13200 13210
subst 13149 13150 13124 13154 13211
refl 13146
law 13213
subst 13148 13140 13124 13212 13214
+ 1 13143
= 13144 13216
= 13142 1
* 51 10958
+ 10778 13219
+ 9868 11726
= 13221 1
+ 5 13219
+ 17 11726
= 13224 25
spec 56 10958 1502
refl 13223
law 13227
subst 13225 13219 10958 13226 13228
+ 1 11726
= 13221 13230
refl 13220
law 13232
subst 13231 10778 5 11740 13233
subst 13222 13223 13129 13229 13234
spec 11747 10958 11753
subst 13218 13220 13129 13235 13236
refl 13141
law 13238
subst 13217 13139 13129 13237 13239
subst 13145 13146 13133 13215 13240
spec 11847 13129 11848
subst 13132 13141 13133 13241 13242
subst 13132 13133 13126 13138 13243
* 11097 5589
* 10474 13118
= 13246 11845
= 13118 1
* 12847 5
* 11097 17
= 13250 1
+ 10778 69
+ 9868 353
= 13253 1
+ 5 69
+ 17 353
= 13256 25
refl 13255
law 13258
subst 13257 69 10958 12527 13259
= 13253 12651
refl 13252
law 13262
subst 13261 10778 5 11740 13263
subst 13254 13255 13129 13260 13264
= 11827 11830
spec 10496 17 10497
spec 13266 5 13267
subst 13251 13252 13129 13265 13268
= 13118 5147
= 288 1
spec 6158 51 6159
= 1 11304
= 11304 1
= 11308 198
refl 12869
law 13276
subst 13275 4899 17 4901 13277
addS 17 0
law 13279
subst 13274 12869 173 13278 13280
refl 12865
law 13282
subst 13273 12865 173 13281 13283
subst 13271 12865 12847 13272 13284
refl 5589
law 13286
subst 13270 173 12847 13285 13287
subst 13248 13249 13129 13269 13288
refl 13245
law 13290
subst 13247 5589 13129 13289 13291
* 1 13118
= 13119 13293
subst 13294 288 11097 11319 13122
subst 13128 13245 13130 13292 13295
subst 13128 13130 13126 13244 13296
subst 13127 13117 13126 13297 13122
+ 5 10934
* 12847 13299
+ 17 10959
* 11097 13301
= 13302 1
+ 10958 12626
+ 13299 13304
+ 10936 12725
+ 13301 13306
= 13307 1
+ 10934 13304
+ 5 13309
+ 10959 13306
+ 17 13311
= 13312 25
= 13311 1
+ 10958 13150
+ 10959 12725
+ 10936 13316
= 13317 12321
refl 13315
law 13319
subst 13318 13150 13124 13154 13320
+ 10959 12321
+ 10936 12289
= 13322 13323
+ 11068 8
+ 11068 1
+ 5 13326
= 13325 13327
all 13328
spec 34 10934 1502
spec 13329 10958 13330
spec 13324 12626 13331
subst 13314 13315 13125 13321 13332
refl 13310
law 13334
subst 13313 13309 13125 13333 13335
+ 13301 1
+ 17 12289
= 13337 13338
spec 10242 10934 10243
spec 13339 13304 13340
subst 13308 13310 13126 13336 13341
* 51 13299
* 17 13299
+ 13343 13344
* 51 13301
* 117 13301
+ 13346 13347
= 13348 1
+ 13299 13344
+ 13301 13347
= 13351 13337
= 13347 1
+ 69 12761
* 117 10959
+ 353 13355
= 13356 1
+ 10958 12761
+ 10936 13355
= 13359 12321
= 13355 1
* 10958 117
spec 12392 117 12393
* 353 132
= 13364 7322
refl 12771
law 13366
subst 13365 69 10958 12527 13367
= 1 13364
spec 12669 117 12670
subst 13369 12771 12761 13370 13367
subst 13361 12771 13362 13368 13371
subst 13361 13362 12626 13363 13372
refl 13358
law 13374
subst 13360 12761 12626 13373 13375
+ 1 13355
= 13356 13377
refl 13354
law 13379
subst 13378 69 10958 12527 13380
subst 13357 13358 13304 13376 13381
* 117 25
+ 353 243
= 13383 13384
spec 11155 5 11156
spec 13385 10934 13386
subst 13353 13354 13304 13382 13387
refl 13350
law 13389
subst 13352 13344 13304 13388 13390
+ 1 13347
= 13348 13392
= 13346 1
+ 10778 12429
* 51 10959
+ 9868 13396
= 13397 1
+ 5 12429
+ 17 13396
= 13400 25
spec 56 10934 1502
refl 13399
law 13403
subst 13401 12429 10934 13402 13404
+ 1 13396
= 13397 13406
refl 13395
law 13408
subst 13407 10778 5 11740 13409
subst 13398 13399 13299 13405 13410
spec 11747 10934 11753
subst 13394 13395 13299 13411 13412
refl 13345
law 13414
subst 13393 13343 13299 13413 13415
subst 13349 13350 13305 13391 13416
spec 13266 13299 13267
subst 13303 13345 13305 13417 13418
subst 13303 13305 13126 13342 13419
* 12847 5603
* 11097 12963
= 13422 11827
= 12963 1
* 11097 5
* 10474 17
= 13426 1
+ 10778 153
+ 9868 151
= 13429 1
+ 5 153
+ 17 151
= 13432 25
refl 13431
law 13434
subst 13433 153 10934 11680 13435
+ 1 151
= 13429 13437
refl 13428
law 13439
subst 13438 10778 5 11740 13440
subst 13430 13431 13299 13436 13441
spec 11847 5 11848
subst 13427 13428 13299 13442 13443
= 12963 5147
refl 5603
law 13446
subst 13445 288 11097 11319 13447
subst 13424 13425 13299 13444 13448
refl 13421
law 13450
subst 13423 5603 13299 13449 13451
* 1 12963
= 13114 13453
refl 13108
law 13455
subst 13454 173 12847 13285 13456
subst 13116 13421 13300 13452 13457
subst 13116 13300 13126 13420 13458
subst 13116 13126 13117 13298 13459
subst 13116 13117 8216 13123 13460
subst 13115 13108 8216 13461 13456
* 1179 1
= 13463 12989
= 1 13111
= 13111 1
* 517 288
* 13467 8216
* 524 566
* 13469 1179
* 1 1179
= 13470 13471
= 1549 6086
spec 66 517 1502
spec 13473 288 13474
refl 13468
law 13476
subst 13472 13467 8216 13475 13477
= 1 13470
* 13469 1
* 524 576
= 13480 13481
* 1606 1
* 695 59
= 13483 13484
all 13485
spec 86 517 1502
spec 13486 288 13487
spec 13482 8216 13488
subst 13479 13468 13109 13489 13477
subst 13466 13468 12932 13478 13490
refl 13109
law 13492
subst 13465 13109 12932 13491 13493
refl 12933
law 13495
subst 13464 12932 13109 13494 13496
subst 13113 8216 13108 13462 13497
* 12963 1
* 8573 13499
* 13114 1549
= 13500 13501
* 9970 59
* 573 1257
= 13503 13504
all 13505
* 9144 59
* 7824 70
= 13507 13508
all 13509
all 13510
spec 359 173 1502
spec 13511 517 13512
spec 13506 5603 13513
spec 13502 12972 13514
subst 13107 13110 12933 13498 13515
refl 12993
law 13517
subst 13106 12993 12933 13516 13518
refl 12987
law 13520
subst 13105 12933 12993 13519 13521
subst 12992 12995 12978 13103 13522
+ 12984 1
= 12985 13524
refl 12983
law 13526
subst 13525 12931 12934 1502 13527
subst 12986 12987 12978 13523 13528
+ 12965 1
* 1180 13530
+ 12984 13081
= 13531 13532
* 2657 8
+ 12954 13087
= 13534 13535
all 13536
spec 74 8217 1502
spec 13537 12973 13538
spec 13533 1 13539
subst 12981 12983 12978 13529 13540
mp 12979 12980 13541
intro 13542
mp 12971 12975 13543
intro 13544
mp 12962 1502 13545
intro 13546
gen 13547
mp 12937 12953 13548
intro 13549
dne 13550
mp 12930 1502 13551
intro 13552
gen 13553
mp 12829 12921 13554
intro 13555
dne 13556
mp 12826 1502 13557
intro 13558
gen 13559
mp 383 1502 13560
intro 13561
dne 13562
intro 13563
intro 13564
intro 13565
intro 13566
gen 13567
gen 13568
gen 13569
gen 13570
mp 406 12816 13571
intro 13572
* 946 69
= 13574 1
* 117 83
* 117 69
* 132 13577
= 13578 1
* 117 11257
* 151 153
= 1 13581
spec 13185 70 13186
refl 355
law 13584
subst 13582 355 13580 13583 13585
= 13578 795
= 13577 1
* 17 153
= 1 13589
= 13589 1
= 13589 70
refl 11257
law 13593
subst 13592 70 5147 5154 13594
subst 13591 12759 12622 12780 13595
subst 13590 11257 12622 13596 13594
* 17 64
= 13155 1
* 1 69
= 13164 59
refl 13600
law 13602
subst 13601 69 10958 12527 13603
* 5147 5
spec 12373 5 12374
* 70 5
= 13176 5147
refl 13607
law 13609
subst 13608 70 5147 5154 13610
= 1 13176
spec 12356 5 12383
subst 13612 13607 13598 13613 13610
subst 13599 13607 13605 13611 13614
subst 13599 13605 13600 13606 13615
subst 13599 13600 12622 13604 13616
= 13577 243
refl 83
law 13619
subst 13618 59 64 12349 13620
subst 13588 13598 12622 13617 13621
subst 13588 12622 11257 13597 13622
refl 13576
law 13624
subst 13587 83 11257 13623 13625
subst 13579 13580 355 13586 13626
spec 11654 59 11657
subst 13575 13576 355 13627 13628
gen 13629
gen 13630
gen 13631
gen 13632
mp 360 13573 13633
intro 13634
* 17 12255
s 13636
= 5592 13637
imp 13638 89
all 13639
imp 13640 89
s 59
* 6 13642
= 13643 346
spec 13639 13642 1502
s 64
* 198 13646
* 1 1
* 1 13648
s 13649
= 13647 13650
s 6
* 6 5
s 13653
* 13652 13654
= 13655 1
+ 13648 13649
+ 13648 13657
+ 13648 13658
+ 1 13659
+ 1 13660
+ 1 13661
+ 51 13662
+ 51 13663
* 198 198
* 198 13665
s 13666
* 6 6
* 6 13668
s 13669
= 1 13670
= 13670 1
+ 13663 51
+ 344 345
+ 344 13674
+ 344 13675
+ 5 13676
+ 5 13677
+ 5 13678
+ 51 13679
+ 13680 51
= 13681 1
+ 13662 51
+ 51 13683
+ 13679 51
+ 51 13685
= 13686 221
= 13685 1
+ 51 13661
+ 1 13689
spec 11783 13661 11785
+ 13661 51
+ 1 13692
+ 13678 51
+ 5 13694
= 13695 8
= 13694 1
+ 51 13660
+ 1 13698
spec 11783 13660 11785
+ 13660 51
+ 1 13701
+ 13677 51
+ 5 13703
= 13704 8
= 13703 1
+ 51 13659
+ 1 13707
spec 11783 13659 11785
+ 13659 51
+ 1 13710
+ 13676 51
+ 5 13712
= 13713 8
= 13712 1
+ 51 13658
+ 13648 13716
+ 344 221
+ 344 1
+ 51 13719
= 13718 13720
+ 12255 8
+ 12255 1
+ 5 13723
= 13722 13724
all 13725
spec 34 13648 1502
spec 13726 51 13727
spec 13721 13658 13728
+ 13658 51
+ 13648 13730
+ 13675 51
+ 344 13732
= 13733 13719
= 13732 1
+ 51 13657
+ 13648 13736
spec 13721 13657 13728
+ 13657 51
+ 13648 13739
+ 13674 51
+ 344 13741
= 13742 13719
= 13741 1
+ 51 13649
+ 13648 13745
spec 13721 13649 13728
+ 13649 51
+ 13648 13748
+ 345 51
+ 344 13750
= 13751 13719
+ 345 1
+ 1 345
= 13753 13754
spec 15 13649 1502
spec 13755 51 13756
refl 13749
law 13758
subst 13752 13748 13745 13757 13759
+ 13674 1
+ 344 13753
= 13761 13762
+ 12255 5
+ 13764 1
= 13765 13722
all 13766
spec 23 13648 1502
spec 13767 13649 13768
spec 13763 51 13769
subst 13744 13749 13746 13760 13770
subst 13744 13746 13736 13747 13771
refl 13740
law 13773
subst 13743 13739 13736 13772 13774
+ 13675 1
+ 344 13761
= 13776 13777
spec 13767 13657 13768
spec 13778 51 13779
subst 13735 13740 13737 13775 13780
subst 13735 13737 13716 13738 13781
refl 13731
law 13783
subst 13734 13730 13716 13782 13784
+ 13676 1
+ 344 13776
= 13786 13787
spec 13767 13658 13768
spec 13788 51 13789
subst 13715 13731 13717 13785 13790
subst 13715 13717 13707 13729 13791
refl 13711
law 13793
subst 13714 13710 13707 13792 13794
+ 13677 1
+ 5 13786
= 13796 13797
spec 22 13659 10278
spec 13798 51 13799
subst 13706 13711 13708 13795 13800
subst 13706 13708 13698 13709 13801
refl 13702
law 13803
subst 13705 13701 13698 13802 13804
+ 13678 1
+ 5 13796
= 13806 13807
spec 22 13660 10278
spec 13808 51 13809
subst 13697 13702 13699 13805 13810
subst 13697 13699 13689 13700 13811
refl 13693
law 13813
subst 13696 13692 13689 13812 13814
+ 13679 1
+ 5 13806
= 13816 13817
spec 22 13661 10278
spec 13818 51 13819
subst 13688 13693 13690 13815 13820
subst 13688 13690 13663 13691 13821
refl 13684
law 13823
subst 13687 13683 13663 13822 13824
+ 13680 1
+ 51 13816
= 13826 13827
spec 12304 13662 12305
spec 13828 51 13829
subst 13682 13684 13664 13825 13830
s 13663
= 1 13681
+ 13663 0
s 13834
+ 13680 0
s 13836
= 13837 198
add0 13663
law 13839
refl 13835
law 13841
subst 13838 13834 13663 13840 13842
addS 13663 0
law 13844
subst 13682 13835 13832 13843 13845
refl 13673
law 13847
subst 13833 13673 13832 13846 13848
= 13670 198
= 13669 1
+ 1 13648
+ 1 13852
+ 51 13853
* 221 13854
+ 5 344
+ 5 13856
+ 51 13857
* 10492 13858
= 13859 1
+ 1 13658
+ 13854 13861
+ 5 13675
+ 13858 13863
= 13864 1
+ 13853 13861
+ 51 13866
+ 13857 13863
+ 51 13868
= 13869 221
= 13868 1
+ 13852 13861
+ 1 13872
+ 13856 13863
+ 5 13874
= 13875 8
= 13874 1
+ 13648 13861
+ 1 13878
+ 344 13863
+ 5 13880
= 13881 8
+ 344 8
+ 5 13719
= 13883 13884
spec 13726 1 13727
spec 13885 13658 13886
refl 13879
law 13888
subst 13882 13878 13660 13887 13889
+ 13856 1
= 13891 13884
spec 22 13648 10278
spec 13892 13861 13893
subst 13877 13879 13661 13890 13894
refl 13873
law 13896
subst 13876 13872 13661 13895 13897
+ 13857 1
+ 5 13891
= 13899 13900
spec 22 13852 10278
spec 13901 13861 13902
subst 13871 13873 13662 13898 13903
refl 13867
law 13905
subst 13870 13866 13662 13904 13906
+ 13858 1
+ 51 13899
= 13908 13909
spec 12304 13853 12305
spec 13910 13861 13911
subst 13865 13867 13663 13907 13912
* 51 13854
* 1 13854
+ 13914 13915
* 51 13858
* 5 13858
+ 13917 13918
= 13919 1
+ 13854 13915
+ 13858 13918
= 13922 13908
= 13918 1
* 1 13853
+ 52 13925
* 5 13857
+ 10328 13927
= 13928 1
+ 1 13925
+ 5 13927
= 13931 8
= 13927 1
* 1 13852
+ 13648 13934
* 5 13856
+ 344 13936
= 13937 13719
* 5 8
+ 344 59
= 13939 13940
spec 73 1 10382
spec 13941 13648 13942
refl 13935
law 13944
subst 13938 13934 13657 13943 13945
spec 13941 13852 13942
subst 13933 13935 13658 13946 13947
refl 13930
law 13949
subst 13932 13925 13658 13948 13950
+ 1 13927
= 13928 13952
refl 13926
law 13954
subst 13953 52 1 10390 13955
subst 13929 13930 13861 13951 13956
spec 10397 13853 10398
subst 13924 13926 13861 13957 13958
refl 13921
law 13960
subst 13923 13915 13861 13959 13961
+ 1 13918
= 13919 13963
= 13917 1
* 51 13853
+ 12426 13966
* 51 13857
+ 12426 13968
= 13969 1
+ 51 13966
+ 51 13968
= 13972 221
= 13968 1
* 51 13852
+ 55 13975
* 51 13856
+ 10778 13977
= 13978 1
+ 1 13975
+ 5 13977
= 13981 8
= 13977 1
* 51 13648
+ 55 13984
* 51 344
+ 10778 13986
= 13987 1
+ 1 13984
+ 5 13986
= 13990 8
spec 56 13648 1502
refl 13989
law 13993
subst 13991 13984 13648 13992 13994
+ 1 13986
= 13987 13996
refl 13985
law 13998
subst 13997 55 1 10866 13999
subst 13988 13989 13852 13995 14000
spec 11751 1 11752
spec 11750 13648 14002
subst 13983 13985 13852 14001 14003
refl 13980
law 14005
subst 13982 13975 13852 14004 14006
+ 1 13977
= 13978 14008
refl 13976
law 14010
subst 14009 55 1 10866 14011
subst 13979 13980 13853 14007 14012
spec 11750 13852 14002
subst 13974 13976 13853 14013 14014
refl 13971
law 14016
subst 13973 13966 13853 14015 14017
+ 1 13968
= 13969 14019
refl 13967
law 14021
subst 14020 12426 51 12441 14022
subst 13970 13971 13854 14018 14023
spec 12448 13853 12449
subst 13965 13967 13854 14024 14025
refl 13916
law 14027
subst 13964 13914 13854 14026 14028
subst 13920 13921 13862 13962 14029
spec 10496 1 10497
spec 10495 13854 14031
subst 13860 13916 13862 14030 14032
subst 13860 13862 13663 13913 14033
* 221 13665
* 10492 13668
= 14036 10493
= 13668 1
* 221 221
* 10492 10492
= 14040 1
+ 221 13852
spec 12303 13852 12887
* 1 221
+ 12446 14044
* 51 10492
* 5 10492
+ 14046 14047
= 14048 1
+ 221 14044
+ 10492 14047
= 14051 12302
= 14047 1
+ 52 13648
+ 10328 344
+ 1 344
= 14055 14056
refl 14054
law 14058
subst 14057 52 1 10390 14059
spec 10397 1 10398
subst 14053 14054 13852 14060 14061
refl 14050
law 14063
subst 14052 14044 13852 14062 14064
+ 1 14047
= 14048 14066
= 14046 1
+ 12426 10778
= 14069 1
+ 51 55
+ 51 10778
= 14072 221
refl 14071
law 14074
subst 14073 55 1 10866 14075
+ 1 10778
= 14069 14077
refl 12447
law 14079
subst 14078 12426 51 12441 14080
subst 14070 14071 221 14076 14081
spec 12448 1 12449
subst 14068 12447 221 14082 14083
refl 14045
law 14085
subst 14067 12446 221 14084 14086
subst 14049 14050 14042 14065 14087
spec 10495 221 14031
subst 14041 14045 14042 14088 14089
subst 14041 14042 13854 14043 14090
* 221 198
* 10492 6
= 14093 10493
refl 14092
law 14095
subst 14094 198 221 12910 14096
* 1 6
= 13668 14098
refl 13665
law 14100
subst 14099 198 221 12910 14101
subst 14038 14092 14039 14097 14102
subst 14038 14039 13854 14091 14103
refl 14035
law 14105
subst 14037 13665 13854 14104 14106
* 1 13668
= 13669 14108
refl 13666
law 14110
subst 14109 198 221 12910 14111
subst 13851 14035 13855 14107 14112
subst 13851 13855 13663 14034 14113
refl 13667
law 14115
subst 13850 13666 13663 14114 14116
subst 13672 13832 13673 13849 14117
subst 13672 13673 13664 13831 14118
subst 13671 13667 13664 14119 14116
+ 51 221
+ 51 13852
* 14121 14122
+ 51 10492
+ 51 13856
* 14124 14125
= 14126 1
+ 1 13861
+ 51 14128
+ 14122 14129
+ 5 13863
+ 51 14131
+ 14125 14132
= 14133 1
+ 13852 14129
+ 51 14135
+ 13856 14132
+ 51 14137
= 14138 221
= 14137 1
+ 13648 14129
+ 1 14141
+ 344 14132
+ 5 14143
= 14144 8
= 14143 1
+ 13648 14128
+ 51 14147
+ 344 14131
+ 51 14149
= 14150 221
= 14149 1
spec 13885 13861 13886
subst 14152 13879 13661 13890 14153
refl 14148
law 14155
subst 14151 14147 13661 14154 14156
spec 13721 14128 13728
subst 14146 14148 13689 14157 14158
refl 14142
law 14160
subst 14145 14141 13689 14159 14161
spec 13892 14129 13893
subst 14140 14142 13690 14162 14163
subst 14140 13690 13663 13691 14164
refl 14136
law 14166
subst 14139 14135 13663 14165 14167
+ 14125 1
+ 51 13891
= 14169 14170
spec 12304 13852 12305
spec 14171 14129 14172
subst 14134 14136 13664 14168 14173
* 51 14122
* 221 14122
+ 14175 14176
* 51 14125
* 10492 14125
+ 14178 14179
= 14180 1
+ 14122 14176
+ 14125 14179
= 14183 14169
= 14179 1
+ 1 13657
+ 14122 14186
+ 5 13674
+ 14125 14188
= 14189 1
+ 13852 14186
+ 51 14191
+ 13856 14188
+ 51 14193
= 14194 221
= 14193 1
+ 13648 14186
+ 1 14197
+ 344 14188
+ 5 14199
= 14200 8
spec 13885 13657 13886
refl 14198
law 14203
subst 14201 14197 13861 14202 14204
spec 13892 14186 13893
subst 14196 14198 14128 14205 14206
refl 14192
law 14208
subst 14195 14191 14128 14207 14209
spec 14171 14186 14172
subst 14190 14192 14129 14210 14211
* 1 14122
+ 14175 14213
* 5 14125
+ 14178 14215
= 14216 1
+ 14122 14213
+ 14125 14215
= 14219 14169
= 14215 1
+ 52 13934
+ 10328 13936
= 14223 1
+ 1 13934
+ 5 13936
= 14226 8
refl 14225
law 14228
subst 14227 13934 13657 13943 14229
+ 1 13936
= 14223 14231
refl 14222
law 14233
subst 14232 52 1 10390 14234
subst 14224 14225 14186 14230 14235
spec 10397 13852 10398
subst 14221 14222 14186 14236 14237
refl 14218
law 14239
subst 14220 14213 14186 14238 14240
+ 1 14215
= 14216 14242
= 14178 1
+ 12426 13975
+ 12426 13977
= 14246 1
+ 51 13975
+ 51 13977
= 14249 221
refl 14248
law 14251
subst 14250 13975 13852 14004 14252
= 14246 14008
refl 14245
law 14255
subst 14254 12426 51 12441 14256
subst 14247 14248 14122 14253 14257
spec 12448 13852 12449
subst 14244 14245 14122 14258 14259
refl 14214
law 14261
subst 14243 14175 14122 14260 14262
subst 14217 14218 14187 14241 14263
spec 10495 14122 14031
subst 14185 14214 14187 14264 14265
subst 14185 14187 14129 14212 14266
refl 14182
law 14268
subst 14184 14176 14129 14267 14269
+ 1 14179
= 14180 14271
refl 14177
law 14273
subst 14272 14175 14122 14260 14274
subst 14181 14182 14130 14270 14275
* 14124 1
+ 55 10493
= 14277 14278
spec 10496 221 10497
spec 14279 14122 14280
subst 14127 14177 14130 14276 14281
subst 14127 14130 13664 14174 14282
* 198 1
s 14284
* 14121 14285
* 14124 13654
= 14287 14277
= 13654 1
+ 13852 51
+ 13856 51
= 14291 1
+ 51 13648
+ 1 14293
spec 11783 13648 11785
+ 13648 51
+ 1 14296
+ 344 51
+ 5 14298
= 14299 8
= 13719 14056
spec 15 13648 1502
spec 14301 51 14302
refl 14297
law 14304
subst 14300 14296 14293 14303 14305
spec 13892 51 13893
subst 14292 14297 14294 14306 14307
subst 14292 14294 14122 14295 14308
s 13852
= 1 14291
+ 13852 0
s 14312
+ 13856 0
s 14314
= 14315 198
add0 13852
law 14317
refl 14313
law 14319
subst 14316 14312 13852 14318 14320
addS 13852 0
law 14322
subst 14292 14313 14310 14321 14323
refl 14290
law 14325
subst 14311 14290 14310 14324 14326
= 13654 198
= 13653 1
* 221 1
* 10492 5
= 14331 1
+ 55 13648
+ 10778 344
= 14334 14056
refl 14333
law 14336
subst 14335 55 1 10866 14337
spec 10495 1 14031
subst 14332 14333 13852 14338 14339
= 13653 64
refl 14284
law 14342
subst 14341 198 221 12910 14343
subst 14329 14330 13852 14340 14344
refl 14285
law 14346
subst 14328 14284 13852 14345 14347
subst 14289 14310 14290 14327 14348
subst 14289 14290 14122 14309 14349
refl 14286
law 14351
subst 14288 14285 14122 14350 14352
* 1 13654
= 13655 14354
s 198
= 13652 1
+ 221 51
+ 10492 51
= 14359 1
+ 51 12891
+ 51 12863
= 14362 221
refl 14361
law 14364
subst 14363 12891 221 12893 14365
spec 12303 51 12887
subst 14360 14361 14121 14366 14367
s 221
= 1 14359
+ 221 0
s 14371
+ 10492 0
s 14373
= 14374 198
add0 221
law 14376
refl 14372
law 14378
subst 14375 14371 221 14377 14379
addS 221 0
law 14381
subst 14360 14372 14369 14380 14382
refl 14358
law 14384
subst 14370 14358 14369 14383 14385
= 13652 198
refl 14356
law 14388
subst 14387 198 221 12910 14389
subst 14357 14369 14358 14386 14390
subst 14357 14358 14121 14368 14391
* 14356 14285
refl 14393
law 14394
subst 14355 14356 14121 14392 14395
subst 13656 14286 14123 14353 14396
subst 13656 14123 13664 14283 14397
subst 13656 13664 13667 14120 14398
subst 13651 198 5 5929 14399
mp 13644 13645 14400
intro 14401
mp 13641 1502 14402
intro 14403
gen 14404
mp 201 5922 14405
intro 14406
dne 14407
intro 14408
gen 14409
mp 352 13635 14410
intro 14411
spec 203 1 1502
mp 197 14413 5864
intro 14414
gen 14415
mp 343 14412 14416
intro 14417
imp 321 89
all 14419
= 8964 17
imp 14421 89
all 14422
imp 14423 89
imp 14424 89
imp 621 14425
imp 14426 89
imp 14427 89
all 14428
imp 14429 89
* 198 5
spec 305 14431 1502
spec 14430 17 14432
imp 629 89
all 14434
imp 14435 89
spec 14434 1 1502
imp 8971 629
* 386 1
+ 14439 5
= 14440 517
imp 14441 89
all 14442
imp 14443 89
imp 14444 89
imp 8016 14445
imp 14446 89
imp 14447 8415
all 14448
= 314 524
imp 14450 89
all 14451
imp 14452 89
imp 14453 89
imp 312 14454
imp 14455 89
= 524 323
imp 14457 89
all 14458
imp 14459 89
imp 14460 89
imp 312 14461
imp 14462 89
imp 14456 14463
all 14464
all 14465
spec 334 117 1502
spec 14466 17 14467
spec 14449 5 14468
spec 14438 1 14469
mp 321 14470 1502
mp 330 14437 14471
intro 14472
mp 14436 1502 14473
intro 14474
gen 14475
mp 14420 14433 14476
intro 14477
dne 14478
gen 14479
gen 14480
gen 14481
mp 341 14418 14482
intro 14483
mp 320 1502 9094
intro 14485
dne 14486
mp 312 1502 14487
mp 318 1502 1502
intro 14489
intro 14490
mp 320 1502 14491
intro 14492
dne 14493
spec 469 1 1502
= 1 9107
subst 14496 314 132 1502 9115
subst 5568 314 323 9116 14497
mp 324 14495 14498
intro 14499
mp 471 1502 14500
intro 14501
gen 14502
mp 317 14494 14503
intro 14504
dne 14505
mp 327 14488 14506
intro 14507
intro 14508
gen 14509
gen 14510
gen 14511
gen 14512
mp 335 14484 14513
intro 14514
= 294 173
imp 14516 89
all 14517
imp 14518 89
imp 14519 89
imp 292 14520
imp 14521 89
imp 14522 89
all 14523
imp 14524 89
imp 304 14525
all 14526
= 5934 0
imp 14528 89
all 14529
imp 14530 89
imp 14531 89
imp 5933 14532
imp 14533 89
imp 14534 89
all 14535
imp 14536 89
ind 304
+ 58 0
= 14539 0
imp 14540 89
all 14541
imp 14542 89
imp 14543 89
imp 225 14544
imp 14545 89
spec 14535 0 1502
mp 225 1502 12831
* 198 0
+ 14549 0
= 14550 0
spec 14541 0 1502
* 6 0
+ 14553 0
= 14554 1
mul0 198
law 14556
add0 14549
law 14558
subst 14555 14549 0 14557 14559
mp 14551 14552 14560
intro 14561
mp 14543 14548 14562
intro 14563
mp 14546 14547 14564
intro 14565
mp 14537 14538 14566
+ 576 5
= 14568 288
imp 14569 89
all 14570
imp 14571 89
imp 14572 89
imp 5949 14573
imp 14574 89
imp 14575 89
all 14576
imp 14577 89
mp 298 1502 1502
intro 14579
intro 14580
mp 300 1502 14581
intro 14582
dne 14583
+ 9148 5
= 14585 566
imp 14586 89
all 14587
imp 14588 89
imp 14589 89
imp 5964 14590
imp 14591 89
imp 14592 89
all 14593
imp 14594 89
= 6 288
imp 14596 89
s 173
+ 14598 1
= 14599 566
imp 14600 89
all 14601
imp 14602 89
+ 576 173
= 14604 288
imp 14605 89
all 14606
imp 14607 89
imp 14608 89
imp 14603 14609
imp 14610 89
spec 14593 6 1502
imp 12862 89
+ 2727 1
= 14614 5
imp 14615 89
all 14616
imp 14617 89
imp 14613 14618
imp 5728 14619
spec 215 6 1502
spec 14620 288 14621
mp 8383 14622 1502
mp 14597 14623 1502
mp 14603 1502 14624
+ 293 6
= 14626 173
spec 14606 1 1502
+ 573 173
= 14629 1
s 294
s 9137
= 14632 198
refl 14631
law 14634
subst 14633 294 17 1502 14635
addS 293 5
law 14637
subst 14630 14631 173 14636 14638
mp 14627 14628 14639
intro 14640
mp 14608 14625 14641
intro 14642
mp 14611 14612 14643
intro 14644
mp 14595 1502 14645
intro 14646
+ 576 0
= 14648 288
imp 14649 89
all 14650
imp 14651 89
imp 14652 89
imp 5506 14653
imp 14654 89
spec 14593 0 1502
spec 225 117 1502
mp 5506 1502 14657
* 288 198
+ 14659 0
= 14660 173
spec 14650 198 1502
+ 9561 0
= 14663 1
+ 293 288
= 9405 1
+ 64 1
+ 64 173
= 14667 14668
= 1 566
= 1 173
refl 6
law 14672
subst 14671 6 288 1502 14673
refl 288
law 14675
subst 14670 288 6 14674 14676
+ 58 6
refl 14678
law 14679
subst 14669 6 288 14677 14680
subst 14666 14626 173 14639 14681
mulS 288 1
law 14683
add0 14659
law 14685
subst 14664 14659 14665 14684 14686
subst 14664 14665 173 14682 14687
mp 14661 14662 14688
intro 14689
mp 14652 14658 14690
intro 14691
mp 14655 14656 14692
intro 14693
mp 14595 1502 14694
intro 14695
mp 14597 14647 14696
intro 14697
dne 14698
mp 14595 1502 14699
intro 14700
gen 14701
mp 297 14584 14702
intro 14703
dne 14704
intro 14705
mp 300 1502 9295
intro 14707
dne 14708
mp 292 14706 14709
mp 14578 1502 14710
intro 14711
gen 14712
mp 303 1502 14713
intro 14714
dne 14715
intro 14716
gen 14717
mp 14527 14567 14718
gen 14719
mp 306 14515 14720
intro 14721
= 8 288
imp 14723 89
all 14724
imp 14725 89
imp 14726 273
imp 234 14727
all 14728
imp 14729 277
imp 14730 89
imp 14731 89
imp 234 14732
imp 14733 89
imp 14734 89
all 14735
imp 14736 89
imp 285 14737
all 14738
imp 733 273
imp 234 14740
all 14741
imp 14742 205
imp 14743 89
imp 14744 89
imp 234 14745
imp 14746 89
imp 14747 89
all 14748
imp 14749 89
ind 285
= 59 173
imp 14752 89
all 14753
imp 14754 89
imp 733 14755
imp 234 14756
all 14757
imp 107 89
imp 14758 14759
imp 14760 89
imp 14761 89
imp 225 14762
imp 14763 89
spec 14748 198 1502
= 221 0
imp 14766 89
all 14767
imp 14768 89
spec 186 0 1502
spec 5515 1 5516
spec 5514 0 14771
mp 234 14772 1502
mp 733 14773 1502
mp 14769 14770 14774
intro 14775
dne 14776
intro 14777
intro 14778
gen 14779
mp 14758 1502 14780
mp 107 14781 8946
intro 14782
mp 14761 14548 14783
intro 14784
mp 14764 14765 14785
intro 14786
mp 14750 14751 14787
= 8 566
imp 14789 89
all 14790
imp 14791 89
imp 14792 273
imp 234 14793
all 14794
imp 640 89
imp 14795 14796
imp 14797 89
imp 14798 89
imp 234 14799
imp 14800 89
imp 14801 89
all 14802
imp 14803 89
* 5 173
= 221 14805
imp 14806 89
all 14807
imp 14808 89
* 17 288
= 59 14810
imp 14811 89
all 14812
imp 14813 89
imp 14726 14814
imp 234 14815
all 14816
= 118 14805
imp 14818 89
all 14819
imp 14820 89
imp 14821 89
imp 14817 14822
imp 14823 89
imp 14824 89
imp 14809 14825
imp 14826 89
spec 14802 14098 1502
spec 241 1 1502
spec 240 6 14829
mp 234 14830 1502
spec 225 5 1502
mp 5884 14831 14832
mp 14809 1502 14833
imp 14671 89
= 70 117
imp 14836 89
all 14837
imp 14838 89
= 70 153
imp 14840 89
all 14841
imp 14842 89
imp 14839 14843
spec 254 1 1502
spec 253 5 14845
spec 14844 173 14846
imp 368 421
imp 234 14848
spec 14849 1 1502
mp 234 14850 1502
spec 256 17 12133
spec 214 173 9667
mp 14726 14853 1502
mp 14835 14854 1502
mp 292 14852 14855
mp 269 14851 14856
mp 273 14847 14857
mp 14814 1502 14858
intro 14859
= 64 14805
spec 14812 5 1502
= 5147 14810
subst 1247 1 173 1502 2974
* 1 288
= 293 14865
spec 66 173 1502
spec 14866 5 14867
subst 14863 173 1 14864 14868
mp 14861 14862 14869
intro 14870
mp 14814 1502 14871
intro 14872
mp 14835 14860 14873
intro 14874
dne 14875
intro 14876
intro 14877
gen 14878
mp 14817 1502 14879
= 8 14805
imp 14881 89
all 14882
imp 14883 89
spec 7754 1 7755
spec 6683 14098 14885
mp 126 14886 1502
spec 264 1 1502
spec 263 6 14888
mp 5884 14889 14832
mp 14884 14887 14890
mp 14821 14880 14891
intro 14892
mp 14824 14834 14893
intro 14894
mp 14827 14828 14895
intro 14896
intro 14897
mp 126 1502 1502
intro 14899
intro 14900
mp 278 1502 14901
intro 14902
dne 14903
mp 126 14898 14904
intro 14905
mp 276 1502 1502
intro 14907
intro 14908
mp 278 1502 14909
intro 14910
dne 14911
mp 276 14906 14912
intro 14913
mp 279 1502 1502
intro 14915
intro 14916
mp 281 1502 14917
intro 14918
dne 14919
mp 279 14914 14920
intro 14921
mp 281 1502 8344
intro 14923
dne 14924
mp 234 14922 14925
intro 14926
mp 282 14927 1502
mp 14804 1502 14928
intro 14929
gen 14930
mp 284 1502 14931
intro 14932
dne 14933
intro 14934
gen 14935
mp 14739 14788 14936
gen 14937
mp 287 14722 14938
intro 14939
+ 10331 1
= 14941 69
imp 14942 89
all 14943
imp 14944 89
= 25 10331
imp 14946 89
all 14947
imp 14948 89
= 118 11142
imp 14950 89
all 14951
imp 14952 89
+ 11142 1
= 14954 5
imp 14955 89
all 14956
imp 14957 89
imp 14958 126
imp 14953 14959
spec 6684 10328 6685
spec 14960 59 14961
= 5 10328
spec 9670 10328 9671
= 1 10331
refl 10328
law 14966
subst 14965 10328 5 10354 14967
mp 14963 14964 14968
mp 14949 14962 14969
= 14954 153
imp 14971 89
all 14972
imp 14973 89
imp 234 14974
imp 6738 14975
= 152 793
imp 14977 89
all 14978
imp 14979 89
imp 113 14980
imp 2718 14981
all 14982
= 5084 153
imp 14984 89
all 14985
imp 14986 89
imp 113 14987
imp 5558 14988
all 14989
all 14990
spec 162 5 1502
spec 14991 5 14992
spec 14983 51 14993
spec 14976 1 14994
mp 8375 14995 8377
mp 234 14996 1502
mp 14945 14970 14997
intro 14998
gen 14999
gen 15000
mp 265 14940 15001
intro 15002
+ 12865 1
= 15004 12863
imp 15005 89
all 15006
imp 15007 89
= 4351 18
imp 15009 89
all 15010
imp 15011 89
imp 15012 6681
all 15013
spec 171 5 1502
spec 15014 1 15015
spec 169 51 15016
= 174 12863
imp 15018 89
all 15019
imp 15020 89
= 15004 173
imp 15022 89
all 15023
imp 15024 89
+ 11304 1
= 15026 288
imp 15027 89
all 15028
imp 15029 89
= 15026 5
imp 15031 89
all 15032
imp 15033 89
imp 5728 15034
imp 15030 15035
+ 10504 1
= 15037 17
imp 15038 89
all 15039
imp 15040 89
= 15037 5
imp 15042 89
all 15043
imp 15044 89
imp 113 15045
imp 15041 15046
all 15047
spec 130 12863 1502
spec 15048 6 15049
spec 15036 12891 15050
= 12863 6
imp 12867 15034
spec 115 12863 1502
spec 15053 6 15054
subst 14671 6 10492 12880 14673
subst 12867 10492 6 15056 12864
mp 15052 15055 15057
mp 15025 15051 15058
= 7 12863
imp 15060 89
all 15061
imp 15062 89
imp 191 5728
imp 5576 15064
spec 6533 198 6534
spec 15065 12891 15066
mp 178 15067 1502
= 198 12891
imp 12890 191
spec 115 198 1502
spec 15070 12891 15071
subst 12894 12891 221 12893 12908
subst 12890 221 12891 15073 12910
mp 15069 15072 15074
mp 15063 15068 15075
mp 15021 15059 15076
mp 15008 15017 15077
intro 15078
gen 15079
gen 15080
mp 258 15003 15081
intro 15082
= 795 353
imp 15084 89
all 15085
imp 15086 89
* 117 64
= 15088 69
spec 15085 64 1502
* 132 10958
= 15091 1
* 243 5
* 793 17
= 15094 5147
refl 15093
law 15096
subst 15095 243 17 1502 15097
= 1 15094
spec 11655 1 11656
spec 11187 5 15100
subst 15099 15093 15088 15101 15097
subst 15092 15093 69 15098 15102
mp 15089 15090 15103
intro 15104
mp 15087 1502 15105
intro 15106
gen 15107
mp 246 1502 15108
intro 15109
dne 15110
intro 15111
gen 15112
gen 15113
gen 15114
mp 255 15083 15115
intro 15116
+ 12426 1
= 15118 69
imp 15119 89
all 15120
imp 15121 89
= 221 12426
imp 15123 89
all 15124
imp 15125 89
= 15118 5
imp 15127 89
all 15128
imp 15129 89
imp 15130 234
imp 15126 15131
spec 5515 12426 5516
spec 15132 59 15133
= 51 12426
= 51 1
imp 15136 234
spec 115 51 1502
spec 15137 12426 15138
= 1 12426
refl 12426
law 15141
subst 15140 12426 51 12441 15142
mp 15135 15139 15143
mp 15126 15134 15144
= 15118 153
imp 15146 89
all 15147
imp 15148 89
imp 234 15149
imp 498 15150
= 9869 793
imp 15152 89
all 15153
imp 15154 89
imp 113 15155
imp 364 15156
all 15157
spec 9884 5 9885
spec 15158 51 15159
spec 15151 1 15160
mp 230 15161 1502
mp 234 15162 1502
mp 15122 15145 15163
intro 15164
intro 15165
gen 15166
gen 15167
mp 242 15117 15168
intro 15169
gen 5890
mp 226 15170 15171
intro 15172
spec 6533 1 6534
spec 6592 5 15174
spec 8786 1 8787
mp 113 15176 1502
mp 192 15177 1502
mp 191 15175 15178
mp 209 15179 1502
mp 6617 6618 15180
intro 15181
dne 15182
intro 15183
intro 15184
gen 15185
gen 15186
mp 220 15173 15187
intro 15188
mp 197 14413 1502
= 567 117
imp 15191 89
all 15192
imp 15193 89
spec 15192 1 1502
+ 566 5
= 15196 1
= 1 138
refl 140
law 15199
subst 15198 140 17 1502 15200
subst 974 17 140 15201 5901
= 15196 133
+ 51 4400
+ 117 198
+ 132 6
= 1 15206
= 15206 1
+ 117 221
+ 132 10492
= 15210 1
+ 51 118
+ 51 4350
= 15213 221
spec 4341 1 4342
refl 15212
law 15216
subst 15214 118 4400 15215 15217
+ 132 221
+ 51 133
= 15219 15220
spec 10728 51 10729
spec 15221 1 15222
subst 15211 15212 15204 15218 15223
= 15206 133
refl 15205
law 15226
subst 15225 198 221 12910 15227
subst 15208 15209 15204 15224 15228
subst 15207 15205 15204 15229 15227
+ 11097 1
+ 10474 5
= 15232 1
+ 10474 1
= 15234 15220
spec 12304 117 12305
spec 15235 1 15236
subst 15233 15212 15204 15218 15237
= 15196 13
refl 670
law 15240
subst 15239 288 11097 11319 15241
subst 15197 15231 15204 15238 15242
subst 15197 15204 15205 15230 15243
subst 15203 198 5 5929 15244
subst 15197 140 17 15202 15245
mp 6587 15195 15246
intro 15247
mp 15194 1502 15248
intro 15249
gen 15250
mp 201 15190 15251
intro 15252
dne 15253
mp 6590 1502 15254
intro 15255
= 117 118
subst 15257 0 1 5862 6871
subst 5308 25 5 1502 15258
mp 37 1502 15259
intro 15260
dne 15261
mp 6590 1502 15262
intro 15263
mp 197 15256 15264
intro 15265
dne 15266
mp 6590 1502 15267
intro 15268
gen 15269
mp 112 1502 15270
intro 15271
dne 15272
intro 15273
intro 15274
gen 15275
gen 15276
mp 216 15189 15277
intro 15278
imp 191 89
= 8 173
imp 15281 89
all 15282
imp 15283 89
imp 15280 15284
all 15285
imp 211 15286
all 15287
imp 102 89
imp 15289 733
all 15290
ind 211
mp 102 1502 5794
intro 15293
dne 15294
intro 15295
gen 15296
mp 15291 15292 15297
= 25 288
imp 15299 89
all 15300
imp 15301 89
spec 180 1 1502
spec 179 17 15303
imp 14796 368
spec 15305 1 1502
imp 640 5538
spec 180 17 1502
spec 15307 1 15308
mp 126 15309 1502
subst 5510 198 5 5929 15310
mp 6590 1502 15311
intro 15312
mp 277 15306 15313
mp 269 15304 15314
subst 14792 198 5 5929 15315
mp 15302 1502 15316
intro 15317
gen 15318
mp 201 15190 15319
intro 15320
dne 15321
mp 15284 1502 15322
intro 15323
spec 102 6 1502
subst 14726 0 1 5862 15325
mp 15284 1502 15326
intro 15327
mp 197 15324 15328
intro 15329
dne 15330
intro 15331
gen 15332
intro 15333
gen 15334
mp 15288 15298 15335
mp 212 15279 15336
intro 15337
= 198 0
imp 15339 89
= 6 198
imp 15341 89
all 15342
imp 15343 89
imp 15340 15344
imp 203 15345
all 15346
imp 5841 89
= 0 198
imp 15349 89
all 15350
imp 15351 89
imp 15348 15352
ind 203
mp 5841 1502 4741
intro 15355
dne 15356
intro 15357
mp 15353 15354 15358
= 198 198
spec 15342 1 1502
refl 198
law 15362
mp 15360 15361 15363
intro 15364
intro 15365
intro 15366
gen 15367
mp 15347 15359 15368
mp 204 15338 15369
intro 15370
mp 191 15175 1502
spec 115 1 1502
spec 114 5 15373
mp 1247 15374 4880
mp 209 15372 15375
mp 6617 6618 15376
intro 15377
intro 15378
gen 15379
gen 15380
mp 195 15371 15381
intro 15382
nz 1
law 15384
+ 5 198
= 15386 6967
+ 1 6
= 15388 12896
= 6 0
imp 15389 15390
+ 1 173
= 15392 13
= 173 5
imp 15393 15394
all 15395
spec 46 198 1502
spec 15396 0 15397
spec 15391 5 15398
+ 17 6
= 15400 1
subst 12846 5 6967 6973 1502
+ 17 10492
= 15403 1
+ 17 221
= 15405 12856
spec 10578 51 10579
spec 15406 1 15407
subst 15404 11782 12843 12854 15408
= 15400 25
refl 15386
law 15411
subst 15410 198 221 12910 15412
subst 15401 11781 12843 15409 15413
subst 15401 12843 7 12885 15414
subst 15401 7 6967 15402 15415
mp 15387 15399 15416
mp 15339 15385 15417
mp 89 1502 15418
intro 15419
gen 15420
mp 184 1502 15421
intro 15422
dne 15423
intro 15424
gen 15425
mp 187 15383 15426
intro 15427
spec 5574 1 1502
+ 288 5
= 15430 198
subst 1001 5 25 6847 2892
= 15430 1
+ 51 42
s 25
= 1 1290
= 1290 1
+ 42 51
+ 852 51
= 15439 1
+ 1 12847
spec 11783 17 11785
+ 1 12865
+ 5 11304
= 15444 8
refl 15443
law 15446
subst 15445 12865 12847 13272 15447
= 6619 10576
spec 22 17 10278
spec 15449 51 15450
subst 15440 15443 15441 15448 15451
subst 15440 15441 15434 15442 15452
s 42
= 1 15439
+ 42 0
s 15456
+ 852 0
s 15458
= 15459 198
add0 42
law 15461
refl 15457
law 15463
subst 15460 15456 42 15462 15464
addS 42 0
law 15466
subst 15440 15457 15454 15465 15467
refl 15438
law 15469
subst 15455 15438 15454 15468 15470
= 1290 198
refl 15435
law 15473
subst 15472 25 42 6160 15474
subst 15437 15454 15438 15471 15475
subst 15437 15438 15434 15453 15476
subst 15436 15435 15434 15477 15474
+ 11097 5
= 15479 1
+ 51 140
= 15481 221
refl 12856
law 15483
subst 15482 25 42 6160 15484
= 15231 15212
spec 12304 17 12305
spec 15486 1 15487
subst 15480 12856 15434 15485 15488
= 15430 13
refl 174
law 15491
subst 15490 173 12847 13285 15492
subst 15433 12855 15434 15489 15493
subst 15433 15434 15435 15478 15494
subst 15431 25 5 15432 15495
mp 175 15429 15496
intro 15497
mp 5576 1502 15498
intro 15499
gen 15500
mp 112 1502 15501
intro 15502
dne 15503
intro 15504
gen 15505
gen 15506
mp 181 15428 15507
intro 15508
spec 135 1 1502
+ 118 5
= 15511 18
= 4351 118
= 4350 117
imp 15513 15514
= 6753 8
= 3189 5
imp 15516 15517
all 15518
spec 40 118 1502
spec 15519 17 15520
spec 15515 5 15521
+ 4350 17
= 15523 1
+ 1 852
+ 138 5
= 1 15526
= 15526 1
+ 766 5
= 15529 1
+ 5 4400
spec 32 117 10594
+ 17 4350
= 15533 25
refl 10576
law 15535
subst 15534 118 4400 15215 15536
+ 17 133
= 6628 15538
spec 10242 117 10243
spec 15539 1 15540
subst 15530 10576 15531 15537 15541
subst 15530 15531 15525 15532 15542
= 15526 13
refl 164
law 15545
subst 15544 140 852 6447 15546
subst 15528 6619 15525 15543 15547
subst 15527 164 15525 15548 15546
+ 4400 5
+ 6498 17
= 15551 1
+ 1 140
+ 5 138
= 15554 8
refl 15553
law 15556
subst 15555 140 852 6447 15557
+ 6498 1
= 15559 4329
spec 22 117 10278
spec 15560 5 15561
subst 15552 15553 15525 15558 15562
= 15523 42
refl 15511
law 15565
subst 15564 118 4400 15215 15566
subst 15524 15550 15525 15563 15567
subst 15524 15525 164 15549 15568
subst 15524 164 18 1502 15569
mp 15512 15522 15570
mp 119 15510 15571
intro 15572
mp 137 1502 15573
intro 15574
gen 15575
mp 167 1502 15576
intro 15577
dne 15578
intro 15579
gen 15580
gen 15581
gen 15582
mp 172 15509 15583
intro 15584
* 369 117
+ 15586 1
= 15587 151
imp 15588 89
all 15589
imp 15590 89
* 517 132
+ 15592 1
= 15593 15586
imp 15594 89
all 15595
imp 15596 89
+ 10934 795
+ 15586 15598
= 15599 151
spec 15595 15598 1502
+ 10959 64
+ 15592 15602
= 15603 5151
= 1 3685
refl 480
law 15606
subst 15605 480 132 1502 15607
subst 4601 132 480 15608 5696
* 3685 5
+ 10959 15610
+ 15592 15611
* 3685 1
= 15612 15613
= 1 4350
refl 118
law 15616
subst 15615 118 17 1502 15617
subst 974 17 118 15618 5901
= 15612 1
+ 10934 11068
+ 4313 15621
+ 64 15622
* 480 118
* 3685 4350
= 1 15625
= 15625 1
* 6505 4400
+ 17 517
* 15629 6498
= 15630 1
+ 64 10934
+ 4313 11068
+ 15632 15633
+ 10958 10959
* 132 517
+ 4319 15636
+ 15635 15637
= 15638 1
+ 10934 15633
+ 64 15640
+ 10959 15637
+ 10958 15642
= 15643 10977
+ 10959 4324
+ 4319 12289
= 15645 15646
spec 13329 4313 13330
spec 15647 11068 15648
refl 15641
law 15650
subst 15644 15640 15622 15649 15651
+ 15635 1
+ 10958 12289
= 15653 15654
spec 11088 10934 11089
spec 15655 15633 15656
subst 15639 15641 15623 15652 15657
* 5 4400
* 369 4400
+ 15659 15660
* 17 6498
* 517 6498
+ 15662 15663
= 15664 1
+ 15632 15660
+ 15635 15663
= 15667 15653
= 15663 1
+ 770 15586
+ 1086 15592
= 15671 1
+ 4313 15586
+ 4319 15592
= 15674 4324
spec 4362 117 4363
refl 15673
law 15677
subst 15675 15586 11068 15676 15678
+ 1 15592
= 15671 15680
refl 15670
law 15682
subst 15681 770 4313 4364 15683
subst 15672 15673 15633 15679 15684
* 517 8
+ 1086 1088
= 15686 15687
spec 7678 1 7679
spec 15688 117 15689
subst 15669 15670 15633 15685 15690
refl 15666
law 15692
subst 15668 15660 15633 15691 15693
+ 1 15663
= 15664 15695
= 15662 1
+ 59 10934
+ 69 10959
= 15699 13151
refl 15698
law 15701
subst 15700 59 64 12349 15702
spec 10345 1 10346
spec 72 117 15704
subst 15697 15698 15632 15703 15705
refl 15661
law 15707
subst 15696 15659 15632 15706 15708
subst 15665 15666 15634 15694 15709
* 15629 1
+ 70 1088
= 15711 15712
* 140 1
+ 243 59
= 15714 15715
all 15716
spec 80 5 1502
spec 15717 369 15718
spec 15713 4400 15719
subst 15631 15661 15634 15710 15720
subst 15631 15634 15623 15658 15721
* 6505 118
* 15629 4350
= 15724 15711
refl 15723
law 15726
subst 15725 118 4400 15215 15727
* 1 4350
= 15625 15729
spec 6230 5 6231
refl 15624
law 15732
subst 15730 480 6505 15731 15733
subst 15627 15723 15628 15728 15734
subst 15627 15628 15623 15722 15735
subst 15626 15624 15623 15736 15733
+ 4313 10934
+ 64 15738
+ 11068 15739
+ 4319 10959
+ 10958 15741
+ 15636 15742
= 15743 1
+ 11068 15738
+ 64 15745
+ 15636 15741
+ 10958 15747
= 15748 10977
= 15747 1
+ 11068 10934
+ 4313 15751
+ 15636 10959
+ 4319 15753
= 15754 4324
+ 15636 1
+ 1 15636
= 15756 15757
spec 15 11068 1502
spec 15758 10934 15759
refl 15752
law 15761
subst 15755 15751 15621 15760 15762
+ 15636 4324
+ 4319 15756
= 15764 15765
* 369 524
+ 15767 8
+ 15767 1
+ 5 15769
= 15768 15770
all 15771
spec 34 11068 1502
spec 15772 4313 15773
spec 15766 10934 15774
subst 15750 15752 15622 15763 15775
refl 15746
law 15777
subst 15749 15745 15622 15776 15778
+ 15636 10977
+ 10958 15756
= 15780 15781
spec 15772 64 15773
spec 15782 15738 15783
subst 15744 15746 15623 15779 15784
* 480 1
+ 10934 15786
+ 11068 15787
+ 15636 15611
= 15789 15756
= 15611 1
+ 64 4313
+ 10934 15792
+ 10958 4319
+ 10959 15794
= 15795 1
+ 10934 4313
+ 64 15797
+ 10959 4319
+ 10958 15799
= 15800 10977
spec 13152 4313 13153
refl 15798
law 15803
subst 15801 15797 15738 15802 15804
+ 10959 10977
= 15806 15654
spec 13329 64 13330
spec 15807 4313 15808
subst 15796 15798 15739 15805 15809
= 15611 12289
= 15610 1
* 6505 1
* 15629 5
= 15814 1
+ 59 770
+ 69 1086
= 15817 1
+ 64 770
+ 10958 1086
= 15820 10977
refl 15819
law 15822
subst 15821 770 4313 4364 15823
= 15817 4368
refl 15816
law 15826
subst 15825 59 64 12349 15827
subst 15818 15819 15792 15824 15828
spec 15713 1 15719
subst 15815 15816 15792 15829 15830
= 15610 64
refl 15786
law 15833
subst 15832 480 6505 15731 15834
subst 15812 15813 15792 15831 15835
refl 15787
law 15837
subst 15811 15786 15792 15836 15838
subst 15791 15793 15739 15810 15839
refl 15788
law 15841
subst 15790 15787 15739 15840 15842
+ 1 15611
= 15612 15844
+ 15586 15787
refl 15846
law 15847
subst 15845 15586 11068 15676 15848
subst 15620 15788 15740 15843 15849
subst 15620 15740 15623 15785 15850
subst 15620 15623 15624 15737 15851
subst 15614 118 17 15619 15852
subst 15604 480 132 15609 15853
mp 15600 15601 15854
intro 15855
mp 15597 1502 15856
intro 15857
gen 15858
mp 121 1502 15859
intro 15860
dne 15861
mp 15591 1502 15862
intro 15863
gen 15864
mp 136 1502 15865
intro 15866
dne 15867
intro 15868
intro 15869
gen 15870
gen 15871
gen 15872
gen 15873
mp 163 15585 15874
intro 15875
+ 1132 1
= 15877 138
imp 15878 89
all 15879
imp 15880 89
+ 3501 1
= 15882 1132
imp 15883 89
all 15884
imp 15885 89
+ 1132 8
= 15887 138
spec 15884 8 1502
+ 3501 18
= 15890 4400
= 15890 6765
= 15890 1
+ 5 4465
+ 1 15894
+ 480 118
+ 3685 4350
= 1 15897
= 15897 1
+ 6505 4400
+ 15629 6498
= 15901 1
+ 1 4465
+ 5 15903
spec 32 4465 10594
+ 369 4400
+ 5 15906
+ 517 6498
+ 17 15908
= 15909 25
= 15908 1
+ 1 1132
+ 5 3501
= 15913 8
spec 6230 117 6231
refl 15912
law 15916
subst 15914 1132 4465 15915 15917
+ 524 8
+ 5 3866
= 15919 15920
all 15921
spec 34 369 1502
spec 15922 1 15923
spec 6115 117 15924
subst 15911 15912 15903 15918 15925
refl 15907
law 15927
subst 15910 15906 15903 15926 15928
+ 15629 1
+ 17 5559
= 15930 15931
spec 10242 369 10243
spec 15932 4400 15933
subst 15902 15907 15904 15929 15934
subst 15902 15904 15895 15905 15935
+ 6505 118
+ 15629 4350
= 15938 15930
refl 15937
law 15940
subst 15939 118 4400 15215 15941
+ 1 4350
= 15897 15943
refl 15896
law 15945
subst 15944 480 6505 15731 15946
subst 15899 15937 15900 15942 15947
subst 15899 15900 15895 15936 15948
subst 15898 15896 15895 15949 15946
+ 4465 13
+ 7101 6586
= 15952 1
+ 1 6505
+ 117 15954
+ 5 15629
+ 132 15956
= 15957 1
+ 117 6505
+ 1 15959
+ 132 15629
+ 5 15961
= 15962 8
+ 132 25
= 15964 15538
spec 10728 5 10729
spec 15965 369 15966
refl 15960
law 15968
subst 15963 15959 15894 15967 15969
spec 4330 6505 10736
subst 15958 15960 15895 15970 15971
+ 369 13
+ 117 15973
+ 517 6586
+ 132 15975
= 15976 133
= 15975 1
+ 1 480
+ 5 3685
= 15980 8
refl 15979
law 15982
subst 15981 480 6505 15731 15983
spec 6115 5 15924
subst 15978 15979 15954 15984 15985
refl 15974
law 15987
subst 15977 15973 15954 15986 15988
+ 7101 1
+ 132 5559
= 15990 15991
= 7427 10725
all 15993
spec 23 117 1502
spec 15994 369 15995
spec 15992 13 15996
subst 15953 15974 15955 15989 15997
subst 15953 15955 15895 15972 15998
+ 4465 8
+ 7101 18
= 16001 15990
refl 16000
law 16003
subst 16002 8 13 7382 16004
+ 1 18
= 15890 16006
refl 15887
law 16008
subst 16007 1132 4465 15915 16009
subst 15893 16000 15951 16005 16010
subst 15893 15951 15895 15999 16011
subst 15893 15895 15896 15950 16012
subst 15892 118 17 15619 16013
subst 15891 480 132 15609 16014
mp 15888 15889 16015
intro 16016
mp 15886 1502 16017
intro 16018
gen 16019
mp 121 1502 16020
intro 16021
dne 16022
mp 15881 1502 16023
intro 16024
gen 16025
mp 136 1502 16026
intro 16027
dne 16028
intro 16029
intro 16030
gen 16031
gen 16032
gen 16033
gen 16034
mp 150 15876 16035
intro 16036
= 4328 17
spec 5556 8 1502
+ 369 18
= 16040 1
= 16040 13
= 1 3189
subst 16043 4350 117 1502 7964
refl 117
law 16045
subst 1588 117 4350 16044 16046
+ 1 6498
+ 3189 5
= 1 16049
= 16049 1
+ 4257 5
= 16052 1
+ 5 4340
spec 32 132 10594
+ 17 480
= 16056 25
spec 4433 1 4434
refl 4329
law 16059
subst 16057 133 4340 16058 16060
+ 17 4431
= 6640 16062
spec 10242 132 10243
spec 16063 1 16064
subst 16053 4329 16054 16061 16065
subst 16053 16054 16048 16055 16066
= 16049 13
spec 4433 5 4434
refl 4351
law 16070
subst 16068 4350 6498 16069 16071
subst 16051 15559 16048 16067 16072
subst 16050 4351 16048 16073 16071
+ 132 13
+ 369 6586
= 16076 1
+ 5 3189
= 16078 8
refl 15943
law 16080
subst 16079 4350 6498 16069 16081
spec 6116 1 6117
spec 10727 5 16083
subst 16077 15943 16048 16082 16084
= 16040 4431
refl 4328
law 16087
subst 16086 8 13 7382 16088
subst 16041 16075 16048 16085 16089
subst 16041 16048 4351 16074 16090
subst 16042 4350 117 16047 16091
subst 16041 118 17 15619 16092
mp 16038 16039 16093
intro 16094
mp 5558 1502 16095
intro 16096
gen 16097
mp 121 1502 16098
intro 16099
dne 16100
mp 6681 1502 16101
intro 16102
gen 16103
mp 121 1502 16104
intro 16105
dne 16106
intro 16107
intro 16108
gen 16109
gen 16110
gen 16111
mp 131 16037 16112
intro 16113
= 6967 1
spec 111 0 1502
= 4899 1
subst 16117 5 1 1502 6970
mp 16115 16116 16118
intro 16119
intro 16120
gen 16121
gen 16122
mp 116 16114 16123
intro 16124
= 12891 198
spec 105 51 1502
= 1 6
subst 16128 198 221 12910 15363
subst 12895 221 198 16129 12893
mp 16126 16127 16130
intro 16131
gen 16132
mp 108 16125 16133
intro 16134
spec 100 1 1502
mp 3 16136 5251
intro 16137
gen 16138
mp 103 16135 16139
intro 16140
= 12896 1
spec 95 0 1502
mp 16142 16143 12900
intro 16144
gen 16145
mp 98 16141 16146
intro 16147
* 1 0
= 16149 0
spec 90 0 1502
mul0 1
law 16152
mp 16150 16151 16153
intro 16154
gen 16155
mp 93 16148 16156
intro 16157
* 69 198
* 5 198
* 17 16160
= 16159 16161
imp 84 16162
all 16163
* 59 0
* 5 16149
= 16165 16166
ind 84
* 69 0
= 16169 1
= 4961 70
= 1 4969
refl 16149
law 16173
subst 16172 16149 0 16153 16174
refl 4969
law 16176
subst 16171 0 16149 16175 16177
= 1 4961
mul0 5
law 16180
subst 16179 4969 0 16181 16177
subst 4732 4969 16166 16178 16182
mul0 59
law 16184
subst 16170 0 16166 16183 16185
mp 16167 16168 16186
* 353 6
= 16188 1
+ 82 69
* 353 5
+ 16191 353
= 16192 1
+ 83 69
+ 13577 353
= 16195 1
+ 59 5
* 17 16197
+ 69 17
* 117 16199
= 16200 243
* 17 6
= 1 16202
mulS 5 1
law 16204
refl 16160
law 16206
subst 16203 16160 16197 16205 16207
refl 16198
law 16209
subst 16201 16197 16160 16208 16210
= 1 16200
* 117 894
+ 13577 243
= 16213 16214
spec 11155 59 11156
spec 16215 5 16216
subst 16212 16198 16194 16217 16210
subst 16196 16198 16161 16211 16218
= 16192 12651
refl 16190
law 16221
subst 16220 82 83 1502 16222
subst 16193 16194 16161 16219 16223
mulS 69 1
law 16225
subst 16189 16190 16161 16224 16226
intro 16227
gen 16228
mp 16164 16187 16229
gen 16230
gen 16231
mp 87 16158 16232
intro 16233
* 825 5
= 16235 1
* 1 18
* 5 825
= 16238 1
+ 5147 64
+ 10934 10958
= 16241 1
+ 70 64
+ 153 10958
= 16244 4984
spec 66 1 1502
spec 65 5 16246
refl 16243
law 16248
subst 16245 64 59 16247 16249
+ 1 10958
= 16241 16251
spec 65 17 16246
refl 16240
law 16254
subst 16252 5147 70 16253 16255
subst 16242 16243 77 16250 16256
* 5 118
+ 10934 59
= 16258 16259
spec 73 17 10382
spec 16260 5 16261
subst 16239 16240 77 16257 16262
* 825 1
* 1 825
= 16264 16265
spec 66 18 1502
spec 16266 1 16267
subst 16236 16237 77 16263 16268
gen 16269
gen 16270
gen 16271
mp 81 16234 16272
intro 16273
* 17 15386
* 17 198
+ 69 16276
= 16275 16277
imp 72 16278
all 16279
* 5 12896
+ 59 4969
= 16281 16282
ind 72
* 17 6967
= 16285 1
= 69 1
+ 59 0
+ 69 0
= 16289 894
refl 16288
law 16291
subst 16290 0 4969 16182 16292
= 1 16289
add0 59
law 16295
subst 16294 16288 59 16296 16292
subst 16287 16288 16282 16293 16297
= 16285 70
refl 16281
law 16300
subst 16299 12896 1 12900 16301
subst 16286 59 16282 16298 16302
mp 16283 16284 16303
* 117 15400
= 16305 1
* 17 9
s 18
* 117 16308
= 16309 1
+ 68 17
* 117 18
+ 16312 117
= 16313 1
+ 71 17
+ 353 153
+ 16316 117
= 16317 1
+ 70 17
+ 69 16319
+ 153 117
+ 353 16321
= 16322 915
* 117 6
= 1 16324
mulS 17 1
law 16326
refl 16276
law 16328
subst 16325 16276 16319 16327 16329
refl 16320
law 16331
subst 16323 16319 16276 16330 16332
+ 16316 1
+ 353 4984
= 16334 16335
+ 5312 1
+ 946 8
= 16337 16338
all 16339
spec 23 69 1502
spec 16340 70 16341
spec 16336 17 16342
subst 16318 16320 16277 16333 16343
= 16313 4400
refl 16311
law 16346
subst 16345 68 71 1502 16347
subst 16314 16315 16277 16344 16348
mulS 17 8
law 16350
subst 16310 16311 16277 16349 16351
= 16305 243
addS 5 1
law 16354
refl 16275
law 16356
subst 16353 15386 9 16355 16357
subst 16306 16307 16277 16352 16358
intro 16359
gen 16360
mp 16280 16304 16361
gen 16362
gen 16363
mp 75 16274 16364
intro 16365
= 16160 14431
imp 65 16367
all 16368
= 16149 48
ind 65
= 4969 1
= 1 1037
refl 48
law 16374
subst 16373 48 0 4903 16375
subst 16372 0 48 16376 16153
mp 16370 16371 16377
= 16202 1
= 16199 1
+ 64 5
* 6 17
= 1 16382
spec 62 1 1502
spec 61 5 16384
refl 14431
law 16386
subst 16383 14431 16381 16385 16387
= 16199 42
refl 16197
law 16390
subst 16389 59 64 1502 16391
subst 16380 16381 14431 16388 16392
subst 16379 16197 14431 16393 16205
intro 16394
gen 16395
mp 16369 16378 16396
gen 16397
mp 67 16366 16398
intro 16399
* 6 198
+ 16160 198
= 16401 16402
imp 61 16403
all 16404
+ 16149 0
= 14549 16406
ind 61
= 14553 1
+ 4969 0
= 1 16410
add0 16149
law 16412
refl 16406
law 16414
subst 16411 16406 16149 16413 16415
subst 4732 16149 16406 16416 16175
subst 16409 0 16406 16417 14557
mp 16407 16408 16418
* 173 6
= 16420 1
+ 5589 173
= 16422 1
+ 60 6
+ 69 5
+ 16425 173
= 16426 1
+ 60 5
s 16428
+ 16425 17
s 16430
= 16431 1
+ 16197 1
s 16433
+ 16199 5
s 16435
= 16436 1
+ 16197 198
+ 16199 6
= 16439 15388
refl 16438
law 16441
subst 16440 16197 16160 16208 16442
= 1 16439
addS 16197 1
law 16445
subst 16444 16438 16434 16446 16442
subst 16437 16438 16402 16443 16447
= 16431 198
+ 16425 1
+ 894 5
= 16450 16451
+ 450 1
+ 915 5
= 16453 16454
all 16455
spec 29 59 1502
spec 16456 1 16457
spec 16452 5 16458
refl 16429
law 16460
subst 16449 16428 16433 16459 16461
subst 16432 16434 16402 16448 16462
addS 60 5
law 16464
subst 16427 16429 16402 16463 16465
= 16422 15392
subst 16467 58 60 1502 14680
subst 16423 16424 16402 16466 16468
mulS 6 1
law 16470
subst 16421 14678 16402 16469 16471
intro 16472
gen 16473
mp 16405 16419 16474
gen 16475
mp 63 16400 16476
intro 16477
* 51 198
= 16479 198
imp 56 16480
all 16481
* 51 0
= 16483 0
ind 56
mul0 51
law 16486
mp 16484 16485 16487
* 51 6
= 16489 1
+ 55 51
+ 10778 51
= 16492 1
+ 55 0
s 16494
+ 10778 0
s 16496
= 16497 1
s 55
s 10778
= 16500 198
refl 16499
law 16502
subst 16501 55 1 1502 16503
= 16497 198
add0 55
law 16506
refl 16495
law 16508
subst 16505 16494 55 16507 16509
subst 16498 16499 198 16504 16510
addS 55 0
law 16512
subst 16493 16495 198 16511 16513
mulS 51 1
law 16515
subst 16490 16491 198 16514 16516
intro 16517
gen 16518
mp 16482 16488 16519
mp 57 16478 16520
intro 16521
= 10328 1
+ 16149 1
+ 4969 5
= 16525 1
= 16525 13
refl 16524
law 16528
subst 16527 16149 0 16153 16529
subst 16526 2 1 5251 16530
mulS 1 0
law 16532
subst 16523 16524 1 16531 16533
gen 16534
mp 54 16522 16535
intro 16536
* 0 198
= 16538 0
imp 49 16539
all 16540
* 0 0
= 16542 0
ind 49
mul0 0
law 16545
mp 16543 16544 16546
* 0 6
= 16548 1
+ 48 0
+ 1037 0
= 16551 1
add0 48
law 16553
subst 16552 48 0 1502 16554
mulS 0 1
law 16556
subst 16549 16550 0 16555 16557
intro 16558
gen 16559
mp 16541 16547 16560
mp 50 16537 16561
intro 16562
= 118 25
imp 16564 4788
= 133 8
imp 16566 5327
all 16567
spec 40 17 1502
spec 16568 5 16569
spec 16565 1 16570
= 852 1
spec 14 5 12892
subst 16572 13 8 16573 1502
subst 3547 42 8 16574 6160
mp 36 16571 16575
intro 16576
gen 16577
gen 16578
gen 16579
mp 47 16563 16580
intro 16581
+ 17 198
= 16583 15386
imp 16584 37
imp 38 16585
all 16586
= 6967 12896
imp 16588 109
ind 38
subst 16117 12896 1 12900 1502
subst 962 6967 1 16591 6973
intro 16592
mp 16589 16590 16593
= 15435 9
inj 25 8
law 16596
+ 117 6
= 16598 1
subst 16599 15386 9 16355 1502
= 1 16598
addS 17 1
law 16602
refl 16583
law 16604
subst 16601 16583 15435 16603 16605
subst 15437 16583 9 16600 16606
mp 16595 16597 16607
mp 36 1502 16608
intro 16609
intro 16610
gen 16611
mp 16587 16594 16612
gen 16613
gen 16614
mp 41 16582 16615
intro 16616
+ 117 18
= 16618 1
+ 825 5
= 16620 1
+ 6586 1
= 842 11004
spec 10242 17 10243
spec 16623 1 16624
= 16620 13
refl 19
law 16627
subst 16626 18 6586 6600 16628
subst 16621 16622 31 16625 16629
= 1 16620
+ 825 1
= 16632 11003
spec 4353 5 4354
spec 16633 1 16634
subst 16631 19 20 16635 16628
subst 16619 19 31 16630 16636
gen 16637
gen 16638
gen 16639
mp 35 16617 16640
intro 16641
+ 17 13
+ 140 17
= 1 16644
spec 4353 1 4354
spec 10241 5 16646
refl 26
law 16648
subst 16645 26 16643 16647 16649
= 16618 118
refl 20
law 16652
subst 16651 8 13 7382 16653
subst 16619 16643 26 16650 16654
subst 16621 20 26 16655 16635
gen 16656
gen 16657
gen 16658
mp 30 16642 16659
intro 16660
+ 18 198
+ 17 15386
= 16662 16663
imp 21 16664
all 16665
+ 8 0
+ 5 12896
= 16667 16668
ind 21
+ 18 0
= 16671 1
= 18 25
= 1 6967
refl 12896
law 16675
subst 16674 12896 1 12900 16676
subst 16673 1 12896 16677 6975
add0 8
law 16679
subst 16672 8 16668 16678 16680
mp 16669 16670 16681
+ 825 6
= 16683 1
s 19
s 16620
= 16686 1
s 20
s 16618
= 16689 1
+ 17 9
+ 117 16308
= 16692 118
= 1 15400
subst 16694 15386 9 16355 15412
refl 16691
law 16696
subst 16693 9 15386 16695 16697
= 1 16692
addS 17 8
law 16700
subst 16699 16691 16688 16701 16697
subst 16690 16691 16663 16698 16702
= 16686 198
refl 16685
law 16705
subst 16704 19 20 1502 16706
subst 16687 16688 16663 16703 16707
addS 18 1
law 16709
subst 16684 16685 16663 16708 16710
intro 16711
gen 16712
mp 16666 16682 16713
gen 16714
gen 16715
mp 24 16661 16716
intro 16717
= 15386 12838
imp 14 16719
all 16720
= 12896 2
ind 14
= 1 7417
refl 2
law 16725
subst 16724 2 1 5251 16726
subst 16115 1 2 16727 12900
mp 16722 16723 16728
= 16308 1
s 13
= 1 12841
spec 11 1 1502
spec 10 5 16733
subst 16732 12838 16731 16734 12912
= 16308 198
refl 9
law 16737
subst 16736 8 13 1502 16738
subst 16730 16731 12838 16735 16739
subst 15401 9 12838 16740 16355
intro 16741
gen 16742
mp 16721 16729 16743
gen 16744
mp 16 16718 16745
intro 16746
+ 6 198
s 15386
= 16748 16749
imp 10 16750
all 16751
+ 198 0
= 16753 12897
ind 10
+ 6 0
= 16756 1
subst 15341 1 12896 16677 15363
add0 198
law 16759
subst 16757 198 12897 16758 16760
mp 16754 16755 16761
+ 173 6
= 16763 1
s 7
s 12844
= 16766 1
s 9
s 16308
= 16769 198
refl 16768
law 16771
subst 16770 9 15386 16695 16772
= 16766 198
refl 16765
law 16775
subst 16774 7 9 1502 16776
subst 16767 16768 16749 16773 16777
addS 6 1
law 16779
subst 16764 16765 16749 16778 16780
intro 16781
gen 16782
mp 16752 16762 16783
gen 16784
mp 12 16747 16785
intro 16786
+ 0 198
= 16788 198
imp 3 16789
all 16790
+ 0 0
= 16792 0
ind 3
add0 0
law 16795
mp 16793 16794 16796
+ 0 6
= 16798 1
s 2
s 7417
= 16801 198
refl 16800
law 16803
subst 16802 2 1 1502 16804
addS 0 1
law 16806
subst 16799 16800 198 16805 16807
intro 16808
gen 16809
mp 16791 16797 16810
mp 4 16787 16811"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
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
noncomputable def part7 := take Peanis.Theory.pa part6.rest 8
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 10
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 6
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 8
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 1
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 1 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 8 result7
    (link Peanis.Theory.pa target part7.rest 10 result8
    (link Peanis.Theory.pa target part8.rest 6 result9
    (link Peanis.Theory.pa target part9.rest 8 result10
    (link Peanis.Theory.pa target part10.rest 1 result11 bodyOk))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n4) * n3))) + n7)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n10) + n13) = n4) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ n10) * n1))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n10) * n3))) → False)) → False) → (((∀ n13 : Nat, ((n2 = ((n13 * (Nat.succ ((Nat.succ n10) * n3))) + n12)) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((((((n5 = 0) → (n14 = n13)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n5) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = n5) → False)) → False) → (((∀ n15 : Nat, ((((n5 * n15) + n14) = n13) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ (n11 + n13)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n1))) → False)) → False) → (((∀ n15 : Nat, ((n0 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n1))) + (n11 + n13))) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ (n12 + n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n3))) → False)) → False) → (((∀ n15 : Nat, ((n2 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n3))) + (n12 + n14))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (((((n5 = 0) → (n8 = n6)) → ((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n5) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n5) → False)) → False) → (((∀ n10 : Nat, ((((n5 * n10) + n8) = n6) → False)) → False) → False)) → False)) → False)) → False) → (((((n5 = 0) → (n9 = n7)) → ((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n5) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n5) → False)) → False) → (((∀ n10 : Nat, ((((n5 * n10) + n9) = n7) → False)) → False) → False)) → False)) → False)) → False) → (n8 = n9)))))))))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → (((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n4) * n3))) + n7)))) → ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n10) + n13) = n4)) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ n10) * n1))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n10) * n3)))) ∧ (∃ n13 : Nat, (n2 = ((n13 * (Nat.succ ((Nat.succ n10) * n3))) + n12)))) → (∃ n13 : Nat, (∃ n14 : Nat, ((((n5 = 0) → (n14 = n13)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n5)) → ((∃ n15 : Nat, (((Nat.succ n14) + n15) = n5)) ∧ (∃ n15 : Nat, (((n5 * n15) + n14) = n13))))) ∧ (((∃ n15 : Nat, (((Nat.succ (n11 + n13)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n1)))) ∧ (∃ n15 : Nat, (n0 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n1))) + (n11 + n13))))) ∧ ((∃ n15 : Nat, (((Nat.succ (n12 + n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n3)))) ∧ (∃ n15 : Nat, (n2 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n3))) + (n12 + n14))))))))))))))) → ((((n5 = 0) → (n8 = n6)) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n5)) → ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n5)) ∧ (∃ n10 : Nat, (((n5 * n10) + n8) = n6))))) → ((((n5 = 0) → (n9 = n7)) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n5)) → ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n5)) ∧ (∃ n10 : Nat, (((n5 * n10) + n9) = n7))))) → (n8 = n9))))))))))))))))))) :=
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
