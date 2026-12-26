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
* 6 2
= 82 0
imp 83 10
all 84
imp 85 10
= 82 14
imp 87 10
all 88
imp 89 10
= 82 4
imp 91 10
all 92
imp 93 10
imp 86 90
imp 94 95
all 96
imp 97 10
imp 90 98
imp 99 10
imp 100 10
imp 86 101
imp 102 10
v n5
+ 104 0
+ 105 14
+ 106 2
+ 4 6
= 107 108
imp 109 10
all 110
imp 111 10
+ 26 6
+ 113 4
s 114
+ 115 2
= 116 104
imp 117 10
all 118
imp 119 10
+ 33 14
s 121
* 122 40
s 123
= 32 124
imp 125 10
all 126
imp 127 10
v n9
* 2 124
+ 130 6
= 129 131
imp 132 10
all 133
imp 134 10
imp 135 10
imp 128 136
imp 137 10
+ 121 104
s 139
* 140 40
s 141
= 32 142
imp 143 10
all 144
imp 145 10
* 2 142
+ 147 6
= 129 148
imp 149 10
all 150
imp 151 10
imp 152 10
imp 146 153
imp 154 10
imp 138 155
imp 155 138
imp 157 10
imp 156 158
imp 159 10
all 160
imp 120 161
all 162
+ 113 0
s 164
+ 165 2
= 166 104
imp 167 10
all 168
imp 169 10
+ 121 4
s 171
* 172 40
s 173
= 32 174
imp 175 10
all 176
imp 177 10
* 2 174
+ 179 6
= 129 180
imp 181 10
all 182
imp 183 10
imp 184 10
imp 178 185
imp 186 10
imp 138 187
imp 187 138
imp 189 10
imp 188 190
imp 191 10
all 192
imp 170 193
all 194
+ 113 14
s 196
+ 197 2
= 198 104
imp 199 10
all 200
imp 201 10
+ 121 0
s 203
* 204 40
s 205
= 32 206
imp 207 10
all 208
imp 209 10
* 2 206
+ 211 6
= 129 212
imp 213 10
all 214
imp 215 10
imp 216 10
imp 210 217
imp 218 10
imp 138 219
imp 219 138
imp 221 10
imp 220 222
imp 223 10
all 224
imp 202 225
all 226
imp 195 227
imp 163 228
imp 112 229
imp 103 230
all 231
all 232
all 233
all 234
all 235
all 236
all 237
imp 238 10
imp 81 239
imp 240 10"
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
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 59 0
imp 94 89
all 95
imp 96 89
all 97
= 8 5
imp 99 89
all 100
imp 101 89
all 102
= 2 5
imp 104 89
all 105
imp 106 89
all 107
= 8 6
imp 109 89
all 110
imp 111 89
all 112
= 5 1
= 25 5
imp 115 89
all 116
imp 117 89
imp 114 118
all 119
all 120
v n3
+ 122 1
= 123 17
imp 124 89
all 125
imp 126 89
= 123 5
imp 128 89
all 129
imp 130 89
imp 118 131
imp 127 132
all 133
all 134
all 135
v n4
+ 137 1
= 138 122
imp 139 89
all 140
imp 141 89
+ 137 17
+ 143 1
+ 122 5
= 144 145
imp 146 89
all 147
imp 148 89
imp 118 149
imp 142 150
all 151
all 152
all 153
all 154
* 137 17
+ 156 1
* 122 5
= 157 158
imp 159 89
all 160
imp 161 89
imp 118 162
imp 142 163
all 164
all 165
all 166
all 167
+ 145 1
= 169 18
imp 170 89
all 171
imp 172 89
imp 173 127
all 174
all 175
all 176
s 17
+ 178 1
= 179 6
imp 180 89
all 181
imp 182 89
imp 118 183
all 184
all 185
= 7 5
imp 187 89
all 188
imp 189 89
imp 190 89
all 191
= 179 5
imp 193 89
all 194
imp 195 89
imp 114 89
imp 196 197
all 198
all 199
= 1 0
imp 201 89
s 1
= 5 203
imp 204 89
all 205
imp 206 89
imp 202 207
all 208
imp 118 89
= 8 17
imp 211 89
all 212
imp 213 89
imp 210 214
all 215
all 216
imp 197 196
imp 118 218
all 219
all 220
imp 214 114
imp 118 222
all 223
all 224
+ 51 1
= 226 6
imp 227 89
all 228
imp 229 89
all 230
= 226 17
imp 232 89
all 233
imp 234 89
= 226 5
imp 236 89
all 237
imp 238 89
= 226 69
imp 240 89
all 241
imp 242 89
imp 239 243
imp 235 244
all 245
all 246
* 122 1
= 248 17
imp 249 89
all 250
imp 251 89
= 248 69
imp 253 89
all 254
imp 255 89
imp 252 256
all 257
all 258
all 259
imp 183 118
all 261
all 262
= 25 69
imp 264 89
all 265
imp 266 89
imp 239 267
all 268
all 269
= 8 122
imp 271 89
all 272
imp 273 89
= 59 17
imp 275 89
all 276
imp 277 89
imp 274 278
imp 239 279
all 280
imp 131 89
imp 281 282
imp 283 89
imp 284 89
imp 239 285
imp 286 89
imp 287 89
all 288
imp 289 89
all 290
all 291
s 122
= 7 293
imp 294 89
all 295
imp 296 89
* 293 1
+ 298 5
= 299 17
imp 300 89
all 301
imp 302 89
imp 303 89
imp 297 304
imp 305 89
imp 306 89
all 307
imp 308 89
all 309
all 310
* 178 122
s 312
= 7 313
imp 314 89
all 315
imp 316 89
* 313 1
+ 318 5
= 319 137
imp 320 89
all 321
imp 322 89
imp 323 89
imp 317 324
imp 325 89
* 1 313
+ 327 5
= 137 328
imp 329 89
all 330
imp 331 89
imp 332 89
imp 317 333
imp 334 89
imp 326 335
all 336
all 337
all 338
all 339
imp 335 89
all 341
imp 342 89
all 343
all 344
all 345
imp 239 207
all 347
* 5 5
* 5 349
s 350
= 58 351
imp 352 89
all 353
imp 354 89
imp 239 355
all 356
* 122 17
* 358 59
* 158 70
= 359 360
all 361
all 362
all 363
all 364
= 226 137
imp 366 89
all 367
imp 368 89
= 8 137
imp 370 89
all 371
imp 372 89
v n5
= 59 374
imp 375 89
all 376
imp 377 89
imp 373 378
imp 239 379
all 380
= 25 122
imp 382 89
all 383
imp 384 89
= 7 17
imp 386 89
all 387
imp 388 89
* 178 374
s 390
* 391 5
* 293 374
s 393
* 394 1
s 395
= 392 396
imp 397 89
all 398
imp 399 89
imp 400 89
all 401
imp 402 89
imp 389 403
imp 385 404
imp 381 405
imp 369 406
all 407
all 408
all 409
all 410
s 70
* 5 412
+ 413 1
* 17 414
s 415
s 69
* 417 412
= 416 418
all 419
all 420
all 421
= 59 122
imp 423 89
all 424
imp 425 89
imp 214 426
imp 239 427
all 428
= 7 122
imp 430 89
all 431
imp 432 89
* 6 137
s 434
* 435 1
* 293 137
s 437
* 438 17
s 439
= 436 440
imp 441 89
all 442
imp 443 89
imp 433 444
all 445
imp 446 89
all 447
imp 448 89
imp 429 449
imp 235 450
all 451
all 452
s 298
+ 358 5
* 454 455
+ 17 456
* 1 455
+ 458 17
* 459 293
+ 460 5
= 457 461
all 462
all 463
all 464
all 465
= 179 438
imp 467 89
all 468
imp 469 89
* 1 438
+ 471 17
= 374 472
imp 473 89
all 474
imp 475 89
imp 476 89
imp 470 477
imp 478 89
* 438 1
= 480 5
imp 481 89
all 482
imp 483 89
+ 374 5
= 485 472
imp 486 89
all 487
imp 488 89
imp 489 89
imp 470 490
imp 491 89
imp 484 492
imp 479 493
all 494
all 495
all 496
all 497
all 498
= 226 122
imp 500 89
all 501
imp 502 89
= 59 137
imp 504 89
all 505
imp 506 89
imp 274 507
imp 239 508
all 509
= 5 472
imp 511 89
all 512
imp 513 89
imp 514 89
imp 470 515
imp 516 89
= 179 374
imp 518 89
all 519
imp 520 89
v n6
* 178 522
s 523
= 7 524
imp 525 89
all 526
imp 527 89
v n7
* 1 524
+ 530 5
= 529 531
imp 532 89
all 533
imp 534 89
imp 535 89
imp 528 536
imp 537 89
= 122 531
imp 539 89
all 540
imp 541 89
imp 542 89
imp 528 543
imp 544 89
imp 538 545
imp 521 546
all 547
all 548
imp 549 89
imp 517 550
imp 551 89
imp 552 89
all 553
imp 554 89
imp 274 555
imp 510 556
imp 503 557
all 558
all 559
all 560
all 561
imp 335 373
all 563
all 564
all 565
all 566
imp 210 389
all 568
all 569
s 137
+ 571 1
s 374
= 572 573
imp 574 89
all 575
imp 576 89
* 571 5
+ 578 122
= 579 374
* 571 1
+ 581 17
= 582 374
imp 583 214
imp 580 584
imp 577 585
all 586
all 587
all 588
all 589
all 590
all 591
= 179 293
imp 593 89
all 594
imp 595 89
+ 298 17
= 597 137
imp 598 89
all 599
imp 600 89
imp 601 89
imp 596 602
imp 603 89
= 299 137
imp 605 89
all 606
imp 607 89
imp 608 89
imp 297 609
imp 610 89
imp 611 114
imp 604 612
all 613
all 614
all 615
all 616
imp 335 326
all 618
all 619
all 620
all 621
= 7 438
imp 623 89
all 624
imp 625 89
+ 471 5
= 374 627
imp 628 89
all 629
imp 630 89
imp 631 89
imp 626 632
imp 633 89
imp 634 114
imp 479 635
all 636
all 637
all 638
all 639
all 640
= 138 5
imp 642 89
all 643
imp 644 89
* 178 137
s 646
= 7 647
imp 648 89
all 649
imp 650 89
* 1 647
+ 652 5
= 122 653
imp 654 89
all 655
imp 656 89
imp 657 89
imp 651 658
imp 659 89
imp 538 660
imp 521 661
all 662
all 663
imp 664 89
all 665
imp 666 89
imp 645 667
imp 281 668
imp 239 669
all 670
all 671
all 672
all 673
+ 293 1
s 578
= 675 676
imp 677 89
all 678
imp 679 89
* 1 676
+ 681 122
= 17 682
imp 683 89
all 684
imp 685 89
imp 686 89
imp 680 687
imp 688 89
= 179 522
imp 690 89
all 691
imp 692 89
* 178 529
s 694
= 7 695
imp 696 89
all 697
imp 698 89
v n8
* 1 695
+ 701 5
= 700 702
imp 703 89
all 704
imp 705 89
imp 706 89
imp 699 707
imp 708 89
imp 709 335
imp 693 710
all 711
all 712
imp 713 89
imp 689 714
imp 715 89
imp 716 89
all 717
imp 718 89
imp 719 89
all 720
imp 721 89
all 722
all 723
all 724
all 725
imp 426 278
imp 507 727
all 728
imp 729 89
imp 278 730
imp 731 89
imp 732 89
imp 426 733
imp 734 89
imp 507 278
imp 426 736
all 737
imp 738 89
imp 426 739
imp 740 89
imp 741 89
imp 278 742
imp 743 89
imp 735 744
all 745
all 746
all 747
imp 196 89
imp 749 214
all 750
all 751
= 179 122
imp 753 89
all 754
imp 755 89
imp 756 239
imp 211 757
all 758
all 759
all 760
= 69 1
= 5 0
imp 763 89
imp 239 764
imp 762 765
all 766
all 767
all 768
* 571 374
s 770
= 7 771
imp 772 89
all 773
imp 774 89
* 1 771
+ 776 5
= 522 777
imp 778 89
all 779
imp 780 89
imp 781 89
imp 775 782
imp 783 89
= 7 394
imp 785 89
all 786
imp 787 89
* 1 394
+ 789 5
= 522 790
imp 791 89
all 792
imp 793 89
imp 794 89
imp 788 795
imp 796 89
imp 784 797
imp 797 784
imp 799 89
imp 798 800
imp 801 89
all 802
= 7 391
imp 804 89
all 805
imp 806 89
* 1 391
+ 808 5
= 522 809
imp 810 89
all 811
imp 812 89
imp 813 89
imp 807 814
imp 815 89
imp 797 816
imp 816 797
imp 818 89
imp 817 819
imp 820 89
all 821
imp 784 816
imp 816 784
imp 824 89
imp 823 825
imp 826 89
all 827
imp 822 828
imp 803 829
all 830
all 831
all 832
all 833
all 834
= 572 122
imp 836 89
all 837
imp 838 89
s 143
+ 840 1
= 841 145
imp 842 89
all 843
imp 844 89
imp 118 845
imp 839 846
all 847
all 848
all 849
all 850
= 374 653
imp 852 89
all 853
imp 854 89
imp 855 89
imp 651 856
imp 857 89
imp 634 858
imp 858 634
imp 860 89
imp 859 861
imp 862 89
all 863
imp 859 89
imp 860 865
imp 866 89
all 867
imp 864 868
all 869
all 870
all 871
all 872
imp 335 335
imp 874 89
imp 874 875
imp 876 89
all 877
all 878
all 879
all 880
+ 137 5
+ 882 17
s 883
+ 884 1
= 885 122
imp 886 89
all 887
imp 888 89
+ 374 17
s 890
* 891 522
s 892
= 7 893
imp 894 89
all 895
imp 896 89
* 1 893
+ 898 5
= 529 899
imp 900 89
all 901
imp 902 89
imp 903 89
imp 897 904
imp 905 89
+ 890 122
s 907
* 908 522
s 909
= 7 910
imp 911 89
all 912
imp 913 89
* 1 910
+ 915 5
= 529 916
imp 917 89
all 918
imp 919 89
imp 920 89
imp 914 921
imp 922 89
imp 906 923
imp 923 906
imp 925 89
imp 924 926
imp 927 89
all 928
imp 889 929
all 930
* 17 122
+ 485 932
s 933
+ 934 1
= 935 137
imp 936 89
all 937
imp 938 89
+ 522 17
s 940
* 941 529
s 942
= 7 943
imp 944 89
all 945
imp 946 89
* 1 943
+ 948 5
= 700 949
imp 950 89
all 951
imp 952 89
imp 953 89
imp 947 954
imp 955 89
* 122 137
+ 940 957
s 958
* 959 529
s 960
= 7 961
imp 962 89
all 963
imp 964 89
* 1 961
+ 966 5
= 700 967
imp 968 89
all 969
imp 970 89
imp 971 89
imp 965 972
imp 973 89
imp 956 974
imp 974 956
imp 976 89
imp 975 977
imp 978 89
all 979
imp 939 980
all 981
all 982
imp 931 983
all 984
all 985
all 986
all 987
all 988
+ 700 5
+ 990 374
s 991
+ 992 1
= 993 529
imp 994 89
all 995
imp 996 89
v n9
+ 998 17
s 999
v n10
* 1000 1001
s 1002
= 7 1003
imp 1004 89
all 1005
imp 1006 89
v n11
* 1 1003
+ 1009 5
= 1008 1010
imp 1011 89
all 1012
imp 1013 89
imp 1014 89
imp 1007 1015
imp 1016 89
+ 999 522
s 1018
* 1019 1001
s 1020
= 7 1021
imp 1022 89
all 1023
imp 1024 89
* 1 1021
+ 1026 5
= 1008 1027
imp 1028 89
all 1029
imp 1030 89
imp 1031 89
imp 1025 1032
imp 1033 89
imp 1017 1034
imp 1034 1017
imp 1036 89
imp 1035 1037
imp 1038 89
all 1039
imp 997 1040
all 1041
+ 700 374
+ 1043 5
+ 1044 522
s 1045
+ 1046 1
= 1047 529
imp 1048 89
all 1049
imp 1050 89
+ 998 522
+ 1052 17
s 1053
* 1054 1001
s 1055
= 7 1056
imp 1057 89
all 1058
imp 1059 89
* 1 1056
+ 1061 5
= 1008 1062
imp 1063 89
all 1064
imp 1065 89
imp 1066 89
imp 1060 1067
imp 1068 89
+ 1053 529
s 1070
* 1071 1001
s 1072
= 7 1073
imp 1074 89
all 1075
imp 1076 89
* 1 1073
+ 1078 5
= 1008 1079
imp 1080 89
all 1081
imp 1082 89
imp 1083 89
imp 1077 1084
imp 1085 89
imp 1069 1086
imp 1086 1069
imp 1088 89
imp 1087 1089
imp 1090 89
all 1091
imp 1051 1092
all 1093
+ 529 137
+ 1095 137
+ 1096 1
= 1097 522
imp 1098 89
all 1099
imp 1100 89
= 675 137
imp 1102 89
all 1103
imp 1104 89
+ 17 137
= 145 1106
* 137 203
= 1108 122
+ 700 137
s 1110
* 1111 998
s 1112
= 7 1113
imp 1114 89
all 1115
imp 1116 89
* 1 1113
+ 1118 5
= 1001 1119
imp 1120 89
all 1121
imp 1122 89
imp 1123 89
imp 1117 1124
imp 1125 89
+ 1110 522
s 1127
* 1128 998
s 1129
= 7 1130
imp 1131 89
all 1132
imp 1133 89
* 1 1130
+ 1135 5
= 1001 1136
imp 1137 89
all 1138
imp 1139 89
imp 1140 89
imp 1134 1141
imp 1142 89
imp 1126 1143
imp 1143 1126
imp 1145 89
imp 1144 1146
imp 1147 89
all 1148
imp 1109 1149
imp 1107 1150
imp 1105 1151
imp 1101 1152
imp 1094 1153
imp 1042 1154
all 1155
all 1156
all 1157
all 1158
all 1159
all 1160
all 1161
all 1162
all 1163
+ 522 5
+ 1165 122
s 1166
+ 1167 1
= 1168 374
imp 1169 89
all 1170
imp 1171 89
+ 529 17
s 1173
* 1174 700
s 1175
= 7 1176
imp 1177 89
all 1178
imp 1179 89
* 1 1176
+ 1181 5
= 998 1182
imp 1183 89
all 1184
imp 1185 89
imp 1186 89
imp 1180 1187
imp 1188 89
+ 1173 137
s 1190
* 1191 700
s 1192
= 7 1193
imp 1194 89
all 1195
imp 1196 89
* 1 1193
+ 1198 5
= 998 1199
imp 1200 89
all 1201
imp 1202 89
imp 1203 89
imp 1197 1204
imp 1205 89
imp 1189 1206
imp 1206 1189
imp 1208 89
imp 1207 1209
imp 1210 89
all 1211
imp 1172 1212
all 1213
+ 522 122
+ 1215 5
+ 1216 137
s 1217
+ 1218 1
= 1219 374
imp 1220 89
all 1221
imp 1222 89
+ 1095 17
s 1224
* 1225 700
s 1226
= 7 1227
imp 1228 89
all 1229
imp 1230 89
* 1 1227
+ 1232 5
= 998 1233
imp 1234 89
all 1235
imp 1236 89
imp 1237 89
imp 1231 1238
imp 1239 89
+ 1224 374
s 1241
* 1242 700
s 1243
= 7 1244
imp 1245 89
all 1246
imp 1247 89
* 1 1244
+ 1249 5
= 998 1250
imp 1251 89
all 1252
imp 1253 89
imp 1254 89
imp 1248 1255
imp 1256 89
imp 1240 1257
imp 1257 1240
imp 1259 89
imp 1258 1260
imp 1261 89
all 1262
imp 1223 1263
all 1264
+ 890 17
+ 1266 1
= 1267 137
imp 1268 89
all 1269
imp 1270 89
+ 5 122
s 1272
+ 1273 1
= 1274 17
imp 1275 89
all 1276
imp 1277 89
+ 940 137
s 1279
* 1280 529
s 1281
= 7 1282
imp 1283 89
all 1284
imp 1285 89
* 1 1282
+ 1287 5
= 700 1288
imp 1289 89
all 1290
imp 1291 89
imp 1292 89
imp 1286 1293
imp 1294 89
imp 956 1295
imp 1295 956
imp 1297 89
imp 1296 1298
imp 1299 89
all 1300
imp 1278 1301
imp 389 1302
imp 1271 1303
imp 1265 1304
imp 1214 1305
all 1306
all 1307
all 1308
all 1309
all 1310
all 1311
all 1312
+ 485 17
s 1314
+ 1315 1
= 1316 137
imp 1317 89
all 1318
imp 1319 89
+ 940 122
s 1321
* 1322 529
s 1323
= 7 1324
imp 1325 89
all 1326
imp 1327 89
* 1 1324
+ 1329 5
= 700 1330
imp 1331 89
all 1332
imp 1333 89
imp 1334 89
imp 1328 1335
imp 1336 89
imp 956 1337
imp 1337 956
imp 1339 89
imp 1338 1340
imp 1341 89
all 1342
imp 1320 1343
all 1344
+ 890 5
+ 1346 122
s 1347
+ 1348 1
= 1349 137
imp 1350 89
all 1351
imp 1352 89
+ 1215 17
s 1354
* 1355 529
s 1356
= 7 1357
imp 1358 89
all 1359
imp 1360 89
* 1 1357
+ 1362 5
= 700 1363
imp 1364 89
all 1365
imp 1366 89
imp 1367 89
imp 1361 1368
imp 1369 89
+ 1354 137
s 1371
* 1372 529
s 1373
= 7 1374
imp 1375 89
all 1376
imp 1377 89
* 1 1374
+ 1379 5
= 700 1380
imp 1381 89
all 1382
imp 1383 89
imp 1384 89
imp 1378 1385
imp 1386 89
imp 1370 1387
imp 1387 1370
imp 1389 89
imp 1388 1390
imp 1391 89
all 1392
imp 1353 1393
all 1394
+ 882 5
+ 1396 1
= 1397 122
imp 1398 89
all 1399
imp 1400 89
= 70 5
imp 1402 89
all 1403
imp 1404 89
+ 485 122
s 1406
+ 1407 1
= 1408 137
imp 1409 89
all 1410
imp 1411 89
imp 1412 1301
all 1413
imp 1405 1414
imp 239 1415
imp 1401 1416
imp 1395 1417
imp 1345 1418
all 1419
all 1420
all 1421
all 1422
all 1423
all 1424
imp 202 118
imp 1405 1426
all 1427
all 1428
imp 735 426
all 1430
all 1431
all 1432
= 8 0
imp 1434 89
all 1435
imp 1436 89
imp 1437 201
all 1438
= 248 18
imp 1440 89
all 1441
imp 1442 89
= 248 5
imp 1444 89
all 1445
imp 1446 89
imp 1443 1447
imp 252 1448
all 1449
all 1450
all 1451
imp 1443 252
imp 1447 1453
all 1454
all 1455
all 1456
+ 17 158
+ 0 248
= 1458 1459
imp 1460 89
all 1461
imp 1462 89
imp 1463 89
all 1464
imp 1465 89
imp 1466 1405
all 1467
all 1468
* 374 5
+ 137 1470
* 374 1
+ 122 1472
= 1471 1473
imp 1474 89
all 1475
imp 1476 89
imp 1477 89
all 1478
imp 1479 89
+ 122 1470
+ 17 1472
= 1481 1482
imp 1483 89
all 1484
imp 1485 89
imp 1486 89
all 1487
imp 1488 89
= 1471 1482
imp 1490 89
all 1491
imp 1492 89
imp 1493 89
all 1494
imp 1495 89
imp 1489 1496
imp 1480 1497
all 1498
all 1499
all 1500
all 1501
* 137 5
+ 122 1503
* 137 1
+ 17 1505
= 1504 1506
imp 1507 89
all 1508
imp 1509 89
imp 1510 89
all 1511
imp 1512 89
+ 17 1503
+ 122 1505
= 1514 1515
imp 1516 89
all 1517
imp 1518 89
imp 1519 89
all 1520
imp 1521 89
imp 1513 1522
all 1523
all 1524
all 1525
= 1505 122
imp 1527 89
all 1528
imp 1529 89
imp 1513 1489
imp 1530 1531
all 1532
all 1533
all 1534
all 1535
imp 1405 1466
all 1537
all 1538
imp 378 278
imp 507 1540
all 1541
imp 1542 89
imp 507 1543
imp 1544 89
imp 1545 89
imp 426 1546
imp 1547 89
imp 426 1540
all 1549
imp 1550 89
imp 507 1551
imp 1552 89
imp 1553 89
imp 278 1554
imp 1555 89
imp 1548 1556
imp 1480 1557
all 1558
all 1559
all 1560
all 1561
imp 735 278
all 1563
all 1564
all 1565
+ 122 17
= 59 1567
imp 1568 89
all 1569
imp 1570 89
+ 137 122
= 59 1572
imp 1573 89
all 1574
imp 1575 89
imp 1576 727
all 1577
imp 1578 89
imp 278 1579
imp 1580 89
imp 1581 89
imp 1571 1582
imp 1583 89
+ 374 1567
+ 1585 17
+ 1586 1
= 1587 882
imp 1588 89
all 1589
imp 1590 89
+ 1216 17
s 1592
+ 1593 1
= 1594 374
imp 1595 89
all 1596
imp 1597 89
+ 1224 122
s 1599
* 1600 700
s 1601
= 7 1602
imp 1603 89
all 1604
imp 1605 89
* 1 1602
+ 1607 5
= 998 1608
imp 1609 89
all 1610
imp 1611 89
imp 1612 89
imp 1606 1613
imp 1614 89
imp 1240 1615
imp 1615 1240
imp 1617 89
imp 1616 1618
imp 1619 89
all 1620
imp 1598 1621
all 1622
+ 1165 17
s 1624
+ 1625 1
= 1626 374
imp 1627 89
all 1628
imp 1629 89
+ 1173 122
s 1631
* 1632 700
s 1633
= 7 1634
imp 1635 89
all 1636
imp 1637 89
* 1 1634
+ 1639 5
= 998 1640
imp 1641 89
all 1642
imp 1643 89
imp 1644 89
imp 1638 1645
imp 1646 89
imp 1189 1647
imp 1647 1189
imp 1649 89
imp 1648 1650
imp 1651 89
all 1652
imp 1630 1653
all 1654
imp 1623 1655
imp 1214 1656
imp 235 1657
imp 503 1658
imp 1591 1659
imp 1584 1660
all 1661
all 1662
all 1663
all 1664
all 1665
all 1666
all 1667
+ 485 1567
s 1669
+ 1670 1
= 1671 137
imp 1672 89
all 1673
imp 1674 89
+ 940 1572
s 1676
* 1677 529
s 1678
= 7 1679
imp 1680 89
all 1681
imp 1682 89
* 1 1679
+ 1684 5
= 700 1685
imp 1686 89
all 1687
imp 1688 89
imp 1689 89
imp 1683 1690
imp 1691 89
imp 956 1692
imp 1692 956
imp 1694 89
imp 1693 1695
imp 1696 89
all 1697
imp 1675 1698
all 1699
imp 1700 1395
imp 1345 1701
all 1702
all 1703
all 1704
all 1705
all 1706
all 1707
imp 1414 1395
all 1709
all 1710
all 1711
all 1712
all 1713
all 1714
= 48 5
imp 1716 89
all 1717
imp 1718 89
imp 1719 201
all 1720
imp 278 114
imp 1405 1722
all 1723
all 1724
= 70 137
imp 1726 89
all 1727
imp 1728 89
= 70 122
imp 1730 89
all 1731
imp 1732 89
imp 507 426
imp 378 1734
all 1735
imp 1736 89
imp 1733 1737
imp 1738 89
imp 1739 89
imp 1729 1740
imp 1741 89
imp 378 736
all 1743
imp 1744 89
imp 426 1745
imp 1746 89
imp 1747 89
imp 507 1748
imp 1749 89
imp 1750 114
imp 1742 1751
all 1752
all 1753
all 1754
all 1755
imp 278 278
imp 278 1757
all 1758
imp 1759 89
imp 92 1760
imp 1761 89
imp 1762 89
imp 92 1763
imp 1764 89
all 1765
imp 97 1757
all 1767
imp 1768 89
imp 92 1769
imp 1770 89
imp 1771 89
imp 97 1772
imp 1773 89
all 1774
imp 97 278
imp 278 1776
all 1777
imp 1778 89
imp 97 1779
imp 1780 89
imp 1781 89
imp 92 1782
imp 1783 89
all 1784
+ 374 122
+ 1786 17
+ 1787 1
= 1788 882
imp 1789 89
all 1790
imp 1791 89
+ 1165 137
s 1793
+ 1794 1
= 1795 374
imp 1796 89
all 1797
imp 1798 89
+ 1173 374
s 1800
* 1801 700
s 1802
= 7 1803
imp 1804 89
all 1805
imp 1806 89
* 1 1803
+ 1808 5
= 998 1809
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
imp 1807 1814
imp 1815 89
imp 1189 1816
imp 1816 1189
imp 1818 89
imp 1817 1819
imp 1820 89
all 1821
imp 1799 1822
all 1823
imp 1214 1655
imp 1824 1825
imp 1792 1826
imp 735 1827
all 1828
all 1829
all 1830
all 1831
all 1832
all 1833
all 1834
hyp
mp 726 1836 1836
mp 1835 1837 1836
intro 1838
intro 1839
= 18 529
imp 1841 1828
all 1842
all 1843
all 1844
all 1845
all 1846
all 1847
all 1848
all 1849
= 18 18
= 1567 1567
+ 522 137
+ 1853 122
+ 1854 1
= 1855 485
imp 1856 89
all 1857
imp 1858 89
+ 529 5
+ 1860 374
s 1861
+ 1862 1
= 1863 522
imp 1864 89
all 1865
imp 1866 89
+ 700 17
s 1868
* 1869 998
s 1870
= 7 1871
imp 1872 89
all 1873
imp 1874 89
* 1 1871
+ 1876 5
= 1001 1877
imp 1878 89
all 1879
imp 1880 89
imp 1881 89
imp 1875 1882
imp 1883 89
+ 1868 522
s 1885
* 1886 998
s 1887
= 7 1888
imp 1889 89
all 1890
imp 1891 89
* 1 1888
+ 1893 5
= 1001 1894
imp 1895 89
all 1896
imp 1897 89
imp 1898 89
imp 1892 1899
imp 1900 89
imp 1884 1901
imp 1901 1884
imp 1903 89
imp 1902 1904
imp 1905 89
all 1906
imp 1867 1907
all 1908
+ 1860 137
s 1910
+ 1911 1
= 1912 522
imp 1913 89
all 1914
imp 1915 89
+ 1868 374
s 1917
* 1918 998
s 1919
= 7 1920
imp 1921 89
all 1922
imp 1923 89
* 1 1920
+ 1925 5
= 1001 1926
imp 1927 89
all 1928
imp 1929 89
imp 1930 89
imp 1924 1931
imp 1932 89
imp 1884 1933
imp 1933 1884
imp 1935 89
imp 1934 1936
imp 1937 89
all 1938
imp 1916 1939
all 1940
+ 1860 17
s 1942
+ 1943 1
= 1944 522
imp 1945 89
all 1946
imp 1947 89
+ 1868 122
s 1949
* 1950 998
s 1951
= 7 1952
imp 1953 89
all 1954
imp 1955 89
* 1 1952
+ 1957 5
= 1001 1958
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
imp 1956 1963
imp 1964 89
imp 1884 1965
imp 1965 1884
imp 1967 89
imp 1966 1968
imp 1969 89
all 1970
imp 1948 1971
all 1972
imp 1941 1973
imp 1909 1974
imp 1859 1975
imp 1750 1976
imp 1852 1977
= 882 1572
= 59 522
imp 1980 89
all 1981
imp 1982 89
imp 1983 727
all 1984
imp 1985 89
imp 278 1986
imp 1987 89
imp 1988 89
imp 378 1989
imp 1990 89
+ 529 374
+ 1992 17
+ 1993 1
= 1994 1165
imp 1995 89
all 1996
imp 1997 89
+ 990 522
s 1999
+ 2000 1
= 2001 529
imp 2002 89
all 2003
imp 2004 89
+ 999 529
s 2006
* 2007 1001
s 2008
= 7 2009
imp 2010 89
all 2011
imp 2012 89
* 1 2009
+ 2014 5
= 1008 2015
imp 2016 89
all 2017
imp 2018 89
imp 2019 89
imp 2013 2020
imp 2021 89
imp 1017 2022
imp 2022 1017
imp 2024 89
imp 2023 2025
imp 2026 89
all 2027
imp 2005 2028
all 2029
+ 990 122
s 2031
+ 2032 1
= 2033 529
imp 2034 89
all 2035
imp 2036 89
+ 999 137
s 2038
* 2039 1001
s 2040
= 7 2041
imp 2042 89
all 2043
imp 2044 89
* 1 2041
+ 2046 5
= 1008 2047
imp 2048 89
all 2049
imp 2050 89
imp 2051 89
imp 2045 2052
imp 2053 89
imp 1017 2054
imp 2054 1017
imp 2056 89
imp 2055 2057
imp 2058 89
all 2059
imp 2037 2060
all 2061
+ 990 17
s 2063
+ 2064 1
= 2065 529
imp 2066 89
all 2067
imp 2068 89
+ 999 122
s 2070
* 2071 1001
s 2072
= 7 2073
imp 2074 89
all 2075
imp 2076 89
* 1 2073
+ 2078 5
= 1008 2079
imp 2080 89
all 2081
imp 2082 89
imp 2083 89
imp 2077 2084
imp 2085 89
imp 1017 2086
imp 2086 1017
imp 2088 89
imp 2087 2089
imp 2090 89
all 2091
imp 2069 2092
all 2093
imp 2062 2094
imp 2030 2095
imp 1998 2096
imp 1991 2097
imp 1979 2098
all 2099
+ 374 137
= 18 2101
+ 700 122
+ 2103 17
+ 2104 1
= 2105 1860
imp 2106 89
all 2107
imp 2108 89
+ 998 5
+ 2110 137
s 2111
+ 2112 1
= 2113 700
imp 2114 89
all 2115
imp 2116 89
+ 1001 17
s 2118
* 2119 1008
s 2120
= 7 2121
imp 2122 89
all 2123
imp 2124 89
v n12
* 1 2121
+ 2127 5
= 2126 2128
imp 2129 89
all 2130
imp 2131 89
imp 2132 89
imp 2125 2133
imp 2134 89
+ 2118 374
s 2136
* 2137 1008
s 2138
= 7 2139
imp 2140 89
all 2141
imp 2142 89
* 1 2139
+ 2144 5
= 2126 2145
imp 2146 89
all 2147
imp 2148 89
imp 2149 89
imp 2143 2150
imp 2151 89
imp 2135 2152
imp 2152 2135
imp 2154 89
imp 2153 2155
imp 2156 89
all 2157
imp 2117 2158
all 2159
+ 2110 122
s 2161
+ 2162 1
= 2163 700
imp 2164 89
all 2165
imp 2166 89
+ 2118 137
s 2168
* 2169 1008
s 2170
= 7 2171
imp 2172 89
all 2173
imp 2174 89
* 1 2171
+ 2176 5
= 2126 2177
imp 2178 89
all 2179
imp 2180 89
imp 2181 89
imp 2175 2182
imp 2183 89
imp 2135 2184
imp 2184 2135
imp 2186 89
imp 2185 2187
imp 2188 89
all 2189
imp 2167 2190
all 2191
+ 2110 17
s 2193
+ 2194 1
= 2195 700
imp 2196 89
all 2197
imp 2198 89
+ 2118 122
s 2200
* 2201 1008
s 2202
= 7 2203
imp 2204 89
all 2205
imp 2206 89
* 1 2203
+ 2208 5
= 2126 2209
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
imp 2207 2214
imp 2215 89
imp 2135 2216
imp 2216 2135
imp 2218 89
imp 2217 2219
imp 2220 89
all 2221
imp 2199 2222
all 2223
imp 2192 2224
imp 2160 2225
imp 2109 2226
imp 735 2227
imp 2102 2228
all 2229
all 2230
+ 522 374
= 18 2232
+ 998 122
+ 2234 17
+ 2235 1
= 2236 882
imp 2237 89
all 2238
imp 2239 89
+ 1001 5
+ 2241 137
s 2242
+ 2243 1
= 2244 374
imp 2245 89
all 2246
imp 2247 89
+ 1008 17
s 2249
* 2250 2126
s 2251
= 7 2252
imp 2253 89
all 2254
imp 2255 89
v n13
* 1 2252
+ 2258 5
= 2257 2259
imp 2260 89
all 2261
imp 2262 89
imp 2263 89
imp 2256 2264
imp 2265 89
+ 2249 374
s 2267
* 2268 2126
s 2269
= 7 2270
imp 2271 89
all 2272
imp 2273 89
* 1 2270
+ 2275 5
= 2257 2276
imp 2277 89
all 2278
imp 2279 89
imp 2280 89
imp 2274 2281
imp 2282 89
imp 2266 2283
imp 2283 2266
imp 2285 89
imp 2284 2286
imp 2287 89
all 2288
imp 2248 2289
all 2290
+ 2241 122
s 2292
+ 2293 1
= 2294 374
imp 2295 89
all 2296
imp 2297 89
+ 2249 137
s 2299
* 2300 2126
s 2301
= 7 2302
imp 2303 89
all 2304
imp 2305 89
* 1 2302
+ 2307 5
= 2257 2308
imp 2309 89
all 2310
imp 2311 89
imp 2312 89
imp 2306 2313
imp 2314 89
imp 2266 2315
imp 2315 2266
imp 2317 89
imp 2316 2318
imp 2319 89
all 2320
imp 2298 2321
all 2322
+ 2241 17
s 2324
+ 2325 1
= 2326 374
imp 2327 89
all 2328
imp 2329 89
+ 2249 122
s 2331
* 2332 2126
s 2333
= 7 2334
imp 2335 89
all 2336
imp 2337 89
* 1 2334
+ 2339 5
= 2257 2340
imp 2341 89
all 2342
imp 2343 89
imp 2344 89
imp 2338 2345
imp 2346 89
imp 2266 2347
imp 2347 2266
imp 2349 89
imp 2348 2350
imp 2351 89
all 2352
imp 2330 2353
all 2354
imp 2323 2355
imp 2291 2356
imp 2240 2357
imp 735 2358
imp 2233 2359
all 2360
all 2361
all 2362
+ 529 522
= 18 2364
* 1174 2257
s 2366
= 7 2367
imp 2368 89
all 2369
imp 2370 89
v n14
* 1 2367
+ 2373 5
= 2372 2374
imp 2375 89
all 2376
imp 2377 89
imp 2378 89
imp 2371 2379
imp 2380 89
* 1801 2257
s 2382
= 7 2383
imp 2384 89
all 2385
imp 2386 89
* 1 2383
+ 2388 5
= 2372 2389
imp 2390 89
all 2391
imp 2392 89
imp 2393 89
imp 2387 2394
imp 2395 89
imp 2381 2396
imp 2396 2381
imp 2398 89
imp 2397 2399
imp 2400 89
all 2401
imp 1799 2402
all 2403
* 1191 2257
s 2405
= 7 2406
imp 2407 89
all 2408
imp 2409 89
* 1 2406
+ 2411 5
= 2372 2412
imp 2413 89
all 2414
imp 2415 89
imp 2416 89
imp 2410 2417
imp 2418 89
imp 2381 2419
imp 2419 2381
imp 2421 89
imp 2420 2422
imp 2423 89
all 2424
imp 1172 2425
all 2426
* 1632 2257
s 2428
= 7 2429
imp 2430 89
all 2431
imp 2432 89
* 1 2429
+ 2434 5
= 2372 2435
imp 2436 89
all 2437
imp 2438 89
imp 2439 89
imp 2433 2440
imp 2441 89
imp 2381 2442
imp 2442 2381
imp 2444 89
imp 2443 2445
imp 2446 89
all 2447
imp 1630 2448
all 2449
imp 2427 2450
imp 2404 2451
imp 1792 2452
imp 735 2453
imp 2365 2454
all 2455
all 2456
all 2457
all 2458
+ 700 529
= 18 2460
v n15
= 2462 1182
imp 2463 89
all 2464
imp 2465 89
imp 2466 89
imp 1180 2467
imp 2468 89
= 2462 1809
imp 2470 89
all 2471
imp 2472 89
imp 2473 89
imp 1807 2474
imp 2475 89
imp 2469 2476
imp 2476 2469
imp 2478 89
imp 2477 2479
imp 2480 89
all 2481
imp 1799 2482
all 2483
= 2462 1199
imp 2485 89
all 2486
imp 2487 89
imp 2488 89
imp 1197 2489
imp 2490 89
imp 2469 2491
imp 2491 2469
imp 2493 89
imp 2492 2494
imp 2495 89
all 2496
imp 1172 2497
all 2498
= 2462 1640
imp 2500 89
all 2501
imp 2502 89
imp 2503 89
imp 1638 2504
imp 2505 89
imp 2469 2506
imp 2506 2469
imp 2508 89
imp 2507 2509
imp 2510 89
all 2511
imp 1630 2512
all 2513
imp 2499 2514
imp 2484 2515
imp 1792 2516
imp 735 2517
imp 2461 2518
all 2519
all 2520
all 2521
all 2522
all 2523
+ 998 700
= 18 2525
imp 2526 1828
all 2527
all 2528
all 2529
all 2530
all 2531
all 2532
spec 1849 18 1836
spec 2533 522 2534
spec 2524 374 2535
spec 2459 137 2536
spec 2363 122 2537
spec 2231 17 2538
spec 2100 5 2539
spec 1978 1 2540
refl 18
law 2542
mp 1851 2541 2543
mp 735 2544 1836
mp 1792 2545 1836
mp 1824 2546 1836
mp 1214 2547 1836
intro 2548
imp 389 1849
all 2550
all 2551
= 7 6
imp 2553 89
all 2554
imp 2555 89
= 7 178
imp 2557 89
all 2558
imp 2559 89
imp 2560 1849
spec 2551 203 1836
spec 2561 1 2562
spec 102 203 1836
mp 2556 2563 2564
gen 2565
intro 2566
all 2561
imp 2551 2568
all 2569
= 7 0
imp 2571 89
all 2572
imp 2573 89
imp 2574 1849
all 2575
ind 2551
spec 191 1 1836
= 179 0
imp 2579 89
all 2580
imp 2581 89
imp 107 196
imp 2582 2583
= 675 17
imp 2585 89
all 2586
imp 2587 89
= 675 5
imp 2589 89
all 2590
imp 2591 89
imp 118 2592
imp 2588 2593
all 2594
spec 135 203 1836
spec 2595 0 2596
spec 2584 1 2597
mp 2574 2598 1836
spec 107 1 1836
mp 107 2599 2600
mp 190 2578 2601
intro 2602
dne 2603
intro 2604
gen 2605
mp 2576 2577 2606
= 17 0
imp 2608 89
imp 37 89
imp 756 89
+ 907 1
= 2612 882
imp 2613 89
all 2614
imp 2615 89
+ 5 17
= 2617 529
= 123 293
imp 2619 89
all 2620
imp 2621 89
= 138 571
imp 2623 89
all 2624
imp 2625 89
= 572 5
imp 2627 89
all 2628
imp 2629 89
imp 2630 645
imp 2626 2631
+ 374 1
= 2633 17
imp 2634 89
all 2635
imp 2636 89
= 2633 5
imp 2638 89
all 2639
imp 2640 89
imp 118 2641
imp 2637 2642
all 2643
spec 135 17 1836
spec 2644 178 2645
spec 2632 5 2646
spec 112 17 1836
mp 2622 2647 2648
mp 2588 2649 1836
+ 1860 122
s 2651
+ 2652 1
= 2653 522
imp 2654 89
all 2655
imp 2656 89
+ 1868 137
s 2658
* 2659 998
s 2660
= 7 2661
imp 2662 89
all 2663
imp 2664 89
* 1 2661
+ 2666 5
= 1001 2667
imp 2668 89
all 2669
imp 2670 89
imp 2671 89
imp 2665 2672
imp 2673 89
imp 1884 2674
imp 2674 1884
imp 2676 89
imp 2675 2677
imp 2678 89
all 2679
imp 2657 2680
all 2681
+ 1 122
= 2683 17
+ 5 137
= 70 2685
imp 2686 89
all 2687
imp 2688 89
+ 17 374
= 59 2690
imp 2691 89
all 2692
imp 2693 89
imp 378 426
imp 2694 2695
all 2696
imp 2697 89
imp 1729 2698
imp 2699 89
imp 2700 89
imp 2689 2701
imp 2702 89
+ 522 2685
+ 2704 137
+ 2705 1
= 2706 890
imp 2707 89
all 2708
imp 2709 89
+ 1860 2690
s 2711
+ 2712 1
= 2713 522
imp 2714 89
all 2715
imp 2716 89
+ 122 522
+ 1868 2718
s 2719
* 2720 998
s 2721
= 7 2722
imp 2723 89
all 2724
imp 2725 89
* 1 2722
+ 2727 5
= 1001 2728
imp 2729 89
all 2730
imp 2731 89
imp 2732 89
imp 2726 2733
imp 2734 89
imp 1884 2735
imp 2735 1884
imp 2737 89
imp 2736 2738
imp 2739 89
all 2740
imp 2717 2741
all 2742
+ 1992 5
+ 2744 122
s 2745
+ 2746 1
= 2747 522
imp 2748 89
all 2749
imp 2750 89
+ 700 522
+ 2752 17
s 2753
* 2754 998
s 2755
= 7 2756
imp 2757 89
all 2758
imp 2759 89
* 1 2756
+ 2761 5
= 1001 2762
imp 2763 89
all 2764
imp 2765 89
imp 2766 89
imp 2760 2767
imp 2768 89
+ 2753 137
s 2770
* 2771 998
s 2772
= 7 2773
imp 2774 89
all 2775
imp 2776 89
* 1 2773
+ 2778 5
= 1001 2779
imp 2780 89
all 2781
imp 2782 89
imp 2783 89
imp 2777 2784
imp 2785 89
imp 2769 2786
imp 2786 2769
imp 2788 89
imp 2787 2789
imp 2790 89
all 2791
imp 2751 2792
all 2793
= 59 2718
imp 2795 89
all 2796
imp 2797 89
imp 1983 278
imp 2798 2799
all 2800
imp 2801 89
imp 378 2802
imp 2803 89
imp 2804 89
imp 2694 2805
imp 2806 89
+ 529 2690
+ 2808 374
+ 2809 1
= 2810 1165
imp 2811 89
all 2812
imp 2813 89
= 226 374
imp 2815 89
all 2816
imp 2817 89
+ 2752 5
+ 2819 17
s 2820
+ 2821 1
= 2822 529
imp 2823 89
all 2824
imp 2825 89
+ 998 529
+ 2827 17
s 2828
* 2829 1001
s 2830
= 7 2831
imp 2832 89
all 2833
imp 2834 89
* 1 2831
+ 2836 5
= 1008 2837
imp 2838 89
all 2839
imp 2840 89
imp 2841 89
imp 2835 2842
imp 2843 89
+ 2828 122
s 2845
* 2846 1001
s 2847
= 7 2848
imp 2849 89
all 2850
imp 2851 89
* 1 2848
+ 2853 5
= 1008 2854
imp 2855 89
all 2856
imp 2857 89
imp 2858 89
imp 2852 2859
imp 2860 89
imp 2844 2861
imp 2861 2844
imp 2863 89
imp 2862 2864
imp 2865 89
all 2866
imp 2826 2867
all 2868
imp 2869 2094
imp 2030 2870
imp 2818 2871
imp 235 2872
imp 2814 2873
imp 2807 2874
+ 700 1567
+ 2876 17
+ 2877 1
= 2878 1860
imp 2879 89
all 2880
imp 2881 89
+ 2234 5
+ 2883 17
s 2884
+ 2885 1
= 2886 700
imp 2887 89
all 2888
imp 2889 89
+ 1001 137
+ 2891 17
s 2892
* 2893 1008
s 2894
= 7 2895
imp 2896 89
all 2897
imp 2898 89
* 1 2895
+ 2900 5
= 2126 2901
imp 2902 89
all 2903
imp 2904 89
imp 2905 89
imp 2899 2906
imp 2907 89
+ 2892 122
s 2909
* 2910 1008
s 2911
= 7 2912
imp 2913 89
all 2914
imp 2915 89
* 1 2912
+ 2917 5
= 2126 2918
imp 2919 89
all 2920
imp 2921 89
imp 2922 89
imp 2916 2923
imp 2924 89
imp 2908 2925
imp 2925 2908
imp 2927 89
imp 2926 2928
imp 2929 89
all 2930
imp 2890 2931
all 2932
imp 2933 2224
imp 2192 2934
imp 235 2935
imp 503 2936
imp 2882 2937
imp 1584 2938
all 2939
+ 998 1567
+ 2941 17
+ 2942 1
= 2943 990
imp 2944 89
all 2945
imp 2946 89
= 2294 998
imp 2948 89
all 2949
imp 2950 89
imp 2951 2321
all 2952
+ 1001 122
+ 2954 5
+ 2955 17
s 2956
+ 2957 1
= 2958 998
imp 2959 89
all 2960
imp 2961 89
+ 1008 137
+ 2963 17
s 2964
* 2965 2126
s 2966
= 7 2967
imp 2968 89
all 2969
imp 2970 89
* 1 2967
+ 2972 5
= 2257 2973
imp 2974 89
all 2975
imp 2976 89
imp 2977 89
imp 2971 2978
imp 2979 89
+ 2964 122
s 2981
* 2982 2126
s 2983
= 7 2984
imp 2985 89
all 2986
imp 2987 89
* 1 2984
+ 2989 5
= 2257 2990
imp 2991 89
all 2992
imp 2993 89
imp 2994 89
imp 2988 2995
imp 2996 89
imp 2980 2997
imp 2997 2980
imp 2999 89
imp 2998 3000
imp 3001 89
all 3002
imp 2962 3003
all 3004
= 2326 998
imp 3006 89
all 3007
imp 3008 89
imp 3009 2353
all 3010
imp 3005 3011
imp 2953 3012
imp 235 3013
imp 503 3014
imp 2947 3015
imp 1584 3016
all 3017
all 3018
+ 1001 1567
+ 3020 17
+ 3021 1
= 3022 882
imp 3023 89
all 3024
imp 3025 89
+ 1008 5
+ 3027 122
s 3028
+ 3029 1
= 3030 374
imp 3031 89
all 3032
imp 3033 89
+ 2126 17
s 3035
* 3036 2257
s 3037
= 7 3038
imp 3039 89
all 3040
imp 3041 89
* 1 3038
+ 3043 5
= 2372 3044
imp 3045 89
all 3046
imp 3047 89
imp 3048 89
imp 3042 3049
imp 3050 89
+ 3035 137
s 3052
* 3053 2257
s 3054
= 7 3055
imp 3056 89
all 3057
imp 3058 89
* 1 3055
+ 3060 5
= 2372 3061
imp 3062 89
all 3063
imp 3064 89
imp 3065 89
imp 3059 3066
imp 3067 89
imp 3051 3068
imp 3068 3051
imp 3070 89
imp 3069 3071
imp 3072 89
all 3073
imp 3034 3074
all 3075
+ 1008 122
+ 3077 5
+ 3078 17
s 3079
+ 3080 1
= 3081 374
imp 3082 89
all 3083
imp 3084 89
+ 2126 137
+ 3086 17
s 3087
* 3088 2257
s 3089
= 7 3090
imp 3091 89
all 3092
imp 3093 89
* 1 3090
+ 3095 5
= 2372 3096
imp 3097 89
all 3098
imp 3099 89
imp 3100 89
imp 3094 3101
imp 3102 89
+ 3087 122
s 3104
* 3105 2257
s 3106
= 7 3107
imp 3108 89
all 3109
imp 3110 89
* 1 3107
+ 3112 5
= 2372 3113
imp 3114 89
all 3115
imp 3116 89
imp 3117 89
imp 3111 3118
imp 3119 89
imp 3103 3120
imp 3120 3103
imp 3122 89
imp 3121 3123
imp 3124 89
all 3125
imp 3085 3126
all 3127
+ 3027 17
s 3129
+ 3130 1
= 3131 374
imp 3132 89
all 3133
imp 3134 89
+ 3035 122
s 3136
* 3137 2257
s 3138
= 7 3139
imp 3140 89
all 3141
imp 3142 89
* 1 3139
+ 3144 5
= 2372 3145
imp 3146 89
all 3147
imp 3148 89
imp 3149 89
imp 3143 3150
imp 3151 89
imp 3051 3152
imp 3152 3051
imp 3154 89
imp 3153 3155
imp 3156 89
all 3157
imp 3135 3158
all 3159
imp 3128 3160
imp 3076 3161
imp 235 3162
imp 503 3163
imp 3026 3164
imp 1584 3165
all 3166
all 3167
all 3168
* 1174 2372
s 3170
= 7 3171
imp 3172 89
all 3173
imp 3174 89
* 1 3171
+ 3176 5
= 2462 3177
imp 3178 89
all 3179
imp 3180 89
imp 3181 89
imp 3175 3182
imp 3183 89
* 1191 2372
s 3185
= 7 3186
imp 3187 89
all 3188
imp 3189 89
* 1 3186
+ 3191 5
= 2462 3192
imp 3193 89
all 3194
imp 3195 89
imp 3196 89
imp 3190 3197
imp 3198 89
imp 3184 3199
imp 3199 3184
imp 3201 89
imp 3200 3202
imp 3203 89
all 3204
imp 1172 3205
all 3206
* 1225 2372
s 3208
= 7 3209
imp 3210 89
all 3211
imp 3212 89
* 1 3209
+ 3214 5
= 2462 3215
imp 3216 89
all 3217
imp 3218 89
imp 3219 89
imp 3213 3220
imp 3221 89
* 1600 2372
s 3223
= 7 3224
imp 3225 89
all 3226
imp 3227 89
* 1 3224
+ 3229 5
= 2462 3230
imp 3231 89
all 3232
imp 3233 89
imp 3234 89
imp 3228 3235
imp 3236 89
imp 3222 3237
imp 3237 3222
imp 3239 89
imp 3238 3240
imp 3241 89
all 3242
imp 1598 3243
all 3244
* 1632 2372
s 3246
= 7 3247
imp 3248 89
all 3249
imp 3250 89
* 1 3247
+ 3252 5
= 2462 3253
imp 3254 89
all 3255
imp 3256 89
imp 3257 89
imp 3251 3258
imp 3259 89
imp 3184 3260
imp 3260 3184
imp 3262 89
imp 3261 3263
imp 3264 89
all 3265
imp 1630 3266
all 3267
imp 3245 3268
imp 3207 3269
imp 235 3270
imp 503 3271
imp 1591 3272
imp 1584 3273
all 3274
all 3275
all 3276
all 3277
v n16
= 3279 1182
imp 3280 89
all 3281
imp 3282 89
imp 3283 89
imp 1180 3284
imp 3285 89
= 3279 1199
imp 3287 89
all 3288
imp 3289 89
imp 3290 89
imp 1197 3291
imp 3292 89
imp 3286 3293
imp 3293 3286
imp 3295 89
imp 3294 3296
imp 3297 89
all 3298
imp 1172 3299
all 3300
= 3279 1233
imp 3302 89
all 3303
imp 3304 89
imp 3305 89
imp 1231 3306
imp 3307 89
= 3279 1608
imp 3309 89
all 3310
imp 3311 89
imp 3312 89
imp 1606 3313
imp 3314 89
imp 3308 3315
imp 3315 3308
imp 3317 89
imp 3316 3318
imp 3319 89
all 3320
imp 1598 3321
all 3322
= 3279 1640
imp 3324 89
all 3325
imp 3326 89
imp 3327 89
imp 1638 3328
imp 3329 89
imp 3286 3330
imp 3330 3286
imp 3332 89
imp 3331 3333
imp 3334 89
all 3335
imp 1630 3336
all 3337
imp 3323 3338
imp 3301 3339
imp 235 3340
imp 503 3341
imp 1591 3342
imp 1584 3343
all 3344
all 3345
all 3346
all 3347
all 3348
spec 1667 529 1836
spec 3349 522 3350
spec 3278 374 3351
spec 3169 137 3352
spec 3019 1 3353
spec 2940 122 3354
spec 2875 5 3355
mp 2703 3356 1836
mp 2710 3357 1836
mp 239 3358 1836
= 0 122
imp 3360 89
= 2 137
imp 3362 89
all 3363
imp 3364 89
= 0 1
imp 3366 89
imp 3367 239
imp 107 3368
spec 220 0 1836
spec 3369 122 3370
spec 107 122 1836
mp 3365 3371 3372
= 122 0
refl 0
law 3375
subst 201 0 122 1836 3376
mp 3374 1836 3377
intro 3378
mp 3361 3373 3379
mp 369 3359 3380
mp 1909 3381 1836
+ 2744 374
s 3383
+ 3384 1
= 3385 522
imp 3386 89
all 3387
imp 3388 89
+ 2753 522
s 3390
* 3391 998
s 3392
= 7 3393
imp 3394 89
all 3395
imp 3396 89
* 1 3393
+ 3398 5
= 1001 3399
imp 3400 89
all 3401
imp 3402 89
imp 3403 89
imp 3397 3404
imp 3405 89
imp 2769 3406
imp 3406 2769
imp 3408 89
imp 3407 3409
imp 3410 89
all 3411
imp 3389 3412
all 3413
+ 2744 17
s 3415
+ 3416 1
= 3417 522
imp 3418 89
all 3419
imp 3420 89
+ 2753 122
s 3422
* 3423 998
s 3424
= 7 3425
imp 3426 89
all 3427
imp 3428 89
* 1 3425
+ 3430 5
= 1001 3431
imp 3432 89
all 3433
imp 3434 89
imp 3435 89
imp 3429 3436
imp 3437 89
imp 2769 3438
imp 3438 2769
imp 3440 89
imp 3439 3441
imp 3442 89
all 3443
imp 3421 3444
all 3445
+ 1853 5
+ 3447 137
+ 3448 1
= 3449 890
imp 3450 89
all 3451
imp 3452 89
imp 278 2695
all 3454
imp 3455 89
imp 1729 3456
imp 3457 89
imp 3458 89
imp 1405 3459
imp 3460 89
= 2683 2683
= 2685 2685
imp 426 2799
all 3464
imp 3465 89
imp 378 3466
imp 3467 89
imp 3468 89
imp 278 3469
imp 3470 89
+ 1993 374
+ 3472 1
= 3473 1165
imp 3474 89
all 3475
imp 3476 89
+ 2819 122
s 3478
+ 3479 1
= 3480 529
imp 3481 89
all 3482
imp 3483 89
+ 2828 137
s 3485
* 3486 1001
s 3487
= 7 3488
imp 3489 89
all 3490
imp 3491 89
* 1 3488
+ 3493 5
= 1008 3494
imp 3495 89
all 3496
imp 3497 89
imp 3498 89
imp 3492 3499
imp 3500 89
imp 2844 3501
imp 3501 2844
imp 3503 89
imp 3502 3504
imp 3505 89
all 3506
imp 3484 3507
all 3508
+ 2819 522
s 3510
+ 3511 1
= 3512 529
imp 3513 89
all 3514
imp 3515 89
+ 2828 529
s 3517
* 3518 1001
s 3519
= 7 3520
imp 3521 89
all 3522
imp 3523 89
* 1 3520
+ 3525 5
= 1008 3526
imp 3527 89
all 3528
imp 3529 89
imp 3530 89
imp 3524 3531
imp 3532 89
imp 2844 3533
imp 3533 2844
imp 3535 89
imp 3534 3536
imp 3537 89
all 3538
imp 3516 3539
all 3540
imp 3541 2869
imp 3509 3542
imp 3477 3543
imp 3471 3544
imp 3463 3545
= 18 2690
+ 2752 122
+ 3548 17
+ 3549 1
= 3550 1860
imp 3551 89
all 3552
imp 3553 89
+ 2827 5
+ 3555 137
s 3556
+ 3557 1
= 3558 700
imp 3559 89
all 3560
imp 3561 89
+ 1001 700
+ 3563 17
s 3564
* 3565 1008
s 3566
= 7 3567
imp 3568 89
all 3569
imp 3570 89
* 1 3567
+ 3572 5
= 2126 3573
imp 3574 89
all 3575
imp 3576 89
imp 3577 89
imp 3571 3578
imp 3579 89
+ 3564 374
s 3581
* 3582 1008
s 3583
= 7 3584
imp 3585 89
all 3586
imp 3587 89
* 1 3584
+ 3589 5
= 2126 3590
imp 3591 89
all 3592
imp 3593 89
imp 3594 89
imp 3588 3595
imp 3596 89
imp 3580 3597
imp 3597 3580
imp 3599 89
imp 3598 3600
imp 3601 89
all 3602
imp 3562 3603
all 3604
+ 3555 122
s 3606
+ 3607 1
= 3608 700
imp 3609 89
all 3610
imp 3611 89
+ 3564 137
s 3613
* 3614 1008
s 3615
= 7 3616
imp 3617 89
all 3618
imp 3619 89
* 1 3616
+ 3621 5
= 2126 3622
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
imp 3620 3627
imp 3628 89
imp 3580 3629
imp 3629 3580
imp 3631 89
imp 3630 3632
imp 3633 89
all 3634
imp 3612 3635
all 3636
+ 3555 17
s 3638
+ 3639 1
= 3640 700
imp 3641 89
all 3642
imp 3643 89
+ 3564 122
s 3645
* 3646 1008
s 3647
= 7 3648
imp 3649 89
all 3650
imp 3651 89
* 1 3648
+ 3653 5
= 2126 3654
imp 3655 89
all 3656
imp 3657 89
imp 3658 89
imp 3652 3659
imp 3660 89
imp 3580 3661
imp 3661 3580
imp 3663 89
imp 3662 3664
imp 3665 89
all 3666
imp 3644 3667
all 3668
imp 3637 3669
imp 3605 3670
imp 3554 3671
imp 735 3672
imp 3547 3673
all 3674
= 18 2718
+ 2827 122
+ 3677 17
+ 3678 1
= 3679 990
imp 3680 89
all 3681
imp 3682 89
+ 3563 5
+ 3684 137
s 3685
+ 3686 1
= 3687 998
imp 3688 89
all 3689
imp 3690 89
+ 1008 998
+ 3692 17
s 3693
* 3694 2126
s 3695
= 7 3696
imp 3697 89
all 3698
imp 3699 89
* 1 3696
+ 3701 5
= 2257 3702
imp 3703 89
all 3704
imp 3705 89
imp 3706 89
imp 3700 3707
imp 3708 89
+ 3693 374
s 3710
* 3711 2126
s 3712
= 7 3713
imp 3714 89
all 3715
imp 3716 89
* 1 3713
+ 3718 5
= 2257 3719
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
imp 3717 3724
imp 3725 89
imp 3709 3726
imp 3726 3709
imp 3728 89
imp 3727 3729
imp 3730 89
all 3731
imp 3691 3732
all 3733
+ 3684 122
s 3735
+ 3736 1
= 3737 998
imp 3738 89
all 3739
imp 3740 89
+ 3693 137
s 3742
* 3743 2126
s 3744
= 7 3745
imp 3746 89
all 3747
imp 3748 89
* 1 3745
+ 3750 5
= 2257 3751
imp 3752 89
all 3753
imp 3754 89
imp 3755 89
imp 3749 3756
imp 3757 89
imp 3709 3758
imp 3758 3709
imp 3760 89
imp 3759 3761
imp 3762 89
all 3763
imp 3741 3764
all 3765
+ 3684 17
s 3767
+ 3768 1
= 3769 998
imp 3770 89
all 3771
imp 3772 89
+ 3693 122
s 3774
* 3775 2126
s 3776
= 7 3777
imp 3778 89
all 3779
imp 3780 89
* 1 3777
+ 3782 5
= 2257 3783
imp 3784 89
all 3785
imp 3786 89
imp 3787 89
imp 3781 3788
imp 3789 89
imp 3709 3790
imp 3790 3709
imp 3792 89
imp 3791 3793
imp 3794 89
all 3795
imp 3773 3796
all 3797
imp 3766 3798
imp 3734 3799
imp 3683 3800
imp 735 3801
imp 3676 3802
all 3803
all 3804
+ 137 529
= 18 3806
+ 3563 122
+ 3808 17
+ 3809 1
= 3810 882
imp 3811 89
all 3812
imp 3813 89
+ 3692 5
+ 3815 137
s 3816
+ 3817 1
= 3818 374
imp 3819 89
all 3820
imp 3821 89
+ 2126 1001
+ 3823 17
s 3824
* 3825 2257
s 3826
= 7 3827
imp 3828 89
all 3829
imp 3830 89
* 1 3827
+ 3832 5
= 2372 3833
imp 3834 89
all 3835
imp 3836 89
imp 3837 89
imp 3831 3838
imp 3839 89
+ 3824 374
s 3841
* 3842 2257
s 3843
= 7 3844
imp 3845 89
all 3846
imp 3847 89
* 1 3844
+ 3849 5
= 2372 3850
imp 3851 89
all 3852
imp 3853 89
imp 3854 89
imp 3848 3855
imp 3856 89
imp 3840 3857
imp 3857 3840
imp 3859 89
imp 3858 3860
imp 3861 89
all 3862
imp 3822 3863
all 3864
+ 3815 122
s 3866
+ 3867 1
= 3868 374
imp 3869 89
all 3870
imp 3871 89
+ 3824 137
s 3873
* 3874 2257
s 3875
= 7 3876
imp 3877 89
all 3878
imp 3879 89
* 1 3876
+ 3881 5
= 2372 3882
imp 3883 89
all 3884
imp 3885 89
imp 3886 89
imp 3880 3887
imp 3888 89
imp 3840 3889
imp 3889 3840
imp 3891 89
imp 3890 3892
imp 3893 89
all 3894
imp 3872 3895
all 3896
+ 3815 17
s 3898
+ 3899 1
= 3900 374
imp 3901 89
all 3902
imp 3903 89
+ 3824 122
s 3905
* 3906 2257
s 3907
= 7 3908
imp 3909 89
all 3910
imp 3911 89
* 1 3908
+ 3913 5
= 2372 3914
imp 3915 89
all 3916
imp 3917 89
imp 3918 89
imp 3912 3919
imp 3920 89
imp 3840 3921
imp 3921 3840
imp 3923 89
imp 3922 3924
imp 3925 89
all 3926
imp 3904 3927
all 3928
imp 3897 3929
imp 3865 3930
imp 3814 3931
imp 735 3932
imp 3807 3933
all 3934
all 3935
all 3936
+ 374 700
= 18 3938
* 1801 2372
s 3940
= 7 3941
imp 3942 89
all 3943
imp 3944 89
* 1 3941
+ 3946 5
= 2462 3947
imp 3948 89
all 3949
imp 3950 89
imp 3951 89
imp 3945 3952
imp 3953 89
imp 3184 3954
imp 3954 3184
imp 3956 89
imp 3955 3957
imp 3958 89
all 3959
imp 1799 3960
all 3961
imp 3207 3268
imp 3962 3963
imp 1792 3964
imp 735 3965
imp 3939 3966
all 3967
all 3968
all 3969
all 3970
+ 522 998
= 18 3972
= 3279 1809
imp 3974 89
all 3975
imp 3976 89
imp 3977 89
imp 1807 3978
imp 3979 89
imp 3286 3980
imp 3980 3286
imp 3982 89
imp 3981 3983
imp 3984 89
all 3985
imp 1799 3986
all 3987
imp 3301 3338
imp 3988 3989
imp 1792 3990
imp 735 3991
imp 3973 3992
all 3993
all 3994
all 3995
all 3996
all 3997
+ 529 1001
= 18 3999
imp 4000 1828
all 4001
all 4002
all 4003
all 4004
all 4005
all 4006
s 2685
+ 4008 1
= 4009 998
imp 4010 89
all 4011
imp 4012 89
= 7 1001
imp 4014 89
all 4015
imp 4016 89
imp 4017 1849
spec 4018 2683 1836
= 675 998
imp 4020 89
all 4021
imp 4022 89
= 4009 293
imp 4024 89
all 4025
imp 4026 89
s 2690
+ 4028 1
= 4029 571
imp 4030 89
all 4031
imp 4032 89
= 4029 5
imp 4034 89
all 4035
imp 4036 89
imp 2630 4037
imp 4033 4038
s 2718
+ 4040 1
= 4041 17
imp 4042 89
all 4043
imp 4044 89
= 4041 5
imp 4046 89
all 4047
imp 4048 89
imp 118 4049
imp 4045 4050
all 4051
s 2683
spec 135 4053 1836
spec 4052 178 4054
spec 4039 700 4055
= 4053 178
= 4008 1
imp 4058 4037
spec 120 4053 1836
spec 4059 178 4060
= 4008 203
= 2685 1
= 1 882
+ 1 137
= 138 4065
spec 15 122 1836
spec 4066 1 4067
refl 123
law 4069
subst 4064 123 2683 4068 4070
subst 4063 123 17 1836 4071
refl 4053
law 4073
subst 4062 2683 17 4072 4074
mp 4057 4061 4075
mp 4027 4056 4076
+ 122 137
+ 4078 1
= 4079 998
imp 4080 89
all 4081
imp 4082 89
= 675 4078
imp 4084 89
all 4085
imp 4086 89
+ 137 374
= 572 4088
imp 4089 89
all 4090
imp 4091 89
+ 4088 1
= 4093 5
imp 4094 89
all 4095
imp 4096 89
imp 4097 2630
imp 4092 4098
+ 573 1
= 4100 17
imp 4101 89
all 4102
imp 4103 89
= 4100 5
imp 4105 89
all 4106
imp 4107 89
imp 118 4108
imp 4104 4109
all 4110
+ 17 122
spec 135 178 1836
spec 4111 4112 4113
spec 4099 700 4114
+ 0 122
s 4116
+ 4117 1
= 4118 4078
imp 4119 89
all 4120
imp 4121 89
= 675 4117
imp 4123 89
all 4124
imp 4125 89
+ 0 137
s 4127
= 572 4128
imp 4129 89
all 4130
imp 4131 89
+ 4128 1
= 4133 5
imp 4134 89
all 4135
imp 4136 89
imp 4137 2630
imp 4132 4138
+ 0 17
s 4140
spec 4111 4141 4113
spec 4139 4112 4142
= 178 4141
= 293 1
imp 4145 2630
spec 120 178 1836
spec 4146 4141 4147
+ 51 17
= 1 4117
= 4117 1
+ 17 51
= 123 2683
spec 15 17 1836
spec 4153 51 4154
+ 122 51
= 1 4156
= 4156 1
+ 17 0
s 4159
+ 122 0
s 4161
= 4162 203
add0 17
law 4164
refl 4160
law 4166
subst 4163 4159 17 4165 4167
addS 17 0
law 4169
subst 4158 4160 178 4168 4170
refl 4152
law 4172
subst 4157 4152 178 4171 4173
= 4117 203
spec 3 17 1836
refl 4141
law 4177
subst 4175 4140 17 4176 4178
subst 4151 178 4152 4174 4179
subst 4151 4152 4149 4155 4180
subst 4150 4141 4149 4181 4178
subst 4145 4152 4149 4155 4174
subst 4145 4149 4141 4182 4183
mp 4144 4148 4184
mp 4126 4143 4185
+ 1572 1
= 4187 4078
imp 4188 89
all 4189
imp 4190 89
= 4118 1572
imp 4192 89
all 4193
imp 4194 89
= 4133 2101
imp 4196 89
all 4197
imp 4198 89
+ 2101 1
= 4200 5
imp 4201 89
all 4202
imp 4203 89
imp 4204 4137
imp 4199 4205
+ 0 374
s 4207
+ 4208 1
= 4209 17
imp 4210 89
all 4211
imp 4212 89
= 4209 5
imp 4214 89
all 4215
imp 4216 89
imp 118 4217
imp 4213 4218
all 4219
spec 135 4141 1836
spec 4220 1567 4221
spec 4206 4112 4222
= 123 122
imp 4224 89
all 4225
imp 4226 89
= 4133 485
imp 4228 89
all 4229
imp 4230 89
imp 645 4231
imp 2818 4232
= 226 522
imp 4234 89
all 4235
imp 4236 89
+ 4141 1
= 4238 1165
imp 4239 89
all 4240
imp 4241 89
imp 118 4242
imp 4237 4243
all 4244
= 4238 145
imp 4246 89
all 4247
imp 4248 89
imp 118 4249
imp 503 4250
all 4251
all 4252
spec 850 0 1836
spec 4253 122 4254
spec 4245 17 4255
spec 4233 17 4256
mp 369 4257 3380
spec 102 17 1836
mp 4227 4258 4259
mp 4195 4223 4260
= 1567 4112
= 1572 1
imp 4263 4204
spec 120 1567 1836
spec 4264 4112 4265
spec 4066 17 4067
mp 4262 4266 4267
mp 4191 4261 4268
mp 4122 4186 4269
mp 4087 4115 4270
= 4112 700
= 4078 1
imp 4273 4097
spec 120 4112 1836
spec 4274 700 4275
mp 4272 4276 1836
mp 4083 4271 4277
mp 4023 4077 4278
mp 4013 4019 4279
spec 4007 529 4280
spec 3998 522 4281
spec 3971 1786 4282
spec 3937 137 4283
spec 3805 1 4284
spec 3675 122 4285
spec 3546 5 4286
refl 2683
law 4288
mp 3462 4287 4289
+ 2690 1470
= 4291 1482
imp 4292 89
all 4293
imp 4294 89
imp 4295 89
all 4296
imp 4297 89
* 522 5
+ 2718 4299
* 522 1
+ 122 4301
= 4300 4302
imp 4303 89
all 4304
imp 4305 89
imp 4306 89
all 4307
imp 4308 89
imp 2807 3471
imp 4309 4310
* 529 5
+ 3806 4312
* 529 1
+ 122 4314
= 4313 4315
imp 4316 89
all 4317
imp 4318 89
imp 4319 89
all 4320
imp 4321 89
= 59 3806
imp 4323 89
all 4324
imp 4325 89
= 59 529
imp 4327 89
all 4328
imp 4329 89
imp 4330 278
imp 4326 4331
all 4332
imp 4333 89
imp 1983 4334
imp 4335 89
imp 4336 89
imp 2798 4337
imp 4338 89
imp 426 4331
all 4340
imp 4341 89
imp 1983 4342
imp 4343 89
imp 4344 89
imp 278 4345
imp 4346 89
imp 4339 4347
imp 4322 4348
all 4349
* 700 5
+ 137 4351
* 700 1
+ 122 4353
= 4352 4354
imp 4355 89
all 4356
imp 4357 89
imp 4358 89
all 4359
imp 4360 89
= 59 700
imp 4362 89
all 4363
imp 4364 89
imp 4365 278
imp 507 4366
all 4367
imp 4368 89
imp 4330 4369
imp 4370 89
imp 4371 89
imp 426 4372
imp 4373 89
imp 426 4366
all 4375
imp 4376 89
imp 4330 4377
imp 4378 89
imp 4379 89
imp 278 4380
imp 4381 89
imp 4374 4382
imp 4361 4383
all 4384
all 4385
spec 1561 122 1836
spec 4386 2683 4387
spec 4350 1 4388
spec 4311 5 4389
* 137 0
+ 2685 4391
+ 5 1505
= 4392 4393
imp 4394 89
all 4395
imp 4396 89
spec 4296 0 1836
* 122 0
+ 2683 4399
* 122 51
+ 1 4401
= 4400 4402
spec 4395 51 1836
= 4392 1
* 137 51
+ 5 4406
= 1 4407
= 4407 8
spec 53 122 1836
refl 4402
law 4411
subst 4409 4401 122 4410 4412
subst 4408 4402 2683 4413 4412
+ 2683 0
add0 2683
law 4416
+ 2685 1
= 4392 4418
mul0 122
law 4420
refl 4400
law 4422
subst 4419 4399 0 4421 4423
subst 4405 4415 2683 4417 4424
subst 4405 2683 4402 4414 4425
mp 4403 4404 4426
intro 4427
mp 4397 4398 4428
intro 4429
mp 4298 4390 4430
mp 2703 4431 1836
mp 3461 4290 4432
= 3449 2705
imp 4434 89
all 4435
imp 4436 89
= 3473 2809
imp 4438 89
all 4439
imp 4440 89
= 2810 5
imp 4442 89
all 4443
imp 4444 89
= 3473 5
imp 4446 89
all 4447
imp 4448 89
imp 4445 4449
imp 4441 4450
+ 3548 522
+ 4452 1
= 4453 17
imp 4454 89
all 4455
imp 4456 89
= 4453 5
imp 4458 89
all 4459
imp 4460 89
imp 118 4461
imp 4457 4462
all 4463
+ 374 2683
+ 4465 122
+ 1786 1
+ 4467 122
spec 135 4468 1836
spec 4464 4466 4469
spec 4451 882 4470
= 4468 4466
= 3448 1
imp 4473 4449
spec 120 4468 1836
spec 4474 4466 4475
+ 122 374
+ 122 4477
+ 1 4478
= 1 2705
= 2705 1
+ 1 4477
+ 4482 122
+ 137 522
+ 5 4484
+ 4485 137
= 4486 1
+ 4477 122
+ 1 4488
+ 4484 137
+ 5 4490
= 4491 8
= 4490 1
+ 122 1786
+ 137 1853
= 4495 138
+ 522 1
+ 1 522
= 4497 4498
spec 15 374 1836
spec 4499 122 4500
refl 4494
law 4502
subst 4496 1786 4477 4501 4503
+ 4484 1
+ 137 4497
= 4505 4506
+ 485 1
+ 374 8
= 4508 4509
all 4510
spec 23 122 1836
spec 4511 374 4512
spec 4507 122 4513
subst 4493 4494 4478 4504 4514
refl 4489
law 4516
subst 4492 4488 4478 4515 4517
+ 4485 1
+ 5 4505
= 4519 4520
spec 23 1 1836
spec 22 4477 4522
spec 4521 122 4523
subst 4487 4489 4479 4518 4524
= 2705 4065
= 2704 1
+ 1 1786
+ 5 1853
= 4529 8
refl 4528
law 4531
subst 4530 1786 4477 4501 4532
+ 522 8
+ 5 4497
= 4534 4535
+ 529 8
+ 529 1
+ 5 4538
= 4537 4539
all 4540
spec 34 374 1836
spec 4541 1 4542
spec 4536 122 4543
subst 4527 4528 4482 4533 4544
refl 4466
law 4546
subst 4526 4465 4482 4545 4547
subst 4481 4483 4479 4525 4548
subst 4480 4466 4479 4549 4547
= 3448 4065
= 3447 1
+ 4477 1
+ 4484 5
= 4554 1
+ 1 374
+ 122 4556
+ 137 8
+ 5 138
= 4558 4559
+ 5 2633
= 4509 4561
all 4562
spec 34 122 1836
spec 4563 1 4564
spec 4560 374 4565
+ 122 2633
+ 137 1165
= 4568 138
spec 4499 1 4500
refl 4567
law 4571
subst 4569 2633 4556 4570 4572
spec 4507 1 4513
subst 4555 4567 4557 4573 4574
subst 4555 4557 4482 4566 4575
= 3447 13
refl 4467
law 4578
subst 4577 1786 4477 4501 4579
subst 4552 4553 4482 4576 4580
refl 4468
law 4582
subst 4551 4467 4482 4581 4583
subst 4473 4483 4479 4525 4584
subst 4473 4479 4466 4550 4585
mp 4472 4476 4586
mp 4437 4471 4587
+ 890 1
= 4589 890
imp 4590 89
all 4591
imp 4592 89
= 2810 1215
imp 4594 89
all 4595
imp 4596 89
+ 1215 1
= 4598 5
imp 4599 89
all 4600
imp 4601 89
imp 4602 4445
imp 4597 4603
+ 700 2718
+ 4605 522
+ 4606 1
= 4607 17
imp 4608 89
all 4609
imp 4610 89
= 4607 5
imp 4612 89
all 4613
imp 4614 89
imp 118 4615
imp 4611 4616
all 4617
spec 135 4466 1836
spec 4618 882 4619
spec 4604 882 4620
mp 2710 4621 1836
= 882 882
= 890 1
imp 4624 4602
spec 120 882 1836
spec 4625 882 4626
refl 882
law 4628
mp 4623 4627 4629
mp 4593 4622 4630
mp 2710 4588 4631
mp 3453 4433 4632
+ 990 1567
s 4634
+ 4635 1
= 4636 529
imp 4637 89
all 4638
imp 4639 89
+ 999 1572
s 4641
* 4642 1001
s 4643
= 7 4644
imp 4645 89
all 4646
imp 4647 89
* 1 4644
+ 4649 5
= 1008 4650
imp 4651 89
all 4652
imp 4653 89
imp 4654 89
imp 4648 4655
imp 4656 89
imp 1017 4657
imp 4657 1017
imp 4659 89
imp 4658 4660
imp 4661 89
all 4662
imp 4640 4663
all 4664
+ 1868 5
+ 4666 122
s 4667
+ 4668 1
= 4669 529
imp 4670 89
all 4671
imp 4672 89
s 2235
* 4674 1001
s 4675
= 7 4676
imp 4677 89
all 4678
imp 4679 89
* 1 4676
+ 4681 5
= 1008 4682
imp 4683 89
all 4684
imp 4685 89
imp 4686 89
imp 4680 4687
imp 4688 89
+ 2235 137
s 4690
* 4691 1001
s 4692
= 7 4693
imp 4694 89
all 4695
imp 4696 89
* 1 4693
+ 4698 5
= 1008 4699
imp 4700 89
all 4701
imp 4702 89
imp 4703 89
imp 4697 4704
imp 4705 89
imp 4689 4706
imp 4706 4689
imp 4708 89
imp 4707 4709
imp 4710 89
all 4711
imp 4673 4712
all 4713
imp 4665 4714
imp 2094 4715
+ 2110 1567
s 4717
+ 4718 1
= 4719 700
imp 4720 89
all 4721
imp 4722 89
+ 2118 1572
s 4724
* 4725 1008
s 4726
= 7 4727
imp 4728 89
all 4729
imp 4730 89
* 1 4727
+ 4732 5
= 2126 4733
imp 4734 89
all 4735
imp 4736 89
imp 4737 89
imp 4731 4738
imp 4739 89
imp 2135 4740
imp 4740 2135
imp 4742 89
imp 4741 4743
imp 4744 89
all 4745
imp 4723 4746
all 4747
+ 999 5
+ 4749 122
s 4750
+ 4751 1
= 4752 700
imp 4753 89
all 4754
imp 4755 89
+ 2954 17
s 4757
* 4758 1008
s 4759
= 7 4760
imp 4761 89
all 4762
imp 4763 89
* 1 4760
+ 4765 5
= 2126 4766
imp 4767 89
all 4768
imp 4769 89
imp 4770 89
imp 4764 4771
imp 4772 89
+ 4757 137
s 4774
* 4775 1008
s 4776
= 7 4777
imp 4778 89
all 4779
imp 4780 89
* 1 4777
+ 4782 5
= 2126 4783
imp 4784 89
all 4785
imp 4786 89
imp 4787 89
imp 4781 4788
imp 4789 89
imp 4773 4790
imp 4790 4773
imp 4792 89
imp 4791 4793
imp 4794 89
all 4795
imp 4756 4796
all 4797
imp 4748 4798
imp 2224 4799
all 4800
= 2326 137
imp 4802 89
all 4803
imp 4804 89
imp 4805 2353
all 4806
+ 2241 1567
s 4808
+ 4809 1
= 4810 137
imp 4811 89
all 4812
imp 4813 89
+ 2249 1572
s 4815
* 4816 2126
s 4817
= 7 4818
imp 4819 89
all 4820
imp 4821 89
* 1 4818
+ 4823 5
= 2257 4824
imp 4825 89
all 4826
imp 4827 89
imp 4828 89
imp 4822 4829
imp 4830 89
imp 2266 4831
imp 4831 2266
imp 4833 89
imp 4832 4834
imp 4835 89
all 4836
imp 4814 4837
all 4838
+ 2118 5
+ 4840 122
s 4841
+ 4842 1
= 4843 137
imp 4844 89
all 4845
imp 4846 89
+ 3077 17
s 4848
* 4849 2126
s 4850
= 7 4851
imp 4852 89
all 4853
imp 4854 89
* 1 4851
+ 4856 5
= 2257 4857
imp 4858 89
all 4859
imp 4860 89
imp 4861 89
imp 4855 4862
imp 4863 89
+ 4848 137
s 4865
* 4866 2126
s 4867
= 7 4868
imp 4869 89
all 4870
imp 4871 89
* 1 4868
+ 4873 5
= 2257 4874
imp 4875 89
all 4876
imp 4877 89
imp 4878 89
imp 4872 4879
imp 4880 89
imp 4864 4881
imp 4881 4864
imp 4883 89
imp 4882 4884
imp 4885 89
all 4886
imp 4847 4887
all 4888
imp 4839 4889
imp 4807 4890
all 4891
all 4892
* 941 2257
s 4894
= 7 4895
imp 4896 89
all 4897
imp 4898 89
* 1 4895
+ 4900 5
= 2372 4901
imp 4902 89
all 4903
imp 4904 89
imp 4905 89
imp 4899 4906
imp 4907 89
* 1322 2257
s 4909
= 7 4910
imp 4911 89
all 4912
imp 4913 89
* 1 4910
+ 4915 5
= 2372 4916
imp 4917 89
all 4918
imp 4919 89
imp 4920 89
imp 4914 4921
imp 4922 89
imp 4908 4923
imp 4923 4908
imp 4925 89
imp 4924 4926
imp 4927 89
all 4928
imp 1320 4929
all 4930
* 1677 2257
s 4932
= 7 4933
imp 4934 89
all 4935
imp 4936 89
* 1 4933
+ 4938 5
= 2372 4939
imp 4940 89
all 4941
imp 4942 89
imp 4943 89
imp 4937 4944
imp 4945 89
imp 4908 4946
imp 4946 4908
imp 4948 89
imp 4947 4949
imp 4950 89
all 4951
imp 1675 4952
all 4953
* 1355 2257
s 4955
= 7 4956
imp 4957 89
all 4958
imp 4959 89
* 1 4956
+ 4961 5
= 2372 4962
imp 4963 89
all 4964
imp 4965 89
imp 4966 89
imp 4960 4967
imp 4968 89
* 1372 2257
s 4970
= 7 4971
imp 4972 89
all 4973
imp 4974 89
* 1 4971
+ 4976 5
= 2372 4977
imp 4978 89
all 4979
imp 4980 89
imp 4981 89
imp 4975 4982
imp 4983 89
imp 4969 4984
imp 4984 4969
imp 4986 89
imp 4985 4987
imp 4988 89
all 4989
imp 1353 4990
all 4991
imp 4954 4992
imp 4931 4993
all 4994
all 4995
all 4996
= 2462 949
imp 4998 89
all 4999
imp 5000 89
imp 5001 89
imp 947 5002
imp 5003 89
= 2462 1330
imp 5005 89
all 5006
imp 5007 89
imp 5008 89
imp 1328 5009
imp 5010 89
imp 5004 5011
imp 5011 5004
imp 5013 89
imp 5012 5014
imp 5015 89
all 5016
imp 1320 5017
all 5018
= 2462 1685
imp 5020 89
all 5021
imp 5022 89
imp 5023 89
imp 1683 5024
imp 5025 89
imp 5004 5026
imp 5026 5004
imp 5028 89
imp 5027 5029
imp 5030 89
all 5031
imp 1675 5032
all 5033
= 2462 1363
imp 5035 89
all 5036
imp 5037 89
imp 5038 89
imp 1361 5039
imp 5040 89
= 2462 1380
imp 5042 89
all 5043
imp 5044 89
imp 5045 89
imp 1378 5046
imp 5047 89
imp 5041 5048
imp 5048 5041
imp 5050 89
imp 5049 5051
imp 5052 89
all 5053
imp 1353 5054
all 5055
imp 5034 5056
imp 5019 5057
all 5058
all 5059
all 5060
all 5061
spec 1707 529 1836
spec 5062 522 5063
spec 4997 374 5064
spec 4893 137 5065
spec 4801 1 5066
spec 4716 122 5067
mp 1909 5068 1836
mp 2743 5069 1836
mp 3446 4633 5070
+ 4666 522
s 5072
+ 5073 1
= 5074 529
imp 5075 89
all 5076
imp 5077 89
+ 2235 529
s 5079
* 5080 1001
s 5081
= 7 5082
imp 5083 89
all 5084
imp 5085 89
* 1 5082
+ 5087 5
= 1008 5088
imp 5089 89
all 5090
imp 5091 89
imp 5092 89
imp 5086 5093
imp 5094 89
imp 4689 5095
imp 5095 4689
imp 5097 89
imp 5096 5098
imp 5099 89
all 5100
imp 5078 5101
all 5102
imp 2030 5103
imp 2192 4798
all 5105
= 2294 137
imp 5107 89
all 5108
imp 5109 89
imp 5110 2321
all 5111
imp 5112 4889
all 5113
all 5114
* 1280 2257
s 5116
= 7 5117
imp 5118 89
all 5119
imp 5120 89
* 1 5117
+ 5122 5
= 2372 5123
imp 5124 89
all 5125
imp 5126 89
imp 5127 89
imp 5121 5128
imp 5129 89
imp 4908 5130
imp 5130 4908
imp 5132 89
imp 5131 5133
imp 5134 89
all 5135
imp 1412 5136
all 5137
imp 5138 4992
all 5139
all 5140
all 5141
= 2462 1288
imp 5143 89
all 5144
imp 5145 89
imp 5146 89
imp 1286 5147
imp 5148 89
imp 5004 5149
imp 5149 5004
imp 5151 89
imp 5150 5152
imp 5153 89
all 5154
imp 1412 5155
all 5156
imp 5157 5056
all 5158
all 5159
all 5160
all 5161
spec 1714 529 1836
spec 5162 522 5163
spec 5142 374 5164
spec 5115 137 5165
spec 5106 122 5166
spec 5104 122 5167
mp 1909 5168 1836
mp 3414 5071 5169
mp 2794 3382 5170
intro 5171
= 4100 137
imp 5173 89
all 5174
imp 5175 89
imp 5176 239
imp 139 5177
imp 521 239
imp 370 5179
all 5180
spec 760 17 1836
spec 5181 122 5182
spec 5178 1 5183
mp 124 5184 1836
mp 839 5185 1836
mp 239 5172 5186
intro 5187
= 1 2685
subst 5189 2683 17 4072 4289
subst 2094 17 2683 5190 1836
mp 2743 5188 5191
intro 5192
+ 1861 1
= 5194 1215
imp 5195 89
all 5196
imp 5197 89
subst 5198 17 2683 5190 1836
mp 2710 5193 5199
intro 5200
= 248 374
imp 5202 89
all 5203
imp 5204 89
imp 1983 507
imp 278 5206
all 5207
imp 5208 89
imp 5205 5209
imp 5210 89
imp 5211 89
imp 1447 5212
imp 5213 89
subst 5214 17 2683 5190 1836
mp 2703 5201 5215
intro 5216
mp 2684 5217 4072
mp 2682 1836 5218
intro 5219
gen 5220
mp 126 2650 5221
intro 5222
dne 5223
intro 5224
= 122 1
imp 5226 89
imp 5227 2630
imp 645 5228
spec 220 17 1836
spec 5229 5 5230
imp 2592 89
imp 5232 274
spec 751 5 1836
spec 5233 17 5234
mp 2611 5235 1836
mp 127 5231 5236
mp 2610 5237 1836
mp 2588 5225 5238
intro 5239
= 4112 1
= 1 1567
spec 4153 5 4154
subst 5242 18 2617 5243 2543
subst 5241 18 529 1836 5244
mp 2618 5240 5245
intro 5246
= 2612 1787
imp 5248 89
all 5249
imp 5250 89
+ 1215 137
+ 5252 1
= 5253 1854
imp 5254 89
all 5255
imp 5256 89
= 1855 5
imp 5258 89
all 5259
imp 5260 89
= 5253 5
imp 5262 89
all 5263
imp 5264 89
imp 5261 5265
imp 5257 5266
+ 1095 374
+ 5268 1
= 5269 17
imp 5270 89
all 5271
imp 5272 89
= 5269 5
imp 5274 89
all 5275
imp 5276 89
imp 118 5277
imp 5273 5278
all 5279
+ 143 5
spec 135 883 1836
spec 5280 5281 5282
spec 5267 123 5283
= 883 5281
= 907 1
imp 5286 5265
spec 120 883 1836
spec 5287 5281 5288
+ 5 1106
= 1 1787
= 1787 1
+ 1106 5
+ 4477 17
= 5294 1
+ 17 2685
+ 122 25
+ 17 123
= 5297 5298
all 4560
spec 34 17 1836
spec 5300 5 5301
spec 5299 137 5302
+ 17 882
+ 122 890
= 5305 123
= 2633 4556
spec 15 137 1836
spec 5307 5 5308
refl 5304
law 5310
subst 5306 882 2685 5309 5311
= 4553 4567
+ 882 1
= 5314 4558
all 5315
spec 23 17 1836
spec 5316 137 5317
spec 5313 5 5318
subst 5295 5304 5296 5312 5319
subst 5295 5296 5290 5303 5320
= 1787 42
spec 5307 17 5308
refl 5281
law 5324
subst 5322 143 1106 5323 5325
subst 5292 5293 5290 5321 5326
subst 5291 5281 5290 5327 5325
+ 2685 17
+ 2690 122
= 5330 1
+ 5 143
+ 17 1786
= 5333 25
refl 5332
law 5335
subst 5334 143 1106 5323 5336
+ 2690 1
+ 17 2633
= 5338 5339
+ 122 8
= 169 5341
all 5342
spec 23 5 1836
spec 5343 137 5344
spec 5340 17 5345
subst 5331 5332 5290 5337 5346
= 907 2683
refl 883
law 5349
subst 5348 882 2685 5309 5350
subst 5286 5329 5290 5347 5351
subst 5286 5290 5281 5328 5352
mp 5285 5289 5353
mp 5251 5284 5354
= 5314 882
imp 5356 89
all 5357
imp 5358 89
= 1855 890
imp 5360 89
all 5361
imp 5362 89
= 4589 5
imp 5364 89
all 5365
imp 5366 89
imp 5367 5261
imp 5363 5368
+ 1992 137
+ 5370 1
= 5371 17
imp 5372 89
all 5373
imp 5374 89
= 5371 5
imp 5376 89
all 5377
imp 5378 89
imp 118 5379
imp 5375 5380
all 5381
spec 135 5281 1836
spec 5382 123 5383
spec 5369 123 5384
mp 1792 5385 1836
= 123 123
= 882 1
imp 5388 5367
spec 120 123 1836
spec 5389 123 5390
mp 5387 5391 4070
mp 5359 5386 5392
mp 1792 5355 5393
mp 2616 5247 5394
intro 5395
imp 1750 1548
imp 1991 3471
all 5398
spec 747 17 1836
spec 5399 5 5400
spec 5397 1 5401
mp 735 5402 1836
mp 744 5396 5403
mp 1655 1836 5404
intro 5405
= 25 178
imp 5407 89
all 5408
imp 5409 89
imp 2592 131
imp 2622 5411
= 138 17
imp 5413 89
all 5414
imp 5415 89
imp 118 645
imp 5416 5417
all 5418
spec 135 5 1836
spec 5419 6 5420
spec 5412 17 5421
spec 112 5 1836
mp 5410 5422 5423
mp 756 5424 1836
= 42 122
= 70 1272
imp 5427 89
all 5428
imp 5429 89
= 59 1106
imp 5431 89
all 5432
imp 5433 89
imp 5434 1734
all 5435
imp 5436 89
imp 1733 5437
imp 5438 89
imp 5439 89
imp 5430 5440
imp 5441 89
+ 522 1272
+ 5443 122
+ 5444 1
= 5445 890
imp 5446 89
all 5447
imp 5448 89
+ 1860 1106
s 5450
+ 5451 1
= 5452 522
imp 5453 89
all 5454
imp 5455 89
+ 1868 4477
s 5457
* 5458 998
s 5459
= 7 5460
imp 5461 89
all 5462
imp 5463 89
* 1 5460
+ 5465 5
= 1001 5466
imp 5467 89
all 5468
imp 5469 89
imp 5470 89
imp 5464 5471
imp 5472 89
imp 1884 5473
imp 5473 1884
imp 5475 89
imp 5474 5476
imp 5477 89
all 5478
imp 5456 5479
all 5480
+ 1095 5
+ 5482 122
s 5483
+ 5484 1
= 5485 522
imp 5486 89
all 5487
imp 5488 89
+ 1043 17
s 5490
* 5491 998
s 5492
= 7 5493
imp 5494 89
all 5495
imp 5496 89
* 1 5493
+ 5498 5
= 1001 5499
imp 5500 89
all 5501
imp 5502 89
imp 5503 89
imp 5497 5504
imp 5505 89
+ 5490 137
s 5507
* 5508 998
s 5509
= 7 5510
imp 5511 89
all 5512
imp 5513 89
* 1 5510
+ 5515 5
= 1001 5516
imp 5517 89
all 5518
imp 5519 89
imp 5520 89
imp 5514 5521
imp 5522 89
imp 5506 5523
imp 5523 5506
imp 5525 89
imp 5524 5526
imp 5527 89
all 5528
imp 5489 5529
all 5530
= 59 4477
imp 5532 89
all 5533
imp 5534 89
imp 5535 1540
all 5536
imp 5537 89
imp 507 5538
imp 5539 89
imp 5540 89
imp 5434 5541
imp 5542 89
+ 529 1106
+ 5544 137
+ 5545 1
= 5546 1165
imp 5547 89
all 5548
imp 5549 89
+ 1044 17
s 5551
+ 5552 1
= 5553 529
imp 5554 89
all 5555
imp 5556 89
+ 1053 122
s 5558
* 5559 1001
s 5560
= 7 5561
imp 5562 89
all 5563
imp 5564 89
* 1 5561
+ 5566 5
= 1008 5567
imp 5568 89
all 5569
imp 5570 89
imp 5571 89
imp 5565 5572
imp 5573 89
imp 1069 5574
imp 5574 1069
imp 5576 89
imp 5575 5577
imp 5578 89
all 5579
imp 5557 5580
all 5581
imp 5582 2094
imp 1042 5583
imp 369 5584
imp 235 5585
imp 5550 5586
imp 5543 5587
spec 2940 17 3354
spec 5588 5 5589
mp 5442 5590 1836
mp 5449 5591 1836
mp 239 5592 1836
= 0 17
imp 5594 89
= 2 122
imp 5596 89
all 5597
imp 5598 89
spec 3369 17 3370
spec 107 17 1836
mp 5599 5600 5601
subst 201 0 17 1836 3376
mp 2608 1836 5603
intro 5604
mp 5595 5602 5605
mp 503 5593 5606
mp 1941 5607 1836
+ 5482 137
s 5609
+ 5610 1
= 5611 522
imp 5612 89
all 5613
imp 5614 89
+ 5490 374
s 5616
* 5617 998
s 5618
= 7 5619
imp 5620 89
all 5621
imp 5622 89
* 1 5619
+ 5624 5
= 1001 5625
imp 5626 89
all 5627
imp 5628 89
imp 5629 89
imp 5623 5630
imp 5631 89
imp 5506 5632
imp 5632 5506
imp 5634 89
imp 5633 5635
imp 5636 89
all 5637
imp 5615 5638
all 5639
+ 5482 17
s 5641
+ 5642 1
= 5643 522
imp 5644 89
all 5645
imp 5646 89
+ 5490 122
s 5648
* 5649 998
s 5650
= 7 5651
imp 5652 89
all 5653
imp 5654 89
* 1 5651
+ 5656 5
= 1001 5657
imp 5658 89
all 5659
imp 5660 89
imp 5661 89
imp 5655 5662
imp 5663 89
imp 5506 5664
imp 5664 5506
imp 5666 89
imp 5665 5667
imp 5668 89
all 5669
imp 5647 5670
all 5671
+ 1216 122
+ 5673 1
= 5674 890
imp 5675 89
all 5676
imp 5677 89
imp 278 1734
all 5679
imp 5680 89
imp 1733 5681
imp 5682 89
imp 5683 89
imp 1405 5684
imp 5685 89
= 42 42
= 1272 1272
+ 1224 137
+ 5689 1
= 5690 1165
imp 5691 89
all 5692
imp 5693 89
+ 1044 122
s 5695
+ 5696 1
= 5697 529
imp 5698 89
all 5699
imp 5700 89
+ 1053 137
s 5702
* 5703 1001
s 5704
= 7 5705
imp 5706 89
all 5707
imp 5708 89
* 1 5705
+ 5710 5
= 1008 5711
imp 5712 89
all 5713
imp 5714 89
imp 5715 89
imp 5709 5716
imp 5717 89
imp 1069 5718
imp 5718 1069
imp 5720 89
imp 5719 5721
imp 5722 89
all 5723
imp 5701 5724
all 5725
+ 1044 374
s 5727
+ 5728 1
= 5729 529
imp 5730 89
all 5731
imp 5732 89
+ 1053 522
s 5734
* 5735 1001
s 5736
= 7 5737
imp 5738 89
all 5739
imp 5740 89
* 1 5737
+ 5742 5
= 1008 5743
imp 5744 89
all 5745
imp 5746 89
imp 5747 89
imp 5741 5748
imp 5749 89
imp 1069 5750
imp 5750 1069
imp 5752 89
imp 5751 5753
imp 5754 89
all 5755
imp 5733 5756
all 5757
imp 5758 5582
imp 5726 5759
imp 5694 5760
imp 1556 5761
imp 5688 5762
= 18 1106
+ 1043 122
+ 5765 17
+ 5766 1
= 5767 1860
imp 5768 89
all 5769
imp 5770 89
+ 1052 5
+ 5772 137
s 5773
+ 5774 1
= 5775 700
imp 5776 89
all 5777
imp 5778 89
+ 1001 529
+ 5780 17
s 5781
* 5782 1008
s 5783
= 7 5784
imp 5785 89
all 5786
imp 5787 89
* 1 5784
+ 5789 5
= 2126 5790
imp 5791 89
all 5792
imp 5793 89
imp 5794 89
imp 5788 5795
imp 5796 89
+ 5781 374
s 5798
* 5799 1008
s 5800
= 7 5801
imp 5802 89
all 5803
imp 5804 89
* 1 5801
+ 5806 5
= 2126 5807
imp 5808 89
all 5809
imp 5810 89
imp 5811 89
imp 5805 5812
imp 5813 89
imp 5797 5814
imp 5814 5797
imp 5816 89
imp 5815 5817
imp 5818 89
all 5819
imp 5779 5820
all 5821
+ 5772 122
s 5823
+ 5824 1
= 5825 700
imp 5826 89
all 5827
imp 5828 89
+ 5781 137
s 5830
* 5831 1008
s 5832
= 7 5833
imp 5834 89
all 5835
imp 5836 89
* 1 5833
+ 5838 5
= 2126 5839
imp 5840 89
all 5841
imp 5842 89
imp 5843 89
imp 5837 5844
imp 5845 89
imp 5797 5846
imp 5846 5797
imp 5848 89
imp 5847 5849
imp 5850 89
all 5851
imp 5829 5852
all 5853
+ 5772 17
s 5855
+ 5856 1
= 5857 700
imp 5858 89
all 5859
imp 5860 89
+ 5781 122
s 5862
* 5863 1008
s 5864
= 7 5865
imp 5866 89
all 5867
imp 5868 89
* 1 5865
+ 5870 5
= 2126 5871
imp 5872 89
all 5873
imp 5874 89
imp 5875 89
imp 5869 5876
imp 5877 89
imp 5797 5878
imp 5878 5797
imp 5880 89
imp 5879 5881
imp 5882 89
all 5883
imp 5861 5884
all 5885
imp 5854 5886
imp 5822 5887
imp 5771 5888
imp 735 5889
imp 5764 5890
all 5891
= 18 4477
+ 1052 122
+ 5894 17
+ 5895 1
= 5896 990
imp 5897 89
all 5898
imp 5899 89
+ 5780 5
+ 5901 137
s 5902
+ 5903 1
= 5904 998
imp 5905 89
all 5906
imp 5907 89
+ 1008 700
+ 5909 17
s 5910
* 5911 2126
s 5912
= 7 5913
imp 5914 89
all 5915
imp 5916 89
* 1 5913
+ 5918 5
= 2257 5919
imp 5920 89
all 5921
imp 5922 89
imp 5923 89
imp 5917 5924
imp 5925 89
+ 5910 374
s 5927
* 5928 2126
s 5929
= 7 5930
imp 5931 89
all 5932
imp 5933 89
* 1 5930
+ 5935 5
= 2257 5936
imp 5937 89
all 5938
imp 5939 89
imp 5940 89
imp 5934 5941
imp 5942 89
imp 5926 5943
imp 5943 5926
imp 5945 89
imp 5944 5946
imp 5947 89
all 5948
imp 5908 5949
all 5950
+ 5901 122
s 5952
+ 5953 1
= 5954 998
imp 5955 89
all 5956
imp 5957 89
+ 5910 137
s 5959
* 5960 2126
s 5961
= 7 5962
imp 5963 89
all 5964
imp 5965 89
* 1 5962
+ 5967 5
= 2257 5968
imp 5969 89
all 5970
imp 5971 89
imp 5972 89
imp 5966 5973
imp 5974 89
imp 5926 5975
imp 5975 5926
imp 5977 89
imp 5976 5978
imp 5979 89
all 5980
imp 5958 5981
all 5982
+ 5901 17
s 5984
+ 5985 1
= 5986 998
imp 5987 89
all 5988
imp 5989 89
+ 5910 122
s 5991
* 5992 2126
s 5993
= 7 5994
imp 5995 89
all 5996
imp 5997 89
* 1 5994
+ 5999 5
= 2257 6000
imp 6001 89
all 6002
imp 6003 89
imp 6004 89
imp 5998 6005
imp 6006 89
imp 5926 6007
imp 6007 5926
imp 6009 89
imp 6008 6010
imp 6011 89
all 6012
imp 5990 6013
all 6014
imp 5983 6015
imp 5951 6016
imp 5900 6017
imp 735 6018
imp 5893 6019
all 6020
all 6021
= 18 4484
+ 5780 122
+ 6024 17
+ 6025 1
= 6026 882
imp 6027 89
all 6028
imp 6029 89
+ 5909 5
+ 6031 137
s 6032
+ 6033 1
= 6034 374
imp 6035 89
all 6036
imp 6037 89
+ 2126 998
+ 6039 17
s 6040
* 6041 2257
s 6042
= 7 6043
imp 6044 89
all 6045
imp 6046 89
* 1 6043
+ 6048 5
= 2372 6049
imp 6050 89
all 6051
imp 6052 89
imp 6053 89
imp 6047 6054
imp 6055 89
+ 6040 374
s 6057
* 6058 2257
s 6059
= 7 6060
imp 6061 89
all 6062
imp 6063 89
* 1 6060
+ 6065 5
= 2372 6066
imp 6067 89
all 6068
imp 6069 89
imp 6070 89
imp 6064 6071
imp 6072 89
imp 6056 6073
imp 6073 6056
imp 6075 89
imp 6074 6076
imp 6077 89
all 6078
imp 6038 6079
all 6080
+ 6031 122
s 6082
+ 6083 1
= 6084 374
imp 6085 89
all 6086
imp 6087 89
+ 6040 137
s 6089
* 6090 2257
s 6091
= 7 6092
imp 6093 89
all 6094
imp 6095 89
* 1 6092
+ 6097 5
= 2372 6098
imp 6099 89
all 6100
imp 6101 89
imp 6102 89
imp 6096 6103
imp 6104 89
imp 6056 6105
imp 6105 6056
imp 6107 89
imp 6106 6108
imp 6109 89
all 6110
imp 6088 6111
all 6112
+ 6031 17
s 6114
+ 6115 1
= 6116 374
imp 6117 89
all 6118
imp 6119 89
+ 6040 122
s 6121
* 6122 2257
s 6123
= 7 6124
imp 6125 89
all 6126
imp 6127 89
* 1 6124
+ 6129 5
= 2372 6130
imp 6131 89
all 6132
imp 6133 89
imp 6134 89
imp 6128 6135
imp 6136 89
imp 6056 6137
imp 6137 6056
imp 6139 89
imp 6138 6140
imp 6141 89
all 6142
imp 6120 6143
all 6144
imp 6113 6145
imp 6081 6146
imp 6030 6147
imp 735 6148
imp 6023 6149
all 6150
all 6151
all 6152
+ 374 529
= 18 6154
imp 6155 3966
all 6156
all 6157
all 6158
all 6159
+ 522 700
= 18 6161
imp 6162 3992
all 6163
all 6164
all 6165
all 6166
all 6167
+ 529 998
= 18 6169
imp 6170 1828
all 6171
all 6172
all 6173
all 6174
all 6175
all 6176
= 1274 998
imp 6178 89
all 6179
imp 6180 89
spec 4018 42 1836
= 572 998
imp 6183 89
all 6184
imp 6185 89
= 1274 571
imp 6187 89
all 6188
imp 6189 89
s 1106
+ 6191 1
= 6192 573
imp 6193 89
all 6194
imp 6195 89
= 6192 5
imp 6197 89
all 6198
imp 6199 89
imp 4108 6200
imp 6196 6201
s 4477
+ 6203 1
= 6204 17
imp 6205 89
all 6206
imp 6207 89
= 6204 5
imp 6209 89
all 6210
imp 6211 89
imp 118 6212
imp 6208 6213
all 6214
s 42
spec 135 6216 1836
spec 6215 293 6217
spec 6202 700 6218
= 6216 293
= 1273 1
imp 6221 6200
spec 120 6216 1836
spec 6222 293 6223
= 1273 203
= 1272 1
= 1 145
spec 4153 1 4154
refl 25
law 6229
subst 6227 25 42 6228 6230
subst 6226 25 122 1836 6231
refl 6216
law 6233
subst 6225 42 122 6232 6234
mp 6220 6224 6235
mp 6190 6219 6236
= 4187 998
imp 6238 89
all 6239
imp 6240 89
= 572 1572
imp 6242 89
all 6243
imp 6244 89
= 4100 2101
imp 6246 89
all 6247
imp 6248 89
imp 4204 4108
imp 6249 6250
s 522
+ 6252 1
= 6253 17
imp 6254 89
all 6255
imp 6256 89
= 6253 5
imp 6258 89
all 6259
imp 6260 89
imp 118 6261
imp 6257 6262
all 6263
spec 135 293 1836
spec 6264 1567 6265
spec 6251 700 6266
= 4133 1572
imp 6268 89
all 6269
imp 6270 89
= 4100 4208
imp 6272 89
all 6273
imp 6274 89
imp 4217 4108
imp 6275 6276
spec 6264 4117 6265
spec 6277 1567 6278
= 293 4117
= 571 1
imp 6281 4108
spec 120 293 1836
spec 6282 4117 6283
+ 51 122
= 1 4128
= 4128 1
spec 4066 51 4067
+ 137 51
= 1 6289
= 6289 1
+ 137 0
s 6292
= 6293 203
add0 122
law 6295
refl 4162
law 6297
subst 6294 4161 122 6296 6298
addS 122 0
law 6300
subst 6291 4162 293 6299 6301
refl 4156
law 6303
subst 6290 4156 293 6302 6304
= 4128 203
spec 3 122 1836
refl 4117
law 6308
subst 6306 4116 122 6307 6309
subst 6287 293 4156 6305 6310
subst 6287 4156 6285 6288 6311
subst 6286 4117 6285 6312 6309
subst 6281 4156 6285 6288 6305
subst 6281 6285 4117 6313 6314
mp 6280 6284 6315
mp 4132 6279 6316
= 4079 1572
imp 6318 89
all 6319
imp 6320 89
= 4133 4078
imp 6322 89
all 6323
imp 6324 89
= 4209 4088
imp 6326 89
all 6327
imp 6328 89
imp 4097 4217
imp 6329 6330
+ 0 522
s 6332
+ 6333 1
= 6334 17
imp 6335 89
all 6336
imp 6337 89
= 6334 5
imp 6339 89
all 6340
imp 6341 89
imp 118 6342
imp 6338 6343
all 6344
spec 135 4117 1836
spec 6345 4112 6346
spec 6331 1567 6347
= 138 137
imp 6349 89
all 6350
imp 6351 89
= 4209 882
imp 6353 89
all 6354
imp 6355 89
imp 2641 6356
imp 369 6357
= 4238 485
imp 6359 89
all 6360
imp 6361 89
imp 118 6362
imp 2818 6363
all 6364
spec 4253 17 4254
spec 6365 122 6366
spec 6358 122 6367
mp 503 6368 5606
spec 102 122 1836
mp 6352 6369 6370
mp 6325 6348 6371
= 4112 1567
spec 4274 1567 4275
= 1 1572
refl 1567
law 6376
subst 6375 1567 4112 4267 6377
mp 6373 6374 6378
mp 6321 6372 6379
mp 6271 6317 6380
mp 6245 6267 6381
= 1567 700
spec 4264 700 4265
mp 6383 6384 1836
mp 6241 6382 6385
mp 6186 6237 6386
mp 6181 6182 6387
spec 6177 529 6388
spec 6168 522 6389
spec 6160 890 6390
spec 6153 137 6391
spec 6022 1 6392
spec 5892 17 6393
spec 5763 5 6394
refl 42
law 6396
mp 5687 6395 6397
+ 1106 1503
= 6399 1506
imp 6400 89
all 6401
imp 6402 89
imp 6403 89
all 6404
imp 6405 89
+ 4477 1470
= 6407 1473
imp 6408 89
all 6409
imp 6410 89
imp 6411 89
all 6412
imp 6413 89
imp 5543 1556
imp 6414 6415
+ 4484 4299
= 6417 4302
imp 6418 89
all 6419
imp 6420 89
imp 6421 89
all 6422
imp 6423 89
= 59 4484
imp 6425 89
all 6426
imp 6427 89
imp 6428 2799
all 6429
imp 6430 89
imp 378 6431
imp 6432 89
imp 6433 89
imp 5535 6434
imp 6435 89
imp 6436 3471
imp 6424 6437
all 6438
+ 137 4312
= 6440 4315
imp 6441 89
all 6442
imp 6443 89
imp 6444 89
all 6445
imp 6446 89
imp 507 4331
all 6448
imp 6449 89
imp 1983 6450
imp 6451 89
imp 6452 89
imp 426 6453
imp 6454 89
imp 6455 4347
imp 6447 6456
all 6457
all 6458
spec 1561 17 1836
spec 6459 42 6460
spec 6439 1 6461
spec 6416 5 6462
+ 1272 4399
+ 5 248
= 6464 6465
imp 6466 89
all 6467
imp 6468 89
spec 6404 0 1836
* 17 0
+ 42 6471
* 17 51
+ 1 6473
= 6472 6474
spec 6467 51 1836
= 6464 1
+ 5 4401
= 1 6478
= 6478 8
spec 53 17 1836
refl 6474
law 6482
subst 6480 6473 17 6481 6483
subst 6479 6474 42 6484 6483
+ 42 0
add0 42
law 6487
+ 1272 1
= 6464 6489
mul0 17
law 6491
refl 6472
law 6493
subst 6490 6471 0 6492 6494
subst 6477 6486 42 6488 6495
subst 6477 42 6474 6485 6496
mp 6475 6476 6497
intro 6498
mp 6469 6470 6499
intro 6500
mp 6406 6463 6501
mp 5442 6502 1836
mp 5686 6398 6503
= 5674 5444
imp 6505 89
all 6506
imp 6507 89
= 5690 5545
imp 6509 89
all 6510
imp 6511 89
= 5546 5
imp 6513 89
all 6514
imp 6515 89
= 5690 5
imp 6517 89
all 6518
imp 6519 89
imp 6516 6520
imp 6512 6521
+ 5765 374
+ 6523 1
= 6524 17
imp 6525 89
all 6526
imp 6527 89
= 6524 5
imp 6529 89
all 6530
imp 6531 89
imp 118 6532
imp 6528 6533
all 6534
+ 374 42
+ 6536 17
+ 4589 17
spec 135 6538 1836
spec 6535 6537 6539
spec 6522 882 6540
= 6538 6537
= 5673 1
imp 6543 6520
spec 120 6538 1836
spec 6544 6537 6545
+ 17 2690
+ 1 6547
= 1 5444
= 5444 1
+ 1 2690
+ 6551 17
+ 5 2718
+ 6553 122
= 6554 1
+ 2690 17
+ 1 6556
+ 2718 122
+ 5 6558
= 6559 8
= 6558 1
+ 17 890
+ 122 1215
= 6563 123
spec 4499 17 4500
refl 6562
law 6566
subst 6564 890 2690 6565 6567
+ 2718 1
+ 122 4497
= 6569 6570
spec 5316 374 5317
spec 6571 17 6572
subst 6561 6562 6547 6568 6573
refl 6557
law 6575
subst 6560 6556 6547 6574 6576
+ 6553 1
+ 5 6569
= 6578 6579
spec 22 2690 4522
spec 6580 17 6581
subst 6555 6557 6548 6577 6582
= 5444 2683
= 5443 1
+ 1 890
+ 5 1215
= 6587 8
refl 6586
law 6589
subst 6588 890 2690 6565 6590
spec 4536 17 4543
subst 6585 6586 6551 6591 6592
refl 6537
law 6594
subst 6584 6536 6551 6593 6595
subst 6550 6552 6548 6583 6596
subst 6549 6537 6548 6597 6595
= 5673 2683
= 1216 1
+ 2718 5
= 6601 1
+ 17 4556
+ 5 123
= 5341 6604
spec 5300 1 5301
spec 6605 374 6606
+ 122 1165
= 6608 123
refl 5339
law 6610
subst 6609 2633 4556 4570 6611
spec 6571 1 6572
subst 6602 5339 6603 6612 6613
subst 6602 6603 6551 6607 6614
= 1216 13
refl 4589
law 6617
subst 6616 890 2690 6565 6618
subst 6600 5338 6551 6615 6619
refl 6538
law 6621
subst 6599 4589 6551 6620 6622
subst 6543 6552 6548 6583 6623
subst 6543 6548 6537 6598 6624
mp 6542 6546 6625
mp 6508 6541 6626
= 5546 1215
imp 6628 89
all 6629
imp 6630 89
imp 4602 6516
imp 6631 6632
+ 700 4477
+ 6634 374
+ 6635 1
= 6636 17
imp 6637 89
all 6638
imp 6639 89
= 6636 5
imp 6641 89
all 6642
imp 6643 89
imp 118 6644
imp 6640 6645
all 6646
spec 135 6537 1836
spec 6647 882 6648
spec 6633 882 6649
mp 5449 6650 1836
mp 4593 6651 4630
mp 5449 6627 6652
mp 5678 6504 6653
spec 4716 17 5067
mp 1941 6655 1836
mp 5481 6656 1836
mp 5672 6654 6657
+ 4666 374
s 6659
+ 6660 1
= 6661 529
imp 6662 89
all 6663
imp 6664 89
+ 2235 522
s 6666
* 6667 1001
s 6668
= 7 6669
imp 6670 89
all 6671
imp 6672 89
* 1 6669
+ 6674 5
= 1008 6675
imp 6676 89
all 6677
imp 6678 89
imp 6679 89
imp 6673 6680
imp 6681 89
imp 4689 6682
imp 6682 4689
imp 6684 89
imp 6683 6685
imp 6686 89
all 6687
imp 6665 6688
all 6689
imp 1042 6690
spec 5106 17 5166
spec 6691 17 6692
mp 1941 6693 1836
mp 5640 6658 6694
mp 5531 5608 6695
intro 6696
= 123 137
= 572 374
imp 6699 89
all 6700
imp 6701 89
imp 6702 239
imp 6698 6703
= 8 374
imp 693 239
imp 6705 6706
all 6707
spec 760 122 1836
spec 6708 17 6709
spec 6704 1 6710
mp 382 6711 1836
mp 1105 6712 1836
mp 239 6697 6713
intro 6714
= 1 1272
subst 6716 42 122 6232 6397
subst 2094 122 42 6717 1836
mp 5481 6715 6718
intro 6719
+ 1910 1
= 6721 1215
imp 6722 89
all 6723
imp 6724 89
subst 6725 122 42 6717 1836
mp 5449 6720 6726
intro 6727
= 248 137
imp 6729 89
all 6730
imp 6731 89
imp 378 507
imp 278 6733
all 6734
imp 6735 89
imp 6732 6736
imp 6737 89
imp 6738 89
imp 1447 6739
imp 6740 89
subst 6741 122 42 6717 1836
mp 5442 6728 6742
intro 6743
mp 5426 6744 6232
mp 2682 1836 6745
intro 6746
gen 6747
mp 384 5425 6748
intro 6749
dne 6750
mp 1655 1836 6751
intro 6752
mp 2611 5406 6753
intro 6754
dne 6755
mp 1655 1836 6756
intro 6757
imp 507 736
all 6759
imp 6760 89
imp 426 6761
imp 6762 89
imp 6763 89
imp 426 6764
imp 6765 89
= 1 5
= 248 122
imp 6768 89
all 6769
imp 6770 89
imp 507 507
imp 507 6772
all 6773
imp 6774 89
imp 6771 6775
imp 6776 89
imp 6777 89
imp 6771 6778
imp 6779 89
imp 378 2695
all 6781
imp 6782 89
imp 1729 6783
imp 6784 89
imp 6785 89
imp 1729 6786
imp 6787 89
imp 378 1540
all 6789
imp 6790 89
imp 507 6791
imp 6792 89
imp 6793 89
imp 507 6794
imp 6795 89
imp 6796 114
imp 6788 6797
= 70 374
imp 6799 89
all 6800
imp 6801 89
imp 1983 426
imp 1983 6803
all 6804
imp 6805 89
imp 6802 6806
imp 6807 89
imp 6808 89
imp 6802 6809
imp 6810 89
imp 1983 2799
all 6812
imp 6813 89
imp 378 6814
imp 6815 89
imp 6816 89
imp 378 6817
imp 6818 89
imp 6819 114
imp 6811 6820
all 6821
= 70 522
imp 6823 89
all 6824
imp 6825 89
imp 4330 1734
all 6827
imp 6828 89
imp 1733 6829
imp 6830 89
imp 6831 89
imp 6826 6832
imp 6833 89
imp 4330 736
all 6835
imp 6836 89
imp 426 6837
imp 6838 89
imp 6839 89
imp 1983 6840
imp 6841 89
imp 6842 114
imp 6834 6843
all 6844
all 6845
spec 1755 17 1836
spec 6846 17 6847
spec 6822 1 6848
spec 6798 17 6849
mp 6766 6850 1836
spec 1765 17 1836
mp 6780 6851 6852
refl 1
law 6854
subst 6767 1 17 6853 6855
subst 1973 17 1 6856 1836
intro 6857
imp 278 426
imp 378 6859
all 6860
imp 6861 89
imp 1405 6862
imp 6863 89
imp 6864 89
imp 1729 6865
imp 6866 89
= 1 122
refl 17
law 6869
subst 6868 17 5 1836 6870
subst 6867 5 17 6871 1836
mp 6766 6858 6872
mp 1655 1836 6873
intro 6874
mp 2610 6758 6875
intro 6876
dne 6877
mp 1655 1836 6878
intro 6879
imp 507 1776
all 6881
imp 6882 89
imp 97 6883
imp 6884 89
imp 6885 89
imp 426 6886
imp 6887 89
= 248 0
imp 6889 89
all 6890
imp 6891 89
imp 97 507
imp 507 6893
all 6894
imp 6895 89
imp 6892 6896
imp 6897 89
imp 6898 89
imp 6771 6899
imp 6900 89
= 70 0
imp 6902 89
all 6903
imp 6904 89
imp 97 426
imp 378 6906
all 6907
imp 6908 89
imp 6905 6909
imp 6910 89
imp 6911 89
imp 1729 6912
imp 6913 89
imp 378 1776
all 6915
imp 6916 89
imp 97 6917
imp 6918 89
imp 6919 89
imp 507 6920
imp 6921 89
imp 6922 114
imp 6914 6923
imp 1983 6906
all 6925
imp 6926 89
imp 6905 6927
imp 6928 89
imp 6929 89
imp 6802 6930
imp 6931 89
imp 1983 1776
all 6933
imp 6934 89
imp 97 6935
imp 6936 89
imp 6937 89
imp 378 6938
imp 6939 89
imp 6940 114
imp 6932 6941
all 6942
spec 6846 0 6847
spec 6943 1 6944
spec 6924 17 6945
mp 6888 6946 1836
spec 1784 17 1836
mp 6901 6947 6948
subst 6767 1 17 6949 6855
subst 1973 17 1 6950 1836
intro 6951
subst 6867 5 0 1836 1836
mp 6888 6952 6953
mp 1655 1836 6954
intro 6955
mp 764 6880 6956
intro 6957
dne 6958
mp 1655 1836 6959
intro 6960
imp 97 727
all 6962
imp 6963 89
imp 278 6964
imp 6965 89
imp 6966 89
imp 97 6967
imp 6968 89
= 70 17
imp 6970 89
all 6971
imp 6972 89
imp 426 426
imp 97 6974
all 6975
imp 6976 89
imp 6973 6977
imp 6978 89
imp 6979 89
imp 6905 6980
imp 6981 89
imp 97 1734
all 6983
imp 6984 89
imp 1733 6985
imp 6986 89
imp 6987 89
imp 6905 6988
imp 6989 89
imp 97 736
all 6991
imp 6992 89
imp 426 6993
imp 6994 89
imp 6995 89
imp 97 6996
imp 6997 89
imp 6998 114
imp 6990 6999
imp 97 2695
all 7001
imp 7002 89
imp 1729 7003
imp 7004 89
imp 7005 89
imp 6905 7006
imp 7007 89
imp 97 1540
all 7009
imp 7010 89
imp 507 7011
imp 7012 89
imp 7013 89
imp 97 7014
imp 7015 89
imp 7016 114
imp 7008 7017
all 7018
all 7000
all 7020
spec 1755 0 1836
spec 7021 5 7022
spec 7019 1 7023
spec 7000 5 7024
mp 6969 7025 1836
spec 1774 5 1836
mp 6982 7026 7027
subst 6767 1 5 7028 6855
subst 1973 5 1 7029 1836
intro 7030
subst 5686 17 0 1836 1836
mp 6969 7031 7032
mp 1655 1836 7033
intro 7034
mp 2609 6961 7035
intro 7036
dne 7037
intro 7038
intro 7039
intro 7040
intro 7041
intro 7042
gen 7043
gen 7044
gen 7045
gen 7046
gen 7047
gen 7048
gen 7049
intro 7050
= 7 137
imp 7052 89
all 7053
imp 7054 89
imp 7055 1849
spec 7056 1 1836
imp 131 196
imp 756 7058
spec 2595 5 2596
spec 7059 17 7060
mp 389 7061 1836
= 675 6
imp 7063 89
all 7064
imp 7065 89
imp 7066 131
spec 262 5 1836
spec 7067 17 7068
mp 596 7069 1836
mp 385 7062 7070
mp 433 7057 7071
intro 7072
gen 7073
mp 2551 7051 7074
intro 7075
gen 7076
intro 7077
gen 7078
mp 2570 2607 7079
mp 2552 2567 7080
mp 1850 2549 7081
intro 7082
intro 7083
intro 7084
intro 7085
gen 7086
gen 7087
gen 7088
gen 7089
gen 7090
gen 7091
gen 7092
mp 1835 1840 7093
intro 7094
imp 426 1776
all 7096
imp 7097 89
imp 97 7098
imp 7099 89
imp 7100 89
imp 278 7101
imp 7102 89
imp 6969 7103
all 7104
spec 747 0 1836
spec 7105 1 7106
spec 7104 1 7107
spec 1774 1 1836
mp 1774 7108 7109
gen 7110
mp 1785 7095 7111
intro 7112
spec 97 1 1836
mp 97 1836 7114
spec 92 1 1836
mp 92 1836 7116
intro 1836
intro 7118
gen 7119
mp 1768 7117 7120
intro 7121
mp 1771 7115 7122
intro 7123
gen 7124
mp 1775 7113 7125
intro 7126
mp 1759 7117 7120
intro 7128
mp 1762 7117 7129
intro 7130
gen 7131
mp 1766 7127 7132
intro 7133
= 17 1
imp 426 7135
imp 1447 7136
spec 1724 5 1836
spec 7137 1 7138
mp 1747 1836 1836
intro 7140
intro 7141
mp 1749 1836 7142
intro 7143
dne 7144
mp 1744 1836 1836
intro 7146
intro 7147
mp 1746 7145 7148
intro 7149
dne 7150
spec 1743 5 7151
mp 1729 1836 1836
intro 7153
intro 7154
mp 1741 1836 7155
intro 7156
dne 7157
mp 1729 7152 7158
mp 1739 1836 1836
intro 7160
intro 7161
mp 1741 1836 7162
intro 7163
dne 7164
mp 1733 1836 1836
intro 7166
intro 7167
mp 1738 7165 7168
intro 7169
dne 7170
mp 1733 7159 7171
mp 1405 7139 7172
mp 1736 1836 1836
intro 7174
intro 7175
mp 1738 7165 7176
intro 7177
dne 7178
spec 1735 1 7179
mp 507 1836 1836
intro 7181
intro 7182
mp 1749 1836 7183
intro 7184
dne 7185
mp 507 7180 7186
mp 426 1836 1836
intro 7188
intro 7189
mp 1746 7145 7190
intro 7191
dne 7192
mp 426 7187 7193
mp 278 7173 7194
intro 7195
intro 7196
gen 7197
gen 7198
gen 7199
gen 7200
mp 1756 7134 7201
intro 7202
imp 274 7135
imp 131 7204
spec 224 5 1836
spec 7205 1 7206
imp 202 131
imp 1447 7208
spec 1428 5 1836
spec 7209 1 7210
mp 1405 7211 1836
mp 202 7212 1836
mp 118 7207 7213
spec 1428 1 1836
spec 1427 5 7215
mp 278 7216 1836
mp 764 7217 1836
mp 214 7214 7218
mp 114 1836 7219
intro 7220
= 1 17
refl 5
law 7223
subst 7222 5 0 1836 7224
subst 114 0 5 7225 1836
intro 7226
= 48 17
imp 7228 89
all 7229
imp 7230 89
spec 1720 5 1836
subst 426 1 0 1836 1836
mp 7231 7232 7233
mp 763 7227 7234
subst 6767 1 5 7235 6855
mp 114 1836 7236
intro 7237
mp 202 7221 7238
intro 7239
dne 7240
mp 114 1836 7241
intro 7242
subst 6767 1 0 1836 6855
subst 7135 0 1 7244 1836
intro 7245
spec 1720 1 1836
subst 278 5 0 1836 1836
mp 1719 7247 7248
mp 201 7246 7249
mp 114 1836 7250
intro 7251
mp 764 7243 7252
intro 7253
dne 7254
intro 7255
intro 7256
gen 7257
gen 7258
mp 1725 7203 7259
intro 7260
spec 49 1 1836
* 0 5
= 1 7263
refl 48
law 7265
subst 7264 48 5 1836 7266
subst 7135 48 0 7262 7267
mp 763 1836 7268
intro 7269
gen 7270
mp 1718 1836 7271
intro 7272
dne 7273
intro 7274
gen 7275
mp 1721 7261 7276
intro 7277
+ 1095 122
s 7279
* 7280 700
s 7281
= 7 7282
imp 7283 89
all 7284
imp 7285 89
* 1 7282
+ 7287 5
= 998 7288
imp 7289 89
all 7290
imp 7291 89
imp 7292 89
imp 7286 7293
imp 7294 89
* 178 700
s 7296
= 7 7297
imp 7298 89
all 7299
imp 7300 89
* 1 7297
+ 7302 5
= 998 7303
imp 7304 89
all 7305
imp 7306 89
imp 7307 89
imp 7301 7308
imp 7309 89
imp 7295 7310
imp 7310 7295
imp 7312 89
imp 7311 7313
imp 7314 89
all 7315
+ 4558 17
+ 5314 17
+ 374 18
+ 7319 122
= 7320 1
+ 1 5290
= 1 1347
= 1347 1
+ 1 2685
+ 7325 17
+ 5 2690
+ 7327 122
= 7328 1
+ 1 5329
+ 5 5330
= 7331 8
refl 7330
law 7333
subst 7332 5329 5290 5347 7334
+ 7327 1
+ 5 5338
= 7336 7337
spec 22 2685 4522
spec 7338 17 7339
subst 7329 7330 7322 7335 7340
= 1347 2683
= 1346 1
+ 2690 5
= 7344 1
+ 5 4065
all 6605
spec 34 5 1836
spec 7347 1 7348
spec 32 137 7349
+ 17 485
= 7351 25
spec 5307 1 5308
refl 4559
law 7354
subst 7352 138 4065 7353 7355
spec 5340 1 5345
subst 7345 4559 7346 7356 7357
subst 7345 7346 7325 7350 7358
= 1346 13
refl 5314
law 7361
subst 7360 882 2685 5309 7362
subst 7343 4418 7325 7359 7363
refl 7318
law 7365
subst 7342 5314 7325 7364 7366
subst 7324 7326 7322 7341 7367
subst 7323 7318 7322 7368 7366
= 7320 2683
= 7319 1
+ 137 13
+ 374 2617
= 7373 1
+ 1 882
+ 5 890
= 7376 8
refl 7375
law 7378
subst 7377 882 2685 5309 7379
all 4536
spec 34 137 1836
spec 7381 1 7382
spec 4562 5 7383
subst 7374 7375 7325 7380 7384
= 7319 2633
= 25 42
spec 15 5 1836
spec 7387 1 7388
refl 4558
law 7390
subst 7386 8 13 7389 7391
subst 7371 7372 7325 7385 7392
refl 7317
law 7394
subst 7370 4558 7325 7393 7395
subst 7321 7326 7322 7341 7396
subst 7321 7322 7318 7369 7397
+ 529 1572
+ 7399 374
s 7400
* 7401 700
s 7402
= 7 7403
imp 7404 89
all 7405
imp 7406 89
* 1 7403
+ 7408 5
= 998 7409
imp 7410 89
all 7411
imp 7412 89
imp 7413 89
imp 7407 7414
imp 7415 89
imp 7310 7416
imp 7416 7310
imp 7418 89
imp 7417 7419
imp 7420 89
all 7421
= 1 1346
subst 7423 5314 7325 7364 7362
subst 7371 7325 5314 7424 7393
s 7320
+ 7426 1
= 7427 137
imp 7428 89
all 7429
imp 7430 89
spec 1823 8 1836
= 7427 1348
imp 7433 89
all 7434
imp 7435 89
+ 522 1567
+ 7437 137
s 7438
+ 7439 1
= 7440 1372
imp 7441 89
all 7442
imp 7443 89
+ 1372 1
= 7445 5
imp 7446 89
all 7447
imp 7448 89
= 7440 5
imp 7450 89
all 7451
imp 7452 89
imp 7449 7453
imp 7444 7454
+ 7401 1
= 7456 17
imp 7457 89
all 7458
imp 7459 89
= 7456 5
imp 7461 89
all 7462
imp 7463 89
imp 118 7464
imp 7460 7465
all 7466
s 7318
s 7317
spec 135 7469 1836
spec 7467 7468 7470
spec 7455 122 7471
= 7469 7468
= 7426 1
imp 7474 7453
spec 120 7469 1836
spec 7475 7468 7476
+ 51 7322
= 1 1348
= 1348 1
+ 7322 51
+ 17 4477
+ 5 7482
+ 7483 51
= 7484 1
+ 51 5290
+ 1 7486
+ 5 226
+ 51 8
= 7488 7489
spec 34 1 1836
spec 33 51 7491
spec 7490 5290 7492
+ 5290 51
+ 1 7494
+ 7482 51
+ 5 7496
= 7497 8
= 7496 1
+ 51 1106
+ 5 7500
+ 17 226
+ 51 25
= 7502 7503
spec 7347 51 7348
spec 7504 1106 7505
+ 1106 51
+ 5 7507
+ 4477 51
+ 17 7509
= 7510 25
= 7509 1
+ 51 137
+ 17 7513
+ 122 226
+ 51 123
= 7515 7516
spec 5300 51 5301
spec 7517 137 7518
+ 17 6289
+ 374 51
+ 122 7521
= 7522 123
spec 5307 51 5308
refl 7520
law 7525
subst 7523 6289 7513 7524 7526
spec 5313 51 5318
subst 7512 7520 7514 7527 7528
subst 7512 7514 7500 7519 7529
refl 7508
law 7531
subst 7511 7507 7500 7530 7532
+ 7482 1
+ 17 4553
= 7534 7535
spec 5343 1106 5344
spec 7536 51 7537
subst 7499 7508 7501 7533 7538
subst 7499 7501 7486 7506 7539
refl 7495
law 7541
subst 7498 7494 7486 7540 7542
+ 7483 1
+ 5 7534
= 7544 7545
spec 22 5290 4522
spec 7546 51 7547
subst 7485 7495 7487 7543 7548
subst 7485 7487 7478 7493 7549
s 7322
= 1 7484
+ 7322 0
s 7553
+ 7483 0
s 7555
= 7556 203
add0 7322
law 7558
refl 7554
law 7560
subst 7557 7553 7322 7559 7561
addS 7322 0
law 7563
subst 7485 7554 7551 7562 7564
refl 7481
law 7566
subst 7552 7481 7551 7565 7567
= 1348 203
refl 7468
law 7570
subst 7569 7318 7322 7368 7571
subst 7480 7551 7481 7568 7572
subst 7480 7481 7478 7550 7573
subst 7479 7468 7478 7574 7571
= 7426 203
refl 7469
law 7577
subst 7576 7317 7322 7397 7578
subst 7474 7551 7481 7568 7579
subst 7474 7481 7478 7550 7580
subst 7474 7478 7468 7575 7581
mp 7473 7477 7582
mp 7436 7472 7583
= 7445 374
imp 7585 89
all 7586
imp 7587 89
imp 2641 7449
imp 7588 7589
+ 7279 374
s 7591
+ 7592 1
= 7593 17
imp 7594 89
all 7595
imp 7596 89
= 7593 5
imp 7598 89
all 7599
imp 7600 89
imp 118 7601
imp 7597 7602
all 7603
spec 135 7468 1836
spec 7604 122 7605
spec 7590 122 7606
mp 1353 7607 1836
= 122 122
= 137 1
imp 7610 2641
spec 120 122 1836
spec 7611 122 7612
refl 122
law 7614
mp 7609 7613 7615
mp 6352 7608 7616
mp 1353 7584 7617
mp 7431 7432 7618
subst 7422 4558 5314 7425 7619
subst 7316 7317 7318 7398 7620
intro 7621
gen 7622
intro 7623
gen 7624
gen 7625
gen 7626
gen 7627
gen 7628
gen 7629
mp 1715 7278 7630
intro 7631
imp 956 1387
imp 1387 956
imp 7634 89
imp 7633 7635
imp 7636 89
all 7637
imp 1370 956
imp 956 1370
imp 7640 89
imp 7639 7641
imp 7642 89
all 7643
+ 529 122
s 7645
* 7646 700
s 7647
= 7 7648
imp 7649 89
all 7650
imp 7651 89
* 1 7648
+ 7653 5
= 998 7654
imp 7655 89
all 7656
imp 7657 89
imp 7658 89
imp 7652 7659
imp 7660 89
imp 7295 7661
imp 7661 7295
imp 7663 89
imp 7662 7664
imp 7665 89
all 7666
imp 7661 7310
imp 7310 7661
imp 7669 89
imp 7668 7670
imp 7671 89
all 7672
imp 7673 7316
imp 7667 7674
+ 1043 137
s 7676
* 7677 998
s 7678
= 7 7679
imp 7680 89
all 7681
imp 7682 89
* 1 7679
+ 7684 5
= 1001 7685
imp 7686 89
all 7687
imp 7688 89
imp 7689 89
imp 7683 7690
imp 7691 89
* 293 998
s 7693
= 7 7694
imp 7695 89
all 7696
imp 7697 89
* 1 7694
+ 7699 5
= 1001 7700
imp 7701 89
all 7702
imp 7703 89
imp 7704 89
imp 7698 7705
imp 7706 89
imp 7692 7707
imp 7707 7692
imp 7709 89
imp 7708 7710
imp 7711 89
all 7712
* 178 998
s 7714
= 7 7715
imp 7716 89
all 7717
imp 7718 89
* 1 7715
+ 7720 5
= 1001 7721
imp 7722 89
all 7723
imp 7724 89
imp 7725 89
imp 7719 7726
imp 7727 89
imp 7707 7728
imp 7728 7707
imp 7730 89
imp 7729 7731
imp 7732 89
all 7733
imp 7692 7728
imp 7728 7692
imp 7736 89
imp 7735 7737
imp 7738 89
all 7739
imp 7734 7740
imp 7713 7741
all 7742
* 571 1001
s 7744
= 7 7745
imp 7746 89
all 7747
imp 7748 89
* 1 7745
+ 7750 5
= 1008 7751
imp 7752 89
all 7753
imp 7754 89
imp 7755 89
imp 7749 7756
imp 7757 89
* 293 1001
s 7759
= 7 7760
imp 7761 89
all 7762
imp 7763 89
* 1 7760
+ 7765 5
= 1008 7766
imp 7767 89
all 7768
imp 7769 89
imp 7770 89
imp 7764 7771
imp 7772 89
imp 7758 7773
imp 7773 7758
imp 7775 89
imp 7774 7776
imp 7777 89
all 7778
* 178 1001
s 7780
= 7 7781
imp 7782 89
all 7783
imp 7784 89
* 1 7781
+ 7786 5
= 1008 7787
imp 7788 89
all 7789
imp 7790 89
imp 7791 89
imp 7785 7792
imp 7793 89
imp 7773 7794
imp 7794 7773
imp 7796 89
imp 7795 7797
imp 7798 89
all 7799
imp 7758 7794
imp 7794 7758
imp 7802 89
imp 7801 7803
imp 7804 89
all 7805
imp 7800 7806
imp 7779 7807
all 7808
all 7809
= 2126 777
imp 7811 89
all 7812
imp 7813 89
imp 7814 89
imp 775 7815
imp 7816 89
= 2126 790
imp 7818 89
all 7819
imp 7820 89
imp 7821 89
imp 788 7822
imp 7823 89
imp 7817 7824
imp 7824 7817
imp 7826 89
imp 7825 7827
imp 7828 89
all 7829
= 2126 809
imp 7831 89
all 7832
imp 7833 89
imp 7834 89
imp 807 7835
imp 7836 89
imp 7824 7837
imp 7837 7824
imp 7839 89
imp 7838 7840
imp 7841 89
all 7842
imp 7817 7837
imp 7837 7817
imp 7845 89
imp 7844 7846
imp 7847 89
all 7848
imp 7843 7849
imp 7830 7850
all 7851
all 7852
all 7853
spec 834 522 1836
spec 7854 374 7855
spec 7810 5314 7856
spec 7743 138 7857
spec 7675 7318 7858
imp 7639 89
imp 7640 7860
imp 7861 89
all 7862
imp 7668 89
imp 7669 7864
imp 7865 89
all 7866
imp 7673 7867
imp 7729 89
imp 7730 7869
imp 7870 89
all 7871
imp 7734 7872
all 7873
= 1008 627
imp 7875 89
all 7876
imp 7877 89
imp 7878 89
imp 626 7879
imp 7880 89
= 1008 653
imp 7882 89
all 7883
imp 7884 89
imp 7885 89
imp 651 7886
imp 7887 89
imp 7881 7888
imp 7888 7881
imp 7890 89
imp 7889 7891
imp 7892 89
all 7893
imp 7889 89
imp 7890 7895
imp 7896 89
all 7897
imp 7894 7898
all 7899
all 7900
spec 872 522 1836
spec 7901 374 7902
spec 7874 138 7903
spec 7868 5314 7904
+ 138 5
= 1314 1
+ 4065 5
+ 5 374
+ 7909 17
= 7910 1
+ 7909 1
= 7912 4561
spec 22 137 4522
spec 7913 5 7914
subst 7911 7375 7325 7380 7915
= 1314 42
refl 7906
law 7918
subst 7917 138 4065 7353 7919
subst 7907 7908 7325 7916 7920
subst 7907 7325 5314 7424 7921
+ 7645 137
s 7923
* 7924 700
s 7925
= 7 7926
imp 7927 89
all 7928
imp 7929 89
* 1 7926
+ 7931 5
= 998 7932
imp 7933 89
all 7934
imp 7935 89
imp 7936 89
imp 7930 7937
imp 7938 89
imp 7310 7939
imp 7939 7310
imp 7941 89
imp 7940 7942
imp 7943 89
all 7944
refl 138
law 7946
spec 1213 1 1836
= 1316 1348
imp 7949 89
all 7950
imp 7951 89
+ 1322 1
= 7953 1372
imp 7954 89
all 7955
imp 7956 89
= 7953 5
imp 7958 89
all 7959
imp 7960 89
imp 7449 7961
imp 7957 7962
+ 7924 1
= 7964 17
imp 7965 89
all 7966
imp 7967 89
= 7964 5
imp 7969 89
all 7970
imp 7971 89
imp 118 7972
imp 7968 7973
all 7974
s 7906
spec 135 7976 1836
spec 7975 7468 7977
spec 7963 122 7978
+ 1314 1
= 7980 1347
imp 7981 89
all 7982
imp 7983 89
+ 1321 1
= 7985 5
imp 7986 89
all 7987
imp 7988 89
= 7953 6
imp 7990 89
all 7991
imp 7992 89
imp 7989 7993
spec 185 7906 1836
spec 7994 7318 7995
+ 1346 1
= 7997 1347
imp 7998 89
all 7999
imp 8000 89
= 7980 1346
imp 8002 89
all 8003
imp 8004 89
= 7985 1354
imp 8006 89
all 8007
imp 8008 89
+ 1354 1
= 8010 5
imp 8011 89
all 8012
imp 8013 89
imp 8014 7989
imp 8009 8015
+ 7923 1
= 8017 17
imp 8018 89
all 8019
imp 8020 89
= 8017 5
imp 8022 89
all 8023
imp 8024 89
imp 118 8025
imp 8021 8026
all 8027
spec 135 7906 1836
spec 8028 5314 8029
spec 8016 7318 8030
= 7906 5314
imp 7907 7989
spec 120 7906 1836
spec 8033 5314 8034
mp 8032 8035 7922
mp 8005 8031 8036
+ 1347 1
= 8038 1347
imp 8039 89
all 8040
imp 8041 89
= 8010 1371
imp 8043 89
all 8044
imp 8045 89
+ 1371 1
= 8047 5
imp 8048 89
all 8049
imp 8050 89
imp 8051 8014
imp 8046 8052
+ 7279 1
= 8054 17
imp 8055 89
all 8056
imp 8057 89
= 8054 5
imp 8059 89
all 8060
imp 8061 89
imp 118 8062
imp 8058 8063
all 8064
spec 135 5314 1836
spec 8065 7318 8066
spec 8053 7318 8067
+ 1346 0
+ 8069 1
= 8070 1347
imp 8071 89
all 8072
imp 8073 89
= 7997 8069
imp 8075 89
all 8076
imp 8077 89
+ 1354 0
= 8010 8079
imp 8080 89
all 8081
imp 8082 89
+ 8079 1
= 8084 5
imp 8085 89
all 8086
imp 8087 89
imp 8088 8014
imp 8083 8089
+ 5314 0
spec 8065 8091 8066
spec 8090 7318 8092
= 5314 8091
imp 7343 8014
spec 120 5314 1836
spec 8095 8091 8096
= 1 8069
= 8069 1
+ 7325 0
add0 7325
law 8101
+ 1 0
= 8069 8103
refl 8091
law 8105
subst 8104 5314 7325 7364 8106
subst 8099 8100 7325 8102 8107
subst 8098 8091 7325 8108 8106
subst 7343 7325 8091 8109 7364
mp 8094 8097 8110
mp 8078 8093 8111
= 8084 1371
imp 8113 89
all 8114
imp 8115 89
imp 8051 8088
imp 8116 8117
+ 7279 0
+ 8119 1
= 8120 17
imp 8121 89
all 8122
imp 8123 89
= 8120 5
imp 8125 89
all 8126
imp 8127 89
imp 118 8128
imp 8124 8129
all 8130
spec 135 8091 1836
spec 8131 7318 8132
spec 8118 7318 8133
= 7997 1346
imp 8135 89
all 8136
imp 8137 89
= 8010 1354
imp 8139 89
all 8140
imp 8141 89
+ 1354 5
= 8084 8143
imp 8144 89
all 8145
imp 8146 89
imp 107 8147
imp 8142 8148
= 8054 7279
imp 8150 89
all 8151
imp 8152 89
+ 7279 17
+ 8154 1
+ 7279 5
= 8155 8156
imp 8157 89
all 8158
imp 8159 89
imp 118 8160
imp 8153 8161
all 8162
+ 7676 1
= 8164 122
imp 8165 89
all 8166
imp 8167 89
+ 7676 17
+ 8169 1
= 8170 145
imp 8171 89
all 8172
imp 8173 89
imp 118 8174
imp 8168 8175
all 8176
all 8177
spec 154 5314 1836
spec 8178 5314 8179
spec 8163 0 8180
spec 8149 17 8181
spec 102 5314 1836
mp 8138 8182 8183
mp 5599 8184 5601
mp 8074 8134 8185
= 7318 7318
imp 7324 8051
spec 120 7318 1836
spec 8188 7318 8189
mp 8187 8190 7366
mp 8042 8186 8191
mp 8074 8112 8192
mp 8001 8068 8193
mp 8042 8194 8191
mp 8001 8037 8195
mp 7984 7996 8196
mp 7952 7979 8197
mp 1353 8198 1836
mp 1320 7948 8199
subst 7945 138 138 7947 8200
subst 7673 7906 5314 7922 8201
mp 7863 7905 8202
mp 7644 7859 8203
+ 138 18
= 1669 1
+ 4065 2617
+ 7909 4112
= 8208 1
+ 137 2617
+ 1 8210
+ 374 4112
+ 5 8212
= 8213 8
= 8212 1
+ 374 25
= 8216 5339
spec 7381 5 7382
spec 8217 17 8218
subst 8215 5332 5290 5337 8219
refl 8211
law 8221
subst 8214 8210 5290 8220 8222
spec 7913 2617 7914
subst 8209 8211 7322 8223 8224
+ 4065 18
+ 7909 1567
= 8227 7912
refl 8226
law 8229
subst 8228 18 2617 5243 8230
+ 1 1567
= 1669 8232
refl 8205
law 8234
subst 8233 138 4065 7353 8235
subst 8206 8226 8207 8231 8236
subst 8206 8207 7322 8225 8237
subst 8206 7322 7318 7369 8238
+ 7645 2101
s 8240
* 8241 700
s 8242
= 7 8243
imp 8244 89
all 8245
imp 8246 89
* 1 8243
+ 8248 5
= 998 8249
imp 8250 89
all 8251
imp 8252 89
imp 8253 89
imp 8247 8254
imp 8255 89
imp 7310 8256
imp 8256 7310
imp 8258 89
imp 8257 8259
imp 8260 89
all 8261
+ 1165 1572
s 8263
+ 8264 1
= 8265 374
imp 8266 89
all 8267
imp 8268 89
+ 1173 2101
s 8270
* 8271 700
s 8272
= 7 8273
imp 8274 89
all 8275
imp 8276 89
* 1 8273
+ 8278 5
= 998 8279
imp 8280 89
all 8281
imp 8282 89
imp 8283 89
imp 8277 8284
imp 8285 89
imp 1189 8286
imp 8286 1189
imp 8288 89
imp 8287 8289
imp 8290 89
all 8291
imp 8269 8292
spec 8293 1 1836
= 1671 1348
imp 8295 89
all 8296
imp 8297 89
+ 1677 1
= 8299 1372
imp 8300 89
all 8301
imp 8302 89
= 8299 5
imp 8304 89
all 8305
imp 8306 89
imp 7449 8307
imp 8303 8308
+ 8241 1
= 8310 17
imp 8311 89
all 8312
imp 8313 89
= 8310 5
imp 8315 89
all 8316
imp 8317 89
imp 118 8318
imp 8314 8319
all 8320
s 8205
spec 135 8322 1836
spec 8321 7468 8323
spec 8309 122 8324
= 8322 7468
= 1670 1
imp 8327 8307
spec 120 8322 1836
spec 8328 7468 8329
= 1670 203
refl 8322
law 8332
subst 8331 8205 7322 8238 8333
subst 8327 7551 7481 7568 8334
subst 8327 7481 7478 7550 8335
subst 8327 7478 7468 7575 8336
mp 8326 8330 8337
mp 8298 8325 8338
mp 1353 8339 7617
mp 1675 8294 8340
subst 8262 138 138 7947 8341
subst 7673 8205 7318 8239 8342
mp 7638 8204 8343
intro 8344
gen 8345
intro 8346
intro 8347
gen 8348
gen 8349
gen 8350
gen 8351
gen 8352
gen 8353
mp 1708 7632 8354
intro 8355
+ 1173 5
+ 8357 122
s 8358
+ 8359 1
= 8360 522
imp 8361 89
all 8362
imp 8363 89
s 2104
* 8365 998
s 8366
= 7 8367
imp 8368 89
all 8369
imp 8370 89
* 1 8367
+ 8372 5
= 1001 8373
imp 8374 89
all 8375
imp 8376 89
imp 8377 89
imp 8371 8378
imp 8379 89
+ 2104 137
s 8381
* 8382 998
s 8383
= 7 8384
imp 8385 89
all 8386
imp 8387 89
* 1 8384
+ 8389 5
= 1001 8390
imp 8391 89
all 8392
imp 8393 89
imp 8394 89
imp 8388 8395
imp 8396 89
imp 8380 8397
imp 8397 8380
imp 8399 89
imp 8398 8400
imp 8401 89
all 8402
imp 8364 8403
all 8404
+ 1165 5
+ 8406 1
= 8407 374
imp 8408 89
all 8409
imp 8410 89
imp 1405 2682
imp 239 8412
imp 8411 8413
imp 8405 8414
imp 1973 8415
+ 1860 5
+ 8417 1
= 8418 522
imp 8419 89
all 8420
imp 8421 89
imp 1405 2062
imp 239 8423
imp 8422 8424
imp 4714 8425
imp 2094 8426
all 8427
= 2195 137
imp 8429 89
all 8430
imp 8431 89
imp 8432 2222
all 8433
= 4752 137
imp 8435 89
all 8436
imp 8437 89
imp 8438 4796
all 8439
+ 990 5
+ 8441 1
= 8442 122
imp 8443 89
all 8444
imp 8445 89
= 2163 137
imp 8447 89
all 8448
imp 8449 89
imp 8450 2190
all 8451
imp 1405 8452
imp 239 8453
imp 8446 8454
imp 8440 8455
imp 8434 8456
all 8457
all 8458
* 941 2126
s 8460
= 7 8461
imp 8462 89
all 8463
imp 8464 89
* 1 8461
+ 8466 5
= 2257 8467
imp 8468 89
all 8469
imp 8470 89
imp 8471 89
imp 8465 8472
imp 8473 89
* 1322 2126
s 8475
= 7 8476
imp 8477 89
all 8478
imp 8479 89
* 1 8476
+ 8481 5
= 2257 8482
imp 8483 89
all 8484
imp 8485 89
imp 8486 89
imp 8480 8487
imp 8488 89
imp 8474 8489
imp 8489 8474
imp 8491 89
imp 8490 8492
imp 8493 89
all 8494
imp 1320 8495
all 8496
* 1355 2126
s 8498
= 7 8499
imp 8500 89
all 8501
imp 8502 89
* 1 8499
+ 8504 5
= 2257 8505
imp 8506 89
all 8507
imp 8508 89
imp 8509 89
imp 8503 8510
imp 8511 89
* 1372 2126
s 8513
= 7 8514
imp 8515 89
all 8516
imp 8517 89
* 1 8514
+ 8519 5
= 2257 8520
imp 8521 89
all 8522
imp 8523 89
imp 8524 89
imp 8518 8525
imp 8526 89
imp 8512 8527
imp 8527 8512
imp 8529 89
imp 8528 8530
imp 8531 89
all 8532
imp 1353 8533
all 8534
* 1280 2126
s 8536
= 7 8537
imp 8538 89
all 8539
imp 8540 89
* 1 8537
+ 8542 5
= 2257 8543
imp 8544 89
all 8545
imp 8546 89
imp 8547 89
imp 8541 8548
imp 8549 89
imp 8474 8550
imp 8550 8474
imp 8552 89
imp 8551 8553
imp 8554 89
all 8555
imp 1412 8556
all 8557
imp 1405 8558
imp 239 8559
imp 1401 8560
imp 8535 8561
imp 8497 8562
all 8563
all 8564
all 8565
= 2372 949
imp 8567 89
all 8568
imp 8569 89
imp 8570 89
imp 947 8571
imp 8572 89
= 2372 1330
imp 8574 89
all 8575
imp 8576 89
imp 8577 89
imp 1328 8578
imp 8579 89
imp 8573 8580
imp 8580 8573
imp 8582 89
imp 8581 8583
imp 8584 89
all 8585
imp 1320 8586
all 8587
= 2372 1363
imp 8589 89
all 8590
imp 8591 89
imp 8592 89
imp 1361 8593
imp 8594 89
= 2372 1380
imp 8596 89
all 8597
imp 8598 89
imp 8599 89
imp 1378 8600
imp 8601 89
imp 8595 8602
imp 8602 8595
imp 8604 89
imp 8603 8605
imp 8606 89
all 8607
imp 1353 8608
all 8609
= 2372 1288
imp 8611 89
all 8612
imp 8613 89
imp 8614 89
imp 1286 8615
imp 8616 89
imp 8573 8617
imp 8617 8573
imp 8619 89
imp 8618 8620
imp 8621 89
all 8622
imp 1412 8623
all 8624
imp 1405 8625
imp 239 8626
imp 1401 8627
imp 8610 8628
imp 8588 8629
all 8630
all 8631
all 8632
all 8633
spec 1424 522 1836
spec 8634 374 8635
spec 8566 137 8636
spec 8459 122 8637
spec 8428 1 8638
spec 8416 5 8639
mp 1214 8640 1836
mp 1623 8641 1836
+ 1266 5
+ 8643 1
= 8644 882
imp 8645 89
all 8646
imp 8647 89
+ 1215 122
+ 8649 5
+ 8650 1
= 8651 485
imp 8652 89
all 8653
imp 8654 89
+ 8649 1
= 8656 374
imp 8657 89
all 8658
imp 8659 89
imp 8655 8660
+ 1096 5
+ 8662 1
= 8663 18
imp 8664 89
all 8665
imp 8666 89
= 1097 17
imp 8668 89
all 8669
imp 8670 89
imp 8667 8671
all 8672
spec 176 1396 1836
spec 8673 122 8674
spec 8661 1 8675
= 8644 1586
imp 8677 89
all 8678
imp 8679 89
+ 8649 17
+ 8681 1
+ 522 1572
+ 8683 122
= 8682 8684
imp 8685 89
all 8686
imp 8687 89
+ 8684 1
= 8689 5
imp 8690 89
all 8691
imp 8692 89
= 8682 5
imp 8694 89
all 8695
imp 8696 89
imp 8693 8697
imp 8688 8698
+ 1096 122
+ 8700 1
= 8701 17
imp 8702 89
all 8703
imp 8704 89
= 8701 5
imp 8706 89
all 8707
imp 8708 89
imp 118 8709
imp 8705 8710
all 8711
+ 137 18
+ 8713 5
spec 135 1397 1836
spec 8712 8714 8715
spec 8699 123 8716
+ 5 1266
+ 8718 1
= 8719 1586
imp 8720 89
all 8721
imp 8722 89
= 8644 8718
imp 8724 89
all 8725
imp 8726 89
+ 17 8649
= 8682 8728
imp 8729 89
all 8730
imp 8731 89
+ 8728 1
= 8733 5
imp 8734 89
all 8735
imp 8736 89
imp 8737 8697
imp 8732 8738
+ 1 1396
spec 8712 8740 8715
spec 8739 8714 8741
= 1397 8740
= 8643 1
imp 8744 8697
spec 120 1397 1836
spec 8745 8740 8746
+ 5 2685
+ 1 8748
= 1 8718
= 8718 8
= 1266 1
+ 2685 5
= 6556 1
+ 5 882
= 6562 25
refl 8755
law 8757
subst 8756 882 2685 5309 8758
spec 5340 5 5345
subst 8754 8755 8748 8759 8760
= 1266 42
refl 1396
law 8763
subst 8762 882 2685 5309 8764
subst 8752 8753 8748 8761 8765
refl 8740
law 8767
subst 8751 1396 8748 8766 8768
subst 8750 8740 8749 8769 8768
+ 8748 1
+ 6547 5
= 8772 1
+ 5 7325
spec 32 2685 7349
+ 5 4418
+ 17 7344
= 8777 25
refl 8776
law 8779
subst 8778 4418 7325 7359 8780
+ 6547 1
+ 17 5338
= 8782 8783
spec 5343 2685 5344
spec 8784 1 8785
subst 8773 8776 8774 8781 8786
subst 8773 8774 8749 8775 8787
= 8643 13
refl 1397
law 8790
subst 8789 1396 8748 8766 8791
subst 8744 8771 8749 8788 8792
subst 8744 8749 8740 8770 8793
mp 8743 8747 8794
mp 8727 8742 8795
+ 122 1266
+ 8797 1
= 8798 1586
imp 8799 89
all 8800
imp 8801 89
= 8719 8797
imp 8803 89
all 8804
imp 8805 89
+ 137 8649
= 8733 8807
imp 8808 89
all 8809
imp 8810 89
+ 8807 1
= 8812 5
imp 8813 89
all 8814
imp 8815 89
imp 8816 8737
imp 8811 8817
+ 122 1096
+ 8819 1
= 8820 17
imp 8821 89
all 8822
imp 8823 89
= 8820 5
imp 8825 89
all 8826
imp 8827 89
imp 118 8828
imp 8824 8829
all 8830
+ 17 1396
spec 135 8740 1836
spec 8831 8832 8833
spec 8818 8714 8834
= 1267 1266
imp 8836 89
all 8837
imp 8838 89
= 25 137
imp 8840 89
all 8841
imp 8842 89
= 8656 5
imp 8844 89
all 8845
imp 8846 89
= 8733 882
imp 8848 89
all 8849
imp 8850 89
imp 8847 8851
imp 8843 8852
= 123 374
imp 8854 89
all 8855
imp 8856 89
+ 1567 1
= 8858 485
imp 8859 89
all 8860
imp 8861 89
imp 118 8862
imp 8857 8863
all 8864
spec 154 1 1836
spec 153 17 8866
spec 8865 1396 8867
spec 8853 1396 8868
spec 1427 17 7215
imp 1750 507
imp 1991 378
all 8872
spec 1432 17 1836
spec 8873 5 8874
spec 8871 1 8875
+ 1572 158
+ 137 248
= 8877 8878
imp 8879 89
all 8880
imp 8881 89
imp 8882 89
all 8883
imp 8884 89
+ 2101 1503
+ 374 1505
= 8886 8887
imp 8888 89
all 8889
imp 8890 89
imp 8891 89
all 8892
imp 8893 89
= 59 2101
imp 8895 89
all 8896
imp 8897 89
imp 8898 736
all 8899
imp 8900 89
imp 426 8901
imp 8902 89
imp 8903 89
imp 1576 8904
imp 8905 89
imp 8906 1750
imp 8894 8907
+ 2232 1470
= 8909 1473
imp 8910 89
all 8911
imp 8912 89
imp 8913 89
all 8914
imp 8915 89
= 59 2232
imp 8917 89
all 8918
imp 8919 89
imp 8920 1540
all 8921
imp 8922 89
imp 507 8923
imp 8924 89
imp 8925 89
imp 8898 8926
imp 8927 89
imp 8928 1556
imp 8916 8929
all 8930
+ 137 4299
= 8932 4302
imp 8933 89
all 8934
imp 8935 89
imp 8936 89
all 8937
imp 8938 89
imp 507 2799
all 8940
imp 8941 89
imp 378 8942
imp 8943 89
imp 8944 89
imp 426 8945
imp 8946 89
imp 8947 3471
imp 8939 8948
all 8949
all 8950
spec 1561 5 1836
spec 8951 18 8952
spec 8931 17 8953
spec 8908 1 8954
+ 1567 6471
+ 122 70
= 8956 8957
imp 8958 89
all 8959
imp 8960 89
spec 8883 0 1836
* 5 0
+ 18 8963
* 5 51
+ 17 8965
= 8964 8966
spec 8959 51 1836
= 8956 1
+ 122 6473
= 1 8970
= 8970 1
= 8970 123
spec 53 5 1836
refl 8966
law 8975
subst 8973 8965 5 8974 8976
subst 8972 18 2617 5243 8977
subst 8971 8966 2617 8978 8976
+ 2617 0
add0 2617
law 8981
+ 2617 8963
+ 4112 6471
+ 4112 1
= 8984 8985
mul0 5
law 8987
refl 8983
law 8989
subst 8986 8963 0 8988 8990
+ 1 6471
= 8956 8992
refl 8964
law 8994
subst 8993 18 2617 5243 8995
subst 8969 8983 8980 8991 8996
subst 8969 8980 2617 8982 8997
subst 8969 2617 8966 8979 8998
mp 8967 8968 8999
intro 9000
mp 8961 8962 9001
intro 9002
mp 8885 8955 9003
mp 1584 9004 1836
mp 735 8876 9005
mp 426 8870 9006
= 226 0
imp 9008 89
all 9009
imp 9010 89
spec 191 0 1836
= 123 0
imp 9013 89
all 9014
imp 9015 89
imp 645 239
imp 369 9017
imp 118 239
imp 235 9019
all 9020
spec 135 51 1836
spec 9021 17 9022
spec 9018 0 9023
mp 503 9024 1836
imp 5226 645
spec 120 17 1836
spec 9026 0 9027
mp 2608 9028 1836
mp 9016 9025 9029
mp 9011 9012 9030
intro 9031
mp 2609 9007 9032
mp 274 8869 9033
spec 102 1396 1836
mp 8839 9034 9035
mp 8806 8835 9036
= 8832 8714
= 8797 1
imp 9039 8816
spec 120 8832 1836
spec 9040 8714 9041
+ 5 5290
= 1 1586
= 1586 1
+ 5290 5
+ 7482 17
= 9047 1
+ 5 5293
+ 17 5294
= 9050 25
refl 9049
law 9052
subst 9051 5293 5290 5321 9053
spec 7536 5 7537
subst 9048 9049 9043 9054 9055
= 1586 42
= 1585 1
= 1585 2633
refl 8713
law 9060
subst 9059 18 2617 5243 9061
subst 9058 8210 5290 8220 9062
refl 8714
law 9064
subst 9057 8713 5290 9063 9065
subst 9045 9046 9043 9056 9066
subst 9044 8714 9043 9067 9065
+ 17 8748
+ 122 6547
= 9070 1
+ 5 5296
+ 122 2690
+ 17 9073
= 9074 25
refl 9072
law 9076
subst 9075 5296 5290 5303 9077
spec 5299 2685 5302
subst 9071 9072 9043 9078 9079
= 8797 123
refl 8832
law 9082
subst 9081 1396 8748 8766 9083
subst 9039 9069 9043 9080 9084
subst 9039 9043 8714 9068 9085
mp 9038 9042 9086
mp 8802 9037 9087
mp 8723 8796 9088
mp 8680 8717 9089
mp 1591 9090 1836
mp 8648 8676 9091
mp 1271 8642 9092
mp 235 9093 1836
imp 8906 426
imp 8920 727
all 9096
imp 9097 89
imp 278 9098
imp 9099 89
imp 9100 89
imp 8898 9101
imp 9102 89
imp 9103 278
all 9104
spec 1565 18 1836
spec 9105 5 9106
spec 9095 1 9107
mp 1584 9108 1836
mp 278 9094 9109
intro 9110
intro 9111
intro 9112
intro 9113
intro 9114
intro 9115
gen 9116
gen 9117
gen 9118
gen 9119
gen 9120
gen 9121
gen 9122
mp 1668 8356 9123
intro 9124
mp 732 1836 1836
intro 9126
intro 9127
mp 734 1836 9128
intro 9129
dne 9130
mp 278 1836 1836
intro 9132
intro 9133
mp 731 9131 9134
intro 9135
dne 9136
intro 9137
gen 9138
gen 9139
gen 9140
mp 1566 9125 9141
intro 9142
+ 122 69
+ 0 70
= 9144 9145
imp 9146 89
all 9147
imp 9148 89
imp 9149 89
all 9150
imp 9151 89
spec 1468 1 1836
spec 1467 5 9153
+ 137 69
= 9155 9145
imp 9156 89
all 9157
imp 9158 89
imp 9159 89
all 9160
imp 9161 89
+ 137 70
= 9144 9163
imp 9164 89
all 9165
imp 9166 89
imp 9167 89
all 9168
imp 9169 89
+ 137 158
+ 374 248
= 9171 9172
imp 9173 89
all 9174
imp 9175 89
imp 9176 89
all 9177
imp 9178 89
+ 374 158
+ 17 248
= 9180 9181
imp 9182 89
all 9183
imp 9184 89
imp 9185 89
all 9186
imp 9187 89
= 9171 9181
imp 9189 89
all 9190
imp 9191 89
imp 9192 89
all 9193
imp 9194 89
imp 9188 9195
imp 9179 9196
+ 374 1503
= 9198 1515
imp 9199 89
all 9200
imp 9201 89
imp 9202 89
all 9203
imp 9204 89
= 9198 1506
imp 9206 89
all 9207
imp 9208 89
imp 9209 89
all 9210
imp 9211 89
imp 1513 9212
imp 9205 9213
all 9214
spec 1501 1 1836
spec 1500 5 9216
spec 9215 17 9217
spec 9197 0 9218
= 9155 8957
imp 9220 89
all 9221
imp 9222 89
imp 9223 89
all 9224
imp 9225 89
= 1458 9172
imp 9227 89
all 9228
imp 9229 89
imp 9230 89
all 9231
imp 9232 89
imp 9188 9233
spec 1525 1 1836
spec 1524 17 9235
spec 9234 5 9236
+ 374 4299
+ 17 4301
= 9238 9239
imp 9240 89
all 9241
imp 9242 89
imp 9243 89
all 9244
imp 9245 89
imp 9246 9188
imp 6802 9247
= 248 522
imp 9249 89
all 9250
imp 9251 89
+ 122 4312
+ 17 4314
= 9253 9254
imp 9255 89
all 9256
imp 9257 89
imp 9258 89
all 9259
imp 9260 89
imp 9261 1513
imp 9252 9262
all 9263
spec 1535 1 1836
spec 1534 122 9265
spec 9264 17 9266
spec 9248 5 9267
mp 1545 1836 1836
intro 9269
intro 9270
mp 1547 1836 9271
intro 9272
dne 9273
mp 1544 9274 7183
intro 9275
dne 9276
mp 507 9268 9277
mp 1480 9278 1836
mp 9226 9237 9279
mp 9170 9219 9280
spec 1538 1 1836
spec 1537 17 9282
mp 1547 1836 7190
intro 9284
dne 9285
mp 426 9283 9286
mp 9162 9281 9287
mp 9152 9154 9288
mp 278 1836 9289
mp 507 1836 9277
imp 378 6803
all 9292
imp 9293 89
imp 6802 9294
imp 9295 89
imp 9296 89
imp 1729 9297
mp 9296 1836 1836
intro 9299
intro 9300
mp 9298 1836 9301
intro 9302
dne 9303
mp 9293 1836 1836
intro 9305
intro 9306
mp 9295 9304 9307
intro 9308
dne 9309
spec 9292 1 9310
+ 374 69
= 9312 9145
imp 9313 89
all 9314
imp 9315 89
imp 9316 89
all 9317
imp 9318 89
spec 1467 122 9153
= 9312 9163
imp 9321 89
all 9322
imp 9323 89
imp 9324 89
all 9325
imp 9326 89
+ 522 158
= 9328 9172
imp 9329 89
all 9330
imp 9331 89
imp 9332 89
all 9333
imp 9334 89
= 9328 9181
imp 9336 89
all 9337
imp 9338 89
imp 9339 89
all 9340
imp 9341 89
imp 9188 9342
imp 9335 9343
+ 529 1503
= 9345 1515
imp 9346 89
all 9347
imp 9348 89
imp 9349 89
all 9350
imp 9351 89
= 9345 1506
imp 9353 89
all 9354
imp 9355 89
imp 9356 89
all 9357
imp 9358 89
imp 1513 9359
imp 9352 9360
all 9361
spec 1500 122 9216
spec 9362 17 9363
spec 9344 0 9364
+ 374 70
= 9155 9366
imp 9367 89
all 9368
imp 9369 89
imp 9370 89
all 9371
imp 9372 89
spec 9234 122 9236
+ 374 4301
= 8932 9375
imp 9376 89
all 9377
imp 9378 89
imp 9379 89
all 9380
imp 9381 89
+ 374 4312
= 9383 9254
imp 9384 89
all 9385
imp 9386 89
imp 9387 89
all 9388
imp 9389 89
imp 9390 9188
imp 6826 9391
= 248 529
imp 9393 89
all 9394
imp 9395 89
+ 122 4351
+ 17 4353
= 9397 9398
imp 9399 89
all 9400
imp 9401 89
imp 9402 89
all 9403
imp 9404 89
imp 9405 1513
imp 9396 9406
all 9407
spec 1534 137 9265
spec 9408 17 9409
spec 9392 122 9410
mp 378 9411 1836
+ 137 4301
= 9238 9413
imp 9414 89
all 9415
imp 9416 89
imp 9417 89
all 9418
imp 9419 89
+ 522 4312
= 9421 9254
imp 9422 89
all 9423
imp 9424 89
imp 9425 89
all 9426
imp 9427 89
+ 17 4312
+ 522 4314
= 9429 9430
imp 9431 89
all 9432
imp 9433 89
imp 9434 89
all 9435
imp 9436 89
imp 9428 9437
+ 17 4351
= 9439 4354
imp 9440 89
all 9441
imp 9442 89
imp 9443 89
all 9444
imp 9445 89
imp 9405 9446
all 9447
spec 1525 137 1836
spec 9448 122 9449
spec 9438 17 9450
mp 9420 9451 1836
mp 9382 9412 9452
mp 9373 9374 9453
mp 9327 9365 9454
mp 426 9283 1836
mp 9162 9455 9456
mp 9319 9320 9457
mp 507 9311 9458
mp 378 9459 1836
intro 9460
intro 9461
gen 9462
mp 1550 9291 9463
intro 9464
mp 1553 9290 9465
intro 9466
intro 9467
intro 9468
gen 9469
gen 9470
gen 9471
gen 9472
mp 1562 9143 9473
intro 9474
+ 0 1505
= 1504 9476
imp 9477 89
all 9478
imp 9479 89
imp 9480 89
all 9481
imp 9482 89
+ 17 4399
= 9484 1459
imp 9485 89
all 9486
imp 9487 89
spec 9481 0 1836
+ 5 6471
= 9490 9145
spec 9486 1 1836
= 9484 1
= 158 1
* 1 17
+ 0 158
= 1 9496
= 9496 1
+ 0 9495
spec 3 9495 1836
= 9496 2
* 1 122
= 248 9502
spec 66 17 1836
spec 9503 1 9504
refl 9145
law 9506
subst 9501 70 9495 9505 9507
subst 9498 9499 9495 9500 9508
subst 9497 9145 9495 9509 9507
subst 9494 9495 9145 9510 9505
= 1 158
refl 70
law 9513
subst 9512 70 5 1836 9514
subst 7135 70 9145 9511 9515
+ 5 0
add0 5
law 9518
= 9484 25
refl 9490
law 9521
subst 9520 6471 0 6492 9522
subst 9493 9517 5 9519 9523
subst 9493 5 9145 9516 9524
mp 9491 9492 9525
intro 9526
mp 9488 9489 9527
intro 9528
mp 9483 1836 9529
intro 9530
gen 9531
mp 1404 1836 9532
intro 9533
dne 9534
intro 9535
gen 9536
gen 9537
mp 1539 9475 9538
intro 9539
+ 137 4314
= 9383 9541
imp 9542 89
all 9543
imp 9544 89
imp 9545 89
all 9546
imp 9547 89
+ 522 4351
+ 374 4353
= 9549 9550
imp 9551 89
all 9552
imp 9553 89
imp 9554 89
all 9555
imp 9556 89
* 529 358
+ 374 9558
= 9559 9541
imp 9560 89
all 9561
imp 9562 89
spec 9555 69 1836
* 522 69
+ 137 9565
* 522 70
+ 122 9567
= 9566 9568
spec 9561 70 1836
= 9559 1
* 522 17
* 9572 5
+ 137 9573
* 529 122
* 9575 17
+ 374 9576
= 9577 1
+ 374 9572
= 9579 1
= 8932 1
* 9572 1
+ 122 9582
* 9575 5
+ 137 9584
= 9585 1
* 17 522
* 1 9587
+ 9588 122
* 529 158
+ 137 9590
= 1 9591
= 9591 1
+ 122 9588
spec 4066 9588 4067
= 9591 138
= 9590 1
* 522 9495
* 5 122
* 529 9599
= 9600 1
* 1 9572
* 5 9575
= 9603 59
* 1 529
= 4314 9605
spec 66 522 1836
spec 9606 17 9607
refl 9602
law 9609
subst 9604 9572 9587 9608 9610
* 1 522
* 9612 17
* 5 529
* 9614 1
* 5 4314
= 9615 9616
spec 86 1 1836
spec 85 522 9618
spec 9617 17 9619
* 4301 17
* 4312 122
= 9622 9502
spec 9606 1 9607
refl 9621
law 9625
subst 9623 4301 9612 9624 9626
= 1 9622
* 4312 1
* 529 59
= 9629 9630
* 4351 1
* 700 59
= 9632 9633
all 9634
spec 86 522 1836
spec 9635 1 9636
spec 9631 17 9637
subst 9628 9621 9598 9638 9626
subst 9601 9621 9613 9627 9639
subst 9601 9613 9602 9620 9640
subst 9601 9602 9588 9611 9641
= 9590 4314
refl 9567
law 9644
subst 9643 70 9495 9505 9645
subst 9597 9598 9588 9642 9646
refl 9568
law 9648
subst 9596 9567 9588 9647 9649
subst 9593 9594 9589 9595 9650
subst 9592 9568 9589 9651 9649
= 9585 138
= 9584 1
* 9587 1
* 122 529
* 9656 5
= 9657 1
* 17 9612
* 122 9614
= 9660 1
* 9495 522
* 9599 1
* 5 248
= 9663 9664
spec 85 17 9618
spec 9665 522 9666
* 70 522
* 158 529
= 9669 9605
refl 9668
law 9671
subst 9670 70 9495 9505 9672
= 1 9669
* 158 1
* 122 59
= 9675 9676
* 1503 1
* 137 59
= 9678 9679
all 9680
spec 86 17 1836
spec 9681 1 9682
spec 9677 522 9683
subst 9674 9668 9659 9684 9672
subst 9661 9668 9662 9673 9685
subst 9661 9662 9588 9667 9686
* 17 4301
* 122 4312
= 9689 248
refl 9688
law 9691
subst 9690 4301 9612 9624 9692
* 9656 1
* 122 4314
= 9694 9695
spec 9681 522 9682
spec 9696 1 9697
subst 9658 9688 9659 9693 9698
subst 9658 9659 9588 9687 9699
= 9584 64
refl 9582
law 9702
subst 9701 9572 9587 9608 9703
subst 9654 9655 9588 9700 9704
refl 9583
law 9706
subst 9653 9582 9588 9705 9707
subst 9586 9594 9589 9595 9708
subst 9586 9589 9568 9652 9709
+ 137 64
= 8932 9711
= 1 9575
refl 9572
law 9714
subst 9713 9572 374 1836 9715
refl 1473
law 9717
subst 9712 374 9572 9716 9718
subst 9581 9583 9568 9710 9719
subst 9580 1473 9568 9720 1836
+ 374 9495
= 9577 9722
refl 9574
law 9724
subst 9723 9572 374 1836 9725
subst 9578 1471 9568 9721 9726
* 5 9587
+ 9728 137
= 1 9577
+ 137 9728
spec 5307 9728 5308
= 9577 2633
= 9576 1
* 9587 5
* 9656 17
= 9736 1
* 5 522
* 17 9738
* 17 529
* 122 9740
= 9741 1
* 5 17
* 9743 522
* 932 1
* 17 248
= 9745 9746
all 9677
spec 86 5 1836
spec 9748 17 9749
spec 9747 522 9750
* 69 522
* 358 529
= 9753 9605
spec 9503 5 9504
refl 9752
law 9756
subst 9754 69 9743 9755 9757
= 1 9753
* 358 1
* 122 70
= 9760 9761
spec 9681 5 9682
spec 9762 522 9763
subst 9759 9752 9739 9764 9757
subst 9742 9752 9744 9758 9765
subst 9742 9744 9728 9751 9766
* 17 4299
* 529 17
* 122 9769
= 9770 248
spec 9606 5 9607
refl 9768
law 9773
subst 9771 4299 9738 9772 9774
spec 9696 5 9697
subst 9737 9768 9739 9775 9776
subst 9737 9739 9728 9767 9777
= 9576 9495
refl 9573
law 9780
subst 9779 9572 9587 9608 9781
subst 9734 9735 9728 9778 9782
subst 9733 9573 9728 9783 9725
subst 9578 9731 9729 9732 9784
subst 9730 9574 9729 9785 9725
= 9559 2633
= 9558 1
* 522 9743
* 529 932
= 9790 1
* 5 9572
* 17 9575
= 9793 70
refl 9792
law 9795
subst 9794 9572 9587 9608 9796
* 9738 17
* 9740 1
* 17 4314
= 9799 9800
spec 9748 522 9749
spec 9801 17 9802
* 4299 17
* 9769 122
= 9805 9502
refl 9804
law 9807
subst 9806 4299 9738 9772 9808
= 1 9805
* 9769 1
* 529 70
= 9811 9812
spec 9635 5 9636
spec 9813 17 9814
subst 9810 9804 9789 9815 9808
subst 9791 9804 9798 9809 9816
subst 9791 9798 9792 9803 9817
subst 9791 9792 9728 9797 9818
= 9558 4314
refl 9565
law 9821
subst 9820 69 9743 9755 9822
subst 9788 9789 9728 9819 9823
refl 9566
law 9825
subst 9787 9565 9728 9824 9826
subst 9571 9731 9729 9732 9827
subst 9571 9729 9574 9786 9828
subst 9571 9574 9568 9727 9829
mp 9569 9570 9830
intro 9831
mp 9563 9564 9832
intro 9833
mp 9557 1836 9834
intro 9835
gen 9836
mp 1476 1836 9837
intro 9838
dne 9839
mp 9548 1836 9840
intro 9841
gen 9842
mp 1479 1836 9843
intro 9844
dne 9845
mp 8939 1836 9846
intro 9847
gen 9848
mp 1529 1836 9849
intro 9850
dne 9851
intro 9852
intro 9853
gen 9854
gen 9855
gen 9856
gen 9857
mp 1536 9540 9858
intro 9859
+ 137 1472
= 1481 9861
imp 9862 89
all 9863
imp 9864 89
imp 9865 89
all 9866
imp 9867 89
spec 9380 1 1836
= 1506 1504
spec 9863 5 1836
* 374 17
+ 137 9872
= 1 9873
refl 1504
law 9875
subst 9874 1504 1506 1836 9876
mp 9870 9871 9877
intro 9878
mp 9865 9869 9879
intro 9880
mp 9382 1836 9881
intro 9882
gen 9883
mp 1509 1836 9884
intro 9885
dne 9886
mp 9868 1836 9887
intro 9888
gen 9889
mp 1512 1836 9890
intro 9891
dne 9892
intro 9893
gen 9894
gen 9895
gen 9896
mp 1526 9860 9897
intro 9898
= 9238 4302
imp 9900 89
all 9901
imp 9902 89
imp 9903 89
all 9904
imp 9905 89
= 9421 9541
imp 9907 89
all 9908
imp 9909 89
imp 9910 89
all 9911
imp 9912 89
+ 529 4351
= 9914 9550
imp 9915 89
all 9916
imp 9917 89
imp 9918 89
all 9919
imp 9920 89
* 998 5
+ 700 9922
* 998 1
+ 522 9924
= 9923 9925
imp 9926 89
all 9927
imp 9928 89
imp 9929 89
all 9930
imp 9931 89
* 700 143
+ 529 9933
= 9934 9550
imp 9935 89
all 9936
imp 9937 89
spec 9930 145 1836
* 529 145
+ 522 9940
* 529 25
+ 137 9942
= 9941 9943
spec 9936 25 1836
= 9934 1
+ 522 9575
+ 9947 4312
* 700 137
+ 529 9949
* 700 17
+ 9950 9951
= 9952 1
+ 374 9769
+ 9954 4312
* 700 122
+ 522 9956
+ 9957 9951
= 9958 1
+ 9383 9769
+ 522 9951
+ 9961 9956
= 9962 1
+ 9541 9769
+ 374 4351
+ 9965 9956
= 9966 1
+ 9740 137
+ 9605 9968
* 700 145
+ 374 9970
= 1 9971
= 9971 1
+ 9605 9740
+ 137 9974
* 5 700
* 122 700
+ 9976 9977
+ 374 9978
= 9979 1
+ 137 9740
+ 9605 9981
+ 374 9977
+ 9976 9983
+ 9976 1
= 9984 9985
spec 5307 9740 5308
refl 9982
law 9988
subst 9986 9981 9968 9987 9989
+ 374 9985
+ 9976 2633
= 9991 9992
spec 7381 9605 7382
spec 9993 9740 9994
subst 9980 9982 9969 9990 9995
= 9971 2633
= 9970 1
* 529 42
* 700 1272
= 10000 1
+ 4314 9769
+ 4351 9956
= 10003 1
+ 9605 9769
+ 9976 9956
= 10006 9985
* 1 700
= 4353 10008
spec 66 529 1836
spec 10009 17 10010
refl 10005
law 10012
subst 10007 9769 9740 10011 10013
+ 1 9956
= 10003 10015
spec 10009 1 10010
refl 10002
law 10018
subst 10016 4314 9605 10017 10019
subst 10004 10005 9974 10014 10020
* 700 8
+ 4351 4353
= 10022 10023
* 998 8
+ 9922 9924
= 10025 10026
all 10027
spec 74 529 1836
spec 10028 1 10029
spec 10024 17 10030
subst 10001 10002 9974 10021 10031
= 9970 4353
refl 9942
law 10034
subst 10033 25 42 6228 10035
subst 9998 9999 9974 10032 10036
refl 9943
law 10038
subst 9997 9942 9974 10037 10039
subst 9973 9975 9969 9996 10040
subst 9972 9943 9969 10041 10039
+ 9605 137
+ 10043 9740
+ 9976 374
+ 10045 9977
= 10046 1
+ 10045 1
= 10048 9992
* 17 998
+ 10050 5
+ 10051 1
+ 10050 8
= 10052 10053
all 10054
spec 23 9605 1836
spec 10055 137 10056
spec 10049 9740 10057
subst 10047 9982 9969 9990 10058
+ 10043 9769
+ 10045 9956
= 10061 10048
refl 10060
law 10063
subst 10062 9769 9740 10011 10064
= 9966 10015
= 9965 1
+ 137 9605
spec 5307 9605 5308
= 9965 2633
refl 9541
law 10071
subst 10070 4314 9605 10017 10072
subst 10067 10068 10043 10069 10073
refl 9964
law 10075
subst 10066 9541 10043 10074 10076
subst 9967 10060 10044 10065 10077
subst 9967 10044 9969 10059 10078
subst 9967 9969 9943 10042 10079
= 9962 10015
refl 9960
law 10082
subst 10081 9383 9541 1836 10083
subst 9963 9964 9943 10080 10084
+ 9740 374
+ 9614 10086
= 1 9962
+ 9614 374
+ 10089 9740
* 17 700
+ 10091 522
+ 10092 9977
= 10093 1
+ 374 9740
+ 9614 10095
+ 522 9977
+ 10091 10097
+ 10091 1
= 10098 10099
spec 4499 9740 4500
refl 10096
law 10102
subst 10100 10095 10086 10101 10103
+ 10092 1
+ 10091 4497
= 10105 10106
* 122 998
+ 10108 5
+ 10109 1
+ 10108 8
= 10110 10111
all 10112
spec 23 9614 1836
spec 10113 374 10114
spec 10107 9740 10115
subst 10094 10096 10087 10104 10116
+ 10089 9769
+ 10092 9956
= 10119 10105
refl 10118
law 10121
subst 10120 9769 9740 10011 10122
= 9961 1
+ 374 9614
spec 4499 9614 4500
= 9961 4497
spec 10009 5 10010
refl 9383
law 10129
subst 10127 4312 9614 10128 10130
subst 10124 10125 10089 10126 10131
subst 10081 9383 10089 10132 10083
subst 9963 10118 10090 10123 10133
subst 9963 10090 10087 10117 10134
subst 10088 9960 10087 10135 10083
+ 10086 9614
+ 9977 522
+ 10138 10091
= 10139 1
+ 9740 10089
+ 9977 10099
+ 9977 1
+ 10091 10143
= 10142 10144
* 137 998
+ 10146 8
+ 10146 1
+ 5 10148
= 10147 10149
all 10150
spec 34 9740 1836
spec 10151 9614 10152
spec 10145 374 10153
+ 9740 10125
+ 522 10091
+ 9977 10156
= 10157 10143
refl 10155
law 10159
subst 10158 10125 10089 10126 10160
+ 10138 1
+ 9977 4497
= 10162 10163
+ 10146 5
+ 10165 1
= 10166 10147
all 10167
spec 23 9740 1836
spec 10168 374 10169
spec 10164 9614 10170
subst 10140 10155 10141 10161 10171
subst 10140 10141 10087 10154 10172
+ 10086 4312
+ 10138 9951
= 10175 10162
refl 10174
law 10177
subst 10176 4312 9614 10128 10178
+ 1 9951
= 9958 10180
= 9957 1
= 9957 4497
refl 9954
law 10184
subst 10183 9769 9740 10011 10185
subst 10182 10095 10086 10101 10186
refl 9955
law 10188
subst 10181 9954 10086 10187 10189
subst 9959 10174 10137 10179 10190
subst 9959 10137 10087 10173 10191
subst 9959 10087 9960 10136 10192
subst 9959 9960 9943 10085 10193
= 9952 10180
refl 9948
law 10196
subst 10195 9947 9954 1836 10197
subst 9953 9955 9943 10194 10198
+ 9656 522
+ 9614 10200
= 1 9952
+ 10200 9614
* 137 700
+ 10204 529
+ 10205 10091
= 10206 1
+ 9614 522
+ 9656 10208
+ 10204 10099
+ 10204 1
+ 10091 10211
= 10210 10212
* 374 998
+ 10214 8
+ 10214 1
+ 5 10216
= 10215 10217
all 10218
spec 34 9656 1836
spec 10219 9614 10220
spec 10213 522 10221
+ 522 9614
+ 9656 10223
+ 529 10091
+ 10204 10225
= 10226 10211
+ 1 529
= 4538 10228
spec 15 522 1836
spec 10229 9614 10230
refl 10224
law 10232
subst 10227 10223 10208 10231 10233
+ 10205 1
+ 10204 4538
= 10235 10236
+ 10214 5
+ 10238 1
= 10239 10215
all 10240
spec 23 9656 1836
spec 10241 522 10242
spec 10237 9614 10243
subst 10207 10224 10209 10234 10244
subst 10207 10209 10201 10222 10245
+ 10200 4312
+ 10205 9951
= 10248 10235
refl 10247
law 10250
subst 10249 4312 9614 10128 10251
= 9950 1
+ 522 9656
spec 10229 9656 10230
= 9950 4538
spec 10009 122 10010
refl 9947
law 10258
subst 10256 9575 9656 10257 10259
subst 10253 10254 10200 10255 10260
subst 10195 9947 10200 10261 10197
subst 9953 10247 10203 10252 10262
subst 9953 10203 10201 10246 10263
subst 10202 9948 10201 10264 10197
+ 9614 9656
+ 522 10266
+ 10091 10204
+ 529 10268
= 10269 1
+ 9614 10254
+ 529 10204
+ 10091 10272
= 10273 10099
refl 10271
law 10275
subst 10274 10254 10200 10255 10276
+ 529 10099
+ 10091 4538
= 10278 10279
+ 700 8
+ 700 1
+ 5 10282
= 10281 10283
all 10284
spec 34 522 1836
spec 10285 9614 10286
spec 10280 9656 10287
subst 10270 10271 10201 10277 10288
= 9934 4538
= 9933 1
* 529 1272
* 700 1106
= 10293 1
+ 4312 9575
+ 9951 9949
= 10296 1
+ 9614 9575
+ 10091 9949
= 10299 10099
refl 10298
law 10301
subst 10300 9575 9656 10257 10302
+ 1 9949
= 10296 10304
refl 10295
law 10306
subst 10305 4312 9614 10128 10307
subst 10297 10298 10266 10303 10308
* 700 25
+ 9951 4353
= 10310 10311
spec 10028 5 10029
spec 10312 122 10313
subst 10294 10295 10266 10309 10314
= 9933 4353
spec 4066 5 4067
refl 9940
law 10318
subst 10316 145 1272 10317 10319
subst 10291 10292 10266 10315 10320
refl 9941
law 10322
subst 10290 9940 10266 10321 10323
subst 9946 10267 10201 10289 10324
subst 9946 10201 9948 10265 10325
subst 9946 9948 9943 10199 10326
mp 9944 9945 10327
intro 10328
mp 9938 9939 10329
intro 10330
mp 9932 1836 10331
intro 10332
gen 10333
mp 9544 1836 10334
intro 10335
dne 10336
mp 9921 1836 10337
intro 10338
gen 10339
mp 9547 1836 10340
intro 10341
dne 10342
mp 9913 1836 10343
intro 10344
gen 10345
mp 1476 1836 10346
intro 10347
dne 10348
mp 9906 1836 10349
intro 10350
gen 10351
mp 1479 1836 10352
intro 10353
dne 10354
intro 10355
intro 10356
gen 10357
gen 10358
gen 10359
gen 10360
mp 1502 9899 10361
intro 10362
+ 122 156
= 1505 10364
imp 10365 89
all 10366
imp 10367 89
= 1505 156
imp 10369 89
all 10370
imp 10371 89
= 1472 5
imp 10373 89
all 10374
imp 10375 89
= 1472 882
imp 10377 89
all 10378
imp 10379 89
= 1472 137
imp 10381 89
all 10382
imp 10383 89
imp 10380 10384
imp 10376 10385
= 4301 5
imp 10387 89
all 10388
imp 10389 89
= 4301 18
imp 10391 89
all 10392
imp 10393 89
= 4301 17
imp 10395 89
all 10396
imp 10397 89
imp 10394 10398
imp 10390 10399
all 10400
spec 1456 122 1836
spec 10401 17 10402
spec 10386 158 10403
= 158 158
spec 10370 5 1836
refl 158
law 10407
mp 10405 10406 10408
intro 10409
mp 10372 10404 10410
= 248 1458
spec 10366 1 1836
= 1503 1
= 1 10364
refl 1458
law 10416
subst 10415 1458 1459 1836 10417
+ 0 1503
= 1 10419
= 10419 1
+ 0 9502
spec 3 9502 1836
= 10419 2
* 1 137
= 1505 10425
spec 66 122 1836
spec 10426 1 10427
refl 1459
law 10429
subst 10424 248 9502 10428 10430
subst 10421 10422 9502 10423 10431
subst 10420 1459 9502 10432 10430
subst 10414 9502 1459 10433 10428
subst 10414 1459 1458 10418 10434
mp 10412 10413 10435
intro 10436
mp 10368 10411 10437
mp 1530 1836 10438
intro 10439
gen 10440
mp 1462 1836 10441
intro 10442
dne 10443
mp 252 1836 10444
intro 10445
gen 10446
mp 1465 1836 10447
intro 10448
dne 10449
intro 10450
gen 10451
gen 10452
mp 1469 10363 10453
intro 10454
= 248 2617
imp 10456 89
all 10457
imp 10458 89
= 1505 17
imp 10460 89
all 10461
imp 10462 89
= 1505 18
imp 10464 89
all 10465
imp 10466 89
= 1505 5
imp 10468 89
all 10469
imp 10470 89
imp 10467 10471
imp 10463 10472
= 1472 17
imp 10474 89
all 10475
imp 10476 89
= 1472 18
imp 10478 89
all 10479
imp 10480 89
imp 10481 10376
imp 10477 10482
all 10483
spec 1451 17 1836
spec 10484 1 10485
spec 10473 5 10486
mp 1447 10487 1836
subst 10471 8 13 7389 1836
mp 10459 10488 10489
intro 10490
intro 10491
gen 10492
gen 10493
gen 10494
mp 1457 10455 10495
intro 10496
= 1505 1567
imp 10498 89
all 10499
= 1472 122
imp 10501 89
all 10502
imp 10503 89
= 4187 137
imp 10505 89
all 10506
imp 10507 89
subst 6868 17 0 1836 6870
spec 97 137 1836
subst 10390 0 17 10509 10510
intro 10511
spec 1438 17 1836
= 4079 4127
imp 10514 89
all 10515
imp 10516 89
+ 0 5
= 5314 10518
imp 10519 89
all 10520
imp 10521 89
= 138 0
imp 10523 89
all 10524
imp 10525 89
imp 10522 10526
= 4508 18
imp 10528 89
all 10529
imp 10530 89
imp 10531 2637
all 10532
spec 176 17 1836
spec 10533 0 10534
spec 10527 122 10535
= 4187 4127
imp 10537 89
all 10538
imp 10539 89
= 4093 2101
imp 10541 89
all 10542
imp 10543 89
imp 4204 4097
imp 10544 10545
+ 374 522
+ 10547 1
= 10548 17
imp 10549 89
all 10550
imp 10551 89
= 10548 5
imp 10553 89
all 10554
imp 10555 89
imp 118 10556
imp 10552 10557
all 10558
spec 135 4112 1836
spec 10559 1567 10560
spec 10546 4116 10561
mp 6321 10562 6379
= 138 4127
imp 10564 89
all 10565
imp 10566 89
= 4200 374
imp 10568 89
all 10569
imp 10570 89
imp 2641 4204
imp 10571 10572
+ 2232 1
= 10574 17
imp 10575 89
all 10576
imp 10577 89
= 10574 5
imp 10579 89
all 10580
imp 10581 89
imp 118 10582
imp 10578 10583
all 10584
spec 135 1567 1836
spec 10585 122 10586
spec 10573 4116 10587
mp 10508 10588 1836
= 122 4116
spec 7611 4116 7612
= 1 4127
refl 4116
law 10593
subst 10592 4116 122 6307 10594
mp 10590 10591 10595
mp 10567 10589 10596
mp 10540 10563 10597
mp 10517 10536 10598
mp 9016 10513 10599
mp 2608 10512 10600
intro 10601
+ 1470 1
= 10603 137
imp 10604 89
all 10605
imp 10606 89
= 4187 1470
imp 10608 89
all 10609
imp 10610 89
= 4200 9572
imp 10612 89
all 10613
imp 10614 89
+ 9572 1
= 10616 5
imp 10617 89
all 10618
imp 10619 89
imp 10620 4204
imp 10615 10621
spec 10585 1505 10586
spec 10622 122 10623
= 1567 1505
spec 4264 1505 4265
= 1 1470
refl 1505
law 10628
subst 10627 1505 1567 1836 10629
mp 10625 10626 10630
mp 10611 10624 10631
+ 9872 1
= 10633 137
imp 10634 89
all 10635
imp 10636 89
= 10603 9872
imp 10638 89
all 10639
imp 10640 89
* 522 122
= 10616 10642
imp 10643 89
all 10644
imp 10645 89
+ 10642 1
= 10647 5
imp 10648 89
all 10649
imp 10650 89
imp 10651 10620
imp 10646 10652
+ 9575 1
= 10654 17
imp 10655 89
all 10656
imp 10657 89
= 10654 5
imp 10659 89
all 10660
imp 10661 89
imp 118 10662
imp 10658 10663
all 10664
spec 135 1505 1836
spec 10665 1503 10666
spec 10653 122 10667
= 2633 374
imp 10669 89
all 10670
imp 10671 89
= 4497 522
imp 10673 89
all 10674
imp 10675 89
= 10616 4299
imp 10677 89
all 10678
imp 10679 89
imp 118 10680
imp 10676 10681
= 4538 529
imp 10683 89
all 10684
imp 10685 89
+ 9769 1
= 10687 4312
imp 10688 89
all 10689
imp 10690 89
imp 118 10691
imp 10686 10692
all 10693
= 10282 122
imp 10695 89
all 10696
imp 10697 89
+ 9951 1
= 10699 158
imp 10700 89
all 10701
imp 10702 89
imp 118 10703
imp 10698 10704
all 10705
all 10706
spec 167 137 1836
spec 10707 137 10708
spec 10694 1 10709
spec 10682 5 10710
spec 102 137 1836
mp 10672 10711 10712
imp 282 274
spec 216 5 1836
spec 10714 1 10715
mp 210 10716 1836
mp 214 10713 10717
mp 10641 10668 10718
= 1503 122
= 9872 1
imp 10721 10651
spec 120 1503 1836
spec 10722 122 10723
mp 10720 10724 1836
mp 10637 10719 10725
mp 10607 10632 10726
mp 10508 10602 10727
mp 10504 1836 10728
intro 10729
= 4301 137
imp 10731 89
all 10732
imp 10733 89
spec 10732 1 1836
= 9861 1572
+ 1 4299
= 10737 4065
= 4299 137
imp 10738 10739
+ 1 9769
= 10741 13
= 9769 5
imp 10742 10743
all 10744
spec 46 1472 1836
spec 10745 122 10746
spec 10740 137 10747
= 9238 1
+ 9872 1472
+ 10642 4299
= 10751 1
* 374 25
* 522 145
= 10754 1
= 10754 4301
refl 10753
law 10757
subst 10756 25 5 1836 10758
subst 10755 1470 1572 1836 10759
= 1 10754
* 522 123
+ 10642 4301
= 10762 10763
* 529 8
+ 4312 4314
= 10765 10766
all 10767
spec 74 374 1836
spec 10768 17 10769
spec 10764 1 10770
subst 10761 10753 10750 10771 10758
subst 10752 10753 1572 10760 10772
= 9238 10737
= 1 10642
refl 9872
law 10776
subst 10775 9872 137 1836 10777
refl 9861
law 10779
subst 10774 137 9872 10778 10780
subst 10749 10750 1572 10773 10781
mp 10736 10748 10782
mp 10501 10735 10783
intro 10784
mp 10734 1836 10785
intro 10786
gen 10787
mp 117 1836 10788
intro 10789
dne 10790
mp 10504 1836 10791
intro 10792
mp 210 10730 10793
intro 10794
dne 10795
mp 10504 1836 10796
intro 10797
gen 10798
mp 10500 1836 10799
intro 10800
dne 10801
mp 10463 1836 10802
intro 10803
gen 10804
mp 251 1836 10805
intro 10806
dne 10807
intro 10808
intro 10809
gen 10810
gen 10811
gen 10812
mp 1452 10497 10813
intro 10814
spec 224 1 1836
spec 223 0 10816
mp 1437 10817 1836
mp 107 10818 2600
intro 10819
gen 10820
mp 1439 10815 10821
intro 10822
mp 734 1836 7190
intro 10824
dne 10825
intro 10826
gen 10827
gen 10828
gen 10829
mp 1433 10823 10830
intro 10831
+ 158 1
= 10833 17
imp 10834 89
all 10835
imp 10836 89
= 123 158
imp 10838 89
all 10839
imp 10840 89
= 138 156
imp 10842 89
all 10843
imp 10844 89
= 157 5
imp 10846 89
all 10847
imp 10848 89
imp 10849 645
imp 10845 10850
spec 2644 70 2645
spec 10851 5 10852
= 138 1503
imp 10854 89
all 10855
imp 10856 89
imp 239 10857
spec 269 17 1836
spec 10858 1 10859
spec 3369 1 3370
mp 107 10861 2600
subst 201 0 1 1836 3376
mp 201 1836 10863
intro 10864
mp 3367 10862 10865
mp 239 10860 10866
mp 10841 10853 10867
imp 9494 10849
spec 120 70 1836
spec 10869 5 10870
mp 1402 10871 1836
mp 10837 10868 10872
intro 10873
= 158 248
subst 10875 1 0 1836 9514
subst 9494 6471 0 6492 10876
subst 7135 70 0 10877 9515
mp 763 1836 10878
intro 10879
mp 202 10874 10880
mp 127 1836 10881
intro 10882
gen 10883
mp 1404 1836 10884
intro 10885
dne 10886
intro 10887
intro 10888
gen 10889
gen 10890
mp 1429 10832 10891
intro 10892
imp 389 89
spec 751 1 1836
spec 750 5 10895
mp 10894 10896 1836
+ 7645 374
s 10898
* 10899 700
s 10900
= 7 10901
imp 10902 89
all 10903
imp 10904 89
* 1 10901
+ 10906 5
= 998 10907
imp 10908 89
all 10909
imp 10910 89
imp 10911 89
imp 10905 10912
imp 10913 89
imp 7661 10914
imp 10914 7661
imp 10916 89
imp 10915 10917
imp 10918 89
all 10919
imp 1126 7728
imp 7728 1126
imp 10922 89
imp 10921 10923
imp 10924 89
all 10925
+ 4589 122
= 1217 1
+ 8216 122
+ 522 145
+ 10930 137
= 10931 1
refl 1406
law 10933
+ 4497 137
= 10931 10935
refl 10929
law 10937
subst 10936 25 5 1836 10938
subst 10932 1406 1406 10934 10939
+ 1 7482
= 1 10931
+ 6551 122
+ 6553 137
= 10944 1
+ 1 5330
+ 2718 137
+ 5 10947
= 10948 8
= 10947 1
+ 122 1853
= 10951 123
refl 5333
law 10953
subst 10952 1786 4477 4501 10954
spec 6571 122 6572
subst 10950 5333 7482 10955 10956
refl 10946
law 10958
subst 10949 5330 7482 10957 10959
spec 6580 122 6581
subst 10945 10946 10941 10960 10961
= 10931 4065
= 10930 1
= 10930 4497
refl 8216
law 10966
subst 10965 25 42 6228 10967
subst 10964 6536 6551 6593 10968
subst 10963 8216 6551 10969 10938
subst 10932 10943 10941 10962 10970
subst 10942 10929 10941 10971 10938
= 1217 4065
refl 10927
law 10974
subst 10973 4589 6551 6620 10975
subst 10928 10943 10941 10962 10976
subst 10928 10941 10929 10972 10977
subst 10928 10929 1406 10940 10978
+ 5765 522
s 10980
* 10981 998
s 10982
= 7 10983
imp 10984 89
all 10985
imp 10986 89
* 1 10983
+ 10988 5
= 1001 10989
imp 10990 89
all 10991
imp 10992 89
imp 10993 89
imp 10987 10994
imp 10995 89
imp 7728 10996
imp 10996 7728
imp 10998 89
imp 10997 10999
imp 11000 89
all 11001
refl 485
law 11003
subst 10965 25 5 1836 10967
subst 10964 485 485 11004 11005
= 1 10930
subst 11007 8216 6551 10969 10967
subst 6600 6551 8216 11008 6620
subst 6600 8216 485 11006 11009
+ 5482 374
s 11011
+ 11012 1
= 11013 522
imp 11014 89
all 11015
imp 11016 89
+ 5490 522
s 11018
* 11019 998
s 11020
= 7 11021
imp 11022 89
all 11023
imp 11024 89
* 1 11021
+ 11026 5
= 1001 11027
imp 11028 89
all 11029
imp 11030 89
imp 11031 89
imp 11025 11032
imp 11033 89
imp 5506 11034
imp 11034 5506
imp 11036 89
imp 11035 11037
imp 11038 89
all 11039
imp 11017 11040
spec 11041 1 1836
+ 1280 1
= 11043 374
imp 11044 89
all 11045
imp 11046 89
= 1219 1280
imp 11048 89
all 11049
imp 11050 89
+ 1242 1
= 11052 10899
imp 11053 89
all 11054
imp 11055 89
+ 10899 1
= 11057 5
imp 11058 89
all 11059
imp 11060 89
= 11052 5
imp 11062 89
all 11063
imp 11064 89
imp 11061 11065
imp 11056 11066
+ 10981 1
= 11068 17
imp 11069 89
all 11070
imp 11071 89
= 11068 5
imp 11073 89
all 11074
imp 11075 89
imp 118 11076
imp 11072 11077
all 11078
s 10927
spec 135 11080 1836
spec 11079 1407 11081
spec 11067 137 11082
= 11080 1407
= 1218 1
imp 11085 11065
spec 120 11080 1836
spec 11086 1407 11087
= 1218 203
refl 11080
law 11090
subst 11089 10927 1406 10979 11091
mp 11084 11088 11092
mp 11051 11083 11093
= 11057 522
imp 11095 89
all 11096
imp 11097 89
= 4497 5
imp 11099 89
all 11100
imp 11101 89
imp 11102 11061
imp 11098 11103
+ 1128 1
= 11105 17
imp 11106 89
all 11107
imp 11108 89
= 11105 5
imp 11110 89
all 11111
imp 11112 89
imp 118 11113
imp 11109 11114
all 11115
spec 135 1407 1836
spec 11116 137 11117
spec 11104 137 11118
mp 11047 11119 1836
= 137 137
= 374 1
imp 11122 11102
spec 120 137 1836
spec 11123 137 11124
refl 137
law 11126
mp 11121 11125 11127
mp 10672 11120 11128
mp 11047 11094 11129
mp 1223 11042 11130
subst 11002 4589 485 11010 11131
subst 10926 10927 1406 10979 11132
mp 10920 1836 11133
intro 11134
gen 11135
mp 117 10897 11136
intro 11137
dne 11138
mp 1301 1836 11139
intro 11140
imp 1278 89
= 25 1272
imp 11143 89
all 11144
imp 6200 89
= 8 1106
imp 11147 89
all 11148
imp 11149 89
imp 11146 11150
spec 751 42 1836
spec 11151 5 11152
mp 11142 11153 1836
spec 208 1 1836
= 1470 1
imp 11156 765
= 4299 1
imp 11158 765
all 11159
spec 768 137 1836
spec 11160 1 11161
spec 11157 122 11162
mp 1527 11163 1836
mp 369 11164 1836
mp 202 11155 11165
+ 998 374
s 11167
* 11168 1001
s 11169
= 7 11170
imp 11171 89
all 11172
imp 11173 89
* 1 11170
+ 11175 5
= 1008 11176
imp 11177 89
all 11178
imp 11179 89
imp 11180 89
imp 11174 11181
imp 11182 89
+ 11167 529
s 11184
* 11185 1001
s 11186
= 7 11187
imp 11188 89
all 11189
imp 11190 89
* 1 11187
+ 11192 5
= 1008 11193
imp 11194 89
all 11195
imp 11196 89
imp 11197 89
imp 11191 11198
imp 11199 89
imp 11183 11200
imp 11200 11183
imp 11202 89
imp 11201 11203
imp 11204 89
all 11205
* 374 203
= 11207 137
= 143 4477
+ 1043 374
+ 11210 1
= 11211 529
imp 11212 89
all 11213
imp 11214 89
+ 5772 529
s 11216
+ 11217 1
= 11218 700
imp 11219 89
all 11220
imp 11221 89
+ 5781 700
s 11223
* 11224 1008
s 11225
= 7 11226
imp 11227 89
all 11228
imp 11229 89
* 1 11226
+ 11231 5
= 2126 11232
imp 11233 89
all 11234
imp 11235 89
imp 11236 89
imp 11230 11237
imp 11238 89
imp 5797 11239
imp 11239 5797
imp 11241 89
imp 11240 11242
imp 11243 89
all 11244
imp 11222 11245
all 11246
+ 2110 522
s 11248
+ 11249 1
= 11250 700
imp 11251 89
all 11252
imp 11253 89
+ 2118 529
s 11255
* 11256 1008
s 11257
= 7 11258
imp 11259 89
all 11260
imp 11261 89
* 1 11258
+ 11263 5
= 2126 11264
imp 11265 89
all 11266
imp 11267 89
imp 11268 89
imp 11262 11269
imp 11270 89
imp 2135 11271
imp 11271 2135
imp 11273 89
imp 11272 11274
imp 11275 89
all 11276
imp 11254 11277
all 11278
+ 2241 529
s 11280
+ 11281 1
= 11282 998
imp 11283 89
all 11284
imp 11285 89
+ 2249 700
s 11287
* 11288 2126
s 11289
= 7 11290
imp 11291 89
all 11292
imp 11293 89
* 1 11290
+ 11295 5
= 2257 11296
imp 11297 89
all 11298
imp 11299 89
imp 11300 89
imp 11294 11301
imp 11302 89
imp 2266 11303
imp 11303 2266
imp 11305 89
imp 11304 11306
imp 11307 89
all 11308
imp 11286 11309
all 11310
+ 5901 700
s 11312
+ 11313 1
= 11314 998
imp 11315 89
all 11316
imp 11317 89
+ 5910 998
s 11319
* 11320 2126
s 11321
= 7 11322
imp 11323 89
all 11324
imp 11325 89
* 1 11322
+ 11327 5
= 2257 11328
imp 11329 89
all 11330
imp 11331 89
imp 11332 89
imp 11326 11333
imp 11334 89
imp 5926 11335
imp 11335 5926
imp 11337 89
imp 11336 11338
imp 11339 89
all 11340
imp 11318 11341
all 11342
+ 1052 522
+ 11344 1
= 11345 700
imp 11346 89
all 11347
imp 11348 89
= 4100 522
imp 11350 89
all 11351
imp 11352 89
= 1786 4484
* 522 203
= 11355 374
+ 1001 522
s 11357
* 11358 1008
s 11359
= 7 11360
imp 11361 89
all 11362
imp 11363 89
* 1 11360
+ 11365 5
= 2126 11366
imp 11367 89
all 11368
imp 11369 89
imp 11370 89
imp 11364 11371
imp 11372 89
+ 11357 700
s 11374
* 11375 1008
s 11376
= 7 11377
imp 11378 89
all 11379
imp 11380 89
* 1 11377
+ 11382 5
= 2126 11383
imp 11384 89
all 11385
imp 11386 89
imp 11387 89
imp 11381 11388
imp 11389 89
imp 11373 11390
imp 11390 11373
imp 11392 89
imp 11391 11393
imp 11394 89
all 11395
imp 11356 11396
imp 11354 11397
imp 11353 11398
imp 11349 11399
imp 11343 11400
imp 11311 11401
+ 3027 700
s 11403
+ 11404 1
= 11405 1001
imp 11406 89
all 11407
imp 11408 89
+ 3035 998
s 11410
* 11411 2257
s 11412
= 7 11413
imp 11414 89
all 11415
imp 11416 89
* 1 11413
+ 11418 5
= 2372 11419
imp 11420 89
all 11421
imp 11422 89
imp 11423 89
imp 11417 11424
imp 11425 89
imp 3051 11426
imp 11426 3051
imp 11428 89
imp 11427 11429
imp 11430 89
all 11431
imp 11409 11432
all 11433
+ 6031 998
s 11435
+ 11436 1
= 11437 1001
imp 11438 89
all 11439
imp 11440 89
+ 6040 1001
s 11442
* 11443 2257
s 11444
= 7 11445
imp 11446 89
all 11447
imp 11448 89
* 1 11445
+ 11450 5
= 2372 11451
imp 11452 89
all 11453
imp 11454 89
imp 11455 89
imp 11449 11456
imp 11457 89
imp 6056 11458
imp 11458 6056
imp 11460 89
imp 11459 11461
imp 11462 89
all 11463
imp 11441 11464
all 11465
+ 5780 529
+ 11467 1
= 11468 998
imp 11469 89
all 11470
imp 11471 89
= 6253 529
imp 11473 89
all 11474
imp 11475 89
= 1165 6154
* 529 203
= 11478 522
+ 1008 529
s 11480
* 11481 2126
s 11482
= 7 11483
imp 11484 89
all 11485
imp 11486 89
* 1 11483
+ 11488 5
= 2257 11489
imp 11490 89
all 11491
imp 11492 89
imp 11493 89
imp 11487 11494
imp 11495 89
+ 11480 998
s 11497
* 11498 2126
s 11499
= 7 11500
imp 11501 89
all 11502
imp 11503 89
* 1 11500
+ 11505 5
= 2257 11506
imp 11507 89
all 11508
imp 11509 89
imp 11510 89
imp 11504 11511
imp 11512 89
imp 11496 11513
imp 11513 11496
imp 11515 89
imp 11514 11516
imp 11517 89
all 11518
imp 11479 11519
imp 11477 11520
imp 11476 11521
imp 11472 11522
imp 11466 11523
imp 11434 11524
all 11525
+ 2126 5
+ 11527 998
s 11528
+ 11529 1
= 11530 1008
imp 11531 89
all 11532
imp 11533 89
+ 2257 17
s 11535
* 11536 2372
s 11537
= 7 11538
imp 11539 89
all 11540
imp 11541 89
* 1 11538
+ 11543 5
= 2462 11544
imp 11545 89
all 11546
imp 11547 89
imp 11548 89
imp 11542 11549
imp 11550 89
+ 11535 1001
s 11552
* 11553 2372
s 11554
= 7 11555
imp 11556 89
all 11557
imp 11558 89
* 1 11555
+ 11560 5
= 2462 11561
imp 11562 89
all 11563
imp 11564 89
imp 11565 89
imp 11559 11566
imp 11567 89
imp 11551 11568
imp 11568 11551
imp 11570 89
imp 11569 11571
imp 11572 89
all 11573
imp 11534 11574
all 11575
+ 6039 5
+ 11577 1001
s 11578
+ 11579 1
= 11580 1008
imp 11581 89
all 11582
imp 11583 89
+ 2257 1001
+ 11585 17
s 11586
* 11587 2372
s 11588
= 7 11589
imp 11590 89
all 11591
imp 11592 89
* 1 11589
+ 11594 5
= 2462 11595
imp 11596 89
all 11597
imp 11598 89
imp 11599 89
imp 11593 11600
imp 11601 89
+ 11586 1008
s 11603
* 11604 2372
s 11605
= 7 11606
imp 11607 89
all 11608
imp 11609 89
* 1 11606
+ 11611 5
= 2462 11612
imp 11613 89
all 11614
imp 11615 89
imp 11616 89
imp 11610 11617
imp 11618 89
imp 11602 11619
imp 11619 11602
imp 11621 89
imp 11620 11622
imp 11623 89
all 11624
imp 11584 11625
all 11626
+ 5909 700
+ 11628 1
= 11629 1001
imp 11630 89
all 11631
imp 11632 89
= 675 700
imp 11634 89
all 11635
imp 11636 89
+ 17 700
= 1860 11638
* 700 203
= 11640 529
s 3086
* 11642 2257
s 11643
= 7 11644
imp 11645 89
all 11646
imp 11647 89
* 1 11644
+ 11649 5
= 2372 11650
imp 11651 89
all 11652
imp 11653 89
imp 11654 89
imp 11648 11655
imp 11656 89
+ 3086 1001
s 11658
* 11659 2257
s 11660
= 7 11661
imp 11662 89
all 11663
imp 11664 89
* 1 11661
+ 11666 5
= 2372 11667
imp 11668 89
all 11669
imp 11670 89
imp 11671 89
imp 11665 11672
imp 11673 89
imp 11657 11674
imp 11674 11657
imp 11676 89
imp 11675 11677
imp 11678 89
all 11679
imp 11641 11680
imp 11639 11681
imp 11637 11682
imp 11633 11683
imp 11627 11684
imp 11576 11685
all 11686
all 11687
+ 2257 5
+ 11689 374
s 11690
+ 11691 1
= 11692 2126
imp 11693 89
all 11694
imp 11695 89
+ 2372 17
s 11697
* 11698 2462
s 11699
= 7 11700
imp 11701 89
all 11702
imp 11703 89
* 1 11700
+ 11705 5
= 3279 11706
imp 11707 89
all 11708
imp 11709 89
imp 11710 89
imp 11704 11711
imp 11712 89
+ 11697 522
s 11714
* 11715 2462
s 11716
= 7 11717
imp 11718 89
all 11719
imp 11720 89
* 1 11717
+ 11722 5
= 3279 11723
imp 11724 89
all 11725
imp 11726 89
imp 11727 89
imp 11721 11728
imp 11729 89
imp 11713 11730
imp 11730 11713
imp 11732 89
imp 11731 11733
imp 11734 89
all 11735
imp 11696 11736
all 11737
+ 2257 374
+ 11739 5
+ 11740 1008
s 11741
+ 11742 1
= 11743 2126
imp 11744 89
all 11745
imp 11746 89
+ 2372 522
+ 11748 17
s 11749
* 11750 2462
s 11751
= 7 11752
imp 11753 89
all 11754
imp 11755 89
* 1 11752
+ 11757 5
= 3279 11758
imp 11759 89
all 11760
imp 11761 89
imp 11762 89
imp 11756 11763
imp 11764 89
+ 11749 2126
s 11766
* 11767 2462
s 11768
= 7 11769
imp 11770 89
all 11771
imp 11772 89
* 1 11769
+ 11774 5
= 3279 11775
imp 11776 89
all 11777
imp 11778 89
imp 11779 89
imp 11773 11780
imp 11781 89
imp 11765 11782
imp 11782 11765
imp 11784 89
imp 11783 11785
imp 11786 89
all 11787
imp 11747 11788
all 11789
+ 3086 137
+ 11791 1
= 11792 1008
imp 11793 89
all 11794
imp 11795 89
+ 17 998
= 145 11797
* 998 203
= 11799 122
+ 2257 137
s 11801
* 11802 2372
s 11803
= 7 11804
imp 11805 89
all 11806
imp 11807 89
* 1 11804
+ 11809 5
= 2462 11810
imp 11811 89
all 11812
imp 11813 89
imp 11814 89
imp 11808 11815
imp 11816 89
+ 11801 1008
s 11818
* 11819 2372
s 11820
= 7 11821
imp 11822 89
all 11823
imp 11824 89
* 1 11821
+ 11826 5
= 2462 11827
imp 11828 89
all 11829
imp 11830 89
imp 11831 89
imp 11825 11832
imp 11833 89
imp 11817 11834
imp 11834 11817
imp 11836 89
imp 11835 11837
imp 11838 89
all 11839
imp 11800 11840
imp 11798 11841
imp 1105 11842
imp 11796 11843
imp 11790 11844
imp 11738 11845
all 11846
all 11847
all 11848
+ 2372 5
+ 11850 374
s 11851
+ 11852 1
= 11853 2257
imp 11854 89
all 11855
imp 11856 89
+ 2462 17
s 11858
* 11859 3279
s 11860
= 7 11861
imp 11862 89
all 11863
imp 11864 89
v n17
* 1 11861
+ 11867 5
= 11866 11868
imp 11869 89
all 11870
imp 11871 89
imp 11872 89
imp 11865 11873
imp 11874 89
+ 11858 522
s 11876
* 11877 3279
s 11878
= 7 11879
imp 11880 89
all 11881
imp 11882 89
* 1 11879
+ 11884 5
= 11866 11885
imp 11886 89
all 11887
imp 11888 89
imp 11889 89
imp 11883 11890
imp 11891 89
imp 11875 11892
imp 11892 11875
imp 11894 89
imp 11893 11895
imp 11896 89
all 11897
imp 11857 11898
all 11899
+ 2372 374
+ 11901 5
+ 11902 522
s 11903
+ 11904 1
= 11905 2257
imp 11906 89
all 11907
imp 11908 89
+ 2462 522
+ 11910 17
s 11911
* 11912 3279
s 11913
= 7 11914
imp 11915 89
all 11916
imp 11917 89
* 1 11914
+ 11919 5
= 11866 11920
imp 11921 89
all 11922
imp 11923 89
imp 11924 89
imp 11918 11925
imp 11926 89
+ 11911 529
s 11928
* 11929 3279
s 11930
= 7 11931
imp 11932 89
all 11933
imp 11934 89
* 1 11931
+ 11936 5
= 11866 11937
imp 11938 89
all 11939
imp 11940 89
imp 11941 89
imp 11935 11942
imp 11943 89
imp 11927 11944
imp 11944 11927
imp 11946 89
imp 11945 11947
imp 11948 89
all 11949
imp 11909 11950
all 11951
+ 11801 137
+ 11953 1
= 11954 2126
imp 11955 89
all 11956
imp 11957 89
+ 2372 137
s 11959
* 11960 2462
s 11961
= 7 11962
imp 11963 89
all 11964
imp 11965 89
* 1 11962
+ 11967 5
= 3279 11968
imp 11969 89
all 11970
imp 11971 89
imp 11972 89
imp 11966 11973
imp 11974 89
+ 11959 522
s 11976
* 11977 2462
s 11978
= 7 11979
imp 11980 89
all 11981
imp 11982 89
* 1 11979
+ 11984 5
= 3279 11985
imp 11986 89
all 11987
imp 11988 89
imp 11989 89
imp 11983 11990
imp 11991 89
imp 11975 11992
imp 11992 11975
imp 11994 89
imp 11993 11995
imp 11996 89
all 11997
imp 1109 11998
imp 1107 11999
imp 1105 12000
imp 11958 12001
imp 11952 12002
imp 11900 12003
all 12004
all 12005
all 12006
all 12007
+ 2462 5
+ 12009 374
s 12010
+ 12011 1
= 12012 529
imp 12013 89
all 12014
imp 12015 89
+ 3279 17
s 12017
* 12018 11866
s 12019
= 7 12020
imp 12021 89
all 12022
imp 12023 89
v n18
* 1 12020
+ 12026 5
= 12025 12027
imp 12028 89
all 12029
imp 12030 89
imp 12031 89
imp 12024 12032
imp 12033 89
+ 12017 522
s 12035
* 12036 11866
s 12037
= 7 12038
imp 12039 89
all 12040
imp 12041 89
* 1 12038
+ 12043 5
= 12025 12044
imp 12045 89
all 12046
imp 12047 89
imp 12048 89
imp 12042 12049
imp 12050 89
imp 12034 12051
imp 12051 12034
imp 12053 89
imp 12052 12054
imp 12055 89
all 12056
imp 12016 12057
all 12058
+ 2462 374
+ 12060 5
+ 12061 522
s 12062
+ 12063 1
= 12064 529
imp 12065 89
all 12066
imp 12067 89
+ 3279 522
+ 12069 17
s 12070
* 12071 11866
s 12072
= 7 12073
imp 12074 89
all 12075
imp 12076 89
* 1 12073
+ 12078 5
= 12025 12079
imp 12080 89
all 12081
imp 12082 89
imp 12083 89
imp 12077 12084
imp 12085 89
+ 12070 529
s 12087
* 12088 11866
s 12089
= 7 12090
imp 12091 89
all 12092
imp 12093 89
* 1 12090
+ 12095 5
= 12025 12096
imp 12097 89
all 12098
imp 12099 89
imp 12100 89
imp 12094 12101
imp 12102 89
imp 12086 12103
imp 12103 12086
imp 12105 89
imp 12104 12106
imp 12107 89
all 12108
imp 12068 12109
all 12110
+ 11959 137
+ 12112 1
= 12113 522
imp 12114 89
all 12115
imp 12116 89
+ 2462 137
s 12118
* 12119 3279
s 12120
= 7 12121
imp 12122 89
all 12123
imp 12124 89
* 1 12121
+ 12126 5
= 11866 12127
imp 12128 89
all 12129
imp 12130 89
imp 12131 89
imp 12125 12132
imp 12133 89
+ 12118 522
s 12135
* 12136 3279
s 12137
= 7 12138
imp 12139 89
all 12140
imp 12141 89
* 1 12138
+ 12143 5
= 11866 12144
imp 12145 89
all 12146
imp 12147 89
imp 12148 89
imp 12142 12149
imp 12150 89
imp 12134 12151
imp 12151 12134
imp 12153 89
imp 12152 12154
imp 12155 89
all 12156
imp 1109 12157
imp 1107 12158
imp 1105 12159
imp 12117 12160
imp 12111 12161
imp 12059 12162
all 12163
all 12164
all 12165
all 12166
all 12167
* 1000 12025
s 12169
= 7 12170
imp 12171 89
all 12172
imp 12173 89
v n19
* 1 12170
+ 12176 5
= 12175 12177
imp 12178 89
all 12179
imp 12180 89
imp 12181 89
imp 12174 12182
imp 12183 89
* 1019 12025
s 12185
= 7 12186
imp 12187 89
all 12188
imp 12189 89
* 1 12186
+ 12191 5
= 12175 12192
imp 12193 89
all 12194
imp 12195 89
imp 12196 89
imp 12190 12197
imp 12198 89
imp 12184 12199
imp 12199 12184
imp 12201 89
imp 12200 12202
imp 12203 89
all 12204
imp 997 12205
all 12206
* 1054 12025
s 12208
= 7 12209
imp 12210 89
all 12211
imp 12212 89
* 1 12209
+ 12214 5
= 12175 12215
imp 12216 89
all 12217
imp 12218 89
imp 12219 89
imp 12213 12220
imp 12221 89
* 1071 12025
s 12223
= 7 12224
imp 12225 89
all 12226
imp 12227 89
* 1 12224
+ 12229 5
= 12175 12230
imp 12231 89
all 12232
imp 12233 89
imp 12234 89
imp 12228 12235
imp 12236 89
imp 12222 12237
imp 12237 12222
imp 12239 89
imp 12238 12240
imp 12241 89
all 12242
imp 1051 12243
all 12244
* 1111 11866
s 12246
= 7 12247
imp 12248 89
all 12249
imp 12250 89
* 1 12247
+ 12252 5
= 12025 12253
imp 12254 89
all 12255
imp 12256 89
imp 12257 89
imp 12251 12258
imp 12259 89
* 1128 11866
s 12261
= 7 12262
imp 12263 89
all 12264
imp 12265 89
* 1 12262
+ 12267 5
= 12025 12268
imp 12269 89
all 12270
imp 12271 89
imp 12272 89
imp 12266 12273
imp 12274 89
imp 12260 12275
imp 12275 12260
imp 12277 89
imp 12276 12278
imp 12279 89
all 12280
imp 1109 12281
imp 1107 12282
imp 1105 12283
imp 1101 12284
imp 12245 12285
imp 12207 12286
all 12287
all 12288
all 12289
all 12290
all 12291
all 12292
v n20
= 12294 1010
imp 12295 89
all 12296
imp 12297 89
imp 12298 89
imp 1007 12299
imp 12300 89
= 12294 1027
imp 12302 89
all 12303
imp 12304 89
imp 12305 89
imp 1025 12306
imp 12307 89
imp 12301 12308
imp 12308 12301
imp 12310 89
imp 12309 12311
imp 12312 89
all 12313
imp 997 12314
all 12315
= 12294 1062
imp 12317 89
all 12318
imp 12319 89
imp 12320 89
imp 1060 12321
imp 12322 89
= 12294 1079
imp 12324 89
all 12325
imp 12326 89
imp 12327 89
imp 1077 12328
imp 12329 89
imp 12323 12330
imp 12330 12323
imp 12332 89
imp 12331 12333
imp 12334 89
all 12335
imp 1051 12336
all 12337
= 12175 1119
imp 12339 89
all 12340
imp 12341 89
imp 12342 89
imp 1117 12343
imp 12344 89
= 12175 1136
imp 12346 89
all 12347
imp 12348 89
imp 12349 89
imp 1134 12350
imp 12351 89
imp 12345 12352
imp 12352 12345
imp 12354 89
imp 12353 12355
imp 12356 89
all 12357
imp 1109 12358
imp 1107 12359
imp 1105 12360
imp 1101 12361
imp 12338 12362
imp 12316 12363
all 12364
all 12365
all 12366
all 12367
all 12368
all 12369
all 12370
spec 1163 998 1836
spec 12371 700 12372
spec 12293 529 12373
spec 12168 522 12374
spec 12008 374 12375
spec 11849 137 12376
spec 11688 122 12377
spec 11526 17 12378
spec 11402 1 12379
mp 11279 12380 1836
mp 11247 12381 1836
mp 11215 12382 1836
mp 6702 12383 1836
mp 11209 12384 1836
* 522 6
= 12386 1
= 12386 4301
subst 7222 5 203 1836 7224
refl 11207
law 12390
subst 12388 203 5 12389 12391
subst 12387 1470 137 1836 12392
mp 11208 12385 12393
mp 11206 1836 12394
intro 12395
gen 12396
mp 206 11166 12397
intro 12398
dne 12399
mp 1149 1836 12400
intro 12401
gen 12402
mp 1529 1836 12403
intro 12404
dne 12405
mp 10920 1836 12406
intro 12407
gen 12408
mp 11145 11154 12409
intro 12410
dne 12411
mp 1301 1836 12412
intro 12413
all 11041
= 4009 122
imp 12416 89
all 12417
imp 12418 89
imp 12419 1822
imp 433 12420
imp 8660 12421
imp 12415 12422
imp 1941 12423
+ 2103 5
+ 12425 522
s 12426
+ 12427 1
= 12428 529
imp 12429 89
all 12430
imp 12431 89
+ 998 137
+ 12433 17
s 12434
* 12435 1001
s 12436
= 7 12437
imp 12438 89
all 12439
imp 12440 89
* 1 12437
+ 12442 5
= 1008 12443
imp 12444 89
all 12445
imp 12446 89
imp 12447 89
imp 12441 12448
imp 12449 89
+ 12434 529
s 12451
* 12452 1001
s 12453
= 7 12454
imp 12455 89
all 12456
imp 12457 89
* 1 12454
+ 12459 5
= 1008 12460
imp 12461 89
all 12462
imp 12463 89
imp 12464 89
imp 12458 12465
imp 12466 89
imp 12450 12467
imp 12467 12450
imp 12469 89
imp 12468 12470
imp 12471 89
all 12472
imp 12432 12473
all 12474
+ 1173 17
+ 12476 1
= 12477 522
imp 12478 89
all 12479
imp 12480 89
s 7909
+ 12482 1
= 12483 17
imp 12484 89
all 12485
imp 12486 89
imp 12487 1907
imp 389 12488
imp 12481 12489
imp 12475 12490
imp 2062 12491
all 12492
+ 2883 137
s 12494
+ 12495 1
= 12496 700
imp 12497 89
all 12498
imp 12499 89
+ 2892 374
s 12501
* 12502 1008
s 12503
= 7 12504
imp 12505 89
all 12506
imp 12507 89
* 1 12504
+ 12509 5
= 2126 12510
imp 12511 89
all 12512
imp 12513 89
imp 12514 89
imp 12508 12515
imp 12516 89
imp 2908 12517
imp 12517 2908
imp 12519 89
imp 12518 12520
imp 12521 89
all 12522
imp 12500 12523
all 12524
+ 1868 17
+ 12526 1
= 12527 529
imp 12528 89
all 12529
imp 12530 89
imp 1278 2060
imp 389 12532
imp 12531 12533
imp 12525 12534
imp 2192 12535
all 12536
all 12537
+ 2955 137
s 12539
+ 12540 1
= 12541 374
imp 12542 89
all 12543
imp 12544 89
+ 2964 374
s 12546
* 12547 2126
s 12548
= 7 12549
imp 12550 89
all 12551
imp 12552 89
* 1 12549
+ 12554 5
= 2257 12555
imp 12556 89
all 12557
imp 12558 89
imp 12559 89
imp 12553 12560
imp 12561 89
imp 2980 12562
imp 12562 2980
imp 12564 89
imp 12563 12565
imp 12566 89
all 12567
imp 12545 12568
all 12569
+ 999 17
+ 12571 1
= 12572 137
imp 12573 89
all 12574
imp 12575 89
imp 1278 2190
imp 389 12577
imp 12576 12578
imp 12570 12579
imp 2323 12580
all 12581
all 12582
all 12583
* 1225 2257
s 12585
= 7 12586
imp 12587 89
all 12588
imp 12589 89
* 1 12586
+ 12591 5
= 2372 12592
imp 12593 89
all 12594
imp 12595 89
imp 12596 89
imp 12590 12597
imp 12598 89
* 1242 2257
s 12600
= 7 12601
imp 12602 89
all 12603
imp 12604 89
* 1 12601
+ 12606 5
= 2372 12607
imp 12608 89
all 12609
imp 12610 89
imp 12611 89
imp 12605 12612
imp 12613 89
imp 12599 12614
imp 12614 12599
imp 12616 89
imp 12615 12617
imp 12618 89
all 12619
imp 1223 12620
all 12621
imp 1278 8556
imp 389 12623
imp 1271 12624
imp 12622 12625
imp 2427 12626
all 12627
all 12628
all 12629
all 12630
= 2462 1233
imp 12632 89
all 12633
imp 12634 89
imp 12635 89
imp 1231 12636
imp 12637 89
= 2462 1250
imp 12639 89
all 12640
imp 12641 89
imp 12642 89
imp 1248 12643
imp 12644 89
imp 12638 12645
imp 12645 12638
imp 12647 89
imp 12646 12648
imp 12649 89
all 12650
imp 1223 12651
all 12652
imp 1278 8623
imp 389 12654
imp 1271 12655
imp 12653 12656
imp 2499 12657
all 12658
all 12659
all 12660
all 12661
all 12662
spec 1312 522 1836
spec 12663 374 12664
spec 12631 137 12665
spec 12584 122 12666
spec 12538 17 12667
spec 12493 5 12668
spec 12424 1 12669
mp 1214 12670 1836
mp 1265 12671 1836
mp 1271 12672 1836
mp 389 12673 1836
mp 1278 12674 1836
mp 1301 1836 12675
intro 12676
mp 11142 12414 12677
intro 12678
dne 12679
mp 1301 1836 12680
intro 12681
mp 10894 11141 12682
intro 12683
dne 12684
intro 12685
gen 12686
intro 12687
intro 12688
intro 12689
intro 12690
intro 12691
gen 12692
gen 12693
gen 12694
gen 12695
gen 12696
gen 12697
mp 1425 10893 12698
intro 12699
imp 1370 1295
imp 1295 1370
imp 12702 89
imp 12701 12703
imp 12704 89
all 12705
imp 7662 89
imp 7663 12707
imp 12708 89
all 12709
imp 7316 7673
imp 12710 12711
+ 138 17
imp 1126 7707
imp 7707 1126
imp 12715 89
imp 12714 12716
imp 12717 89
all 12718
imp 7734 10926
imp 12719 12720
all 12721
spec 7810 138 7856
spec 12722 5314 12723
spec 12712 12713 12724
= 1316 1266
imp 12726 89
all 12727
imp 12728 89
= 7953 8649
imp 12730 89
all 12731
imp 12732 89
imp 8847 7961
imp 12733 12734
spec 7975 1396 7977
spec 12735 122 12736
s 7376
+ 12738 1
= 12739 1266
imp 12740 89
all 12741
imp 12742 89
= 1316 12738
imp 12744 89
all 12745
imp 12746 89
+ 17 1215
s 12748
= 7953 12749
imp 12750 89
all 12751
imp 12752 89
+ 12749 1
= 12754 5
imp 12755 89
all 12756
imp 12757 89
imp 12758 7961
imp 12753 12759
s 7375
spec 7975 12761 7977
spec 12760 1396 12762
= 7976 12761
= 1315 1
imp 12765 7961
spec 120 7976 1836
spec 12766 12761 12767
+ 51 7325
= 1 12738
= 12738 1
+ 7325 51
+ 7327 51
= 12773 1
+ 51 2685
+ 1 12775
spec 7490 2685 7492
+ 2685 51
+ 1 12778
+ 2690 51
+ 5 12780
= 12781 8
= 12780 1
+ 5 7513
spec 7504 137 7505
+ 5 6289
+ 17 7521
= 12787 25
refl 12786
law 12789
subst 12788 6289 7513 7524 12790
spec 5340 51 5345
subst 12783 12786 12784 12791 12792
subst 12783 12784 12775 12785 12793
refl 12779
law 12795
subst 12782 12778 12775 12794 12796
spec 7338 51 7339
subst 12774 12779 12776 12797 12798
subst 12774 12776 12769 12777 12799
s 7325
= 1 12773
s 8100
+ 7327 0
s 12804
= 12805 203
refl 12803
law 12807
subst 12806 8100 7325 8102 12808
addS 7325 0
law 12810
subst 12774 12803 12801 12809 12811
refl 12772
law 12813
subst 12802 12772 12801 12812 12814
= 12738 203
refl 12761
law 12817
subst 12816 7375 7325 7380 12818
subst 12771 12801 12772 12815 12819
subst 12771 12772 12769 12800 12820
subst 12770 12761 12769 12821 12818
= 1315 203
refl 7976
law 12824
subst 12823 7906 7325 7921 12825
subst 12765 12801 12772 12815 12826
subst 12765 12772 12769 12800 12827
subst 12765 12769 12761 12822 12828
mp 12764 12768 12829
mp 12747 12763 12830
+ 6562 1
= 12832 1266
imp 12833 89
all 12834
imp 12835 89
= 12739 6562
imp 12837 89
all 12838
imp 12839 89
= 12754 6563
imp 12841 89
all 12842
imp 12843 89
+ 6563 1
= 12845 5
imp 12846 89
all 12847
imp 12848 89
imp 12849 12758
imp 12844 12850
+ 122 1095
s 12852
+ 12853 1
= 12854 17
imp 12855 89
all 12856
imp 12857 89
= 12854 5
imp 12859 89
all 12860
imp 12861 89
imp 118 12862
imp 12858 12863
all 12864
spec 135 12761 1836
spec 12865 8755 12866
spec 12851 1396 12867
= 12754 145
imp 12869 89
all 12870
imp 12871 89
imp 4602 12872
imp 756 12873
s 1567
+ 12875 1
= 12876 882
imp 12877 89
all 12878
imp 12879 89
imp 118 12880
imp 1105 12881
all 12882
spec 850 1 1836
spec 849 5 12884
spec 12883 882 12885
spec 12874 882 12886
mp 389 12887 1836
spec 102 882 1836
mp 4593 12888 12889
mp 12840 12868 12890
= 8755 1396
= 6562 1
imp 12893 12849
spec 120 8755 1836
spec 12894 1396 12895
= 1 1266
subst 12897 1396 8748 8766 8764
subst 12893 8748 1396 12898 8759
mp 12892 12896 12899
mp 12836 12891 12900
mp 12743 12831 12901
mp 12729 12737 12902
mp 1271 12903 1836
mp 1320 7948 12904
subst 7945 138 138 7947 12905
subst 7673 7906 5314 7922 12906
mp 7863 12725 12907
imp 1387 1295
imp 1295 1387
imp 12910 89
imp 12909 12911
imp 12912 89
all 12913
* 7592 700
s 12915
= 7 12916
imp 12917 89
all 12918
imp 12919 89
* 1 12916
+ 12921 5
= 998 12922
imp 12923 89
all 12924
imp 12925 89
imp 12926 89
imp 12920 12927
imp 12928 89
imp 7295 12929
imp 12929 7295
imp 12931 89
imp 12930 12932
imp 12933 89
all 12934
imp 12929 7310
imp 7310 12929
imp 12937 89
imp 12936 12938
imp 12939 89
all 12940
imp 12941 7316
imp 12935 12942
spec 7743 7318 7857
spec 12943 12713 12944
spec 1264 1 1836
+ 374 1272
+ 12947 17
s 12948
+ 12949 1
= 12950 137
imp 12951 89
all 12952
imp 12953 89
= 1349 12949
imp 12955 89
all 12956
imp 12957 89
+ 522 1106
+ 12959 122
s 12960
= 7445 12961
imp 12962 89
all 12963
imp 12964 89
+ 12961 1
= 12966 5
imp 12967 89
all 12968
imp 12969 89
imp 12970 7449
imp 12965 12971
+ 137 42
+ 12973 5
s 12974
spec 7604 12975 7605
spec 12972 122 12976
= 7468 12975
imp 7480 7449
spec 120 7468 1836
spec 12979 12975 12980
= 1 12949
= 12949 1
= 12949 203
= 12948 1
+ 1 1106
+ 12986 5
+ 5 4477
+ 12988 17
= 12989 1
+ 1 5293
+ 5 5294
= 12992 8
refl 12991
law 12994
subst 12993 5293 5290 5321 12995
+ 12988 1
+ 5 4553
= 12997 12998
spec 22 1106 4522
spec 12999 5 13000
subst 12990 12991 7322 12996 13001
= 12948 42
= 12947 1
+ 1 143
+ 5 1786
= 13006 8
refl 13005
law 13008
subst 13007 143 1106 5323 13009
spec 4562 17 7383
subst 13004 13005 12986 13010 13011
refl 12974
law 13013
subst 13003 12973 12986 13012 13014
subst 12985 12987 7322 13002 13015
refl 12975
law 13017
subst 12984 12974 7322 13016 13018
subst 12983 7551 7481 7568 13019
subst 12983 7481 7478 7550 13020
subst 12982 12975 7478 13021 13018
subst 7480 7478 12975 13022 7574
mp 12978 12981 13023
mp 12958 12977 13024
= 12966 374
imp 13026 89
all 13027
imp 13028 89
imp 2641 12970
imp 13029 13030
+ 529 4477
+ 13032 137
s 13033
+ 13034 1
= 13035 17
imp 13036 89
all 13037
imp 13038 89
= 13035 5
imp 13040 89
all 13041
imp 13042 89
imp 118 13043
imp 13039 13044
all 13045
spec 135 12975 1836
spec 13046 122 13047
spec 13031 122 13048
= 12950 1266
imp 13050 89
all 13051
imp 13052 89
= 12966 8649
imp 13054 89
all 13055
imp 13056 89
imp 8847 12970
imp 13057 13058
spec 13046 1396 13047
spec 13059 122 13060
+ 1272 890
s 13062
+ 13063 1
= 13064 1266
imp 13065 89
all 13066
imp 13067 89
= 12950 13063
imp 13069 89
all 13070
imp 13071 89
+ 1106 1215
s 13073
= 12966 13074
imp 13075 89
all 13076
imp 13077 89
+ 13074 1
= 13079 5
imp 13080 89
all 13081
imp 13082 89
imp 13083 12970
imp 13078 13084
+ 42 882
s 13086
spec 13046 13087 13047
spec 13085 1396 13088
= 12975 13087
imp 12983 12970
spec 120 12975 1836
spec 13091 13087 13092
= 1 13063
= 13063 1
= 13063 203
= 13062 1
+ 42 2685
+ 1272 2690
= 13099 1
+ 1 5296
+ 5 9073
= 13102 8
refl 13101
law 13104
subst 13103 5296 5290 5303 13105
= 6489 6604
spec 22 17 4522
spec 13107 2685 13108
subst 13100 13101 7322 13106 13109
= 13062 6489
refl 13086
law 13112
subst 13111 882 2685 5309 13113
subst 13097 13098 7322 13110 13114
refl 13087
law 13116
subst 13096 13086 7322 13115 13117
subst 13095 7551 7481 7568 13118
subst 13095 7481 7478 7550 13119
subst 13094 13087 7478 13120 13117
subst 12983 7478 13087 13121 13021
mp 13090 13093 13122
mp 13072 13089 13123
= 13064 6562
imp 13125 89
all 13126
imp 13127 89
= 13079 6563
imp 13129 89
all 13130
imp 13131 89
imp 12849 13083
imp 13132 13133
+ 4477 1095
s 13135
+ 13136 1
= 13137 17
imp 13138 89
all 13139
imp 13140 89
= 13137 5
imp 13142 89
all 13143
imp 13144 89
imp 118 13145
imp 13141 13146
all 13147
spec 135 13087 1836
spec 13148 8755 13149
spec 13134 1396 13150
= 6192 122
imp 13152 89
all 13153
imp 13154 89
= 13079 145
imp 13156 89
all 13157
imp 13158 89
imp 4602 13159
imp 13155 13160
= 6204 137
imp 13162 89
all 13163
imp 13164 89
s 5294
+ 13166 1
= 13167 882
imp 13168 89
all 13169
imp 13170 89
imp 118 13171
imp 13165 13172
all 13173
s 4484
+ 13175 1
= 13176 122
imp 13177 89
all 13178
imp 13179 89
+ 4484 17
s 13181
+ 13182 1
= 13183 145
imp 13184 89
all 13185
imp 13186 89
imp 118 13187
imp 13180 13188
all 13189
all 13190
spec 850 42 1836
spec 13191 5 13192
spec 13174 882 13193
spec 13161 882 13194
mp 1278 13195 1836
mp 4593 13196 12889
mp 13128 13151 13197
mp 12836 13198 12900
mp 13068 13124 13199
mp 13053 13061 13200
mp 1271 13201 1836
mp 12954 13049 13202
mp 6352 13203 7616
mp 12954 13025 13204
mp 1353 12946 13205
mp 1393 12945 13206
imp 12909 89
imp 12910 13208
imp 13209 89
all 13210
imp 10914 7310
imp 7310 10914
imp 13213 89
imp 13212 13214
imp 13215 89
all 13216
imp 13212 89
imp 13213 13218
imp 13219 89
all 13220
imp 13217 13221
spec 7874 12713 7903
spec 13222 7318 13223
subst 12985 7322 7318 7369 13016
* 13034 700
s 13226
= 7 13227
imp 13228 89
all 13229
imp 13230 89
* 1 13227
+ 13232 5
= 998 13233
imp 13234 89
all 13235
imp 13236 89
imp 13237 89
imp 13231 13238
imp 13239 89
imp 7310 13240
imp 13240 7310
imp 13242 89
imp 13241 13243
imp 13244 89
all 13245
= 1 1406
= 1406 1
+ 4065 17
+ 7909 122
= 13250 1
spec 7913 17 7914
subst 13251 13005 12986 13010 13252
= 1406 2683
refl 12713
law 13255
subst 13254 138 4065 7353 13256
subst 13248 13249 12986 13253 13257
subst 13247 12713 12986 13258 13256
subst 13004 12986 12713 13259 13012
spec 1213 42 1836
mp 12954 13261 13202
subst 13246 12973 12713 13260 13262
subst 13217 12974 7318 13225 13263
mp 13211 13224 13264
mp 12914 13207 13265
mp 12706 12908 13266
intro 13267
intro 13268
intro 13269
intro 13270
intro 13271
gen 13272
gen 13273
gen 13274
gen 13275
gen 13276
gen 13277
gen 13278
mp 1313 12700 13279
intro 13280
+ 1110 374
s 13282
* 13283 998
s 13284
= 7 13285
imp 13286 89
all 13287
imp 13288 89
* 1 13285
+ 13290 5
= 1001 13291
imp 13292 89
all 13293
imp 13294 89
imp 13295 89
imp 13289 13296
imp 13297 89
imp 13298 1143
imp 1143 13298
imp 13300 89
imp 13299 13301
imp 13302 89
all 13303
imp 1126 13298
imp 13298 1126
imp 13306 89
imp 13305 13307
imp 13308 89
all 13309
+ 11167 522
s 13311
* 13312 1001
s 13313
= 7 13314
imp 13315 89
all 13316
imp 13317 89
* 1 13314
+ 13319 5
= 1008 13320
imp 13321 89
all 13322
imp 13323 89
imp 13324 89
imp 13318 13325
imp 13326 89
imp 11183 13327
imp 13327 11183
imp 13329 89
imp 13328 13330
imp 13331 89
all 13332
imp 13327 7794
imp 7794 13327
imp 13335 89
imp 13334 13336
imp 13337 89
all 13338
imp 11183 7794
imp 7794 11183
imp 13341 89
imp 13340 13342
imp 13343 89
all 13344
imp 13339 13345
imp 13333 13346
* 293 1008
s 13348
= 7 13349
imp 13350 89
all 13351
imp 13352 89
* 1 13349
+ 13354 5
= 2126 13355
imp 13356 89
all 13357
imp 13358 89
imp 13359 89
imp 13353 13360
imp 13361 89
imp 11373 13362
imp 13362 11373
imp 13364 89
imp 13363 13365
imp 13366 89
all 13367
* 178 1008
s 13369
= 7 13370
imp 13371 89
all 13372
imp 13373 89
* 1 13370
+ 13375 5
= 2126 13376
imp 13377 89
all 13378
imp 13379 89
imp 13380 89
imp 13374 13381
imp 13382 89
imp 13362 13383
imp 13383 13362
imp 13385 89
imp 13384 13386
imp 13387 89
all 13388
imp 11373 13383
imp 13383 11373
imp 13391 89
imp 13390 13392
imp 13393 89
all 13394
imp 13389 13395
imp 13368 13396
all 13397
* 571 2126
s 13399
= 7 13400
imp 13401 89
all 13402
imp 13403 89
* 1 13400
+ 13405 5
= 2257 13406
imp 13407 89
all 13408
imp 13409 89
imp 13410 89
imp 13404 13411
imp 13412 89
* 293 2126
s 13414
= 7 13415
imp 13416 89
all 13417
imp 13418 89
* 1 13415
+ 13420 5
= 2257 13421
imp 13422 89
all 13423
imp 13424 89
imp 13425 89
imp 13419 13426
imp 13427 89
imp 13413 13428
imp 13428 13413
imp 13430 89
imp 13429 13431
imp 13432 89
all 13433
* 178 2126
s 13435
= 7 13436
imp 13437 89
all 13438
imp 13439 89
* 1 13436
+ 13441 5
= 2257 13442
imp 13443 89
all 13444
imp 13445 89
imp 13446 89
imp 13440 13447
imp 13448 89
imp 13428 13449
imp 13449 13428
imp 13451 89
imp 13450 13452
imp 13453 89
all 13454
imp 13413 13449
imp 13449 13413
imp 13457 89
imp 13456 13458
imp 13459 89
all 13460
imp 13455 13461
imp 13434 13462
all 13463
all 13464
= 2372 777
imp 13466 89
all 13467
imp 13468 89
imp 13469 89
imp 775 13470
imp 13471 89
= 2372 790
imp 13473 89
all 13474
imp 13475 89
imp 13476 89
imp 788 13477
imp 13478 89
imp 13472 13479
imp 13479 13472
imp 13481 89
imp 13480 13482
imp 13483 89
all 13484
= 2372 809
imp 13486 89
all 13487
imp 13488 89
imp 13489 89
imp 807 13490
imp 13491 89
imp 13479 13492
imp 13492 13479
imp 13494 89
imp 13493 13495
imp 13496 89
all 13497
imp 13472 13492
imp 13492 13472
imp 13500 89
imp 13499 13501
imp 13502 89
all 13503
imp 13498 13504
imp 13485 13505
all 13506
all 13507
all 13508
spec 834 700 1836
spec 13509 529 13510
spec 13465 940 13511
spec 13398 1321 13512
spec 13347 1279 13513
= 7964 522
imp 13515 89
all 13516
imp 13517 89
spec 1041 17 1836
= 7964 1096
imp 13520 89
all 13521
imp 13522 89
+ 13283 1
= 13524 11210
imp 13525 89
all 13526
imp 13527 89
= 11211 5
imp 13529 89
all 13530
imp 13531 89
= 13524 5
imp 13533 89
all 13534
imp 13535 89
imp 13532 13536
imp 13528 13537
+ 13312 1
= 13539 17
imp 13540 89
all 13541
imp 13542 89
= 13539 5
imp 13544 89
all 13545
imp 13546 89
imp 118 13547
imp 13543 13548
all 13549
spec 135 1322 1836
spec 13550 8649 13551
spec 13538 374 13552
= 12854 1096
imp 13554 89
all 13555
imp 13556 89
= 7964 12853
imp 13558 89
all 13559
imp 13560 89
+ 137 1043
s 13562
= 13524 13563
imp 13564 89
all 13565
imp 13566 89
+ 13563 1
= 13568 5
imp 13569 89
all 13570
imp 13571 89
imp 13572 13536
imp 13567 13573
spec 13550 12749 13551
spec 13574 8649 13575
= 1322 12749
= 7924 1
imp 13578 13536
spec 120 1322 1836
spec 13579 12749 13580
+ 17 2718
+ 51 13582
= 1 12853
= 12853 1
+ 13582 51
+ 122 3806
+ 13587 51
= 13588 1
+ 51 2718
+ 17 13590
spec 7517 2718 7518
+ 2718 51
+ 17 13593
+ 3806 51
+ 122 13595
= 13596 123
= 13595 1
+ 51 522
+ 122 13599
+ 137 226
+ 51 138
= 13601 13602
spec 4563 51 4564
spec 13603 522 13604
+ 522 51
+ 122 13606
+ 529 51
+ 137 13608
= 13609 138
spec 10229 51 10230
refl 13607
law 13612
subst 13610 13606 13599 13611 13613
+ 3806 1
+ 137 4538
= 13615 13616
spec 4511 522 4512
spec 13617 51 13618
subst 13598 13607 13600 13614 13619
subst 13598 13600 13590 13605 13620
refl 13594
law 13622
subst 13597 13593 13590 13621 13623
+ 13587 1
+ 122 13615
= 13625 13626
spec 5316 2718 5317
spec 13627 51 13628
subst 13589 13594 13591 13624 13629
subst 13589 13591 13583 13592 13630
s 13582
= 1 13588
+ 13582 0
s 13634
+ 13587 0
s 13636
= 13637 203
add0 13582
law 13639
refl 13635
law 13641
subst 13638 13634 13582 13640 13642
addS 13582 0
law 13644
subst 13589 13635 13632 13643 13645
refl 13586
law 13647
subst 13633 13586 13632 13646 13648
= 12853 203
= 12852 123
spec 10229 122 10230
refl 12748
law 13653
subst 13651 1215 2718 13652 13654
refl 12749
law 13656
subst 13650 12748 13582 13655 13657
subst 13585 13632 13586 13649 13658
subst 13585 13586 13583 13631 13659
subst 13584 12749 13583 13660 13657
= 7924 203
= 7923 1
+ 17 522
+ 13664 122
+ 122 529
+ 13666 137
= 13667 1
+ 13666 1
+ 122 4538
= 13669 13670
spec 5316 522 5317
spec 13671 122 13672
subst 13668 12748 13582 13655 13673
= 7923 4065
spec 10229 17 10230
refl 1321
law 13677
subst 13675 940 13664 13676 13678
subst 13663 13665 13582 13674 13679
refl 1322
law 13681
subst 13662 1321 13582 13680 13682
subst 13578 13632 13586 13649 13683
subst 13578 13586 13583 13631 13684
subst 13578 13583 12749 13661 13685
mp 13577 13581 13686
mp 13561 13576 13687
+ 137 1095
+ 13689 1
= 13690 1096
imp 13691 89
all 13692
imp 13693 89
= 12854 13689
imp 13695 89
all 13696
imp 13697 89
+ 374 1043
= 13568 13699
imp 13700 89
all 13701
imp 13702 89
+ 13699 1
= 13704 5
imp 13705 89
all 13706
imp 13707 89
imp 13708 13572
imp 13703 13709
+ 374 1052
s 13711
+ 13712 1
= 13713 17
imp 13714 89
all 13715
imp 13716 89
= 13713 5
imp 13718 89
all 13719
imp 13720 89
imp 118 13721
imp 13717 13722
all 13723
spec 135 12749 1836
spec 13724 6563 13725
spec 13710 8649 13726
+ 1095 1
= 13728 1095
imp 13729 89
all 13730
imp 13731 89
+ 1043 1
= 13733 5
imp 13734 89
all 13735
imp 13736 89
= 13568 485
imp 13738 89
all 13739
imp 13740 89
imp 13737 13741
imp 6702 13742
+ 891 1
= 13744 1165
imp 13745 89
all 13746
imp 13747 89
imp 118 13748
imp 11353 13749
all 13750
= 6253 122
imp 13752 89
all 13753
imp 13754 89
+ 941 1
= 13756 145
imp 13757 89
all 13758
imp 13759 89
imp 118 13760
imp 13755 13761
all 13762
all 13763
spec 850 17 1836
spec 13764 122 13765
spec 13751 1215 13766
spec 13743 1215 13767
mp 1105 13768 1836
spec 102 1215 1836
mp 13732 13769 13770
mp 13698 13727 13771
= 6563 8649
= 13689 1
imp 13774 13708
spec 120 6563 1836
spec 13775 8649 13776
+ 122 2718
= 1 1096
= 1096 1
+ 3806 137
= 13781 1
= 13689 138
refl 6563
law 13784
subst 13783 1215 2718 13652 13785
spec 13617 122 13618
subst 13782 6563 13778 13786 13787
= 1096 4065
refl 8649
law 13790
subst 13789 1215 2718 13652 13791
subst 13780 6558 13778 13788 13792
subst 13779 8649 13778 13793 13791
subst 13774 13778 8649 13794 13786
mp 13773 13777 13795
mp 13694 13772 13796
mp 13557 13688 13797
mp 13523 13553 13798
mp 1101 13799 1836
mp 13518 13519 13800
mp 13310 13514 13801
imp 13299 89
imp 13300 13803
imp 13804 89
all 13805
imp 11200 7794
imp 7794 11200
imp 13808 89
imp 13807 13809
imp 13810 89
all 13811
imp 13807 89
imp 13808 13813
imp 13814 89
all 13815
imp 13812 13816
imp 13384 89
imp 13385 13818
imp 13819 89
all 13820
imp 13389 13821
all 13822
= 2257 627
imp 13824 89
all 13825
imp 13826 89
imp 13827 89
imp 626 13828
imp 13829 89
= 2257 653
imp 13831 89
all 13832
imp 13833 89
imp 13834 89
imp 651 13835
imp 13836 89
imp 13830 13837
imp 13837 13830
imp 13839 89
imp 13838 13840
imp 13841 89
all 13842
imp 13838 89
imp 13839 13844
imp 13845 89
all 13846
imp 13843 13847
all 13848
all 13849
spec 872 700 1836
spec 13850 529 13851
spec 13823 1279 13852
spec 13817 1321 13853
+ 1216 10425
* 5 374
+ 1224 13856
= 13857 1
+ 10930 10425
+ 529 143
+ 13860 13856
= 13861 1
+ 12959 10425
+ 13032 13856
= 13864 1
+ 940 1108
* 374 6
+ 7645 13867
= 13868 1
+ 7645 1
= 13868 13870
refl 13866
law 13872
subst 13871 1108 122 1836 13873
subst 13869 1321 1321 13678 13874
+ 17 4484
+ 10425 13876
= 1 13868
+ 10425 137
+ 13664 13879
+ 13856 374
+ 13666 13881
= 13882 1
+ 10425 4484
+ 17 13884
+ 13856 1
+ 122 13886
+ 13856 123
= 13887 13888
spec 5300 10425 5301
spec 13889 4484 13890
+ 522 13879
+ 17 13892
+ 529 13881
+ 122 13894
= 13895 123
= 13894 1
+ 10425 1853
+ 13856 1992
= 13899 13886
spec 10229 137 10230
refl 13898
law 13902
subst 13900 1853 4484 13901 13903
+ 529 13886
+ 13856 4538
= 13905 13906
spec 10285 10425 10286
spec 13907 137 13908
subst 13897 13898 13884 13904 13909
refl 13893
law 13911
subst 13896 13892 13884 13910 13912
spec 13671 13879 13672
subst 13883 13893 13885 13913 13914
subst 13883 13885 13877 13891 13915
+ 13664 1108
+ 13666 13867
= 13918 13669
= 13867 1
* 137 226
+ 51 5
* 374 13922
= 13923 1
+ 137 10425
spec 5307 10425 5308
+ 4406 1505
* 374 51
+ 13928 1470
= 13929 1
+ 137 1505
+ 374 1470
= 13932 2633
* 1 374
= 1472 13934
spec 66 137 1836
spec 13935 1 13936
refl 13931
law 13938
subst 13933 1505 10425 13937 13939
+ 1 1470
= 13929 13941
spec 53 137 1836
refl 13927
law 13944
subst 13942 4406 137 13943 13945
subst 13930 13931 13925 13940 13946
* 374 226
+ 13928 1472
= 13948 13949
* 522 8
+ 4299 4301
= 13951 13952
all 13953
spec 74 137 1836
spec 13954 51 13955
spec 13950 1 13956
subst 13924 13927 13925 13947 13957
subst 13924 13925 13879 13926 13958
= 13867 1472
= 6 1
+ 1 51
spec 15 1 1836
spec 14 51 13963
+ 5 51
= 1 13965
= 13965 1
s 8103
s 9517
= 13969 203
add0 1
law 13971
refl 13968
law 13973
subst 13970 8103 1 13972 13974
addS 1 0
law 13976
subst 13967 13968 203 13975 13977
refl 13962
law 13979
subst 13966 13962 203 13978 13980
subst 13961 13962 226 13964 13981
refl 1108
law 13983
subst 13960 203 226 13982 13984
subst 13920 13921 13879 13959 13985
refl 13917
law 13987
subst 13919 1108 13879 13986 13988
+ 1 13867
= 13868 13990
subst 13991 940 13664 13676 13873
subst 13869 13917 13880 13989 13992
subst 13869 13880 13877 13916 13993
subst 13878 13866 13877 13994 13873
+ 13876 10425
+ 122 6154
+ 13997 13856
= 13998 1
+ 4484 10425
+ 17 14000
+ 6154 13856
+ 122 14002
= 14003 123
= 14002 1
+ 10425 522
+ 137 14006
+ 374 13886
+ 13856 2633
= 14008 14009
spec 7381 10425 7382
spec 14010 522 14011
+ 522 10425
+ 137 14013
+ 529 13856
+ 374 14015
= 14016 2633
spec 10229 10425 10230
refl 14014
law 14019
subst 14017 14013 14006 14018 14020
+ 6154 1
+ 374 4538
= 14022 14023
+ 1165 1
= 14025 4534
all 14026
spec 23 137 1836
spec 14027 522 14028
spec 14024 10425 14029
subst 14005 14014 14007 14021 14030
subst 14005 14007 13884 14012 14031
refl 14001
law 14033
subst 14004 14000 13884 14032 14034
+ 13997 1
+ 122 14022
= 14036 14037
spec 5316 4484 5317
spec 14038 10425 14039
subst 13999 14001 13885 14035 14040
subst 13999 13885 13877 13891 14041
+ 1 13856
= 13864 14043
= 13032 1
+ 17 1853
+ 122 1992
= 14047 123
refl 14046
law 14049
subst 14048 1853 4484 13901 14050
+ 529 123
= 14052 13670
spec 10285 17 10286
spec 14053 137 14054
subst 14045 14046 13876 14051 14055
refl 13863
law 14057
subst 14044 12959 13876 14056 14058
subst 13865 13996 13877 14042 14059
subst 13865 13877 13866 13995 14060
subst 13865 13866 1321 13875 14061
+ 4538 13856
= 13861 14063
refl 13859
law 14065
subst 14064 145 1106 1836 14066
subst 13862 13863 1321 14062 14067
+ 10425 6553
= 1 13861
+ 6553 10425
+ 17 3806
+ 14072 13856
= 14073 1
+ 10425 2718
+ 5 14075
+ 17 13886
+ 13856 25
= 14077 14078
spec 7347 10425 7348
spec 14079 2718 14080
+ 2718 10425
+ 5 14082
+ 3806 13856
+ 17 14084
= 14085 25
= 14084 1
+ 122 14006
+ 137 13886
+ 13856 138
= 14089 14090
spec 4563 10425 4564
spec 14091 522 14092
+ 122 14013
+ 137 14015
= 14095 138
refl 14094
law 14097
subst 14096 14013 14006 14018 14098
spec 13617 10425 13618
subst 14087 14094 14088 14099 14100
subst 14087 14088 14075 14093 14101
refl 14083
law 14103
subst 14086 14082 14075 14102 14104
+ 14072 1
+ 17 13615
= 14106 14107
spec 5343 2718 5344
spec 14108 10425 14109
subst 14074 14083 14076 14105 14110
subst 14074 14076 14069 14081 14111
= 13861 14043
= 13860 1
= 5544 1
+ 17 1095
= 14116 25
refl 6587
law 14118
subst 14117 1215 2718 13652 14119
+ 529 25
+ 17 4538
= 14121 14122
spec 10285 5 10286
spec 14123 122 14124
subst 14115 6587 6553 14120 14125
= 13860 4538
refl 10930
law 14128
subst 14127 145 1272 10317 14129
subst 14114 5443 6553 14126 14130
subst 14113 10930 6553 14131 14066
subst 13862 14071 14069 14112 14132
subst 14070 13859 14069 14133 14066
= 13857 14043
= 1224 1
+ 3806 17
= 14137 1
+ 5 522
+ 122 14139
+ 137 25
+ 17 138
= 14141 14142
spec 4563 5 4564
spec 14143 522 14144
+ 137 1173
= 14146 138
spec 10229 5 10230
refl 6608
law 14149
subst 14147 1165 14139 14148 14150
spec 13617 5 13618
subst 14138 6608 14140 14151 14152
subst 14138 14140 6553 14145 14153
= 1224 42
refl 1216
law 14156
subst 14155 1215 2718 13652 14157
subst 14136 6601 6553 14154 14158
refl 13855
law 14160
subst 14135 1216 6553 14159 14161
subst 13858 14071 14069 14112 14162
subst 13858 14069 13859 14134 14163
subst 13858 13859 1321 14068 14164
+ 1052 137
+ 14166 9656
s 14167
* 14168 1001
s 14169
= 7 14170
imp 14171 89
all 14172
imp 14173 89
* 1 14170
+ 14175 5
= 1008 14176
imp 14177 89
all 14178
imp 14179 89
imp 14180 89
imp 14174 14181
imp 14182 89
imp 7794 14183
imp 14183 7794
imp 14185 89
imp 14184 14186
imp 14187 89
all 14188
= 1 10898
= 10898 1
+ 13664 137
+ 13666 374
= 14193 1
spec 13671 137 13672
subst 14194 14046 13876 14051 14195
= 10898 4556
refl 1279
law 14198
subst 14197 940 13664 13676 14199
subst 14191 14192 13876 14196 14200
subst 14190 1279 13876 14201 14199
subst 14045 13876 1279 14202 14056
subst 14127 145 1106 1836 14129
subst 14114 12959 1279 14203 14204
= 1 13860
subst 14206 10930 6553 14131 14129
subst 14136 6553 10930 14207 14159
subst 14136 10930 1279 14205 14208
s 13857
+ 14210 1
= 14211 522
imp 14212 89
all 14213
imp 14214 89
+ 1044 9587
s 14216
+ 14217 1
= 14218 529
imp 14219 89
all 14220
imp 14221 89
+ 1053 9656
s 14223
* 14224 1001
s 14225
= 7 14226
imp 14227 89
all 14228
imp 14229 89
* 1 14226
+ 14231 5
= 1008 14232
imp 14233 89
all 14234
imp 14235 89
imp 14236 89
imp 14230 14237
imp 14238 89
imp 1069 14239
imp 14239 1069
imp 14241 89
imp 14240 14242
imp 14243 89
all 14244
imp 14222 14245
+ 5772 9740
s 14247
+ 14248 1
= 14249 700
imp 14250 89
all 14251
imp 14252 89
+ 5781 9977
s 14254
* 14255 1008
s 14256
= 7 14257
imp 14258 89
all 14259
imp 14260 89
* 1 14257
+ 14262 5
= 2126 14263
imp 14264 89
all 14265
imp 14266 89
imp 14267 89
imp 14261 14268
imp 14269 89
imp 5797 14270
imp 14270 5797
imp 14272 89
imp 14271 14273
imp 14274 89
all 14275
imp 14253 14276
all 14277
+ 5901 932
s 14279
+ 14280 1
= 14281 998
imp 14282 89
all 14283
imp 14284 89
+ 5910 957
s 14286
* 14287 2126
s 14288
= 7 14289
imp 14290 89
all 14291
imp 14292 89
* 1 14289
+ 14294 5
= 2257 14295
imp 14296 89
all 14297
imp 14298 89
imp 14299 89
imp 14293 14300
imp 14301 89
imp 5926 14302
imp 14302 5926
imp 14304 89
imp 14303 14305
imp 14306 89
all 14307
imp 14285 14308
all 14309
all 14310
imp 5886 14311
= 5986 122
imp 14313 89
all 14314
imp 14315 89
imp 14316 6013
all 14317
+ 6031 932
s 14319
+ 14320 1
= 14321 137
imp 14322 89
all 14323
imp 14324 89
+ 6040 957
s 14326
* 14327 2257
s 14328
= 7 14329
imp 14330 89
all 14331
imp 14332 89
* 1 14329
+ 14334 5
= 2372 14335
imp 14336 89
all 14337
imp 14338 89
imp 14339 89
imp 14333 14340
imp 14341 89
imp 6056 14342
imp 14342 6056
imp 14344 89
imp 14343 14345
imp 14346 89
all 14347
imp 14325 14348
all 14349
all 14350
imp 14318 14351
all 14352
* 891 2257
s 14354
= 7 14355
imp 14356 89
all 14357
imp 14358 89
* 1 14355
+ 14360 5
= 2372 14361
imp 14362 89
all 14363
imp 14364 89
imp 14365 89
imp 14359 14366
imp 14367 89
* 908 2257
s 14369
= 7 14370
imp 14371 89
all 14372
imp 14373 89
* 1 14370
+ 14375 5
= 2372 14376
imp 14377 89
all 14378
imp 14379 89
imp 14380 89
imp 14374 14381
imp 14382 89
imp 14368 14383
imp 14383 14368
imp 14385 89
imp 14384 14386
imp 14387 89
all 14388
imp 889 14389
all 14390
* 941 2372
s 14392
= 7 14393
imp 14394 89
all 14395
imp 14396 89
* 1 14393
+ 14398 5
= 2462 14399
imp 14400 89
all 14401
imp 14402 89
imp 14403 89
imp 14397 14404
imp 14405 89
* 959 2372
s 14407
= 7 14408
imp 14409 89
all 14410
imp 14411 89
* 1 14408
+ 14413 5
= 2462 14414
imp 14415 89
all 14416
imp 14417 89
imp 14418 89
imp 14412 14419
imp 14420 89
imp 14406 14421
imp 14421 14406
imp 14423 89
imp 14422 14424
imp 14425 89
all 14426
imp 939 14427
all 14428
all 14429
imp 14391 14430
all 14431
all 14432
= 2462 899
imp 14434 89
all 14435
imp 14436 89
imp 14437 89
imp 897 14438
imp 14439 89
= 2462 916
imp 14441 89
all 14442
imp 14443 89
imp 14444 89
imp 914 14445
imp 14446 89
imp 14440 14447
imp 14447 14440
imp 14449 89
imp 14448 14450
imp 14451 89
all 14452
imp 889 14453
all 14454
= 3279 949
imp 14456 89
all 14457
imp 14458 89
imp 14459 89
imp 947 14460
imp 14461 89
= 3279 967
imp 14463 89
all 14464
imp 14465 89
imp 14466 89
imp 965 14467
imp 14468 89
imp 14462 14469
imp 14469 14462
imp 14471 89
imp 14470 14472
imp 14473 89
all 14474
imp 939 14475
all 14476
all 14477
imp 14455 14478
all 14479
all 14480
all 14481
spec 988 700 1836
spec 14482 529 14483
spec 14433 1215 14484
spec 14353 374 14485
spec 14312 137 14486
mp 1094 14487 1836
spec 14278 1 14488
spec 14246 5 14489
= 14211 7924
imp 14491 89
all 14492
imp 14493 89
+ 5765 9587
s 14495
+ 14496 1
= 14497 13283
imp 14498 89
all 14499
imp 14500 89
= 14497 5
imp 14502 89
all 14503
imp 14504 89
imp 13536 14505
imp 14501 14506
+ 14168 1
= 14508 17
imp 14509 89
all 14510
imp 14511 89
= 14508 5
imp 14513 89
all 14514
imp 14515 89
imp 118 14516
imp 14512 14517
all 14518
s 13855
spec 135 14520 1836
spec 14519 1322 14521
spec 14507 374 14522
= 14520 1322
= 14210 1
imp 14525 14505
spec 120 14520 1836
spec 14526 1322 14527
= 14210 203
refl 14520
law 14530
subst 14529 13855 1321 14165 14531
mp 14524 14528 14532
mp 14494 14523 14533
= 13524 529
imp 14535 89
all 14536
imp 14537 89
= 4538 5
imp 14539 89
all 14540
imp 14541 89
imp 14542 13536
imp 14538 14543
spec 13550 374 13551
spec 14544 374 14545
mp 13518 14546 13800
= 374 374
= 522 1
imp 14549 14542
spec 120 374 1836
spec 14550 374 14551
refl 374
law 14553
mp 14548 14552 14554
mp 10676 14547 14555
mp 13518 14534 14556
mp 14215 14490 14557
subst 14189 1216 1279 14209 14558
subst 13812 13855 1321 14165 14559
mp 13806 13854 14560
mp 13304 13802 14561
intro 14562
intro 14563
intro 14564
intro 14565
intro 14566
intro 14567
gen 14568
gen 14569
gen 14570
gen 14571
gen 14572
gen 14573
gen 14574
gen 14575
gen 14576
mp 1164 13281 14577
intro 14578
+ 485 312
s 14580
+ 14581 1
= 14582 137
imp 14583 89
all 14584
imp 14585 89
+ 940 437
s 14587
* 14588 529
s 14589
= 7 14590
imp 14591 89
all 14592
imp 14593 89
* 1 14590
+ 14595 5
= 700 14596
imp 14597 89
all 14598
imp 14599 89
imp 14600 89
imp 14594 14601
imp 14602 89
imp 956 14603
imp 14603 956
imp 14605 89
imp 14604 14606
imp 14607 89
all 14608
imp 14586 14609
all 14610
imp 982 14611
all 14612
* 0 17
+ 882 14614
s 14615
+ 14616 1
= 14617 122
imp 14618 89
all 14619
imp 14620 89
* 0 122
+ 890 14622
s 14623
* 14624 522
s 14625
= 7 14626
imp 14627 89
all 14628
imp 14629 89
* 1 14626
+ 14631 5
= 529 14632
imp 14633 89
all 14634
imp 14635 89
imp 14636 89
imp 14630 14637
imp 14638 89
imp 906 14639
imp 14639 906
imp 14641 89
imp 14640 14642
imp 14643 89
all 14644
imp 14621 14645
all 14646
ind 982
s 1215
* 14649 529
s 14650
= 7 14651
imp 14652 89
all 14653
imp 14654 89
* 1 14651
+ 14656 5
= 700 14657
imp 14658 89
all 14659
imp 14660 89
imp 14661 89
imp 14655 14662
imp 14663 89
imp 14664 709
imp 709 14664
imp 14666 89
imp 14665 14667
imp 14668 89
all 14669
+ 123 7263
= 1 14615
= 14615 1
+ 2683 7263
+ 2685 14614
= 14675 4418
spec 49 5 1836
refl 14674
law 14678
subst 14676 7263 0 14677 14679
+ 1 14614
= 14615 14681
refl 14671
law 14683
subst 14682 123 2683 4068 14684
subst 14673 14674 4415 14680 14685
subst 14673 4415 2683 4417 14686
subst 14672 14671 2683 14687 14684
subst 5388 2683 14671 14688 4068
imp 14665 89
imp 14666 14690
imp 14691 89
all 14692
imp 709 709
imp 14694 89
imp 14694 14695
imp 14696 89
all 14697
= 998 328
imp 14699 89
all 14700
imp 14701 89
imp 14702 89
imp 317 14703
imp 14704 89
imp 14705 14705
imp 14706 89
imp 14706 14707
imp 14708 89
all 14709
all 14710
spec 880 374 1836
spec 14711 137 14712
spec 14698 123 14713
subst 14693 123 123 4070 14714
subst 14670 123 14671 14689 14715
intro 14716
gen 14717
mp 14647 14648 14718
imp 974 14603
imp 14603 974
imp 14721 89
imp 14720 14722
imp 14723 89
all 14724
* 137 374
+ 7645 14726
s 14727
* 14728 700
s 14729
= 7 14730
imp 14731 89
all 14732
imp 14733 89
* 1 14730
+ 14735 5
= 998 14736
imp 14737 89
all 14738
imp 14739 89
imp 14740 89
imp 14734 14741
imp 14742 89
imp 7661 14743
imp 14743 7661
imp 14745 89
imp 14744 14746
imp 14747 89
all 14748
imp 14743 7310
imp 7310 14743
imp 14751 89
imp 14750 14752
imp 14753 89
all 14754
imp 14755 7673
imp 14749 14756
* 6 17
+ 138 14758
+ 138 9743
spec 12722 14760 12723
spec 14757 14759 14761
+ 1165 957
s 14763
+ 14764 1
= 14765 374
imp 14766 89
all 14767
imp 14768 89
+ 1173 14726
s 14770
* 14771 700
s 14772
= 7 14773
imp 14774 89
all 14775
imp 14776 89
* 1 14773
+ 14778 5
= 998 14779
imp 14780 89
all 14781
imp 14782 89
imp 14783 89
imp 14777 14784
imp 14785 89
imp 1189 14786
imp 14786 1189
imp 14788 89
imp 14787 14789
imp 14790 89
all 14791
imp 14769 14792
spec 14793 1 1836
= 935 14581
imp 14795 89
all 14796
imp 14797 89
+ 959 1
= 14799 14588
imp 14800 89
all 14801
imp 14802 89
+ 14588 1
= 14804 5
imp 14805 89
all 14806
imp 14807 89
= 14799 5
imp 14809 89
all 14810
imp 14811 89
imp 14808 14812
imp 14803 14813
+ 14728 1
= 14815 17
imp 14816 89
all 14817
imp 14818 89
= 14815 5
imp 14820 89
all 14821
imp 14822 89
imp 118 14823
imp 14819 14824
all 14825
s 14759
s 14760
spec 135 14828 1836
spec 14826 14827 14829
spec 14814 122 14830
+ 933 1
= 14832 14580
imp 14833 89
all 14834
imp 14835 89
+ 958 1
= 14837 5
imp 14838 89
all 14839
imp 14840 89
= 14799 6
imp 14842 89
all 14843
imp 14844 89
imp 14841 14845
spec 185 14760 1836
spec 14846 14759 14847
= 14832 933
imp 14849 89
all 14850
imp 14851 89
= 14837 958
imp 14853 89
all 14854
imp 14855 89
imp 14841 14841
imp 14856 14857
+ 14727 1
= 14859 17
imp 14860 89
all 14861
imp 14862 89
= 14859 5
imp 14864 89
all 14865
imp 14866 89
imp 118 14867
imp 14863 14868
all 14869
spec 135 14760 1836
spec 14870 14760 14871
spec 14858 14759 14872
= 14760 14760
= 933 1
imp 14875 14841
spec 120 14760 1836
spec 14876 14760 14877
refl 14760
law 14879
mp 14874 14878 14880
mp 14852 14873 14881
+ 933 122
+ 14883 1
= 14884 14580
imp 14885 89
all 14886
imp 14887 89
= 14832 14883
imp 14889 89
all 14890
imp 14891 89
+ 958 137
= 14837 14893
imp 14894 89
all 14895
imp 14896 89
+ 14893 1
= 14898 5
imp 14899 89
all 14900
imp 14901 89
imp 14902 14841
imp 14897 14903
+ 14760 17
spec 14870 14905 14871
spec 14904 14759 14906
+ 933 0
+ 14908 1
= 14909 14883
imp 14910 89
all 14911
imp 14912 89
= 14832 14908
imp 14914 89
all 14915
imp 14916 89
+ 958 0
= 14837 14918
imp 14919 89
all 14920
imp 14921 89
+ 14918 1
= 14923 5
imp 14924 89
all 14925
imp 14926 89
imp 14927 14841
imp 14922 14928
+ 14760 0
spec 14870 14930 14871
spec 14929 14905 14931
= 14760 14930
spec 14876 14930 14877
+ 9743 137
+ 1 14935
= 1 14908
= 14908 1
+ 14936 0
add0 14936
law 14940
= 14908 8103
+ 4065 9743
+ 7909 932
= 14944 1
+ 137 9743
+ 1 14946
+ 374 932
+ 5 14948
= 14949 8
spec 5307 9743 5308
refl 14947
law 14952
subst 14950 14946 14935 14951 14953
spec 7913 9743 7914
subst 14945 14947 14936 14954 14955
+ 1 932
= 933 14957
subst 14958 138 4065 7353 14880
subst 14875 14943 14936 14956 14959
refl 14930
law 14961
subst 14942 14760 14936 14960 14962
subst 14938 14939 14936 14941 14963
subst 14937 14930 14936 14964 14962
subst 14875 14936 14930 14965 14960
mp 14933 14934 14966
mp 14917 14932 14967
= 14884 14883
imp 14969 89
all 14970
imp 14971 89
= 14923 14893
imp 14973 89
all 14974
imp 14975 89
imp 14902 14927
imp 14976 14977
+ 14727 0
+ 14979 1
= 14980 17
imp 14981 89
all 14982
imp 14983 89
= 14980 5
imp 14985 89
all 14986
imp 14987 89
imp 118 14988
imp 14984 14989
all 14990
spec 135 14930 1836
spec 14991 14905 14992
spec 14978 14905 14993
+ 958 5
= 14923 14995
imp 14996 89
all 14997
imp 14998 89
imp 107 14999
imp 14856 15000
= 14859 14727
imp 15002 89
all 15003
imp 15004 89
+ 14727 17
+ 15006 1
+ 14727 5
= 15007 15008
imp 15009 89
all 15010
imp 15011 89
imp 118 15012
imp 15005 15013
all 15014
* 374 522
+ 1110 15016
+ 15017 1
= 15018 122
imp 15019 89
all 15020
imp 15021 89
+ 15017 17
+ 15023 1
= 15024 145
imp 15025 89
all 15026
imp 15027 89
imp 118 15028
imp 15022 15029
all 15030
all 15031
spec 154 14760 1836
spec 15032 14760 15033
spec 15015 0 15034
spec 15001 17 15035
spec 102 14760 1836
mp 14852 15036 15037
mp 5599 15038 5601
mp 14913 14994 15039
= 14905 14905
= 14883 1
imp 15042 14902
spec 120 14905 1836
spec 15043 14905 15044
refl 14905
law 15046
mp 15041 15045 15047
mp 14972 15040 15048
mp 14913 14968 15049
mp 14892 14907 15050
= 14905 14759
spec 15043 14759 15044
+ 9743 1106
+ 1 15054
= 1 14580
= 14580 1
+ 9743 17
+ 4065 15058
+ 932 122
+ 7909 15060
= 15061 1
+ 137 15058
+ 1 15063
+ 374 15060
+ 5 15065
= 15066 8
= 15065 1
+ 9743 143
+ 932 1786
+ 932 1
= 15070 15071
refl 15069
law 15073
subst 15072 143 1106 5323 15074
+ 374 15071
+ 932 2633
= 15076 15077
spec 7381 9743 7382
spec 15078 17 15079
subst 15068 15069 15054 15075 15080
refl 15064
law 15082
subst 15067 15063 15054 15081 15083
spec 7913 15058 7914
subst 15062 15064 15055 15084 15085
+ 4065 14758
+ 7909 312
= 15088 7912
= 312 1
* 13922 17
* 4149 122
= 15092 1
+ 17 9743
spec 4153 9743 4154
* 51 17
+ 15096 9743
* 51 122
+ 15098 932
= 15099 14957
spec 56 17 1836
refl 15097
law 15102
subst 15100 15096 17 15101 15103
* 4149 1
+ 55 70
= 15105 15106
* 13922 1
+ 55 59
= 15108 15109
all 15110
spec 80 51 1836
spec 15111 5 15112
spec 15107 17 15113
subst 15093 15097 15094 15104 15114
subst 15093 15094 15058 15095 15115
= 312 9502
= 178 1
spec 7387 51 7388
= 1 4152
= 4152 1
= 4160 203
refl 13969
law 15123
subst 15122 9517 5 9519 15124
addS 5 0
law 15126
subst 15121 13969 6 15125 15127
refl 13965
law 15129
subst 15120 13965 6 15128 15130
subst 15118 13965 13922 15119 15131
refl 14758
law 15133
subst 15117 6 13922 15132 15134
subst 15090 15091 15058 15116 15135
refl 15087
law 15137
subst 15089 14758 15058 15136 15138
+ 1 312
= 14580 15140
refl 14759
law 15142
subst 15141 138 4065 7353 15143
subst 15057 15087 15059 15139 15144
subst 15057 15059 15055 15086 15145
subst 15056 14759 15055 15146 15143
+ 14936 17
+ 932 374
+ 5 15149
+ 15150 122
= 15151 1
+ 14935 17
+ 1 15153
+ 15149 122
+ 5 15155
= 15156 8
= 15155 1
+ 15149 1
= 15159 15077
+ 957 5
+ 15161 1
+ 957 8
= 15162 15163
all 15164
spec 23 9743 1836
spec 15165 137 15166
spec 15160 17 15167
subst 15158 15069 15054 15075 15168
refl 15154
law 15170
subst 15157 15153 15054 15169 15171
+ 15150 1
+ 5 15159
= 15173 15174
spec 22 14935 4522
spec 15175 17 15176
subst 15152 15154 15055 15172 15177
= 14883 2683
subst 15179 14760 14936 14960 15047
subst 15042 15148 15055 15178 15180
subst 15042 15055 14759 15147 15181
mp 15052 15053 15182
mp 14888 15051 15183
mp 14836 14882 15184
mp 14836 14848 15185
mp 14798 14831 15186
mp 14586 15187 1836
mp 939 14794 15188
mp 980 14762 15189
+ 1 9743
+ 137 15191
+ 15192 17
+ 5 932
+ 374 15194
+ 15195 122
= 15196 1
= 15196 2683
= 15195 1
spec 4562 9743 7383
subst 15199 14947 14936 14954 15200
refl 15193
law 15202
subst 15198 15192 14936 15201 15203
subst 15197 15148 15055 15178 15204
subst 15197 15055 14759 15147 15205
+ 122 14726
+ 529 15207
+ 15208 374
s 15209
* 15210 700
s 15211
= 7 15212
imp 15213 89
all 15214
imp 15215 89
* 1 15212
+ 15217 5
= 998 15218
imp 15219 89
all 15220
imp 15221 89
imp 15222 89
imp 15216 15223
imp 15224 89
imp 7310 15225
imp 15225 7310
imp 15227 89
imp 15226 15228
imp 15229 89
all 15230
= 1 933
subst 15232 14760 14936 14960 14880
subst 15199 14936 14760 15233 15201
s 15196
+ 15235 1
= 15236 137
imp 15237 89
all 15238
imp 15239 89
spec 1823 15191 1836
= 15236 14581
imp 15242 89
all 15243
imp 15244 89
+ 17 957
+ 522 15246
+ 15247 137
s 15248
+ 15249 1
= 15250 14588
imp 15251 89
all 15252
imp 15253 89
= 15250 5
imp 15255 89
all 15256
imp 15257 89
imp 14808 15258
imp 15254 15259
+ 15210 1
= 15261 17
imp 15262 89
all 15263
imp 15264 89
= 15261 5
imp 15266 89
all 15267
imp 15268 89
imp 118 15269
imp 15265 15270
all 15271
s 15193
spec 135 15273 1836
spec 15272 14827 15274
spec 15260 122 15275
= 15273 14827
= 15235 1
imp 15278 15258
spec 120 15273 1836
spec 15279 14827 15280
+ 51 15055
= 1 14581
= 14581 1
+ 15055 51
+ 932 4477
+ 5 15286
+ 15287 51
= 15288 1
+ 51 15054
+ 1 15290
spec 7490 15054 7492
+ 15054 51
+ 1 15293
+ 15286 51
+ 5 15295
= 15296 8
= 15295 1
+ 9743 7500
+ 932 226
+ 51 15071
= 15300 15301
+ 957 1
+ 5 15303
= 15163 15304
all 15305
spec 34 9743 1836
spec 15306 51 15307
spec 15302 1106 15308
+ 9743 7507
+ 932 7509
= 15311 15071
refl 15310
law 15313
subst 15312 7507 7500 7530 15314
+ 15286 1
+ 932 4553
= 15316 15317
spec 15165 1106 15166
spec 15318 51 15319
subst 15298 15310 15299 15315 15320
subst 15298 15299 15290 15309 15321
refl 15294
law 15323
subst 15297 15293 15290 15322 15324
+ 15287 1
+ 5 15316
= 15326 15327
spec 22 15054 4522
spec 15328 51 15329
subst 15289 15294 15291 15325 15330
subst 15289 15291 15282 15292 15331
s 15055
= 1 15288
+ 15055 0
s 15335
+ 15287 0
s 15337
= 15338 203
add0 15055
law 15340
refl 15336
law 15342
subst 15339 15335 15055 15341 15343
addS 15055 0
law 15345
subst 15289 15336 15333 15344 15346
refl 15285
law 15348
subst 15334 15285 15333 15347 15349
= 14581 203
refl 14827
law 15352
subst 15351 14759 15055 15146 15353
subst 15284 15333 15285 15350 15354
subst 15284 15285 15282 15332 15355
subst 15283 14827 15282 15356 15353
= 15235 203
refl 15273
law 15359
subst 15358 15193 15055 15205 15360
subst 15278 15333 15285 15350 15361
subst 15278 15285 15282 15332 15362
subst 15278 15282 14827 15357 15363
mp 15277 15281 15364
mp 15245 15276 15365
= 14804 374
imp 15367 89
all 15368
imp 15369 89
imp 2641 14808
imp 15370 15371
+ 7645 770
s 15373
+ 15374 1
= 15375 17
imp 15376 89
all 15377
imp 15378 89
= 15375 5
imp 15380 89
all 15381
imp 15382 89
imp 118 15383
imp 15379 15384
all 15385
spec 135 14827 1836
spec 15386 122 15387
spec 15372 122 15388
mp 14586 15389 1836
mp 6352 15390 7616
mp 14586 15366 15391
mp 15240 15241 15392
subst 15231 15192 14760 15234 15393
subst 14755 15193 14759 15206 15394
mp 14725 15190 15395
intro 15396
gen 15397
intro 15398
gen 15399
mp 14613 14719 15400
intro 15401
gen 15402
gen 15403
gen 15404
gen 15405
gen 15406
mp 989 14579 15407
intro 15408
mp 874 1836 7118
mp 874 15410 7118
intro 15411
gen 15412
gen 15413
gen 15414
gen 15415
mp 881 15409 15416
intro 15417
spec 802 1 1836
mp 860 1836 1836
intro 15420
intro 15421
mp 862 15419 15422
intro 15423
dne 15424
mp 858 15425 1836
intro 15426
mp 860 1836 15427
mp 859 1836 1836
intro 15429
intro 15430
mp 862 15419 15431
intro 15432
dne 15433
mp 634 15434 1836
intro 15435
mp 859 15428 15436
intro 15437
gen 15438
intro 15439
gen 15440
gen 15441
gen 15442
gen 15443
mp 873 15418 15444
intro 15445
+ 571 17
+ 15447 1
= 15448 145
imp 15449 89
all 15450
imp 15451 89
= 841 15447
imp 15453 89
all 15454
imp 15455 89
s 1786
+ 15457 1
+ 573 122
= 15458 15459
imp 15460 89
all 15461
imp 15462 89
+ 15459 1
= 15464 5
imp 15465 89
all 15466
imp 15467 89
= 15458 5
imp 15469 89
all 15470
imp 15471 89
imp 15468 15472
imp 15463 15473
s 1853
+ 15475 1
= 15476 17
imp 15477 89
all 15478
imp 15479 89
= 15476 5
imp 15481 89
all 15482
imp 15483 89
imp 118 15484
imp 15480 15485
all 15486
+ 293 5
s 145
spec 135 15489 1836
spec 15487 15488 15490
spec 15474 25 15491
= 15489 15488
= 840 1
imp 15494 15472
spec 120 15489 1836
spec 15495 15488 15496
= 1 15447
s 138
= 572 15499
spec 11 122 1836
spec 15500 5 15501
refl 15488
law 15503
subst 15498 15488 15489 15502 15504
mp 15493 15497 15505
mp 15456 15492 15506
= 15464 882
imp 15508 89
all 15509
imp 15510 89
imp 131 15511
imp 5176 15512
= 6253 374
imp 15514 89
all 15515
imp 15516 89
+ 6252 17
+ 15518 1
= 15519 485
imp 15520 89
all 15521
imp 15522 89
imp 118 15523
imp 15517 15524
all 15525
s 529
+ 15527 1
= 15528 122
imp 15529 89
all 15530
imp 15531 89
+ 15527 17
+ 15533 1
= 15534 145
imp 15535 89
all 15536
imp 15537 89
imp 118 15538
imp 15532 15539
all 15540
all 15541
spec 154 293 1836
spec 15542 17 15543
spec 15526 5 15544
spec 15513 1 15545
mp 839 15546 1836
mp 118 15547 1836
mp 15452 15507 15548
intro 15549
intro 15550
gen 15551
gen 15552
gen 15553
gen 15554
mp 851 15446 15555
intro 15556
* 571 522
s 15558
= 7 15559
imp 15560 89
all 15561
imp 15562 89
* 1 15559
+ 15564 5
= 529 15565
imp 15566 89
all 15567
imp 15568 89
imp 15569 89
imp 15563 15570
imp 15571 89
* 293 522
s 15573
= 7 15574
imp 15575 89
all 15576
imp 15577 89
* 1 15574
+ 15579 5
= 529 15580
imp 15581 89
all 15582
imp 15583 89
imp 15584 89
imp 15578 15585
imp 15586 89
imp 15572 15587
imp 15587 15572
imp 15589 89
imp 15588 15590
imp 15591 89
spec 15592 1 1836
mp 817 1836 1836
intro 15594
intro 15595
mp 820 15593 15596
intro 15597
dne 15598
* 573 522
s 15600
= 7 15601
imp 15602 89
all 15603
imp 15604 89
* 1 15601
+ 15606 5
= 529 15607
imp 15608 89
all 15609
imp 15610 89
imp 15611 89
imp 15605 15612
imp 15613 89
imp 15614 15572
imp 15572 15614
imp 15616 89
imp 15615 15617
imp 15618 89
spec 15619 1 1836
mp 798 1836 1836
intro 15621
intro 15622
mp 801 15620 15623
intro 15624
dne 15625
mp 784 15626 1836
mp 797 15599 15627
intro 15628
mp 823 1836 15629
mp 799 1836 1836
intro 15631
intro 15632
mp 801 15620 15633
intro 15634
dne 15635
mp 818 1836 1836
intro 15637
intro 15638
mp 820 15593 15639
intro 15640
dne 15641
mp 816 15642 1836
mp 797 15636 15643
intro 15644
mp 824 15630 15645
intro 15646
gen 15647
intro 15648
intro 15649
gen 15650
gen 15651
gen 15652
gen 15653
gen 15654
mp 835 15557 15655
intro 15656
spec 9021 1 9022
spec 9020 0 15658
mp 239 15659 1836
spec 120 1 1836
spec 119 0 15661
= 358 1
= 358 248
refl 69
law 15665
subst 15664 5 0 1836 15666
subst 15663 6471 0 6492 15667
= 1 358
subst 15669 69 1 1836 15666
subst 114 69 0 15668 15670
mp 201 15662 15671
mp 1437 15660 15672
mp 9011 9012 15673
intro 15674
intro 15675
intro 15676
gen 15677
gen 15678
gen 15679
mp 769 15657 15680
intro 15681
= 179 17
imp 15683 89
all 15684
imp 15685 89
spec 191 5 1836
imp 645 2592
imp 1105 15688
= 572 17
imp 15690 89
all 15691
imp 15692 89
imp 118 2630
imp 15693 15694
all 15695
spec 135 6 1836
spec 15696 17 15697
spec 15689 5 15698
mp 756 15699 1836
spec 9026 5 9027
= 18 1
= 18 25
refl 8
law 15704
subst 15703 1 0 10863 15705
subst 15702 9517 5 9519 15706
= 1 18
subst 15708 8 17 1836 15705
subst 5226 8 5 15707 15709
mp 37 15701 15710
mp 127 15700 15711
mp 15686 15687 15712
intro 15713
mp 3367 10862 15714
intro 15715
intro 15716
gen 15717
gen 15718
gen 15719
mp 761 15682 15720
intro 15721
imp 214 89
spec 569 1 1836
spec 568 5 15724
mp 15723 15725 1836
mp 196 1836 15726
intro 15727
dne 15728
intro 15729
gen 15730
gen 15731
mp 752 15722 15732
intro 15733
mp 278 1836 9137
mp 426 1836 10826
mp 507 7180 1836
mp 426 15737 1836
intro 15738
intro 15739
gen 15740
mp 738 15736 15741
intro 15742
mp 741 15735 15743
intro 15744
intro 15745
gen 15746
gen 15747
gen 15748
mp 748 15734 15749
intro 15750
imp 373 278
imp 239 15752
all 15753
imp 5367 89
imp 15754 15755
imp 15756 89
imp 15757 89
imp 239 15758
imp 15759 89
imp 15760 89
all 15761
imp 4602 89
imp 281 15763
imp 15764 89
imp 15765 89
imp 239 15766
imp 15767 89
imp 15768 89
all 15769
imp 15770 89
spec 291 123 1836
spec 15771 5 15772
* 573 5
s 15774
= 572 15775
imp 15776 89
all 15777
imp 15778 89
* 1 15775
+ 15780 137
= 17 15781
imp 15782 89
all 15783
imp 15784 89
imp 15785 89
imp 15779 15786
imp 15787 89
= 179 529
imp 15789 89
all 15790
imp 15791 89
imp 7310 335
imp 15792 15793
all 15794
all 15795
imp 15796 89
imp 15788 15797
imp 15798 89
imp 15799 89
all 15800
imp 15801 89
imp 15802 89
all 15803
imp 15804 89
imp 709 660
imp 693 15806
all 15807
all 15808
imp 15809 89
all 15810
imp 6705 89
all 15812
imp 15813 89
imp 15814 278
imp 239 15815
all 15816
imp 7310 660
imp 15792 15818
all 15819
all 15820
imp 15821 89
all 15822
imp 15823 89
imp 11102 15824
imp 15817 15825
imp 239 15826
imp 7728 660
imp 521 15828
all 15829
all 15830
imp 15831 89
all 15832
imp 15833 89
imp 14542 15834
imp 281 15835
imp 239 15836
all 15837
= 10282 5
imp 15839 89
all 15840
imp 15841 89
= 1008 531
imp 15843 89
all 15844
imp 15845 89
imp 15846 89
imp 528 15847
imp 15848 89
imp 15849 660
imp 521 15850
all 15851
all 15852
imp 15853 89
all 15854
imp 15855 89
imp 15842 15856
imp 281 15857
imp 239 15858
all 15859
all 15860
spec 673 137 1836
spec 15861 122 15862
spec 15838 17 15863
spec 15827 1 15864
mp 239 15865 1836
mp 15754 15866 1836
= 2633 890
imp 15868 89
all 15869
imp 15870 89
= 4497 1215
imp 15872 89
all 15873
imp 15874 89
imp 4602 11102
imp 15875 15876
= 4538 17
imp 15878 89
all 15879
imp 15880 89
imp 118 14542
imp 15881 15882
all 15883
spec 135 137 1836
spec 15884 882 15885
spec 15877 1 15886
spec 15869 5 1836
mp 4623 15888 4629
intro 15889
mp 15871 15887 15890
mp 5367 15891 1836
mp 2641 15867 15892
* 6252 5
s 15894
= 4100 15895
imp 15896 89
all 15897
imp 15898 89
* 1 15895
+ 15900 374
= 17 15901
imp 15902 89
all 15903
imp 15904 89
imp 15905 89
imp 15899 15906
imp 15907 89
= 179 700
imp 15909 89
all 15910
imp 15911 89
imp 7728 335
imp 15912 15913
all 15914
all 15915
imp 15916 89
imp 15908 15917
imp 15918 89
imp 15919 89
all 15920
imp 15921 89
imp 15922 89
all 15923
imp 15924 89
* 573 122
s 15926
= 572 15927
imp 15928 89
all 15929
imp 15930 89
* 1 15927
+ 15932 137
= 5 15933
imp 15934 89
all 15935
imp 15936 89
imp 15937 89
imp 15931 15938
imp 15939 89
= 137 809
imp 15941 89
all 15942
imp 15943 89
imp 15944 89
imp 807 15945
imp 15946 89
= 122 809
imp 15948 89
all 15949
imp 15950 89
imp 15951 89
imp 807 15952
imp 15953 89
imp 15947 15954
imp 15792 15955
all 15956
all 15957
imp 15958 89
imp 15940 15959
imp 15960 89
imp 15961 89
all 15962
imp 15814 426
imp 239 15964
all 15965
= 8 522
imp 15967 89
all 15968
imp 15969 89
imp 15970 507
imp 239 15971
all 15972
* 6252 137
s 15974
= 179 15975
imp 15976 89
all 15977
imp 15978 89
* 1 15975
+ 15980 17
= 5 15981
imp 15982 89
all 15983
imp 15984 89
imp 15985 89
imp 15979 15986
imp 15987 89
= 374 531
imp 15989 89
all 15990
imp 15991 89
imp 15992 89
imp 528 15993
imp 15994 89
imp 15995 545
imp 15912 15996
all 15997
all 15998
imp 15999 89
imp 15988 16000
imp 16001 89
imp 16002 89
all 16003
imp 16004 89
imp 274 16005
imp 15973 16006
imp 503 16007
imp 274 378
imp 239 16009
all 16010
= 179 394
imp 16012 89
all 16013
imp 16014 89
+ 789 17
= 5 16016
imp 16017 89
all 16018
imp 16019 89
imp 16020 89
imp 16015 16021
imp 16022 89
= 522 702
imp 16024 89
all 16025
imp 16026 89
imp 16027 89
imp 699 16028
imp 16029 89
= 122 702
imp 16031 89
all 16032
imp 16033 89
imp 16034 89
imp 699 16035
imp 16036 89
imp 16030 16037
imp 521 16038
all 16039
all 16040
imp 16041 89
imp 16023 16042
imp 16043 89
imp 16044 89
all 16045
imp 16046 89
imp 373 16047
imp 16011 16048
imp 369 16049
all 16050
spec 561 1 1836
spec 560 5 16052
spec 16051 122 16053
spec 16008 17 16054
mp 235 16055 1836
mp 15966 16056 1836
= 4598 17
imp 16058 89
all 16059
imp 16060 89
= 123 1215
imp 16062 89
all 16063
imp 16064 89
= 138 1095
imp 16066 89
all 16067
imp 16068 89
= 13728 5
imp 16070 89
all 16071
imp 16072 89
imp 16073 645
imp 16069 16074
spec 2644 890 2645
spec 16075 5 16076
= 2690 890
spec 16063 374 1836
spec 4153 374 4154
mp 16078 16079 16080
intro 16081
mp 16065 16077 16082
mp 16061 16083 1836
mp 127 16057 16084
* 15527 5
s 16086
= 6253 16087
imp 16088 89
all 16089
imp 16090 89
* 1 16087
+ 16092 522
= 17 16093
imp 16094 89
all 16095
imp 16096 89
imp 16097 89
imp 16091 16098
imp 16099 89
= 179 998
imp 16101 89
all 16102
imp 16103 89
imp 7794 335
imp 16104 16105
all 16106
all 16107
imp 16108 89
imp 16100 16109
imp 16110 89
imp 16111 89
all 16112
imp 16113 89
imp 16114 89
all 16115
imp 16116 89
spec 16115 1 1836
imp 7310 15954
imp 15792 16119
all 16120
all 16121
imp 16122 89
imp 15940 16123
imp 16124 89
spec 15920 17 1836
mp 15940 1836 1836
= 374 15580
imp 16128 89
all 16129
imp 16130 89
imp 16131 89
imp 15578 16132
imp 16133 89
= 137 15580
imp 16135 89
all 16136
imp 16137 89
imp 16138 89
imp 15578 16139
imp 16140 89
imp 16134 16141
imp 11637 16142
= 374 702
imp 16144 89
all 16145
imp 16146 89
imp 16147 89
imp 699 16148
imp 16149 89
imp 16030 16150
imp 16104 16151
all 16152
spec 16153 5 1836
spec 16143 1 16154
mp 15792 16155 1836
imp 7707 16134
imp 11637 16157
imp 7794 16030
imp 16104 16159
all 16160
spec 16161 5 1836
spec 16158 1 16162
mp 15792 16163 1836
mp 7310 16164 1836
mp 15947 16156 16165
intro 16166
intro 16167
gen 16168
gen 16169
mp 16122 16127 16170
intro 16171
mp 16125 16126 16172
intro 16173
mp 15922 16118 16174
intro 16175
intro 16176
mp 15958 1836 1836
intro 16178
intro 16179
mp 15960 1836 16180
intro 16181
dne 16182
mp 15958 16177 16183
intro 16184
intro 16127
intro 16186
mp 15960 1836 16187
intro 16188
dne 16189
mp 15940 16185 16190
intro 16191
mp 15961 16192 1836
mp 16117 1836 16193
intro 16194
gen 16195
mp 15963 16085 16196
intro 16197
dne 16198
mp 15925 1836 16199
intro 16200
gen 16201
mp 15811 15893 16202
intro 16203
dne 16204
intro 16205
mp 5367 1836 1836
intro 16207
intro 16208
mp 15756 1836 16209
intro 16210
dne 16211
mp 5367 16206 16212
intro 16213
mp 15754 1836 1836
intro 16215
intro 16216
mp 15756 1836 16217
intro 16218
dne 16219
mp 15754 16214 16220
intro 16221
mp 15757 1836 1836
intro 16223
intro 16224
mp 15759 1836 16225
intro 16226
dne 16227
mp 15757 16222 16228
intro 16229
mp 239 1836 1836
intro 16231
intro 16232
mp 15759 1836 16233
intro 16234
dne 16235
mp 239 16230 16236
intro 16237
mp 15760 16238 1836
mp 15805 1836 16239
intro 16240
gen 16241
mp 15762 15773 16242
intro 16243
dne 16244
gen 16245
gen 16246
gen 16247
gen 16248
mp 726 15751 16249
intro 16250
= 179 137
imp 16252 89
all 16253
imp 16254 89
imp 709 15954
imp 16255 16256
all 16257
all 16258
imp 16259 89
all 16260
imp 16261 89
imp 274 16262
all 16263
= 25 17
imp 16265 89
all 16266
imp 16267 89
spec 16263 5 1836
spec 102 5 1836
mp 16268 16269 16270
intro 16271
= 179 571
imp 16273 89
all 16274
imp 16275 89
imp 16276 16256
all 16277
all 16278
imp 16279 89
all 16280
imp 16281 89
imp 433 16282
imp 16263 16283
all 16284
= 2 17
imp 16286 89
all 16287
imp 16288 89
imp 2582 661
all 16290
all 16291
imp 16292 89
all 16293
imp 16294 89
imp 16289 16295
ind 16263
= 0 328
imp 16298 89
all 16299
imp 16300 89
imp 16301 89
imp 317 16302
imp 16303 89
imp 816 16304
imp 2582 16305
all 16306
all 16307
spec 16293 0 1836
= 675 0
imp 16310 89
all 16311
imp 16312 89
imp 107 2592
imp 16313 16314
spec 15696 0 15697
spec 16315 5 16316
mp 2582 16317 1836
spec 107 5 1836
mp 16289 16318 16319
mp 15686 15687 16320
intro 16321
dne 16322
intro 16323
intro 16324
gen 16325
gen 16326
mp 16308 16309 16327
intro 16328
intro 16329
mp 16296 16297 16330
mp 274 1836 1836
= 179 573
imp 16333 89
all 16334
imp 16335 89
imp 7310 545
imp 16336 16337
all 16338
all 16339
imp 16340 89
all 16341
imp 16342 89
imp 15587 89
all 16344
imp 709 89
all 16346
imp 16347 89
imp 14705 89
all 16349
imp 16350 89
all 16351
spec 345 374 1836
spec 16352 137 16353
spec 16348 5 16354
= 179 6252
imp 16356 89
all 16357
imp 16358 89
imp 7728 16037
imp 16359 16360
all 16361
all 16362
imp 16363 89
all 16364
imp 16365 89
= 179 771
imp 16367 89
all 16368
imp 16369 89
+ 776 17
= 5 16371
imp 16372 89
all 16373
imp 16374 89
imp 16375 89
imp 16370 16376
imp 16377 89
imp 16150 16037
imp 693 16379
all 16380
all 16381
imp 16382 89
imp 16378 16383
imp 16384 89
imp 16385 89
all 16386
imp 15814 1983
imp 239 16388
all 16389
= 179 15601
imp 16391 89
all 16392
imp 16393 89
+ 15606 17
= 5 16395
imp 16396 89
all 16397
imp 16398 89
imp 16399 89
imp 16394 16400
imp 16401 89
= 522 7303
imp 16403 89
all 16404
imp 16405 89
imp 16406 89
imp 7301 16407
imp 16408 89
= 122 7303
imp 16410 89
all 16411
imp 16412 89
imp 16413 89
imp 7301 16414
imp 16415 89
imp 16409 16416
imp 15792 16417
all 16418
all 16419
imp 16420 89
imp 16402 16421
imp 16422 89
imp 16423 89
all 16424
imp 16425 89
imp 15814 16426
imp 16390 16427
imp 2818 16428
imp 274 4330
imp 239 16430
all 16431
* 293 529
s 16433
= 179 16434
imp 16435 89
all 16436
imp 16437 89
* 1 16434
+ 16439 17
= 5 16440
imp 16441 89
all 16442
imp 16443 89
imp 16444 89
imp 16438 16445
imp 16446 89
= 529 7721
imp 16448 89
all 16449
imp 16450 89
imp 16451 89
imp 7719 16452
imp 16453 89
= 122 7721
imp 16455 89
all 16456
imp 16457 89
imp 16458 89
imp 7719 16459
imp 16460 89
imp 16454 16461
imp 521 16462
all 16463
all 16464
imp 16465 89
imp 16447 16466
imp 16467 89
imp 16468 89
all 16469
imp 16470 89
imp 15970 16471
imp 16432 16472
imp 4237 16473
all 16474
= 700 531
imp 16476 89
all 16477
imp 16478 89
imp 16479 89
imp 528 16480
imp 16481 89
imp 16482 545
imp 521 16483
all 16484
all 16485
imp 16486 89
imp 517 16487
imp 16488 89
imp 16489 89
all 16490
imp 16491 89
imp 274 16492
imp 510 16493
imp 503 16494
all 16495
all 16496
spec 561 5 1836
spec 16497 122 16498
spec 16475 17 16499
spec 16429 1 16500
mp 369 16501 1836
= 8 529
imp 16503 89
all 16504
imp 16505 89
imp 16506 1983
imp 239 16507
spec 16508 1 1836
mp 239 16509 1836
= 138 522
imp 16511 89
all 16512
imp 16513 89
= 25 374
imp 16515 89
all 16516
imp 16517 89
imp 2641 118
imp 16518 16519
spec 135 1 1836
spec 134 122 16521
spec 16520 374 16522
mp 373 16523 1836
mp 16514 16524 1836
mp 15970 16510 16525
intro 16526
intro 16527
gen 16528
mp 381 16502 16529
= 4538 137
imp 16531 89
all 16532
imp 16533 89
= 25 700
imp 16535 89
all 16536
imp 16537 89
imp 15842 118
imp 16538 16539
spec 134 522 16521
spec 16540 122 16541
* 571 529
s 16543
= 7 16544
imp 16545 89
all 16546
imp 16547 89
* 1 16544
+ 16549 5
= 700 16550
imp 16551 89
all 16552
imp 16553 89
imp 16554 89
imp 16548 16555
imp 16556 89
= 8 700
imp 16558 89
all 16559
imp 16560 89
imp 16557 16561
= 8 998
imp 16563 89
all 16564
imp 16565 89
imp 7310 16566
all 16567
= 1001 328
imp 16569 89
all 16570
imp 16571 89
imp 16572 89
imp 317 16573
imp 16574 89
= 8 1001
imp 16576 89
all 16577
imp 16578 89
imp 16575 16579
all 16580
all 16581
spec 566 522 1836
spec 16582 374 16583
spec 16568 17 16584
spec 16562 1 16585
mp 15587 16586 1836
mp 16506 16542 16587
mp 16534 16588 1836
mp 373 16530 16589
= 179 15527
imp 16591 89
all 16592
imp 16593 89
imp 7794 16416
imp 16594 16595
all 16596
all 16597
imp 16598 89
all 16599
imp 16600 89
spec 16599 1 1836
= 5 374
imp 16603 89
= 675 529
imp 16605 89
all 16606
imp 16607 89
* 293 700
s 16609
= 7 16610
imp 16611 89
all 16612
imp 16613 89
* 1 16610
+ 16615 5
= 522 16616
imp 16617 89
all 16618
imp 16619 89
imp 16620 89
imp 16614 16621
imp 16622 89
= 137 16616
imp 16624 89
all 16625
imp 16626 89
imp 16627 89
imp 16614 16628
imp 16629 89
imp 16623 16630
imp 16608 16631
= 374 7721
imp 16633 89
all 16634
imp 16635 89
imp 16636 89
imp 7719 16637
imp 16638 89
imp 16454 16639
imp 15912 16640
all 16641
spec 16642 5 1836
spec 16632 1 16643
mp 693 16644 1836
imp 7773 16623
imp 16608 16646
imp 13383 16454
imp 15912 16648
all 16649
spec 16650 5 1836
spec 16647 1 16651
mp 693 16652 1836
mp 7728 16653 1836
mp 16150 16645 16654
intro 16655
= 25 522
imp 16657 89
all 16658
imp 16659 89
imp 7135 89
imp 16661 2592
imp 131 16662
spec 220 5 1836
spec 16663 374 16664
spec 7067 374 7068
mp 16359 16666 1836
mp 16660 16665 16667
mp 16604 16668 1836
mp 693 16656 16669
mp 16037 1836 16670
intro 16671
* 6 700
s 16673
= 179 16674
imp 16675 89
all 16676
imp 16677 89
* 1 16674
+ 16679 17
= 137 16680
imp 16681 89
all 16682
imp 16683 89
imp 16684 89
imp 16678 16685
imp 16686 89
subst 7222 5 374 1836 7224
* 6252 998
s 16689
= 7 16690
imp 16691 89
all 16692
imp 16693 89
* 1 16690
+ 16695 5
= 1001 16696
imp 16697 89
all 16698
imp 16699 89
imp 16700 89
imp 16694 16701
imp 16702 89
* 15527 700
s 16704
= 7 16705
imp 16706 89
all 16707
imp 16708 89
* 1 16705
+ 16710 5
= 137 16711
imp 16712 89
all 16713
imp 16714 89
imp 16715 89
imp 16709 16716
imp 16717 89
= 572 16690
imp 16719 89
all 16720
imp 16721 89
+ 16695 137
= 1001 16723
imp 16724 89
all 16725
imp 16726 89
imp 16727 89
imp 16722 16728
imp 16729 89
* 15527 1001
s 16731
= 4100 16732
imp 16733 89
all 16734
imp 16735 89
* 1 16732
+ 16737 374
= 1008 16738
imp 16739 89
all 16740
imp 16741 89
imp 16742 89
imp 16736 16743
imp 16744 89
= 7 16732
imp 16746 89
all 16747
imp 16748 89
+ 16737 5
= 1008 16750
imp 16751 89
all 16752
imp 16753 89
imp 16754 89
imp 16749 16755
imp 16756 89
imp 16757 7610
imp 16745 16758
s 700
* 16760 1008
s 16761
= 179 16762
imp 16763 89
all 16764
imp 16765 89
* 1 16762
+ 16767 17
= 2126 16768
imp 16769 89
all 16770
imp 16771 89
imp 16772 89
imp 16766 16773
imp 16774 89
= 7 16762
imp 16776 89
all 16777
imp 16778 89
+ 16767 5
= 2126 16780
imp 16781 89
all 16782
imp 16783 89
imp 16784 89
imp 16779 16785
imp 16786 89
imp 16787 114
imp 16775 16788
all 16789
= 179 13415
imp 16791 89
all 16792
imp 16793 89
+ 13420 17
= 2257 16795
imp 16796 89
all 16797
imp 16798 89
imp 16799 89
imp 16794 16800
imp 16801 89
imp 13428 114
imp 16802 16803
all 16804
all 16805
= 2372 472
imp 16807 89
all 16808
imp 16809 89
imp 16810 89
imp 470 16811
imp 16812 89
= 2372 627
imp 16814 89
all 16815
imp 16816 89
imp 16817 89
imp 626 16818
imp 16819 89
imp 16820 114
imp 16813 16821
all 16822
all 16823
all 16824
spec 640 998 1836
spec 16825 700 16826
spec 16806 374 16827
spec 16790 122 16828
spec 16759 1 16829
mp 16730 16830 1836
mp 16703 16831 1836
subst 16718 122 1 16832 1836
intro 16833
* 6 1001
s 16835
= 179 16836
imp 16837 89
all 16838
imp 16839 89
* 1 16836
+ 16841 17
= 1008 16842
imp 16843 89
all 16844
imp 16845 89
imp 16846 89
imp 16840 16847
imp 16848 89
= 1 522
subst 16850 374 5 16688 14554
subst 16849 5 374 16851 1836
mp 16703 16834 16852
subst 16687 374 5 16688 16853
mp 16037 1836 16854
intro 16855
mp 16604 16672 16856
intro 16857
dne 16858
intro 16859
intro 16860
gen 16861
gen 16862
mp 16363 16602 16863
intro 16864
intro 16865
mp 16382 1836 1836
intro 16867
intro 16868
mp 16384 1836 16869
intro 16870
dne 16871
mp 16382 16866 16872
intro 16873
mp 16378 1836 1836
intro 16875
intro 16876
mp 16384 1836 16877
intro 16878
dne 16879
mp 16378 16874 16880
intro 16881
mp 16385 16882 1836
mp 16601 1836 16883
intro 16884
gen 16885
mp 16387 16590 16886
intro 16887
dne 16888
mp 16366 1836 16889
intro 16890
gen 16891
mp 16345 16355 16892
intro 16893
dne 16894
mp 16343 1836 16895
intro 16896
gen 16897
mp 16261 16332 16898
intro 16899
dne 16900
intro 16901
imp 196 118
imp 5410 16903
spec 134 203 16521
spec 16904 17 16905
spec 112 1 1836
mp 112 16906 16907
mp 433 16908 1836
mp 274 16902 16909
intro 16910
intro 16911
gen 16912
mp 16285 16331 16913
mp 16264 16272 16914
intro 16915
intro 16916
intro 16917
gen 16918
gen 16919
gen 16920
gen 16921
mp 674 16251 16922
intro 16923
+ 480 5
= 16925 374
imp 16926 89
all 16927
imp 16928 89
imp 16929 89
imp 626 16930
imp 16931 89
+ 480 17
= 16933 374
imp 16934 89
all 16935
imp 16936 89
imp 16937 89
imp 470 16938
imp 16939 89
= 675 771
imp 16941 89
all 16942
imp 16943 89
* 771 1
+ 16945 122
= 16946 522
imp 16947 89
all 16948
imp 16949 89
imp 16950 89
imp 16944 16951
imp 16952 89
+ 16945 5
= 16954 522
imp 16955 89
all 16956
imp 16957 89
imp 16958 89
imp 775 16959
imp 16960 89
imp 16961 7135
imp 16953 16962
* 15601 1
+ 16964 17
= 16965 529
imp 16966 89
all 16967
imp 16968 89
imp 16969 89
imp 16394 16970
imp 16971 89
+ 16964 5
= 16973 529
imp 16974 89
all 16975
imp 16976 89
imp 16977 89
imp 15605 16978
imp 16979 89
imp 16980 114
imp 16972 16981
all 16982
= 597 700
imp 16984 89
all 16985
imp 16986 89
imp 16987 89
imp 596 16988
imp 16989 89
= 299 700
imp 16991 89
all 16992
imp 16993 89
imp 16994 89
imp 297 16995
imp 16996 89
imp 16997 114
imp 16990 16998
all 16999
all 17000
spec 616 137 1836
spec 17001 312 17002
spec 16983 5 17003
spec 16963 1 17004
imp 784 16961
* 524 1
+ 17007 5
= 17008 529
imp 17009 89
all 17010
imp 17011 89
imp 17012 89
imp 528 17013
imp 17014 89
imp 538 17015
all 17016
= 700 328
imp 17018 89
all 17019
imp 17020 89
imp 17021 89
imp 317 17022
imp 17023 89
= 319 700
imp 17025 89
all 17026
imp 17027 89
imp 17028 89
imp 317 17029
imp 17030 89
imp 17024 17031
all 17032
all 17033
spec 621 137 1836
spec 17034 122 17035
spec 17017 17 17036
spec 17006 5 17037
mp 479 17038 1836
mp 16940 17005 17039
spec 17006 1 17037
mp 634 17041 1836
mp 16932 17040 17042
intro 17043
intro 17044
gen 17045
gen 17046
gen 17047
gen 17048
gen 17049
mp 641 16924 17050
intro 17051
mp 317 1836 1836
intro 17053
intro 17054
mp 334 1836 17055
intro 17056
dne 17057
mp 317 1836 17058
mp 332 1836 1836
intro 17060
intro 17061
mp 334 1836 17062
intro 17063
dne 17064
spec 16935 1 1836
* 438 5
+ 17067 17
= 17068 1
= 1 374
subst 17070 137 328 1836 11127
= 17068 42
= 480 471
spec 66 313 1836
spec 17073 1 17074
refl 319
law 17076
subst 17072 318 327 17075 17077
subst 17069 328 137 17071 17078
mp 320 17066 17079
intro 17080
mp 16937 1836 17081
intro 17082
gen 17083
mp 331 17065 17084
intro 17085
dne 17086
mp 323 17059 17087
intro 17088
intro 17089
gen 17090
gen 17091
gen 17092
gen 17093
mp 622 17052 17094
intro 17095
imp 583 89
all 17097
= 122 17
+ 578 17
= 579 17100
= 4065 2683
= 137 122
imp 17102 17103
= 4556 13
= 374 5
imp 17105 17106
all 17107
spec 46 122 1836
spec 17108 17 17109
spec 17104 578 17110
* 573 17
+ 17112 137
= 17113 1
* 573 1
+ 17115 122
+ 17112 122
= 17116 17117
= 675 573
imp 17119 89
all 17120
imp 17121 89
= 572 6252
imp 17123 89
all 17124
imp 17125 89
+ 15774 122
= 17127 522
+ 17115 137
= 17129 522
imp 17130 214
imp 17128 17131
imp 17126 17132
= 4100 15527
imp 17134 89
all 17135
imp 17136 89
+ 15894 137
= 17138 529
* 6252 1
+ 17140 374
= 17141 529
imp 17142 214
imp 17139 17143
imp 17137 17144
all 17145
= 6253 16760
imp 17147 89
all 17148
imp 17149 89
+ 16086 374
= 17151 700
* 15527 1
+ 17153 17
= 17154 700
imp 17155 214
imp 17152 17156
imp 17150 17157
all 17158
all 17159
s 998
= 572 17161
imp 17162 89
all 17163
imp 17164 89
* 16760 5
+ 17166 122
= 17167 998
* 16760 1
+ 17169 17
= 17170 998
imp 17171 214
imp 17168 17172
imp 17165 17173
all 17174
all 17175
all 17176
= 579 1001
= 582 1001
imp 17179 214
imp 17178 17180
imp 577 17181
all 17182
all 17183
all 17184
all 17185
spec 591 374 1836
spec 17186 137 17187
spec 17177 17 17188
spec 17160 122 17189
spec 17146 1 17190
spec 17133 5 17191
mp 17122 17192 1836
mp 583 17193 1836
mp 580 17194 1836
mp 118 7207 17195
= 4100 6252
imp 17197 89
all 17198
imp 17199 89
= 17113 522
= 17116 522
imp 17202 274
imp 17201 17203
imp 17200 17204
= 6253 15527
imp 17206 89
all 17207
imp 17208 89
+ 15894 374
= 17210 529
+ 17140 137
= 17212 529
imp 17213 214
imp 17211 17214
imp 17209 17215
all 17216
= 15528 16760
imp 17218 89
all 17219
imp 17220 89
+ 16086 522
= 17222 700
imp 17223 17156
imp 17221 17224
all 17225
all 17226
spec 17177 122 17188
spec 17227 17 17228
spec 17217 5 17229
spec 17205 1 17230
mp 577 17231 1836
mp 580 17232 1836
mp 583 17233 1836
mp 214 17196 17234
subst 7222 5 1 17235 7224
subst 6767 1 5 17236 6855
refl 17100
law 17238
subst 17118 5 1 17237 17239
= 1 17127
refl 582
law 17242
subst 17241 582 374 1836 17243
subst 14549 582 17100 17240 17244
subst 17114 374 17100 17245 1836
mp 17101 17111 17246
mp 17099 1836 17247
intro 17248
gen 17249
mp 17098 1836 17250
intro 17251
dne 17252
mp 37 1836 17253
intro 17254
gen 17255
mp 600 1836 17256
intro 17257
dne 17258
intro 17259
mp 608 1836 1836
intro 17261
intro 17262
mp 610 1836 17263
intro 17264
dne 17265
mp 608 17260 17266
intro 17267
mp 297 1836 1836
intro 17269
intro 17270
mp 610 1836 17271
intro 17272
dne 17273
mp 297 17268 17274
intro 17275
mp 611 17276 1836
intro 17277
mp 601 1836 1836
intro 17279
intro 17280
mp 603 1836 17281
intro 17282
dne 17283
mp 601 17278 17284
intro 17285
mp 596 1836 1836
intro 17287
intro 17288
mp 603 1836 17289
intro 17290
dne 17291
mp 596 17286 17292
intro 17293
mp 604 17294 1836
intro 17295
intro 17296
gen 17297
gen 17298
gen 17299
gen 17300
mp 617 17096 17301
intro 17302
s 17113
+ 17304 1
= 17305 17113
imp 17306 89
all 17307
imp 17308 89
spec 191 579 1836
+ 17127 1
= 17311 17113
imp 17312 89
all 17313
imp 17314 89
= 17305 17127
imp 17316 89
all 17317
imp 17318 89
* 6252 122
+ 17320 374
s 17321
+ 17322 1
* 6252 17
+ 17324 137
= 17323 17325
imp 17326 89
all 17327
imp 17328 89
+ 17325 1
= 17330 5
imp 17331 89
all 17332
imp 17333 89
= 17323 5
imp 17335 89
all 17336
imp 17337 89
imp 17334 17338
imp 17329 17339
* 15527 137
+ 17341 522
s 17342
+ 17343 1
= 17344 17
imp 17345 89
all 17346
imp 17347 89
= 17344 5
imp 17349 89
all 17350
imp 17351 89
imp 118 17352
imp 17348 17353
all 17354
s 579
spec 135 17356 1836
spec 17355 582 17357
spec 17340 579 17358
+ 17112 573
+ 17360 1
= 17361 17127
imp 17362 89
all 17363
imp 17364 89
= 17305 17360
imp 17366 89
all 17367
imp 17368 89
+ 17320 6252
= 17323 17370
imp 17371 89
all 17372
imp 17373 89
+ 17370 1
= 17375 5
imp 17376 89
all 17377
imp 17378 89
imp 17379 17338
imp 17374 17380
+ 578 571
spec 17355 17382 17357
spec 17381 582 17383
+ 17112 571
+ 17385 1
= 17386 17360
imp 17387 89
all 17388
imp 17389 89
= 17305 17385
imp 17391 89
all 17392
imp 17393 89
+ 17320 573
= 17323 17395
imp 17396 89
all 17397
imp 17398 89
+ 17395 1
= 17400 5
imp 17401 89
all 17402
imp 17403 89
imp 17404 17338
imp 17399 17405
+ 578 293
spec 17355 17407 17357
spec 17406 17382 17408
= 17356 17407
= 17304 1
imp 17411 17338
spec 120 17356 1836
spec 17412 17407 17413
= 1 17385
addS 578 122
law 17416
refl 17407
law 17418
subst 17415 17407 17356 17417 17419
mp 17410 17414 17420
mp 17394 17409 17421
+ 17112 1
= 17423 17112
imp 17424 89
all 17425
imp 17426 89
+ 17320 1
= 17428 17320
imp 17429 89
all 17430
imp 17431 89
+ 17320 5
= 17400 17433
imp 17434 89
all 17435
imp 17436 89
imp 4108 17437
imp 17432 17438
+ 17341 1
= 17440 17341
imp 17441 89
all 17442
imp 17443 89
+ 17341 17
+ 17445 1
+ 17341 5
= 17446 17447
imp 17448 89
all 17449
imp 17450 89
imp 118 17451
imp 17444 17452
all 17453
* 16760 374
+ 17455 1
= 17456 122
imp 17457 89
all 17458
imp 17459 89
+ 17455 17
+ 17461 1
= 17462 145
imp 17463 89
all 17464
imp 17465 89
imp 118 17466
imp 17460 17467
all 17468
all 17469
spec 154 578 1836
spec 17470 578 17471
spec 17454 293 17472
spec 17439 571 17473
spec 102 578 1836
mp 17427 17474 17475
mp 577 17476 1836
mp 17390 17422 17477
mp 17369 17384 17478
+ 15774 1
= 17480 17127
imp 17481 89
all 17482
imp 17483 89
= 17361 15774
imp 17485 89
all 17486
imp 17487 89
= 17375 17324
imp 17489 89
all 17490
imp 17491 89
+ 17324 1
= 17493 5
imp 17494 89
all 17495
imp 17496 89
imp 17497 17379
imp 17492 17498
+ 17341 15527
+ 17500 1
= 17501 17
imp 17502 89
all 17503
imp 17504 89
= 17501 5
imp 17506 89
all 17507
imp 17508 89
imp 118 17509
imp 17505 17510
all 17511
spec 135 17382 1836
spec 17512 581 17513
spec 17499 582 17514
* 573 178
+ 17516 1
= 17517 15774
imp 17518 89
all 17519
imp 17520 89
= 17361 17516
imp 17522 89
all 17523
imp 17524 89
* 6252 293
= 17375 17526
imp 17527 89
all 17528
imp 17529 89
+ 17526 1
= 17531 5
imp 17532 89
all 17533
imp 17534 89
imp 17535 17379
imp 17530 17536
* 571 6
spec 17512 17538 17513
spec 17537 581 17539
= 17382 17538
= 17360 1
imp 17542 17379
spec 120 17382 1836
spec 17543 17538 17544
= 1 17516
mulS 571 5
law 17547
refl 17538
law 17549
subst 17546 17538 17382 17548 17550
mp 17541 17545 17551
mp 17525 17540 17552
= 4100 573
imp 17554 89
all 17555
imp 17556 89
= 6253 6252
imp 17558 89
all 17559
imp 17560 89
= 17531 15894
imp 17562 89
all 17563
imp 17564 89
imp 2592 17565
imp 17561 17566
= 15528 15527
imp 17568 89
all 17569
imp 17570 89
* 15527 17
+ 17572 1
= 17573 16086
imp 17574 89
all 17575
imp 17576 89
imp 118 17577
imp 17571 17578
all 17579
+ 16760 1
= 17581 122
imp 17582 89
all 17583
imp 17584 89
* 16760 17
+ 17586 1
= 17587 158
imp 17588 89
all 17589
imp 17590 89
imp 118 17591
imp 17585 17592
all 17593
all 17594
spec 167 571 1836
spec 17595 571 17596
spec 17580 6 17597
spec 17567 1 17598
spec 102 571 1836
mp 17557 17599 17600
mp 196 17601 1836
mp 17521 17553 17602
mp 17488 17515 17603
= 582 582
spec 17482 17 1836
mp 17605 17606 17243
intro 17607
mp 17484 17604 17608
mp 17365 17479 17609
mp 17319 17359 17610
= 582 579
= 17127 1
imp 17613 17334
spec 120 582 1836
spec 17614 579 17615
= 1 17113
refl 579
law 17618
subst 17617 579 374 1836 17619
subst 17613 374 579 17620 1836
mp 17612 17616 17621
mp 17315 17611 17622
mp 17309 17310 17623
intro 17624
mp 196 17625 15726
intro 17626
dne 17627
intro 17628
intro 17629
intro 17630
gen 17631
gen 17632
gen 17633
gen 17634
gen 17635
gen 17636
mp 592 17303 17637
intro 17638
imp 6767 89
spec 220 1 1836
spec 219 5 17641
mp 214 17642 10717
imp 7135 131
spec 120 5 1836
spec 17644 1 17645
subst 6767 1 5 1836 6855
mp 114 17646 17647
mp 118 1836 17648
intro 17649
mp 17640 17643 17650
intro 17651
gen 17652
gen 17653
mp 570 17639 17654
intro 17655
+ 5 327
= 17657 137
spec 16516 327 1836
* 5 438
+ 17 17660
= 17661 1
spec 7387 327 7388
subst 17662 328 137 17071 17663
mp 17658 17659 17664
intro 17665
mp 16518 1836 17666
intro 17667
gen 17668
mp 331 17065 17669
intro 17670
dne 17671
intro 17672
gen 17673
gen 17674
gen 17675
gen 17676
mp 567 17656 17677
intro 17678
* 6 374
s 17680
* 17681 1
* 771 17
s 17683
= 17682 17684
imp 17685 89
all 17686
imp 17687 89
imp 7055 17688
all 17689
imp 17690 89
all 17691
imp 214 378
imp 239 17693
all 17694
* 6 522
s 17696
* 17697 1
* 15574 17
s 17699
= 17698 17700
imp 17701 89
all 17702
imp 17703 89
imp 433 17704
all 17705
imp 17706 89
all 17707
imp 17708 89
imp 17695 17709
imp 369 17710
spec 452 17 1836
spec 17711 5 17712
mp 503 17713 1836
mp 510 17714 1836
+ 776 122
= 5 17716
imp 17717 89
all 17718
imp 17719 89
imp 17720 89
imp 16944 17721
imp 17722 89
imp 709 16037
imp 693 17724
all 17725
all 17726
imp 17727 89
imp 17723 17728
imp 17729 89
imp 17730 89
all 17731
imp 17732 89
s 17067
* 437 374
+ 17735 17
* 17734 17736
+ 374 17737
= 17738 472
imp 17739 89
all 17740
imp 17741 89
imp 17742 89
imp 470 17743
imp 17744 89
* 15601 122
s 17746
* 15600 529
+ 17748 137
* 17747 17749
+ 529 17750
= 17751 531
imp 17752 89
all 17753
imp 17754 89
imp 17755 89
imp 528 17756
imp 17757 89
imp 538 17758
imp 521 17759
all 17760
all 17761
imp 17762 89
imp 17745 17763
imp 17764 89
s 318
* 312 137
+ 17767 5
* 17766 17768
+ 137 17769
spec 17731 17770 1836
= 25 437
imp 17772 89
all 17773
imp 17774 89
imp 131 7066
spec 185 5 1836
spec 17776 312 17777
= 138 437
imp 17779 89
all 17780
imp 17781 89
imp 2641 131
imp 8857 17783
spec 5419 122 5420
spec 17784 312 17785
mp 8843 17786 1836
* 51 137
+ 17788 1
= 17789 437
imp 17790 89
all 17791
imp 17792 89
= 138 17788
imp 17794 89
all 17795
imp 17796 89
* 51 374
= 2633 17798
imp 17799 89
all 17800
imp 17801 89
+ 17798 1
= 17803 5
imp 17804 89
all 17805
imp 17806 89
imp 17807 2641
imp 17802 17808
= 4497 17
imp 17810 89
all 17811
imp 17812 89
imp 118 11102
imp 17813 17814
all 17815
spec 135 122 1836
spec 17816 15098 17817
spec 17809 312 17818
= 122 15098
spec 7611 15098 7612
= 1 17788
spec 56 122 1836
refl 15098
law 17824
subst 17822 15098 122 17823 17825
mp 17820 17821 17826
mp 17797 17819 17827
= 226 293
imp 17829 89
all 17830
imp 17831 89
= 226 571
imp 17833 89
all 17834
imp 17835 89
= 17803 578
imp 17837 89
all 17838
imp 17839 89
imp 2641 17840
imp 17836 17841
= 226 573
imp 17843 89
all 17844
imp 17845 89
+ 15096 1
= 17847 15774
imp 17848 89
all 17849
imp 17850 89
imp 118 17851
imp 17846 17852
all 17853
= 17847 158
imp 17855 89
all 17856
imp 17857 89
imp 118 17858
imp 503 17859
all 17860
all 17861
spec 167 51 1836
spec 17862 178 17863
spec 17854 122 17864
spec 17842 122 17865
spec 230 17 1836
mp 17832 17866 17867
mp 6352 17868 6370
mp 17793 17828 17869
mp 17782 17787 17870
mp 17775 17778 17871
mp 470 1836 17872
* 1 17768
+ 17874 137
* 17875 313
+ 17876 5
= 17770 17877
spec 17740 17875 1836
s 480
* 17880 17736
+ 374 17881
* 1 17736
+ 17883 374
* 17884 438
+ 17885 17
= 17882 17886
s 16945
* 770 522
+ 17889 5
* 17888 17890
+ 522 17891
* 1 17890
+ 17893 522
* 17894 771
+ 17895 5
= 17892 17896
all 17897
s 16964
* 15600 17
+ 17900 5
* 17899 17901
+ 17 17902
* 1 17901
+ 17904 17
* 17905 15601
+ 17906 5
= 17903 17907
all 17908
all 17909
spec 465 312 1836
spec 17910 137 17911
spec 17898 5 17912
spec 17887 1 17913
mp 17878 17879 17914
intro 17915
mp 17742 17873 17916
intro 17917
mp 17745 1836 17918
= 17007 17750
imp 17920 89
all 17921
imp 17922 89
= 700 16440
imp 17924 89
all 17925
imp 17926 89
imp 17927 89
imp 16438 17928
imp 17929 89
* 16434 1
= 17931 5
imp 17932 89
all 17933
imp 17934 89
= 990 16440
imp 17936 89
all 17937
imp 17938 89
imp 17939 89
imp 16438 17940
imp 17941 89
imp 17935 17942
imp 17930 17943
+ 17889 122
* 17684 17945
* 571 700
s 17947
= 179 17948
imp 17949 89
all 17950
imp 17951 89
* 1 17948
+ 17953 17
= 998 17954
imp 17955 89
all 17956
imp 17957 89
imp 17958 89
imp 17952 17959
imp 17960 89
* 17948 1
= 17962 5
imp 17963 89
all 17964
imp 17965 89
= 2110 17954
imp 17967 89
all 17968
imp 17969 89
imp 17970 89
imp 17952 17971
imp 17972 89
imp 17966 17973
imp 17961 17974
all 17975
= 179 7694
imp 17977 89
all 17978
imp 17979 89
+ 7699 17
= 1001 17981
imp 17982 89
all 17983
imp 17984 89
imp 17985 89
imp 17980 17986
imp 17987 89
* 7694 1
= 17989 5
imp 17990 89
all 17991
imp 17992 89
= 2241 17981
imp 17994 89
all 17995
imp 17996 89
imp 17997 89
imp 17980 17998
imp 17999 89
imp 17993 18000
imp 17988 18001
all 18002
all 18003
= 1008 472
imp 18005 89
all 18006
imp 18007 89
imp 18008 89
imp 470 18009
imp 18010 89
= 3027 472
imp 18012 89
all 18013
imp 18014 89
imp 18015 89
imp 470 18016
imp 18017 89
imp 484 18018
imp 18011 18019
all 18020
all 18021
all 18022
spec 498 522 1836
spec 18023 374 18024
spec 18004 5 18025
spec 17976 1 18026
spec 17944 17946 18027
mp 538 18028 1836
= 17007 17747
imp 18030 89
all 18031
imp 18032 89
* 6252 529
s 18034
* 18035 137
s 18036
= 17931 18037
imp 18038 89
all 18039
imp 18040 89
* 18037 5
= 17931 18042
imp 18043 89
all 18044
imp 18045 89
imp 18041 18046
= 17962 17
imp 18048 89
all 18049
imp 18050 89
= 17962 69
imp 18052 89
all 18053
imp 18054 89
imp 18051 18055
all 18056
spec 259 17681 1836
spec 18057 17684 18058
spec 18047 17945 18059
= 7 522
imp 18061 89
all 18062
imp 18063 89
* 6 529
s 18065
* 18066 1
= 18067 18037
imp 18068 89
all 18069
imp 18070 89
imp 18064 18071
spec 18072 5 1836
mp 521 18073 1836
mp 18033 18060 18074
mp 17923 18029 18075
intro 18076
intro 18077
gen 18078
gen 18079
mp 17762 17919 18080
intro 18081
mp 17765 17771 18082
intro 18083
mp 17733 1836 18084
intro 18085
gen 18086
mp 17692 17715 18087
intro 18088
dne 18089
intro 18090
intro 18091
intro 18092
gen 18093
gen 18094
gen 18095
gen 18096
mp 562 17679 18097
intro 18098
mp 470 1836 1836
intro 18100
intro 18101
mp 478 1836 18102
intro 18103
dne 18104
mp 470 1836 18105
mp 476 1836 1836
intro 18107
intro 18108
mp 478 1836 18109
intro 18110
dne 18111
= 940 17716
imp 18113 89
all 18114
imp 18115 89
= 16945 17
imp 18117 89
all 18118
+ 15606 137
= 7645 18120
imp 18121 89
all 18122
imp 18123 89
* 8 771
+ 18125 122
= 940 18126
spec 18122 8 1836
* 18 15601
+ 18129 137
= 2683 18130
* 5 771
+ 18132 122
= 1 529
refl 522
law 18135
subst 18134 522 18133 1836 18136
* 17 15601
+ 18138 137
+ 18139 1
= 18140 18130
* 15601 5
= 1 18142
refl 16945
law 18144
subst 18143 16945 17 1836 18145
subst 6868 17 16945 18146 6870
+ 18139 18142
= 18148 1
* 1 14726
* 5 14726
+ 13856 122
+ 18151 18152
+ 5 18153
+ 13934 18154
+ 18150 18155
+ 1 18156
= 1 18130
= 18130 1
+ 18151 13856
+ 5 18160
+ 13934 18161
+ 18150 18162
+ 1 18163
+ 18164 122
* 5 15016
* 17 15016
+ 18167 9587
+ 17 18168
+ 9738 18169
+ 18166 18170
+ 5 18171
+ 18172 137
= 18173 1
+ 18163 122
+ 1 18175
+ 18171 137
+ 5 18177
= 18178 8
= 18177 1
+ 18162 122
+ 18150 18181
+ 18170 137
+ 18166 18183
+ 18166 1
= 18184 18185
= 18183 1
+ 18161 122
+ 13934 18188
+ 18169 137
+ 9738 18190
+ 9738 1
= 18191 18192
= 18190 1
+ 18160 122
+ 5 18195
+ 18168 137
+ 17 18197
= 18198 25
+ 18168 1
+ 9587 1
+ 18167 18201
= 18200 18202
* 522 529
* 122 18204
+ 18205 5
+ 18206 1
+ 18205 8
= 18207 18208
all 18209
spec 23 18151 1836
spec 18210 13856 18211
spec 18203 122 18212
refl 18196
law 18214
subst 18199 18195 18153 18213 18215
+ 18169 1
+ 17 18200
= 18217 18218
spec 5343 18160 5344
spec 18219 122 18220
subst 18194 18196 18154 18216 18221
refl 18189
law 18223
subst 18193 18188 18154 18222 18224
+ 18170 1
+ 9738 18217
= 18226 18227
+ 9740 5
+ 18229 1
+ 9740 8
= 18230 18231
all 18232
spec 23 13934 1836
spec 18233 18161 18234
spec 18228 122 18235
subst 18187 18189 18155 18225 18236
refl 18182
law 18238
subst 18186 18181 18155 18237 18239
+ 18171 1
+ 18166 18226
= 18241 18242
* 17 18204
+ 18244 5
+ 18245 1
+ 18244 8
= 18246 18247
all 18248
spec 23 18150 1836
spec 18249 18162 18250
spec 18243 122 18251
subst 18180 18182 18156 18240 18252
refl 18176
law 18254
subst 18179 18175 18156 18253 18255
+ 18172 1
+ 5 18241
= 18257 18258
spec 22 18163 4522
spec 18259 122 18260
subst 18174 18176 18157 18256 18261
= 18130 4065
= 18129 1
+ 14726 374
+ 51 18265
* 13 18266
+ 15016 522
+ 51 18268
* 2617 18269
= 18270 1
+ 18150 13934
+ 1 18272
+ 18273 18161
+ 18166 9738
+ 5 18275
+ 18276 18169
= 18277 1
+ 18272 18161
+ 1 18279
+ 18275 18169
+ 5 18281
= 18282 8
+ 18275 1
+ 18166 18192
= 18284 18285
spec 18249 13934 18250
spec 18286 18161 18287
refl 18280
law 18289
subst 18283 18279 18163 18288 18290
+ 18276 1
+ 5 18284
= 18292 18293
spec 22 18272 4522
spec 18294 18161 18295
subst 18278 18280 18164 18291 18296
* 1 18266
* 5 18266
+ 18298 18299
* 5 18269
* 17 18269
+ 18301 18302
= 18303 1
+ 18273 18299
+ 18276 18302
= 18306 18292
= 18302 1
* 5 18265
+ 8965 18309
* 17 18268
+ 6473 18311
= 18312 1
+ 5 18309
+ 17 18311
= 18315 25
+ 15016 1
* 17 18317
+ 18167 70
= 18318 18319
* 122 8
+ 158 248
= 18321 18322
all 18323
spec 74 5 1836
spec 18324 14726 18325
spec 18320 374 18326
refl 18314
law 18328
subst 18316 18309 18160 18327 18329
+ 1 18311
= 18312 18331
refl 18310
law 18333
subst 18332 8965 5 8974 18334
subst 18313 18314 18161 18330 18335
* 17 226
+ 6473 70
= 18337 18338
spec 18324 51 18325
spec 18339 18265 18340
subst 18308 18310 18161 18336 18341
refl 18305
law 18343
subst 18307 18299 18161 18342 18344
+ 1 18302
= 18303 18346
= 18301 1
* 1 18265
+ 52 18349
* 5 18268
+ 8965 18351
= 18352 1
+ 1 18349
+ 5 18351
= 18355 8
* 5 18317
+ 18166 59
= 18357 18358
spec 74 1 1836
spec 73 14726 18360
spec 18359 374 18361
refl 18354
law 18363
subst 18356 18349 18272 18362 18364
+ 1 18351
= 18352 18366
spec 53 1 1836
refl 18350
law 18369
subst 18367 52 1 18368 18370
subst 18353 18354 18273 18365 18371
* 5 226
+ 8965 59
= 18373 18374
spec 73 51 18360
spec 18375 18265 18376
subst 18348 18350 18273 18372 18377
refl 18300
law 18379
subst 18347 18298 18273 18378 18380
subst 18304 18305 18274 18345 18381
* 2617 1
+ 59 70
= 18383 18384
spec 80 1 1836
spec 79 5 18386
spec 18385 18266 18387
subst 18271 18300 18274 18382 18388
subst 18271 18274 18164 18297 18389
* 13 771
* 2617 15601
= 18392 18383
= 15601 1
+ 18265 51
+ 18268 51
= 18396 1
+ 51 374
+ 14726 18398
+ 15016 226
+ 51 18317
= 18400 18401
+ 18204 8
+ 18204 1
+ 5 18404
= 18403 18405
all 18406
spec 34 14726 1836
spec 18407 51 18408
spec 18402 374 18409
+ 14726 7521
+ 15016 13606
= 18412 18317
spec 4499 51 4500
refl 18411
law 18415
subst 18413 7521 18398 18414 18416
+ 18268 1
+ 15016 4497
= 18418 18419
+ 18204 5
+ 18421 1
= 18422 18403
all 18423
spec 23 14726 1836
spec 18424 374 18425
spec 18420 51 18426
subst 18397 18411 18399 18417 18427
subst 18397 18399 18266 18410 18428
s 18265
= 1 18396
+ 18265 0
s 18432
+ 18268 0
s 18434
= 18435 203
add0 18265
law 18437
refl 18433
law 18439
subst 18436 18432 18265 18438 18440
addS 18265 0
law 18442
subst 18397 18433 18430 18441 18443
refl 18395
law 18445
subst 18431 18395 18430 18444 18446
= 15601 203
= 15600 1
* 7513 374
* 18398 522
= 18451 1
+ 374 14726
spec 4499 14726 4500
+ 17798 14726
* 51 522
+ 18456 15016
+ 1 15016
= 18457 18458
spec 56 374 1836
refl 18455
law 18461
subst 18459 17798 374 18460 18462
* 18398 1
+ 55 1472
= 18464 18465
spec 15111 137 15112
spec 18466 374 18467
subst 18452 18455 18453 18463 18468
subst 18452 18453 18265 18454 18469
= 15600 9612
= 573 1
= 1 7521
= 7521 1
+ 374 0
s 18475
= 18476 203
add0 137
law 18478
refl 6293
law 18480
subst 18477 6292 137 18479 18481
addS 137 0
law 18483
subst 18474 6293 571 18482 18484
refl 6289
law 18486
subst 18473 6289 571 18485 18487
subst 18472 6289 7513 7524 18488
refl 770
law 18490
subst 18471 571 7513 18489 18491
subst 18449 18450 18265 18470 18492
refl 771
law 18494
subst 18448 770 18265 18493 18495
subst 18394 18430 18395 18447 18496
subst 18394 18395 18266 18429 18497
refl 18391
law 18499
subst 18393 771 18266 18498 18500
= 18129 15606
refl 18125
law 18503
subst 18502 8 13 7389 18504
subst 18264 18391 18267 18501 18505
subst 18264 18267 18164 18390 18506
refl 18126
law 18508
subst 18263 18125 18164 18507 18509
subst 18159 18165 18157 18262 18510
subst 18158 18126 18157 18511 18509
+ 18154 18273
+ 9587 137
+ 18167 18514
+ 17 18515
+ 18516 18276
= 18517 1
+ 13934 18153
+ 18150 18519
+ 1 18520
+ 5 18521
+ 9738 18515
+ 18166 18523
+ 5 18524
+ 17 18525
= 18526 1
+ 5 18520
+ 1 18528
+ 17 18524
+ 5 18530
= 18531 8
= 18530 1
+ 5 18519
+ 18150 18534
+ 17 18523
+ 18166 18536
= 18537 18185
+ 17 18192
+ 9738 25
= 18539 18540
spec 7347 13934 7348
spec 18541 18153 18542
refl 18535
law 18544
subst 18538 18534 18155 18543 18545
+ 17 18185
+ 18166 25
= 18547 18548
spec 7347 18150 7348
spec 18549 18519 18550
subst 18533 18535 18156 18546 18551
refl 18529
law 18553
subst 18532 18528 18156 18552 18554
spec 32 18520 7349
subst 18527 18529 18157 18555 18556
+ 18153 18273
+ 5 18558
+ 18515 18276
+ 17 18560
= 18561 25
= 18560 1
+ 13934 18152
+ 18150 18564
+ 1 18565
+ 18151 18566
+ 9738 18514
+ 18166 18568
+ 5 18569
+ 18167 18570
= 18571 1
+ 18151 18565
+ 1 18573
+ 18167 18569
+ 5 18575
= 18576 8
= 18575 1
+ 18151 18564
+ 18150 18579
+ 18167 18568
+ 18166 18581
= 18582 18185
+ 18167 18192
+ 18167 1
+ 9738 18585
= 18584 18586
+ 18205 1
+ 5 18588
= 18208 18589
all 18590
spec 34 18151 1836
spec 18591 13934 18592
spec 18587 18152 18593
refl 18580
law 18595
subst 18583 18579 18519 18594 18596
+ 18167 18185
+ 18166 18585
= 18598 18599
spec 18591 18150 18592
spec 18600 18564 18601
subst 18578 18580 18520 18597 18602
refl 18574
law 18604
subst 18577 18573 18520 18603 18605
+ 18167 8
+ 5 18585
= 18607 18608
spec 18591 1 18592
spec 18609 18565 18610
subst 18572 18574 18521 18606 18611
+ 18152 18273
+ 18151 18613
+ 18514 18276
+ 18167 18615
= 18616 18585
= 18615 1
+ 13934 122
+ 18150 18619
+ 1 18620
+ 13856 18621
+ 9738 137
+ 18166 18623
+ 5 18624
+ 9587 18625
= 18626 1
+ 13856 18620
+ 1 18628
+ 9587 18624
+ 5 18630
= 18631 8
= 18630 1
+ 13856 18619
+ 18150 18634
+ 9587 18623
+ 18166 18636
= 18637 18185
+ 9587 18192
+ 9738 18201
= 18639 18640
+ 9656 8
+ 9656 1
+ 5 18643
= 18642 18644
all 18645
spec 34 13856 1836
spec 18646 13934 18647
spec 18641 122 18648
refl 18635
law 18650
subst 18638 18634 18564 18649 18651
+ 9587 18185
+ 18166 18201
= 18653 18654
spec 18646 18150 18647
spec 18655 18619 18656
subst 18633 18635 18565 18652 18657
refl 18629
law 18659
subst 18632 18628 18565 18658 18660
+ 9587 8
+ 5 18201
= 18662 18663
spec 18646 1 18647
spec 18664 18620 18665
subst 18627 18629 18566 18661 18666
+ 122 18273
+ 13856 18668
+ 137 18276
+ 9587 18670
= 18671 18201
= 18670 1
+ 122 18272
+ 1 18674
+ 137 18275
+ 5 18676
= 18677 8
= 18676 1
+ 122 13934
+ 18150 18680
+ 137 9738
+ 18166 18682
= 18683 18185
spec 4066 13934 4067
refl 18681
law 18686
subst 18684 18680 18619 18685 18687
+ 137 18185
+ 18166 138
= 18689 18690
spec 4563 18150 4564
spec 18691 13934 18692
subst 18679 18681 18620 18688 18693
refl 18675
law 18695
subst 18678 18674 18620 18694 18696
spec 4560 18272 4565
subst 18673 18675 18621 18697 18698
refl 18669
law 18700
subst 18672 18668 18621 18699 18701
+ 18514 1
+ 9587 138
= 18703 18704
+ 9656 5
+ 18706 1
= 18707 18642
all 18708
spec 23 13856 1836
spec 18709 122 18710
spec 18705 18273 18711
subst 18618 18669 18622 18702 18712
subst 18618 18622 18566 18667 18713
refl 18614
law 18715
subst 18617 18613 18566 18714 18716
+ 18515 1
+ 18167 18703
= 18718 18719
spec 18210 18152 18211
spec 18720 18273 18721
subst 18563 18614 18567 18717 18722
subst 18563 18567 18521 18612 18723
refl 18559
law 18725
subst 18562 18558 18521 18724 18726
+ 18516 1
+ 17 18718
= 18728 18729
spec 5343 18153 5344
spec 18730 18273 18731
subst 18518 18559 18522 18727 18732
subst 18518 18522 18157 18557 18733
+ 18154 16945
+ 18516 18142
= 18736 18728
= 18142 1
* 18266 1
* 18269 5
= 18740 1
* 18265 1
+ 55 18742
* 51 5
* 18268 5
+ 18744 18745
= 18746 1
+ 1 18742
+ 5 18745
= 18749 8
= 18745 1
* 14726 1
+ 18752 1472
* 15016 5
+ 18754 4299
= 18755 1
+ 18150 1472
+ 18166 4299
= 18758 18185
= 4301 9612
spec 66 374 1836
spec 18760 1 18761
refl 18757
law 18763
subst 18759 1472 13934 18762 18764
= 18755 10737
= 18754 1
* 137 13934
* 374 9738
= 18769 1
* 10425 374
* 13856 1
* 5 1472
= 18772 18773
spec 85 137 9618
spec 18774 374 18775
* 1505 374
* 1470 522
= 18778 9612
refl 18777
law 18780
subst 18779 1505 10425 13937 18781
= 1 18778
* 1470 1
* 374 59
= 18784 18785
* 4299 1
* 522 59
= 18787 18788
all 18789
spec 86 137 1836
spec 18790 1 18791
spec 18786 374 18792
subst 18783 18777 18768 18793 18781
subst 18770 18777 18771 18782 18794
subst 18770 18771 18150 18776 18795
* 137 1472
* 374 4299
= 18798 1472
refl 18797
law 18800
subst 18799 1472 13934 18762 18801
* 15016 1
* 374 4301
= 18803 18804
spec 18790 374 18791
spec 18805 1 18806
subst 18767 18797 18768 18802 18807
subst 18767 18768 18150 18796 18808
refl 18753
law 18810
subst 18766 18752 18150 18809 18811
subst 18756 18757 18272 18765 18812
* 18268 1
+ 18803 4301
= 18814 18815
* 18421 1
* 18204 1
+ 18818 59
= 18817 18819
all 18820
spec 80 14726 1836
spec 18821 374 18822
spec 18816 1 18823
subst 18751 18753 18272 18813 18824
refl 18748
law 18826
subst 18750 18742 18272 18825 18827
+ 1 18745
= 18746 18829
spec 56 1 1836
refl 18743
law 18832
subst 18830 55 1 18831 18833
subst 18747 18748 18273 18828 18834
* 18269 1
+ 55 18814
= 18836 18837
spec 15111 18265 15112
spec 18838 1 18839
subst 18741 18743 18273 18835 18840
= 18142 64
subst 18842 771 18266 18498 18145
subst 18738 18739 18273 18841 18843
refl 18735
law 18845
subst 18737 16945 18273 18844 18846
+ 1 18142
= 18148 18848
= 18139 1
= 18139 4065
= 18138 1
= 18138 70
refl 18132
law 18854
subst 18853 771 18266 18498 18855
subst 18852 18299 18161 18342 18856
refl 18133
law 18858
subst 18851 18132 18161 18857 18859
subst 18850 18188 18154 18222 18860
+ 18133 16945
refl 18862
law 18863
subst 18849 18133 18154 18861 18864
subst 18149 18735 18513 18847 18865
subst 18149 18513 18157 18734 18866
subst 18149 18157 18126 18512 18867
subst 18141 16945 17 18147 18868
subst 18131 18133 522 18137 18869
mp 18127 18128 18870
intro 18871
mp 18124 1836 18872
intro 18873
gen 18874
mp 18119 1836 18875
intro 18876
dne 18877
mp 18116 1836 18878
intro 18879
gen 18880
mp 475 18112 18881
intro 18882
dne 18883
mp 489 18106 18884
intro 18885
intro 18886
intro 18887
gen 18888
gen 18889
gen 18890
gen 18891
gen 18892
mp 499 18099 18893
intro 18894
* 137 122
+ 18896 17
* 676 18897
+ 122 18898
= 18899 1
* 1 9599
* 1 932
* 122 122
* 17 18903
* 1 18904
+ 17 932
+ 5 18906
+ 18905 18907
+ 18902 18908
+ 18901 18909
+ 64 18910
* 5 18897
+ 18912 122
* 18913 571
+ 18914 17
= 1 18915
= 18915 1
+ 18905 18906
+ 18902 18918
+ 18901 18919
+ 64 18920
+ 18921 5
* 17 137
* 5 18923
* 5 957
* 137 137
* 122 18926
* 5 18927
+ 122 957
+ 18928 18929
+ 18925 18930
+ 18924 18931
+ 9743 18932
+ 18933 17
= 18934 1
+ 18920 5
+ 64 18936
+ 18932 17
+ 9743 18938
+ 9743 1
= 18939 18940
= 18938 1
+ 18919 5
+ 18901 18943
+ 18931 17
+ 18924 18945
+ 18924 1
= 18946 18947
= 18945 1
+ 18918 5
+ 18902 18950
+ 18930 17
+ 18925 18952
+ 18925 1
= 18953 18954
= 18952 1
+ 18906 5
+ 18905 18957
+ 18929 17
+ 18928 18959
+ 18928 1
= 18960 18961
= 18959 1
+ 17 15194
spec 5299 932 5302
+ 932 5
+ 17 18966
+ 957 17
+ 122 18968
= 18969 123
+ 1 957
= 15303 18971
spec 15 932 1836
spec 18972 5 18973
refl 18967
law 18975
subst 18970 18966 15194 18974 18976
+ 18929 1
+ 122 15303
= 18978 18979
spec 5316 932 5317
spec 18980 5 18981
subst 18963 18967 18964 18977 18982
subst 18963 18964 18907 18965 18983
refl 18958
law 18985
subst 18962 18957 18907 18984 18986
+ 18930 1
+ 18928 18978
= 18988 18989
* 374 374
* 137 18991
* 17 18992
+ 18993 5
+ 18994 1
+ 18993 8
= 18995 18996
all 18997
spec 23 18905 1836
spec 18998 18906 18999
spec 18990 5 19000
subst 18956 18958 18908 18987 19001
refl 18951
law 19003
subst 18955 18950 18908 19002 19004
+ 18931 1
+ 18925 18988
= 19006 19007
* 17 14726
+ 19009 5
+ 19010 1
+ 19009 8
= 19011 19012
all 19013
spec 23 18902 1836
spec 19014 18918 19015
spec 19008 5 19016
subst 18949 18951 18909 19005 19017
refl 18944
law 19019
subst 18948 18943 18909 19018 19020
+ 18932 1
+ 18924 19006
= 19022 19023
* 122 374
* 17 19025
+ 19026 5
+ 19027 1
+ 19026 8
= 19028 19029
all 19030
spec 23 18901 1836
spec 19031 18919 19032
spec 19024 5 19033
subst 18942 18944 18910 19021 19034
refl 18937
law 19036
subst 18941 18936 18910 19035 19037
+ 18933 1
+ 9743 19022
= 19039 19040
+ 18966 1
+ 932 8
= 19042 19043
all 19044
spec 23 64 1836
spec 19045 18920 19046
spec 19041 5 19047
subst 18935 18937 18911 19038 19048
= 18915 42
= 18914 1
+ 18902 17
+ 64 19052
* 19053 6285
+ 18925 122
+ 9743 19055
* 19056 7513
= 19057 1
+ 64 18901
+ 19059 18919
+ 9743 18924
+ 19061 1
+ 9743 18947
= 19062 19063
spec 19045 18901 19046
spec 19064 18919 19065
* 64 6285
* 19052 6285
+ 19067 19068
* 9743 7513
* 19055 7513
+ 19070 19071
= 19072 1
+ 19059 19068
+ 19061 19071
= 19075 19062
= 19071 1
+ 18902 18905
+ 19078 18906
+ 18925 18928
+ 19080 1
+ 18925 18961
= 19081 19082
spec 19014 18905 19015
spec 19083 18906 19084
* 18902 6285
* 17 6285
+ 19086 19087
* 18925 7513
* 122 7513
+ 19089 19090
= 19091 1
+ 19078 19087
+ 19080 19090
= 19094 19081
= 19090 1
+ 6473 932
+ 4401 957
= 19098 18971
refl 19097
law 19100
subst 19099 6473 17 6481 19101
* 122 226
+ 4401 248
= 19103 19104
* 137 8
+ 1503 1505
= 19106 19107
all 19108
spec 74 17 1836
spec 19109 51 19110
spec 19105 122 19111
subst 19096 19097 18906 19102 19112
refl 19093
law 19114
subst 19095 19087 18906 19113 19115
+ 1 19090
= 19091 19117
= 19089 1
* 18902 51
* 18902 122
+ 19120 19121
* 18925 51
* 18925 137
+ 19123 19124
= 19125 1
+ 18902 19121
+ 18925 19124
= 19128 18954
= 19124 1
* 932 122
* 1 19131
* 957 137
* 5 19133
= 19134 59
* 957 1
* 122 1505
= 19136 19137
spec 9681 122 9682
spec 19138 122 19139
refl 19132
law 19141
subst 19135 19131 18904 19140 19142
* 18925 1
* 5 19136
= 19144 19145
spec 85 932 9618
spec 19146 122 19147
subst 19130 19132 18905 19143 19148
refl 19127
law 19150
subst 19129 19121 18905 19149 19151
+ 1 19124
= 19125 19153
spec 53 18902 1836
refl 19122
law 19156
subst 19154 19120 18902 19155 19157
subst 19126 19127 19078 19152 19158
* 18925 226
+ 19123 19144
= 19160 19161
* 19009 8
* 19009 5
* 19009 1
+ 19164 19165
= 19163 19166
all 19167
spec 74 18902 1836
spec 19168 51 19169
spec 19162 122 19170
subst 19119 19122 19078 19159 19171
refl 19088
law 19173
subst 19118 19086 19078 19172 19174
subst 19092 19093 19079 19116 19175
* 19055 1
+ 19144 248
= 19177 19178
* 19010 1
+ 19165 59
= 19180 19181
all 19182
spec 80 18902 1836
spec 19183 17 19184
spec 19179 6285 19185
subst 19077 19088 19079 19176 19186
subst 19077 19079 18919 19085 19187
refl 19074
law 19189
subst 19076 19068 18919 19188 19190
+ 1 19071
= 19072 19192
= 19070 1
* 64 51
* 64 122
+ 19195 19196
* 9743 51
* 9743 137
+ 19198 19199
= 19200 1
+ 64 19196
+ 9743 19199
= 19203 18940
* 9743 1
* 5 70
= 19205 19206
spec 85 5 9618
spec 19207 122 19208
refl 19202
law 19210
subst 19204 19196 18901 19209 19211
+ 1 19199
= 19200 19213
spec 53 64 1836
refl 19197
law 19216
subst 19214 19195 64 19215 19217
subst 19201 19202 19059 19212 19218
* 9743 226
+ 19198 19205
= 19220 19221
* 932 8
* 932 5
+ 19224 9745
= 19223 19225
all 19226
spec 74 64 1836
spec 19227 51 19228
spec 19222 122 19229
subst 19194 19197 19059 19219 19230
refl 19069
law 19232
subst 19193 19067 19059 19231 19233
subst 19073 19074 19060 19191 19234
* 19056 1
+ 19205 19177
= 19236 19237
* 18966 1
+ 9745 59
= 19239 19240
all 19241
spec 80 64 1836
spec 19242 19052 19243
spec 19238 6285 19244
subst 19058 19069 19060 19235 19245
subst 19058 19060 18921 19066 19246
* 19053 293
* 19056 571
= 19249 19236
refl 19248
law 19251
subst 19250 293 6285 6314 19252
* 1 571
= 18914 19254
= 18913 1
+ 64 18902
+ 19257 17
+ 9743 18925
+ 19259 1
+ 9743 18954
= 19260 19261
spec 19045 18902 19046
spec 19262 17 19263
= 18913 2683
= 18912 1
* 1 15194
* 5 25
+ 9743 59
= 19268 19269
spec 73 5 18360
spec 19270 932 19271
= 18912 59
= 18897 1
= 18897 42
spec 10426 17 10427
refl 455
law 19277
subst 19275 358 932 19276 19278
subst 19274 18966 15194 18974 19279
refl 458
law 19281
subst 19273 455 15194 19280 19282
subst 19266 19267 19257 19272 19283
refl 459
law 19285
subst 19265 458 19257 19284 19286
subst 19256 19258 19053 19264 19287
refl 460
law 19289
subst 19255 459 19053 19288 19290
subst 19051 19248 19054 19253 19291
subst 19051 19054 18921 19247 19292
refl 461
law 19294
subst 19050 460 18921 19293 19295
subst 18917 18922 18911 19049 19296
subst 18916 461 18911 19297 19295
+ 18905 15194
+ 18902 19299
+ 18901 19300
+ 64 19301
+ 17 19302
+ 18928 15246
+ 18925 19304
+ 18924 19305
+ 9743 19306
+ 122 19307
= 19308 1
+ 17 19301
+ 64 19310
+ 122 19306
+ 9743 19312
= 19313 18940
= 19312 1
+ 17 19300
+ 18901 19316
+ 122 19305
+ 18924 19318
= 19319 18947
= 19318 1
+ 17 19299
+ 18902 19322
+ 122 19304
+ 18925 19324
= 19325 18954
= 19324 1
+ 18905 18964
+ 122 15246
+ 18928 19329
= 19330 18961
refl 19328
law 19332
subst 19331 18964 18907 18965 19333
+ 122 18961
+ 18928 123
= 19335 19336
spec 5300 18905 5301
spec 19337 15194 19338
subst 19327 19328 18908 19334 19339
refl 19323
law 19341
subst 19326 19322 18908 19340 19342
+ 122 18954
+ 18925 123
= 19344 19345
spec 5300 18902 5301
spec 19346 19299 19347
subst 19321 19323 18909 19343 19348
refl 19317
law 19350
subst 19320 19316 18909 19349 19351
+ 122 18947
+ 18924 123
= 19353 19354
spec 5300 18901 5301
spec 19355 19300 19356
subst 19315 19317 18910 19352 19357
refl 19311
law 19359
subst 19314 19310 18910 19358 19360
+ 122 18940
+ 9743 123
= 19362 19363
spec 5300 64 5301
spec 19364 19301 19365
subst 19309 19311 18911 19361 19366
= 18899 123
= 18898 1
+ 1 9502
+ 51 19370
* 19371 15194
* 5 137
+ 5 19373
+ 51 19374
* 19375 15246
= 19376 1
+ 18901 19078
+ 64 19378
+ 15194 19379
+ 18924 19080
+ 9743 19381
+ 15246 19382
= 19383 1
+ 18905 932
+ 18902 19385
+ 18901 19386
+ 64 19387
+ 5 19388
+ 18928 957
+ 18925 19390
+ 18924 19391
+ 9743 19392
+ 17 19393
= 19394 1
+ 5 19387
+ 64 19396
+ 17 19392
+ 9743 19398
= 19399 18940
= 19398 1
+ 5 19386
+ 18901 19402
+ 17 19391
+ 18924 19404
= 19405 18947
= 19404 1
+ 5 19385
+ 18902 19408
+ 17 19390
+ 18925 19410
= 19411 18954
+ 17 18961
+ 18928 25
= 19413 19414
spec 7347 18905 7348
spec 19415 932 19416
refl 19409
law 19418
subst 19412 19408 19299 19417 19419
+ 17 18954
+ 18925 25
= 19421 19422
spec 7347 18902 7348
spec 19423 19385 19424
subst 19407 19409 19300 19420 19425
refl 19403
law 19427
subst 19406 19402 19300 19426 19428
+ 17 18947
+ 18924 25
= 19430 19431
spec 7347 18901 7348
spec 19432 19386 19433
subst 19401 19403 19301 19429 19434
refl 19397
law 19436
subst 19400 19396 19301 19435 19437
+ 17 18940
+ 9743 25
= 19439 19440
spec 7347 64 7348
spec 19441 19387 19442
subst 19395 19397 19302 19438 19443
+ 932 19379
+ 5 19445
+ 957 19382
+ 17 19447
= 19448 25
= 19447 1
+ 932 19378
+ 64 19451
+ 957 19381
+ 9743 19453
= 19454 18940
= 19453 1
+ 932 19078
+ 18901 19457
+ 957 19080
+ 18924 19459
= 19460 18947
= 19459 1
+ 932 18905
+ 18902 19463
+ 957 18928
+ 18925 19465
= 19466 18954
spec 18972 18905 18973
refl 19464
law 19469
subst 19467 19463 19385 19468 19470
+ 957 18954
+ 18925 15303
= 19472 19473
+ 14726 8
+ 14726 1
+ 5 19476
= 19475 19477
all 19478
spec 34 932 1836
spec 19479 18902 19480
spec 19474 18905 19481
subst 19462 19464 19386 19471 19482
refl 19458
law 19484
subst 19461 19457 19386 19483 19485
+ 957 18947
+ 18924 15303
= 19487 19488
spec 19479 18901 19480
spec 19489 19078 19490
subst 19456 19458 19387 19486 19491
refl 19452
law 19493
subst 19455 19451 19387 19492 19494
+ 957 18940
+ 9743 15303
= 19496 19497
spec 19479 64 19480
spec 19498 19378 19499
subst 19450 19452 19388 19495 19500
refl 19446
law 19502
subst 19449 19445 19388 19501 19503
+ 15246 1
+ 17 15303
= 19505 19506
spec 5343 932 5344
spec 19507 19379 19508
subst 19384 19446 19389 19504 19509
subst 19384 19389 19302 19444 19510
* 51 15194
* 19370 15194
+ 19512 19513
* 51 15246
* 19374 15246
+ 19515 19516
= 19517 1
+ 15194 19513
+ 15246 19516
= 19520 19505
= 19516 1
+ 18901 18905
+ 19257 19523
+ 18924 18928
+ 19259 19525
= 19526 1
+ 18902 19523
+ 64 19528
+ 18925 19525
+ 9743 19530
= 19531 18940
+ 18925 18947
+ 18924 18954
= 19533 19534
+ 19009 1
+ 5 19536
= 19012 19537
all 19538
spec 34 18902 1836
spec 19539 18901 19540
spec 19535 18905 19541
refl 19529
law 19543
subst 19532 19528 19378 19542 19544
spec 19262 19523 19263
subst 19527 19529 19379 19545 19546
* 9502 15194
+ 19267 19548
* 5 15246
* 19373 15246
+ 19550 19551
= 19552 1
+ 19257 19548
+ 19259 19551
= 19555 19260
= 19551 1
* 9502 5
* 9502 932
+ 19558 19559
* 19373 17
* 19373 957
+ 19561 19562
= 19563 1
+ 18901 19559
+ 18924 19562
= 19566 18947
= 19562 1
* 122 932
* 1 19569
* 137 957
* 5 19571
= 19572 59
= 19571 1
* 358 122
* 18896 137
= 19576 10425
refl 19575
law 19578
subst 19577 358 932 19276 19579
= 1 19576
* 18896 1
* 137 248
= 19582 19583
all 18786
spec 86 122 1836
spec 19585 17 19586
spec 19584 122 19587
subst 19581 19575 19569 19588 19579
subst 19574 19575 19131 19580 19589
subst 19574 19131 18904 19140 19590
refl 19570
law 19592
subst 19573 19569 18904 19591 19593
* 19373 1
* 5 1505
= 19595 19596
spec 85 122 9618
spec 19597 932 19598
subst 19568 19570 18905 19594 19599
refl 19565
law 19601
subst 19567 19559 18905 19600 19602
+ 1 19562
= 19563 19604
= 19561 1
* 1 158
* 5 156
= 19608 59
spec 10426 5 10427
refl 19607
law 19611
subst 19609 158 9599 19610 19612
spec 19597 5 19598
subst 19606 19607 18901 19613 19614
refl 19560
law 19616
subst 19605 19558 18901 19615 19617
subst 19564 19565 19523 19603 19618
* 19373 25
+ 19561 19595
= 19620 19621
* 17 374
* 19623 8
* 19623 5
* 19623 1
+ 19625 19626
= 19624 19627
all 19628
spec 74 9502 1836
spec 19629 5 19630
spec 19622 932 19631
subst 19557 19560 19523 19619 19632
refl 19554
law 19634
subst 19556 19548 19523 19633 19635
+ 1 19551
= 19552 19637
refl 19549
law 19639
subst 19638 19267 19257 19272 19640
subst 19553 19554 19524 19636 19641
* 19374 1
+ 59 19595
= 19643 19644
spec 79 9502 18386
spec 19645 15194 19646
subst 19522 19549 19524 19642 19647
subst 19522 19524 19379 19547 19648
refl 19519
law 19650
subst 19521 19513 19379 19649 19651
+ 1 19516
= 19517 19653
= 19515 1
* 51 932
+ 18744 19656
* 51 957
+ 15096 19658
= 19659 1
+ 5 19656
+ 17 19658
= 19662 25
spec 56 932 1836
refl 19661
law 19665
subst 19663 19656 932 19664 19666
+ 1 19658
= 19659 19668
spec 56 5 1836
refl 19657
law 19671
subst 19669 18744 5 19670 19672
subst 19660 19661 15194 19667 19673
* 51 25
+ 15096 55
= 19675 19676
* 51 8
+ 18744 55
= 19678 19679
all 19680
spec 74 51 1836
spec 19681 5 19682
spec 19677 932 19683
subst 19655 19657 15194 19674 19684
refl 19514
law 19686
subst 19654 19512 15194 19685 19687
subst 19518 19519 19380 19652 19688
* 19375 1
+ 55 19643
= 19690 19691
spec 15111 19370 15112
spec 19692 15194 19693
subst 19377 19514 19380 19689 19694
subst 19377 19380 19302 19511 19695
* 19371 455
* 19375 18897
= 19698 19690
refl 19697
law 19700
subst 19699 455 15194 19280 19701
* 1 18897
= 18898 19703
= 676 1
+ 19370 51
+ 19374 51
= 19707 1
+ 51 9502
+ 1 19709
spec 7490 9502 7492
+ 9502 51
+ 1 19712
+ 19373 51
+ 5 19714
= 19715 8
+ 19373 1
+ 1 19373
= 19717 19718
spec 15 9502 1836
spec 19719 51 19720
refl 19713
law 19722
subst 19716 19712 19709 19721 19723
+ 19374 1
+ 5 19717
= 19725 19726
spec 22 9502 4522
spec 19727 51 19728
subst 19708 19713 19710 19724 19729
subst 19708 19710 19371 19711 19730
s 19370
= 1 19707
+ 19370 0
s 19734
+ 19374 0
s 19736
= 19737 203
add0 19370
law 19739
refl 19735
law 19741
subst 19738 19734 19370 19740 19742
addS 19370 0
law 19744
subst 19708 19735 19732 19743 19745
refl 19706
law 19747
subst 19733 19706 19732 19746 19748
= 676 203
= 578 1
* 6285 1
* 7513 5
= 19753 1
+ 55 248
+ 18744 1503
= 19756 1
+ 1 248
+ 5 1503
= 19759 8
refl 19758
law 19761
subst 19760 248 9502 10428 19762
+ 1 1503
= 19756 19764
refl 19755
law 19766
subst 19765 55 1 18831 19767
subst 19757 19758 19370 19763 19768
* 7513 1
+ 55 1505
= 19770 19771
spec 15111 122 15112
spec 19772 1 19773
subst 19754 19755 19370 19769 19774
= 578 64
refl 298
law 19777
subst 19776 293 6285 6314 19778
subst 19751 19752 19370 19775 19779
refl 454
law 19781
subst 19750 298 19370 19780 19782
subst 19705 19732 19706 19749 19783
subst 19705 19706 19371 19731 19784
refl 456
law 19786
subst 19704 454 19371 19785 19787
subst 19369 19697 19372 19702 19788
subst 19369 19372 19302 19696 19789
refl 457
law 19791
subst 19368 456 19302 19790 19792
subst 18900 19303 18911 19367 19793
subst 18900 18911 461 19298 19794
gen 19795
gen 19796
gen 19797
gen 19798
mp 466 18895 19799
intro 19800
imp 433 17688
all 19802
imp 19803 89
all 19804
imp 19805 89
imp 214 19806
all 19807
spec 19807 1 1836
spec 102 1 1836
mp 102 19809 19810
intro 19811
imp 297 17688
all 19813
imp 19814 89
all 19815
imp 19816 89
imp 389 19817
imp 19807 19818
all 19819
imp 2574 444
all 19821
imp 19822 89
all 19823
imp 19824 89
imp 107 19825
ind 19807
* 6 122
s 19828
* 19829 1
* 313 0
s 19831
= 19830 19832
imp 19833 89
all 19834
imp 19835 89
imp 2574 19836
all 19837
spec 19823 0 1836
mp 19838 19839 2606
intro 19840
intro 19841
mp 19826 19827 19842
spec 16904 5 16905
mp 112 19844 16907
mp 389 19845 1836
mp 214 1836 19846
= 7 571
imp 19848 89
all 19849
imp 19850 89
* 15601 17
s 19852
= 17698 19853
imp 19854 89
all 19855
imp 19856 89
imp 19851 19857
all 19858
imp 19859 89
all 19860
imp 19861 89
* 394 5
= 19863 17888
imp 19864 89
all 19865
imp 19866 89
imp 19867 89
all 19868
* 524 5
= 19870 17899
imp 19871 89
all 19872
imp 19873 89
imp 19874 89
all 19875
imp 19876 89
imp 7055 19877
imp 6352 19878
imp 16390 19879
imp 2818 19880
imp 15970 4330
imp 239 19882
all 19883
* 695 5
s 17931
= 19885 19886
imp 19887 89
all 19888
imp 19889 89
imp 19890 89
all 19891
imp 19892 89
imp 389 19893
imp 16518 19894
imp 19884 19895
imp 4237 19896
all 19897
= 226 529
imp 19899 89
all 19900
imp 19901 89
imp 373 4365
imp 239 19903
all 19904
* 7297 5
* 16610 1
s 19907
= 19906 19908
imp 19909 89
all 19910
imp 19911 89
imp 19912 89
all 19913
imp 19914 89
imp 389 19915
imp 385 19916
imp 19905 19917
imp 19902 19918
all 19919
all 19920
spec 410 122 1836
spec 19921 17 19922
spec 19898 17 19923
spec 19881 5 19924
mp 369 19925 1836
mp 381 19926 1836
mp 4227 19927 4259
mp 756 19928 1836
= 7 573
imp 19930 89
all 19931
imp 19932 89
* 18035 17
s 19934
= 18067 19935
imp 19936 89
all 19937
imp 19938 89
imp 19933 19939
all 19940
imp 19941 89
all 19942
imp 19943 89
= 7 6252
imp 19945 89
all 19946
imp 19947 89
* 16674 1
* 16705 17
s 19950
= 19949 19951
imp 19952 89
all 19953
imp 19954 89
imp 19948 19955
all 19956
imp 19957 89
all 19958
imp 19959 89
* 137 19935
+ 19961 17
* 18035 19962
s 19963
= 18067 19964
imp 19965 89
all 19966
imp 19967 89
imp 19933 19968
all 19969
* 17 17888
+ 19971 1
spec 19958 19972 1836
* 7297 1
= 19974 5
imp 19975 89
all 19976
imp 19977 89
s 18142
* 17747 19979
* 122 19979
+ 19981 5
* 15601 19982
s 19983
= 1 19964
* 18035 1
s 19986
* 137 19987
+ 19988 1
* 18035 19989
s 19990
* 18037 19987
= 19991 19992
* 16705 1
s 19994
* 5 19995
+ 19996 1
* 16705 19997
s 19998
* 16705 5
s 20000
* 20001 19995
= 19999 20002
all 20003
spec 421 15601 1836
spec 20004 122 20005
spec 19993 5 20006
refl 19984
law 20008
subst 19985 19984 19980 20007 20009
= 1 137
imp 20011 89
* 18037 19935
= 18067 20013
imp 20014 89
all 20015
imp 20016 89
* 16705 374
s 20018
= 19974 20019
imp 20020 89
all 20021
imp 20022 89
* 20019 5
= 19974 20024
imp 20025 89
all 20026
imp 20027 89
imp 20023 20028
= 17989 17
imp 20030 89
all 20031
imp 20032 89
= 17989 69
imp 20034 89
all 20035
imp 20036 89
imp 20033 20037
all 20038
* 203 522
s 20040
spec 259 20041 1836
spec 20039 17747 20042
spec 20029 19979 20043
= 7 374
imp 20045 89
all 20046
imp 20047 89
= 19949 20019
imp 20049 89
all 20050
imp 20051 89
imp 18064 20052
spec 20053 1 1836
spec 219 137 17641
spec 262 1 1836
spec 261 137 20056
mp 19933 20057 1836
mp 15814 20055 20058
mp 20012 20059 1836
mp 20048 20054 20060
mp 18071 20044 20061
mp 20017 1836 20062
intro 20063
* 16705 122
s 20065
* 20019 20066
= 19949 20067
imp 20068 89
all 20069
imp 20070 89
subst 6767 1 137 1836 6855
* 6252 700
s 20073
* 20074 1
= 20075 5
imp 20076 89
all 20077
imp 20078 89
* 19979 17747
= 1 20013
* 18037 1
* 1 18037
= 20082 20083
spec 66 17747 1836
spec 20084 19979 20085
refl 19980
law 20087
subst 20081 19980 20080 20086 20088
* 573 529
s 20090
* 20091 1
= 20092 19935
imp 20093 89
all 20094
imp 20095 89
= 20075 20066
imp 20097 89
all 20098
imp 20099 89
* 20066 5
= 20075 20101
imp 20102 89
all 20103
imp 20104 89
imp 20100 20105
* 15527 998
s 20107
* 20108 1
= 20109 17
imp 20110 89
all 20111
imp 20112 89
= 20109 69
imp 20114 89
all 20115
imp 20116 89
imp 20113 20117
all 20118
spec 259 15559 1836
spec 20119 19979 20120
spec 20106 17747 20121
* 15559 17
= 20123 19979
spec 20094 17 1836
mp 20124 20125 1836
intro 20126
mp 20096 20122 20127
subst 20079 20080 19980 20089 20128
subst 20071 137 1 20072 20129
mp 20017 1836 20130
intro 20131
mp 20012 20064 20132
intro 20133
dne 20134
subst 19978 19980 19984 20010 20135
intro 20136
gen 20137
mp 19970 19973 20138
intro 20139
mp 19960 1836 20140
intro 20141
gen 20142
mp 19866 1836 20143
intro 20144
dne 20145
mp 19944 1836 20146
intro 20147
gen 20148
mp 19869 19929 20149
intro 20150
dne 20151
mp 19862 1836 20152
intro 20153
gen 20154
mp 19805 19847 20155
intro 20156
dne 20157
intro 20158
intro 20159
gen 20160
mp 19820 19843 20161
mp 19808 19812 20162
intro 20163
intro 20164
gen 20165
gen 20166
mp 453 19801 20167
intro 20168
s 158
* 17 20170
+ 20171 5
* 122 20172
s 20173
= 20174 1
* 17 17
* 5 20176
* 1 20177
+ 9495 9743
+ 20178 20179
+ 51 20180
s 358
* 20182 20170
= 1 20183
= 20183 1
+ 51 9743
+ 51 9495
* 20186 20187
+ 51 932
+ 51 9599
* 20189 20190
= 20191 1
+ 20178 9743
+ 20187 20193
* 5 18904
+ 20195 932
+ 20190 20196
= 20197 1
+ 9495 20193
+ 51 20199
+ 9599 20196
+ 51 20201
= 20202 226
+ 20195 1
+ 9599 20204
+ 9599 1
+ 20195 20206
= 20205 20207
+ 18923 8
+ 18923 1
+ 5 20210
= 20209 20211
all 20212
spec 34 9495 1836
spec 20213 20178 20214
spec 20208 9743 20215
refl 20200
law 20217
subst 20203 20199 20180 20216 20218
+ 20190 1
+ 51 20206
= 20220 20221
+ 13922 1
= 20223 7489
all 20224
spec 23 51 1836
spec 20225 9495 20226
spec 20222 20193 20227
subst 20198 20200 20181 20219 20228
* 51 20187
* 9743 20187
+ 20230 20231
* 51 20190
* 932 20190
+ 20233 20234
= 20235 1
+ 20187 20231
+ 20190 20234
= 20238 20220
= 20234 1
+ 9743 20178
= 15071 14957
spec 15 9743 1836
spec 20242 20178 20243
* 9743 9495
+ 19198 20245
* 932 51
* 932 9599
+ 20247 20248
= 20249 1
+ 9743 20245
+ 932 20248
= 20252 15071
= 20248 1
* 1 20176
* 5 20255
* 5 18903
* 17 20257
= 20258 1
* 64 20176
spec 19207 20176 19208
* 59 20176
* 69 18903
* 1 18903
= 20263 20264
= 70 9495
spec 66 5 1836
spec 20266 1 20267
refl 20262
law 20269
subst 20265 59 64 20268 20270
= 1 20263
spec 9748 1 9749
spec 84 20176 20273
subst 20272 20262 20256 20274 20270
subst 20259 20262 20260 20271 20275
subst 20259 20260 20178 20261 20276
* 17 9495
* 5 20278
* 122 9599
* 17 20280
= 20281 70
= 20280 1
* 9495 17
spec 9665 17 9666
* 70 17
* 158 122
= 20287 9502
refl 20286
law 20289
subst 20288 70 9495 9505 20290
= 1 20287
spec 9677 17 9683
subst 20292 20286 20278 20293 20290
subst 20283 20286 20284 20291 20294
subst 20283 20284 20255 20285 20295
refl 20279
law 20297
subst 20282 20278 20255 20296 20298
spec 9747 9495 9750
subst 20254 20279 20256 20299 20300
subst 20254 20256 20178 20277 20301
refl 20251
law 20303
subst 20253 20245 20178 20302 20304
+ 1 20248
= 20249 20306
spec 53 9743 1836
refl 20246
law 20309
subst 20307 19198 9743 20308 20310
subst 20250 20251 20241 20305 20311
* 932 226
+ 20247 9745
= 20313 20314
* 957 8
* 957 5
+ 20317 19136
= 20316 20318
all 20319
spec 74 9743 1836
spec 20320 51 20321
spec 20315 9495 20322
subst 20240 20246 20241 20312 20323
subst 20240 20241 20193 20244 20324
refl 20237
law 20326
subst 20239 20231 20193 20325 20327
+ 1 20234
= 20235 20329
= 20233 1
* 51 51
* 51 9495
+ 20332 20333
* 51 9599
+ 20332 20335
= 20336 1
+ 51 20333
+ 51 20335
= 20339 226
spec 56 9495 1836
refl 20338
law 20342
subst 20340 20333 9495 20341 20343
+ 1 20335
= 20336 20345
spec 56 51 1836
refl 20334
law 20348
subst 20346 20332 51 20347 20349
subst 20337 20338 20187 20344 20350
* 51 226
+ 20332 55
= 20352 20353
spec 19681 51 19682
spec 20354 9495 20355
subst 20331 20334 20187 20351 20356
refl 20232
law 20358
subst 20330 20230 20187 20357 20359
subst 20236 20237 20194 20328 20360
* 20189 1
+ 55 9745
= 20362 20363
spec 15111 9743 15112
spec 20364 20187 20365
subst 20192 20232 20194 20361 20366
subst 20192 20194 20181 20229 20367
* 20186 412
* 20189 20170
= 20370 20362
= 20170 1
+ 9495 51
+ 1 9599
= 20206 20374
spec 15 9495 1836
spec 20375 51 20376
s 9495
+ 9599 51
= 1 20379
= 20379 1
+ 9495 0
s 20382
+ 9599 0
s 20384
= 20385 203
add0 9495
law 20387
refl 20383
law 20389
subst 20386 20382 9495 20388 20390
addS 9495 0
law 20392
subst 20381 20383 20378 20391 20393
refl 20373
law 20395
subst 20380 20373 20378 20394 20396
= 20170 203
refl 412
law 20399
subst 20398 70 9495 9505 20400
subst 20372 20378 20373 20397 20401
subst 20372 20373 20187 20377 20402
refl 20369
law 20404
subst 20371 412 20187 20403 20405
* 1 20170
= 20183 20407
= 20182 1
+ 9743 51
spec 20242 51 20243
s 9743
+ 932 51
= 1 20413
= 20413 1
+ 9743 0
s 20416
+ 932 0
s 20418
= 20419 203
add0 9743
law 20421
refl 20417
law 20423
subst 20420 20416 9743 20422 20424
addS 9743 0
law 20426
subst 20415 20417 20412 20425 20427
refl 20410
law 20429
subst 20414 20410 20412 20428 20430
= 20182 203
refl 417
law 20433
subst 20432 69 9743 9755 20434
subst 20409 20412 20410 20431 20435
subst 20409 20410 20186 20411 20436
refl 418
law 20438
subst 20408 417 20186 20437 20439
subst 20185 20369 20188 20406 20440
subst 20185 20188 20181 20368 20441
subst 20184 418 20181 20442 20439
+ 20180 51
+ 9599 932
+ 20195 20445
+ 20446 51
= 20447 1
+ 51 20179
+ 20178 20449
+ 20195 226
+ 51 20204
= 20451 20452
* 17 18927
+ 20454 8
+ 20454 1
+ 5 20456
= 20455 20457
all 20458
spec 34 20178 1836
spec 20459 51 20460
spec 20453 20179 20461
+ 20179 51
+ 20178 20463
+ 20445 51
+ 20195 20465
= 20466 20204
= 20465 1
+ 9495 20186
+ 9599 226
= 20470 20221
spec 20213 51 20214
spec 20471 9743 20472
+ 9495 20410
+ 9599 20413
= 20475 20206
refl 20474
law 20477
subst 20476 20410 20186 20411 20478
+ 20445 1
+ 9599 15071
= 20480 20481
+ 18923 5
+ 20483 1
= 20484 20209
all 20485
spec 23 9495 1836
spec 20486 9743 20487
spec 20482 51 20488
subst 20468 20474 20469 20479 20489
subst 20468 20469 20449 20473 20490
refl 20464
law 20492
subst 20467 20463 20449 20491 20493
+ 20446 1
+ 20195 20480
= 20495 20496
+ 20454 5
+ 20498 1
= 20499 20455
all 20500
spec 23 20178 1836
spec 20501 20179 20502
spec 20497 51 20503
subst 20448 20464 20450 20494 20504
subst 20448 20450 20181 20462 20505
s 20180
= 1 20447
+ 20180 0
s 20509
+ 20446 0
s 20511
= 20512 203
add0 20180
law 20514
refl 20510
law 20516
subst 20513 20509 20180 20515 20517
addS 20180 0
law 20519
subst 20448 20510 20507 20518 20520
refl 20444
law 20522
subst 20508 20444 20507 20521 20523
= 20174 203
= 20173 1
* 1 9743
+ 20527 5
+ 1 20528
* 17 20529
* 5 932
+ 20531 17
+ 5 20532
* 122 20533
= 20534 1
* 17 20528
+ 70 20536
* 122 20532
+ 158 20538
= 20539 1
+ 9495 20536
+ 9599 20538
= 20542 20206
= 20538 1
* 17 20527
+ 20545 69
* 122 20531
+ 20547 358
= 20548 1
+ 20178 69
+ 20195 358
= 20551 20204
refl 20550
law 20553
subst 20552 69 9743 9755 20554
+ 1 358
= 20548 20556
= 20547 1
* 17 9743
* 1 20559
* 5 19569
= 20561 59
= 19569 1
* 9743 17
spec 9747 17 9750
* 69 17
= 19575 9502
refl 20566
law 20568
subst 20567 69 9743 9755 20569
= 1 19575
spec 9762 17 9763
subst 20571 20566 20559 20572 20569
subst 20563 20566 20564 20570 20573
subst 20563 20564 20177 20565 20574
refl 20560
law 20576
subst 20562 20559 20177 20575 20577
* 9495 9743
spec 9665 9743 9666
* 70 9743
* 158 932
= 20582 18902
refl 20581
law 20584
subst 20583 70 9495 9505 20585
= 1 20582
spec 9677 9743 9683
subst 20587 20581 20545 20588 20585
subst 20558 20581 20579 20586 20589
subst 20558 20579 20560 20580 20590
subst 20558 20560 20178 20578 20591
refl 20546
law 20593
subst 20557 20545 20178 20592 20594
subst 20549 20550 20193 20555 20595
+ 20531 1
* 122 20597
+ 20547 248
= 20598 20599
spec 19109 20527 19110
spec 20600 5 20601
subst 20544 20546 20193 20596 20602
refl 20541
law 20604
subst 20543 20536 20193 20603 20605
+ 1 20538
= 20539 20607
refl 20537
law 20609
subst 20608 70 9495 9505 20610
subst 20540 20541 20199 20606 20611
spec 19109 1 19110
spec 18323 20528 20613
subst 20535 20537 20199 20612 20614
subst 20535 20199 20180 20216 20615
= 20173 248
= 20172 1
+ 20528 1
+ 20532 5
= 20620 1
+ 20527 13
+ 20531 8
+ 5 20597
= 20623 20624
* 17 957
+ 20626 8
+ 20626 1
+ 5 20628
= 20627 20629
all 20630
spec 34 20527 1836
spec 20631 1 20632
spec 20625 5 20633
+ 20527 8
+ 20531 18
= 20636 20597
refl 20635
law 20638
subst 20637 8 13 7389 20639
+ 20532 1
+ 20531 25
= 20641 20642
+ 20626 5
+ 20644 1
= 20645 20627
all 20646
spec 23 20527 1836
spec 20647 5 20648
spec 20643 1 20649
subst 20621 20635 20622 20640 20650
subst 20621 20622 20529 20634 20651
= 20172 13
= 20171 1
* 5 20187
* 17 20190
= 20656 1
+ 5 20527
spec 7387 20527 7388
* 5 9495
+ 8965 20660
* 17 9599
+ 6473 20662
= 20663 1
+ 5 20660
+ 17 20662
= 20666 25
= 20662 1
* 64 17
spec 19207 17 19208
* 59 17
* 69 122
= 20672 9502
refl 20671
law 20674
subst 20673 59 64 20268 20675
= 1 20672
spec 84 17 20273
subst 20677 20671 20660 20678 20675
subst 20668 20671 20669 20676 20679
subst 20668 20669 20527 20670 20680
refl 20665
law 20682
subst 20667 20660 20527 20681 20683
+ 1 20662
= 20663 20685
refl 20661
law 20687
subst 20686 8965 5 8974 20688
subst 20664 20665 20658 20684 20689
spec 18339 9495 18340
subst 20657 20661 20658 20690 20691
subst 20657 20658 20528 20659 20692
= 20171 70
refl 413
law 20695
subst 20694 412 20187 20403 20696
subst 20654 20655 20528 20693 20697
refl 414
law 20699
subst 20653 413 20528 20698 20700
subst 20618 20619 20529 20652 20701
refl 415
law 20703
subst 20617 414 20529 20702 20704
subst 20526 20530 20180 20616 20705
refl 416
law 20707
subst 20525 415 20180 20706 20708
subst 20175 20507 20444 20524 20709
subst 20175 20444 20181 20506 20710
subst 20175 20181 418 20443 20711
gen 20712
gen 20713
gen 20714
mp 422 20169 20715
intro 20716
* 15574 5
* 15559 1
s 20719
= 20718 20720
imp 20721 89
all 20722
imp 20723 89
imp 20724 89
all 20725
imp 20726 89
= 58 374
imp 20728 89
all 20729
spec 16389 203 1836
spec 230 1 1836
mp 230 20731 20732
imp 6698 89
all 20734
imp 20735 89
imp 645 196
imp 16255 20737
spec 2595 17 2596
spec 20738 122 20739
+ 203 5
= 20741 17
spec 431 5 1836
+ 6 17
= 20744 1
+ 51 13
+ 178 5
= 1 20747
= 20747 1
+ 4149 5
= 20750 1
+ 51 18
= 20752 226
refl 7489
law 20754
subst 20753 8 13 7389 20755
+ 4149 1
= 20757 7503
spec 20225 5 20226
spec 20758 1 20759
subst 20751 7489 20746 20756 20760
= 20747 13
refl 7
law 20763
subst 20762 6 13922 15132 20764
subst 20749 20223 20746 20761 20765
subst 20748 7 20746 20766 20764
+ 226 5
spec 20225 1 20226
spec 20224 5 20769
= 20744 42
refl 20741
law 20772
subst 20771 203 226 13982 20773
subst 20745 20768 20746 20770 20774
subst 20745 20746 7 20767 20775
subst 20745 7 17 1836 20776
mp 20742 20743 20777
intro 20778
mp 433 20740 20779
mp 20736 20780 1836
mp 7055 20733 20781
* 16544 5
s 20092
= 20783 20784
imp 20785 89
all 20786
imp 20787 89
imp 20788 89
all 20789
imp 20790 89
* 15574 1
* 15573 15573
* 15573 20793
s 20794
= 20792 20795
imp 20796 89
all 20797
= 226 15573
imp 20799 89
all 20800
imp 20801 89
spec 356 390 1836
= 226 578
imp 20804 89
all 20805
imp 20806 89
imp 239 20807
imp 17836 20808
spec 246 178 1836
spec 20809 374 20810
mp 17832 20811 17867
mp 4237 20812 1836
mp 20802 20803 20813
* 573 700
s 20815
* 20816 5
s 20075
= 20817 20818
imp 20819 89
all 20820
imp 20821 89
imp 20822 89
all 20823
imp 20824 89
* 571 17
* 571 16543
* 20826 20827
+ 20828 5
* 16544 20829
= 20830 20784
imp 20831 89
all 20832
imp 20833 89
* 293 5
* 293 15573
* 20835 20836
+ 20837 1
spec 20823 20838 1836
* 15574 20838
* 15559 20837
s 20841
= 20840 20842
spec 20832 20837 1836
= 20830 1
* 15574 20837
+ 20846 20792
* 16544 20828
+ 20848 20783
= 20849 1
+ 20846 20795
* 16543 16543
* 16543 20852
s 20853
+ 20848 20854
= 20855 1
* 523 20837
s 20857
+ 20846 20858
* 16433 20828
s 20860
+ 20848 20861
= 20862 1
+ 15574 523
* 20864 20837
s 20865
+ 16544 16433
* 20867 20828
s 20868
* 1 20828
s 20870
= 20869 20871
= 1 20091
= 20091 1
+ 293 178
* 20875 522
s 20876
+ 571 293
* 20878 529
s 20879
= 20880 1
+ 15573 523
s 20882
= 1 20867
+ 16544 1
+ 16543 1
s 20886
= 20885 20887
spec 11 15573 1836
spec 20888 523 20889
refl 20864
law 20891
subst 20884 20864 20883 20890 20892
= 20880 203
* 20878 1
+ 581 298
= 20895 20896
+ 573 5
* 20898 1
+ 17115 59
= 20899 20900
all 20901
spec 80 293 1836
spec 20902 178 20903
spec 20897 522 20904
refl 20877
law 20906
subst 20894 20876 20882 20905 20907
subst 20881 20883 20864 20893 20908
s 9605
= 20091 20910
+ 293 17
s 20912
= 1 20878
addS 293 17
law 20915
refl 20875
law 20917
subst 20914 20875 20913 20916 20918
= 573 203
+ 571 122
= 1 20921
refl 20912
law 20923
subst 20922 20912 137 1836 20924
refl 571
law 20926
subst 20920 137 20912 20925 20927
subst 18472 20913 20875 20919 20928
refl 15559
law 20930
subst 20911 571 20875 20929 20931
subst 20874 20877 20864 20909 20932
subst 20873 15559 20864 20933 20931
refl 20866
law 20935
subst 20872 20864 15559 20934 20936
+ 20846 20857
s 20938
+ 20848 20860
s 20940
= 20941 203
= 1 20868
* 20867 1
* 16544 1
* 16433 1
+ 20945 20946
= 20944 20947
+ 20816 5
* 20949 1
* 20816 1
+ 20951 59
= 20950 20952
all 20953
spec 80 15574 1836
spec 20954 523 20955
spec 20948 20837 20956
refl 20865
law 20958
subst 20943 20865 20938 20957 20959
refl 20939
law 20961
subst 20942 20938 20865 20960 20962
addS 20846 20857
law 20964
subst 20863 20939 20866 20963 20965
subst 20863 20866 20842 20937 20966
+ 20848 203
= 20855 20968
= 1 20860
= 20860 1
* 178 20835
* 522 20836
* 20972 20973
* 529 20827
* 1 20975
= 20976 20853
* 293 20826
= 1 20978
= 20978 1
* 178 5
* 293 20981
* 293 17
* 571 20983
= 20984 581
refl 20982
law 20986
subst 20985 20981 522 1836 20987
+ 20531 9599
+ 9743 20989
+ 5 20990
= 1 20984
= 20984 1
+ 5 9743
* 6285 20994
* 7513 18906
= 20996 1
+ 20994 20989
+ 18906 1
+ 17 15071
= 20999 21000
spec 5343 9743 5344
spec 21001 20989 21002
* 51 20994
* 122 20994
+ 21004 21005
* 51 18906
* 137 18906
+ 21007 21008
= 21009 1
+ 20994 21005
+ 18906 21008
= 21012 20999
= 21008 1
+ 9599 20531
+ 1 18923
= 20210 21016
spec 15 9599 1836
spec 21017 20531 21018
* 122 9743
+ 158 21020
* 137 932
+ 156 21022
= 21023 1
+ 9599 21020
+ 18923 21022
= 21026 20210
= 21022 1
* 5 358
* 17 18896
= 21030 70
refl 21029
law 21032
subst 21031 358 932 19276 21033
* 9599 17
* 18923 1
* 17 1505
= 21036 21037
spec 9748 122 9749
spec 21038 17 21039
* 158 17
* 156 122
= 21042 9502
refl 21041
law 21044
subst 21043 158 9599 19610 21045
= 1 21042
* 156 1
* 137 70
= 21048 21049
spec 19585 5 19586
spec 21050 17 21051
subst 21047 21041 21020 21052 21045
subst 21028 21041 21035 21046 21053
subst 21028 21035 21029 21040 21054
subst 21028 21029 20531 21034 21055
refl 21025
law 21057
subst 21027 21020 20531 21056 21058
+ 1 21022
= 21023 21060
refl 21021
law 21062
subst 21061 158 9599 19610 21063
subst 21024 21025 21015 21059 21064
* 137 25
+ 156 1505
= 21066 21067
* 374 8
+ 1470 1472
= 21069 21070
all 21071
spec 74 122 1836
spec 21072 5 21073
spec 21068 9743 21074
subst 21014 21021 21015 21065 21075
subst 21014 21015 20989 21019 21076
refl 21011
law 21078
subst 21013 21005 20989 21077 21079
+ 1 21008
= 21009 21081
= 21007 1
* 51 9743
+ 18744 21084
+ 15096 19656
= 21086 1
+ 5 21084
+ 17 19656
= 21089 25
spec 56 9743 1836
refl 21088
law 21092
subst 21090 21084 9743 21091 21093
+ 1 19656
= 21086 21095
refl 21085
law 21097
subst 21096 18744 5 19670 21098
subst 21087 21088 20994 21094 21099
spec 19677 9743 19683
subst 21083 21085 20994 21100 21101
refl 21006
law 21103
subst 21082 21004 20994 21102 21104
subst 21010 21011 20998 21080 21105
spec 19772 20994 19773
subst 20997 21006 20998 21106 21107
subst 20997 20998 20991 21003 21108
* 6285 20981
* 7513 20983
= 21111 19770
= 20983 1
* 4149 5
* 6285 17
= 21115 1
+ 18744 69
+ 15096 358
= 21118 1
+ 5 69
+ 17 358
= 21121 25
refl 21120
law 21123
subst 21122 69 9743 9755 21124
= 21118 20556
refl 21117
law 21127
subst 21126 18744 5 19670 21128
subst 21119 21120 20994 21125 21129
= 19752 19755
spec 15111 17 15112
spec 21131 5 21132
subst 21116 21117 20994 21130 21133
= 20983 9495
refl 20981
law 21136
subst 21135 178 4149 4183 21137
subst 21113 21114 20994 21134 21138
refl 21110
law 21140
subst 21112 20981 20994 21139 21141
* 1 20983
= 20984 21143
subst 21144 293 6285 6314 20987
subst 20993 21110 20995 21142 21145
subst 20993 20995 20991 21109 21146
subst 20992 20982 20991 21147 20987
+ 5 9599
* 4149 21149
+ 17 18923
* 6285 21151
= 21152 1
+ 9743 20531
+ 21149 21154
+ 932 20626
+ 21151 21156
= 21157 1
+ 9599 21154
+ 5 21159
+ 18923 21156
+ 17 21161
= 21162 25
= 21161 1
+ 9743 21015
+ 18923 20626
+ 932 21166
= 21167 15071
refl 21165
law 21169
subst 21168 21015 20989 21019 21170
+ 18923 15071
+ 932 20210
= 21172 21173
+ 19025 8
+ 19025 1
+ 5 21176
= 21175 21177
all 21178
spec 34 9599 1836
spec 21179 9743 21180
spec 21174 20531 21181
subst 21164 21165 20990 21171 21182
refl 21160
law 21184
subst 21163 21159 20990 21183 21185
+ 21151 1
+ 17 20210
= 21187 21188
spec 5343 9599 5344
spec 21189 21154 21190
subst 21158 21160 20991 21186 21191
* 51 21149
* 17 21149
+ 21193 21194
* 51 21151
* 122 21151
+ 21196 21197
= 21198 1
+ 21149 21194
+ 21151 21197
= 21201 21187
= 21197 1
+ 69 20662
* 122 18923
+ 358 21205
= 21206 1
+ 9743 20662
+ 932 21205
= 21209 15071
= 21205 1
* 9743 122
spec 9747 122 9750
* 358 137
= 21214 10425
refl 20672
law 21216
subst 21215 69 9743 9755 21217
= 1 21214
spec 9762 122 9763
subst 21219 20672 20662 21220 21217
subst 21211 20672 21212 21218 21221
subst 21211 21212 20531 21213 21222
refl 21208
law 21224
subst 21210 20662 20531 21223 21225
+ 1 21205
= 21206 21227
refl 21204
law 21229
subst 21228 69 9743 9755 21230
subst 21207 21208 21154 21226 21231
* 122 25
+ 358 248
= 21233 21234
spec 19109 5 19110
spec 21235 9599 21236
subst 21203 21204 21154 21232 21237
refl 21200
law 21239
subst 21202 21194 21154 21238 21240
+ 1 21197
= 21198 21242
= 21196 1
+ 18744 20335
* 51 18923
+ 15096 21246
= 21247 1
+ 5 20335
+ 17 21246
= 21250 25
spec 56 9599 1836
refl 21249
law 21253
subst 21251 20335 9599 21252 21254
+ 1 21246
= 21247 21256
refl 21245
law 21258
subst 21257 18744 5 19670 21259
subst 21248 21249 21149 21255 21260
spec 19677 9599 19683
subst 21244 21245 21149 21261 21262
refl 21195
law 21264
subst 21243 21193 21149 21263 21265
subst 21199 21200 21155 21241 21266
spec 21131 21149 21132
subst 21153 21195 21155 21267 21268
subst 21153 21155 20991 21192 21269
* 4149 20835
* 6285 20826
= 21272 19752
= 20826 1
* 6285 5
* 7513 17
= 21276 1
+ 18744 158
+ 15096 156
= 21279 1
+ 5 158
+ 17 156
= 21282 25
refl 21281
law 21284
subst 21283 158 9599 19610 21285
+ 1 156
= 21279 21287
refl 21278
law 21289
subst 21288 18744 5 19670 21290
subst 21280 21281 21149 21286 21291
spec 19772 5 19773
subst 21277 21278 21149 21292 21293
= 20826 9495
refl 20835
law 21296
subst 21295 293 6285 6314 21297
subst 21274 21275 21149 21294 21298
refl 21271
law 21300
subst 21273 20835 21149 21299 21301
* 1 20826
= 20978 21303
refl 20972
law 21305
subst 21304 178 4149 4183 21306
subst 20980 21271 21150 21302 21307
subst 20980 21150 20991 21270 21308
subst 20980 20991 20982 21148 21309
subst 20980 20982 15573 20988 21310
subst 20979 20972 15573 21311 21306
* 16543 1
= 21313 20853
= 1 20975
= 20975 1
* 522 293
* 21317 15573
* 529 571
* 21319 16543
* 1 16543
= 21320 21321
spec 9606 293 9607
refl 21318
law 21324
subst 21322 21317 15573 21323 21325
= 1 21320
* 21319 1
* 529 581
= 21328 21329
spec 9635 293 9636
spec 21330 15573 21331
subst 21327 21318 20973 21332 21325
subst 21316 21318 20793 21326 21333
refl 20973
law 21335
subst 21315 20973 20793 21334 21336
refl 20794
law 21338
subst 21314 20793 20973 21337 21339
subst 20977 15573 20972 21312 21340
* 20826 1
* 16433 21342
* 20978 4314
= 21343 21344
* 17947 59
* 578 4353
= 21346 21347
all 21348
* 17112 59
* 15774 70
= 21350 21351
all 21352
all 21353
spec 364 178 1836
spec 21354 522 21355
spec 21349 20835 21356
spec 21345 20836 21357
subst 20971 20974 20794 21341 21358
refl 20857
law 21360
subst 20970 20857 20794 21359 21361
refl 20851
law 21363
subst 20969 20794 20857 21362 21364
subst 20856 20859 20842 20967 21365
+ 20848 1
= 20849 21367
refl 20847
law 21369
subst 21368 20792 20795 1836 21370
subst 20850 20851 20842 21366 21371
+ 20828 1
* 16544 21373
+ 20848 20945
= 21374 21375
* 20816 8
+ 20817 20951
= 21377 21378
all 21379
spec 74 15574 1836
spec 21380 20837 21381
spec 21376 1 21382
subst 20845 20847 20842 21372 21383
mp 20843 20844 21384
intro 21385
mp 20834 20839 21386
intro 21387
mp 20825 1836 21388
intro 21389
gen 21390
mp 20798 20814 21391
intro 21392
dne 21393
mp 20791 1836 21394
intro 21395
gen 21396
mp 20730 20782 21397
intro 21398
dne 21399
mp 20727 1836 21400
intro 21401
gen 21402
mp 388 1836 21403
intro 21404
dne 21405
intro 21406
intro 21407
intro 21408
intro 21409
gen 21410
gen 21411
gen 21412
gen 21413
mp 411 20717 21414
intro 21415
* 18896 69
= 21417 1
* 122 83
* 122 69
* 137 21420
= 21421 1
* 122 19206
* 156 158
= 1 21424
spec 21050 70 21051
refl 360
law 21427
subst 21425 360 21423 21426 21428
= 21421 1505
= 21420 1
* 17 158
= 1 21432
= 21432 1
= 21432 70
refl 19206
law 21436
subst 21435 70 9495 9505 21437
subst 21434 20660 20527 20681 21438
subst 21433 19206 20527 21439 21437
* 17 64
= 21020 1
* 1 69
= 21029 59
refl 21443
law 21445
subst 21444 69 9743 9755 21446
* 9495 5
spec 9665 5 9666
* 70 5
= 21041 9495
refl 21450
law 21452
subst 21451 70 9495 9505 21453
= 1 21041
spec 9677 5 9683
subst 21455 21450 21441 21456 21453
subst 21442 21450 21448 21454 21457
subst 21442 21448 21443 21449 21458
subst 21442 21443 20527 21447 21459
= 21420 248
refl 83
law 21462
subst 21461 59 64 20268 21463
subst 21431 21441 20527 21460 21464
subst 21431 20527 19206 21440 21465
refl 21419
law 21467
subst 21430 83 19206 21466 21468
subst 21422 21423 360 21429 21469
spec 19584 59 19587
subst 21418 21419 360 21470 21471
gen 21472
gen 21473
gen 21474
gen 21475
mp 365 21416 21476
intro 21477
spec 347 1 1836
mp 239 21479 1836
* 178 1
* 17 20176
s 21482
= 21481 21483
imp 21484 89
all 21485
imp 21486 89
s 59
* 6 21488
= 21489 351
spec 21485 21488 1836
s 64
* 203 21492
* 1 1
* 1 21494
s 21495
= 21493 21496
s 6
* 6 5
s 21499
* 21498 21500
= 21501 1
+ 21494 21495
+ 21494 21503
+ 21494 21504
+ 1 21505
+ 1 21506
+ 1 21507
+ 51 21508
+ 51 21509
* 203 203
* 203 21511
s 21512
* 6 6
* 6 21514
s 21515
= 1 21516
= 21516 1
+ 21509 51
+ 349 350
+ 349 21520
+ 349 21521
+ 5 21522
+ 5 21523
+ 5 21524
+ 51 21525
+ 21526 51
= 21527 1
+ 21508 51
+ 51 21529
+ 21525 51
+ 51 21531
= 21532 226
= 21531 1
+ 51 21507
+ 1 21535
spec 7490 21507 7492
+ 21507 51
+ 1 21538
+ 21524 51
+ 5 21540
= 21541 8
= 21540 1
+ 51 21506
+ 1 21544
spec 7490 21506 7492
+ 21506 51
+ 1 21547
+ 21523 51
+ 5 21549
= 21550 8
= 21549 1
+ 51 21505
+ 1 21553
spec 7490 21505 7492
+ 21505 51
+ 1 21556
+ 21522 51
+ 5 21558
= 21559 8
= 21558 1
+ 51 21504
+ 21494 21562
+ 349 226
+ 349 1
+ 51 21565
= 21564 21566
+ 20176 8
+ 20176 1
+ 5 21569
= 21568 21570
all 21571
spec 34 21494 1836
spec 21572 51 21573
spec 21567 21504 21574
+ 21504 51
+ 21494 21576
+ 21521 51
+ 349 21578
= 21579 21565
= 21578 1
+ 51 21503
+ 21494 21582
spec 21567 21503 21574
+ 21503 51
+ 21494 21585
+ 21520 51
+ 349 21587
= 21588 21565
= 21587 1
+ 51 21495
+ 21494 21591
spec 21567 21495 21574
+ 21495 51
+ 21494 21594
+ 350 51
+ 349 21596
= 21597 21565
+ 350 1
+ 1 350
= 21599 21600
spec 15 21495 1836
spec 21601 51 21602
refl 21595
law 21604
subst 21598 21594 21591 21603 21605
+ 21520 1
+ 349 21599
= 21607 21608
+ 20176 5
+ 21610 1
= 21611 21568
all 21612
spec 23 21494 1836
spec 21613 21495 21614
spec 21609 51 21615
subst 21590 21595 21592 21606 21616
subst 21590 21592 21582 21593 21617
refl 21586
law 21619
subst 21589 21585 21582 21618 21620
+ 21521 1
+ 349 21607
= 21622 21623
spec 21613 21503 21614
spec 21624 51 21625
subst 21581 21586 21583 21621 21626
subst 21581 21583 21562 21584 21627
refl 21577
law 21629
subst 21580 21576 21562 21628 21630
+ 21522 1
+ 349 21622
= 21632 21633
spec 21613 21504 21614
spec 21634 51 21635
subst 21561 21577 21563 21631 21636
subst 21561 21563 21553 21575 21637
refl 21557
law 21639
subst 21560 21556 21553 21638 21640
+ 21523 1
+ 5 21632
= 21642 21643
spec 22 21505 4522
spec 21644 51 21645
subst 21552 21557 21554 21641 21646
subst 21552 21554 21544 21555 21647
refl 21548
law 21649
subst 21551 21547 21544 21648 21650
+ 21524 1
+ 5 21642
= 21652 21653
spec 22 21506 4522
spec 21654 51 21655
subst 21543 21548 21545 21651 21656
subst 21543 21545 21535 21546 21657
refl 21539
law 21659
subst 21542 21538 21535 21658 21660
+ 21525 1
+ 5 21652
= 21662 21663
spec 22 21507 4522
spec 21664 51 21665
subst 21534 21539 21536 21661 21666
subst 21534 21536 21509 21537 21667
refl 21530
law 21669
subst 21533 21529 21509 21668 21670
+ 21526 1
+ 51 21662
= 21672 21673
spec 20225 21508 20226
spec 21674 51 21675
subst 21528 21530 21510 21671 21676
s 21509
= 1 21527
+ 21509 0
s 21680
+ 21526 0
s 21682
= 21683 203
add0 21509
law 21685
refl 21681
law 21687
subst 21684 21680 21509 21686 21688
addS 21509 0
law 21690
subst 21528 21681 21678 21689 21691
refl 21519
law 21693
subst 21679 21519 21678 21692 21694
= 21516 203
= 21515 1
+ 1 21494
+ 1 21698
+ 51 21699
* 226 21700
+ 5 349
+ 5 21702
+ 51 21703
* 13922 21704
= 21705 1
+ 1 21504
+ 21700 21707
+ 5 21521
+ 21704 21709
= 21710 1
+ 21699 21707
+ 51 21712
+ 21703 21709
+ 51 21714
= 21715 226
= 21714 1
+ 21698 21707
+ 1 21718
+ 21702 21709
+ 5 21720
= 21721 8
= 21720 1
+ 21494 21707
+ 1 21724
+ 349 21709
+ 5 21726
= 21727 8
+ 349 8
+ 5 21565
= 21729 21730
spec 21572 1 21573
spec 21731 21504 21732
refl 21725
law 21734
subst 21728 21724 21506 21733 21735
+ 21702 1
= 21737 21730
spec 22 21494 4522
spec 21738 21707 21739
subst 21723 21725 21507 21736 21740
refl 21719
law 21742
subst 21722 21718 21507 21741 21743
+ 21703 1
+ 5 21737
= 21745 21746
spec 22 21698 4522
spec 21747 21707 21748
subst 21717 21719 21508 21744 21749
refl 21713
law 21751
subst 21716 21712 21508 21750 21752
+ 21704 1
+ 51 21745
= 21754 21755
spec 20225 21699 20226
spec 21756 21707 21757
subst 21711 21713 21509 21753 21758
* 51 21700
* 1 21700
+ 21760 21761
* 51 21704
* 5 21704
+ 21763 21764
= 21765 1
+ 21700 21761
+ 21704 21764
= 21768 21754
= 21764 1
* 1 21699
+ 52 21771
* 5 21703
+ 8965 21773
= 21774 1
+ 1 21771
+ 5 21773
= 21777 8
= 21773 1
* 1 21698
+ 21494 21780
* 5 21702
+ 349 21782
= 21783 21565
* 5 8
+ 349 59
= 21785 21786
spec 73 1 18360
spec 21787 21494 21788
refl 21781
law 21790
subst 21784 21780 21503 21789 21791
spec 21787 21698 21788
subst 21779 21781 21504 21792 21793
refl 21776
law 21795
subst 21778 21771 21504 21794 21796
+ 1 21773
= 21774 21798
refl 21772
law 21800
subst 21799 52 1 18368 21801
subst 21775 21776 21707 21797 21802
spec 18375 21699 18376
subst 21770 21772 21707 21803 21804
refl 21767
law 21806
subst 21769 21761 21707 21805 21807
+ 1 21764
= 21765 21809
= 21763 1
* 51 21699
+ 20332 21812
* 51 21703
+ 20332 21814
= 21815 1
+ 51 21812
+ 51 21814
= 21818 226
= 21814 1
* 51 21698
+ 55 21821
* 51 21702
+ 18744 21823
= 21824 1
+ 1 21821
+ 5 21823
= 21827 8
= 21823 1
* 51 21494
+ 55 21830
* 51 349
+ 18744 21832
= 21833 1
+ 1 21830
+ 5 21832
= 21836 8
spec 56 21494 1836
refl 21835
law 21839
subst 21837 21830 21494 21838 21840
+ 1 21832
= 21833 21842
refl 21831
law 21844
subst 21843 55 1 18831 21845
subst 21834 21835 21698 21841 21846
spec 19681 1 19682
spec 19680 21494 21848
subst 21829 21831 21698 21847 21849
refl 21826
law 21851
subst 21828 21821 21698 21850 21852
+ 1 21823
= 21824 21854
refl 21822
law 21856
subst 21855 55 1 18831 21857
subst 21825 21826 21699 21853 21858
spec 19680 21698 21848
subst 21820 21822 21699 21859 21860
refl 21817
law 21862
subst 21819 21812 21699 21861 21863
+ 1 21814
= 21815 21865
refl 21813
law 21867
subst 21866 20332 51 20347 21868
subst 21816 21817 21700 21864 21869
spec 20354 21699 20355
subst 21811 21813 21700 21870 21871
refl 21762
law 21873
subst 21810 21760 21700 21872 21874
subst 21766 21767 21708 21808 21875
spec 15111 1 15112
spec 15110 21700 21877
subst 21706 21762 21708 21876 21878
subst 21706 21708 21509 21759 21879
* 226 21511
* 13922 21514
= 21882 15108
= 21514 1
* 226 226
* 13922 13922
= 21886 1
+ 226 21698
spec 20224 21698 20769
* 1 226
+ 20352 21890
* 51 13922
* 5 13922
+ 21892 21893
= 21894 1
+ 226 21890
+ 13922 21893
= 21897 20223
= 21893 1
+ 52 21494
+ 8965 349
+ 1 349
= 21901 21902
refl 21900
law 21904
subst 21903 52 1 18368 21905
spec 18375 1 18376
subst 21899 21900 21698 21906 21907
refl 21896
law 21909
subst 21898 21890 21698 21908 21910
+ 1 21893
= 21894 21912
= 21892 1
+ 20332 18744
= 21915 1
+ 51 55
+ 51 18744
= 21918 226
refl 21917
law 21920
subst 21919 55 1 18831 21921
+ 1 18744
= 21915 21923
refl 20353
law 21925
subst 21924 20332 51 20347 21926
subst 21916 21917 226 21922 21927
spec 20354 1 20355
subst 21914 20353 226 21928 21929
refl 21891
law 21931
subst 21913 20352 226 21930 21932
subst 21895 21896 21888 21911 21933
spec 15110 226 21877
subst 21887 21891 21888 21934 21935
subst 21887 21888 21700 21889 21936
* 226 203
* 13922 6
= 21939 15108
refl 21938
law 21941
subst 21940 203 226 13982 21942
* 1 6
= 21514 21944
refl 21511
law 21946
subst 21945 203 226 13982 21947
subst 21884 21938 21885 21943 21948
subst 21884 21885 21700 21937 21949
refl 21881
law 21951
subst 21883 21511 21700 21950 21952
* 1 21514
= 21515 21954
refl 21512
law 21956
subst 21955 203 226 13982 21957
subst 21697 21881 21701 21953 21958
subst 21697 21701 21509 21880 21959
refl 21513
law 21961
subst 21696 21512 21509 21960 21962
subst 21518 21678 21519 21695 21963
subst 21518 21519 21510 21677 21964
subst 21517 21513 21510 21965 21962
+ 51 226
+ 51 21698
* 21967 21968
+ 51 13922
+ 51 21702
* 21970 21971
= 21972 1
+ 1 21707
+ 51 21974
+ 21968 21975
+ 5 21709
+ 51 21977
+ 21971 21978
= 21979 1
+ 21698 21975
+ 51 21981
+ 21702 21978
+ 51 21983
= 21984 226
= 21983 1
+ 21494 21975
+ 1 21987
+ 349 21978
+ 5 21989
= 21990 8
= 21989 1
+ 21494 21974
+ 51 21993
+ 349 21977
+ 51 21995
= 21996 226
= 21995 1
spec 21731 21707 21732
subst 21998 21725 21507 21736 21999
refl 21994
law 22001
subst 21997 21993 21507 22000 22002
spec 21567 21974 21574
subst 21992 21994 21535 22003 22004
refl 21988
law 22006
subst 21991 21987 21535 22005 22007
spec 21738 21975 21739
subst 21986 21988 21536 22008 22009
subst 21986 21536 21509 21537 22010
refl 21982
law 22012
subst 21985 21981 21509 22011 22013
+ 21971 1
+ 51 21737
= 22015 22016
spec 20225 21698 20226
spec 22017 21975 22018
subst 21980 21982 21510 22014 22019
* 51 21968
* 226 21968
+ 22021 22022
* 51 21971
* 13922 21971
+ 22024 22025
= 22026 1
+ 21968 22022
+ 21971 22025
= 22029 22015
= 22025 1
+ 1 21503
+ 21968 22032
+ 5 21520
+ 21971 22034
= 22035 1
+ 21698 22032
+ 51 22037
+ 21702 22034
+ 51 22039
= 22040 226
= 22039 1
+ 21494 22032
+ 1 22043
+ 349 22034
+ 5 22045
= 22046 8
spec 21731 21503 21732
refl 22044
law 22049
subst 22047 22043 21707 22048 22050
spec 21738 22032 21739
subst 22042 22044 21974 22051 22052
refl 22038
law 22054
subst 22041 22037 21974 22053 22055
spec 22017 22032 22018
subst 22036 22038 21975 22056 22057
* 1 21968
+ 22021 22059
* 5 21971
+ 22024 22061
= 22062 1
+ 21968 22059
+ 21971 22061
= 22065 22015
= 22061 1
+ 52 21780
+ 8965 21782
= 22069 1
+ 1 21780
+ 5 21782
= 22072 8
refl 22071
law 22074
subst 22073 21780 21503 21789 22075
+ 1 21782
= 22069 22077
refl 22068
law 22079
subst 22078 52 1 18368 22080
subst 22070 22071 22032 22076 22081
spec 18375 21698 18376
subst 22067 22068 22032 22082 22083
refl 22064
law 22085
subst 22066 22059 22032 22084 22086
+ 1 22061
= 22062 22088
= 22024 1
+ 20332 21821
+ 20332 21823
= 22092 1
+ 51 21821
+ 51 21823
= 22095 226
refl 22094
law 22097
subst 22096 21821 21698 21850 22098
= 22092 21854
refl 22091
law 22101
subst 22100 20332 51 20347 22102
subst 22093 22094 21968 22099 22103
spec 20354 21698 20355
subst 22090 22091 21968 22104 22105
refl 22060
law 22107
subst 22089 22021 21968 22106 22108
subst 22063 22064 22033 22087 22109
spec 15110 21968 21877
subst 22031 22060 22033 22110 22111
subst 22031 22033 21975 22058 22112
refl 22028
law 22114
subst 22030 22022 21975 22113 22115
+ 1 22025
= 22026 22117
refl 22023
law 22119
subst 22118 22021 21968 22106 22120
subst 22027 22028 21976 22116 22121
* 21970 1
+ 55 15108
= 22123 22124
spec 15111 226 15112
spec 22125 21968 22126
subst 21973 22023 21976 22122 22127
subst 21973 21976 21510 22020 22128
* 203 1
s 22130
* 21967 22131
* 21970 21500
= 22133 22123
= 21500 1
+ 21698 51
+ 21702 51
= 22137 1
+ 51 21494
+ 1 22139
spec 7490 21494 7492
+ 21494 51
+ 1 22142
+ 349 51
+ 5 22144
= 22145 8
= 21565 21902
spec 15 21494 1836
spec 22147 51 22148
refl 22143
law 22150
subst 22146 22142 22139 22149 22151
spec 21738 51 21739
subst 22138 22143 22140 22152 22153
subst 22138 22140 21968 22141 22154
s 21698
= 1 22137
+ 21698 0
s 22158
+ 21702 0
s 22160
= 22161 203
add0 21698
law 22163
refl 22159
law 22165
subst 22162 22158 21698 22164 22166
addS 21698 0
law 22168
subst 22138 22159 22156 22167 22169
refl 22136
law 22171
subst 22157 22136 22156 22170 22172
= 21500 203
= 21499 1
* 226 1
* 13922 5
= 22177 1
+ 55 21494
+ 18744 349
= 22180 21902
refl 22179
law 22182
subst 22181 55 1 18831 22183
spec 15110 1 21877
subst 22178 22179 21698 22184 22185
= 21499 64
refl 22130
law 22188
subst 22187 203 226 13982 22189
subst 22175 22176 21698 22186 22190
refl 22131
law 22192
subst 22174 22130 21698 22191 22193
subst 22135 22156 22136 22173 22194
subst 22135 22136 21968 22155 22195
refl 22132
law 22197
subst 22134 22131 21968 22196 22198
* 1 21500
= 21501 22200
s 203
= 21498 1
+ 226 51
+ 13922 51
= 22205 1
+ 51 13962
+ 51 13965
= 22208 226
refl 22207
law 22210
subst 22209 13962 226 13964 22211
spec 20224 51 20769
subst 22206 22207 21967 22212 22213
s 226
= 1 22205
+ 226 0
s 22217
+ 13922 0
s 22219
= 22220 203
add0 226
law 22222
refl 22218
law 22224
subst 22221 22217 226 22223 22225
addS 226 0
law 22227
subst 22206 22218 22215 22226 22228
refl 22204
law 22230
subst 22216 22204 22215 22229 22231
= 21498 203
refl 22202
law 22234
subst 22233 203 226 13982 22235
subst 22203 22215 22204 22232 22236
subst 22203 22204 21967 22214 22237
* 22202 22131
refl 22239
law 22240
subst 22201 22202 21967 22238 22241
subst 21502 22132 21969 22199 22242
subst 21502 21969 21510 22129 22243
subst 21502 21510 21513 21966 22244
subst 21497 203 5 12389 22245
mp 21490 21491 22246
intro 22247
mp 21487 1836 22248
intro 22249
gen 22250
mp 206 21480 22251
intro 22252
dne 22253
intro 22254
gen 22255
mp 357 21478 22256
intro 22257
imp 239 3367
spec 199 0 1836
spec 22259 1 22260
mp 239 22261 1836
mp 3366 22262 7244
intro 22263
mp 202 11155 22264
intro 22265
gen 22266
mp 348 22258 22267
intro 22268
imp 326 89
all 22270
= 16925 17
imp 22272 89
all 22273
imp 22274 89
imp 22275 89
imp 626 22276
imp 22277 89
imp 22278 89
all 22279
imp 22280 89
* 203 5
spec 310 22282 1836
spec 22281 17 22283
imp 634 89
all 22285
imp 22286 89
spec 22285 1 1836
imp 16932 634
* 391 1
+ 22290 5
= 22291 522
imp 22292 89
all 22293
imp 22294 89
imp 22295 89
imp 807 22296
imp 22297 89
imp 22298 816
all 22299
= 319 529
imp 22301 89
all 22302
imp 22303 89
imp 22304 89
imp 317 22305
imp 22306 89
= 529 328
imp 22308 89
all 22309
imp 22310 89
imp 22311 89
imp 317 22312
imp 22313 89
imp 22307 22314
all 22315
all 22316
spec 339 122 1836
spec 22317 17 22318
spec 22300 5 22319
spec 22289 1 22320
mp 326 22321 1836
mp 335 22288 22322
intro 22323
mp 22287 1836 22324
intro 22325
gen 22326
mp 22271 22284 22327
intro 22328
dne 22329
gen 22330
gen 22331
gen 22332
mp 346 22269 22333
intro 22334
mp 325 1836 17055
intro 22336
dne 22337
mp 317 1836 22338
mp 323 1836 1836
intro 22340
intro 22341
mp 325 1836 22342
intro 22343
dne 22344
spec 474 1 1836
= 1 17068
subst 22347 319 137 1836 17077
subst 11122 319 328 17078 22348
mp 329 22346 22349
intro 22350
mp 476 1836 22351
intro 22352
gen 22353
mp 322 22345 22354
intro 22355
dne 22356
mp 332 22339 22357
intro 22358
intro 22359
gen 22360
gen 22361
gen 22362
gen 22363
mp 340 22335 22364
intro 22365
= 299 178
imp 22367 89
all 22368
imp 22369 89
imp 22370 89
imp 297 22371
imp 22372 89
imp 22373 89
all 22374
imp 22375 89
imp 309 22376
all 22377
+ 21481 5
= 22379 0
imp 22380 89
all 22381
imp 22382 89
imp 22383 89
imp 2560 22384
imp 22385 89
imp 22386 89
all 22387
imp 22388 89
ind 309
+ 58 0
= 22391 0
imp 22392 89
all 22393
imp 22394 89
imp 22395 89
imp 230 22396
imp 22397 89
spec 22387 0 1836
mp 230 1836 20732
* 203 0
+ 22401 0
= 22402 0
spec 22393 0 1836
* 6 0
+ 22405 0
= 22406 1
mul0 203
law 22408
add0 22401
law 22410
subst 22407 22401 0 22409 22411
mp 22403 22404 22412
intro 22413
mp 22395 22400 22414
intro 22415
mp 22398 22399 22416
intro 22417
mp 22389 22390 22418
+ 581 5
= 22420 293
imp 22421 89
all 22422
imp 22423 89
imp 22424 89
imp 19851 22425
imp 22426 89
imp 22427 89
all 22428
imp 22429 89
mp 303 1836 1836
intro 22431
intro 22432
mp 305 1836 22433
intro 22434
dne 22435
+ 17115 5
= 22437 571
imp 22438 89
all 22439
imp 22440 89
imp 22441 89
imp 19933 22442
imp 22443 89
imp 22444 89
all 22445
imp 22446 89
= 6 293
imp 22448 89
s 178
+ 22450 1
= 22451 571
imp 22452 89
all 22453
imp 22454 89
+ 581 178
= 22456 293
imp 22457 89
all 22458
imp 22459 89
imp 22460 89
imp 22455 22461
imp 22462 89
spec 22445 6 1836
imp 15118 89
s 293
+ 22466 1
= 22467 5
imp 22468 89
all 22469
imp 22470 89
imp 22465 22471
imp 2592 22472
spec 220 6 1836
spec 22473 293 22474
mp 16276 22475 1836
mp 22449 22476 1836
mp 22455 1836 22477
+ 298 6
= 22479 178
spec 22458 1 1836
+ 578 178
= 22482 1
s 299
s 17100
= 22485 203
refl 22484
law 22487
subst 22486 299 17 1836 22488
addS 298 5
law 22490
subst 22483 22484 178 22489 22491
mp 22480 22481 22492
intro 22493
mp 22460 22478 22494
intro 22495
mp 22463 22464 22496
intro 22497
mp 22447 1836 22498
intro 22499
+ 581 0
= 22501 293
imp 22502 89
all 22503
imp 22504 89
imp 22505 89
imp 17836 22506
imp 22507 89
spec 22445 0 1836
spec 230 122 1836
mp 17836 1836 22510
* 293 203
+ 22512 0
= 22513 178
spec 22503 203 1836
+ 17538 0
= 22516 1
+ 298 293
= 17382 1
+ 64 1
+ 64 178
= 22520 22521
= 1 571
= 1 178
refl 6
law 22525
subst 22524 6 293 1836 22526
refl 293
law 22528
subst 22523 293 6 22527 22529
+ 58 6
refl 22531
law 22532
subst 22522 6 293 22530 22533
subst 22519 22479 178 22492 22534
mulS 293 1
law 22536
add0 22512
law 22538
subst 22517 22512 22518 22537 22539
subst 22517 22518 178 22535 22540
mp 22514 22515 22541
intro 22542
mp 22505 22511 22543
intro 22544
mp 22508 22509 22545
intro 22546
mp 22447 1836 22547
intro 22548
mp 22449 22500 22549
intro 22550
dne 22551
mp 22447 1836 22552
intro 22553
gen 22554
mp 302 22436 22555
intro 22556
dne 22557
intro 22558
mp 305 1836 17271
intro 22560
dne 22561
mp 297 22559 22562
mp 22430 1836 22563
intro 22564
gen 22565
mp 308 1836 22566
intro 22567
dne 22568
intro 22569
gen 22570
mp 22378 22419 22571
gen 22572
mp 311 22366 22573
intro 22574
= 8 293
imp 22576 89
all 22577
imp 22578 89
imp 22579 278
imp 239 22580
all 22581
imp 22582 282
imp 22583 89
imp 22584 89
imp 239 22585
imp 22586 89
imp 22587 89
all 22588
imp 22589 89
imp 290 22590
all 22591
imp 1437 278
imp 239 22593
all 22594
imp 22595 210
imp 22596 89
imp 22597 89
imp 239 22598
imp 22599 89
imp 22600 89
all 22601
imp 22602 89
ind 290
= 59 178
imp 22605 89
all 22606
imp 22607 89
imp 1437 22608
imp 239 22609
all 22610
imp 112 89
imp 22611 22612
imp 22613 89
imp 22614 89
imp 230 22615
imp 22616 89
spec 22601 203 1836
mp 1437 15660 1836
mp 9011 9012 22619
intro 22620
dne 22621
intro 22622
intro 22623
gen 22624
mp 22611 1836 22625
mp 112 22626 16907
intro 22627
mp 22614 22400 22628
intro 22629
mp 22617 22618 22630
intro 22631
mp 22603 22604 22632
= 8 571
imp 22634 89
all 22635
imp 22636 89
imp 22637 278
imp 239 22638
all 22639
imp 645 89
imp 22640 22641
imp 22642 89
imp 22643 89
imp 239 22644
imp 22645 89
imp 22646 89
all 22647
imp 22648 89
* 5 178
= 226 22650
imp 22651 89
all 22652
imp 22653 89
* 17 293
= 59 22655
imp 22656 89
all 22657
imp 22658 89
imp 22579 22659
imp 239 22660
all 22661
= 123 22650
imp 22663 89
all 22664
imp 22665 89
imp 22666 89
imp 22662 22667
imp 22668 89
imp 22669 89
imp 22654 22670
imp 22671 89
spec 22647 21944 1836
= 226 178
imp 22674 89
all 22675
imp 22676 89
spec 246 1 1836
spec 245 6 22678
mp 239 22679 1836
spec 230 5 1836
mp 22677 22680 22681
mp 22654 1836 22682
imp 22524 89
= 70 158
imp 22685 89
all 22686
imp 22687 89
imp 1733 22688
spec 259 1 1836
spec 258 5 22690
spec 22689 178 22691
imp 373 426
imp 239 22693
spec 22694 1 1836
mp 239 22695 1836
spec 261 17 20056
spec 219 178 17641
mp 22579 22698 1836
mp 22684 22699 1836
mp 297 22697 22700
mp 274 22696 22701
mp 278 22692 22702
mp 22659 1836 22703
intro 22704
= 64 22650
spec 22657 5 1836
= 9495 22655
subst 6767 1 178 1836 6855
* 1 293
= 298 22710
spec 66 178 1836
spec 22711 5 22712
subst 22708 178 1 22709 22713
mp 22706 22707 22714
intro 22715
mp 22659 1836 22716
intro 22717
mp 22684 22705 22718
intro 22719
dne 22720
intro 22721
intro 22722
gen 22723
mp 22662 1836 22724
= 8 22650
imp 22726 89
all 22727
imp 22728 89
spec 2644 1 2645
spec 5418 21944 22730
mp 131 22731 1836
spec 269 1 1836
spec 268 6 22733
mp 22677 22734 22681
mp 22729 22732 22735
mp 22666 22725 22736
intro 22737
mp 22669 22683 22738
intro 22739
mp 22672 22673 22740
intro 22741
intro 22742
mp 131 1836 1836
intro 22744
intro 22745
mp 283 1836 22746
intro 22747
dne 22748
mp 131 22743 22749
intro 22750
mp 281 1836 1836
intro 22752
intro 22753
mp 283 1836 22754
intro 22755
dne 22756
mp 281 22751 22757
intro 22758
mp 284 1836 1836
intro 22760
intro 22761
mp 286 1836 22762
intro 22763
dne 22764
mp 284 22759 22765
intro 22766
mp 286 1836 16233
intro 22768
dne 22769
mp 239 22767 22770
intro 22771
mp 287 22772 1836
mp 22649 1836 22773
intro 22774
gen 22775
mp 289 1836 22776
intro 22777
dne 22778
intro 22779
gen 22780
mp 22592 22633 22781
gen 22782
mp 292 22575 22783
intro 22784
+ 6473 1
= 22786 69
imp 22787 89
all 22788
imp 22789 89
= 25 6473
imp 22791 89
all 22792
imp 22793 89
= 123 4401
imp 22795 89
all 22796
imp 22797 89
+ 4401 1
= 22799 5
imp 22800 89
all 22801
imp 22802 89
imp 22803 131
imp 22798 22804
spec 5419 8965 5420
spec 22805 59 22806
= 5 8965
spec 17644 8965 17645
= 1 6473
refl 8965
law 22811
subst 22810 8965 5 8974 22812
mp 22808 22809 22813
mp 22794 22807 22814
= 22799 158
imp 22816 89
all 22817
imp 22818 89
imp 239 22819
imp 4227 22820
= 157 1503
imp 22822 89
all 22823
imp 22824 89
imp 118 22825
imp 6352 22826
all 22827
= 2633 122
imp 22829 89
all 22830
imp 22831 89
= 10633 158
imp 22833 89
all 22834
imp 22835 89
imp 118 22836
imp 22832 22837
all 22838
all 22839
spec 167 5 1836
spec 22840 5 22841
spec 22828 51 22842
spec 22821 1 22843
mp 16268 22844 16270
mp 239 22845 1836
mp 22790 22815 22846
intro 22847
gen 22848
gen 22849
mp 270 22785 22850
intro 22851
+ 4152 1
= 22853 13965
imp 22854 89
all 22855
imp 22856 89
= 5314 18
imp 22858 89
all 22859
imp 22860 89
imp 22861 5416
all 22862
spec 176 5 1836
spec 22863 1 22864
spec 174 51 22865
= 179 13965
imp 22867 89
all 22868
imp 22869 89
= 22853 178
imp 22871 89
all 22872
imp 22873 89
+ 4156 1
= 22875 293
imp 22876 89
all 22877
imp 22878 89
= 22875 5
imp 22880 89
all 22881
imp 22882 89
imp 2592 22883
imp 22879 22884
+ 6289 1
= 22886 17
imp 22887 89
all 22888
imp 22889 89
= 22886 5
imp 22891 89
all 22892
imp 22893 89
imp 118 22894
imp 22890 22895
all 22896
spec 135 13965 1836
spec 22897 6 22898
spec 22885 13962 22899
= 13965 6
imp 15121 22883
spec 120 13965 1836
spec 22902 6 22903
subst 22524 6 13922 15132 22526
subst 15121 13922 6 22905 15119
mp 22901 22904 22906
mp 22874 22900 22907
= 7 13965
imp 22909 89
all 22910
imp 22911 89
= 675 178
imp 22913 89
all 22914
imp 22915 89
imp 196 2592
imp 22916 22917
spec 15696 203 15697
spec 22918 13962 22919
mp 183 22920 1836
= 203 13962
imp 13961 196
spec 120 203 1836
spec 22923 13962 22924
subst 13966 13962 226 13964 13980
subst 13961 226 13962 22926 13982
mp 22922 22925 22927
mp 22912 22921 22928
mp 22870 22908 22929
mp 22857 22866 22930
intro 22931
gen 22932
gen 22933
mp 263 22852 22934
intro 22935
= 1505 358
imp 22937 89
all 22938
imp 22939 89
* 122 64
= 22941 69
spec 22938 64 1836
* 137 9743
= 22944 1
* 248 5
* 1503 17
= 22947 9495
refl 22946
law 22949
subst 22948 248 17 1836 22950
= 1 22947
spec 19585 1 19586
spec 9680 5 22953
subst 22952 22946 22941 22954 22950
subst 22945 22946 69 22951 22955
mp 22942 22943 22956
intro 22957
mp 22940 1836 22958
intro 22959
gen 22960
mp 251 1836 22961
intro 22962
dne 22963
intro 22964
gen 22965
gen 22966
gen 22967
mp 260 22936 22968
intro 22969
+ 20332 1
= 22971 69
imp 22972 89
all 22973
imp 22974 89
= 226 20332
imp 22976 89
all 22977
imp 22978 89
= 22971 5
imp 22980 89
all 22981
imp 22982 89
imp 22983 239
imp 22979 22984
spec 9021 20332 9022
spec 22985 59 22986
= 51 20332
= 51 1
imp 22989 239
spec 120 51 1836
spec 22990 20332 22991
= 1 20332
refl 20332
law 22994
subst 22993 20332 51 20347 22995
mp 22988 22992 22996
mp 22979 22987 22997
= 22971 158
imp 22999 89
all 23000
imp 23001 89
imp 239 23002
imp 503 23003
= 17847 1503
imp 23005 89
all 23006
imp 23007 89
imp 118 23008
imp 369 23009
all 23010
spec 17862 5 17863
spec 23011 51 23012
spec 23004 1 23013
mp 235 23014 1836
mp 239 23015 1836
mp 22975 22998 23016
intro 23017
intro 23018
gen 23019
gen 23020
mp 247 22970 23021
intro 23022
imp 107 230
spec 185 0 1836
spec 23024 1 23025
mp 107 23026 2600
gen 23027
mp 231 23023 23028
intro 23029
spec 15696 1 15697
spec 2594 5 23031
spec 16663 1 16664
mp 118 23033 1836
mp 197 23034 1836
mp 196 23032 23035
mp 214 23036 1836
mp 15686 15687 23037
intro 23038
dne 23039
intro 23040
intro 23041
gen 23042
gen 23043
mp 225 23030 23044
intro 23045
mp 202 11155 1836
spec 837 1 1836
+ 571 5
= 23049 1
= 1 143
refl 145
law 23052
subst 23051 145 17 1836 23053
subst 6868 17 145 23054 6870
= 23049 138
+ 51 2683
+ 122 203
+ 137 6
= 1 23059
= 23059 1
+ 137 13922
= 23062 1
+ 51 882
= 23064 226
refl 7516
law 23066
subst 23065 123 2683 4068 23067
spec 13603 1 13604
subst 23063 7516 23057 23068 23069
= 23059 138
refl 23058
law 23072
subst 23071 203 226 13982 23073
subst 23061 7515 23057 23070 23074
subst 23060 23058 23057 23075 23073
+ 6285 1
+ 7513 5
= 23078 1
+ 7513 1
= 23080 13602
spec 20225 122 20226
spec 23081 1 23082
subst 23079 7516 23057 23068 23083
= 23049 13
refl 675
law 23086
subst 23085 293 6285 6314 23087
subst 23050 23077 23057 23084 23088
subst 23050 23057 23058 23076 23089
subst 23056 203 5 12389 23090
subst 23050 145 17 23055 23091
mp 2585 23048 23092
intro 23093
mp 839 1836 23094
intro 23095
gen 23096
mp 206 23047 23097
intro 23098
dne 23099
mp 2588 1836 23100
intro 23101
= 122 123
= 1 4161
refl 4159
law 23105
subst 23104 4159 17 4165 23106
subst 23103 0 1 7244 23107
subst 5226 25 5 1836 23108
mp 37 1836 23109
intro 23110
dne 23111
mp 2588 1836 23112
intro 23113
mp 202 23102 23114
intro 23115
dne 23116
mp 2588 1836 23117
intro 23118
gen 23119
mp 117 1836 23120
intro 23121
dne 23122
intro 23123
intro 23124
gen 23125
gen 23126
mp 221 23046 23127
intro 23128
= 8 178
imp 23130 89
all 23131
imp 23132 89
imp 749 23133
all 23134
imp 216 23135
all 23136
imp 107 89
imp 23138 1437
all 23139
ind 216
mp 107 1836 2600
intro 23142
dne 23143
intro 23144
gen 23145
mp 23140 23141 23146
= 25 293
imp 23148 89
all 23149
imp 23150 89
spec 185 1 1836
spec 184 17 23152
imp 22641 373
spec 23154 1 1836
= 572 6
imp 23156 89
all 23157
imp 23158 89
imp 645 23159
spec 185 17 1836
spec 23160 1 23161
mp 131 23162 1836
subst 2630 203 5 12389 23163
mp 2588 1836 23164
intro 23165
mp 282 23155 23166
mp 274 23153 23167
subst 22637 203 5 12389 23168
mp 23151 1836 23169
intro 23170
gen 23171
mp 206 23047 23172
intro 23173
dne 23174
mp 23133 1836 23175
intro 23176
spec 107 6 1836
subst 22579 0 1 7244 23178
mp 23133 1836 23179
intro 23180
mp 202 23177 23181
intro 23182
dne 23183
intro 23184
gen 23185
intro 23186
gen 23187
mp 23137 23147 23188
mp 217 23129 23189
intro 23190
= 203 0
imp 23192 89
= 6 203
imp 23194 89
all 23195
imp 23196 89
imp 23193 23197
imp 208 23198
all 23199
= 0 0
imp 23201 89
= 0 203
imp 23203 89
all 23204
imp 23205 89
imp 23202 23206
ind 208
mp 23201 1836 3376
intro 23209
dne 23210
intro 23211
mp 23207 23208 23212
= 203 203
spec 23195 1 1836
refl 203
law 23216
mp 23214 23215 23217
intro 23218
intro 23219
intro 23220
gen 23221
mp 23200 23213 23222
mp 209 23191 23223
intro 23224
mp 196 23032 1836
spec 119 5 15661
subst 7222 5 1 1836 7224
mp 6767 23227 23228
mp 214 23226 23229
mp 15686 15687 23230
intro 23231
intro 23232
gen 23233
gen 23234
mp 200 23225 23235
intro 23236
nz 1
law 23238
+ 5 203
= 23240 9517
+ 1 6
= 23242 8103
= 6 0
imp 23243 23244
+ 1 178
= 23246 13
= 178 5
imp 23247 23248
all 23249
spec 46 203 1836
spec 23250 0 23251
spec 23245 5 23252
+ 17 6
= 23254 1
= 1 4159
refl 9517
law 23257
subst 23256 9517 5 9519 23258
subst 20749 5 9517 23259 1836
+ 17 13922
= 23261 1
spec 7504 1 7505
subst 23262 7489 20746 20756 23263
= 23254 25
refl 23240
law 23266
subst 23265 203 226 13982 23267
subst 23255 7488 20746 23264 23268
subst 23255 20746 7 20767 23269
subst 23255 7 9517 23260 23270
mp 23241 23253 23271
mp 23192 23239 23272
mp 89 1836 23273
intro 23274
gen 23275
mp 189 1836 23276
intro 23277
dne 23278
intro 23279
gen 23280
mp 192 23237 23281
intro 23282
spec 22914 1 1836
= 15488 203
subst 6227 25 5 1836 6230
subst 7222 5 25 23286 7224
= 15488 1
+ 51 42
s 25
= 1 15489
= 15489 1
+ 42 51
+ 1272 51
= 23294 1
+ 1 4149
spec 7490 17 7492
+ 1 4152
+ 5 4156
= 23299 8
refl 23298
law 23301
subst 23300 4152 4149 4155 23302
spec 13107 51 13108
subst 23295 23298 23296 23303 23304
subst 23295 23296 23289 23297 23305
= 1 23294
s 6486
+ 1272 0
s 23309
= 23310 203
refl 23308
law 23312
subst 23311 6486 42 6488 23313
addS 42 0
law 23315
subst 23295 23308 6216 23314 23316
refl 23293
law 23318
subst 23307 23293 6216 23317 23319
= 15489 203
refl 23290
law 23322
subst 23321 25 42 6228 23323
subst 23292 6216 23293 23320 23324
subst 23292 23293 23289 23306 23325
subst 23291 23290 23289 23326 23323
+ 6285 5
= 23328 1
+ 51 145
= 23330 226
refl 7503
law 23332
subst 23331 25 42 6228 23333
= 23077 7516
spec 20225 17 20226
spec 23335 1 23336
subst 23329 7503 23289 23334 23337
= 15488 13
refl 179
law 23340
subst 23339 178 4149 4183 23341
subst 23288 20757 23289 23338 23342
subst 23288 23289 23290 23327 23343
subst 23285 25 5 23287 23344
mp 180 23284 23345
intro 23346
mp 22916 1836 23347
intro 23348
gen 23349
mp 117 1836 23350
intro 23351
dne 23352
intro 23353
gen 23354
gen 23355
mp 186 23283 23356
intro 23357
spec 140 1 1836
+ 123 5
= 23360 18
= 5314 123
= 882 122
imp 23362 23363
= 4589 8
= 890 5
imp 23365 23366
all 23367
spec 40 123 1836
spec 23368 17 23369
spec 23364 5 23370
= 883 1
+ 1 1272
= 1 5281
= 5281 1
= 5293 1
+ 5 2683
spec 32 122 7349
= 5304 25
refl 6604
law 23380
subst 23379 123 2683 4068 23381
+ 1106 1
= 23383 14142
spec 5343 122 5344
spec 23384 1 23385
subst 23376 6604 23377 23382 23386
subst 23376 23377 23373 23378 23387
= 5281 13
refl 169
law 23390
subst 23389 145 1272 10317 23391
subst 23375 6489 23373 23388 23392
subst 23374 169 23373 23393 23391
+ 2683 5
= 5329 1
+ 1 145
= 5332 8
refl 23397
law 23399
subst 23398 145 1272 10317 23400
= 4418 4559
spec 22 122 4522
spec 23402 5 23403
subst 23396 23397 23373 23401 23404
= 883 42
refl 23360
law 23407
subst 23406 123 2683 4068 23408
subst 23372 23395 23373 23405 23409
subst 23372 23373 169 23394 23410
subst 23372 169 18 1836 23411
mp 23361 23371 23412
mp 124 23359 23413
intro 23414
mp 142 1836 23415
intro 23416
gen 23417
mp 172 1836 23418
intro 23419
dne 23420
intro 23421
gen 23422
gen 23423
gen 23424
mp 177 23358 23425
intro 23426
* 374 122
+ 23428 1
= 23429 156
imp 23430 89
all 23431
imp 23432 89
* 522 137
+ 23434 1
= 23435 23428
imp 23436 89
all 23437
imp 23438 89
+ 9599 1505
+ 23428 23440
= 23441 156
spec 23437 23440 1836
+ 18923 64
+ 23434 23444
= 23445 9502
= 1 940
subst 23447 485 137 1836 11004
subst 17070 137 485 23448 11127
* 940 5
+ 18923 23450
+ 23434 23451
* 940 1
= 23452 23453
subst 4064 123 17 1836 4070
subst 6868 17 123 23455 6870
= 23452 1
+ 9599 19025
+ 13934 23458
+ 64 23459
* 485 123
* 940 882
= 1 23462
= 23462 1
* 7909 2683
* 13664 2685
= 23466 1
+ 64 9599
+ 13934 19025
+ 23468 23469
+ 9743 18923
* 137 522
+ 9738 23472
+ 23471 23473
= 23474 1
+ 9599 23469
+ 64 23476
+ 18923 23473
+ 9743 23478
= 23479 18940
+ 18923 18192
+ 9738 20210
= 23481 23482
spec 21179 13934 21180
spec 23483 19025 23484
refl 23477
law 23486
subst 23480 23476 23459 23485 23487
+ 23471 1
+ 9743 20210
= 23489 23490
spec 19045 9599 19046
spec 23491 23469 23492
subst 23475 23477 23460 23488 23493
* 5 2683
* 374 2683
+ 23495 23496
* 17 2685
* 522 2685
+ 23498 23499
= 23500 1
+ 23468 23496
+ 23471 23499
= 23503 23489
= 23499 1
+ 1472 23428
+ 4299 23434
= 23507 1
+ 13934 23428
+ 9738 23434
= 23510 18192
spec 18760 122 18761
refl 23509
law 23513
subst 23511 23428 19025 23512 23514
+ 1 23434
= 23507 23516
refl 23506
law 23518
subst 23517 1472 13934 18762 23519
subst 23508 23509 23469 23515 23520
spec 10768 1 10769
spec 13953 122 23522
subst 23505 23506 23469 23521 23523
refl 23502
law 23525
subst 23504 23496 23469 23524 23526
+ 1 23499
= 23500 23528
= 23498 1
+ 59 9599
+ 69 18923
= 23532 21016
refl 23531
law 23534
subst 23533 59 64 20268 23535
spec 18324 1 18325
spec 72 122 23537
subst 23530 23531 23468 23536 23538
refl 23497
law 23540
subst 23529 23495 23468 23539 23541
subst 23501 23502 23470 23527 23542
* 13664 1
+ 70 4301
= 23544 23545
* 145 1
+ 248 59
= 23547 23548
all 23549
spec 80 5 1836
spec 23550 374 23551
spec 23546 2683 23552
subst 23467 23497 23470 23543 23553
subst 23467 23470 23460 23494 23554
* 7909 123
* 13664 882
= 23557 23544
refl 23556
law 23559
subst 23558 123 2683 4068 23560
* 1 882
= 23462 23562
spec 4499 5 4500
refl 23461
law 23565
subst 23563 485 7909 23564 23566
subst 23464 23556 23465 23561 23567
subst 23464 23465 23460 23555 23568
subst 23463 23461 23460 23569 23566
+ 13934 9599
+ 64 23571
+ 19025 23572
+ 9738 18923
+ 9743 23574
+ 23472 23575
= 23576 1
+ 19025 23571
+ 64 23578
+ 23472 23574
+ 9743 23580
= 23581 18940
= 23580 1
+ 19025 9599
+ 13934 23584
+ 23472 18923
+ 9738 23586
= 23587 18192
+ 23472 1
+ 1 23472
= 23589 23590
spec 15 19025 1836
spec 23591 9599 23592
refl 23585
law 23594
subst 23588 23584 23458 23593 23595
+ 23472 18192
+ 9738 23589
= 23597 23598
* 374 529
+ 23600 8
+ 23600 1
+ 5 23602
= 23601 23603
all 23604
spec 34 19025 1836
spec 23605 13934 23606
spec 23599 9599 23607
subst 23583 23585 23459 23596 23608
refl 23579
law 23610
subst 23582 23578 23459 23609 23611
+ 23472 18940
+ 9743 23589
= 23613 23614
spec 23605 64 23606
spec 23615 23571 23616
subst 23577 23579 23460 23612 23617
* 485 1
+ 9599 23619
+ 19025 23620
+ 23472 23451
= 23622 23589
= 23451 1
+ 64 13934
+ 9599 23625
+ 9743 9738
+ 18923 23627
= 23628 1
+ 9599 13934
+ 64 23630
+ 18923 9738
+ 9743 23632
= 23633 18940
spec 21017 13934 21018
refl 23631
law 23636
subst 23634 23630 23571 23635 23637
+ 18923 18940
= 23639 23490
spec 21179 64 21180
spec 23640 13934 23641
subst 23629 23631 23572 23638 23642
= 23451 20210
= 23450 1
* 7909 1
* 13664 5
= 23647 1
+ 59 1472
+ 69 4299
= 23650 1
+ 64 1472
+ 9743 4299
= 23653 18940
refl 23652
law 23655
subst 23654 1472 13934 18762 23656
= 23650 10737
refl 23649
law 23659
subst 23658 59 64 20268 23660
subst 23651 23652 23625 23657 23661
spec 23546 1 23552
subst 23648 23649 23625 23662 23663
= 23450 64
refl 23619
law 23666
subst 23665 485 7909 23564 23667
subst 23645 23646 23625 23664 23668
refl 23620
law 23670
subst 23644 23619 23625 23669 23671
subst 23624 23626 23572 23643 23672
refl 23621
law 23674
subst 23623 23620 23572 23673 23675
+ 1 23451
= 23452 23677
+ 23428 23620
refl 23679
law 23680
subst 23678 23428 19025 23512 23681
subst 23457 23621 23573 23676 23682
subst 23457 23573 23460 23618 23683
subst 23457 23460 23461 23570 23684
subst 23454 123 17 23456 23685
subst 23446 485 137 23449 23686
mp 23442 23443 23687
intro 23688
mp 23439 1836 23689
intro 23690
gen 23691
mp 126 1836 23692
intro 23693
dne 23694
mp 23433 1836 23695
intro 23696
gen 23697
mp 141 1836 23698
intro 23699
dne 23700
intro 23701
intro 23702
gen 23703
gen 23704
gen 23705
gen 23706
mp 168 23427 23707
intro 23708
= 4467 143
imp 23710 89
all 23711
imp 23712 89
+ 1853 1
= 23714 1786
imp 23715 89
all 23716
imp 23717 89
+ 1786 8
= 23719 143
spec 23716 8 1836
+ 1853 18
= 23722 2683
+ 940 1
= 23722 23724
= 23722 1
+ 1 12988
+ 485 123
+ 940 882
= 1 23729
= 23729 1
+ 7909 2683
+ 13664 2685
= 23733 1
+ 5 4482
spec 32 4477 7349
+ 5 4465
+ 17 2704
= 23738 25
refl 23737
law 23740
subst 23739 4465 4482 4545 23741
+ 13664 1
+ 17 4497
= 23743 23744
spec 5343 374 5344
spec 23745 2683 23746
subst 23734 23737 23735 23742 23747
subst 23734 23735 23727 23736 23748
+ 7909 123
+ 13664 882
= 23751 23743
refl 23750
law 23753
subst 23752 123 2683 4068 23754
= 23729 7375
refl 23728
law 23757
subst 23756 485 7909 23564 23758
subst 23731 23750 23732 23755 23759
subst 23731 23732 23727 23749 23760
subst 23730 23728 23727 23761 23758
+ 4477 13
+ 4484 2617
= 23764 1
+ 1 7909
+ 122 23766
+ 5 13664
+ 137 23768
= 23769 1
+ 122 7909
+ 1 23771
+ 137 13664
+ 5 23773
= 23774 8
spec 14143 374 14144
refl 23772
law 23777
subst 23775 23771 12988 23776 23778
spec 4560 7909 4565
subst 23770 23772 23727 23779 23780
+ 374 13
+ 122 23782
+ 522 2617
+ 137 23784
= 23785 138
= 23784 1
+ 1 485
+ 5 940
= 23789 8
refl 23788
law 23791
subst 23790 485 7909 23564 23792
spec 4536 5 4543
subst 23787 23788 23766 23793 23794
refl 23783
law 23796
subst 23786 23782 23766 23795 23797
spec 4507 13 4513
subst 23765 23783 23767 23798 23799
subst 23765 23767 23727 23781 23800
+ 4477 8
+ 4484 18
= 23803 4505
refl 23802
law 23805
subst 23804 8 13 7389 23806
+ 1 18
= 23722 23808
refl 23719
law 23810
subst 23809 1786 4477 4501 23811
subst 23726 23802 23763 23807 23812
subst 23726 23763 23727 23801 23813
subst 23726 23727 23728 23762 23814
subst 23725 123 17 23456 23815
subst 23723 485 137 23449 23816
mp 23720 23721 23817
intro 23818
mp 23718 1836 23819
intro 23820
gen 23821
mp 126 1836 23822
intro 23823
dne 23824
mp 23713 1836 23825
intro 23826
gen 23827
mp 141 1836 23828
intro 23829
dne 23830
intro 23831
intro 23832
gen 23833
gen 23834
gen 23835
gen 23836
mp 155 23709 23837
intro 23838
= 4558 17
spec 22830 8 1836
= 7319 13
= 1 890
subst 23843 882 122 1836 4629
subst 20011 122 882 23844 7615
subst 23842 882 122 23845 7425
subst 7371 123 17 23456 23846
mp 23840 23841 23847
intro 23848
mp 22832 1836 23849
intro 23850
gen 23851
mp 126 1836 23852
intro 23853
dne 23854
mp 5416 1836 23855
intro 23856
gen 23857
mp 126 1836 23858
intro 23859
dne 23860
intro 23861
intro 23862
gen 23863
gen 23864
gen 23865
mp 136 23839 23866
intro 23867
= 9517 1
spec 116 0 1836
= 4159 1
subst 23871 5 1 1836 9519
mp 23869 23870 23872
intro 23873
intro 23874
gen 23875
gen 23876
mp 121 23868 23877
intro 23878
= 13962 203
spec 110 51 1836
= 1 6
subst 23882 203 226 13982 23217
subst 13967 226 203 23883 13964
mp 23880 23881 23884
intro 23885
gen 23886
mp 113 23879 23887
intro 23888
spec 105 1 1836
spec 3 1 1836
mp 3 23890 23891
intro 23892
gen 23893
mp 108 23889 23894
intro 23895
= 8103 1
spec 100 0 1836
mp 23897 23898 13972
intro 23899
gen 23900
mp 103 23896 23901
intro 23902
* 1 0
= 23904 0
spec 95 0 1836
mul0 1
law 23907
mp 23905 23906 23908
intro 23909
gen 23910
mp 98 23903 23911
intro 23912
spec 90 51 1836
mp 53 23914 18368
intro 23915
gen 23916
mp 93 23913 23917
intro 23918
* 69 203
* 5 203
* 17 23921
= 23920 23922
imp 84 23923
all 23924
* 59 0
* 5 23904
= 23926 23927
ind 84
* 69 0
= 23930 1
= 6471 70
= 1 8963
refl 23904
law 23934
subst 23933 23904 0 23908 23935
refl 8963
law 23937
subst 23932 0 23904 23936 23938
= 1 6471
subst 23940 8963 0 8988 23938
subst 3366 8963 23927 23939 23941
mul0 59
law 23943
subst 23931 0 23927 23942 23944
mp 23928 23929 23945
* 358 6
= 23947 1
+ 82 69
* 358 5
+ 23950 358
= 23951 1
+ 83 69
+ 21420 358
= 23954 1
+ 59 5
* 17 23956
+ 69 17
* 122 23958
= 23959 248
* 17 6
= 1 23961
mulS 5 1
law 23963
refl 23921
law 23965
subst 23962 23921 23956 23964 23966
refl 23957
law 23968
subst 23960 23956 23921 23967 23969
= 1 23959
+ 69 1
* 122 23972
+ 21420 248
= 23973 23974
spec 19109 59 19110
spec 23975 5 23976
subst 23971 23957 23953 23977 23969
subst 23955 23957 23922 23970 23978
= 23951 20556
refl 23949
law 23981
subst 23980 82 83 1836 23982
subst 23952 23953 23922 23979 23983
mulS 69 1
law 23985
subst 23948 23949 23922 23984 23986
intro 23987
gen 23988
mp 23925 23946 23989
gen 23990
gen 23991
mp 87 23919 23992
intro 23993
* 1567 5
= 23995 1
* 1 18
* 5 1567
= 23998 1
+ 9495 64
+ 9599 9743
= 24001 1
+ 70 64
+ 158 9743
= 24004 10833
spec 66 1 1836
spec 65 5 24006
refl 24003
law 24008
subst 24005 64 59 24007 24009
= 24001 15191
spec 65 17 24006
refl 24000
law 24013
subst 24011 9495 70 24012 24014
subst 24002 24003 77 24010 24015
* 5 123
+ 9599 59
= 24017 24018
spec 73 17 18360
spec 24019 5 24020
subst 23999 24000 77 24016 24021
* 1567 1
* 1 1567
= 24023 24024
spec 66 18 1836
spec 24025 1 24026
subst 23996 23997 77 24022 24027
gen 24028
gen 24029
gen 24030
mp 81 23994 24031
intro 24032
* 17 23240
* 17 203
+ 69 24035
= 24034 24036
imp 72 24037
all 24038
* 5 8103
+ 59 8963
= 24040 24041
ind 72
* 17 9517
= 24044 1
+ 59 0
+ 69 0
= 24047 23972
refl 24046
law 24049
subst 24048 0 8963 23941 24050
= 1 24047
add0 59
law 24053
subst 24052 24046 59 24054 24050
subst 762 24046 24041 24051 24055
= 24044 70
refl 24040
law 24058
subst 24057 8103 1 13972 24059
subst 24045 59 24041 24056 24060
mp 24042 24043 24061
* 122 23254
= 24063 1
* 17 9
s 18
* 122 24066
= 24067 1
+ 68 17
* 122 18
+ 24070 122
= 24071 1
+ 71 17
+ 358 158
+ 24074 122
= 24075 1
+ 70 17
+ 69 24077
+ 158 122
+ 358 24079
+ 358 1
= 24080 24081
* 122 6
= 1 24083
mulS 17 1
law 24085
refl 24035
law 24087
subst 24084 24035 24077 24086 24088
refl 24078
law 24090
subst 24082 24077 24035 24089 24091
+ 24074 1
+ 358 10833
= 24093 24094
+ 18896 5
+ 24096 1
+ 18896 8
= 24097 24098
all 24099
spec 23 69 1836
spec 24100 70 24101
spec 24095 17 24102
subst 24076 24078 24036 24092 24103
= 24071 2683
refl 24069
law 24106
subst 24105 68 71 1836 24107
subst 24072 24073 24036 24104 24108
mulS 17 8
law 24110
subst 24068 24069 24036 24109 24111
= 24063 248
addS 5 1
law 24114
refl 24034
law 24116
subst 24113 23240 9 24115 24117
subst 24064 24065 24036 24112 24118
intro 24119
gen 24120
mp 24039 24062 24121
gen 24122
gen 24123
mp 75 24033 24124
intro 24125
= 23921 22282
imp 65 24127
all 24128
= 23904 48
ind 65
= 8963 1
subst 7264 48 0 7262 7266
subst 24132 0 48 24133 23908
mp 24130 24131 24134
= 23961 1
= 23958 1
+ 64 5
= 1 14758
spec 62 1 1836
spec 61 5 24140
refl 22282
law 24142
subst 24139 22282 24138 24141 24143
= 23958 42
refl 23956
law 24146
subst 24145 59 64 1836 24147
subst 24137 24138 22282 24144 24148
subst 24136 23956 22282 24149 23964
intro 24150
gen 24151
mp 24129 24135 24152
gen 24153
mp 67 24126 24154
intro 24155
* 6 203
+ 23921 203
= 24157 24158
imp 61 24159
all 24160
+ 23904 0
= 22401 24162
ind 61
= 22405 1
+ 8963 0
= 1 24166
add0 23904
law 24168
refl 24162
law 24170
subst 24167 24162 23904 24169 24171
subst 3366 23904 24162 24172 23936
subst 24165 0 24162 24173 22409
mp 24163 24164 24174
* 178 6
= 24176 1
+ 20981 178
= 24178 1
+ 60 6
+ 69 5
+ 24181 178
= 24182 1
+ 60 5
s 24184
+ 24181 17
s 24186
= 24187 1
+ 23956 1
s 24189
+ 23958 5
s 24191
= 24192 1
+ 23956 203
+ 23958 6
= 24195 23242
refl 24194
law 24197
subst 24196 23956 23921 23967 24198
= 1 24195
addS 23956 1
law 24201
subst 24200 24194 24190 24202 24198
subst 24193 24194 24158 24199 24203
= 24187 203
+ 24181 1
+ 23972 5
= 24206 24207
+ 455 1
+ 24081 5
= 24209 24210
all 24211
spec 29 59 1836
spec 24212 1 24213
spec 24208 5 24214
refl 24185
law 24216
subst 24205 24184 24189 24215 24217
subst 24188 24190 24158 24204 24218
addS 60 5
law 24220
subst 24183 24185 24158 24219 24221
= 24178 23246
subst 24223 58 60 1836 22533
subst 24179 24180 24158 24222 24224
mulS 6 1
law 24226
subst 24177 22531 24158 24225 24227
intro 24228
gen 24229
mp 24161 24175 24230
gen 24231
mp 63 24156 24232
intro 24233
* 51 203
= 24235 203
imp 56 24236
all 24237
* 51 0
= 24239 0
ind 56
mul0 51
law 24242
mp 24240 24241 24243
* 51 6
= 24245 1
+ 55 51
+ 18744 51
= 24248 1
+ 55 0
s 24250
+ 18744 0
s 24252
= 24253 1
s 55
s 18744
= 24256 203
refl 24255
law 24258
subst 24257 55 1 1836 24259
= 24253 203
add0 55
law 24262
refl 24251
law 24264
subst 24261 24250 55 24263 24265
subst 24254 24255 203 24260 24266
addS 55 0
law 24268
subst 24249 24251 203 24267 24269
mulS 51 1
law 24271
subst 24246 24247 203 24270 24272
intro 24273
gen 24274
mp 24238 24244 24275
mp 57 24234 24276
intro 24277
= 8965 1
+ 23904 1
+ 8963 5
= 24281 1
= 24281 13
refl 24280
law 24284
subst 24283 23904 0 23908 24285
subst 24282 2 1 23891 24286
mulS 1 0
law 24288
subst 24279 24280 1 24287 24289
gen 24290
mp 54 24278 24291
intro 24292
* 0 203
= 24294 0
imp 49 24295
all 24296
* 0 0
= 24298 0
ind 49
mul0 0
law 24301
mp 24299 24300 24302
* 0 6
= 24304 1
+ 48 0
+ 7263 0
= 24307 1
add0 48
law 24309
subst 24308 48 0 1836 24310
mulS 0 1
law 24312
subst 24305 24306 0 24311 24313
intro 24314
gen 24315
mp 24297 24303 24316
mp 50 24293 24317
intro 24318
= 123 25
imp 24320 17099
= 138 8
= 137 5
imp 24322 24323
all 24324
spec 40 17 1836
spec 24325 5 24326
spec 24321 1 24327
= 145 1
spec 14 5 13963
subst 6226 13 8 24330 1836
subst 24329 42 8 24331 6228
mp 36 24328 24332
intro 24333
gen 24334
gen 24335
gen 24336
mp 47 24319 24337
intro 24338
+ 17 203
= 24340 23240
imp 24341 37
imp 38 24342
all 24343
= 9517 8103
imp 24345 114
ind 38
subst 23871 8103 1 13972 1836
subst 7135 9517 1 24348 23259
intro 24349
mp 24346 24347 24350
= 23290 9
inj 25 8
law 24353
+ 122 6
= 24355 1
subst 24356 23240 9 24115 1836
= 1 24355
addS 17 1
law 24359
refl 24340
law 24361
subst 24358 24340 23290 24360 24362
subst 23292 24340 9 24357 24363
mp 24352 24354 24364
mp 36 1836 24365
intro 24366
intro 24367
gen 24368
mp 24344 24351 24369
gen 24370
gen 24371
mp 41 24339 24372
intro 24373
+ 122 18
= 24375 1
+ 1567 5
= 24377 1
+ 2617 1
= 8985 5298
spec 5343 17 5344
spec 24380 1 24381
= 24377 13
refl 19
law 24384
subst 24383 18 2617 5243 24385
subst 24378 24379 31 24382 24386
= 1 24377
= 8858 5297
spec 5316 5 5317
spec 24389 1 24390
subst 24388 19 20 24391 24385
subst 24376 19 31 24387 24392
gen 24393
gen 24394
gen 24395
mp 35 24374 24396
intro 24397
+ 17 13
+ 145 17
= 1 24400
spec 5316 1 5317
spec 5342 5 24402
refl 26
law 24404
subst 24401 26 24399 24403 24405
= 24375 123
refl 20
law 24408
subst 24407 8 13 7389 24409
subst 24376 24399 26 24406 24410
subst 24378 20 26 24411 24391
gen 24412
gen 24413
gen 24414
mp 30 24398 24415
intro 24416
+ 18 203
+ 17 23240
= 24418 24419
imp 21 24420
all 24421
+ 8 0
+ 5 8103
= 24423 24424
ind 21
+ 18 0
= 24427 1
= 1 9517
refl 8103
law 24430
subst 24429 8103 1 13972 24431
subst 15703 1 8103 24432 15705
add0 8
law 24434
subst 24428 8 24424 24433 24435
mp 24425 24426 24436
+ 1567 6
= 24438 1
s 19
s 24377
= 24441 1
s 20
s 24375
= 24444 1
+ 17 9
+ 122 24066
= 24447 123
= 1 23254
subst 24449 23240 9 24115 23267
refl 24446
law 24451
subst 24448 9 23240 24450 24452
= 1 24447
addS 17 8
law 24455
subst 24454 24446 24443 24456 24452
subst 24445 24446 24419 24453 24457
= 24441 203
refl 24440
law 24460
subst 24459 19 20 1836 24461
subst 24442 24443 24419 24458 24462
addS 18 1
law 24464
subst 24439 24440 24419 24463 24465
intro 24466
gen 24467
mp 24422 24437 24468
gen 24469
gen 24470
mp 24 24417 24471
intro 24472
= 23240 20741
imp 14 24474
all 24475
= 8103 2
ind 14
= 1 10518
refl 2
law 24480
subst 24479 2 1 23891 24481
subst 23869 1 2 24482 13972
mp 24477 24478 24483
= 24066 1
s 13
= 1 20744
spec 11 1 1836
spec 10 5 24488
subst 24487 20741 24486 24489 20773
= 24066 203
refl 9
law 24492
subst 24491 8 13 1836 24493
subst 24485 24486 20741 24490 24494
subst 23255 9 20741 24495 24115
intro 24496
gen 24497
mp 24476 24484 24498
gen 24499
mp 16 24473 24500
intro 24501
+ 6 203
s 23240
= 24503 24504
imp 10 24505
all 24506
+ 203 0
= 24508 13968
ind 10
+ 6 0
= 24511 1
subst 23194 1 8103 24432 23217
add0 203
law 24514
subst 24512 203 13968 24513 24515
mp 24509 24510 24516
+ 178 6
= 24518 1
s 7
s 20747
= 24521 1
s 9
s 24066
= 24524 203
refl 24523
law 24526
subst 24525 9 23240 24450 24527
= 24521 203
refl 24520
law 24530
subst 24529 7 9 1836 24531
subst 24522 24523 24504 24528 24532
addS 6 1
law 24534
subst 24519 24520 24504 24533 24535
intro 24536
gen 24537
mp 24507 24517 24538
gen 24539
mp 12 24502 24540
intro 24541
+ 0 203
= 24543 203
imp 3 24544
all 24545
+ 0 0
= 24547 0
ind 3
add0 0
law 24550
mp 24548 24549 24551
+ 0 6
= 24553 1
s 2
s 10518
= 24556 203
refl 24555
law 24558
subst 24557 2 1 1836 24559
addS 0 1
law 24561
subst 24554 24555 203 24560 24562
intro 24563
gen 24564
mp 24546 24552 24565
mp 4 24542 24566"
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
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 10
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 4
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 7
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 6
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 2
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 7
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 1
theorem result15 : part15.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part15.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 10 result7
    (link Peanis.Theory.pa target part7.rest 4 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 7 result11
    (link Peanis.Theory.pa target part11.rest 6 result12
    (link Peanis.Theory.pa target part12.rest 2 result13
    (link Peanis.Theory.pa target part13.rest 7 result14
    (link Peanis.Theory.pa target part14.rest 1 result15 bodyOk))))))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (((((∀ n7 : Nat, (((n6 * n7) = n5) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n4) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → ((∀ n8 : Nat, (((n7 * n8) = n6) → False)) → False)))) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((((n2 + n4) + n5) + n7) = (n3 + n6)) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ ((n2 + n7) + n4)) + n8) = n3) → False)) → False) → (∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (n2 + n7)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (n2 + n7)) * n1))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ ((n2 + n7) + n4)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ ((n2 + n7) + n4)) * n1))) + n8)) → False)) → False) → False)) → False)) → ((((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ ((n2 + n7) + n4)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ ((n2 + n7) + n4)) * n1))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (n2 + n7)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (n2 + n7)) * n1))) + n8)) → False)) → False) → False)) → False)) → False)) → False)))) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ ((n2 + n7) + n5)) + n8) = n3) → False)) → False) → (∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (n2 + n7)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (n2 + n7)) * n1))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ ((n2 + n7) + n5)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ ((n2 + n7) + n5)) * n1))) + n8)) → False)) → False) → False)) → False)) → ((((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ ((n2 + n7) + n5)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ ((n2 + n7) + n5)) * n1))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (n2 + n7)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (n2 + n7)) * n1))) + n8)) → False)) → False) → False)) → False)) → False)) → False)))) → (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ ((n2 + n7) + n6)) + n8) = n3) → False)) → False) → (∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (n2 + n7)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (n2 + n7)) * n1))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ ((n2 + n7) + n6)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ ((n2 + n7) + n6)) * n1))) + n8)) → False)) → False) → False)) → False)) → ((((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ ((n2 + n7) + n6)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ ((n2 + n7) + n6)) * n1))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (n2 + n7)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (n2 + n7)) * n1))) + n8)) → False)) → False) → False)) → False)) → False)) → False))))))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, ((n6 * n7) = n4)) ∧ ((∃ n7 : Nat, ((n6 * n7) = n5)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n4)) → ((∃ n8 : Nat, ((n7 * n8) = n5)) → (∃ n8 : Nat, ((n7 * n8) = n6))))))) → ((∃ n7 : Nat, ((((n2 + n4) + n5) + n7) = (n3 + n6))) → ((∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ ((n2 + n7) + n4)) + n8) = n3)) → (∀ n8 : Nat, ((((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (n2 + n7)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (n2 + n7)) * n1))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ ((n2 + n7) + n4)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ ((n2 + n7) + n4)) * n1))) + n8))))) ∧ (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ ((n2 + n7) + n4)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ ((n2 + n7) + n4)) * n1))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (n2 + n7)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (n2 + n7)) * n1))) + n8))))))))) → ((∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ ((n2 + n7) + n5)) + n8) = n3)) → (∀ n8 : Nat, ((((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (n2 + n7)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (n2 + n7)) * n1))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ ((n2 + n7) + n5)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ ((n2 + n7) + n5)) * n1))) + n8))))) ∧ (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ ((n2 + n7) + n5)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ ((n2 + n7) + n5)) * n1))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (n2 + n7)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (n2 + n7)) * n1))) + n8))))))))) → (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ ((n2 + n7) + n6)) + n8) = n3)) → (∀ n8 : Nat, ((((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (n2 + n7)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (n2 + n7)) * n1))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ ((n2 + n7) + n6)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ ((n2 + n7) + n6)) * n1))) + n8))))) ∧ (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ ((n2 + n7) + n6)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ ((n2 + n7) + n6)) * n1))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (n2 + n7)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (n2 + n7)) * n1))) + n8))))))))))))))))))))) :=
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
