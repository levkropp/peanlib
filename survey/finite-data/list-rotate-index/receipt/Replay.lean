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
  peanis_table% "v n1
z
= 0 1
v n0
v n2
= 3 4
imp 2 5
s 1
+ 7 3
= 8 4
bot
imp 9 10
all 11
imp 12 10
s 0
+ 14 3
= 15 4
imp 16 10
all 17
imp 18 10
* 4 3
+ 20 0
v n3
= 21 22
imp 23 10
all 24
imp 25 10
imp 26 10
imp 19 27
imp 28 10
imp 13 29
imp 30 10
imp 6 31
imp 32 10
s 22
+ 34 3
= 35 4
imp 36 10
all 37
imp 38 10
imp 39 5
imp 33 40
all 41
all 42
all 43
= 22 1
v n4
= 4 46
imp 45 47
= 8 46
imp 49 10
all 50
imp 51 10
= 35 46
imp 53 10
all 54
imp 55 10
* 46 3
+ 57 22
v n5
= 58 59
imp 60 10
all 61
imp 62 10
imp 63 10
imp 56 64
imp 65 10
imp 52 66
imp 67 10
imp 48 68
imp 69 10
+ 59 46
= 0 71
imp 45 72
s 4
+ 74 3
= 75 46
imp 76 10
all 77
imp 78 10
+ 57 4
v n6
+ 81 59
= 80 82
imp 83 10
all 84
imp 85 10
imp 86 10
imp 79 87
imp 88 10
imp 52 89
imp 90 10
imp 73 91
imp 92 10
+ 59 4
= 3 94
imp 45 95
= 15 46
imp 97 10
all 98
imp 99 10
+ 57 0
+ 81 22
= 101 102
imp 103 10
all 104
imp 105 10
imp 106 10
imp 100 107
imp 108 10
imp 52 109
imp 110 10
imp 96 111
imp 112 10
= 0 3
imp 113 114
imp 93 115
imp 70 116
all 117
all 118
all 119
all 120
all 121
all 122
= 4 1
= 0 22
imp 124 125
= 8 22
imp 127 10
all 128
imp 129 10
= 75 22
imp 131 10
all 132
imp 133 10
* 22 3
+ 135 4
= 136 46
imp 137 10
all 138
imp 139 10
imp 140 10
imp 134 141
imp 142 10
imp 130 143
imp 144 10
imp 126 145
imp 146 10
= 3 0
imp 124 148
= 15 22
imp 150 10
all 151
imp 152 10
+ 135 0
= 154 4
imp 155 10
all 156
imp 157 10
imp 158 10
imp 153 159
imp 160 10
imp 130 161
imp 162 10
imp 149 163
imp 164 10
imp 165 148
imp 147 166
all 167
all 168
all 169
all 170
= 35 81
imp 172 10
all 173
imp 174 10
s 59
+ 176 3
= 177 81
imp 178 10
all 179
imp 180 10
+ 46 22
= 182 59
+ 22 0
= 184 4
= 59 1
+ 4 46
= 3 187
imp 186 188
= 8 81
imp 190 10
all 191
imp 192 10
= 15 81
imp 194 10
all 195
imp 196 10
* 81 3
+ 198 0
+ 22 59
= 199 200
imp 201 10
all 202
imp 203 10
imp 204 10
imp 197 205
imp 206 10
imp 193 207
imp 208 10
imp 189 209
imp 210 10
imp 211 148
imp 185 212
imp 183 213
imp 181 214
imp 175 215
all 216
all 217
all 218
all 219
all 220
all 221
imp 222 10
imp 171 223
imp 224 10
imp 225 10
imp 123 226
imp 227 10
imp 228 10
imp 44 229
imp 230 10"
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
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
= 56 0
bot
imp 79 80
all 81
imp 82 80
all 83
= 8 5
imp 85 80
all 86
imp 87 80
all 88
= 2 5
imp 90 80
all 91
imp 92 80
all 93
= 8 6
imp 95 80
all 96
imp 97 80
all 98
= 5 1
= 25 5
imp 101 80
all 102
imp 103 80
imp 100 104
all 105
all 106
v n3
+ 108 1
= 109 17
imp 110 80
all 111
imp 112 80
= 109 5
imp 114 80
all 115
imp 116 80
imp 104 117
imp 113 118
all 119
all 120
all 121
v n4
+ 123 1
= 124 108
imp 125 80
all 126
imp 127 80
+ 123 17
+ 129 1
+ 108 5
= 130 131
imp 132 80
all 133
imp 134 80
imp 104 135
imp 128 136
all 137
all 138
all 139
all 140
* 123 17
+ 142 1
* 108 5
= 143 144
imp 145 80
all 146
imp 147 80
imp 104 148
imp 128 149
all 150
all 151
all 152
all 153
+ 131 1
= 155 18
imp 156 80
all 157
imp 158 80
imp 159 113
all 160
all 161
all 162
s 17
+ 164 1
= 165 6
imp 166 80
all 167
imp 168 80
imp 104 169
all 170
all 171
= 7 5
imp 173 80
all 174
imp 175 80
imp 176 80
all 177
= 165 5
imp 179 80
all 180
imp 181 80
imp 100 80
imp 182 183
all 184
all 185
= 1 0
imp 187 80
s 1
= 5 189
imp 190 80
all 191
imp 192 80
imp 188 193
all 194
imp 104 80
= 8 17
imp 197 80
all 198
imp 199 80
imp 196 200
all 201
all 202
imp 183 182
imp 104 204
all 205
all 206
imp 200 100
imp 104 208
all 209
all 210
+ 51 1
= 212 5
imp 213 80
all 214
imp 215 80
imp 216 193
all 217
= 7 17
imp 219 80
all 220
imp 221 80
imp 196 222
all 223
all 224
s 123
+ 226 1
v n5
s 228
= 227 229
imp 230 80
all 231
imp 232 80
* 226 5
+ 234 108
= 235 228
* 226 1
+ 237 17
= 238 228
imp 239 200
imp 236 240
imp 233 241
all 242
all 243
all 244
all 245
all 246
all 247
s 108
+ 249 1
= 250 228
imp 251 80
all 252
imp 253 80
* 123 108
+ 255 17
= 256 228
imp 257 80
imp 254 258
imp 259 80
= 7 228
imp 261 80
all 262
imp 263 80
* 123 5
+ 265 1
= 266 228
imp 267 80
imp 264 268
imp 269 80
= 108 5
= 17 1
imp 272 80
imp 271 273
imp 274 80
imp 270 275
imp 260 276
all 277
all 278
all 279
all 280
all 281
all 282
= 17 0
= 5 108
imp 284 285
= 212 108
imp 287 80
all 288
imp 289 80
= 165 108
imp 291 80
all 292
imp 293 80
* 108 1
+ 295 17
= 296 123
imp 297 80
all 298
imp 299 80
imp 300 80
imp 294 301
imp 302 80
imp 290 303
imp 304 80
imp 286 305
imp 306 80
= 1 108
imp 284 308
= 7 108
imp 310 80
all 311
imp 312 80
+ 295 5
= 314 123
imp 315 80
all 316
imp 317 80
imp 318 80
imp 313 319
imp 320 80
imp 290 321
imp 322 80
imp 309 323
imp 324 80
imp 325 100
imp 307 326
all 327
all 328
all 329
all 330
+ 66 1
= 332 108
imp 333 80
imp 313 334
imp 335 80
imp 336 325
all 337
all 338
all 339
all 340
= 5 0
= 1 17
imp 342 343
= 212 17
imp 345 80
all 346
imp 347 80
+ 67 5
= 349 108
imp 350 80
all 351
imp 352 80
imp 353 80
imp 222 354
imp 355 80
imp 348 356
imp 357 80
imp 344 358
imp 359 80
= 250 17
imp 361 80
all 362
imp 363 80
imp 364 343
imp 360 365
all 366
all 367
all 368
= 25 66
imp 370 80
all 371
imp 372 80
imp 216 373
all 374
all 375
= 67 5
imp 377 80
all 378
imp 379 80
imp 188 104
imp 380 381
all 382
all 383
= 8 0
imp 385 80
all 386
imp 387 80
imp 388 187
all 389
= 295 17
imp 391 80
all 392
imp 393 80
= 295 18
imp 395 80
all 396
imp 397 80
= 295 5
imp 399 80
all 400
imp 401 80
imp 398 402
imp 394 403
all 404
all 405
all 406
imp 398 394
imp 402 408
all 409
all 410
all 411
+ 17 144
+ 0 295
= 413 414
imp 415 80
all 416
imp 417 80
imp 418 80
all 419
imp 420 80
imp 421 380
all 422
all 423
+ 17 123
* 228 5
+ 425 426
+ 17 108
* 228 1
+ 428 429
= 427 430
imp 431 80
all 432
imp 433 80
imp 434 80
all 435
imp 436 80
+ 123 426
+ 108 429
= 438 439
imp 440 80
all 441
imp 442 80
imp 443 80
all 444
imp 445 80
imp 437 446
all 447
all 448
all 449
all 450
+ 108 265
* 123 1
+ 17 453
= 452 454
imp 455 80
all 456
imp 457 80
imp 458 80
all 459
imp 460 80
+ 17 265
+ 108 453
= 462 463
imp 464 80
all 465
imp 466 80
imp 467 80
all 468
imp 469 80
imp 461 470
all 471
all 472
all 473
imp 446 437
all 475
all 476
all 477
all 478
imp 380 421
all 480
all 481
+ 108 17
+ 483 453
= 452 484
imp 485 80
all 486
imp 487 80
imp 488 80
all 489
imp 490 80
imp 491 402
imp 402 491
imp 493 80
imp 492 494
imp 495 80
all 496
all 497
all 498
+ 428 1
= 500 5
imp 501 80
all 502
imp 503 80
imp 182 504
imp 461 505
all 506
all 507
all 508
+ 5 108
= 165 510
imp 511 80
all 512
imp 513 80
imp 514 104
imp 461 515
all 516
all 517
all 518
imp 313 100
imp 294 520
imp 461 521
all 522
all 523
all 524
+ 108 426
+ 17 429
= 526 527
imp 528 80
all 529
imp 530 80
imp 531 80
all 532
imp 533 80
= 438 527
imp 535 80
all 536
imp 537 80
imp 538 80
all 539
imp 540 80
imp 534 541
imp 446 542
all 543
all 544
all 545
all 546
= 212 6
imp 548 80
all 549
imp 550 80
all 551
= 7 249
imp 553 80
all 554
imp 555 80
* 249 1
+ 557 5
= 558 17
imp 559 80
all 560
imp 561 80
imp 562 80
imp 556 563
imp 564 80
imp 565 80
all 566
imp 567 80
all 568
all 569
imp 336 80
all 571
imp 572 80
imp 573 80
all 574
imp 575 80
imp 216 576
all 577
all 578
imp 284 342
= 7 123
imp 581 80
all 582
imp 583 80
* 108 17
+ 585 1
= 586 123
imp 587 80
imp 584 588
imp 589 80
imp 590 80
all 591
imp 592 80
imp 290 593
imp 594 80
imp 580 595
imp 596 80
imp 336 597
all 598
all 599
all 600
all 601
imp 342 187
imp 348 573
imp 604 80
imp 603 605
imp 606 80
imp 607 80
all 608
imp 609 80
all 610
all 611
imp 325 336
imp 597 613
imp 290 614
all 615
all 616
all 617
all 618
imp 325 333
imp 597 620
all 621
all 622
all 623
all 624
+ 123 295
= 413 626
imp 627 80
all 628
imp 629 80
imp 630 80
all 631
imp 632 80
imp 360 633
all 634
all 635
all 636
+ 17 295
= 413 638
imp 639 80
all 640
imp 641 80
imp 642 80
all 643
imp 644 80
all 645
all 646
* 0 5
+ 108 648
+ 17 48
= 649 650
imp 651 80
all 652
imp 653 80
imp 654 80
all 655
imp 656 80
imp 657 100
imp 100 657
imp 659 80
imp 658 660
imp 661 80
all 662
all 663
= 123 0
imp 665 285
= 212 228
imp 667 80
all 668
imp 669 80
= 165 228
imp 671 80
all 672
imp 673 80
+ 429 17
= 675 123
imp 676 80
all 677
imp 678 80
imp 679 80
imp 674 680
imp 681 80
imp 670 682
imp 683 80
imp 666 684
imp 685 80
imp 665 343
+ 429 5
= 688 108
imp 689 80
all 690
imp 691 80
imp 692 80
imp 264 693
imp 694 80
imp 670 695
imp 696 80
imp 687 697
imp 698 80
v n6
* 700 5
+ 228 701
* 700 1
+ 123 703
= 702 704
imp 705 80
all 706
imp 707 80
imp 708 80
all 709
imp 710 80
imp 711 100
imp 100 711
imp 713 80
imp 712 714
imp 715 80
imp 699 716
imp 686 717
all 718
all 719
all 720
all 721
all 722
= 108 0
= 17 123
imp 724 725
= 212 123
imp 727 80
all 728
imp 729 80
= 250 123
imp 731 80
all 732
imp 733 80
+ 453 108
= 735 228
imp 736 80
all 737
imp 738 80
imp 739 80
imp 734 740
imp 741 80
imp 730 742
imp 743 80
imp 726 744
imp 745 80
+ 228 123
= 5 747
imp 724 748
= 165 123
imp 750 80
all 751
imp 752 80
+ 453 17
+ 700 228
= 754 755
imp 756 80
all 757
imp 758 80
imp 759 80
imp 753 760
imp 761 80
imp 730 762
imp 763 80
imp 749 764
imp 765 80
+ 228 17
= 1 767
imp 724 768
+ 453 5
+ 700 108
= 770 771
imp 772 80
all 773
imp 774 80
imp 775 80
imp 584 776
imp 777 80
imp 730 778
imp 779 80
imp 769 780
imp 781 80
imp 782 100
imp 766 783
imp 746 784
all 785
all 786
all 787
all 788
all 789
all 790
= 1 5
imp 284 792
= 314 17
imp 794 80
all 795
imp 796 80
imp 797 80
imp 313 798
imp 799 80
imp 290 800
imp 801 80
imp 793 802
imp 803 80
imp 804 792
imp 307 805
all 806
all 807
all 808
all 809
s 131
+ 811 1
= 812 18
imp 813 80
all 814
imp 815 80
imp 816 364
all 817
all 818
all 819
= 250 700
imp 821 80
all 822
imp 823 80
+ 229 1
= 825 700
imp 826 80
all 827
imp 828 80
+ 123 108
= 830 228
= 131 17
= 228 0
= 1 425
imp 833 834
= 212 700
imp 836 80
all 837
imp 838 80
= 7 700
imp 840 80
all 841
imp 842 80
+ 703 5
+ 108 228
= 844 845
imp 846 80
all 847
imp 848 80
imp 849 80
imp 843 850
imp 851 80
imp 839 852
imp 853 80
imp 835 854
imp 855 80
imp 856 792
imp 832 857
imp 831 858
imp 829 859
imp 824 860
all 861
all 862
all 863
all 864
all 865
all 866
imp 867 80
imp 810 868
imp 869 80
imp 870 80
imp 791 871
imp 872 80
hyp
mp 369 874 874
mp 791 874 874
mp 810 874 874
mp 867 877 874
intro 878
mp 870 876 879
intro 880
mp 873 875 881
intro 882
intro 883
= 5 425
imp 833 885
= 165 700
imp 887 80
all 888
imp 889 80
+ 703 17
= 891 845
imp 892 80
all 893
imp 894 80
imp 895 80
imp 890 896
imp 897 80
imp 839 898
imp 899 80
imp 886 900
imp 901 80
= 700 0
= 5 845
imp 903 904
v n7
= 212 906
imp 907 80
all 908
imp 909 80
= 165 906
imp 911 80
all 912
imp 913 80
* 906 1
+ 915 17
+ 123 700
= 916 917
imp 918 80
all 919
imp 920 80
imp 921 80
imp 914 922
imp 923 80
imp 910 924
imp 925 80
imp 905 926
imp 927 80
= 1 845
imp 903 929
= 7 906
imp 931 80
all 932
imp 933 80
+ 915 5
= 935 917
imp 936 80
all 937
imp 938 80
imp 939 80
imp 934 940
imp 941 80
imp 910 942
imp 943 80
imp 930 944
imp 945 80
imp 946 100
imp 928 947
= 906 0
= 5 917
imp 949 950
v n8
= 212 952
imp 953 80
all 954
imp 955 80
= 165 952
imp 957 80
all 958
imp 959 80
* 952 1
+ 961 17
+ 228 906
= 962 963
imp 964 80
all 965
imp 966 80
imp 967 80
imp 960 968
imp 969 80
imp 956 970
imp 971 80
imp 951 972
imp 973 80
= 1 917
imp 949 975
= 7 952
imp 977 80
all 978
imp 979 80
+ 961 5
= 981 963
imp 982 80
all 983
imp 984 80
imp 985 80
imp 980 986
imp 987 80
imp 956 988
imp 989 80
imp 976 990
imp 991 80
imp 992 100
imp 974 993
all 994
= 5 963
imp 284 996
+ 700 952
= 296 998
imp 999 80
all 1000
imp 1001 80
imp 1002 80
imp 294 1003
imp 1004 80
imp 290 1005
imp 1006 80
imp 997 1007
imp 1008 80
= 1 963
imp 284 1010
= 314 998
imp 1012 80
all 1013
imp 1014 80
imp 1015 80
imp 313 1016
imp 1017 80
imp 290 1018
imp 1019 80
imp 1011 1020
imp 1021 80
imp 1022 100
imp 1009 1023
all 1024
all 1025
spec 330 425 874
spec 1026 228 1027
spec 995 1 1028
spec 948 5 1029
mp 856 1030 874
* 228 51
+ 1032 5
= 1033 425
imp 1034 80
imp 890 1035
imp 1036 80
* 700 51
+ 1038 1
= 1039 845
imp 1040 80
imp 934 1041
imp 1042 80
imp 1043 946
* 906 5
+ 1045 1
= 1046 917
imp 1047 80
imp 980 1048
imp 1049 80
imp 1050 992
all 1051
= 332 963
imp 1053 80
imp 313 1054
imp 1055 80
imp 1056 1022
all 1057
all 1058
spec 340 425 874
spec 1059 228 1060
spec 1052 51 1061
spec 1044 5 1062
+ 228 1
= 1064 700
imp 1065 80
all 1066
imp 1067 80
+ 700 1
= 1069 5
imp 1070 80
all 1071
imp 1072 80
= 250 5
imp 1074 80
all 1075
imp 1076 80
imp 1073 1077
imp 824 1078
= 227 17
imp 1080 80
all 1081
imp 1082 80
= 227 5
imp 1084 80
all 1085
imp 1086 80
imp 104 1087
imp 1083 1088
all 1089
spec 121 6 874
spec 1090 123 1091
spec 1079 228 1092
s 425
+ 1094 1
= 1095 747
imp 1096 80
all 1097
imp 1098 80
+ 700 5
= 812 1100
imp 1101 80
all 1102
imp 1103 80
imp 1104 824
+ 123 5
s 1106
+ 1107 1
= 1108 18
imp 1109 80
all 1110
imp 1111 80
imp 1112 1083
all 1113
spec 819 5 874
spec 1114 123 1115
spec 1105 108 1116
s 845
+ 1118 1
= 1119 5
imp 1120 80
all 1121
imp 1122 80
= 1 747
refl 830
law 1125
subst 1124 830 228 874 1126
= 108 1
+ 1 123
= 124 1129
spec 15 108 874
spec 1130 5 1131
= 1 129
refl 131
law 1134
subst 1133 131 17 874 1135
subst 1128 131 510 1132 1136
subst 934 17 510 1137 874
subst 1123 228 830 1127 1138
mp 1099 1117 1139
mp 674 1093 1140
= 1064 229
imp 1142 80
all 1143
imp 1144 80
s 700
= 1069 1146
imp 1147 80
all 1148
imp 1149 80
+ 1146 1
= 1151 5
imp 1152 80
all 1153
imp 1154 80
imp 1155 1073
imp 1150 1156
+ 906 1
= 1158 17
imp 1159 80
all 1160
imp 1161 80
= 1158 5
imp 1163 80
all 1164
imp 1165 80
imp 104 1166
imp 1162 1167
all 1168
spec 121 123 874
spec 1169 226 1170
spec 1157 228 1171
spec 98 123 874
mp 1145 1172 1173
mp 829 1174 874
mp 1068 1141 1175
mp 890 874 1176
+ 1038 17
= 1178 1
+ 228 5
+ 700 17
= 1181 1
+ 830 5
+ 747 17
= 1184 1
+ 5 830
+ 17 747
= 1187 1
+ 131 123
+ 129 228
+ 1 228
= 1190 1191
refl 1189
law 1193
subst 1192 131 17 874 1194
+ 108 123
+ 5 1196
= 1 1190
= 1190 1
+ 510 123
+ 425 1
+ 17 124
= 1201 1202
+ 108 8
= 155 1204
all 1205
spec 23 5 874
spec 1206 108 1207
spec 1203 123 1208
subst 1192 131 510 1132 1194
subst 1199 1200 1197 1209 1210
subst 1198 1189 1197 1211 1194
= 1187 25
= 1064 1191
spec 15 123 874
spec 1214 108 1215
refl 1186
law 1217
subst 1213 830 1196 1216 1218
subst 1188 1197 1189 1212 1219
subst 1188 1189 425 1195 1220
= 1 1187
subst 1222 1186 1197 1219 1218
+ 1196 5
+ 123 228
+ 1225 17
= 1226 1
+ 5 123
+ 108 1228
+ 123 25
= 1230 1202
+ 228 8
+ 5 1064
= 1232 1233
all 1234
spec 34 108 874
spec 1235 5 1236
spec 1231 123 1237
+ 108 1106
+ 123 767
= 1240 124
spec 1214 5 1215
refl 1239
law 1243
subst 1241 1106 1228 1242 1244
+ 1225 1
+ 123 1064
= 1246 1247
+ 1180 1
= 1249 1232
all 1250
spec 23 108 874
spec 1251 123 1252
spec 1248 5 1253
subst 1227 1239 1229 1245 1254
subst 1227 1229 1197 1238 1255
= 1184 42
refl 1183
law 1258
subst 1257 830 1196 1216 1259
subst 1185 1224 1197 1256 1260
subst 1185 1197 1186 1223 1261
subst 1185 1186 425 1221 1262
= 1181 42
refl 1180
law 1265
subst 1264 228 830 1127 1266
subst 1182 1183 425 1263 1267
+ 5 228
= 1 1181
+ 1 700
= 1069 1271
spec 15 228 874
spec 1272 5 1273
subst 1270 1180 1269 1274 1266
= 1178 42
spec 53 228 874
refl 1033
law 1278
subst 1276 1032 228 1277 1279
subst 1179 1180 1269 1274 1280
subst 1179 1269 1180 1275 1281
subst 1179 1180 425 1268 1282
mp 1034 1177 1283
intro 1284
mp 1037 1063 1285
mp 902 1031 1286
intro 1287
intro 1288
intro 1289
intro 1290
intro 1291
gen 1292
gen 1293
gen 1294
gen 1295
gen 1296
gen 1297
mp 867 884 1298
intro 1299
+ 249 5
+ 1301 1
= 1302 18
imp 1303 80
all 1304
imp 1305 80
+ 226 5
+ 1307 1
= 1308 131
imp 1309 80
all 1310
imp 1311 80
= 227 108
imp 1313 80
all 1314
imp 1315 80
imp 1312 1316
+ 229 5
+ 1318 1
= 1319 18
imp 1320 80
all 1321
imp 1322 80
= 825 17
imp 1324 80
all 1325
imp 1326 80
imp 1323 1327
all 1328
spec 162 164 874
spec 1329 5 1330
spec 1317 1 1331
= 1302 811
imp 1333 80
all 1334
imp 1335 80
+ 226 17
+ 1337 1
s 129
= 1338 1339
imp 1340 80
all 1341
imp 1342 80
+ 1339 1
= 1344 5
imp 1345 80
all 1346
imp 1347 80
= 1338 5
imp 1349 80
all 1350
imp 1351 80
imp 1348 1352
imp 1343 1353
+ 229 108
+ 1355 1
= 1356 17
imp 1357 80
all 1358
imp 1359 80
= 1356 5
imp 1361 80
all 1362
imp 1363 80
imp 104 1364
imp 1360 1365
all 1366
s 25
spec 121 165 874
spec 1367 1368 1369
spec 1354 8 1370
= 165 1368
= 1301 1
imp 1373 1352
spec 106 165 874
spec 1374 1368 1375
s 109
= 250 1377
spec 11 17 874
spec 1378 1 1379
mp 1372 1376 1380
mp 1336 1371 1381
mp 816 1382 874
mp 1306 1332 1383
intro 1384
gen 1385
gen 1386
gen 1387
mp 820 1300 1388
intro 1389
+ 228 453
= 452 1391
imp 1392 80
all 1393
imp 1394 80
imp 1395 80
all 1396
imp 1397 80
imp 1398 792
imp 792 1398
imp 1400 80
imp 1399 1401
= 5 17
imp 724 1403
= 754 108
imp 1405 80
all 1406
imp 1407 80
imp 1408 80
imp 753 1409
imp 1410 80
imp 730 1411
imp 1412 80
imp 1404 1413
imp 1414 80
= 1 123
imp 724 1416
= 770 228
imp 1418 80
all 1419
imp 1420 80
imp 1421 80
imp 584 1422
imp 1423 80
imp 730 1424
imp 1425 80
imp 1417 1426
imp 1427 80
+ 700 429
= 438 1429
imp 1430 80
all 1431
imp 1432 80
imp 1433 80
all 1434
imp 1435 80
imp 1436 100
imp 100 1436
imp 1438 80
imp 1437 1439
imp 1440 80
imp 1428 1441
imp 1415 1442
= 1 228
imp 665 1444
= 688 700
imp 1446 80
all 1447
imp 1448 80
imp 1449 80
imp 264 1450
imp 1451 80
imp 670 1452
imp 1453 80
imp 1445 1454
imp 1455 80
+ 906 703
= 702 1457
imp 1458 80
all 1459
imp 1460 80
imp 1461 80
all 1462
imp 1463 80
imp 1464 100
imp 100 1464
imp 1466 80
imp 1465 1467
imp 1468 80
imp 1456 1469
imp 686 1470
all 1471
= 5 123
imp 833 1473
= 891 228
imp 1475 80
all 1476
imp 1477 80
imp 1478 80
imp 890 1479
imp 1480 80
imp 839 1481
imp 1482 80
imp 1474 1483
imp 1484 80
imp 833 343
= 844 108
imp 1487 80
all 1488
imp 1489 80
imp 1490 80
imp 843 1491
imp 1492 80
imp 839 1493
imp 1494 80
imp 1486 1495
imp 1496 80
+ 700 1045
+ 123 915
= 1498 1499
imp 1500 80
all 1501
imp 1502 80
imp 1503 80
all 1504
imp 1505 80
imp 1506 100
imp 100 1506
imp 1508 80
imp 1507 1509
imp 1510 80
imp 1497 1511
imp 1485 1512
all 1513
all 1514
imp 903 285
= 916 123
imp 1517 80
all 1518
imp 1519 80
imp 1520 80
imp 914 1521
imp 1522 80
imp 910 1523
imp 1524 80
imp 1516 1525
imp 1526 80
imp 903 343
= 935 108
imp 1529 80
all 1530
imp 1531 80
imp 1532 80
imp 934 1533
imp 1534 80
imp 910 1535
imp 1536 80
imp 1528 1537
imp 1538 80
* 952 5
+ 228 1540
+ 123 961
= 1541 1542
imp 1543 80
all 1544
imp 1545 80
imp 1546 80
all 1547
imp 1548 80
imp 1549 100
imp 100 1549
imp 1551 80
imp 1550 1552
imp 1553 80
imp 1539 1554
imp 1527 1555
all 1556
all 1557
all 1558
spec 722 17 874
spec 1559 5 1560
spec 1515 108 1561
spec 1472 1 1562
spec 1443 5 1563
mp 804 1564 874
mp 307 1565 874
mp 1399 874 874
intro 1567
intro 1568
mp 1402 1566 1569
intro 1570
dne 1571
+ 17 426
= 1573 1429
imp 1574 80
all 1575
imp 1576 80
imp 1577 80
all 1578
imp 1579 80
imp 1428 1580
imp 342 1444
= 349 700
imp 1583 80
all 1584
imp 1585 80
imp 1586 80
imp 222 1587
imp 1588 80
imp 348 1589
imp 1590 80
imp 1582 1591
imp 1592 80
+ 906 295
= 413 1594
imp 1595 80
all 1596
imp 1597 80
imp 1598 80
all 1599
imp 1600 80
imp 1593 1601
all 1602
spec 636 108 874
spec 1603 17 1604
spec 1581 5 1605
mp 307 1606 874
mp 1398 1572 1607
intro 1608
intro 1609
gen 1610
gen 1611
gen 1612
gen 1613
mp 810 1390 1614
intro 1615
+ 906 123
+ 1617 426
+ 906 700
+ 1619 429
= 1618 1620
imp 1621 80
all 1622
imp 1623 80
imp 1624 80
all 1625
imp 1626 80
imp 1627 792
imp 792 1627
imp 1629 80
imp 1628 1630
= 5 771
imp 665 1632
= 675 1617
imp 1634 80
all 1635
imp 1636 80
imp 1637 80
imp 674 1638
imp 1639 80
imp 670 1640
imp 1641 80
imp 1633 1642
imp 1643 80
= 1 755
imp 665 1645
= 688 1619
imp 1647 80
all 1648
imp 1649 80
imp 1650 80
imp 264 1651
imp 1652 80
imp 670 1653
imp 1654 80
imp 1646 1655
imp 1656 80
+ 952 228
+ 1658 701
+ 952 906
+ 1660 703
= 1659 1661
imp 1662 80
all 1663
imp 1664 80
imp 1665 80
all 1666
imp 1667 80
imp 1668 100
imp 100 1668
imp 1670 80
imp 1669 1671
imp 1672 80
imp 1657 1673
imp 1644 1674
= 5 1617
imp 833 1676
= 891 1658
imp 1678 80
all 1679
imp 1680 80
imp 1681 80
imp 890 1682
imp 1683 80
imp 839 1684
imp 1685 80
imp 1677 1686
imp 1687 80
= 1 1619
imp 833 1689
= 844 1660
imp 1691 80
all 1692
imp 1693 80
imp 1694 80
imp 843 1695
imp 1696 80
imp 839 1697
imp 1698 80
imp 1690 1699
imp 1700 80
v n9
+ 1702 700
+ 1703 1045
+ 1702 952
+ 1705 915
= 1704 1706
imp 1707 80
all 1708
imp 1709 80
imp 1710 80
all 1711
imp 1712 80
imp 1713 100
imp 100 1713
imp 1715 80
imp 1714 1716
imp 1717 80
imp 1701 1718
imp 1688 1719
all 1720
= 5 1658
imp 903 1722
= 916 1703
imp 1724 80
all 1725
imp 1726 80
imp 1727 80
imp 914 1728
imp 1729 80
imp 910 1730
imp 1731 80
imp 1723 1732
imp 1733 80
v n10
+ 1735 906
+ 1736 1540
= 1737 1542
imp 1738 80
all 1739
imp 1740 80
imp 1741 80
all 1742
imp 1743 80
imp 1744 100
imp 100 1744
imp 1746 80
imp 1745 1747
imp 1748 80
imp 1539 1749
imp 1734 1750
all 1751
all 1752
imp 949 285
= 962 123
imp 1755 80
all 1756
imp 1757 80
imp 1758 80
imp 960 1759
imp 1760 80
imp 956 1761
imp 1762 80
imp 1754 1763
imp 1764 80
imp 949 343
= 981 108
imp 1767 80
all 1768
imp 1769 80
imp 1770 80
imp 980 1771
imp 1772 80
imp 956 1773
imp 1774 80
imp 1766 1775
imp 1776 80
* 1702 5
+ 228 1778
* 1702 1
+ 123 1780
= 1779 1781
imp 1782 80
all 1783
imp 1784 80
imp 1785 80
all 1786
imp 1787 80
imp 1788 100
imp 100 1788
imp 1790 80
imp 1789 1791
imp 1792 80
imp 1777 1793
imp 1765 1794
all 1795
all 1796
all 1797
spec 722 108 874
spec 1798 767 1799
spec 1753 747 1800
spec 1721 1 1801
spec 1675 5 1802
mp 782 1803 874
mp 766 1804 874
mp 1628 874 874
intro 1806
intro 1807
mp 1631 1805 1808
intro 1809
dne 1810
+ 17 228
+ 1812 701
+ 17 906
+ 1814 703
= 1813 1815
imp 1816 80
all 1817
imp 1818 80
imp 1819 80
all 1820
imp 1821 80
imp 1464 1822
+ 108 915
= 1498 1824
imp 1825 80
all 1826
imp 1827 80
imp 1828 80
all 1829
imp 1830 80
+ 17 700
+ 1832 1045
+ 428 915
= 1833 1834
imp 1835 80
all 1836
imp 1837 80
imp 1838 80
all 1839
imp 1840 80
imp 1831 1841
all 1842
+ 123 1540
+ 108 961
= 1844 1845
imp 1846 80
all 1847
imp 1848 80
imp 1849 80
all 1850
imp 1851 80
+ 425 1540
+ 428 961
= 1853 1854
imp 1855 80
all 1856
imp 1857 80
imp 1858 80
all 1859
imp 1860 80
imp 1852 1861
all 1862
all 1863
spec 478 108 874
spec 1864 17 1865
spec 1843 123 1866
spec 1823 228 1867
+ 17 701
= 1869 1457
imp 1870 80
all 1871
imp 1872 80
imp 1873 80
all 1874
imp 1875 80
imp 1456 1876
= 1 700
imp 342 1878
= 349 906
imp 1880 80
all 1881
imp 1882 80
imp 1883 80
imp 222 1884
imp 1885 80
imp 348 1886
imp 1887 80
imp 1879 1888
imp 1889 80
+ 952 295
= 413 1891
imp 1892 80
all 1893
imp 1894 80
imp 1895 80
all 1896
imp 1897 80
imp 1890 1898
all 1899
spec 636 123 874
spec 1900 108 1901
spec 1877 17 1902
mp 746 1903 874
mp 1436 1868 1904
mp 1627 1811 1905
refl 1
law 1907
subst 792 1 5 1906 1908
intro 1909
intro 1910
intro 1911
gen 1912
gen 1913
gen 1914
gen 1915
gen 1916
gen 1917
mp 791 1616 1918
intro 1919
imp 665 80
+ 108 701
+ 17 703
= 1922 1923
imp 1924 80
all 1925
imp 1926 80
imp 1927 80
all 1928
imp 1929 80
+ 123 1045
+ 17 915
= 1931 1932
imp 1933 80
all 1934
imp 1935 80
imp 1936 80
all 1937
imp 1938 80
imp 843 272
imp 824 1940
imp 1939 1941
+ 108 1540
+ 17 961
= 1943 1944
imp 1945 80
all 1946
imp 1947 80
imp 1948 80
all 1949
imp 1950 80
imp 934 100
imp 914 1952
imp 1951 1953
all 1954
spec 524 123 874
spec 1955 5 1956
spec 1942 1 1957
= 702 1923
imp 1959 80
all 1960
imp 1961 80
imp 1962 80
all 1963
imp 1964 80
+ 228 703
= 1922 1966
imp 1967 80
all 1968
imp 1969 80
imp 1970 80
all 1971
imp 1972 80
+ 700 915
= 1931 1974
imp 1975 80
all 1976
imp 1977 80
imp 1978 80
all 1979
imp 1980 80
= 1498 1932
imp 1982 80
all 1983
imp 1984 80
imp 1985 80
all 1986
imp 1987 80
imp 1988 1939
imp 1981 1989
= 1541 1845
imp 1991 80
all 1992
imp 1993 80
imp 1994 80
all 1995
imp 1996 80
= 1541 1944
imp 1998 80
all 1999
imp 2000 80
imp 2001 80
all 2002
imp 2003 80
imp 1951 2004
imp 1997 2005
all 2006
+ 123 1778
+ 108 1780
= 2008 2009
imp 2010 80
all 2011
imp 2012 80
imp 2013 80
all 2014
imp 2015 80
+ 108 1778
+ 17 1780
= 2017 2018
imp 2019 80
all 2020
imp 2021 80
imp 2022 80
all 2023
imp 2024 80
= 2008 2018
imp 2026 80
all 2027
imp 2028 80
imp 2029 80
all 2030
imp 2031 80
imp 2025 2032
imp 2016 2033
all 2034
all 2035
spec 546 123 874
spec 2036 5 2037
spec 2007 108 2038
spec 1990 1 2039
imp 833 1416
= 844 228
imp 2042 80
all 2043
imp 2044 80
imp 2045 80
imp 843 2046
imp 2047 80
imp 839 2048
imp 2049 80
imp 2041 2050
imp 2051 80
+ 17 1045
= 2053 1974
imp 2054 80
all 2055
imp 2056 80
imp 2057 80
all 2058
imp 2059 80
imp 2052 2060
spec 1603 123 1604
spec 2061 5 2062
mp 686 2063 874
mp 1973 2040 2064
+ 123 701
= 2066 1923
imp 2067 80
all 2068
imp 2069 80
imp 2070 80
all 2071
imp 2072 80
+ 228 915
= 1498 2074
imp 2075 80
all 2076
imp 2077 80
imp 2078 80
all 2079
imp 2080 80
+ 228 1045
= 2082 1932
imp 2083 80
all 2084
imp 2085 80
imp 2086 80
all 2087
imp 2088 80
imp 2089 1988
imp 2081 2090
+ 906 1540
= 2092 1845
imp 2093 80
all 2094
imp 2095 80
imp 2096 80
all 2097
imp 2098 80
= 2092 1944
imp 2100 80
all 2101
imp 2102 80
imp 2103 80
all 2104
imp 2105 80
imp 1951 2106
imp 2099 2107
all 2108
spec 2036 108 2037
spec 2109 17 2110
spec 2091 1 2111
mp 711 2112 874
= 1869 704
imp 2114 80
all 2115
imp 2116 80
imp 2117 80
all 2118
imp 2119 80
+ 108 1045
= 2121 1932
imp 2122 80
all 2123
imp 2124 80
imp 2125 80
all 2126
imp 2127 80
= 2053 1824
imp 2129 80
all 2130
imp 2131 80
imp 2132 80
all 2133
imp 2134 80
imp 2128 2135
+ 17 1540
= 2137 1845
imp 2138 80
all 2139
imp 2140 80
imp 2141 80
all 2142
imp 2143 80
imp 1951 2144
all 2145
spec 473 123 874
spec 2146 1 2147
spec 2136 17 2148
imp 833 308
= 844 123
imp 2151 80
all 2152
imp 2153 80
imp 2154 80
imp 843 2155
imp 2156 80
imp 839 2157
imp 2158 80
imp 2150 2159
imp 2160 80
= 2053 2074
imp 2162 80
all 2163
imp 2164 80
imp 2165 80
all 2166
imp 2167 80
imp 2161 2168
imp 342 1416
= 349 228
imp 2171 80
all 2172
imp 2173 80
imp 2174 80
imp 222 2175
imp 2176 80
imp 348 2177
imp 2178 80
imp 2170 2179
imp 2180 80
+ 700 295
= 413 2182
imp 2183 80
all 2184
imp 2185 80
imp 2186 80
all 2187
imp 2188 80
imp 2181 2189
all 2190
spec 636 17 874
spec 2191 123 2192
spec 2169 1 2193
mp 699 2194 874
mp 2120 2149 2195
mp 2073 2113 2196
mp 1965 2065 2197
mp 1930 1958 2198
mp 683 874 874
intro 2200
intro 2201
mp 685 874 2202
intro 2203
dne 2204
= 0 123
imp 2206 80
= 2 228
imp 2208 80
all 2209
imp 2210 80
= 0 1
imp 2212 80
imp 2213 216
imp 93 2214
spec 206 0 874
spec 2215 123 2216
spec 93 123 874
mp 2211 2217 2218
refl 0
law 2220
subst 187 0 123 874 2221
mp 665 874 2222
intro 2223
mp 2207 2219 2224
mp 670 2205 2225
mp 674 874 874
intro 2227
intro 2228
mp 681 2226 2229
intro 2230
dne 2231
mp 674 2199 2232
mp 696 874 874
intro 2234
intro 2235
mp 698 874 2236
intro 2237
dne 2238
mp 670 2239 2225
mp 264 874 874
intro 2241
intro 2242
mp 694 2240 2243
intro 2244
dne 2245
mp 264 2233 2246
mp 100 874 2247
intro 2248
= 123 1
mp 687 874 874
intro 2251
intro 2252
mp 698 874 2253
intro 2254
dne 2255
mp 665 2256 874
subst 792 1 17 2257 1908
+ 228 648
+ 123 48
= 2259 2260
imp 2261 80
all 2262
imp 2263 80
imp 2264 80
all 2265
imp 2266 80
= 108 17
imp 2267 2268
imp 2268 2267
imp 2270 80
imp 2269 2271
+ 700 648
= 2273 650
imp 2274 80
all 2275
imp 2276 80
imp 2277 80
all 2278
imp 2279 80
imp 2280 2250
imp 2250 2280
imp 2282 80
imp 2281 2283
imp 2284 80
spec 663 108 874
spec 2285 17 2286
mp 2269 874 874
intro 2288
intro 2289
mp 2272 2287 2290
intro 2291
dne 2292
+ 700 66
+ 228 67
= 2294 2295
imp 2296 80
all 2297
imp 2298 80
imp 2299 80
all 2300
imp 2301 80
subst 2302 123 0 874 874
mp 2267 2293 2303
subst 2250 17 1 2258 2304
mp 666 874 874
intro 2306
intro 2307
mp 685 874 2308
intro 2309
dne 2310
mp 665 2311 874
subst 272 108 1 2305 2312
mp 100 874 2313
intro 2314
mp 1921 2249 2315
intro 2316
dne 2317
intro 2318
mp 712 874 2319
= 1922 704
imp 2321 80
all 2322
imp 2323 80
imp 2324 80
all 2325
imp 2326 80
+ 108 703
= 702 2328
imp 2329 80
all 2330
imp 2331 80
imp 2332 80
all 2333
imp 2334 80
imp 1939 1988
imp 1506 2336
spec 2109 5 2110
spec 2337 17 2338
= 2053 1499
imp 2340 80
all 2341
imp 2342 80
imp 2343 80
all 2344
imp 2345 80
imp 1939 2346
spec 2146 5 2147
spec 2347 108 2348
mp 1973 2349 2064
mp 2335 2339 2350
refl 5
law 2352
subst 343 5 1 874 2353
subst 2168 1 5 2354 2195
mp 2327 2351 2355
intro 2356
mp 713 2320 2357
intro 2358
intro 2359
intro 2360
gen 2361
gen 2362
gen 2363
gen 2364
gen 2365
mp 723 1920 2366
intro 2367
* 0 17
+ 123 2369
= 2370 1
= 649 1
+ 17 0
add0 17
law 2374
= 649 109
spec 49 1 874
refl 650
law 2378
subst 2376 48 0 2377 2379
subst 2372 2373 17 2375 2380
subst 2371 650 17 2381 874
= 1 2370
+ 108 0
add0 108
law 2385
= 2370 124
spec 49 5 874
refl 649
law 2389
subst 2387 648 0 2388 2390
subst 2371 2384 108 2386 2391
subst 2383 649 108 2392 2390
subst 2250 649 17 2382 2393
mp 2268 874 2394
intro 2395
gen 2396
mp 653 874 2397
intro 2398
dne 2399
mp 37 874 2400
intro 2401
gen 2402
mp 656 874 2403
intro 2404
dne 2405
intro 2406
mp 658 874 2407
+ 123 648
= 2409 650
imp 2410 80
all 2411
imp 2412 80
imp 2413 80
all 2414
imp 2415 80
+ 17 648
= 2417 650
imp 2418 80
all 2419
imp 2420 80
imp 2421 80
all 2422
imp 2423 80
spec 646 0 874
spec 2424 5 2425
subst 2416 5 1 874 2426
intro 2427
mp 659 2408 2428
intro 2429
gen 2430
gen 2431
mp 664 2368 2432
intro 2433
* 17 0
+ 5 2435
+ 5 67
= 2436 2437
imp 2438 80
all 2439
imp 2440 80
spec 643 0 874
* 5 0
+ 1 2443
= 2444 2444
spec 2439 0 874
refl 2444
law 2447
mp 2445 2446 2448
intro 2449
mp 2441 2442 2450
intro 2451
gen 2452
gen 2453
mp 647 2434 2454
intro 2455
imp 284 187
+ 144 1
= 2458 123
imp 2459 80
imp 584 2460
imp 2461 80
imp 2462 80
all 2463
imp 2464 80
imp 290 2465
imp 2466 80
imp 2457 2467
imp 2468 80
imp 2469 80
all 2470
= 332 228
imp 2472 80
imp 313 2473
imp 2474 80
imp 2475 80
all 2476
imp 2477 80
imp 348 2478
imp 2479 80
imp 603 2480
imp 2481 80
imp 2482 80
all 2483
imp 2484 80
spec 611 17 874
spec 2485 5 2486
spec 1396 1 874
+ 108 2435
= 2437 2489
spec 628 0 874
= 413 1
+ 144 17
= 2493 1
* 108 0
+ 123 2495
= 1 2496
= 2496 1
= 2496 124
mul0 17
law 2500
refl 2489
law 2502
subst 2499 2435 0 2501 2503
subst 2498 2384 108 2386 2504
subst 2497 2489 108 2505 2503
imp 724 342
= 143 228
imp 2508 80
imp 264 2509
imp 2510 80
imp 2511 80
all 2512
imp 2513 80
imp 730 2514
imp 2515 80
imp 2507 2516
imp 2517 80
imp 1428 2459
imp 2518 2519
imp 665 342
* 228 17
+ 2522 1
= 2523 700
imp 2524 80
imp 843 2525
imp 2526 80
imp 2527 80
all 2528
imp 2529 80
imp 670 2530
imp 2531 80
imp 2521 2532
imp 2533 80
imp 1456 267
imp 2534 2535
all 2536
= 586 906
imp 2538 80
imp 584 2539
imp 2540 80
imp 2541 80
all 2542
imp 2543 80
imp 290 2544
imp 2545 80
imp 580 2546
imp 2547 80
imp 284 1878
= 314 906
imp 2550 80
all 2551
imp 2552 80
imp 2553 80
imp 313 2554
imp 2555 80
imp 290 2556
imp 2557 80
imp 2549 2558
imp 2559 80
= 332 700
imp 2560 2561
imp 2548 2562
all 2563
all 2564
spec 624 108 874
spec 2565 17 2566
spec 2537 1 2567
spec 2520 5 2568
mp 2469 2569 874
mp 307 2570 874
subst 2494 108 2489 2506 2571
* 1 17
+ 2573 5
= 1 2493
= 2493 42
* 1 108
= 295 2577
spec 63 17 874
spec 2578 1 2579
refl 349
law 2581
subst 2576 67 2573 2580 2582
subst 2575 349 2574 2583 2582
+ 5 2573
= 25 42
spec 15 5 874
spec 2586 2573 2587
= 413 25
refl 2437
law 2590
subst 2589 67 2573 2580 2591
subst 2492 2585 2574 2588 2592
subst 2492 2574 349 2584 2593
subst 2492 349 2489 2572 2594
mp 2490 2491 2595
intro 2596
mp 630 2488 2597
intro 2598
mp 1398 874 2599
intro 2600
gen 2601
mp 2471 2487 2602
intro 2603
dne 2604
intro 2605
gen 2606
gen 2607
gen 2608
mp 637 2456 2609
intro 2610
imp 284 80
imp 724 284
+ 255 1
= 2614 228
imp 2615 80
imp 264 2616
imp 2617 80
imp 2618 80
all 2619
imp 2620 80
imp 730 2621
imp 2622 80
imp 2613 2623
imp 2624 80
imp 1428 590
imp 2625 2626
imp 730 2627
imp 1456 270
imp 2534 2629
imp 670 2630
all 2631
imp 2561 80
imp 313 2633
imp 2634 80
imp 2560 2635
imp 2548 2636
imp 290 2637
all 2638
all 2639
spec 618 108 874
spec 2640 17 2641
spec 2632 5 2642
spec 2628 1 2643
= 0 17
imp 2645 80
= 2 108
imp 2647 80
all 2648
imp 2649 80
spec 2215 17 2216
spec 93 17 874
mp 2650 2651 2652
subst 187 0 17 874 2221
mp 284 874 2654
intro 2655
mp 2646 2653 2656
mp 290 2644 2657
mp 597 2658 874
mp 325 2659 874
mp 333 874 874
intro 2661
intro 2662
mp 335 2660 2663
intro 2664
dne 2665
mp 333 874 2666
intro 2667
+ 585 5
= 2669 1
mp 309 874 874
intro 2671
intro 2672
mp 324 874 2673
intro 2674
dne 2675
mp 284 2676 874
spec 3 1 874
= 2669 13
= 585 1
= 585 2573
refl 66
law 2682
subst 2681 17 0 874 2683
subst 2680 648 0 2388 2684
refl 332
law 2686
subst 2679 66 0 2685 2687
subst 2670 2 1 2678 2688
subst 2670 1 108 2677 2689
mp 333 874 2690
intro 2691
mp 2612 2668 2692
intro 2693
dne 2694
intro 2695
intro 2696
gen 2697
gen 2698
gen 2699
gen 2700
mp 625 2611 2701
intro 2702
mp 594 874 874
intro 2704
intro 2705
mp 596 874 2706
intro 2707
dne 2708
mp 290 2709 874
= 2669 123
imp 2711 80
imp 753 2712
imp 2713 80
= 754 228
imp 2715 80
all 2716
imp 2717 80
imp 2718 80
imp 753 2719
imp 2720 80
imp 254 2716
imp 2722 80
* 228 123
+ 2724 1
= 2725 700
imp 2726 80
imp 843 2727
imp 2728 80
imp 1403 80
imp 1128 2730
+ 255 5
= 2732 228
imp 2733 80
imp 674 2734
imp 2735 80
+ 2724 17
= 2737 700
imp 2738 80
imp 824 2739
imp 2740 80
+ 426 1
= 2742 700
imp 2743 80
imp 843 2744
imp 2745 80
= 123 5
imp 2747 273
imp 2748 80
imp 2746 2749
imp 2741 2750
= 227 906
imp 2752 80
all 2753
imp 2754 80
* 700 228
+ 2756 108
= 2757 906
imp 2758 80
imp 2755 2759
imp 2760 80
+ 701 1
= 2762 906
imp 2763 80
imp 934 2764
imp 2765 80
= 228 5
imp 1128 80
imp 2767 2768
imp 2769 80
imp 2766 2770
imp 2761 2771
all 2772
= 250 952
imp 2774 80
all 2775
imp 2776 80
* 906 700
+ 2778 17
= 2779 952
imp 2780 80
imp 2777 2781
imp 2782 80
= 1046 952
imp 2784 80
imp 980 2785
imp 2786 80
= 700 5
imp 2788 273
imp 2789 80
imp 2787 2790
imp 2783 2791
all 2792
all 2793
= 250 1702
imp 2795 80
all 2796
imp 2797 80
* 952 108
+ 2799 17
= 2800 1702
imp 2801 80
imp 2798 2802
imp 2803 80
= 7 1702
imp 2805 80
all 2806
imp 2807 80
+ 1540 1
= 2809 1702
imp 2810 80
imp 2808 2811
imp 2812 80
imp 2813 275
imp 2804 2814
all 2815
all 2816
all 2817
= 256 1735
imp 2819 80
imp 254 2820
imp 2821 80
= 266 1735
imp 2823 80
imp 264 2824
imp 2825 80
imp 2826 275
imp 2822 2827
all 2828
all 2829
all 2830
all 2831
spec 282 228 874
spec 2832 123 2833
spec 2818 108 2834
spec 2794 5 2835
spec 2773 1 2836
spec 2751 17 2837
mp 2736 2838 874
mp 2723 2839 874
mp 1403 874 874
intro 2841
intro 2842
mp 2731 2840 2843
intro 2844
dne 2845
subst 2729 5 17 2846 874
intro 2847
mp 254 874 874
mp 2715 2849 874
intro 2850
mp 2723 2848 2851
mp 260 874 2852
intro 2853
gen 2854
mp 2717 874 2855
intro 2856
dne 2857
intro 2858
mp 2718 874 874
intro 2860
intro 2861
mp 2720 874 2862
intro 2863
dne 2864
mp 2718 2859 2865
intro 2866
mp 753 874 874
intro 2868
intro 2869
mp 2720 874 2870
intro 2871
dne 2872
mp 753 2867 2873
intro 2874
imp 724 1473
imp 730 2721
imp 2877 80
imp 2876 2878
mp 2877 874 874
intro 2880
intro 2881
mp 2879 874 2882
intro 2883
dne 2884
mp 730 2885 874
mp 2721 2875 2886
intro 2887
mp 587 874 874
intro 2889
intro 2890
mp 589 874 2891
intro 2892
dne 2893
mp 587 2888 2894
intro 2895
mp 584 874 874
intro 2897
intro 2898
mp 589 874 2899
intro 2900
dne 2901
mp 584 2896 2902
intro 2903
mp 590 2904 874
mp 2714 874 2905
intro 2906
gen 2907
mp 592 2710 2908
intro 2909
dne 2910
intro 2911
intro 2912
intro 2913
gen 2914
gen 2915
gen 2916
gen 2917
mp 619 2703 2918
intro 2919
= 332 123
imp 2921 80
imp 313 2922
imp 2923 80
imp 2924 80
all 2925
imp 2926 80
imp 2927 80
all 2928
imp 2929 80
imp 216 2930
spec 578 5 874
spec 2931 1 2932
spec 2215 1 2216
spec 93 1 874
mp 93 2934 2935
subst 187 0 1 874 2221
mp 187 874 2937
intro 2938
mp 2213 2936 2939
mp 216 2933 2940
imp 2471 80
imp 724 187
imp 270 80
all 2944
imp 2945 80
imp 730 2946
imp 2947 80
imp 2943 2948
imp 2949 80
imp 2950 80
all 2951
imp 2952 80
spec 2951 5 874
imp 590 2625
imp 270 2534
all 2956
imp 2635 2548
all 2958
all 2959
spec 601 108 874
spec 2960 17 2961
spec 2957 5 2962
spec 2955 1 2963
mp 336 2964 874
mp 597 2954 2965
intro 2966
mp 2953 874 2967
intro 2968
gen 2969
mp 572 874 2970
intro 2971
dne 2972
mp 2942 874 2973
intro 2974
gen 2975
mp 575 2941 2976
intro 2977
dne 2978
mp 610 874 2979
intro 2980
= 0 0
imp 187 2982
+ 2443 1
= 2984 17
imp 2985 80
imp 222 2986
imp 2987 80
imp 2988 80
all 2989
imp 2990 80
imp 216 2991
imp 2992 80
imp 2983 2993
imp 2994 80
spec 608 0 874
intro 2221
mp 2983 874 2997
imp 216 2213
spec 185 0 874
spec 2999 1 3000
mp 216 3001 874
subst 792 1 0 874 1908
mp 2212 3002 3003
intro 3004
dne 3005
intro 3006
mp 2992 2998 3007
intro 3008
mp 2995 2996 3009
intro 3010
mp 610 874 3011
intro 3012
mp 188 2981 3013
intro 3014
dne 3015
gen 3016
gen 3017
mp 612 2920 3018
intro 3019
spec 2999 17 3000
= 212 164
imp 3022 80
all 3023
imp 3024 80
imp 182 216
imp 3025 3026
imp 104 216
imp 348 3028
all 3029
spec 121 51 874
spec 3030 189 3031
spec 3027 17 3032
imp 93 551
spec 171 0 874
spec 3034 1 3035
mp 93 3036 2935
mp 551 3033 3037
mp 313 874 874
intro 3039
intro 3040
mp 335 874 3041
intro 3042
dne 3043
mp 313 3038 3044
mp 290 3021 3045
refl 17
law 3047
subst 308 17 0 874 3048
mp 2645 3046 3049
intro 3050
dne 3051
intro 3052
mp 580 874 3053
spec 591 1 874
mp 336 3055 874
intro 3056
intro 3057
mp 594 3054 3058
intro 3059
intro 3060
gen 3061
gen 3062
gen 3063
gen 3064
mp 602 3020 3065
intro 3066
spec 217 1 874
mp 216 3068 874
imp 2465 80
all 3070
imp 3071 80
imp 2478 80
all 3073
imp 3074 80
subst 343 5 189 874 2353
= 7 164
imp 3077 80
all 3078
imp 3079 80
* 164 1
+ 3081 5
= 3082 123
imp 3083 80
all 3084
imp 3085 80
imp 3086 80
imp 3080 3087
imp 3088 80
imp 3089 80
all 3090
spec 569 1 874
spec 568 17 3092
= 7 226
imp 3094 80
all 3095
imp 3096 80
* 249 5
+ 3098 1
= 3099 228
imp 3100 80
imp 3097 3101
imp 3102 80
imp 3103 80
all 3104
imp 3105 80
imp 3106 80
all 3107
imp 3108 80
= 7 229
imp 3110 80
all 3111
imp 3112 80
+ 234 1
= 3114 700
imp 3115 80
imp 3113 3116
imp 3117 80
imp 3118 80
all 3119
imp 3120 80
imp 3121 80
all 3122
imp 3123 80
spec 3122 1 874
= 165 249
imp 3126 80
all 3127
imp 3128 80
imp 3129 3084
imp 3130 80
spec 3104 5 874
mp 3129 874 874
mp 3083 3133 874
intro 3134
mp 3131 3132 3135
intro 3136
mp 3106 3125 3137
intro 3138
mp 3124 874 3139
intro 3140
gen 3141
mp 3085 874 3142
intro 3143
dne 3144
intro 3145
mp 3086 874 874
intro 3147
intro 3148
mp 3088 874 3149
intro 3150
dne 3151
mp 3086 3146 3152
intro 3153
mp 3080 874 874
intro 3155
intro 3156
mp 3088 874 3157
intro 3158
dne 3159
mp 3080 3154 3160
intro 3161
mp 3089 3162 874
mp 3109 874 3163
intro 3164
gen 3165
mp 3091 3093 3166
intro 3167
dne 3168
subst 3075 189 5 3076 3169
mp 3072 874 3170
intro 3171
gen 3172
mp 192 3069 3173
intro 3174
dne 3175
intro 3176
gen 3177
gen 3178
mp 579 3067 3179
intro 3180
= 558 164
imp 3182 80
all 3183
imp 3184 80
imp 3185 80
imp 556 3186
imp 3187 80
imp 3188 80
all 3189
imp 3190 80
imp 568 3191
all 3192
= 3082 0
imp 3194 80
all 3195
imp 3196 80
imp 3197 80
imp 3080 3198
imp 3199 80
imp 3200 80
all 3201
imp 3202 80
ind 568
+ 55 0
= 3205 0
imp 3206 80
all 3207
imp 3208 80
imp 3209 80
imp 551 3210
imp 3211 80
spec 3201 0 874
spec 551 1 874
mp 551 874 3214
* 189 0
+ 3216 0
= 3217 0
spec 3207 0 874
* 6 0
+ 3220 0
= 3221 1
mul0 189
law 3223
add0 3216
law 3225
subst 3222 3216 0 3224 3226
mp 3218 3219 3227
intro 3228
mp 3209 3215 3229
intro 3230
mp 3212 3213 3231
intro 3232
mp 3203 3204 3233
+ 237 5
= 3235 249
imp 3236 80
all 3237
imp 3238 80
imp 3239 80
imp 3097 3240
imp 3241 80
imp 3242 80
all 3243
imp 3244 80
mp 562 874 874
intro 3246
intro 3247
mp 564 874 3248
intro 3249
dne 3250
* 229 1
+ 3252 5
= 3253 226
imp 3254 80
all 3255
imp 3256 80
imp 3257 80
imp 3113 3258
imp 3259 80
imp 3260 80
all 3261
imp 3262 80
= 6 249
imp 3264 80
s 164
+ 3266 1
= 3267 226
imp 3268 80
all 3269
imp 3270 80
+ 237 164
= 3272 249
imp 3273 80
all 3274
imp 3275 80
imp 3276 80
imp 3271 3277
imp 3278 80
spec 3261 6 874
= 165 226
imp 3281 80
all 3282
imp 3283 80
= 164 1
imp 3285 80
s 249
+ 3287 1
= 3288 5
imp 3289 80
all 3290
imp 3291 80
imp 3286 3292
imp 1077 3293
spec 206 6 874
spec 3294 249 3295
mp 3284 3296 874
mp 3265 3297 874
mp 3271 874 3298
+ 557 6
= 3300 164
spec 3274 1 874
+ 234 164
= 3303 1
s 558
+ 234 17
s 3306
= 3307 189
refl 3305
law 3309
subst 3308 558 17 874 3310
addS 557 5
law 3312
subst 3304 3305 164 3311 3313
mp 3301 3302 3314
intro 3315
mp 3276 3299 3316
intro 3317
mp 3279 3280 3318
intro 3319
mp 3263 874 3320
intro 3321
= 212 226
imp 3323 80
all 3324
imp 3325 80
+ 237 0
= 3327 249
imp 3328 80
all 3329
imp 3330 80
imp 3331 80
imp 3326 3332
imp 3333 80
spec 3261 0 874
spec 551 108 874
mp 3326 874 3336
* 249 189
+ 3338 0
= 3339 164
spec 3329 189 874
* 226 6
+ 3342 0
= 3343 1
+ 557 249
+ 234 226
= 3346 1
+ 61 1
+ 61 164
= 3348 3349
= 1 226
= 1 164
refl 6
law 3353
subst 3352 6 249 874 3354
refl 249
law 3356
subst 3351 249 6 3355 3357
+ 55 6
refl 3359
law 3360
subst 3350 6 249 3358 3361
subst 3347 3300 164 3314 3362
mulS 249 1
law 3364
add0 3338
law 3366
subst 3344 3338 3345 3365 3367
subst 3344 3345 164 3363 3368
mp 3340 3341 3369
intro 3370
mp 3331 3337 3371
intro 3372
mp 3334 3335 3373
intro 3374
mp 3263 874 3375
intro 3376
mp 3265 3322 3377
intro 3378
dne 3379
mp 3263 874 3380
intro 3381
gen 3382
mp 561 3251 3383
intro 3384
dne 3385
intro 3386
mp 556 874 874
intro 3388
intro 3389
mp 564 874 3390
intro 3391
dne 3392
mp 556 3387 3393
mp 3245 874 3394
intro 3395
gen 3396
mp 567 874 3397
intro 3398
dne 3399
intro 3400
gen 3401
mp 3193 3234 3402
gen 3403
mp 570 3181 3404
intro 3405
gen 3037
mp 552 3406 3407
intro 3408
= 2082 1499
imp 3410 80
all 3411
imp 3412 80
imp 3413 80
all 3414
+ 228 961
= 2092 3416
imp 3417 80
all 3418
imp 3419 80
imp 3420 80
all 3421
imp 3422 80
+ 952 1778
+ 700 1780
= 3424 3425
imp 3426 80
all 3427
imp 3428 80
imp 3429 80
all 3430
imp 3431 80
* 952 129
+ 906 3433
= 3434 3416
imp 3435 80
all 3436
imp 3437 80
spec 3430 131 874
* 906 131
+ 700 3440
* 906 25
+ 123 3442
= 3441 3443
spec 3436 25 874
= 3434 1
* 906 108
+ 700 3447
+ 3448 1045
* 952 123
+ 906 3450
* 952 17
+ 3451 3452
= 3453 1
* 906 17
+ 228 3455
+ 3456 1045
+ 700 2799
+ 3458 3452
= 3459 1
+ 2082 3455
+ 700 3452
+ 3462 2799
= 3463 1
+ 1499 3455
+ 1541 2799
= 3466 1
* 1 906
* 17 906
+ 3469 123
+ 3468 3470
* 952 131
+ 228 3472
= 1 3473
= 3473 1
+ 3468 3469
+ 123 3476
* 5 952
* 108 952
+ 3478 3479
+ 228 3480
= 3481 1
+ 123 3469
+ 3468 3483
+ 228 3479
+ 3478 3485
+ 3478 1
= 3486 3487
spec 1214 3469 1215
refl 3484
law 3490
subst 3488 3483 3470 3489 3491
+ 228 3487
+ 3478 1064
= 3493 3494
+ 700 8
+ 5 1069
= 3496 3497
all 3498
spec 34 123 874
spec 3499 3468 3500
spec 3495 3469 3501
subst 3482 3484 3471 3492 3502
= 3473 1064
= 3472 1
* 906 42
* 952 510
= 3507 1
+ 915 3455
+ 1540 2799
= 3510 1
+ 3468 3455
+ 3478 2799
= 3513 3487
* 1 952
= 961 3515
spec 63 906 874
spec 3516 17 3517
refl 3512
law 3519
subst 3514 3455 3469 3518 3520
+ 1 2799
= 3510 3522
spec 3516 1 3517
refl 3509
law 3525
subst 3523 915 3468 3524 3526
subst 3511 3512 3476 3521 3527
* 952 8
+ 1540 961
= 3529 3530
* 1702 8
+ 1778 1780
= 3532 3533
all 3534
spec 71 906 874
spec 3535 1 3536
spec 3531 17 3537
subst 3508 3509 3476 3528 3538
= 3472 961
+ 1 108
= 109 3541
spec 15 17 874
spec 3542 1 3543
refl 3442
law 3545
subst 3540 25 42 3544 3546
subst 3505 3506 3476 3539 3547
refl 3443
law 3549
subst 3504 3442 3476 3548 3550
subst 3475 3477 3471 3503 3551
subst 3474 3443 3471 3552 3550
+ 3468 123
+ 3554 3469
+ 3478 228
+ 3556 3479
= 3557 1
+ 3556 1
= 3559 3494
* 17 1702
+ 3561 5
+ 3562 1
+ 3561 8
= 3563 3564
all 3565
spec 23 3468 874
spec 3566 123 3567
spec 3560 3469 3568
subst 3558 3484 3471 3492 3569
+ 3554 3455
+ 3556 2799
= 3572 3559
refl 3571
law 3574
subst 3573 3455 3469 3518 3575
= 3466 3522
= 1541 1
+ 123 3468
spec 1214 3468 1215
= 1541 1064
refl 1499
law 3582
subst 3581 915 3468 3524 3583
subst 3578 3579 3554 3580 3584
refl 3465
law 3586
subst 3577 1499 3554 3585 3587
subst 3467 3571 3555 3576 3588
subst 3467 3555 3471 3570 3589
subst 3467 3471 3443 3553 3590
= 3463 3522
refl 3461
law 3593
subst 3592 2082 1499 874 3594
subst 3464 3465 3443 3591 3595
* 5 906
+ 3469 228
+ 3597 3598
= 1 3463
+ 3597 228
+ 3601 3469
* 17 952
+ 3603 700
+ 3604 3479
= 3605 1
+ 228 3469
+ 3597 3607
+ 700 3479
+ 3603 3609
+ 3603 1
= 3610 3611
spec 1272 3469 1273
refl 3608
law 3614
subst 3612 3607 3598 3613 3615
+ 3604 1
+ 3603 1069
= 3617 3618
* 108 1702
+ 3620 5
+ 3621 1
+ 3620 8
= 3622 3623
all 3624
spec 23 3597 874
spec 3625 228 3626
spec 3619 3469 3627
subst 3606 3608 3599 3616 3628
+ 3601 3455
+ 3604 2799
= 3631 3617
refl 3630
law 3633
subst 3632 3455 3469 3518 3634
= 3462 1
+ 228 3597
spec 1272 3597 1273
= 3462 1069
spec 3516 5 3517
refl 2082
law 3641
subst 3639 1045 3597 3640 3642
subst 3636 3637 3601 3638 3643
subst 3592 2082 3601 3644 3594
subst 3464 3630 3602 3635 3645
subst 3464 3602 3599 3629 3646
subst 3600 3461 3599 3647 3594
+ 3598 3597
+ 3479 700
+ 3650 3603
= 3651 1
+ 3469 3601
+ 3479 3611
+ 3479 1
+ 3603 3655
= 3654 3656
* 123 1702
+ 3658 8
+ 3658 1
+ 5 3660
= 3659 3661
all 3662
spec 34 3469 874
spec 3663 3597 3664
spec 3657 228 3665
+ 3469 3637
+ 700 3603
+ 3479 3668
= 3669 3655
refl 3667
law 3671
subst 3670 3637 3601 3638 3672
+ 3650 1
+ 3479 1069
= 3674 3675
+ 3658 5
+ 3677 1
= 3678 3659
all 3679
spec 23 3469 874
spec 3680 228 3681
spec 3676 3597 3682
subst 3652 3667 3653 3673 3683
subst 3652 3653 3599 3666 3684
+ 3598 1045
+ 3650 3452
= 3687 3674
refl 3686
law 3689
subst 3688 1045 3597 3640 3690
+ 1 3452
= 3459 3692
= 3458 1
= 3458 1069
refl 3456
law 3696
subst 3695 3455 3469 3518 3697
subst 3694 3607 3598 3613 3698
refl 3457
law 3700
subst 3693 3456 3598 3699 3701
subst 3460 3686 3649 3691 3702
subst 3460 3649 3599 3685 3703
subst 3460 3599 3461 3648 3704
subst 3460 3461 3443 3596 3705
= 3453 3692
refl 3449
law 3708
subst 3707 3448 3456 874 3709
subst 3454 3457 3443 3706 3710
* 108 906
+ 3712 700
+ 3597 3713
= 1 3453
+ 3713 3597
* 123 952
+ 3717 906
+ 3718 3603
= 3719 1
+ 3597 700
+ 3712 3721
+ 3717 3611
+ 3717 1
+ 3603 3724
= 3723 3725
* 228 1702
+ 3727 8
+ 3727 1
+ 5 3729
= 3728 3730
all 3731
spec 34 3712 874
spec 3732 3597 3733
spec 3726 700 3734
+ 700 3597
+ 3712 3736
+ 906 3603
+ 3717 3738
= 3739 3724
+ 1 906
= 1158 3741
spec 15 700 874
spec 3742 3597 3743
refl 3737
law 3745
subst 3740 3736 3721 3744 3746
+ 3718 1
+ 3717 1158
= 3748 3749
+ 3727 5
+ 3751 1
= 3752 3728
all 3753
spec 23 3712 874
spec 3754 700 3755
spec 3750 3597 3756
subst 3720 3737 3722 3747 3757
subst 3720 3722 3714 3735 3758
+ 3713 1045
+ 3718 3452
= 3761 3748
refl 3760
law 3763
subst 3762 1045 3597 3640 3764
= 3451 1
+ 700 3712
spec 3742 3712 3743
= 3451 1158
spec 3516 108 3517
refl 3448
law 3771
subst 3769 3447 3712 3770 3772
subst 3766 3767 3713 3768 3773
subst 3707 3448 3713 3774 3709
subst 3454 3760 3716 3765 3775
subst 3454 3716 3714 3759 3776
subst 3715 3449 3714 3777 3709
+ 3597 3712
+ 700 3779
+ 3603 3717
+ 906 3781
= 3782 1
+ 3597 3767
+ 906 3717
+ 3603 3785
= 3786 3611
refl 3784
law 3788
subst 3787 3767 3713 3768 3789
+ 906 3611
+ 3603 1158
= 3791 3792
+ 952 8
+ 952 1
+ 5 3795
= 3794 3796
all 3797
spec 34 700 874
spec 3798 3597 3799
spec 3793 3712 3800
subst 3783 3784 3714 3790 3801
= 3434 1158
= 3433 1
* 906 510
* 952 425
= 3806 1
+ 1045 3447
+ 3452 3450
= 3809 1
+ 3597 3447
+ 3603 3450
= 3812 3611
refl 3811
law 3814
subst 3813 3447 3712 3770 3815
+ 1 3450
= 3809 3817
refl 3808
law 3819
subst 3818 1045 3597 3640 3820
subst 3810 3811 3779 3816 3821
* 952 25
+ 3452 961
= 3823 3824
spec 3535 5 3536
spec 3825 108 3826
subst 3807 3808 3779 3822 3827
= 3433 961
refl 3440
law 3830
subst 3829 131 510 1132 3831
subst 3804 3805 3779 3828 3832
refl 3441
law 3834
subst 3803 3440 3779 3833 3835
subst 3446 3780 3714 3802 3836
subst 3446 3714 3449 3778 3837
subst 3446 3449 3443 3711 3838
mp 3444 3445 3839
intro 3840
mp 3438 3439 3841
intro 3842
mp 3432 874 3843
intro 3844
gen 3845
mp 3412 874 3846
intro 3847
dne 3848
mp 3423 874 3849
intro 3850
gen 3851
mp 3415 874 3852
intro 3853
dne 3854
mp 1506 874 3855
intro 3856
gen 3857
mp 442 874 3858
intro 3859
dne 3860
mp 2335 874 3861
intro 3862
gen 3863
mp 445 874 3864
intro 3865
dne 3866
intro 3867
intro 3868
gen 3869
gen 3870
gen 3871
gen 3872
mp 547 3409 3873
intro 3874
= 8 108
imp 3876 80
all 3877
imp 3878 80
imp 3879 272
imp 117 3880
spec 210 5 874
spec 3881 1 3882
= 250 1228
imp 3884 80
all 3885
imp 3886 80
imp 3887 117
imp 541 3888
= 165 1269
imp 3890 80
all 3891
imp 3892 80
imp 3893 104
imp 1930 3894
all 3895
spec 518 17 874
spec 3896 5 3897
spec 3889 1 3898
mp 461 3899 874
= 109 510
imp 3901 80
all 3902
imp 3903 80
= 124 5
imp 3905 80
all 3906
imp 3907 80
imp 3908 1077
imp 734 3909
spec 1090 17 1091
spec 3910 42 3911
mp 294 3912 874
spec 3902 1 874
mp 2586 3914 3544
intro 3915
mp 3904 3913 3916
mp 514 3900 3917
mp 104 3883 3918
= 7 428
imp 3920 80
all 3921
imp 3922 80
= 165 1228
imp 3924 80
all 3925
imp 3926 80
imp 3927 104
imp 534 3928
spec 3896 1 3897
spec 3929 5 3930
+ 123 429
= 1573 3932
imp 3933 80
all 3934
imp 3935 80
imp 3936 80
all 3937
imp 3938 80
imp 541 3939
= 1869 2328
imp 3941 80
all 3942
imp 3943 80
imp 3944 80
all 3945
imp 3946 80
imp 1930 3947
all 3948
spec 473 17 874
spec 3949 5 3950
spec 3940 1 3951
mp 461 3952 874
mp 470 3931 3953
= 109 428
imp 3955 80
all 3956
imp 3957 80
imp 3908 182
imp 753 3959
+ 5 17
imp 104 1077
imp 364 3962
all 3963
spec 121 189 874
spec 3964 17 3965
spec 3960 3961 3966
mp 313 3967 874
= 18 3961
spec 3956 5 874
spec 3542 5 3543
mp 3969 3970 3971
intro 3972
mp 3958 3968 3973
mp 3923 3954 3974
mp 200 3919 3975
intro 3976
intro 3977
intro 3978
gen 3979
gen 3980
gen 3981
mp 525 3875 3982
intro 3983
= 165 17
imp 3985 80
all 3986
imp 3987 80
spec 177 5 874
+ 510 1
= 3990 17
imp 3991 80
all 3992
imp 3993 80
= 250 425
imp 3995 80
all 3996
imp 3997 80
= 1201 5
imp 3999 80
all 4000
imp 4001 80
imp 4002 1077
imp 3998 4003
spec 1090 42 1091
spec 4004 5 4005
mp 514 4006 874
imp 182 4002
imp 534 4008
+ 1812 1
= 4010 5
imp 4011 80
all 4012
imp 4013 80
imp 182 4014
imp 1930 4015
all 4016
spec 508 17 874
spec 4017 1 4018
spec 4009 5 4019
mp 470 4020 3953
imp 117 80
imp 4022 313
spec 224 5 874
spec 4023 1 4024
mp 196 4025 874
mp 222 4021 4026
mp 3994 4007 4027
mp 3988 3989 4028
intro 4029
dne 4030
intro 4031
intro 4032
gen 4033
gen 4034
gen 4035
mp 519 3984 4036
intro 4037
= 25 164
imp 4039 80
all 4040
imp 4041 80
= 109 249
imp 4043 80
all 4044
imp 4045 80
imp 1077 117
imp 4046 4047
= 124 17
imp 4049 80
all 4050
imp 4051 80
imp 104 3908
imp 4052 4053
all 4054
spec 121 5 874
spec 4055 6 4056
spec 4048 1 4057
spec 98 5 874
mp 4042 4058 4059
mp 182 4060 874
+ 1196 1
= 4062 17
imp 4063 80
all 4064
imp 4065 80
= 155 17
imp 4067 80
all 4068
imp 4069 80
= 4062 131
imp 4071 80
all 4072
imp 4073 80
= 1246 129
imp 4075 80
all 4076
imp 4077 80
= 130 5
imp 4079 80
all 4080
imp 4081 80
= 1246 5
imp 4083 80
all 4084
imp 4085 80
imp 4082 4086
imp 4078 4087
+ 228 700
+ 4089 1
= 4090 17
imp 4091 80
all 4092
imp 4093 80
= 4090 5
imp 4095 80
all 4096
imp 4097 80
imp 104 4098
imp 4094 4099
all 4100
spec 121 428 874
spec 4101 25 4102
spec 4088 5 4103
= 109 108
imp 4105 80
all 4106
imp 4107 80
= 124 123
imp 4109 80
all 4110
imp 4111 80
= 1064 5
imp 4113 80
all 4114
imp 4115 80
= 1246 1106
imp 4117 80
all 4118
imp 4119 80
imp 4116 4120
imp 4112 4121
= 1064 228
imp 4123 80
all 4124
imp 4125 80
+ 767 1
= 4127 1180
imp 4128 80
all 4129
imp 4130 80
imp 104 4131
imp 4126 4132
all 4133
= 1069 108
imp 4135 80
all 4136
imp 4137 80
+ 1181 1
= 4139 131
imp 4140 80
all 4141
imp 4142 80
imp 104 4143
imp 4138 4144
all 4145
all 4146
spec 140 17 874
spec 4147 17 4148
spec 4134 108 4149
spec 4122 1 4150
spec 88 17 874
mp 4108 4151 4152
= 453 5
imp 4154 80
all 4155
imp 4156 80
= 429 5
imp 4158 80
all 4159
imp 4160 80
imp 188 4116
imp 4161 4162
spec 383 108 874
spec 4163 1 4164
+ 129 429
= 438 4166
imp 4167 80
all 4168
imp 4169 80
imp 4170 80
all 4171
imp 4172 80
imp 4173 4157
imp 4157 4173
imp 4175 80
imp 4174 4176
+ 767 703
= 702 4178
imp 4179 80
all 4180
imp 4181 80
imp 4182 80
all 4183
imp 4184 80
imp 4185 4161
imp 4161 4185
imp 4187 80
imp 4186 4188
imp 4189 80
+ 483 915
= 2121 4191
imp 4192 80
all 4193
imp 4194 80
imp 4195 80
all 4196
imp 4197 80
= 703 5
imp 4199 80
all 4200
imp 4201 80
imp 4198 4202
imp 4202 4198
imp 4204 80
imp 4203 4205
imp 4206 80
all 4207
spec 498 108 874
spec 4208 17 4209
spec 4190 1 4210
mp 4174 874 874
intro 4212
intro 4213
mp 4177 4211 4214
intro 4215
dne 4216
= 1 131
refl 25
law 4219
subst 4218 25 5 874 4220
subst 1965 5 25 4221 874
mp 4173 4217 4222
mp 4157 4165 4223
mp 188 4224 874
mp 3908 4153 4225
mp 4074 4104 4226
= 131 1
imp 4228 4082
spec 106 25 874
spec 4229 5 4230
mp 101 4231 874
mp 4070 4227 4232
intro 4233
imp 1087 2768
spec 185 17 874
spec 4235 5 4236
mp 364 4237 874
= 2384 1
= 2384 109
refl 2373
law 4241
subst 4240 0 1 3003 4242
subst 4239 25 5 874 4243
= 1 2384
subst 4245 2373 17 2375 4242
subst 1128 2373 5 4244 4246
mp 37 4238 4247
intro 4248
mp 188 4234 4249
mp 4066 874 4250
intro 4251
gen 4252
mp 103 4061 4253
intro 4254
dne 4255
intro 4256
intro 4257
gen 4258
gen 4259
gen 4260
mp 509 4038 4261
intro 4262
+ 0 453
= 462 4264
imp 4265 80
all 4266
imp 4267 80
imp 4268 80
all 4269
imp 4270 80
+ 0 429
= 1573 4272
imp 4273 80
all 4274
imp 4275 80
imp 4276 80
all 4277
imp 4278 80
imp 4279 4157
spec 423 17 874
spec 4280 1 4281
+ 483 265
+ 2384 453
= 4283 4284
imp 4285 80
all 4286
imp 4287 80
imp 4288 80
all 4289
imp 4290 80
+ 428 426
+ 2373 429
= 4292 4293
imp 4294 80
all 4295
imp 4296 80
imp 4297 80
all 4298
imp 4299 80
= 526 4272
imp 4301 80
all 4302
imp 4303 80
imp 4304 80
all 4305
imp 4306 80
imp 4300 4307
+ 425 701
+ 428 703
= 4309 4310
imp 4311 80
all 4312
imp 4313 80
imp 4314 80
all 4315
imp 4316 80
= 2066 2328
imp 4318 80
all 4319
imp 4320 80
imp 4321 80
all 4322
imp 4323 80
imp 4317 4324
all 4325
+ 425 1045
= 4327 1834
imp 4328 80
all 4329
imp 4330 80
imp 4331 80
all 4332
imp 4333 80
= 1931 1824
imp 4335 80
all 4336
imp 4337 80
imp 4338 80
all 4339
imp 4340 80
imp 4334 4341
all 4342
all 4343
spec 450 17 874
spec 4344 1 4345
spec 4326 0 4346
spec 4308 5 4347
+ 830 426
= 4349 527
imp 4350 80
all 4351
imp 4352 80
imp 4353 80
all 4354
imp 4355 80
+ 5 0
= 1 2373
add0 5
law 4359
refl 4357
law 4361
subst 4358 4357 5 4360 4362
refl 8
law 4364
spec 3940 8 3951
mp 491 4366 874
subst 3939 8 8 4365 4367
subst 4356 5 4357 4363 4368
mp 4291 4348 4369
mp 4271 4282 4370
intro 4371
mp 492 874 4372
= 4283 463
imp 4374 80
all 4375
imp 4376 80
imp 4377 80
all 4378
imp 4379 80
+ 830 429
= 1573 4381
imp 4382 80
all 4383
imp 4384 80
imp 4385 80
all 4386
imp 4387 80
imp 4356 4388
spec 3949 8 3950
spec 4389 5 4390
+ 123 0
+ 4392 429
= 1573 4393
imp 4394 80
all 4395
imp 4396 80
imp 4397 80
all 4398
imp 4399 80
imp 4307 4300
imp 4324 4317
all 4402
imp 4341 4334
all 4404
all 4405
spec 478 17 874
spec 4406 1 4407
spec 4403 0 4408
spec 4401 5 4409
imp 4157 4279
spec 481 17 874
spec 4411 1 4412
mp 402 4413 874
mp 4271 4410 4414
subst 4400 8 8 4365 4415
subst 4356 4357 5 4360 4416
mp 4380 4391 4417
intro 4418
mp 493 4373 4419
intro 4420
gen 4421
gen 4422
gen 4423
mp 499 4263 4424
intro 4425
= 452 4264
imp 4427 80
all 4428
imp 4429 80
imp 4430 80
all 4431
imp 4432 80
+ 17 2495
= 4434 414
imp 4435 80
all 4436
imp 4437 80
spec 4431 0 874
+ 0 67
= 2436 4440
spec 4436 1 874
= 4434 1
= 144 1
+ 0 144
= 1 4445
= 4445 1
+ 0 2573
spec 3 2573 874
= 4445 2
refl 4440
law 4451
subst 4450 67 2573 2580 4452
subst 4447 4448 2573 4449 4453
subst 4446 4440 2573 4454 4452
subst 4444 2573 4440 4455 2580
= 1 144
refl 67
law 4458
subst 4457 67 5 874 4459
subst 272 67 4440 4456 4460
= 4434 25
refl 2436
law 4463
subst 4462 2435 0 2501 4464
subst 4443 4357 5 4360 4465
subst 4443 5 4440 4461 4466
mp 4441 4442 4467
intro 4468
mp 4438 4439 4469
intro 4470
mp 4433 874 4471
intro 4472
gen 4473
mp 379 874 4474
intro 4475
dne 4476
intro 4477
gen 4478
gen 4479
mp 482 4426 4480
intro 4481
+ 845 701
+ 1196 703
= 4483 4484
imp 4485 80
all 4486
imp 4487 80
imp 4488 80
all 4489
imp 4490 80
+ 917 1045
+ 1225 915
= 4492 4493
imp 4494 80
all 4495
imp 4496 80
imp 4497 80
all 4498
imp 4499 80
* 700 17
+ 845 4501
= 4502 4484
imp 4503 80
all 4504
imp 4505 80
spec 4498 5 874
spec 4504 1 874
= 4502 1
+ 17 438
+ 228 4501
+ 108 4511
= 4512 1
+ 17 439
+ 108 2066
= 4515 1
* 1 228
+ 4517 428
+ 1196 701
= 1 4519
= 4519 1
+ 428 4517
* 5 700
+ 1196 4523
= 4524 1
+ 4517 108
+ 17 4526
+ 4523 1
+ 108 4528
+ 4523 109
= 4529 4530
+ 123 8
+ 5 124
= 4532 4533
all 4534
spec 34 17 874
spec 4535 4517 4536
spec 4531 108 4537
+ 108 4517
+ 17 4539
+ 123 4523
+ 108 4541
= 4542 109
spec 1130 4517 1131
refl 4540
law 4545
subst 4543 4539 4526 4544 4546
+ 108 124
= 4062 4548
+ 1106 1
= 4550 4532
all 4551
spec 23 17 874
spec 4552 108 4553
spec 4549 4517 4554
subst 4525 4540 4527 4547 4555
subst 4525 4527 4518 4538 4556
= 4519 4062
* 1 700
= 703 4559
spec 63 228 874
spec 4560 1 4561
refl 430
law 4563
subst 4558 429 4517 4562 4564
subst 4521 4522 4518 4557 4565
subst 4520 430 4518 4566 4564
= 4515 109
= 2066 1
= 2066 124
refl 439
law 4571
subst 4570 429 4517 4562 4572
subst 4569 4539 4526 4544 4573
refl 4514
law 4575
subst 4568 439 4526 4574 4576
subst 4516 4527 4518 4538 4577
subst 4516 4518 430 4567 4578
= 4512 109
refl 4510
law 4581
subst 4580 438 439 874 4582
subst 4513 4514 430 4579 4583
* 5 228
+ 4585 425
= 1 4512
+ 4585 123
+ 17 4588
* 17 700
+ 4590 1
+ 108 4591
+ 4590 109
= 4592 4593
spec 4535 4585 4536
spec 4594 123 4595
= 4511 1
+ 123 4585
spec 1214 4585 1215
= 4511 1064
spec 4560 5 4561
refl 438
law 4602
subst 4600 426 4585 4601 4603
subst 4597 4598 4588 4599 4604
subst 4580 438 4588 4605 4582
subst 4513 4589 4586 4596 4606
subst 4587 4510 4586 4607 4582
+ 425 4585
+ 845 4590
= 4610 1
+ 17 4598
+ 228 4590
+ 108 4613
= 4614 109
refl 4612
law 4616
subst 4615 4598 4588 4599 4617
+ 845 1
+ 108 1064
= 4619 4620
spec 4552 123 4553
spec 4621 4585 4622
subst 4611 4612 4589 4618 4623
subst 4611 4589 4586 4596 4624
= 4502 4619
refl 427
law 4627
subst 4626 426 4585 4601 4628
subst 4509 4609 4586 4625 4629
subst 4509 4586 4510 4608 4630
subst 4509 4510 430 4584 4631
mp 431 4508 4632
intro 4633
mp 4506 4507 4634
intro 4635
mp 4500 874 4636
intro 4637
gen 4638
mp 442 874 4639
intro 4640
dne 4641
mp 4491 874 4642
intro 4643
gen 4644
mp 445 874 4645
intro 4646
dne 4647
intro 4648
gen 4649
gen 4650
gen 4651
gen 4652
mp 479 4482 4653
intro 4654
= 526 3932
imp 4656 80
all 4657
imp 4658 80
imp 4659 80
all 4660
imp 4661 80
= 2066 1966
imp 4663 80
all 4664
imp 4665 80
imp 4666 80
all 4667
imp 4668 80
spec 4667 1 874
= 454 452
spec 4657 5 874
+ 123 2522
= 1 4673
refl 452
law 4675
subst 4674 452 454 874 4676
mp 4671 4672 4677
intro 4678
mp 4659 4670 4679
intro 4680
mp 4669 874 4681
intro 4682
gen 4683
mp 457 874 4684
intro 4685
dne 4686
mp 4662 874 4687
intro 4688
gen 4689
mp 460 874 4690
intro 4691
dne 4692
intro 4693
gen 4694
gen 4695
gen 4696
mp 474 4655 4697
intro 4698
= 4511 704
imp 4700 80
all 4701
imp 4702 80
spec 2079 5 874
spec 4701 1 874
= 4510 4514
+ 1 4511
+ 1 2066
= 4707 4708
= 4511 2066
imp 4709 4710
+ 1 3448
= 4712 13
= 3448 5
imp 4713 4714
all 4715
spec 46 438 874
spec 4716 439 4717
spec 4711 17 4718
= 1 4515
subst 4720 4514 4518 4578 4576
subst 4521 4518 4514 4721 4566
subst 4509 430 4514 4722 874
= 1 4502
subst 4724 427 4586 4630 4628
subst 4513 4586 427 4725 4607
subst 4513 427 4514 4723 4726
mp 4706 4719 4727
mp 440 4705 4728
intro 4729
mp 4703 4704 4730
intro 4731
mp 2081 874 4732
intro 4733
gen 4734
mp 433 874 4735
intro 4736
dne 4737
mp 711 874 4738
intro 4739
gen 4740
mp 436 874 4741
intro 4742
dne 4743
intro 4744
gen 4745
gen 4746
gen 4747
gen 4748
mp 451 4699 4749
intro 4750
= 453 108
imp 4752 80
all 4753
imp 4754 80
+ 108 142
= 453 4756
imp 4757 80
all 4758
imp 4759 80
= 453 142
imp 4761 80
all 4762
imp 4763 80
= 429 1106
imp 4765 80
all 4766
imp 4767 80
= 429 123
imp 4769 80
all 4770
imp 4771 80
imp 4768 4772
imp 4161 4773
= 703 18
imp 4775 80
all 4776
imp 4777 80
= 703 17
imp 4779 80
all 4780
imp 4781 80
imp 4778 4782
imp 4202 4783
all 4784
spec 411 108 874
spec 4785 17 4786
spec 4774 144 4787
= 144 144
spec 4762 5 874
refl 144
law 4791
mp 4789 4790 4792
intro 4793
mp 4764 4788 4794
= 295 413
spec 4758 1 874
= 265 1
= 1 4756
refl 413
law 4800
subst 4799 413 414 874 4801
+ 0 265
= 1 4803
= 4803 1
+ 0 2577
spec 3 2577 874
= 4803 2
* 1 123
= 453 4809
spec 63 108 874
spec 4810 1 4811
refl 414
law 4813
subst 4808 295 2577 4812 4814
subst 4805 4806 2577 4807 4815
subst 4804 414 2577 4816 4814
subst 4798 2577 414 4817 4812
subst 4798 414 413 4802 4818
mp 4796 4797 4819
intro 4820
mp 4760 4795 4821
mp 4755 874 4822
intro 4823
gen 4824
mp 417 874 4825
intro 4826
dne 4827
mp 394 874 4828
intro 4829
gen 4830
mp 420 874 4831
intro 4832
dne 4833
intro 4834
gen 4835
gen 4836
mp 424 4751 4837
intro 4838
= 295 3961
imp 4840 80
all 4841
imp 4842 80
= 453 17
imp 4844 80
all 4845
imp 4846 80
= 453 18
imp 4848 80
all 4849
imp 4850 80
imp 4851 4157
imp 4847 4852
= 429 17
imp 4854 80
all 4855
imp 4856 80
= 429 18
imp 4858 80
all 4859
imp 4860 80
imp 4861 4161
imp 4857 4862
all 4863
spec 406 17 874
spec 4864 1 4865
spec 4853 5 4866
mp 402 4867 874
spec 2586 1 2587
subst 4157 8 13 4869 874
mp 4843 4868 4870
intro 4871
intro 4872
gen 4873
gen 4874
gen 4875
mp 412 4839 4876
intro 4877
= 453 483
imp 4879 80
all 4880
= 429 108
imp 4882 80
all 4883
imp 4884 80
+ 830 1
= 4886 123
imp 4887 80
all 4888
imp 4889 80
spec 83 123 874
subst 4202 0 17 3049 4891
intro 4892
= 109 0
imp 4894 80
all 4895
imp 4896 80
spec 389 17 874
+ 0 123
= 4062 4899
imp 4900 80
all 4901
imp 4902 80
+ 0 5
= 4550 4904
imp 4905 80
all 4906
imp 4907 80
= 124 0
imp 4909 80
all 4910
imp 4911 80
imp 4908 4912
= 1249 18
imp 4914 80
all 4915
imp 4916 80
= 1064 17
imp 4918 80
all 4919
imp 4920 80
imp 4917 4921
all 4922
spec 162 17 874
spec 4923 0 4924
spec 4913 108 4925
= 4886 4899
imp 4927 80
all 4928
imp 4929 80
= 4062 830
imp 4931 80
all 4932
imp 4933 80
= 1246 747
imp 4935 80
all 4936
imp 4937 80
+ 747 1
= 4939 5
imp 4940 80
all 4941
imp 4942 80
imp 4943 4086
imp 4938 4944
+ 0 108
spec 4101 483 4102
spec 4945 4946 4947
= 428 483
= 1196 1
imp 4950 4086
spec 106 428 874
spec 4951 483 4952
= 1 830
spec 1130 17 1131
refl 483
law 4956
subst 4954 483 428 4955 4957
mp 4949 4953 4958
mp 4934 4948 4959
= 124 4899
imp 4961 80
all 4962
imp 4963 80
= 4939 228
imp 4965 80
all 4966
imp 4967 80
imp 4116 4943
imp 4968 4969
+ 755 1
= 4971 17
imp 4972 80
all 4973
imp 4974 80
= 4971 5
imp 4976 80
all 4977
imp 4978 80
imp 104 4979
imp 4975 4980
all 4981
spec 121 483 874
spec 4982 108 4983
spec 4970 4946 4984
mp 4890 4985 874
= 108 4946
imp 2250 4116
spec 106 108 874
spec 4988 4946 4989
= 1 4899
spec 3 108 874
refl 4946
law 4993
subst 4991 4946 108 4992 4994
mp 4987 4990 4995
mp 4964 4986 4996
mp 4930 4960 4997
mp 4903 4926 4998
mp 4897 4898 4999
mp 284 4893 5000
intro 5001
= 2742 123
imp 5003 80
all 5004
imp 5005 80
= 4886 426
imp 5007 80
all 5008
imp 5009 80
= 4939 4501
imp 5011 80
all 5012
imp 5013 80
+ 4501 1
= 5015 5
imp 5016 80
all 5017
imp 5018 80
imp 5019 4943
imp 5014 5020
spec 4982 453 4983
spec 5021 108 5022
= 483 453
= 830 1
imp 5025 4943
spec 106 483 874
spec 5026 453 5027
= 1 426
refl 453
law 5030
subst 5029 453 483 874 5031
mp 5024 5028 5032
mp 5010 5023 5033
= 2523 123
imp 5035 80
all 5036
imp 5037 80
= 2742 2522
imp 5039 80
all 5040
imp 5041 80
* 700 108
= 5015 5043
imp 5044 80
all 5045
imp 5046 80
+ 5043 1
= 5048 5
imp 5049 80
all 5050
imp 5051 80
imp 5052 5019
imp 5047 5053
+ 3447 1
= 5055 17
imp 5056 80
all 5057
imp 5058 80
= 5055 5
imp 5060 80
all 5061
imp 5062 80
imp 104 5063
imp 5059 5064
all 5065
spec 121 453 874
spec 5066 265 5067
spec 5054 108 5068
= 1069 700
imp 5070 80
all 5071
imp 5072 80
= 5015 701
imp 5074 80
all 5075
imp 5076 80
imp 104 5077
imp 5073 5078
= 1158 906
imp 5080 80
all 5081
imp 5082 80
+ 3455 1
= 5084 1045
imp 5085 80
all 5086
imp 5087 80
imp 104 5088
imp 5083 5089
all 5090
= 3795 108
imp 5092 80
all 5093
imp 5094 80
+ 3452 1
= 5096 144
imp 5097 80
all 5098
imp 5099 80
imp 104 5100
imp 5095 5101
all 5102
all 5103
spec 153 123 874
spec 5104 123 5105
spec 5091 1 5106
spec 5079 5 5107
spec 88 123 874
mp 4126 5108 5109
imp 4022 3879
spec 202 5 874
spec 5111 1 5112
mp 196 5113 874
mp 200 5110 5114
mp 5042 5069 5115
= 265 108
= 2522 1
imp 5118 5052
spec 106 265 874
spec 5119 108 5120
mp 5117 5121 874
mp 5038 5116 5122
mp 5006 5034 5123
mp 4890 5002 5124
mp 4885 874 5125
intro 5126
= 703 123
imp 5128 80
all 5129
imp 5130 80
spec 5129 1 874
= 3932 830
+ 1 701
= 5134 1129
= 701 123
imp 5135 5136
+ 1 3455
= 5138 13
= 3455 5
imp 5139 5140
all 5141
spec 46 429 874
spec 5142 108 5143
spec 5137 123 5144
= 702 1
+ 2522 429
+ 5043 701
= 5148 1
* 228 25
* 700 131
= 5151 1
= 5151 703
refl 5150
law 5154
subst 5153 25 5 874 5155
subst 5152 426 830 874 5156
= 1 5151
* 700 109
+ 5043 703
= 5159 5160
* 906 8
+ 1045 915
= 5162 5163
all 5164
spec 71 228 874
spec 5165 17 5166
spec 5161 1 5167
subst 5158 5150 5147 5168 5155
subst 5149 5150 830 5157 5169
= 702 5134
= 1 5043
refl 2522
law 5173
subst 5172 2522 123 874 5174
refl 3932
law 5176
subst 5171 123 2522 5175 5177
subst 5146 5147 830 5170 5178
mp 5133 5145 5179
mp 4882 5132 5180
intro 5181
mp 5131 874 5182
intro 5183
gen 5184
mp 103 874 5185
intro 5186
dne 5187
mp 4885 874 5188
intro 5189
mp 196 5127 5190
intro 5191
dne 5192
mp 4885 874 5193
intro 5194
gen 5195
mp 4881 874 5196
intro 5197
dne 5198
mp 4847 874 5199
intro 5200
gen 5201
mp 393 874 5202
intro 5203
dne 5204
intro 5205
intro 5206
gen 5207
gen 5208
gen 5209
mp 407 4878 5210
intro 5211
spec 210 1 874
spec 209 0 5213
mp 388 5214 874
mp 93 5215 2935
intro 5216
gen 5217
mp 390 5212 5218
intro 5219
= 2458 17
imp 5221 80
all 5222
imp 5223 80
= 109 144
imp 5225 80
all 5226
imp 5227 80
= 124 142
imp 5229 80
all 5230
imp 5231 80
= 143 5
imp 5233 80
all 5234
imp 5235 80
imp 5236 3908
imp 5232 5237
imp 104 4116
imp 4921 5239
all 5240
spec 121 17 874
spec 5241 67 5242
spec 5238 5 5243
= 124 265
imp 5245 80
all 5246
imp 5247 80
imp 216 5248
spec 375 17 874
spec 5249 1 5250
mp 216 5251 2940
mp 5228 5244 5252
imp 4444 5236
spec 106 67 874
spec 5254 5 5255
mp 377 5256 874
mp 5224 5253 5257
intro 5258
= 144 295
subst 5260 1 0 874 4459
subst 4444 2435 0 2501 5261
subst 272 67 0 5262 4460
mp 342 874 5263
intro 5264
mp 188 5259 5265
mp 113 874 5266
intro 5267
gen 5268
mp 379 874 5269
intro 5270
dne 5271
intro 5272
intro 5273
gen 5274
gen 5275
mp 384 5220 5276
intro 5277
* 17 51
+ 5279 1
= 5280 66
imp 5281 80
all 5282
imp 5283 80
= 25 5279
imp 5285 80
all 5286
imp 5287 80
* 108 51
= 109 5289
imp 5290 80
all 5291
imp 5292 80
+ 5289 1
= 5294 5
imp 5295 80
all 5296
imp 5297 80
imp 5298 117
imp 5293 5299
* 5 51
spec 4055 5301 4056
spec 5300 56 5302
= 5 5301
imp 272 117
spec 106 5 874
spec 5305 5301 5306
= 1 5279
spec 53 5 874
refl 5301
law 5310
subst 5308 5301 5 5309 5311
mp 5304 5307 5312
mp 5288 5303 5313
= 25 17
imp 5315 80
all 5316
imp 5317 80
= 5294 144
imp 5319 80
all 5320
imp 5321 80
imp 216 5322
imp 4108 5323
= 143 265
imp 5325 80
all 5326
imp 5327 80
imp 104 5328
imp 4112 5329
all 5330
= 1064 108
imp 5332 80
all 5333
imp 5334 80
= 2523 144
imp 5336 80
all 5337
imp 5338 80
imp 104 5339
imp 5335 5340
all 5341
all 5342
spec 153 5 874
spec 5343 5 5344
spec 5331 51 5345
spec 5324 1 5346
spec 88 5 874
mp 5318 5347 5348
mp 216 5349 874
mp 5284 5314 5350
intro 5351
gen 5352
gen 5353
mp 376 5278 5354
intro 5355
= 17 17
imp 342 5357
+ 67 108
= 5359 108
imp 5360 80
all 5361
imp 5362 80
imp 5363 80
imp 364 5364
imp 5365 80
imp 348 5366
imp 5367 80
imp 5358 5368
imp 5369 80
imp 2879 80
imp 1428 100
imp 5371 5372
all 5373
= 5 228
imp 284 5375
= 296 700
imp 5377 80
all 5378
imp 5379 80
imp 5380 80
imp 294 5381
imp 5382 80
imp 290 5383
imp 5384 80
imp 5376 5385
imp 5386 80
imp 284 1444
= 314 700
imp 5389 80
all 5390
imp 5391 80
imp 5392 80
imp 313 5393
imp 5394 80
imp 290 5395
imp 5396 80
imp 5388 5397
imp 5398 80
imp 5399 100
imp 5387 5400
all 5401
all 5402
spec 330 17 874
spec 5403 5 5404
spec 5374 1 5405
spec 327 17 5406
mp 360 5407 874
+ 2443 17
= 5409 17
imp 5410 80
imp 364 5411
imp 5412 80
+ 2435 1
= 5414 108
imp 5415 80
imp 313 5416
imp 5417 80
imp 5418 325
imp 2462 1428
all 5420
imp 2475 5399
all 5422
all 5423
spec 340 17 874
spec 5424 5 5425
spec 5421 0 5426
spec 5419 17 5427
mp 364 874 874
+ 2435 108
= 5430 1
+ 0 17
spec 3 17 874
= 5430 3541
mul0 5
law 5435
refl 5409
law 5437
subst 5434 2443 0 5436 5438
subst 5431 5432 17 5433 5439
mp 5410 5429 5440
intro 5441
mp 5413 5428 5442
mp 5370 5408 5443
intro 5444
intro 5445
gen 5446
gen 5447
gen 5448
mp 369 5356 5449
intro 5450
mp 309 874 3053
mp 313 874 3044
spec 316 5 874
mp 335 874 2663
intro 5455
dne 5456
mp 333 5454 5457
intro 5458
mp 318 5453 5459
intro 5460
intro 5461
mp 322 5452 5462
intro 5463
intro 5464
gen 5465
gen 5466
gen 5467
gen 5468
mp 341 5451 5469
intro 5470
imp 734 298
imp 5472 80
imp 2268 80
imp 100 5474
= 227 228
imp 5476 80
all 5477
imp 5478 80
+ 265 108
= 5480 228
imp 5481 80
imp 5479 5482
imp 5483 80
+ 2522 123
= 5485 700
imp 5486 80
imp 829 5487
imp 5488 80
imp 2250 80
imp 37 5490
imp 5491 80
imp 2746 5492
imp 5489 5493
= 1151 906
imp 5495 80
all 5496
imp 5497 80
+ 5043 228
= 5499 906
imp 5500 80
imp 5498 5501
imp 5502 80
= 228 1
imp 5504 80
imp 271 5505
imp 5506 80
imp 2766 5507
imp 5503 5508
all 5509
* 906 123
+ 5511 17
= 5512 952
imp 5513 80
imp 2777 5514
imp 5515 80
imp 2787 2749
imp 5516 5517
all 5518
all 5519
spec 2818 5 2834
spec 5520 108 5521
spec 5510 1 5522
spec 5494 17 5523
mp 5484 5524 874
mp 2723 5525 874
mp 2268 874 874
intro 5527
intro 5528
mp 5475 5526 5529
intro 5530
dne 5531
intro 5532
mp 2723 5533 2851
mp 2268 874 5534
intro 5535
gen 5536
mp 2717 874 5537
intro 5538
dne 5539
intro 5540
mp 2718 5541 2865
intro 5542
mp 753 5543 2873
intro 5544
= 0 108
imp 5546 80
= 2 123
imp 5548 80
all 5549
imp 5550 80
spec 2215 108 2216
spec 93 108 874
mp 5551 5552 5553
subst 187 0 108 874 2221
mp 724 874 5555
intro 5556
mp 5547 5554 5557
mp 730 2885 5558
mp 2721 5545 5559
intro 5560
mp 734 874 874
mp 297 5562 874
intro 5563
mp 5473 5561 5564
mp 37 874 5565
intro 5566
gen 5567
mp 299 874 5568
intro 5569
dne 5570
intro 5571
mp 300 874 874
intro 5573
intro 5574
mp 302 874 5575
intro 5576
dne 5577
mp 300 5572 5578
intro 5579
mp 294 874 874
intro 5581
intro 5582
mp 302 874 5583
intro 5584
dne 5585
mp 294 5580 5586
intro 5587
mp 304 874 874
intro 5589
intro 5590
mp 306 874 5591
intro 5592
dne 5593
mp 290 5594 2657
mp 303 5588 5595
mp 100 874 5596
intro 5597
subst 792 1 108 2677 1908
mp 286 874 874
intro 5600
intro 5601
mp 306 874 5602
intro 5603
dne 5604
mp 284 5605 874
subst 272 108 1 5599 5606
mp 100 874 5607
intro 5608
mp 2612 5598 5609
intro 5610
dne 5611
intro 5612
intro 5613
gen 5614
gen 5615
gen 5616
gen 5617
mp 331 5471 5618
intro 5619
= 228 189
imp 5621 80
all 5622
spec 217 123 874
= 212 249
imp 5625 80
all 5626
imp 5627 80
imp 1087 216
imp 3326 5629
spec 3030 164 3031
spec 5630 123 5631
spec 3034 17 3035
mp 2650 5633 2652
mp 5628 5632 5634
intro 2849
intro 5636
mp 259 874 5637
intro 5638
dne 5639
mp 254 5635 5640
mp 670 5624 5641
= 123 17
imp 271 80
imp 5643 5644
imp 5645 80
= 227 6
imp 5647 80
all 5648
imp 5649 80
* 189 123
+ 5651 108
= 5652 700
imp 5653 80
imp 5650 5654
imp 5655 80
* 189 17
+ 5657 5
= 5658 700
imp 5659 80
imp 169 5660
imp 5661 80
= 109 228
imp 5663 80
all 5664
imp 5665 80
= 8 700
imp 5667 80
all 5668
imp 5669 80
imp 5670 5504
imp 1073 5671
spec 210 123 874
spec 5672 17 5673
= 250 164
imp 5675 80
all 5676
imp 5677 80
* 6 108
+ 5679 17
= 5680 906
+ 55 123
= 5682 906
= 8 123
imp 5684 80
all 5685
imp 5686 80
imp 5683 5687
imp 5681 5688
imp 5678 5689
= 227 249
imp 5691 80
all 5692
imp 5693 80
* 164 5
+ 5695 108
= 5696 952
+ 3081 228
= 5698 952
imp 5699 200
imp 5697 5700
imp 5694 5701
all 5702
= 825 226
imp 5704 80
all 5705
imp 5706 80
+ 3098 123
= 5708 1702
+ 557 17
= 5710 1702
imp 5711 200
imp 5709 5712
imp 5707 5713
all 5714
all 5715
= 235 1735
= 238 1735
imp 5718 200
imp 5717 5719
imp 233 5720
all 5721
all 5722
all 5723
v n11
= 235 5725
= 238 5725
imp 5727 200
imp 5726 5728
imp 233 5729
all 5730
all 5731
all 5732
all 5733
spec 247 700 874
spec 5734 1 5735
spec 5724 5 5736
spec 5716 108 5737
spec 5703 17 5738
spec 5690 123 5739
mp 169 5740 874
mp 5659 5741 874
mp 5653 5742 874
mp 5335 5674 5743
= 825 164
imp 5745 80
all 5746
imp 5747 80
* 6 228
+ 5749 123
= 5750 906
+ 55 17
= 5752 906
imp 5753 5670
imp 5751 5754
imp 5748 5755
= 1151 249
imp 5757 80
all 5758
imp 5759 80
+ 5695 228
= 5761 952
+ 3081 108
= 5763 952
imp 5764 200
imp 5762 5765
imp 5760 5766
all 5767
s 906
+ 5769 1
= 5770 226
imp 5771 80
all 5772
imp 5773 80
+ 3098 700
= 5775 1702
imp 5776 5712
imp 5774 5777
all 5778
all 5779
spec 5724 108 5736
spec 5780 5 5781
spec 5768 123 5782
spec 5756 17 5783
mp 5650 5784 874
mp 5653 5785 874
mp 5659 5786 874
mp 5666 5744 5787
mp 5643 874 5788
+ 5651 5
= 5652 5790
= 1129 42
imp 5792 5643
= 1191 13
imp 5794 2767
all 5795
spec 46 108 874
spec 5796 5 5797
spec 5793 5651 5798
= 5750 1
= 906 1
= 5680 5752
refl 123
law 5803
subst 1444 123 17 5788 5804
refl 5658
law 5806
subst 5802 17 123 5805 5807
= 1 5680
subst 5809 5658 700 874 5807
subst 5801 5658 5790 5808 5810
subst 5800 700 5790 5811 874
mp 5791 5799 5812
mp 271 5789 5813
intro 5814
intro 5815
mp 5659 874 874
intro 5817
intro 5818
mp 5661 874 5819
intro 5820
dne 5821
mp 5659 5816 5822
intro 5823
mp 169 874 874
intro 5825
intro 5826
mp 5661 874 5827
intro 5828
dne 5829
mp 169 5824 5830
intro 5831
+ 2577 17
= 5833 906
imp 5834 80
imp 1077 5835
imp 5836 80
subst 5837 228 189 874 874
mp 5662 5832 5838
intro 5839
mp 5653 874 874
intro 5841
intro 5842
mp 5655 874 5843
intro 5844
dne 5845
mp 5653 5840 5846
intro 5847
mp 5650 874 874
intro 5849
intro 5850
mp 5655 874 5851
intro 5852
dne 5853
mp 5650 5848 5854
intro 5855
= 825 5
imp 5857 80
all 5858
imp 5859 80
+ 4517 123
= 5861 906
imp 5862 80
imp 5860 5863
imp 5864 80
subst 5865 228 189 874 874
mp 5656 5856 5866
mp 5646 874 5867
intro 5868
gen 5869
mp 5623 5642 5870
intro 5871
dne 5872
intro 5873
intro 5874
gen 5875
gen 5876
gen 5877
gen 5878
gen 5879
gen 5880
mp 283 5620 5881
intro 5882
* 229 17
+ 5884 123
s 5885
+ 5886 1
= 5887 5885
imp 5888 80
all 5889
imp 5890 80
spec 177 235 874
* 229 5
+ 5893 108
+ 5894 1
= 5895 5885
imp 5896 80
all 5897
imp 5898 80
= 5887 5894
imp 5900 80
all 5901
imp 5902 80
* 1146 108
+ 5904 228
s 5905
+ 5906 1
* 1146 17
+ 5908 123
= 5907 5909
imp 5910 80
all 5911
imp 5912 80
+ 5909 1
= 5914 5
imp 5915 80
all 5916
imp 5917 80
= 5907 5
imp 5919 80
all 5920
imp 5921 80
imp 5918 5922
imp 5913 5923
* 5769 123
+ 5925 700
s 5926
+ 5927 1
= 5928 17
imp 5929 80
all 5930
imp 5931 80
= 5928 5
imp 5933 80
all 5934
imp 5935 80
imp 104 5936
imp 5932 5937
all 5938
s 235
spec 121 5940 874
spec 5939 238 5941
spec 5924 235 5942
+ 5884 229
+ 5944 1
= 5945 5894
imp 5946 80
all 5947
imp 5948 80
= 5887 5944
imp 5950 80
all 5951
imp 5952 80
+ 5904 1146
= 5907 5954
imp 5955 80
all 5956
imp 5957 80
+ 5954 1
= 5959 5
imp 5960 80
all 5961
imp 5962 80
imp 5963 5922
imp 5958 5964
spec 5939 3346 5941
spec 5965 238 5966
+ 5884 226
+ 5968 1
= 5969 5944
imp 5970 80
all 5971
imp 5972 80
= 5887 5968
imp 5974 80
all 5975
imp 5976 80
+ 5904 229
= 5907 5978
imp 5979 80
all 5980
imp 5981 80
+ 5978 1
= 5983 5
imp 5984 80
all 5985
imp 5986 80
imp 5987 5922
imp 5982 5988
+ 234 249
spec 5939 5990 5941
spec 5989 3346 5991
= 5940 5990
= 5886 1
imp 5994 5922
spec 106 5940 874
spec 5995 5990 5996
= 1 5968
addS 234 108
law 5999
refl 5990
law 6001
subst 5998 5990 5940 6000 6002
mp 5993 5997 6003
mp 5977 5992 6004
+ 5884 1
= 6006 5884
imp 6007 80
all 6008
imp 6009 80
+ 5904 1
= 6011 5904
imp 6012 80
all 6013
imp 6014 80
+ 5904 5
= 5983 6016
imp 6017 80
all 6018
imp 6019 80
imp 5860 6020
imp 6015 6021
+ 5925 1
= 6023 5925
imp 6024 80
all 6025
imp 6026 80
+ 5925 17
+ 6028 1
+ 5925 5
= 6029 6030
imp 6031 80
all 6032
imp 6033 80
imp 104 6034
imp 6027 6035
all 6036
s 952
* 6038 228
+ 6039 1
= 6040 108
imp 6041 80
all 6042
imp 6043 80
+ 6039 17
+ 6045 1
= 6046 131
imp 6047 80
all 6048
imp 6049 80
imp 104 6050
imp 6044 6051
all 6052
all 6053
spec 140 234 874
spec 6054 234 6055
spec 6037 249 6056
spec 6022 226 6057
spec 88 234 874
mp 6010 6058 6059
mp 233 6060 874
mp 5973 6005 6061
mp 5953 5967 6062
+ 5893 1
= 6064 5894
imp 6065 80
all 6066
imp 6067 80
= 5945 5893
imp 6069 80
all 6070
imp 6071 80
= 5959 5908
imp 6073 80
all 6074
imp 6075 80
+ 5908 1
= 6077 5
imp 6078 80
all 6079
imp 6080 80
imp 6081 5963
imp 6076 6082
+ 5925 5769
+ 6084 1
= 6085 17
imp 6086 80
all 6087
imp 6088 80
= 6085 5
imp 6090 80
all 6091
imp 6092 80
imp 104 6093
imp 6089 6094
all 6095
spec 121 3346 874
spec 6096 237 6097
spec 6083 238 6098
* 229 164
+ 6100 1
= 6101 5893
imp 6102 80
all 6103
imp 6104 80
= 5945 6100
imp 6106 80
all 6107
imp 6108 80
* 1146 249
= 5959 6110
imp 6111 80
all 6112
imp 6113 80
+ 6110 1
= 6115 5
imp 6116 80
all 6117
imp 6118 80
imp 6119 5963
imp 6114 6120
spec 6096 3342 6097
spec 6121 237 6122
= 3346 3342
= 5944 1
imp 6125 5963
spec 106 3346 874
spec 6126 3342 6127
= 1 6100
mulS 226 5
law 6130
refl 3342
law 6132
subst 6129 3342 3346 6131 6133
mp 6124 6128 6134
mp 6109 6123 6135
= 825 229
imp 6137 80
all 6138
imp 6139 80
= 1151 1146
imp 6141 80
all 6142
imp 6143 80
* 1146 5
= 6115 6145
imp 6146 80
all 6147
imp 6148 80
imp 1077 6149
imp 6144 6150
= 5770 5769
imp 6152 80
all 6153
imp 6154 80
* 5769 17
+ 6156 1
* 5769 5
= 6157 6158
imp 6159 80
all 6160
imp 6161 80
imp 104 6162
imp 6155 6163
all 6164
+ 6038 1
= 6166 108
imp 6167 80
all 6168
imp 6169 80
* 6038 17
+ 6171 1
= 6172 144
imp 6173 80
all 6174
imp 6175 80
imp 104 6176
imp 6170 6177
all 6178
all 6179
spec 153 226 874
spec 6180 226 6181
spec 6165 6 6182
spec 6151 1 6183
spec 88 226 874
mp 6140 6184 6185
mp 182 6186 874
mp 6105 6136 6187
mp 6072 6099 6188
= 238 238
spec 6066 17 874
refl 238
law 6192
mp 6190 6191 6193
intro 6194
mp 6068 6189 6195
mp 5949 6063 6196
mp 5903 5943 6197
= 238 235
= 5894 1
imp 6200 5918
spec 106 238 874
spec 6201 235 6202
= 1 5885
refl 235
law 6205
subst 6204 235 228 874 6206
subst 6200 228 235 6207 874
mp 6199 6203 6208
mp 5899 6198 6209
mp 5891 5892 6210
intro 6211
imp 200 80
spec 224 1 874
spec 223 5 6214
mp 6213 6215 874
mp 182 6212 6216
intro 6217
dne 6218
intro 6219
intro 6220
intro 6221
gen 6222
gen 6223
gen 6224
gen 6225
gen 6226
gen 6227
mp 248 5883 6228
intro 6229
imp 792 80
spec 206 1 874
spec 205 5 6232
mp 200 6233 5114
spec 5305 1 5306
subst 792 1 5 874 1908
mp 100 6235 6236
mp 104 874 6237
intro 6238
mp 6231 6234 6239
intro 6240
gen 6241
gen 6242
mp 225 6230 6243
intro 6244
spec 194 1 874
mp 188 6246 3005
intro 6247
gen 6248
mp 218 6245 6249
intro 6250
spec 1090 1 1091
spec 3963 5 6252
imp 273 1077
imp 117 6254
spec 206 5 874
spec 6255 1 6256
mp 104 6257 874
mp 183 6258 874
mp 182 6253 6259
mp 200 6260 874
mp 3988 3989 6261
intro 6262
dne 6263
intro 6264
intro 6265
gen 6266
gen 6267
mp 211 6251 6268
intro 6269
mp 188 6246 874
spec 1314 1 874
= 1307 1
subst 308 17 131 1136 3048
= 1307 124
+ 51 3541
+ 108 189
+ 123 6
= 1 6278
= 6278 1
+ 108 212
+ 51 5
+ 123 6282
= 6283 1
+ 51 109
+ 51 1106
= 6286 212
spec 1130 1 1131
refl 6285
law 6289
subst 6287 109 3541 6288 6290
+ 123 212
+ 51 124
= 6292 6293
spec 1235 51 1236
spec 6294 1 6295
subst 6284 6285 6276 6291 6296
= 6278 124
= 6 1
+ 1 51
spec 15 1 874
spec 14 51 6301
+ 5 51
= 1 6303
= 6303 1
+ 1 0
s 6306
s 4357
= 6308 189
add0 1
law 6310
refl 6307
law 6312
subst 6309 6306 1 6311 6313
addS 1 0
law 6315
subst 6305 6307 189 6314 6316
refl 6300
law 6318
subst 6304 6300 189 6317 6319
subst 6299 6300 212 6302 6320
refl 6277
law 6322
subst 6298 189 212 6321 6323
subst 6280 6281 6276 6297 6324
subst 6279 6277 6276 6325 6323
+ 51 108
+ 6327 1
+ 51 123
+ 6329 5
= 6330 1
+ 6329 1
= 6332 6293
+ 6282 1
+ 51 8
= 6334 6335
all 6336
spec 23 51 874
spec 6337 108 6338
spec 6333 1 6339
subst 6331 6285 6276 6291 6340
= 1307 13
= 226 1
+ 108 51
spec 1130 51 1131
+ 123 51
= 1 6346
= 6346 1
s 2384
s 4392
= 6350 189
refl 6349
law 6352
subst 6351 2384 108 2386 6353
addS 108 0
law 6355
subst 6348 6349 249 6354 6356
refl 6344
law 6358
subst 6347 6344 249 6357 6359
subst 6343 6344 6327 6345 6360
refl 250
law 6362
subst 6342 249 6327 6361 6363
subst 6273 6328 6276 6341 6364
subst 6273 6276 6277 6326 6365
subst 6275 189 5 3076 6366
subst 6273 131 17 6274 6367
mp 361 6272 6368
intro 6369
mp 1316 874 6370
intro 6371
gen 6372
mp 192 6271 6373
intro 6374
dne 6375
mp 364 874 6376
intro 6377
= 108 109
subst 6379 0 1 3003 4246
subst 1128 25 5 874 6380
mp 37 874 6381
intro 6382
dne 6383
mp 364 874 6384
intro 6385
mp 188 6378 6386
intro 6387
dne 6388
mp 364 874 6389
intro 6390
gen 6391
mp 103 874 6392
intro 6393
dne 6394
intro 6395
intro 6396
gen 6397
gen 6398
mp 207 6270 6399
intro 6400
imp 182 80
= 8 164
imp 6403 80
all 6404
imp 6405 80
imp 6402 6406
all 6407
imp 202 6408
all 6409
imp 93 80
imp 6411 388
all 6412
ind 202
mp 93 874 2935
intro 6415
dne 6416
intro 6417
gen 6418
mp 6413 6414 6419
= 25 249
imp 6421 80
all 6422
imp 6423 80
= 8 226
imp 6425 80
all 6426
imp 6427 80
spec 171 1 874
spec 170 17 6429
imp 3908 80
imp 6431 5687
spec 6432 1 874
imp 3908 5650
spec 171 17 874
spec 6434 1 6435
mp 117 6436 874
subst 1087 189 5 3076 6437
mp 364 874 6438
intro 6439
mp 4022 6433 6440
mp 3879 6430 6441
subst 6428 189 5 3076 6442
mp 6424 874 6443
intro 6444
gen 6445
mp 192 6271 6446
intro 6447
dne 6448
mp 6406 874 6449
intro 6450
= 8 249
imp 6452 80
all 6453
imp 6454 80
spec 93 6 874
subst 6455 0 1 3003 6456
mp 6406 874 6457
intro 6458
mp 188 6451 6459
intro 6460
dne 6461
intro 6462
gen 6463
intro 6464
gen 6465
mp 6410 6420 6466
mp 203 6401 6467
intro 6468
= 189 0
imp 6470 80
= 6 189
imp 6472 80
all 6473
imp 6474 80
imp 6471 6475
imp 194 6476
all 6477
imp 2982 80
= 0 189
imp 6480 80
all 6481
imp 6482 80
imp 6479 6483
ind 194
mp 2982 874 2221
intro 6486
dne 6487
intro 6488
mp 6484 6485 6489
= 189 189
spec 6473 1 874
refl 189
law 6493
mp 6491 6492 6494
intro 6495
intro 6496
intro 6497
gen 6498
mp 6478 6490 6499
mp 195 6469 6500
intro 6501
mp 182 6253 874
spec 106 1 874
spec 105 5 6504
mp 792 6505 2354
mp 200 6503 6506
mp 3988 3989 6507
intro 6508
intro 6509
gen 6510
gen 6511
mp 186 6502 6512
intro 6513
nz 1
law 6515
+ 5 189
= 6517 4357
+ 1 6
= 6519 6306
= 6 0
imp 6520 6521
+ 1 164
= 6523 13
= 164 5
imp 6524 6525
all 6526
spec 46 189 874
spec 6527 0 6528
spec 6522 5 6529
+ 17 6
= 6531 1
+ 164 5
= 6533 1
subst 6534 5 4357 4363 874
+ 51 13
= 1 6533
+ 51 17
+ 6538 5
= 6539 1
+ 51 18
= 6541 212
refl 6335
law 6543
subst 6542 8 13 4869 6544
+ 6538 1
+ 51 25
= 6546 6547
spec 6337 5 6338
spec 6548 1 6549
subst 6540 6335 6536 6545 6550
= 6533 13
spec 2586 51 2587
+ 17 51
= 1 6554
= 6554 1
s 2373
= 6557 189
refl 6308
law 6559
subst 6558 4357 5 4360 6560
addS 5 0
law 6562
subst 6556 6308 6 6561 6563
refl 6303
law 6565
subst 6555 6303 6 6564 6566
subst 3285 6303 6282 6553 6567
refl 7
law 6569
subst 6552 6 6282 6568 6570
subst 6534 6334 6536 6551 6571
subst 6537 7 6536 6572 6570
+ 5 212
+ 17 6282
= 6575 1
+ 17 212
= 6577 6547
+ 5 109
= 1204 6579
all 6580
spec 34 5 874
spec 6581 51 6582
spec 6578 1 6583
subst 6576 6335 6536 6545 6584
= 6531 25
refl 6517
law 6587
subst 6586 189 212 6321 6588
subst 6532 6574 6536 6585 6589
subst 6532 6536 7 6573 6590
subst 6532 7 4357 6535 6591
mp 6518 6530 6592
mp 6470 6516 6593
mp 80 874 6594
intro 6595
gen 6596
mp 175 874 6597
intro 6598
dne 6599
intro 6600
gen 6601
mp 178 6514 6602
intro 6603
spec 5676 1 874
= 1301 189
subst 343 5 25 4221 2353
+ 51 42
= 1 811
= 811 1
+ 42 51
+ 510 51
= 6612 1
+ 1 6538
= 6574 6335
spec 34 1 874
spec 33 51 6616
spec 6615 17 6617
+ 1 6554
+ 5 6344
= 6620 8
spec 3542 51 3543
refl 6619
law 6623
subst 6621 6554 6538 6622 6624
= 3990 6579
spec 23 1 874
spec 22 17 6627
spec 6626 51 6628
subst 6613 6619 6614 6625 6629
subst 6613 6614 6608 6618 6630
s 42
= 1 6612
+ 42 0
s 6634
+ 510 0
s 6636
= 6637 189
add0 42
law 6639
refl 6635
law 6641
subst 6638 6634 42 6640 6642
addS 42 0
law 6644
subst 6613 6635 6632 6643 6645
refl 6611
law 6647
subst 6633 6611 6632 6646 6648
= 811 189
refl 1368
law 6651
subst 6650 25 42 3544 6652
subst 6610 6632 6611 6649 6653
subst 6610 6611 6608 6631 6654
subst 6609 1368 6608 6655 6652
+ 6327 5
= 6657 1
+ 51 131
= 6659 212
refl 6547
law 6661
subst 6660 25 42 3544 6662
= 6328 6285
spec 6337 17 6338
spec 6664 1 6665
subst 6658 6547 6608 6663 6666
= 1301 13
= 249 1
= 1 6344
= 6344 1
= 6349 189
refl 6557
law 6673
subst 6672 2373 17 2375 6674
addS 17 0
law 6676
subst 6671 6557 164 6675 6677
refl 6554
law 6679
subst 6670 6554 164 6678 6680
subst 6669 6554 6538 6622 6681
refl 165
law 6683
subst 6668 164 6538 6682 6684
subst 1373 6546 6608 6667 6685
subst 1373 6608 1368 6656 6686
subst 6606 25 5 6607 6687
mp 166 6605 6688
intro 6689
mp 5678 874 6690
intro 6691
gen 6692
mp 103 874 6693
intro 6694
dne 6695
intro 6696
gen 6697
gen 6698
mp 172 6604 6699
intro 6700
spec 126 1 874
+ 109 5
= 6703 18
= 4550 109
= 1106 108
imp 6705 6706
= 4127 8
= 767 5
imp 6708 6709
all 6710
spec 40 109 874
spec 6711 17 6712
spec 6707 5 6713
+ 1106 17
= 6715 1
+ 1 510
+ 129 5
= 1 6718
= 6718 1
+ 425 5
= 6721 1
+ 5 3541
spec 6581 1 6582
spec 32 108 6724
+ 17 1106
= 6726 25
refl 6579
law 6728
subst 6727 109 3541 6288 6729
spec 1203 1 1208
subst 6722 6579 6723 6730 6731
subst 6722 6723 6717 6725 6732
= 6718 13
refl 155
law 6735
subst 6734 131 510 1132 6736
subst 6720 3990 6717 6733 6737
subst 6719 155 6717 6738 6736
+ 3541 5
+ 1228 17
= 6741 1
+ 1 131
+ 5 129
= 6744 8
refl 6743
law 6746
subst 6745 131 510 1132 6747
+ 1228 1
= 6749 4533
spec 22 108 6627
spec 6750 5 6751
subst 6742 6743 6717 6748 6752
= 6715 42
refl 6703
law 6755
subst 6754 109 3541 6288 6756
subst 6716 6740 6717 6753 6757
subst 6716 6717 155 6739 6758
subst 6716 155 18 874 6759
mp 6704 6714 6760
mp 110 6702 6761
intro 6762
mp 128 874 6763
intro 6764
gen 6765
mp 158 874 6766
intro 6767
dne 6768
intro 6769
gen 6770
gen 6771
gen 6772
mp 163 6701 6773
intro 6774
* 228 108
+ 6776 1
= 6777 142
imp 6778 80
all 6779
imp 6780 80
* 700 123
+ 6782 1
= 6783 6776
imp 6784 80
all 6785
imp 6786 80
* 5 108
+ 6788 453
+ 6776 6789
= 6790 142
spec 6785 6789 874
* 17 123
+ 6793 61
+ 6782 6794
= 6795 2577
subst 1270 1180 123 874 1266
subst 1444 123 1180 6797 5804
* 1181 5
+ 6793 6799
+ 6782 6800
* 1181 1
= 6801 6802
= 1 1106
refl 109
law 6805
subst 6804 109 17 874 6806
subst 308 17 109 6807 3048
= 6801 1
* 108 228
+ 6788 6810
+ 4517 6811
+ 61 6812
* 1180 109
* 1181 1106
= 1 6815
= 6815 1
* 1269 3541
* 1832 1228
= 6819 1
+ 61 6788
+ 4517 6810
+ 6821 6822
* 5 17
+ 6824 6793
* 123 700
+ 4523 6826
+ 6825 6827
= 6828 1
+ 6788 6822
+ 61 6830
+ 6793 6827
+ 6824 6832
+ 6824 1
= 6833 6834
+ 6793 4528
+ 6793 1
+ 4523 6837
= 6836 6838
+ 6810 8
+ 6810 1
+ 5 6841
= 6840 6842
all 6843
spec 34 6788 874
spec 6844 4517 6845
spec 6839 6810 6846
refl 6831
law 6848
subst 6835 6830 6812 6847 6849
+ 6825 1
+ 6824 6837
= 6851 6852
* 17 108
+ 6854 5
+ 6855 1
+ 6854 8
= 6856 6857
all 6858
spec 23 61 874
spec 6859 6788 6860
spec 6853 6822 6861
subst 6829 6831 6813 6850 6862
* 5 3541
* 228 3541
+ 6864 6865
* 17 1228
* 700 1228
+ 6867 6868
= 6869 1
+ 6821 6865
+ 6825 6868
= 6872 6851
= 6868 1
+ 429 6776
+ 701 6782
= 6876 1
+ 4517 6776
+ 4523 6782
= 6879 4528
spec 4560 108 4561
refl 6878
law 6882
subst 6880 6776 6810 6881 6883
+ 1 6782
= 6876 6885
refl 6875
law 6887
subst 6886 429 4517 4562 6888
subst 6877 6878 6822 6884 6889
* 700 8
+ 701 703
= 6891 6892
spec 5165 1 5166
spec 6893 108 6894
subst 6874 6875 6822 6890 6895
refl 6871
law 6897
subst 6873 6865 6822 6896 6898
+ 1 6868
= 6869 6900
= 6867 1
+ 56 6788
+ 66 6793
+ 1 6793
= 6904 6905
= 67 2573
spec 63 5 874
spec 6907 1 6908
refl 6903
law 6910
subst 6906 56 61 6909 6911
* 108 8
+ 144 295
= 6913 6914
all 6915
spec 71 5 874
spec 6916 1 6917
spec 69 108 6918
subst 6902 6903 6821 6912 6919
refl 6866
law 6921
subst 6901 6864 6821 6920 6922
subst 6870 6871 6823 6899 6923
* 1832 1
+ 67 703
= 6925 6926
* 131 1
+ 295 56
= 6928 6929
all 6930
spec 77 5 874
spec 6931 228 6932
spec 6927 3541 6933
subst 6820 6866 6823 6924 6934
subst 6820 6823 6813 6863 6935
* 1269 109
* 1832 1106
= 6938 6925
refl 6937
law 6940
subst 6939 109 3541 6288 6941
* 1 1106
= 6815 6943
refl 6814
law 6945
subst 6944 1180 1269 1274 6946
subst 6817 6937 6818 6942 6947
subst 6817 6818 6813 6936 6948
subst 6816 6814 6813 6949 6946
+ 4517 6788
+ 61 6951
+ 6810 6952
+ 4523 6793
+ 6824 6954
+ 6826 6955
= 6956 1
+ 6810 6951
+ 61 6958
+ 6826 6954
+ 6824 6960
= 6961 6834
= 6960 1
+ 6810 6788
+ 4517 6964
+ 6826 6793
+ 4523 6966
= 6967 4528
+ 6826 1
+ 1 6826
= 6969 6970
spec 15 6810 874
spec 6971 6788 6972
refl 6965
law 6974
subst 6968 6964 6811 6973 6975
+ 6826 4528
+ 4523 6969
= 6977 6978
* 228 906
+ 6980 8
+ 6980 1
+ 5 6982
= 6981 6983
all 6984
spec 34 6810 874
spec 6985 4517 6986
spec 6979 6788 6987
subst 6963 6965 6812 6976 6988
refl 6959
law 6990
subst 6962 6958 6812 6989 6991
+ 6826 6834
+ 6824 6969
= 6993 6994
spec 6985 61 6986
spec 6995 6951 6996
subst 6957 6959 6813 6992 6997
* 1180 1
+ 6788 6999
+ 6810 7000
+ 6826 6800
= 7002 6969
= 6800 1
+ 61 4517
+ 6788 7005
+ 6824 4523
+ 6793 7007
= 7008 1
+ 6788 4517
+ 61 7010
+ 6793 4523
+ 6824 7012
= 7013 6834
= 6837 6905
spec 15 6788 874
spec 7015 4517 7016
refl 7011
law 7018
subst 7014 7010 6951 7017 7019
+ 6793 6834
= 7021 6852
spec 6844 61 6845
spec 7022 4517 7023
subst 7009 7011 6952 7020 7024
= 6800 6837
= 6799 1
* 1269 1
* 1832 5
= 7029 1
+ 56 429
+ 66 701
= 7032 1
+ 61 429
+ 6824 701
= 7035 6834
refl 7034
law 7037
subst 7036 429 4517 4562 7038
= 7032 5134
refl 7031
law 7041
subst 7040 56 61 6909 7042
subst 7033 7034 7005 7039 7043
spec 6927 1 6933
subst 7030 7031 7005 7044 7045
= 6799 61
refl 6999
law 7048
subst 7047 1180 1269 1274 7049
subst 7027 7028 7005 7046 7050
refl 7000
law 7052
subst 7026 6999 7005 7051 7053
subst 7004 7006 6952 7025 7054
refl 7001
law 7056
subst 7003 7000 6952 7055 7057
+ 1 6800
= 6801 7059
+ 6776 7000
refl 7061
law 7062
subst 7060 6776 6810 6881 7063
subst 6809 7001 6953 7058 7064
subst 6809 6953 6813 6998 7065
subst 6809 6813 6814 6950 7066
subst 6803 109 17 6808 7067
subst 6796 1180 123 6798 7068
mp 6791 6792 7069
intro 7070
mp 6787 874 7071
intro 7072
gen 7073
mp 112 874 7074
intro 7075
dne 7076
mp 6781 874 7077
intro 7078
gen 7079
mp 127 874 7080
intro 7081
dne 7082
intro 7083
intro 7084
gen 7085
gen 7086
gen 7087
gen 7088
mp 154 6775 7089
intro 7090
+ 228 108
+ 7092 1
= 7093 129
imp 7094 80
all 7095
imp 7096 80
+ 700 123
+ 7098 1
= 7099 7092
imp 7100 80
all 7101
imp 7102 80
+ 7092 8
= 7104 129
spec 7101 8 874
+ 7098 18
= 7107 3541
= 7107 4139
= 7107 1
+ 5 845
+ 1 7111
+ 1180 109
+ 1181 1106
= 1 7114
= 7114 1
+ 1269 3541
+ 1832 1228
= 7118 1
+ 1 845
+ 5 7120
spec 32 845 6724
+ 228 3541
+ 5 7123
+ 700 1228
+ 17 7125
= 7126 25
= 7125 1
+ 1 7092
+ 5 7098
= 7130 8
spec 1272 108 1273
refl 7129
law 7133
subst 7131 7092 845 7132 7134
+ 906 8
+ 5 1158
= 7136 7137
all 7138
spec 34 228 874
spec 7139 1 7140
spec 3498 108 7141
subst 7128 7129 7120 7135 7142
refl 7124
law 7144
subst 7127 7123 7120 7143 7145
+ 1832 1
+ 17 1069
= 7147 7148
spec 1206 228 1207
spec 7149 3541 7150
subst 7119 7124 7121 7146 7151
subst 7119 7121 7112 7122 7152
+ 1269 109
+ 1832 1106
= 7155 7147
refl 7154
law 7157
subst 7156 109 3541 6288 7158
+ 1 1106
= 7114 7160
refl 7113
law 7162
subst 7161 1180 1269 1274 7163
subst 7116 7154 7117 7159 7164
subst 7116 7117 7112 7153 7165
subst 7115 7113 7112 7166 7163
+ 845 13
+ 917 3961
= 7169 1
+ 1 1269
+ 108 7171
+ 5 1832
+ 123 7173
= 7174 1
+ 108 1269
+ 1 7176
+ 123 1832
+ 5 7178
= 7179 8
spec 1231 228 1237
refl 7177
law 7182
subst 7180 7176 7111 7181 7183
spec 1235 1 1236
spec 4534 1269 7185
subst 7175 7177 7112 7184 7186
+ 228 13
+ 108 7188
+ 700 3961
+ 123 7190
= 7191 124
= 7190 1
+ 1 1180
+ 5 1181
= 7195 8
refl 7194
law 7197
subst 7196 1180 1269 1274 7198
spec 3498 5 7141
subst 7193 7194 7171 7199 7200
refl 7189
law 7202
subst 7192 7188 7171 7201 7203
+ 917 1
+ 123 1069
= 7205 7206
spec 1251 228 1252
spec 7207 13 7208
subst 7170 7189 7172 7204 7209
subst 7170 7172 7112 7187 7210
+ 845 8
+ 917 18
= 7213 7205
refl 7212
law 7215
subst 7214 8 13 4869 7216
+ 1 18
= 7107 7218
refl 7104
law 7220
subst 7219 7092 845 7132 7221
subst 7110 7212 7168 7217 7222
subst 7110 7168 7112 7211 7223
subst 7110 7112 7113 7167 7224
subst 7109 109 17 6808 7225
subst 7108 1180 123 6798 7226
mp 7105 7106 7227
intro 7228
mp 7103 874 7229
intro 7230
gen 7231
mp 112 874 7232
intro 7233
dne 7234
mp 7097 874 7235
intro 7236
gen 7237
mp 127 874 7238
intro 7239
dne 7240
intro 7241
intro 7242
gen 7243
gen 7244
gen 7245
gen 7246
mp 141 7091 7247
intro 7248
= 4532 17
spec 5333 8 874
+ 228 18
= 7252 1
= 7252 13
refl 1106
law 7255
subst 768 1106 108 874 7256
refl 108
law 7258
subst 1416 108 1106 7257 7259
+ 1 1228
+ 767 5
= 1 7262
= 7262 1
+ 1812 5
= 7265 1
+ 5 1129
spec 32 123 6724
+ 17 1180
= 7269 25
spec 1214 1 1215
refl 4533
law 7272
subst 7270 124 1129 7271 7273
+ 17 1064
= 4010 7275
spec 1206 123 1207
spec 7276 1 7277
subst 7266 4533 7267 7274 7278
subst 7266 7267 7261 7268 7279
= 7262 13
refl 4550
law 7282
subst 7281 1106 1228 1242 7283
subst 7264 6749 7261 7280 7284
subst 7263 4550 7261 7285 7283
+ 123 13
+ 228 3961
= 7288 1
+ 5 767
= 7290 8
refl 7160
law 7292
subst 7291 1106 1228 1242 7293
spec 3499 1 3500
spec 1234 5 7295
subst 7289 7160 7261 7294 7296
= 7252 1064
refl 4532
law 7299
subst 7298 8 13 4869 7300
subst 7253 7287 7261 7297 7301
subst 7253 7261 4550 7286 7302
subst 7254 1106 108 7260 7303
subst 7253 109 17 6808 7304
mp 7250 7251 7305
intro 7306
mp 5335 874 7307
intro 7308
gen 7309
mp 112 874 7310
intro 7311
dne 7312
mp 4052 874 7313
intro 7314
gen 7315
mp 112 874 7316
intro 7317
dne 7318
intro 7319
intro 7320
gen 7321
gen 7322
gen 7323
mp 122 7249 7324
intro 7325
= 4357 1
spec 102 0 874
= 2373 1
subst 7329 5 1 874 4360
mp 7327 7328 7330
intro 7331
intro 7332
gen 7333
gen 7334
mp 107 7326 7335
intro 7336
= 6300 189
spec 96 51 874
= 1 6
subst 7340 189 212 6321 6494
subst 6305 212 189 7341 6302
mp 7338 7339 7342
intro 7343
gen 7344
mp 99 7337 7345
intro 7346
spec 91 1 874
mp 3 7348 2678
intro 7349
gen 7350
mp 94 7347 7351
intro 7352
= 6306 1
spec 86 0 874
mp 7354 7355 6311
intro 7356
gen 7357
mp 89 7353 7358
intro 7359
* 1 0
= 7361 0
spec 81 0 874
mul0 1
law 7364
mp 7362 7363 7365
intro 7366
gen 7367
mp 84 7360 7368
intro 7369
* 483 5
= 7371 1
* 1 18
* 5 483
= 7374 1
+ 2573 61
+ 6788 6824
= 7377 1
+ 67 61
+ 144 6824
= 7380 2458
spec 63 1 874
spec 62 5 7382
refl 7379
law 7384
subst 7381 61 56 7383 7385
+ 1 6824
= 7377 7387
spec 62 17 7382
refl 7376
law 7390
subst 7388 2573 67 7389 7391
subst 7378 7379 74 7386 7392
* 5 109
+ 6788 56
= 7394 7395
spec 71 1 874
spec 70 17 7397
spec 7396 5 7398
subst 7375 7376 74 7393 7399
* 483 1
* 1 483
= 7401 7402
spec 63 18 874
spec 7403 1 7404
subst 7372 7373 74 7400 7405
gen 7406
gen 7407
gen 7408
mp 78 7370 7409
intro 7410
* 17 6517
* 17 189
+ 66 7413
= 7412 7414
imp 69 7415
all 7416
* 5 6306
+ 56 2443
= 7418 7419
ind 69
* 17 4357
= 7422 1
= 66 1
+ 56 0
+ 66 0
= 7426 332
= 1 2435
refl 2443
law 7429
subst 7428 2443 0 5436 7430
refl 7425
law 7432
subst 7427 0 2443 7431 7433
= 1 7426
add0 56
law 7436
subst 7435 7425 56 7437 7433
subst 7424 7425 7419 7434 7438
= 7422 67
refl 7418
law 7441
subst 7440 6306 1 6311 7442
subst 7423 56 7419 7439 7443
mp 7420 7421 7444
* 108 6531
= 7446 1
* 17 9
s 18
* 108 7449
= 7450 1
+ 65 17
* 108 18
+ 7453 108
= 7454 1
+ 68 17
+ 585 144
+ 7457 108
= 7458 1
+ 67 17
+ 66 7460
+ 144 108
+ 585 7462
= 7463 586
* 108 6
= 1 7465
mulS 17 1
law 7467
refl 7413
law 7469
subst 7466 7413 7460 7468 7470
refl 7461
law 7472
subst 7464 7460 7413 7471 7473
+ 7457 1
+ 585 2458
= 7475 7476
+ 2732 1
+ 255 8
= 7478 7479
all 7480
spec 23 66 874
spec 7481 67 7482
spec 7477 17 7483
subst 7459 7461 7414 7474 7484
= 7454 3541
refl 7452
law 7487
subst 7486 65 68 874 7488
subst 7455 7456 7414 7485 7489
mulS 17 8
law 7491
subst 7451 7452 7414 7490 7492
= 7446 295
addS 5 1
law 7495
refl 7412
law 7497
subst 7494 6517 9 7496 7498
subst 7447 7448 7414 7493 7499
intro 7500
gen 7501
mp 7417 7445 7502
gen 7503
gen 7504
mp 72 7411 7505
intro 7506
* 5 189
* 189 5
= 7508 7509
imp 62 7510
all 7511
= 7361 48
ind 62
= 2443 1
= 1 648
refl 48
law 7517
subst 7516 48 0 2377 7518
subst 7515 0 48 7519 7365
mp 7513 7514 7520
* 17 6
= 7522 1
+ 56 5
+ 66 17
= 7525 1
+ 61 5
* 6 17
= 1 7528
spec 59 1 874
spec 58 5 7530
refl 7509
law 7532
subst 7529 7509 7527 7531 7533
= 7525 42
refl 7524
law 7536
subst 7535 56 61 874 7537
subst 7526 7527 7509 7534 7538
mulS 5 1
law 7540
subst 7523 7524 7509 7539 7541
intro 7542
gen 7543
mp 7512 7521 7544
gen 7545
mp 64 7507 7546
intro 7547
* 6 189
+ 7508 189
= 7549 7550
imp 58 7551
all 7552
+ 7361 0
= 3216 7554
ind 58
= 3220 1
+ 2443 0
= 1 7558
add0 7361
law 7560
refl 7554
law 7562
subst 7559 7554 7361 7561 7563
= 1 2443
refl 7361
law 7566
subst 7565 7361 0 7365 7567
subst 2212 7361 7554 7564 7568
subst 7557 0 7554 7569 3224
mp 7555 7556 7570
* 164 6
= 7572 1
+ 5695 164
= 7574 1
+ 57 6
+ 66 5
+ 7577 164
= 7578 1
+ 57 5
s 7580
+ 7577 17
s 7582
= 7583 1
+ 7524 1
s 7585
+ 7525 5
s 7587
= 7588 1
+ 7524 189
+ 7525 6
= 7591 6519
= 1 7522
refl 7508
law 7594
subst 7593 7508 7524 7541 7595
refl 7590
law 7597
subst 7592 7524 7508 7596 7598
= 1 7591
addS 7524 1
law 7601
subst 7600 7590 7586 7602 7598
subst 7589 7590 7550 7599 7603
= 7583 189
+ 7577 1
+ 332 5
= 7606 7607
+ 2669 1
+ 586 5
= 7609 7610
all 7611
spec 29 56 874
spec 7612 1 7613
spec 7608 5 7614
refl 7581
law 7616
subst 7605 7580 7585 7615 7617
subst 7584 7586 7550 7604 7618
addS 57 5
law 7620
subst 7579 7581 7550 7619 7621
= 7574 6523
subst 7623 55 57 874 3361
subst 7575 7576 7550 7622 7624
mulS 6 1
law 7626
subst 7573 3359 7550 7625 7627
intro 7628
gen 7629
mp 7553 7571 7630
gen 7631
mp 60 7548 7632
intro 7633
= 5301 1
+ 7361 1
+ 2443 5
= 7637 1
= 7637 13
refl 7636
law 7640
subst 7639 7361 0 7365 7641
subst 7638 2 1 2678 7642
mulS 1 0
law 7644
subst 7635 7636 1 7643 7645
gen 7646
mp 54 7634 7647
intro 7648
* 0 189
= 7650 0
imp 49 7651
all 7652
* 0 0
= 7654 0
ind 49
mul0 0
law 7657
mp 7655 7656 7658
* 0 6
= 7660 1
+ 48 0
+ 648 0
= 7663 1
add0 48
law 7665
subst 7664 48 0 874 7666
mulS 0 1
law 7668
subst 7661 7662 0 7667 7669
intro 7670
gen 7671
mp 7653 7659 7672
mp 50 7649 7673
intro 7674
= 109 25
imp 7676 2268
= 124 8
imp 7678 2747
all 7679
spec 40 17 874
spec 7680 5 7681
spec 7677 1 7682
= 510 1
spec 14 5 6301
subst 7684 13 8 7685 874
subst 4228 42 8 7686 3544
mp 36 7683 7687
intro 7688
gen 7689
gen 7690
gen 7691
mp 47 7675 7692
intro 7693
+ 17 189
= 7695 6517
imp 7696 37
imp 38 7697
all 7698
= 4357 6306
imp 7700 100
ind 38
subst 7329 6306 1 6311 874
subst 272 4357 1 7703 4363
intro 7704
mp 7701 7702 7705
= 1368 9
inj 25 8
law 7708
+ 108 6
= 7710 1
subst 7711 6517 9 7496 874
= 1 7710
addS 17 1
law 7714
refl 7695
law 7716
subst 7713 7695 1368 7715 7717
subst 6610 7695 9 7712 7718
mp 7707 7709 7719
mp 36 874 7720
intro 7721
intro 7722
gen 7723
mp 7699 7706 7724
gen 7725
gen 7726
mp 41 7694 7727
intro 7728
+ 108 18
= 7730 1
+ 483 5
= 7732 1
+ 3961 1
+ 17 109
= 500 7735
spec 1206 17 1207
spec 7736 1 7737
= 7732 13
refl 19
law 7740
subst 7739 18 3961 3971 7741
subst 7733 7734 31 7738 7742
= 1 7732
+ 483 1
+ 108 25
= 7745 7746
spec 4552 5 4553
spec 7747 1 7748
subst 7744 19 20 7749 7741
subst 7731 19 31 7743 7750
gen 7751
gen 7752
gen 7753
mp 35 7729 7754
intro 7755
+ 17 13
+ 131 17
= 1 7758
spec 4552 1 4553
spec 1205 5 7760
refl 26
law 7762
subst 7759 26 7757 7761 7763
= 7730 109
refl 20
law 7766
subst 7765 8 13 4869 7767
subst 7731 7757 26 7764 7768
subst 7733 20 26 7769 7749
gen 7770
gen 7771
gen 7772
mp 30 7756 7773
intro 7774
+ 18 189
+ 17 6517
= 7776 7777
imp 21 7778
all 7779
+ 8 0
+ 5 6306
= 7781 7782
ind 21
+ 18 0
= 7785 1
= 18 25
= 1 4357
refl 6306
law 7789
subst 7788 6306 1 6311 7790
subst 7787 1 6306 7791 4365
add0 8
law 7793
subst 7786 8 7782 7792 7794
mp 7783 7784 7795
+ 483 6
= 7797 1
s 19
s 7732
= 7800 1
s 20
s 7730
= 7803 1
+ 17 9
+ 108 7449
= 7806 109
= 1 6531
subst 7808 6517 9 7496 6588
refl 7805
law 7810
subst 7807 9 6517 7809 7811
= 1 7806
addS 17 8
law 7814
subst 7813 7805 7802 7815 7811
subst 7804 7805 7777 7812 7816
= 7800 189
refl 7799
law 7819
subst 7818 19 20 874 7820
subst 7801 7802 7777 7817 7821
addS 18 1
law 7823
subst 7798 7799 7777 7822 7824
intro 7825
gen 7826
mp 7780 7796 7827
gen 7828
gen 7829
mp 24 7775 7830
intro 7831
+ 189 5
= 6517 7833
imp 14 7834
all 7835
= 6306 2
ind 14
= 1 4904
refl 2
law 7840
subst 7839 2 1 2678 7841
subst 7327 1 2 7842 6311
mp 7837 7838 7843
= 7449 1
s 13
+ 6 17
= 1 7847
spec 11 1 874
spec 10 5 7849
refl 7833
law 7851
subst 7848 7833 7846 7850 7852
= 7449 189
refl 9
law 7855
subst 7854 8 13 874 7856
subst 7845 7846 7833 7853 7857
subst 6532 9 7833 7858 7496
intro 7859
gen 7860
mp 7836 7844 7861
gen 7862
mp 16 7832 7863
intro 7864
+ 6 189
s 6517
= 7866 7867
imp 10 7868
all 7869
+ 189 0
= 7871 6307
ind 10
+ 6 0
= 7874 1
subst 6472 1 6306 7791 6494
add0 189
law 7877
subst 7875 189 6307 7876 7878
mp 7872 7873 7879
+ 164 6
= 7881 1
s 7
s 6533
= 7884 1
s 9
s 7449
= 7887 189
refl 7886
law 7889
subst 7888 9 6517 7809 7890
= 7884 189
refl 7883
law 7893
subst 7892 7 9 874 7894
subst 7885 7886 7867 7891 7895
addS 6 1
law 7897
subst 7882 7883 7867 7896 7898
intro 7899
gen 7900
mp 7870 7880 7901
gen 7902
mp 12 7865 7903
intro 7904
+ 0 189
= 7906 189
imp 3 7907
all 7908
+ 0 0
= 7910 0
ind 3
add0 0
law 7913
mp 7911 7912 7914
+ 0 6
= 7916 1
s 2
s 4904
= 7919 189
refl 7918
law 7921
subst 7920 2 1 874 7922
addS 0 1
law 7924
subst 7917 7918 189 7923 7925
intro 7926
gen 7927
mp 7909 7915 7928
mp 4 7905 7929"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 9
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 12
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 1
theorem result5 : part5.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part5.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 12 result4
    (link Peanis.Theory.pa target part4.rest 1 result5 bodyOk))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n1 = 0) → (n2 = n0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, ((((n1 * n3) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (n2 = n0)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n2 = 0) → (n3 = n1)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = n2) → False)) → False) → (((∀ n6 : Nat, ((((n2 * n6) + n3) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((n2 = 0) → (n4 = (n0 + n1))) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n2) → False)) → False) → (((∀ n6 : Nat, ((((n2 * n6) + n4) = (n0 + n1)) → False)) → False) → False)) → False)) → False)) → False) → (((((n2 = 0) → (n5 = (n0 + n3))) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n2) → False)) → False) → (((∀ n6 : Nat, ((((n2 * n6) + n5) = (n0 + n3)) → False)) → False) → False)) → False)) → False)) → False) → (n4 = n5)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((n1 = 0) → (n2 = n0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, ((((n1 * n4) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n1 = 0) → (n3 = n2)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, ((((n1 * n4) + n3) = n2) → False)) → False) → False)) → False)) → False)) → False) → (n3 = n2))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n3) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n1) + n6) = n0) → False)) → False) → (((n1 + n2) = n0) → (((n2 + n4) = n3) → (((((n0 = 0) → (n5 = (n3 + n1))) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n0) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((n0 * n6) + n5) = (n3 + n1)) → False)) → False) → False)) → False)) → False)) → False) → (n5 = n4)))))))))))) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n1 = 0) → (n2 = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) ∧ (∃ n3 : Nat, (((n1 * n3) + n2) = n0))))) → ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (n2 = n0)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((n2 = 0) → (n3 = n1)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → ((∃ n6 : Nat, (((Nat.succ n3) + n6) = n2)) ∧ (∃ n6 : Nat, (((n2 * n6) + n3) = n1))))) → ((((n2 = 0) → (n4 = (n0 + n1))) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n2)) ∧ (∃ n6 : Nat, (((n2 * n6) + n4) = (n0 + n1)))))) → ((((n2 = 0) → (n5 = (n0 + n3))) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n2)) ∧ (∃ n6 : Nat, (((n2 * n6) + n5) = (n0 + n3)))))) → (n4 = n5)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n1 = 0) → (n2 = n0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = n1)) ∧ (∃ n4 : Nat, (((n1 * n4) + n2) = n0))))) → ((((n1 = 0) → (n3 = n2)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) ∧ (∃ n4 : Nat, (((n1 * n4) + n3) = n2))))) → (n3 = n2))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n3) + n6) = n0)) → ((∃ n6 : Nat, (((Nat.succ n1) + n6) = n0)) → (((n1 + n2) = n0) → (((n2 + n4) = n3) → ((((n0 = 0) → (n5 = (n3 + n1))) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n0)) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n0)) ∧ (∃ n6 : Nat, (((n0 * n6) + n5) = (n3 + n1)))))) → (n5 = n4))))))))))))))) :=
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
