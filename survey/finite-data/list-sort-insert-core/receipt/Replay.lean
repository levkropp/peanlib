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
  peanis_table% "v n2
v n0
+ 0 1
v n1
= 2 3
bot
imp 4 5
all 6
imp 7 5
+ 3 1
= 9 0
imp 10 5
all 11
imp 12 5
= 3 1
imp 13 14
imp 8 15
all 16
all 17
s 3
+ 19 1
= 20 0
imp 21 5
all 22
imp 23 5
imp 24 5
imp 25 8
all 26
all 27
s 19
+ 29 1
s 0
= 30 31
imp 32 5
all 33
imp 34 5
imp 24 35
all 36
all 37
imp 35 24
all 39
all 40
z
s 42
+ 43 1
= 44 19
imp 45 5
all 46
imp 47 5
all 48
+ 31 1
= 50 19
imp 51 5
all 52
imp 53 5
imp 8 54
all 55
all 56
imp 54 8
all 58
all 59
imp 14 5
= 50 3
imp 62 5
all 63
imp 64 5
imp 61 65
imp 8 66
all 67
all 68
v n3
s 70
+ 71 1
= 72 0
imp 73 5
all 74
imp 75 5
= 72 3
imp 77 5
all 78
imp 79 5
imp 65 80
imp 76 81
all 82
all 83
all 84
s 9
= 86 0
= 20 70
imp 88 5
all 89
imp 90 5
imp 87 91
all 92
all 93
all 94
+ 70 3
s 96
v n4
= 97 98
s 2
= 100 98
s 98
+ 102 1
= 103 70
imp 104 5
all 105
imp 106 5
imp 107 24
imp 101 108
imp 99 109
all 110
all 111
all 112
all 113
all 114
imp 115 5
imp 95 116
imp 117 5
imp 118 5
imp 85 119
imp 120 5
imp 121 5
imp 69 122
imp 123 5
imp 124 5
imp 60 125
imp 126 5
imp 127 5
imp 57 128
imp 129 5
imp 130 5
imp 49 131
imp 132 5
imp 133 5
imp 41 134
imp 135 5
imp 136 5
imp 38 137
imp 138 5
imp 139 5
imp 28 140
imp 141 5
imp 142 5
imp 18 143
imp 144 5"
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
= 8 6
imp 54 44
all 55
imp 56 44
all 57
= 5 1
= 25 5
imp 60 44
all 61
imp 62 44
imp 59 63
all 64
all 65
v n3
+ 67 1
= 68 17
imp 69 44
all 70
imp 71 44
= 68 5
imp 73 44
all 74
imp 75 44
imp 63 76
imp 72 77
all 78
all 79
all 80
v n4
+ 82 1
= 83 67
imp 84 44
all 85
imp 86 44
+ 82 17
+ 88 1
+ 67 5
= 89 90
imp 91 44
all 92
imp 93 44
imp 63 94
imp 87 95
all 96
all 97
all 98
all 99
+ 90 1
= 101 18
imp 102 44
all 103
imp 104 44
imp 105 72
all 106
all 107
all 108
s 17
+ 110 1
= 111 6
imp 112 44
all 113
imp 114 44
imp 63 115
all 116
all 117
= 7 5
imp 119 44
all 120
imp 121 44
imp 122 44
all 123
= 1 0
imp 125 44
s 1
= 5 127
imp 128 44
all 129
imp 130 44
imp 126 131
all 132
imp 63 44
= 8 17
imp 135 44
all 136
imp 137 44
imp 134 138
all 139
all 140
imp 59 44
= 111 5
imp 143 44
all 144
imp 145 44
imp 142 146
imp 63 147
all 148
all 149
imp 138 59
imp 63 151
all 152
all 153
= 7 17
imp 155 44
all 156
imp 157 44
imp 134 158
all 159
all 160
imp 146 44
imp 162 138
all 163
all 164
imp 158 44
imp 166 63
all 167
all 168
s 6
+ 170 1
= 171 110
imp 172 44
all 173
imp 174 44
imp 158 175
all 176
all 177
imp 115 63
all 179
all 180
imp 175 158
all 182
all 183
s 0
+ 185 1
= 186 6
imp 187 44
all 188
imp 189 44
all 190
s 67
+ 192 1
= 193 17
imp 194 44
all 195
imp 196 44
= 193 5
imp 198 44
all 199
imp 200 44
imp 146 201
imp 197 202
all 203
all 204
all 205
= 9 17
= 7 67
imp 208 44
all 209
imp 210 44
imp 207 211
all 212
all 213
all 214
s 90
= 216 82
s 25
= 218 82
s 82
+ 220 1
= 221 67
imp 222 44
all 223
imp 224 44
imp 225 158
imp 219 226
imp 217 227
all 228
all 229
all 230
all 231
all 232
imp 233 44
imp 215 234
imp 235 44
imp 236 44
imp 206 237
imp 238 44
imp 239 44
imp 150 240
imp 241 44
imp 242 44
imp 181 243
imp 244 44
imp 245 44
imp 118 246
imp 247 44
imp 248 44
imp 191 249
imp 250 44
imp 251 44
imp 184 252
imp 253 44
imp 254 44
imp 178 255
imp 256 44
imp 257 44
imp 169 258
imp 259 44
hyp
mp 154 261 261
mp 169 261 261
mp 178 261 261
mp 184 261 261
mp 191 261 261
mp 118 261 261
mp 181 261 261
mp 150 261 261
mp 206 261 261
mp 215 261 261
mp 233 271 261
intro 272
mp 236 270 273
intro 274
mp 239 269 275
intro 276
mp 242 268 277
intro 278
mp 245 267 279
intro 280
mp 248 266 281
intro 282
mp 251 265 283
intro 284
mp 254 264 285
intro 286
mp 257 263 287
intro 288
mp 260 262 289
intro 290
intro 291
+ 6 82
+ 293 1
+ 17 82
= 294 295
imp 296 44
all 297
imp 298 44
+ 110 5
+ 300 1
= 301 90
imp 302 44
all 303
imp 304 44
= 111 67
imp 306 44
all 307
imp 308 44
imp 305 309
+ 192 5
+ 311 1
= 312 18
imp 313 44
all 314
imp 315 44
imp 316 197
all 317
spec 108 127 261
spec 318 5 319
spec 310 67 320
+ 220 5
+ 322 1
= 323 295
imp 324 44
all 325
imp 326 44
= 294 322
imp 328 44
all 329
imp 330 44
v n5
+ 110 332
+ 333 1
s 332
+ 335 17
= 334 336
imp 337 44
all 338
imp 339 44
+ 336 1
= 341 5
imp 342 44
all 343
imp 344 44
= 334 5
imp 346 44
all 347
imp 348 44
imp 345 349
imp 340 350
+ 5 67
v n6
+ 192 353
+ 354 1
= 355 17
imp 356 44
all 357
imp 358 44
= 355 5
imp 360 44
all 361
imp 362 44
imp 63 363
imp 359 364
all 365
+ 127 67
spec 80 367 261
spec 366 193 368
spec 351 352 369
= 367 193
= 293 1
imp 372 349
spec 65 367 261
spec 373 193 374
+ 1 67
+ 185 376
= 1 322
= 322 1
+ 185 67
+ 380 1
+ 185 82
+ 382 5
= 383 1
+ 185 68
+ 82 5
+ 185 386
= 387 186
+ 1 82
= 83 389
spec 15 67 261
spec 390 1 391
refl 385
law 393
subst 388 68 376 392 394
+ 382 1
+ 185 83
= 396 397
+ 185 5
+ 399 1
+ 185 8
= 400 401
all 402
spec 23 185 261
spec 403 67 404
spec 398 1 405
subst 384 385 377 395 406
= 322 13
= 220 1
+ 67 185
spec 390 185 391
+ 82 185
= 1 412
= 412 1
+ 67 0
s 415
+ 82 0
s 417
= 418 127
add0 67
law 420
refl 416
law 422
subst 419 415 67 421 423
addS 67 0
law 425
subst 414 416 192 424 426
refl 410
law 428
subst 413 410 192 427 429
subst 409 410 380 411 430
refl 193
law 432
subst 408 192 380 431 433
subst 379 381 377 407 434
subst 378 193 377 435 433
+ 186 67
spec 403 1 404
spec 402 67 438
= 293 389
= 6 1
+ 1 185
spec 15 1 261
spec 14 185 443
+ 5 185
= 1 445
= 445 1
+ 1 0
s 448
+ 5 0
s 450
= 451 127
add0 1
law 453
refl 449
law 455
subst 452 448 1 454 456
addS 1 0
law 458
subst 447 449 127 457 459
refl 442
law 461
subst 446 442 127 460 462
subst 441 442 186 444 463
refl 367
law 465
subst 440 127 186 464 466
subst 372 437 377 439 467
subst 372 377 193 436 468
mp 371 375 469
mp 331 370 470
= 89 295
imp 472 44
all 473
imp 474 44
= 323 88
imp 476 44
all 477
imp 478 44
+ 332 67
= 341 480
imp 481 44
all 482
imp 483 44
+ 480 1
= 485 5
imp 486 44
all 487
imp 488 44
imp 489 345
imp 484 490
s 353
+ 492 67
+ 493 1
= 494 17
imp 495 44
all 496
imp 497 44
= 494 5
imp 499 44
all 500
imp 501 44
imp 63 502
imp 498 503
all 504
spec 80 193 261
spec 505 90 506
spec 491 352 507
= 101 88
imp 509 44
all 510
imp 511 44
= 323 90
imp 513 44
all 514
imp 515 44
= 341 88
imp 517 44
all 518
imp 519 44
= 89 5
imp 521 44
all 522
imp 523 44
imp 524 345
imp 520 525
spec 505 25 506
spec 526 90 527
+ 335 1
= 529 82
imp 530 44
all 531
imp 532 44
= 341 386
imp 534 44
all 535
imp 536 44
imp 63 537
imp 533 538
+ 492 1
= 540 332
imp 541 44
all 542
imp 543 44
+ 492 17
+ 545 1
+ 332 5
= 546 547
imp 548 44
all 549
imp 550 44
imp 63 551
imp 544 552
all 553
v n7
s 555
+ 556 1
= 557 67
imp 558 44
all 559
imp 560 44
+ 556 17
+ 562 1
= 563 90
imp 564 44
all 565
imp 566 44
imp 63 567
imp 561 568
all 569
all 570
spec 99 192 261
spec 571 17 572
spec 554 1 573
spec 539 1 574
mp 225 575 261
spec 47 1 261
mp 47 576 577
mp 516 528 578
+ 216 1
s 88
= 580 581
imp 582 44
all 583
imp 584 44
+ 581 1
= 586 6
imp 587 44
all 588
imp 589 44
imp 590 524
spec 180 25 261
spec 591 90 592
+ 332 1
= 594 581
imp 595 44
all 596
imp 597 44
= 580 332
imp 599 44
all 600
imp 601 44
= 586 353
imp 603 44
all 604
imp 605 44
+ 353 1
= 607 5
imp 608 44
all 609
imp 610 44
= 586 5
imp 612 44
all 613
imp 614 44
imp 611 615
imp 606 616
s 480
+ 618 1
= 619 17
imp 620 44
all 621
imp 622 44
= 619 5
imp 624 44
all 625
imp 626 44
imp 63 627
imp 623 628
all 629
spec 80 218 261
spec 630 82 631
spec 617 216 632
= 216 1
imp 634 615
spec 65 218 261
spec 635 82 636
mp 219 637 261
mp 602 633 638
= 82 216
= 332 1
imp 641 611
spec 65 82 261
spec 642 216 643
= 1 581
refl 216
law 646
subst 645 216 82 261 647
mp 640 644 648
mp 598 639 649
mp 585 593 650
mp 512 579 651
mp 479 508 652
= 90 352
= 88 1
imp 655 489
spec 65 90 261
spec 656 352 657
spec 390 5 391
mp 654 658 659
mp 475 653 660
mp 327 471 661
mp 299 321 662
intro 663
intro 664
intro 665
gen 666
gen 667
gen 668
gen 669
gen 670
mp 233 292 671
intro 672
+ 127 5
= 674 17
spec 209 5 261
+ 6 17
= 677 1
+ 185 13
s 18
= 1 680
= 680 1
+ 13 185
+ 5 17
+ 684 185
= 685 1
+ 1 399
+ 5 186
= 688 401
spec 29 1 261
spec 28 185 690
spec 689 5 691
+ 1 445
+ 17 185
+ 5 694
= 695 8
= 25 37
spec 15 5 261
spec 697 185 698
refl 693
law 700
subst 696 445 399 699 701
+ 684 1
= 703 26
spec 23 1 261
spec 22 5 705
spec 704 185 706
subst 686 693 687 702 707
subst 686 687 679 692 708
s 13
= 1 685
+ 13 0
s 712
+ 684 0
s 714
= 715 127
add0 13
law 717
refl 713
law 719
subst 716 712 13 718 720
addS 13 0
law 722
subst 686 713 710 721 723
refl 683
law 725
subst 711 683 710 724 726
= 680 127
spec 697 1 698
refl 9
law 730
subst 728 8 13 729 731
subst 682 710 683 727 732
subst 682 683 679 709 733
subst 681 9 679 734 731
+ 186 5
spec 402 5 438
= 677 37
refl 674
law 739
subst 738 127 186 464 740
subst 678 736 679 737 741
subst 678 679 9 735 742
subst 678 9 17 261 743
mp 675 676 744
intro 745
intro 746
gen 747
gen 748
gen 749
mp 215 673 750
intro 751
= 221 5
imp 753 44
all 754
imp 755 44
imp 76 756
imp 225 757
= 529 17
imp 759 44
all 760
imp 761 44
= 529 5
imp 763 44
all 764
imp 765 44
imp 63 766
imp 762 767
all 768
spec 80 110 261
spec 769 5 770
spec 758 1 771
mp 197 772 261
= 25 110
imp 774 44
all 775
imp 776 44
= 68 192
imp 778 44
all 779
imp 780 44
imp 201 76
imp 781 782
= 83 17
imp 784 44
all 785
imp 786 44
= 83 5
imp 788 44
all 789
imp 790 44
imp 63 791
imp 787 792
all 793
spec 80 5 261
spec 794 6 795
spec 783 1 796
spec 57 5 261
mp 777 797 798
mp 146 799 261
mp 63 773 800
intro 801
intro 802
gen 803
gen 804
gen 805
mp 206 752 806
intro 807
= 17 1
imp 809 44
imp 810 201
imp 76 811
spec 149 5 261
spec 812 1 813
mp 63 814 261
mp 142 815 261
intro 816
intro 817
gen 818
gen 819
mp 150 808 820
intro 821
= 193 6
imp 823 44
all 824
imp 825 44
imp 826 76
spec 180 5 261
spec 827 1 828
mp 115 829 261
intro 830
gen 831
gen 832
mp 181 822 833
intro 834
imp 76 826
spec 117 5 261
spec 836 1 837
mp 63 838 261
intro 839
gen 840
gen 841
mp 118 835 842
intro 843
imp 52 190
spec 117 0 261
spec 845 1 846
spec 52 1 261
mp 52 847 848
gen 849
mp 191 844 850
intro 851
s 110
+ 853 1
= 854 6
imp 855 44
all 856
imp 857 44
imp 858 146
spec 180 127 261
spec 859 5 860
mp 175 861 261
intro 862
gen 863
gen 864
mp 184 852 865
intro 866
+ 694 1
= 868 445
imp 869 44
all 870
imp 871 44
+ 386 1
= 873 18
imp 874 44
all 875
imp 876 44
imp 877 787
all 878
spec 108 5 261
spec 879 1 880
spec 106 185 881
= 111 445
imp 883 44
all 884
imp 885 44
= 868 110
imp 887 44
all 888
imp 889 44
+ 410 1
= 891 192
imp 892 44
all 893
imp 894 44
= 891 5
imp 896 44
all 897
imp 898 44
imp 201 899
imp 895 900
+ 412 1
= 902 17
imp 903 44
all 904
imp 905 44
= 902 5
imp 907 44
all 908
imp 909 44
imp 63 910
imp 906 911
all 912
spec 80 445 261
spec 913 6 914
spec 901 442 915
= 445 6
= 694 1
imp 918 899
spec 65 445 261
spec 919 6 920
= 1 110
= 110 1
= 1 694
+ 17 0
s 925
= 926 127
add0 5
law 928
refl 451
law 930
subst 927 450 5 929 931
addS 5 0
law 933
subst 918 451 6 932 934
refl 445
law 936
subst 924 445 6 935 937
subst 923 445 399 699 938
refl 6
law 940
subst 922 6 399 939 941
subst 918 399 6 942 699
mp 917 921 943
mp 890 916 944
= 7 445
imp 946 44
all 947
imp 948 44
= 193 110
imp 950 44
all 951
imp 952 44
imp 953 202
= 221 17
imp 955 44
all 956
imp 957 44
imp 63 756
imp 958 959
all 960
spec 80 6 261
spec 961 127 962
spec 954 442 963
mp 115 964 261
= 127 442
imp 441 146
spec 65 127 261
spec 967 442 968
subst 446 442 186 444 462
subst 441 186 442 970 464
mp 966 969 971
mp 949 965 972
mp 886 945 973
mp 872 882 974
intro 975
gen 976
gen 977
mp 181 867 978
intro 979
imp 146 858
spec 117 127 261
spec 981 5 982
mp 158 983 261
intro 984
gen 985
gen 986
mp 178 980 987
intro 988
spec 164 1 261
spec 163 5 990
mp 166 991 261
intro 992
gen 993
gen 994
mp 169 989 995
intro 996
imp 138 44
spec 160 1 261
spec 159 5 999
mp 998 1000 261
mp 146 261 1001
intro 1002
dne 1003
intro 1004
gen 1005
gen 1006
mp 165 997 1007
intro 1008
= 1 5
imp 1010 44
spec 149 1 261
spec 148 5 1012
imp 76 44
= 8 67
imp 1015 44
all 1016
imp 1017 44
imp 1014 1018
spec 140 5 261
spec 1019 1 1020
mp 134 1021 261
mp 138 1013 1022
imp 809 76
spec 65 5 261
spec 1024 1 1025
refl 1
law 1027
subst 1010 1 5 261 1028
mp 59 1026 1029
mp 63 261 1030
intro 1031
mp 1011 1023 1032
intro 1033
gen 1034
gen 1035
mp 161 1009 1036
intro 1037
imp 1018 809
imp 76 1039
spec 153 5 261
spec 1040 1 1041
mp 63 1042 261
mp 138 1043 261
intro 1044
intro 1045
gen 1046
gen 1047
mp 154 1038 1048
intro 1049
= 111 17
imp 1051 44
all 1052
imp 1053 44
spec 123 5 261
imp 63 201
imp 197 1056
spec 961 1 962
spec 1057 5 1058
mp 146 1059 816
mp 138 1060 261
mp 1054 1055 1061
intro 1062
dne 1063
intro 1064
intro 1065
gen 1066
gen 1067
mp 154 1050 1068
intro 1069
spec 132 1 261
mp 126 1071 261
spec 223 1 261
= 1 67
= 1 88
refl 90
law 1076
subst 1075 90 17 261 1077
refl 17
law 1079
subst 1074 17 90 1078 1080
= 322 83
= 1 17
refl 5
law 1084
subst 1083 5 127 261 1085
+ 67 127
+ 82 6
= 1 1088
= 1088 1
+ 67 186
+ 82 399
= 1092 1
+ 82 186
= 1094 397
+ 332 8
+ 5 594
= 1096 1097
all 1098
spec 29 67 261
spec 1099 185 1100
spec 1095 1 1101
subst 1093 385 377 395 1102
= 1088 83
refl 1087
law 1105
subst 1104 127 186 464 1106
subst 1090 1091 377 1103 1107
subst 1089 1087 377 1108 1106
subst 379 377 1087 1109 435
subst 1082 127 5 1086 1110
subst 379 90 17 1081 1111
mp 194 1073 1112
intro 1113
mp 225 261 1114
intro 1115
gen 1116
mp 130 1072 1117
intro 1118
dne 1119
mp 197 261 1120
intro 1121
= 67 1
= 67 68
subst 1010 1 0 261 1028
= 1 415
add0 17
law 1127
refl 925
law 1129
subst 1126 925 17 1128 1130
subst 1124 0 1 1125 1131
subst 1123 25 5 261 1132
mp 32 261 1133
intro 1134
dne 1135
mp 197 261 1136
intro 1137
mp 126 1122 1138
intro 1139
dne 1140
mp 197 261 1141
intro 1142
gen 1143
mp 62 261 1144
intro 1145
dne 1146
intro 1147
intro 1148
gen 1149
gen 1150
mp 150 1070 1151
intro 1152
= 8 110
imp 1154 44
all 1155
imp 1156 44
imp 162 1157
all 1158
imp 140 1159
all 1160
imp 52 44
= 8 0
imp 1163 44
all 1164
imp 1165 44
imp 1162 1166
all 1167
ind 140
mp 52 261 848
intro 1170
dne 1171
intro 1172
gen 1173
mp 1168 1169 1174
= 25 192
imp 1176 44
all 1177
imp 1178 44
= 8 220
imp 1180 44
all 1181
imp 1182 44
spec 117 1 261
spec 116 17 1184
imp 791 44
= 8 82
imp 1187 44
all 1188
imp 1189 44
imp 1186 1190
spec 1191 1 261
= 221 6
imp 1193 44
all 1194
imp 1195 44
imp 791 1196
spec 117 17 261
spec 1197 1 1198
mp 76 1199 261
subst 756 127 5 1086 1200
mp 197 261 1201
intro 1202
mp 1014 1192 1203
mp 1018 1185 1204
subst 1183 127 5 1086 1205
mp 1179 261 1206
intro 1207
gen 1208
mp 130 1072 1209
intro 1210
dne 1211
mp 1157 261 1212
intro 1213
= 8 192
imp 1215 44
all 1216
imp 1217 44
spec 52 6 261
subst 1218 0 1 1125 1219
mp 1157 261 1220
intro 1221
mp 126 1214 1222
intro 1223
dne 1224
intro 1225
gen 1226
intro 1227
gen 1228
mp 1161 1175 1229
mp 141 1153 1230
intro 1231
= 127 0
imp 1233 44
= 6 127
imp 1235 44
all 1236
imp 1237 44
imp 1234 1238
imp 132 1239
all 1240
= 0 0
imp 1242 44
= 0 127
imp 1244 44
all 1245
imp 1246 44
imp 1243 1247
ind 132
refl 0
law 1250
mp 1242 261 1251
intro 1252
dne 1253
intro 1254
mp 1248 1249 1255
= 127 127
spec 1236 1 261
refl 127
law 1259
mp 1257 1258 1260
intro 1261
intro 1262
intro 1263
gen 1264
mp 1241 1256 1265
mp 133 1232 1266
intro 1267
nz 1
law 1269
+ 5 127
= 1271 450
+ 1 6
= 1273 448
= 6 0
imp 1274 1275
+ 1 110
= 1277 13
= 110 5
imp 1278 1279
all 1280
spec 41 127 261
spec 1281 0 1282
spec 1276 5 1283
+ 17 6
= 1285 1
= 300 1
= 1 925
refl 450
law 1289
subst 1288 450 5 929 1290
subst 1287 5 450 1291 261
= 1 300
+ 185 17
+ 1294 5
= 1295 1
+ 185 18
= 1297 186
refl 401
law 1299
subst 1298 8 13 729 1300
+ 1294 1
+ 185 25
= 1302 1303
spec 403 5 404
spec 1304 1 1305
subst 1296 401 679 1301 1306
= 300 13
refl 7
law 1309
subst 1308 6 399 939 1310
subst 1287 400 679 1307 1311
subst 1293 7 679 1312 1310
+ 17 399
= 1314 1
+ 17 186
= 1316 1303
+ 67 8
+ 5 68
= 1318 1319
all 1320
spec 29 5 261
spec 1321 185 1322
spec 1317 1 1323
subst 1315 401 679 1301 1324
= 1285 25
refl 1271
law 1327
subst 1326 127 186 464 1328
subst 1286 688 679 1325 1329
subst 1286 679 7 1313 1330
subst 1286 7 450 1292 1331
mp 1272 1284 1332
mp 1233 1270 1333
mp 44 261 1334
intro 1335
gen 1336
mp 121 261 1337
intro 1338
dne 1339
intro 1340
gen 1341
mp 124 1268 1342
intro 1343
spec 951 1 261
= 311 127
= 1 90
refl 25
law 1348
subst 1347 25 5 261 1349
subst 1083 5 25 1350 1085
= 311 1
+ 185 37
= 1 216
+ 37 185
+ 352 185
= 1356 1
+ 1 1294
spec 689 17 691
+ 1 694
+ 5 410
= 1361 8
= 68 376
spec 15 17 261
spec 1363 185 1364
refl 1360
law 1366
subst 1362 694 1294 1365 1367
+ 352 1
= 1369 1319
spec 22 17 705
spec 1370 185 1371
subst 1357 1360 1358 1368 1372
subst 1357 1358 1353 1359 1373
s 37
= 1 1356
+ 37 0
s 1377
+ 352 0
s 1379
= 1380 127
add0 37
law 1382
refl 1378
law 1384
subst 1381 1377 37 1383 1385
addS 37 0
law 1387
subst 1357 1378 1375 1386 1388
refl 1355
law 1390
subst 1376 1355 1375 1389 1391
= 216 127
spec 1363 1 1364
refl 218
law 1395
subst 1393 25 37 1394 1396
subst 634 1375 1355 1392 1397
subst 634 1355 1353 1374 1398
subst 1354 218 1353 1399 1396
+ 380 5
= 1401 1
+ 185 90
= 1403 186
refl 1303
law 1405
subst 1404 25 37 1394 1406
= 381 385
spec 403 17 404
spec 1408 1 1409
subst 1402 1303 1353 1407 1410
= 311 13
= 192 1
= 1 410
= 410 1
= 416 127
refl 926
law 1417
subst 1416 925 17 1128 1418
addS 17 0
law 1420
subst 1415 926 110 1419 1421
refl 694
law 1423
subst 1414 694 110 1422 1424
subst 1413 694 1294 1365 1425
refl 111
law 1427
subst 1412 110 1294 1426 1428
subst 1352 1302 1353 1411 1429
subst 1352 1353 218 1400 1430
subst 1346 25 5 1351 1431
mp 112 1345 1432
intro 1433
mp 953 261 1434
intro 1435
gen 1436
mp 62 261 1437
intro 1438
dne 1439
intro 1440
gen 1441
gen 1442
mp 118 1344 1443
intro 1444
spec 85 1 261
+ 68 5
= 1447 18
= 873 68
= 386 67
imp 1449 1450
+ 332 17
+ 1452 1
= 1453 8
= 1452 5
imp 1454 1455
all 1456
spec 35 68 261
spec 1457 17 1458
spec 1451 5 1459
+ 386 17
= 1461 1
+ 1 352
+ 88 5
= 1 1464
= 1464 1
+ 295 5
= 1467 1
+ 5 376
spec 1321 1 1322
spec 27 67 1470
+ 17 386
= 1472 25
refl 1319
law 1474
subst 1473 68 376 392 1475
+ 295 1
+ 17 83
= 1477 1478
= 101 1318
all 1480
spec 23 5 261
spec 1481 67 1482
spec 1479 1 1483
subst 1468 1319 1469 1476 1484
subst 1468 1469 1463 1471 1485
= 1464 13
refl 101
law 1488
subst 1487 90 352 659 1489
subst 1466 1369 1463 1486 1490
subst 1465 101 1463 1491 1489
+ 376 5
+ 5 82
+ 1494 17
= 1495 1
+ 1 90
+ 5 88
= 1498 8
refl 1497
law 1500
subst 1499 90 352 659 1501
+ 1494 1
+ 5 83
= 1503 1504
spec 22 67 705
spec 1505 5 1506
subst 1496 1497 1463 1502 1507
= 1461 37
refl 1447
law 1510
subst 1509 68 376 392 1511
subst 1462 1493 1463 1508 1512
subst 1462 1463 101 1492 1513
subst 1462 101 18 261 1514
mp 1448 1460 1515
mp 69 1446 1516
intro 1517
mp 87 261 1518
intro 1519
gen 1520
mp 104 261 1521
intro 1522
dne 1523
intro 1524
gen 1525
gen 1526
gen 1527
mp 109 1445 1528
intro 1529
= 485 88
imp 1531 44
all 1532
imp 1533 44
+ 353 82
+ 1535 1
= 1536 480
imp 1537 44
all 1538
imp 1539 44
+ 480 8
= 1541 88
spec 1538 8 261
+ 1535 18
= 1544 376
= 1 332
+ 353 17
= 1 1547
refl 547
law 1549
subst 1548 547 82 261 1550
refl 82
law 1552
subst 1546 82 547 1551 1553
+ 1547 1
= 1544 1555
= 1 386
refl 68
law 1558
subst 1557 68 17 261 1559
subst 1074 17 68 1560 1080
= 1544 1
+ 67 332
+ 5 1563
+ 1 1564
+ 547 68
+ 1547 386
= 1 1567
= 1567 1
+ 5 332
+ 1570 376
+ 17 353
+ 1572 1494
= 1573 1
+ 1 1563
+ 5 1575
spec 27 1563 1470
+ 332 376
+ 5 1578
+ 353 1494
+ 17 1580
= 1581 25
= 1580 1
+ 1 480
+ 5 1535
= 1585 8
+ 1 353
= 607 1587
spec 15 332 261
spec 1588 67 1589
refl 1584
law 1591
subst 1586 480 1563 1590 1592
+ 353 8
+ 5 607
= 1594 1595
+ 555 8
+ 555 1
+ 5 1598
= 1597 1599
all 1600
spec 29 332 261
spec 1601 1 1602
spec 1596 67 1603
subst 1583 1584 1575 1593 1604
refl 1579
law 1606
subst 1582 1578 1575 1605 1607
+ 1572 1
+ 17 607
= 1609 1610
spec 1481 332 1482
spec 1611 376 1612
subst 1574 1579 1576 1608 1613
subst 1574 1576 1565 1577 1614
+ 1570 68
+ 1572 386
= 1617 1609
refl 1616
law 1619
subst 1618 68 376 392 1620
+ 1 386
= 1567 1622
spec 1588 5 1589
refl 1566
law 1625
subst 1623 547 1570 1624 1626
subst 1569 1616 1571 1621 1627
subst 1569 1571 1565 1615 1628
subst 1568 1566 1565 1629 1626
+ 1563 13
+ 82 353
+ 1632 684
= 1633 1
+ 1 1570
+ 67 1635
+ 5 1572
+ 82 1637
= 1638 1
+ 67 1570
+ 1 1640
+ 82 1572
+ 5 1642
= 1643 8
+ 82 25
= 1645 1478
spec 1099 5 1100
spec 1646 332 1647
refl 1641
law 1649
subst 1644 1640 1564 1648 1650
+ 82 8
= 1652 1504
spec 1099 1 1100
spec 1653 1570 1654
subst 1639 1641 1565 1651 1655
+ 332 13
+ 67 1657
+ 353 684
+ 82 1659
= 1660 83
= 1659 1
+ 1 547
+ 5 1547
= 1664 8
refl 1663
law 1666
subst 1665 547 1570 1624 1667
spec 1596 5 1603
subst 1662 1663 1635 1668 1669
refl 1658
law 1671
subst 1661 1657 1635 1670 1672
+ 1632 1
+ 82 607
= 1674 1675
+ 547 1
= 1677 1096
all 1678
spec 23 67 261
spec 1679 332 1680
spec 1676 13 1681
subst 1634 1658 1636 1673 1682
subst 1634 1636 1565 1656 1683
+ 1563 8
+ 1632 18
= 1686 1674
refl 1685
law 1688
subst 1687 8 13 729 1689
+ 1 18
= 1544 1691
refl 1541
law 1693
subst 1692 480 1563 1590 1694
subst 1562 1685 1631 1690 1695
subst 1562 1631 1565 1684 1696
subst 1562 1565 1566 1630 1697
subst 1556 68 17 1561 1698
subst 1545 547 82 1554 1699
mp 1542 1543 1700
intro 1701
mp 1540 261 1702
intro 1703
gen 1704
mp 71 261 1705
intro 1706
dne 1707
mp 1534 261 1708
intro 1709
gen 1710
mp 86 261 1711
intro 1712
dne 1713
intro 1714
intro 1715
gen 1716
gen 1717
gen 1718
gen 1719
mp 100 1530 1720
intro 1721
= 594 67
imp 1723 44
all 1724
imp 1725 44
= 1652 17
spec 1724 8 261
+ 332 18
= 1729 1
= 1729 13
= 1 82
= 1 1452
refl 386
law 1734
subst 1733 386 67 261 1735
refl 67
law 1737
subst 1732 67 386 1736 1738
+ 1 1494
+ 1452 5
= 1 1741
= 1741 1
+ 17 332
+ 1744 5
= 1745 1
+ 5 389
spec 27 82 1470
+ 17 547
= 1749 25
+ 1 332
= 594 1751
spec 15 82 261
spec 1752 1 1753
refl 1504
law 1755
subst 1750 83 389 1754 1756
+ 1744 1
+ 17 594
= 1758 1759
spec 1481 82 1482
spec 1760 1 1761
subst 1746 1504 1747 1757 1762
subst 1746 1747 1740 1748 1763
= 1741 13
spec 1752 5 1753
refl 873
law 1767
subst 1765 386 1494 1766 1768
subst 1743 1503 1740 1764 1769
subst 1742 873 1740 1770 1768
+ 82 13
+ 332 684
= 1773 1
+ 5 1452
= 1775 8
refl 1622
law 1777
subst 1776 386 1494 1766 1778
all 1596
spec 29 82 261
spec 1780 1 1781
spec 1098 5 1782
subst 1774 1622 1740 1779 1783
= 1729 594
refl 1652
law 1786
subst 1785 8 13 729 1787
subst 1730 1772 1740 1784 1788
subst 1730 1740 873 1771 1789
subst 1731 386 67 1739 1790
subst 1730 68 17 1561 1791
mp 1727 1728 1792
intro 1793
mp 1726 261 1794
intro 1795
gen 1796
mp 71 261 1797
intro 1798
dne 1799
mp 787 261 1800
intro 1801
gen 1802
mp 71 261 1803
intro 1804
dne 1805
intro 1806
intro 1807
gen 1808
gen 1809
gen 1810
mp 81 1722 1811
intro 1812
= 450 1
spec 61 0 261
= 925 1
subst 1816 5 1 261 929
mp 1814 1815 1817
intro 1818
intro 1819
gen 1820
gen 1821
mp 66 1813 1822
intro 1823
= 442 127
spec 55 185 261
= 1 6
subst 1827 127 186 464 1260
subst 447 186 127 1828 444
mp 1825 1826 1829
intro 1830
gen 1831
mp 58 1824 1832
intro 1833
spec 50 1 261
spec 3 1 261
mp 3 1835 1836
intro 1837
gen 1838
mp 53 1834 1839
intro 1840
= 448 1
spec 45 0 261
mp 1842 1843 454
intro 1844
gen 1845
mp 48 1841 1846
intro 1847
= 68 25
= 67 17
imp 1849 1850
= 83 8
= 82 5
imp 1852 1853
all 1854
spec 35 17 261
spec 1855 5 1856
spec 1851 1 1857
= 90 1
= 352 1
spec 14 5 443
subst 1860 13 8 1861 261
subst 1859 37 8 1862 1394
mp 31 1858 1863
intro 1864
gen 1865
gen 1866
gen 1867
mp 42 1848 1868
intro 1869
+ 17 127
= 1871 1271
imp 1872 32
imp 33 1873
all 1874
= 450 448
imp 1876 59
ind 33
subst 1816 448 1 454 261
subst 809 450 1 1879 1291
intro 1880
mp 1877 1878 1881
= 218 9
inj 25 8
law 1884
+ 67 6
= 1886 1
addS 5 1
law 1888
subst 1887 1271 9 1889 261
= 1 1886
addS 17 1
law 1892
refl 1871
law 1894
subst 1891 1871 218 1893 1895
subst 634 1871 9 1890 1896
mp 1883 1885 1897
mp 31 261 1898
intro 1899
intro 1900
gen 1901
mp 1875 1882 1902
gen 1903
gen 1904
mp 36 1870 1905
intro 1906
+ 67 18
= 1908 1
+ 67 17
+ 1910 5
= 1911 1
+ 17 67
+ 1913 1
+ 17 68
= 1914 1915
spec 1481 17 1482
spec 1916 1 1917
= 1911 13
spec 1363 5 1364
refl 19
law 1921
subst 1919 18 684 1920 1922
subst 1912 703 26 1918 1923
= 1 1911
+ 1910 1
+ 67 25
= 1926 1927
= 873 1652
all 1929
spec 23 17 261
spec 1930 5 1931
spec 1928 1 1932
subst 1925 19 20 1933 1922
subst 1909 19 26 1924 1934
gen 1935
gen 1936
gen 1937
mp 30 1907 1938
intro 1939
+ 18 127
+ 17 1271
= 1941 1942
imp 21 1943
all 1944
+ 8 0
+ 5 448
= 1946 1947
ind 21
+ 18 0
= 1950 1
= 18 25
= 1 450
refl 448
law 1954
subst 1953 448 1 454 1955
refl 8
law 1957
subst 1952 1 448 1956 1958
add0 8
law 1960
subst 1951 8 1947 1959 1961
mp 1948 1949 1962
+ 1910 6
= 1964 1
s 19
s 1911
= 1967 1
s 20
s 1908
= 1970 1
+ 17 9
+ 67 680
= 1973 68
= 1 1285
subst 1975 1271 9 1889 1328
refl 1972
law 1977
subst 1974 9 1271 1976 1978
= 1 1973
addS 17 8
law 1981
subst 1980 1972 1969 1982 1978
subst 1971 1972 1942 1979 1983
= 1967 127
refl 1966
law 1986
subst 1985 19 20 261 1987
subst 1968 1969 1942 1984 1988
addS 18 1
law 1990
subst 1965 1966 1942 1989 1991
intro 1992
gen 1993
mp 1945 1963 1994
gen 1995
gen 1996
mp 24 1940 1997
intro 1998
= 1271 674
imp 14 2000
all 2001
= 448 2
ind 14
+ 0 5
= 1 2005
refl 2
law 2007
subst 2006 2 1 1836 2008
subst 1814 1 2 2009 454
mp 2003 2004 2010
= 1 677
spec 11 1 261
spec 10 5 2013
subst 2012 674 710 2014 740
subst 728 8 13 261 731
subst 682 710 674 2015 2016
subst 1286 9 674 2017 1889
intro 2018
gen 2019
mp 2002 2011 2020
gen 2021
mp 16 1999 2022
intro 2023
+ 6 127
s 1271
= 2025 2026
imp 10 2027
all 2028
+ 127 0
= 2030 449
ind 10
+ 6 0
= 2033 1
subst 1235 1 448 1956 1260
add0 127
law 2036
subst 2034 127 449 2035 2037
mp 2031 2032 2038
+ 110 6
= 2040 1
s 7
s 300
= 2043 1
s 9
s 680
= 2046 127
refl 2045
law 2048
subst 2047 9 1271 1976 2049
= 2043 127
refl 2042
law 2052
subst 2051 7 9 261 2053
subst 2044 2045 2026 2050 2054
addS 6 1
law 2056
subst 2041 2042 2026 2055 2057
intro 2058
gen 2059
mp 2029 2039 2060
gen 2061
mp 12 2024 2062
intro 2063
+ 0 127
= 2065 127
imp 3 2066
all 2067
+ 0 0
= 2069 0
ind 3
add0 0
law 2072
mp 2070 2071 2073
+ 0 6
= 2075 1
s 2
s 2005
= 2078 127
refl 2077
law 2080
subst 2079 2 1 261 2081
addS 0 1
law 2083
subst 2076 2077 127 2082 2084
intro 2085
gen 2086
mp 2068 2074 2087
mp 4 2064 2088"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 19
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 15
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 19 result0
    (link Peanis.Theory.pa target part0.rest 15 result1 bodyOk))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (n0 = n1))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → False) → ((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ (Nat.succ n1)) + n2) = (Nat.succ n0)) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ n1)) + n2) = (Nat.succ n0)) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False)))) → ((((∀ n0 : Nat, ((∀ n1 : Nat, ((((Nat.succ 0) + n1) = (Nat.succ n0)) → False)) → False)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (Nat.succ n1)) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (Nat.succ n1)) → False)) → False) → ((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → (((n0 = n1) → False) → ((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n2) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((Nat.succ (n1 + n2)) = n0) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((Nat.succ (n1 + n3)) = n0) → (((Nat.succ (n2 + n4)) = n0) → (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n3) → False)) → False))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = n1)) → ((∃ n2 : Nat, ((n1 + n2) = n0)) → (n0 = n1))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → False) → (∃ n2 : Nat, ((n0 + n2) = n1))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → (∃ n2 : Nat, (((Nat.succ (Nat.succ n1)) + n2) = (Nat.succ n0)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ n1)) + n2) = (Nat.succ n0))) → (∃ n2 : Nat, (((Nat.succ n1) + n2) = n0))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, (((Nat.succ 0) + n1) = (Nat.succ n0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = n1)) → (∃ n2 : Nat, (((Nat.succ n0) + n2) = (Nat.succ n1)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n0) + n2) = (Nat.succ n1))) → (∃ n2 : Nat, ((n0 + n2) = n1))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = n1)) → (((n0 = n1) → False) → (∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = n2)) → (∃ n3 : Nat, (((Nat.succ n0) + n3) = n2))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((Nat.succ (n1 + n2)) = n0) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((Nat.succ (n1 + n3)) = n0) → (((Nat.succ (n2 + n4)) = n0) → ((∃ n5 : Nat, (((Nat.succ n1) + n5) = n2)) → (∃ n5 : Nat, (((Nat.succ n4) + n5) = n3)))))))))))))))))))) :=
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
