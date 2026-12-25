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
v n5
* 83 85
s 86
= 84 87
imp 88 10
all 89
imp 90 10
* 2 87
+ 92 82
= 26 93
imp 94 10
all 95
imp 96 10
imp 97 10
imp 91 98
imp 99 10
* 24 85
s 101
= 32 102
imp 103 10
all 104
imp 105 10
* 2 102
+ 107 6
= 26 108
imp 109 10
all 110
imp 111 10
imp 112 10
imp 106 113
imp 114 10
= 3 85
imp 116 10
all 117
imp 118 10
* 1 40
s 120
= 25 121
imp 122 10
all 123
imp 124 10
v n9
* 2 121
+ 127 14
= 126 128
imp 129 10
all 130
imp 131 10
imp 132 10
imp 125 133
imp 134 10
* 1 26
s 136
= 32 137
imp 138 10
all 139
imp 140 10
* 2 137
+ 142 6
= 33 143
imp 144 10
all 145
imp 146 10
imp 147 10
imp 141 148
imp 149 10
+ 14 6
s 151
+ 152 2
s 1
* 154 40
s 155
= 153 156
imp 157 10
all 158
imp 159 10
* 2 156
+ 161 151
= 126 162
imp 163 10
all 164
imp 165 10
imp 166 10
imp 160 167
imp 168 10
imp 150 169
imp 135 170
imp 119 171
all 172
all 173
all 174
= 25 4
imp 176 10
all 177
imp 178 10
= 84 6
imp 180 10
all 181
imp 182 10
imp 115 183
imp 179 184
all 185
all 186
+ 14 2
= 188 6
imp 189 10
all 190
imp 191 10
imp 187 192
imp 175 193
imp 115 194
imp 100 195
all 196
all 197
all 198
all 199
all 200
all 201
imp 202 10
imp 81 203
imp 204 10"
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
* 51 364
s 717
= 216 718
imp 719 89
all 720
imp 721 89
* 1 718
+ 723 0
= 512 724
imp 725 89
all 726
imp 727 89
imp 728 89
imp 722 729
imp 730 89
= 7 381
imp 732 89
all 733
imp 734 89
* 1 381
+ 736 5
= 512 737
imp 738 89
all 739
imp 740 89
imp 741 89
imp 735 742
imp 743 89
= 665 364
imp 745 89
all 746
imp 747 89
* 283 690
s 749
= 169 750
imp 751 89
all 752
imp 753 89
v n9
* 1 750
+ 756 17
= 755 757
imp 758 89
all 759
imp 760 89
imp 761 89
imp 754 762
imp 763 89
* 283 512
s 765
= 7 766
imp 767 89
all 768
imp 769 89
* 1 766
+ 771 5
= 519 772
imp 773 89
all 774
imp 775 89
imp 776 89
imp 770 777
imp 778 89
s 18
+ 780 1
s 283
* 782 690
s 783
= 781 784
imp 785 89
all 786
imp 787 89
* 1 784
+ 789 18
= 755 790
imp 791 89
all 792
imp 793 89
imp 794 89
imp 788 795
imp 796 89
imp 779 797
imp 764 798
imp 748 799
all 800
all 801
all 802
= 169 127
imp 804 89
all 805
imp 806 89
imp 744 229
imp 807 808
all 809
all 810
imp 811 108
imp 803 812
imp 744 813
imp 731 814
all 815
all 816
all 817
all 818
all 819
all 820
hyp
mp 716 822 822
mp 821 823 822
intro 824
intro 825
imp 699 108
all 827
imp 264 828
all 829
imp 779 121
= 25 17
imp 832 89
all 833
imp 834 89
spec 829 5 822
spec 92 5 822
mp 835 836 837
spec 831 1 838
mp 744 839 822
intro 840
s 168
* 842 519
s 843
= 7 844
imp 845 89
all 846
imp 847 89
* 1 844
+ 849 5
= 690 850
imp 851 89
all 852
imp 853 89
imp 854 89
imp 848 855
imp 856 89
imp 857 186
all 858
imp 423 859
imp 829 860
all 861
= 2 17
imp 863 89
all 864
imp 865 89
* 51 512
s 867
= 7 868
imp 869 89
all 870
imp 871 89
* 1 868
+ 873 5
= 519 874
imp 875 89
all 876
imp 877 89
imp 878 89
imp 872 879
imp 880 89
imp 881 97
all 882
imp 866 883
ind 829
spec 97 1 822
intro 886
gen 887
intro 888
mp 884 885 889
= 7 750
imp 891 89
all 892
imp 893 89
+ 756 5
= 755 895
imp 896 89
all 897
imp 898 89
imp 899 89
imp 894 900
imp 901 89
imp 902 89
all 903
* 168 755
s 905
= 7 906
imp 907 89
all 908
imp 909 89
v n10
* 1 906
+ 912 5
= 911 913
imp 914 89
all 915
imp 916 89
imp 917 89
imp 910 918
imp 919 89
imp 920 89
all 921
imp 922 89
v n11
= 924 318
imp 925 89
all 926
imp 927 89
imp 928 89
imp 307 929
imp 930 89
imp 931 89
all 932
imp 933 89
all 934
spec 335 519 822
spec 935 512 936
spec 923 5 937
= 665 17
imp 939 89
all 940
imp 941 89
* 561 519
s 943
= 7 944
imp 945 89
all 946
imp 947 89
* 1 944
+ 949 5
= 690 950
imp 951 89
all 952
imp 953 89
imp 954 89
imp 948 955
imp 956 89
imp 957 89
all 958
* 168 690
s 960
= 7 961
imp 962 89
all 963
imp 964 89
* 1 961
+ 966 5
= 755 967
imp 968 89
all 969
imp 970 89
imp 971 89
imp 965 972
imp 973 89
imp 974 89
all 975
imp 976 89
= 911 318
imp 978 89
all 979
imp 980 89
imp 981 89
imp 307 982
imp 983 89
imp 984 89
all 985
imp 986 89
all 987
spec 335 512 822
spec 988 364 989
spec 977 17 990
= 562 112
imp 992 89
all 993
imp 994 89
+ 563 1
= 996 5
imp 997 89
all 998
imp 999 89
s 561
* 1001 755
s 1002
= 665 1003
imp 1004 89
all 1005
imp 1006 89
* 1 1003
+ 1008 112
= 911 1009
imp 1010 89
all 1011
imp 1012 89
imp 1013 89
imp 1007 1014
imp 1015 89
= 781 1003
imp 1017 89
all 1018
imp 1019 89
+ 1008 18
= 911 1021
imp 1022 89
all 1023
imp 1024 89
imp 1025 89
imp 1020 1026
imp 1027 89
+ 112 17
s 1029
+ 1030 1
s 563
* 1032 911
s 1033
= 1031 1034
imp 1035 89
all 1036
imp 1037 89
* 1 1034
+ 1039 1029
= 924 1040
imp 1041 89
all 1042
imp 1043 89
imp 1044 89
imp 1038 1045
imp 1046 89
= 7 1034
imp 1048 89
all 1049
imp 1050 89
+ 1039 5
= 924 1052
imp 1053 89
all 1054
imp 1055 89
imp 1056 89
imp 1051 1057
imp 1058 89
= 18 1
imp 1059 1060
imp 1047 1061
s 512
s 1063
* 1064 924
s 1065
= 169 1066
imp 1067 89
all 1068
imp 1069 89
v n12
* 1 1066
+ 1072 17
= 1071 1073
imp 1074 89
all 1075
imp 1076 89
imp 1077 89
imp 1070 1078
imp 1079 89
= 7 1066
imp 1081 89
all 1082
imp 1083 89
+ 1072 5
= 1071 1085
imp 1086 89
all 1087
imp 1088 89
imp 1089 89
imp 1084 1090
imp 1091 89
imp 1092 104
imp 1080 1093
all 1094
* 283 1071
s 1096
= 169 1097
imp 1098 89
all 1099
imp 1100 89
v n13
* 1 1097
+ 1103 17
= 1102 1104
imp 1105 89
all 1106
imp 1107 89
imp 1108 89
imp 1101 1109
imp 1110 89
= 7 1097
imp 1112 89
all 1113
imp 1114 89
+ 1103 5
= 1102 1116
imp 1117 89
all 1118
imp 1119 89
imp 1120 89
imp 1115 1121
imp 1122 89
imp 1123 104
imp 1111 1124
all 1125
all 1126
v n14
= 1128 462
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
imp 460 1133
imp 1134 89
= 1128 617
imp 1136 89
all 1137
imp 1138 89
imp 1139 89
imp 616 1140
imp 1141 89
imp 1142 104
imp 1135 1143
all 1144
all 1145
all 1146
spec 630 755 822
spec 1147 690 1148
spec 1127 283 1149
spec 1095 8 1150
spec 1062 17 1151
* 561 755
s 1153
= 169 1154
imp 1155 89
all 1156
imp 1157 89
* 1 1154
+ 1159 17
= 911 1160
imp 1161 89
all 1162
imp 1163 89
imp 1164 89
imp 1158 1165
imp 1166 89
= 562 512
imp 1168 89
all 1169
imp 1170 89
= 996 519
imp 1172 89
all 1173
imp 1174 89
* 563 911
s 1176
= 665 1177
imp 1178 89
all 1179
imp 1180 89
* 1 1177
+ 1182 112
= 924 1183
imp 1184 89
all 1185
imp 1186 89
imp 1187 89
imp 1181 1188
imp 1189 89
* 563 690
s 1191
= 7 1192
imp 1193 89
all 1194
imp 1195 89
* 1 1192
+ 1197 5
= 755 1198
imp 1199 89
all 1200
imp 1201 89
imp 1202 89
imp 1196 1203
imp 1204 89
s 135
+ 1206 1
= 1207 1034
imp 1208 89
all 1209
imp 1210 89
+ 1039 135
= 924 1212
imp 1213 89
all 1214
imp 1215 89
imp 1216 89
imp 1211 1217
imp 1218 89
imp 1205 1219
imp 1190 1220
imp 1175 1221
+ 1063 1
= 1223 690
imp 1224 89
all 1225
imp 1226 89
* 1063 924
s 1228
= 169 1229
imp 1230 89
all 1231
imp 1232 89
* 1 1229
+ 1234 17
= 1071 1235
imp 1236 89
all 1237
imp 1238 89
imp 1239 89
imp 1233 1240
imp 1241 89
* 1063 755
s 1243
= 7 1244
imp 1245 89
all 1246
imp 1247 89
* 1 1244
+ 1249 5
= 911 1250
imp 1251 89
all 1252
imp 1253 89
imp 1254 89
imp 1248 1255
imp 1256 89
= 781 1066
imp 1258 89
all 1259
imp 1260 89
+ 1072 18
= 1071 1262
imp 1263 89
all 1264
imp 1265 89
imp 1266 89
imp 1261 1267
imp 1268 89
imp 1257 1269
imp 1242 1270
imp 1227 1271
all 1272
= 665 755
imp 1274 89
all 1275
imp 1276 89
* 283 911
s 1278
= 7 1279
imp 1280 89
all 1281
imp 1282 89
* 1 1279
+ 1284 5
= 924 1285
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
imp 1283 1290
imp 1291 89
* 782 1071
s 1293
= 781 1294
imp 1295 89
all 1296
imp 1297 89
* 1 1294
+ 1299 18
= 1102 1300
imp 1301 89
all 1302
imp 1303 89
imp 1304 89
imp 1298 1305
imp 1306 89
imp 1292 1307
imp 1111 1308
imp 1277 1309
all 1310
all 1311
spec 1312 112 822
spec 1273 5 1313
spec 1222 1 1314
mp 1171 1315 822
mp 1167 1316 822
mp 957 1317 822
mp 1028 1152 1318
mp 1016 1319 822
+ 127 51
+ 1321 1
= 1322 18
imp 1323 89
all 1324
imp 1325 89
= 562 1321
imp 1327 89
all 1328
imp 1329 89
+ 364 51
= 996 1331
imp 1332 89
all 1333
imp 1334 89
+ 1331 1
= 1336 5
imp 1337 89
all 1338
imp 1339 89
imp 1340 1000
imp 1335 1341
= 1223 17
imp 1343 89
all 1344
imp 1345 89
= 1223 5
imp 1347 89
all 1348
imp 1349 89
imp 108 1350
imp 1346 1351
all 1352
+ 112 51
spec 125 283 822
spec 1353 1354 1355
spec 1342 8 1356
= 283 1354
= 561 1
imp 1359 1000
spec 110 283 822
spec 1360 1354 1361
+ 51 112
= 1 1321
+ 1 127
= 128 1365
spec 15 112 822
spec 1366 51 1367
refl 1354
law 1369
subst 1364 1354 1363 1368 1370
= 1321 1
+ 112 0
s 1373
+ 127 0
s 1375
= 1376 193
add0 112
law 1378
refl 1374
law 1380
subst 1377 1373 112 1379 1381
addS 112 0
law 1383
subst 1372 1374 283 1382 1384
subst 1364 1354 283 1385 1370
subst 1359 1354 1363 1368 1386
subst 1359 1363 1354 1371 1387
mp 1358 1362 1388
mp 1330 1357 1389
= 19 18
imp 1391 89
all 1392
imp 1393 89
= 1336 1029
imp 1395 89
all 1396
imp 1397 89
+ 1029 1
= 1399 5
imp 1400 89
all 1401
imp 1402 89
imp 1403 1340
imp 1398 1404
+ 512 51
+ 1406 1
= 1407 17
imp 1408 89
all 1409
imp 1410 89
= 1407 5
imp 1412 89
all 1413
imp 1414 89
imp 108 1415
imp 1411 1416
all 1417
spec 125 1354 822
spec 1418 8 1419
spec 1405 8 1420
= 128 17
imp 1422 89
all 1423
imp 1424 89
+ 364 1
= 1426 112
imp 1427 89
all 1428
imp 1429 89
= 1336 135
imp 1431 89
all 1432
imp 1433 89
imp 229 1434
imp 1430 1435
+ 512 1
= 1437 127
imp 1438 89
all 1439
imp 1440 89
+ 512 17
+ 1442 1
+ 127 5
= 1443 1444
imp 1445 89
all 1446
imp 1447 89
imp 108 1448
imp 1441 1449
all 1450
+ 519 1
= 1452 112
imp 1453 89
all 1454
imp 1455 89
+ 519 17
+ 1457 1
= 1458 135
imp 1459 89
all 1460
imp 1461 89
imp 108 1462
imp 1456 1463
all 1464
all 1465
spec 144 112 822
spec 1466 5 1467
spec 1451 51 1468
spec 1436 1 1469
= 7 1177
imp 1471 89
all 1472
imp 1473 89
+ 1182 5
= 924 1475
imp 1476 89
all 1477
imp 1478 89
imp 1479 89
imp 1474 1480
imp 1481 89
= 1426 5
imp 1483 89
all 1484
imp 1485 89
imp 1482 1486
= 128 512
imp 1488 89
all 1489
imp 1490 89
= 128 561
imp 1492 89
all 1493
imp 1494 89
= 1426 563
imp 1496 89
all 1497
imp 1498 89
imp 1000 1486
imp 1499 1500
= 1437 17
imp 1502 89
all 1503
imp 1504 89
= 1437 5
imp 1506 89
all 1507
imp 1508 89
imp 108 1509
imp 1505 1510
all 1511
spec 125 112 822
spec 1512 283 1513
spec 1501 364 1514
spec 102 112 822
mp 1495 1515 1516
mp 1171 1517 822
mp 1491 822 1518
spec 1487 5 1519
mp 1167 1520 822
mp 1425 1470 1521
imp 1205 229
imp 1175 1523
= 169 690
imp 1525 89
all 1526
imp 1527 89
imp 920 229
imp 1528 1529
all 1530
spec 1531 112 822
spec 1524 1 1532
mp 1171 1533 822
mp 957 1534 822
mp 229 1522 1535
mp 1326 1421 1536
= 8 8
imp 1060 1403
spec 110 8 822
spec 1539 8 1540
refl 8
law 1542
mp 1538 1541 1543
mp 1394 1537 1544
mp 1326 1390 1545
subst 1000 8 17 1320 1546
mp 995 822 1547
intro 1548
gen 1549
mp 959 991 1550
intro 1551
dne 1552
mp 942 822 1553
intro 1554
gen 1555
mp 904 938 1556
intro 1557
dne 1558
intro 1559
gen 1560
intro 1561
intro 1562
gen 1563
mp 862 890 1564
mp 830 841 1565
intro 1566
intro 1567
intro 1568
intro 1569
gen 1570
gen 1571
gen 1572
gen 1573
gen 1574
gen 1575
mp 821 826 1576
intro 1577
imp 363 268
imp 229 1579
all 1580
+ 364 17
+ 1582 1
= 1583 5
imp 1584 89
all 1585
imp 1586 89
imp 1587 89
imp 1581 1588
imp 1589 89
imp 1590 89
imp 229 1591
imp 1592 89
imp 1593 89
all 1594
+ 512 112
+ 1596 1
= 1597 5
imp 1598 89
all 1599
imp 1600 89
imp 1601 89
imp 271 1602
imp 1603 89
imp 1604 89
imp 229 1605
imp 1606 89
imp 1607 89
all 1608
imp 1609 89
spec 281 113 822
spec 1610 5 1611
* 563 5
s 1613
= 562 1614
imp 1615 89
all 1616
imp 1617 89
* 1 1614
+ 1619 127
= 17 1620
imp 1621 89
all 1622
imp 1623 89
imp 1624 89
imp 1618 1625
imp 1626 89
= 169 519
imp 1628 89
all 1629
imp 1630 89
imp 974 325
imp 1631 1632
all 1633
all 1634
imp 1635 89
imp 1627 1636
imp 1637 89
imp 1638 89
all 1639
imp 1640 89
imp 1641 89
all 1642
imp 1643 89
imp 699 650
imp 683 1645
all 1646
all 1647
imp 1648 89
all 1649
= 8 364
imp 1651 89
all 1652
imp 1653 89
imp 1654 268
imp 229 1655
all 1656
imp 974 650
imp 1631 1658
all 1659
all 1660
imp 1661 89
all 1662
imp 1663 89
imp 1509 1664
imp 1657 1665
imp 229 1666
= 1452 5
imp 1668 89
all 1669
imp 1670 89
imp 920 650
imp 511 1672
all 1673
all 1674
imp 1675 89
all 1676
imp 1677 89
imp 1671 1678
imp 271 1679
imp 229 1680
all 1681
+ 690 1
= 1683 5
imp 1684 89
all 1685
imp 1686 89
= 924 521
imp 1688 89
all 1689
imp 1690 89
imp 1691 89
imp 518 1692
imp 1693 89
imp 1694 650
imp 511 1695
all 1696
all 1697
imp 1698 89
all 1699
imp 1700 89
imp 1687 1701
imp 271 1702
imp 229 1703
all 1704
all 1705
spec 663 127 822
spec 1706 112 1707
spec 1682 17 1708
spec 1667 1 1709
mp 229 1710 822
mp 1581 1711 822
= 1426 1582
imp 1713 89
all 1714
imp 1715 89
= 1437 1596
imp 1717 89
all 1718
imp 1719 89
imp 1601 1509
imp 1720 1721
= 1452 17
imp 1723 89
all 1724
imp 1725 89
imp 108 1671
imp 1726 1727
all 1728
spec 125 127 822
spec 1729 1444 1730
spec 1722 1 1731
= 1444 1444
spec 1714 5 822
refl 1444
law 1735
mp 1733 1734 1736
intro 1737
mp 1716 1732 1738
mp 1587 1739 822
mp 1486 1712 1740
* 1063 5
s 1742
= 996 1743
imp 1744 89
all 1745
imp 1746 89
* 1 1743
+ 1748 364
= 17 1749
imp 1750 89
all 1751
imp 1752 89
imp 1753 89
imp 1747 1754
imp 1755 89
imp 920 325
imp 1528 1757
all 1758
all 1759
imp 1760 89
imp 1756 1761
imp 1762 89
imp 1763 89
all 1764
imp 1765 89
imp 1766 89
all 1767
imp 1768 89
* 563 112
s 1770
= 562 1771
imp 1772 89
all 1773
imp 1774 89
* 1 1771
+ 1776 127
= 5 1777
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
imp 1775 1782
imp 1783 89
= 127 737
imp 1785 89
all 1786
imp 1787 89
imp 1788 89
imp 735 1789
imp 1790 89
= 112 737
imp 1792 89
all 1793
imp 1794 89
imp 1795 89
imp 735 1796
imp 1797 89
imp 1791 1798
imp 1631 1799
all 1800
all 1801
imp 1802 89
imp 1784 1803
imp 1804 89
imp 1805 89
all 1806
imp 1654 416
imp 229 1808
all 1809
= 8 512
imp 1811 89
all 1812
imp 1813 89
imp 1814 497
imp 229 1815
all 1816
* 1063 127
s 1818
= 169 1819
imp 1820 89
all 1821
imp 1822 89
* 1 1819
+ 1824 17
= 5 1825
imp 1826 89
all 1827
imp 1828 89
imp 1829 89
imp 1823 1830
imp 1831 89
= 364 521
imp 1833 89
all 1834
imp 1835 89
imp 1836 89
imp 518 1837
imp 1838 89
imp 1839 535
imp 1528 1840
all 1841
all 1842
imp 1843 89
imp 1832 1844
imp 1845 89
imp 1846 89
all 1847
imp 1848 89
imp 264 1849
imp 1817 1850
imp 493 1851
imp 264 368
imp 229 1853
all 1854
= 169 384
imp 1856 89
all 1857
imp 1858 89
* 1 384
+ 1860 17
= 5 1861
imp 1862 89
all 1863
imp 1864 89
imp 1865 89
imp 1859 1866
imp 1867 89
= 512 692
imp 1869 89
all 1870
imp 1871 89
imp 1872 89
imp 689 1873
imp 1874 89
= 112 692
imp 1876 89
all 1877
imp 1878 89
imp 1879 89
imp 689 1880
imp 1881 89
imp 1875 1882
imp 511 1883
all 1884
all 1885
imp 1886 89
imp 1868 1887
imp 1888 89
imp 1889 89
all 1890
imp 1891 89
imp 363 1892
imp 1855 1893
imp 359 1894
all 1895
spec 551 1 822
spec 550 5 1897
spec 1896 112 1898
spec 1852 17 1899
mp 225 1900 822
mp 1810 1901 822
= 1597 17
imp 1903 89
all 1904
imp 1905 89
= 113 1596
imp 1907 89
all 1908
imp 1909 89
+ 519 127
= 128 1911
imp 1912 89
all 1913
imp 1914 89
+ 1911 1
= 1916 5
imp 1917 89
all 1918
imp 1919 89
imp 1920 635
imp 1915 1921
= 1426 17
imp 1923 89
all 1924
imp 1925 89
imp 108 1486
imp 1926 1927
all 1928
spec 125 17 822
spec 1929 1582 1930
spec 1922 5 1931
+ 17 364
= 1933 1582
spec 1908 364 822
+ 1 112
= 113 1936
spec 15 17 822
spec 1937 364 1938
mp 1934 1935 1939
intro 1940
mp 1910 1932 1941
mp 1906 1942 822
mp 117 1902 1943
s 519
* 1945 5
s 1946
= 1223 1947
imp 1948 89
all 1949
imp 1950 89
* 1 1947
+ 1952 512
= 17 1953
imp 1954 89
all 1955
imp 1956 89
imp 1957 89
imp 1951 1958
imp 1959 89
= 169 755
imp 1961 89
all 1962
imp 1963 89
* 168 911
s 1965
= 7 1966
imp 1967 89
all 1968
imp 1969 89
* 1 1966
+ 1971 5
= 924 1972
imp 1973 89
all 1974
imp 1975 89
imp 1976 89
imp 1970 1977
imp 1978 89
imp 1979 325
imp 1964 1980
all 1981
all 1982
imp 1983 89
imp 1960 1984
imp 1985 89
imp 1986 89
all 1987
imp 1988 89
imp 1989 89
all 1990
imp 1991 89
spec 1990 1 822
imp 974 1798
imp 1631 1994
all 1995
all 1996
imp 1997 89
imp 1784 1998
imp 1999 89
spec 1764 17 822
mp 1784 822 822
= 665 690
imp 2003 89
all 2004
imp 2005 89
= 364 772
imp 2007 89
all 2008
imp 2009 89
imp 2010 89
imp 770 2011
imp 2012 89
= 127 772
imp 2014 89
all 2015
imp 2016 89
imp 2017 89
imp 770 2018
imp 2019 89
imp 2013 2020
imp 2006 2021
= 364 692
imp 2023 89
all 2024
imp 2025 89
imp 2026 89
imp 689 2027
imp 2028 89
imp 1875 2029
imp 1964 2030
all 2031
spec 2032 5 822
spec 2022 1 2033
mp 1631 2034 822
* 283 755
s 2036
= 7 2037
imp 2038 89
all 2039
imp 2040 89
* 1 2037
+ 2042 5
= 911 2043
imp 2044 89
all 2045
imp 2046 89
imp 2047 89
imp 2041 2048
imp 2049 89
imp 2050 2013
imp 2006 2051
imp 1979 1875
imp 1964 2053
all 2054
spec 2055 5 822
spec 2052 1 2056
mp 1631 2057 822
mp 974 2058 822
mp 1791 2035 2059
intro 2060
intro 2061
gen 2062
gen 2063
mp 1997 2002 2064
intro 2065
mp 2000 2001 2066
intro 2067
mp 1766 1993 2068
intro 2069
intro 2070
mp 1802 822 822
intro 2072
intro 2073
mp 1804 822 2074
intro 2075
dne 2076
mp 1802 2071 2077
intro 2078
intro 2002
intro 2080
mp 1804 822 2081
intro 2082
dne 2083
mp 1784 2079 2084
intro 2085
mp 1805 2086 822
mp 1992 822 2087
intro 2088
gen 2089
mp 1807 1944 2090
intro 2091
dne 2092
mp 1769 822 2093
intro 2094
gen 2095
mp 1650 1741 2096
intro 2097
dne 2098
intro 2099
mp 1587 822 822
intro 2101
intro 2102
mp 1589 822 2103
intro 2104
dne 2105
mp 1587 2100 2106
intro 2107
mp 1581 822 822
intro 2109
intro 2110
mp 1589 822 2111
intro 2112
dne 2113
mp 1581 2108 2114
intro 2115
mp 1590 822 822
intro 2117
intro 2118
mp 1592 822 2119
intro 2120
dne 2121
mp 1590 2116 2122
intro 2123
mp 229 822 822
intro 2125
intro 2126
mp 1592 822 2127
intro 2128
dne 2129
mp 229 2124 2130
intro 2131
mp 1593 2132 822
mp 1644 822 2133
intro 2134
gen 2135
mp 1595 1612 2136
intro 2137
dne 2138
gen 2139
gen 2140
gen 2141
gen 2142
mp 716 1578 2143
intro 2144
imp 699 1798
imp 807 2146
all 2147
all 2148
imp 2149 89
all 2150
imp 2151 89
imp 264 2152
all 2153
spec 2153 5 822
mp 835 2155 837
intro 2156
= 169 561
imp 2158 89
all 2159
imp 2160 89
imp 2161 2146
all 2162
all 2163
imp 2164 89
all 2165
imp 2166 89
imp 423 2167
imp 2153 2168
all 2169
= 169 0
imp 2171 89
all 2172
imp 2173 89
imp 2174 651
all 2175
all 2176
imp 2177 89
all 2178
imp 2179 89
imp 866 2180
ind 2153
= 0 318
imp 2183 89
all 2184
imp 2185 89
imp 2186 89
imp 307 2187
imp 2188 89
imp 744 2189
imp 2174 2190
all 2191
all 2192
spec 2178 0 822
= 169 17
imp 2195 89
all 2196
imp 2197 89
spec 181 5 822
= 665 0
imp 2200 89
all 2201
imp 2202 89
= 665 5
imp 2204 89
all 2205
imp 2206 89
imp 97 2207
imp 2203 2208
= 562 17
imp 2210 89
all 2211
imp 2212 89
= 562 5
imp 2214 89
all 2215
imp 2216 89
imp 108 2217
imp 2213 2218
all 2219
spec 125 6 822
spec 2220 0 2221
spec 2209 5 2222
mp 2174 2223 822
spec 97 5 822
mp 866 2224 2225
mp 2198 2199 2226
intro 2227
dne 2228
intro 2229
intro 2230
gen 2231
gen 2232
mp 2193 2194 2233
intro 2234
intro 2235
mp 2181 2182 2236
mp 264 822 822
= 169 563
imp 2239 89
all 2240
imp 2241 89
imp 974 535
imp 2242 2243
all 2244
all 2245
imp 2246 89
all 2247
imp 2248 89
imp 779 89
all 2250
imp 699 89
all 2252
imp 2253 89
= 755 318
imp 2255 89
all 2256
imp 2257 89
imp 2258 89
imp 307 2259
imp 2260 89
imp 2261 89
all 2262
imp 2263 89
all 2264
spec 335 364 822
spec 2265 127 2266
spec 2254 5 2267
= 169 1063
imp 2269 89
all 2270
imp 2271 89
imp 920 1882
imp 2272 2273
all 2274
all 2275
imp 2276 89
all 2277
imp 2278 89
* 561 364
s 2280
= 169 2281
imp 2282 89
all 2283
imp 2284 89
* 1 2281
+ 2286 17
= 5 2287
imp 2288 89
all 2289
imp 2290 89
imp 2291 89
imp 2285 2292
imp 2293 89
imp 2029 1882
imp 683 2295
all 2296
all 2297
imp 2298 89
imp 2294 2299
imp 2300 89
imp 2301 89
all 2302
= 216 364
imp 2304 89
all 2305
imp 2306 89
= 59 512
imp 2308 89
all 2309
imp 2310 89
imp 1654 2311
imp 229 2312
all 2313
* 563 512
s 2315
= 169 2316
imp 2317 89
all 2318
imp 2319 89
* 1 2316
+ 2321 17
= 5 2322
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
imp 2320 2327
imp 2328 89
= 512 967
imp 2330 89
all 2331
imp 2332 89
imp 2333 89
imp 965 2334
imp 2335 89
= 112 967
imp 2337 89
all 2338
imp 2339 89
imp 2340 89
imp 965 2341
imp 2342 89
imp 2336 2343
imp 1631 2344
all 2345
all 2346
imp 2347 89
imp 2329 2348
imp 2349 89
imp 2350 89
all 2351
imp 2352 89
imp 1654 2353
imp 2314 2354
imp 2307 2355
= 216 512
imp 2357 89
all 2358
imp 2359 89
= 59 519
imp 2361 89
all 2362
imp 2363 89
imp 264 2364
imp 229 2365
all 2366
* 283 519
s 2368
= 169 2369
imp 2370 89
all 2371
imp 2372 89
* 1 2369
+ 2374 17
= 5 2375
imp 2376 89
all 2377
imp 2378 89
imp 2379 89
imp 2373 2380
imp 2381 89
= 519 913
imp 2383 89
all 2384
imp 2385 89
imp 2386 89
imp 910 2387
imp 2388 89
= 112 913
imp 2390 89
all 2391
imp 2392 89
imp 2393 89
imp 910 2394
imp 2395 89
imp 2389 2396
imp 511 2397
all 2398
all 2399
imp 2400 89
imp 2382 2401
imp 2402 89
imp 2403 89
all 2404
imp 2405 89
imp 1814 2406
imp 2367 2407
imp 2360 2408
all 2409
= 690 521
imp 2411 89
all 2412
imp 2413 89
imp 2414 89
imp 518 2415
imp 2416 89
imp 2417 535
imp 511 2418
all 2419
all 2420
imp 2421 89
imp 507 2422
imp 2423 89
imp 2424 89
all 2425
imp 2426 89
imp 264 2427
imp 500 2428
imp 493 2429
all 2430
all 2431
spec 551 5 822
spec 2432 112 2433
spec 2410 17 2434
spec 2356 1 2435
mp 359 2436 822
= 8 519
imp 2438 89
all 2439
imp 2440 89
imp 2441 2311
imp 229 2442
spec 2443 1 822
mp 229 2444 822
= 25 364
imp 2446 89
all 2447
imp 2448 89
imp 1486 108
imp 2449 2450
spec 125 1 822
spec 124 112 2452
spec 2451 364 2453
mp 363 2454 822
mp 1491 2455 822
mp 1814 2445 2456
intro 2457
intro 2458
gen 2459
mp 371 2437 2460
= 1452 127
imp 2462 89
all 2463
imp 2464 89
= 25 690
imp 2466 89
all 2467
imp 2468 89
imp 1687 108
imp 2469 2470
spec 124 512 2452
spec 2471 112 2472
= 8 690
imp 2474 89
all 2475
imp 2476 89
imp 957 2477
= 8 755
imp 2479 89
all 2480
imp 2481 89
imp 974 2482
all 2483
= 8 911
imp 2485 89
all 2486
imp 2487 89
imp 984 2488
all 2489
all 2490
spec 556 512 822
spec 2491 364 2492
spec 2484 17 2493
spec 2478 1 2494
mp 779 2495 822
mp 2441 2473 2496
mp 2465 2497 822
mp 363 2461 2498
= 169 1945
imp 2500 89
all 2501
imp 2502 89
imp 1979 2343
imp 2503 2504
all 2505
all 2506
imp 2507 89
all 2508
imp 2509 89
spec 2508 1 822
= 5 364
imp 2512 89
= 665 519
imp 2514 89
all 2515
imp 2516 89
= 512 895
imp 2518 89
all 2519
imp 2520 89
imp 2521 89
imp 894 2522
imp 2523 89
= 127 895
imp 2525 89
all 2526
imp 2527 89
imp 2528 89
imp 894 2529
imp 2530 89
imp 2524 2531
imp 2517 2532
= 364 913
imp 2534 89
all 2535
imp 2536 89
imp 2537 89
imp 910 2538
imp 2539 89
imp 2389 2540
imp 1528 2541
all 2542
spec 2543 5 822
spec 2533 1 2544
mp 683 2545 822
imp 1292 2524
imp 2517 2547
* 168 924
s 2549
= 7 2550
imp 2551 89
all 2552
imp 2553 89
* 1 2550
+ 2555 5
= 1071 2556
imp 2557 89
all 2558
imp 2559 89
imp 2560 89
imp 2554 2561
imp 2562 89
imp 2563 2389
imp 1528 2564
all 2565
spec 2566 5 822
spec 2548 1 2567
mp 683 2568 822
mp 920 2569 822
mp 2029 2546 2570
intro 2571
= 25 512
imp 2573 89
all 2574
imp 2575 89
= 17 1
imp 2577 89
imp 2578 2207
imp 121 2579
spec 210 5 822
spec 2580 364 2581
= 665 6
imp 2583 89
all 2584
imp 2585 89
imp 2586 121
spec 252 5 822
spec 2587 364 2588
mp 2272 2589 822
mp 2576 2582 2590
mp 2513 2591 822
mp 683 2572 2592
mp 1882 822 2593
intro 2594
* 6 690
s 2596
= 169 2597
imp 2598 89
all 2599
imp 2600 89
* 1 2597
+ 2602 17
= 127 2603
imp 2604 89
all 2605
imp 2606 89
imp 2607 89
imp 2601 2608
imp 2609 89
= 1 17
refl 5
law 2612
subst 2611 5 364 822 2613
* 1945 690
s 2615
= 7 2616
imp 2617 89
all 2618
imp 2619 89
* 1 2616
+ 2621 5
= 127 2622
imp 2623 89
all 2624
imp 2625 89
imp 2626 89
imp 2620 2627
imp 2628 89
= 562 1244
imp 2630 89
all 2631
imp 2632 89
+ 1249 127
= 911 2634
imp 2635 89
all 2636
imp 2637 89
imp 2638 89
imp 2633 2639
imp 2640 89
* 1945 911
s 2642
= 996 2643
imp 2644 89
all 2645
imp 2646 89
* 1 2643
+ 2648 364
= 924 2649
imp 2650 89
all 2651
imp 2652 89
imp 2653 89
imp 2647 2654
imp 2655 89
= 7 2643
imp 2657 89
all 2658
imp 2659 89
+ 2648 5
= 924 2661
imp 2662 89
all 2663
imp 2664 89
imp 2665 89
imp 2660 2666
imp 2667 89
= 127 1
imp 2668 2669
imp 2656 2670
s 690
* 2672 924
s 2673
= 169 2674
imp 2675 89
all 2676
imp 2677 89
* 1 2674
+ 2679 17
= 1071 2680
imp 2681 89
all 2682
imp 2683 89
imp 2684 89
imp 2678 2685
imp 2686 89
= 7 2674
imp 2688 89
all 2689
imp 2690 89
+ 2679 5
= 1071 2692
imp 2693 89
all 2694
imp 2695 89
imp 2696 89
imp 2691 2697
imp 2698 89
imp 2699 104
imp 2687 2700
all 2701
spec 1127 364 1149
spec 2702 112 2703
spec 2671 1 2704
mp 2641 2705 822
mp 1257 2706 822
subst 2629 112 1 2707 822
intro 2708
* 6 911
s 2710
= 169 2711
imp 2712 89
all 2713
imp 2714 89
* 1 2711
+ 2716 17
= 924 2717
imp 2718 89
all 2719
imp 2720 89
imp 2721 89
imp 2715 2722
imp 2723 89
= 1 512
refl 364
law 2726
subst 2725 364 5 2614 2727
subst 2724 5 364 2728 822
mp 1257 2709 2729
subst 2610 364 5 2614 2730
mp 1882 822 2731
intro 2732
mp 2513 2595 2733
intro 2734
dne 2735
intro 2736
intro 2737
gen 2738
gen 2739
mp 2276 2511 2740
intro 2741
intro 2742
mp 2298 822 822
intro 2744
intro 2745
mp 2300 822 2746
intro 2747
dne 2748
mp 2298 2743 2749
intro 2750
mp 2294 822 822
intro 2752
intro 2753
mp 2300 822 2754
intro 2755
dne 2756
mp 2294 2751 2757
intro 2758
mp 2301 2759 822
mp 2510 822 2760
intro 2761
gen 2762
mp 2303 2499 2763
intro 2764
dne 2765
mp 2279 822 2766
intro 2767
gen 2768
mp 2251 2268 2769
intro 2770
dne 2771
mp 2249 822 2772
intro 2773
gen 2774
mp 2151 2238 2775
intro 2776
dne 2777
intro 2778
= 25 168
imp 2780 89
all 2781
imp 2782 89
imp 186 108
imp 2783 2784
spec 124 193 2452
spec 2785 17 2786
spec 102 1 822
mp 102 2787 2788
mp 423 2789 822
mp 264 2779 2790
intro 2791
intro 2792
gen 2793
mp 2170 2237 2794
mp 2154 2157 2795
intro 2796
intro 2797
intro 2798
gen 2799
gen 2800
gen 2801
gen 2802
mp 664 2145 2803
intro 2804
+ 470 5
= 2806 364
imp 2807 89
all 2808
imp 2809 89
imp 2810 89
imp 616 2811
imp 2812 89
+ 470 17
= 2814 364
imp 2815 89
all 2816
imp 2817 89
imp 2818 89
imp 460 2819
imp 2820 89
= 665 2281
imp 2822 89
all 2823
imp 2824 89
* 2281 1
+ 2826 112
= 2827 512
imp 2828 89
all 2829
imp 2830 89
imp 2831 89
imp 2825 2832
imp 2833 89
= 7 2281
imp 2835 89
all 2836
imp 2837 89
+ 2826 5
= 2839 512
imp 2840 89
all 2841
imp 2842 89
imp 2843 89
imp 2838 2844
imp 2845 89
imp 2846 2577
imp 2834 2847
* 2316 1
+ 2849 17
= 2850 519
imp 2851 89
all 2852
imp 2853 89
imp 2854 89
imp 2320 2855
imp 2856 89
= 7 2316
imp 2858 89
all 2859
imp 2860 89
+ 2849 5
= 2862 519
imp 2863 89
all 2864
imp 2865 89
imp 2866 89
imp 2861 2867
imp 2868 89
imp 2869 104
imp 2857 2870
all 2871
= 587 690
imp 2873 89
all 2874
imp 2875 89
imp 2876 89
imp 586 2877
imp 2878 89
= 289 690
imp 2880 89
all 2881
imp 2882 89
imp 2883 89
imp 287 2884
imp 2885 89
imp 2886 104
imp 2879 2887
all 2888
all 2889
spec 606 127 822
spec 2890 302 2891
spec 2872 5 2892
spec 2848 1 2893
+ 2286 5
= 512 2895
imp 2896 89
all 2897
imp 2898 89
imp 2899 89
imp 2838 2900
imp 2901 89
imp 2902 2846
* 514 1
+ 2904 5
= 2905 519
imp 2906 89
all 2907
imp 2908 89
imp 2909 89
imp 518 2910
imp 2911 89
imp 528 2912
all 2913
= 690 318
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
imp 307 2919
imp 2920 89
= 309 690
imp 2922 89
all 2923
imp 2924 89
imp 2925 89
imp 307 2926
imp 2927 89
imp 2921 2928
all 2929
all 2930
spec 611 127 822
spec 2931 112 2932
spec 2914 17 2933
spec 2903 5 2934
mp 469 2935 822
mp 2821 2894 2936
spec 2903 1 2934
mp 624 2938 822
mp 2813 2937 2939
intro 2940
intro 2941
gen 2942
gen 2943
gen 2944
gen 2945
gen 2946
mp 631 2805 2947
intro 2948
mp 307 822 822
intro 2950
intro 2951
mp 324 822 2952
intro 2953
dne 2954
mp 307 822 2955
mp 322 822 822
intro 2957
intro 2958
mp 324 822 2959
intro 2960
dne 2961
spec 2816 1 822
* 428 5
+ 2964 17
= 2965 1
= 1 364
refl 127
law 2968
subst 2967 127 318 822 2969
= 2965 42
= 470 461
spec 66 303 822
spec 2972 1 2973
refl 309
law 2975
subst 2971 308 317 2974 2976
subst 2966 318 127 2970 2977
mp 310 2963 2978
intro 2979
mp 2818 822 2980
intro 2981
gen 2982
mp 321 2962 2983
intro 2984
dne 2985
mp 313 2956 2986
intro 2987
intro 2988
gen 2989
gen 2990
gen 2991
gen 2992
mp 612 2949 2993
intro 2994
imp 573 89
all 2996
= 112 17
+ 568 17
= 569 2999
= 1365 1936
= 127 112
imp 3001 3002
+ 1 364
= 3004 13
= 364 5
imp 3005 3006
all 3007
spec 46 112 822
spec 3008 17 3009
spec 3003 568 3010
* 563 17
+ 3012 127
= 3013 1
= 512 1
* 563 1
+ 3016 112
+ 3012 112
= 3017 3018
= 1 5
imp 264 2577
imp 121 3021
spec 214 5 822
spec 3022 1 3023
= 665 563
imp 3025 89
all 3026
imp 3027 89
= 562 1063
imp 3029 89
all 3030
imp 3031 89
+ 1613 112
= 3033 512
+ 3016 127
= 3035 512
imp 3036 204
imp 3034 3037
imp 3032 3038
= 996 1945
imp 3040 89
all 3041
imp 3042 89
+ 1742 127
= 3044 519
* 1063 1
+ 3046 364
= 3047 519
imp 3048 204
imp 3045 3049
imp 3043 3050
all 3051
= 1223 2672
imp 3053 89
all 3054
imp 3055 89
+ 1946 364
= 3057 690
* 1945 1
+ 3059 17
= 3060 690
imp 3061 204
imp 3058 3062
imp 3056 3063
all 3064
all 3065
s 755
= 562 3067
imp 3068 89
all 3069
imp 3070 89
* 2672 5
+ 3072 112
= 3073 755
* 2672 1
+ 3075 17
= 3076 755
imp 3077 204
imp 3074 3078
imp 3071 3079
all 3080
all 3081
all 3082
= 569 911
= 572 911
imp 3085 204
imp 3084 3086
imp 567 3087
all 3088
all 3089
all 3090
all 3091
spec 581 364 822
spec 3092 127 3093
spec 3083 17 3094
spec 3066 112 3095
spec 3052 1 3096
spec 3039 5 3097
mp 3028 3098 822
mp 573 3099 822
mp 570 3100 822
mp 108 3024 3101
= 996 1063
imp 3103 89
all 3104
imp 3105 89
= 3013 512
= 3017 512
imp 3108 264
imp 3107 3109
imp 3106 3110
= 1223 1945
imp 3112 89
all 3113
imp 3114 89
+ 1742 364
= 3116 519
+ 3046 127
= 3118 519
imp 3119 204
imp 3117 3120
imp 3115 3121
all 3122
+ 1945 1
= 3124 2672
imp 3125 89
all 3126
imp 3127 89
+ 1946 512
= 3129 690
imp 3130 3062
imp 3128 3131
all 3132
all 3133
spec 3083 112 3094
spec 3134 17 3135
spec 3123 5 3136
spec 3111 1 3137
mp 567 3138 822
mp 570 3139 822
mp 573 3140 822
mp 204 3102 3141
subst 2611 5 1 3142 2613
refl 1
law 3144
subst 3020 1 5 3143 3145
refl 2999
law 3147
subst 3019 5 1 3146 3148
= 1 3033
refl 572
law 3151
subst 3150 572 364 822 3152
subst 3015 572 2999 3149 3153
subst 3014 364 2999 3154 822
mp 3000 3011 3155
mp 2998 822 3156
intro 3157
gen 3158
mp 2997 822 3159
intro 3160
dne 3161
mp 37 822 3162
intro 3163
gen 3164
mp 590 822 3165
intro 3166
dne 3167
intro 3168
mp 598 822 822
intro 3170
intro 3171
mp 600 822 3172
intro 3173
dne 3174
mp 598 3169 3175
intro 3176
mp 287 822 822
intro 3178
intro 3179
mp 600 822 3180
intro 3181
dne 3182
mp 287 3177 3183
intro 3184
mp 601 3185 822
intro 3186
mp 591 822 822
intro 3188
intro 3189
mp 593 822 3190
intro 3191
dne 3192
mp 591 3187 3193
intro 3194
mp 586 822 822
intro 3196
intro 3197
mp 593 822 3198
intro 3199
dne 3200
mp 586 3195 3201
intro 3202
mp 594 3203 822
intro 3204
intro 3205
gen 3206
gen 3207
gen 3208
gen 3209
mp 607 2995 3210
intro 3211
s 3013
+ 3213 1
= 3214 3013
imp 3215 89
all 3216
imp 3217 89
spec 181 569 822
+ 3033 1
= 3220 3013
imp 3221 89
all 3222
imp 3223 89
= 3214 3033
imp 3225 89
all 3226
imp 3227 89
* 1063 112
+ 3229 364
s 3230
+ 3231 1
* 1063 17
+ 3233 127
= 3232 3234
imp 3235 89
all 3236
imp 3237 89
+ 3234 1
= 3239 5
imp 3240 89
all 3241
imp 3242 89
= 3232 5
imp 3244 89
all 3245
imp 3246 89
imp 3243 3247
imp 3238 3248
* 1945 127
+ 3250 512
s 3251
+ 3252 1
= 3253 17
imp 3254 89
all 3255
imp 3256 89
= 3253 5
imp 3258 89
all 3259
imp 3260 89
imp 108 3261
imp 3257 3262
all 3263
s 569
spec 125 3265 822
spec 3264 572 3266
spec 3249 569 3267
+ 3012 563
+ 3269 1
= 3270 3033
imp 3271 89
all 3272
imp 3273 89
= 3214 3269
imp 3275 89
all 3276
imp 3277 89
+ 3229 1063
= 3232 3279
imp 3280 89
all 3281
imp 3282 89
+ 3279 1
= 3284 5
imp 3285 89
all 3286
imp 3287 89
imp 3288 3247
imp 3283 3289
+ 568 561
spec 3264 3291 3266
spec 3290 572 3292
+ 3012 561
+ 3294 1
= 3295 3269
imp 3296 89
all 3297
imp 3298 89
= 3214 3294
imp 3300 89
all 3301
imp 3302 89
+ 3229 563
= 3232 3304
imp 3305 89
all 3306
imp 3307 89
+ 3304 1
= 3309 5
imp 3310 89
all 3311
imp 3312 89
imp 3313 3247
imp 3308 3314
+ 568 283
spec 3264 3316 3266
spec 3315 3291 3317
= 3265 3316
= 3213 1
imp 3320 3247
spec 110 3265 822
spec 3321 3316 3322
= 1 3294
addS 568 112
law 3325
refl 3316
law 3327
subst 3324 3316 3265 3326 3328
mp 3319 3323 3329
mp 3303 3318 3330
+ 3012 1
= 3332 3012
imp 3333 89
all 3334
imp 3335 89
+ 3229 1
= 3337 3229
imp 3338 89
all 3339
imp 3340 89
+ 3229 5
= 3309 3342
imp 3343 89
all 3344
imp 3345 89
imp 1000 3346
imp 3341 3347
+ 3250 1
= 3349 3250
imp 3350 89
all 3351
imp 3352 89
+ 3250 17
+ 3354 1
+ 3250 5
= 3355 3356
imp 3357 89
all 3358
imp 3359 89
imp 108 3360
imp 3353 3361
all 3362
* 2672 364
+ 3364 1
= 3365 112
imp 3366 89
all 3367
imp 3368 89
+ 3364 17
+ 3370 1
= 3371 135
imp 3372 89
all 3373
imp 3374 89
imp 108 3375
imp 3369 3376
all 3377
all 3378
spec 144 568 822
spec 3379 568 3380
spec 3363 283 3381
spec 3348 561 3382
spec 92 568 822
mp 3336 3383 3384
mp 567 3385 822
mp 3299 3331 3386
mp 3278 3293 3387
+ 1613 1
= 3389 3033
imp 3390 89
all 3391
imp 3392 89
= 3270 1613
imp 3394 89
all 3395
imp 3396 89
= 3284 3233
imp 3398 89
all 3399
imp 3400 89
+ 3233 1
= 3402 5
imp 3403 89
all 3404
imp 3405 89
imp 3406 3288
imp 3401 3407
+ 3250 1945
+ 3409 1
= 3410 17
imp 3411 89
all 3412
imp 3413 89
= 3410 5
imp 3415 89
all 3416
imp 3417 89
imp 108 3418
imp 3414 3419
all 3420
spec 125 3291 822
spec 3421 571 3422
spec 3408 572 3423
* 563 168
+ 3425 1
= 3426 1613
imp 3427 89
all 3428
imp 3429 89
= 3270 3425
imp 3431 89
all 3432
imp 3433 89
* 1063 283
= 3284 3435
imp 3436 89
all 3437
imp 3438 89
+ 3435 1
= 3440 5
imp 3441 89
all 3442
imp 3443 89
imp 3444 3288
imp 3439 3445
* 561 6
spec 3421 3447 3422
spec 3446 571 3448
= 3291 3447
= 3269 1
imp 3451 3288
spec 110 3291 822
spec 3452 3447 3453
= 1 3425
mulS 561 5
law 3456
refl 3447
law 3458
subst 3455 3447 3291 3457 3459
mp 3450 3454 3460
mp 3434 3449 3461
= 996 563
imp 3463 89
all 3464
imp 3465 89
= 1223 1063
imp 3467 89
all 3468
imp 3469 89
= 3440 1742
imp 3471 89
all 3472
imp 3473 89
imp 2207 3474
imp 3470 3475
= 3124 1945
imp 3477 89
all 3478
imp 3479 89
* 1945 17
+ 3481 1
= 3482 1946
imp 3483 89
all 3484
imp 3485 89
imp 108 3486
imp 3480 3487
all 3488
+ 2672 1
= 3490 112
imp 3491 89
all 3492
imp 3493 89
* 2672 17
+ 3495 1
= 3496 148
imp 3497 89
all 3498
imp 3499 89
imp 108 3500
imp 3494 3501
all 3502
all 3503
spec 157 561 822
spec 3504 561 3505
spec 3489 6 3506
spec 3476 1 3507
spec 92 561 822
mp 3466 3508 3509
mp 186 3510 822
mp 3430 3462 3511
mp 3397 3424 3512
= 572 572
spec 3391 17 822
mp 3514 3515 3152
intro 3516
mp 3393 3513 3517
mp 3274 3388 3518
mp 3228 3268 3519
= 572 569
= 3033 1
imp 3522 3243
spec 110 572 822
spec 3523 569 3524
= 1 3013
refl 569
law 3527
subst 3526 569 364 822 3528
subst 3522 364 569 3529 822
mp 3521 3525 3530
mp 3224 3520 3531
mp 3218 3219 3532
intro 3533
imp 204 89
spec 559 1 822
spec 558 5 3536
mp 3535 3537 822
mp 186 3534 3538
intro 3539
dne 3540
intro 3541
intro 3542
intro 3543
gen 3544
gen 3545
gen 3546
gen 3547
gen 3548
gen 3549
mp 582 3212 3550
intro 3551
imp 3020 89
spec 210 1 822
spec 209 5 3554
imp 272 264
spec 206 5 822
spec 3556 1 3557
mp 200 3558 822
mp 204 3555 3559
imp 2577 121
spec 110 5 822
spec 3561 1 3562
subst 3020 1 5 822 3145
mp 104 3563 3564
mp 108 822 3565
intro 3566
mp 3553 3560 3567
intro 3568
gen 3569
gen 3570
mp 560 3552 3571
intro 3572
+ 5 317
= 3574 127
spec 2447 317 822
* 5 428
+ 17 3577
= 3578 1
= 25 42
spec 15 5 822
spec 3580 317 3581
subst 3579 318 127 2970 3582
mp 3575 3576 3583
intro 3584
mp 2449 822 3585
intro 3586
gen 3587
mp 321 2962 3588
intro 3589
dne 3590
intro 3591
gen 3592
gen 3593
gen 3594
gen 3595
mp 557 3573 3596
intro 3597
= 7 127
imp 3599 89
all 3600
imp 3601 89
* 6 364
s 3603
* 3604 1
* 2281 17
s 3606
= 3605 3607
imp 3608 89
all 3609
imp 3610 89
imp 3602 3611
all 3612
imp 3613 89
all 3614
imp 204 368
imp 229 3616
all 3617
* 6 512
s 3619
* 3620 1
* 766 17
s 3622
= 3621 3623
imp 3624 89
all 3625
imp 3626 89
imp 423 3627
all 3628
imp 3629 89
all 3630
imp 3631 89
imp 3618 3632
imp 359 3633
spec 442 17 822
spec 3634 5 3635
mp 493 3636 822
mp 500 3637 822
+ 2286 112
= 5 3639
imp 3640 89
all 3641
imp 3642 89
imp 3643 89
imp 2825 3644
imp 3645 89
imp 699 1882
imp 683 3647
all 3648
all 3649
imp 3650 89
imp 3646 3651
imp 3652 89
imp 3653 89
all 3654
imp 3655 89
s 2964
* 427 364
+ 3658 17
* 3657 3659
+ 364 3660
= 3661 462
imp 3662 89
all 3663
imp 3664 89
imp 3665 89
imp 460 3666
imp 3667 89
* 2316 112
s 3669
* 2315 519
+ 3671 127
* 3670 3672
+ 519 3673
= 3674 521
imp 3675 89
all 3676
imp 3677 89
imp 3678 89
imp 518 3679
imp 3680 89
imp 528 3681
imp 511 3682
all 3683
all 3684
imp 3685 89
imp 3668 3686
imp 3687 89
s 308
* 302 127
+ 3690 5
* 3689 3691
+ 127 3692
spec 3654 3693 822
= 25 427
imp 3695 89
all 3696
imp 3697 89
imp 121 2586
spec 175 5 822
spec 3699 302 3700
= 128 427
imp 3702 89
all 3703
imp 3704 89
= 25 127
imp 3706 89
all 3707
imp 3708 89
= 113 364
imp 3710 89
all 3711
imp 3712 89
imp 1486 121
imp 3713 3714
imp 108 635
imp 1425 3716
all 3717
spec 125 5 822
spec 3718 112 3719
spec 3715 302 3720
mp 3709 3721 822
* 51 127
+ 3723 1
= 3724 427
imp 3725 89
all 3726
imp 3727 89
= 128 3723
imp 3729 89
all 3730
imp 3731 89
= 1426 717
imp 3733 89
all 3734
imp 3735 89
+ 717 1
= 3737 5
imp 3738 89
all 3739
imp 3740 89
imp 3741 1486
imp 3736 3742
* 51 112
spec 1512 3744 1513
spec 3743 302 3745
= 112 3744
imp 2669 1486
spec 110 112 822
spec 3748 3744 3749
= 1 3723
spec 56 112 822
refl 3744
law 3753
subst 3751 3744 112 3752 3754
mp 3747 3750 3755
mp 3732 3746 3756
= 128 127
imp 3758 89
all 3759
imp 3760 89
= 216 283
imp 3762 89
all 3763
imp 3764 89
= 216 561
imp 3766 89
all 3767
imp 3768 89
= 3737 568
imp 3770 89
all 3771
imp 3772 89
imp 1486 3773
imp 3769 3774
= 216 563
imp 3776 89
all 3777
imp 3778 89
* 51 17
+ 3780 1
= 3781 1613
imp 3782 89
all 3783
imp 3784 89
imp 108 3785
imp 3779 3786
all 3787
= 3781 148
imp 3789 89
all 3790
imp 3791 89
imp 108 3792
imp 493 3793
all 3794
all 3795
spec 157 51 822
spec 3796 168 3797
spec 3788 112 3798
spec 3775 112 3799
spec 220 17 822
mp 3765 3800 3801
spec 92 112 822
mp 3761 3802 3803
mp 3728 3757 3804
mp 3705 3722 3805
mp 3698 3701 3806
mp 460 822 3807
* 1 3691
+ 3809 127
* 3810 303
+ 3811 5
= 3693 3812
spec 3663 3810 822
s 470
* 3815 3659
+ 364 3816
* 1 3659
+ 3818 364
* 3819 428
+ 3820 17
= 3817 3821
s 2826
* 2280 512
+ 3824 5
* 3823 3825
+ 512 3826
* 1 3825
+ 3828 512
* 3829 2281
+ 3830 5
= 3827 3831
all 3832
s 2849
* 2315 17
+ 3835 5
* 3834 3836
+ 17 3837
* 1 3836
+ 3839 17
* 3840 2316
+ 3841 5
= 3838 3842
all 3843
all 3844
spec 455 302 822
spec 3845 127 3846
spec 3833 5 3847
spec 3822 1 3848
mp 3813 3814 3849
intro 3850
mp 3665 3808 3851
intro 3852
mp 3668 822 3853
= 2904 3673
imp 3855 89
all 3856
imp 3857 89
= 690 2375
imp 3859 89
all 3860
imp 3861 89
imp 3862 89
imp 2373 3863
imp 3864 89
* 2369 1
= 3866 5
imp 3867 89
all 3868
imp 3869 89
+ 690 5
= 3871 2375
imp 3872 89
all 3873
imp 3874 89
imp 3875 89
imp 2373 3876
imp 3877 89
imp 3870 3878
imp 3865 3879
+ 3824 112
* 3607 3881
* 561 690
s 3883
= 169 3884
imp 3885 89
all 3886
imp 3887 89
* 1 3884
+ 3889 17
= 755 3890
imp 3891 89
all 3892
imp 3893 89
imp 3894 89
imp 3888 3895
imp 3896 89
* 3884 1
= 3898 5
imp 3899 89
all 3900
imp 3901 89
+ 755 5
= 3903 3890
imp 3904 89
all 3905
imp 3906 89
imp 3907 89
imp 3888 3908
imp 3909 89
imp 3902 3910
imp 3897 3911
all 3912
= 169 2037
imp 3914 89
all 3915
imp 3916 89
+ 2042 17
= 911 3918
imp 3919 89
all 3920
imp 3921 89
imp 3922 89
imp 3917 3923
imp 3924 89
* 2037 1
= 3926 5
imp 3927 89
all 3928
imp 3929 89
+ 911 5
= 3931 3918
imp 3932 89
all 3933
imp 3934 89
imp 3935 89
imp 3917 3936
imp 3937 89
imp 3930 3938
imp 3925 3939
all 3940
all 3941
= 924 462
imp 3943 89
all 3944
imp 3945 89
imp 3946 89
imp 460 3947
imp 3948 89
+ 924 5
= 3950 462
imp 3951 89
all 3952
imp 3953 89
imp 3954 89
imp 460 3955
imp 3956 89
imp 474 3957
imp 3949 3958
all 3959
all 3960
all 3961
spec 488 512 822
spec 3962 364 3963
spec 3942 5 3964
spec 3913 1 3965
spec 3880 3882 3966
mp 528 3967 822
= 2904 3670
imp 3969 89
all 3970
imp 3971 89
* 1063 519
s 3973
* 3974 127
s 3975
= 3866 3976
imp 3977 89
all 3978
imp 3979 89
* 3976 5
= 3866 3981
imp 3982 89
all 3983
imp 3984 89
imp 3980 3985
= 3898 17
imp 3987 89
all 3988
imp 3989 89
= 3898 69
imp 3991 89
all 3992
imp 3993 89
imp 3990 3994
all 3995
spec 249 3604 822
spec 3996 3607 3997
spec 3986 3881 3998
= 7 512
imp 4000 89
all 4001
imp 4002 89
* 6 519
s 4004
* 4005 1
= 4006 3976
imp 4007 89
all 4008
imp 4009 89
imp 4003 4010
spec 4011 5 822
mp 511 4012 822
mp 3972 3999 4013
mp 3858 3968 4014
intro 4015
intro 4016
gen 4017
gen 4018
mp 3685 3854 4019
intro 4020
mp 3688 3694 4021
intro 4022
mp 3656 822 4023
intro 4024
gen 4025
mp 3615 3638 4026
intro 4027
dne 4028
intro 4029
intro 4030
intro 4031
gen 4032
gen 4033
gen 4034
gen 4035
mp 552 3598 4036
intro 4037
mp 460 822 822
intro 4039
intro 4040
mp 468 822 4041
intro 4042
dne 4043
mp 460 822 4044
mp 466 822 822
intro 4046
intro 4047
mp 468 822 4048
intro 4049
dne 4050
= 1442 3639
imp 4052 89
all 4053
imp 4054 89
= 2826 17
imp 4056 89
all 4057
+ 519 112
+ 2321 127
= 4059 4060
imp 4061 89
all 4062
imp 4063 89
* 8 2281
+ 4065 112
= 1442 4066
spec 4062 8 822
* 18 2316
+ 4069 127
= 1936 4070
* 5 2281
+ 4072 112
= 1 519
refl 512
law 4075
subst 4074 512 4073 822 4076
* 17 2316
+ 4078 127
+ 4079 1
= 4080 4070
= 1 112
* 2316 5
= 1 4083
refl 2826
law 4085
subst 4084 2826 17 822 4086
refl 17
law 4088
subst 4082 17 2826 4087 4089
+ 4079 4083
= 4091 1
* 127 364
* 1 4093
* 1 364
* 5 4093
* 5 364
+ 4097 112
+ 4096 4098
+ 5 4099
+ 4095 4100
+ 4094 4101
+ 1 4102
= 1 4070
= 4070 1
+ 4096 4097
+ 5 4106
+ 4095 4107
+ 4094 4108
+ 1 4109
+ 4110 112
* 364 512
* 5 4112
* 5 512
* 17 4112
* 17 512
+ 4115 4116
+ 17 4117
+ 4114 4118
+ 4113 4119
+ 5 4120
+ 4121 127
= 4122 1
+ 4109 112
+ 1 4124
+ 4120 127
+ 5 4126
= 4127 8
= 4126 1
+ 4108 112
+ 4094 4130
+ 4119 127
+ 4113 4132
+ 4113 1
= 4133 4134
= 4132 1
+ 4107 112
+ 4095 4137
+ 4118 127
+ 4114 4139
+ 4114 1
= 4140 4141
= 4139 1
+ 4106 112
+ 5 4144
+ 4117 127
+ 17 4146
= 4147 25
+ 4117 1
+ 4116 1
+ 4115 4150
= 4149 4151
* 512 519
* 112 4153
+ 4154 5
+ 4155 1
+ 4154 8
= 4156 4157
all 4158
spec 23 4096 822
spec 4159 4097 4160
spec 4152 112 4161
refl 4145
law 4163
subst 4148 4144 4099 4162 4164
+ 4118 1
+ 17 4149
= 4166 4167
+ 112 8
= 159 4169
all 4170
spec 23 5 822
spec 4171 4106 4172
spec 4168 112 4173
subst 4143 4145 4100 4165 4174
refl 4138
law 4176
subst 4142 4137 4100 4175 4177
+ 4119 1
+ 4114 4166
= 4179 4180
* 17 519
+ 4182 5
+ 4183 1
+ 4182 8
= 4184 4185
all 4186
spec 23 4095 822
spec 4187 4107 4188
spec 4181 112 4189
subst 4136 4138 4101 4178 4190
refl 4131
law 4192
subst 4135 4130 4101 4191 4193
+ 4120 1
+ 4113 4179
= 4195 4196
* 17 4153
+ 4198 5
+ 4199 1
+ 4198 8
= 4200 4201
all 4202
spec 23 4094 822
spec 4203 4108 4204
spec 4197 112 4205
subst 4129 4131 4102 4194 4206
refl 4125
law 4208
subst 4128 4124 4102 4207 4209
+ 4121 1
+ 5 4195
= 4211 4212
spec 23 1 822
spec 22 4109 4214
spec 4213 112 4215
subst 4123 4125 4103 4210 4216
= 4070 1365
= 4069 1
+ 4093 364
+ 51 4220
* 13 4221
+ 5 17
+ 4112 512
+ 51 4224
* 4223 4225
= 4226 1
+ 4094 4095
+ 1 4228
+ 4229 4107
+ 4113 4114
+ 5 4231
+ 4232 4118
= 4233 1
+ 4228 4107
+ 1 4235
+ 4231 4118
+ 5 4237
= 4238 8
+ 4231 1
+ 4113 4141
= 4240 4241
spec 4203 4095 4204
spec 4242 4107 4243
refl 4236
law 4245
subst 4239 4235 4109 4244 4246
+ 4232 1
+ 5 4240
= 4248 4249
spec 22 4228 4214
spec 4250 4107 4251
subst 4234 4236 4110 4247 4252
* 1 4221
* 5 4221
+ 4254 4255
* 5 4225
* 17 4225
+ 4257 4258
= 4259 1
+ 4229 4255
+ 4232 4258
= 4262 4248
= 4258 1
* 5 51
* 5 4220
+ 4265 4266
* 17 51
* 17 4224
+ 4268 4269
= 4270 1
+ 5 4266
+ 17 4269
= 4273 25
+ 4112 1
* 17 4275
+ 4115 70
= 4276 4277
* 112 8
+ 148 238
= 4279 4280
all 4281
spec 74 5 822
spec 4282 4093 4283
spec 4278 364 4284
refl 4272
law 4286
subst 4274 4266 4106 4285 4287
+ 1 4269
= 4270 4289
spec 53 5 822
refl 4267
law 4292
subst 4290 4265 5 4291 4293
subst 4271 4272 4107 4288 4294
* 17 216
+ 4268 70
= 4296 4297
spec 4282 51 4283
spec 4298 4220 4299
subst 4264 4267 4107 4295 4300
refl 4261
law 4302
subst 4263 4255 4107 4301 4303
+ 1 4258
= 4259 4305
= 4257 1
* 1 4220
+ 52 4308
* 5 4224
+ 4265 4310
= 4311 1
+ 1 4308
+ 5 4310
= 4314 8
* 5 4275
+ 4113 59
= 4316 4317
spec 74 1 822
spec 73 4093 4319
spec 4318 364 4320
refl 4313
law 4322
subst 4315 4308 4228 4321 4323
+ 1 4310
= 4311 4325
spec 53 1 822
refl 4309
law 4328
subst 4326 52 1 4327 4329
subst 4312 4313 4229 4324 4330
* 5 216
+ 4265 59
= 4332 4333
spec 73 51 4319
spec 4334 4220 4335
subst 4307 4309 4229 4331 4336
refl 4256
law 4338
subst 4306 4254 4229 4337 4339
subst 4260 4261 4230 4304 4340
* 4223 1
+ 59 70
= 4342 4343
spec 80 1 822
spec 79 5 4345
spec 4344 4221 4346
subst 4227 4256 4230 4341 4347
subst 4227 4230 4110 4253 4348
* 13 2281
* 4223 2316
= 4351 4342
= 2316 1
+ 4220 51
+ 4224 51
= 4355 1
+ 51 364
+ 4093 4357
+ 4112 216
+ 51 4275
= 4359 4360
+ 4153 8
+ 4153 1
+ 5 4363
= 4362 4364
all 4365
spec 34 4093 822
spec 4366 51 4367
spec 4361 364 4368
+ 4093 1331
+ 4112 1406
= 4371 4275
+ 1 512
= 1437 4373
spec 15 364 822
spec 4374 51 4375
refl 4370
law 4377
subst 4372 1331 4357 4376 4378
+ 4224 1
+ 4112 1437
= 4380 4381
+ 4153 5
+ 4383 1
= 4384 4362
all 4385
spec 23 4093 822
spec 4386 364 4387
spec 4382 51 4388
subst 4356 4370 4358 4379 4389
subst 4356 4358 4221 4369 4390
s 4220
= 1 4355
+ 4220 0
s 4394
+ 4224 0
s 4396
= 4397 193
add0 4220
law 4399
refl 4395
law 4401
subst 4398 4394 4220 4400 4402
addS 4220 0
law 4404
subst 4356 4395 4392 4403 4405
refl 4354
law 4407
subst 4393 4354 4392 4406 4408
= 2316 193
= 2315 1
+ 51 127
* 4412 364
* 4357 512
= 4414 1
+ 364 4093
spec 4374 4093 4375
+ 717 4093
+ 867 4112
+ 1 4112
= 4419 4420
spec 56 364 822
refl 4418
law 4423
subst 4421 717 364 4422 4424
* 4357 1
* 364 1
+ 55 4427
= 4426 4428
+ 51 5
* 4430 1
+ 55 59
= 4431 4432
all 4433
spec 80 51 822
spec 4434 127 4435
spec 4429 364 4436
subst 4415 4418 4416 4425 4437
subst 4415 4416 4220 4417 4438
* 1 512
= 2315 4440
= 563 1
= 1426 3004
spec 15 127 822
spec 4443 51 4444
= 1 1331
= 1331 1
+ 364 0
s 4448
= 4449 193
add0 127
law 4451
refl 1376
law 4453
subst 4450 1375 127 4452 4454
addS 127 0
law 4456
subst 4447 1376 561 4455 4457
refl 1321
law 4459
subst 4446 1321 561 4458 4460
subst 4442 1321 4412 4445 4461
refl 2280
law 4463
subst 4441 561 4412 4462 4464
subst 4411 4413 4220 4439 4465
refl 2281
law 4467
subst 4410 2280 4220 4466 4468
subst 4353 4392 4354 4409 4469
subst 4353 4354 4221 4391 4470
refl 4350
law 4472
subst 4352 2281 4221 4471 4473
= 4069 2321
spec 3580 1 3581
refl 4065
law 4477
subst 4475 8 13 4476 4478
subst 4219 4350 4222 4474 4479
subst 4219 4222 4110 4349 4480
refl 4066
law 4482
subst 4218 4065 4110 4481 4483
subst 4105 4111 4103 4217 4484
subst 4104 4066 4103 4485 4483
+ 4100 4229
+ 4116 127
+ 4115 4488
+ 17 4489
+ 4490 4232
= 4491 1
+ 4095 4099
+ 4094 4493
+ 1 4494
+ 5 4495
+ 4114 4489
+ 4113 4497
+ 5 4498
+ 17 4499
= 4500 1
+ 5 4494
+ 1 4502
+ 17 4498
+ 5 4504
= 4505 8
= 4504 1
+ 5 4493
+ 4094 4508
+ 17 4497
+ 4113 4510
= 4511 4134
+ 17 4141
+ 4114 25
= 4513 4514
+ 5 113
= 4169 4516
all 4517
spec 34 5 822
spec 4518 4095 4519
spec 4515 4099 4520
refl 4509
law 4522
subst 4512 4508 4101 4521 4523
+ 17 4134
+ 4113 25
= 4525 4526
spec 4518 4094 4519
spec 4527 4493 4528
subst 4507 4509 4102 4524 4529
refl 4503
law 4531
subst 4506 4502 4102 4530 4532
spec 4518 1 4519
spec 32 4494 4534
subst 4501 4503 4103 4533 4535
+ 4099 4229
+ 5 4537
+ 4489 4232
+ 17 4539
= 4540 25
= 4539 1
+ 4095 4098
+ 4094 4543
+ 1 4544
+ 4096 4545
+ 4114 4488
+ 4113 4547
+ 5 4548
+ 4115 4549
= 4550 1
+ 4096 4544
+ 1 4552
+ 4115 4548
+ 5 4554
= 4555 8
= 4554 1
+ 4096 4543
+ 4094 4558
+ 4115 4547
+ 4113 4560
= 4561 4134
+ 4115 4141
+ 4115 1
+ 4114 4564
= 4563 4565
+ 4154 1
+ 5 4567
= 4157 4568
all 4569
spec 34 4096 822
spec 4570 4095 4571
spec 4566 4098 4572
refl 4559
law 4574
subst 4562 4558 4493 4573 4575
+ 4115 4134
+ 4113 4564
= 4577 4578
spec 4570 4094 4571
spec 4579 4543 4580
subst 4557 4559 4494 4576 4581
refl 4553
law 4583
subst 4556 4552 4494 4582 4584
+ 4115 8
+ 5 4564
= 4586 4587
spec 4570 1 4571
spec 4588 4544 4589
subst 4551 4553 4495 4585 4590
+ 4098 4229
+ 4096 4592
+ 4488 4232
+ 4115 4594
= 4595 4564
= 4594 1
+ 4095 112
+ 4094 4598
+ 1 4599
+ 4097 4600
+ 4114 127
+ 4113 4602
+ 5 4603
+ 4116 4604
= 4605 1
+ 4097 4599
+ 1 4607
+ 4116 4603
+ 5 4609
= 4610 8
= 4609 1
+ 4097 4598
+ 4094 4613
+ 4116 4602
+ 4113 4615
= 4616 4134
+ 4116 4141
+ 4114 4150
= 4618 4619
* 112 519
+ 4621 8
+ 4621 1
+ 5 4623
= 4622 4624
all 4625
spec 34 4097 822
spec 4626 4095 4627
spec 4620 112 4628
refl 4614
law 4630
subst 4617 4613 4543 4629 4631
+ 4116 4134
+ 4113 4150
= 4633 4634
spec 4626 4094 4627
spec 4635 4598 4636
subst 4612 4614 4544 4632 4637
refl 4608
law 4639
subst 4611 4607 4544 4638 4640
+ 4116 8
+ 5 4150
= 4642 4643
spec 4626 1 4627
spec 4644 4599 4645
subst 4606 4608 4545 4641 4646
+ 112 4229
+ 4097 4648
+ 127 4232
+ 4116 4650
= 4651 4150
= 4650 1
+ 112 4228
+ 1 4654
+ 127 4231
+ 5 4656
= 4657 8
= 4656 1
+ 112 4095
+ 4094 4660
+ 127 4114
+ 4113 4662
= 4663 4134
spec 1366 4095 1367
refl 4661
law 4666
subst 4664 4660 4598 4665 4667
+ 127 4134
+ 4113 128
= 4669 4670
+ 364 8
+ 5 1426
= 4672 4673
all 4674
spec 34 112 822
spec 4675 4094 4676
spec 4671 4095 4677
subst 4659 4661 4599 4668 4678
refl 4655
law 4680
subst 4658 4654 4599 4679 4681
+ 127 8
+ 5 128
= 4683 4684
spec 4675 1 4676
spec 4685 4228 4686
subst 4653 4655 4600 4682 4687
refl 4649
law 4689
subst 4652 4648 4600 4688 4690
+ 4488 1
+ 4116 128
= 4692 4693
+ 4621 5
+ 4695 1
= 4696 4622
all 4697
spec 23 4097 822
spec 4698 112 4699
spec 4694 4229 4700
subst 4597 4649 4601 4691 4701
subst 4597 4601 4545 4647 4702
refl 4593
law 4704
subst 4596 4592 4545 4703 4705
+ 4489 1
+ 4115 4692
= 4707 4708
spec 4159 4098 4160
spec 4709 4229 4710
subst 4542 4593 4546 4706 4711
subst 4542 4546 4495 4591 4712
refl 4538
law 4714
subst 4541 4537 4495 4713 4715
+ 4490 1
+ 17 4707
= 4717 4718
spec 4171 4099 4172
spec 4719 4229 4720
subst 4492 4538 4496 4716 4721
subst 4492 4496 4103 4536 4722
+ 4100 2826
+ 4490 4083
= 4725 4717
= 4083 1
* 4221 1
* 4225 5
= 4729 1
* 4220 1
+ 55 4731
* 51 5
* 4224 5
+ 4733 4734
= 4735 1
+ 1 4731
+ 5 4734
= 4738 8
= 4734 1
* 4093 1
+ 4741 4427
* 4112 5
* 512 5
+ 4743 4744
= 4745 1
+ 4094 4427
+ 4113 4744
= 4748 4134
* 512 1
= 4750 4440
spec 66 364 822
spec 4751 1 4752
refl 4747
law 4754
subst 4749 4427 4095 4753 4755
+ 1 4744
= 4745 4757
= 4743 1
* 127 4095
* 364 4114
= 4761 1
* 1 127
* 4763 364
* 4097 1
* 5 4427
= 4765 4766
spec 86 1 822
spec 85 127 4768
spec 4767 364 4769
* 127 1
* 4771 364
* 364 5
* 4773 512
= 4774 4440
= 4427 4095
spec 66 127 822
spec 4776 1 4777
refl 4772
law 4779
subst 4775 4771 4763 4778 4780
= 1 4774
* 4773 1
* 364 59
= 4783 4784
* 4744 1
* 512 59
= 4786 4787
all 4788
spec 86 127 822
spec 4789 1 4790
spec 4785 364 4791
subst 4782 4772 4760 4792 4780
subst 4762 4772 4764 4781 4793
subst 4762 4764 4094 4770 4794
* 127 4427
* 364 4744
= 4797 4427
refl 4796
law 4799
subst 4798 4427 4095 4753 4800
* 4112 1
* 364 4750
= 4802 4803
spec 4789 364 4790
spec 4804 1 4805
subst 4759 4796 4760 4801 4806
subst 4759 4760 4094 4795 4807
refl 4742
law 4809
subst 4758 4741 4094 4808 4810
subst 4746 4747 4228 4756 4811
* 4224 1
+ 4802 4750
= 4813 4814
* 4383 1
* 4153 1
+ 4817 59
= 4816 4818
all 4819
spec 80 4093 822
spec 4820 364 4821
spec 4815 1 4822
subst 4740 4742 4228 4812 4823
refl 4737
law 4825
subst 4739 4731 4228 4824 4826
+ 1 4734
= 4735 4828
spec 56 1 822
refl 4732
law 4831
subst 4829 55 1 4830 4832
subst 4736 4737 4229 4827 4833
* 4225 1
+ 55 4813
= 4835 4836
spec 4434 4220 4435
spec 4837 1 4838
subst 4730 4732 4229 4834 4839
= 4083 64
subst 4841 2281 4221 4471 4086
subst 4727 4728 4229 4840 4842
refl 4724
law 4844
subst 4726 2826 4229 4843 4845
+ 1 4083
= 4091 4847
= 4079 1
= 4079 1365
= 4078 1
= 4078 70
refl 4072
law 4853
subst 4852 2281 4221 4471 4854
subst 4851 4255 4107 4301 4855
refl 4073
law 4857
subst 4850 4072 4107 4856 4858
subst 4849 4137 4100 4175 4859
+ 4073 2826
refl 4861
law 4862
subst 4848 4073 4100 4860 4863
subst 4092 4724 4487 4846 4864
subst 4092 4487 4103 4723 4865
subst 4092 4103 4066 4486 4866
subst 4081 2826 17 4090 4867
subst 4071 4073 512 4077 4868
mp 4067 4068 4869
intro 4870
mp 4064 822 4871
intro 4872
gen 4873
mp 4058 822 4874
intro 4875
dne 4876
mp 4055 822 4877
intro 4878
gen 4879
mp 465 4051 4880
intro 4881
dne 4882
mp 479 4045 4883
intro 4884
intro 4885
intro 4886
gen 4887
gen 4888
gen 4889
gen 4890
gen 4891
mp 489 4038 4892
intro 4893
* 127 112
+ 4895 17
* 666 4896
+ 112 4897
= 4898 1
* 5 112
* 1 4900
* 17 112
* 1 4902
* 112 112
* 17 4904
* 1 4905
+ 17 4902
+ 5 4907
+ 4906 4908
+ 4903 4909
+ 4901 4910
+ 64 4911
* 5 4896
+ 4913 112
* 4914 561
+ 4915 17
= 1 4916
= 4916 1
+ 4906 4907
+ 4903 4919
+ 4901 4920
+ 64 4921
+ 4922 5
* 5 17
* 17 127
* 5 4925
* 112 127
* 5 4927
* 127 127
* 112 4929
* 5 4930
+ 112 4927
+ 4931 4932
+ 4928 4933
+ 4926 4934
+ 4924 4935
+ 4936 17
= 4937 1
+ 4921 5
+ 64 4939
+ 4935 17
+ 4924 4941
+ 4924 1
= 4942 4943
= 4941 1
+ 4920 5
+ 4901 4946
+ 4934 17
+ 4926 4948
+ 4926 1
= 4949 4950
= 4948 1
+ 4919 5
+ 4903 4953
+ 4933 17
+ 4928 4955
+ 4928 1
= 4956 4957
= 4955 1
+ 4907 5
+ 4906 4960
+ 4932 17
+ 4931 4962
+ 4931 1
= 4963 4964
= 4962 1
+ 5 4902
+ 17 4967
+ 112 25
+ 17 113
= 4969 4970
all 4685
spec 34 17 822
spec 4972 5 4973
spec 4971 4902 4974
+ 4902 5
+ 17 4976
+ 4927 17
+ 112 4978
= 4979 113
+ 4927 1
+ 1 4927
= 4981 4982
spec 15 4902 822
spec 4983 5 4984
refl 4977
law 4986
subst 4980 4976 4967 4985 4987
+ 4932 1
+ 112 4981
= 4989 4990
+ 1444 1
= 4992 4683
all 4993
spec 23 17 822
spec 4994 4902 4995
spec 4991 5 4996
subst 4966 4977 4968 4988 4997
subst 4966 4968 4908 4975 4998
refl 4961
law 5000
subst 4965 4960 4908 4999 5001
+ 4933 1
+ 4931 4989
= 5003 5004
* 364 364
* 127 5006
* 17 5007
+ 5008 5
+ 5009 1
+ 5008 8
= 5010 5011
all 5012
spec 23 4906 822
spec 5013 4907 5014
spec 5005 5 5015
subst 4959 4961 4909 5002 5016
refl 4954
law 5018
subst 4958 4953 4909 5017 5019
+ 4934 1
+ 4928 5003
= 5021 5022
* 17 4093
+ 5024 5
+ 5025 1
+ 5024 8
= 5026 5027
all 5028
spec 23 4903 822
spec 5029 4919 5030
spec 5023 5 5031
subst 4952 4954 4910 5020 5032
refl 4947
law 5034
subst 4951 4946 4910 5033 5035
+ 4935 1
+ 4926 5021
= 5037 5038
* 112 364
* 17 5040
+ 5041 5
+ 5042 1
+ 5041 8
= 5043 5044
all 5045
spec 23 4901 822
spec 5046 4920 5047
spec 5039 5 5048
subst 4945 4947 4911 5036 5049
refl 4940
law 5051
subst 4944 4939 4911 5050 5052
+ 4936 1
+ 4924 5037
= 5054 5055
+ 4976 1
+ 4902 8
= 5057 5058
all 5059
spec 23 64 822
spec 5060 4921 5061
spec 5056 5 5062
subst 4938 4940 4912 5053 5063
= 4916 42
= 4915 1
+ 4903 17
+ 64 5067
* 5068 1363
+ 4928 112
+ 4924 5070
* 5071 4412
= 5072 1
+ 64 4901
+ 5074 4920
+ 4924 4926
+ 5076 1
+ 4924 4950
= 5077 5078
spec 5060 4901 5061
spec 5079 4920 5080
* 64 1363
* 5067 1363
+ 5082 5083
* 4924 4412
* 5070 4412
+ 5085 5086
= 5087 1
+ 5074 5083
+ 5076 5086
= 5090 5077
= 5086 1
+ 4903 4906
+ 5093 4907
+ 4928 4931
+ 5095 1
+ 4928 4964
= 5096 5097
spec 5029 4906 5030
spec 5098 4907 5099
* 4903 1363
* 17 1363
+ 5101 5102
* 4928 4412
* 112 4412
+ 5104 5105
= 5106 1
+ 5093 5102
+ 5095 5105
= 5109 5096
= 5105 1
+ 4268 4902
* 112 51
+ 5113 4927
= 5114 4982
spec 53 17 822
refl 5112
law 5117
subst 5115 4268 17 5116 5118
* 112 216
+ 5113 238
= 5120 5121
* 127 8
* 127 5
+ 5124 4771
= 5123 5125
all 5126
spec 74 17 822
spec 5127 51 5128
spec 5122 112 5129
subst 5111 5112 4907 5119 5130
refl 5108
law 5132
subst 5110 5102 4907 5131 5133
+ 1 5105
= 5106 5135
= 5104 1
* 4903 51
* 4903 112
+ 5138 5139
* 4928 51
* 4928 127
+ 5141 5142
= 5143 1
+ 4903 5139
+ 4928 5142
= 5146 4957
= 5142 1
* 4902 112
* 1 5149
* 4927 127
* 5 5151
= 5152 59
* 4927 1
* 112 4771
= 5154 5155
* 5124 1
* 127 59
= 5157 5158
all 5159
spec 86 17 822
spec 5160 112 5161
spec 5156 112 5162
refl 5150
law 5164
subst 5153 5149 4905 5163 5165
* 4928 1
* 5 5154
= 5167 5168
spec 85 4902 4768
spec 5169 112 5170
subst 5148 5150 4906 5166 5171
refl 5145
law 5173
subst 5147 5139 4906 5172 5174
+ 1 5142
= 5143 5176
spec 53 4903 822
refl 5140
law 5179
subst 5177 5138 4903 5178 5180
subst 5144 5145 5093 5175 5181
* 4928 216
+ 5141 5167
= 5183 5184
* 5024 8
* 5024 5
* 5024 1
+ 5187 5188
= 5186 5189
all 5190
spec 74 4903 822
spec 5191 51 5192
spec 5185 112 5193
subst 5137 5140 5093 5182 5194
refl 5103
law 5196
subst 5136 5101 5093 5195 5197
subst 5107 5108 5094 5134 5198
* 5070 1
+ 5167 238
= 5200 5201
* 5025 1
+ 5188 59
= 5203 5204
all 5205
spec 80 4903 822
spec 5206 17 5207
spec 5202 1363 5208
subst 5092 5103 5094 5199 5209
subst 5092 5094 4920 5100 5210
refl 5089
law 5212
subst 5091 5083 4920 5211 5213
+ 1 5086
= 5087 5215
= 5085 1
* 64 51
* 64 112
+ 5218 5219
* 4924 51
* 4924 127
+ 5221 5222
= 5223 1
+ 64 5219
+ 4924 5222
= 5226 4943
* 4924 1
* 5 70
= 5228 5229
spec 85 5 4768
spec 5230 112 5231
refl 5225
law 5233
subst 5227 5219 4901 5232 5234
+ 1 5222
= 5223 5236
spec 53 64 822
refl 5220
law 5239
subst 5237 5218 64 5238 5240
subst 5224 5225 5074 5235 5241
* 4924 216
+ 5221 5228
= 5243 5244
* 4902 8
* 4902 5
* 4902 1
+ 5247 5248
= 5246 5249
all 5250
spec 74 64 822
spec 5251 51 5252
spec 5245 112 5253
subst 5217 5220 5074 5242 5254
refl 5084
law 5256
subst 5216 5082 5074 5255 5257
subst 5088 5089 5075 5214 5258
* 5071 1
+ 5228 5200
= 5260 5261
* 4976 1
+ 5248 59
= 5263 5264
all 5265
spec 80 64 822
spec 5266 5067 5267
spec 5262 1363 5268
subst 5073 5084 5075 5259 5269
subst 5073 5075 4922 5081 5270
* 5068 283
* 5071 561
= 5273 5260
refl 5272
law 5275
subst 5274 283 1363 1387 5276
* 1 561
= 4915 5278
= 4914 1
+ 64 4903
+ 5281 17
+ 4924 4928
+ 5283 1
+ 4924 4957
= 5284 5285
spec 5060 4903 5061
spec 5286 17 5287
= 4914 1936
= 4913 1
* 1 4967
* 5 25
+ 4924 59
= 5292 5293
spec 73 5 4319
spec 5294 4902 5295
= 4913 59
= 4896 1
= 4896 42
= 4771 4763
spec 66 112 822
spec 5300 17 5301
refl 445
law 5303
subst 5299 348 4902 5302 5304
subst 5298 4976 4967 4985 5305
refl 448
law 5307
subst 5297 445 4967 5306 5308
subst 5290 5291 5281 5296 5309
refl 449
law 5311
subst 5289 448 5281 5310 5312
subst 5280 5282 5068 5288 5313
refl 450
law 5315
subst 5279 449 5068 5314 5316
subst 5066 5272 5069 5277 5317
subst 5066 5069 4922 5271 5318
refl 451
law 5320
subst 5065 450 4922 5319 5321
subst 4918 4923 4912 5064 5322
subst 4917 451 4912 5323 5321
+ 4906 4967
+ 4903 5325
+ 4901 5326
+ 64 5327
+ 17 5328
+ 17 4927
+ 4931 5330
+ 4928 5331
+ 4926 5332
+ 4924 5333
+ 112 5334
= 5335 1
+ 17 5327
+ 64 5337
+ 112 5333
+ 4924 5339
= 5340 4943
= 5339 1
+ 17 5326
+ 4901 5343
+ 112 5332
+ 4926 5345
= 5346 4950
= 5345 1
+ 17 5325
+ 4903 5349
+ 112 5331
+ 4928 5351
= 5352 4957
= 5351 1
+ 4906 4968
+ 112 5330
+ 4931 5356
= 5357 4964
refl 5355
law 5359
subst 5358 4968 4908 4975 5360
+ 112 4964
+ 4931 113
= 5362 5363
spec 4972 4906 4973
spec 5364 4967 5365
subst 5354 5355 4909 5361 5366
refl 5350
law 5368
subst 5353 5349 4909 5367 5369
+ 112 4957
+ 4928 113
= 5371 5372
spec 4972 4903 4973
spec 5373 5325 5374
subst 5348 5350 4910 5370 5375
refl 5344
law 5377
subst 5347 5343 4910 5376 5378
+ 112 4950
+ 4926 113
= 5380 5381
spec 4972 4901 4973
spec 5382 5326 5383
subst 5342 5344 4911 5379 5384
refl 5338
law 5386
subst 5341 5337 4911 5385 5387
+ 112 4943
+ 4924 113
= 5389 5390
spec 4972 64 4973
spec 5391 5327 5392
subst 5336 5338 4912 5388 5393
= 4898 113
= 4897 1
* 1 112
+ 1 5397
+ 51 5398
* 5399 4967
* 5 127
+ 5 5401
+ 51 5402
* 5403 5330
= 5404 1
+ 4901 5093
+ 64 5406
+ 4967 5407
+ 4926 5095
+ 4924 5409
+ 5330 5410
= 5411 1
+ 4906 4902
+ 4903 5413
+ 4901 5414
+ 64 5415
+ 5 5416
+ 4931 4927
+ 4928 5418
+ 4926 5419
+ 4924 5420
+ 17 5421
= 5422 1
+ 5 5415
+ 64 5424
+ 17 5420
+ 4924 5426
= 5427 4943
= 5426 1
+ 5 5414
+ 4901 5430
+ 17 5419
+ 4926 5432
= 5433 4950
= 5432 1
+ 5 5413
+ 4903 5436
+ 17 5418
+ 4928 5438
= 5439 4957
+ 17 4964
+ 4931 25
= 5441 5442
spec 4518 4906 4519
spec 5443 4902 5444
refl 5437
law 5446
subst 5440 5436 5325 5445 5447
+ 17 4957
+ 4928 25
= 5449 5450
spec 4518 4903 4519
spec 5451 5413 5452
subst 5435 5437 5326 5448 5453
refl 5431
law 5455
subst 5434 5430 5326 5454 5456
+ 17 4950
+ 4926 25
= 5458 5459
spec 4518 4901 4519
spec 5460 5414 5461
subst 5429 5431 5327 5457 5462
refl 5425
law 5464
subst 5428 5424 5327 5463 5465
+ 17 4943
+ 4924 25
= 5467 5468
spec 4518 64 4519
spec 5469 5415 5470
subst 5423 5425 5328 5466 5471
+ 4902 5407
+ 5 5473
+ 4927 5410
+ 17 5475
= 5476 25
= 5475 1
+ 4902 5406
+ 64 5479
+ 4927 5409
+ 4924 5481
= 5482 4943
= 5481 1
+ 4902 5093
+ 4901 5485
+ 4927 5095
+ 4926 5487
= 5488 4950
= 5487 1
+ 4902 4906
+ 4903 5491
+ 4927 4931
+ 4928 5493
= 5494 4957
spec 4983 4906 4984
refl 5492
law 5497
subst 5495 5491 5413 5496 5498
+ 4927 4957
+ 4928 4981
= 5500 5501
+ 4093 8
+ 4093 1
+ 5 5504
= 5503 5505
all 5506
spec 34 4902 822
spec 5507 4903 5508
spec 5502 4906 5509
subst 5490 5492 5414 5499 5510
refl 5486
law 5512
subst 5489 5485 5414 5511 5513
+ 4927 4950
+ 4926 4981
= 5515 5516
spec 5507 4901 5508
spec 5517 5093 5518
subst 5484 5486 5415 5514 5519
refl 5480
law 5521
subst 5483 5479 5415 5520 5522
+ 4927 4943
+ 4924 4981
= 5524 5525
spec 5507 64 5508
spec 5526 5406 5527
subst 5478 5480 5416 5523 5528
refl 5474
law 5530
subst 5477 5473 5416 5529 5531
+ 5330 1
+ 17 4981
= 5533 5534
spec 4171 4902 4172
spec 5535 5407 5536
subst 5412 5474 5417 5532 5537
subst 5412 5417 5328 5472 5538
* 51 4967
* 5398 4967
+ 5540 5541
* 51 5330
* 5402 5330
+ 5543 5544
= 5545 1
+ 4967 5541
+ 5330 5544
= 5548 5533
= 5544 1
+ 4901 4906
+ 5281 5551
+ 4926 4931
+ 5283 5553
= 5554 1
+ 4903 5551
+ 64 5556
+ 4928 5553
+ 4924 5558
= 5559 4943
+ 4928 4950
+ 4926 4957
= 5561 5562
+ 5024 1
+ 5 5564
= 5027 5565
all 5566
spec 34 4903 822
spec 5567 4901 5568
spec 5563 4906 5569
refl 5557
law 5571
subst 5560 5556 5406 5570 5572
spec 5286 5551 5287
subst 5555 5557 5407 5573 5574
* 5397 4967
+ 5291 5576
* 5 5330
* 5401 5330
+ 5578 5579
= 5580 1
+ 5281 5576
+ 5283 5579
= 5583 5284
= 5579 1
* 5397 5
* 5397 4902
+ 5586 5587
* 5401 17
* 5401 4927
+ 5589 5590
= 5591 1
+ 4901 5587
+ 4926 5590
= 5594 4950
= 5590 1
* 112 4902
* 1 5597
* 127 4927
* 5 5599
= 5600 59
= 5599 1
* 348 112
* 4895 127
= 5604 4763
refl 5603
law 5606
subst 5605 348 4902 5302 5607
= 1 5604
* 4895 1
* 127 238
= 5610 5611
all 4785
spec 86 112 822
spec 5613 17 5614
spec 5612 112 5615
subst 5609 5603 5597 5616 5607
subst 5602 5603 5149 5608 5617
subst 5602 5149 4905 5163 5618
refl 5598
law 5620
subst 5601 5597 4905 5619 5621
* 5401 1
* 5 4771
= 5623 5624
spec 85 112 4768
spec 5625 4902 5626
subst 5596 5598 4906 5622 5627
refl 5593
law 5629
subst 5595 5587 4906 5628 5630
+ 1 5590
= 5591 5632
= 5589 1
* 1 148
* 5 146
= 5636 59
spec 5300 5 5301
refl 5635
law 5639
subst 5637 148 4900 5638 5640
spec 5625 5 5626
subst 5634 5635 4901 5641 5642
refl 5588
law 5644
subst 5633 5586 4901 5643 5645
subst 5592 5593 5551 5631 5646
* 5401 25
+ 5589 5623
= 5648 5649
* 17 364
* 5651 8
* 5651 5
* 5651 1
+ 5653 5654
= 5652 5655
all 5656
spec 74 5397 822
spec 5657 5 5658
spec 5650 4902 5659
subst 5585 5588 5551 5647 5660
refl 5582
law 5662
subst 5584 5576 5551 5661 5663
+ 1 5579
= 5580 5665
refl 5577
law 5667
subst 5666 5291 5281 5296 5668
subst 5581 5582 5552 5664 5669
* 5402 1
+ 59 5623
= 5671 5672
spec 79 5397 4345
spec 5673 4967 5674
subst 5550 5577 5552 5670 5675
subst 5550 5552 5407 5575 5676
refl 5547
law 5678
subst 5549 5541 5407 5677 5679
+ 1 5544
= 5545 5681
= 5543 1
* 51 4902
+ 4733 5684
* 51 4927
+ 3780 5686
= 5687 1
+ 5 5684
+ 17 5686
= 5690 25
spec 56 4902 822
refl 5689
law 5693
subst 5691 5684 4902 5692 5694
+ 1 5686
= 5687 5696
spec 56 5 822
refl 5685
law 5699
subst 5697 4733 5 5698 5700
subst 5688 5689 4967 5695 5701
* 51 25
+ 3780 55
= 5703 5704
* 51 8
+ 4733 55
= 5706 5707
all 5708
spec 74 51 822
spec 5709 5 5710
spec 5705 4902 5711
subst 5683 5685 4967 5702 5712
refl 5542
law 5714
subst 5682 5540 4967 5713 5715
subst 5546 5547 5408 5680 5716
* 5403 1
+ 55 5671
= 5718 5719
spec 4434 5398 4435
spec 5720 4967 5721
subst 5405 5542 5408 5717 5722
subst 5405 5408 5328 5539 5723
* 5399 445
* 5403 4896
= 5726 5718
refl 5725
law 5728
subst 5727 445 4967 5306 5729
* 1 4896
= 4897 5731
= 666 1
+ 5398 51
+ 5402 51
= 5735 1
+ 51 5397
+ 1 5737
+ 5 216
+ 51 8
= 5739 5740
spec 34 1 822
spec 33 51 5742
spec 5741 5397 5743
+ 5397 51
+ 1 5745
+ 5401 51
+ 5 5747
= 5748 8
+ 5401 1
+ 1 5401
= 5750 5751
spec 15 5397 822
spec 5752 51 5753
refl 5746
law 5755
subst 5749 5745 5737 5754 5756
+ 5402 1
+ 5 5750
= 5758 5759
spec 22 5397 4214
spec 5760 51 5761
subst 5736 5746 5738 5757 5762
subst 5736 5738 5399 5744 5763
s 5398
= 1 5735
+ 5398 0
s 5767
+ 5402 0
s 5769
= 5770 193
add0 5398
law 5772
refl 5768
law 5774
subst 5771 5767 5398 5773 5775
addS 5398 0
law 5777
subst 5736 5768 5765 5776 5778
refl 5734
law 5780
subst 5766 5734 5765 5779 5781
= 666 193
= 568 1
* 1363 1
* 4412 5
= 5786 1
+ 55 238
+ 4733 5124
= 5789 1
+ 1 238
+ 5 5124
= 5792 8
spec 5300 1 5301
refl 5791
law 5795
subst 5793 238 5397 5794 5796
+ 1 5124
= 5789 5798
refl 5788
law 5800
subst 5799 55 1 4830 5801
subst 5790 5791 5398 5797 5802
* 4412 1
+ 55 4771
= 5804 5805
spec 4434 112 4435
spec 5806 1 5807
subst 5787 5788 5398 5803 5808
= 568 64
refl 288
law 5811
subst 5810 283 1363 1387 5812
subst 5784 5785 5398 5809 5813
refl 444
law 5815
subst 5783 288 5398 5814 5816
subst 5733 5765 5734 5782 5817
subst 5733 5734 5399 5764 5818
refl 446
law 5820
subst 5732 444 5399 5819 5821
subst 5396 5725 5400 5730 5822
subst 5396 5400 5328 5724 5823
refl 447
law 5825
subst 5395 446 5328 5824 5826
subst 4899 5329 4912 5394 5827
subst 4899 4912 451 5324 5828
gen 5829
gen 5830
gen 5831
gen 5832
mp 456 4894 5833
intro 5834
imp 423 3611
all 5836
imp 5837 89
all 5838
imp 5839 89
imp 204 5840
all 5841
spec 5841 1 822
spec 92 1 822
mp 92 5843 5844
intro 5845
imp 287 3611
all 5847
imp 5848 89
all 5849
imp 5850 89
imp 379 5851
imp 5841 5852
all 5853
= 7 0
imp 5855 89
all 5856
imp 5857 89
imp 5858 434
all 5859
imp 5860 89
all 5861
imp 5862 89
imp 97 5863
ind 5841
* 6 112
s 5866
* 5867 1
* 303 0
s 5869
= 5868 5870
imp 5871 89
all 5872
imp 5873 89
imp 5858 5874
all 5875
spec 5861 0 822
spec 181 1 822
imp 97 186
imp 2174 5879
imp 108 2207
imp 942 5881
all 5882
spec 125 193 822
spec 5883 0 5884
spec 5880 1 5885
mp 5858 5886 822
mp 97 5887 886
mp 180 5878 5888
intro 5889
dne 5890
intro 5891
gen 5892
mp 5876 5877 5893
intro 5894
intro 5895
mp 5864 5865 5896
spec 2785 5 2786
mp 102 5898 2788
mp 379 5899 822
mp 204 822 5900
= 7 561
imp 5902 89
all 5903
imp 5904 89
* 2316 17
s 5906
= 3621 5907
imp 5908 89
all 5909
imp 5910 89
imp 5905 5911
all 5912
imp 5913 89
all 5914
imp 5915 89
* 384 5
= 5917 3823
imp 5918 89
all 5919
imp 5920 89
imp 5921 89
all 5922
= 169 112
imp 5924 89
all 5925
imp 5926 89
= 113 112
imp 5928 89
all 5929
imp 5930 89
* 514 5
= 5932 3834
imp 5933 89
all 5934
imp 5935 89
imp 5936 89
all 5937
imp 5938 89
imp 3602 5939
imp 3761 5940
imp 2314 5941
imp 2307 5942
imp 1814 2364
imp 229 5944
all 5945
* 685 5
s 3866
= 5947 5948
imp 5949 89
all 5950
imp 5951 89
imp 5952 89
all 5953
imp 5954 89
imp 379 5955
imp 2449 5956
imp 5946 5957
imp 2360 5958
all 5959
= 216 519
imp 5961 89
all 5962
imp 5963 89
= 59 690
imp 5965 89
all 5966
imp 5967 89
imp 363 5968
imp 229 5969
all 5970
* 961 5
* 750 1
s 5973
= 5972 5974
imp 5975 89
all 5976
imp 5977 89
imp 5978 89
all 5979
imp 5980 89
imp 379 5981
imp 375 5982
imp 5971 5983
imp 5964 5984
all 5985
all 5986
spec 400 112 822
spec 5987 17 5988
spec 5960 17 5989
spec 5943 5 5990
mp 359 5991 822
mp 371 5992 822
spec 92 17 822
mp 5931 5993 5994
mp 5927 5995 822
= 7 563
imp 5997 89
all 5998
imp 5999 89
* 3974 17
s 6001
= 4006 6002
imp 6003 89
all 6004
imp 6005 89
imp 6000 6006
all 6007
imp 6008 89
all 6009
imp 6010 89
= 7 1063
imp 6012 89
all 6013
imp 6014 89
* 2597 1
* 2616 17
s 6017
= 6016 6018
imp 6019 89
all 6020
imp 6021 89
imp 6015 6022
all 6023
imp 6024 89
all 6025
imp 6026 89
* 127 6002
+ 6028 17
* 3974 6029
s 6030
= 4006 6031
imp 6032 89
all 6033
imp 6034 89
imp 6000 6035
all 6036
* 17 3823
+ 6038 1
spec 6025 6039 822
* 961 1
= 6041 5
imp 6042 89
all 6043
imp 6044 89
s 4083
* 3670 6046
* 112 6046
+ 6048 5
* 2316 6049
s 6050
= 1 6031
* 3974 1
s 6053
* 127 6054
+ 6055 1
* 3974 6056
s 6057
* 3976 6054
= 6058 6059
* 2616 1
s 6061
* 5 6062
+ 6063 1
* 2616 6064
s 6065
* 2616 5
s 6067
* 6068 6062
= 6066 6069
all 6070
spec 411 2316 822
spec 6071 112 6072
spec 6060 5 6073
refl 6051
law 6075
subst 6052 6051 6047 6074 6076
= 1 127
imp 6078 89
* 3976 6002
= 4006 6080
imp 6081 89
all 6082
imp 6083 89
* 2616 364
s 6085
= 6041 6086
imp 6087 89
all 6088
imp 6089 89
* 6086 5
= 6041 6091
imp 6092 89
all 6093
imp 6094 89
imp 6090 6095
= 3926 17
imp 6097 89
all 6098
imp 6099 89
= 3926 69
imp 6101 89
all 6102
imp 6103 89
imp 6100 6104
all 6105
* 193 512
s 6107
spec 249 6108 822
spec 6106 3670 6109
spec 6096 6046 6110
= 7 364
imp 6112 89
all 6113
imp 6114 89
= 6016 6086
imp 6116 89
all 6117
imp 6118 89
imp 4003 6119
spec 6120 1 822
spec 209 127 3554
spec 252 1 822
spec 251 127 6123
mp 6000 6124 822
mp 1654 6122 6125
mp 6079 6126 822
mp 6115 6121 6127
mp 4010 6111 6128
mp 6084 822 6129
intro 6130
* 2616 112
s 6132
* 6086 6133
= 6016 6134
imp 6135 89
all 6136
imp 6137 89
subst 3020 1 127 822 3145
* 1063 690
s 6140
* 6141 1
= 6142 5
imp 6143 89
all 6144
imp 6145 89
* 6046 3670
= 1 6080
* 3976 1
* 1 3976
= 6149 6150
spec 66 3670 822
spec 6151 6046 6152
refl 6047
law 6154
subst 6148 6047 6147 6153 6155
* 563 519
s 6157
* 6158 1
= 6159 6002
imp 6160 89
all 6161
imp 6162 89
= 6142 6133
imp 6164 89
all 6165
imp 6166 89
* 6133 5
= 6142 6168
imp 6169 89
all 6170
imp 6171 89
imp 6167 6172
* 1945 755
s 6174
* 6175 1
= 6176 17
imp 6177 89
all 6178
imp 6179 89
= 6176 69
imp 6181 89
all 6182
imp 6183 89
imp 6180 6184
all 6185
* 561 512
s 6187
spec 249 6188 822
spec 6186 6046 6189
spec 6173 3670 6190
* 6188 17
= 6192 6046
spec 6161 17 822
mp 6193 6194 822
intro 6195
mp 6163 6191 6196
subst 6146 6147 6047 6156 6197
subst 6138 127 1 6139 6198
mp 6084 822 6199
intro 6200
mp 6079 6131 6201
intro 6202
dne 6203
subst 6045 6047 6051 6077 6204
intro 6205
gen 6206
mp 6037 6040 6207
intro 6208
mp 6027 822 6209
intro 6210
gen 6211
mp 5920 822 6212
intro 6213
dne 6214
mp 6011 822 6215
intro 6216
gen 6217
mp 5923 5996 6218
intro 6219
dne 6220
mp 5916 822 6221
intro 6222
gen 6223
mp 5839 5901 6224
intro 6225
dne 6226
intro 6227
intro 6228
gen 6229
mp 5854 5897 6230
mp 5842 5846 6231
intro 6232
intro 6233
gen 6234
gen 6235
mp 443 5835 6236
intro 6237
s 148
* 17 6239
+ 6240 5
* 112 6241
s 6242
= 6243 1
* 17 17
* 5 6245
* 1 6246
* 1 17
+ 6248 4924
+ 6247 6249
+ 51 6250
s 348
* 6252 6239
= 1 6253
= 6253 1
+ 51 4924
+ 51 6248
* 6256 6257
+ 51 4902
+ 51 4900
* 6259 6260
= 6261 1
+ 6247 4924
+ 6257 6263
* 5 4905
+ 6265 4902
+ 6260 6266
= 6267 1
+ 6248 6263
+ 51 6269
+ 4900 6266
+ 51 6271
= 6272 216
+ 6265 1
+ 4900 6274
+ 4900 1
+ 6265 6276
= 6275 6277
+ 4925 8
+ 4925 1
+ 5 6280
= 6279 6281
all 6282
spec 34 6248 822
spec 6283 6247 6284
spec 6278 4924 6285
refl 6270
law 6287
subst 6273 6269 6250 6286 6288
+ 6260 1
+ 51 6276
= 6290 6291
+ 4430 1
= 6293 5740
all 6294
spec 23 51 822
spec 6295 6248 6296
spec 6292 6263 6297
subst 6268 6270 6251 6289 6298
* 51 6257
* 4924 6257
+ 6300 6301
* 51 6260
* 4902 6260
+ 6303 6304
= 6305 1
+ 6257 6301
+ 6260 6304
= 6308 6290
= 6304 1
+ 4924 6247
+ 4902 1
+ 1 4902
= 6312 6313
spec 15 4924 822
spec 6314 6247 6315
* 4924 6248
+ 5221 6317
* 4902 51
* 4902 4900
+ 6319 6320
= 6321 1
+ 4924 6317
+ 4902 6320
= 6324 6312
= 6320 1
* 1 6245
* 5 6327
* 5 4904
* 17 6329
= 6330 1
* 64 6245
spec 5230 6245 5231
* 59 6245
* 69 4904
* 1 4904
= 6335 6336
= 70 6248
spec 66 5 822
spec 6338 1 6339
refl 6334
law 6341
subst 6337 59 64 6340 6342
= 1 6335
* 148 1
* 112 59
= 6345 6346
all 6347
spec 86 5 822
spec 6348 1 6349
spec 84 6245 6350
subst 6344 6334 6328 6351 6342
subst 6331 6334 6332 6343 6352
subst 6331 6332 6247 6333 6353
* 17 6248
* 5 6355
* 112 4900
* 17 6357
= 6358 70
= 6357 1
* 6248 17
* 4900 1
* 5 238
= 6362 6363
spec 85 17 4768
spec 6364 17 6365
* 70 17
* 148 112
= 6368 5397
= 238 5397
spec 66 17 822
spec 6370 1 6371
refl 6367
law 6373
subst 6369 70 6248 6372 6374
= 1 6368
spec 5160 1 5161
spec 6347 17 6377
subst 6376 6367 6355 6378 6374
subst 6360 6367 6361 6375 6379
subst 6360 6361 6327 6366 6380
refl 6356
law 6382
subst 6359 6355 6327 6381 6383
* 17 238
= 5248 6385
spec 6348 17 6349
spec 6386 6248 6387
subst 6326 6356 6328 6384 6388
subst 6326 6328 6247 6354 6389
refl 6323
law 6391
subst 6325 6317 6247 6390 6392
+ 1 6320
= 6321 6394
spec 53 4924 822
refl 6318
law 6397
subst 6395 5221 4924 6396 6398
subst 6322 6323 6311 6393 6399
* 4902 216
+ 6319 5248
= 6401 6402
* 4927 8
* 4927 5
+ 6405 5154
= 6404 6406
all 6407
spec 74 4924 822
spec 6408 51 6409
spec 6403 6248 6410
subst 6310 6318 6311 6400 6411
subst 6310 6311 6263 6316 6412
refl 6307
law 6414
subst 6309 6301 6263 6413 6415
+ 1 6304
= 6305 6417
= 6303 1
* 51 51
* 51 6248
+ 6420 6421
* 51 4900
+ 6420 6423
= 6424 1
+ 51 6421
+ 51 6423
= 6427 216
spec 56 6248 822
refl 6426
law 6430
subst 6428 6421 6248 6429 6431
+ 1 6423
= 6424 6433
spec 56 51 822
refl 6422
law 6436
subst 6434 6420 51 6435 6437
subst 6425 6426 6257 6432 6438
* 51 216
+ 6420 55
= 6440 6441
spec 5709 51 5710
spec 6442 6248 6443
subst 6419 6422 6257 6439 6444
refl 6302
law 6446
subst 6418 6300 6257 6445 6447
subst 6306 6307 6264 6416 6448
* 6259 1
+ 55 5248
= 6450 6451
spec 4434 4924 4435
spec 6452 6257 6453
subst 6262 6302 6264 6449 6454
subst 6262 6264 6251 6299 6455
* 6256 402
* 6259 6239
= 6458 6450
= 6239 1
+ 6248 51
+ 1 4900
= 6276 6462
spec 15 6248 822
spec 6463 51 6464
s 6248
+ 4900 51
= 1 6467
= 6467 1
+ 6248 0
s 6470
+ 4900 0
s 6472
= 6473 193
add0 6248
law 6475
refl 6471
law 6477
subst 6474 6470 6248 6476 6478
addS 6248 0
law 6480
subst 6469 6471 6466 6479 6481
refl 6461
law 6483
subst 6468 6461 6466 6482 6484
= 6239 193
refl 402
law 6487
subst 6486 70 6248 6372 6488
subst 6460 6466 6461 6485 6489
subst 6460 6461 6257 6465 6490
refl 6457
law 6492
subst 6459 402 6257 6491 6493
* 1 6239
= 6253 6495
= 6252 1
+ 4924 51
spec 6314 51 6315
s 4924
+ 4902 51
= 1 6501
= 6501 1
+ 4924 0
s 6504
+ 4902 0
s 6506
= 6507 193
add0 4924
law 6509
refl 6505
law 6511
subst 6508 6504 4924 6510 6512
addS 4924 0
law 6514
subst 6503 6505 6500 6513 6515
refl 6498
law 6517
subst 6502 6498 6500 6516 6518
= 6252 193
spec 6370 5 6371
refl 407
law 6522
subst 6520 69 4924 6521 6523
subst 6497 6500 6498 6519 6524
subst 6497 6498 6256 6499 6525
refl 408
law 6527
subst 6496 407 6256 6526 6528
subst 6255 6457 6258 6494 6529
subst 6255 6258 6251 6456 6530
subst 6254 408 6251 6531 6528
+ 6250 51
+ 4900 4902
+ 6265 6534
+ 6535 51
= 6536 1
+ 51 6249
+ 6247 6538
+ 6265 216
+ 51 6274
= 6540 6541
* 17 4930
+ 6543 8
+ 6543 1
+ 5 6545
= 6544 6546
all 6547
spec 34 6247 822
spec 6548 51 6549
spec 6542 6249 6550
+ 6249 51
+ 6247 6552
+ 6534 51
+ 6265 6554
= 6555 6274
= 6554 1
+ 6248 6256
+ 4900 216
= 6559 6291
spec 6283 51 6284
spec 6560 4924 6561
+ 6248 6498
+ 4900 6501
= 6564 6276
refl 6563
law 6566
subst 6565 6498 6256 6499 6567
+ 6534 1
+ 4900 6312
= 6569 6570
+ 4925 5
+ 6572 1
= 6573 6279
all 6574
spec 23 6248 822
spec 6575 4924 6576
spec 6571 51 6577
subst 6557 6563 6558 6568 6578
subst 6557 6558 6538 6562 6579
refl 6553
law 6581
subst 6556 6552 6538 6580 6582
+ 6535 1
+ 6265 6569
= 6584 6585
+ 6543 5
+ 6587 1
= 6588 6544
all 6589
spec 23 6247 822
spec 6590 6249 6591
spec 6586 51 6592
subst 6537 6553 6539 6583 6593
subst 6537 6539 6251 6551 6594
s 6250
= 1 6536
+ 6250 0
s 6598
+ 6535 0
s 6600
= 6601 193
add0 6250
law 6603
refl 6599
law 6605
subst 6602 6598 6250 6604 6606
addS 6250 0
law 6608
subst 6537 6599 6596 6607 6609
refl 6533
law 6611
subst 6597 6533 6596 6610 6612
= 6243 193
= 6242 1
* 1 4924
+ 6616 5
+ 1 6617
* 17 6618
* 5 4902
+ 6620 17
+ 5 6621
* 112 6622
= 6623 1
* 17 6617
+ 70 6625
* 112 6621
+ 148 6627
= 6628 1
+ 6248 6625
+ 4900 6627
= 6631 6276
= 6627 1
* 17 6616
+ 6634 69
* 112 6620
+ 6636 348
= 6637 1
+ 6247 69
+ 6265 348
= 6640 6274
refl 6639
law 6642
subst 6641 69 4924 6521 6643
+ 1 348
= 6637 6645
= 6636 1
* 17 4924
* 1 6648
* 5 5597
= 6650 59
= 5597 1
* 4924 17
spec 6386 17 6387
* 69 17
= 5603 5397
refl 6655
law 6657
subst 6656 69 4924 6521 6658
= 1 5603
* 348 1
* 112 70
= 6661 6662
spec 5160 5 5161
spec 6663 17 6664
subst 6660 6655 6648 6665 6658
subst 6652 6655 6653 6659 6666
subst 6652 6653 6246 6654 6667
refl 6649
law 6669
subst 6651 6648 6246 6668 6670
* 6248 4924
spec 6364 4924 6365
* 70 4924
* 148 4902
= 6675 4903
refl 6674
law 6677
subst 6676 70 6248 6372 6678
= 1 6675
spec 6347 4924 6377
subst 6680 6674 6634 6681 6678
subst 6647 6674 6672 6679 6682
subst 6647 6672 6649 6673 6683
subst 6647 6649 6247 6671 6684
refl 6635
law 6686
subst 6646 6634 6247 6685 6687
subst 6638 6639 6263 6644 6688
+ 6620 1
* 112 6690
+ 6636 238
= 6691 6692
spec 5127 6616 5128
spec 6693 5 6694
subst 6633 6635 6263 6689 6695
refl 6630
law 6697
subst 6632 6625 6263 6696 6698
+ 1 6627
= 6628 6700
refl 6626
law 6702
subst 6701 70 6248 6372 6703
subst 6629 6630 6269 6699 6704
spec 5127 1 5128
spec 4281 6617 6706
subst 6624 6626 6269 6705 6707
subst 6624 6269 6250 6286 6708
= 6242 238
= 6241 1
+ 6617 1
+ 6621 5
= 6713 1
+ 6616 13
+ 6620 8
+ 5 6690
= 6716 6717
* 17 4927
+ 6719 8
+ 6719 1
+ 5 6721
= 6720 6722
all 6723
spec 34 6616 822
spec 6724 1 6725
spec 6718 5 6726
+ 6616 8
+ 6620 18
= 6729 6690
refl 6728
law 6731
subst 6730 8 13 4476 6732
+ 6621 1
+ 6620 25
= 6734 6735
+ 6719 5
+ 6737 1
= 6738 6720
all 6739
spec 23 6616 822
spec 6740 5 6741
spec 6736 1 6742
subst 6714 6728 6715 6733 6743
subst 6714 6715 6618 6727 6744
= 6241 13
= 6240 1
* 5 6257
* 17 6260
= 6749 1
+ 5 6616
spec 3580 6616 3581
* 5 6248
+ 4265 6753
* 17 4900
+ 4268 6755
= 6756 1
+ 5 6753
+ 17 6755
= 6759 25
= 6755 1
* 64 17
spec 5230 17 5231
* 59 17
* 69 112
= 6765 5397
refl 6764
law 6767
subst 6766 59 64 6340 6768
= 1 6765
spec 84 17 6350
subst 6770 6764 6753 6771 6768
subst 6761 6764 6762 6769 6772
subst 6761 6762 6616 6763 6773
refl 6758
law 6775
subst 6760 6753 6616 6774 6776
+ 1 6755
= 6756 6778
refl 6754
law 6780
subst 6779 4265 5 4291 6781
subst 6757 6758 6751 6777 6782
spec 4298 6248 4299
subst 6750 6754 6751 6783 6784
subst 6750 6751 6617 6752 6785
= 6240 70
refl 403
law 6788
subst 6787 402 6257 6491 6789
subst 6747 6748 6617 6786 6790
refl 404
law 6792
subst 6746 403 6617 6791 6793
subst 6711 6712 6618 6745 6794
refl 405
law 6796
subst 6710 404 6618 6795 6797
subst 6615 6619 6250 6709 6798
refl 406
law 6800
subst 6614 405 6250 6799 6801
subst 6244 6596 6533 6613 6802
subst 6244 6533 6251 6595 6803
subst 6244 6251 408 6532 6804
gen 6805
gen 6806
gen 6807
mp 412 6238 6808
intro 6809
* 766 5
* 6188 1
s 6812
= 6811 6813
imp 6814 89
all 6815
imp 6816 89
imp 6817 89
all 6818
imp 6819 89
= 58 364
imp 6821 89
all 6822
spec 2313 193 822
spec 220 1 822
mp 220 6824 6825
= 113 127
imp 6827 89
all 6828
imp 6829 89
imp 635 186
imp 807 6831
spec 5883 17 5884
spec 6832 112 6833
+ 193 5
= 6835 17
spec 421 5 822
+ 6 17
= 6838 1
+ 51 13
+ 168 5
= 1 6841
= 6841 1
+ 51 17
+ 6844 5
= 6845 1
+ 51 18
= 6847 216
refl 5740
law 6849
subst 6848 8 13 4476 6850
+ 6844 1
+ 51 25
= 6852 6853
spec 6295 5 6296
spec 6854 1 6855
subst 6846 5740 6840 6851 6856
= 6841 13
= 168 1
+ 5 51
spec 3580 51 3581
+ 17 51
= 1 6862
= 6862 1
+ 5 0
s 6865
+ 17 0
s 6867
= 6868 193
add0 5
law 6870
refl 6866
law 6872
subst 6869 6865 5 6871 6873
addS 5 0
law 6875
subst 6864 6866 6 6874 6876
refl 6860
law 6878
subst 6863 6860 6 6877 6879
subst 6859 6860 4430 6861 6880
refl 7
law 6882
subst 6858 6 4430 6881 6883
subst 6843 6293 6840 6857 6884
subst 6842 7 6840 6885 6883
+ 216 5
spec 6295 1 6296
spec 6294 5 6888
= 6838 42
= 6 1
+ 1 51
spec 15 1 822
spec 14 51 6893
= 1 6860
= 6860 1
+ 1 0
s 6897
= 6866 193
add0 1
law 6900
refl 6898
law 6902
subst 6899 6897 1 6901 6903
addS 1 0
law 6905
subst 6896 6898 193 6904 6906
refl 6892
law 6908
subst 6895 6892 193 6907 6909
subst 6891 6892 216 6894 6910
refl 6835
law 6912
subst 6890 193 216 6911 6913
subst 6839 6887 6840 6889 6914
subst 6839 6840 7 6886 6915
subst 6839 7 17 822 6916
mp 6836 6837 6917
intro 6918
mp 423 6834 6919
mp 6830 6920 822
mp 3602 6826 6921
* 944 5
s 6159
= 6923 6924
imp 6925 89
all 6926
imp 6927 89
imp 6928 89
all 6929
imp 6930 89
* 766 1
* 765 765
* 765 6933
s 6934
= 6932 6935
imp 6936 89
all 6937
= 216 765
imp 6939 89
all 6940
imp 6941 89
spec 346 380 822
= 216 568
imp 6944 89
all 6945
imp 6946 89
imp 229 6947
imp 3769 6948
spec 236 168 822
spec 6949 364 6950
mp 3765 6951 3801
mp 2360 6952 822
mp 6942 6943 6953
* 1192 5
s 6142
= 6955 6956
imp 6957 89
all 6958
imp 6959 89
imp 6960 89
all 6961
imp 6962 89
* 561 17
* 561 943
* 6964 6965
+ 6966 5
* 944 6967
= 6968 6924
imp 6969 89
all 6970
imp 6971 89
* 283 5
* 283 765
* 6973 6974
+ 6975 1
spec 6961 6976 822
* 766 6976
* 6188 6975
s 6979
= 6978 6980
spec 6970 6975 822
= 6968 1
* 766 6975
+ 6984 6932
* 944 6966
+ 6986 6923
= 6987 1
+ 6984 6935
* 943 943
* 943 6990
s 6991
+ 6986 6992
= 6993 1
* 513 6975
s 6995
+ 6984 6996
* 2368 6966
s 6998
+ 6986 6999
= 7000 1
+ 766 513
* 7002 6975
s 7003
+ 944 2368
* 7005 6966
s 7006
* 1 6966
s 7008
= 7007 7009
= 1 6158
= 6158 1
+ 283 168
* 7013 512
s 7014
+ 561 283
* 7016 519
s 7017
= 7018 1
+ 765 513
s 7020
= 1 7005
+ 944 1
+ 943 1
s 7024
= 7023 7025
spec 11 765 822
spec 7026 513 7027
refl 7002
law 7029
subst 7022 7002 7021 7028 7030
= 7018 193
* 7016 1
+ 571 288
= 7033 7034
+ 563 5
* 7036 1
+ 3016 59
= 7037 7038
all 7039
spec 80 283 822
spec 7040 168 7041
spec 7035 512 7042
refl 7015
law 7044
subst 7032 7014 7020 7043 7045
subst 7019 7021 7002 7031 7046
* 1 519
s 7048
= 6158 7049
+ 283 17
s 7051
= 1 7016
addS 283 17
law 7054
refl 7013
law 7056
subst 7053 7013 7052 7055 7057
= 563 193
+ 561 112
= 1 7060
refl 7051
law 7062
subst 7061 7051 127 822 7063
refl 561
law 7065
subst 7059 127 7051 7064 7066
subst 4442 7052 7013 7058 7067
refl 6188
law 7069
subst 7050 561 7013 7068 7070
subst 7012 7015 7002 7047 7071
subst 7011 6188 7002 7072 7070
refl 7004
law 7074
subst 7010 7002 6188 7073 7075
+ 6984 6995
s 7077
+ 6986 6998
s 7079
= 7080 193
= 1 7006
* 7005 1
* 944 1
* 2368 1
+ 7084 7085
= 7083 7086
+ 1192 5
* 7088 1
* 1192 1
+ 7090 59
= 7089 7091
all 7092
spec 80 766 822
spec 7093 513 7094
spec 7087 6975 7095
refl 7003
law 7097
subst 7082 7003 7077 7096 7098
refl 7078
law 7100
subst 7081 7077 7003 7099 7101
addS 6984 6995
law 7103
subst 7001 7078 7004 7102 7104
subst 7001 7004 6980 7076 7105
+ 6986 193
= 6993 7107
= 1 6998
= 6998 1
* 168 6973
* 512 6974
* 7111 7112
* 519 6965
* 1 7114
= 7115 6991
* 283 6964
= 1 7117
= 7117 1
* 168 5
* 283 7120
* 283 17
* 561 7122
= 7123 571
refl 7121
law 7125
subst 7124 7120 512 822 7126
+ 6620 4900
+ 4924 7128
+ 5 7129
= 1 7123
= 7123 1
+ 5 4924
* 1363 7133
* 4412 4907
= 7135 1
+ 7133 7128
+ 4907 1
+ 17 6312
= 7138 7139
spec 4171 4924 4172
spec 7140 7128 7141
* 51 7133
* 112 7133
+ 7143 7144
* 51 4907
* 127 4907
+ 7146 7147
= 7148 1
+ 7133 7144
+ 4907 7147
= 7151 7138
= 7147 1
+ 4900 6620
+ 1 4925
= 6280 7155
spec 15 4900 822
spec 7156 6620 7157
* 112 4924
+ 148 7159
* 127 4902
+ 146 7161
= 7162 1
+ 4900 7159
+ 4925 7161
= 7165 6280
= 7161 1
* 5 348
* 17 4895
= 7169 70
refl 7168
law 7171
subst 7170 348 4902 5302 7172
* 4900 17
* 4925 1
* 17 4771
= 7175 7176
spec 6348 112 6349
spec 7177 17 7178
* 148 17
* 146 112
= 7181 5397
refl 7180
law 7183
subst 7182 148 4900 5638 7184
= 1 7181
* 146 1
* 127 70
= 7187 7188
spec 5613 5 5614
spec 7189 17 7190
subst 7186 7180 7159 7191 7184
subst 7167 7180 7174 7185 7192
subst 7167 7174 7168 7179 7193
subst 7167 7168 6620 7173 7194
refl 7164
law 7196
subst 7166 7159 6620 7195 7197
+ 1 7161
= 7162 7199
refl 7160
law 7201
subst 7200 148 4900 5638 7202
subst 7163 7164 7154 7198 7203
* 127 25
+ 146 4771
= 7205 7206
* 364 8
+ 4773 4427
= 7208 7209
all 7210
spec 74 112 822
spec 7211 5 7212
spec 7207 4924 7213
subst 7153 7160 7154 7204 7214
subst 7153 7154 7128 7158 7215
refl 7150
law 7217
subst 7152 7144 7128 7216 7218
+ 1 7147
= 7148 7220
= 7146 1
* 51 4924
+ 4733 7223
+ 3780 5684
= 7225 1
+ 5 7223
+ 17 5684
= 7228 25
spec 56 4924 822
refl 7227
law 7231
subst 7229 7223 4924 7230 7232
+ 1 5684
= 7225 7234
refl 7224
law 7236
subst 7235 4733 5 5698 7237
subst 7226 7227 7133 7233 7238
spec 5705 4924 5711
subst 7222 7224 7133 7239 7240
refl 7145
law 7242
subst 7221 7143 7133 7241 7243
subst 7149 7150 7137 7219 7244
spec 5806 7133 5807
subst 7136 7145 7137 7245 7246
subst 7136 7137 7130 7142 7247
* 1363 7120
* 4412 7122
= 7250 5804
= 7122 1
* 6844 5
* 1363 17
= 7254 1
+ 4733 69
+ 3780 348
= 7257 1
+ 5 69
+ 17 348
= 7260 25
refl 7259
law 7262
subst 7261 69 4924 6521 7263
= 7257 6645
refl 7256
law 7266
subst 7265 4733 5 5698 7267
subst 7258 7259 7133 7264 7268
= 5785 5788
spec 4434 17 4435
spec 7270 5 7271
subst 7255 7256 7133 7269 7272
= 7122 6248
= 283 1
spec 1937 51 1938
= 1 1354
= 1354 1
= 1374 193
add0 17
law 7280
refl 6868
law 7282
subst 7279 6867 17 7281 7283
addS 17 0
law 7285
subst 7278 6868 168 7284 7286
refl 6862
law 7288
subst 7277 6862 168 7287 7289
subst 7275 6862 6844 7276 7290
refl 7120
law 7292
subst 7274 168 6844 7291 7293
subst 7252 7253 7133 7273 7294
refl 7249
law 7296
subst 7251 7120 7133 7295 7297
* 1 7122
= 7123 7299
subst 7300 283 1363 1387 7126
subst 7132 7249 7134 7298 7301
subst 7132 7134 7130 7248 7302
subst 7131 7121 7130 7303 7126
+ 5 4900
* 6844 7305
+ 17 4925
* 1363 7307
= 7308 1
+ 4924 6620
+ 7305 7310
+ 4902 6719
+ 7307 7312
= 7313 1
+ 4900 7310
+ 5 7315
+ 4925 7312
+ 17 7317
= 7318 25
= 7317 1
+ 4924 7154
+ 4925 6719
+ 4902 7322
= 7323 6312
refl 7321
law 7325
subst 7324 7154 7128 7158 7326
+ 4925 6312
+ 4902 6280
= 7328 7329
+ 5040 8
+ 5040 1
+ 5 7332
= 7331 7333
all 7334
spec 34 4900 822
spec 7335 4924 7336
spec 7330 6620 7337
subst 7320 7321 7129 7327 7338
refl 7316
law 7340
subst 7319 7315 7129 7339 7341
+ 7307 1
+ 17 6280
= 7343 7344
spec 4171 4900 4172
spec 7345 7310 7346
subst 7314 7316 7130 7342 7347
* 51 7305
* 17 7305
+ 7349 7350
* 51 7307
* 112 7307
+ 7352 7353
= 7354 1
+ 7305 7350
+ 7307 7353
= 7357 7343
= 7353 1
+ 69 6755
* 112 4925
+ 348 7361
= 7362 1
+ 4924 6755
+ 4902 7361
= 7365 6312
= 7361 1
* 4924 112
spec 6386 112 6387
* 348 127
= 7370 4763
refl 6765
law 7372
subst 7371 69 4924 6521 7373
= 1 7370
spec 6663 112 6664
subst 7375 6765 6755 7376 7373
subst 7367 6765 7368 7374 7377
subst 7367 7368 6620 7369 7378
refl 7364
law 7380
subst 7366 6755 6620 7379 7381
+ 1 7361
= 7362 7383
refl 7360
law 7385
subst 7384 69 4924 6521 7386
subst 7363 7364 7310 7382 7387
* 112 25
+ 348 238
= 7389 7390
spec 5127 5 5128
spec 7391 4900 7392
subst 7359 7360 7310 7388 7393
refl 7356
law 7395
subst 7358 7350 7310 7394 7396
+ 1 7353
= 7354 7398
= 7352 1
+ 4733 6423
* 51 4925
+ 3780 7402
= 7403 1
+ 5 6423
+ 17 7402
= 7406 25
spec 56 4900 822
refl 7405
law 7409
subst 7407 6423 4900 7408 7410
+ 1 7402
= 7403 7412
refl 7401
law 7414
subst 7413 4733 5 5698 7415
subst 7404 7405 7305 7411 7416
spec 5705 4900 5711
subst 7400 7401 7305 7417 7418
refl 7351
law 7420
subst 7399 7349 7305 7419 7421
subst 7355 7356 7311 7397 7422
spec 7270 7305 7271
subst 7309 7351 7311 7423 7424
subst 7309 7311 7130 7348 7425
* 6844 6973
* 1363 6964
= 7428 5785
= 6964 1
* 1363 5
* 4412 17
= 7432 1
+ 4733 148
+ 3780 146
= 7435 1
+ 5 148
+ 17 146
= 7438 25
refl 7437
law 7440
subst 7439 148 4900 5638 7441
+ 1 146
= 7435 7443
refl 7434
law 7445
subst 7444 4733 5 5698 7446
subst 7436 7437 7305 7442 7447
spec 5806 5 5807
subst 7433 7434 7305 7448 7449
= 6964 6248
refl 6973
law 7452
subst 7451 283 1363 1387 7453
subst 7430 7431 7305 7450 7454
refl 7427
law 7456
subst 7429 6973 7305 7455 7457
* 1 6964
= 7117 7459
refl 7111
law 7461
subst 7460 168 6844 7291 7462
subst 7119 7427 7306 7458 7463
subst 7119 7306 7130 7426 7464
subst 7119 7130 7121 7304 7465
subst 7119 7121 765 7127 7466
subst 7118 7111 765 7467 7462
* 943 1
= 7469 6991
= 1 7114
= 7114 1
* 512 283
* 7473 765
* 519 561
* 7475 943
* 1 943
= 7476 7477
* 519 1
= 7479 7048
spec 66 512 822
spec 7480 283 7481
refl 7474
law 7483
subst 7478 7473 765 7482 7484
= 1 7476
* 7475 1
* 519 571
= 7487 7488
* 690 5
* 7490 1
* 690 59
= 7491 7492
all 7493
spec 86 512 822
spec 7494 283 7495
spec 7489 765 7496
subst 7486 7474 7112 7497 7484
subst 7472 7474 6933 7485 7498
refl 7112
law 7500
subst 7471 7112 6933 7499 7501
refl 6934
law 7503
subst 7470 6933 7112 7502 7504
subst 7116 765 7111 7468 7505
* 6964 1
* 2368 7507
* 7117 7479
= 7508 7509
* 3883 59
* 690 1
* 568 7512
= 7511 7513
all 7514
* 3012 59
* 1613 70
= 7516 7517
all 7518
all 7519
spec 354 168 822
spec 7520 512 7521
spec 7515 6973 7522
spec 7510 6974 7523
subst 7110 7113 6934 7506 7524
refl 6995
law 7526
subst 7109 6995 6934 7525 7527
refl 6989
law 7529
subst 7108 6934 6995 7528 7530
subst 6994 6997 6980 7106 7531
+ 6986 1
= 6987 7533
refl 6985
law 7535
subst 7534 6932 6935 822 7536
subst 6988 6989 6980 7532 7537
+ 6966 1
* 944 7539
+ 6986 7084
= 7540 7541
* 1192 8
+ 6955 7090
= 7543 7544
all 7545
spec 74 766 822
spec 7546 6975 7547
spec 7542 1 7548
subst 6983 6985 6980 7538 7549
mp 6981 6982 7550
intro 7551
mp 6972 6977 7552
intro 7553
mp 6963 822 7554
intro 7555
gen 7556
mp 6938 6954 7557
intro 7558
dne 7559
mp 6931 822 7560
intro 7561
gen 7562
mp 6823 6922 7563
intro 7564
dne 7565
mp 6820 822 7566
intro 7567
gen 7568
mp 378 822 7569
intro 7570
dne 7571
intro 7572
intro 7573
intro 7574
intro 7575
gen 7576
gen 7577
gen 7578
gen 7579
mp 401 6810 7580
intro 7581
* 4895 69
= 7583 1
* 112 83
* 112 69
* 127 7586
= 7587 1
* 112 5229
* 146 148
= 1 7590
spec 7189 70 7190
refl 350
law 7593
subst 7591 350 7589 7592 7594
= 7587 4771
= 7586 1
* 17 148
= 1 7598
= 7598 1
= 7598 70
refl 5229
law 7602
subst 7601 70 6248 6372 7603
subst 7600 6753 6616 6774 7604
subst 7599 5229 6616 7605 7603
* 17 64
= 7159 1
* 1 69
= 7168 59
refl 7609
law 7611
subst 7610 69 4924 6521 7612
* 6248 5
spec 6364 5 6365
* 70 5
= 7180 6248
refl 7616
law 7618
subst 7617 70 6248 6372 7619
= 1 7180
spec 6347 5 6377
subst 7621 7616 7607 7622 7619
subst 7608 7616 7614 7620 7623
subst 7608 7614 7609 7615 7624
subst 7608 7609 6616 7613 7625
= 7586 238
refl 83
law 7628
subst 7627 59 64 6340 7629
subst 7597 7607 6616 7626 7630
subst 7597 6616 5229 7606 7631
refl 7585
law 7633
subst 7596 83 5229 7632 7634
subst 7588 7589 350 7595 7635
spec 5612 59 5615
subst 7584 7585 350 7636 7637
gen 7638
gen 7639
gen 7640
gen 7641
mp 355 7582 7642
intro 7643
spec 337 1 822
mp 229 7645 822
* 168 1
* 17 6245
s 7648
= 7647 7649
imp 7650 89
all 7651
imp 7652 89
s 59
* 6 7654
= 7655 341
spec 7651 7654 822
s 64
* 193 7658
* 1 1
* 1 7660
s 7661
= 7659 7662
subst 2611 5 193 822 2613
s 6
* 6 5
s 7666
* 7665 7667
= 7668 1
+ 7660 7661
+ 7660 7670
+ 7660 7671
+ 1 7672
+ 1 7673
+ 1 7674
+ 51 7675
+ 51 7676
* 193 193
* 193 7678
s 7679
* 6 6
* 6 7681
s 7682
= 1 7683
= 7683 1
+ 7676 51
+ 339 340
+ 339 7687
+ 339 7688
+ 5 7689
+ 5 7690
+ 5 7691
+ 51 7692
+ 7693 51
= 7694 1
+ 7675 51
+ 51 7696
+ 7692 51
+ 51 7698
= 7699 216
= 7698 1
+ 51 7674
+ 1 7702
spec 5741 7674 5743
+ 7674 51
+ 1 7705
+ 7691 51
+ 5 7707
= 7708 8
= 7707 1
+ 51 7673
+ 1 7711
spec 5741 7673 5743
+ 7673 51
+ 1 7714
+ 7690 51
+ 5 7716
= 7717 8
= 7716 1
+ 51 7672
+ 1 7720
spec 5741 7672 5743
+ 7672 51
+ 1 7723
+ 7689 51
+ 5 7725
= 7726 8
= 7725 1
+ 51 7671
+ 7660 7729
+ 339 216
+ 339 1
+ 51 7732
= 7731 7733
+ 6245 8
+ 6245 1
+ 5 7736
= 7735 7737
all 7738
spec 34 7660 822
spec 7739 51 7740
spec 7734 7671 7741
+ 7671 51
+ 7660 7743
+ 7688 51
+ 339 7745
= 7746 7732
= 7745 1
+ 51 7670
+ 7660 7749
spec 7734 7670 7741
+ 7670 51
+ 7660 7752
+ 7687 51
+ 339 7754
= 7755 7732
= 7754 1
+ 51 7661
+ 7660 7758
spec 7734 7661 7741
+ 7661 51
+ 7660 7761
+ 340 51
+ 339 7763
= 7764 7732
+ 340 1
+ 1 340
= 7766 7767
spec 15 7661 822
spec 7768 51 7769
refl 7762
law 7771
subst 7765 7761 7758 7770 7772
+ 7687 1
+ 339 7766
= 7774 7775
+ 6245 5
+ 7777 1
= 7778 7735
all 7779
spec 23 7660 822
spec 7780 7661 7781
spec 7776 51 7782
subst 7757 7762 7759 7773 7783
subst 7757 7759 7749 7760 7784
refl 7753
law 7786
subst 7756 7752 7749 7785 7787
+ 7688 1
+ 339 7774
= 7789 7790
spec 7780 7670 7781
spec 7791 51 7792
subst 7748 7753 7750 7788 7793
subst 7748 7750 7729 7751 7794
refl 7744
law 7796
subst 7747 7743 7729 7795 7797
+ 7689 1
+ 339 7789
= 7799 7800
spec 7780 7671 7781
spec 7801 51 7802
subst 7728 7744 7730 7798 7803
subst 7728 7730 7720 7742 7804
refl 7724
law 7806
subst 7727 7723 7720 7805 7807
+ 7690 1
+ 5 7799
= 7809 7810
spec 22 7672 4214
spec 7811 51 7812
subst 7719 7724 7721 7808 7813
subst 7719 7721 7711 7722 7814
refl 7715
law 7816
subst 7718 7714 7711 7815 7817
+ 7691 1
+ 5 7809
= 7819 7820
spec 22 7673 4214
spec 7821 51 7822
subst 7710 7715 7712 7818 7823
subst 7710 7712 7702 7713 7824
refl 7706
law 7826
subst 7709 7705 7702 7825 7827
+ 7692 1
+ 5 7819
= 7829 7830
spec 22 7674 4214
spec 7831 51 7832
subst 7701 7706 7703 7828 7833
subst 7701 7703 7676 7704 7834
refl 7697
law 7836
subst 7700 7696 7676 7835 7837
+ 7693 1
+ 51 7829
= 7839 7840
spec 6295 7675 6296
spec 7841 51 7842
subst 7695 7697 7677 7838 7843
s 7676
= 1 7694
+ 7676 0
s 7847
+ 7693 0
s 7849
= 7850 193
add0 7676
law 7852
refl 7848
law 7854
subst 7851 7847 7676 7853 7855
addS 7676 0
law 7857
subst 7695 7848 7845 7856 7858
refl 7686
law 7860
subst 7846 7686 7845 7859 7861
= 7683 193
= 7682 1
+ 1 7660
+ 1 7865
+ 51 7866
* 216 7867
+ 5 339
+ 5 7869
+ 51 7870
* 4430 7871
= 7872 1
+ 1 7671
+ 7867 7874
+ 5 7688
+ 7871 7876
= 7877 1
+ 7866 7874
+ 51 7879
+ 7870 7876
+ 51 7881
= 7882 216
= 7881 1
+ 7865 7874
+ 1 7885
+ 7869 7876
+ 5 7887
= 7888 8
= 7887 1
+ 7660 7874
+ 1 7891
+ 339 7876
+ 5 7893
= 7894 8
+ 339 8
+ 5 7732
= 7896 7897
spec 7739 1 7740
spec 7898 7671 7899
refl 7892
law 7901
subst 7895 7891 7673 7900 7902
+ 7869 1
= 7904 7897
spec 22 7660 4214
spec 7905 7874 7906
subst 7890 7892 7674 7903 7907
refl 7886
law 7909
subst 7889 7885 7674 7908 7910
+ 7870 1
+ 5 7904
= 7912 7913
spec 22 7865 4214
spec 7914 7874 7915
subst 7884 7886 7675 7911 7916
refl 7880
law 7918
subst 7883 7879 7675 7917 7919
+ 7871 1
+ 51 7912
= 7921 7922
spec 6295 7866 6296
spec 7923 7874 7924
subst 7878 7880 7676 7920 7925
* 51 7867
* 1 7867
+ 7927 7928
* 51 7871
* 5 7871
+ 7930 7931
= 7932 1
+ 7867 7928
+ 7871 7931
= 7935 7921
= 7931 1
* 1 7866
+ 52 7938
* 5 7870
+ 4265 7940
= 7941 1
+ 1 7938
+ 5 7940
= 7944 8
= 7940 1
* 1 7865
+ 7660 7947
* 5 7869
+ 339 7949
= 7950 7732
* 5 8
+ 339 59
= 7952 7953
spec 73 1 4319
spec 7954 7660 7955
refl 7948
law 7957
subst 7951 7947 7670 7956 7958
spec 7954 7865 7955
subst 7946 7948 7671 7959 7960
refl 7943
law 7962
subst 7945 7938 7671 7961 7963
+ 1 7940
= 7941 7965
refl 7939
law 7967
subst 7966 52 1 4327 7968
subst 7942 7943 7874 7964 7969
spec 4334 7866 4335
subst 7937 7939 7874 7970 7971
refl 7934
law 7973
subst 7936 7928 7874 7972 7974
+ 1 7931
= 7932 7976
= 7930 1
* 51 7866
+ 6420 7979
* 51 7870
+ 6420 7981
= 7982 1
+ 51 7979
+ 51 7981
= 7985 216
= 7981 1
* 51 7865
+ 55 7988
* 51 7869
+ 4733 7990
= 7991 1
+ 1 7988
+ 5 7990
= 7994 8
= 7990 1
* 51 7660
+ 55 7997
* 51 339
+ 4733 7999
= 8000 1
+ 1 7997
+ 5 7999
= 8003 8
spec 56 7660 822
refl 8002
law 8006
subst 8004 7997 7660 8005 8007
+ 1 7999
= 8000 8009
refl 7998
law 8011
subst 8010 55 1 4830 8012
subst 8001 8002 7865 8008 8013
spec 5709 1 5710
spec 5708 7660 8015
subst 7996 7998 7865 8014 8016
refl 7993
law 8018
subst 7995 7988 7865 8017 8019
+ 1 7990
= 7991 8021
refl 7989
law 8023
subst 8022 55 1 4830 8024
subst 7992 7993 7866 8020 8025
spec 5708 7865 8015
subst 7987 7989 7866 8026 8027
refl 7984
law 8029
subst 7986 7979 7866 8028 8030
+ 1 7981
= 7982 8032
refl 7980
law 8034
subst 8033 6420 51 6435 8035
subst 7983 7984 7867 8031 8036
spec 6442 7866 6443
subst 7978 7980 7867 8037 8038
refl 7929
law 8040
subst 7977 7927 7867 8039 8041
subst 7933 7934 7875 7975 8042
spec 4434 1 4435
spec 4433 7867 8044
subst 7873 7929 7875 8043 8045
subst 7873 7875 7676 7926 8046
* 216 7678
* 4430 7681
= 8049 4431
= 7681 1
* 216 216
* 4430 4430
= 8053 1
+ 216 7865
spec 6294 7865 6888
* 1 216
+ 6440 8057
* 51 4430
* 5 4430
+ 8059 8060
= 8061 1
+ 216 8057
+ 4430 8060
= 8064 6293
= 8060 1
+ 52 7660
+ 4265 339
+ 1 339
= 8068 8069
refl 8067
law 8071
subst 8070 52 1 4327 8072
spec 4334 1 4335
subst 8066 8067 7865 8073 8074
refl 8063
law 8076
subst 8065 8057 7865 8075 8077
+ 1 8060
= 8061 8079
= 8059 1
+ 6420 4733
= 8082 1
+ 51 55
+ 51 4733
= 8085 216
refl 8084
law 8087
subst 8086 55 1 4830 8088
+ 1 4733
= 8082 8090
refl 6441
law 8092
subst 8091 6420 51 6435 8093
subst 8083 8084 216 8089 8094
spec 6442 1 6443
subst 8081 6441 216 8095 8096
refl 8058
law 8098
subst 8080 6440 216 8097 8099
subst 8062 8063 8055 8078 8100
spec 4433 216 8044
subst 8054 8058 8055 8101 8102
subst 8054 8055 7867 8056 8103
* 216 193
* 4430 6
= 8106 4431
refl 8105
law 8108
subst 8107 193 216 6911 8109
* 1 6
= 7681 8111
refl 7678
law 8113
subst 8112 193 216 6911 8114
subst 8051 8105 8052 8110 8115
subst 8051 8052 7867 8104 8116
refl 8048
law 8118
subst 8050 7678 7867 8117 8119
* 1 7681
= 7682 8121
refl 7679
law 8123
subst 8122 193 216 6911 8124
subst 7864 8048 7868 8120 8125
subst 7864 7868 7676 8047 8126
refl 7680
law 8128
subst 7863 7679 7676 8127 8129
subst 7685 7845 7686 7862 8130
subst 7685 7686 7677 7844 8131
subst 7684 7680 7677 8132 8129
+ 51 216
+ 51 7865
* 8134 8135
+ 51 4430
+ 51 7869
* 8137 8138
= 8139 1
+ 1 7874
+ 51 8141
+ 8135 8142
+ 5 7876
+ 51 8144
+ 8138 8145
= 8146 1
+ 7865 8142
+ 51 8148
+ 7869 8145
+ 51 8150
= 8151 216
= 8150 1
+ 7660 8142
+ 1 8154
+ 339 8145
+ 5 8156
= 8157 8
= 8156 1
+ 7660 8141
+ 51 8160
+ 339 8144
+ 51 8162
= 8163 216
= 8162 1
spec 7898 7874 7899
subst 8165 7892 7674 7903 8166
refl 8161
law 8168
subst 8164 8160 7674 8167 8169
spec 7734 8141 7741
subst 8159 8161 7702 8170 8171
refl 8155
law 8173
subst 8158 8154 7702 8172 8174
spec 7905 8142 7906
subst 8153 8155 7703 8175 8176
subst 8153 7703 7676 7704 8177
refl 8149
law 8179
subst 8152 8148 7676 8178 8180
+ 8138 1
+ 51 7904
= 8182 8183
spec 6295 7865 6296
spec 8184 8142 8185
subst 8147 8149 7677 8181 8186
* 51 8135
* 216 8135
+ 8188 8189
* 51 8138
* 4430 8138
+ 8191 8192
= 8193 1
+ 8135 8189
+ 8138 8192
= 8196 8182
= 8192 1
+ 1 7670
+ 8135 8199
+ 5 7687
+ 8138 8201
= 8202 1
+ 7865 8199
+ 51 8204
+ 7869 8201
+ 51 8206
= 8207 216
= 8206 1
+ 7660 8199
+ 1 8210
+ 339 8201
+ 5 8212
= 8213 8
spec 7898 7670 7899
refl 8211
law 8216
subst 8214 8210 7874 8215 8217
spec 7905 8199 7906
subst 8209 8211 8141 8218 8219
refl 8205
law 8221
subst 8208 8204 8141 8220 8222
spec 8184 8199 8185
subst 8203 8205 8142 8223 8224
* 1 8135
+ 8188 8226
* 5 8138
+ 8191 8228
= 8229 1
+ 8135 8226
+ 8138 8228
= 8232 8182
= 8228 1
+ 52 7947
+ 4265 7949
= 8236 1
+ 1 7947
+ 5 7949
= 8239 8
refl 8238
law 8241
subst 8240 7947 7670 7956 8242
+ 1 7949
= 8236 8244
refl 8235
law 8246
subst 8245 52 1 4327 8247
subst 8237 8238 8199 8243 8248
spec 4334 7865 4335
subst 8234 8235 8199 8249 8250
refl 8231
law 8252
subst 8233 8226 8199 8251 8253
+ 1 8228
= 8229 8255
= 8191 1
+ 6420 7988
+ 6420 7990
= 8259 1
+ 51 7988
+ 51 7990
= 8262 216
refl 8261
law 8264
subst 8263 7988 7865 8017 8265
= 8259 8021
refl 8258
law 8268
subst 8267 6420 51 6435 8269
subst 8260 8261 8135 8266 8270
spec 6442 7865 6443
subst 8257 8258 8135 8271 8272
refl 8227
law 8274
subst 8256 8188 8135 8273 8275
subst 8230 8231 8200 8254 8276
spec 4433 8135 8044
subst 8198 8227 8200 8277 8278
subst 8198 8200 8142 8225 8279
refl 8195
law 8281
subst 8197 8189 8142 8280 8282
+ 1 8192
= 8193 8284
refl 8190
law 8286
subst 8285 8188 8135 8273 8287
subst 8194 8195 8143 8283 8288
* 8137 1
+ 55 4431
= 8290 8291
spec 4434 216 4435
spec 8292 8135 8293
subst 8140 8190 8143 8289 8294
subst 8140 8143 7677 8187 8295
* 193 1
s 8297
* 8134 8298
* 8137 7667
= 8300 8290
= 7667 1
+ 7865 51
+ 7869 51
= 8304 1
+ 51 7660
+ 1 8306
spec 5741 7660 5743
+ 7660 51
+ 1 8309
+ 339 51
+ 5 8311
= 8312 8
= 7732 8069
spec 15 7660 822
spec 8314 51 8315
refl 8310
law 8317
subst 8313 8309 8306 8316 8318
spec 7905 51 7906
subst 8305 8310 8307 8319 8320
subst 8305 8307 8135 8308 8321
s 7865
= 1 8304
+ 7865 0
s 8325
+ 7869 0
s 8327
= 8328 193
add0 7865
law 8330
refl 8326
law 8332
subst 8329 8325 7865 8331 8333
addS 7865 0
law 8335
subst 8305 8326 8323 8334 8336
refl 8303
law 8338
subst 8324 8303 8323 8337 8339
= 7667 193
= 7666 1
* 216 1
* 4430 5
= 8344 1
+ 55 7660
+ 4733 339
= 8347 8069
refl 8346
law 8349
subst 8348 55 1 4830 8350
spec 4433 1 8044
subst 8345 8346 7865 8351 8352
= 7666 64
refl 8297
law 8355
subst 8354 193 216 6911 8356
subst 8342 8343 7865 8353 8357
refl 8298
law 8359
subst 8341 8297 7865 8358 8360
subst 8302 8323 8303 8340 8361
subst 8302 8303 8135 8322 8362
refl 8299
law 8364
subst 8301 8298 8135 8363 8365
* 1 7667
= 7668 8367
s 193
= 7665 1
+ 216 51
+ 4430 51
= 8372 1
+ 51 6892
+ 51 6860
= 8375 216
refl 8374
law 8377
subst 8376 6892 216 6894 8378
spec 6294 51 6888
subst 8373 8374 8134 8379 8380
s 216
= 1 8372
+ 216 0
s 8384
+ 4430 0
s 8386
= 8387 193
add0 216
law 8389
refl 8385
law 8391
subst 8388 8384 216 8390 8392
addS 216 0
law 8394
subst 8373 8385 8382 8393 8395
refl 8371
law 8397
subst 8383 8371 8382 8396 8398
= 7665 193
refl 8369
law 8401
subst 8400 193 216 6911 8402
subst 8370 8382 8371 8399 8403
subst 8370 8371 8134 8381 8404
* 8369 8298
refl 8406
law 8407
subst 8368 8369 8134 8405 8408
subst 7669 8299 8136 8366 8409
subst 7669 8136 7677 8296 8410
subst 7669 7677 7680 8133 8411
subst 7663 193 5 7664 8412
mp 7656 7657 8413
intro 8414
mp 7653 822 8415
intro 8416
gen 8417
mp 196 7646 8418
intro 8419
dne 8420
intro 8421
gen 8422
mp 347 7644 8423
intro 8424
spec 198 1 822
= 0 1
imp 8427 89
imp 229 8428
spec 189 0 822
spec 8429 1 8430
mp 229 8431 822
subst 3020 1 0 822 3145
mp 8427 8432 8433
intro 8434
mp 192 8426 8435
intro 8436
gen 8437
mp 338 8425 8438
intro 8439
imp 316 89
all 8441
= 2806 17
imp 8443 89
all 8444
imp 8445 89
imp 8446 89
imp 616 8447
imp 8448 89
imp 8449 89
all 8450
imp 8451 89
* 193 5
spec 300 8453 822
spec 8452 17 8454
imp 624 89
all 8456
imp 8457 89
spec 8456 1 822
imp 2813 624
* 381 1
+ 8461 5
= 8462 512
imp 8463 89
all 8464
imp 8465 89
imp 8466 89
imp 735 8467
imp 8468 89
imp 8469 744
all 8470
= 309 519
imp 8472 89
all 8473
imp 8474 89
imp 8475 89
imp 307 8476
imp 8477 89
= 519 318
imp 8479 89
all 8480
imp 8481 89
imp 8482 89
imp 307 8483
imp 8484 89
imp 8478 8485
all 8486
all 8487
spec 329 112 822
spec 8488 17 8489
spec 8471 5 8490
spec 8460 1 8491
mp 316 8492 822
mp 325 8459 8493
intro 8494
mp 8458 822 8495
intro 8496
gen 8497
mp 8442 8455 8498
intro 8499
dne 8500
gen 8501
gen 8502
gen 8503
mp 336 8440 8504
intro 8505
mp 315 822 2952
intro 8507
dne 8508
mp 307 822 8509
mp 313 822 822
intro 8511
intro 8512
mp 315 822 8513
intro 8514
dne 8515
spec 464 1 822
= 364 1
= 1 2965
subst 8519 309 127 822 2976
subst 8518 309 318 2977 8520
mp 319 8517 8521
intro 8522
mp 466 822 8523
intro 8524
gen 8525
mp 312 8516 8526
intro 8527
dne 8528
mp 322 8510 8529
intro 8530
intro 8531
gen 8532
gen 8533
gen 8534
gen 8535
mp 330 8506 8536
intro 8537
= 289 168
imp 8539 89
all 8540
imp 8541 89
imp 8542 89
imp 287 8543
imp 8544 89
imp 8545 89
all 8546
imp 8547 89
imp 299 8548
all 8549
= 7 168
imp 8551 89
all 8552
imp 8553 89
+ 7647 5
= 8555 0
imp 8556 89
all 8557
imp 8558 89
imp 8559 89
imp 8554 8560
imp 8561 89
imp 8562 89
all 8563
imp 8564 89
ind 299
+ 58 0
= 8567 0
imp 8568 89
all 8569
imp 8570 89
imp 8571 89
imp 220 8572
imp 8573 89
spec 8563 0 822
mp 220 822 6825
* 193 0
+ 8577 0
= 8578 0
spec 8569 0 822
* 6 0
+ 8581 0
= 8582 1
mul0 193
law 8584
add0 8577
law 8586
subst 8583 8577 0 8585 8587
mp 8579 8580 8588
intro 8589
mp 8571 8576 8590
intro 8591
mp 8574 8575 8592
intro 8593
mp 8565 8566 8594
+ 571 5
= 8596 283
imp 8597 89
all 8598
imp 8599 89
imp 8600 89
imp 5905 8601
imp 8602 89
imp 8603 89
all 8604
imp 8605 89
mp 293 822 822
intro 8607
intro 8608
mp 295 822 8609
intro 8610
dne 8611
+ 3016 5
= 8613 561
imp 8614 89
all 8615
imp 8616 89
imp 8617 89
imp 6000 8618
imp 8619 89
imp 8620 89
all 8621
imp 8622 89
= 6 283
imp 8624 89
+ 842 1
= 8626 561
imp 8627 89
all 8628
imp 8629 89
+ 571 168
= 8631 283
imp 8632 89
all 8633
imp 8634 89
imp 8635 89
imp 8630 8636
imp 8637 89
spec 8621 6 822
imp 6859 89
+ 782 1
= 8641 5
imp 8642 89
all 8643
imp 8644 89
imp 8640 8645
imp 2207 8646
spec 210 6 822
spec 8647 283 8648
mp 2161 8649 822
mp 8625 8650 822
mp 8630 822 8651
+ 288 6
= 8653 168
spec 8633 1 822
+ 568 168
= 8656 1
s 289
s 2999
= 8659 193
refl 8658
law 8661
subst 8660 289 17 822 8662
addS 288 5
law 8664
subst 8657 8658 168 8663 8665
mp 8654 8655 8666
intro 8667
mp 8635 8652 8668
intro 8669
mp 8638 8639 8670
intro 8671
mp 8623 822 8672
intro 8673
+ 571 0
= 8675 283
imp 8676 89
all 8677
imp 8678 89
imp 8679 89
imp 3769 8680
imp 8681 89
spec 8621 0 822
spec 220 112 822
mp 3769 822 8684
* 283 193
+ 8686 0
= 8687 168
spec 8677 193 822
+ 3447 0
= 8690 1
+ 288 283
= 3291 1
+ 64 1
+ 64 168
= 8694 8695
= 1 561
= 1 168
refl 6
law 8699
subst 8698 6 283 822 8700
refl 283
law 8702
subst 8697 283 6 8701 8703
+ 58 6
refl 8705
law 8706
subst 8696 6 283 8704 8707
subst 8693 8653 168 8666 8708
mulS 283 1
law 8710
add0 8686
law 8712
subst 8691 8686 8692 8711 8713
subst 8691 8692 168 8709 8714
mp 8688 8689 8715
intro 8716
mp 8679 8685 8717
intro 8718
mp 8682 8683 8719
intro 8720
mp 8623 822 8721
intro 8722
mp 8625 8674 8723
intro 8724
dne 8725
mp 8623 822 8726
intro 8727
gen 8728
mp 292 8612 8729
intro 8730
dne 8731
intro 8732
mp 295 822 3180
intro 8734
dne 8735
mp 287 8733 8736
mp 8606 822 8737
intro 8738
gen 8739
mp 298 822 8740
intro 8741
dne 8742
intro 8743
gen 8744
mp 8550 8595 8745
gen 8746
mp 301 8538 8747
intro 8748
= 8 283
imp 8750 89
all 8751
imp 8752 89
imp 8753 268
imp 229 8754
all 8755
imp 8756 272
imp 8757 89
imp 8758 89
imp 229 8759
imp 8760 89
imp 8761 89
all 8762
imp 8763 89
imp 280 8764
all 8765
= 8 0
imp 8767 89
all 8768
imp 8769 89
imp 8770 268
imp 229 8771
all 8772
imp 8773 200
imp 8774 89
imp 8775 89
imp 229 8776
imp 8777 89
imp 8778 89
all 8779
imp 8780 89
ind 280
= 59 168
imp 8783 89
all 8784
imp 8785 89
imp 8770 8786
imp 229 8787
all 8788
imp 102 89
imp 8789 8790
imp 8791 89
imp 8792 89
imp 220 8793
imp 8794 89
spec 8779 193 822
= 216 0
imp 8797 89
all 8798
imp 8799 89
spec 181 0 822
imp 108 229
imp 225 8802
all 8803
spec 125 51 822
spec 8804 1 8805
spec 8803 0 8806
mp 229 8807 822
mp 8770 8808 822
mp 8800 8801 8809
intro 8810
dne 8811
intro 8812
intro 8813
gen 8814
mp 8789 822 8815
mp 102 8816 2788
intro 8817
mp 8792 8576 8818
intro 8819
mp 8795 8796 8820
intro 8821
mp 8781 8782 8822
= 8 561
imp 8824 89
all 8825
imp 8826 89
imp 8827 268
imp 229 8828
all 8829
imp 635 89
imp 8830 8831
imp 8832 89
imp 8833 89
imp 229 8834
imp 8835 89
imp 8836 89
all 8837
imp 8838 89
* 5 168
= 216 8840
imp 8841 89
all 8842
imp 8843 89
* 17 283
= 59 8845
imp 8846 89
all 8847
imp 8848 89
imp 8753 8849
imp 229 8850
all 8851
= 113 8840
imp 8853 89
all 8854
imp 8855 89
imp 8856 89
imp 8852 8857
imp 8858 89
imp 8859 89
imp 8844 8860
imp 8861 89
spec 8837 8111 822
= 216 168
imp 8864 89
all 8865
imp 8866 89
spec 236 1 822
spec 235 6 8868
mp 229 8869 822
spec 220 5 822
mp 8867 8870 8871
mp 8844 822 8872
imp 8698 89
= 70 112
imp 8875 89
all 8876
imp 8877 89
= 70 148
imp 8879 89
all 8880
imp 8881 89
imp 8878 8882
spec 249 1 822
spec 248 5 8884
spec 8883 168 8885
imp 363 416
imp 229 8887
spec 8888 1 822
mp 229 8889 822
spec 251 17 6123
spec 209 168 3554
mp 8753 8892 822
mp 8874 8893 822
mp 287 8891 8894
mp 264 8890 8895
mp 268 8886 8896
mp 8849 822 8897
intro 8898
= 64 8840
spec 8847 5 822
= 6248 8845
subst 3020 1 168 822 3145
* 1 283
= 288 8904
spec 66 168 822
spec 8905 5 8906
subst 8902 168 1 8903 8907
mp 8900 8901 8908
intro 8909
mp 8849 822 8910
intro 8911
mp 8874 8899 8912
intro 8913
dne 8914
intro 8915
intro 8916
gen 8917
mp 8852 822 8918
= 8 8840
imp 8920 89
all 8921
imp 8922 89
spec 1929 1 1930
spec 3717 8111 8924
mp 121 8925 822
spec 259 1 822
spec 258 6 8927
mp 8867 8928 8871
mp 8923 8926 8929
mp 8856 8919 8930
intro 8931
mp 8859 8873 8932
intro 8933
mp 8862 8863 8934
intro 8935
intro 8936
mp 121 822 822
intro 8938
intro 8939
mp 273 822 8940
intro 8941
dne 8942
mp 121 8937 8943
intro 8944
mp 271 822 822
intro 8946
intro 8947
mp 273 822 8948
intro 8949
dne 8950
mp 271 8945 8951
intro 8952
mp 274 822 822
intro 8954
intro 8955
mp 276 822 8956
intro 8957
dne 8958
mp 274 8953 8959
intro 8960
mp 276 822 2127
intro 8962
dne 8963
mp 229 8961 8964
intro 8965
mp 277 8966 822
mp 8839 822 8967
intro 8968
gen 8969
mp 279 822 8970
intro 8971
dne 8972
intro 8973
gen 8974
mp 8766 8823 8975
gen 8976
mp 282 8749 8977
intro 8978
+ 4268 1
= 8980 69
imp 8981 89
all 8982
imp 8983 89
= 25 4268
imp 8985 89
all 8986
imp 8987 89
= 113 5113
imp 8989 89
all 8990
imp 8991 89
+ 5113 1
= 8993 5
imp 8994 89
all 8995
imp 8996 89
imp 8997 121
imp 8992 8998
spec 3718 4265 3719
spec 8999 59 9000
= 5 4265
spec 3561 4265 3562
= 1 4268
refl 4265
law 9005
subst 9004 4265 5 4291 9006
mp 9002 9003 9007
mp 8988 9001 9008
= 8993 148
imp 9010 89
all 9011
imp 9012 89
imp 229 9013
imp 5931 9014
= 147 5124
imp 9016 89
all 9017
imp 9018 89
imp 108 9019
imp 3761 9020
all 9021
* 364 17
+ 9023 1
= 9024 148
imp 9025 89
all 9026
imp 9027 89
imp 108 9028
imp 1430 9029
all 9030
all 9031
spec 157 5 822
spec 9032 5 9033
spec 9022 51 9034
spec 9015 1 9035
mp 835 9036 837
mp 229 9037 822
mp 8984 9009 9038
intro 9039
gen 9040
gen 9041
mp 260 8979 9042
intro 9043
+ 6862 1
= 9045 6860
imp 9046 89
all 9047
imp 9048 89
= 4992 18
imp 9050 89
all 9051
imp 9052 89
imp 9053 1425
all 9054
spec 166 5 822
spec 9055 1 9056
spec 164 51 9057
= 169 6860
imp 9059 89
all 9060
imp 9061 89
= 9045 168
imp 9063 89
all 9064
imp 9065 89
+ 1354 1
= 9067 283
imp 9068 89
all 9069
imp 9070 89
= 9067 5
imp 9072 89
all 9073
imp 9074 89
imp 2207 9075
imp 9071 9076
= 1322 17
imp 9078 89
all 9079
imp 9080 89
= 1322 5
imp 9082 89
all 9083
imp 9084 89
imp 108 9085
imp 9081 9086
all 9087
spec 125 6860 822
spec 9088 6 9089
spec 9077 6892 9090
= 6860 6
imp 6864 9075
spec 110 6860 822
spec 9093 6 9094
subst 8698 6 4430 6881 8700
subst 6864 4430 6 9096 6861
mp 9092 9095 9097
mp 9066 9091 9098
= 7 6860
imp 9100 89
all 9101
imp 9102 89
= 665 168
imp 9104 89
all 9105
imp 9106 89
imp 186 2207
imp 9107 9108
spec 2220 193 2221
spec 9109 6892 9110
mp 173 9111 822
= 193 6892
imp 6891 186
spec 110 193 822
spec 9114 6892 9115
subst 6895 6892 216 6894 6909
subst 6891 216 6892 9117 6911
mp 9113 9116 9118
mp 9103 9112 9119
mp 9062 9099 9120
mp 9049 9058 9121
intro 9122
gen 9123
gen 9124
mp 253 9044 9125
intro 9126
= 4771 348
imp 9128 89
all 9129
imp 9130 89
* 112 64
= 9132 69
spec 9129 64 822
* 127 4924
= 9135 1
* 238 5
* 5124 17
= 9138 6248
refl 9137
law 9140
subst 9139 238 17 822 9141
= 1 9138
spec 5613 1 5614
spec 5159 5 9144
subst 9143 9137 9132 9145 9141
subst 9136 9137 69 9142 9146
mp 9133 9134 9147
intro 9148
mp 9131 822 9149
intro 9150
gen 9151
mp 241 822 9152
intro 9153
dne 9154
intro 9155
gen 9156
gen 9157
gen 9158
mp 250 9127 9159
intro 9160
+ 6420 1
= 9162 69
imp 9163 89
all 9164
imp 9165 89
= 216 6420
imp 9167 89
all 9168
imp 9169 89
= 9162 5
imp 9171 89
all 9172
imp 9173 89
imp 9174 229
imp 9170 9175
spec 8804 6420 8805
spec 9176 59 9177
= 51 6420
= 51 1
imp 9180 229
spec 110 51 822
spec 9181 6420 9182
= 1 6420
refl 6420
law 9185
subst 9184 6420 51 6435 9186
mp 9179 9183 9187
mp 9170 9178 9188
= 9162 148
imp 9190 89
all 9191
imp 9192 89
imp 229 9193
imp 493 9194
= 3781 5124
imp 9196 89
all 9197
imp 9198 89
imp 108 9199
imp 359 9200
all 9201
spec 3796 5 3797
spec 9202 51 9203
spec 9195 1 9204
mp 225 9205 822
mp 229 9206 822
mp 9166 9189 9207
intro 9208
intro 9209
gen 9210
gen 9211
mp 237 9161 9212
intro 9213
imp 97 220
spec 175 0 822
spec 9215 1 9216
mp 97 9217 886
gen 9218
mp 221 9214 9219
intro 9220
spec 2220 1 2221
spec 5882 5 9222
spec 2580 1 2581
mp 108 9224 822
mp 187 9225 822
mp 186 9223 9226
mp 204 9227 822
mp 2198 2199 9228
intro 9229
dne 9230
intro 9231
intro 9232
gen 9233
gen 9234
mp 215 9221 9235
intro 9236
mp 192 8426 822
spec 993 1 822
+ 561 5
= 9240 1
= 1 133
refl 135
law 9243
subst 9242 135 17 822 9244
subst 4082 17 135 9245 4089
= 9240 128
+ 51 1936
+ 112 193
+ 127 6
= 1 9250
= 9250 1
+ 112 216
+ 127 4430
= 9254 1
+ 51 113
+ 51 1444
= 9257 216
spec 1366 1 1367
refl 9256
law 9260
subst 9258 113 1936 9259 9261
+ 127 216
+ 51 128
= 9263 9264
spec 4675 51 4676
spec 9265 1 9266
subst 9255 9256 9248 9262 9267
= 9250 128
refl 9249
law 9270
subst 9269 193 216 6911 9271
subst 9252 9253 9248 9268 9272
subst 9251 9249 9248 9273 9271
+ 1363 1
+ 4412 5
= 9276 1
+ 4412 1
= 9278 9264
spec 6295 112 6296
spec 9279 1 9280
subst 9277 9256 9248 9262 9281
= 9240 13
refl 665
law 9284
subst 9283 283 1363 1387 9285
subst 9241 9275 9248 9282 9286
subst 9241 9248 9249 9274 9287
subst 9247 193 5 7664 9288
subst 9241 135 17 9246 9289
mp 939 9239 9290
intro 9291
mp 995 822 9292
intro 9293
gen 9294
mp 196 9238 9295
intro 9296
dne 9297
mp 942 822 9298
intro 9299
= 112 1
= 112 113
= 1 1373
refl 6867
law 9304
subst 9303 6867 17 7281 9305
subst 9302 0 1 8433 9306
subst 9301 25 5 822 9307
mp 37 822 9308
intro 9309
dne 9310
mp 942 822 9311
intro 9312
mp 192 9300 9313
intro 9314
dne 9315
mp 942 822 9316
intro 9317
gen 9318
mp 107 822 9319
intro 9320
dne 9321
intro 9322
intro 9323
gen 9324
gen 9325
mp 211 9237 9326
intro 9327
imp 186 89
= 8 168
imp 9330 89
all 9331
imp 9332 89
imp 9329 9333
all 9334
imp 206 9335
all 9336
imp 97 89
imp 9338 8770
all 9339
ind 206
mp 97 822 886
intro 9342
dne 9343
intro 9344
gen 9345
mp 9340 9341 9346
= 25 283
imp 9348 89
all 9349
imp 9350 89
spec 175 1 822
spec 174 17 9352
imp 8831 363
spec 9354 1 822
= 562 6
imp 9356 89
all 9357
imp 9358 89
imp 635 9359
spec 175 17 822
spec 9360 1 9361
mp 121 9362 822
subst 2217 193 5 7664 9363
mp 942 822 9364
intro 9365
mp 272 9355 9366
mp 264 9353 9367
subst 8827 193 5 7664 9368
mp 9351 822 9369
intro 9370
gen 9371
mp 196 9238 9372
intro 9373
dne 9374
mp 9333 822 9375
intro 9376
spec 97 6 822
subst 8753 0 1 8433 9378
mp 9333 822 9379
intro 9380
mp 192 9377 9381
intro 9382
dne 9383
intro 9384
gen 9385
intro 9386
gen 9387
mp 9337 9347 9388
mp 207 9328 9389
intro 9390
= 193 0
imp 9392 89
= 6 193
imp 9394 89
all 9395
imp 9396 89
imp 9393 9397
imp 198 9398
all 9399
= 0 0
imp 9401 89
= 0 193
imp 9403 89
all 9404
imp 9405 89
imp 9402 9406
ind 198
refl 0
law 9409
mp 9401 822 9410
intro 9411
dne 9412
intro 9413
mp 9407 9408 9414
= 193 193
spec 9395 1 822
refl 193
law 9418
mp 9416 9417 9419
intro 9420
intro 9421
intro 9422
gen 9423
mp 9400 9415 9424
mp 199 9391 9425
intro 9426
mp 186 9223 822
spec 110 1 822
spec 109 5 9429
subst 2611 5 1 822 2613
mp 3020 9430 9431
mp 204 9428 9432
mp 2198 2199 9433
intro 9434
intro 9435
gen 9436
gen 9437
mp 190 9427 9438
intro 9439
nz 1
law 9441
+ 5 193
= 9443 6865
+ 1 6
= 9445 6897
= 6 0
imp 9446 9447
+ 1 168
= 9449 13
= 168 5
imp 9450 9451
all 9452
spec 46 193 822
spec 9453 0 9454
spec 9448 5 9455
+ 17 6
= 9457 1
= 1 6867
refl 6865
law 9460
subst 9459 6865 5 6871 9461
subst 6843 5 6865 9462 822
+ 17 4430
= 9464 1
+ 17 216
= 9466 6853
spec 4518 51 4519
spec 9467 1 9468
subst 9465 5740 6840 6851 9469
= 9457 25
refl 9443
law 9472
subst 9471 193 216 6911 9473
subst 9458 5739 6840 9470 9474
subst 9458 6840 7 6886 9475
subst 9458 7 6865 9463 9476
mp 9444 9456 9477
mp 9392 9442 9478
mp 89 822 9479
intro 9480
gen 9481
mp 179 822 9482
intro 9483
dne 9484
intro 9485
gen 9486
mp 182 9440 9487
intro 9488
spec 9105 1 822
+ 283 5
= 9491 193
= 1 135
refl 25
law 9494
subst 9493 25 5 822 9495
subst 2611 5 25 9496 2613
= 9491 1
+ 51 42
s 25
= 1 1206
= 1206 1
+ 42 51
+ 5 112
+ 9504 51
= 9505 1
+ 1 6844
spec 5741 17 5743
+ 1 6862
+ 5 1354
= 9510 8
refl 9509
law 9512
subst 9511 6862 6844 7276 9513
+ 9504 1
= 9515 4516
spec 22 17 4214
spec 9516 51 9517
subst 9506 9509 9507 9514 9518
subst 9506 9507 9499 9508 9519
s 42
= 1 9505
+ 42 0
s 9523
+ 9504 0
s 9525
= 9526 193
add0 42
law 9528
refl 9524
law 9530
subst 9527 9523 42 9529 9531
addS 42 0
law 9533
subst 9506 9524 9521 9532 9534
refl 9503
law 9536
subst 9522 9503 9521 9535 9537
= 1206 193
spec 1937 1 1938
refl 9500
law 9541
subst 9539 25 42 9540 9542
subst 9502 9521 9503 9538 9543
subst 9502 9503 9499 9520 9544
subst 9501 9500 9499 9545 9542
+ 1363 5
= 9547 1
+ 51 135
= 9549 216
refl 6853
law 9551
subst 9550 25 42 9540 9552
= 9275 9256
spec 6295 17 6296
spec 9554 1 9555
subst 9548 6853 9499 9553 9556
= 9491 13
refl 169
law 9559
subst 9558 168 6844 7291 9560
subst 9498 6852 9499 9557 9561
subst 9498 9499 9500 9546 9562
subst 9492 25 5 9497 9563
mp 170 9490 9564
intro 9565
mp 9107 822 9566
intro 9567
gen 9568
mp 107 822 9569
intro 9570
dne 9571
intro 9572
gen 9573
gen 9574
mp 176 9489 9575
intro 9576
spec 130 1 822
+ 113 5
= 9579 18
= 4992 113
= 1444 112
imp 9581 9582
= 1583 8
= 1582 5
imp 9584 9585
all 9586
spec 40 113 822
spec 9587 17 9588
spec 9583 5 9589
+ 1444 17
= 9591 1
+ 1 9504
+ 133 5
= 1 9594
= 9594 1
+ 17 127
+ 9597 5
= 9598 1
+ 5 1936
spec 32 112 4534
+ 17 1444
= 9602 25
refl 4516
law 9604
subst 9603 113 1936 9259 9605
+ 9597 1
+ 17 128
= 9607 9608
spec 4171 112 4172
spec 9609 1 9610
subst 9599 4516 9600 9606 9611
subst 9599 9600 9593 9601 9612
= 9594 13
spec 1366 5 1367
refl 159
law 9616
subst 9614 135 9504 9615 9617
subst 9596 9515 9593 9613 9618
subst 9595 159 9593 9619 9617
+ 1936 5
+ 5 127
+ 9622 17
= 9623 1
+ 1 135
+ 5 133
= 9626 8
refl 9625
law 9628
subst 9627 135 9504 9615 9629
+ 9622 1
= 9631 4684
spec 22 112 4214
spec 9632 5 9633
subst 9624 9625 9593 9630 9634
= 9591 42
refl 9579
law 9637
subst 9636 113 1936 9259 9638
subst 9592 9621 9593 9635 9639
subst 9592 9593 159 9620 9640
subst 9592 159 18 822 9641
mp 9580 9590 9642
mp 114 9578 9643
intro 9644
mp 132 822 9645
intro 9646
gen 9647
mp 162 822 9648
intro 9649
dne 9650
intro 9651
gen 9652
gen 9653
gen 9654
mp 167 9577 9655
intro 9656
* 364 112
+ 9658 1
= 9659 146
imp 9660 89
all 9661
imp 9662 89
* 512 127
+ 9664 1
= 9665 9658
imp 9666 89
all 9667
imp 9668 89
+ 4900 4771
+ 9658 9670
= 9671 146
spec 9667 9670 822
+ 4925 64
+ 9664 9674
= 9675 5397
= 1 1442
refl 475
law 9678
subst 9677 475 127 822 9679
subst 2967 127 475 9680 2969
* 1442 5
+ 4925 9682
+ 9664 9683
* 1442 1
= 9684 9685
= 1 1444
refl 113
law 9688
subst 9687 113 17 822 9689
subst 4082 17 113 9690 4089
= 9684 1
+ 4900 5040
+ 4095 9693
+ 64 9694
* 475 113
* 1442 1444
= 1 9697
= 9697 1
+ 5 364
* 9700 1936
+ 17 512
* 9702 9622
= 9703 1
+ 64 4900
+ 4095 5040
+ 9705 9706
+ 4924 4925
* 127 512
+ 4114 9709
+ 9708 9710
= 9711 1
+ 4900 9706
+ 64 9713
+ 4925 9710
+ 4924 9715
= 9716 4943
+ 4925 4141
+ 4114 6280
= 9718 9719
spec 7335 4095 7336
spec 9720 5040 9721
refl 9714
law 9723
subst 9717 9713 9694 9722 9724
+ 9708 1
+ 4924 6280
= 9726 9727
spec 5060 4900 5061
spec 9728 9706 9729
subst 9712 9714 9695 9725 9730
* 5 1936
* 364 1936
+ 9732 9733
* 17 9622
* 512 9622
+ 9735 9736
= 9737 1
+ 9705 9733
+ 9708 9736
= 9740 9726
= 9736 1
+ 4427 9658
+ 4744 9664
= 9744 1
+ 4095 9658
+ 4114 9664
= 9747 4141
spec 4751 112 4752
refl 9746
law 9750
subst 9748 9658 5040 9749 9751
+ 1 9664
= 9744 9753
refl 9743
law 9755
subst 9754 4427 4095 4753 9756
subst 9745 9746 9706 9752 9757
* 512 8
+ 4744 4750
= 9759 9760
* 519 8
* 519 5
+ 9763 7479
= 9762 9764
all 9765
spec 74 364 822
spec 9766 1 9767
spec 9761 112 9768
subst 9742 9743 9706 9758 9769
refl 9739
law 9771
subst 9741 9733 9706 9770 9772
+ 1 9736
= 9737 9774
= 9735 1
+ 59 4900
+ 69 4925
= 9778 7155
refl 9777
law 9780
subst 9779 59 64 6340 9781
spec 4282 1 4283
spec 72 112 9783
subst 9776 9777 9705 9782 9784
refl 9734
law 9786
subst 9775 9732 9705 9785 9787
subst 9738 9739 9707 9773 9788
* 9702 1
+ 70 4750
= 9790 9791
* 135 1
+ 238 59
= 9793 9794
all 9795
spec 80 5 822
spec 9796 364 9797
spec 9792 1936 9798
subst 9704 9734 9707 9789 9799
subst 9704 9707 9695 9731 9800
* 9700 113
* 9702 1444
= 9803 9790
refl 9802
law 9805
subst 9804 113 1936 9259 9806
* 1 1444
= 9697 9808
spec 4374 5 4375
refl 9696
law 9811
subst 9809 475 9700 9810 9812
subst 9699 9802 9701 9807 9813
subst 9699 9701 9695 9801 9814
subst 9698 9696 9695 9815 9812
+ 4095 4900
+ 64 9817
+ 5040 9818
+ 4114 4925
+ 4924 9820
+ 9709 9821
= 9822 1
+ 5040 9817
+ 64 9824
+ 9709 9820
+ 4924 9826
= 9827 4943
= 9826 1
+ 5040 4900
+ 4095 9830
+ 9709 4925
+ 4114 9832
= 9833 4141
+ 9709 1
+ 1 9709
= 9835 9836
spec 15 5040 822
spec 9837 4900 9838
refl 9831
law 9840
subst 9834 9830 9693 9839 9841
+ 9709 4141
+ 4114 9835
= 9843 9844
* 364 519
+ 9846 8
+ 9846 1
+ 5 9848
= 9847 9849
all 9850
spec 34 5040 822
spec 9851 4095 9852
spec 9845 4900 9853
subst 9829 9831 9694 9842 9854
refl 9825
law 9856
subst 9828 9824 9694 9855 9857
+ 9709 4943
+ 4924 9835
= 9859 9860
spec 9851 64 9852
spec 9861 9817 9862
subst 9823 9825 9695 9858 9863
* 475 1
+ 4900 9865
+ 5040 9866
+ 9709 9683
= 9868 9835
= 9683 1
+ 64 4095
+ 4900 9871
+ 4924 4114
+ 4925 9873
= 9874 1
+ 4900 4095
+ 64 9876
+ 4925 4114
+ 4924 9878
= 9879 4943
spec 7156 4095 7157
refl 9877
law 9882
subst 9880 9876 9817 9881 9883
+ 4925 4943
= 9885 9727
spec 7335 64 7336
spec 9886 4095 9887
subst 9875 9877 9818 9884 9888
= 9683 6280
= 9682 1
* 9700 1
* 9702 5
= 9893 1
+ 59 4427
+ 69 4744
= 9896 1
+ 64 4427
+ 4924 4744
= 9899 4943
refl 9898
law 9901
subst 9900 4427 4095 4753 9902
= 9896 4757
refl 9895
law 9905
subst 9904 59 64 6340 9906
subst 9897 9898 9871 9903 9907
spec 9792 1 9798
subst 9894 9895 9871 9908 9909
= 9682 64
refl 9865
law 9912
subst 9911 475 9700 9810 9913
subst 9891 9892 9871 9910 9914
refl 9866
law 9916
subst 9890 9865 9871 9915 9917
subst 9870 9872 9818 9889 9918
refl 9867
law 9920
subst 9869 9866 9818 9919 9921
+ 1 9683
= 9684 9923
+ 9658 9866
refl 9925
law 9926
subst 9924 9658 5040 9749 9927
subst 9692 9867 9819 9922 9928
subst 9692 9819 9695 9864 9929
subst 9692 9695 9696 9816 9930
subst 9686 113 17 9691 9931
subst 9676 475 127 9681 9932
mp 9672 9673 9933
intro 9934
mp 9669 822 9935
intro 9936
gen 9937
mp 116 822 9938
intro 9939
dne 9940
mp 9663 822 9941
intro 9942
gen 9943
mp 131 822 9944
intro 9945
dne 9946
intro 9947
intro 9948
gen 9949
gen 9950
gen 9951
gen 9952
mp 158 9657 9953
intro 9954
+ 364 112
+ 9956 1
= 9957 133
imp 9958 89
all 9959
imp 9960 89
+ 512 127
+ 9962 1
= 9963 9956
imp 9964 89
all 9965
imp 9966 89
+ 9956 8
= 9968 133
spec 9965 8 822
+ 9962 18
= 9971 1936
= 9971 1443
= 9971 1
+ 112 364
+ 5 9975
+ 1 9976
+ 475 113
+ 1442 1444
= 1 9979
= 9979 1
+ 9700 1936
+ 9702 9622
= 9983 1
+ 1 9975
+ 5 9985
spec 32 9975 4534
+ 364 1936
+ 5 9988
+ 512 9622
+ 17 9990
= 9991 25
= 9990 1
+ 1 9956
+ 5 9962
= 9995 8
spec 4374 112 4375
refl 9994
law 9998
subst 9996 9956 9975 9997 9999
+ 512 8
+ 5 1437
= 10001 10002
+ 519 8
+ 5 1452
= 10004 10005
all 10006
spec 34 364 822
spec 10007 1 10008
spec 10003 112 10009
subst 9993 9994 9985 10000 10010
refl 9989
law 10012
subst 9992 9988 9985 10011 10013
+ 9702 1
+ 17 1437
= 10015 10016
spec 4171 364 4172
spec 10017 1936 10018
subst 9984 9989 9986 10014 10019
subst 9984 9986 9977 9987 10020
+ 9700 113
+ 9702 1444
= 10023 10015
refl 10022
law 10025
subst 10024 113 1936 9259 10026
+ 1 1444
= 9979 10028
refl 9978
law 10030
subst 10029 475 9700 9810 10031
subst 9981 10022 9982 10027 10032
subst 9981 9982 9977 10021 10033
subst 9980 9978 9977 10034 10031
+ 9975 13
+ 127 512
+ 10037 4223
= 10038 1
+ 1 9700
+ 112 10040
+ 5 9702
+ 127 10042
= 10043 1
+ 112 9700
+ 1 10045
+ 127 9702
+ 5 10047
= 10048 8
+ 127 25
= 10050 9608
spec 4675 5 4676
spec 10051 364 10052
refl 10046
law 10054
subst 10049 10045 9976 10053 10055
spec 4685 9700 4686
subst 10044 10046 9977 10056 10057
+ 364 13
+ 112 10059
+ 512 4223
+ 127 10061
= 10062 128
= 10061 1
+ 1 475
+ 5 1442
= 10066 8
refl 10065
law 10068
subst 10067 475 9700 9810 10069
spec 10003 5 10009
subst 10064 10065 10040 10070 10071
refl 10060
law 10073
subst 10063 10059 10040 10072 10074
+ 10037 1
+ 127 1437
= 10076 10077
+ 475 1
= 10079 4672
all 10080
spec 23 112 822
spec 10081 364 10082
spec 10078 13 10083
subst 10039 10060 10041 10075 10084
subst 10039 10041 9977 10058 10085
+ 9975 8
+ 10037 18
= 10088 10076
refl 10087
law 10090
subst 10089 8 13 4476 10091
+ 1 18
= 9971 10093
refl 9968
law 10095
subst 10094 9956 9975 9997 10096
subst 9974 10087 10036 10092 10097
subst 9974 10036 9977 10086 10098
subst 9974 9977 9978 10035 10099
subst 9973 113 17 9691 10100
subst 9972 475 127 9681 10101
mp 9969 9970 10102
intro 10103
mp 9967 822 10104
intro 10105
gen 10106
mp 116 822 10107
intro 10108
dne 10109
mp 9961 822 10110
intro 10111
gen 10112
mp 131 822 10113
intro 10114
dne 10115
intro 10116
intro 10117
gen 10118
gen 10119
gen 10120
gen 10121
mp 145 9955 10122
intro 10123
= 4683 17
spec 1428 8 822
+ 364 18
= 10127 1
= 10127 13
= 1 1582
subst 10130 1444 112 822 1736
refl 112
law 10132
subst 6078 112 1444 10131 10133
+ 1 9622
+ 1582 5
= 1 10136
= 10136 1
+ 1933 5
= 10139 1
+ 5 1365
spec 32 127 4534
+ 17 475
= 10143 25
spec 4443 1 4444
refl 4684
law 10146
subst 10144 128 1365 10145 10147
+ 1933 1
+ 17 1426
= 10149 10150
spec 4171 127 4172
spec 10151 1 10152
subst 10140 4684 10141 10148 10153
subst 10140 10141 10135 10142 10154
= 10136 13
spec 4443 5 4444
refl 4992
law 10158
subst 10156 1444 9622 10157 10159
subst 10138 9631 10135 10155 10160
subst 10137 4992 10135 10161 10159
+ 127 13
+ 364 4223
= 10164 1
+ 5 1582
= 10166 8
refl 10028
law 10168
subst 10167 1444 9622 10157 10169
all 10003
spec 34 127 822
spec 10171 1 10172
spec 4674 5 10173
subst 10165 10028 10135 10170 10174
= 10127 1426
refl 4683
law 10177
subst 10176 8 13 4476 10178
subst 10128 10163 10135 10175 10179
subst 10128 10135 4992 10162 10180
subst 10129 1444 112 10134 10181
subst 10128 113 17 9691 10182
mp 10125 10126 10183
intro 10184
mp 1430 822 10185
intro 10186
gen 10187
mp 116 822 10188
intro 10189
dne 10190
mp 1425 822 10191
intro 10192
gen 10193
mp 116 822 10194
intro 10195
dne 10196
intro 10197
intro 10198
gen 10199
gen 10200
gen 10201
mp 126 10124 10202
intro 10203
= 6865 1
spec 106 0 822
= 6867 1
subst 10207 5 1 822 6871
mp 10205 10206 10208
intro 10209
intro 10210
gen 10211
gen 10212
mp 111 10204 10213
intro 10214
= 6892 193
spec 100 51 822
= 1 6
subst 10218 193 216 6911 9419
subst 6896 216 193 10219 6894
mp 10216 10217 10220
intro 10221
gen 10222
mp 103 10215 10223
intro 10224
spec 95 1 822
spec 3 1 822
mp 3 10226 10227
intro 10228
gen 10229
mp 98 10225 10230
intro 10231
= 6897 1
spec 90 0 822
mp 10233 10234 6901
intro 10235
gen 10236
mp 93 10232 10237
intro 10238
* 69 193
* 5 193
* 17 10241
= 10240 10242
imp 84 10243
all 10244
* 59 0
* 1 0
* 5 10247
= 10246 10248
ind 84
* 69 0
= 10251 1
* 5 0
* 17 0
= 10254 70
= 1 10253
mul0 1
law 10257
refl 10247
law 10259
subst 10256 10247 0 10258 10260
refl 10253
law 10262
subst 10255 0 10247 10261 10263
= 1 10254
mul0 5
law 10266
subst 10265 10253 0 10267 10263
subst 8427 10253 10248 10264 10268
mul0 59
law 10270
subst 10252 0 10248 10269 10271
mp 10249 10250 10272
* 348 6
= 10274 1
+ 82 69
* 348 5
+ 10277 348
= 10278 1
+ 83 69
+ 7586 348
= 10281 1
+ 59 5
* 17 10283
+ 69 17
* 112 10285
= 10286 238
* 17 6
= 1 10288
mulS 5 1
law 10290
refl 10241
law 10292
subst 10289 10241 10283 10291 10293
refl 10284
law 10295
subst 10287 10283 10241 10294 10296
= 1 10286
+ 69 1
* 112 10299
+ 7586 238
= 10300 10301
spec 5127 59 5128
spec 10302 5 10303
subst 10298 10284 10280 10304 10296
subst 10282 10284 10242 10297 10305
= 10278 6645
refl 10276
law 10308
subst 10307 82 83 822 10309
subst 10279 10280 10242 10306 10310
mulS 69 1
law 10312
subst 10275 10276 10242 10311 10313
intro 10314
gen 10315
mp 10245 10273 10316
gen 10317
gen 10318
mp 87 10239 10319
intro 10320
* 1029 5
= 10322 1
* 1 18
* 5 1029
= 10325 1
+ 6248 64
+ 4900 4924
= 10328 1
+ 70 64
+ 148 4924
+ 148 1
= 10331 10332
spec 66 1 822
spec 65 5 10334
refl 10330
law 10336
subst 10333 64 59 10335 10337
+ 1 4924
= 10328 10339
spec 65 17 10334
refl 10327
law 10342
subst 10340 6248 70 10341 10343
subst 10329 10330 77 10338 10344
* 5 113
+ 4900 59
= 10346 10347
spec 73 17 4319
spec 10348 5 10349
subst 10326 10327 77 10345 10350
* 1029 1
* 1 1029
= 10352 10353
spec 66 18 822
spec 10354 1 10355
subst 10323 10324 77 10351 10356
gen 10357
gen 10358
gen 10359
mp 81 10321 10360
intro 10361
* 17 9443
* 17 193
+ 69 10364
= 10363 10365
imp 72 10366
all 10367
* 5 6897
+ 59 10253
= 10369 10370
ind 72
* 17 6865
= 10373 1
= 69 1
+ 59 0
+ 69 0
= 10377 10299
refl 10376
law 10379
subst 10378 0 10253 10268 10380
= 1 10377
add0 59
law 10383
subst 10382 10376 59 10384 10380
subst 10375 10376 10370 10381 10385
= 10373 70
refl 10369
law 10388
subst 10387 6897 1 6901 10389
subst 10374 59 10370 10386 10390
mp 10371 10372 10391
* 112 9457
= 10393 1
* 17 9
* 112 780
= 10396 1
+ 68 17
* 112 18
+ 10399 112
= 10400 1
+ 71 17
+ 348 148
+ 10403 112
= 10404 1
+ 70 17
+ 69 10406
+ 148 112
+ 348 10408
+ 348 1
= 10409 10410
* 112 6
= 1 10412
mulS 17 1
law 10414
refl 10364
law 10416
subst 10413 10364 10406 10415 10417
refl 10407
law 10419
subst 10411 10406 10364 10418 10420
+ 10403 1
+ 348 10332
= 10422 10423
+ 4895 5
+ 10425 1
+ 4895 8
= 10426 10427
all 10428
spec 23 69 822
spec 10429 70 10430
spec 10424 17 10431
subst 10405 10407 10365 10421 10432
= 10400 1936
refl 10398
law 10435
subst 10434 68 71 822 10436
subst 10401 10402 10365 10433 10437
mulS 17 8
law 10439
subst 10397 10398 10365 10438 10440
= 10393 238
addS 5 1
law 10443
refl 10363
law 10445
subst 10442 9443 9 10444 10446
subst 10394 10395 10365 10441 10447
intro 10448
gen 10449
mp 10368 10392 10450
gen 10451
gen 10452
mp 75 10362 10453
intro 10454
= 10241 8453
imp 65 10456
all 10457
= 10247 48
ind 65
= 10253 1
* 0 5
= 1 10462
spec 49 1 822
refl 48
law 10465
subst 10463 48 0 10464 10466
subst 10461 0 48 10467 10258
mp 10459 10460 10468
= 10288 1
= 10285 1
+ 64 5
* 6 17
= 1 10473
spec 62 1 822
spec 61 5 10475
refl 8453
law 10477
subst 10474 8453 10472 10476 10478
= 10285 42
refl 10283
law 10481
subst 10480 59 64 822 10482
subst 10471 10472 8453 10479 10483
subst 10470 10283 8453 10484 10291
intro 10485
gen 10486
mp 10458 10469 10487
gen 10488
mp 67 10455 10489
intro 10490
* 6 193
+ 10241 193
= 10492 10493
imp 61 10494
all 10495
+ 10247 0
= 8577 10497
ind 61
= 8581 1
+ 10253 0
= 1 10501
add0 10247
law 10503
refl 10497
law 10505
subst 10502 10497 10247 10504 10506
subst 8427 10247 10497 10507 10261
subst 10500 0 10497 10508 8585
mp 10498 10499 10509
* 168 6
= 10511 1
+ 7120 168
= 10513 1
+ 60 6
+ 69 5
+ 10516 168
= 10517 1
+ 60 5
s 10519
+ 10516 17
s 10521
= 10522 1
+ 10283 1
s 10524
+ 10285 5
s 10526
= 10527 1
+ 10283 193
+ 10285 6
= 10530 9445
refl 10529
law 10532
subst 10531 10283 10241 10294 10533
= 1 10530
addS 10283 1
law 10536
subst 10535 10529 10525 10537 10533
subst 10528 10529 10493 10534 10538
= 10522 193
+ 10516 1
+ 10299 5
= 10541 10542
+ 445 1
+ 10410 5
= 10544 10545
all 10546
spec 29 59 822
spec 10547 1 10548
spec 10543 5 10549
refl 10520
law 10551
subst 10540 10519 10524 10550 10552
subst 10523 10525 10493 10539 10553
addS 60 5
law 10555
subst 10518 10520 10493 10554 10556
= 10513 9449
subst 10558 58 60 822 8707
subst 10514 10515 10493 10557 10559
mulS 6 1
law 10561
subst 10512 8705 10493 10560 10562
intro 10563
gen 10564
mp 10496 10510 10565
gen 10566
mp 63 10491 10567
intro 10568
* 51 193
= 10570 193
imp 56 10571
all 10572
* 51 0
= 10574 0
ind 56
mul0 51
law 10577
mp 10575 10576 10578
* 51 6
= 10580 1
+ 55 51
+ 4733 51
= 10583 1
+ 55 0
s 10585
+ 4733 0
s 10587
= 10588 1
s 55
s 4733
= 10591 193
refl 10590
law 10593
subst 10592 55 1 822 10594
= 10588 193
add0 55
law 10597
refl 10586
law 10599
subst 10596 10585 55 10598 10600
subst 10589 10590 193 10595 10601
addS 55 0
law 10603
subst 10584 10586 193 10602 10604
mulS 51 1
law 10606
subst 10581 10582 193 10605 10607
intro 10608
gen 10609
mp 10573 10579 10610
mp 57 10569 10611
intro 10612
= 4265 1
+ 10247 1
+ 10253 5
= 10616 1
= 10616 13
refl 10615
law 10619
subst 10618 10247 0 10258 10620
subst 10617 2 1 10227 10621
mulS 1 0
law 10623
subst 10614 10615 1 10622 10624
gen 10625
mp 54 10613 10626
intro 10627
* 0 193
= 10629 0
imp 49 10630
all 10631
* 0 0
= 10633 0
ind 49
mul0 0
law 10636
mp 10634 10635 10637
* 0 6
= 10639 1
+ 48 0
+ 10462 0
= 10642 1
add0 48
law 10644
subst 10643 48 0 822 10645
mulS 0 1
law 10647
subst 10640 10641 0 10646 10648
intro 10649
gen 10650
mp 10632 10638 10651
mp 50 10628 10652
intro 10653
= 113 25
imp 10655 2998
= 128 8
= 127 5
imp 10657 10658
all 10659
spec 40 17 822
spec 10660 5 10661
spec 10656 1 10662
= 135 1
= 9504 1
spec 14 5 6893
subst 10665 13 8 10666 822
subst 10664 42 8 10667 9540
mp 36 10663 10668
intro 10669
gen 10670
gen 10671
gen 10672
mp 47 10654 10673
intro 10674
+ 17 193
= 10676 9443
imp 10677 37
imp 38 10678
all 10679
= 6865 6897
imp 10681 104
ind 38
subst 10207 6897 1 6901 822
subst 2577 6865 1 10684 9462
intro 10685
mp 10682 10683 10686
= 9500 9
inj 25 8
law 10689
+ 112 6
= 10691 1
subst 10692 9443 9 10444 822
= 1 10691
addS 17 1
law 10695
refl 10676
law 10697
subst 10694 10676 9500 10696 10698
subst 9502 10676 9 10693 10699
mp 10688 10690 10700
mp 36 822 10701
intro 10702
intro 10703
gen 10704
mp 10680 10687 10705
gen 10706
gen 10707
mp 41 10675 10708
intro 10709
+ 112 18
= 10711 1
+ 1029 5
= 10713 1
+ 4223 1
+ 17 112
+ 10716 1
= 10717 4970
spec 4171 17 4172
spec 10718 1 10719
= 10713 13
spec 1937 5 1938
refl 19
law 10723
subst 10721 18 4223 10722 10724
subst 10714 10715 31 10720 10725
= 1 10713
= 1399 4969
spec 4994 5 4995
spec 10728 1 10729
subst 10727 19 20 10730 10724
subst 10712 19 31 10726 10731
gen 10732
gen 10733
gen 10734
mp 35 10710 10735
intro 10736
+ 17 13
+ 135 17
= 1 10739
spec 4994 1 4995
spec 4170 5 10741
refl 26
law 10743
subst 10740 26 10738 10742 10744
= 10711 113
refl 20
law 10747
subst 10746 8 13 4476 10748
subst 10712 10738 26 10745 10749
subst 10714 20 26 10750 10730
gen 10751
gen 10752
gen 10753
mp 30 10737 10754
intro 10755
+ 18 193
+ 17 9443
= 10757 10758
imp 21 10759
all 10760
+ 8 0
+ 5 6897
= 10762 10763
ind 21
+ 18 0
= 10766 1
= 18 25
= 1 6865
refl 6897
law 10770
subst 10769 6897 1 6901 10771
subst 10768 1 6897 10772 1543
add0 8
law 10774
subst 10767 8 10763 10773 10775
mp 10764 10765 10776
+ 1029 6
= 10778 1
s 19
s 10713
= 10781 1
s 20
s 10711
= 10784 1
+ 17 9
+ 112 780
= 10787 113
= 1 9457
subst 10789 9443 9 10444 9473
refl 10786
law 10791
subst 10788 9 9443 10790 10792
= 1 10787
addS 17 8
law 10795
subst 10794 10786 10783 10796 10792
subst 10785 10786 10758 10793 10797
= 10781 193
refl 10780
law 10800
subst 10799 19 20 822 10801
subst 10782 10783 10758 10798 10802
addS 18 1
law 10804
subst 10779 10780 10758 10803 10805
intro 10806
gen 10807
mp 10761 10777 10808
gen 10809
gen 10810
mp 24 10756 10811
intro 10812
= 9443 6835
imp 14 10814
all 10815
= 6897 2
ind 14
+ 0 5
= 1 10819
refl 2
law 10821
subst 10820 2 1 10227 10822
subst 10205 1 2 10823 6901
mp 10817 10818 10824
= 780 1
s 13
= 1 6838
spec 11 1 822
spec 10 5 10829
subst 10828 6835 10827 10830 6913
= 780 193
refl 9
law 10833
subst 10832 8 13 822 10834
subst 10826 10827 6835 10831 10835
subst 9458 9 6835 10836 10444
intro 10837
gen 10838
mp 10816 10825 10839
gen 10840
mp 16 10813 10841
intro 10842
+ 6 193
s 9443
= 10844 10845
imp 10 10846
all 10847
+ 193 0
= 10849 6898
ind 10
+ 6 0
= 10852 1
subst 9394 1 6897 10772 9419
add0 193
law 10855
subst 10853 193 6898 10854 10856
mp 10850 10851 10857
+ 168 6
= 10859 1
s 7
s 6841
= 10862 1
s 9
s 780
= 10865 193
refl 10864
law 10867
subst 10866 9 9443 10790 10868
= 10862 193
refl 10861
law 10871
subst 10870 7 9 822 10872
subst 10863 10864 10845 10869 10873
addS 6 1
law 10875
subst 10860 10861 10845 10874 10876
intro 10877
gen 10878
mp 10848 10858 10879
gen 10880
mp 12 10843 10881
intro 10882
+ 0 193
= 10884 193
imp 3 10885
all 10886
+ 0 0
= 10888 0
ind 3
add0 0
law 10891
mp 10889 10890 10892
+ 0 6
= 10894 1
s 2
s 10819
= 10897 193
refl 10896
law 10899
subst 10898 2 1 822 10900
addS 0 1
law 10902
subst 10895 10896 193 10901 10903
intro 10904
gen 10905
mp 10887 10893 10906
mp 4 10883 10907"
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
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + (n7 + n8))) → False)) → False) → False)) → False))))))) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n6) * n3))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n7) → False)) → False))))) → ((∀ n6 : Nat, (((n4 + n6) = n5) → False)) → False))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + (n7 + n8))))))))))) → ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n6) * n3))) + n7)))) → (∃ n8 : Nat, (((Nat.succ 0) + n8) = n7)))))) → (∃ n6 : Nat, ((n4 + n6) = n5))))))))))))) :=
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
