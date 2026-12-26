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
= 20 43
imp 44 5
all 45
imp 46 5
= 1 42
imp 47 48
all 49
+ 43 1
= 51 19
imp 52 5
all 53
imp 54 5
all 55
= 51 0
imp 57 5
all 58
imp 59 5
imp 24 60
all 61
all 62
s 9
= 64 0
v n3
= 20 66
imp 67 5
all 68
imp 69 5
imp 65 70
all 71
all 72
all 73
+ 66 0
= 20 75
imp 76 5
all 77
imp 78 5
imp 70 79
all 80
all 81
all 82
+ 66 3
s 84
+ 85 1
= 86 75
imp 87 5
all 88
imp 89 5
imp 24 90
all 91
all 92
all 93
imp 94 5
imp 83 95
imp 96 5
imp 97 5
imp 74 98
imp 99 5
imp 100 5
imp 63 101
imp 102 5
imp 103 5
imp 56 104
imp 105 5
imp 106 5
imp 50 107
imp 108 5
imp 109 5
imp 41 110
imp 111 5
imp 112 5
imp 38 113
imp 114 5
imp 115 5
imp 28 116
imp 117 5
imp 118 5
imp 18 119
imp 120 5"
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
= 5 1
= 25 5
imp 55 44
all 56
imp 57 44
imp 54 58
all 59
all 60
v n3
+ 62 1
= 63 17
imp 64 44
all 65
imp 66 44
= 63 5
imp 68 44
all 69
imp 70 44
imp 58 71
imp 67 72
all 73
all 74
all 75
v n4
+ 77 1
= 78 62
imp 79 44
all 80
imp 81 44
+ 77 17
+ 83 1
+ 62 5
= 84 85
imp 86 44
all 87
imp 88 44
imp 58 89
imp 82 90
all 91
all 92
all 93
all 94
+ 85 1
= 96 18
imp 97 44
all 98
imp 99 44
imp 100 67
all 101
all 102
all 103
s 17
+ 105 1
= 106 6
imp 107 44
all 108
imp 109 44
imp 58 110
all 111
all 112
= 7 5
imp 114 44
all 115
imp 116 44
imp 117 44
all 118
= 1 0
imp 120 44
s 1
= 5 122
imp 123 44
all 124
imp 125 44
imp 121 126
all 127
imp 58 44
= 8 17
imp 130 44
all 131
imp 132 44
imp 129 133
all 134
all 135
imp 54 44
= 106 5
imp 138 44
all 139
imp 140 44
imp 137 141
imp 58 142
all 143
all 144
imp 133 54
imp 58 146
all 147
all 148
= 7 17
imp 150 44
all 151
imp 152 44
imp 129 153
all 154
all 155
imp 141 44
imp 157 133
all 158
all 159
imp 153 44
imp 161 58
all 162
all 163
s 6
+ 165 1
= 166 105
imp 167 44
all 168
imp 169 44
imp 153 170
all 171
all 172
imp 110 58
all 174
all 175
imp 170 153
all 177
all 178
s 0
= 7 180
imp 181 44
all 182
imp 183 44
imp 184 120
all 185
+ 180 1
= 187 6
imp 188 44
all 189
imp 190 44
all 191
= 187 17
imp 193 44
all 194
imp 195 44
imp 153 196
all 197
all 198
= 9 17
= 7 62
imp 201 44
all 202
imp 203 44
imp 200 204
all 205
all 206
all 207
+ 62 17
= 7 209
imp 210 44
all 211
imp 212 44
imp 204 213
all 214
all 215
all 216
s 85
+ 218 1
= 219 209
imp 220 44
all 221
imp 222 44
imp 153 223
all 224
all 225
all 226
imp 227 44
imp 217 228
imp 229 44
imp 230 44
imp 208 231
imp 232 44
imp 233 44
imp 199 234
imp 235 44
imp 236 44
imp 192 237
imp 238 44
imp 239 44
imp 186 240
imp 241 44
imp 242 44
imp 179 243
imp 244 44
imp 245 44
imp 173 246
imp 247 44
imp 248 44
imp 164 249
imp 250 44
hyp
mp 149 252 252
mp 164 252 252
mp 173 252 252
mp 179 252 252
mp 186 252 252
mp 192 252 252
mp 199 252 252
mp 208 252 252
mp 217 252 252
mp 227 261 252
intro 262
mp 230 260 263
intro 264
mp 233 259 265
intro 266
mp 236 258 267
intro 268
mp 239 257 269
intro 270
mp 242 256 271
intro 272
mp 245 255 273
intro 274
mp 248 254 275
intro 276
mp 251 253 277
intro 278
intro 279
+ 62 6
+ 281 1
= 282 209
imp 283 44
all 284
imp 285 44
= 219 281
imp 287 44
all 288
imp 289 44
s 83
+ 291 1
+ 77 105
= 292 293
imp 294 44
all 295
imp 296 44
+ 293 1
= 298 5
imp 299 44
all 300
imp 301 44
= 292 5
imp 303 44
all 304
imp 305 44
imp 302 306
imp 297 307
v n5
+ 309 62
s 310
+ 311 1
= 312 17
imp 313 44
all 314
imp 315 44
= 312 5
imp 317 44
all 318
imp 319 44
imp 58 320
imp 316 321
all 322
+ 17 122
s 25
spec 75 325 252
spec 323 324 326
spec 308 18 327
= 325 324
= 218 1
imp 330 306
spec 60 325 252
spec 331 324 332
+ 180 37
= 1 281
= 281 1
+ 17 187
+ 180 5
+ 62 338
= 339 1
+ 180 25
+ 180 85
= 342 187
+ 1 62
= 63 344
spec 15 17 252
spec 345 1 346
refl 341
law 348
subst 343 25 37 347 349
+ 62 187
+ 180 63
= 351 352
+ 77 8
+ 5 78
= 354 355
all 356
spec 29 17 252
spec 357 180 358
spec 353 1 359
subst 340 341 334 350 360
= 281 63
= 6 1
+ 1 180
spec 15 1 252
spec 14 180 365
+ 5 180
= 1 367
= 367 1
+ 1 0
s 370
+ 5 0
s 372
= 373 122
add0 1
law 375
refl 371
law 377
subst 374 370 1 376 378
addS 1 0
law 380
subst 369 371 122 379 381
refl 364
law 383
subst 368 364 122 382 384
subst 363 364 187 366 385
refl 324
law 387
subst 362 122 187 386 388
subst 336 337 334 361 389
subst 335 324 334 390 388
+ 37 180
+ 5 62
+ 393 180
= 394 1
+ 180 17
+ 1 396
+ 5 187
+ 180 8
= 398 399
spec 29 1 252
spec 28 180 401
spec 400 17 402
+ 17 180
+ 1 404
+ 62 180
+ 5 406
= 407 8
spec 345 180 346
refl 405
law 410
subst 408 404 396 409 411
+ 393 1
+ 5 63
= 413 414
spec 23 1 252
spec 22 17 416
spec 415 180 417
subst 395 405 397 412 418
subst 395 397 334 403 419
s 37
= 1 394
+ 37 0
s 423
+ 393 0
s 425
= 426 122
add0 37
law 428
refl 424
law 430
subst 427 423 37 429 431
addS 37 0
law 433
subst 395 424 421 432 434
refl 392
law 436
subst 422 392 421 435 437
= 218 122
refl 325
law 440
subst 439 25 37 347 441
subst 330 421 392 438 442
subst 330 392 334 420 443
subst 330 334 324 391 444
mp 329 333 445
mp 290 328 446
+ 209 1
= 448 209
imp 449 44
all 450
imp 451 44
+ 77 62
= 298 453
imp 454 44
all 455
imp 456 44
+ 453 1
= 458 5
imp 459 44
all 460
imp 461 44
imp 462 302
imp 457 463
s 62
+ 309 465
+ 466 1
= 467 17
imp 468 44
all 469
imp 470 44
= 467 5
imp 472 44
all 473
imp 474 44
imp 58 475
imp 471 476
all 477
spec 75 324 252
spec 478 18 479
spec 464 18 480
= 63 62
imp 482 44
all 483
imp 484 44
= 78 77
imp 486 44
all 487
imp 488 44
+ 77 5
= 298 490
imp 491 44
all 492
imp 493 44
imp 141 494
imp 489 495
+ 309 1
= 497 309
imp 498 44
all 499
imp 500 44
+ 309 17
+ 502 1
+ 309 5
= 503 504
imp 505 44
all 506
imp 507 44
imp 58 508
imp 501 509
all 510
v n6
+ 512 1
= 513 62
imp 514 44
all 515
imp 516 44
+ 512 17
+ 518 1
= 519 85
imp 520 44
all 521
imp 522 44
imp 58 523
imp 517 524
all 525
all 526
spec 94 17 252
spec 527 17 528
spec 511 122 529
spec 496 5 530
spec 47 17 252
mp 485 531 532
mp 153 533 252
mp 286 481 534
= 18 18
= 209 1
imp 537 462
spec 60 18 252
spec 538 18 539
refl 18
law 541
mp 536 540 542
mp 452 535 543
mp 286 447 544
intro 545
gen 546
gen 547
gen 548
mp 227 280 549
intro 550
= 63 209
imp 552 44
all 553
imp 554 44
= 106 77
imp 556 44
all 557
imp 558 44
= 78 5
imp 560 44
all 561
imp 562 44
imp 563 141
imp 559 564
+ 465 1
= 566 17
imp 567 44
all 568
imp 569 44
= 566 5
imp 571 44
all 572
imp 573 44
imp 58 574
imp 570 575
all 576
spec 75 122 252
spec 577 17 578
spec 565 18 579
mp 204 580 252
spec 553 5 252
mp 536 582 542
intro 583
mp 555 581 584
intro 585
gen 586
gen 587
gen 588
mp 217 551 589
intro 590
+ 122 5
= 592 17
spec 202 5 252
+ 6 17
= 595 1
+ 180 13
s 18
= 1 598
= 598 1
+ 13 180
+ 5 17
+ 602 180
= 603 1
+ 1 338
spec 400 5 402
+ 1 367
+ 5 404
= 608 8
= 25 37
spec 15 5 252
spec 610 180 611
refl 607
law 613
subst 609 367 338 612 614
+ 602 1
= 616 26
spec 22 5 416
spec 617 180 618
subst 604 607 605 615 619
subst 604 605 597 606 620
s 13
= 1 603
+ 13 0
s 624
+ 602 0
s 626
= 627 122
add0 13
law 629
refl 625
law 631
subst 628 624 13 630 632
addS 13 0
law 634
subst 604 625 622 633 635
refl 601
law 637
subst 623 601 622 636 638
= 598 122
spec 610 1 611
refl 9
law 642
subst 640 8 13 641 643
subst 600 622 601 639 644
subst 600 601 597 621 645
subst 599 9 597 646 643
+ 187 5
+ 338 1
= 649 399
all 650
spec 23 180 252
spec 651 1 652
spec 650 5 653
= 595 37
refl 592
law 656
subst 655 122 187 386 657
subst 596 648 597 654 658
subst 596 597 9 647 659
subst 596 9 17 252 660
mp 593 594 661
intro 662
intro 663
gen 664
gen 665
gen 666
mp 208 591 667
intro 668
= 187 105
imp 670 44
all 671
imp 672 44
= 187 5
imp 674 44
all 675
imp 676 44
imp 141 677
imp 673 678
imp 58 677
imp 196 680
all 681
spec 75 180 252
spec 682 122 683
spec 679 5 684
imp 52 191
spec 112 0 252
spec 686 1 687
spec 52 1 252
mp 52 688 689
mp 191 685 690
mp 153 691 252
intro 692
gen 693
gen 694
mp 199 669 695
intro 696
gen 690
mp 192 697 698
intro 699
= 8 0
imp 701 44
all 702
imp 703 44
spec 148 1 252
spec 147 0 705
spec 175 1 252
spec 174 0 707
mp 184 708 252
mp 704 706 709
mp 52 710 689
intro 711
gen 712
mp 186 700 713
intro 714
s 105
+ 716 1
= 717 6
imp 718 44
all 719
imp 720 44
imp 721 141
spec 175 122 252
spec 722 5 723
mp 170 724 252
intro 725
gen 726
gen 727
mp 179 715 728
intro 729
+ 404 1
= 731 367
imp 732 44
all 733
imp 734 44
+ 490 1
= 736 18
imp 737 44
all 738
imp 739 44
= 78 17
imp 741 44
all 742
imp 743 44
imp 740 744
all 745
spec 103 5 252
spec 746 1 747
spec 101 180 748
= 106 367
imp 750 44
all 751
imp 752 44
= 731 105
imp 754 44
all 755
imp 756 44
+ 406 1
= 758 465
imp 759 44
all 760
imp 761 44
= 758 5
imp 763 44
all 764
imp 765 44
imp 574 766
imp 762 767
+ 77 180
+ 769 1
= 770 17
imp 771 44
all 772
imp 773 44
= 770 5
imp 775 44
all 776
imp 777 44
imp 58 778
imp 774 779
all 780
spec 75 367 252
spec 781 6 782
spec 768 364 783
= 367 6
= 404 1
imp 786 766
spec 60 367 252
spec 787 6 788
= 1 105
= 105 1
= 1 404
+ 17 0
s 793
= 794 122
add0 5
law 796
refl 373
law 798
subst 795 372 5 797 799
addS 5 0
law 801
subst 786 373 6 800 802
refl 367
law 804
subst 792 367 6 803 805
subst 791 367 338 612 806
refl 6
law 808
subst 790 6 338 807 809
subst 786 338 6 810 612
mp 785 789 811
mp 757 784 812
= 7 367
imp 814 44
all 815
imp 816 44
= 566 105
imp 818 44
all 819
imp 820 44
imp 141 574
imp 821 822
s 77
+ 824 1
= 825 17
imp 826 44
all 827
imp 828 44
= 825 5
imp 830 44
all 831
imp 832 44
imp 58 833
imp 829 834
all 835
spec 75 6 252
spec 836 122 837
spec 823 364 838
mp 110 839 252
= 122 364
imp 363 141
spec 60 122 252
spec 842 364 843
subst 368 364 187 366 384
subst 363 187 364 845 386
mp 841 844 846
mp 817 840 847
mp 753 813 848
mp 735 749 849
intro 850
gen 851
gen 852
mp 176 730 853
intro 854
imp 141 721
spec 112 122 252
spec 856 5 857
mp 153 858 252
intro 859
gen 860
gen 861
mp 173 855 862
intro 863
spec 159 1 252
spec 158 5 865
mp 161 866 252
intro 867
gen 868
gen 869
mp 164 864 870
intro 871
imp 133 44
spec 155 1 252
spec 154 5 874
mp 873 875 252
mp 141 252 876
intro 877
dne 878
intro 879
gen 880
gen 881
mp 160 872 882
intro 883
= 1 5
imp 885 44
spec 144 1 252
spec 143 5 887
imp 71 44
= 8 62
imp 890 44
all 891
imp 892 44
imp 889 893
spec 135 5 252
spec 894 1 895
mp 129 896 252
mp 133 888 897
= 17 1
imp 899 71
spec 60 5 252
spec 900 1 901
refl 1
law 903
subst 885 1 5 252 904
mp 54 902 905
mp 58 252 906
intro 907
mp 886 898 908
intro 909
gen 910
gen 911
mp 156 884 912
intro 913
imp 893 899
imp 71 915
spec 148 5 252
spec 916 1 917
mp 58 918 252
mp 133 919 252
intro 920
intro 921
gen 922
gen 923
mp 149 914 924
intro 925
= 106 17
imp 927 44
all 928
imp 929 44
spec 118 5 252
spec 836 1 837
spec 576 5 932
imp 899 44
imp 934 574
imp 71 935
spec 144 5 252
spec 936 1 937
mp 58 938 252
mp 137 939 252
mp 141 933 940
mp 133 941 252
mp 930 931 942
intro 943
dne 944
intro 945
intro 946
gen 947
gen 948
mp 149 926 949
intro 950
spec 127 1 252
mp 121 952 252
= 825 62
imp 954 44
all 955
imp 956 44
spec 955 1 252
+ 824 5
= 959 1
= 1 62
= 1 83
refl 85
law 963
subst 962 85 17 252 964
refl 17
law 966
subst 961 17 85 965 967
= 959 78
= 1 17
refl 5
law 971
subst 970 5 122 252 972
+ 180 344
+ 62 122
+ 77 6
= 1 976
= 976 1
+ 77 338
= 979 1
+ 180 490
= 981 187
+ 1 77
= 78 983
spec 15 62 252
spec 984 1 985
refl 352
law 987
subst 982 63 344 986 988
+ 77 187
+ 180 78
= 990 991
+ 309 8
+ 5 497
= 993 994
all 995
spec 29 62 252
spec 996 180 997
spec 992 1 998
subst 980 352 974 989 999
= 976 78
refl 975
law 1002
subst 1001 122 187 386 1003
subst 978 351 974 1000 1004
subst 977 975 974 1005 1003
+ 180 62
+ 1007 1
+ 180 77
+ 1009 5
= 1010 1
+ 1009 1
= 1012 991
spec 651 62 652
spec 1013 1 1014
subst 1011 352 974 989 1015
= 959 13
= 824 1
spec 984 180 985
= 1 769
= 769 1
+ 62 0
s 1022
+ 77 0
s 1024
= 1025 122
add0 62
law 1027
refl 1023
law 1029
subst 1026 1022 62 1028 1030
addS 62 0
law 1032
subst 1021 1023 465 1031 1033
refl 406
law 1035
subst 1020 406 465 1034 1036
subst 1018 406 1007 1019 1037
refl 566
law 1039
subst 1017 465 1007 1038 1040
subst 960 1008 974 1016 1041
subst 960 974 975 1006 1042
subst 969 122 5 973 1043
subst 960 85 17 968 1044
mp 567 958 1045
intro 1046
mp 957 252 1047
intro 1048
gen 1049
mp 125 953 1050
intro 1051
dne 1052
mp 570 252 1053
intro 1054
= 62 1
= 62 63
subst 885 1 0 252 904
= 1 1022
add0 17
law 1060
refl 793
law 1062
subst 1059 793 17 1061 1063
subst 1057 0 1 1058 1064
subst 1056 25 5 252 1065
mp 32 252 1066
intro 1067
dne 1068
mp 570 252 1069
intro 1070
mp 121 1055 1071
intro 1072
dne 1073
mp 570 252 1074
intro 1075
gen 1076
mp 57 252 1077
intro 1078
dne 1079
intro 1080
intro 1081
gen 1082
gen 1083
mp 145 951 1084
intro 1085
= 8 105
imp 1087 44
all 1088
imp 1089 44
imp 157 1090
all 1091
imp 135 1092
all 1093
imp 52 44
imp 1095 704
all 1096
ind 135
mp 52 252 689
intro 1099
dne 1100
intro 1101
gen 1102
mp 1097 1098 1103
= 25 465
imp 1105 44
all 1106
imp 1107 44
= 8 824
imp 1109 44
all 1110
imp 1111 44
spec 112 1 252
spec 111 17 1113
imp 563 44
= 8 77
imp 1116 44
all 1117
imp 1118 44
imp 1115 1119
spec 1120 1 252
= 825 6
imp 1122 44
all 1123
imp 1124 44
imp 563 1125
spec 112 17 252
spec 1126 1 1127
mp 71 1128 252
subst 833 122 5 973 1129
mp 570 252 1130
intro 1131
mp 889 1121 1132
mp 893 1114 1133
subst 1112 122 5 973 1134
mp 1108 252 1135
intro 1136
gen 1137
mp 125 953 1138
intro 1139
dne 1140
mp 1090 252 1141
intro 1142
= 8 465
imp 1144 44
all 1145
imp 1146 44
spec 52 6 252
subst 1147 0 1 1058 1148
mp 1090 252 1149
intro 1150
mp 121 1143 1151
intro 1152
dne 1153
intro 1154
gen 1155
intro 1156
gen 1157
mp 1094 1104 1158
mp 136 1086 1159
intro 1160
= 122 0
imp 1162 44
= 6 122
imp 1164 44
all 1165
imp 1166 44
imp 1163 1167
imp 127 1168
all 1169
= 0 0
imp 1171 44
= 0 122
imp 1173 44
all 1174
imp 1175 44
imp 1172 1176
ind 127
refl 0
law 1179
mp 1171 252 1180
intro 1181
dne 1182
intro 1183
mp 1177 1178 1184
= 122 122
spec 1165 1 252
refl 122
law 1188
mp 1186 1187 1189
intro 1190
intro 1191
intro 1192
gen 1193
mp 1170 1185 1194
mp 128 1161 1195
intro 1196
nz 1
law 1198
+ 5 122
= 1200 372
+ 1 6
= 1202 370
= 6 0
imp 1203 1204
+ 1 105
= 1206 13
= 105 5
imp 1207 1208
all 1209
spec 41 122 252
spec 1210 0 1211
spec 1205 5 1212
+ 17 6
= 1214 1
+ 105 5
= 1216 1
= 1 793
refl 372
law 1219
subst 1218 372 5 797 1220
subst 1217 5 372 1221 252
= 1 1216
+ 396 5
= 1224 1
+ 180 18
= 1226 187
refl 399
law 1228
subst 1227 8 13 641 1229
+ 396 1
= 1231 341
spec 651 5 652
spec 1232 1 1233
subst 1225 399 597 1230 1234
= 1216 13
refl 7
law 1237
subst 1236 6 338 807 1238
subst 1217 649 597 1235 1239
subst 1223 7 597 1240 1238
+ 17 338
= 1242 1
= 337 341
+ 62 8
= 1245 414
all 1246
spec 29 5 252
spec 1247 180 1248
spec 1244 1 1249
subst 1243 399 597 1230 1250
= 1214 25
refl 1200
law 1253
subst 1252 122 187 386 1254
subst 1215 398 597 1251 1255
subst 1215 597 7 1241 1256
subst 1215 7 372 1222 1257
mp 1201 1213 1258
mp 1162 1199 1259
mp 44 252 1260
intro 1261
gen 1262
mp 116 252 1263
intro 1264
dne 1265
intro 1266
gen 1267
mp 119 1197 1268
intro 1269
spec 819 1 252
+ 465 5
= 1272 122
= 1 85
refl 25
law 1275
subst 1274 25 5 252 1276
subst 970 5 25 1277 972
= 1272 1
= 1 218
subst 1280 325 334 444 441
+ 1007 5
= 1282 1
= 1008 352
spec 651 17 652
spec 1284 1 1285
subst 1283 341 334 350 1286
= 1272 13
= 465 1
= 1 406
= 406 1
= 1023 122
refl 794
law 1293
subst 1292 793 17 1061 1294
addS 17 0
law 1296
subst 1291 794 105 1295 1297
refl 404
law 1299
subst 1290 404 105 1298 1300
subst 1289 404 396 409 1301
refl 106
law 1303
subst 1288 105 396 1302 1304
subst 1279 1231 334 1287 1305
subst 1279 334 325 1281 1306
subst 1273 25 5 1278 1307
mp 107 1271 1308
intro 1309
mp 821 252 1310
intro 1311
gen 1312
mp 57 252 1313
intro 1314
dne 1315
intro 1316
gen 1317
gen 1318
mp 113 1270 1319
intro 1320
spec 80 1 252
+ 63 5
= 1323 18
= 736 63
= 490 62
imp 1325 1326
= 503 8
= 502 5
imp 1328 1329
all 1330
spec 35 63 252
spec 1331 17 1332
spec 1327 5 1333
+ 490 17
= 1335 1
+ 1 393
+ 83 5
= 1 1338
= 1338 1
+ 17 77
+ 1341 5
= 1342 1
+ 5 344
spec 1247 1 1248
spec 27 62 1345
+ 17 490
= 1347 25
refl 414
law 1349
subst 1348 63 344 986 1350
+ 1341 1
+ 17 78
= 1352 1353
= 96 1245
all 1355
spec 23 5 252
spec 1356 62 1357
spec 1354 1 1358
subst 1343 414 1344 1351 1359
subst 1343 1344 1337 1346 1360
= 1338 13
spec 984 5 985
refl 96
law 1364
subst 1362 85 393 1363 1365
subst 1340 413 1337 1361 1366
subst 1339 96 1337 1367 1365
+ 344 5
+ 5 77
+ 1370 17
= 1371 1
+ 1 85
+ 5 83
= 1374 8
refl 1373
law 1376
subst 1375 85 393 1363 1377
+ 1370 1
= 1379 355
spec 22 62 416
spec 1380 5 1381
subst 1372 1373 1337 1378 1382
= 1335 37
refl 1323
law 1385
subst 1384 63 344 986 1386
subst 1336 1369 1337 1383 1387
subst 1336 1337 96 1368 1388
subst 1336 96 18 252 1389
mp 1324 1334 1390
mp 64 1322 1391
intro 1392
mp 82 252 1393
intro 1394
gen 1395
mp 99 252 1396
intro 1397
dne 1398
intro 1399
gen 1400
gen 1401
gen 1402
mp 104 1321 1403
intro 1404
+ 310 1
= 1406 83
imp 1407 44
all 1408
imp 1409 44
+ 512 77
+ 1411 1
= 1412 310
imp 1413 44
all 1414
imp 1415 44
+ 310 8
= 1417 83
spec 1414 8 252
+ 1411 18
= 1420 344
= 1 309
= 1 518
refl 504
law 1424
subst 1423 504 77 252 1425
refl 77
law 1427
subst 1422 77 504 1426 1428
= 1420 519
= 1 490
refl 63
law 1432
subst 1431 63 17 252 1433
subst 961 17 63 1434 967
= 1420 1
+ 62 309
+ 5 1437
+ 1 1438
+ 504 63
+ 518 490
= 1 1441
= 1441 1
+ 5 309
+ 1444 344
+ 17 512
+ 1446 1370
= 1447 1
+ 1 1437
+ 5 1449
spec 27 1437 1345
+ 309 344
+ 5 1452
+ 512 1370
+ 17 1454
= 1455 25
= 1454 1
+ 1 310
+ 5 1411
= 1459 8
+ 1 512
= 513 1461
spec 15 309 252
spec 1462 62 1463
refl 1458
law 1465
subst 1460 310 1437 1464 1466
+ 512 8
+ 5 513
= 1468 1469
v n7
+ 1471 8
+ 1471 1
+ 5 1473
= 1472 1474
all 1475
spec 29 309 252
spec 1476 1 1477
spec 1470 62 1478
subst 1457 1458 1449 1467 1479
refl 1453
law 1481
subst 1456 1452 1449 1480 1482
+ 1446 1
+ 17 513
= 1484 1485
spec 1356 309 1357
spec 1486 344 1487
subst 1448 1453 1450 1483 1488
subst 1448 1450 1439 1451 1489
+ 1444 63
+ 1446 490
= 1492 1484
refl 1491
law 1494
subst 1493 63 344 986 1495
+ 1 490
= 1441 1497
spec 1462 5 1463
refl 1440
law 1500
subst 1498 504 1444 1499 1501
subst 1443 1491 1445 1496 1502
subst 1443 1445 1439 1490 1503
subst 1442 1440 1439 1504 1501
+ 1437 13
+ 77 512
+ 1507 602
= 1508 1
+ 1 1444
+ 62 1510
+ 5 1446
+ 77 1512
= 1513 1
+ 62 1444
+ 1 1515
+ 77 1446
+ 5 1517
= 1518 8
+ 77 25
= 1520 1353
spec 996 5 997
spec 1521 309 1522
refl 1516
law 1524
subst 1519 1515 1438 1523 1525
spec 996 1 997
spec 356 1444 1527
subst 1514 1516 1439 1526 1528
+ 309 13
+ 62 1530
+ 512 602
+ 77 1532
= 1533 78
= 1532 1
+ 1 504
+ 5 518
= 1537 8
refl 1536
law 1539
subst 1538 504 1444 1499 1540
spec 1470 5 1478
subst 1535 1536 1510 1541 1542
refl 1531
law 1544
subst 1534 1530 1510 1543 1545
+ 1507 1
+ 77 513
= 1547 1548
+ 504 1
= 1550 993
all 1551
spec 23 62 252
spec 1552 309 1553
spec 1549 13 1554
subst 1509 1531 1511 1546 1555
subst 1509 1511 1439 1529 1556
+ 1437 8
+ 1507 18
= 1559 1547
refl 1558
law 1561
subst 1560 8 13 641 1562
+ 1 18
= 1420 1564
refl 1417
law 1566
subst 1565 310 1437 1464 1567
subst 1436 1558 1506 1563 1568
subst 1436 1506 1439 1557 1569
subst 1436 1439 1440 1505 1570
subst 1430 63 17 1435 1571
subst 1421 504 77 1429 1572
mp 1418 1419 1573
intro 1574
mp 1416 252 1575
intro 1576
gen 1577
mp 66 252 1578
intro 1579
dne 1580
mp 1410 252 1581
intro 1582
gen 1583
mp 81 252 1584
intro 1585
dne 1586
intro 1587
intro 1588
gen 1589
gen 1590
gen 1591
gen 1592
mp 95 1405 1593
intro 1594
= 497 62
imp 1596 44
all 1597
imp 1598 44
= 354 17
spec 1597 8 252
+ 309 18
= 1602 1
= 1602 13
= 1 77
= 1 502
refl 490
law 1607
subst 1606 490 62 252 1608
refl 62
law 1610
subst 1605 62 490 1609 1611
+ 1 1370
+ 502 5
= 1 1614
= 1614 1
+ 17 309
+ 1617 5
= 1618 1
+ 5 983
spec 27 77 1345
+ 17 504
= 1622 25
+ 1 309
= 497 1624
spec 15 77 252
spec 1625 1 1626
refl 355
law 1628
subst 1623 78 983 1627 1629
+ 1617 1
+ 17 497
= 1631 1632
spec 1356 77 1357
spec 1633 1 1634
subst 1619 355 1620 1630 1635
subst 1619 1620 1613 1621 1636
= 1614 13
spec 1625 5 1626
refl 736
law 1640
subst 1638 490 1370 1639 1641
subst 1616 1379 1613 1637 1642
subst 1615 736 1613 1643 1641
+ 77 13
+ 309 602
= 1646 1
+ 5 502
= 1648 8
refl 1497
law 1650
subst 1649 490 1370 1639 1651
all 1470
spec 29 77 252
spec 1653 1 1654
spec 995 5 1655
subst 1647 1497 1613 1652 1656
= 1602 497
refl 354
law 1659
subst 1658 8 13 641 1660
subst 1603 1645 1613 1657 1661
subst 1603 1613 736 1644 1662
subst 1604 490 62 1612 1663
subst 1603 63 17 1435 1664
mp 1600 1601 1665
intro 1666
mp 1599 252 1667
intro 1668
gen 1669
mp 66 252 1670
intro 1671
dne 1672
mp 744 252 1673
intro 1674
gen 1675
mp 66 252 1676
intro 1677
dne 1678
intro 1679
intro 1680
gen 1681
gen 1682
gen 1683
mp 76 1595 1684
intro 1685
= 372 1
spec 56 0 252
= 793 1
subst 1689 5 1 252 797
mp 1687 1688 1690
intro 1691
intro 1692
gen 1693
gen 1694
mp 61 1686 1695
intro 1696
spec 50 1 252
spec 3 1 252
mp 3 1698 1699
intro 1700
gen 1701
mp 53 1697 1702
intro 1703
= 370 1
spec 45 0 252
mp 1705 1706 376
intro 1707
gen 1708
mp 48 1704 1709
intro 1710
= 63 25
= 62 17
imp 1712 1713
= 78 8
= 77 5
imp 1715 1716
all 1717
spec 35 17 252
spec 1718 5 1719
spec 1714 1 1720
= 85 1
= 393 1
spec 14 5 365
subst 1723 13 8 1724 252
subst 1722 37 8 1725 347
mp 31 1721 1726
intro 1727
gen 1728
gen 1729
gen 1730
mp 42 1711 1731
intro 1732
= 324 1200
imp 1734 32
imp 33 1735
all 1736
= 372 370
imp 1738 54
ind 33
subst 1689 370 1 376 252
subst 899 372 1 1741 1221
intro 1742
mp 1739 1740 1743
= 325 9
inj 25 8
law 1746
addS 5 1
law 1748
subst 336 1200 9 1749 252
addS 17 1
law 1751
subst 335 324 325 1752 388
subst 330 324 9 1750 1753
mp 1745 1747 1754
mp 31 252 1755
intro 1756
intro 1757
gen 1758
mp 1737 1744 1759
gen 1760
gen 1761
mp 36 1733 1762
intro 1763
+ 62 18
= 1765 1
+ 209 5
= 1767 1
+ 17 62
+ 1769 1
+ 17 63
= 1770 1771
spec 1356 17 1357
spec 1772 1 1773
= 1767 13
spec 345 5 346
refl 19
law 1777
subst 1775 18 602 1776 1778
subst 1768 616 26 1774 1779
= 1 1767
+ 62 25
= 448 1782
= 736 354
all 1784
spec 23 17 252
spec 1785 5 1786
spec 1783 1 1787
subst 1781 19 20 1788 1778
subst 1766 19 26 1780 1789
gen 1790
gen 1791
gen 1792
mp 30 1764 1793
intro 1794
+ 18 122
+ 17 1200
= 1796 1797
imp 21 1798
all 1799
+ 8 0
+ 5 370
= 1801 1802
ind 21
+ 18 0
= 1805 1
= 18 25
= 1 372
refl 370
law 1809
subst 1808 370 1 376 1810
refl 8
law 1812
subst 1807 1 370 1811 1813
add0 8
law 1815
subst 1806 8 1802 1814 1816
mp 1803 1804 1817
+ 209 6
= 1819 1
s 19
s 1767
= 1822 1
s 20
s 1765
= 1825 1
+ 17 9
+ 62 598
= 1828 63
= 1 1214
subst 1830 1200 9 1749 1254
refl 1827
law 1832
subst 1829 9 1200 1831 1833
= 1 1828
addS 17 8
law 1836
subst 1835 1827 1824 1837 1833
subst 1826 1827 1797 1834 1838
= 1822 122
refl 1821
law 1841
subst 1840 19 20 252 1842
subst 1823 1824 1797 1839 1843
addS 18 1
law 1845
subst 1820 1821 1797 1844 1846
intro 1847
gen 1848
mp 1800 1818 1849
gen 1850
gen 1851
mp 24 1795 1852
intro 1853
= 1200 592
imp 14 1855
all 1856
= 370 2
ind 14
+ 0 5
= 1 1860
refl 2
law 1862
subst 1861 2 1 1699 1863
subst 1687 1 2 1864 376
mp 1858 1859 1865
= 1 595
spec 11 1 252
spec 10 5 1868
subst 1867 592 622 1869 657
subst 640 8 13 252 643
subst 600 622 592 1870 1871
subst 1215 9 592 1872 1749
intro 1873
gen 1874
mp 1857 1866 1875
gen 1876
mp 16 1854 1877
intro 1878
+ 6 122
s 1200
= 1880 1881
imp 10 1882
all 1883
+ 122 0
= 1885 371
ind 10
+ 6 0
= 1888 1
subst 1164 1 370 1811 1189
add0 122
law 1891
subst 1889 122 371 1890 1892
mp 1886 1887 1893
+ 105 6
= 1895 1
s 7
s 1216
= 1898 1
s 9
s 598
= 1901 122
refl 1900
law 1903
subst 1902 9 1200 1831 1904
= 1898 122
refl 1897
law 1907
subst 1906 7 9 252 1908
subst 1899 1900 1881 1905 1909
addS 6 1
law 1911
subst 1896 1897 1881 1910 1912
intro 1913
gen 1914
mp 1884 1894 1915
gen 1916
mp 12 1879 1917
intro 1918
+ 0 122
= 1920 122
imp 3 1921
all 1922
+ 0 0
= 1924 0
ind 3
add0 0
law 1927
mp 1925 1926 1928
+ 0 6
= 1930 1
s 2
s 1860
= 1933 122
refl 1932
law 1935
subst 1934 2 1 252 1936
addS 0 1
law 1938
subst 1931 1932 122 1937 1939
intro 1940
gen 1941
mp 1923 1929 1942
mp 4 1919 1943"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 19
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 19 result0
    (link Peanis.Theory.pa target part0.rest 13 result1 bodyOk))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (n0 = n1))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → False) → ((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ (Nat.succ n1)) + n2) = (Nat.succ n0)) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ n1)) + n2) = (Nat.succ n0)) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False)))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ n0) + n1) = (Nat.succ 0)) → False)) → False) → (n0 = 0))) → ((((∀ n0 : Nat, ((∀ n1 : Nat, ((((Nat.succ 0) + n1) = (Nat.succ n0)) → False)) → False)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((Nat.succ (n1 + n2)) = n0) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (n0 + n1)) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ (n0 + n2)) + n3) = (n0 + n1)) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = n1)) → ((∃ n2 : Nat, ((n1 + n2) = n0)) → (n0 = n1))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → False) → (∃ n2 : Nat, ((n0 + n2) = n1))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → (∃ n2 : Nat, (((Nat.succ (Nat.succ n1)) + n2) = (Nat.succ n0)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ n1)) + n2) = (Nat.succ n0))) → (∃ n2 : Nat, (((Nat.succ n1) + n2) = n0))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ n0) + n1) = (Nat.succ 0))) → (n0 = 0))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, (((Nat.succ 0) + n1) = (Nat.succ n0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → (∃ n2 : Nat, (((Nat.succ 0) + n2) = n0))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((Nat.succ (n1 + n2)) = n0) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = (n0 + n1))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → (∃ n3 : Nat, (((Nat.succ (n0 + n2)) + n3) = (n0 + n1)))))))))))))))) :=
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
