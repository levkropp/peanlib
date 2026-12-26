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
v n9
* 83 84
s 85
= 3 86
imp 87 10
all 88
imp 89 10
v n10
* 2 86
+ 92 0
= 91 93
imp 94 10
all 95
imp 96 10
imp 97 10
imp 90 98
imp 99 10
* 83 33
s 101
= 3 102
imp 103 10
all 104
imp 105 10
* 2 102
+ 107 0
= 40 108
imp 109 10
all 110
imp 111 10
imp 112 10
imp 106 113
imp 114 10
= 25 40
imp 116 10
all 117
imp 118 10
v n11
* 24 120
s 121
= 32 122
imp 123 10
all 124
imp 125 10
v n12
* 2 122
+ 128 6
= 127 129
imp 130 10
all 131
imp 132 10
imp 133 10
imp 126 134
imp 135 10
= 33 82
* 6 6
+ 138 26
= 2 139
imp 137 140
+ 83 2
= 142 40
imp 143 10
all 144
imp 145 10
= 32 40
imp 147 10
all 148
imp 149 10
* 40 2
+ 151 6
* 14 14
+ 153 33
= 152 154
imp 155 10
all 156
imp 157 10
imp 158 10
imp 150 159
imp 160 10
imp 146 161
imp 162 10
imp 141 163
imp 164 10
s 1
* 166 127
s 167
= 32 168
imp 169 10
all 170
imp 171 10
v n13
* 2 168
+ 174 6
= 173 175
imp 176 10
all 177
imp 178 10
imp 179 10
imp 172 180
imp 181 10
imp 182 10
imp 165 183
imp 184 10
imp 185 10
all 186
imp 187 10
imp 136 188
imp 119 189
all 190
all 191
* 24 84
s 193
= 32 194
imp 195 10
all 196
imp 197 10
* 2 194
+ 199 6
= 91 200
imp 201 10
all 202
imp 203 10
imp 204 10
imp 198 205
imp 206 10
* 166 91
s 208
= 32 209
imp 210 10
all 211
imp 212 10
* 2 209
+ 214 6
= 120 215
imp 216 10
all 217
imp 218 10
imp 219 10
imp 213 220
imp 221 10
imp 222 10
imp 165 223
imp 224 10
imp 225 10
all 226
imp 227 10
imp 207 228
imp 119 229
all 230
all 231
s 26
* 233 84
s 234
= 25 235
imp 236 10
all 237
imp 238 10
* 2 235
+ 240 14
= 91 241
imp 242 10
all 243
imp 244 10
imp 245 10
imp 239 246
imp 247 10
* 233 33
s 249
= 32 250
imp 251 10
all 252
imp 253 10
* 2 250
+ 255 6
= 40 256
imp 257 10
all 258
imp 259 10
imp 260 10
imp 254 261
imp 262 10
= 6 2
imp 263 264
imp 248 265
imp 232 266
imp 192 267
imp 115 268
imp 100 269
all 270
all 271
all 272
all 273
all 274
all 275
all 276
all 277
all 278
all 279
s 83
+ 281 2
* 83 6
s 283
= 282 284
imp 285 10
all 286
imp 287 10
* 2 284
+ 289 83
= 14 290
imp 291 10
all 292
imp 293 10
imp 294 10
imp 288 295
imp 296 10
* 6 281
s 298
+ 299 2
s 24
* 301 0
s 302
= 300 303
imp 304 10
all 305
imp 306 10
* 2 303
+ 308 298
= 4 309
imp 310 10
all 311
imp 312 10
imp 313 10
imp 307 314
imp 315 10
imp 64 316
imp 30 317
all 318
all 319
+ 166 2
= 321 8
imp 322 10
all 323
imp 324 10
+ 15 1
= 14 326
imp 327 10
all 328
imp 329 10
imp 330 10
imp 325 331
imp 332 10
imp 333 10
imp 320 334
imp 335 10
imp 336 10
imp 297 337
imp 338 10
imp 339 10
all 340
imp 341 10
imp 342 10
all 343
imp 344 10
= 142 14
imp 346 10
all 347
imp 348 10
= 142 6
imp 350 10
all 351
imp 352 10
imp 349 353
imp 345 354
all 355
all 356
= 282 14
imp 358 10
all 359
imp 360 10
= 282 6
imp 362 10
all 363
imp 364 10
imp 361 365
imp 345 366
all 367
all 368
= 6 82
= 2 14
imp 370 371
= 32 14
imp 373 10
all 374
imp 375 10
* 14 2
+ 377 6
= 378 0
imp 379 10
all 380
imp 381 10
imp 382 10
imp 376 383
imp 384 10
imp 349 385
imp 386 10
imp 372 387
imp 388 10
imp 349 376
imp 389 390
all 391
all 392
all 393
= 14 82
= 6 0
imp 395 396
= 142 0
imp 398 10
all 399
imp 400 10
= 25 0
imp 402 10
all 403
imp 404 10
* 0 2
+ 406 14
= 407 4
imp 408 10
all 409
imp 410 10
imp 411 10
imp 405 412
imp 413 10
imp 401 414
imp 415 10
imp 397 416
imp 417 10
imp 405 373
+ 0 2
= 420 24
imp 421 10
all 422
imp 423 10
= 2 82
imp 424 425
imp 426 10
imp 419 427
imp 428 10
= 32 0
imp 430 10
all 431
imp 432 10
imp 429 433
imp 401 434
imp 418 435
all 436
all 437
all 438
all 439
= 3 14
imp 441 10
all 442
imp 443 10
imp 444 371
imp 389 445
all 446
all 447
all 448
v n5
= 282 450
imp 451 10
all 452
imp 453 10
* 26 26
= 282 455
imp 456 10
all 457
imp 458 10
+ 281 0
* 450 450
= 460 461
imp 459 462
+ 455 2
= 464 281
imp 465 10
all 466
imp 467 10
= 0 82
imp 468 469
imp 470 10
imp 463 471
imp 472 10
+ 281 14
= 474 4
imp 454 475
+ 450 2
= 477 281
imp 478 10
all 479
imp 480 10
imp 481 395
imp 482 10
imp 476 483
imp 484 10
= 4 82
imp 486 396
= 142 450
imp 488 10
all 489
imp 490 10
= 25 450
imp 492 10
all 493
imp 494 10
* 450 2
+ 496 14
= 497 4
imp 498 10
all 499
imp 500 10
imp 501 10
imp 495 502
imp 503 10
imp 491 504
imp 505 10
imp 487 506
imp 507 10
+ 461 14
= 2 509
imp 486 510
= 32 450
imp 512 10
all 513
imp 514 10
+ 496 6
+ 455 0
= 516 517
imp 518 10
all 519
imp 520 10
imp 521 10
imp 515 522
imp 523 10
imp 491 524
imp 525 10
imp 511 526
imp 527 10
imp 528 264
imp 508 529
imp 485 530
imp 473 531
imp 459 532
imp 454 533
all 534
all 535
all 536
all 537
all 538
all 539
imp 540 10
imp 449 541
imp 542 10
imp 543 10
imp 440 544
imp 545 10
imp 546 10
imp 394 547
imp 548 10
imp 549 10
imp 369 550
imp 551 10
imp 552 10
imp 357 553
imp 554 10
imp 555 10
imp 280 556
imp 557 10
imp 558 10
imp 81 559
imp 560 10"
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
= 665 364
imp 717 89
all 718
imp 719 89
* 127 112
+ 721 17
= 722 364
imp 723 89
imp 720 724
imp 725 89
= 7 364
imp 727 89
all 728
imp 729 89
* 127 5
+ 731 1
= 732 364
imp 733 89
imp 730 734
imp 735 89
= 112 5
= 17 1
imp 738 89
imp 737 739
imp 740 89
imp 736 741
imp 726 742
all 743
all 744
all 745
all 746
all 747
all 748
= 17 0
= 5 112
imp 750 751
= 169 112
imp 753 89
all 754
imp 755 89
+ 238 17
= 757 127
imp 758 89
all 759
imp 760 89
imp 761 89
imp 756 762
imp 763 89
imp 493 764
imp 765 89
imp 752 766
imp 767 89
= 1 112
imp 750 769
+ 238 5
= 771 127
imp 772 89
all 773
imp 774 89
imp 775 89
imp 423 776
imp 777 89
imp 493 778
imp 779 89
imp 770 780
imp 781 89
imp 782 104
imp 768 783
all 784
all 785
all 786
all 787
v n9
* 51 789
s 790
= 665 791
imp 792 89
all 793
imp 794 89
v n10
* 1 791
+ 797 112
= 796 798
imp 799 89
all 800
imp 801 89
imp 802 89
imp 795 803
imp 804 89
* 51 519
s 806
= 665 807
imp 808 89
all 809
imp 810 89
* 1 807
+ 812 112
= 690 813
imp 814 89
all 815
imp 816 89
imp 817 89
imp 811 818
imp 819 89
= 169 690
imp 821 89
all 822
imp 823 89
v n11
* 168 825
s 826
= 7 827
imp 828 89
all 829
imp 830 89
v n12
* 1 827
+ 833 5
= 832 834
imp 835 89
all 836
imp 837 89
imp 838 89
imp 831 839
imp 840 89
= 519 0
+ 339 512
= 1 843
imp 842 844
= 216 690
imp 846 89
all 847
imp 848 89
= 7 690
imp 850 89
all 851
imp 852 89
* 690 1
+ 854 5
* 17 17
+ 856 519
= 855 857
imp 858 89
all 859
imp 860 89
imp 861 89
imp 853 862
imp 863 89
imp 849 864
imp 865 89
imp 845 866
imp 867 89
s 283
* 869 832
s 870
= 7 871
imp 872 89
all 873
imp 874 89
v n13
* 1 871
+ 877 5
= 876 878
imp 879 89
all 880
imp 881 89
imp 882 89
imp 875 883
imp 884 89
imp 885 89
imp 868 886
imp 887 89
imp 888 89
all 889
imp 890 89
imp 841 891
imp 824 892
all 893
all 894
* 168 789
s 896
= 7 897
imp 898 89
all 899
imp 900 89
* 1 897
+ 902 5
= 796 903
imp 904 89
all 905
imp 906 89
imp 907 89
imp 901 908
imp 909 89
* 869 796
s 911
= 7 912
imp 913 89
all 914
imp 915 89
* 1 912
+ 917 5
= 825 918
imp 919 89
all 920
imp 921 89
imp 922 89
imp 916 923
imp 924 89
imp 925 89
imp 868 926
imp 927 89
imp 928 89
all 929
imp 930 89
imp 910 931
imp 824 932
all 933
all 934
s 512
* 936 789
s 937
= 169 938
imp 939 89
all 940
imp 941 89
* 1 938
+ 943 17
= 796 944
imp 945 89
all 946
imp 947 89
imp 948 89
imp 942 949
imp 950 89
* 936 519
s 952
= 7 953
imp 954 89
all 955
imp 956 89
* 1 953
+ 958 5
= 690 959
imp 960 89
all 961
imp 962 89
imp 963 89
imp 957 964
imp 965 89
imp 966 104
imp 951 967
imp 935 968
imp 895 969
imp 820 970
imp 805 971
all 972
all 973
all 974
all 975
all 976
all 977
all 978
all 979
all 980
all 981
= 562 112
imp 983 89
all 984
imp 985 89
s 146
+ 987 1
= 988 148
imp 989 89
all 990
imp 991 89
imp 108 992
imp 225 993
imp 986 994
all 995
all 996
all 997
all 998
s 51
+ 1000 1
* 51 5
s 1002
= 1001 1003
imp 1004 89
all 1005
imp 1006 89
* 1 1003
+ 1008 51
= 17 1009
imp 1010 89
all 1011
imp 1012 89
imp 1013 89
imp 1007 1014
imp 1015 89
= 169 0
imp 1017 89
all 1018
imp 1019 89
* 5 512
s 1021
+ 1022 1
s 168
* 1024 112
s 1025
= 1023 1026
imp 1027 89
all 1028
imp 1029 89
* 1 1026
+ 1031 1021
= 127 1032
imp 1033 89
all 1034
imp 1035 89
imp 1036 89
imp 1030 1037
imp 1038 89
imp 325 1039
imp 1020 1040
all 1041
all 1042
= 665 1003
imp 1044 89
all 1045
imp 1046 89
+ 1008 112
= 17 1048
imp 1049 89
all 1050
imp 1051 89
imp 1052 89
imp 1047 1053
imp 1054 89
imp 1055 89
imp 1043 1056
imp 1057 89
imp 1058 89
imp 1016 1059
imp 1060 89
imp 1061 89
all 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
= 1 51
imp 1067 1068
all 1069
all 1070
= 169 936
imp 1072 89
all 1073
imp 1074 89
* 5 519
s 1076
+ 1077 1
= 1078 1026
imp 1079 89
all 1080
imp 1081 89
+ 1031 1076
= 127 1083
imp 1084 89
all 1085
imp 1086 89
imp 1087 89
imp 1082 1088
imp 1089 89
imp 325 1090
imp 1075 1091
all 1092
all 1093
s 561
* 1095 5
s 1096
= 665 1097
imp 1098 89
all 1099
imp 1100 89
* 1 1097
+ 1102 112
= 17 1103
imp 1104 89
all 1105
imp 1106 89
imp 1107 89
imp 1101 1108
imp 1109 89
imp 1110 89
imp 1094 1111
imp 1112 89
imp 1113 89
imp 1016 1114
imp 1115 89
imp 1116 89
all 1117
imp 1118 89
imp 1119 89
all 1120
imp 1121 89
= 169 519
imp 1123 89
all 1124
imp 1125 89
* 5 690
s 1127
+ 1128 1
= 1129 1026
imp 1130 89
all 1131
imp 1132 89
+ 1031 1127
= 127 1134
imp 1135 89
all 1136
imp 1137 89
imp 1138 89
imp 1133 1139
imp 1140 89
imp 325 1141
imp 1126 1142
all 1143
all 1144
* 563 5
s 1146
= 665 1147
imp 1148 89
all 1149
imp 1150 89
* 1 1147
+ 1152 112
= 17 1153
imp 1154 89
all 1155
imp 1156 89
imp 1157 89
imp 1151 1158
imp 1159 89
imp 1160 89
imp 1145 1161
imp 1162 89
imp 1163 89
imp 1016 1164
imp 1165 89
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
all 1170
imp 1171 89
* 1 112
= 5 1173
imp 1174 89
imp 1172 1175
imp 1176 89
imp 1177 89
all 1178
imp 1179 89
imp 1122 1180
all 1181
all 1182
all 1183
imp 683 1091
all 1185
all 1186
imp 679 89
imp 1187 1188
imp 1189 89
imp 1190 89
imp 1016 1191
imp 1192 89
imp 1193 89
all 1194
imp 1195 89
imp 1196 89
all 1197
imp 1198 89
imp 1199 229
all 1200
all 1201
imp 229 1202
all 1203
= 70 5
imp 1205 89
all 1206
imp 1207 89
imp 192 108
imp 1208 1209
all 1210
all 1211
* 5 364
s 1213
+ 1214 1
= 1215 1026
imp 1216 89
all 1217
imp 1218 89
+ 1031 1213
= 127 1220
imp 1221 89
all 1222
imp 1223 89
imp 1224 89
imp 1219 1225
imp 1226 89
imp 325 1227
imp 1020 1228
all 1229
all 1230
imp 1016 89
imp 1231 1232
imp 1233 89
imp 1234 89
imp 1016 1235
imp 1236 89
imp 1237 89
all 1238
imp 1239 89
imp 1240 89
all 1241
imp 1242 89
all 1243
* 168 690
s 1245
= 7 1246
imp 1247 89
all 1248
imp 1249 89
* 1 1246
+ 1251 5
= 789 1252
imp 1253 89
all 1254
imp 1255 89
imp 1256 89
imp 1250 1257
imp 1258 89
imp 1259 528
imp 511 1260
all 1261
all 1262
= 364 643
imp 1264 89
all 1265
imp 1266 89
imp 1267 89
imp 641 1268
imp 1269 89
imp 1270 528
imp 756 1271
imp 1263 1272
all 1273
all 1274
all 1275
all 1276
all 1277
all 1278
all 1279
* 112 364
s 1281
+ 1282 1
= 1283 1097
imp 1284 89
all 1285
imp 1286 89
+ 1102 1281
= 17 1288
imp 1289 89
all 1290
imp 1291 89
imp 1292 89
imp 1287 1293
imp 1294 89
imp 1295 89
imp 1094 1296
imp 1297 89
imp 1298 89
imp 1016 1299
imp 1300 89
imp 1301 89
all 1302
imp 1303 89
imp 1304 89
all 1305
imp 1306 89
imp 1199 1307
all 1308
all 1309
all 1310
imp 1199 89
all 1312
imp 1313 89
all 1314
all 1315
= 562 1147
imp 1317 89
all 1318
imp 1319 89
+ 1152 127
= 17 1321
imp 1322 89
all 1323
imp 1324 89
imp 1325 89
imp 1320 1326
imp 1327 89
imp 1328 89
imp 1145 1329
imp 1330 89
imp 1331 89
imp 1016 1332
imp 1333 89
imp 1334 89
all 1335
imp 1336 89
imp 1337 89
all 1338
imp 1339 89
imp 1172 104
imp 1340 1341
all 1342
all 1343
all 1344
all 1345
* 5 789
s 1347
+ 1348 1
= 1349 1026
imp 1350 89
all 1351
imp 1352 89
+ 1031 1347
= 127 1354
imp 1355 89
all 1356
imp 1357 89
imp 1358 89
imp 1353 1359
imp 1360 89
imp 325 1361
imp 683 1362
all 1363
all 1364
imp 1365 1188
imp 1366 89
imp 1367 89
imp 1016 1368
imp 1369 89
imp 1370 89
all 1371
imp 1372 89
imp 1373 89
all 1374
imp 1375 89
+ 690 512
= 169 1377
imp 1378 89
all 1379
imp 1380 89
imp 1381 1362
all 1382
all 1383
* 364 112
s 1385
+ 1386 1
+ 512 127
s 1388
* 1389 5
s 1390
= 1387 1391
imp 1392 89
all 1393
imp 1394 89
* 1 1391
+ 1396 1385
= 17 1397
imp 1398 89
all 1399
imp 1400 89
imp 1401 89
imp 1395 1402
imp 1403 89
imp 1404 89
imp 1384 1405
imp 1406 89
imp 1407 89
imp 1016 1408
imp 1409 89
imp 1410 89
all 1411
imp 1412 89
imp 1413 89
all 1414
imp 1415 89
imp 1376 1416
all 1417
all 1418
imp 1199 1419
all 1420
all 1421
all 1422
imp 824 1362
all 1424
all 1425
* 936 5
s 1427
= 562 1428
imp 1429 89
all 1430
imp 1431 89
* 1 1428
+ 1433 127
= 17 1434
imp 1435 89
all 1436
imp 1437 89
imp 1438 89
imp 1432 1439
imp 1440 89
imp 1441 89
imp 1426 1442
imp 1443 89
imp 1444 89
imp 1016 1445
imp 1446 89
imp 1447 89
all 1448
imp 1449 89
imp 1450 89
all 1451
imp 1452 89
imp 1126 1362
all 1454
all 1455
imp 1456 1161
imp 1457 89
imp 1458 89
imp 1016 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
imp 1464 89
all 1465
imp 1466 89
imp 1467 1208
imp 1453 1468
imp 132 1469
all 1470
all 1471
all 1472
all 1473
all 1474
= 216 364
imp 1476 89
all 1477
imp 1478 89
imp 1467 108
imp 1453 1480
imp 132 1481
imp 1479 1482
all 1483
all 1484
all 1485
all 1486
all 1487
= 1001 364
imp 1489 89
all 1490
imp 1491 89
imp 1467 186
imp 1453 1493
imp 986 1494
imp 1492 1495
all 1496
all 1497
all 1498
all 1499
all 1500
* 5 1000
s 1502
+ 1503 1
= 1504 1026
imp 1505 89
all 1506
imp 1507 89
+ 1031 1502
= 127 1509
imp 1510 89
all 1511
imp 1512 89
imp 1513 89
imp 1508 1514
imp 1515 89
imp 325 1516
imp 683 1517
all 1518
all 1519
+ 869 1
= 1521 666
imp 1522 89
all 1523
imp 1524 89
+ 671 283
= 17 1526
imp 1527 89
all 1528
imp 1529 89
imp 1530 89
imp 1525 1531
imp 1532 89
imp 1533 89
imp 1520 1534
imp 1535 89
imp 1536 89
imp 1016 1537
imp 1538 89
imp 1539 89
all 1540
imp 1541 89
imp 1542 89
all 1543
imp 1544 89
imp 225 229
imp 1545 1546
all 1547
all 1548
= 169 51
imp 1550 89
all 1551
imp 1552 89
imp 1553 1228
all 1554
all 1555
* 1000 5
s 1557
= 665 1558
imp 1559 89
all 1560
imp 1561 89
* 1 1558
+ 1563 112
= 17 1564
imp 1565 89
all 1566
imp 1567 89
imp 1568 89
imp 1562 1569
imp 1570 89
imp 1571 89
imp 1556 1572
imp 1573 89
imp 1574 89
imp 1016 1575
imp 1576 89
imp 1577 89
all 1578
imp 1579 89
imp 1580 89
all 1581
imp 1582 89
all 1583
= 169 1000
imp 1585 89
all 1586
imp 1587 89
imp 1588 1228
all 1589
all 1590
* 112 112
s 1592
+ 1593 1
s 1000
* 1595 5
s 1596
= 1594 1597
imp 1598 89
all 1599
imp 1600 89
* 1 1597
+ 1602 1592
= 17 1603
imp 1604 89
all 1605
imp 1606 89
imp 1607 89
imp 1601 1608
imp 1609 89
imp 1610 89
imp 1591 1611
imp 1612 89
imp 1613 89
imp 1016 1614
imp 1615 89
imp 1616 89
all 1617
imp 1618 89
imp 1619 89
all 1620
imp 1621 89
all 1622
= 1001 17
imp 1624 89
all 1625
imp 1626 89
= 1001 5
imp 1628 89
all 1629
imp 1630 89
imp 1627 1631
imp 1545 1632
all 1633
all 1634
= 5 0
= 1 17
imp 1636 1637
+ 70 5
= 1639 112
imp 1640 89
all 1641
imp 1642 89
imp 1643 89
imp 379 1644
imp 1645 89
imp 225 1646
imp 1647 89
imp 1638 1648
imp 1649 89
imp 225 379
imp 1650 1651
all 1652
all 1653
all 1654
imp 756 376
= 113 168
imp 1657 89
all 1658
imp 1659 89
imp 1660 191
imp 1661 89
imp 1656 1662
imp 1663 89
imp 1664 423
imp 493 1665
imp 768 1666
all 1667
all 1668
all 1669
all 1670
+ 69 1
= 1672 112
imp 1673 89
imp 423 1674
imp 1675 89
imp 1676 782
all 1677
all 1678
all 1679
all 1680
= 665 17
imp 1682 89
all 1683
imp 1684 89
imp 1685 1637
imp 1650 1686
all 1687
all 1688
all 1689
* 512 512
= 1001 1691
imp 1692 89
all 1693
imp 1694 89
+ 1000 112
* 364 364
= 1696 1697
imp 1695 1698
+ 1691 1
= 1700 1000
imp 1701 89
all 1702
imp 1703 89
= 112 0
imp 1704 1705
imp 1706 89
imp 1699 1707
imp 1708 89
+ 1000 17
= 1710 127
imp 1492 1711
+ 364 1
= 1713 1000
imp 1714 89
all 1715
imp 1716 89
imp 1717 750
imp 1718 89
imp 1712 1719
imp 1720 89
= 127 0
imp 1722 751
* 364 1
+ 1724 17
= 1725 127
imp 1726 89
all 1727
imp 1728 89
imp 1729 89
imp 511 1730
imp 1731 89
imp 1479 1732
imp 1733 89
imp 1723 1734
imp 1735 89
+ 1697 17
= 1 1737
imp 1722 1738
+ 1724 5
+ 1691 112
= 1740 1741
imp 1742 89
all 1743
imp 1744 89
imp 1745 89
imp 730 1746
imp 1747 89
imp 1479 1748
imp 1749 89
imp 1739 1750
imp 1751 89
imp 1752 104
imp 1736 1753
imp 1721 1754
imp 1709 1755
imp 1695 1756
imp 1492 1757
all 1758
all 1759
all 1760
all 1761
all 1762
all 1763
imp 1764 89
imp 1690 1765
imp 1766 89
imp 1767 89
imp 1671 1768
imp 1769 89
imp 1770 89
imp 1655 1771
imp 1772 89
imp 1773 89
imp 1635 1774
imp 1775 89
imp 1776 89
imp 1549 1777
imp 1778 89
imp 1779 89
imp 982 1780
imp 1781 89
hyp
mp 716 1783 1783
mp 982 1783 1783
mp 1549 1783 1783
mp 1635 1783 1783
mp 1655 1783 1783
mp 1671 1783 1783
mp 1690 1783 1783
mp 1764 1790 1783
intro 1791
mp 1767 1789 1792
intro 1793
mp 1770 1788 1794
intro 1795
mp 1773 1787 1796
intro 1797
mp 1776 1786 1798
intro 1799
mp 1779 1785 1800
intro 1801
mp 1782 1784 1802
intro 1803
intro 1804
mp 1733 1783 1783
intro 1806
intro 1807
mp 1735 1783 1808
intro 1809
dne 1810
= 216 1000
imp 1812 89
all 1813
imp 1814 89
imp 1631 229
imp 1815 1816
imp 108 229
imp 225 1818
all 1819
spec 125 51 1783
spec 1820 1000 1821
spec 1817 127 1822
spec 220 51 1783
mp 1815 1823 1824
mp 1492 1825 1783
mp 1479 1811 1826
mp 1729 1783 1783
intro 1828
intro 1829
mp 1731 1827 1830
intro 1831
dne 1832
= 364 0
= 5 1741
imp 1834 1835
= 216 512
imp 1837 89
all 1838
imp 1839 89
* 512 1
+ 1841 17
* 519 519
+ 1843 127
= 1842 1844
imp 1845 89
all 1846
imp 1847 89
imp 1848 89
imp 683 1849
imp 1850 89
imp 1840 1851
imp 1852 89
imp 1836 1853
imp 1854 89
= 17 1741
imp 1834 1856
= 665 512
imp 1858 89
all 1859
imp 1860 89
+ 1841 112
= 1862 1844
imp 1863 89
all 1864
imp 1865 89
imp 1866 89
imp 1861 1867
imp 1868 89
imp 1840 1869
imp 1870 89
imp 1857 1871
imp 1872 89
= 512 0
= 112 1844
imp 1874 1875
= 216 519
imp 1877 89
all 1878
imp 1879 89
= 562 519
imp 1881 89
all 1882
imp 1883 89
* 519 1
+ 1885 127
* 690 690
+ 1887 364
= 1886 1888
imp 1889 89
all 1890
imp 1891 89
imp 1892 89
imp 1884 1893
imp 1894 89
imp 1880 1895
imp 1896 89
imp 1876 1897
imp 1898 89
= 1 1844
imp 1874 1900
= 7 519
imp 1902 89
all 1903
imp 1904 89
+ 1885 5
= 1906 1888
imp 1907 89
all 1908
imp 1909 89
imp 1910 89
imp 1905 1911
imp 1912 89
imp 1880 1913
imp 1914 89
imp 1901 1915
imp 1916 89
= 112 1
imp 1917 1918
imp 1899 1919
= 5 1888
imp 842 1921
+ 854 17
* 789 789
+ 1924 512
= 1923 1925
imp 1926 89
all 1927
imp 1928 89
imp 1929 89
imp 824 1930
imp 1931 89
imp 849 1932
imp 1933 89
imp 1922 1934
imp 1935 89
= 1 1888
imp 842 1937
= 855 1925
imp 1939 89
all 1940
imp 1941 89
imp 1942 89
imp 853 1943
imp 1944 89
imp 849 1945
imp 1946 89
imp 1938 1947
imp 1948 89
imp 1949 104
imp 1936 1950
all 1951
= 5 1925
imp 750 1953
* 796 796
+ 1955 519
= 757 1956
imp 1957 89
all 1958
imp 1959 89
imp 1960 89
imp 756 1961
imp 1962 89
imp 493 1963
imp 1964 89
imp 1954 1965
imp 1966 89
= 1 1925
imp 750 1968
= 771 1956
imp 1970 89
all 1971
imp 1972 89
imp 1973 89
imp 423 1974
imp 1975 89
imp 493 1976
imp 1977 89
imp 1969 1978
imp 1979 89
imp 1980 104
imp 1967 1981
all 1982
all 1983
spec 787 1741 1783
spec 1984 364 1985
spec 1952 17 1986
spec 1920 5 1987
* 364 193
+ 1989 17
= 1990 1741
imp 1991 89
imp 1861 1992
imp 1993 89
* 512 6
+ 1995 1
= 1996 1844
imp 1997 89
imp 1905 1998
imp 1999 89
imp 2000 1917
* 519 5
+ 2002 1
= 2003 1888
imp 2004 89
imp 853 2005
imp 2006 89
imp 2007 1949
all 2008
= 1672 1925
imp 2010 89
imp 423 2011
imp 2012 89
imp 2013 1980
all 2014
all 2015
spec 1680 1741 1783
spec 2016 364 2017
spec 2009 193 2018
spec 2001 17 2019
= 1862 364
imp 2021 89
all 2022
imp 2023 89
imp 2024 89
imp 1861 2025
= 17 127
imp 1834 2027
imp 2026 89
imp 1840 2029
imp 2030 89
imp 2028 2031
mp 2030 1783 1783
intro 2033
intro 2034
mp 2032 1783 2035
intro 2036
dne 2037
= 1001 512
imp 2039 89
all 2040
imp 2041 89
spec 1817 364 1822
mp 1815 2043 1824
mp 2042 2044 1783
mp 1840 2038 2045
mp 1861 1783 1783
intro 2047
intro 2048
mp 2026 2046 2049
intro 2050
dne 2051
mp 1861 1783 2052
+ 1995 112
= 2054 1
+ 364 1725
* 512 5
+ 2057 112
+ 512 2058
= 2059 1
+ 364 127
+ 512 364
= 2062 1
+ 1696 127
+ 1000 127
+ 2065 364
= 2066 1
+ 2065 112
+ 1 127
= 2069 1844
+ 1000 364
= 1 2071
= 1001 1843
imp 2073 89
all 2074
imp 2075 89
= 2065 1691
imp 2076 2077
+ 1843 1
= 2079 1000
imp 2080 89
all 2081
imp 2082 89
imp 2083 1722
imp 2084 89
imp 2078 2085
mp 2078 1783 1783
intro 2087
intro 2088
mp 2086 1783 2089
intro 2090
dne 2091
mp 2076 2092 1783
refl 2065
law 2094
subst 2072 2065 1691 2093 2095
refl 1741
law 2097
subst 2070 1691 2065 2096 2098
+ 112 127
+ 51 2100
+ 51 2101
+ 2071 127
= 1 2103
= 2103 1
+ 51 127
+ 51 2106
+ 2107 112
+ 51 364
+ 51 2109
+ 2110 127
= 2111 1
+ 2106 112
+ 51 2113
+ 2109 127
+ 51 2115
= 2116 216
= 2115 1
+ 127 112
+ 51 2119
+ 51 2061
= 2121 216
+ 1 364
= 1713 2123
spec 15 127 1783
spec 2124 112 2125
refl 2120
law 2127
subst 2122 2119 2100 2126 2128
+ 2109 1
+ 51 1713
= 2130 2131
+ 51 5
+ 2133 1
+ 51 8
= 2134 2135
all 2136
spec 23 51 1783
spec 2137 127 2138
spec 2132 112 2139
subst 2118 2120 2101 2129 2140
refl 2114
law 2142
subst 2117 2113 2101 2141 2143
+ 2110 1
+ 51 2130
= 2145 2146
spec 2137 2106 2138
spec 2147 112 2148
subst 2112 2114 2102 2144 2149
= 2103 2069
= 2071 1
+ 51 51
+ 2153 127
+ 2153 1
+ 51 216
= 2155 2156
spec 2137 51 2138
spec 2157 127 2158
= 2071 2123
= 1 2153
= 2153 1
+ 51 0
s 2163
= 2164 193
add0 51
law 2166
refl 2164
law 2168
subst 2165 2163 51 2167 2169
addS 51 0
law 2171
subst 2162 2164 1000 2170 2172
refl 2153
law 2174
subst 2161 2153 1000 2173 2175
subst 2160 1000 2153 2176 2095
subst 2152 2154 2107 2159 2177
refl 2068
law 2179
subst 2151 2065 2107 2178 2180
subst 2105 2108 2102 2150 2181
subst 2104 2068 2102 2182 2180
+ 51 112
+ 51 2184
+ 2185 127
+ 2107 364
= 2187 1
+ 2184 127
+ 51 2189
+ 2106 364
+ 51 2191
= 2192 216
+ 2106 1
+ 51 128
= 2194 2195
spec 2137 112 2138
spec 2196 127 2197
refl 2190
law 2199
subst 2193 2189 2101 2198 2200
+ 2107 1
+ 51 2194
= 2202 2203
spec 2137 2184 2138
spec 2204 127 2205
subst 2188 2190 2102 2201 2206
= 2066 2123
= 2065 1
+ 2153 112
spec 2157 112 2158
= 2065 2069
refl 1696
law 2213
subst 2212 1000 2153 2176 2214
subst 2209 2210 2185 2211 2215
refl 2064
law 2217
subst 2208 1696 2185 2216 2218
subst 2067 2186 2102 2207 2219
subst 2067 2102 2068 2183 2220
subst 2067 2068 1741 2099 2221
= 2123 2066
= 1 512
= 1 2065
= 1696 364
imp 2042 2226
+ 512 1
= 2228 1000
imp 2229 89
all 2230
imp 2231 89
imp 2232 1705
imp 2233 89
imp 2227 2234
mp 2227 1783 1783
intro 2236
intro 2237
mp 2235 1783 2238
intro 2239
dne 2240
mp 2042 2241 1783
subst 2225 1696 364 2242 2214
refl 364
law 2244
subst 2224 364 1696 2243 2245
subst 2223 1696 364 2246 2218
subst 2063 2064 1741 2222 2247
= 2228 2062
= 1 2058
refl 1725
law 2251
subst 2250 1725 127 1783 2252
refl 2061
law 2254
subst 2249 127 1725 2253 2255
subst 2060 2061 1741 2248 2256
* 1 364
+ 17 364
+ 2258 2259
= 1 2059
+ 2258 17
+ 364 2262
+ 1021 112
+ 512 2264
= 2265 1
+ 364 17
+ 2258 2267
+ 512 112
+ 1021 2269
+ 1021 1
= 2270 2271
+ 1 512
= 2228 2273
spec 15 364 1783
spec 2274 17 2275
refl 2268
law 2277
subst 2272 2267 2259 2276 2278
+ 512 2271
+ 1021 2228
= 2280 2281
+ 519 8
+ 519 1
+ 5 2284
= 2283 2285
all 2286
spec 34 364 1783
spec 2287 2258 2288
spec 2282 17 2289
subst 2266 2268 2260 2279 2290
= 2059 2228
+ 1 112
= 2058 2293
* 1 512
= 1841 2295
spec 66 364 1783
spec 2296 1 2297
subst 2294 1724 2258 2298 2252
refl 2056
law 2300
subst 2292 1725 2262 2299 2301
subst 2060 2263 2260 2291 2302
subst 2261 2056 2260 2303 2301
+ 2258 364
+ 2305 17
+ 1021 512
+ 2307 112
= 2308 1
+ 2307 1
= 2310 2281
* 17 519
+ 2312 5
+ 2313 1
+ 2312 8
= 2314 2315
all 2316
spec 23 2258 1783
spec 2317 364 2318
spec 2311 17 2319
subst 2309 2268 2260 2279 2320
= 2054 2293
= 1995 1
* 364 216
* 512 2133
= 2325 1
+ 364 2258
spec 2274 2258 2275
* 364 51
+ 2329 1724
* 512 51
+ 2331 2057
= 2332 1
+ 364 1724
+ 512 2057
= 2335 2228
refl 2334
law 2337
subst 2336 1724 2258 2298 2338
+ 1 2057
= 2332 2340
spec 53 364 1783
refl 2330
law 2343
subst 2341 2329 364 2342 2344
subst 2333 2334 2327 2339 2345
* 512 216
+ 2331 1841
= 2347 2348
* 519 8
+ 2002 1885
= 2350 2351
all 2352
spec 74 364 1783
spec 2353 51 2354
spec 2349 1 2355
subst 2326 2330 2327 2346 2356
subst 2326 2327 2305 2328 2357
= 1995 1841
= 6 1
+ 1 51
spec 15 1 1783
spec 14 51 2362
+ 5 51
= 1 2364
= 2364 1
+ 1 0
s 2367
+ 5 0
s 2369
= 2370 193
add0 1
law 2372
refl 2368
law 2374
subst 2371 2367 1 2373 2375
addS 1 0
law 2377
subst 2366 2368 193 2376 2378
refl 2361
law 2380
subst 2365 2361 193 2379 2381
subst 2360 2361 216 2363 2382
refl 1989
law 2384
subst 2359 193 216 2383 2385
subst 2323 2324 2305 2358 2386
refl 1990
law 2388
subst 2322 1989 2305 2387 2389
subst 2055 2306 2260 2321 2390
subst 2055 2260 2056 2304 2391
subst 2055 2056 1741 2257 2392
mp 1991 2053 2393
intro 2394
mp 1994 2020 2395
mp 1873 1988 2396
mp 1855 2397 1783
mp 37 1783 2398
intro 2399
gen 2400
mp 1728 1833 2401
intro 2402
dne 2403
intro 2404
intro 2405
intro 2406
intro 2407
intro 2408
intro 2409
gen 2410
gen 2411
gen 2412
gen 2413
gen 2414
gen 2415
mp 1764 1805 2416
intro 2417
= 17 17
imp 1636 2419
+ 70 112
= 2421 112
imp 2422 89
all 2423
imp 2424 89
imp 2425 89
imp 1685 2426
imp 2427 89
imp 225 2428
imp 2429 89
imp 2420 2430
imp 2431 89
= 5 127
imp 1705 2433
= 169 127
imp 2435 89
all 2436
imp 2437 89
* 127 1
+ 2439 17
= 2440 364
imp 2441 89
all 2442
imp 2443 89
imp 2444 89
imp 2438 2445
imp 2446 89
imp 359 2447
imp 2448 89
imp 2434 2449
imp 2450 89
= 1 127
imp 1705 2452
= 7 127
imp 2454 89
all 2455
imp 2456 89
+ 2439 5
= 2458 364
imp 2459 89
all 2460
imp 2461 89
imp 2462 89
imp 2457 2463
imp 2464 89
imp 359 2465
imp 2466 89
imp 2453 2467
imp 2468 89
imp 2469 104
imp 2451 2470
all 2471
= 5 364
imp 750 2473
= 757 512
imp 2475 89
all 2476
imp 2477 89
imp 2478 89
imp 756 2479
imp 2480 89
imp 493 2481
imp 2482 89
imp 2474 2483
imp 2484 89
= 1 364
imp 750 2486
= 771 512
imp 2488 89
all 2489
imp 2490 89
imp 2491 89
imp 423 2492
imp 2493 89
imp 493 2494
imp 2495 89
imp 2487 2496
imp 2497 89
imp 2498 104
imp 2485 2499
all 2500
all 2501
spec 787 17 1783
spec 2502 5 2503
spec 2472 1 2504
spec 784 17 2505
mp 1650 2506 1783
* 5 0
+ 2508 17
= 2509 17
imp 2510 89
imp 1685 2511
imp 2512 89
* 17 0
+ 2514 1
= 2515 112
imp 2516 89
imp 423 2517
imp 2518 89
imp 2519 782
+ 148 1
= 2521 127
imp 2522 89
imp 2457 2523
imp 2524 89
imp 2525 2469
all 2526
= 1672 364
imp 2528 89
imp 423 2529
imp 2530 89
imp 2531 2498
all 2532
all 2533
spec 1680 17 1783
spec 2534 5 2535
spec 2527 0 2536
spec 2520 17 2537
mp 1685 1783 1783
+ 2514 112
= 2540 1
+ 0 17
spec 3 17 1783
= 2540 2293
mul0 5
law 2545
refl 2509
law 2547
subst 2544 2508 0 2546 2548
subst 2541 2542 17 2543 2549
mp 2510 2539 2550
intro 2551
mp 2513 2538 2552
mp 2432 2507 2553
intro 2554
intro 2555
gen 2556
gen 2557
gen 2558
mp 1690 2418 2559
intro 2560
= 0 17
= 0 1
imp 2563 89
imp 229 2564
spec 189 0 1783
spec 2565 17 2566
= 216 168
imp 2568 89
all 2569
imp 2570 89
imp 186 229
imp 2571 2572
spec 1820 193 1821
spec 2573 17 2574
imp 97 220
spec 175 0 1783
spec 2576 1 2577
spec 97 1 1783
mp 97 2578 2579
mp 220 2575 2580
mp 423 1783 1783
intro 2582
intro 2583
mp 1675 1783 2584
intro 2585
dne 2586
mp 423 2581 2587
mp 493 2567 2588
refl 17
law 2590
subst 769 17 0 1783 2591
mp 2562 2589 2592
intro 2593
dne 2594
intro 2595
mp 770 1783 2596
mp 423 1783 2587
spec 773 5 1783
mp 1673 1783 1783
intro 2600
intro 2601
mp 1675 1783 2602
intro 2603
dne 2604
mp 1673 2599 2605
intro 2606
mp 775 2598 2607
intro 2608
intro 2609
mp 779 2597 2610
intro 2611
intro 2612
gen 2613
gen 2614
gen 2615
gen 2616
mp 1681 2561 2617
intro 2618
+ 193 5
= 2620 17
spec 421 5 1783
+ 6 17
= 2623 1
mp 1656 1783 1783
intro 2625
intro 2626
mp 1663 1783 2627
intro 2628
dne 2629
mp 765 1783 1783
intro 2631
intro 2632
mp 767 1783 2633
intro 2634
dne 2635
mp 493 2636 1783
mp 756 1783 1783
intro 2638
intro 2639
mp 763 2637 2640
intro 2641
dne 2642
mp 756 2630 2643
+ 51 13
+ 168 5
= 1 2646
= 2646 1
+ 51 17
+ 2649 5
= 2650 1
+ 51 18
= 2652 216
= 25 42
spec 15 5 1783
spec 2654 1 2655
refl 2135
law 2657
subst 2653 8 13 2656 2658
+ 2649 1
+ 51 25
= 2660 2661
spec 2137 5 2138
spec 2662 1 2663
subst 2651 2135 2645 2659 2664
= 2646 13
= 168 1
spec 2654 51 2655
+ 17 51
= 1 2669
= 2669 1
+ 17 0
s 2672
= 2673 193
add0 5
law 2675
refl 2370
law 2677
subst 2674 2369 5 2676 2678
addS 5 0
law 2680
subst 2671 2370 6 2679 2681
refl 2364
law 2683
subst 2670 2364 6 2682 2684
subst 2667 2364 2133 2668 2685
refl 7
law 2687
subst 2666 6 2133 2686 2688
subst 2648 2134 2645 2665 2689
subst 2647 7 2645 2690 2688
+ 216 5
spec 2137 1 2138
spec 2136 5 2693
= 2623 42
refl 2620
law 2696
subst 2695 193 216 2383 2697
subst 2624 2692 2645 2694 2698
subst 2624 2645 7 2691 2699
subst 2624 7 17 2644 2700
mp 2621 2622 2701
intro 2702
intro 2703
intro 2704
intro 2705
gen 2706
gen 2707
gen 2708
gen 2709
mp 1671 2619 2710
intro 2711
mp 1647 1783 1783
intro 2713
intro 2714
mp 1649 1783 2715
intro 2716
dne 2717
mp 225 2718 1783
mp 379 1783 1783
intro 2720
intro 2721
mp 1645 2719 2722
intro 2723
dne 2724
intro 2725
intro 2726
gen 2727
gen 2728
gen 2729
mp 1655 2712 2730
intro 2731
+ 1595 1
= 2733 5
imp 2734 89
all 2735
imp 2736 89
= 1001 1595
imp 2738 89
all 2739
imp 2740 89
imp 2737 1631
imp 2741 2742
imp 108 1631
imp 1627 2744
all 2745
spec 125 1000 1783
spec 2746 1595 2747
spec 2743 1 2748
+ 1000 51
= 2750 1595
spec 2739 51 1783
= 2750 1
+ 51 2153
= 1 1595
= 1595 1
+ 2153 51
spec 2157 51 2158
s 2153
= 1 2757
= 2757 1
+ 2153 0
s 2762
= 2763 193
add0 2153
law 2765
refl 2763
law 2767
subst 2764 2762 2153 2766 2768
addS 2153 0
law 2770
subst 2761 2763 2759 2769 2771
refl 2757
law 2773
subst 2760 2757 2759 2772 2774
= 1595 193
refl 1595
law 2777
subst 2776 1000 2153 2176 2778
subst 2756 2759 2757 2775 2779
subst 2756 2757 2754 2758 2780
subst 2755 1595 2754 2781 2778
= 2750 2361
refl 2750
law 2784
subst 2783 1000 2153 2176 2785
subst 2753 2757 2754 2758 2786
subst 2753 2754 1595 2782 2787
mp 2751 2752 2788
intro 2789
mp 2741 2749 2790
s 1595
+ 2792 1
= 2793 6
imp 2794 89
all 2795
imp 2796 89
imp 2797 2737
spec 252 1595 1783
spec 2798 1 2799
imp 1588 1517
all 2801
all 2802
s 2792
+ 2804 1
= 2805 1597
imp 2806 89
all 2807
imp 2808 89
+ 1602 2792
= 17 2810
imp 2811 89
all 2812
imp 2813 89
imp 2814 89
imp 2809 2815
imp 2816 89
imp 2817 89
imp 2803 2818
imp 2819 89
imp 2820 89
imp 1016 2821
imp 2822 89
imp 2823 89
all 2824
imp 2825 89
imp 2826 89
all 2827
imp 2828 89
= 1001 112
imp 2830 89
all 2831
imp 2832 89
imp 1126 1517
all 2834
all 2835
imp 2836 1161
imp 2837 89
imp 2838 89
imp 1016 2839
imp 2840 89
imp 2841 89
all 2842
imp 2843 89
imp 2844 89
all 2845
imp 2846 89
= 2793 5
imp 2848 89
all 2849
imp 2850 89
imp 2847 2851
imp 2829 2852
imp 2833 2853
imp 1815 2854
= 1001 127
imp 2856 89
all 2857
imp 2858 89
= 562 1597
imp 2860 89
all 2861
imp 2862 89
+ 1602 127
= 17 2864
imp 2865 89
all 2866
imp 2867 89
imp 2868 89
imp 2863 2869
imp 2870 89
imp 2871 89
imp 2803 2872
imp 2873 89
imp 2874 89
imp 1016 2875
imp 2876 89
imp 2877 89
all 2878
imp 2879 89
imp 2880 89
all 2881
imp 2882 89
imp 824 1517
all 2884
all 2885
= 665 1428
imp 2887 89
all 2888
imp 2889 89
+ 1433 112
= 17 2891
imp 2892 89
all 2893
imp 2894 89
imp 2895 89
imp 2890 2896
imp 2897 89
imp 2898 89
imp 2886 2899
imp 2900 89
imp 2901 89
imp 1016 2902
imp 2903 89
imp 2904 89
all 2905
imp 2906 89
imp 2907 89
all 2908
imp 2909 89
imp 2910 108
imp 2883 2911
imp 2859 2912
imp 1815 2913
all 2914
imp 2847 108
imp 2883 2916
imp 2833 2917
imp 1815 2918
all 2919
all 2920
imp 2886 1442
imp 2922 89
imp 2923 89
imp 1016 2924
imp 2925 89
imp 2926 89
all 2927
imp 2928 89
imp 2929 89
all 2930
imp 2931 89
imp 2932 2916
imp 132 2933
imp 1815 2934
all 2935
all 2936
all 2937
spec 1487 1000 1783
spec 2938 1000 2939
spec 2921 5 2940
spec 2915 2792 2941
spec 2855 193 2942
mp 1815 2943 1824
mp 1627 2944 1783
= 665 1597
imp 2946 89
all 2947
imp 2948 89
+ 1602 112
= 17 2950
imp 2951 89
all 2952
imp 2953 89
imp 2954 89
imp 2949 2955
imp 2956 89
imp 2957 89
imp 2803 2958
imp 2959 89
imp 2960 89
imp 1016 2961
imp 2962 89
imp 2963 89
all 2964
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
* 1000 1000
= 2970 1
+ 51 2754
= 1 2792
= 2792 1
+ 2754 51
= 2975 1
+ 51 2757
= 2977 216
refl 2977
law 2979
subst 2978 2757 2754 2758 2980
+ 2754 1
+ 51 2155
= 2982 2983
spec 2137 2153 2138
spec 2984 51 2985
subst 2976 2977 2972 2981 2986
s 2754
= 1 2975
+ 2754 0
s 2990
= 2991 193
add0 2754
law 2993
refl 2991
law 2995
subst 2992 2990 2754 2994 2996
addS 2754 0
law 2998
subst 2976 2991 2988 2997 2999
refl 2975
law 3001
subst 2989 2975 2988 3000 3002
= 2792 193
refl 2792
law 3005
subst 3004 1595 2754 2781 3006
subst 2974 2988 2975 3003 3007
subst 2974 2975 2972 2987 3008
subst 2973 2792 2972 3009 3006
* 2153 2153
= 3011 1
+ 2153 2153
spec 2157 2153 2158
* 51 2153
+ 3015 3015
= 3016 1
+ 2153 3015
= 3018 2155
= 3015 1
* 51 51
+ 3021 3021
= 3022 1
+ 51 3021
= 3024 216
spec 56 51 1783
refl 3024
law 3027
subst 3025 3021 51 3026 3028
+ 1 3021
= 3022 3030
refl 3022
law 3032
subst 3031 3021 51 3026 3033
subst 3023 3024 2153 3029 3034
* 51 216
+ 3021 55
= 3036 3037
* 51 8
+ 1002 55
= 3039 3040
all 3041
spec 74 51 1783
spec 3042 51 3043
spec 3038 51 3044
subst 3020 3022 2153 3035 3045
refl 3018
law 3047
subst 3019 3015 2153 3046 3048
+ 1 3015
= 3016 3050
refl 3016
law 3052
subst 3051 3015 2153 3046 3053
subst 3017 3018 3013 3049 3054
* 2153 1
+ 55 55
= 3056 3057
* 2133 1
+ 55 59
= 3059 3060
all 3061
spec 80 51 1783
spec 3062 51 3063
spec 3058 2153 3064
subst 3012 3016 3013 3055 3065
subst 3012 3013 2972 3014 3066
* 2153 1000
= 3068 3056
refl 3068
law 3070
subst 3069 1000 2153 2176 3071
* 1 1000
= 2970 3073
refl 2970
law 3075
subst 3074 1000 2153 2176 3076
subst 2971 3068 3011 3072 3077
subst 2971 3011 2972 3067 3078
subst 2971 2972 2792 3010 3079
spec 1622 1000 1783
subst 2969 2970 2792 3080 3081
mp 2829 2945 3082
mp 1545 3083 1783
mp 2797 2800 3084
mp 2737 2791 3085
intro 3086
intro 3087
gen 3088
gen 3089
mp 1635 2732 3090
intro 3091
imp 1553 1040
all 3093
all 3094
imp 3095 1572
imp 3096 89
imp 3097 89
imp 1016 3098
imp 3099 89
imp 3100 89
all 3101
imp 3102 89
imp 3103 89
all 3104
imp 3105 89
imp 1588 1040
all 3107
all 3108
* 112 127
s 3110
+ 3111 1
= 3112 1597
imp 3113 89
all 3114
imp 3115 89
+ 1602 3110
= 17 3117
imp 3118 89
all 3119
imp 3120 89
imp 3121 89
imp 3116 3122
imp 3123 89
imp 3124 89
imp 3109 3125
imp 3126 89
imp 3127 89
imp 1016 3128
imp 3129 89
imp 3130 89
all 3131
imp 3132 89
imp 3133 89
all 3134
imp 3135 89
imp 3106 3136
spec 1310 1 1783
spec 1309 51 3138
spec 3137 1 3139
spec 1583 1 1783
mp 1583 3140 3141
gen 3142
mp 1623 3092 3143
intro 3144
spec 56 1 1783
= 3112 1558
imp 3147 89
all 3148
imp 3149 89
+ 1563 3110
= 17 3151
imp 3152 89
all 3153
imp 3154 89
imp 3155 89
imp 3150 3156
imp 3157 89
imp 3158 89
imp 3095 3159
imp 3160 89
imp 3161 89
imp 1016 3162
imp 3163 89
imp 3164 89
all 3165
imp 3166 89
imp 3167 89
all 3168
imp 3169 89
imp 1067 3170
spec 1309 0 3138
spec 3171 51 3172
spec 1243 1 1783
mp 1243 3173 3174
subst 3106 55 1 3146 3175
gen 3176
mp 1584 3145 3177
intro 3178
= 1001 6
imp 3180 89
all 3181
imp 3182 89
imp 3183 229
spec 252 51 1783
spec 3184 1 3185
imp 1020 1517
all 3187
all 3188
imp 3189 1232
imp 3190 89
imp 3191 89
imp 1016 3192
imp 3193 89
imp 3194 89
all 3195
imp 3196 89
imp 3197 89
all 3198
imp 3199 89
= 1001 1000
imp 3201 89
all 3202
imp 3203 89
imp 2847 1631
imp 3200 3205
imp 493 3206
imp 3204 3207
= 562 1003
imp 3209 89
all 3210
imp 3211 89
+ 1008 127
= 17 3213
imp 3214 89
all 3215
imp 3216 89
imp 3217 89
imp 3212 3218
imp 3219 89
imp 3220 89
imp 3189 3221
imp 3222 89
imp 3223 89
imp 1016 3224
imp 3225 89
imp 3226 89
all 3227
imp 3228 89
imp 3229 89
all 3230
imp 3231 89
imp 2910 186
imp 3232 3233
imp 359 3234
imp 3204 3235
all 3236
imp 2847 186
imp 3232 3238
imp 493 3239
imp 3204 3240
all 3241
all 3242
imp 2932 3238
imp 986 3244
imp 3204 3245
all 3246
all 3247
all 3248
spec 1500 1000 1783
spec 3249 0 3250
spec 3243 5 3251
spec 3237 51 3252
spec 3208 193 3253
spec 92 1000 1783
mp 3204 3254 3255
mp 225 3256 1783
spec 1243 1000 1783
mp 3200 3257 3258
mp 1545 3259 1783
mp 3183 3186 3260
intro 3261
intro 3262
gen 3263
gen 3264
mp 1549 3179 3265
intro 3266
* 17 364
+ 3268 1
= 3269 5
imp 3270 89
all 3271
imp 3272 89
= 169 3268
imp 3274 89
all 3275
imp 3276 89
* 112 512
= 665 3278
imp 3279 89
all 3280
imp 3281 89
+ 3278 1
= 3283 5
imp 3284 89
all 3285
imp 3286 89
= 665 5
imp 3288 89
all 3289
imp 3290 89
imp 3287 3291
imp 3282 3292
= 562 17
imp 3294 89
all 3295
imp 3296 89
= 562 5
imp 3298 89
all 3299
imp 3300 89
imp 108 3301
imp 3297 3302
all 3303
* 5 127
spec 125 6 1783
spec 3304 3305 3306
spec 3293 1 3307
* 51 17
s 3309
+ 3310 1
= 3311 3268
imp 3312 89
all 3313
imp 3314 89
= 169 3310
imp 3316 89
all 3317
imp 3318 89
* 51 112
s 3320
= 665 3321
imp 3322 89
all 3323
imp 3324 89
+ 3321 1
= 3326 5
imp 3327 89
all 3328
imp 3329 89
imp 3330 3291
imp 3325 3331
spec 3304 1003 3306
spec 3332 3305 3333
= 6 1003
imp 2667 3291
spec 110 6 1783
spec 3336 1003 3337
= 1 3310
= 3310 1
= 3310 193
spec 56 5 1783
refl 1003
law 3343
subst 3341 1002 5 3342 3344
subst 3340 6 2364 2685 3345
subst 3340 2364 2133 2668 3346
subst 3339 1003 2133 3347 3344
subst 2667 2133 1003 3348 2686
mp 3335 3338 3349
mp 3319 3334 3350
* 364 17
+ 3352 1
= 3353 3268
imp 3354 89
all 3355
imp 3356 89
= 3311 3352
imp 3358 89
all 3359
imp 3360 89
* 512 112
= 3326 3362
imp 3363 89
all 3364
imp 3365 89
+ 3362 1
= 3367 5
imp 3368 89
all 3369
imp 3370 89
imp 3371 3330
imp 3366 3372
* 51 127
s 3374
+ 3375 1
= 3376 17
imp 3377 89
all 3378
imp 3379 89
= 3376 5
imp 3381 89
all 3382
imp 3383 89
imp 108 3384
imp 3380 3385
all 3386
spec 125 1003 1783
spec 3387 731 3388
spec 3373 3305 3389
= 25 17
imp 3391 89
all 3392
imp 3393 89
= 3326 2057
imp 3395 89
all 3396
imp 3397 89
imp 121 3398
imp 493 3399
imp 2042 3400
= 1001 519
imp 3402 89
all 3403
imp 3404 89
= 3311 2002
imp 3406 89
all 3407
imp 3408 89
imp 108 3409
imp 225 3410
imp 3405 3411
all 3412
= 3311 148
imp 3414 89
all 3415
imp 3416 89
imp 108 3417
imp 225 3418
imp 2833 3419
all 3420
all 3421
spec 998 51 1783
spec 3422 127 3423
spec 3413 5 3424
spec 3401 5 3425
mp 1492 3426 1783
= 169 789
imp 3428 89
all 3429
imp 3430 89
* 5 796
s 3432
+ 3433 1
= 3434 1026
imp 3435 89
all 3436
imp 3437 89
+ 1031 3432
= 127 3439
imp 3440 89
all 3441
imp 3442 89
imp 3443 89
imp 3438 3444
imp 3445 89
imp 325 3446
imp 3431 3447
all 3448
all 3449
s 519
* 3451 5
s 3452
= 665 3453
imp 3454 89
all 3455
imp 3456 89
* 1 3453
+ 3458 112
= 17 3459
imp 3460 89
all 3461
imp 3462 89
imp 3463 89
imp 3457 3464
imp 3465 89
imp 3466 89
imp 3450 3467
imp 3468 89
imp 3469 89
imp 1016 3470
imp 3471 89
imp 3472 89
all 3473
imp 3474 89
imp 3475 89
all 3476
imp 3477 89
imp 3478 229
* 5 825
s 3480
+ 3481 1
= 3482 1026
imp 3483 89
all 3484
imp 3485 89
+ 1031 3480
= 127 3487
imp 3488 89
all 3489
imp 3490 89
imp 3491 89
imp 3486 3492
imp 3493 89
imp 325 3494
imp 683 3495
all 3496
all 3497
imp 3498 1188
imp 3499 89
imp 3500 89
imp 1016 3501
imp 3502 89
imp 3503 89
all 3504
imp 3505 89
imp 3506 89
all 3507
imp 3508 89
imp 3509 229
all 3510
spec 1203 127 1783
spec 102 51 1783
mp 1815 1823 3513
mp 1492 3514 1783
mp 1479 3512 3515
spec 3511 112 3516
spec 3479 5 3517
mp 1453 3518 1783
mp 225 3427 3519
spec 92 5 1783
mp 3394 3520 3521
mp 3361 3390 3522
= 731 3305
= 3352 1
imp 3525 3371
spec 110 731 1783
spec 3526 3305 3527
= 1724 2258
spec 66 127 1783
spec 3529 5 3530
mp 3524 3528 3531
mp 3357 3523 3532
mp 3315 3351 3533
mp 3277 3308 3534
s 690
= 169 3536
imp 3537 89
all 3538
imp 3539 89
imp 3540 1362
all 3541
all 3542
* 127 519
s 3544
+ 3545 1
s 936
* 3547 5
s 3548
= 3546 3549
imp 3550 89
all 3551
imp 3552 89
* 1 3549
+ 3554 3544
= 17 3555
imp 3556 89
all 3557
imp 3558 89
imp 3559 89
imp 3553 3560
imp 3561 89
imp 3562 89
imp 3543 3563
imp 3564 89
imp 3565 89
imp 1016 3566
imp 3567 89
imp 3568 89
all 3569
imp 3570 89
imp 3571 89
all 3572
imp 3573 89
+ 563 1
= 3575 127
imp 3576 89
all 3577
imp 3578 89
s 789
= 169 3580
imp 3581 89
all 3582
imp 3583 89
imp 3584 3447
all 3585
all 3586
* 364 690
s 3588
+ 3589 1
s 3451
* 3591 5
s 3592
= 3590 3593
imp 3594 89
all 3595
imp 3596 89
* 1 3593
+ 3598 3588
= 17 3599
imp 3600 89
all 3601
imp 3602 89
imp 3603 89
imp 3597 3604
imp 3605 89
imp 3606 89
imp 3587 3607
imp 3608 89
imp 3609 89
imp 1016 3610
imp 3611 89
imp 3612 89
all 3613
imp 3614 89
imp 3615 89
all 3616
imp 3617 89
imp 824 3447
all 3619
all 3620
imp 3621 2899
imp 3622 89
imp 3623 89
imp 1016 3624
imp 3625 89
imp 3626 89
all 3627
imp 3628 89
imp 3629 89
all 3630
imp 3631 89
imp 3632 3287
imp 3618 3633
imp 3579 3634
imp 1840 3635
+ 936 1
= 3637 364
imp 3638 89
all 3639
imp 3640 89
s 796
= 169 3642
imp 3643 89
all 3644
imp 3645 89
imp 3646 3495
all 3647
all 3648
s 3536
* 3650 5
s 3651
= 562 3652
imp 3653 89
all 3654
imp 3655 89
* 1 3652
+ 3657 127
= 17 3658
imp 3659 89
all 3660
imp 3661 89
imp 3662 89
imp 3656 3663
imp 3664 89
imp 3665 89
imp 3649 3666
imp 3667 89
imp 3668 89
imp 1016 3669
imp 3670 89
imp 3671 89
all 3672
imp 3673 89
imp 3674 89
all 3675
imp 3676 89
imp 3431 3495
all 3678
all 3679
imp 3680 3467
imp 3681 89
imp 3682 89
imp 1016 3683
imp 3684 89
imp 3685 89
all 3686
imp 3687 89
imp 3688 89
all 3689
imp 3690 89
imp 3691 108
imp 3677 3692
imp 3641 3693
imp 1880 3694
all 3695
+ 3451 1
= 3697 112
imp 3698 89
all 3699
imp 3700 89
s 825
= 169 3702
imp 3703 89
all 3704
imp 3705 89
* 5 832
s 3707
+ 3708 1
= 3709 1026
imp 3710 89
all 3711
imp 3712 89
+ 1031 3707
= 127 3714
imp 3715 89
all 3716
imp 3717 89
imp 3718 89
imp 3713 3719
imp 3720 89
imp 325 3721
imp 3706 3722
all 3723
all 3724
s 3580
* 3726 5
s 3727
= 562 3728
imp 3729 89
all 3730
imp 3731 89
* 1 3728
+ 3733 127
= 17 3734
imp 3735 89
all 3736
imp 3737 89
imp 3738 89
imp 3732 3739
imp 3740 89
imp 3741 89
imp 3725 3742
imp 3743 89
imp 3744 89
imp 1016 3745
imp 3746 89
imp 3747 89
all 3748
imp 3749 89
imp 3750 89
all 3751
imp 3752 89
imp 1126 3722
all 3754
all 3755
imp 3756 1161
imp 3757 89
imp 3758 89
imp 1016 3759
imp 3760 89
imp 3761 89
all 3762
imp 3763 89
imp 3764 89
all 3765
imp 3766 89
imp 3767 108
imp 3753 3768
imp 3701 3769
imp 849 3770
all 3771
all 3772
= 216 789
imp 3774 89
all 3775
imp 3776 89
* 5 876
s 3778
+ 3779 1
= 3780 1026
imp 3781 89
all 3782
imp 3783 89
+ 1031 3778
= 127 3785
imp 3786 89
all 3787
imp 3788 89
imp 3789 89
imp 3784 3790
imp 3791 89
imp 325 3792
imp 824 3793
all 3794
all 3795
imp 3796 1442
imp 3797 89
imp 3798 89
imp 1016 3799
imp 3800 89
imp 3801 89
all 3802
imp 3803 89
imp 3804 89
all 3805
imp 3806 89
imp 1126 3793
all 3808
all 3809
imp 3810 1161
imp 3811 89
imp 3812 89
imp 1016 3813
imp 3814 89
imp 3815 89
all 3816
imp 3817 89
imp 3818 89
all 3819
imp 3820 89
imp 3821 108
imp 3807 3822
imp 132 3823
imp 3777 3824
all 3825
all 3826
all 3827
spec 1487 127 1783
spec 3828 283 3829
spec 3773 17 3830
spec 3696 3305 3831
spec 3636 1 3832
mp 1479 3833 3515
mp 986 3834 1783
* 112 690
s 3836
+ 3837 1
= 3838 3593
imp 3839 89
all 3840
imp 3841 89
+ 3598 3836
= 17 3843
imp 3844 89
all 3845
imp 3846 89
imp 3847 89
imp 3842 3848
imp 3849 89
imp 3850 89
imp 3587 3851
imp 3852 89
imp 3853 89
imp 1016 3854
imp 3855 89
imp 3856 89
all 3857
imp 3858 89
imp 3859 89
all 3860
imp 3861 89
imp 3478 3862
imp 1075 3495
all 3864
all 3865
* 112 789
s 3867
+ 3868 1
= 3869 1097
imp 3870 89
all 3871
imp 3872 89
+ 1102 3867
= 17 3874
imp 3875 89
all 3876
imp 3877 89
imp 3878 89
imp 3873 3879
imp 3880 89
imp 3881 89
imp 3866 3882
imp 3883 89
imp 3884 89
imp 1016 3885
imp 3886 89
imp 3887 89
all 3888
imp 3889 89
imp 3890 89
all 3891
imp 3892 89
imp 3509 3893
all 3894
spec 1310 127 1783
spec 3895 112 3896
spec 3863 5 3897
mp 1453 3898 1783
mp 3574 3835 3899
mp 1467 3900 1783
mp 3273 3535 3901
intro 3902
intro 3903
intro 3904
intro 3905
gen 3906
gen 3907
gen 3908
gen 3909
gen 3910
mp 1501 3267 3911
intro 3912
= 238 5
imp 3914 89
all 3915
imp 3916 89
imp 192 121
imp 3917 3918
spec 1211 5 1783
spec 3919 1 3920
= 1713 127
imp 3922 89
all 3923
imp 3924 89
= 3575 3453
imp 3926 89
all 3927
imp 3928 89
+ 3458 364
= 17 3930
imp 3931 89
all 3932
imp 3933 89
imp 3934 89
imp 3929 3935
imp 3936 89
imp 3937 89
imp 3450 3938
imp 3939 89
imp 3940 89
imp 1016 3941
imp 3942 89
imp 3943 89
all 3944
imp 3945 89
imp 3946 89
all 3947
imp 3948 89
imp 3632 3917
imp 3949 3950
imp 3925 3951
= 2228 364
imp 3953 89
all 3954
imp 3955 89
= 169 796
imp 3957 89
all 3958
imp 3959 89
imp 3960 3495
all 3961
all 3962
* 3536 5
s 3964
= 562 3965
imp 3966 89
all 3967
imp 3968 89
* 1 3965
+ 3970 127
= 17 3971
imp 3972 89
all 3973
imp 3974 89
imp 3975 89
imp 3969 3976
imp 3977 89
imp 3978 89
imp 3963 3979
imp 3980 89
imp 3981 89
imp 1016 3982
imp 3983 89
imp 3984 89
all 3985
imp 3986 89
imp 3987 89
all 3988
imp 3989 89
imp 3691 1208
imp 3990 3991
imp 3956 3992
all 3993
= 2284 112
imp 3995 89
all 3996
imp 3997 89
= 169 825
imp 3999 89
all 4000
imp 4001 89
imp 4002 3722
all 4003
all 4004
* 3580 5
s 4006
= 562 4007
imp 4008 89
all 4009
imp 4010 89
* 1 4007
+ 4012 127
= 17 4013
imp 4014 89
all 4015
imp 4016 89
imp 4017 89
imp 4011 4018
imp 4019 89
imp 4020 89
imp 4005 4021
imp 4022 89
imp 4023 89
imp 1016 4024
imp 4025 89
imp 4026 89
all 4027
imp 4028 89
imp 4029 89
all 4030
imp 4031 89
imp 3767 1208
imp 4032 4033
imp 3998 4034
all 4035
all 4036
imp 3821 1208
imp 3807 4038
imp 132 4039
all 4040
all 4041
all 4042
spec 1474 127 1783
spec 4043 112 4044
spec 4037 17 4045
spec 3994 5 4046
spec 3952 1 4047
mp 132 4048 1783
mp 1453 4049 1783
mp 1467 4050 1783
mp 1208 3921 4051
spec 2565 1 2566
imp 3632 229
mp 1479 3512 1783
spec 3511 17 4055
spec 4054 1 4056
mp 1467 4057 1783
mp 229 4053 4058
= 1 5
refl 1
law 4061
subst 4060 1 0 1783 4062
mp 2563 4059 4063
intro 4064
mp 192 4052 4065
intro 4066
intro 4067
intro 4068
intro 4069
gen 4070
gen 4071
gen 4072
gen 4073
gen 4074
mp 1488 3913 4075
intro 4076
imp 3509 89
all 4078
imp 683 3722
all 4080
all 4081
imp 4082 1188
imp 4083 89
imp 4084 89
imp 1016 4085
imp 4086 89
imp 4087 89
all 4088
imp 4089 89
imp 4090 89
all 4091
imp 4092 89
imp 4093 89
all 4094
imp 4095 89
spec 1315 364 1783
spec 4096 1 4097
= 2439 112
imp 4099 89
all 4100
imp 4101 89
= 1724 5
imp 4103 89
all 4104
imp 4105 89
imp 3680 3938
imp 4107 89
imp 4108 89
imp 1016 4109
imp 4110 89
imp 4111 89
all 4112
imp 4113 89
imp 4114 89
all 4115
imp 4116 89
s 3362
+ 4118 1
= 4119 3453
imp 4120 89
all 4121
imp 4122 89
+ 3458 3362
= 17 4124
imp 4125 89
all 4126
imp 4127 89
imp 4128 89
imp 4123 4129
imp 4130 89
imp 4131 89
imp 3680 4132
imp 4133 89
imp 4134 89
imp 1016 4135
imp 4136 89
imp 4137 89
all 4138
imp 4139 89
imp 4140 89
all 4141
imp 4142 89
imp 3960 3722
all 4144
all 4145
* 519 127
s 4147
+ 4148 1
= 4149 3965
imp 4150 89
all 4151
imp 4152 89
+ 3970 4147
= 17 4154
imp 4155 89
all 4156
imp 4157 89
imp 4158 89
imp 4153 4159
imp 4160 89
imp 4161 89
imp 4146 4162
imp 4163 89
imp 4164 89
imp 1016 4165
imp 4166 89
imp 4167 89
all 4168
imp 4169 89
imp 4170 89
all 4171
imp 4172 89
= 665 3965
imp 4174 89
all 4175
imp 4176 89
+ 3970 112
= 17 4178
imp 4179 89
all 4180
imp 4181 89
imp 4182 89
imp 4177 4183
imp 4184 89
imp 4185 89
imp 4146 4186
imp 4187 89
imp 4188 89
imp 1016 4189
imp 4190 89
imp 4191 89
all 4192
imp 4193 89
imp 4194 89
all 4195
imp 4196 89
= 731 1
imp 4197 4198
imp 4173 4199
imp 4002 3793
all 4201
all 4202
imp 4203 4021
imp 4204 89
imp 4205 89
imp 1016 4206
imp 4207 89
imp 4208 89
all 4209
imp 4210 89
imp 4211 89
all 4212
imp 4213 89
= 665 4007
imp 4215 89
all 4216
imp 4217 89
+ 4012 112
= 17 4219
imp 4220 89
all 4221
imp 4222 89
imp 4223 89
imp 4218 4224
imp 4225 89
imp 4226 89
imp 4203 4227
imp 4228 89
imp 4229 89
imp 1016 4230
imp 4231 89
imp 4232 89
all 4233
imp 4234 89
imp 4235 89
all 4236
imp 4237 89
imp 4238 104
imp 4214 4239
all 4240
v n14
* 5 4242
s 4243
+ 4244 1
= 4245 1026
imp 4246 89
all 4247
imp 4248 89
+ 1031 4243
= 127 4250
imp 4251 89
all 4252
imp 4253 89
imp 4254 89
imp 4249 4255
imp 4256 89
imp 325 4257
imp 1126 4258
all 4259
all 4260
imp 4261 1329
imp 4262 89
imp 4263 89
imp 1016 4264
imp 4265 89
imp 4266 89
all 4267
imp 4268 89
imp 4269 89
all 4270
imp 4271 89
imp 4261 1161
imp 4273 89
imp 4274 89
imp 1016 4275
imp 4276 89
imp 4277 89
all 4278
imp 4279 89
imp 4280 89
all 4281
imp 4282 89
imp 4283 104
imp 4272 4284
all 4285
all 4286
spec 1345 512 1783
spec 4287 127 4288
spec 4241 238 4289
spec 4200 17 4290
imp 511 3722
all 4292
all 4293
* 283 5
s 4295
= 4149 4296
imp 4297 89
all 4298
imp 4299 89
* 1 4296
+ 4301 4147
= 17 4302
imp 4303 89
all 4304
imp 4305 89
imp 4306 89
imp 4300 4307
imp 4308 89
imp 4309 89
imp 4294 4310
imp 4311 89
imp 4312 89
imp 1016 4313
imp 4314 89
imp 4315 89
all 4316
imp 4317 89
imp 4318 89
all 4319
imp 4320 89
+ 825 519
= 169 4322
imp 4323 89
all 4324
imp 4325 89
imp 4326 3722
all 4327
all 4328
* 519 112
s 4330
+ 4331 1
+ 789 364
s 4333
* 4334 5
s 4335
= 4332 4336
imp 4337 89
all 4338
imp 4339 89
* 1 4336
+ 4341 4330
= 17 4342
imp 4343 89
all 4344
imp 4345 89
imp 4346 89
imp 4340 4347
imp 4348 89
imp 4349 89
imp 4329 4350
imp 4351 89
imp 4352 89
imp 1016 4353
imp 4354 89
imp 4355 89
all 4356
imp 4357 89
imp 4358 89
all 4359
imp 4360 89
imp 3767 4361
imp 683 3793
all 4363
all 4364
imp 4365 1188
imp 4366 89
imp 4367 89
imp 1016 4368
imp 4369 89
imp 4370 89
all 4371
imp 4372 89
imp 4373 89
all 4374
imp 4375 89
+ 832 512
= 169 4377
imp 4378 89
all 4379
imp 4380 89
imp 4381 3793
all 4382
all 4383
* 690 112
s 4385
+ 4386 1
+ 796 127
s 4388
* 4389 5
s 4390
= 4387 4391
imp 4392 89
all 4393
imp 4394 89
* 1 4391
+ 4396 4385
= 17 4397
imp 4398 89
all 4399
imp 4400 89
imp 4401 89
imp 4395 4402
imp 4403 89
imp 4404 89
imp 4384 4405
imp 4406 89
imp 4407 89
imp 1016 4408
imp 4409 89
imp 4410 89
all 4411
imp 4412 89
imp 4413 89
all 4414
imp 4415 89
imp 4376 4416
all 4417
= 3637 3965
imp 4419 89
all 4420
imp 4421 89
+ 3970 512
= 17 4423
imp 4424 89
all 4425
imp 4426 89
imp 4427 89
imp 4422 4428
imp 4429 89
imp 4430 89
imp 3963 4431
imp 4432 89
imp 4433 89
imp 1016 4434
imp 4435 89
imp 4436 89
all 4437
imp 4438 89
imp 4439 89
all 4440
imp 4441 89
imp 4005 4227
imp 4443 89
imp 4444 89
imp 1016 4445
imp 4446 89
imp 4447 89
all 4448
imp 4449 89
imp 4450 89
all 4451
imp 4452 89
imp 683 4258
all 4454
all 4455
imp 4456 1188
imp 4457 89
imp 4458 89
imp 1016 4459
imp 4460 89
imp 4461 89
all 4462
imp 4463 89
imp 4464 89
all 4465
imp 4466 89
+ 876 512
= 169 4468
imp 4469 89
all 4470
imp 4471 89
imp 4472 4258
all 4473
all 4474
+ 825 127
s 4476
* 4477 5
s 4478
= 1387 4479
imp 4480 89
all 4481
imp 4482 89
* 1 4479
+ 4484 1385
= 17 4485
imp 4486 89
all 4487
imp 4488 89
imp 4489 89
imp 4483 4490
imp 4491 89
imp 4492 89
imp 4475 4493
imp 4494 89
imp 4495 89
imp 1016 4496
imp 4497 89
imp 4498 89
all 4499
imp 4500 89
imp 4501 89
all 4502
imp 4503 89
imp 4467 4504
all 4505
all 4506
imp 4453 4507
v n15
* 5 4509
s 4510
+ 4511 1
= 4512 1026
imp 4513 89
all 4514
imp 4515 89
+ 1031 4510
= 127 4517
imp 4518 89
all 4519
imp 4520 89
imp 4521 89
imp 4516 4522
imp 4523 89
imp 325 4524
imp 683 4525
all 4526
all 4527
imp 4528 1188
imp 4529 89
imp 4530 89
imp 1016 4531
imp 4532 89
imp 4533 89
all 4534
imp 4535 89
imp 4536 89
all 4537
imp 4538 89
imp 1381 4525
all 4540
all 4541
imp 4542 1405
imp 4543 89
imp 4544 89
imp 1016 4545
imp 4546 89
imp 4547 89
all 4548
imp 4549 89
imp 4550 89
all 4551
imp 4552 89
imp 4539 4553
all 4554
all 4555
imp 4376 4556
all 4557
spec 1422 512 1783
spec 4558 364 4559
spec 4508 112 4560
mp 4442 4561 1783
spec 4418 5 4562
spec 4362 1 4563
mp 3509 4564 1783
subst 4321 475 127 1783 4565
mp 4143 4291 4566
mp 4117 4567 1783
= 238 238
= 2439 731
imp 4570 89
spec 4571 1 1783
refl 238
law 4573
mp 4569 4572 4574
intro 4575
subst 4106 238 17 4568 4576
mp 4102 1783 4577
intro 4578
gen 4579
mp 4079 4098 4580
intro 4581
dne 4582
mp 242 1783 4583
intro 4584
gen 4585
mp 131 1783 4586
intro 4587
dne 4588
intro 4589
intro 4590
intro 4591
gen 4592
gen 4593
gen 4594
gen 4595
gen 4596
mp 1475 4077 4597
intro 4598
imp 1075 1362
all 4600
all 4601
imp 4602 1111
imp 4603 89
imp 4604 89
imp 1016 4605
imp 4606 89
imp 4607 89
all 4608
imp 4609 89
imp 4610 89
all 4611
imp 4612 89
+ 690 936
= 169 4614
imp 4615 89
all 4616
imp 4617 89
imp 4618 1362
all 4619
all 4620
+ 512 561
s 4622
* 4623 5
s 4624
= 1387 4625
imp 4626 89
all 4627
imp 4628 89
* 1 4625
+ 4630 1385
= 17 4631
imp 4632 89
all 4633
imp 4634 89
imp 4635 89
imp 4629 4636
imp 4637 89
imp 4638 89
imp 4621 4639
imp 4640 89
imp 4641 89
imp 1016 4642
imp 4643 89
imp 4644 89
all 4645
imp 4646 89
imp 4647 89
all 4648
imp 4649 89
imp 4613 4650
all 4651
imp 1418 4652
all 4653
imp 1020 1142
all 4655
all 4656
imp 4657 1056
imp 4658 89
imp 4659 89
imp 1016 4660
imp 4661 89
imp 4662 89
all 4663
imp 4664 89
imp 4665 89
all 4666
imp 4667 89
+ 519 0
= 169 4669
imp 4670 89
all 4671
imp 4672 89
imp 4673 1142
all 4674
all 4675
s 721
+ 4677 1
+ 364 0
s 4679
* 4680 5
s 4681
= 4678 4682
imp 4683 89
all 4684
imp 4685 89
* 1 4682
+ 4687 721
= 17 4688
imp 4689 89
all 4690
imp 4691 89
imp 4692 89
imp 4686 4693
imp 4694 89
imp 4695 89
imp 4676 4696
imp 4697 89
imp 4698 89
imp 1016 4699
imp 4700 89
imp 4701 89
all 4702
imp 4703 89
imp 4704 89
all 4705
imp 4706 89
imp 4668 4707
all 4708
ind 1418
+ 690 0
= 169 4711
imp 4712 89
all 4713
imp 4714 89
imp 4715 1362
all 4716
all 4717
+ 512 0
s 4719
* 4720 5
s 4721
= 665 4722
imp 4723 89
all 4724
imp 4725 89
* 1 4722
+ 4727 112
= 17 4728
imp 4729 89
all 4730
imp 4731 89
imp 4732 89
imp 4726 4733
imp 4734 89
imp 4735 89
imp 4718 4736
imp 4737 89
imp 4738 89
imp 1016 4739
imp 4740 89
imp 4741 89
all 4742
imp 4743 89
imp 4744 89
all 4745
imp 4746 89
= 1 69
= 70 17
imp 1020 1362
all 4750
all 4751
imp 4752 1056
imp 4753 89
imp 4754 89
imp 1016 4755
imp 4756 89
imp 4757 89
all 4758
imp 4759 89
imp 4760 89
all 4761
imp 4762 89
imp 4763 1068
spec 1070 112 1783
spec 4764 1 4765
mp 4668 4766 1783
subst 4060 1 51 4767 4062
spec 53 5 1783
subst 4749 51 1 4768 4769
refl 59
law 4771
subst 4748 59 5 4770 4772
imp 511 1362
all 4774
all 4775
= 3575 4296
imp 4777 89
all 4778
imp 4779 89
+ 4301 364
= 17 4781
imp 4782 89
all 4783
imp 4784 89
imp 4785 89
imp 4780 4786
imp 4787 89
imp 4788 89
imp 4776 4789
imp 4790 89
imp 4791 89
imp 1016 4792
imp 4793 89
imp 4794 89
all 4795
imp 4796 89
imp 4797 89
all 4798
imp 4799 89
+ 112 0
= 1 4801
add0 17
law 4803
refl 2672
law 4805
subst 4802 2672 17 4804 4806
subst 4800 17 2672 4807 1783
subst 4747 5 59 4773 4808
intro 4809
gen 4810
mp 4709 4710 4811
imp 1126 3447
all 4813
all 4814
imp 4815 1161
imp 4816 89
imp 4817 89
imp 1016 4818
imp 4819 89
imp 4820 89
all 4821
imp 4822 89
imp 4823 89
all 4824
imp 4825 89
= 5 2258
imp 4827 89
imp 4826 4828
imp 4829 89
imp 4830 89
all 4831
= 169 3451
imp 4833 89
all 4834
imp 4835 89
imp 4836 3447
all 4837
all 4838
s 563
* 4840 5
s 4841
= 665 4842
imp 4843 89
all 4844
imp 4845 89
* 1 4842
+ 4847 112
= 17 4848
imp 4849 89
all 4850
imp 4851 89
imp 4852 89
imp 4846 4853
imp 4854 89
imp 4855 89
imp 4839 4856
imp 4857 89
imp 4858 89
imp 1016 4859
imp 4860 89
imp 4861 89
all 4862
imp 4863 89
imp 4864 89
all 4865
imp 4866 89
imp 824 3495
all 4868
all 4869
imp 4870 2899
imp 4871 89
imp 4872 89
imp 1016 4873
imp 4874 89
imp 4875 89
all 4876
imp 4877 89
imp 4878 89
all 4879
imp 4880 89
= 5 2295
imp 4882 89
imp 4881 4883
imp 4884 89
imp 4885 89
all 4886
imp 4887 89
imp 4867 4888
imp 3866 1111
imp 4890 89
imp 4891 89
imp 1016 4892
imp 4893 89
imp 4894 89
all 4895
imp 4896 89
imp 4897 89
all 4898
imp 4899 89
* 1 519
= 5 4901
imp 4902 89
imp 3767 4903
imp 4904 89
imp 4905 89
all 4906
imp 4907 89
imp 4900 4908
all 4909
spec 1183 127 1783
spec 4910 5 4911
spec 4889 1 4912
mp 4613 4913 1783
+ 789 3451
= 169 4915
imp 4916 89
all 4917
imp 4918 89
imp 4919 3447
all 4920
all 4921
* 512 127
s 4923
+ 4924 1
+ 519 563
s 4926
* 4927 5
s 4928
= 4925 4929
imp 4930 89
all 4931
imp 4932 89
* 1 4929
+ 4934 4923
= 17 4935
imp 4936 89
all 4937
imp 4938 89
imp 4939 89
imp 4933 4940
imp 4941 89
imp 4942 89
imp 4922 4943
imp 4944 89
imp 4945 89
imp 1016 4946
imp 4947 89
imp 4948 89
all 4949
imp 4950 89
imp 4951 89
all 4952
imp 4953 89
+ 796 3536
= 169 4955
imp 4956 89
all 4957
imp 4958 89
imp 4959 3495
all 4960
all 4961
s 4614
* 4963 5
s 4964
= 665 4965
imp 4966 89
all 4967
imp 4968 89
* 1 4965
+ 4970 112
= 17 4971
imp 4972 89
all 4973
imp 4974 89
imp 4975 89
imp 4969 4976
imp 4977 89
imp 4978 89
imp 4962 4979
imp 4980 89
imp 4981 89
imp 1016 4982
imp 4983 89
imp 4984 89
all 4985
imp 4986 89
imp 4987 89
all 4988
imp 4989 89
* 238 364
* 731 512
= 4992 1
* 112 2258
* 127 1021
= 4995 2439
refl 5
law 4997
subst 1637 5 2258 1783 4998
refl 4994
law 5000
subst 4996 2258 5 4999 5001
* 1 1281
= 1 4995
= 4995 1
* 1173 364
* 3305 1
* 5 2439
= 5007 5008
spec 86 1 1783
spec 85 112 5010
spec 5009 364 5011
= 4992 2295
* 1 127
= 2439 5014
spec 66 112 1783
spec 5015 1 5016
refl 4991
law 5018
subst 5013 238 1173 5017 5019
= 1 4992
* 731 1
* 127 59
= 5022 5023
* 364 5
* 5025 1
* 364 59
= 5026 5027
all 5028
spec 86 112 1783
spec 5029 1 5030
spec 5024 364 5031
subst 5021 4991 4994 5032 5019
subst 5005 4991 5006 5020 5033
subst 5005 5006 5003 5012 5034
subst 5004 4994 5003 5035 5001
subst 4993 5006 5003 5012 5020
subst 4993 5003 4994 5036 5037
subst 4993 4994 148 5002 5038
imp 511 3495
all 5040
all 5041
* 4147 789
s 5043
+ 5044 1
= 5045 4296
imp 5046 89
all 5047
imp 5048 89
+ 4301 5043
= 17 5050
imp 5051 89
all 5052
imp 5053 89
imp 5054 89
imp 5049 5055
imp 5056 89
imp 5057 89
imp 5042 5058
imp 5059 89
imp 5060 89
imp 1016 5061
imp 5062 89
imp 5063 89
all 5064
imp 5065 89
imp 5066 89
all 5067
imp 5068 89
s 133
+ 127 168
+ 364 112
s 5072
= 5073 1
+ 17 127
+ 51 5075
+ 364 283
= 1 5077
= 5077 1
+ 127 2649
+ 364 2184
= 5081 1
+ 51 133
+ 51 5072
= 5084 216
spec 2124 17 2125
refl 5083
law 5087
subst 5085 133 5075 5086 5088
+ 364 216
= 5090 2131
+ 512 8
+ 5 2228
= 5092 5093
all 5094
spec 34 127 1783
spec 5095 51 5096
spec 5091 17 5097
subst 5082 5083 5076 5089 5098
= 5077 1713
= 283 1
= 113 2293
spec 15 17 1783
spec 5102 51 5103
+ 112 51
= 1 5105
= 5105 1
s 4801
= 5108 193
refl 2673
law 5110
subst 5109 2672 17 4804 5111
addS 17 0
law 5113
subst 5107 2673 168 5112 5114
refl 2669
law 5116
subst 5106 2669 168 5115 5117
subst 5101 2669 2649 5104 5118
refl 5071
law 5120
subst 5100 168 2649 5119 5121
subst 5079 5080 5076 5099 5122
subst 5078 5071 5076 5123 5121
+ 5075 51
+ 112 364
+ 5126 51
= 5127 1
+ 17 2106
+ 112 216
+ 51 113
= 5130 5131
+ 127 8
+ 5 128
= 5133 5134
all 5135
spec 34 17 1783
spec 5136 51 5137
spec 5132 127 5138
+ 127 51
+ 17 5140
+ 364 51
+ 112 5142
= 5143 113
spec 2124 51 2125
refl 5141
law 5146
subst 5144 5140 2106 5145 5147
+ 5126 1
+ 112 1713
= 5149 5150
+ 127 5
+ 5152 1
= 5153 5133
all 5154
spec 23 17 1783
spec 5155 127 5156
spec 5151 51 5157
subst 5128 5141 5129 5148 5158
subst 5128 5129 5076 5139 5159
s 5075
= 1 5127
+ 5075 0
s 5163
+ 5126 0
s 5165
= 5166 193
add0 5075
law 5168
refl 5164
law 5170
subst 5167 5163 5075 5169 5171
addS 5075 0
law 5173
subst 5128 5164 5161 5172 5174
refl 5125
law 5176
subst 5162 5125 5161 5175 5177
= 5073 193
refl 5070
law 5180
subst 5179 133 5075 5086 5181
subst 5074 5161 5125 5178 5182
subst 5074 5125 5076 5160 5183
subst 5074 5076 5071 5124 5184
+ 789 519
= 169 5186
imp 5187 89
all 5188
imp 5189 89
imp 5190 3447
all 5191
all 5192
+ 519 364
s 5194
* 5195 5
s 5196
= 4119 5197
imp 5198 89
all 5199
imp 5200 89
* 1 5197
+ 5202 3362
= 17 5203
imp 5204 89
all 5205
imp 5206 89
imp 5207 89
imp 5201 5208
imp 5209 89
imp 5210 89
imp 5193 5211
imp 5212 89
imp 5213 89
imp 1016 5214
imp 5215 89
imp 5216 89
all 5217
imp 5218 89
imp 5219 89
all 5220
imp 5221 89
+ 796 690
= 169 5223
imp 5224 89
all 5225
imp 5226 89
imp 5227 3495
all 5228
all 5229
s 1377
* 5231 5
s 5232
= 665 5233
imp 5234 89
all 5235
imp 5236 89
* 1 5233
+ 5238 112
= 17 5239
imp 5240 89
all 5241
imp 5242 89
imp 5243 89
imp 5237 5244
imp 5245 89
imp 5246 89
imp 5230 5247
imp 5248 89
imp 5249 89
imp 1016 5250
imp 5251 89
imp 5252 89
all 5253
imp 5254 89
imp 5255 89
all 5256
imp 5257 89
s 5223
= 169 5259
imp 5260 89
all 5261
imp 5262 89
imp 5263 3495
all 5264
all 5265
s 5231
* 5267 5
s 5268
= 3869 5269
imp 5270 89
all 5271
imp 5272 89
* 1 5269
+ 5274 3867
= 17 5275
imp 5276 89
all 5277
imp 5278 89
imp 5279 89
imp 5273 5280
imp 5281 89
imp 5282 89
imp 5266 5283
imp 5284 89
imp 5285 89
imp 1016 5286
imp 5287 89
imp 5288 89
all 5289
imp 5290 89
imp 5291 89
all 5292
imp 5293 89
imp 5258 5294
imp 1075 3722
all 5296
all 5297
* 112 796
s 5299
+ 5300 1
= 5301 1097
imp 5302 89
all 5303
imp 5304 89
+ 1102 5299
= 17 5306
imp 5307 89
all 5308
imp 5309 89
imp 5310 89
imp 5305 5311
imp 5312 89
imp 5313 89
imp 5298 5314
imp 5315 89
imp 5316 89
imp 1016 5317
imp 5318 89
imp 5319 89
all 5320
imp 5321 89
imp 5322 89
all 5323
imp 5324 89
imp 4093 5325
all 5326
spec 1310 364 1783
spec 5327 133 5328
spec 5295 238 5329
= 4332 5233
imp 5331 89
all 5332
imp 5333 89
+ 5238 4330
= 17 5335
imp 5336 89
all 5337
imp 5338 89
imp 5339 89
imp 5334 5340
imp 5341 89
imp 5342 89
imp 5230 5343
imp 5344 89
imp 5345 89
imp 1016 5346
imp 5347 89
imp 5348 89
all 5349
imp 5350 89
imp 5351 89
all 5352
imp 5353 89
imp 4881 5354
spec 5355 1 1783
mp 4826 5356 1783
mp 5222 5330 5357
subst 5069 5070 5071 5185 5358
subst 4990 4991 148 5039 5359
intro 5360
mp 4827 1783 1783
intro 5362
intro 5363
mp 4829 1783 5364
intro 5365
dne 5366
mp 4827 5361 5367
intro 5368
mp 4826 1783 1783
intro 5370
intro 5371
mp 4829 1783 5372
intro 5373
dne 5374
mp 4826 5369 5375
intro 5376
mp 4830 5377 1783
mp 4954 1783 5378
intro 5379
gen 5380
mp 4832 4914 5381
intro 5382
dne 5383
intro 5384
gen 5385
intro 5386
gen 5387
mp 4654 4812 5388
intro 5389
gen 5390
gen 5391
gen 5392
mp 1423 4599 5393
intro 5394
imp 4836 1142
all 5396
all 5397
= 562 4842
imp 5399 89
all 5400
imp 5401 89
+ 4847 127
= 17 5403
imp 5404 89
all 5405
imp 5406 89
imp 5407 89
imp 5402 5408
imp 5409 89
imp 5410 89
imp 5398 5411
imp 5412 89
imp 5413 89
imp 1016 5414
imp 5415 89
imp 5416 89
all 5417
imp 5418 89
imp 5419 89
all 5420
imp 5421 89
imp 5398 4856
imp 5423 89
imp 5424 89
imp 1016 5425
imp 5426 89
imp 5427 89
all 5428
imp 5429 89
imp 5430 89
all 5431
imp 5432 89
imp 5433 104
imp 5422 5434
all 5435
all 5436
imp 1344 5437
all 5438
imp 1020 1091
all 5440
all 5441
imp 5442 3221
imp 5443 89
imp 5444 89
imp 1016 5445
imp 5446 89
imp 5447 89
all 5448
imp 5449 89
imp 5450 89
all 5451
imp 5452 89
imp 5442 1056
imp 5454 89
imp 5455 89
imp 1016 5456
imp 5457 89
imp 5458 89
all 5459
imp 5460 89
imp 5461 89
all 5462
imp 5463 89
imp 5464 104
imp 5453 5465
all 5466
all 5467
ind 1344
imp 4668 1068
spec 1070 17 1783
spec 5470 1 5471
mp 5464 5472 1783
subst 4060 1 51 5473 4062
spec 5470 5 5471
mp 5453 5475 1783
subst 738 51 1 5474 5476
intro 5477
intro 5478
gen 5479
gen 5480
mp 5468 5469 5481
imp 1426 2899
imp 5483 89
imp 5484 89
imp 1016 5485
imp 5486 89
imp 5487 89
all 5488
imp 5489 89
imp 5490 89
all 5491
imp 5492 89
= 17 5014
imp 5494 89
imp 5493 5495
imp 5496 89
imp 5497 89
all 5498
= 665 3549
imp 5500 89
all 5501
imp 5502 89
+ 3554 112
= 17 5504
imp 5505 89
all 5506
imp 5507 89
imp 5508 89
imp 5503 5509
imp 5510 89
imp 5511 89
imp 3543 5512
imp 5513 89
imp 5514 89
imp 1016 5515
imp 5516 89
imp 5517 89
all 5518
imp 5519 89
imp 5520 89
all 5521
imp 5522 89
imp 3478 4828
imp 5524 89
imp 5525 89
all 5526
imp 5527 89
imp 5523 5528
imp 1075 3447
all 5530
all 5531
imp 5532 1111
imp 5533 89
imp 5534 89
imp 1016 5535
imp 5536 89
imp 5537 89
all 5538
imp 5539 89
imp 5540 89
all 5541
imp 5542 89
imp 1126 3495
all 5544
all 5545
imp 5546 1161
imp 5547 89
imp 5548 89
imp 1016 5549
imp 5550 89
imp 5551 89
all 5552
imp 5553 89
imp 5554 89
all 5555
imp 5556 89
imp 5557 4883
imp 5558 89
imp 5559 89
all 5560
imp 5561 89
imp 5543 5562
all 5563
spec 1183 112 1783
spec 5564 17 5565
spec 5529 5 5566
mp 5422 5567 1783
= 17 2258
imp 5569 89
imp 3478 5570
imp 5571 89
imp 5572 89
all 5573
= 562 3549
imp 5575 89
all 5576
imp 5577 89
+ 3554 127
= 17 5579
imp 5580 89
all 5581
imp 5582 89
imp 5583 89
imp 5578 5584
imp 5585 89
imp 5586 89
imp 3543 5587
imp 5588 89
imp 5589 89
imp 1016 5590
imp 5591 89
imp 5592 89
all 5593
imp 5594 89
imp 5595 89
all 5596
imp 5597 89
= 665 3593
imp 5599 89
all 5600
imp 5601 89
+ 3598 112
= 17 5603
imp 5604 89
all 5605
imp 5606 89
imp 5607 89
imp 5602 5608
imp 5609 89
imp 5610 89
imp 3587 5611
imp 5612 89
imp 5613 89
imp 1016 5614
imp 5615 89
imp 5616 89
all 5617
imp 5618 89
imp 5619 89
all 5620
imp 5621 89
imp 3963 4186
imp 5623 89
imp 5624 89
imp 1016 5625
imp 5626 89
imp 5627 89
all 5628
imp 5629 89
imp 5630 89
all 5631
imp 5632 89
imp 5633 4883
imp 5634 89
imp 5635 89
all 5636
imp 5637 89
imp 5622 5638
spec 4910 112 4911
spec 5639 5 5640
mp 5598 5641 1783
= 112 17
= 127 1
* 17 512
= 5645 1
mp 5569 1783 1783
intro 5647
intro 5648
mp 5571 1783 5649
intro 5650
dne 5651
subst 769 17 2258 5652 2591
= 5645 2295
= 562 3453
imp 5655 89
all 5656
imp 5657 89
+ 3458 127
= 17 5659
imp 5660 89
all 5661
imp 5662 89
imp 5663 89
imp 5658 5664
imp 5665 89
imp 5666 89
imp 3450 5667
imp 5668 89
imp 5669 89
imp 1016 5670
imp 5671 89
imp 5672 89
all 5673
imp 5674 89
imp 5675 89
all 5676
imp 5677 89
= 3575 3965
imp 5679 89
all 5680
imp 5681 89
+ 3970 364
= 17 5683
imp 5684 89
all 5685
imp 5686 89
imp 5687 89
imp 5682 5688
imp 5689 89
imp 5690 89
imp 3963 5691
imp 5692 89
imp 5693 89
imp 1016 5694
imp 5695 89
imp 5696 89
all 5697
imp 5698 89
imp 5699 89
all 5700
imp 5701 89
imp 5633 738
imp 5702 5703
imp 4453 104
imp 4032 5705
all 5706
spec 5707 5 1783
spec 5704 1 5708
= 112 1213
imp 5710 89
imp 5678 5711
mp 5678 1783 1783
intro 5713
intro 5714
mp 5712 1783 5715
intro 5716
dne 5717
mp 5678 5709 5718
mp 3478 1783 1783
intro 5720
intro 5721
mp 5571 1783 5722
intro 5723
dne 5724
mp 3478 5719 5725
refl 1213
law 5727
subst 5654 5 1 5726 5728
subst 5646 2258 17 5653 5729
mp 5710 1783 1783
intro 5731
intro 5732
mp 5712 1783 5733
intro 5734
dne 5735
subst 5644 1213 17 5730 5736
mp 5643 1783 5737
intro 5738
gen 5739
mp 5574 5642 5740
intro 5741
dne 5742
mp 37 1783 5743
intro 5744
gen 5745
mp 5499 5568 5746
intro 5747
dne 5748
intro 5749
intro 5750
gen 5751
gen 5752
intro 5753
gen 5754
mp 5439 5482 5755
gen 5756
mp 1346 5395 5757
intro 5758
imp 1122 89
all 5760
imp 5761 89
imp 1314 5762
all 5763
imp 1067 89
all 5765
imp 5766 89
ind 1314
spec 5765 51 1783
mp 1243 5769 3174
intro 5770
mp 5767 5768 5771
imp 5433 89
all 5773
imp 5774 89
* 1 17
spec 5773 5776 1783
s 3278
+ 5778 1
= 5779 4842
imp 5780 89
all 5781
imp 5782 89
+ 4847 3278
= 17 5784
imp 5785 89
all 5786
imp 5787 89
imp 5788 89
imp 5783 5789
imp 5790 89
imp 5791 89
imp 5398 5792
imp 5793 89
imp 5794 89
imp 1016 5795
imp 5796 89
imp 5797 89
all 5798
imp 5799 89
imp 5800 89
all 5801
imp 5802 89
imp 1172 5803
* 112 519
s 5805
+ 5806 1
= 5807 1097
imp 5808 89
all 5809
imp 5810 89
+ 1102 5805
= 17 5812
imp 5813 89
all 5814
imp 5815 89
imp 5816 89
imp 5811 5817
imp 5818 89
imp 5819 89
imp 4602 5820
imp 5821 89
imp 5822 89
imp 1016 5823
imp 5824 89
imp 5825 89
all 5826
imp 5827 89
imp 5828 89
all 5829
imp 5830 89
imp 1376 5831
all 5832
spec 1310 17 1783
spec 5833 5 5834
spec 5804 1 5835
mp 1199 5836 1783
mp 1307 5777 5837
intro 5838
mp 5775 1783 5839
intro 5840
gen 5841
mp 1313 1783 5842
intro 5843
dne 5844
intro 5845
gen 5846
mp 5764 5772 5847
gen 5848
mp 1316 5759 5849
intro 5850
* 127 512
s 5852
+ 5853 1
= 5854 4842
imp 5855 89
all 5856
imp 5857 89
+ 4847 5852
= 17 5859
imp 5860 89
all 5861
imp 5862 89
imp 5863 89
imp 5858 5864
imp 5865 89
imp 5866 89
imp 5398 5867
imp 5868 89
imp 5869 89
imp 1016 5870
imp 5871 89
imp 5872 89
all 5873
imp 5874 89
imp 5875 89
all 5876
imp 5877 89
* 364 519
s 5879
+ 5880 1
= 5881 3549
imp 5882 89
all 5883
imp 5884 89
+ 3554 5879
= 17 5886
imp 5887 89
all 5888
imp 5889 89
imp 5890 89
imp 5885 5891
imp 5892 89
imp 5893 89
imp 3543 5894
imp 5895 89
imp 5896 89
imp 1016 5897
imp 5898 89
imp 5899 89
all 5900
imp 5901 89
imp 5902 89
all 5903
imp 5904 89
= 7 381
imp 5906 89
all 5907
imp 5908 89
* 1 381
+ 5910 5
= 512 5911
imp 5912 89
all 5913
imp 5914 89
imp 5915 89
imp 5909 5916
imp 5917 89
imp 5918 325
imp 3540 5919
all 5920
all 5921
imp 5922 89
imp 5893 5923
imp 5924 89
imp 5925 89
all 5926
imp 5927 89
imp 5928 89
all 5929
imp 528 325
imp 3584 5931
all 5932
all 5933
imp 5934 89
imp 5610 5935
imp 5936 89
imp 5937 89
all 5938
imp 5939 89
imp 5940 89
all 5941
imp 5942 89
* 17 127
= 789 692
imp 5945 89
all 5946
imp 5947 89
imp 5948 89
imp 689 5949
imp 5950 89
imp 5951 325
imp 683 5952
all 5953
all 5954
imp 5955 89
imp 679 5956
imp 5957 89
imp 5958 89
all 5959
imp 5960 89
imp 5961 89
all 5962
imp 5963 89
all 5964
all 5965
spec 715 5 1783
spec 5966 1 5967
spec 713 283 5968
spec 5943 5944 5969
* 512 690
s 5971
+ 5972 1
= 5973 3593
imp 5974 89
all 5975
imp 5976 89
+ 3598 5971
= 17 5978
imp 5979 89
all 5980
imp 5981 89
imp 5982 89
imp 5977 5983
imp 5984 89
imp 5985 89
imp 3587 5986
imp 5987 89
imp 5988 89
imp 1016 5989
imp 5990 89
imp 5991 89
all 5992
imp 5993 89
imp 5994 89
all 5995
imp 5996 89
* 519 789
s 5998
+ 5999 1
= 6000 3652
imp 6001 89
all 6002
imp 6003 89
+ 3657 5998
= 17 6005
imp 6006 89
all 6007
imp 6008 89
imp 6009 89
imp 6004 6010
imp 6011 89
imp 6012 89
imp 3649 6013
imp 6014 89
imp 6015 89
imp 1016 6016
imp 6017 89
imp 6018 89
all 6019
imp 6020 89
imp 6021 89
all 6022
imp 6023 89
= 112 1009
imp 6025 89
all 6026
imp 6027 89
imp 6028 89
imp 1007 6029
imp 6030 89
= 364 318
imp 6032 89
all 6033
imp 6034 89
imp 6035 89
imp 307 6036
imp 6037 89
= 364 3439
imp 6039 89
all 6040
imp 6041 89
imp 6042 89
imp 3438 6043
imp 6044 89
imp 6038 6045
imp 3584 6046
all 6047
all 6048
= 112 5978
imp 6050 89
all 6051
imp 6052 89
imp 6053 89
imp 5977 6054
imp 6055 89
imp 6056 89
imp 6049 6057
imp 6058 89
imp 6059 89
imp 6031 6060
imp 6061 89
imp 6062 89
all 6063
imp 6064 89
spec 6022 5 1783
spec 6063 1 1783
= 1001 3321
imp 6068 89
all 6069
imp 6070 89
* 1 3321
+ 6072 51
= 127 6073
imp 6074 89
all 6075
imp 6076 89
imp 6077 89
imp 6071 6078
imp 6079 89
= 216 936
imp 6081 89
all 6082
imp 6083 89
= 216 3451
imp 6085 89
all 6086
imp 6087 89
= 7 3375
imp 6089 89
all 6090
imp 6091 89
* 1 3375
+ 6093 5
= 364 6094
imp 6095 89
all 6096
imp 6097 89
imp 6098 89
imp 6092 6099
imp 6100 89
= 7 3310
imp 6102 89
all 6103
imp 6104 89
* 1 3310
+ 6106 5
= 112 6107
imp 6108 89
all 6109
imp 6110 89
imp 6111 89
imp 6105 6112
imp 6113 89
imp 6101 6114
imp 6088 6115
spec 5921 0 1783
spec 6116 51 6117
spec 220 364 1783
mp 6084 6118 6119
mp 6080 6120 1783
mp 1016 1783 6121
= 5 519
imp 6123 89
* 1024 364
s 6125
= 1349 6126
imp 6127 89
all 6128
imp 6129 89
* 1 6126
+ 6131 1347
= 512 6132
imp 6133 89
all 6134
imp 6135 89
imp 6136 89
imp 6130 6137
imp 6138 89
+ 1024 1
= 6140 3536
imp 6141 89
all 6142
imp 6143 89
= 1521 3580
imp 6145 89
all 6146
imp 6147 89
* 869 512
s 6149
= 7 6150
imp 6151 89
all 6152
imp 6153 89
* 1 6150
+ 6155 5
= 519 6156
imp 6157 89
all 6158
imp 6159 89
imp 6160 89
imp 6154 6161
imp 6162 89
* 869 127
s 6164
= 7 6165
imp 6166 89
all 6167
imp 6168 89
* 1 6165
+ 6170 5
= 364 6171
imp 6172 89
all 6173
imp 6174 89
imp 6175 89
imp 6169 6176
imp 6177 89
imp 6163 6178
imp 6148 6179
* 1 690
imp 699 5918
imp 3646 6182
all 6183
spec 6184 6 1783
spec 6180 6181 6185
= 1521 6
imp 6187 89
all 6188
imp 6189 89
imp 3291 6190
spec 175 6 1783
spec 6191 519 6192
mp 824 6193 1783
mp 6144 6186 6194
= 665 789
imp 6196 89
all 6197
imp 6198 89
* 283 512
s 6200
= 7 6201
imp 6202 89
all 6203
imp 6204 89
* 1 6201
+ 6206 5
= 519 6207
imp 6208 89
all 6209
imp 6210 89
imp 6211 89
imp 6205 6212
imp 6213 89
= 3434 6150
imp 6215 89
all 6216
imp 6217 89
+ 6155 3432
= 519 6219
imp 6220 89
all 6221
imp 6222 89
imp 6223 89
imp 6218 6224
imp 6225 89
imp 6214 6226
imp 6199 6227
* 1024 519
s 6229
= 3482 6230
imp 6231 89
all 6232
imp 6233 89
* 1 6230
+ 6235 3480
= 690 6236
imp 6237 89
all 6238
imp 6239 89
imp 6240 89
imp 6234 6241
imp 6242 89
imp 699 6243
imp 3960 6244
all 6245
spec 6246 5 1783
spec 6228 1 6247
mp 824 6248 1783
all 6184
imp 3706 1260
all 6251
all 6252
= 665 3580
imp 6254 89
all 6255
imp 6256 89
imp 624 6214
imp 6257 6258
imp 6253 6259
s 832
= 169 6261
imp 6262 89
all 6263
imp 6264 89
imp 910 699
imp 6265 6266
all 6267
all 6268
imp 5918 699
imp 3646 6270
imp 6269 6271
all 6272
* 168 796
s 6274
= 7 6275
imp 6276 89
all 6277
imp 6278 89
* 1 6275
+ 6280 5
= 825 6281
imp 6282 89
all 6283
imp 6284 89
imp 6285 89
imp 6279 6286
imp 6287 89
imp 6288 1259
imp 511 6289
all 6290
all 6291
imp 528 1259
imp 756 6293
imp 6292 6294
all 6295
all 6296
= 796 521
imp 6298 89
all 6299
imp 6300 89
imp 6301 89
imp 518 6302
imp 6303 89
imp 841 6304
imp 511 6305
all 6306
all 6307
= 690 643
imp 6309 89
all 6310
imp 6311 89
imp 6312 89
imp 641 6313
imp 6314 89
imp 6315 910
imp 756 6316
imp 6308 6317
all 6318
all 6319
all 6320
* 168 832
s 6322
= 7 6323
imp 6324 89
all 6325
imp 6326 89
* 1 6323
+ 6328 5
= 876 6329
imp 6330 89
all 6331
imp 6332 89
imp 6333 89
imp 6327 6334
imp 6335 89
imp 6336 528
imp 511 6337
all 6338
all 6339
imp 1270 6288
imp 756 6341
imp 6340 6342
all 6343
all 6344
all 6345
all 6346
= 4242 1252
imp 6348 89
all 6349
imp 6350 89
imp 6351 89
imp 1250 6352
imp 6353 89
imp 6354 528
imp 511 6355
all 6356
all 6357
= 832 521
imp 6359 89
all 6360
imp 6361 89
imp 6362 89
imp 518 6363
imp 6364 89
imp 1270 6365
imp 756 6366
imp 6358 6367
all 6368
all 6369
all 6370
all 6371
all 6372
spec 1279 364 1783
spec 6373 127 6374
spec 6347 112 6375
spec 6321 17 6376
spec 6297 3451 6377
spec 6273 5 6378
spec 6260 1 6379
mp 6250 6380 1783
mp 3540 6381 1783
mp 325 6382 1783
mp 5918 6249 6383
mp 6139 6195 6384
intro 6385
= 25 690
imp 6387 89
all 6388
imp 6389 89
imp 739 3291
imp 121 6391
spec 210 5 1783
spec 6392 519 6393
= 665 6
imp 6395 89
all 6396
imp 6397 89
imp 6398 121
spec 252 5 1783
spec 6399 519 6400
mp 3540 6401 1783
mp 6390 6394 6402
mp 6124 6403 1783
mp 824 6386 6404
mp 1361 1783 6405
intro 6406
* 17 796
s 6408
+ 6409 1
s 6
* 6411 127
s 6412
= 6410 6413
imp 6414 89
all 6415
imp 6416 89
* 1 6413
+ 6418 6408
= 364 6419
imp 6420 89
all 6421
imp 6422 89
imp 6423 89
imp 6417 6424
imp 6425 89
subst 1637 5 519 1783 4998
* 3726 127
s 6428
= 3434 6429
imp 6430 89
all 6431
imp 6432 89
* 1 6429
+ 6434 3432
= 364 6435
imp 6436 89
all 6437
imp 6438 89
imp 6439 89
imp 6433 6440
imp 6441 89
* 3536 112
s 6443
= 7 6444
imp 6445 89
all 6446
imp 6447 89
* 1 6444
+ 6449 5
= 127 6450
imp 6451 89
all 6452
imp 6453 89
imp 6454 89
imp 6448 6455
imp 6456 89
= 3697 6444
imp 6458 89
all 6459
imp 6460 89
+ 6449 519
= 127 6462
imp 6463 89
all 6464
imp 6465 89
imp 6466 89
imp 6461 6467
imp 6468 89
+ 3536 1
* 3580 127
s 6471
= 6470 6472
imp 6473 89
all 6474
imp 6475 89
* 1 6472
+ 6477 690
= 364 6478
imp 6479 89
all 6480
imp 6481 89
imp 6482 89
imp 6476 6483
imp 6484 89
= 7 6472
imp 6486 89
all 6487
imp 6488 89
+ 6477 5
= 364 6490
imp 6491 89
all 6492
imp 6493 89
imp 6494 89
imp 6489 6495
imp 6496 89
= 519 1
imp 6497 6498
imp 6485 6499
* 3642 364
s 6501
= 169 6502
imp 6503 89
all 6504
imp 6505 89
* 1 6502
+ 6507 17
= 512 6508
imp 6509 89
all 6510
imp 6511 89
imp 6512 89
imp 6506 6513
imp 6514 89
= 7 6502
imp 6516 89
all 6517
imp 6518 89
+ 6507 5
= 512 6520
imp 6521 89
all 6522
imp 6523 89
imp 6524 89
imp 6519 6525
imp 6526 89
imp 6527 104
imp 6515 6528
all 6529
= 169 6201
imp 6531 89
all 6532
imp 6533 89
+ 6206 17
= 519 6535
imp 6536 89
all 6537
imp 6538 89
imp 6539 89
imp 6534 6540
imp 6541 89
imp 6214 104
imp 6542 6543
all 6544
all 6545
= 690 462
imp 6547 89
all 6548
imp 6549 89
imp 6550 89
imp 460 6551
imp 6552 89
= 690 617
imp 6554 89
all 6555
imp 6556 89
imp 6557 89
imp 616 6558
imp 6559 89
imp 6560 104
imp 6553 6561
all 6562
all 6563
all 6564
spec 630 112 1783
spec 6565 17 6566
spec 6546 519 6567
spec 6530 512 6568
spec 6500 1 6569
* 3536 364
s 6571
= 3697 6572
imp 6573 89
all 6574
imp 6575 89
* 1 6572
+ 6577 519
= 512 6578
imp 6579 89
all 6580
imp 6581 89
imp 6582 89
imp 6576 6583
imp 6584 89
= 6470 3536
imp 6586 89
all 6587
imp 6588 89
+ 3580 1
= 6590 3580
imp 6591 89
all 6592
imp 6593 89
* 3580 512
s 6595
= 7 6596
imp 6597 89
all 6598
imp 6599 89
* 1 6596
+ 6601 5
= 519 6602
imp 6603 89
all 6604
imp 6605 89
imp 6606 89
imp 6600 6607
imp 6608 89
imp 6609 6497
imp 6594 6610
spec 6184 519 1783
spec 6611 512 6612
spec 92 3451 1783
mp 6589 6613 6614
mp 6585 6615 1783
mp 6469 6570 6616
= 169 425
imp 6618 89
all 6619
imp 6620 89
* 1 425
+ 6622 17
= 364 6623
imp 6624 89
all 6625
imp 6626 89
imp 6627 89
imp 6621 6628
imp 6629 89
subst 6630 5 519 1783 1783
mp 6457 6617 6631
subst 6442 512 1 6632 1783
subst 6426 519 5 6427 6633
mp 1361 1783 6634
intro 6635
mp 6124 6407 6636
intro 6637
dne 6638
intro 6639
intro 6640
gen 6641
gen 6642
mp 3543 1783 6643
mp 5893 6644 1783
intro 6645
mp 5896 6122 6646
intro 6647
mp 5899 6067 6648
intro 6649
mp 6065 6066 6650
intro 6651
intro 6652
mp 5922 1783 1783
intro 6654
intro 6655
mp 5924 1783 6656
intro 6657
dne 6658
mp 5922 6653 6659
intro 6660
mp 5893 1783 1783
intro 6662
intro 6663
mp 5924 1783 6664
intro 6665
dne 6666
mp 5893 6661 6667
intro 6668
mp 5925 6669 1783
mp 6024 1783 6670
intro 6671
gen 6672
mp 5927 1783 6673
intro 6674
dne 6675
mp 5997 1783 6676
intro 6677
gen 6678
mp 5930 5970 6679
intro 6680
dne 6681
intro 6682
mp 679 1783 1783
intro 6684
intro 6685
mp 1189 1783 6686
intro 6687
dne 6688
mp 679 6683 6689
intro 6690
mp 1187 1783 1783
intro 6692
intro 6693
mp 1189 1783 6694
intro 6695
dne 6696
mp 1187 6691 6697
intro 6698
mp 1190 1783 1783
intro 6700
intro 6701
mp 1192 1783 6702
intro 6703
dne 6704
mp 1190 6699 6705
intro 6706
mp 1016 1783 1783
intro 6708
intro 6709
mp 1192 1783 6710
intro 6711
dne 6712
mp 1016 6707 6713
intro 6714
mp 1193 6715 1783
mp 5905 1783 6716
intro 6717
gen 6718
mp 1195 1783 6719
intro 6720
dne 6721
mp 5878 1783 6722
intro 6723
gen 6724
mp 1198 1783 6725
intro 6726
dne 6727
intro 6728
gen 6729
gen 6730
gen 6731
mp 1311 5851 6732
intro 6733
* 283 519
s 6735
= 7 6736
imp 6737 89
all 6738
imp 6739 89
* 1 6736
+ 6741 5
= 690 6742
imp 6743 89
all 6744
imp 6745 89
imp 6746 89
imp 6740 6747
imp 6748 89
imp 6749 89
all 6750
imp 1259 89
all 6752
imp 6753 89
= 796 318
imp 6755 89
all 6756
imp 6757 89
imp 6758 89
imp 307 6759
imp 6760 89
imp 6761 89
all 6762
imp 6763 89
all 6764
spec 335 512 1783
spec 6765 364 6766
spec 6754 5 6767
= 169 6736
imp 6769 89
all 6770
imp 6771 89
+ 6741 17
= 690 6773
imp 6774 89
all 6775
imp 6776 89
imp 6777 89
imp 6772 6778
imp 6779 89
* 561 690
s 6781
= 7 6782
imp 6783 89
all 6784
imp 6785 89
* 1 6782
+ 6787 5
= 789 6788
imp 6789 89
all 6790
imp 6791 89
imp 6792 89
imp 6786 6793
imp 6794 89
= 169 384
imp 6796 89
all 6797
imp 6798 89
* 1 384
+ 6800 17
= 512 6801
imp 6802 89
all 6803
imp 6804 89
imp 6805 89
imp 6799 6806
imp 6807 89
= 7 384
imp 6809 89
all 6810
imp 6811 89
+ 6800 5
= 512 6813
imp 6814 89
all 6815
imp 6816 89
imp 6817 89
imp 6812 6818
imp 6819 89
* 561 512
s 6821
= 169 6822
imp 6823 89
all 6824
imp 6825 89
* 1 6822
+ 6827 17
= 519 6828
imp 6829 89
all 6830
imp 6831 89
imp 6832 89
imp 6826 6833
imp 6834 89
= 7 6822
imp 6836 89
all 6837
imp 6838 89
+ 6827 5
= 519 6840
imp 6841 89
all 6842
imp 6843 89
imp 6844 89
imp 6839 6845
imp 6846 89
imp 6847 104
imp 6835 6848
* 563 519
s 6850
= 169 6851
imp 6852 89
all 6853
imp 6854 89
* 1 6851
+ 6856 17
= 690 6857
imp 6858 89
all 6859
imp 6860 89
imp 6861 89
imp 6855 6862
imp 6863 89
= 7 6851
imp 6865 89
all 6866
imp 6867 89
+ 6856 5
= 690 6869
imp 6870 89
all 6871
imp 6872 89
imp 6873 89
imp 6868 6874
imp 6875 89
imp 6876 104
imp 6864 6877
all 6878
* 283 690
s 6880
= 169 6881
imp 6882 89
all 6883
imp 6884 89
* 1 6881
+ 6886 17
= 789 6887
imp 6888 89
all 6889
imp 6890 89
imp 6891 89
imp 6885 6892
imp 6893 89
= 7 6881
imp 6895 89
all 6896
imp 6897 89
+ 6886 5
= 789 6899
imp 6900 89
all 6901
imp 6902 89
imp 6903 89
imp 6898 6904
imp 6905 89
imp 6906 104
imp 6894 6907
all 6908
all 6909
= 796 462
imp 6911 89
all 6912
imp 6913 89
imp 6914 89
imp 460 6915
imp 6916 89
= 796 617
imp 6918 89
all 6919
imp 6920 89
imp 6921 89
imp 616 6922
imp 6923 89
imp 6924 104
imp 6917 6925
all 6926
all 6927
all 6928
spec 630 364 1783
spec 6929 127 6930
spec 6910 17 6931
spec 6879 1 6932
spec 6849 5 6933
= 665 127
imp 6935 89
all 6936
imp 6937 89
= 562 364
imp 6939 89
all 6940
imp 6941 89
imp 6795 6847
imp 6942 6943
imp 683 6266
all 6945
spec 6946 17 1783
spec 6944 1 6947
mp 6938 6948 1783
mp 6749 6949 1783
mp 6820 6934 6950
mp 6808 6951 1783
subst 6795 1 5 6952 1783
mp 6780 1783 6953
intro 6954
gen 6955
mp 6751 6768 6956
intro 6957
dne 6958
intro 6959
intro 6960
intro 6961
gen 6962
gen 6963
gen 6964
gen 6965
gen 6966
gen 6967
gen 6968
mp 1280 6734 6969
intro 6970
= 51 1009
imp 6972 89
all 6973
imp 6974 89
imp 6975 89
imp 1007 6976
imp 6977 89
= 51 318
imp 6979 89
all 6980
imp 6981 89
imp 6982 89
imp 307 6983
imp 6984 89
s 3305
+ 6986 1
= 6987 1026
imp 6988 89
all 6989
imp 6990 89
+ 1031 3305
= 51 6992
imp 6993 89
all 6994
imp 6995 89
imp 6996 89
imp 6991 6997
imp 6998 89
imp 6985 6999
imp 1020 7000
all 7001
all 7002
imp 6978 89
imp 7003 7004
imp 7005 89
imp 7006 89
imp 6978 7007
imp 7008 89
imp 7009 89
all 7010
imp 7011 89
spec 1241 51 1783
s 3021
= 1001 7014
imp 7015 89
all 7016
imp 7017 89
* 1 7014
+ 7019 51
= 51 7020
imp 7021 89
all 7022
imp 7023 89
imp 7024 89
imp 7018 7025
imp 7026 89
* 168 51
s 7028
= 7 7029
imp 7030 89
all 7031
imp 7032 89
* 1 7029
+ 7034 5
= 51 7035
imp 7036 89
all 7037
imp 7038 89
imp 7039 89
imp 7033 7040
imp 7041 89
* 5 112
s 7043
+ 7044 1
* 1024 51
s 7046
= 7045 7047
imp 7048 89
all 7049
imp 7050 89
* 1 7047
+ 7052 7043
= 51 7053
imp 7054 89
all 7055
imp 7056 89
imp 7057 89
imp 7051 7058
imp 7059 89
imp 7042 7060
imp 1020 7061
all 7062
all 7063
imp 7027 89
imp 7064 7065
imp 7066 89
imp 7067 89
imp 7027 7068
imp 7069 89
spec 7010 51 1783
+ 1000 0
= 7072 7014
spec 7016 0 1783
= 7072 1
= 1 7014
= 7014 1
= 7014 193
refl 7014
law 7079
subst 7078 3021 51 3026 7080
subst 7077 1000 2153 2176 7081
subst 7076 7014 2153 7082 7080
= 7072 2367
refl 7072
law 7085
subst 7084 1000 2153 2176 7086
subst 7075 2762 2153 2766 7087
subst 7075 2153 7014 7083 7088
mp 7073 7074 7089
intro 7090
mp 7018 1783 7091
* 0 7014
+ 7093 51
= 51 7094
spec 7022 0 1783
= 1 7094
= 7094 1
+ 0 51
spec 3 51 1783
= 7094 2361
= 7093 1
* 0 2153
spec 49 2153 1783
= 7093 48
refl 7093
law 7106
subst 7105 7014 2153 7082 7107
subst 7102 7103 0 7104 7108
refl 7094
law 7110
subst 7101 7093 0 7109 7111
subst 7098 7099 51 7100 7112
subst 7097 7094 51 7113 7111
mp 7095 7096 7114
intro 7115
mp 7024 7092 7116
intro 7117
mp 7027 1783 7118
= 169 17
imp 7120 89
all 7121
imp 7122 89
spec 181 5 1783
= 2 17
imp 7125 89
all 7126
imp 7127 89
= 665 0
imp 7129 89
all 7130
imp 7131 89
imp 97 3291
imp 7132 7133
spec 3304 0 3306
spec 7134 5 7135
mp 1020 7136 1783
spec 97 5 1783
mp 7128 7137 7138
mp 7123 7124 7139
intro 7140
dne 7141
intro 7142
intro 7143
gen 7144
gen 7145
mp 7064 1783 7146
mp 7027 7147 7118
intro 7148
mp 7067 7119 7149
intro 7150
mp 7070 7071 7151
intro 7152
mp 7012 7013 7153
intro 7154
gen 7155
mp 1244 6971 7156
intro 7157
= 2521 17
imp 7159 89
all 7160
imp 7161 89
= 113 148
imp 7163 89
all 7164
imp 7165 89
= 128 146
imp 7167 89
all 7168
imp 7169 89
= 147 5
imp 7171 89
all 7172
imp 7173 89
imp 7174 635
imp 7170 7175
= 1713 17
imp 7177 89
all 7178
imp 7179 89
= 1713 5
imp 7181 89
all 7182
imp 7183 89
imp 108 7184
imp 7180 7185
all 7186
spec 125 17 1783
spec 7187 70 7188
spec 7176 5 7189
= 128 731
imp 7191 89
all 7192
imp 7193 89
imp 229 7194
spec 259 17 1783
spec 7195 1 7196
imp 2564 229
imp 97 7198
spec 210 0 1783
spec 7199 1 7200
mp 97 7201 2579
refl 0
law 7203
subst 191 0 1 1783 7204
mp 191 1783 7205
intro 7206
mp 2564 7202 7207
mp 229 7197 7208
mp 7166 7190 7209
= 148 1
imp 7211 7174
spec 110 70 1783
spec 7212 5 7213
mp 1205 7214 1783
mp 7162 7210 7215
intro 7216
mul0 17
law 7218
= 148 238
refl 70
law 7221
subst 7220 1 0 1783 7222
subst 7211 2514 0 7219 7223
= 1 148
subst 7225 70 5 1783 7222
subst 738 70 0 7224 7226
mp 1636 1783 7227
intro 7228
mp 192 7217 7229
mp 117 1783 7230
intro 7231
gen 7232
mp 1207 1783 7233
intro 7234
dne 7235
intro 7236
intro 7237
gen 7238
gen 7239
mp 1212 7158 7240
intro 7241
imp 1122 229
all 7243
imp 1201 7244
all 7245
imp 1067 229
all 7247
ind 1201
imp 5464 1068
spec 1070 5 1783
spec 7250 1 7251
mp 1067 7252 1783
subst 4060 1 51 7253 4062
spec 92 51 1783
subst 229 51 1 7254 7255
intro 7256
gen 7257
mp 7248 7249 7258
= 5 5014
imp 7260 89
imp 5493 7261
imp 7262 89
imp 7263 89
all 7264
imp 7265 89
imp 5433 7266
imp 4832 89
imp 4613 7268
all 7269
spec 1183 17 1783
spec 7270 5 7271
spec 7267 1 7272
mp 1122 7273 1783
mp 1174 1783 1783
intro 7275
intro 7276
mp 1176 1783 7277
intro 7278
dne 7279
subst 1637 5 1173 7280 4998
spec 236 1 1783
spec 235 112 7282
imp 5493 229
spec 7284 1 1783
mp 1172 1783 1783
intro 7286
intro 7287
mp 1176 1783 7288
intro 7289
dne 7290
mp 1172 7285 7291
mp 229 7283 7292
mp 359 7293 1783
subst 229 1173 5 7281 7294
mp 225 1783 7295
intro 7296
gen 7297
mp 1179 7274 7298
intro 7299
dne 7300
intro 7301
gen 7302
intro 7303
gen 7304
mp 7246 7259 7305
intro 7306
gen 7307
mp 1204 7242 7308
intro 7309
imp 5499 89
= 112 2258
imp 7312 89
imp 3478 7313
imp 7314 89
imp 7315 89
all 7316
imp 7317 89
* 563 17
s 7319
= 7 7320
imp 7321 89
all 7322
imp 7323 89
* 1 7320
+ 7325 5
= 112 7326
imp 7327 89
all 7328
imp 7329 89
imp 7330 89
imp 7324 7331
imp 7332 89
imp 7333 89
all 7334
imp 6038 89
all 7336
imp 7337 89
all 7338
spec 335 5 1783
spec 7339 1 7340
spec 333 112 7341
= 127 2295
imp 7343 89
imp 5633 7344
imp 7345 89
imp 7346 89
all 7347
imp 7348 89
spec 7347 1 1783
= 127 1009
imp 7351 89
all 7352
imp 7353 89
imp 7354 89
imp 1007 7355
imp 7356 89
= 512 318
imp 7358 89
all 7359
imp 7360 89
imp 7361 89
imp 307 7362
imp 7363 89
= 512 1354
imp 7365 89
all 7366
imp 7367 89
imp 7368 89
imp 1353 7369
imp 7370 89
imp 7364 7371
imp 824 7372
all 7373
all 7374
= 169 1428
imp 7376 89
all 7377
imp 7378 89
+ 1433 17
= 127 7380
imp 7381 89
all 7382
imp 7383 89
imp 7384 89
imp 7379 7385
imp 7386 89
imp 7387 89
imp 7375 7388
imp 7389 89
imp 7390 89
imp 7357 7391
imp 7392 89
imp 7393 89
all 7394
imp 7395 89
spec 3476 17 1783
= 1001 3310
imp 7398 89
all 7399
imp 7400 89
+ 6106 51
= 112 7402
imp 7403 89
all 7404
imp 7405 89
imp 7406 89
imp 7401 7407
imp 7408 89
* 1024 127
s 7410
= 1129 7411
imp 7412 89
all 7413
imp 7414 89
* 1 7411
+ 7416 1127
= 364 7417
imp 7418 89
all 7419
imp 7420 89
imp 7421 89
imp 7415 7422
imp 7423 89
imp 1270 7424
imp 1126 7425
all 7426
all 7427
imp 7428 7334
imp 7429 89
imp 7430 89
imp 7409 7431
imp 7432 89
spec 7394 5 1783
mp 7409 1783 1783
= 665 3536
imp 7436 89
all 7437
imp 7438 89
* 869 364
s 7440
= 1349 7441
imp 7442 89
all 7443
imp 7444 89
* 1 7441
+ 7446 1347
= 512 7447
imp 7448 89
all 7449
imp 7450 89
imp 7451 89
imp 7445 7452
imp 7453 89
imp 6820 7454
imp 7439 7455
* 1024 512
s 7457
= 3434 7458
imp 7459 89
all 7460
imp 7461 89
* 1 7458
+ 7463 3432
= 519 7464
imp 7465 89
all 7466
imp 7467 89
imp 7468 89
imp 7462 7469
imp 7470 89
imp 528 7471
imp 3584 7472
all 7473
spec 7474 5 1783
spec 7456 1 7475
= 2284 3451
imp 7477 89
all 7478
imp 7479 89
= 665 690
imp 7481 89
all 7482
imp 7483 89
+ 690 1
= 7485 5
imp 7486 89
all 7487
imp 7488 89
imp 7489 3291
imp 7484 7490
spec 3304 512 3306
spec 7491 936 7492
mp 1126 7493 1783
spec 102 512 1783
mp 7480 7494 7495
mp 4836 7476 7496
mp 1270 7497 1783
intro 7498
intro 7499
gen 7500
gen 7501
mp 7428 1783 7502
mp 7333 7503 1783
intro 7504
mp 7430 7435 7505
intro 7506
mp 7433 7434 7507
intro 7508
mp 7396 7397 7509
intro 7510
mp 3478 1783 7511
* 4840 17
s 7513
= 1023 7514
imp 7515 89
all 7516
imp 7517 89
* 1 7514
+ 7519 1021
= 112 7520
imp 7521 89
all 7522
imp 7523 89
imp 7524 89
imp 7518 7525
imp 7526 89
= 562 7514
imp 7528 89
all 7529
imp 7530 89
+ 7519 127
= 112 7532
imp 7533 89
all 7534
imp 7535 89
imp 7536 89
imp 7531 7537
imp 7538 89
* 3547 112
s 7540
= 3575 7541
imp 7542 89
all 7543
imp 7544 89
* 1 7541
+ 7546 364
= 127 7547
imp 7548 89
all 7549
imp 7550 89
imp 7551 89
imp 7545 7552
imp 7553 89
= 7 7541
imp 7555 89
all 7556
imp 7557 89
+ 7546 5
= 127 7559
imp 7560 89
all 7561
imp 7562 89
imp 7563 89
imp 7558 7564
imp 7565 89
imp 7566 5644
imp 7554 7567
* 3591 127
s 7569
= 169 7570
imp 7571 89
all 7572
imp 7573 89
* 1 7570
+ 7575 17
= 364 7576
imp 7577 89
all 7578
imp 7579 89
imp 7580 89
imp 7574 7581
imp 7582 89
= 7 7570
imp 7584 89
all 7585
imp 7586 89
+ 7575 5
= 364 7588
imp 7589 89
all 7590
imp 7591 89
imp 7592 89
imp 7587 7593
imp 7594 89
imp 7595 104
imp 7583 7596
all 7597
imp 6820 104
imp 6808 7599
all 7600
all 7601
= 519 462
imp 7603 89
all 7604
imp 7605 89
imp 7606 89
imp 460 7607
imp 7608 89
= 519 617
imp 7610 89
all 7611
imp 7612 89
imp 7613 89
imp 616 7614
imp 7615 89
imp 7616 104
imp 7609 7617
all 7618
all 7619
all 7620
spec 630 17 1783
spec 7621 5 7622
spec 7602 561 7623
spec 7598 112 7624
spec 7568 2258 7625
mp 7539 7626 1783
= 3575 563
imp 7628 89
all 7629
imp 7630 89
= 3637 936
imp 7632 89
all 7633
imp 7634 89
* 936 112
s 7636
= 7 7637
imp 7638 89
all 7639
imp 7640 89
* 1 7637
+ 7642 5
= 127 7643
imp 7644 89
all 7645
imp 7646 89
imp 7647 89
imp 7641 7648
imp 7649 89
= 1078 7541
imp 7651 89
all 7652
imp 7653 89
+ 7546 1076
= 127 7655
imp 7656 89
all 7657
imp 7658 89
imp 7659 89
imp 7654 7660
imp 7661 89
imp 7650 7662
imp 7635 7663
imp 4836 7425
all 7665
spec 7666 127 1783
spec 7664 1 7667
spec 92 561 1783
mp 7631 7668 7669
mp 7333 7670 1783
mp 7527 7627 7671
mp 7312 7512 7672
intro 7673
mp 7315 7350 7674
intro 7675
mp 7349 1783 7676
intro 7677
gen 7678
mp 7335 7342 7679
intro 7680
dne 7681
intro 7682
mp 1110 1783 1783
intro 7684
intro 7685
mp 1112 1783 7686
intro 7687
dne 7688
mp 1110 7683 7689
intro 7690
mp 1094 1783 1783
intro 7692
intro 7693
mp 1112 1783 7694
intro 7695
dne 7696
mp 1094 7691 7697
intro 7698
mp 1113 1783 1783
intro 7700
intro 7701
mp 1115 1783 7702
intro 7703
dne 7704
mp 1113 7699 7705
intro 7706
mp 1115 1783 6710
intro 7708
dne 7709
mp 1016 7707 7710
intro 7711
mp 1116 7712 1783
mp 7318 1783 7713
intro 7714
gen 7715
mp 1118 1783 7716
intro 7717
dne 7718
mp 7311 1783 7719
intro 7720
gen 7721
mp 1121 1783 7722
intro 7723
dne 7724
intro 7725
gen 7726
gen 7727
gen 7728
mp 1184 7310 7729
intro 7730
= 5 51
= 17 51
= 562 3310
imp 7734 89
all 7735
imp 7736 89
+ 6106 127
= 112 7738
imp 7739 89
all 7740
imp 7741 89
imp 7742 89
imp 7737 7743
imp 7744 89
imp 6114 1918
imp 7745 7746
= 169 3321
imp 7748 89
all 7749
imp 7750 89
+ 6072 17
= 127 7752
imp 7753 89
all 7754
imp 7755 89
imp 7756 89
imp 7751 7757
imp 7758 89
= 7 3321
imp 7760 89
all 7761
imp 7762 89
+ 6072 5
= 127 7764
imp 7765 89
all 7766
imp 7767 89
imp 7768 89
imp 7763 7769
imp 7770 89
imp 7771 104
imp 7759 7772
all 7773
= 512 462
imp 7775 89
all 7776
imp 7777 89
imp 7778 89
imp 460 7779
imp 7780 89
= 512 617
imp 7782 89
all 7783
imp 7784 89
imp 7785 89
imp 616 7786
imp 7787 89
imp 7788 104
imp 7781 7789
all 7790
all 7791
all 7792
spec 630 5 1783
spec 7793 1 7794
spec 628 0 7795
spec 7774 17 7796
spec 7747 51 7797
mp 1055 7798 1783
mp 1016 7799 1783
intro 7800
mp 1055 1783 1783
intro 7802
intro 7803
mp 1057 1783 7804
intro 7805
dne 7806
mp 1055 7801 7807
intro 7808
mp 1043 1783 1783
intro 7810
intro 7811
mp 1057 1783 7812
intro 7813
dne 7814
mp 1043 7809 7815
intro 7816
mp 1058 1783 1783
intro 7818
intro 7819
mp 1060 1783 7820
intro 7821
dne 7822
mp 1058 7817 7823
intro 7824
mp 1060 1783 6710
intro 7826
dne 7827
mp 1016 7825 7828
intro 7829
mp 1061 7830 1783
mp 7733 1783 7831
intro 7832
gen 7833
mp 1063 1783 7834
intro 7835
dne 7836
mp 7732 1783 7837
intro 7838
gen 7839
mp 1066 1783 7840
intro 7841
dne 7842
intro 7843
gen 7844
gen 7845
mp 1071 7731 7846
intro 7847
* 561 17
+ 7849 1
= 7850 148
imp 7851 89
all 7852
imp 7853 89
= 988 7849
imp 7855 89
all 7856
imp 7857 89
* 563 112
= 1387 7859
imp 7860 89
all 7861
imp 7862 89
+ 7859 1
= 7864 5
imp 7865 89
all 7866
imp 7867 89
= 1387 5
imp 7869 89
all 7870
imp 7871 89
imp 7868 7872
imp 7863 7873
= 4925 17
imp 7875 89
all 7876
imp 7877 89
= 4925 5
imp 7879 89
all 7880
imp 7881 89
imp 108 7882
imp 7878 7883
all 7884
s 148
spec 125 7886 1783
spec 7885 4295 7887
spec 7874 70 7888
+ 146 51
+ 7890 1
= 7891 7849
imp 7892 89
all 7893
imp 7894 89
= 988 7890
imp 7896 89
all 7897
imp 7898 89
+ 1385 51
= 1387 7900
imp 7901 89
all 7902
imp 7903 89
+ 7900 1
= 7905 5
imp 7906 89
all 7907
imp 7908 89
imp 7909 7872
imp 7904 7910
+ 148 51
spec 7885 7912 7887
spec 7911 4295 7913
= 7886 7912
= 987 1
imp 7916 7872
spec 110 7886 1783
spec 7917 7912 7918
+ 51 7043
= 1 7890
= 7890 1
+ 7043 51
+ 5944 1
+ 1 5944
= 7924 7925
spec 15 7043 1783
spec 7926 51 7927
= 7890 2361
spec 5015 5 5016
refl 7912
law 7931
subst 7929 148 7043 7930 7932
subst 7922 7923 7920 7928 7933
subst 7921 7912 7920 7934 7932
+ 5944 51
= 1 7936
= 7936 1
+ 7043 0
s 7939
+ 5944 0
s 7941
= 7942 193
add0 7043
law 7944
refl 7940
law 7946
subst 7943 7939 7043 7945 7947
addS 7043 0
law 7949
subst 7938 7940 7044 7948 7950
refl 7923
law 7952
subst 7937 7923 7044 7951 7953
= 987 193
refl 7886
law 7956
subst 7955 148 7043 7930 7957
subst 7916 7044 7923 7954 7958
subst 7916 7923 7920 7928 7959
subst 7916 7920 7912 7935 7960
mp 7915 7919 7961
mp 7899 7914 7962
+ 146 17
+ 7964 1
= 7965 7849
imp 7966 89
all 7967
imp 7968 89
= 7891 7964
imp 7970 89
all 7971
imp 7972 89
+ 1385 112
= 7905 7974
imp 7975 89
all 7976
imp 7977 89
+ 7974 1
= 7979 5
imp 7980 89
all 7981
imp 7982 89
imp 7983 7909
imp 7978 7984
+ 4923 51
+ 7986 1
= 7987 17
imp 7988 89
all 7989
imp 7990 89
= 7987 5
imp 7992 89
all 7993
imp 7994 89
imp 108 7995
imp 7991 7996
all 7997
+ 148 5
spec 125 7912 1783
spec 7998 7999 8000
spec 7985 4295 8001
= 147 146
imp 8003 89
all 8004
imp 8005 89
+ 1385 1
= 8007 1385
imp 8008 89
all 8009
imp 8010 89
+ 1385 5
= 7905 8012
imp 8013 89
all 8014
imp 8015 89
imp 229 8016
imp 8011 8017
+ 4923 1
= 8019 4923
imp 8020 89
all 8021
imp 8022 89
+ 4923 17
+ 8024 1
+ 4923 5
= 8025 8026
imp 8027 89
all 8028
imp 8029 89
imp 108 8030
imp 8023 8031
all 8032
* 519 364
+ 8034 1
= 8035 112
imp 8036 89
all 8037
imp 8038 89
+ 8034 17
+ 8040 1
= 8041 135
imp 8042 89
all 8043
imp 8044 89
imp 108 8045
imp 8039 8046
all 8047
all 8048
spec 144 148 1783
spec 8049 148 8050
spec 8033 51 8051
spec 8018 5 8052
spec 92 148 1783
mp 8006 8053 8054
mp 225 8055 1783
mp 7973 8002 8056
= 7999 4295
= 7964 1
imp 8059 7983
spec 110 7999 1783
spec 8060 4295 8061
+ 5 7043
= 1 7849
= 7849 1
* 2184 5
* 2106 17
= 8067 1
+ 1002 148
+ 3309 146
= 8070 1
+ 5 148
+ 17 146
= 8073 25
refl 8072
law 8075
subst 8074 148 7043 7930 8076
+ 1 146
= 8070 8078
refl 8069
law 8080
subst 8079 1002 5 3342 8081
subst 8071 8072 8063 8077 8082
* 2106 1
+ 55 2439
= 8084 8085
spec 3062 112 3063
spec 8086 5 8087
subst 8068 8069 8063 8083 8088
= 7849 5776
= 561 1
= 128 2069
spec 15 112 1783
spec 8092 51 8093
= 1 5140
= 5140 1
+ 127 0
s 8097
= 8098 193
add0 112
law 8100
refl 5108
law 8102
subst 8099 4801 112 8101 8103
addS 112 0
law 8105
subst 8096 5108 283 8104 8106
refl 5105
law 8108
subst 8095 5105 283 8107 8109
subst 8091 5105 2184 8094 8110
refl 4295
law 8112
subst 8090 283 2184 8111 8113
subst 8065 8066 8063 8089 8114
subst 8064 4295 8063 8115 8113
+ 7043 5
spec 7926 5 7927
= 7964 42
refl 7999
law 8120
subst 8119 148 7043 7930 8121
subst 8059 8117 8063 8118 8122
subst 8059 8063 4295 8116 8123
mp 8058 8062 8124
mp 7969 8057 8125
mp 7895 7963 8126
mp 7858 7889 8127
= 7864 731
imp 8129 89
all 8130
imp 8131 89
imp 121 8132
imp 3579 8133
* 936 17
+ 8135 1
= 8136 5025
imp 8137 89
all 8138
imp 8139 89
imp 108 8140
imp 3641 8141
all 8142
* 3451 17
+ 8144 1
= 8145 148
imp 8146 89
all 8147
imp 8148 89
imp 108 8149
imp 3701 8150
all 8151
all 8152
spec 157 283 1783
spec 8153 17 8154
spec 8143 5 8155
spec 8134 1 8156
mp 986 8157 1783
mp 108 8158 1783
mp 7854 8128 8159
intro 8160
intro 8161
intro 8162
gen 8163
gen 8164
gen 8165
gen 8166
mp 999 7848 8167
intro 8168
* 3451 796
s 8170
= 665 8171
imp 8172 89
all 8173
imp 8174 89
* 1 8171
+ 8176 112
= 825 8177
imp 8178 89
all 8179
imp 8180 89
imp 8181 89
imp 8175 8182
imp 8183 89
* 3451 690
s 8185
= 7 8186
imp 8187 89
all 8188
imp 8189 89
* 1 8186
+ 8191 5
= 789 8192
imp 8193 89
all 8194
imp 8195 89
imp 8196 89
imp 8190 8197
imp 8198 89
imp 8199 738
imp 8184 8200
* 3536 825
s 8202
= 169 8203
imp 8204 89
all 8205
imp 8206 89
* 1 8203
+ 8208 17
= 832 8209
imp 8210 89
all 8211
imp 8212 89
imp 8213 89
imp 8207 8214
imp 8215 89
* 3536 789
s 8217
= 7 8218
imp 8219 89
all 8220
imp 8221 89
* 1 8218
+ 8223 5
= 796 8224
imp 8225 89
all 8226
imp 8227 89
imp 8228 89
imp 8222 8229
imp 8230 89
imp 8231 104
imp 8216 8232
all 8233
= 2228 512
imp 8235 89
all 8236
imp 8237 89
= 8 519
imp 8239 89
all 8240
imp 8241 89
* 283 832
s 8243
= 169 8244
imp 8245 89
all 8246
imp 8247 89
* 1 8244
+ 8249 17
= 876 8250
imp 8251 89
all 8252
imp 8253 89
imp 8254 89
imp 8248 8255
imp 8256 89
* 283 796
s 8258
= 7 8259
imp 8260 89
all 8261
imp 8262 89
* 1 8259
+ 8264 5
= 825 8265
imp 8266 89
all 8267
imp 8268 89
imp 8269 89
imp 8263 8270
imp 8271 89
imp 8272 104
imp 8257 8273
all 8274
all 8275
imp 8242 8276
= 169 871
imp 8278 89
all 8279
imp 8280 89
+ 877 17
= 876 8282
imp 8283 89
all 8284
imp 8285 89
imp 8286 89
imp 8281 8287
imp 8288 89
imp 925 104
imp 8289 8290
all 8291
all 8292
imp 1905 8293
imp 8277 8294
all 8295
= 2 512
imp 8297 89
all 8298
imp 8299 89
* 51 825
s 8301
= 169 8302
imp 8303 89
all 8304
imp 8305 89
* 1 8302
+ 8307 17
= 832 8308
imp 8309 89
all 8310
imp 8311 89
imp 8312 89
imp 8306 8313
imp 8314 89
= 7 791
imp 8316 89
all 8317
imp 8318 89
+ 797 5
= 796 8320
imp 8321 89
all 8322
imp 8323 89
imp 8324 89
imp 8319 8325
imp 8326 89
imp 8327 104
imp 8315 8328
all 8329
all 8330
imp 8300 8331
ind 8277
= 3575 791
imp 8334 89
all 8335
imp 8336 89
+ 797 364
= 796 8338
imp 8339 89
all 8340
imp 8341 89
imp 8342 89
imp 8337 8343
imp 8344 89
* 51 796
s 8346
= 3637 8347
imp 8348 89
all 8349
imp 8350 89
* 1 8347
+ 8352 512
= 825 8353
imp 8354 89
all 8355
imp 8356 89
imp 8357 89
imp 8351 8358
imp 8359 89
= 7 8347
imp 8361 89
all 8362
imp 8363 89
+ 8352 5
= 825 8365
imp 8366 89
all 8367
imp 8368 89
imp 8369 89
imp 8364 8370
imp 8371 89
= 364 1
imp 8372 8373
imp 8360 8374
= 7 8302
imp 8376 89
all 8377
imp 8378 89
+ 8307 5
= 832 8380
imp 8381 89
all 8382
imp 8383 89
imp 8384 89
imp 8379 8385
imp 8386 89
imp 8387 104
imp 8315 8388
all 8389
= 7 8244
imp 8391 89
all 8392
imp 8393 89
+ 8249 5
= 876 8395
imp 8396 89
all 8397
imp 8398 89
imp 8399 89
imp 8394 8400
imp 8401 89
imp 8402 104
imp 8257 8403
all 8404
all 8405
= 4242 462
imp 8407 89
all 8408
imp 8409 89
imp 8410 89
imp 460 8411
imp 8412 89
= 4242 617
imp 8414 89
all 8415
imp 8416 89
imp 8417 89
imp 616 8418
imp 8419 89
imp 8420 104
imp 8413 8421
all 8422
all 8423
all 8424
spec 630 789 1783
spec 8425 690 8426
spec 8406 0 8427
spec 8390 127 8428
spec 8375 1 8429
mp 8345 8430 1783
mp 8327 8431 1783
= 3575 8302
imp 8433 89
all 8434
imp 8435 89
+ 8307 364
= 832 8437
imp 8438 89
all 8439
imp 8440 89
imp 8441 89
imp 8436 8442
imp 8443 89
* 51 832
s 8445
= 665 8446
imp 8447 89
all 8448
imp 8449 89
* 1 8446
+ 8451 112
= 876 8452
imp 8453 89
all 8454
imp 8455 89
imp 8456 89
imp 8450 8457
imp 8458 89
= 7 8446
imp 8460 89
all 8461
imp 8462 89
+ 8451 5
= 876 8464
imp 8465 89
all 8466
imp 8467 89
imp 8468 89
imp 8463 8469
imp 8470 89
imp 8471 738
imp 8459 8472
* 51 876
s 8474
= 169 8475
imp 8476 89
all 8477
imp 8478 89
* 1 8475
+ 8480 17
= 4242 8481
imp 8482 89
all 8483
imp 8484 89
imp 8485 89
imp 8479 8486
imp 8487 89
= 7 8475
imp 8489 89
all 8490
imp 8491 89
+ 8480 5
= 4242 8493
imp 8494 89
all 8495
imp 8496 89
imp 8497 89
imp 8492 8498
imp 8499 89
imp 8500 104
imp 8488 8501
all 8502
* 283 4242
s 8504
= 169 8505
imp 8506 89
all 8507
imp 8508 89
* 1 8505
+ 8510 17
= 4509 8511
imp 8512 89
all 8513
imp 8514 89
imp 8515 89
imp 8509 8516
imp 8517 89
= 7 8505
imp 8519 89
all 8520
imp 8521 89
+ 8510 5
= 4509 8523
imp 8524 89
all 8525
imp 8526 89
imp 8527 89
imp 8522 8528
imp 8529 89
imp 8530 104
imp 8518 8531
all 8532
all 8533
v n16
= 8535 462
imp 8536 89
all 8537
imp 8538 89
imp 8539 89
imp 460 8540
imp 8541 89
= 8535 617
imp 8543 89
all 8544
imp 8545 89
imp 8546 89
imp 616 8547
imp 8548 89
imp 8549 104
imp 8542 8550
all 8551
all 8552
all 8553
spec 630 825 1783
spec 8554 796 8555
spec 8534 0 8556
spec 8503 5 8557
spec 8473 127 8558
mp 8315 8559 1783
mp 8444 8560 1783
subst 738 127 1 8432 8561
intro 8562
intro 8563
gen 8564
gen 8565
intro 8566
mp 8332 8333 8567
* 561 876
s 8569
= 7 8570
imp 8571 89
all 8572
imp 8573 89
* 1 8570
+ 8575 5
= 4242 8576
imp 8577 89
all 8578
imp 8579 89
imp 8580 89
imp 8574 8581
imp 8582 89
imp 8583 89
all 8584
* 168 4242
s 8586
= 7 8587
imp 8588 89
all 8589
imp 8590 89
* 1 8587
+ 8592 5
= 4509 8593
imp 8594 89
all 8595
imp 8596 89
imp 8597 89
imp 8591 8598
imp 8599 89
imp 8600 89
all 8601
imp 8602 89
= 8535 318
imp 8604 89
all 8605
imp 8606 89
imp 8607 89
imp 307 8608
imp 8609 89
imp 8610 89
all 8611
imp 8612 89
all 8613
spec 335 832 1783
spec 8614 825 8615
spec 8603 17 8616
* 563 832
s 8618
= 7 8619
imp 8620 89
all 8621
imp 8622 89
* 1 8619
+ 8624 5
= 876 8625
imp 8626 89
all 8627
imp 8628 89
imp 8629 89
imp 8623 8630
imp 8631 89
imp 8632 89
all 8633
* 168 876
s 8635
= 7 8636
imp 8637 89
all 8638
imp 8639 89
* 1 8636
+ 8641 5
= 4242 8642
imp 8643 89
all 8644
imp 8645 89
imp 8646 89
imp 8640 8647
imp 8648 89
imp 8649 89
all 8650
imp 8651 89
= 4509 318
imp 8653 89
all 8654
imp 8655 89
imp 8656 89
imp 307 8657
imp 8658 89
imp 8659 89
all 8660
imp 8661 89
all 8662
spec 335 825 1783
spec 8663 796 8664
spec 8652 112 8665
= 796 0
+ 856 789
= 1 8668
imp 8667 8669
= 216 825
imp 8671 89
all 8672
imp 8673 89
= 7 825
imp 8675 89
all 8676
imp 8677 89
* 825 1
+ 8679 5
+ 1592 796
= 8680 8681
imp 8682 89
all 8683
imp 8684 89
imp 8685 89
imp 8678 8686
imp 8687 89
imp 8674 8688
imp 8689 89
imp 8670 8690
imp 8691 89
* 3547 4509
s 8693
= 7 8694
imp 8695 89
all 8696
imp 8697 89
* 1 8694
+ 8699 5
= 8535 8700
imp 8701 89
all 8702
imp 8703 89
imp 8704 89
imp 8698 8705
imp 8706 89
imp 8707 89
imp 8692 8708
imp 8709 89
imp 8710 89
all 8711
* 563 4242
s 8713
= 169 8714
imp 8715 89
all 8716
imp 8717 89
* 1 8714
+ 8719 17
= 4509 8720
imp 8721 89
all 8722
imp 8723 89
imp 8724 89
imp 8718 8725
imp 8726 89
= 3575 825
imp 8728 89
all 8729
imp 8730 89
= 3637 832
imp 8732 89
all 8733
imp 8734 89
* 936 4509
s 8736
= 7 8737
imp 8738 89
all 8739
imp 8740 89
* 1 8737
+ 8742 5
= 8535 8743
imp 8744 89
all 8745
imp 8746 89
imp 8747 89
imp 8741 8748
imp 8749 89
= 825 0
+ 339 796
= 1 8752
imp 8751 8753
= 216 832
imp 8755 89
all 8756
imp 8757 89
= 7 832
imp 8759 89
all 8760
imp 8761 89
* 832 1
+ 8763 5
+ 856 825
= 8764 8765
imp 8766 89
all 8767
imp 8768 89
imp 8769 89
imp 8762 8770
imp 8771 89
imp 8758 8772
imp 8773 89
imp 8754 8774
imp 8775 89
* 3591 8535
s 8777
= 7 8778
imp 8779 89
all 8780
imp 8781 89
v n17
* 1 8778
+ 8784 5
= 8783 8785
imp 8786 89
all 8787
imp 8788 89
imp 8789 89
imp 8782 8790
imp 8791 89
imp 8792 89
imp 8776 8793
imp 8794 89
imp 8795 89
all 8796
imp 8797 89
imp 8750 8798
imp 8735 8799
= 169 876
imp 8801 89
all 8802
imp 8803 89
* 168 8535
s 8805
= 7 8806
imp 8807 89
all 8808
imp 8809 89
* 1 8806
+ 8811 5
= 8783 8812
imp 8813 89
all 8814
imp 8815 89
imp 8816 89
imp 8810 8817
imp 8818 89
= 832 0
+ 339 825
= 1 8821
imp 8820 8822
= 216 876
imp 8824 89
all 8825
imp 8826 89
= 7 876
imp 8828 89
all 8829
imp 8830 89
* 876 1
+ 8832 5
+ 856 832
= 8833 8834
imp 8835 89
all 8836
imp 8837 89
imp 8838 89
imp 8831 8839
imp 8840 89
imp 8827 8841
imp 8842 89
imp 8823 8843
imp 8844 89
* 869 8783
s 8846
= 7 8847
imp 8848 89
all 8849
imp 8850 89
v n18
* 1 8847
+ 8853 5
= 8852 8854
imp 8855 89
all 8856
imp 8857 89
imp 8858 89
imp 8851 8859
imp 8860 89
imp 8861 89
imp 8845 8862
imp 8863 89
imp 8864 89
all 8865
imp 8866 89
imp 8819 8867
imp 8804 8868
all 8869
spec 8870 127 1783
spec 8800 5 8871
mp 8731 8872 1783
mp 8727 8873 1783
= 127 112
+ 856 796
= 1 8876
imp 8751 8877
+ 1592 825
= 8764 8879
imp 8880 89
all 8881
imp 8882 89
imp 8883 89
imp 8762 8884
imp 8885 89
imp 8758 8886
imp 8887 89
imp 8878 8888
imp 8889 89
* 3591 4242
s 8891
= 7 8892
imp 8893 89
all 8894
imp 8895 89
* 1 8892
+ 8897 5
= 4509 8898
imp 8899 89
all 8900
imp 8901 89
imp 8902 89
imp 8896 8903
imp 8904 89
imp 8905 89
imp 8890 8906
imp 8907 89
imp 8908 89
all 8909
* 936 876
s 8911
= 169 8912
imp 8913 89
all 8914
imp 8915 89
* 1 8912
+ 8917 17
= 4242 8918
imp 8919 89
all 8920
imp 8921 89
imp 8922 89
imp 8916 8923
imp 8924 89
= 3697 876
imp 8926 89
all 8927
imp 8928 89
* 3451 4242
s 8930
= 7 8931
imp 8932 89
all 8933
imp 8934 89
* 1 8931
+ 8936 5
= 4509 8937
imp 8938 89
all 8939
imp 8940 89
imp 8941 89
imp 8935 8942
imp 8943 89
* 3650 4509
s 8945
= 7 8946
imp 8947 89
all 8948
imp 8949 89
* 1 8946
+ 8951 5
= 8535 8952
imp 8953 89
all 8954
imp 8955 89
imp 8956 89
imp 8950 8957
imp 8958 89
imp 8959 89
imp 8845 8960
imp 8961 89
imp 8962 89
all 8963
imp 8964 89
imp 8944 8965
imp 8929 8966
= 169 4242
imp 8968 89
all 8969
imp 8970 89
* 168 4509
s 8972
= 7 8973
imp 8974 89
all 8975
imp 8976 89
* 1 8973
+ 8978 5
= 8535 8979
imp 8980 89
all 8981
imp 8982 89
imp 8983 89
imp 8977 8984
imp 8985 89
= 876 0
+ 339 832
= 1 8988
imp 8987 8989
= 216 4242
imp 8991 89
all 8992
imp 8993 89
= 7 4242
imp 8995 89
all 8996
imp 8997 89
* 4242 1
+ 8999 5
+ 856 876
= 9000 9001
imp 9002 89
all 9003
imp 9004 89
imp 9005 89
imp 8998 9006
imp 9007 89
imp 8994 9008
imp 9009 89
imp 8990 9010
imp 9011 89
* 869 8535
s 9013
= 7 9014
imp 9015 89
all 9016
imp 9017 89
* 1 9014
+ 9019 5
= 8783 9020
imp 9021 89
all 9022
imp 9023 89
imp 9024 89
imp 9018 9025
imp 9026 89
imp 9027 89
imp 9012 9028
imp 9029 89
imp 9030 89
all 9031
imp 9032 89
imp 8986 9033
imp 8971 9034
all 9035
spec 9036 364 1783
spec 8967 5 9037
mp 8735 9038 1783
mp 8925 9039 1783
= 364 127
= 512 1
= 3575 8892
imp 9043 89
all 9044
imp 9045 89
+ 8897 364
= 4509 9047
imp 9048 89
all 9049
imp 9050 89
imp 9051 89
imp 9046 9052
imp 9053 89
= 169 8946
imp 9055 89
all 9056
imp 9057 89
+ 8951 17
= 8535 9059
imp 9060 89
all 9061
imp 9062 89
imp 9063 89
imp 9058 9064
imp 9065 89
imp 8959 104
imp 9066 9067
* 3726 8535
s 9069
= 169 9070
imp 9071 89
all 9072
imp 9073 89
* 1 9070
+ 9075 17
= 8783 9076
imp 9077 89
all 9078
imp 9079 89
imp 9080 89
imp 9074 9081
imp 9082 89
= 7 9070
imp 9084 89
all 9085
imp 9086 89
+ 9075 5
= 8783 9088
imp 9089 89
all 9090
imp 9091 89
imp 9092 89
imp 9087 9093
imp 9094 89
imp 9095 104
imp 9083 9096
all 9097
* 283 8783
s 9099
= 169 9100
imp 9101 89
all 9102
imp 9103 89
* 1 9100
+ 9105 17
= 8852 9106
imp 9107 89
all 9108
imp 9109 89
imp 9110 89
imp 9104 9111
imp 9112 89
= 7 9100
imp 9114 89
all 9115
imp 9116 89
+ 9105 5
= 8852 9118
imp 9119 89
all 9120
imp 9121 89
imp 9122 89
imp 9117 9123
imp 9124 89
imp 9125 104
imp 9113 9126
all 9127
all 9128
v n19
= 9130 462
imp 9131 89
all 9132
imp 9133 89
imp 9134 89
imp 460 9135
imp 9136 89
= 9130 617
imp 9138 89
all 9139
imp 9140 89
imp 9141 89
imp 616 9142
imp 9143 89
imp 9144 104
imp 9137 9145
all 9146
all 9147
all 9148
spec 630 4242 1783
spec 9149 876 9150
spec 9129 936 9151
spec 9098 1 9152
spec 9068 127 9153
mp 8905 9154 1783
mp 9054 9155 1783
= 5 8876
imp 8751 9157
= 169 832
imp 9159 89
all 9160
imp 9161 89
+ 8763 17
= 9163 8879
imp 9164 89
all 9165
imp 9166 89
imp 9167 89
imp 9162 9168
imp 9169 89
imp 8758 9170
imp 9171 89
imp 9158 9172
imp 9173 89
= 17 8879
imp 8820 9175
= 665 876
imp 9177 89
all 9178
imp 9179 89
+ 8832 112
* 127 127
+ 9182 832
= 9181 9183
imp 9184 89
all 9185
imp 9186 89
imp 9187 89
imp 9180 9188
imp 9189 89
imp 8827 9190
imp 9191 89
imp 9176 9192
imp 9193 89
= 1 8879
imp 8820 9195
= 8833 9183
imp 9197 89
all 9198
imp 9199 89
imp 9200 89
imp 8831 9201
imp 9202 89
imp 8827 9203
imp 9204 89
imp 9196 9205
imp 9206 89
imp 9207 738
imp 9194 9208
= 5 9183
imp 8987 9210
+ 8999 17
+ 1697 876
= 9212 9213
imp 9214 89
all 9215
imp 9216 89
imp 9217 89
imp 8971 9218
imp 9219 89
imp 8994 9220
imp 9221 89
imp 9211 9222
imp 9223 89
= 1 9183
imp 8987 9225
= 9000 9213
imp 9227 89
all 9228
imp 9229 89
imp 9230 89
imp 8998 9231
imp 9232 89
imp 8994 9233
imp 9234 89
imp 9226 9235
imp 9236 89
imp 9237 104
imp 9224 9238
all 9239
= 5 9213
imp 750 9241
+ 1691 4242
= 757 9243
imp 9244 89
all 9245
imp 9246 89
imp 9247 89
imp 756 9248
imp 9249 89
imp 493 9250
imp 9251 89
imp 9242 9252
imp 9253 89
= 1 9213
imp 750 9255
= 771 9243
imp 9257 89
all 9258
imp 9259 89
imp 9260 89
imp 423 9261
imp 9262 89
imp 493 9263
imp 9264 89
imp 9256 9265
imp 9266 89
imp 9267 104
imp 9254 9268
all 9269
all 9270
spec 787 8876 1783
spec 9271 825 9272
spec 9240 5 9273
spec 9209 1 9274
* 1 1
+ 9276 825
= 17 9277
imp 8820 9278
= 9181 8988
imp 9280 89
all 9281
imp 9282 89
imp 9283 89
imp 9180 9284
imp 9285 89
imp 8827 9286
imp 9287 89
imp 9279 9288
imp 9289 89
= 665 8931
imp 9291 89
all 9292
imp 9293 89
+ 8936 112
= 4509 9295
imp 9296 89
all 9297
imp 9298 89
imp 9299 89
imp 9294 9300
imp 9301 89
* 3451 8535
s 9303
= 562 9304
imp 9305 89
all 9306
imp 9307 89
* 1 9304
+ 9309 127
= 8783 9310
imp 9311 89
all 9312
imp 9313 89
imp 9314 89
imp 9308 9315
imp 9316 89
* 3536 8783
s 9318
= 3575 9319
imp 9320 89
all 9321
imp 9322 89
* 1 9319
+ 9324 364
= 8852 9325
imp 9326 89
all 9327
imp 9328 89
imp 9329 89
imp 9323 9330
imp 9331 89
* 3536 4509
s 9333
= 7 9334
imp 9335 89
all 9336
imp 9337 89
* 1 9334
+ 9339 5
= 8535 9340
imp 9341 89
all 9342
imp 9343 89
imp 9344 89
imp 9338 9345
imp 9346 89
imp 9347 5644
imp 9332 9348
* 3580 8852
s 9350
= 169 9351
imp 9352 89
all 9353
imp 9354 89
* 1 9351
+ 9356 17
= 9130 9357
imp 9358 89
all 9359
imp 9360 89
imp 9361 89
imp 9355 9362
imp 9363 89
* 3580 8535
s 9365
= 7 9366
imp 9367 89
all 9368
imp 9369 89
* 1 9366
+ 9371 5
= 8783 9372
imp 9373 89
all 9374
imp 9375 89
imp 9376 89
imp 9370 9377
imp 9378 89
imp 9379 104
imp 9364 9380
all 9381
= 2284 876
imp 9383 89
all 9384
imp 9385 89
= 7485 3536
imp 9387 89
all 9388
imp 9389 89
= 6470 5
imp 9391 89
all 9392
imp 9393 89
imp 9394 7489
imp 9390 9395
+ 789 1
= 9397 17
imp 9398 89
all 9399
imp 9400 89
= 9397 5
imp 9402 89
all 9403
imp 9404 89
imp 108 9405
imp 9401 9406
all 9407
spec 125 512 1783
spec 9408 936 9409
spec 9396 832 9410
mp 7480 9411 7495
mp 8929 9412 1783
mp 9386 1783 9413
spec 9382 112 9414
spec 9349 17 9415
mp 9317 9416 1783
mp 9302 9417 1783
subst 9290 112 17 9418 1783
mp 9174 9275 9419
mp 8890 9420 1783
subst 738 1 127 9156 9421
= 169 8778
imp 9423 89
all 9424
imp 9425 89
+ 8784 17
= 8783 9427
imp 9428 89
all 9429
imp 9430 89
imp 9431 89
imp 9426 9432
imp 9433 89
= 3637 8778
imp 9435 89
all 9436
imp 9437 89
+ 8784 512
= 8783 9439
imp 9440 89
all 9441
imp 9442 89
imp 9443 89
imp 9438 9444
imp 9445 89
* 3650 8783
s 9447
= 3697 9448
imp 9449 89
all 9450
imp 9451 89
* 1 9448
+ 9453 519
= 8852 9454
imp 9455 89
all 9456
imp 9457 89
imp 9458 89
imp 9452 9459
imp 9460 89
= 7 9448
imp 9462 89
all 9463
imp 9464 89
+ 9453 5
= 8852 9466
imp 9467 89
all 9468
imp 9469 89
imp 9470 89
imp 9465 9471
imp 9472 89
imp 9473 9042
imp 9461 9474
* 3726 8852
s 9476
= 169 9477
imp 9478 89
all 9479
imp 9480 89
* 1 9477
+ 9482 17
= 9130 9483
imp 9484 89
all 9485
imp 9486 89
imp 9487 89
imp 9481 9488
imp 9489 89
= 7 9477
imp 9491 89
all 9492
imp 9493 89
+ 9482 5
= 9130 9495
imp 9496 89
all 9497
imp 9498 89
imp 9499 89
imp 9494 9500
imp 9501 89
imp 9502 104
imp 9490 9503
all 9504
* 283 9130
s 9506
= 169 9507
imp 9508 89
all 9509
imp 9510 89
v n20
* 1 9507
+ 9513 17
= 9512 9514
imp 9515 89
all 9516
imp 9517 89
imp 9518 89
imp 9511 9519
imp 9520 89
= 7 9507
imp 9522 89
all 9523
imp 9524 89
+ 9513 5
= 9512 9526
imp 9527 89
all 9528
imp 9529 89
imp 9530 89
imp 9525 9531
imp 9532 89
imp 9533 104
imp 9521 9534
all 9535
all 9536
v n21
= 9538 462
imp 9539 89
all 9540
imp 9541 89
imp 9542 89
imp 460 9543
imp 9544 89
= 9538 617
imp 9546 89
all 9547
imp 9548 89
imp 9549 89
imp 616 9550
imp 9551 89
imp 9552 104
imp 9545 9553
all 9554
all 9555
all 9556
spec 630 8535 1783
spec 9557 4509 9558
spec 9537 936 9559
spec 9505 364 9560
spec 9475 5 9561
mp 9446 9562 1783
mp 9434 9563 1783
subst 9042 5 127 9422 9564
intro 9565
mp 8905 1783 1783
intro 9567
intro 9568
mp 8907 1783 9569
intro 9570
dne 9571
mp 8905 9566 9572
intro 9573
mp 8890 1783 1783
intro 9575
intro 9576
mp 8907 1783 9577
intro 9578
dne 9579
mp 8890 9574 9580
intro 9581
mp 8908 9582 1783
mp 9041 1783 9583
intro 9584
gen 9585
mp 8910 9040 9586
intro 9587
dne 9588
intro 9589
mp 8707 1783 1783
intro 9591
intro 9592
mp 8709 1783 9593
intro 9594
dne 9595
mp 8707 9590 9596
intro 9597
mp 8692 1783 1783
intro 9599
intro 9600
mp 8709 1783 9601
intro 9602
dne 9603
mp 8692 9598 9604
intro 9605
mp 8710 9606 1783
mp 8875 1783 9607
intro 9608
gen 9609
mp 8712 8874 9610
intro 9611
dne 9612
mp 5643 1783 9613
intro 9614
gen 9615
mp 8634 8666 9616
intro 9617
dne 9618
mp 37 1783 9619
intro 9620
gen 9621
mp 8585 8617 9622
intro 9623
dne 9624
intro 9625
intro 9626
gen 9627
gen 9628
intro 9629
intro 9630
gen 9631
mp 8296 8568 9632
spec 8277 364 9633
spec 92 364 1783
mp 8238 9634 9635
spec 8234 5 9636
spec 8201 1 9637
mp 951 9638 1783
mp 966 9639 1783
intro 9640
intro 9641
intro 9642
intro 9643
intro 9644
intro 9645
gen 9646
gen 9647
gen 9648
gen 9649
gen 9650
gen 9651
gen 9652
gen 9653
gen 9654
gen 9655
mp 982 8169 9656
intro 9657
imp 750 89
imp 6938 759
imp 9660 89
imp 720 2442
imp 9662 89
imp 5643 89
imp 104 9664
+ 731 112
= 9666 364
imp 9667 89
imp 6942 9668
imp 9669 89
= 3575 512
imp 9671 89
all 9672
imp 9673 89
+ 3352 127
= 9675 512
imp 9676 89
imp 9674 9677
imp 9678 89
= 7 512
imp 9680 89
all 9681
imp 9682 89
+ 5025 1
= 9684 512
imp 9685 89
imp 9683 9686
imp 9687 89
imp 5644 89
imp 37 9689
imp 9690 89
imp 9688 9691
imp 9679 9692
= 3637 519
imp 9694 89
all 9695
imp 9696 89
+ 3362 364
= 9698 519
imp 9699 89
imp 9697 9700
imp 9701 89
+ 2057 1
= 9703 519
imp 9704 89
imp 1905 9705
imp 9706 89
imp 8373 89
imp 737 9708
imp 9709 89
imp 9707 9710
imp 9702 9711
all 9712
+ 4147 17
= 9714 690
imp 9715 89
imp 7484 9716
imp 9717 89
= 2003 690
imp 9719 89
imp 853 9720
imp 9721 89
= 127 5
imp 9723 739
imp 9724 89
imp 9722 9725
imp 9718 9726
all 9727
all 9728
+ 4385 17
= 9730 789
imp 9731 89
imp 6199 9732
imp 9733 89
= 7 789
imp 9735 89
all 9736
imp 9737 89
* 690 5
+ 9739 1
= 9740 789
imp 9741 89
imp 9738 9742
imp 9743 89
imp 9744 741
imp 9734 9745
all 9746
all 9747
all 9748
= 722 796
imp 9750 89
imp 720 9751
imp 9752 89
= 732 796
imp 9754 89
imp 730 9755
imp 9756 89
imp 9757 741
imp 9753 9758
all 9759
all 9760
all 9761
all 9762
spec 748 364 1783
spec 9763 127 9764
spec 9749 5 9765
spec 9729 112 9766
spec 9713 1 9767
spec 9693 17 9768
mp 9670 9769 1783
mp 9663 9770 1783
mp 5643 1783 1783
intro 9772
intro 9773
mp 9665 9771 9774
intro 9775
dne 9776
intro 9777
mp 720 1783 1783
mp 2441 9779 1783
intro 9780
mp 9663 9778 9781
mp 5643 1783 9782
intro 9783
gen 9784
mp 2443 1783 9785
intro 9786
dne 9787
intro 9788
mp 2444 1783 1783
intro 9790
intro 9791
mp 2446 1783 9792
intro 9793
dne 9794
mp 2444 9789 9795
intro 9796
mp 2438 1783 1783
intro 9798
intro 9799
mp 2446 1783 9800
intro 9801
dne 9802
mp 2438 9797 9803
intro 9804
mp 2448 1783 1783
intro 9806
intro 9807
mp 2450 1783 9808
intro 9809
dne 9810
= 0 112
imp 9812 89
= 2 127
imp 9814 89
all 9815
imp 9816 89
spec 7199 112 7200
spec 97 112 1783
mp 9817 9818 9819
subst 191 0 112 1783 7204
mp 1705 1783 9821
intro 9822
mp 9813 9820 9823
mp 359 9811 9824
mp 2447 9805 9825
intro 9826
mp 6938 1783 1783
mp 758 9828 1783
intro 9829
mp 9661 9827 9830
mp 37 1783 9831
intro 9832
gen 9833
mp 760 1783 9834
intro 9835
dne 9836
intro 9837
mp 761 1783 1783
intro 9839
intro 9840
mp 763 1783 9841
intro 9842
dne 9843
mp 761 9838 9844
intro 9845
mp 763 1783 2640
intro 9847
dne 9848
mp 756 9846 9849
intro 9850
imp 2562 89
= 2 112
imp 9853 89
all 9854
imp 9855 89
spec 7199 17 7200
spec 97 17 1783
mp 9856 9857 9858
subst 191 0 17 1783 7204
mp 750 1783 9860
intro 9861
mp 9852 9859 9862
mp 493 2636 9863
mp 764 9851 9864
mp 104 1783 9865
intro 9866
mp 770 1783 1783
intro 9868
intro 9869
mp 781 1783 9870
intro 9871
dne 9872
mp 750 9873 1783
subst 4060 1 112 9874 4062
mp 752 1783 1783
intro 9876
intro 9877
mp 767 1783 9878
intro 9879
dne 9880
mp 750 9881 1783
subst 738 112 1 9875 9882
mp 104 1783 9883
intro 9884
mp 9659 9867 9885
intro 9886
dne 9887
intro 9888
intro 9889
gen 9890
gen 9891
gen 9892
gen 9893
mp 788 9658 9894
intro 9895
= 364 193
imp 9897 89
all 9898
spec 337 127 1783
= 216 283
imp 9901 89
all 9902
imp 9903 89
= 216 561
imp 9905 89
all 9906
imp 9907 89
imp 3301 229
imp 9908 9909
spec 1820 168 1821
spec 9910 127 9911
spec 2576 17 2577
mp 9856 9913 9858
mp 9904 9912 9914
intro 9779
intro 9916
mp 725 1783 9917
intro 9918
dne 9919
mp 720 9915 9920
mp 1479 9900 9921
= 127 17
imp 737 89
imp 9923 9924
imp 9925 89
= 562 6
imp 9927 89
all 9928
imp 9929 89
* 193 127
+ 9931 112
= 9932 512
imp 9933 89
imp 9930 9934
imp 9935 89
* 193 17
+ 9937 5
= 9938 512
imp 9939 89
imp 173 9940
imp 9941 89
= 113 364
imp 9943 89
all 9944
imp 9945 89
= 1713 112
imp 9947 89
all 9948
imp 9949 89
= 2228 5
imp 9951 89
all 9952
imp 9953 89
= 8 512
imp 9955 89
all 9956
imp 9957 89
imp 9958 8373
imp 9954 9959
spec 214 127 1783
spec 9960 17 9961
= 665 168
imp 9963 89
all 9964
imp 9965 89
* 6 112
+ 9967 17
= 9968 519
+ 58 127
= 9970 519
imp 9971 363
imp 9969 9972
imp 9966 9973
= 562 283
imp 9975 89
all 9976
imp 9977 89
* 168 5
+ 9979 112
= 9980 690
* 168 1
+ 9982 364
= 9983 690
imp 9984 204
imp 9981 9985
imp 9978 9986
all 9987
= 3575 561
imp 9989 89
all 9990
imp 9991 89
+ 4295 127
= 9993 789
= 587 789
imp 9995 204
imp 9994 9996
imp 9992 9997
all 9998
all 9999
= 569 796
= 572 796
imp 10002 204
imp 10001 10003
imp 567 10004
all 10005
all 10006
all 10007
= 569 825
= 572 825
imp 10010 204
imp 10009 10011
imp 567 10012
all 10013
all 10014
all 10015
all 10016
spec 581 512 1783
spec 10017 1 10018
spec 10008 5 10019
spec 10000 112 10020
spec 9988 17 10021
spec 9974 127 10022
mp 173 10023 1783
mp 9939 10024 1783
mp 9933 10025 1783
mp 9950 9962 10026
= 3575 168
imp 10028 89
all 10029
imp 10030 89
* 6 364
+ 10032 127
= 10033 519
+ 58 17
= 10035 519
imp 10036 9958
imp 10034 10037
imp 10031 10038
= 3637 283
imp 10040 89
all 10041
imp 10042 89
+ 9979 364
= 10044 690
+ 9982 112
= 10046 690
imp 10047 204
imp 10045 10048
imp 10043 10049
all 10050
= 3697 561
imp 10052 89
all 10053
imp 10054 89
+ 4295 512
= 10056 789
imp 10057 9996
imp 10055 10058
all 10059
all 10060
spec 10008 112 10019
spec 10061 5 10062
spec 10051 127 10063
spec 10039 17 10064
mp 9930 10065 1783
mp 9933 10066 1783
mp 9939 10067 1783
mp 9946 10027 10068
mp 9923 1783 10069
+ 9931 5
= 9932 10071
= 2069 42
imp 10073 9923
= 2123 13
= 364 5
imp 10075 10076
all 10077
spec 46 112 1783
spec 10078 5 10079
spec 10074 9931 10080
= 10033 1
= 9968 10035
refl 127
law 10084
subst 2486 127 17 10069 10085
refl 9938
law 10087
subst 10083 17 127 10086 10088
= 1 9968
subst 10090 9938 512 1783 10088
subst 6498 9938 10071 10089 10091
subst 10082 512 10071 10092 1783
mp 10072 10081 10093
mp 737 10070 10094
intro 10095
intro 10096
mp 9939 1783 1783
intro 10098
intro 10099
mp 9941 1783 10100
intro 10101
dne 10102
mp 9939 10097 10103
intro 10104
mp 173 1783 1783
intro 10106
intro 10107
mp 9941 1783 10108
intro 10109
dne 10110
mp 173 10105 10111
intro 10112
+ 1173 17
= 10114 519
imp 10115 89
imp 3291 10116
imp 10117 89
subst 10118 364 193 1783 1783
mp 9942 10113 10119
intro 10120
mp 9933 1783 1783
intro 10122
intro 10123
mp 9935 1783 10124
intro 10125
dne 10126
mp 9933 10121 10127
intro 10128
mp 9930 1783 1783
intro 10130
intro 10131
mp 9935 1783 10132
intro 10133
dne 10134
mp 9930 10129 10135
intro 10136
= 3575 5
imp 10138 89
all 10139
imp 10140 89
+ 2258 127
= 10142 519
imp 10143 89
imp 10141 10144
imp 10145 89
subst 10146 364 193 1783 1783
mp 9936 10137 10147
mp 9926 1783 10148
intro 10149
gen 10150
mp 9899 9922 10151
intro 10152
dne 10153
intro 10154
intro 10155
gen 10156
gen 10157
gen 10158
gen 10159
gen 10160
gen 10161
mp 749 9896 10162
intro 10163
imp 363 268
imp 229 10165
all 10166
+ 2267 1
= 10168 5
imp 10169 89
all 10170
imp 10171 89
imp 10172 89
imp 10167 10173
imp 10174 89
imp 10175 89
imp 229 10176
imp 10177 89
imp 10178 89
all 10179
+ 2269 1
= 10181 5
imp 10182 89
all 10183
imp 10184 89
imp 10185 89
imp 271 10186
imp 10187 89
imp 10188 89
imp 229 10189
imp 10190 89
imp 10191 89
all 10192
imp 10193 89
spec 281 113 1783
spec 10194 5 10195
imp 1259 325
imp 1126 10197
all 10198
all 10199
imp 10200 89
imp 1328 10201
imp 10202 89
imp 10203 89
all 10204
imp 10205 89
imp 10206 89
all 10207
imp 10208 89
imp 699 650
imp 683 10210
all 10211
all 10212
imp 10213 89
all 10214
= 8 364
imp 10216 89
all 10217
imp 10218 89
imp 10219 268
imp 229 10220
all 10221
imp 1259 650
imp 1126 10223
all 10224
all 10225
imp 10226 89
all 10227
imp 10228 89
imp 9954 10229
imp 10222 10230
imp 229 10231
= 2284 5
imp 10233 89
all 10234
imp 10235 89
imp 910 650
imp 511 10237
all 10238
all 10239
imp 10240 89
all 10241
imp 10242 89
imp 10236 10243
imp 271 10244
imp 229 10245
all 10246
= 825 521
imp 10248 89
all 10249
imp 10250 89
imp 10251 89
imp 518 10252
imp 10253 89
imp 10254 650
imp 511 10255
all 10256
all 10257
imp 10258 89
all 10259
imp 10260 89
imp 7489 10261
imp 271 10262
imp 229 10263
all 10264
all 10265
spec 663 127 1783
spec 10266 112 10267
spec 10247 17 10268
spec 10232 1 10269
mp 229 10270 1783
mp 10167 10271 1783
= 1713 2267
imp 10273 89
all 10274
imp 10275 89
= 2228 2269
imp 10277 89
all 10278
imp 10279 89
imp 10185 9954
imp 10280 10281
= 2284 17
imp 10283 89
all 10284
imp 10285 89
imp 108 10236
imp 10286 10287
all 10288
spec 125 127 1783
spec 10289 5152 10290
spec 10282 1 10291
= 5152 5152
spec 10274 5 1783
refl 5152
law 10295
mp 10293 10294 10296
intro 10297
mp 10276 10292 10298
mp 10172 10299 1783
mp 7184 10272 10300
= 3575 1428
imp 10302 89
all 10303
imp 10304 89
+ 1433 364
= 17 10306
imp 10307 89
all 10308
imp 10309 89
imp 10310 89
imp 10305 10311
imp 10312 89
imp 910 325
imp 824 10314
all 10315
all 10316
imp 10317 89
imp 10313 10318
imp 10319 89
imp 10320 89
all 10321
imp 10322 89
imp 10323 89
all 10324
imp 10325 89
s 7859
= 562 10327
imp 10328 89
all 10329
imp 10330 89
* 1 10327
+ 10332 127
= 5 10333
imp 10334 89
all 10335
imp 10336 89
imp 10337 89
imp 10331 10338
imp 10339 89
= 127 5911
imp 10341 89
all 10342
imp 10343 89
imp 10344 89
imp 5909 10345
imp 10346 89
= 112 5911
imp 10348 89
all 10349
imp 10350 89
imp 10351 89
imp 5909 10352
imp 10353 89
imp 10347 10354
imp 1126 10355
all 10356
all 10357
imp 10358 89
imp 10340 10359
imp 10360 89
imp 10361 89
all 10362
imp 10219 416
imp 229 10364
all 10365
imp 9958 497
imp 229 10367
all 10368
* 936 127
s 10370
= 169 10371
imp 10372 89
all 10373
imp 10374 89
* 1 10371
+ 10376 17
= 5 10377
imp 10378 89
all 10379
imp 10380 89
imp 10381 89
imp 10375 10382
imp 10383 89
= 364 521
imp 10385 89
all 10386
imp 10387 89
imp 10388 89
imp 518 10389
imp 10390 89
imp 10391 535
imp 824 10392
all 10393
all 10394
imp 10395 89
imp 10384 10396
imp 10397 89
imp 10398 89
all 10399
imp 10400 89
imp 264 10401
imp 10369 10402
imp 493 10403
imp 264 368
imp 229 10405
all 10406
= 5 6801
imp 10408 89
all 10409
imp 10410 89
imp 10411 89
imp 6799 10412
imp 10413 89
= 512 692
imp 10415 89
all 10416
imp 10417 89
imp 10418 89
imp 689 10419
imp 10420 89
= 112 692
imp 10422 89
all 10423
imp 10424 89
imp 10425 89
imp 689 10426
imp 10427 89
imp 10421 10428
imp 511 10429
all 10430
all 10431
imp 10432 89
imp 10414 10433
imp 10434 89
imp 10435 89
all 10436
imp 10437 89
imp 363 10438
imp 10407 10439
imp 359 10440
all 10441
spec 551 1 1783
spec 550 5 10443
spec 10442 112 10444
spec 10404 17 10445
mp 225 10446 1783
mp 10366 10447 1783
= 10181 17
imp 10449 89
all 10450
imp 10451 89
= 113 2269
imp 10453 89
all 10454
imp 10455 89
+ 519 127
= 128 10457
imp 10458 89
all 10459
imp 10460 89
+ 10457 1
= 10462 5
imp 10463 89
all 10464
imp 10465 89
imp 10466 635
imp 10461 10467
spec 7187 2267 7188
spec 10468 5 10469
= 2259 2267
spec 10454 364 1783
spec 5102 364 5103
mp 10471 10472 10473
intro 10474
mp 10456 10470 10475
mp 10452 10476 1783
mp 117 10448 10477
= 3637 3453
imp 10479 89
all 10480
imp 10481 89
+ 3458 512
= 17 10483
imp 10484 89
all 10485
imp 10486 89
imp 10487 89
imp 10482 10488
imp 10489 89
imp 6288 325
imp 3431 10491
all 10492
all 10493
imp 10494 89
imp 10490 10495
imp 10496 89
imp 10497 89
all 10498
imp 10499 89
imp 10500 89
all 10501
imp 10502 89
spec 10501 1 1783
imp 1259 10354
imp 1126 10505
all 10506
all 10507
imp 10508 89
imp 10340 10509
imp 10510 89
spec 10321 17 1783
mp 10340 1783 1783
= 364 6207
imp 10514 89
all 10515
imp 10516 89
imp 10517 89
imp 6205 10518
imp 10519 89
= 127 6207
imp 10521 89
all 10522
imp 10523 89
imp 10524 89
imp 6205 10525
imp 10526 89
imp 10520 10527
imp 7484 10528
= 364 692
imp 10530 89
all 10531
imp 10532 89
imp 10533 89
imp 689 10534
imp 10535 89
imp 10421 10536
imp 3431 10537
all 10538
spec 10539 5 1783
spec 10529 1 10540
mp 1126 10541 1783
* 283 789
s 10543
= 7 10544
imp 10545 89
all 10546
imp 10547 89
* 1 10544
+ 10549 5
= 796 10550
imp 10551 89
all 10552
imp 10553 89
imp 10554 89
imp 10548 10555
imp 10556 89
imp 10557 10520
imp 7484 10558
imp 6288 10421
imp 3431 10560
all 10561
spec 10562 5 1783
spec 10559 1 10563
mp 1126 10564 1783
mp 1259 10565 1783
mp 10347 10542 10566
intro 10567
intro 10568
gen 10569
gen 10570
mp 10508 10513 10571
intro 10572
mp 10511 10512 10573
intro 10574
mp 10323 10504 10575
intro 10576
intro 10577
mp 10358 1783 1783
intro 10579
intro 10580
mp 10360 1783 10581
intro 10582
dne 10583
mp 10358 10578 10584
intro 10585
intro 10513
intro 10587
mp 10360 1783 10588
intro 10589
dne 10590
mp 10340 10586 10591
intro 10592
mp 10361 10593 1783
mp 10503 1783 10594
intro 10595
gen 10596
mp 10363 10478 10597
intro 10598
dne 10599
mp 10326 1783 10600
intro 10601
gen 10602
mp 10215 10301 10603
intro 10604
dne 10605
intro 10606
mp 10172 1783 1783
intro 10608
intro 10609
mp 10174 1783 10610
intro 10611
dne 10612
mp 10172 10607 10613
intro 10614
mp 10167 1783 1783
intro 10616
intro 10617
mp 10174 1783 10618
intro 10619
dne 10620
mp 10167 10615 10621
intro 10622
mp 10175 1783 1783
intro 10624
intro 10625
mp 10177 1783 10626
intro 10627
dne 10628
mp 10175 10623 10629
intro 10630
mp 229 1783 1783
intro 10632
intro 10633
mp 10177 1783 10634
intro 10635
dne 10636
mp 229 10631 10637
intro 10638
mp 10178 10639 1783
mp 10209 1783 10640
intro 10641
gen 10642
mp 10180 10196 10643
intro 10644
dne 10645
gen 10646
gen 10647
gen 10648
gen 10649
mp 716 10164 10650
intro 10651
imp 699 10354
imp 2438 10653
all 10654
all 10655
imp 10656 89
all 10657
imp 10658 89
imp 264 10659
all 10660
spec 10660 5 1783
mp 3394 10662 3521
intro 10663
= 169 561
imp 10665 89
all 10666
imp 10667 89
imp 10668 10653
all 10669
all 10670
imp 10671 89
all 10672
imp 10673 89
imp 423 10674
imp 10660 10675
all 10676
imp 1020 651
all 10678
all 10679
imp 10680 89
all 10681
imp 10682 89
imp 7128 10683
ind 10660
= 0 318
imp 10686 89
all 10687
imp 10688 89
imp 10689 89
imp 307 10690
imp 10691 89
imp 5918 10692
imp 1020 10693
all 10694
all 10695
spec 10681 0 1783
mp 10696 10697 7146
intro 10698
intro 10699
mp 10684 10685 10700
mp 264 1783 1783
= 169 563
imp 10703 89
all 10704
imp 10705 89
imp 1259 535
imp 10706 10707
all 10708
all 10709
imp 10710 89
all 10711
imp 10712 89
imp 6214 89
all 10714
imp 699 89
all 10716
imp 10717 89
= 789 318
imp 10719 89
all 10720
imp 10721 89
imp 10722 89
imp 307 10723
imp 10724 89
imp 10725 89
all 10726
imp 10727 89
all 10728
spec 335 364 1783
spec 10729 127 10730
spec 10718 5 10731
imp 910 10428
imp 1075 10733
all 10734
all 10735
imp 10736 89
all 10737
imp 10738 89
* 561 364
s 10740
= 169 10741
imp 10742 89
all 10743
imp 10744 89
* 1 10741
+ 10746 17
= 5 10747
imp 10748 89
all 10749
imp 10750 89
imp 10751 89
imp 10745 10752
imp 10753 89
imp 10536 10428
imp 683 10755
all 10756
all 10757
imp 10758 89
imp 10754 10759
imp 10760 89
imp 10761 89
all 10762
= 59 512
imp 10764 89
all 10765
imp 10766 89
imp 10219 10767
imp 229 10768
all 10769
* 563 512
s 10771
= 169 10772
imp 10773 89
all 10774
imp 10775 89
* 1 10772
+ 10777 17
= 5 10778
imp 10779 89
all 10780
imp 10781 89
imp 10782 89
imp 10776 10783
imp 10784 89
= 512 1252
imp 10786 89
all 10787
imp 10788 89
imp 10789 89
imp 1250 10790
imp 10791 89
= 112 1252
imp 10793 89
all 10794
imp 10795 89
imp 10796 89
imp 1250 10797
imp 10798 89
imp 10792 10799
imp 1126 10800
all 10801
all 10802
imp 10803 89
imp 10785 10804
imp 10805 89
imp 10806 89
all 10807
imp 10808 89
imp 10219 10809
imp 10770 10810
imp 1479 10811
= 59 519
imp 10813 89
all 10814
imp 10815 89
imp 264 10816
imp 229 10817
all 10818
= 5 6773
imp 10820 89
all 10821
imp 10822 89
imp 10823 89
imp 6772 10824
imp 10825 89
= 519 903
imp 10827 89
all 10828
imp 10829 89
imp 10830 89
imp 901 10831
imp 10832 89
= 112 903
imp 10834 89
all 10835
imp 10836 89
imp 10837 89
imp 901 10838
imp 10839 89
imp 10833 10840
imp 511 10841
all 10842
all 10843
imp 10844 89
imp 10826 10845
imp 10846 89
imp 10847 89
all 10848
imp 10849 89
imp 9958 10850
imp 10819 10851
imp 1840 10852
all 10853
= 690 521
imp 10855 89
all 10856
imp 10857 89
imp 10858 89
imp 518 10859
imp 10860 89
imp 10861 535
imp 511 10862
all 10863
all 10864
imp 10865 89
imp 507 10866
imp 10867 89
imp 10868 89
all 10869
imp 10870 89
imp 264 10871
imp 500 10872
imp 493 10873
all 10874
all 10875
spec 551 5 1783
spec 10876 112 10877
spec 10854 17 10878
spec 10812 1 10879
mp 359 10880 1783
imp 8242 10767
imp 229 10882
spec 10883 1 1783
mp 229 10884 1783
= 128 512
imp 10886 89
all 10887
imp 10888 89
= 25 364
imp 10890 89
all 10891
imp 10892 89
imp 7184 108
imp 10893 10894
spec 125 1 1783
spec 124 112 10896
spec 10895 364 10897
mp 363 10898 1783
mp 10889 10899 1783
mp 9958 10885 10900
intro 10901
intro 10902
gen 10903
mp 371 10881 10904
= 2284 127
imp 10906 89
all 10907
imp 10908 89
imp 7489 108
imp 6390 10910
spec 124 512 10896
spec 10911 112 10912
* 561 519
s 10914
= 7 10915
imp 10916 89
all 10917
imp 10918 89
* 1 10915
+ 10920 5
= 690 10921
imp 10922 89
all 10923
imp 10924 89
imp 10925 89
imp 10919 10926
imp 10927 89
= 8 690
imp 10929 89
all 10930
imp 10931 89
imp 10928 10932
= 8 789
imp 10934 89
all 10935
imp 10936 89
imp 1259 10937
all 10938
= 8 796
imp 10940 89
all 10941
imp 10942 89
imp 6761 10943
all 10944
all 10945
spec 556 512 1783
spec 10946 364 10947
spec 10939 17 10948
spec 10933 1 10949
mp 6214 10950 1783
mp 8242 10913 10951
mp 10909 10952 1783
mp 363 10905 10953
imp 6288 10799
imp 4836 10955
all 10956
all 10957
imp 10958 89
all 10959
imp 10960 89
spec 10959 1 1783
imp 2473 89
= 665 519
imp 10964 89
all 10965
imp 10966 89
= 512 6899
imp 10968 89
all 10969
imp 10970 89
imp 10971 89
imp 6898 10972
imp 10973 89
= 127 6899
imp 10975 89
all 10976
imp 10977 89
imp 10978 89
imp 6898 10979
imp 10980 89
imp 10974 10981
imp 10967 10982
= 364 903
imp 10984 89
all 10985
imp 10986 89
imp 10987 89
imp 901 10988
imp 10989 89
imp 10833 10990
imp 824 10991
all 10992
spec 10993 5 1783
spec 10983 1 10994
mp 683 10995 1783
imp 8272 10974
imp 10967 10997
imp 841 10833
imp 824 10999
all 11000
spec 11001 5 1783
spec 10998 1 11002
mp 683 11003 1783
mp 910 11004 1783
mp 10536 10996 11005
intro 11006
= 25 512
imp 11008 89
all 11009
imp 11010 89
spec 6392 364 6393
spec 6399 364 6400
mp 1075 11013 1783
mp 11011 11012 11014
mp 10963 11015 1783
mp 683 11007 11016
mp 10428 1783 11017
intro 11018
* 6 690
s 11020
= 169 11021
imp 11022 89
all 11023
imp 11024 89
* 1 11021
+ 11026 17
= 127 11027
imp 11028 89
all 11029
imp 11030 89
imp 11031 89
imp 11025 11032
imp 11033 89
subst 1637 5 364 1783 4998
= 7 938
imp 11036 89
all 11037
imp 11038 89
+ 943 5
= 796 11040
imp 11041 89
all 11042
imp 11043 89
imp 11044 89
imp 11039 11045
imp 11046 89
= 127 8192
imp 11048 89
all 11049
imp 11050 89
imp 11051 89
imp 8190 11052
imp 11053 89
= 562 938
imp 11055 89
all 11056
imp 11057 89
+ 943 127
= 796 11059
imp 11060 89
all 11061
imp 11062 89
imp 11063 89
imp 11058 11064
imp 11065 89
= 3575 8171
imp 11067 89
all 11068
imp 11069 89
+ 8176 364
= 825 11071
imp 11072 89
all 11073
imp 11074 89
imp 11075 89
imp 11070 11076
imp 11077 89
= 7 8171
imp 11079 89
all 11080
imp 11081 89
+ 8176 5
= 825 11083
imp 11084 89
all 11085
imp 11086 89
imp 11087 89
imp 11082 11088
imp 11089 89
imp 11090 5644
imp 11078 11091
= 7 8203
imp 11093 89
all 11094
imp 11095 89
+ 8208 5
= 832 11097
imp 11098 89
all 11099
imp 11100 89
imp 11101 89
imp 11096 11102
imp 11103 89
imp 11104 104
imp 8216 11105
all 11106
spec 8406 364 8427
spec 11107 112 11108
spec 11092 1 11109
mp 11066 11110 1783
mp 11047 11111 1783
subst 11054 112 1 11112 1783
intro 11113
* 6 796
s 11115
= 169 11116
imp 11117 89
all 11118
imp 11119 89
* 1 11116
+ 11121 17
= 825 11122
imp 11123 89
all 11124
imp 11125 89
imp 11126 89
imp 11120 11127
imp 11128 89
subst 2224 364 5 11035 2245
subst 11129 5 364 11130 1783
mp 11047 11114 11131
subst 11034 364 5 11035 11132
mp 10428 1783 11133
intro 11134
mp 10963 11019 11135
intro 11136
dne 11137
intro 11138
intro 11139
gen 11140
gen 11141
mp 10736 10962 11142
intro 11143
intro 11144
mp 10758 1783 1783
intro 11146
intro 11147
mp 10760 1783 11148
intro 11149
dne 11150
mp 10758 11145 11151
intro 11152
mp 10754 1783 1783
intro 11154
intro 11155
mp 10760 1783 11156
intro 11157
dne 11158
mp 10754 11153 11159
intro 11160
mp 10761 11161 1783
mp 10961 1783 11162
intro 11163
gen 11164
mp 10763 10954 11165
intro 11166
dne 11167
mp 10739 1783 11168
intro 11169
gen 11170
mp 10715 10732 11171
intro 11172
dne 11173
mp 10713 1783 11174
intro 11175
gen 11176
mp 10658 10702 11177
intro 11178
dne 11179
intro 11180
= 25 168
imp 11182 89
all 11183
imp 11184 89
imp 186 108
imp 11185 11186
spec 124 193 10896
spec 11187 17 11188
spec 102 1 1783
mp 102 11189 11190
mp 423 11191 1783
mp 264 11181 11192
intro 11193
intro 11194
gen 11195
mp 10677 10701 11196
mp 10661 10664 11197
intro 11198
intro 11199
intro 11200
gen 11201
gen 11202
gen 11203
gen 11204
mp 664 10652 11205
intro 11206
+ 470 5
= 11208 364
imp 11209 89
all 11210
imp 11211 89
imp 11212 89
imp 616 11213
imp 11214 89
+ 470 17
= 11216 364
imp 11217 89
all 11218
imp 11219 89
imp 11220 89
imp 460 11221
imp 11222 89
= 665 10741
imp 11224 89
all 11225
imp 11226 89
* 10741 1
+ 11228 112
= 11229 512
imp 11230 89
all 11231
imp 11232 89
imp 11233 89
imp 11227 11234
imp 11235 89
= 7 10741
imp 11237 89
all 11238
imp 11239 89
+ 11228 5
= 11241 512
imp 11242 89
all 11243
imp 11244 89
imp 11245 89
imp 11240 11246
imp 11247 89
imp 11248 738
imp 11236 11249
* 10772 1
+ 11251 17
= 11252 519
imp 11253 89
all 11254
imp 11255 89
imp 11256 89
imp 10776 11257
imp 11258 89
= 7 10772
imp 11260 89
all 11261
imp 11262 89
+ 11251 5
= 11264 519
imp 11265 89
all 11266
imp 11267 89
imp 11268 89
imp 11263 11269
imp 11270 89
imp 11271 104
imp 11259 11272
all 11273
= 587 690
imp 11275 89
all 11276
imp 11277 89
imp 11278 89
imp 586 11279
imp 11280 89
= 289 690
imp 11282 89
all 11283
imp 11284 89
imp 11285 89
imp 287 11286
imp 11287 89
imp 11288 104
imp 11281 11289
all 11290
all 11291
spec 606 127 1783
spec 11292 302 11293
spec 11274 5 11294
spec 11250 1 11295
+ 10746 5
= 512 11297
imp 11298 89
all 11299
imp 11300 89
imp 11301 89
imp 11240 11302
imp 11303 89
imp 11304 11248
* 514 1
+ 11306 5
= 11307 519
imp 11308 89
all 11309
imp 11310 89
imp 11311 89
imp 518 11312
imp 11313 89
imp 528 11314
all 11315
= 690 318
imp 11317 89
all 11318
imp 11319 89
imp 11320 89
imp 307 11321
imp 11322 89
= 309 690
imp 11324 89
all 11325
imp 11326 89
imp 11327 89
imp 307 11328
imp 11329 89
imp 11323 11330
all 11331
all 11332
spec 611 127 1783
spec 11333 112 11334
spec 11316 17 11335
spec 11305 5 11336
mp 469 11337 1783
mp 11223 11296 11338
spec 11305 1 11336
mp 624 11340 1783
mp 11215 11339 11341
intro 11342
intro 11343
gen 11344
gen 11345
gen 11346
gen 11347
gen 11348
mp 631 11207 11349
intro 11350
mp 307 1783 1783
intro 11352
intro 11353
mp 324 1783 11354
intro 11355
dne 11356
mp 307 1783 11357
mp 322 1783 1783
intro 11359
intro 11360
mp 324 1783 11361
intro 11362
dne 11363
spec 11218 1 1783
* 428 5
+ 11366 17
= 11367 1
subst 2486 127 318 1783 10085
= 11367 42
= 470 461
spec 66 303 1783
spec 11371 1 11372
refl 309
law 11374
subst 11370 308 317 11373 11375
subst 11368 318 127 11369 11376
mp 310 11365 11377
intro 11378
mp 11220 1783 11379
intro 11380
gen 11381
mp 321 11364 11382
intro 11383
dne 11384
mp 313 11358 11385
intro 11386
intro 11387
gen 11388
gen 11389
gen 11390
gen 11391
mp 612 11351 11392
intro 11393
imp 573 89
all 11395
+ 568 17
= 569 11397
= 2069 2293
imp 11399 8875
spec 10078 17 10079
spec 11400 568 11401
+ 7319 127
= 11403 1
* 563 1
+ 11405 112
+ 7319 112
= 11406 11407
imp 264 738
imp 121 11409
spec 214 5 1783
spec 11410 1 11411
= 665 563
imp 11413 89
all 11414
imp 11415 89
= 562 936
imp 11417 89
all 11418
imp 11419 89
+ 1146 112
= 11421 512
+ 11405 127
= 11423 512
imp 11424 204
imp 11422 11425
imp 11420 11426
= 3575 3451
imp 11428 89
all 11429
imp 11430 89
+ 1427 127
= 11432 519
* 936 1
+ 11434 364
= 11435 519
imp 11436 204
imp 11433 11437
imp 11431 11438
all 11439
= 3637 3536
imp 11441 89
all 11442
imp 11443 89
+ 3452 364
= 11445 690
* 3451 1
+ 11447 17
= 11448 690
imp 11449 204
imp 11446 11450
imp 11444 11451
all 11452
all 11453
= 562 3580
imp 11455 89
all 11456
imp 11457 89
+ 3964 112
= 11459 789
* 3536 1
+ 11461 17
= 11462 789
imp 11463 204
imp 11460 11464
imp 11458 11465
all 11466
all 11467
all 11468
all 10008
spec 581 364 1783
spec 11470 127 11471
spec 11469 17 11472
spec 11454 112 11473
spec 11440 1 11474
spec 11427 5 11475
mp 11416 11476 1783
mp 573 11477 1783
mp 570 11478 1783
mp 108 11412 11479
= 3575 936
imp 11481 89
all 11482
imp 11483 89
= 11403 512
= 11406 512
imp 11486 264
imp 11485 11487
imp 11484 11488
= 3637 3451
imp 11490 89
all 11491
imp 11492 89
+ 1427 364
= 11494 519
+ 11434 127
= 11496 519
imp 11497 204
imp 11495 11498
imp 11493 11499
all 11500
= 3697 3536
imp 11502 89
all 11503
imp 11504 89
+ 3452 512
= 11506 690
imp 11507 11450
imp 11505 11508
all 11509
all 11510
spec 11469 112 11472
spec 11511 17 11512
spec 11501 5 11513
spec 11489 1 11514
mp 567 11515 1783
mp 570 11516 1783
mp 573 11517 1783
mp 204 11480 11518
subst 1637 5 1 11519 4998
subst 4060 1 5 11520 4062
refl 11397
law 11522
subst 11408 5 1 11521 11523
= 1 11421
refl 572
law 11526
subst 11525 572 364 1783 11527
subst 9042 572 11397 11524 11528
subst 11404 364 11397 11529 1783
mp 11398 11402 11530
mp 5643 1783 11531
intro 11532
gen 11533
mp 11396 1783 11534
intro 11535
dne 11536
mp 37 1783 11537
intro 11538
gen 11539
mp 590 1783 11540
intro 11541
dne 11542
intro 11543
mp 598 1783 1783
intro 11545
intro 11546
mp 600 1783 11547
intro 11548
dne 11549
mp 598 11544 11550
intro 11551
mp 287 1783 1783
intro 11553
intro 11554
mp 600 1783 11555
intro 11556
dne 11557
mp 287 11552 11558
intro 11559
mp 601 11560 1783
intro 11561
mp 591 1783 1783
intro 11563
intro 11564
mp 593 1783 11565
intro 11566
dne 11567
mp 591 11562 11568
intro 11569
mp 586 1783 1783
intro 11571
intro 11572
mp 593 1783 11573
intro 11574
dne 11575
mp 586 11570 11576
intro 11577
mp 594 11578 1783
intro 11579
intro 11580
gen 11581
gen 11582
gen 11583
gen 11584
mp 607 11394 11585
intro 11586
s 11403
+ 11588 1
= 11589 11403
imp 11590 89
all 11591
imp 11592 89
spec 181 569 1783
+ 11421 1
= 11595 11403
imp 11596 89
all 11597
imp 11598 89
= 11589 11421
imp 11600 89
all 11601
imp 11602 89
+ 7636 364
s 11604
+ 11605 1
+ 8135 127
= 11606 11607
imp 11608 89
all 11609
imp 11610 89
+ 11607 1
= 11612 5
imp 11613 89
all 11614
imp 11615 89
= 11606 5
imp 11617 89
all 11618
imp 11619 89
imp 11616 11620
imp 11611 11621
* 3451 127
+ 11623 512
s 11624
+ 11625 1
= 11626 17
imp 11627 89
all 11628
imp 11629 89
= 11626 5
imp 11631 89
all 11632
imp 11633 89
imp 108 11634
imp 11630 11635
all 11636
s 569
spec 125 11638 1783
spec 11637 572 11639
spec 11622 569 11640
+ 7319 563
+ 11642 1
= 11643 11421
imp 11644 89
all 11645
imp 11646 89
= 11589 11642
imp 11648 89
all 11649
imp 11650 89
+ 7636 936
= 11606 11652
imp 11653 89
all 11654
imp 11655 89
+ 11652 1
= 11657 5
imp 11658 89
all 11659
imp 11660 89
imp 11661 11620
imp 11656 11662
+ 568 561
spec 11637 11664 11639
spec 11663 572 11665
+ 7319 561
+ 11667 1
= 11668 11642
imp 11669 89
all 11670
imp 11671 89
= 11589 11667
imp 11673 89
all 11674
imp 11675 89
+ 7636 563
= 11606 11677
imp 11678 89
all 11679
imp 11680 89
+ 11677 1
= 11682 5
imp 11683 89
all 11684
imp 11685 89
imp 11686 11620
imp 11681 11687
+ 568 283
spec 11637 11689 11639
spec 11688 11664 11690
= 11638 11689
= 11588 1
imp 11693 11620
spec 110 11638 1783
spec 11694 11689 11695
= 1 11667
addS 568 112
law 11698
refl 11689
law 11700
subst 11697 11689 11638 11699 11701
mp 11692 11696 11702
mp 11676 11691 11703
+ 7319 1
= 11705 7319
imp 11706 89
all 11707
imp 11708 89
+ 7636 1
= 11710 7636
imp 11711 89
all 11712
imp 11713 89
+ 7636 5
= 11682 11715
imp 11716 89
all 11717
imp 11718 89
imp 10141 11719
imp 11714 11720
+ 11623 1
= 11722 11623
imp 11723 89
all 11724
imp 11725 89
+ 11623 17
+ 11727 1
+ 11623 5
= 11728 11729
imp 11730 89
all 11731
imp 11732 89
imp 108 11733
imp 11726 11734
all 11735
+ 6571 1
= 11737 112
imp 11738 89
all 11739
imp 11740 89
+ 6571 17
+ 11742 1
= 11743 135
imp 11744 89
all 11745
imp 11746 89
imp 108 11747
imp 11741 11748
all 11749
all 11750
spec 144 568 1783
spec 11751 568 11752
spec 11736 283 11753
spec 11721 561 11754
spec 92 568 1783
mp 11709 11755 11756
mp 567 11757 1783
mp 11672 11704 11758
mp 11651 11666 11759
+ 1146 1
= 11761 11421
imp 11762 89
all 11763
imp 11764 89
= 11643 1146
imp 11766 89
all 11767
imp 11768 89
= 11657 8135
imp 11770 89
all 11771
imp 11772 89
= 8136 5
imp 11774 89
all 11775
imp 11776 89
imp 11777 11661
imp 11773 11778
+ 11623 3451
+ 11780 1
= 11781 17
imp 11782 89
all 11783
imp 11784 89
= 11781 5
imp 11786 89
all 11787
imp 11788 89
imp 108 11789
imp 11785 11790
all 11791
spec 125 11664 1783
spec 11792 571 11793
spec 11779 572 11794
* 563 168
+ 11796 1
= 11797 1146
imp 11798 89
all 11799
imp 11800 89
= 11643 11796
imp 11802 89
all 11803
imp 11804 89
* 936 283
= 11657 11806
imp 11807 89
all 11808
imp 11809 89
+ 11806 1
= 11811 5
imp 11812 89
all 11813
imp 11814 89
imp 11815 11661
imp 11810 11816
* 561 6
spec 11792 11818 11793
spec 11817 571 11819
= 11664 11818
= 11642 1
imp 11822 11661
spec 110 11664 1783
spec 11823 11818 11824
= 1 11796
mulS 561 5
law 11827
refl 11818
law 11829
subst 11826 11818 11664 11828 11830
mp 11821 11825 11831
mp 11805 11820 11832
= 11811 1427
imp 11834 89
all 11835
imp 11836 89
imp 3291 11837
imp 7635 11838
= 3697 3451
imp 11840 89
all 11841
imp 11842 89
= 8145 3452
imp 11844 89
all 11845
imp 11846 89
imp 108 11847
imp 11843 11848
all 11849
= 6470 112
imp 11851 89
all 11852
imp 11853 89
* 3536 17
+ 11855 1
= 11856 148
imp 11857 89
all 11858
imp 11859 89
imp 108 11860
imp 11854 11861
all 11862
all 11863
spec 157 561 1783
spec 11864 561 11865
spec 11850 6 11866
spec 11839 1 11867
mp 7631 11868 7669
mp 186 11869 1783
mp 11801 11833 11870
mp 11769 11795 11871
= 572 572
spec 11763 17 1783
mp 11873 11874 11527
intro 11875
mp 11765 11872 11876
mp 11647 11760 11877
mp 11603 11641 11878
= 572 569
= 11421 1
imp 11881 11616
spec 110 572 1783
spec 11882 569 11883
= 1 11403
refl 569
law 11886
subst 11885 569 364 1783 11887
subst 11881 364 569 11888 1783
mp 11880 11884 11889
mp 11599 11879 11890
mp 11593 11594 11891
intro 11892
imp 204 89
spec 559 1 1783
spec 558 5 11895
mp 11894 11896 1783
mp 186 11893 11897
intro 11898
dne 11899
intro 11900
intro 11901
intro 11902
gen 11903
gen 11904
gen 11905
gen 11906
gen 11907
gen 11908
mp 582 11587 11909
intro 11910
imp 4060 89
spec 210 1 1783
spec 209 5 11913
imp 272 264
spec 206 5 1783
spec 11915 1 11916
mp 200 11917 1783
mp 204 11914 11918
imp 738 121
spec 110 5 1783
spec 11920 1 11921
subst 4060 1 5 1783 4062
mp 104 11922 11923
mp 108 1783 11924
intro 11925
mp 11912 11919 11926
intro 11927
gen 11928
gen 11929
mp 560 11911 11930
intro 11931
+ 5 317
= 11933 127
spec 10891 317 1783
* 5 428
+ 17 11936
= 11937 1
spec 2654 317 2655
subst 11938 318 127 11369 11939
mp 11934 11935 11940
intro 11941
mp 10893 1783 11942
intro 11943
gen 11944
mp 321 11364 11945
intro 11946
dne 11947
intro 11948
gen 11949
gen 11950
gen 11951
gen 11952
mp 557 11932 11953
intro 11954
s 10032
* 11956 1
* 10741 17
s 11958
= 11957 11959
imp 11960 89
all 11961
imp 11962 89
imp 2457 11963
all 11964
imp 11965 89
all 11966
imp 204 368
imp 229 11968
all 11969
* 6 512
s 11971
* 11972 1
* 6201 17
s 11974
= 11973 11975
imp 11976 89
all 11977
imp 11978 89
imp 423 11979
all 11980
imp 11981 89
all 11982
imp 11983 89
imp 11970 11984
imp 359 11985
spec 442 17 1783
spec 11986 5 11987
mp 493 11988 1783
mp 500 11989 1783
+ 10746 112
= 5 11991
imp 11992 89
all 11993
imp 11994 89
imp 11995 89
imp 11227 11996
imp 11997 89
imp 699 10428
imp 683 11999
all 12000
all 12001
imp 12002 89
imp 11998 12003
imp 12004 89
imp 12005 89
all 12006
imp 12007 89
s 11366
* 427 364
+ 12010 17
* 12009 12011
+ 364 12012
= 12013 462
imp 12014 89
all 12015
imp 12016 89
imp 12017 89
imp 460 12018
imp 12019 89
* 10772 112
s 12021
* 10771 519
+ 12023 127
* 12022 12024
+ 519 12025
= 12026 521
imp 12027 89
all 12028
imp 12029 89
imp 12030 89
imp 518 12031
imp 12032 89
imp 528 12033
imp 511 12034
all 12035
all 12036
imp 12037 89
imp 12020 12038
imp 12039 89
s 308
* 302 127
+ 12042 5
* 12041 12043
+ 127 12044
spec 12006 12045 1783
= 25 427
imp 12047 89
all 12048
imp 12049 89
imp 121 6398
spec 175 5 1783
spec 12051 302 12052
= 128 427
imp 12054 89
all 12055
imp 12056 89
= 25 127
imp 12058 89
all 12059
imp 12060 89
imp 7184 121
imp 9946 12062
= 128 17
imp 12064 89
all 12065
imp 12066 89
imp 108 635
imp 12067 12068
all 12069
spec 125 5 1783
spec 12070 112 12071
spec 12063 302 12072
mp 12061 12073 1783
+ 3374 1
= 12075 427
imp 12076 89
all 12077
imp 12078 89
= 128 3374
imp 12080 89
all 12081
imp 12082 89
* 51 364
= 1713 12084
imp 12085 89
all 12086
imp 12087 89
+ 12084 1
= 12089 5
imp 12090 89
all 12091
imp 12092 89
imp 12093 7184
imp 12088 12094
= 2228 17
imp 12096 89
all 12097
imp 12098 89
imp 108 9954
imp 12099 12100
all 12101
spec 125 112 1783
spec 12102 3320 12103
spec 12095 302 12104
= 112 3320
imp 5644 7184
spec 110 112 1783
spec 12107 3320 12108
= 1 3374
spec 56 112 1783
refl 3320
law 12112
subst 12110 3320 112 12111 12113
mp 12106 12109 12114
mp 12083 12105 12115
= 128 127
imp 12117 89
all 12118
imp 12119 89
= 12089 568
imp 12121 89
all 12122
imp 12123 89
imp 7184 12124
imp 9908 12125
= 216 563
imp 12127 89
all 12128
imp 12129 89
+ 3309 1
= 12131 1146
imp 12132 89
all 12133
imp 12134 89
imp 108 12135
imp 12130 12136
all 12137
= 12131 148
imp 12139 89
all 12140
imp 12141 89
imp 108 12142
imp 493 12143
all 12144
all 12145
spec 157 51 1783
spec 12146 168 12147
spec 12138 112 12148
spec 12126 112 12149
spec 220 17 1783
mp 9904 12150 12151
spec 92 112 1783
mp 12120 12152 12153
mp 12079 12116 12154
mp 12057 12074 12155
mp 12050 12053 12156
mp 460 1783 12157
* 1 12043
+ 12159 127
* 12160 303
+ 12161 5
= 12045 12162
spec 12015 12160 1783
s 470
* 12165 12011
+ 364 12166
* 1 12011
+ 12168 364
* 12169 428
+ 12170 17
= 12167 12171
s 11228
* 10740 512
+ 12174 5
* 12173 12175
+ 512 12176
* 1 12175
+ 12178 512
* 12179 10741
+ 12180 5
= 12177 12181
all 12182
s 11251
* 10771 17
+ 12185 5
* 12184 12186
+ 17 12187
* 1 12186
+ 12189 17
* 12190 10772
+ 12191 5
= 12188 12192
all 12193
all 12194
spec 455 302 1783
spec 12195 127 12196
spec 12183 5 12197
spec 12172 1 12198
mp 12163 12164 12199
intro 12200
mp 12017 12158 12201
intro 12202
mp 12020 1783 12203
= 11306 12025
imp 12205 89
all 12206
imp 12207 89
* 6736 1
= 12209 5
imp 12210 89
all 12211
imp 12212 89
+ 690 5
= 12214 6773
imp 12215 89
all 12216
imp 12217 89
imp 12218 89
imp 6772 12219
imp 12220 89
imp 12213 12221
imp 6780 12222
+ 12174 112
* 11959 12224
= 169 6782
imp 12226 89
all 12227
imp 12228 89
+ 6787 17
= 789 12230
imp 12231 89
all 12232
imp 12233 89
imp 12234 89
imp 12229 12235
imp 12236 89
* 6782 1
= 12238 5
imp 12239 89
all 12240
imp 12241 89
+ 789 5
= 12243 12230
imp 12244 89
all 12245
imp 12246 89
imp 12247 89
imp 12229 12248
imp 12249 89
imp 12242 12250
imp 12237 12251
all 12252
= 169 10544
imp 12254 89
all 12255
imp 12256 89
+ 10549 17
= 796 12258
imp 12259 89
all 12260
imp 12261 89
imp 12262 89
imp 12257 12263
imp 12264 89
* 10544 1
= 12266 5
imp 12267 89
all 12268
imp 12269 89
+ 796 5
= 12271 12258
imp 12272 89
all 12273
imp 12274 89
imp 12275 89
imp 12257 12276
imp 12277 89
imp 12270 12278
imp 12265 12279
all 12280
all 12281
= 825 462
imp 12283 89
all 12284
imp 12285 89
imp 12286 89
imp 460 12287
imp 12288 89
+ 825 5
= 12290 462
imp 12291 89
all 12292
imp 12293 89
imp 12294 89
imp 460 12295
imp 12296 89
imp 474 12297
imp 12289 12298
all 12299
all 12300
all 12301
spec 488 512 1783
spec 12302 364 12303
spec 12282 5 12304
spec 12253 1 12305
spec 12223 12225 12306
mp 528 12307 1783
= 11306 12022
imp 12309 89
all 12310
imp 12311 89
* 953 127
s 12313
= 12209 12314
imp 12315 89
all 12316
imp 12317 89
* 12314 5
= 12209 12319
imp 12320 89
all 12321
imp 12322 89
imp 12318 12323
= 12238 17
imp 12325 89
all 12326
imp 12327 89
= 12238 69
imp 12329 89
all 12330
imp 12331 89
imp 12328 12332
all 12333
spec 249 11956 1783
spec 12334 11959 12335
spec 12324 12224 12336
* 6 519
s 12338
* 12339 1
= 12340 12314
imp 12341 89
all 12342
imp 12343 89
imp 9683 12344
spec 12345 5 1783
mp 511 12346 1783
mp 12312 12337 12347
mp 12208 12308 12348
intro 12349
intro 12350
gen 12351
gen 12352
mp 12037 12204 12353
intro 12354
mp 12040 12046 12355
intro 12356
mp 12008 1783 12357
intro 12358
gen 12359
mp 11967 11990 12360
intro 12361
dne 12362
intro 12363
intro 12364
intro 12365
gen 12366
gen 12367
gen 12368
gen 12369
mp 552 11955 12370
intro 12371
mp 460 1783 1783
intro 12373
intro 12374
mp 468 1783 12375
intro 12376
dne 12377
mp 460 1783 12378
mp 466 1783 1783
intro 12380
intro 12381
mp 468 1783 12382
intro 12383
dne 12384
+ 512 17
= 12386 11991
imp 12387 89
all 12388
imp 12389 89
= 11228 17
imp 12391 89
all 12392
+ 519 112
+ 10777 127
= 12394 12395
imp 12396 89
all 12397
imp 12398 89
* 8 10741
+ 12400 112
= 12386 12401
spec 12397 8 1783
* 18 10772
+ 12404 127
= 2293 12405
* 5 10741
+ 12407 112
= 1 519
refl 512
law 12410
subst 12409 512 12408 1783 12411
* 17 10772
+ 12413 127
+ 12414 1
= 12415 12405
* 10772 5
= 1 12417
refl 11228
law 12419
subst 12418 11228 17 1783 12420
subst 769 17 11228 12421 2591
+ 12414 12417
= 12423 1
* 127 364
* 1 12425
* 5 12425
+ 1213 112
+ 12427 12428
+ 5 12429
+ 2258 12430
+ 12426 12431
+ 1 12432
= 1 12405
= 12405 1
+ 12427 1213
+ 5 12436
+ 2258 12437
+ 12426 12438
+ 1 12439
+ 12440 112
* 364 512
* 5 12442
* 17 12442
+ 12444 5645
+ 17 12445
+ 1021 12446
+ 12443 12447
+ 5 12448
+ 12449 127
= 12450 1
+ 12439 112
+ 1 12452
+ 12448 127
+ 5 12454
= 12455 8
= 12454 1
+ 12438 112
+ 12426 12458
+ 12447 127
+ 12443 12460
+ 12443 1
= 12461 12462
= 12460 1
+ 12437 112
+ 2258 12465
+ 12446 127
+ 1021 12467
= 12468 2271
= 12467 1
+ 12436 112
+ 5 12471
+ 12445 127
+ 17 12473
= 12474 25
+ 12445 1
+ 5645 1
+ 12444 12477
= 12476 12478
* 512 519
* 112 12480
+ 12481 5
+ 12482 1
+ 12481 8
= 12483 12484
all 12485
spec 23 12427 1783
spec 12486 1213 12487
spec 12479 112 12488
refl 12472
law 12490
subst 12475 12471 12429 12489 12491
+ 12446 1
+ 17 12476
= 12493 12494
+ 112 8
= 159 12496
all 12497
spec 23 5 1783
spec 12498 12436 12499
spec 12495 112 12500
subst 12470 12472 12430 12492 12501
refl 12466
law 12503
subst 12469 12465 12430 12502 12504
+ 12447 1
+ 1021 12493
= 12506 12507
spec 2317 12437 2318
spec 12508 112 12509
subst 12464 12466 12431 12505 12510
refl 12459
law 12512
subst 12463 12458 12431 12511 12513
+ 12448 1
+ 12443 12506
= 12515 12516
* 17 12480
+ 12518 5
+ 12519 1
+ 12518 8
= 12520 12521
all 12522
spec 23 12426 1783
spec 12523 12438 12524
spec 12517 112 12525
subst 12457 12459 12432 12514 12526
refl 12453
law 12528
subst 12456 12452 12432 12527 12529
+ 12449 1
+ 5 12515
= 12531 12532
spec 23 1 1783
spec 22 12439 12534
spec 12533 112 12535
subst 12451 12453 12433 12530 12536
= 12405 2069
= 12404 1
+ 12425 364
+ 51 12540
* 13 12541
+ 5 17
+ 12442 512
+ 51 12544
* 12543 12545
= 12546 1
+ 12426 2258
+ 1 12548
+ 12549 12437
+ 12443 1021
+ 5 12551
+ 12552 12446
= 12553 1
+ 12548 12437
+ 1 12555
+ 12551 12446
+ 5 12557
= 12558 8
+ 12551 1
+ 12443 2271
= 12560 12561
spec 12523 2258 12524
spec 12562 12437 12563
refl 12556
law 12565
subst 12559 12555 12439 12564 12566
+ 12552 1
+ 5 12560
= 12568 12569
spec 22 12548 12534
spec 12570 12437 12571
subst 12554 12556 12440 12567 12572
* 1 12541
* 5 12541
+ 12574 12575
* 5 12545
* 17 12545
+ 12577 12578
= 12579 1
+ 12549 12575
+ 12552 12578
= 12582 12568
= 12578 1
* 5 51
* 5 12540
+ 12585 12586
* 17 51
* 17 12544
+ 12588 12589
= 12590 1
+ 5 12586
+ 17 12589
= 12593 25
+ 12442 1
* 17 12595
+ 12444 70
= 12596 12597
* 112 8
+ 148 238
= 12599 12600
all 12601
spec 74 5 1783
spec 12602 12425 12603
spec 12598 364 12604
refl 12592
law 12606
subst 12594 12586 12436 12605 12607
+ 1 12589
= 12590 12609
refl 12587
law 12611
subst 12610 12585 5 4769 12612
subst 12591 12592 12437 12608 12613
* 17 216
+ 12588 70
= 12615 12616
spec 12602 51 12603
spec 12617 12540 12618
subst 12584 12587 12437 12614 12619
refl 12581
law 12621
subst 12583 12575 12437 12620 12622
+ 1 12578
= 12579 12624
= 12577 1
* 1 12540
+ 52 12627
* 5 12544
+ 12585 12629
= 12630 1
+ 1 12627
+ 5 12629
= 12633 8
* 5 12595
+ 12443 59
= 12635 12636
spec 74 1 1783
spec 73 12425 12638
spec 12637 364 12639
refl 12632
law 12641
subst 12634 12627 12548 12640 12642
+ 1 12629
= 12630 12644
spec 53 1 1783
refl 12628
law 12647
subst 12645 52 1 12646 12648
subst 12631 12632 12549 12643 12649
* 5 216
+ 12585 59
= 12651 12652
spec 73 51 12638
spec 12653 12540 12654
subst 12626 12628 12549 12650 12655
refl 12576
law 12657
subst 12625 12574 12549 12656 12658
subst 12580 12581 12550 12623 12659
* 12543 1
+ 59 70
= 12661 12662
spec 80 1 1783
spec 79 5 12664
spec 12663 12541 12665
subst 12547 12576 12550 12660 12666
subst 12547 12550 12440 12573 12667
* 13 10741
* 12543 10772
= 12670 12661
= 10772 1
+ 12540 51
+ 12544 51
= 12674 1
+ 12425 2109
+ 12442 216
+ 51 12595
= 12677 12678
+ 12480 8
+ 12480 1
+ 5 12681
= 12680 12682
all 12683
spec 34 12425 1783
spec 12684 51 12685
spec 12679 364 12686
+ 12425 5142
+ 512 51
+ 12442 12689
= 12690 12595
spec 2274 51 2275
refl 12688
law 12693
subst 12691 5142 2109 12692 12694
+ 12544 1
+ 12442 2228
= 12696 12697
+ 12480 5
+ 12699 1
= 12700 12680
all 12701
spec 23 12425 1783
spec 12702 364 12703
spec 12698 51 12704
subst 12675 12688 12676 12695 12705
subst 12675 12676 12541 12687 12706
s 12540
= 1 12674
+ 12540 0
s 12710
+ 12544 0
s 12712
= 12713 193
add0 12540
law 12715
refl 12711
law 12717
subst 12714 12710 12540 12716 12718
addS 12540 0
law 12720
subst 12675 12711 12708 12719 12721
refl 12673
law 12723
subst 12709 12673 12708 12722 12724
= 10772 193
= 10771 1
* 2106 364
* 2109 512
= 12729 1
+ 364 12425
spec 2274 12425 2275
+ 12084 12425
* 51 512
+ 12734 12442
+ 1 12442
= 12735 12736
spec 56 364 1783
refl 12733
law 12739
subst 12737 12084 364 12738 12740
* 2109 1
+ 55 1724
= 12742 12743
spec 3062 127 3063
spec 12744 364 12745
subst 12730 12733 12731 12741 12746
subst 12730 12731 12540 12732 12747
= 10771 2295
= 563 1
= 1 5142
= 5142 1
= 4680 193
add0 127
law 12754
refl 8098
law 12756
subst 12753 8097 127 12755 12757
addS 127 0
law 12759
subst 12752 8098 561 12758 12760
refl 5140
law 12762
subst 12751 5140 561 12761 12763
subst 12750 5140 2106 5145 12764
refl 10740
law 12766
subst 12749 561 2106 12765 12767
subst 12727 12728 12540 12748 12768
refl 10741
law 12770
subst 12726 10740 12540 12769 12771
subst 12672 12708 12673 12725 12772
subst 12672 12673 12541 12707 12773
refl 12669
law 12775
subst 12671 10741 12541 12774 12776
= 12404 10777
refl 12400
law 12779
subst 12778 8 13 2656 12780
subst 12539 12669 12542 12777 12781
subst 12539 12542 12440 12668 12782
refl 12401
law 12784
subst 12538 12400 12440 12783 12785
subst 12435 12441 12433 12537 12786
subst 12434 12401 12433 12787 12785
+ 12430 12549
+ 5645 127
+ 12444 12790
+ 17 12791
+ 12792 12552
= 12793 1
+ 2258 12429
+ 12426 12795
+ 1 12796
+ 5 12797
+ 1021 12791
+ 12443 12799
+ 5 12800
+ 17 12801
= 12802 1
+ 5 12796
+ 1 12804
+ 17 12800
+ 5 12806
= 12807 8
= 12806 1
+ 5 12795
+ 12426 12810
+ 17 12799
+ 12443 12812
= 12813 12462
+ 17 2271
+ 1021 25
= 12815 12816
+ 5 113
= 12496 12818
all 12819
spec 34 5 1783
spec 12820 2258 12821
spec 12817 12429 12822
refl 12811
law 12824
subst 12814 12810 12431 12823 12825
+ 17 12462
+ 12443 25
= 12827 12828
spec 12820 12426 12821
spec 12829 12795 12830
subst 12809 12811 12432 12826 12831
refl 12805
law 12833
subst 12808 12804 12432 12832 12834
spec 12820 1 12821
spec 32 12796 12836
subst 12803 12805 12433 12835 12837
+ 12429 12549
+ 5 12839
+ 12791 12552
+ 17 12841
= 12842 25
= 12841 1
+ 2258 12428
+ 12426 12845
+ 1 12846
+ 12427 12847
+ 1021 12790
+ 12443 12849
+ 5 12850
+ 12444 12851
= 12852 1
+ 12427 12846
+ 1 12854
+ 12444 12850
+ 5 12856
= 12857 8
= 12856 1
+ 12427 12845
+ 12426 12860
+ 12444 12849
+ 12443 12862
= 12863 12462
+ 12444 2271
+ 12444 1
+ 1021 12866
= 12865 12867
+ 12481 1
+ 5 12869
= 12484 12870
all 12871
spec 34 12427 1783
spec 12872 2258 12873
spec 12868 12428 12874
refl 12861
law 12876
subst 12864 12860 12795 12875 12877
+ 12444 12462
+ 12443 12866
= 12879 12880
spec 12872 12426 12873
spec 12881 12845 12882
subst 12859 12861 12796 12878 12883
refl 12855
law 12885
subst 12858 12854 12796 12884 12886
+ 12444 8
+ 5 12866
= 12888 12889
spec 12872 1 12873
spec 12890 12846 12891
subst 12853 12855 12797 12887 12892
+ 12428 12549
+ 12427 12894
+ 12790 12552
+ 12444 12896
= 12897 12866
= 12896 1
+ 2258 112
+ 12426 12900
+ 1 12901
+ 1213 12902
+ 1021 127
+ 12443 12904
+ 5 12905
+ 5645 12906
= 12907 1
+ 1213 12901
+ 1 12909
+ 5645 12905
+ 5 12911
= 12912 8
= 12911 1
+ 1213 12900
+ 12426 12915
+ 5645 12904
+ 12443 12917
= 12918 12462
+ 5645 2271
+ 1021 12477
= 12920 12921
+ 5805 8
+ 5805 1
+ 5 12924
= 12923 12925
all 12926
spec 34 1213 1783
spec 12927 2258 12928
spec 12922 112 12929
refl 12916
law 12931
subst 12919 12915 12845 12930 12932
+ 5645 12462
+ 12443 12477
= 12934 12935
spec 12927 12426 12928
spec 12936 12900 12937
subst 12914 12916 12846 12933 12938
refl 12910
law 12940
subst 12913 12909 12846 12939 12941
+ 5645 8
+ 5 12477
= 12943 12944
spec 12927 1 12928
spec 12945 12901 12946
subst 12908 12910 12847 12942 12947
+ 112 12549
+ 1213 12949
+ 127 12552
+ 5645 12951
= 12952 12477
= 12951 1
+ 112 12548
+ 1 12955
+ 127 12551
+ 5 12957
= 12958 8
= 12957 1
+ 112 2258
+ 12426 12961
+ 127 1021
+ 12443 12963
= 12964 12462
spec 8092 2258 8093
refl 12962
law 12967
subst 12965 12961 12900 12966 12968
+ 127 12462
+ 12443 128
= 12970 12971
+ 364 8
+ 5 1713
= 12973 12974
all 12975
spec 34 112 1783
spec 12976 12426 12977
spec 12972 2258 12978
subst 12960 12962 12901 12969 12979
refl 12956
law 12981
subst 12959 12955 12901 12980 12982
spec 12976 1 12977
spec 5135 12548 12984
subst 12954 12956 12902 12983 12985
refl 12950
law 12987
subst 12953 12949 12902 12986 12988
+ 12790 1
+ 5645 128
= 12990 12991
+ 5805 5
+ 12993 1
= 12994 12923
all 12995
spec 23 1213 1783
spec 12996 112 12997
spec 12992 12549 12998
subst 12899 12950 12903 12989 12999
subst 12899 12903 12847 12948 13000
refl 12895
law 13002
subst 12898 12894 12847 13001 13003
+ 12791 1
+ 12444 12990
= 13005 13006
spec 12486 12428 12487
spec 13007 12549 13008
subst 12844 12895 12848 13004 13009
subst 12844 12848 12797 12893 13010
refl 12840
law 13012
subst 12843 12839 12797 13011 13013
+ 12792 1
+ 17 13005
= 13015 13016
spec 12498 12429 12499
spec 13017 12549 13018
subst 12794 12840 12798 13014 13019
subst 12794 12798 12433 12838 13020
+ 12430 11228
+ 12792 12417
= 13023 13015
= 12417 1
* 12541 1
* 12545 5
= 13027 1
* 12540 1
+ 55 13029
* 12544 5
+ 1002 13031
= 13032 1
+ 1 13029
+ 5 13031
= 13035 8
= 13031 1
* 12425 1
+ 13038 1724
* 12442 5
+ 13040 2057
= 13041 1
+ 12426 1724
+ 12443 2057
= 13044 12462
refl 13043
law 13046
subst 13045 1724 2258 2298 13047
= 13041 2340
= 13040 1
* 127 2258
* 364 1021
= 13052 1
* 5014 364
* 1213 1
* 5 1724
= 13055 13056
spec 85 127 5010
spec 13057 364 13058
* 2439 364
* 5025 512
= 13061 2295
spec 3529 1 3530
refl 13060
law 13064
subst 13062 2439 5014 13063 13065
= 1 13061
* 2057 1
* 512 59
= 13068 13069
all 13070
spec 86 127 1783
spec 13071 1 13072
spec 5028 364 13073
subst 13067 13060 13051 13074 13065
subst 13053 13060 13054 13066 13075
subst 13053 13054 12426 13059 13076
* 127 1724
* 364 2057
= 13079 1724
refl 13078
law 13081
subst 13080 1724 2258 2298 13082
* 12442 1
* 364 1841
= 13084 13085
spec 13071 364 13072
spec 13086 1 13087
subst 13050 13078 13051 13083 13088
subst 13050 13051 12426 13077 13089
refl 13039
law 13091
subst 13049 13038 12426 13090 13092
subst 13042 13043 12548 13048 13093
* 12544 1
+ 13084 1841
= 13095 13096
* 12699 1
* 12480 1
+ 13099 59
= 13098 13100
all 13101
spec 80 12425 1783
spec 13102 364 13103
spec 13097 1 13104
subst 13037 13039 12548 13094 13105
refl 13034
law 13107
subst 13036 13029 12548 13106 13108
+ 1 13031
= 13032 13110
refl 13030
law 13112
subst 13111 55 1 3146 13113
subst 13033 13034 12549 13109 13114
* 12545 1
+ 55 13095
= 13116 13117
spec 3062 12540 3063
spec 13118 1 13119
subst 13028 13030 12549 13115 13120
= 12417 64
subst 13122 10741 12541 12774 12420
subst 13025 13026 12549 13121 13123
refl 13022
law 13125
subst 13024 11228 12549 13124 13126
+ 1 12417
= 12423 13128
= 12414 1
= 12414 2069
= 12413 1
= 12413 70
refl 12407
law 13134
subst 13133 10741 12541 12774 13135
subst 13132 12575 12437 12620 13136
refl 12408
law 13138
subst 13131 12407 12437 13137 13139
subst 13130 12465 12430 12502 13140
+ 12408 11228
refl 13142
law 13143
subst 13129 12408 12430 13141 13144
subst 12424 13022 12789 13127 13145
subst 12424 12789 12433 13021 13146
subst 12424 12433 12401 12788 13147
subst 12416 11228 17 12422 13148
subst 12406 12408 512 12412 13149
mp 12402 12403 13150
intro 13151
mp 12399 1783 13152
intro 13153
gen 13154
mp 12393 1783 13155
intro 13156
dne 13157
mp 12390 1783 13158
intro 13159
gen 13160
mp 465 12385 13161
intro 13162
dne 13163
mp 479 12379 13164
intro 13165
intro 13166
intro 13167
gen 13168
gen 13169
gen 13170
gen 13171
gen 13172
mp 489 12372 13173
intro 13174
* 666 722
+ 112 13176
= 13177 1
* 1 7043
* 17 112
* 1 13180
* 17 1592
* 1 13182
+ 17 13180
+ 5 13184
+ 13183 13185
+ 13181 13186
+ 13179 13187
+ 64 13188
* 5 722
+ 13190 112
* 13191 561
+ 13192 17
= 1 13193
= 13193 1
+ 13183 13184
+ 13181 13196
+ 13179 13197
+ 64 13198
+ 13199 5
* 5 17
* 5 5944
* 5 3110
* 112 9182
* 5 13204
+ 112 3110
+ 13205 13206
+ 13203 13207
+ 13202 13208
+ 13201 13209
+ 13210 17
= 13211 1
+ 13198 5
+ 64 13213
+ 13209 17
+ 13201 13215
+ 13201 1
= 13216 13217
= 13215 1
+ 13197 5
+ 13179 13220
+ 13208 17
+ 13202 13222
+ 13202 1
= 13223 13224
= 13222 1
+ 13196 5
+ 13181 13227
+ 13207 17
+ 13203 13229
+ 13203 1
= 13230 13231
= 13229 1
+ 13184 5
+ 13183 13234
+ 13206 17
+ 13205 13236
+ 13205 1
= 13237 13238
= 13236 1
+ 5 13180
+ 17 13241
+ 112 25
+ 17 113
= 13243 13244
spec 5136 5 5137
spec 13245 13180 13246
+ 13180 5
+ 17 13248
+ 3110 17
+ 112 13250
= 13251 113
+ 3110 1
+ 1 3110
= 13253 13254
spec 15 13180 1783
spec 13255 5 13256
refl 13249
law 13258
subst 13252 13248 13241 13257 13259
+ 13206 1
+ 112 13253
= 13261 13262
spec 5155 13180 5156
spec 13263 5 13264
subst 13240 13249 13242 13260 13265
subst 13240 13242 13185 13247 13266
refl 13235
law 13268
subst 13239 13234 13185 13267 13269
+ 13207 1
+ 13205 13261
= 13271 13272
* 127 1697
* 17 13274
+ 13275 5
+ 13276 1
+ 13275 8
= 13277 13278
all 13279
spec 23 13183 1783
spec 13280 13184 13281
spec 13273 5 13282
subst 13233 13235 13186 13270 13283
refl 13228
law 13285
subst 13232 13227 13186 13284 13286
+ 13208 1
+ 13203 13271
= 13288 13289
* 17 12425
+ 13291 5
+ 13292 1
+ 13291 8
= 13293 13294
all 13295
spec 23 13181 1783
spec 13296 13196 13297
spec 13290 5 13298
subst 13226 13228 13187 13287 13299
refl 13221
law 13301
subst 13225 13220 13187 13300 13302
+ 13209 1
+ 13202 13288
= 13304 13305
* 17 1281
+ 13307 5
+ 13308 1
+ 13307 8
= 13309 13310
all 13311
spec 23 13179 1783
spec 13312 13197 13313
spec 13306 5 13314
subst 13219 13221 13188 13303 13315
refl 13214
law 13317
subst 13218 13213 13188 13316 13318
+ 13210 1
+ 13201 13304
= 13320 13321
+ 13248 1
+ 13180 8
= 13323 13324
all 13325
spec 23 64 1783
spec 13326 13198 13327
spec 13322 5 13328
subst 13212 13214 13189 13319 13329
= 13193 42
= 13192 1
+ 13181 17
+ 64 13333
* 13334 2184
+ 13203 112
+ 13201 13336
* 13337 2106
= 13338 1
+ 64 13179
+ 13340 13197
+ 13201 13202
+ 13342 1
+ 13201 13224
= 13343 13344
spec 13326 13179 13327
spec 13345 13197 13346
* 64 2184
* 13333 2184
+ 13348 13349
* 13201 2106
* 13336 2106
+ 13351 13352
= 13353 1
+ 13340 13349
+ 13342 13352
= 13356 13343
= 13352 1
+ 13181 13183
+ 13359 13184
+ 13203 13205
+ 13361 1
+ 13203 13238
= 13362 13363
spec 13296 13183 13297
spec 13364 13184 13365
* 13181 2184
* 17 2184
+ 13367 13368
* 13203 2106
* 112 2106
+ 13370 13371
= 13372 1
+ 13359 13368
+ 13361 13371
= 13375 13362
= 13371 1
+ 12588 13180
* 112 51
+ 13379 3110
= 13380 13254
spec 53 17 1783
refl 13378
law 13383
subst 13381 12588 17 13382 13384
* 112 216
+ 13379 238
= 13386 13387
* 127 8
+ 731 2439
= 13389 13390
all 13391
spec 74 17 1783
spec 13392 51 13393
spec 13388 112 13394
subst 13377 13378 13184 13385 13395
refl 13374
law 13397
subst 13376 13368 13184 13396 13398
+ 1 13371
= 13372 13400
= 13370 1
* 13181 51
* 13181 112
+ 13403 13404
* 13203 51
* 13203 127
+ 13406 13407
= 13408 1
+ 13181 13404
+ 13203 13407
= 13411 13231
= 13407 1
* 13180 112
* 1 13414
* 3110 127
* 5 13416
= 13417 59
* 3110 1
* 112 2439
= 13419 13420
all 5024
spec 86 17 1783
spec 13422 112 13423
spec 13421 112 13424
refl 13415
law 13426
subst 13418 13414 13182 13425 13427
* 13203 1
* 5 13419
= 13429 13430
spec 85 13180 5010
spec 13431 112 13432
subst 13413 13415 13183 13428 13433
refl 13410
law 13435
subst 13412 13404 13183 13434 13436
+ 1 13407
= 13408 13438
spec 53 13181 1783
refl 13405
law 13441
subst 13439 13403 13181 13440 13442
subst 13409 13410 13359 13437 13443
* 13203 216
+ 13406 13429
= 13445 13446
* 13291 8
* 13291 5
* 13291 1
+ 13449 13450
= 13448 13451
all 13452
spec 74 13181 1783
spec 13453 51 13454
spec 13447 112 13455
subst 13402 13405 13359 13444 13456
refl 13369
law 13458
subst 13401 13367 13359 13457 13459
subst 13373 13374 13360 13399 13460
* 13336 1
+ 13429 238
= 13462 13463
* 13292 1
+ 13450 59
= 13465 13466
all 13467
spec 80 13181 1783
spec 13468 17 13469
spec 13464 2184 13470
subst 13358 13369 13360 13461 13471
subst 13358 13360 13197 13366 13472
refl 13355
law 13474
subst 13357 13349 13197 13473 13475
+ 1 13352
= 13353 13477
= 13351 1
* 64 51
* 64 112
+ 13480 13481
* 13201 51
* 13201 127
+ 13483 13484
= 13485 1
+ 64 13481
+ 13201 13484
= 13488 13217
* 13201 1
* 5 70
= 13490 13491
spec 85 5 5010
spec 13492 112 13493
refl 13487
law 13495
subst 13489 13481 13179 13494 13496
+ 1 13484
= 13485 13498
spec 53 64 1783
refl 13482
law 13501
subst 13499 13480 64 13500 13502
subst 13486 13487 13340 13497 13503
* 13201 216
+ 13483 13490
= 13505 13506
* 13180 8
* 13180 5
* 13180 1
+ 13509 13510
= 13508 13511
all 13512
spec 74 64 1783
spec 13513 51 13514
spec 13507 112 13515
subst 13479 13482 13340 13504 13516
refl 13350
law 13518
subst 13478 13348 13340 13517 13519
subst 13354 13355 13341 13476 13520
* 13337 1
+ 13490 13462
= 13522 13523
* 13248 1
+ 13510 59
= 13525 13526
all 13527
spec 80 64 1783
spec 13528 13333 13529
spec 13524 2184 13530
subst 13339 13350 13341 13521 13531
subst 13339 13341 13199 13347 13532
* 13334 283
* 13337 561
= 13535 13522
refl 13534
law 13537
subst 13536 283 2184 8111 13538
* 1 561
= 13192 13540
= 13191 1
+ 64 13181
+ 13543 17
+ 13201 13203
+ 13545 1
+ 13201 13231
= 13546 13547
spec 13326 13181 13327
spec 13548 17 13549
= 13191 2293
= 13190 1
* 1 13241
* 5 25
+ 13201 59
= 13554 13555
spec 73 5 12638
spec 13556 13180 13557
= 13190 59
= 722 1
= 722 42
spec 5015 17 5016
refl 445
law 13563
subst 13561 348 13180 13562 13564
subst 13560 13248 13241 13257 13565
refl 448
law 13567
subst 13559 445 13241 13566 13568
subst 13552 13553 13543 13558 13569
refl 449
law 13571
subst 13551 448 13543 13570 13572
subst 13542 13544 13334 13550 13573
refl 450
law 13575
subst 13541 449 13334 13574 13576
subst 13332 13534 13335 13539 13577
subst 13332 13335 13199 13533 13578
refl 451
law 13580
subst 13331 450 13199 13579 13581
subst 13195 13200 13189 13330 13582
subst 13194 451 13189 13583 13581
+ 13183 13241
+ 13181 13585
+ 13179 13586
+ 64 13587
+ 17 13588
+ 17 3110
+ 13205 13590
+ 13203 13591
+ 13202 13592
+ 13201 13593
+ 112 13594
= 13595 1
+ 17 13587
+ 64 13597
+ 112 13593
+ 13201 13599
= 13600 13217
= 13599 1
+ 17 13586
+ 13179 13603
+ 112 13592
+ 13202 13605
= 13606 13224
= 13605 1
+ 17 13585
+ 13181 13609
+ 112 13591
+ 13203 13611
= 13612 13231
= 13611 1
+ 13183 13242
+ 112 13590
+ 13205 13616
= 13617 13238
refl 13615
law 13619
subst 13618 13242 13185 13247 13620
+ 112 13238
+ 13205 113
= 13622 13623
spec 5136 13183 5137
spec 13624 13241 13625
subst 13614 13615 13186 13621 13626
refl 13610
law 13628
subst 13613 13609 13186 13627 13629
+ 112 13231
+ 13203 113
= 13631 13632
spec 5136 13181 5137
spec 13633 13585 13634
subst 13608 13610 13187 13630 13635
refl 13604
law 13637
subst 13607 13603 13187 13636 13638
+ 112 13224
+ 13202 113
= 13640 13641
spec 5136 13179 5137
spec 13642 13586 13643
subst 13602 13604 13188 13639 13644
refl 13598
law 13646
subst 13601 13597 13188 13645 13647
+ 112 13217
+ 13201 113
= 13649 13650
spec 5136 64 5137
spec 13651 13587 13652
subst 13596 13598 13189 13648 13653
= 13177 113
= 13176 1
+ 1 1173
+ 51 13657
* 13658 13241
+ 5 3305
+ 51 13660
* 13661 13590
= 13662 1
+ 13179 13359
+ 64 13664
+ 13241 13665
+ 13202 13361
+ 13201 13667
+ 13590 13668
= 13669 1
+ 13183 13180
+ 13181 13671
+ 13179 13672
+ 64 13673
+ 5 13674
+ 13205 3110
+ 13203 13676
+ 13202 13677
+ 13201 13678
+ 17 13679
= 13680 1
+ 5 13673
+ 64 13682
+ 17 13678
+ 13201 13684
= 13685 13217
= 13684 1
+ 5 13672
+ 13179 13688
+ 17 13677
+ 13202 13690
= 13691 13224
= 13690 1
+ 5 13671
+ 13181 13694
+ 17 13676
+ 13203 13696
= 13697 13231
+ 17 13238
+ 13205 25
= 13699 13700
spec 12820 13183 12821
spec 13701 13180 13702
refl 13695
law 13704
subst 13698 13694 13585 13703 13705
+ 17 13231
+ 13203 25
= 13707 13708
spec 12820 13181 12821
spec 13709 13671 13710
subst 13693 13695 13586 13706 13711
refl 13689
law 13713
subst 13692 13688 13586 13712 13714
+ 17 13224
+ 13202 25
= 13716 13717
spec 12820 13179 12821
spec 13718 13672 13719
subst 13687 13689 13587 13715 13720
refl 13683
law 13722
subst 13686 13682 13587 13721 13723
+ 17 13217
+ 13201 25
= 13725 13726
spec 12820 64 12821
spec 13727 13673 13728
subst 13681 13683 13588 13724 13729
+ 13180 13665
+ 5 13731
+ 3110 13668
+ 17 13733
= 13734 25
= 13733 1
+ 13180 13664
+ 64 13737
+ 3110 13667
+ 13201 13739
= 13740 13217
= 13739 1
+ 13180 13359
+ 13179 13743
+ 3110 13361
+ 13202 13745
= 13746 13224
= 13745 1
+ 13180 13183
+ 13181 13749
+ 3110 13205
+ 13203 13751
= 13752 13231
spec 13255 13183 13256
refl 13750
law 13755
subst 13753 13749 13671 13754 13756
+ 3110 13231
+ 13203 13253
= 13758 13759
+ 12425 8
+ 12425 1
+ 5 13762
= 13761 13763
all 13764
spec 34 13180 1783
spec 13765 13181 13766
spec 13760 13183 13767
subst 13748 13750 13672 13757 13768
refl 13744
law 13770
subst 13747 13743 13672 13769 13771
+ 3110 13224
+ 13202 13253
= 13773 13774
spec 13765 13179 13766
spec 13775 13359 13776
subst 13742 13744 13673 13772 13777
refl 13738
law 13779
subst 13741 13737 13673 13778 13780
+ 3110 13217
+ 13201 13253
= 13782 13783
spec 13765 64 13766
spec 13784 13664 13785
subst 13736 13738 13674 13781 13786
refl 13732
law 13788
subst 13735 13731 13674 13787 13789
+ 13590 1
+ 17 13253
= 13791 13792
spec 12498 13180 12499
spec 13793 13665 13794
subst 13670 13732 13675 13790 13795
subst 13670 13675 13588 13730 13796
* 51 13241
* 13657 13241
+ 13798 13799
* 51 13590
* 13660 13590
+ 13801 13802
= 13803 1
+ 13241 13799
+ 13590 13802
= 13806 13791
= 13802 1
+ 13179 13183
+ 13543 13809
+ 13202 13205
+ 13545 13811
= 13812 1
+ 13181 13809
+ 64 13814
+ 13203 13811
+ 13201 13816
= 13817 13217
+ 13203 13224
+ 13202 13231
= 13819 13820
+ 13291 1
+ 5 13822
= 13294 13823
all 13824
spec 34 13181 1783
spec 13825 13179 13826
spec 13821 13183 13827
refl 13815
law 13829
subst 13818 13814 13664 13828 13830
spec 13548 13809 13549
subst 13813 13815 13665 13831 13832
* 1173 13241
+ 13553 13834
* 5 13590
* 3305 13590
+ 13836 13837
= 13838 1
+ 13543 13834
+ 13545 13837
= 13841 13546
= 13837 1
* 1173 5
* 1173 13180
+ 13844 13845
* 3305 17
* 3305 3110
+ 13847 13848
= 13849 1
+ 13179 13845
+ 13202 13848
= 13852 13224
= 13848 1
* 112 13180
* 1 13855
* 127 3110
* 5 13857
= 13858 59
= 13857 1
* 348 112
* 721 127
= 13862 5014
refl 13861
law 13864
subst 13863 348 13180 13562 13865
= 1 13862
* 721 1
* 127 238
= 13868 13869
spec 5029 17 5030
spec 13870 112 13871
subst 13867 13861 13855 13872 13865
subst 13860 13861 13414 13866 13873
subst 13860 13414 13182 13425 13874
refl 13856
law 13876
subst 13859 13855 13182 13875 13877
spec 5009 13180 5011
subst 13854 13856 13183 13878 13879
refl 13851
law 13881
subst 13853 13845 13183 13880 13882
+ 1 13848
= 13849 13884
= 13847 1
* 1 148
* 5 146
= 13888 59
refl 13887
law 13890
subst 13889 148 7043 7930 13891
spec 5009 5 5011
subst 13886 13887 13179 13892 13893
refl 13846
law 13895
subst 13885 13844 13179 13894 13896
subst 13850 13851 13809 13883 13897
* 3305 25
+ 13847 5007
= 13899 13900
* 3268 8
* 3268 5
* 3268 1
+ 13903 13904
= 13902 13905
all 13906
spec 74 1173 1783
spec 13907 5 13908
spec 13901 13180 13909
subst 13843 13846 13809 13898 13910
refl 13840
law 13912
subst 13842 13834 13809 13911 13913
+ 1 13837
= 13838 13915
refl 13835
law 13917
subst 13916 13553 13543 13558 13918
subst 13839 13840 13810 13914 13919
* 13660 1
+ 59 5007
= 13921 13922
spec 79 1173 12664
spec 13923 13241 13924
subst 13808 13835 13810 13920 13925
subst 13808 13810 13665 13833 13926
refl 13805
law 13928
subst 13807 13799 13665 13927 13929
+ 1 13802
= 13803 13931
= 13801 1
* 51 13180
+ 1002 13934
* 51 3110
+ 3309 13936
= 13937 1
+ 5 13934
+ 17 13936
= 13940 25
spec 56 13180 1783
refl 13939
law 13943
subst 13941 13934 13180 13942 13944
+ 1 13936
= 13937 13946
refl 13935
law 13948
subst 13947 1002 5 3342 13949
subst 13938 13939 13241 13945 13950
* 51 25
+ 3309 55
= 13952 13953
spec 3042 5 3043
spec 13954 13180 13955
subst 13933 13935 13241 13951 13956
refl 13800
law 13958
subst 13932 13798 13241 13957 13959
subst 13804 13805 13666 13930 13960
* 13661 1
+ 55 13921
= 13962 13963
spec 3062 13657 3063
spec 13964 13241 13965
subst 13663 13800 13666 13961 13966
subst 13663 13666 13588 13797 13967
* 13658 445
* 13661 722
= 13970 13962
refl 13969
law 13972
subst 13971 445 13241 13566 13973
* 1 722
= 13176 13975
= 666 1
+ 13657 51
+ 13660 51
= 13979 1
+ 51 1173
+ 1 13981
+ 5 216
= 13983 2135
spec 34 1 1783
spec 33 51 13985
spec 13984 1173 13986
+ 1173 51
+ 1 13988
+ 3305 51
+ 5 13990
= 13991 8
+ 3305 1
+ 1 3305
= 13993 13994
spec 15 1173 1783
spec 13995 51 13996
refl 13989
law 13998
subst 13992 13988 13981 13997 13999
+ 13660 1
+ 5 13993
= 14001 14002
spec 22 1173 12534
spec 14003 51 14004
subst 13980 13989 13982 14000 14005
subst 13980 13982 13658 13987 14006
s 13657
= 1 13979
+ 13657 0
s 14010
+ 13660 0
s 14012
= 14013 193
add0 13657
law 14015
refl 14011
law 14017
subst 14014 14010 13657 14016 14018
addS 13657 0
law 14020
subst 13980 14011 14008 14019 14021
refl 13978
law 14023
subst 14009 13978 14008 14022 14024
= 666 193
= 568 1
* 2184 1
* 2106 5
= 14029 1
+ 55 238
+ 1002 731
= 14032 1
+ 1 238
+ 5 731
= 14035 8
refl 14034
law 14037
subst 14036 238 1173 5017 14038
+ 1 731
= 14032 14040
refl 14031
law 14042
subst 14041 55 1 3146 14043
subst 14033 14034 13657 14039 14044
spec 8086 1 8087
subst 14030 14031 13657 14045 14046
= 568 64
refl 288
law 14049
subst 14048 283 2184 8111 14050
subst 14027 14028 13657 14047 14051
refl 444
law 14053
subst 14026 288 13657 14052 14054
subst 13977 14008 13978 14025 14055
subst 13977 13978 13658 14007 14056
refl 446
law 14058
subst 13976 444 13658 14057 14059
subst 13656 13969 13659 13974 14060
subst 13656 13659 13588 13968 14061
refl 447
law 14063
subst 13655 446 13588 14062 14064
subst 13178 13589 13189 13654 14065
subst 13178 13189 451 13584 14066
gen 14067
gen 14068
gen 14069
gen 14070
mp 456 13175 14071
intro 14072
imp 423 11963
all 14074
imp 14075 89
all 14076
imp 14077 89
imp 204 14078
all 14079
spec 14079 1 1783
spec 92 1 1783
mp 92 14081 14082
intro 14083
imp 287 11963
all 14085
imp 14086 89
all 14087
imp 14088 89
imp 379 14089
imp 14079 14090
all 14091
= 7 0
imp 14093 89
all 14094
imp 14095 89
imp 14096 434
all 14097
imp 14098 89
all 14099
imp 14100 89
imp 97 14101
ind 14079
s 9967
* 14104 1
* 303 0
s 14106
= 14105 14107
imp 14108 89
all 14109
imp 14110 89
imp 14096 14111
all 14112
spec 14099 0 1783
spec 181 1 1783
imp 97 186
imp 1020 14116
imp 108 3291
imp 1685 14118
all 14119
spec 125 193 1783
spec 14120 0 14121
spec 14117 1 14122
mp 14096 14123 1783
mp 97 14124 2579
mp 180 14115 14125
intro 14126
dne 14127
intro 14128
gen 14129
mp 14113 14114 14130
intro 14131
intro 14132
mp 14102 14103 14133
spec 11187 5 11188
mp 102 14135 11190
mp 379 14136 1783
mp 204 1783 14137
= 7 561
imp 14139 89
all 14140
imp 14141 89
* 10772 17
s 14143
= 11973 14144
imp 14145 89
all 14146
imp 14147 89
imp 14142 14148
all 14149
imp 14150 89
all 14151
imp 14152 89
* 384 5
= 14154 12173
imp 14155 89
all 14156
imp 14157 89
imp 14158 89
all 14159
= 113 112
imp 14161 89
all 14162
imp 14163 89
* 514 5
= 14165 12184
imp 14166 89
all 14167
imp 14168 89
imp 14169 89
all 14170
imp 14171 89
imp 2457 14172
imp 12120 14173
imp 10770 14174
imp 1479 14175
imp 9958 10816
imp 229 14177
all 14178
* 685 5
s 12209
= 14180 14181
imp 14182 89
all 14183
imp 14184 89
imp 14185 89
all 14186
imp 14187 89
imp 379 14188
imp 10893 14189
imp 14179 14190
imp 1840 14191
all 14192
= 59 690
imp 14194 89
all 14195
imp 14196 89
imp 363 14197
imp 229 14198
all 14199
* 1246 5
* 6881 1
s 14202
= 14201 14203
imp 14204 89
all 14205
imp 14206 89
imp 14207 89
all 14208
imp 14209 89
imp 379 14210
imp 375 14211
imp 14200 14212
imp 1880 14213
all 14214
all 14215
spec 400 112 1783
spec 14216 17 14217
spec 14193 17 14218
spec 14176 5 14219
mp 359 14220 1783
mp 371 14221 1783
spec 92 17 1783
mp 14164 14222 14223
mp 756 14224 1783
= 7 563
imp 14226 89
all 14227
imp 14228 89
* 953 17
s 14230
= 12340 14231
imp 14232 89
all 14233
imp 14234 89
imp 14229 14235
all 14236
imp 14237 89
all 14238
imp 14239 89
= 7 936
imp 14241 89
all 14242
imp 14243 89
* 11021 1
* 8186 17
s 14246
= 14245 14247
imp 14248 89
all 14249
imp 14250 89
imp 14244 14251
all 14252
imp 14253 89
all 14254
imp 14255 89
* 127 14231
+ 14257 17
* 953 14258
s 14259
= 12340 14260
imp 14261 89
all 14262
imp 14263 89
imp 14229 14264
all 14265
* 17 12173
+ 14267 1
spec 14254 14268 1783
* 1246 1
= 14270 5
imp 14271 89
all 14272
imp 14273 89
s 12417
* 12022 14275
* 112 14275
+ 14277 5
* 10772 14278
s 14279
= 1 14260
* 953 1
s 14282
* 127 14283
+ 14284 1
* 953 14285
s 14286
* 12314 14283
= 14287 14288
* 8186 1
s 14290
* 5 14291
+ 14292 1
* 8186 14293
s 14294
* 8186 5
s 14296
* 14297 14291
= 14295 14298
all 14299
spec 411 10772 1783
spec 14300 112 14301
spec 14289 5 14302
refl 14280
law 14304
subst 14281 14280 14276 14303 14305
imp 2452 89
* 12314 14231
= 12340 14308
imp 14309 89
all 14310
imp 14311 89
* 8186 364
s 14313
= 14270 14314
imp 14315 89
all 14316
imp 14317 89
* 14314 5
= 14270 14319
imp 14320 89
all 14321
imp 14322 89
imp 14318 14323
= 12266 17
imp 14325 89
all 14326
imp 14327 89
= 12266 69
imp 14329 89
all 14330
imp 14331 89
imp 14328 14332
all 14333
* 193 512
s 14335
spec 249 14336 1783
spec 14334 12022 14337
spec 14324 14275 14338
= 14245 14314
imp 14340 89
all 14341
imp 14342 89
imp 9683 14343
spec 14344 1 1783
spec 209 127 11913
spec 252 1 1783
spec 251 127 14347
mp 14229 14348 1783
mp 10219 14346 14349
mp 14307 14350 1783
mp 730 14345 14351
mp 12344 14339 14352
mp 14312 1783 14353
intro 14354
* 8186 112
s 14356
* 14314 14357
= 14245 14358
imp 14359 89
all 14360
imp 14361 89
subst 4060 1 127 1783 4062
* 936 690
s 14364
* 14365 1
= 14366 5
imp 14367 89
all 14368
imp 14369 89
* 14275 12022
= 1 14308
* 12314 1
* 1 12314
= 14373 14374
spec 66 12022 1783
spec 14375 14275 14376
refl 14276
law 14378
subst 14372 14276 14371 14377 14379
* 6851 1
= 14381 14231
imp 14382 89
all 14383
imp 14384 89
= 14366 14357
imp 14386 89
all 14387
imp 14388 89
* 14357 5
= 14366 14390
imp 14391 89
all 14392
imp 14393 89
imp 14389 14394
* 3451 789
s 14396
* 14397 1
= 14398 17
imp 14399 89
all 14400
imp 14401 89
= 14398 69
imp 14403 89
all 14404
imp 14405 89
imp 14402 14406
all 14407
spec 249 6822 1783
spec 14408 14275 14409
spec 14395 12022 14410
* 6822 17
= 14412 14275
spec 14383 17 1783
mp 14413 14414 1783
intro 14415
mp 14385 14411 14416
subst 14370 14371 14276 14380 14417
subst 14362 127 1 14363 14418
mp 14312 1783 14419
intro 14420
mp 14307 14355 14421
intro 14422
dne 14423
subst 14274 14276 14280 14306 14424
intro 14425
gen 14426
mp 14266 14269 14427
intro 14428
mp 14256 1783 14429
intro 14430
gen 14431
mp 14157 1783 14432
intro 14433
dne 14434
mp 14240 1783 14435
intro 14436
gen 14437
mp 14160 14225 14438
intro 14439
dne 14440
mp 14153 1783 14441
intro 14442
gen 14443
mp 14077 14138 14444
intro 14445
dne 14446
intro 14447
intro 14448
gen 14449
mp 14092 14134 14450
mp 14080 14084 14451
intro 14452
intro 14453
gen 14454
gen 14455
mp 443 14073 14456
intro 14457
* 17 7886
+ 14459 5
* 112 14460
s 14461
= 14462 1
* 5 856
* 1 14464
+ 5776 13201
+ 14465 14466
+ 51 14467
s 348
* 14469 7886
= 1 14470
= 14470 1
+ 51 13201
+ 51 5776
* 14473 14474
+ 51 13180
* 14476 7920
= 14477 1
+ 14465 13201
+ 14474 14479
* 5 13182
+ 14481 13180
+ 7920 14482
= 14483 1
+ 5776 14479
+ 51 14485
+ 7043 14482
+ 51 14487
= 14488 216
+ 14481 1
+ 7043 14490
+ 7043 1
+ 14481 14492
= 14491 14493
+ 5944 8
+ 5 7924
= 14495 14496
all 14497
spec 34 5776 1783
spec 14498 14465 14499
spec 14494 13201 14500
refl 14486
law 14502
subst 14489 14485 14467 14501 14503
+ 7920 1
+ 51 14492
= 14505 14506
spec 2137 5776 2138
spec 14507 14479 14508
subst 14484 14486 14468 14504 14509
* 51 14474
* 13201 14474
+ 14511 14512
* 51 7920
* 13180 7920
+ 14514 14515
= 14516 1
+ 14474 14512
+ 7920 14515
= 14519 14505
= 14515 1
+ 13201 14465
+ 13180 1
+ 1 13180
= 14523 14524
spec 15 13201 1783
spec 14525 14465 14526
* 13201 5776
+ 13483 14528
* 13180 51
* 13180 7043
+ 14530 14531
= 14532 1
+ 13201 14528
+ 13180 14531
= 14535 14523
= 14531 1
* 1 856
* 5 14538
* 5 1592
* 17 14540
= 14541 1
* 64 856
spec 13492 856 13493
* 59 856
* 69 1592
* 1 1592
= 14546 14547
= 70 5776
spec 66 5 1783
spec 14549 1 14550
refl 14545
law 14552
subst 14548 59 64 14551 14553
= 1 14546
* 148 1
* 112 59
= 14556 14557
all 14558
spec 86 5 1783
spec 14559 1 14560
spec 84 856 14561
subst 14555 14545 14539 14562 14553
subst 14542 14545 14543 14554 14563
subst 14542 14543 14465 14544 14564
* 17 5776
* 5 14566
* 112 7043
* 17 14568
= 14569 70
= 14568 1
* 5776 17
* 7043 1
* 5 238
= 14573 14574
spec 85 17 5010
spec 14575 17 14576
* 70 17
* 148 112
= 14579 1173
= 238 1173
spec 66 17 1783
spec 14581 1 14582
refl 14578
law 14584
subst 14580 70 5776 14583 14585
= 1 14579
spec 13422 1 13423
spec 14558 17 14588
subst 14587 14578 14566 14589 14585
subst 14571 14578 14572 14586 14590
subst 14571 14572 14538 14577 14591
refl 14567
law 14593
subst 14570 14566 14538 14592 14594
* 17 238
= 13510 14596
spec 14559 17 14560
spec 14597 5776 14598
subst 14537 14567 14539 14595 14599
subst 14537 14539 14465 14565 14600
refl 14534
law 14602
subst 14536 14528 14465 14601 14603
+ 1 14531
= 14532 14605
spec 53 13201 1783
refl 14529
law 14608
subst 14606 13483 13201 14607 14609
subst 14533 14534 14522 14604 14610
* 13180 216
+ 14530 13510
= 14612 14613
* 3110 8
* 3110 5
+ 14616 13419
= 14615 14617
all 14618
spec 74 13201 1783
spec 14619 51 14620
spec 14614 5776 14621
subst 14521 14529 14522 14611 14622
subst 14521 14522 14479 14527 14623
refl 14518
law 14625
subst 14520 14512 14479 14624 14626
+ 1 14515
= 14516 14628
= 14514 1
* 51 5776
+ 3021 14631
* 51 7043
+ 3021 14633
= 14634 1
+ 51 14631
+ 51 14633
= 14637 216
spec 56 5776 1783
refl 14636
law 14640
subst 14638 14631 5776 14639 14641
+ 1 14633
= 14634 14643
refl 14632
law 14645
subst 14644 3021 51 3026 14646
subst 14635 14636 14474 14642 14647
spec 3038 5776 3044
subst 14630 14632 14474 14648 14649
refl 14513
law 14651
subst 14629 14511 14474 14650 14652
subst 14517 14518 14480 14627 14653
* 14476 1
+ 55 13510
= 14655 14656
spec 3062 13201 3063
spec 14657 14474 14658
subst 14478 14513 14480 14654 14659
subst 14478 14480 14468 14510 14660
* 14473 402
* 14476 7886
= 14663 14655
= 7886 1
+ 5776 51
+ 1 7043
= 14492 14667
spec 15 5776 1783
spec 14668 51 14669
s 5776
= 1 7923
= 7923 1
+ 5776 0
s 14674
= 7940 193
add0 5776
law 14677
refl 14675
law 14679
subst 14676 14674 5776 14678 14680
addS 5776 0
law 14682
subst 14673 14675 14671 14681 14683
refl 14666
law 14685
subst 14672 14666 14671 14684 14686
= 7886 193
refl 402
law 14689
subst 14688 70 5776 14583 14690
subst 14665 14671 14666 14687 14691
subst 14665 14666 14474 14670 14692
refl 14662
law 14694
subst 14664 402 14474 14693 14695
* 1 7886
= 14470 14697
= 14469 1
+ 13201 51
spec 14525 51 14526
s 13201
+ 13180 51
= 1 14703
= 14703 1
+ 13201 0
s 14706
+ 13180 0
s 14708
= 14709 193
add0 13201
law 14711
refl 14707
law 14713
subst 14710 14706 13201 14712 14714
addS 13201 0
law 14716
subst 14705 14707 14702 14715 14717
refl 14700
law 14719
subst 14704 14700 14702 14718 14720
= 14469 193
spec 14581 5 14582
refl 407
law 14724
subst 14722 69 13201 14723 14725
subst 14699 14702 14700 14721 14726
subst 14699 14700 14473 14701 14727
refl 408
law 14729
subst 14698 407 14473 14728 14730
subst 14472 14662 14475 14696 14731
subst 14472 14475 14468 14661 14732
subst 14471 408 14468 14733 14730
+ 14467 51
+ 7043 13180
+ 14481 14736
+ 14737 51
= 14738 1
+ 51 14466
+ 14465 14740
+ 14481 216
+ 51 14490
= 14742 14743
* 17 13204
+ 14745 8
+ 14745 1
+ 5 14747
= 14746 14748
all 14749
spec 34 14465 1783
spec 14750 51 14751
spec 14744 14466 14752
+ 14466 51
+ 14465 14754
+ 14736 51
+ 14481 14756
= 14757 14490
= 14756 1
+ 5776 14473
+ 7043 216
= 14761 14506
spec 14498 51 14499
spec 14762 13201 14763
+ 5776 14700
+ 7043 14703
= 14766 14492
refl 14765
law 14768
subst 14767 14700 14473 14701 14769
+ 14736 1
+ 7043 14523
= 14771 14772
+ 5944 5
+ 14774 1
= 14775 14495
all 14776
spec 23 5776 1783
spec 14777 13201 14778
spec 14773 51 14779
subst 14759 14765 14760 14770 14780
subst 14759 14760 14740 14764 14781
refl 14755
law 14783
subst 14758 14754 14740 14782 14784
+ 14737 1
+ 14481 14771
= 14786 14787
+ 14745 5
+ 14789 1
= 14790 14746
all 14791
spec 23 14465 1783
spec 14792 14466 14793
spec 14788 51 14794
subst 14739 14755 14741 14785 14795
subst 14739 14741 14468 14753 14796
s 14467
= 1 14738
+ 14467 0
s 14800
+ 14737 0
s 14802
= 14803 193
add0 14467
law 14805
refl 14801
law 14807
subst 14804 14800 14467 14806 14808
addS 14467 0
law 14810
subst 14739 14801 14798 14809 14811
refl 14735
law 14813
subst 14799 14735 14798 14812 14814
= 14462 193
= 14461 1
* 1 13201
+ 14818 5
+ 1 14819
* 17 14820
* 5 13180
+ 14822 17
+ 5 14823
* 112 14824
= 14825 1
* 17 14819
+ 70 14827
* 112 14823
+ 148 14829
= 14830 1
+ 5776 14827
+ 7043 14829
= 14833 14492
= 14829 1
* 17 14818
+ 14836 69
* 112 14822
+ 14838 348
= 14839 1
+ 14465 69
+ 14481 348
= 14842 14490
refl 14841
law 14844
subst 14843 69 13201 14723 14845
+ 1 348
= 14839 14847
= 14838 1
* 17 13201
* 1 14850
* 5 13855
= 14852 59
= 13855 1
* 13201 17
spec 14597 17 14598
* 69 17
= 13861 1173
refl 14857
law 14859
subst 14858 69 13201 14723 14860
= 1 13861
* 348 1
* 112 70
= 14863 14864
spec 13422 5 13423
spec 14865 17 14866
subst 14862 14857 14850 14867 14860
subst 14854 14857 14855 14861 14868
subst 14854 14855 14464 14856 14869
refl 14851
law 14871
subst 14853 14850 14464 14870 14872
* 5776 13201
spec 14575 13201 14576
* 70 13201
* 148 13180
= 14877 13181
refl 14876
law 14879
subst 14878 70 5776 14583 14880
= 1 14877
spec 14558 13201 14588
subst 14882 14876 14836 14883 14880
subst 14849 14876 14874 14881 14884
subst 14849 14874 14851 14875 14885
subst 14849 14851 14465 14873 14886
refl 14837
law 14888
subst 14848 14836 14465 14887 14889
subst 14840 14841 14479 14846 14890
+ 14822 1
* 112 14892
+ 14838 238
= 14893 14894
spec 13392 14818 13393
spec 14895 5 14896
subst 14835 14837 14479 14891 14897
refl 14832
law 14899
subst 14834 14827 14479 14898 14900
+ 1 14829
= 14830 14902
refl 14828
law 14904
subst 14903 70 5776 14583 14905
subst 14831 14832 14485 14901 14906
spec 13392 1 13393
spec 12601 14819 14908
subst 14826 14828 14485 14907 14909
subst 14826 14485 14467 14501 14910
= 14461 238
= 14460 1
+ 14819 1
+ 14823 5
= 14915 1
+ 14818 13
+ 14822 8
+ 5 14892
= 14918 14919
* 17 3110
+ 14921 8
+ 14921 1
+ 5 14923
= 14922 14924
all 14925
spec 34 14818 1783
spec 14926 1 14927
spec 14920 5 14928
+ 14818 8
+ 14822 18
= 14931 14892
refl 14930
law 14933
subst 14932 8 13 2656 14934
+ 14823 1
+ 14822 25
= 14936 14937
+ 14921 5
+ 14939 1
= 14940 14922
all 14941
spec 23 14818 1783
spec 14942 5 14943
spec 14938 1 14944
subst 14916 14930 14917 14935 14945
subst 14916 14917 14820 14929 14946
= 14460 13
= 14459 1
* 5 14474
* 17 7920
= 14951 1
+ 5 14818
spec 2654 14818 2655
* 5 5776
+ 12585 14955
* 17 7043
+ 12588 14957
= 14958 1
+ 5 14955
+ 17 14957
= 14961 25
= 14957 1
* 64 17
spec 13492 17 13493
* 59 17
* 69 112
= 14967 1173
refl 14966
law 14969
subst 14968 59 64 14551 14970
= 1 14967
spec 84 17 14561
subst 14972 14966 14955 14973 14970
subst 14963 14966 14964 14971 14974
subst 14963 14964 14818 14965 14975
refl 14960
law 14977
subst 14962 14955 14818 14976 14978
+ 1 14957
= 14958 14980
refl 14956
law 14982
subst 14981 12585 5 4769 14983
subst 14959 14960 14953 14979 14984
spec 12617 5776 12618
subst 14952 14956 14953 14985 14986
subst 14952 14953 14819 14954 14987
= 14459 70
refl 403
law 14990
subst 14989 402 14474 14693 14991
subst 14949 14950 14819 14988 14992
refl 404
law 14994
subst 14948 403 14819 14993 14995
subst 14913 14914 14820 14947 14996
refl 405
law 14998
subst 14912 404 14820 14997 14999
subst 14817 14821 14467 14911 15000
refl 406
law 15002
subst 14816 405 14467 15001 15003
subst 14463 14798 14735 14815 15004
subst 14463 14735 14468 14797 15005
subst 14463 14468 408 14734 15006
gen 15007
gen 15008
gen 15009
mp 412 14458 15010
intro 15011
* 6201 5
* 6822 1
s 15014
= 15013 15015
imp 15016 89
all 15017
imp 15018 89
imp 15019 89
all 15020
imp 15021 89
= 58 364
imp 15023 89
all 15024
spec 10769 193 1783
spec 220 1 1783
mp 220 15026 15027
= 113 127
imp 15029 89
all 15030
imp 15031 89
imp 635 186
imp 2438 15033
spec 14120 17 14121
spec 15034 112 15035
subst 2624 7 17 1783 2700
mp 2621 2622 15037
intro 15038
mp 423 15036 15039
mp 15032 15040 1783
mp 2457 15028 15041
* 10915 5
s 14381
= 15043 15044
imp 15045 89
all 15046
imp 15047 89
imp 15048 89
all 15049
imp 15050 89
* 6201 1
* 6200 6200
* 6200 15053
s 15054
= 15052 15055
imp 15056 89
all 15057
= 216 6200
imp 15059 89
all 15060
imp 15061 89
spec 346 380 1783
= 216 568
imp 15064 89
all 15065
imp 15066 89
imp 229 15067
imp 9908 15068
spec 236 168 1783
spec 15069 364 15070
mp 9904 15071 12151
mp 1840 15072 1783
mp 15062 15063 15073
* 563 690
s 15075
* 15076 5
s 14366
= 15077 15078
imp 15079 89
all 15080
imp 15081 89
imp 15082 89
all 15083
imp 15084 89
* 561 10914
* 7849 15086
+ 15087 5
* 10915 15088
= 15089 15044
imp 15090 89
all 15091
imp 15092 89
* 283 6200
* 4295 15094
+ 15095 1
spec 15083 15096 1783
* 6201 15096
* 6822 15095
s 15099
= 15098 15100
spec 15091 15095 1783
= 15089 1
* 6201 15095
+ 15104 15052
* 10915 15087
+ 15106 15043
= 15107 1
+ 15104 15055
* 10914 10914
* 10914 15110
s 15111
+ 15106 15112
= 15113 1
* 513 15095
s 15115
+ 15104 15116
* 6735 15087
s 15118
+ 15106 15119
= 15120 1
+ 6201 513
* 15122 15095
s 15123
+ 10915 6735
* 15125 15087
s 15126
* 1 15087
s 15128
= 15127 15129
= 1 6851
= 6851 1
+ 283 168
* 15133 512
s 15134
+ 561 283
* 15136 519
s 15137
= 15138 1
+ 6200 513
s 15140
= 1 15125
+ 10915 1
+ 10914 1
s 15144
= 15143 15145
spec 11 6200 1783
spec 15146 513 15147
refl 15122
law 15149
subst 15142 15122 15141 15148 15150
= 15138 193
* 15136 1
+ 571 288
= 15153 15154
+ 563 5
* 15156 1
+ 11405 59
= 15157 15158
all 15159
spec 80 283 1783
spec 15160 168 15161
spec 15155 512 15162
refl 15135
law 15164
subst 15152 15134 15140 15163 15165
subst 15139 15141 15122 15151 15166
s 4901
= 6851 15168
+ 283 17
s 15170
= 1 15136
addS 283 17
law 15173
refl 15133
law 15175
subst 15172 15133 15171 15174 15176
= 563 193
+ 561 112
= 1 15179
refl 15170
law 15181
subst 15180 15170 127 1783 15182
refl 561
law 15184
subst 15178 127 15170 15183 15185
subst 12750 15171 15133 15177 15186
refl 6822
law 15188
subst 15169 561 15133 15187 15189
subst 15132 15135 15122 15167 15190
subst 15131 6822 15122 15191 15189
refl 15124
law 15193
subst 15130 15122 6822 15192 15194
+ 15104 15115
s 15196
+ 15106 15118
s 15198
= 15199 193
= 1 15126
* 15125 1
* 10915 1
* 6735 1
+ 15203 15204
= 15202 15205
+ 15076 5
* 15207 1
* 15076 1
+ 15209 59
= 15208 15210
all 15211
spec 80 6201 1783
spec 15212 513 15213
spec 15206 15095 15214
refl 15123
law 15216
subst 15201 15123 15196 15215 15217
refl 15197
law 15219
subst 15200 15196 15123 15218 15220
addS 15104 15115
law 15222
subst 15121 15197 15124 15221 15223
subst 15121 15124 15100 15195 15224
+ 15106 193
= 15113 15226
= 1 15118
= 15118 1
* 168 4295
* 512 15094
* 15230 15231
* 519 15086
* 1 15233
= 15234 15111
* 283 7849
= 1 15236
= 15236 1
* 283 9979
* 283 17
* 561 15240
= 15241 571
refl 15239
law 15243
subst 15242 9979 512 1783 15244
+ 14822 7043
+ 13201 15246
+ 5 15247
= 1 15241
= 15241 1
+ 5 13201
* 2184 15251
* 2106 13184
= 15253 1
+ 15251 15246
+ 13184 1
+ 17 14523
= 15256 15257
spec 12498 13201 12499
spec 15258 15246 15259
* 51 15251
* 112 15251
+ 15261 15262
* 51 13184
* 127 13184
+ 15264 15265
= 15266 1
+ 15251 15262
+ 13184 15265
= 15269 15256
= 15265 1
+ 7043 14822
spec 7926 14822 7927
* 112 13201
+ 148 15274
* 127 13180
+ 146 15276
= 15277 1
+ 7043 15274
+ 5944 15276
= 15280 7924
= 15276 1
* 5 348
* 17 721
= 15284 70
refl 15283
law 15286
subst 15285 348 13180 13562 15287
* 7043 17
* 5944 1
* 17 2439
= 15290 15291
spec 14559 112 14560
spec 15292 17 15293
* 148 17
* 146 112
= 15296 1173
refl 15295
law 15298
subst 15297 148 7043 7930 15299
= 1 15296
* 146 1
* 127 70
= 15302 15303
spec 5029 5 5030
spec 15304 17 15305
subst 15301 15295 15274 15306 15299
subst 15282 15295 15289 15300 15307
subst 15282 15289 15283 15294 15308
subst 15282 15283 14822 15288 15309
refl 15279
law 15311
subst 15281 15274 14822 15310 15312
+ 1 15276
= 15277 15314
refl 15275
law 15316
subst 15315 148 7043 7930 15317
subst 15278 15279 15272 15313 15318
* 127 25
+ 146 2439
= 15320 15321
* 364 8
+ 5025 1724
= 15323 15324
all 15325
spec 74 112 1783
spec 15326 5 15327
spec 15322 13201 15328
subst 15271 15275 15272 15319 15329
subst 15271 15272 15246 15273 15330
refl 15268
law 15332
subst 15270 15262 15246 15331 15333
+ 1 15265
= 15266 15335
= 15264 1
* 51 13201
+ 1002 15338
+ 3309 13934
= 15340 1
+ 5 15338
+ 17 13934
= 15343 25
spec 56 13201 1783
refl 15342
law 15346
subst 15344 15338 13201 15345 15347
+ 1 13934
= 15340 15349
refl 15339
law 15351
subst 15350 1002 5 3342 15352
subst 15341 15342 15251 15348 15353
spec 13954 13201 13955
subst 15337 15339 15251 15354 15355
refl 15263
law 15357
subst 15336 15261 15251 15356 15358
subst 15267 15268 15255 15334 15359
spec 8086 15251 8087
subst 15254 15263 15255 15360 15361
subst 15254 15255 15248 15260 15362
* 2184 9979
* 2106 15240
= 15365 8084
= 15240 1
* 2649 5
* 2184 17
= 15369 1
+ 1002 69
+ 3309 348
= 15372 1
+ 5 69
+ 17 348
= 15375 25
refl 15374
law 15377
subst 15376 69 13201 14723 15378
= 15372 14847
refl 15371
law 15381
subst 15380 1002 5 3342 15382
subst 15373 15374 15251 15379 15383
= 14028 14031
spec 3062 17 3063
spec 15385 5 15386
subst 15370 15371 15251 15384 15387
= 15240 5776
refl 9979
law 15390
subst 15389 168 2649 5119 15391
subst 15367 15368 15251 15388 15392
refl 15364
law 15394
subst 15366 9979 15251 15393 15395
* 1 15240
= 15241 15397
subst 15398 283 2184 8111 15244
subst 15250 15364 15252 15396 15399
subst 15250 15252 15248 15363 15400
subst 15249 15239 15248 15401 15244
* 2649 8063
+ 17 5944
* 2184 15404
= 15405 1
+ 13201 14822
+ 8063 15407
+ 13180 14921
+ 15404 15409
= 15410 1
+ 7043 15407
+ 5 15412
+ 5944 15409
+ 17 15414
= 15415 25
= 15414 1
+ 13201 15272
+ 5944 14921
+ 13180 15419
= 15420 14523
refl 15418
law 15422
subst 15421 15272 15246 15273 15423
+ 5944 14523
+ 13180 7924
= 15425 15426
+ 1281 8
+ 1281 1
+ 5 15429
= 15428 15430
all 15431
spec 34 7043 1783
spec 15432 13201 15433
spec 15427 14822 15434
subst 15417 15418 15247 15424 15435
refl 15413
law 15437
subst 15416 15412 15247 15436 15438
+ 15404 1
+ 17 7924
= 15440 15441
spec 12498 7043 12499
spec 15442 15407 15443
subst 15411 15413 15248 15439 15444
* 51 8063
* 17 8063
+ 15446 15447
* 51 15404
* 112 15404
+ 15449 15450
= 15451 1
+ 8063 15447
+ 15404 15450
= 15454 15440
= 15450 1
+ 69 14957
* 112 5944
+ 348 15458
= 15459 1
+ 13201 14957
+ 13180 15458
= 15462 14523
= 15458 1
* 13201 112
spec 14597 112 14598
* 348 127
= 15467 5014
refl 14967
law 15469
subst 15468 69 13201 14723 15470
= 1 15467
spec 14865 112 14866
subst 15472 14967 14957 15473 15470
subst 15464 14967 15465 15471 15474
subst 15464 15465 14822 15466 15475
refl 15461
law 15477
subst 15463 14957 14822 15476 15478
+ 1 15458
= 15459 15480
refl 15457
law 15482
subst 15481 69 13201 14723 15483
subst 15460 15461 15407 15479 15484
* 112 25
+ 348 238
= 15486 15487
spec 13392 5 13393
spec 15488 7043 15489
subst 15456 15457 15407 15485 15490
refl 15453
law 15492
subst 15455 15447 15407 15491 15493
+ 1 15450
= 15451 15495
= 15449 1
+ 1002 14633
* 51 5944
+ 3309 15499
= 15500 1
+ 5 14633
+ 17 15499
= 15503 25
spec 56 7043 1783
refl 15502
law 15506
subst 15504 14633 7043 15505 15507
+ 1 15499
= 15500 15509
refl 15498
law 15511
subst 15510 1002 5 3342 15512
subst 15501 15502 8063 15508 15513
spec 13954 7043 13955
subst 15497 15498 8063 15514 15515
refl 15448
law 15517
subst 15496 15446 8063 15516 15518
subst 15452 15453 15408 15494 15519
spec 15385 8063 15386
subst 15406 15448 15408 15520 15521
subst 15406 15408 15248 15445 15522
* 2649 4295
* 2184 7849
= 15525 14028
refl 15524
law 15527
subst 15526 4295 8063 8115 15528
* 1 7849
= 15236 15530
refl 15230
law 15532
subst 15531 168 2649 5119 15533
subst 15238 15524 15403 15529 15534
subst 15238 15403 15248 15523 15535
subst 15238 15248 15239 15402 15536
subst 15238 15239 6200 15245 15537
subst 15237 15230 6200 15538 15533
* 10914 1
= 15540 15111
= 1 15233
= 15233 1
* 512 283
* 15544 6200
* 519 561
* 15546 10914
* 1 10914
= 15547 15548
= 1885 4901
spec 66 512 1783
spec 15550 283 15551
refl 15545
law 15553
subst 15549 15544 6200 15552 15554
= 1 15547
* 15546 1
* 519 571
= 15557 15558
* 9739 1
* 690 59
= 15560 15561
all 15562
spec 86 512 1783
spec 15563 283 15564
spec 15559 6200 15565
subst 15556 15545 15231 15566 15554
subst 15543 15545 15053 15555 15567
refl 15231
law 15569
subst 15542 15231 15053 15568 15570
refl 15054
law 15572
subst 15541 15053 15231 15571 15573
subst 15235 6200 15230 15539 15574
* 7849 1
* 6735 15576
* 15236 1885
= 15577 15578
* 6781 59
* 568 854
= 15580 15581
all 15582
* 7319 59
* 1146 70
= 15584 15585
all 15586
all 15587
spec 354 168 1783
spec 15588 512 15589
spec 15583 4295 15590
spec 15579 15094 15591
subst 15229 15232 15054 15575 15592
refl 15115
law 15594
subst 15228 15115 15054 15593 15595
refl 15109
law 15597
subst 15227 15054 15115 15596 15598
subst 15114 15117 15100 15225 15599
+ 15106 1
= 15107 15601
refl 15105
law 15603
subst 15602 15052 15055 1783 15604
subst 15108 15109 15100 15600 15605
+ 15087 1
* 10915 15607
+ 15106 15203
= 15608 15609
* 15076 8
+ 15077 15209
= 15611 15612
all 15613
spec 74 6201 1783
spec 15614 15095 15615
spec 15610 1 15616
subst 15103 15105 15100 15606 15617
mp 15101 15102 15618
intro 15619
mp 15093 15097 15620
intro 15621
mp 15085 1783 15622
intro 15623
gen 15624
mp 15058 15074 15625
intro 15626
dne 15627
mp 15051 1783 15628
intro 15629
gen 15630
mp 15025 15042 15631
intro 15632
dne 15633
mp 15022 1783 15634
intro 15635
gen 15636
mp 378 1783 15637
intro 15638
dne 15639
intro 15640
intro 15641
intro 15642
intro 15643
gen 15644
gen 15645
gen 15646
gen 15647
mp 401 15012 15648
intro 15649
* 721 69
= 15651 1
* 112 83
* 112 69
* 127 15654
= 15655 1
* 112 13491
* 146 148
= 1 15658
spec 15304 70 15305
refl 350
law 15661
subst 15659 350 15657 15660 15662
= 15655 2439
= 15654 1
* 17 148
= 1 15666
= 15666 1
= 15666 70
refl 13491
law 15670
subst 15669 70 5776 14583 15671
subst 15668 14955 14818 14976 15672
subst 15667 13491 14818 15673 15671
* 17 64
= 15274 1
* 1 69
= 15283 59
refl 15677
law 15679
subst 15678 69 13201 14723 15680
* 5776 5
spec 14575 5 14576
* 70 5
= 15295 5776
refl 15684
law 15686
subst 15685 70 5776 14583 15687
= 1 15295
spec 14558 5 14588
subst 15689 15684 15675 15690 15687
subst 15676 15684 15682 15688 15691
subst 15676 15682 15677 15683 15692
subst 15676 15677 14818 15681 15693
= 15654 238
refl 83
law 15696
subst 15695 59 64 14551 15697
subst 15665 15675 14818 15694 15698
subst 15665 14818 13491 15674 15699
refl 15653
law 15701
subst 15664 83 13491 15700 15702
subst 15656 15657 350 15663 15703
spec 13870 59 13871
subst 15652 15653 350 15704 15705
gen 15706
gen 15707
gen 15708
gen 15709
mp 355 15650 15710
intro 15711
spec 337 1 1783
mp 229 15713 1783
* 17 856
s 15715
= 9982 15716
imp 15717 89
all 15718
imp 15719 89
s 59
* 6 15721
= 15722 341
spec 15718 15721 1783
s 64
* 193 15725
* 1 9276
s 15727
= 15726 15728
subst 1637 5 193 1783 4998
* 6 5
s 15731
* 6411 15732
= 15733 1
+ 9276 15727
+ 9276 15735
+ 9276 15736
+ 1 15737
+ 1 15738
+ 1 15739
+ 51 15740
+ 51 15741
* 193 193
* 193 15743
s 15744
* 6 6
* 6 15746
s 15747
= 1 15748
= 15748 1
+ 15741 51
+ 339 340
+ 339 15752
+ 339 15753
+ 5 15754
+ 5 15755
+ 5 15756
+ 51 15757
+ 15758 51
= 15759 1
+ 15740 51
+ 51 15761
+ 15757 51
+ 51 15763
= 15764 216
= 15763 1
+ 51 15739
+ 1 15767
spec 13984 15739 13986
+ 15739 51
+ 1 15770
+ 15756 51
+ 5 15772
= 15773 8
= 15772 1
+ 51 15738
+ 1 15776
spec 13984 15738 13986
+ 15738 51
+ 1 15779
+ 15755 51
+ 5 15781
= 15782 8
= 15781 1
+ 51 15737
+ 1 15785
spec 13984 15737 13986
+ 15737 51
+ 1 15788
+ 15754 51
+ 5 15790
= 15791 8
= 15790 1
+ 51 15736
+ 9276 15794
+ 339 216
+ 339 1
+ 51 15797
= 15796 15798
+ 856 8
+ 856 1
+ 5 15801
= 15800 15802
all 15803
spec 34 9276 1783
spec 15804 51 15805
spec 15799 15736 15806
+ 15736 51
+ 9276 15808
+ 15753 51
+ 339 15810
= 15811 15797
= 15810 1
+ 51 15735
+ 9276 15814
spec 15799 15735 15806
+ 15735 51
+ 9276 15817
+ 15752 51
+ 339 15819
= 15820 15797
= 15819 1
+ 51 15727
+ 9276 15823
spec 15799 15727 15806
+ 15727 51
+ 9276 15826
+ 340 51
+ 339 15828
= 15829 15797
+ 340 1
+ 1 340
= 15831 15832
spec 15 15727 1783
spec 15833 51 15834
refl 15827
law 15836
subst 15830 15826 15823 15835 15837
+ 15752 1
+ 339 15831
= 15839 15840
+ 856 5
+ 15842 1
= 15843 15800
all 15844
spec 23 9276 1783
spec 15845 15727 15846
spec 15841 51 15847
subst 15822 15827 15824 15838 15848
subst 15822 15824 15814 15825 15849
refl 15818
law 15851
subst 15821 15817 15814 15850 15852
+ 15753 1
+ 339 15839
= 15854 15855
spec 15845 15735 15846
spec 15856 51 15857
subst 15813 15818 15815 15853 15858
subst 15813 15815 15794 15816 15859
refl 15809
law 15861
subst 15812 15808 15794 15860 15862
+ 15754 1
+ 339 15854
= 15864 15865
spec 15845 15736 15846
spec 15866 51 15867
subst 15793 15809 15795 15863 15868
subst 15793 15795 15785 15807 15869
refl 15789
law 15871
subst 15792 15788 15785 15870 15872
+ 15755 1
+ 5 15864
= 15874 15875
spec 22 15737 12534
spec 15876 51 15877
subst 15784 15789 15786 15873 15878
subst 15784 15786 15776 15787 15879
refl 15780
law 15881
subst 15783 15779 15776 15880 15882
+ 15756 1
+ 5 15874
= 15884 15885
spec 22 15738 12534
spec 15886 51 15887
subst 15775 15780 15777 15883 15888
subst 15775 15777 15767 15778 15889
refl 15771
law 15891
subst 15774 15770 15767 15890 15892
+ 15757 1
+ 5 15884
= 15894 15895
spec 22 15739 12534
spec 15896 51 15897
subst 15766 15771 15768 15893 15898
subst 15766 15768 15741 15769 15899
refl 15762
law 15901
subst 15765 15761 15741 15900 15902
+ 15758 1
+ 51 15894
= 15904 15905
spec 2137 15740 2138
spec 15906 51 15907
subst 15760 15762 15742 15903 15908
s 15741
= 1 15759
+ 15741 0
s 15912
+ 15758 0
s 15914
= 15915 193
add0 15741
law 15917
refl 15913
law 15919
subst 15916 15912 15741 15918 15920
addS 15741 0
law 15922
subst 15760 15913 15910 15921 15923
refl 15751
law 15925
subst 15911 15751 15910 15924 15926
= 15748 193
= 15747 1
+ 1 9276
+ 1 15930
+ 51 15931
* 216 15932
+ 5 339
+ 5 15934
+ 51 15935
* 2133 15936
= 15937 1
+ 1 15736
+ 15932 15939
+ 5 15753
+ 15936 15941
= 15942 1
+ 15931 15939
+ 51 15944
+ 15935 15941
+ 51 15946
= 15947 216
= 15946 1
+ 15930 15939
+ 1 15950
+ 15934 15941
+ 5 15952
= 15953 8
= 15952 1
+ 9276 15939
+ 1 15956
+ 339 15941
+ 5 15958
= 15959 8
+ 339 8
+ 5 15797
= 15961 15962
spec 15804 1 15805
spec 15963 15736 15964
refl 15957
law 15966
subst 15960 15956 15738 15965 15967
+ 15934 1
= 15969 15962
spec 22 9276 12534
spec 15970 15939 15971
subst 15955 15957 15739 15968 15972
refl 15951
law 15974
subst 15954 15950 15739 15973 15975
+ 15935 1
+ 5 15969
= 15977 15978
spec 22 15930 12534
spec 15979 15939 15980
subst 15949 15951 15740 15976 15981
refl 15945
law 15983
subst 15948 15944 15740 15982 15984
+ 15936 1
+ 51 15977
= 15986 15987
spec 2137 15931 2138
spec 15988 15939 15989
subst 15943 15945 15741 15985 15990
* 51 15932
* 1 15932
+ 15992 15993
* 51 15936
* 5 15936
+ 15995 15996
= 15997 1
+ 15932 15993
+ 15936 15996
= 16000 15986
= 15996 1
* 1 15931
+ 52 16003
* 5 15935
+ 12585 16005
= 16006 1
+ 1 16003
+ 5 16005
= 16009 8
= 16005 1
* 1 15930
+ 9276 16012
* 5 15934
+ 339 16014
= 16015 15797
* 5 8
+ 339 59
= 16017 16018
spec 73 1 12638
spec 16019 9276 16020
refl 16013
law 16022
subst 16016 16012 15735 16021 16023
spec 16019 15930 16020
subst 16011 16013 15736 16024 16025
refl 16008
law 16027
subst 16010 16003 15736 16026 16028
+ 1 16005
= 16006 16030
refl 16004
law 16032
subst 16031 52 1 12646 16033
subst 16007 16008 15939 16029 16034
spec 12653 15931 12654
subst 16002 16004 15939 16035 16036
refl 15999
law 16038
subst 16001 15993 15939 16037 16039
+ 1 15996
= 15997 16041
= 15995 1
* 51 15931
+ 3021 16044
* 51 15935
+ 3021 16046
= 16047 1
+ 51 16044
+ 51 16046
= 16050 216
= 16046 1
* 51 15930
+ 55 16053
* 51 15934
+ 1002 16055
= 16056 1
+ 1 16053
+ 5 16055
= 16059 8
= 16055 1
* 51 9276
+ 55 16062
* 51 339
+ 1002 16064
= 16065 1
+ 1 16062
+ 5 16064
= 16068 8
spec 56 9276 1783
refl 16067
law 16071
subst 16069 16062 9276 16070 16072
+ 1 16064
= 16065 16074
refl 16063
law 16076
subst 16075 55 1 3146 16077
subst 16066 16067 15930 16073 16078
spec 3042 1 3043
spec 3041 9276 16080
subst 16061 16063 15930 16079 16081
refl 16058
law 16083
subst 16060 16053 15930 16082 16084
+ 1 16055
= 16056 16086
refl 16054
law 16088
subst 16087 55 1 3146 16089
subst 16057 16058 15931 16085 16090
spec 3041 15930 16080
subst 16052 16054 15931 16091 16092
refl 16049
law 16094
subst 16051 16044 15931 16093 16095
+ 1 16046
= 16047 16097
refl 16045
law 16099
subst 16098 3021 51 3026 16100
subst 16048 16049 15932 16096 16101
spec 3038 15931 3044
subst 16043 16045 15932 16102 16103
refl 15994
law 16105
subst 16042 15992 15932 16104 16106
subst 15998 15999 15940 16040 16107
spec 3062 1 3063
spec 3061 15932 16109
subst 15938 15994 15940 16108 16110
subst 15938 15940 15741 15991 16111
* 216 15743
* 2133 15746
= 16114 3059
= 15746 1
* 216 216
* 2133 2133
= 16118 1
+ 216 15930
spec 2136 15930 2693
* 1 216
+ 3036 16122
* 51 2133
* 5 2133
+ 16124 16125
= 16126 1
+ 216 16122
+ 2133 16125
= 16129 2134
= 16125 1
+ 52 9276
+ 12585 339
+ 1 339
= 16133 16134
refl 16132
law 16136
subst 16135 52 1 12646 16137
spec 12653 1 12654
subst 16131 16132 15930 16138 16139
refl 16128
law 16141
subst 16130 16122 15930 16140 16142
+ 1 16125
= 16126 16144
= 16124 1
+ 3021 1002
= 16147 1
+ 51 55
+ 51 1002
= 16150 216
refl 16149
law 16152
subst 16151 55 1 3146 16153
+ 1 1002
= 16147 16155
refl 3037
law 16157
subst 16156 3021 51 3026 16158
subst 16148 16149 216 16154 16159
spec 3038 1 3044
subst 16146 3037 216 16160 16161
refl 16123
law 16163
subst 16145 3036 216 16162 16164
subst 16127 16128 16120 16143 16165
spec 3061 216 16109
subst 16119 16123 16120 16166 16167
subst 16119 16120 15932 16121 16168
* 216 193
* 2133 6
= 16171 3059
refl 16170
law 16173
subst 16172 193 216 2383 16174
* 1 6
= 15746 16176
refl 15743
law 16178
subst 16177 193 216 2383 16179
subst 16116 16170 16117 16175 16180
subst 16116 16117 15932 16169 16181
refl 16113
law 16183
subst 16115 15743 15932 16182 16184
* 1 15746
= 15747 16186
refl 15744
law 16188
subst 16187 193 216 2383 16189
subst 15929 16113 15933 16185 16190
subst 15929 15933 15741 16112 16191
refl 15745
law 16193
subst 15928 15744 15741 16192 16194
subst 15750 15910 15751 15927 16195
subst 15750 15751 15742 15909 16196
subst 15749 15745 15742 16197 16194
+ 51 15930
* 2156 16199
+ 51 2133
+ 51 15934
* 16201 16202
= 16203 1
+ 1 15939
+ 51 16205
+ 16199 16206
+ 5 15941
+ 51 16208
+ 16202 16209
= 16210 1
+ 15930 16206
+ 51 16212
+ 15934 16209
+ 51 16214
= 16215 216
= 16214 1
+ 9276 16206
+ 1 16218
+ 339 16209
+ 5 16220
= 16221 8
= 16220 1
+ 9276 16205
+ 51 16224
+ 339 16208
+ 51 16226
= 16227 216
= 16226 1
spec 15963 15939 15964
subst 16229 15957 15739 15968 16230
refl 16225
law 16232
subst 16228 16224 15739 16231 16233
spec 15799 16205 15806
subst 16223 16225 15767 16234 16235
refl 16219
law 16237
subst 16222 16218 15767 16236 16238
spec 15970 16206 15971
subst 16217 16219 15768 16239 16240
subst 16217 15768 15741 15769 16241
refl 16213
law 16243
subst 16216 16212 15741 16242 16244
+ 16202 1
+ 51 15969
= 16246 16247
spec 2137 15930 2138
spec 16248 16206 16249
subst 16211 16213 15742 16245 16250
* 51 16199
* 216 16199
+ 16252 16253
* 51 16202
* 2133 16202
+ 16255 16256
= 16257 1
+ 16199 16253
+ 16202 16256
= 16260 16246
= 16256 1
+ 1 15735
+ 16199 16263
+ 5 15752
+ 16202 16265
= 16266 1
+ 15930 16263
+ 51 16268
+ 15934 16265
+ 51 16270
= 16271 216
= 16270 1
+ 9276 16263
+ 1 16274
+ 339 16265
+ 5 16276
= 16277 8
spec 15963 15735 15964
refl 16275
law 16280
subst 16278 16274 15939 16279 16281
spec 15970 16263 15971
subst 16273 16275 16205 16282 16283
refl 16269
law 16285
subst 16272 16268 16205 16284 16286
spec 16248 16263 16249
subst 16267 16269 16206 16287 16288
* 1 16199
+ 16252 16290
* 5 16202
+ 16255 16292
= 16293 1
+ 16199 16290
+ 16202 16292
= 16296 16246
= 16292 1
+ 52 16012
+ 12585 16014
= 16300 1
+ 1 16012
+ 5 16014
= 16303 8
refl 16302
law 16305
subst 16304 16012 15735 16021 16306
+ 1 16014
= 16300 16308
refl 16299
law 16310
subst 16309 52 1 12646 16311
subst 16301 16302 16263 16307 16312
spec 12653 15930 12654
subst 16298 16299 16263 16313 16314
refl 16295
law 16316
subst 16297 16290 16263 16315 16317
+ 1 16292
= 16293 16319
= 16255 1
+ 3021 16053
+ 3021 16055
= 16323 1
+ 51 16053
+ 51 16055
= 16326 216
refl 16325
law 16328
subst 16327 16053 15930 16082 16329
= 16323 16086
refl 16322
law 16332
subst 16331 3021 51 3026 16333
subst 16324 16325 16199 16330 16334
spec 3038 15930 3044
subst 16321 16322 16199 16335 16336
refl 16291
law 16338
subst 16320 16252 16199 16337 16339
subst 16294 16295 16264 16318 16340
spec 3061 16199 16109
subst 16262 16291 16264 16341 16342
subst 16262 16264 16206 16289 16343
refl 16259
law 16345
subst 16261 16253 16206 16344 16346
+ 1 16256
= 16257 16348
refl 16254
law 16350
subst 16349 16252 16199 16337 16351
subst 16258 16259 16207 16347 16352
* 16201 1
+ 55 3059
= 16354 16355
spec 3062 216 3063
spec 16356 16199 16357
subst 16204 16254 16207 16353 16358
subst 16204 16207 15742 16251 16359
* 193 1
s 16361
* 2156 16362
* 16201 15732
= 16364 16354
= 15732 1
+ 15930 51
+ 15934 51
= 16368 1
+ 51 9276
+ 1 16370
spec 13984 9276 13986
+ 9276 51
+ 1 16373
+ 339 51
+ 5 16375
= 16376 8
= 15797 16134
spec 15 9276 1783
spec 16378 51 16379
refl 16374
law 16381
subst 16377 16373 16370 16380 16382
spec 15970 51 15971
subst 16369 16374 16371 16383 16384
subst 16369 16371 16199 16372 16385
s 15930
= 1 16368
+ 15930 0
s 16389
+ 15934 0
s 16391
= 16392 193
add0 15930
law 16394
refl 16390
law 16396
subst 16393 16389 15930 16395 16397
addS 15930 0
law 16399
subst 16369 16390 16387 16398 16400
refl 16367
law 16402
subst 16388 16367 16387 16401 16403
= 15732 193
= 15731 1
* 216 1
* 2133 5
= 16408 1
+ 55 9276
+ 1002 339
= 16411 16134
refl 16410
law 16413
subst 16412 55 1 3146 16414
spec 3061 1 16109
subst 16409 16410 15930 16415 16416
= 15731 64
refl 16361
law 16419
subst 16418 193 216 2383 16420
subst 16406 16407 15930 16417 16421
refl 16362
law 16423
subst 16405 16361 15930 16422 16424
subst 16366 16387 16367 16404 16425
subst 16366 16367 16199 16386 16426
refl 16363
law 16428
subst 16365 16362 16199 16427 16429
* 1 15732
= 15733 16431
s 193
= 6411 1
+ 216 51
+ 2133 51
= 16436 1
+ 51 2361
+ 51 2364
= 16439 216
refl 16438
law 16441
subst 16440 2361 216 2363 16442
spec 2136 51 2693
subst 16437 16438 2156 16443 16444
s 216
= 1 16436
+ 216 0
s 16448
+ 2133 0
s 16450
= 16451 193
add0 216
law 16453
refl 16449
law 16455
subst 16452 16448 216 16454 16456
addS 216 0
law 16458
subst 16437 16449 16446 16457 16459
refl 16435
law 16461
subst 16447 16435 16446 16460 16462
= 6411 193
refl 16433
law 16465
subst 16464 193 216 2383 16466
subst 16434 16446 16435 16463 16467
subst 16434 16435 2156 16445 16468
* 16433 16362
refl 16470
law 16471
subst 16432 16433 2156 16469 16472
subst 15734 16363 16200 16430 16473
subst 15734 16200 15742 16360 16474
subst 15734 15742 15745 16198 16475
subst 15729 193 5 15730 16476
mp 15723 15724 16477
intro 16478
mp 15720 1783 16479
intro 16480
gen 16481
mp 196 15714 16482
intro 16483
dne 16484
intro 16485
gen 16486
mp 347 15712 16487
intro 16488
spec 198 1 1783
mp 229 4053 1783
mp 2563 16491 4063
intro 16492
mp 192 16490 16493
intro 16494
gen 16495
mp 338 16489 16496
intro 16497
imp 316 89
all 16499
= 11208 17
imp 16501 89
all 16502
imp 16503 89
imp 16504 89
imp 616 16505
imp 16506 89
imp 16507 89
all 16508
imp 16509 89
* 193 5
spec 300 16511 1783
spec 16510 17 16512
imp 624 89
all 16514
imp 16515 89
spec 16514 1 1783
imp 11215 624
* 381 1
+ 16519 5
= 16520 512
imp 16521 89
all 16522
imp 16523 89
imp 16524 89
imp 5909 16525
imp 16526 89
imp 16527 5918
all 16528
= 309 519
imp 16530 89
all 16531
imp 16532 89
imp 16533 89
imp 307 16534
imp 16535 89
= 519 318
imp 16537 89
all 16538
imp 16539 89
imp 16540 89
imp 307 16541
imp 16542 89
imp 16536 16543
all 16544
all 16545
spec 329 112 1783
spec 16546 17 16547
spec 16529 5 16548
spec 16518 1 16549
mp 316 16550 1783
mp 325 16517 16551
intro 16552
mp 16516 1783 16553
intro 16554
gen 16555
mp 16500 16513 16556
intro 16557
dne 16558
gen 16559
gen 16560
gen 16561
mp 336 16498 16562
intro 16563
mp 315 1783 11354
intro 16565
dne 16566
mp 307 1783 16567
mp 313 1783 1783
intro 16569
intro 16570
mp 315 1783 16571
intro 16572
dne 16573
spec 464 1 1783
= 1 11367
subst 16576 309 127 1783 11375
subst 8373 309 318 11376 16577
mp 319 16575 16578
intro 16579
mp 466 1783 16580
intro 16581
gen 16582
mp 312 16574 16583
intro 16584
dne 16585
mp 322 16568 16586
intro 16587
intro 16588
gen 16589
gen 16590
gen 16591
gen 16592
mp 330 16564 16593
intro 16594
= 289 168
imp 16596 89
all 16597
imp 16598 89
imp 16599 89
imp 287 16600
imp 16601 89
imp 16602 89
all 16603
imp 16604 89
imp 299 16605
all 16606
= 7 168
imp 16608 89
all 16609
imp 16610 89
+ 9982 5
= 16612 0
imp 16613 89
all 16614
imp 16615 89
imp 16616 89
imp 16611 16617
imp 16618 89
imp 16619 89
all 16620
imp 16621 89
ind 299
+ 58 0
= 16624 0
imp 16625 89
all 16626
imp 16627 89
imp 16628 89
imp 220 16629
imp 16630 89
spec 16620 0 1783
mp 220 1783 15027
* 193 0
+ 16634 0
= 16635 0
spec 16626 0 1783
* 6 0
+ 16638 0
= 16639 1
mul0 193
law 16641
add0 16634
law 16643
subst 16640 16634 0 16642 16644
mp 16636 16637 16645
intro 16646
mp 16628 16633 16647
intro 16648
mp 16631 16632 16649
intro 16650
mp 16622 16623 16651
+ 571 5
= 16653 283
imp 16654 89
all 16655
imp 16656 89
imp 16657 89
imp 14142 16658
imp 16659 89
imp 16660 89
all 16661
imp 16662 89
mp 293 1783 1783
intro 16664
intro 16665
mp 295 1783 16666
intro 16667
dne 16668
+ 11405 5
= 16670 561
imp 16671 89
all 16672
imp 16673 89
imp 16674 89
imp 14229 16675
imp 16676 89
imp 16677 89
all 16678
imp 16679 89
= 6 283
imp 16681 89
= 6140 561
imp 16683 89
all 16684
imp 16685 89
+ 571 168
= 16687 283
imp 16688 89
all 16689
imp 16690 89
imp 16691 89
imp 16686 16692
imp 16693 89
spec 16678 6 1783
imp 2667 89
= 1521 5
imp 16697 89
all 16698
imp 16699 89
imp 16696 16700
imp 3291 16701
spec 210 6 1783
spec 16702 283 16703
mp 10668 16704 1783
mp 16682 16705 1783
mp 16686 1783 16706
+ 288 6
= 16708 168
spec 16689 1 1783
+ 568 168
= 16711 1
s 289
s 11397
= 16714 193
refl 16713
law 16716
subst 16715 289 17 1783 16717
addS 288 5
law 16719
subst 16712 16713 168 16718 16720
mp 16709 16710 16721
intro 16722
mp 16691 16707 16723
intro 16724
mp 16694 16695 16725
intro 16726
mp 16680 1783 16727
intro 16728
+ 571 0
= 16730 283
imp 16731 89
all 16732
imp 16733 89
imp 16734 89
imp 9908 16735
imp 16736 89
spec 16678 0 1783
spec 220 112 1783
mp 9908 1783 16739
* 283 193
+ 16741 0
= 16742 168
spec 16732 193 1783
+ 11818 0
= 16745 1
+ 288 283
= 11664 1
+ 64 1
+ 64 168
= 16749 16750
= 1 561
= 1 168
refl 6
law 16754
subst 16753 6 283 1783 16755
refl 283
law 16757
subst 16752 283 6 16756 16758
+ 58 6
refl 16760
law 16761
subst 16751 6 283 16759 16762
subst 16748 16708 168 16721 16763
mulS 283 1
law 16765
add0 16741
law 16767
subst 16746 16741 16747 16766 16768
subst 16746 16747 168 16764 16769
mp 16743 16744 16770
intro 16771
mp 16734 16740 16772
intro 16773
mp 16737 16738 16774
intro 16775
mp 16680 1783 16776
intro 16777
mp 16682 16729 16778
intro 16779
dne 16780
mp 16680 1783 16781
intro 16782
gen 16783
mp 292 16669 16784
intro 16785
dne 16786
intro 16787
mp 295 1783 11555
intro 16789
dne 16790
mp 287 16788 16791
mp 16663 1783 16792
intro 16793
gen 16794
mp 298 1783 16795
intro 16796
dne 16797
intro 16798
gen 16799
mp 16607 16652 16800
gen 16801
mp 301 16595 16802
intro 16803
= 8 283
imp 16805 89
all 16806
imp 16807 89
imp 16808 268
imp 229 16809
all 16810
imp 16811 272
imp 16812 89
imp 16813 89
imp 229 16814
imp 16815 89
imp 16816 89
all 16817
imp 16818 89
imp 280 16819
all 16820
= 8 0
imp 16822 89
all 16823
imp 16824 89
imp 16825 268
imp 229 16826
all 16827
imp 16828 200
imp 16829 89
imp 16830 89
imp 229 16831
imp 16832 89
imp 16833 89
all 16834
imp 16835 89
ind 280
= 59 168
imp 16838 89
all 16839
imp 16840 89
imp 16825 16841
imp 229 16842
all 16843
imp 102 89
imp 16844 16845
imp 16846 89
imp 16847 89
imp 220 16848
imp 16849 89
spec 16834 193 1783
= 216 0
imp 16852 89
all 16853
imp 16854 89
spec 181 0 1783
spec 1820 1 1821
spec 1819 0 16857
mp 229 16858 1783
mp 16825 16859 1783
mp 16855 16856 16860
intro 16861
dne 16862
intro 16863
intro 16864
gen 16865
mp 16844 1783 16866
mp 102 16867 11190
intro 16868
mp 16847 16633 16869
intro 16870
mp 16850 16851 16871
intro 16872
mp 16836 16837 16873
= 8 561
imp 16875 89
all 16876
imp 16877 89
imp 16878 268
imp 229 16879
all 16880
imp 635 89
imp 16881 16882
imp 16883 89
imp 16884 89
imp 229 16885
imp 16886 89
imp 16887 89
all 16888
imp 16889 89
* 5 168
= 216 16891
imp 16892 89
all 16893
imp 16894 89
* 17 283
= 59 16896
imp 16897 89
all 16898
imp 16899 89
imp 16808 16900
imp 229 16901
all 16902
= 113 16891
imp 16904 89
all 16905
imp 16906 89
imp 16907 89
imp 16903 16908
imp 16909 89
imp 16910 89
imp 16895 16911
imp 16912 89
spec 16888 16176 1783
spec 235 6 7282
mp 229 16915 1783
spec 220 5 1783
mp 2571 16916 16917
mp 16895 1783 16918
imp 16753 89
= 70 112
imp 16921 89
all 16922
imp 16923 89
= 70 148
imp 16925 89
all 16926
imp 16927 89
imp 16924 16928
spec 249 1 1783
spec 248 5 16930
spec 16929 168 16931
imp 363 416
imp 229 16933
spec 16934 1 1783
mp 229 16935 1783
spec 251 17 14347
spec 209 168 11913
mp 16808 16938 1783
mp 16920 16939 1783
mp 287 16937 16940
mp 264 16936 16941
mp 268 16932 16942
mp 16900 1783 16943
intro 16944
= 64 16891
spec 16898 5 1783
= 5776 16896
subst 4060 1 168 1783 4062
* 1 283
= 288 16950
spec 66 168 1783
spec 16951 5 16952
subst 16948 168 1 16949 16953
mp 16946 16947 16954
intro 16955
mp 16900 1783 16956
intro 16957
mp 16920 16945 16958
intro 16959
dne 16960
intro 16961
intro 16962
gen 16963
mp 16903 1783 16964
= 8 16891
imp 16966 89
all 16967
imp 16968 89
spec 7187 1 7188
spec 12069 16176 16970
mp 121 16971 1783
spec 259 1 1783
spec 258 6 16973
mp 2571 16974 16917
mp 16969 16972 16975
mp 16907 16965 16976
intro 16977
mp 16910 16919 16978
intro 16979
mp 16913 16914 16980
intro 16981
intro 16982
mp 121 1783 1783
intro 16984
intro 16985
mp 273 1783 16986
intro 16987
dne 16988
mp 121 16983 16989
intro 16990
mp 271 1783 1783
intro 16992
intro 16993
mp 273 1783 16994
intro 16995
dne 16996
mp 271 16991 16997
intro 16998
mp 274 1783 1783
intro 17000
intro 17001
mp 276 1783 17002
intro 17003
dne 17004
mp 274 16999 17005
intro 17006
mp 276 1783 10634
intro 17008
dne 17009
mp 229 17007 17010
intro 17011
mp 277 17012 1783
mp 16890 1783 17013
intro 17014
gen 17015
mp 279 1783 17016
intro 17017
dne 17018
intro 17019
gen 17020
mp 16821 16874 17021
gen 17022
mp 282 16804 17023
intro 17024
+ 12588 1
= 17026 69
imp 17027 89
all 17028
imp 17029 89
= 25 12588
imp 17031 89
all 17032
imp 17033 89
= 113 13379
imp 17035 89
all 17036
imp 17037 89
+ 13379 1
= 17039 5
imp 17040 89
all 17041
imp 17042 89
imp 17043 121
imp 17038 17044
spec 12070 12585 12071
spec 17045 59 17046
= 5 12585
spec 11920 12585 11921
= 1 12588
refl 12585
law 17051
subst 17050 12585 5 4769 17052
mp 17048 17049 17053
mp 17034 17047 17054
= 17039 148
imp 17056 89
all 17057
imp 17058 89
imp 229 17059
imp 14164 17060
= 147 731
imp 17062 89
all 17063
imp 17064 89
imp 108 17065
imp 12120 17066
all 17067
= 3353 148
imp 17069 89
all 17070
imp 17071 89
imp 108 17072
imp 9950 17073
all 17074
all 17075
spec 157 5 1783
spec 17076 5 17077
spec 17068 51 17078
spec 17061 1 17079
mp 3394 17080 3521
mp 229 17081 1783
mp 17030 17055 17082
intro 17083
gen 17084
gen 17085
mp 260 17025 17086
intro 17087
+ 2669 1
= 17089 2364
imp 17090 89
all 17091
imp 17092 89
= 5153 18
imp 17094 89
all 17095
imp 17096 89
imp 17097 12067
all 17098
spec 166 5 1783
spec 17099 1 17100
spec 164 51 17101
= 169 2364
imp 17103 89
all 17104
imp 17105 89
= 17089 168
imp 17107 89
all 17108
imp 17109 89
+ 5105 1
= 17111 283
imp 17112 89
all 17113
imp 17114 89
= 17111 5
imp 17116 89
all 17117
imp 17118 89
imp 3291 17119
imp 17115 17120
+ 5140 1
= 17122 17
imp 17123 89
all 17124
imp 17125 89
= 17122 5
imp 17127 89
all 17128
imp 17129 89
imp 108 17130
imp 17126 17131
all 17132
spec 125 2364 1783
spec 17133 6 17134
spec 17121 2361 17135
= 2364 6
imp 2671 17119
spec 110 2364 1783
spec 17138 6 17139
subst 16753 6 2133 2686 16755
subst 2671 2133 6 17141 2668
mp 17137 17140 17142
mp 17110 17136 17143
= 7 2364
imp 17145 89
all 17146
imp 17147 89
imp 186 3291
imp 9966 17149
spec 3304 193 3306
spec 17150 2361 17151
mp 173 17152 1783
= 193 2361
imp 2360 186
spec 110 193 1783
spec 17155 2361 17156
subst 2365 2361 216 2363 2381
subst 2360 216 2361 17158 2383
mp 17154 17157 17159
mp 17148 17153 17160
mp 17106 17144 17161
mp 17093 17102 17162
intro 17163
gen 17164
gen 17165
mp 253 17088 17166
intro 17167
= 2439 348
imp 17169 89
all 17170
imp 17171 89
* 112 64
= 17173 69
spec 17170 64 1783
* 127 13201
= 17176 1
* 238 5
* 731 17
= 17179 5776
refl 17178
law 17181
subst 17180 238 17 1783 17182
= 1 17179
spec 5024 5 5031
subst 17184 17178 17173 17185 17182
subst 17177 17178 69 17183 17186
mp 17174 17175 17187
intro 17188
mp 17172 1783 17189
intro 17190
gen 17191
mp 241 1783 17192
intro 17193
dne 17194
intro 17195
gen 17196
gen 17197
gen 17198
mp 250 17168 17199
intro 17200
+ 3021 1
= 17202 69
imp 17203 89
all 17204
imp 17205 89
= 216 3021
imp 17207 89
all 17208
imp 17209 89
= 17202 5
imp 17211 89
all 17212
imp 17213 89
imp 17214 229
imp 17210 17215
spec 1820 3021 1821
spec 17216 59 17217
= 51 3021
= 51 1
imp 17220 229
spec 110 51 1783
spec 17221 3021 17222
= 1 3021
refl 3021
law 17225
subst 17224 3021 51 3026 17226
mp 17219 17223 17227
mp 17210 17218 17228
= 17202 148
imp 17230 89
all 17231
imp 17232 89
imp 229 17233
imp 493 17234
= 12131 731
imp 17236 89
all 17237
imp 17238 89
imp 108 17239
imp 359 17240
all 17241
spec 12146 5 12147
spec 17242 51 17243
spec 17235 1 17244
mp 225 17245 1783
mp 229 17246 1783
mp 17206 17229 17247
intro 17248
intro 17249
gen 17250
gen 17251
mp 237 17201 17252
intro 17253
gen 2580
mp 221 17254 17255
intro 17256
spec 3304 1 3306
spec 14119 5 17258
spec 6392 1 6393
mp 108 17260 1783
mp 187 17261 1783
mp 186 17259 17262
mp 204 17263 1783
mp 7123 7124 17264
intro 17265
dne 17266
intro 17267
intro 17268
gen 17269
gen 17270
mp 215 17257 17271
intro 17272
mp 192 16490 1783
spec 984 1 1783
+ 561 5
= 17276 1
= 1 133
refl 135
law 17279
subst 17278 135 17 1783 17280
subst 769 17 135 17281 2591
= 17276 128
+ 51 2293
+ 112 193
+ 127 6
= 1 17286
= 17286 1
+ 127 2133
= 17289 1
+ 51 5152
= 17291 216
spec 8092 1 8093
refl 5131
law 17294
subst 17292 113 2293 17293 17295
+ 127 216
= 17297 2195
spec 12976 51 12977
spec 17298 1 17299
subst 17290 5131 17284 17296 17300
= 17286 128
refl 17285
law 17303
subst 17302 193 216 2383 17304
subst 17288 5130 17284 17301 17305
subst 17287 17285 17284 17306 17304
+ 2184 1
+ 2106 5
= 17309 1
spec 2196 1 2197
subst 17310 5131 17284 17296 17311
= 17276 13
refl 665
law 17314
subst 17313 283 2184 8111 17315
subst 17277 17308 17284 17312 17316
subst 17277 17284 17285 17307 17317
subst 17283 193 5 15730 17318
subst 17277 135 17 17282 17319
mp 1682 17275 17320
intro 17321
mp 986 1783 17322
intro 17323
gen 17324
mp 196 17274 17325
intro 17326
dne 17327
mp 1685 1783 17328
intro 17329
= 112 113
subst 17331 0 1 4063 4807
subst 1918 25 5 1783 17332
mp 37 1783 17333
intro 17334
dne 17335
mp 1685 1783 17336
intro 17337
mp 192 17330 17338
intro 17339
dne 17340
mp 1685 1783 17341
intro 17342
gen 17343
mp 107 1783 17344
intro 17345
dne 17346
intro 17347
intro 17348
gen 17349
gen 17350
mp 211 17273 17351
intro 17352
imp 186 89
= 8 168
imp 17355 89
all 17356
imp 17357 89
imp 17354 17358
all 17359
imp 206 17360
all 17361
imp 97 89
imp 17363 16825
all 17364
ind 206
mp 97 1783 2579
intro 17367
dne 17368
intro 17369
gen 17370
mp 17365 17366 17371
= 25 283
imp 17373 89
all 17374
imp 17375 89
spec 175 1 1783
spec 174 17 17377
imp 16882 363
spec 17379 1 1783
imp 635 9930
spec 175 17 1783
spec 17381 1 17382
mp 121 17383 1783
subst 3301 193 5 15730 17384
mp 1685 1783 17385
intro 17386
mp 272 17380 17387
mp 264 17378 17388
subst 16878 193 5 15730 17389
mp 17376 1783 17390
intro 17391
gen 17392
mp 196 17274 17393
intro 17394
dne 17395
mp 17358 1783 17396
intro 17397
spec 97 6 1783
subst 16808 0 1 4063 17399
mp 17358 1783 17400
intro 17401
mp 192 17398 17402
intro 17403
dne 17404
intro 17405
gen 17406
intro 17407
gen 17408
mp 17362 17372 17409
mp 207 17353 17410
intro 17411
= 193 0
imp 17413 89
= 6 193
imp 17415 89
all 17416
imp 17417 89
imp 17414 17418
imp 198 17419
all 17420
= 0 0
imp 17422 89
= 0 193
imp 17424 89
all 17425
imp 17426 89
imp 17423 17427
ind 198
mp 17422 1783 7204
intro 17430
dne 17431
intro 17432
mp 17428 17429 17433
= 193 193
spec 17416 1 1783
refl 193
law 17437
mp 17435 17436 17438
intro 17439
intro 17440
intro 17441
gen 17442
mp 17421 17434 17443
mp 199 17412 17444
intro 17445
mp 186 17259 1783
spec 110 1 1783
spec 109 5 17448
subst 1637 5 1 1783 4998
mp 4060 17449 17450
mp 204 17447 17451
mp 7123 7124 17452
intro 17453
intro 17454
gen 17455
gen 17456
mp 190 17446 17457
intro 17458
nz 1
law 17460
+ 5 193
= 17462 2369
+ 1 6
= 17464 2367
= 6 0
imp 17465 17466
+ 1 168
= 17468 13
= 168 5
imp 17469 17470
all 17471
spec 46 193 1783
spec 17472 0 17473
spec 17467 5 17474
+ 17 6
= 17476 1
= 1 2672
refl 2369
law 17479
subst 17478 2369 5 2676 17480
subst 2648 5 2369 17481 1783
+ 17 2133
= 17483 1
+ 17 216
= 17485 2661
spec 12820 51 12821
spec 17486 1 17487
subst 17484 2135 2645 2659 17488
= 17476 25
refl 17462
law 17491
subst 17490 193 216 2383 17492
subst 17477 13983 2645 17489 17493
subst 17477 2645 7 2691 17494
subst 17477 7 2369 17482 17495
mp 17463 17475 17496
mp 17413 17461 17497
mp 89 1783 17498
intro 17499
gen 17500
mp 179 1783 17501
intro 17502
dne 17503
intro 17504
gen 17505
mp 182 17459 17506
intro 17507
spec 9964 1 1783
+ 283 5
= 17510 193
= 1 135
refl 25
law 17513
subst 17512 25 5 1783 17514
subst 1637 5 25 17515 4998
= 17510 1
+ 51 42
s 25
s 135
= 1 17520
= 17520 1
+ 42 51
+ 5 112
+ 17524 51
= 17525 1
+ 1 2649
spec 13984 17 13986
+ 1 2669
+ 5 5105
= 17530 8
refl 17529
law 17532
subst 17531 2669 2649 5104 17533
+ 17524 1
= 17535 12818
spec 22 17 12534
spec 17536 51 17537
subst 17526 17529 17527 17534 17538
subst 17526 17527 17518 17528 17539
s 42
= 1 17525
+ 42 0
s 17543
+ 17524 0
s 17545
= 17546 193
add0 42
law 17548
refl 17544
law 17550
subst 17547 17543 42 17549 17551
addS 42 0
law 17553
subst 17526 17544 17541 17552 17554
refl 17523
law 17556
subst 17542 17523 17541 17555 17557
= 17520 193
spec 5102 1 5103
refl 17519
law 17561
subst 17559 25 42 17560 17562
subst 17522 17541 17523 17558 17563
subst 17522 17523 17518 17540 17564
subst 17521 17519 17518 17565 17562
+ 2184 5
= 17567 1
+ 51 135
= 17569 216
refl 2661
law 17571
subst 17570 25 42 17560 17572
= 17308 5131
spec 2137 17 2138
spec 17574 1 17575
subst 17568 2661 17518 17573 17576
= 17510 13
refl 169
law 17579
subst 17578 168 2649 5119 17580
subst 17517 2660 17518 17577 17581
subst 17517 17518 17519 17566 17582
subst 17511 25 5 17516 17583
mp 170 17509 17584
intro 17585
mp 9966 1783 17586
intro 17587
gen 17588
mp 107 1783 17589
intro 17590
dne 17591
intro 17592
gen 17593
gen 17594
mp 176 17508 17595
intro 17596
spec 130 1 1783
+ 113 5
= 17599 18
= 5153 113
= 5152 112
imp 17601 17602
= 10168 8
= 2267 5
imp 17604 17605
all 17606
spec 40 113 1783
spec 17607 17 17608
spec 17603 5 17609
+ 5152 17
= 17611 1
+ 1 17524
+ 133 5
= 1 17614
= 17614 1
+ 5075 5
= 17617 1
+ 5 2293
spec 32 112 12836
+ 17 5152
= 17621 25
refl 12818
law 17623
subst 17622 113 2293 17293 17624
+ 5075 1
+ 17 128
= 17626 17627
spec 12498 112 12499
spec 17628 1 17629
subst 17618 12818 17619 17625 17630
subst 17618 17619 17613 17620 17631
= 17614 13
spec 8092 5 8093
refl 159
law 17635
subst 17633 135 17524 17634 17636
subst 17616 17535 17613 17632 17637
subst 17615 159 17613 17638 17636
+ 2293 5
+ 5 127
+ 17641 17
= 17642 1
+ 1 135
+ 5 133
= 17645 8
refl 17644
law 17647
subst 17646 135 17524 17634 17648
+ 17641 1
= 17650 5134
spec 22 112 12534
spec 17651 5 17652
subst 17643 17644 17613 17649 17653
= 17611 42
refl 17599
law 17656
subst 17655 113 2293 17293 17657
subst 17612 17640 17613 17654 17658
subst 17612 17613 159 17639 17659
subst 17612 159 18 1783 17660
mp 17600 17610 17661
mp 114 17598 17662
intro 17663
mp 132 1783 17664
intro 17665
gen 17666
mp 162 1783 17667
intro 17668
dne 17669
intro 17670
gen 17671
gen 17672
gen 17673
mp 167 17597 17674
intro 17675
= 8007 146
imp 17677 89
all 17678
imp 17679 89
= 8019 1385
imp 17681 89
all 17682
imp 17683 89
+ 7043 2439
+ 1385 17685
= 17686 146
spec 17682 17685 1783
+ 5944 64
+ 4923 17689
= 17690 1173
= 1 12386
refl 475
law 17693
subst 17692 475 127 1783 17694
subst 2486 127 475 17695 10085
* 12386 5
+ 5944 17697
+ 4923 17698
* 12386 1
= 17699 17700
= 1 5152
refl 113
law 17703
subst 17702 113 17 1783 17704
subst 769 17 113 17705 2591
= 17699 1
+ 7043 1281
+ 2258 17708
+ 64 17709
* 475 113
* 12386 5152
= 1 17712
= 17712 1
+ 5 364
* 17715 2293
+ 17 512
* 17717 17641
= 17718 1
+ 64 7043
+ 2258 1281
+ 17720 17721
+ 13201 5944
+ 1021 5852
+ 17723 17724
= 17725 1
+ 7043 17721
+ 64 17727
+ 5944 17724
+ 13201 17729
= 17730 13217
+ 5944 2271
+ 1021 7924
= 17732 17733
spec 15432 2258 15433
spec 17734 1281 17735
refl 17728
law 17737
subst 17731 17727 17709 17736 17738
+ 17723 1
+ 13201 7924
= 17740 17741
spec 13326 7043 13327
spec 17742 17721 17743
subst 17726 17728 17710 17739 17744
* 5 2293
* 364 2293
+ 17746 17747
* 17 17641
* 512 17641
+ 17749 17750
= 17751 1
+ 17720 17747
+ 17723 17750
= 17754 17740
= 17750 1
+ 1724 1385
+ 2057 4923
= 17758 1
+ 2258 1385
+ 1021 4923
= 17761 2271
spec 2296 112 2297
refl 17760
law 17764
subst 17762 1385 1281 17763 17765
+ 1 4923
= 17758 17767
refl 17757
law 17769
subst 17768 1724 2258 2298 17770
subst 17759 17760 17721 17766 17771
* 512 8
+ 2057 1841
= 17773 17774
spec 2353 1 2354
spec 17775 112 17776
subst 17756 17757 17721 17772 17777
refl 17753
law 17779
subst 17755 17747 17721 17778 17780
+ 1 17750
= 17751 17782
= 17749 1
+ 59 7043
+ 69 5944
= 17786 7925
refl 17785
law 17788
subst 17787 59 64 14551 17789
spec 12602 1 12603
spec 72 112 17791
subst 17784 17785 17720 17790 17792
refl 17748
law 17794
subst 17783 17746 17720 17793 17795
subst 17752 17753 17722 17781 17796
* 17717 1
+ 70 1841
= 17798 17799
* 135 1
+ 238 59
= 17801 17802
all 17803
spec 80 5 1783
spec 17804 364 17805
spec 17800 2293 17806
subst 17719 17748 17722 17797 17807
subst 17719 17722 17710 17745 17808
* 17715 113
* 17717 5152
= 17811 17798
refl 17810
law 17813
subst 17812 113 2293 17293 17814
* 1 5152
= 17712 17816
spec 2274 5 2275
refl 17711
law 17819
subst 17817 475 17715 17818 17820
subst 17714 17810 17716 17815 17821
subst 17714 17716 17710 17809 17822
subst 17713 17711 17710 17823 17820
+ 2258 7043
+ 64 17825
+ 1281 17826
+ 1021 5944
+ 13201 17828
+ 5852 17829
= 17830 1
+ 1281 17825
+ 64 17832
+ 5852 17828
+ 13201 17834
= 17835 13217
= 17834 1
+ 1281 7043
+ 2258 17838
+ 5852 5944
+ 1021 17840
= 17841 2271
+ 5852 1
+ 1 5852
= 17843 17844
spec 15 1281 1783
spec 17845 7043 17846
refl 17839
law 17848
subst 17842 17838 17708 17847 17849
+ 5852 2271
+ 1021 17843
= 17851 17852
+ 5879 8
+ 5879 1
+ 5 17855
= 17854 17856
all 17857
spec 34 1281 1783
spec 17858 2258 17859
spec 17853 7043 17860
subst 17837 17839 17709 17850 17861
refl 17833
law 17863
subst 17836 17832 17709 17862 17864
+ 5852 13217
+ 13201 17843
= 17866 17867
spec 17858 64 17859
spec 17868 17825 17869
subst 17831 17833 17710 17865 17870
* 475 1
+ 7043 17872
+ 1281 17873
+ 5852 17698
= 17875 17843
= 17698 1
+ 64 2258
+ 7043 17878
+ 13201 1021
+ 5944 17880
= 17881 1
+ 7043 2258
+ 64 17883
+ 5944 1021
+ 13201 17885
= 17886 13217
spec 7926 2258 7927
refl 17884
law 17889
subst 17887 17883 17825 17888 17890
+ 5944 13217
= 17892 17741
spec 15432 64 15433
spec 17893 2258 17894
subst 17882 17884 17826 17891 17895
= 17698 7924
= 17697 1
* 17715 1
* 17717 5
= 17900 1
+ 59 1724
+ 69 2057
= 17903 1
+ 64 1724
+ 13201 2057
= 17906 13217
refl 17905
law 17908
subst 17907 1724 2258 2298 17909
= 17903 2340
refl 17902
law 17912
subst 17911 59 64 14551 17913
subst 17904 17905 17878 17910 17914
spec 17800 1 17806
subst 17901 17902 17878 17915 17916
= 17697 64
refl 17872
law 17919
subst 17918 475 17715 17818 17920
subst 17898 17899 17878 17917 17921
refl 17873
law 17923
subst 17897 17872 17878 17922 17924
subst 17877 17879 17826 17896 17925
refl 17874
law 17927
subst 17876 17873 17826 17926 17928
+ 1 17698
= 17699 17930
+ 1385 17873
refl 17932
law 17933
subst 17931 1385 1281 17763 17934
subst 17707 17874 17827 17929 17935
subst 17707 17827 17710 17871 17936
subst 17707 17710 17711 17824 17937
subst 17701 113 17 17706 17938
subst 17691 475 127 17696 17939
mp 17687 17688 17940
intro 17941
mp 17684 1783 17942
intro 17943
gen 17944
mp 116 1783 17945
intro 17946
dne 17947
mp 17680 1783 17948
intro 17949
gen 17950
mp 131 1783 17951
intro 17952
dne 17953
intro 17954
intro 17955
gen 17956
gen 17957
gen 17958
gen 17959
mp 158 17676 17960
intro 17961
+ 5072 1
= 17963 133
imp 17964 89
all 17965
imp 17966 89
+ 1388 1
= 17968 5072
imp 17969 89
all 17970
imp 17971 89
+ 5072 8
= 17973 133
spec 17970 8 1783
+ 1388 18
= 17976 2293
+ 12386 1
= 17976 17978
= 17976 1
+ 5 5126
+ 1 17981
+ 475 113
+ 12386 5152
= 1 17984
= 17984 1
+ 17715 2293
+ 17717 17641
= 17988 1
+ 1 5126
+ 5 17990
spec 32 5126 12836
+ 364 2293
+ 5 17993
+ 512 17641
+ 17 17995
= 17996 25
= 17995 1
+ 1 5072
+ 5 1388
= 18000 8
spec 2274 112 2275
refl 17999
law 18003
subst 18001 5072 5126 18002 18004
spec 2287 1 2288
spec 5094 112 18006
subst 17998 17999 17990 18005 18007
refl 17994
law 18009
subst 17997 17993 17990 18008 18010
+ 17717 1
+ 17 2228
= 18012 18013
spec 12498 364 12499
spec 18014 2293 18015
subst 17989 17994 17991 18011 18016
subst 17989 17991 17982 17992 18017
+ 17715 113
+ 17717 5152
= 18020 18012
refl 18019
law 18022
subst 18021 113 2293 17293 18023
+ 1 5152
= 17984 18025
refl 17983
law 18027
subst 18026 475 17715 17818 18028
subst 17986 18019 17987 18024 18029
subst 17986 17987 17982 18018 18030
subst 17985 17983 17982 18031 18028
+ 5126 13
+ 127 512
+ 18034 12543
= 18035 1
+ 1 17715
+ 112 18037
+ 5 17717
+ 127 18039
= 18040 1
+ 112 17715
+ 1 18042
+ 127 17717
+ 5 18044
= 18045 8
+ 127 25
= 18047 17627
spec 12976 5 12977
spec 18048 364 18049
refl 18043
law 18051
subst 18046 18042 17981 18050 18052
spec 5135 17715 12984
subst 18041 18043 17982 18053 18054
+ 364 13
+ 112 18056
+ 512 12543
+ 127 18058
= 18059 128
= 18058 1
+ 1 475
+ 5 12386
= 18063 8
refl 18062
law 18065
subst 18064 475 17715 17818 18066
spec 5094 5 18006
subst 18061 18062 18037 18067 18068
refl 18057
law 18070
subst 18060 18056 18037 18069 18071
+ 18034 1
+ 127 2228
= 18073 18074
+ 475 1
= 18076 12973
all 18077
spec 23 112 1783
spec 18078 364 18079
spec 18075 13 18080
subst 18036 18057 18038 18072 18081
subst 18036 18038 17982 18055 18082
+ 5126 8
+ 18034 18
= 18085 18073
refl 18084
law 18087
subst 18086 8 13 2656 18088
+ 1 18
= 17976 18090
refl 17973
law 18092
subst 18091 5072 5126 18002 18093
subst 17980 18084 18033 18089 18094
subst 17980 18033 17982 18083 18095
subst 17980 17982 17983 18032 18096
subst 17979 113 17 17706 18097
subst 17977 475 127 17696 18098
mp 17974 17975 18099
intro 18100
mp 17972 1783 18101
intro 18102
gen 18103
mp 116 1783 18104
intro 18105
dne 18106
mp 17967 1783 18107
intro 18108
gen 18109
mp 131 1783 18110
intro 18111
dne 18112
intro 18113
intro 18114
gen 18115
gen 18116
gen 18117
gen 18118
mp 145 17962 18119
intro 18120
= 5133 17
spec 9948 8 1783
+ 364 18
= 18124 1
= 18124 13
= 1 2267
subst 18127 5152 112 1783 10296
refl 112
law 18129
subst 2452 112 5152 18128 18130
+ 1 17641
+ 2267 5
= 1 18133
= 18133 1
+ 2259 5
= 18136 1
+ 5 2069
spec 32 127 12836
+ 17 475
= 18140 25
spec 2124 1 2125
refl 5134
law 18143
subst 18141 128 2069 18142 18144
+ 2259 1
+ 17 1713
= 18146 18147
spec 12498 127 12499
spec 18148 1 18149
subst 18137 5134 18138 18145 18150
subst 18137 18138 18132 18139 18151
= 18133 13
spec 2124 5 2125
refl 5153
law 18155
subst 18153 5152 17641 18154 18156
subst 18135 17650 18132 18152 18157
subst 18134 5153 18132 18158 18156
+ 127 13
+ 364 12543
= 18161 1
+ 5 2267
= 18163 8
refl 18025
law 18165
subst 18164 5152 17641 18154 18166
spec 5095 1 5096
spec 12975 5 18168
subst 18162 18025 18132 18167 18169
= 18124 1713
refl 5133
law 18172
subst 18171 8 13 2656 18173
subst 18125 18160 18132 18170 18174
subst 18125 18132 5153 18159 18175
subst 18126 5152 112 18131 18176
subst 18125 113 17 17706 18177
mp 18122 18123 18178
intro 18179
mp 9950 1783 18180
intro 18181
gen 18182
mp 116 1783 18183
intro 18184
dne 18185
mp 12067 1783 18186
intro 18187
gen 18188
mp 116 1783 18189
intro 18190
dne 18191
intro 18192
intro 18193
gen 18194
gen 18195
gen 18196
mp 126 18121 18197
intro 18198
= 2369 1
spec 106 0 1783
= 2672 1
subst 18202 5 1 1783 2676
mp 18200 18201 18203
intro 18204
intro 18205
gen 18206
gen 18207
mp 111 18199 18208
intro 18209
= 2361 193
spec 100 51 1783
= 1 6
subst 18213 193 216 2383 17438
subst 2366 216 193 18214 2363
mp 18211 18212 18215
intro 18216
gen 18217
mp 103 18210 18218
intro 18219
spec 95 1 1783
spec 3 1 1783
mp 3 18221 18222
intro 18223
gen 18224
mp 98 18220 18225
intro 18226
= 2367 1
spec 90 0 1783
mp 18228 18229 2373
intro 18230
gen 18231
mp 93 18227 18232
intro 18233
* 69 193
* 5 193
* 17 18236
= 18235 18237
imp 84 18238
all 18239
* 59 0
* 1 0
* 5 18242
= 18241 18243
ind 84
* 69 0
= 18246 1
= 2514 70
= 1 2508
mul0 1
law 18250
refl 18242
law 18252
subst 18249 18242 0 18251 18253
refl 2508
law 18255
subst 18248 0 18242 18254 18256
= 1 2514
subst 18258 2508 0 2546 18256
subst 2563 2508 18243 18257 18259
mul0 59
law 18261
subst 18247 0 18243 18260 18262
mp 18244 18245 18263
* 348 6
= 18265 1
+ 82 69
* 348 5
+ 18268 348
= 18269 1
+ 83 69
+ 15654 348
= 18272 1
+ 59 5
* 17 18274
+ 69 17
* 112 18276
= 18277 238
* 17 6
= 1 18279
mulS 5 1
law 18281
refl 18236
law 18283
subst 18280 18236 18274 18282 18284
refl 18275
law 18286
subst 18278 18274 18236 18285 18287
= 1 18277
* 112 1672
+ 15654 238
= 18290 18291
spec 13392 59 13393
spec 18292 5 18293
subst 18289 18275 18271 18294 18287
subst 18273 18275 18237 18288 18295
= 18269 14847
refl 18267
law 18298
subst 18297 82 83 1783 18299
subst 18270 18271 18237 18296 18300
mulS 69 1
law 18302
subst 18266 18267 18237 18301 18303
intro 18304
gen 18305
mp 18240 18264 18306
gen 18307
gen 18308
mp 87 18234 18309
intro 18310
+ 112 17
* 18312 5
= 18313 1
* 1 18
* 5 18312
= 18316 1
+ 5776 64
+ 7043 13201
= 18319 1
+ 70 64
+ 148 13201
= 18322 2521
spec 66 1 1783
spec 65 5 18324
refl 18321
law 18326
subst 18323 64 59 18325 18327
+ 1 13201
= 18319 18329
spec 65 17 18324
refl 18318
law 18332
subst 18330 5776 70 18331 18333
subst 18320 18321 77 18328 18334
* 5 113
+ 7043 59
= 18336 18337
spec 73 17 12638
spec 18338 5 18339
subst 18317 18318 77 18335 18340
* 18312 1
* 1 18312
= 18342 18343
spec 66 18 1783
spec 18344 1 18345
subst 18314 18315 77 18341 18346
gen 18347
gen 18348
gen 18349
mp 81 18311 18350
intro 18351
* 17 17462
* 17 193
+ 69 18354
= 18353 18355
imp 72 18356
all 18357
* 5 2367
+ 59 2508
= 18359 18360
ind 72
* 17 2369
= 18363 1
= 69 1
+ 59 0
+ 69 0
= 18367 1672
refl 18366
law 18369
subst 18368 0 2508 18259 18370
= 1 18367
add0 59
law 18373
subst 18372 18366 59 18374 18370
subst 18365 18366 18360 18371 18375
= 18363 70
refl 18359
law 18378
subst 18377 2367 1 2373 18379
subst 18364 59 18360 18376 18380
mp 18361 18362 18381
* 112 17476
= 18383 1
* 17 9
s 18
* 112 18386
= 18387 1
+ 68 17
* 112 18
+ 18390 112
= 18391 1
+ 71 17
+ 348 148
+ 18394 112
= 18395 1
+ 70 17
+ 69 18397
+ 148 112
+ 348 18399
+ 348 1
= 18400 18401
* 112 6
= 1 18403
mulS 17 1
law 18405
refl 18354
law 18407
subst 18404 18354 18397 18406 18408
refl 18398
law 18410
subst 18402 18397 18354 18409 18411
+ 18394 1
+ 348 2521
= 18413 18414
+ 721 5
+ 18416 1
+ 721 8
= 18417 18418
all 18419
spec 23 69 1783
spec 18420 70 18421
spec 18415 17 18422
subst 18396 18398 18355 18412 18423
= 18391 2293
refl 18389
law 18426
subst 18425 68 71 1783 18427
subst 18392 18393 18355 18424 18428
mulS 17 8
law 18430
subst 18388 18389 18355 18429 18431
= 18383 238
addS 5 1
law 18434
refl 18353
law 18436
subst 18433 17462 9 18435 18437
subst 18384 18385 18355 18432 18438
intro 18439
gen 18440
mp 18358 18382 18441
gen 18442
gen 18443
mp 75 18352 18444
intro 18445
= 18236 16511
imp 65 18447
all 18448
= 18242 48
ind 65
= 2508 1
* 0 5
= 1 18453
spec 49 1 1783
refl 48
law 18456
subst 18454 48 0 18455 18457
subst 18452 0 48 18458 18251
mp 18450 18451 18459
= 18279 1
= 18276 1
+ 64 5
* 6 17
= 1 18464
spec 62 1 1783
spec 61 5 18466
refl 16511
law 18468
subst 18465 16511 18463 18467 18469
= 18276 42
refl 18274
law 18472
subst 18471 59 64 1783 18473
subst 18462 18463 16511 18470 18474
subst 18461 18274 16511 18475 18282
intro 18476
gen 18477
mp 18449 18460 18478
gen 18479
mp 67 18446 18480
intro 18481
* 6 193
+ 18236 193
= 18483 18484
imp 61 18485
all 18486
+ 18242 0
= 16634 18488
ind 61
= 16638 1
+ 2508 0
= 1 18492
add0 18242
law 18494
refl 18488
law 18496
subst 18493 18488 18242 18495 18497
subst 2563 18242 18488 18498 18254
subst 18491 0 18488 18499 16642
mp 18489 18490 18500
* 168 6
= 18502 1
+ 9979 168
= 18504 1
+ 60 6
+ 69 5
+ 18507 168
= 18508 1
+ 60 5
s 18510
+ 18507 17
s 18512
= 18513 1
+ 18274 1
s 18515
+ 18276 5
s 18517
= 18518 1
+ 18274 193
+ 18276 6
= 18521 17464
refl 18520
law 18523
subst 18522 18274 18236 18285 18524
= 1 18521
addS 18274 1
law 18527
subst 18526 18520 18516 18528 18524
subst 18519 18520 18484 18525 18529
= 18513 193
+ 18507 1
+ 1672 5
= 18532 18533
+ 445 1
+ 18401 5
= 18535 18536
all 18537
spec 29 59 1783
spec 18538 1 18539
spec 18534 5 18540
refl 18511
law 18542
subst 18531 18510 18515 18541 18543
subst 18514 18516 18484 18530 18544
addS 60 5
law 18546
subst 18509 18511 18484 18545 18547
= 18504 17468
subst 18549 58 60 1783 16762
subst 18505 18506 18484 18548 18550
mulS 6 1
law 18552
subst 18503 16760 18484 18551 18553
intro 18554
gen 18555
mp 18487 18501 18556
gen 18557
mp 63 18482 18558
intro 18559
* 51 193
= 18561 193
imp 56 18562
all 18563
* 51 0
= 18565 0
ind 56
mul0 51
law 18568
mp 18566 18567 18569
* 51 6
= 18571 1
+ 55 51
+ 1002 51
= 18574 1
+ 55 0
s 18576
+ 1002 0
s 18578
= 18579 1
s 55
= 1003 193
refl 18581
law 18583
subst 18582 55 1 1783 18584
= 18579 193
add0 55
law 18587
refl 18577
law 18589
subst 18586 18576 55 18588 18590
subst 18580 18581 193 18585 18591
addS 55 0
law 18593
subst 18575 18577 193 18592 18594
mulS 51 1
law 18596
subst 18572 18573 193 18595 18597
intro 18598
gen 18599
mp 18564 18570 18600
mp 57 18560 18601
intro 18602
= 12585 1
+ 18242 1
+ 2508 5
= 18606 1
= 18606 13
refl 18605
law 18609
subst 18608 18242 0 18251 18610
subst 18607 2 1 18222 18611
mulS 1 0
law 18613
subst 18604 18605 1 18612 18614
gen 18615
mp 54 18603 18616
intro 18617
* 0 193
= 18619 0
imp 49 18620
all 18621
* 0 0
= 18623 0
ind 49
mul0 0
law 18626
mp 18624 18625 18627
* 0 6
= 18629 1
+ 48 0
+ 18453 0
= 18632 1
add0 48
law 18634
subst 18633 48 0 1783 18635
mulS 0 1
law 18637
subst 18630 18631 0 18636 18638
intro 18639
gen 18640
mp 18622 18628 18641
mp 50 18618 18642
intro 18643
= 113 25
imp 18645 5643
= 128 8
imp 18647 9723
all 18648
spec 40 17 1783
spec 18649 5 18650
spec 18646 1 18651
= 135 1
= 17524 1
spec 14 5 2362
subst 18654 13 8 18655 1783
subst 18653 42 8 18656 17560
mp 36 18652 18657
intro 18658
gen 18659
gen 18660
gen 18661
mp 47 18644 18662
intro 18663
+ 17 193
= 18665 17462
imp 18666 37
imp 38 18667
all 18668
= 2369 2367
imp 18670 104
ind 38
subst 18202 2367 1 2373 1783
subst 738 2369 1 18673 17481
intro 18674
mp 18671 18672 18675
= 17519 9
inj 25 8
law 18678
+ 112 6
= 18680 1
subst 18681 17462 9 18435 1783
= 1 18680
addS 17 1
law 18684
refl 18665
law 18686
subst 18683 18665 17519 18685 18687
subst 17522 18665 9 18682 18688
mp 18677 18679 18689
mp 36 1783 18690
intro 18691
intro 18692
gen 18693
mp 18669 18676 18694
gen 18695
gen 18696
mp 41 18664 18697
intro 18698
+ 112 18
= 18700 1
+ 18312 5
= 18702 1
+ 12543 1
+ 17 112
+ 18705 1
= 18706 13244
spec 12498 17 12499
spec 18707 1 18708
= 18702 13
spec 5102 5 5103
refl 19
law 18712
subst 18710 18 12543 18711 18713
subst 18703 18704 31 18709 18714
= 1 18702
+ 18312 1
= 18717 13243
spec 5155 5 5156
spec 18718 1 18719
subst 18716 19 20 18720 18713
subst 18701 19 31 18715 18721
gen 18722
gen 18723
gen 18724
mp 35 18699 18725
intro 18726
+ 17 13
+ 135 17
= 1 18729
spec 5155 1 5156
spec 12497 5 18731
refl 26
law 18733
subst 18730 26 18728 18732 18734
= 18700 113
refl 20
law 18737
subst 18736 8 13 2656 18738
subst 18701 18728 26 18735 18739
subst 18703 20 26 18740 18720
gen 18741
gen 18742
gen 18743
mp 30 18727 18744
intro 18745
+ 18 193
+ 17 17462
= 18747 18748
imp 21 18749
all 18750
+ 8 0
+ 5 2367
= 18752 18753
ind 21
+ 18 0
= 18756 1
= 18 25
= 1 2369
refl 2367
law 18760
subst 18759 2367 1 2373 18761
refl 8
law 18763
subst 18758 1 2367 18762 18764
add0 8
law 18766
subst 18757 8 18753 18765 18767
mp 18754 18755 18768
+ 18312 6
= 18770 1
s 19
s 18702
= 18773 1
s 20
s 18700
= 18776 1
+ 17 9
+ 112 18386
= 18779 113
= 1 17476
subst 18781 17462 9 18435 17492
refl 18778
law 18783
subst 18780 9 17462 18782 18784
= 1 18779
addS 17 8
law 18787
subst 18786 18778 18775 18788 18784
subst 18777 18778 18748 18785 18789
= 18773 193
refl 18772
law 18792
subst 18791 19 20 1783 18793
subst 18774 18775 18748 18790 18794
addS 18 1
law 18796
subst 18771 18772 18748 18795 18797
intro 18798
gen 18799
mp 18751 18769 18800
gen 18801
gen 18802
mp 24 18746 18803
intro 18804
= 17462 2620
imp 14 18806
all 18807
= 2367 2
ind 14
+ 0 5
= 1 18811
refl 2
law 18813
subst 18812 2 1 18222 18814
subst 18200 1 2 18815 2373
mp 18809 18810 18816
= 18386 1
s 13
= 1 2623
spec 11 1 1783
spec 10 5 18821
subst 18820 2620 18819 18822 2697
= 18386 193
refl 9
law 18825
subst 18824 8 13 1783 18826
subst 18818 18819 2620 18823 18827
subst 17477 9 2620 18828 18435
intro 18829
gen 18830
mp 18808 18817 18831
gen 18832
mp 16 18805 18833
intro 18834
+ 6 193
s 17462
= 18836 18837
imp 10 18838
all 18839
+ 193 0
= 18841 2368
ind 10
+ 6 0
= 18844 1
subst 17415 1 2367 18762 17438
add0 193
law 18847
subst 18845 193 2368 18846 18848
mp 18842 18843 18849
+ 168 6
= 18851 1
s 7
s 2646
= 18854 1
s 9
s 18386
= 18857 193
refl 18856
law 18859
subst 18858 9 17462 18782 18860
= 18854 193
refl 18853
law 18863
subst 18862 7 9 1783 18864
subst 18855 18856 18837 18861 18865
addS 6 1
law 18867
subst 18852 18853 18837 18866 18868
intro 18869
gen 18870
mp 18840 18850 18871
gen 18872
mp 12 18835 18873
intro 18874
+ 0 193
= 18876 193
imp 3 18877
all 18878
+ 0 0
= 18880 0
ind 3
add0 0
law 18883
mp 18881 18882 18884
+ 0 6
= 18886 1
s 2
s 18811
= 18889 193
refl 18888
law 18891
subst 18890 2 1 1783 18892
addS 0 1
law 18894
subst 18887 18888 193 18893 18895
intro 18896
gen 18897
mp 18879 18885 18898
mp 4 18875 18899"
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 7
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 11
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 1
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 1 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 7 result9
    (link Peanis.Theory.pa target part9.rest 11 result10
    (link Peanis.Theory.pa target part10.rest 1 result11 bodyOk))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ 0) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ 0) * n3))) + n7)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n10) * n1))) + n11)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((((((n5 = 0) → (n12 = ((n11 * n11) + n6))) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n5) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n5) → False)) → False) → (((∀ n13 : Nat, ((((n5 * n13) + n12) = ((n11 * n11) + n6)) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n1))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n10) * n3))) + n11)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((((((n5 = 0) → (n12 = ((n11 * n11) + n6))) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n5) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n5) → False)) → False) → (((∀ n13 : Nat, ((((n5 * n13) + n12) = ((n11 * n11) + n6)) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n3))) → False)) → False) → (((∀ n13 : Nat, ((n2 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n3))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n4) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n4) * n3))) + n9)) → False)) → False) → False)) → False) → (n8 = n9))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (n5 * (Nat.succ (Nat.succ 0)))) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ n1)) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + (Nat.succ n1))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (n5 * (Nat.succ (Nat.succ 0)))) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ n1)) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + (Nat.succ n1))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n1 = 0) → (n2 = n0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, ((((n1 * n3) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((n1 = 0) → (n2 = n0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, ((((n1 * n4) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n1) → False)) → False) → (((Nat.succ n2) + n3) = n1)) → ((((∀ n4 : Nat, (((n1 + n4) = (Nat.succ n2)) → False)) → False) → (n3 = 0)) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n1 = 0) → (n2 = n0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, ((((n1 * n3) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (n2 = n0)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n1) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (n0 * n0)) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (n0 * n0)) → False)) → False) → (((Nat.succ (Nat.succ 0)) + n2) = (n0 * n0))) → ((((∀ n6 : Nat, ((((n0 * n0) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → (n2 = 0)) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n1) → False)) → False) → (((Nat.succ (Nat.succ 0)) + n3) = n1)) → ((((∀ n6 : Nat, (((n1 + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → (n3 = 0)) → False)) → False) → (((((n1 = 0) → (n4 = n2)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n1) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n1) → False)) → False) → (((∀ n6 : Nat, ((((n1 * n6) + n4) = n2) → False)) → False) → False)) → False)) → False)) → False) → (((((n1 = 0) → (n5 = ((n0 * n0) + n3))) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n1) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n1) → False)) → False) → (((∀ n6 : Nat, ((((n1 * n6) + n5) = ((n0 * n0) + n3)) → False)) → False) → False)) → False)) → False)) → False) → (n4 = n5))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ 0) * n1))) + n7)))) → (((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ 0) * n3))) + n7)))) → ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n10) * n1))) + n11)))) → (∃ n12 : Nat, ((((n5 = 0) → (n12 = ((n11 * n11) + n6))) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n5)) → ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n5)) ∧ (∃ n13 : Nat, (((n5 * n13) + n12) = ((n11 * n11) + n6)))))) ∧ ((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n1))) + n12)))))))))) → ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n10) * n3))) + n11)))) → (∃ n12 : Nat, ((((n5 = 0) → (n12 = ((n11 * n11) + n6))) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n5)) → ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n5)) ∧ (∃ n13 : Nat, (((n5 * n13) + n12) = ((n11 * n11) + n6)))))) ∧ ((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n3)))) ∧ (∃ n13 : Nat, (n2 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n3))) + n12)))))))))) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n4) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n4) * n3))) + n9)))) → (n8 = n9))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ (n5 * (Nat.succ (Nat.succ 0)))) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ n1)) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + (Nat.succ n1))))))))) → ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → (∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ (n5 * (Nat.succ (Nat.succ 0)))) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ n1)) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + (Nat.succ n1))))))))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → (∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n1 = 0) → (n2 = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) ∧ (∃ n3 : Nat, (((n1 * n3) + n2) = n0))))) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = n1))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n1 = 0) → (n2 = n0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = n1)) ∧ (∃ n4 : Nat, (((n1 * n4) + n2) = n0))))) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → ((((∃ n4 : Nat, (((Nat.succ n2) + n4) = n1)) → (((Nat.succ n2) + n3) = n1)) ∧ ((∃ n4 : Nat, ((n1 + n4) = (Nat.succ n2))) → (n3 = 0))) → (∃ n4 : Nat, (((Nat.succ n3) + n4) = n1))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n1 = 0) → (n2 = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) ∧ (∃ n3 : Nat, (((n1 * n3) + n2) = n0))))) → ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (n2 = n0)))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n1)) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (n0 * n0))) → ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (n0 * n0))) → (((Nat.succ (Nat.succ 0)) + n2) = (n0 * n0))) ∧ ((∃ n6 : Nat, (((n0 * n0) + n6) = (Nat.succ (Nat.succ 0)))) → (n2 = 0))) → ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n1)) → (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ ((∃ n6 : Nat, ((n1 + n6) = (Nat.succ (Nat.succ 0)))) → (n3 = 0))) → ((((n1 = 0) → (n4 = n2)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n1)) → ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n1)) ∧ (∃ n6 : Nat, (((n1 * n6) + n4) = n2))))) → ((((n1 = 0) → (n5 = ((n0 * n0) + n3))) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n1)) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n1)) ∧ (∃ n6 : Nat, (((n1 * n6) + n5) = ((n0 * n0) + n3)))))) → (n4 = n5)))))))))))))))))))) :=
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
