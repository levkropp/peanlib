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
s 83
* 84 2
= 85 6
imp 86 10
all 87
imp 88 10
imp 89 10
+ 84 2
= 91 6
imp 92 10
all 93
imp 94 10
s 84
= 32 96
imp 97 10
all 98
imp 99 10
* 6 2
= 101 14
imp 102 10
all 103
imp 104 10
imp 105 10
imp 100 106
imp 95 107
all 108
imp 90 109
all 110
= 91 84
imp 112 10
all 113
imp 114 10
= 32 84
imp 116 10
all 117
imp 118 10
imp 119 106
imp 95 120
all 121
imp 122 10
imp 89 123
imp 124 10
imp 125 10
imp 115 126
imp 127 10
imp 89 128
all 129
* 84 14
+ 131 83
= 32 132
imp 133 10
all 134
imp 135 10
= 101 0
imp 137 10
all 138
imp 139 10
imp 140 10
imp 136 141
imp 95 142
all 143
* 84 6
+ 145 83
* 146 2
= 147 14
imp 148 10
all 149
imp 150 10
imp 151 10
= 85 14
imp 153 10
all 154
imp 155 10
imp 156 10
s 132
s 158
= 32 159
imp 160 10
all 161
imp 162 10
imp 163 141
imp 95 164
all 165
imp 157 166
imp 152 167
imp 144 168
all 169
all 170
= 91 14
imp 172 10
all 173
imp 174 10
* 6 6
= 25 176
imp 177 10
all 178
imp 179 10
= 32 14
imp 181 10
all 182
imp 183 10
imp 184 141
imp 95 185
all 186
* 14 2
= 188 14
imp 189 10
all 190
imp 191 10
= 32 0
imp 193 10
all 194
imp 195 10
imp 196 141
imp 95 197
all 198
imp 199 10
imp 192 200
imp 201 10
imp 202 10
imp 175 203
imp 204 10
imp 187 205
imp 180 206
imp 95 207
imp 175 208
all 209
all 210
imp 187 10
imp 105 212
imp 213 10
imp 214 10
imp 95 215
imp 216 10
= 2 83
imp 218 10
= 2 6
imp 219 220
imp 105 221
all 222
imp 223 10
imp 95 224
imp 225 10
imp 217 226
all 227
all 228
imp 229 10
imp 211 230
imp 231 10
imp 232 10
imp 171 233
imp 234 10
imp 235 10
imp 130 236
imp 237 10
imp 238 10
imp 111 239
imp 240 10
= 91 0
imp 242 10
all 243
imp 244 10
* 83 6
s 246
= 91 247
imp 248 10
all 249
imp 250 10
* 2 247
+ 252 83
= 14 253
imp 254 10
all 255
imp 256 10
imp 257 10
imp 251 258
imp 259 10
= 25 33
imp 261 10
all 262
imp 263 10
* 6 84
s 265
+ 266 2
s 24
* 268 0
s 269
= 267 270
imp 271 10
all 272
imp 273 10
* 2 270
+ 275 265
= 4 276
imp 277 10
all 278
imp 279 10
imp 280 10
imp 274 281
imp 282 10
imp 64 283
imp 264 284
all 285
all 286
s 5
+ 288 2
v n5
s 290
* 291 6
s 292
= 289 293
imp 294 10
all 295
imp 296 10
* 2 293
+ 298 5
= 14 299
imp 300 10
all 301
imp 302 10
imp 303 10
imp 297 304
imp 305 10
imp 306 10
imp 287 307
imp 308 10
imp 309 10
imp 260 310
imp 311 10
imp 312 10
all 313
imp 314 10
imp 315 10
all 316
imp 317 10
= 6 83
imp 319 218
imp 319 10
imp 321 217
imp 322 10
imp 320 323
imp 324 10
+ 96 2
= 326 6
imp 327 10
all 328
imp 329 10
imp 325 330
imp 318 331
imp 245 332
all 333
all 334
all 335
= 14 83
imp 337 319
imp 337 10
= 188 0
imp 340 10
all 341
imp 342 10
= 101 4
imp 344 10
all 345
imp 346 10
imp 347 10
imp 196 348
imp 95 349
all 350
imp 351 10
imp 343 352
imp 353 10
imp 354 10
imp 175 355
imp 356 10
imp 339 357
imp 358 10
imp 338 359
imp 360 10
= 6 82
= 2 14
imp 362 363
+ 83 2
= 365 14
imp 366 10
all 367
imp 368 10
+ 188 6
= 370 0
imp 371 10
all 372
imp 373 10
imp 374 10
imp 184 375
imp 376 10
imp 369 377
imp 378 10
imp 364 379
imp 380 10
= 2 82
imp 381 382
imp 361 383
all 384
all 385
all 386
imp 387 10
imp 336 388
imp 389 10
imp 390 10
imp 241 391
imp 392 10
imp 393 10
imp 81 394
imp 395 10"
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
s 51
* 727 1
= 728 5
imp 729 89
all 730
imp 731 89
imp 732 89
+ 727 1
= 734 5
imp 735 89
all 736
imp 737 89
s 727
= 7 739
imp 740 89
all 741
imp 742 89
imp 278 89
imp 743 744
imp 738 745
all 746
imp 733 747
all 748
= 734 727
imp 750 89
all 751
imp 752 89
= 7 727
imp 754 89
all 755
imp 756 89
imp 757 744
imp 738 758
all 759
imp 760 89
imp 732 761
imp 762 89
imp 763 89
imp 753 764
imp 765 89
imp 732 766
all 767
= 70 5
imp 769 89
all 770
imp 771 89
= 248 5
imp 773 89
all 774
imp 775 89
imp 772 776
imp 252 777
all 778
all 779
all 780
imp 196 89
imp 782 214
all 783
all 784
* 727 17
+ 786 51
= 7 787
imp 788 89
all 789
imp 790 89
imp 426 89
imp 791 792
imp 738 793
all 794
* 727 5
+ 796 51
* 797 1
= 798 17
imp 799 89
all 800
imp 801 89
imp 802 89
= 728 17
imp 804 89
all 805
imp 806 89
imp 807 89
s 787
s 809
= 7 810
imp 811 89
all 812
imp 813 89
imp 814 792
imp 738 815
all 816
imp 808 817
imp 803 818
imp 795 819
all 820
all 821
= 5 51
imp 823 89
= 1 51
imp 825 89
= 1 5
imp 826 827
imp 278 828
all 829
imp 830 89
imp 738 831
imp 832 89
imp 833 89
imp 197 834
imp 824 835
imp 772 836
all 837
all 838
= 734 17
imp 840 89
all 841
imp 842 89
imp 196 834
imp 843 844
imp 772 845
all 846
all 847
* 0 0
+ 849 1
= 850 0
imp 851 89
all 852
imp 853 89
* 51 51
= 226 855
imp 856 89
all 857
imp 858 89
imp 859 89
imp 854 860
imp 861 89
s 349
+ 863 1
* 6 6
= 864 865
imp 866 89
all 867
imp 868 89
all 869
+ 349 1
= 871 349
imp 872 89
all 873
imp 874 89
imp 869 89
imp 875 876
imp 877 89
all 878
= 871 17
imp 880 89
all 881
imp 882 89
= 179 865
imp 884 89
all 885
imp 886 89
imp 887 89
imp 883 888
imp 889 89
= 871 293
imp 891 89
all 892
imp 893 89
s 293
+ 895 1
= 896 865
imp 897 89
all 898
imp 899 89
imp 900 89
imp 894 901
imp 902 89
imp 903 89
all 904
imp 905 89
imp 890 906
all 907
all 908
imp 890 89
all 910
imp 911 89
all 912
= 572 122
imp 914 89
all 915
imp 916 89
s 156
+ 918 1
= 919 158
imp 920 89
all 921
imp 922 89
imp 118 923
imp 235 924
imp 917 925
all 926
all 927
all 928
all 929
= 7 349
imp 931 89
all 932
imp 933 89
imp 738 934
all 935
imp 890 389
imp 843 937
all 938
all 939
all 937
imp 738 941
all 942
imp 827 89
imp 944 89
imp 826 945
imp 946 89
imp 947 89
imp 278 948
imp 949 89
imp 950 89
all 951
imp 952 89
imp 834 953
imp 738 954
all 955
= 48 5
imp 957 89
all 958
imp 959 89
imp 960 201
all 961
= 5 0
imp 963 89
imp 202 964
imp 772 965
all 966
all 967
imp 202 118
imp 772 969
all 970
all 971
imp 389 89
imp 738 973
imp 974 89
imp 975 89
imp 278 976
imp 977 89
imp 978 89
all 979
imp 980 89
imp 834 981
imp 738 982
all 983
* 17 17
+ 985 1
= 986 122
imp 987 89
all 988
imp 989 89
= 871 122
imp 991 89
all 992
imp 993 89
= 675 865
imp 995 89
all 996
imp 997 89
imp 998 89
imp 994 999
imp 1000 89
imp 1001 118
imp 990 1002
all 1003
all 1004
all 1005
all 1002
imp 1007 744
imp 738 1008
all 1009
imp 1010 89
imp 738 1011
imp 1012 89
imp 833 1013
imp 1013 833
imp 1015 89
imp 1014 1016
imp 1017 89
all 1018
imp 214 792
imp 738 1020
all 1021
= 1 17
imp 826 1023
imp 426 1024
all 1025
imp 1026 89
imp 843 1027
imp 1028 89
imp 1022 1029
imp 887 1030
imp 843 1031
all 1032
all 1033
= 179 349
imp 1035 89
all 1036
imp 1037 89
imp 389 792
imp 738 1039
all 1040
imp 1041 1029
imp 1038 1042
imp 738 1043
imp 843 1044
all 1045
all 1046
= 70 17
imp 1048 89
all 1049
imp 1050 89
imp 433 792
imp 738 1052
all 1053
imp 1054 89
imp 1051 1055
imp 1056 89
imp 1057 89
imp 843 1058
imp 1059 89
imp 1041 1060
imp 1038 1061
imp 738 1062
imp 843 1063
all 1064
all 1065
imp 389 744
imp 738 1067
all 1068
imp 1069 89
imp 738 1070
imp 1071 89
imp 833 1072
imp 1072 833
imp 1074 89
imp 1073 1075
imp 1076 89
all 1077
imp 1041 89
imp 278 1079
imp 1080 89
imp 1081 89
imp 738 1082
imp 1083 89
imp 1084 833
all 1085
all 1086
imp 1087 89
imp 1066 1088
imp 1089 89
imp 1090 89
imp 822 1091
imp 1092 89
imp 1093 89
imp 768 1094
imp 1095 89
imp 1096 89
imp 749 1097
imp 1098 89
* 51 5
s 1100
= 734 1101
imp 1102 89
all 1103
imp 1104 89
* 1 1101
+ 1106 51
= 17 1107
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
imp 1105 1112
imp 1113 89
= 179 0
imp 1115 89
all 1116
imp 1117 89
* 5 374
s 1119
+ 1120 1
s 178
* 1122 122
s 1123
= 1121 1124
imp 1125 89
all 1126
imp 1127 89
* 1 1124
+ 1129 1119
= 137 1130
imp 1131 89
all 1132
imp 1133 89
imp 1134 89
imp 1128 1135
imp 1136 89
imp 335 1137
imp 1118 1138
all 1139
all 1140
imp 1114 89
imp 1141 1142
imp 1143 89
imp 1144 89
imp 1114 1145
imp 1146 89
imp 1147 89
all 1148
imp 1149 89
imp 1150 89
all 1151
imp 1152 89
all 1153
* 178 700
s 1155
= 7 1156
imp 1157 89
all 1158
imp 1159 89
v n9
* 1 1156
+ 1162 5
= 1161 1163
imp 1164 89
all 1165
imp 1166 89
imp 1167 89
imp 1160 1168
imp 1169 89
imp 1170 538
imp 521 1171
all 1172
all 1173
= 179 122
imp 1175 89
all 1176
imp 1177 89
= 374 653
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
imp 651 1183
imp 1184 89
imp 1185 538
imp 1178 1186
imp 1174 1187
all 1188
all 1189
all 1190
all 1191
all 1192
all 1193
all 1194
* 5 529
s 1196
+ 1197 1
= 1198 1124
imp 1199 89
all 1200
imp 1201 89
+ 1129 1196
= 137 1203
imp 1204 89
all 1205
imp 1206 89
imp 1207 89
imp 1202 1208
imp 1209 89
imp 335 1210
imp 693 1211
all 1212
all 1213
imp 689 89
imp 1214 1215
imp 1216 89
imp 1217 89
imp 1114 1218
imp 1219 89
imp 1220 89
all 1221
imp 1222 89
imp 1223 89
all 1224
imp 1225 89
s 522
= 179 1227
imp 1228 89
all 1229
imp 1230 89
imp 1231 1211
all 1232
all 1233
* 122 374
s 1235
+ 1236 1
s 571
* 1238 5
s 1239
= 1237 1240
imp 1241 89
all 1242
imp 1243 89
* 1 1240
+ 1245 1235
= 17 1246
imp 1247 89
all 1248
imp 1249 89
imp 1250 89
imp 1244 1251
imp 1252 89
imp 1253 89
imp 1234 1254
imp 1255 89
imp 1256 89
imp 1114 1257
imp 1258 89
imp 1259 89
all 1260
imp 1261 89
imp 1262 89
all 1263
imp 1264 89
imp 1226 1265
all 1266
all 1267
all 1268
imp 1226 89
all 1270
imp 1271 89
all 1272
all 1273
* 5 522
s 1275
+ 1276 1
= 1277 1124
imp 1278 89
all 1279
imp 1280 89
+ 1129 1275
= 137 1282
imp 1283 89
all 1284
imp 1285 89
imp 1286 89
imp 1281 1287
imp 1288 89
imp 335 1289
imp 1118 1290
all 1291
all 1292
= 675 1101
imp 1294 89
all 1295
imp 1296 89
+ 1106 122
= 17 1298
imp 1299 89
all 1300
imp 1301 89
imp 1302 89
imp 1297 1303
imp 1304 89
imp 1305 89
imp 1293 1306
imp 1307 89
imp 1308 89
imp 1114 1309
imp 1310 89
imp 1311 89
all 1312
imp 1313 89
imp 1314 89
all 1315
imp 1316 89
imp 1317 825
all 1318
all 1319
= 675 1240
imp 1321 89
all 1322
imp 1323 89
+ 1245 122
= 17 1325
imp 1326 89
all 1327
imp 1328 89
imp 1329 89
imp 1324 1330
imp 1331 89
imp 1332 89
imp 1234 1333
imp 1334 89
imp 1335 89
imp 1114 1336
imp 1337 89
imp 1338 89
all 1339
imp 1340 89
imp 1341 89
all 1342
imp 1343 89
= 179 529
imp 1345 89
all 1346
imp 1347 89
* 5 700
s 1349
+ 1350 1
= 1351 1124
imp 1352 89
all 1353
imp 1354 89
+ 1129 1349
= 137 1356
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
imp 1355 1361
imp 1362 89
imp 335 1363
imp 1348 1364
all 1365
all 1366
* 573 5
s 1368
= 675 1369
imp 1370 89
all 1371
imp 1372 89
* 1 1369
+ 1374 122
= 17 1375
imp 1376 89
all 1377
imp 1378 89
imp 1379 89
imp 1373 1380
imp 1381 89
imp 1382 89
imp 1367 1383
imp 1384 89
imp 1385 89
imp 1114 1386
imp 1387 89
imp 1388 89
all 1389
imp 1390 89
imp 1391 89
all 1392
imp 1393 89
* 1 122
= 5 1395
imp 1396 89
imp 1394 1397
imp 1398 89
imp 1399 89
all 1400
imp 1401 89
imp 1344 1402
all 1403
all 1404
all 1405
= 572 1369
imp 1407 89
all 1408
imp 1409 89
+ 1374 137
= 17 1411
imp 1412 89
all 1413
imp 1414 89
imp 1415 89
imp 1410 1416
imp 1417 89
imp 1418 89
imp 1367 1419
imp 1420 89
imp 1421 89
imp 1114 1422
imp 1423 89
imp 1424 89
all 1425
imp 1426 89
imp 1427 89
all 1428
imp 1429 89
imp 1394 114
imp 1430 1431
all 1432
all 1433
all 1434
all 1435
* 5 1161
s 1437
+ 1438 1
= 1439 1124
imp 1440 89
all 1441
imp 1442 89
+ 1129 1437
= 137 1444
imp 1445 89
all 1446
imp 1447 89
imp 1448 89
imp 1443 1449
imp 1450 89
imp 335 1451
imp 693 1452
all 1453
all 1454
imp 1455 1215
imp 1456 89
imp 1457 89
imp 1114 1458
imp 1459 89
imp 1460 89
all 1461
imp 1462 89
imp 1463 89
all 1464
imp 1465 89
+ 700 522
= 179 1467
imp 1468 89
all 1469
imp 1470 89
imp 1471 1452
all 1472
all 1473
* 374 122
s 1475
+ 1476 1
+ 522 137
s 1478
* 1479 5
s 1480
= 1477 1481
imp 1482 89
all 1483
imp 1484 89
* 1 1481
+ 1486 1475
= 17 1487
imp 1488 89
all 1489
imp 1490 89
imp 1491 89
imp 1485 1492
imp 1493 89
imp 1494 89
imp 1474 1495
imp 1496 89
imp 1497 89
imp 1114 1498
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
imp 1503 89
all 1504
imp 1505 89
imp 1466 1506
all 1507
all 1508
imp 1226 1509
all 1510
all 1511
all 1512
= 179 700
imp 1514 89
all 1515
imp 1516 89
imp 1517 1452
all 1518
all 1519
* 1227 5
s 1521
= 572 1522
imp 1523 89
all 1524
imp 1525 89
* 1 1522
+ 1527 137
= 17 1528
imp 1529 89
all 1530
imp 1531 89
imp 1532 89
imp 1526 1533
imp 1534 89
imp 1535 89
imp 1520 1536
imp 1537 89
imp 1538 89
imp 1114 1539
imp 1540 89
imp 1541 89
all 1542
imp 1543 89
imp 1544 89
all 1545
imp 1546 89
imp 1348 1452
all 1548
all 1549
imp 1550 1383
imp 1551 89
imp 1552 89
imp 1114 1553
imp 1554 89
imp 1555 89
all 1556
imp 1557 89
imp 1558 89
all 1559
imp 1560 89
imp 1561 772
imp 1547 1562
imp 142 1563
all 1564
all 1565
all 1566
all 1567
all 1568
imp 1226 239
all 1570
all 1571
imp 239 1572
all 1573
= 226 374
imp 1575 89
all 1576
imp 1577 89
imp 1561 118
imp 1547 1579
imp 142 1580
imp 1578 1581
all 1582
all 1583
all 1584
all 1585
all 1586
* 5 727
s 1588
+ 1589 1
= 1590 1124
imp 1591 89
all 1592
imp 1593 89
+ 1129 1588
= 137 1595
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
imp 1594 1600
imp 1601 89
imp 335 1602
imp 1517 1603
all 1604
all 1605
+ 1238 1
= 1607 1522
imp 1608 89
all 1609
imp 1610 89
+ 1527 571
= 17 1612
imp 1613 89
all 1614
imp 1615 89
imp 1616 89
imp 1611 1617
imp 1618 89
imp 1619 89
imp 1606 1620
imp 1621 89
imp 1622 89
imp 1114 1623
imp 1624 89
imp 1625 89
all 1626
imp 1627 89
imp 1628 89
all 1629
imp 1630 89
imp 1348 1603
all 1632
all 1633
= 896 1369
imp 1635 89
all 1636
imp 1637 89
+ 1374 293
= 17 1639
imp 1640 89
all 1641
imp 1642 89
imp 1643 89
imp 1638 1644
imp 1645 89
imp 1646 89
imp 1634 1647
imp 1648 89
imp 1649 89
imp 1114 1650
imp 1651 89
imp 1652 89
all 1653
imp 1654 89
imp 1655 89
all 1656
imp 1657 89
imp 1658 118
imp 1631 1659
imp 142 1660
all 1661
all 1662
all 1663
all 1664
= 734 374
imp 1666 89
all 1667
imp 1668 89
imp 1561 196
imp 1547 1670
imp 917 1671
imp 1669 1672
all 1673
all 1674
all 1675
all 1676
all 1677
imp 1658 196
imp 1631 1679
imp 917 1680
all 1681
all 1682
all 1683
all 1684
imp 196 917
imp 917 196
imp 1687 89
imp 1686 1688
imp 1689 89
imp 1658 1690
imp 1631 1691
all 1692
all 1693
all 1694
all 1695
= 179 51
imp 1697 89
all 1698
imp 1699 89
imp 1700 1138
all 1701
all 1702
s 796
= 675 1704
imp 1705 89
all 1706
imp 1707 89
* 1 1704
+ 1709 122
= 17 1710
imp 1711 89
all 1712
imp 1713 89
imp 1714 89
imp 1708 1715
imp 1716 89
imp 1717 89
imp 1703 1718
imp 1719 89
imp 1720 89
imp 1114 1721
imp 1722 89
imp 1723 89
all 1724
imp 1725 89
imp 1726 89
all 1727
imp 1728 89
all 1729
imp 693 1603
all 1731
all 1732
= 896 676
imp 1734 89
all 1735
imp 1736 89
+ 681 293
= 17 1738
imp 1739 89
all 1740
imp 1741 89
imp 1742 89
imp 1737 1743
imp 1744 89
imp 1745 89
imp 1733 1746
imp 1747 89
imp 1748 89
imp 1114 1749
imp 1750 89
imp 1751 89
all 1752
imp 1753 89
imp 1754 89
all 1755
imp 1756 89
imp 738 843
imp 843 738
imp 1759 89
imp 1758 1760
imp 1761 89
imp 1757 1762
all 1763
all 1764
+ 69 1
= 1766 122
imp 1767 89
imp 433 1768
imp 1769 89
imp 1770 89
all 1771
imp 1772 89
imp 1773 89
all 1774
imp 1775 89
imp 239 1776
all 1777
all 1778
= 17 0
imp 1780 963
= 7 137
imp 1782 89
all 1783
imp 1784 89
+ 358 1
= 1786 137
imp 1787 89
imp 1785 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 503 1793
imp 1794 89
imp 1781 1795
imp 1796 89
imp 1770 1797
all 1798
all 1799
all 1800
all 1801
imp 963 201
imp 235 1773
imp 1804 89
imp 1803 1805
imp 1806 89
imp 1807 89
all 1808
imp 1809 89
all 1810
all 1811
= 1 122
imp 1780 1813
+ 248 5
= 1815 137
imp 1816 89
all 1817
imp 1818 89
imp 1819 89
imp 433 1820
imp 1821 89
imp 503 1822
imp 1823 89
imp 1814 1824
imp 1825 89
imp 1770 1826
all 1827
all 1828
all 1829
all 1830
imp 963 1023
+ 70 5
= 1833 122
imp 1834 89
all 1835
imp 1836 89
imp 1837 89
imp 389 1838
imp 1839 89
imp 235 1840
imp 1841 89
imp 1832 1842
imp 1843 89
imp 1844 89
all 1845
imp 1846 89
all 1847
all 1848
= 727 0
imp 1850 827
= 226 727
imp 1852 89
all 1853
imp 1854 89
+ 728 5
= 1856 17
imp 1857 89
all 1858
imp 1859 89
imp 1860 89
imp 757 1861
imp 1862 89
imp 1855 1863
imp 1864 89
imp 1851 1865
imp 1866 89
imp 202 825
imp 1867 1868
all 1869
all 1870
+ 1 1
= 5 1872
imp 1873 89
all 1874
imp 1875 89
imp 1876 732
imp 732 1876
imp 1878 89
imp 1877 1879
imp 1880 89
all 1881
= 8 0
imp 1883 89
all 1884
imp 1885 89
imp 1886 201
all 1887
= 248 18
imp 1889 89
all 1890
imp 1891 89
imp 1892 776
imp 252 1893
all 1894
all 1895
all 1896
imp 1892 252
imp 776 1898
all 1899
all 1900
all 1901
+ 17 158
+ 0 248
= 1903 1904
imp 1905 89
all 1906
imp 1907 89
imp 1908 89
all 1909
imp 1910 89
imp 1911 772
all 1912
all 1913
* 137 5
+ 122 1915
* 137 1
+ 17 1917
= 1916 1918
imp 1919 89
all 1920
imp 1921 89
imp 1922 89
all 1923
imp 1924 89
+ 17 1915
+ 122 1917
= 1926 1927
imp 1928 89
all 1929
imp 1930 89
imp 1931 89
all 1932
imp 1933 89
imp 1925 1934
all 1935
all 1936
all 1937
= 675 374
imp 1939 89
all 1940
imp 1941 89
* 137 122
+ 1943 17
= 1944 374
imp 1945 89
imp 1942 1946
imp 1947 89
= 7 374
imp 1949 89
all 1950
imp 1951 89
+ 1915 1
= 1953 374
imp 1954 89
imp 1952 1955
imp 1956 89
= 122 5
= 17 1
imp 1959 89
imp 1958 1960
imp 1961 89
imp 1957 1962
imp 1948 1963
all 1964
all 1965
all 1966
all 1967
all 1968
all 1969
imp 1826 1770
imp 1797 1971
imp 503 1972
all 1973
all 1974
all 1975
all 1976
imp 1826 1767
imp 1797 1978
all 1979
all 1980
all 1981
all 1982
+ 137 248
= 1903 1984
imp 1985 89
all 1986
imp 1987 89
imp 1988 89
all 1989
imp 1990 89
imp 1844 1991
all 1992
all 1993
all 1994
+ 17 137
* 374 5
+ 1996 1997
+ 17 122
* 374 1
+ 1999 2000
= 1998 2001
imp 2002 89
all 2003
imp 2004 89
imp 2005 89
all 2006
imp 2007 89
+ 137 1997
+ 122 2000
= 2009 2010
imp 2011 89
all 2012
imp 2013 89
imp 2014 89
all 2015
imp 2016 89
imp 2008 2017
all 2018
all 2019
all 2020
all 2021
imp 2017 2008
all 2023
all 2024
all 2025
all 2026
imp 772 1911
all 2028
all 2029
+ 122 17
+ 2031 1917
= 1916 2032
imp 2033 89
all 2034
imp 2035 89
imp 2036 89
all 2037
imp 2038 89
imp 2039 776
imp 776 2039
imp 2041 89
imp 2040 2042
imp 2043 89
all 2044
all 2045
all 2046
+ 1999 1
= 2048 5
imp 2049 89
all 2050
imp 2051 89
imp 196 2052
imp 1925 2053
all 2054
all 2055
all 2056
+ 5 122
= 179 2058
imp 2059 89
all 2060
imp 2061 89
imp 2062 118
imp 1925 2063
all 2064
all 2065
all 2066
imp 433 114
imp 1178 2068
imp 1925 2069
all 2070
all 2071
all 2072
+ 122 1997
+ 17 2000
= 2074 2075
imp 2076 89
all 2077
imp 2078 89
imp 2079 89
all 2080
imp 2081 89
= 2009 2075
imp 2083 89
all 2084
imp 2085 89
imp 2086 89
all 2087
imp 2088 89
imp 2082 2089
imp 2017 2090
all 2091
all 2092
all 2093
all 2094
+ 17 248
= 1903 2096
imp 2097 89
all 2098
imp 2099 89
imp 2100 89
all 2101
imp 2102 89
all 2103
all 2104
* 0 5
+ 122 2106
+ 17 48
= 2107 2108
imp 2109 89
all 2110
imp 2111 89
imp 2112 89
all 2113
imp 2114 89
imp 2115 114
imp 114 2115
imp 2117 89
imp 2116 2118
imp 2119 89
all 2120
all 2121
= 137 0
= 5 122
imp 2123 2124
+ 2000 17
= 2126 137
imp 2127 89
all 2128
imp 2129 89
imp 2130 89
imp 521 2131
imp 2132 89
imp 1578 2133
imp 2134 89
imp 2125 2135
imp 2136 89
imp 2123 1023
+ 2000 5
= 2139 122
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
imp 1952 2144
imp 2145 89
imp 1578 2146
imp 2147 89
imp 2138 2148
imp 2149 89
* 522 5
+ 374 2151
* 522 1
+ 137 2153
= 2152 2154
imp 2155 89
all 2156
imp 2157 89
imp 2158 89
all 2159
imp 2160 89
imp 2161 114
imp 114 2161
imp 2163 89
imp 2162 2164
imp 2165 89
imp 2150 2166
imp 2137 2167
all 2168
all 2169
all 2170
all 2171
all 2172
imp 1780 2124
+ 248 17
= 2175 137
imp 2176 89
all 2177
imp 2178 89
imp 2179 89
imp 1178 2180
imp 2181 89
imp 503 2182
imp 2183 89
imp 2174 2184
imp 2185 89
imp 1826 114
imp 2186 2187
all 2188
all 2189
all 2190
all 2191
= 1833 0
imp 2193 89
all 2194
imp 2195 89
imp 2196 89
imp 389 2197
imp 2198 89
imp 235 2199
imp 2200 89
imp 1803 2201
imp 2202 89
imp 2203 201
all 2204
all 2205
= 70 122
imp 2207 89
all 2208
imp 2209 89
imp 201 2210
imp 2210 201
imp 2212 89
imp 2211 2213
imp 2214 89
imp 1844 2215
all 2216
all 2217
all 2218
+ 137 69
+ 122 70
= 2220 2221
imp 2222 89
all 2223
imp 2224 89
imp 2225 89
all 2226
imp 2227 89
imp 963 1813
= 1833 137
imp 2230 89
all 2231
imp 2232 89
imp 2233 89
imp 389 2234
imp 2235 89
imp 235 2236
imp 2237 89
imp 2229 2238
imp 2239 89
imp 2240 1023
all 2241
imp 196 2242
imp 2228 2243
all 2244
all 2245
all 2246
imp 1867 201
all 2248
imp 1876 2249
imp 2249 1876
imp 2251 89
imp 2250 2252
imp 2253 89
all 2254
imp 1876 89
imp 1867 825
all 2257
imp 2256 2258
imp 2258 2256
imp 2260 89
imp 2259 2261
imp 2262 89
all 2263
= 728 797
imp 2265 89
all 2266
all 2267
imp 2267 89
imp 2269 89
all 2270
= 797 1872
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
all 2276
+ 728 51
= 5 2278
imp 2279 89
all 2280
imp 2281 89
imp 2256 2282
imp 2282 2256
imp 2284 89
imp 2283 2285
imp 2286 89
all 2287
imp 2282 733
all 2289
= 5 727
imp 2291 89
imp 772 2292
imp 2282 2293
all 2294
all 2295
= 0 2278
imp 2297 89
all 2298
imp 2299 89
imp 2300 89
imp 1118 1603
all 2302
all 2303
= 896 1101
imp 2305 89
all 2306
imp 2307 89
+ 1106 293
= 17 2309
imp 2310 89
all 2311
imp 2312 89
imp 2313 89
imp 2308 2314
imp 2315 89
imp 2316 89
imp 2304 2317
imp 2318 89
imp 2319 89
imp 1114 2320
imp 2321 89
imp 2322 89
all 2323
imp 2324 89
imp 2325 89
all 2326
imp 2327 89
imp 2328 201
all 2329
imp 2282 964
imp 964 2282
imp 2332 89
imp 2331 2333
imp 2334 89
imp 1757 2335
all 2336
all 2337
= 734 122
imp 2339 89
all 2340
imp 2341 89
= 1607 1369
imp 2343 89
all 2344
imp 2345 89
+ 1374 571
= 17 2347
imp 2348 89
all 2349
imp 2350 89
imp 2351 89
imp 2346 2352
imp 2353 89
imp 2354 89
imp 1634 2355
imp 2356 89
imp 2357 89
imp 1114 2358
imp 2359 89
imp 2360 89
all 2361
imp 2362 89
imp 2363 89
all 2364
imp 2365 89
imp 823 825
imp 824 1084
imp 2368 89
imp 2367 2369
imp 2370 89
+ 739 1
= 2372 5
imp 2373 89
all 2374
imp 2375 89
imp 2371 2376
imp 2366 2377
imp 2342 2378
all 2379
all 2380
all 2381
imp 2371 278
all 2383
all 2384
= 17 51
imp 2386 823
imp 2386 89
imp 507 89
imp 433 2389
imp 738 2390
all 2391
imp 2392 89
imp 2210 2393
imp 2394 89
imp 2395 89
imp 843 2396
imp 2397 89
imp 2388 2398
imp 2399 89
imp 2387 2400
imp 2401 89
imp 1844 201
imp 2402 2403
all 2404
all 2405
all 2406
imp 2407 89
imp 2382 2408
imp 2409 89
imp 2410 89
imp 1099 2411
imp 2412 89
hyp
mp 726 2414 2414
mp 1099 2414 2414
mp 2382 2414 2414
mp 2407 2417 2414
intro 2418
mp 2410 2416 2419
intro 2420
mp 2413 2415 2421
intro 2422
intro 2423
= 248 137
imp 2425 89
all 2426
imp 2427 89
imp 201 2428
imp 2428 201
imp 2430 89
imp 2429 2431
imp 2432 89
imp 1826 2433
= 1 137
imp 963 2435
= 1833 374
imp 2437 89
all 2438
imp 2439 89
imp 2440 89
imp 389 2441
imp 2442 89
imp 235 2443
imp 2444 89
imp 2436 2445
imp 2446 89
= 70 374
imp 2448 89
all 2449
imp 2450 89
imp 201 2451
imp 2451 201
imp 2453 89
imp 2452 2454
imp 2455 89
imp 2447 2456
all 2457
spec 2218 17 2414
spec 2458 5 2459
spec 2434 1 2460
mp 1844 2461 2414
mp 2212 2414 2414
intro 2463
intro 2464
mp 2214 2462 2465
intro 2466
dne 2467
= 122 51
imp 2469 825
imp 2469 89
imp 378 89
imp 389 2472
imp 738 2473
all 2474
imp 2475 89
imp 507 2476
imp 2477 89
imp 2478 89
imp 738 2479
imp 2480 89
imp 2471 2481
imp 2482 89
imp 2470 2483
imp 2484 89
imp 2485 507
spec 2384 17 2414
spec 2486 5 2487
mp 2402 2488 2414
mp 2210 2468 2489
intro 2490
intro 2491
gen 2492
gen 2493
gen 2494
mp 2407 2424 2495
intro 2496
mp 2368 2414 2414
intro 2498
intro 2499
mp 2370 2414 2500
intro 2501
dne 2502
mp 824 2503 2414
mp 1081 2414 2414
intro 2505
intro 2506
mp 1083 2504 2507
intro 2508
dne 2509
mp 278 2414 2414
intro 2511
intro 2512
mp 1080 2510 2513
intro 2514
dne 2515
mp 278 2414 2516
intro 2517
= 52 5
spec 276 51 2414
* 5 51
= 2521 1
refl 5
law 2523
subst 1023 5 51 2414 2524
mp 2367 2414 2414
intro 2526
intro 2527
mp 2370 2414 2528
intro 2529
dne 2530
mp 823 2531 2414
subst 114 51 5 2525 2532
spec 53 1 2414
subst 2522 1 5 2533 2534
mp 2519 2520 2535
intro 2536
mp 278 2414 2537
intro 2538
mp 824 2518 2539
intro 2540
dne 2541
intro 2542
gen 2543
gen 2544
mp 2385 2497 2545
intro 2546
= 727 1
imp 2548 89
imp 2549 2376
imp 738 2550
spec 220 727 2414
spec 2551 1 2552
= 734 51
imp 2554 89
all 2555
imp 2556 89
spec 191 51 2414
imp 843 2342
imp 2342 843
imp 2560 89
imp 2559 2561
= 896 1522
imp 2563 89
all 2564
imp 2565 89
+ 1527 293
= 17 2567
imp 2568 89
all 2569
imp 2570 89
imp 2571 89
imp 2566 2572
imp 2573 89
imp 2574 89
imp 1606 2575
imp 2576 89
imp 2577 89
imp 1114 2578
imp 2579 89
imp 2580 89
all 2581
imp 2582 89
imp 2583 89
all 2584
imp 2585 89
= 734 137
imp 2587 89
all 2588
imp 2589 89
imp 738 2590
imp 2590 738
imp 2592 89
imp 2591 2593
imp 2594 89
imp 2586 2595
spec 1764 17 2414
spec 2596 5 2597
mp 2366 2598 2414
mp 2560 2414 2414
intro 2600
intro 2601
mp 2562 2599 2602
intro 2603
dne 2604
mp 2342 2605 2414
subst 738 5 51 2414 2606
mp 2557 2558 2607
intro 2608
mp 824 2503 2609
mp 738 2414 2414
intro 2611
intro 2612
mp 1083 2610 2613
intro 2614
dne 2615
mp 738 2553 2616
= 1 727
= 17 2278
imp 2619 89
all 2620
imp 2621 89
spec 2295 1 2414
spec 2294 5 2623
imp 1780 89
imp 2622 2625
imp 2625 2622
imp 2627 89
imp 2626 2628
= 122 0
imp 2630 89
imp 2282 2631
imp 2631 2282
imp 2633 89
imp 2632 2634
imp 2635 89
imp 2586 2636
spec 2337 17 2414
spec 2637 5 2638
mp 2366 2639 2414
mp 2627 2414 2414
intro 2641
intro 2642
mp 2629 2640 2643
intro 2644
dne 2645
= 2 51
imp 2647 89
all 2648
imp 2649 89
= 734 0
imp 2651 89
all 2652
imp 2653 89
imp 107 738
imp 2654 2655
imp 118 738
imp 843 2657
all 2658
spec 135 727 2414
spec 2659 0 2660
spec 2656 51 2661
subst 738 17 0 2414 2414
mp 2654 2662 2663
spec 107 51 2414
mp 2650 2664 2665
mp 2557 2558 2666
intro 2667
mp 2625 2646 2668
mp 2622 2624 2669
mp 1083 2610 2507
intro 2671
dne 2672
mp 1080 2673 2513
intro 2674
dne 2675
mp 278 2670 2676
refl 727
law 2678
subst 2618 727 1 2414 2679
mp 2618 2677 2680
intro 2681
mp 2549 2617 2682
intro 2683
intro 2684
intro 2685
gen 2686
gen 2687
gen 2688
mp 2382 2547 2689
intro 2690
spec 2329 1 2414
imp 521 1603
all 2693
all 2694
* 293 5
s 2696
= 1607 2697
imp 2698 89
all 2699
imp 2700 89
* 1 2697
+ 2702 571
= 17 2703
imp 2704 89
all 2705
imp 2706 89
imp 2707 89
imp 2701 2708
imp 2709 89
imp 2710 89
imp 2695 2711
imp 2712 89
imp 2713 89
imp 1114 2714
imp 2715 89
imp 2716 89
all 2717
imp 2718 89
imp 2719 89
all 2720
imp 2721 89
subst 2722 5 0 2414 2414
mp 2328 2692 2723
subst 2282 1 0 2724 2414
mp 2300 2414 2725
intro 2726
intro 2727
mp 2331 2414 2728
= 17 203
imp 2730 89
all 2731
spec 347 5 2414
= 0 5
imp 2734 89
= 2 17
imp 2736 89
all 2737
imp 2738 89
= 0 1
imp 2740 89
imp 2741 239
imp 107 2742
spec 220 0 2414
spec 2743 5 2744
spec 107 5 2414
mp 2739 2745 2746
refl 0
law 2748
subst 201 0 5 2414 2749
mp 963 2414 2750
intro 2751
mp 2735 2747 2752
mp 235 2733 2753
imp 1733 1215
imp 2755 89
imp 2756 89
imp 1114 2757
imp 2758 89
imp 2759 89
all 2760
imp 2761 89
imp 2762 89
all 2763
imp 2764 89
* 1 727
= 178 2766
imp 2767 89
imp 2765 2768
imp 2769 89
imp 2770 89
all 2771
= 179 573
imp 2773 89
all 2774
imp 2775 89
imp 2776 1603
all 2777
all 2778
* 895 5
s 2780
= 1607 2781
imp 2782 89
all 2783
imp 2784 89
* 1 2781
+ 2786 571
= 17 2787
imp 2788 89
all 2789
imp 2790 89
imp 2791 89
imp 2785 2792
imp 2793 89
imp 2794 89
imp 2779 2795
imp 2796 89
imp 2797 89
imp 1114 2798
imp 2799 89
imp 2800 89
all 2801
imp 2802 89
imp 2803 89
all 2804
imp 2805 89
imp 1231 1603
all 2807
all 2808
imp 2809 1333
imp 2810 89
imp 2811 89
imp 1114 2812
imp 2813 89
imp 2814 89
all 2815
imp 2816 89
imp 2817 89
all 2818
imp 2819 89
imp 1634 1383
imp 2821 89
imp 2822 89
imp 1114 2823
imp 2824 89
imp 2825 89
all 2826
imp 2827 89
imp 2828 89
all 2829
imp 2830 89
= 5 2766
imp 2832 89
imp 2831 2833
imp 2834 89
imp 2835 89
all 2836
imp 2837 89
imp 2820 2838
all 2839
spec 1405 727 2414
spec 2840 1 2841
spec 2839 6 2842
s 573
+ 2844 1
= 2845 2697
imp 2846 89
all 2847
imp 2848 89
+ 2702 573
= 17 2850
imp 2851 89
all 2852
imp 2853 89
imp 2854 89
imp 2849 2855
imp 2856 89
imp 2857 89
imp 2695 2858
imp 2859 89
imp 2860 89
imp 1114 2861
imp 2862 89
imp 2863 89
all 2864
imp 2865 89
imp 2866 89
all 2867
imp 2868 89
subst 2869 17 203 2414 2414
mp 2806 2843 2870
= 122 2278
imp 2872 89
all 2873
imp 2874 89
spec 347 1 2414
imp 2831 239
imp 2765 239
all 2878
spec 1573 727 2414
spec 230 51 2414
mp 1855 2880 2881
spec 2879 5 2882
spec 2877 1 2883
mp 2765 2884 2414
mp 239 2876 2885
= 137 2278
imp 2887 89
all 2888
imp 2889 89
spec 2888 1 2414
+ 51 122
+ 51 2278
= 2892 2893
+ 1 137
+ 1 797
= 2895 2896
= 137 797
imp 2897 2898
+ 1 374
= 2900 13
= 374 5
imp 2901 2902
all 2903
spec 46 122 2414
spec 2904 2278 2905
spec 2899 51 2906
+ 51 137
= 2908 1
= 571 1
* 17 727
= 2911 1
* 203 727
* 6 727
= 2914 1
+ 51 1872
+ 51 2916
+ 51 797
= 1 2918
= 2918 226
= 797 1
+ 1872 51
+ 5 5
+ 2923 51
= 2924 1
+ 1 226
+ 5 226
+ 51 8
= 2927 2928
spec 34 1 2414
spec 33 51 2930
spec 2929 1 2931
+ 1 51
+ 1 2933
+ 5 51
+ 5 2935
= 2936 8
spec 15 1 2414
spec 14 51 2938
refl 2934
law 2940
subst 2937 2933 226 2939 2941
+ 2923 1
+ 5 8
= 2943 2944
spec 23 1 2414
spec 22 1 2946
spec 2945 51 2947
subst 2925 2934 2926 2942 2948
subst 2925 2926 2916 2932 2949
= 797 2933
= 796 1
+ 51 51
* 2953 1
* 2953 5
= 2955 1
+ 55 55
+ 1100 1100
= 2958 1
+ 1 55
+ 5 1100
= 2961 8
spec 56 1 2414
refl 2960
law 2964
subst 2962 55 1 2963 2965
+ 1 1100
= 2958 2967
refl 2957
law 2969
subst 2968 55 1 2963 2970
subst 2959 2960 1872 2966 2971
= 2954 2957
+ 51 5
* 2974 1
+ 55 59
= 2975 2976
all 2977
spec 80 51 2414
spec 2978 51 2979
spec 2973 1 2980
subst 2956 2957 1872 2972 2981
= 796 64
= 1 2953
= 2953 1
+ 51 0
s 2986
= 2987 203
add0 51
law 2989
refl 2987
law 2991
subst 2988 2986 51 2990 2992
addS 51 0
law 2994
subst 2985 2987 727 2993 2995
refl 2953
law 2997
subst 2984 2953 727 2996 2998
refl 728
law 3000
subst 2983 727 2953 2999 3001
subst 2952 2954 1872 2982 3002
refl 2278
law 3004
subst 2951 728 1872 3003 3005
subst 2921 2922 2916 2950 3006
refl 2893
law 3008
subst 2920 2278 2916 3007 3009
subst 2919 2893 2917 3010 3009
* 226 2953
* 2974 2953
= 3013 1
+ 2953 1872
+ 2953 1
+ 51 226
= 3016 3017
+ 2974 1
= 3019 2928
all 3020
spec 23 51 2414
spec 3021 51 3022
spec 3018 1872 3023
* 51 2953
* 1 2953
+ 3025 3026
* 5 2953
+ 3025 3028
= 3029 1
+ 2953 3026
+ 2953 3028
= 3032 3016
= 3028 1
+ 52 52
+ 2521 2521
= 3036 1
+ 1 52
+ 5 2521
= 3039 8
refl 3038
law 3041
subst 3040 52 1 2534 3042
+ 1 2521
= 3036 3044
refl 3035
law 3046
subst 3045 52 1 2534 3047
subst 3037 3038 1872 3043 3048
* 5 226
+ 2521 59
= 3050 3051
spec 74 1 2414
spec 73 51 3053
spec 3052 51 3054
subst 3034 3035 1872 3049 3055
refl 3031
law 3057
subst 3033 3026 1872 3056 3058
+ 1 3028
= 3029 3060
= 3025 1
+ 855 855
= 3063 1
+ 51 855
= 3065 226
spec 56 51 2414
refl 3065
law 3068
subst 3066 855 51 3067 3069
+ 1 855
= 3063 3071
refl 3063
law 3073
subst 3072 855 51 3067 3074
subst 3064 3065 2953 3070 3075
* 51 226
+ 855 55
= 3077 3078
* 51 8
+ 1100 55
= 3080 3081
all 3082
spec 74 51 2414
spec 3083 51 3084
spec 3079 51 3085
subst 3062 3063 2953 3076 3086
refl 3027
law 3088
subst 3061 3025 2953 3087 3089
subst 3030 3031 3015 3059 3090
spec 2978 1 2979
spec 2977 2953 3092
subst 3014 3027 3015 3091 3093
subst 3014 3015 2917 3024 3094
* 226 727
* 2974 727
= 3097 2975
refl 3096
law 3099
subst 3098 727 2953 2999 3100
= 2914 2766
= 6 1
= 1 2935
= 2935 1
+ 1 0
s 3106
+ 5 0
s 3108
= 3109 203
add0 1
law 3111
refl 3107
law 3113
subst 3110 3106 1 3112 3114
addS 1 0
law 3116
subst 3105 3107 203 3115 3117
refl 2933
law 3119
subst 3104 2933 203 3118 3120
subst 3103 2933 226 2939 3121
refl 2913
law 3123
subst 3102 203 226 3122 3124
subst 2915 3096 3012 3101 3125
subst 2915 3012 2917 3095 3126
subst 2915 2917 2893 3011 3127
= 2911 2766
refl 1588
law 3130
subst 3129 5 203 2414 3131
subst 2912 2913 2893 3128 3132
subst 2910 1588 2893 3133 2414
= 1 571
+ 122 51
= 138 2895
spec 15 122 2414
spec 3137 51 3138
+ 137 51
= 1 3140
= 3140 1
+ 122 0
s 3143
+ 137 0
s 3145
= 3146 203
add0 122
law 3148
refl 3144
law 3150
subst 3147 3143 122 3149 3151
addS 122 0
law 3153
subst 3142 3144 293 3152 3154
refl 3136
law 3156
subst 3141 3136 293 3155 3157
subst 2910 3136 2892 3139 3158
refl 293
law 3160
subst 3135 293 2892 3159 3161
subst 2909 293 2893 3134 3162
mp 2894 2907 3163
mp 2872 2891 3164
intro 3165
mp 2890 2414 3166
intro 3167
gen 3168
mp 206 2886 3169
intro 3170
dne 3171
intro 3172
mp 2767 2414 2414
intro 3174
intro 3175
mp 2769 2414 3176
intro 3177
dne 3178
mp 2767 3173 3179
intro 3180
mp 2765 2414 2414
intro 3182
intro 3183
mp 2769 2414 3184
intro 3185
dne 3186
mp 2765 3181 3187
intro 3188
mp 2770 3189 2414
mp 2875 2414 3190
intro 3191
gen 3192
mp 2772 2871 3193
intro 3194
dne 3195
mp 2622 2414 3196
intro 3197
gen 3198
mp 2732 2754 3199
intro 3200
dne 3201
intro 3202
mp 2332 2729 3203
intro 3204
intro 3205
gen 3206
gen 3207
mp 2338 2691 3208
intro 3209
spec 224 1 2414
spec 223 0 3211
= 7 51
imp 3213 89
all 3214
imp 3215 89
spec 262 1 2414
spec 261 0 3217
= 203 51
imp 3103 196
spec 120 203 2414
spec 3220 51 3221
imp 2304 1306
imp 3223 89
imp 3224 89
imp 1114 3225
imp 3226 89
imp 3227 89
all 3228
imp 3229 89
imp 3230 89
all 3231
imp 3232 89
imp 3233 825
spec 1319 727 2414
spec 3234 203 3235
mp 2328 3236 2414
mp 3219 3222 3237
mp 3216 3218 3238
mp 1886 3212 3239
spec 107 1 2414
mp 107 3240 3241
intro 3242
gen 3243
mp 2330 3210 3244
intro 3245
= 0 1872
imp 3247 89
all 3248
imp 3249 89
imp 3250 89
imp 3251 2300
imp 2300 3251
imp 3253 89
imp 3252 3254
spec 2287 0 2414
mp 3253 2414 2414
intro 3257
intro 3258
mp 3255 3256 3259
intro 3260
dne 3261
mp 2300 3262 2414
+ 0 0
= 0 3264
spec 3248 0 2414
= 1 3264
add0 0
law 3268
refl 3264
law 3270
subst 3267 3264 0 3269 3271
mp 3265 3266 3272
intro 3273
mp 3250 3263 3274
intro 3275
mp 2301 3246 3276
intro 3277
spec 2289 1 2414
mp 2282 3279 2414
subst 278 5 727 2414 2414
mp 732 3280 3281
intro 3282
intro 3283
intro 3284
gen 3285
gen 3286
mp 2296 3278 3287
intro 3288
spec 2287 1 2414
mp 2284 2414 2414
intro 3291
intro 3292
mp 2286 3290 3293
intro 3294
dne 3295
mp 2282 3296 2414
spec 1881 1 2414
mp 1878 2414 2414
intro 3299
intro 3300
mp 1880 3298 3301
intro 3302
dne 3303
mp 732 3304 2414
mp 1876 3297 3305
intro 3306
intro 3307
gen 3308
mp 2290 3289 3309
intro 3310
imp 1850 201
+ 796 1
= 3313 17
imp 3314 89
imp 757 3315
imp 3316 89
imp 3317 89
all 3318
imp 3319 89
imp 1855 3320
imp 3321 89
imp 3312 3322
imp 3323 89
imp 3324 89
all 3325
spec 1811 1 2414
spec 1810 727 3327
imp 1850 1023
= 1856 122
imp 3330 89
all 3331
imp 3332 89
imp 3333 89
imp 757 3334
imp 3335 89
imp 1855 3336
imp 3337 89
imp 3329 3338
imp 3339 89
imp 3340 89
all 3341
imp 2240 89
all 3343
imp 3344 89
spec 1848 5 2414
spec 3345 727 3346
= 17 797
spec 2873 5 2414
= 1 787
= 787 1
imp 1850 963
+ 786 1
= 3353 122
imp 3354 89
imp 757 3355
imp 3356 89
imp 3357 89
all 3358
imp 3359 89
imp 1855 3360
imp 3361 89
imp 3352 3362
imp 3363 89
imp 1850 1780
* 727 122
+ 3366 1
= 3367 137
imp 3368 89
imp 757 3369
imp 3370 89
imp 3371 89
all 3372
imp 3373 89
imp 1855 3374
imp 3375 89
imp 3365 3376
imp 3377 89
imp 1850 1813
= 1856 137
imp 3380 89
all 3381
imp 3382 89
imp 3383 89
imp 757 3384
imp 3385 89
imp 1855 3386
imp 3387 89
imp 3379 3388
imp 3389 89
imp 3390 3354
imp 3378 3391
= 3353 374
imp 3393 89
imp 757 3394
imp 3395 89
imp 3396 89
all 3397
imp 3398 89
imp 1855 3399
imp 3400 89
imp 3352 3401
imp 3402 89
imp 1850 2435
= 1856 374
imp 3405 89
all 3406
imp 3407 89
imp 3408 89
imp 757 3409
imp 3410 89
imp 1855 3411
imp 3412 89
imp 3404 3413
imp 3414 89
= 3313 137
imp 3415 3416
imp 3403 3417
all 3418
= 1786 522
imp 3420 89
imp 1785 3421
imp 3422 89
imp 3423 89
all 3424
imp 3425 89
imp 503 3426
imp 3427 89
imp 1781 3428
imp 3429 89
= 1 374
imp 1780 3431
= 1815 522
imp 3433 89
all 3434
imp 3435 89
imp 3436 89
imp 433 3437
imp 3438 89
imp 503 3439
imp 3440 89
imp 3432 3441
imp 3442 89
= 1766 374
imp 3443 3444
imp 3430 3445
all 3446
all 3447
spec 1982 17 2414
spec 3448 727 3449
spec 3419 5 3450
spec 3392 1 3451
mp 3364 3452 2414
mp 3340 3453 2414
= 787 3353
imp 3390 825
= 122 1872
imp 3457 89
all 3458
imp 3459 89
imp 3460 89
all 3456
imp 3461 3462
imp 3462 3461
imp 3464 89
imp 3463 3465
spec 2263 17 2414
mp 3463 2414 2414
intro 3468
intro 3469
mp 3466 3467 3470
intro 3471
dne 3472
mp 3461 3473 2414
spec 3456 1 3474
mp 3340 3475 2414
refl 1
law 3477
subst 827 1 51 3476 3478
refl 797
law 3480
subst 3455 51 1 3479 3481
subst 3351 3313 17 3454 3482
subst 3350 797 17 3483 3481
mp 3348 3349 3484
intro 3485
mp 2875 2414 3486
intro 3487
gen 3488
mp 3342 3347 3489
intro 3490
dne 3491
mp 2622 2414 3492
intro 3493
gen 3494
mp 3326 3328 3495
intro 3496
dne 3497
intro 3498
mp 2283 2414 3499
= 17 1872
imp 3501 89
all 3502
imp 3503 89
imp 3504 89
subst 1023 5 2278 2414 2524
spec 2276 1 2414
subst 2256 2278 5 3506 3507
mp 3505 2414 3508
intro 3509
gen 3510
mp 2281 2414 3511
intro 3512
dne 3513
intro 3514
mp 2284 3500 3515
intro 3516
gen 3517
mp 2288 3311 3518
intro 3519
spec 2270 1 2414
imp 2275 2269
imp 2269 2275
imp 3523 89
imp 3522 3524
spec 1881 2278 2414
mp 3522 2414 2414
intro 3527
intro 3528
mp 3525 3526 3529
intro 3530
dne 3531
mp 2275 3532 2414
mp 2269 3521 3533
intro 3534
gen 3535
mp 2277 3520 3536
intro 3537
= 728 787
imp 3539 89
spec 2267 5 2414
spec 3540 1 3541
mp 2265 3542 2414
mp 89 2414 3543
intro 3544
gen 3545
mp 2267 2414 3546
intro 3547
dne 3548
intro 3549
gen 3550
mp 2271 3538 3551
intro 3552
imp 214 89
+ 809 1
= 3555 787
imp 3556 89
all 3557
imp 3558 89
spec 191 797 2414
+ 787 1
= 3561 787
imp 3562 89
all 3563
imp 3564 89
+ 3366 51
s 3566
+ 3567 1
= 3568 3566
imp 3569 89
all 3570
imp 3571 89
+ 3566 1
= 3573 5
imp 3574 89
all 3575
imp 3576 89
= 3568 5
imp 3578 89
all 3579
imp 3580 89
imp 3577 3581
imp 3572 3582
* 727 137
+ 3584 51
s 3585
+ 3586 1
= 3587 17
imp 3588 89
all 3589
imp 3590 89
= 3587 5
imp 3592 89
all 3593
imp 3594 89
imp 118 3595
imp 3591 3596
all 3597
s 797
spec 135 3599 2414
spec 3598 797 3600
spec 3583 797 3601
* 727 178
+ 3603 1
= 3604 787
imp 3605 89
all 3606
imp 3607 89
= 3555 3603
imp 3609 89
all 3610
imp 3611 89
* 727 293
= 3568 3613
imp 3614 89
all 3615
imp 3616 89
+ 3613 1
= 3618 5
imp 3619 89
all 3620
imp 3621 89
imp 3622 3581
imp 3617 3623
* 727 6
spec 3598 3625 3600
spec 3624 797 3626
= 3599 3625
= 809 1
imp 3629 3581
spec 120 3599 2414
spec 3630 3625 3631
+ 51 2923
+ 51 3633
= 1 3603
= 3603 1
* 2953 2974
+ 51 17
* 2953 3638
= 3639 1
+ 2974 2974
+ 3638 3638
= 3642 1
+ 5 2974
+ 51 3644
+ 17 3638
+ 51 3646
= 3647 226
+ 17 226
+ 51 25
= 3649 3650
+ 122 8
+ 5 123
= 3652 3653
all 3654
spec 34 5 2414
spec 3655 51 3656
spec 3651 5 3657
refl 3645
law 3659
subst 3648 3644 3633 3658 3660
+ 3638 1
= 3662 3650
spec 3021 5 3022
spec 3663 2974 3664
subst 3643 3645 3634 3661 3665
* 51 2974
+ 3667 3667
* 51 3638
+ 3669 3669
= 3670 1
+ 2974 3667
+ 3638 3669
= 3673 3662
= 3669 1
+ 855 1100
* 51 17
+ 855 3677
= 3678 1
+ 51 1100
+ 51 3677
= 3681 226
spec 56 5 2414
refl 3680
law 3684
subst 3682 1100 5 3683 3685
+ 1 3677
= 3678 3687
refl 3676
law 3689
subst 3688 855 51 3067 3690
subst 3679 3680 2974 3686 3691
spec 3079 5 3085
subst 3675 3676 2974 3692 3693
refl 3672
law 3695
subst 3674 3667 2974 3694 3696
+ 1 3669
= 3670 3698
refl 3668
law 3700
subst 3699 3667 2974 3694 3701
subst 3671 3672 3641 3697 3702
spec 2973 2974 2980
subst 3640 3668 3641 3703 3704
subst 3640 3641 3634 3666 3705
* 2953 6
* 2953 178
= 3708 2954
= 178 1
= 25 42
spec 15 5 2414
spec 3711 51 3712
+ 17 51
= 1 3714
= 3714 1
+ 17 0
s 3717
= 3718 203
add0 5
law 3720
refl 3109
law 3722
subst 3719 3108 5 3721 3723
addS 5 0
law 3725
subst 3716 3109 6 3724 3726
refl 2935
law 3728
subst 3715 2935 6 3727 3729
subst 3710 2935 2974 3713 3730
refl 3707
law 3732
subst 3709 6 2974 3731 3733
* 1 178
= 3603 3735
refl 3625
law 3737
subst 3736 727 2953 2999 3738
subst 3636 3707 3637 3734 3739
subst 3636 3637 3634 3706 3740
subst 3635 3625 3634 3741 3738
+ 3633 51
+ 17 17
+ 51 3744
+ 3745 51
= 3746 1
+ 51 2924
+ 3744 51
+ 51 3749
= 3750 226
= 3749 1
+ 17 3714
= 3753 25
refl 2936
law 3755
subst 3754 2935 2974 3713 3756
+ 3744 1
+ 17 25
= 3758 3759
= 169 3652
all 3761
spec 23 5 2414
spec 3762 5 3763
spec 3760 51 3764
subst 3752 2936 3644 3757 3765
subst 3752 3644 3633 3658 3766
refl 3748
law 3768
subst 3751 2924 3633 3767 3769
+ 3745 1
+ 51 3758
= 3771 3772
spec 3021 2923 3022
spec 3773 51 3774
subst 3747 3748 3634 3770 3775
s 3633
= 1 3746
+ 3633 0
s 3779
+ 3745 0
s 3781
= 3782 203
add0 3633
law 3784
refl 3780
law 3786
subst 3783 3779 3633 3785 3787
addS 3633 0
law 3789
subst 3747 3780 3777 3788 3790
refl 3743
law 3792
subst 3778 3743 3777 3791 3793
= 809 203
= 787 2933
= 786 1
* 2953 17
= 3798 1
+ 3677 3677
= 3800 1
+ 17 3677
= 3802 25
refl 2961
law 3804
subst 3803 1100 5 3683 3805
= 3800 3687
refl 2958
law 3808
subst 3807 1100 5 3683 3809
subst 3801 2961 2923 3806 3810
spec 2973 5 2980
subst 3799 2958 2923 3811 3812
* 1 17
= 786 3814
refl 796
law 3816
subst 3815 727 2953 2999 3817
subst 3797 2955 2923 3813 3818
subst 3796 796 2923 3819 3481
subst 3351 2924 3633 3767 3820
refl 3599
law 3822
subst 3795 797 3633 3821 3823
subst 3629 3777 3743 3794 3824
subst 3629 3743 3634 3776 3825
subst 3629 3634 3625 3742 3826
mp 3628 3632 3827
mp 3612 3627 3828
= 3313 787
imp 3830 89
all 3831
imp 3832 89
= 3604 796
imp 3834 89
all 3835
imp 3836 89
= 3618 786
imp 3838 89
all 3839
imp 3840 89
= 3353 5
imp 3842 89
all 3843
imp 3844 89
imp 3845 3622
imp 3841 3846
* 727 571
+ 3848 1
= 3849 17
imp 3850 89
all 3851
imp 3852 89
= 3849 5
imp 3854 89
all 3855
imp 3856 89
imp 118 3857
imp 3853 3858
all 3859
spec 135 3625 2414
spec 3860 728 3861
spec 3847 797 3862
= 675 5
imp 3864 89
all 3865
imp 3866 89
= 3618 796
imp 3868 89
all 3869
imp 3870 89
imp 3867 3871
imp 753 3872
= 3353 796
imp 3874 89
all 3875
imp 3876 89
imp 118 3877
imp 753 3878
all 3879
= 3353 158
imp 3881 89
all 3882
imp 3883 89
imp 118 3884
imp 2342 3885
all 3886
all 3887
spec 167 727 2414
spec 3888 727 3889
spec 3880 6 3890
spec 3873 1 3891
spec 102 727 2414
mp 753 3892 3893
spec 569 1 2414
spec 568 5 3895
mp 3554 3896 2414
mp 196 3894 3897
mp 3837 3863 3898
imp 2952 3845
spec 120 728 2414
spec 3900 797 3901
mp 2265 3902 2414
mp 3833 3899 3903
mp 3608 3829 3904
mp 3559 3602 3905
spec 102 797 2414
mp 3565 3906 3907
mp 3559 3560 3908
mp 89 2414 3909
intro 3910
s 786
+ 3912 1
= 3913 786
imp 3914 89
all 3915
imp 3916 89
spec 191 796 2414
= 3353 786
imp 3919 89
all 3920
imp 3921 89
s 3366
+ 3923 1
= 3924 3366
imp 3925 89
all 3926
imp 3927 89
= 3367 5
imp 3929 89
all 3930
imp 3931 89
= 3924 5
imp 3933 89
all 3934
imp 3935 89
imp 3932 3936
imp 3928 3937
s 3584
+ 3939 1
= 3940 17
imp 3941 89
all 3942
imp 3943 89
= 3940 5
imp 3945 89
all 3946
imp 3947 89
imp 118 3948
imp 3944 3949
all 3950
spec 135 1704 2414
spec 3951 796 3952
spec 3938 796 3953
= 3313 786
imp 3955 89
all 3956
imp 3957 89
= 3913 796
imp 3959 89
all 3960
imp 3961 89
= 3924 786
imp 3963 89
all 3964
imp 3965 89
imp 3845 3936
imp 3966 3967
spec 3951 728 3952
spec 3968 796 3969
= 1704 728
= 3912 1
imp 3972 3936
spec 120 1704 2414
spec 3973 728 3974
= 1 796
subst 3976 728 797 2414 3001
subst 3350 797 3633 3821 3481
s 2923
= 1 3749
+ 2923 0
s 3981
+ 3744 0
s 3983
= 3984 203
add0 2923
law 3986
refl 3982
law 3988
subst 3985 3981 2923 3987 3989
addS 2923 0
law 3991
subst 3752 3982 3979 3990 3992
refl 2924
law 3994
subst 3980 2924 3979 3993 3995
= 3912 203
refl 1704
law 3998
subst 3997 796 2923 3819 3999
subst 3972 3979 2924 3996 4000
subst 3972 2924 3633 3767 4001
subst 3972 3633 797 3978 4002
subst 3972 797 728 3977 4003
mp 3971 3975 4004
mp 3962 3970 4005
spec 3880 1 3890
spec 3879 5 4007
mp 753 4008 3893
mp 214 4009 2414
mp 3958 4006 4010
mp 3917 3954 4011
spec 102 796 2414
mp 3922 4012 4013
mp 3917 3918 4014
mp 89 2414 4015
intro 4016
mp 3554 3911 4017
intro 4018
dne 4019
intro 4020
gen 4021
gen 4022
mp 2268 3553 4023
intro 4024
imp 3340 1868
spec 1870 5 2414
spec 4026 1 4027
mp 1867 4028 2414
imp 3504 807
imp 807 3504
imp 4031 89
imp 4030 4032
spec 1881 5 2414
mp 4031 2414 2414
intro 4035
intro 4036
mp 4033 4034 4037
intro 4038
dne 4039
imp 201 807
imp 807 201
imp 4042 89
imp 4041 4043
= 728 122
imp 4045 89
all 4046
imp 4047 89
imp 201 4048
imp 4048 201
imp 4050 89
imp 4049 4051
imp 4052 89
imp 3340 4053
= 70 137
imp 4055 89
all 4056
imp 4057 89
imp 201 4058
imp 4058 201
imp 4060 89
imp 4059 4061
imp 4062 89
imp 2240 4063
all 4064
spec 2218 5 2414
spec 4065 727 4066
spec 4054 1 4067
mp 1867 4068 2414
mp 4041 2414 2414
intro 4070
intro 4071
mp 4044 4069 4072
intro 4073
dne 4074
mp 201 4075 2414
mp 807 4040 4076
mp 3504 2414 4077
intro 4078
mp 202 4029 4079
intro 4080
gen 4081
intro 4082
mp 2259 2414 4083
imp 1867 89
all 4085
spec 1848 1 2414
spec 1847 727 4087
= 0 51
= 226 51
imp 4090 89
all 4091
imp 4092 89
imp 239 2741
spec 199 0 2414
spec 4094 51 4095
spec 230 0 2414
mp 4093 4096 4097
imp 3340 825
spec 4099 1 2414
mp 1867 4100 2414
imp 3340 201
all 4102
imp 3504 4103
imp 4103 3504
imp 4105 89
imp 4104 4106
spec 2254 5 2414
mp 4104 2414 2414
intro 4109
intro 4110
mp 4107 4108 4111
intro 4112
dne 4113
mp 3504 4114 2414
spec 4102 1 4115
mp 1867 4116 2414
subst 827 1 0 4117 3478
subst 2740 1 51 4101 4118
mp 4089 4098 4119
mp 89 2414 4120
intro 4121
gen 4122
mp 4086 4088 4123
intro 4124
dne 4125
intro 4126
intro 4127
mp 2260 4084 4128
intro 4129
gen 4130
mp 2264 4025 4131
intro 4132
+ 17 796
+ 0 728
= 4134 4135
imp 4136 89
all 4137
imp 4138 89
imp 4139 89
all 4140
imp 4141 89
+ 122 69
+ 0 70
= 4143 4144
imp 4145 89
all 4146
imp 4147 89
imp 4148 89
all 4149
imp 4150 89
all 2403
imp 239 4152
imp 4151 4153
spec 2246 1 2414
spec 2245 0 4155
spec 4154 727 4156
imp 732 4142
spec 2029 727 2414
spec 4158 1 4159
mp 1877 2414 2414
intro 4161
intro 4162
mp 1880 3298 4163
intro 4164
dne 4165
mp 1876 4166 2414
mp 732 4160 4167
mp 4142 4157 4168
= 2953 727
spec 1853 51 2414
subst 2618 727 2953 2999 2679
mp 4170 4171 4172
intro 4173
mp 1855 4169 4174
intro 4175
mp 2250 2414 4176
imp 4142 732
spec 1913 727 2414
spec 4178 1 4179
+ 122 796
= 4181 4135
imp 4182 89
all 4183
imp 4184 89
imp 4185 89
all 4186
imp 4187 89
+ 137 796
+ 17 728
= 4189 4190
imp 4191 89
all 4192
imp 4193 89
imp 4194 89
all 4195
imp 4196 89
spec 4102 1 2414
mp 1867 4198 2414
+ 122 728
= 4134 4200
imp 4201 89
all 4202
imp 4203 89
imp 4204 89
all 4205
imp 4206 89
= 4181 4190
imp 4208 89
all 4209
imp 4210 89
imp 4211 89
all 4212
imp 4213 89
imp 4214 4207
all 4215
spec 1937 727 2414
spec 4216 1 4217
spec 4215 5 4218
+ 137 728
= 4134 4220
imp 4221 89
all 4222
imp 4223 89
imp 4224 89
all 4225
imp 4226 89
imp 3340 4227
+ 374 248
= 1903 4229
imp 4230 89
all 4231
imp 4232 89
imp 4233 89
all 4234
imp 4235 89
imp 2240 4236
all 4237
spec 1994 5 2414
spec 4238 727 4239
spec 4228 1 4240
mp 1867 4241 2414
mp 4207 4219 4242
subst 4197 1 0 4199 4243
mp 4188 2414 4244
intro 4245
gen 4246
mp 4086 4088 4247
intro 4248
dne 4249
mp 4142 4180 4250
mp 732 3304 4251
intro 4252
mp 2251 4177 4253
intro 4254
gen 4255
mp 2255 4133 4256
intro 4257
= 675 17
imp 4259 89
all 4260
imp 4261 89
= 179 137
imp 4263 89
all 4264
imp 4265 89
imp 1785 114
imp 4266 4267
imp 2082 4268
all 4269
spec 2072 5 2414
spec 4270 1 4271
spec 2070 17 4272
+ 374 158
= 4274 1984
imp 4275 89
all 4276
imp 4277 89
imp 4278 89
all 4279
imp 4280 89
+ 522 1917
= 1916 4282
imp 4283 89
all 4284
imp 4285 89
imp 4286 89
all 4287
imp 4288 89
+ 522 1915
= 4290 1918
imp 4291 89
all 4292
imp 4293 89
imp 4294 89
all 4295
imp 4296 89
imp 4297 1925
imp 4289 4298
+ 137 2151
+ 122 2153
= 4300 4301
imp 4302 89
all 4303
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
+ 122 2151
+ 17 2153
= 4309 4310
imp 4311 89
all 4312
imp 4313 89
imp 4314 89
all 4315
imp 4316 89
= 4300 4310
imp 4318 89
all 4319
imp 4320 89
imp 4321 89
all 4322
imp 4323 89
imp 4317 4324
imp 4308 4325
all 4326
all 4327
spec 2094 5 2414
spec 4328 1 4329
spec 2092 122 4330
spec 4299 17 4331
imp 1780 2435
= 1815 374
imp 4334 89
all 4335
imp 4336 89
imp 4337 89
imp 433 4338
imp 4339 89
imp 503 4340
imp 4341 89
imp 4333 4342
imp 4343 89
= 1926 4282
imp 4345 89
all 4346
imp 4347 89
imp 4348 89
all 4349
imp 4350 89
imp 4344 4351
imp 963 3431
= 1833 522
imp 4354 89
all 4355
imp 4356 89
imp 4357 89
imp 389 4358
imp 4359 89
imp 235 4360
imp 4361 89
imp 4353 4362
imp 4363 89
+ 529 248
= 1903 4365
imp 4366 89
all 4367
imp 4368 89
imp 4369 89
all 4370
imp 4371 89
imp 4364 4372
all 4373
spec 1994 122 2414
spec 4374 5 4375
spec 4352 1 4376
mp 2240 4377 2414
mp 4236 4332 4378
mp 4281 4379 2414
mp 1991 4273 4380
mp 2237 2414 2414
intro 4382
intro 4383
mp 2239 2414 4384
intro 4385
dne 4386
= 226 293
imp 4388 89
all 4389
imp 4390 89
= 226 571
imp 4392 89
all 4393
imp 4394 89
= 572 5
imp 4396 89
all 4397
imp 4398 89
imp 4399 239
imp 4395 4400
imp 118 239
imp 235 4402
all 4403
spec 135 51 2414
spec 4404 178 4405
spec 4401 5 4406
= 2 122
imp 4408 89
all 4409
imp 4410 89
imp 107 230
spec 185 0 2414
spec 4412 17 4413
spec 107 17 2414
mp 4411 4414 4415
mp 4391 4407 4416
mp 4262 4417 2414
mp 235 4387 4418
mp 389 2414 2414
intro 4420
intro 4421
mp 2235 4419 4422
intro 4423
dne 4424
mp 389 4381 4425
mp 4262 4426 2414
intro 4427
gen 4428
intro 4429
intro 4430
gen 4431
gen 4432
gen 4433
mp 2247 4258 4434
intro 4435
+ 137 158
= 4437 1904
imp 4438 89
all 4439
imp 4440 89
imp 4441 89
all 4442
imp 4443 89
+ 0 1917
= 1926 4445
imp 4446 89
all 4447
imp 4448 89
imp 4449 89
all 4450
imp 4451 89
imp 4452 776
spec 1913 5 2414
spec 4453 17 4454
+ 374 1915
= 4456 1918
imp 4457 89
all 4458
imp 4459 89
imp 4460 89
all 4461
imp 4462 89
+ 17 1997
= 4464 2010
imp 4465 89
all 4466
imp 4467 89
imp 4468 89
all 4469
imp 4470 89
imp 2082 4471
all 4472
spec 1937 5 2414
spec 4473 1 4474
spec 1935 17 4475
+ 374 1917
= 1926 4477
imp 4478 89
all 4479
imp 4480 89
imp 4481 89
all 4482
imp 4483 89
imp 1826 4484
+ 522 248
= 1903 4486
imp 4487 89
all 4488
imp 4489 89
imp 4490 89
all 4491
imp 4492 89
imp 2447 4493
all 4494
spec 1994 17 2414
spec 4495 5 4496
spec 4485 1 4497
mp 1844 4498 2414
mp 1991 4476 4499
subst 4463 1 0 2414 4500
mp 4444 4455 4501
intro 4502
mp 2211 2414 4503
imp 1780 201
= 1815 0
imp 4506 89
all 4507
imp 4508 89
imp 4509 89
imp 433 4510
imp 4511 89
imp 503 4512
imp 4513 89
imp 4505 4514
imp 4515 89
imp 4516 89
all 4517
imp 2203 89
all 4519
imp 4520 89
spec 1848 0 2414
spec 4521 5 4522
imp 2630 201
+ 1917 5
= 4525 0
imp 4526 89
all 4527
imp 4528 89
imp 4529 89
imp 1785 4530
imp 4531 89
imp 369 4532
imp 4533 89
imp 4524 4534
imp 4535 89
imp 4536 201
spec 2205 17 2414
spec 4537 1 4538
mp 4516 4539 2414
= 4456 4445
imp 4541 89
all 4542
imp 4543 89
imp 4544 89
all 4545
imp 4546 89
imp 4547 114
imp 114 4547
imp 4549 89
imp 4548 4550
= 17 137
imp 2630 4552
= 675 137
imp 4554 89
all 4555
imp 4556 89
+ 1917 122
= 4558 374
imp 4559 89
all 4560
imp 4561 89
imp 4562 89
imp 4557 4563
imp 4564 89
imp 369 4565
imp 4566 89
imp 4553 4567
imp 4568 89
+ 522 1997
+ 0 2000
= 4570 4571
imp 4572 89
all 4573
imp 4574 89
imp 4575 89
all 4576
imp 4577 89
imp 4578 1959
imp 1959 4578
imp 4580 89
imp 4579 4581
imp 4582 89
imp 4536 4583
imp 4569 4584
= 5 374
imp 2123 4586
= 2126 522
imp 4588 89
all 4589
imp 4590 89
imp 4591 89
imp 521 4592
imp 4593 89
imp 1578 4594
imp 4595 89
imp 4587 4596
imp 4597 89
imp 2123 201
= 2139 0
imp 4600 89
all 4601
imp 4602 89
imp 4603 89
imp 1952 4604
imp 4605 89
imp 1578 4606
imp 4607 89
imp 4599 4608
imp 4609 89
+ 529 2151
+ 0 2153
= 4611 4612
imp 4613 89
all 4614
imp 4615 89
imp 4616 89
all 4617
imp 4618 89
imp 4619 114
imp 114 4619
imp 4621 89
imp 4620 4622
imp 4623 89
imp 4610 4624
imp 4598 4625
all 4626
= 374 0
= 5 522
imp 4628 4629
= 226 522
imp 4631 89
all 4632
imp 4633 89
+ 2153 17
= 4635 529
imp 4636 89
all 4637
imp 4638 89
imp 4639 89
imp 693 4640
imp 4641 89
imp 4634 4642
imp 4643 89
imp 4630 4644
imp 4645 89
imp 4628 1023
= 7 522
imp 4648 89
all 4649
imp 4650 89
+ 2153 5
= 4652 122
imp 4653 89
all 4654
imp 4655 89
imp 4656 89
imp 4651 4657
imp 4658 89
imp 4634 4659
imp 4660 89
imp 4647 4661
imp 4662 89
* 529 5
+ 700 4664
* 529 1
+ 137 4666
= 4665 4667
imp 4668 89
all 4669
imp 4670 89
imp 4671 89
all 4672
imp 4673 89
imp 4674 114
imp 114 4674
imp 4676 89
imp 4675 4677
imp 4678 89
imp 4663 4679
imp 4646 4680
all 4681
all 4682
= 522 0
imp 4684 2124
= 226 529
imp 4686 89
all 4687
imp 4688 89
+ 4666 17
= 4690 137
imp 4691 89
all 4692
imp 4693 89
imp 4694 89
imp 1348 4695
imp 4696 89
imp 4689 4697
imp 4698 89
imp 4685 4699
imp 4700 89
imp 4684 1023
= 7 529
imp 4703 89
all 4704
imp 4705 89
+ 4666 5
= 4707 122
imp 4708 89
all 4709
imp 4710 89
imp 4711 89
imp 4706 4712
imp 4713 89
imp 4689 4714
imp 4715 89
imp 4702 4716
imp 4717 89
* 700 5
+ 374 4719
* 700 1
+ 137 4721
= 4720 4722
imp 4723 89
all 4724
imp 4725 89
imp 4726 89
all 4727
imp 4728 89
imp 4729 114
imp 114 4729
imp 4731 89
imp 4730 4732
imp 4733 89
imp 4718 4734
imp 4701 4735
all 4736
all 4737
all 4738
spec 2172 17 2414
spec 4739 122 4740
spec 4683 0 4741
spec 4627 5 4742
spec 4585 1 4743
mp 2186 4744 2414
mp 4516 4745 2414
mp 4548 2414 2414
intro 4747
intro 4748
mp 4551 4746 4749
intro 4750
dne 4751
= 1917 5
imp 4753 89
all 4754
imp 4755 89
= 4464 4571
imp 4757 89
all 4758
imp 4759 89
imp 4760 89
all 4761
imp 4762 89
imp 4756 4763
spec 2029 17 2414
spec 4764 122 4765
mp 2428 4766 2414
mp 4547 4752 4767
subst 1959 1 0 4540 4768
mp 963 2414 4769
intro 4770
gen 4771
mp 4518 4523 4772
intro 4773
dne 4774
intro 4775
mp 2212 4504 4776
intro 4777
intro 4778
gen 4779
gen 4780
gen 4781
mp 2219 4436 4782
intro 4783
= 0 0
imp 963 4785
+ 70 0
= 4787 0
imp 4788 89
all 4789
imp 4790 89
imp 4791 89
imp 235 4792
imp 4793 89
imp 235 4794
imp 4795 89
imp 4786 4796
imp 4797 89
= 2175 0
imp 4799 89
all 4800
imp 4801 89
imp 4802 89
imp 1178 4803
imp 4804 89
imp 503 4805
imp 4806 89
imp 1781 4807
imp 4808 89
imp 4516 114
imp 4809 4810
imp 2630 963
+ 1917 17
= 4813 0
imp 4814 89
all 4815
imp 4816 89
imp 4817 89
imp 4266 4818
imp 4819 89
imp 369 4820
imp 4821 89
imp 4812 4822
imp 4823 89
imp 4536 114
imp 4824 4825
all 4826
all 4811
all 4828
spec 2191 0 2414
spec 4829 5 4830
spec 4827 1 4831
spec 4811 0 4832
mp 2203 4833 2414
intro 2749
mp 4786 2414 4835
mp 235 2414 2414
* 5 0
+ 4838 0
= 4839 0
spec 4789 0 2414
* 17 0
+ 4842 0
= 4843 1
= 4843 3106
mul0 5
law 4846
refl 4839
law 4848
subst 4845 4838 0 4847 4849
subst 4844 3264 0 3269 4850
mp 4840 4841 4851
intro 4852
mp 4791 4837 4853
intro 4854
intro 4855
mp 4795 4836 4856
intro 4857
mp 4798 4834 4858
intro 4859
gen 4860
gen 4861
mp 2206 4784 4862
intro 4863
imp 4557 2177
imp 4865 89
= 4813 374
imp 4867 89
all 4868
imp 4869 89
imp 4870 89
imp 4266 4871
imp 4872 89
= 122 17
imp 1942 4868
imp 4875 89
imp 4874 89
imp 114 4877
= 572 374
imp 4879 89
all 4880
imp 4881 89
+ 1915 122
= 4883 374
imp 4884 89
imp 4882 4885
imp 4886 89
+ 573 1
= 4888 522
imp 4889 89
all 4890
imp 4891 89
* 374 17
+ 4893 137
= 4894 522
imp 4895 89
imp 4892 4896
imp 4897 89
+ 1997 1
= 4899 522
imp 4900 89
imp 4651 4901
imp 4902 89
= 137 1
imp 4904 89
imp 37 4905
imp 4906 89
imp 4903 4907
imp 4898 4908
+ 1227 1
= 4910 529
imp 4911 89
all 4912
imp 4913 89
* 522 122
+ 4915 374
= 4916 529
imp 4917 89
imp 4914 4918
imp 4919 89
+ 2151 1
= 4921 529
imp 4922 89
imp 4706 4923
imp 4924 89
= 374 1
imp 4926 89
imp 1958 4927
imp 4928 89
imp 4925 4929
imp 4920 4930
all 4931
= 675 700
imp 4933 89
all 4934
imp 4935 89
* 529 137
+ 4937 17
= 4938 700
imp 4939 89
imp 4936 4940
imp 4941 89
= 7 700
imp 4943 89
all 4944
imp 4945 89
+ 4664 1
= 4947 700
imp 4948 89
imp 4946 4949
imp 4950 89
= 137 5
imp 4952 1960
imp 4953 89
imp 4951 4954
imp 4942 4955
all 4956
all 4957
= 675 1161
imp 4959 89
all 4960
imp 4961 89
* 700 122
+ 4963 17
= 4964 1161
imp 4965 89
imp 4962 4966
imp 4967 89
= 7 1161
imp 4969 89
all 4970
imp 4971 89
+ 4719 1
= 4973 1161
imp 4974 89
imp 4972 4975
imp 4976 89
imp 4977 1962
imp 4968 4978
all 4979
all 4980
all 4981
v n10
= 1944 4983
imp 4984 89
imp 1942 4985
imp 4986 89
= 1953 4983
imp 4988 89
imp 1952 4989
imp 4990 89
imp 4991 1962
imp 4987 4992
all 4993
all 4994
all 4995
all 4996
spec 1969 374 2414
spec 4997 137 4998
spec 4982 5 4999
spec 4958 122 5000
spec 4932 1 5001
spec 4909 17 5002
mp 4887 5003 2414
mp 4876 5004 2414
mp 4874 2414 2414
intro 5006
intro 5007
mp 4878 5005 5008
intro 5009
dne 5010
intro 5011
mp 1942 2414 2414
mp 4867 5013 2414
intro 5014
mp 4876 5012 5015
mp 4874 2414 5016
intro 5017
gen 5018
mp 4869 2414 5019
intro 5020
dne 5021
intro 5022
mp 4870 2414 2414
intro 5024
intro 5025
mp 4872 2414 5026
intro 5027
dne 5028
mp 4870 5023 5029
intro 5030
mp 4266 2414 2414
intro 5032
intro 5033
mp 4872 2414 5034
intro 5035
dne 5036
mp 4266 5031 5037
intro 5038
= 5 137
imp 2630 5040
imp 369 4873
imp 5042 89
imp 5041 5043
mp 5042 2414 2414
intro 5045
intro 5046
mp 5044 2414 5047
intro 5048
dne 5049
= 0 122
imp 5051 89
= 2 137
imp 5053 89
all 5054
imp 5055 89
spec 2743 122 2744
spec 107 122 2414
mp 5056 5057 5058
subst 201 0 122 2414 2749
mp 2630 2414 5060
intro 5061
mp 5052 5059 5062
mp 369 5050 5063
mp 4873 5039 5064
intro 5065
mp 4557 2414 2414
mp 2176 5067 2414
intro 5068
mp 4866 5066 5069
mp 37 2414 5070
intro 5071
gen 5072
mp 2178 2414 5073
intro 5074
dne 5075
intro 5076
mp 2179 2414 2414
intro 5078
intro 5079
mp 2181 2414 5080
intro 5081
dne 5082
mp 2179 5077 5083
intro 5084
mp 1178 2414 2414
intro 5086
intro 5087
mp 2181 2414 5088
intro 5089
dne 5090
mp 1178 5085 5091
intro 5092
mp 2183 2414 2414
intro 5094
intro 5095
mp 2185 2414 5096
intro 5097
dne 5098
= 0 17
imp 5100 89
spec 2743 17 2744
mp 4411 5102 4415
subst 201 0 17 2414 2749
mp 1780 2414 5104
intro 5105
mp 5101 5103 5106
mp 503 5099 5107
mp 2182 5093 5108
mp 114 2414 5109
intro 5110
mp 1814 2414 2414
intro 5112
intro 5113
mp 1825 2414 5114
intro 5115
dne 5116
mp 1780 5117 2414
subst 827 1 122 5118 3478
mp 2174 2414 2414
intro 5120
intro 5121
mp 2185 2414 5122
intro 5123
dne 5124
mp 1780 5125 2414
subst 1959 122 1 5119 5126
mp 114 2414 5127
intro 5128
mp 2625 5111 5129
intro 5130
dne 5131
intro 5132
intro 5133
gen 5134
gen 5135
gen 5136
gen 5137
mp 2192 4864 5138
intro 5139
imp 2123 89
+ 137 4664
+ 17 4666
= 5142 5143
imp 5144 89
all 5145
imp 5146 89
imp 5147 89
all 5148
imp 5149 89
= 675 522
imp 5151 89
all 5152
imp 5153 89
imp 4651 1959
imp 5154 5155
imp 5150 5156
+ 122 4719
+ 17 4721
= 5158 5159
imp 5160 89
all 5161
imp 5162 89
imp 5163 89
all 5164
imp 5165 89
imp 4706 114
imp 1348 5167
imp 5166 5168
all 5169
spec 2072 137 2414
spec 5170 5 5171
spec 5157 1 5172
= 2152 4310
imp 5174 89
all 5175
imp 5176 89
imp 5177 89
all 5178
imp 5179 89
+ 374 2153
= 4309 5181
imp 5182 89
all 5183
imp 5184 89
imp 5185 89
all 5186
imp 5187 89
+ 522 4666
= 5142 5189
imp 5190 89
all 5191
imp 5192 89
imp 5193 89
all 5194
imp 5195 89
+ 522 4664
= 5197 5143
imp 5198 89
all 5199
imp 5200 89
imp 5201 89
all 5202
imp 5203 89
imp 5204 5150
imp 5196 5205
+ 122 4721
= 4720 5207
imp 5208 89
all 5209
imp 5210 89
imp 5211 89
all 5212
imp 5213 89
= 4720 5159
imp 5215 89
all 5216
imp 5217 89
imp 5218 89
all 5219
imp 5220 89
imp 5166 5221
imp 5214 5222
all 5223
* 1161 5
+ 137 5225
* 1161 1
+ 122 5227
= 5226 5228
imp 5229 89
all 5230
imp 5231 89
imp 5232 89
all 5233
imp 5234 89
+ 122 5225
+ 17 5227
= 5236 5237
imp 5238 89
all 5239
imp 5240 89
imp 5241 89
all 5242
imp 5243 89
= 5226 5237
imp 5245 89
all 5246
imp 5247 89
imp 5248 89
all 5249
imp 5250 89
imp 5244 5251
imp 5235 5252
all 5253
all 5254
spec 2094 137 2414
spec 5255 5 5256
spec 5224 122 5257
spec 5206 1 5258
imp 4628 2435
= 4652 374
imp 5261 89
all 5262
imp 5263 89
imp 5264 89
imp 4651 5265
imp 5266 89
imp 4634 5267
imp 5268 89
imp 5260 5269
imp 5270 89
+ 17 4664
= 5272 5189
imp 5273 89
all 5274
imp 5275 89
imp 5276 89
all 5277
imp 5278 89
imp 5271 5279
spec 4374 137 4375
spec 5280 5 5281
mp 2137 5282 2414
mp 5188 5259 5283
+ 374 4666
= 5197 5285
imp 5286 89
all 5287
imp 5288 89
imp 5289 89
all 5290
imp 5291 89
+ 374 4664
= 5293 5143
imp 5294 89
all 5295
imp 5296 89
imp 5297 89
all 5298
imp 5299 89
imp 5300 5204
imp 5292 5301
+ 529 4719
= 5303 5207
imp 5304 89
all 5305
imp 5306 89
imp 5307 89
all 5308
imp 5309 89
= 5303 5159
imp 5311 89
all 5312
imp 5313 89
imp 5314 89
all 5315
imp 5316 89
imp 5166 5317
imp 5310 5318
all 5319
spec 5255 122 5256
spec 5320 17 5321
spec 5302 1 5322
mp 2161 5323 2414
+ 17 2151
= 5325 2154
imp 5326 89
all 5327
imp 5328 89
imp 5329 89
all 5330
imp 5331 89
+ 122 4664
= 5333 5143
imp 5334 89
all 5335
imp 5336 89
imp 5337 89
all 5338
imp 5339 89
+ 122 4666
= 5272 5341
imp 5342 89
all 5343
imp 5344 89
imp 5345 89
all 5346
imp 5347 89
imp 5340 5348
+ 17 4719
= 5350 5207
imp 5351 89
all 5352
imp 5353 89
imp 5354 89
all 5355
imp 5356 89
imp 5166 5357
all 5358
spec 1937 137 2414
spec 5359 1 5360
spec 5349 17 5361
imp 4628 1813
= 4652 137
imp 5364 89
all 5365
imp 5366 89
imp 5367 89
imp 4651 5368
imp 5369 89
imp 4634 5370
imp 5371 89
imp 5363 5372
imp 5373 89
= 5272 5285
imp 5375 89
all 5376
imp 5377 89
imp 5378 89
all 5379
imp 5380 89
imp 5374 5381
spec 4495 137 4496
spec 5382 1 5383
mp 2150 5384 2414
mp 5332 5362 5385
mp 4324 5324 5386
mp 5180 5284 5387
mp 4317 5173 5388
mp 2134 2414 2414
intro 5390
intro 5391
mp 2136 2414 5392
intro 5393
dne 5394
= 0 137
imp 5396 89
= 2 374
imp 5398 89
all 5399
imp 5400 89
spec 2743 137 2744
spec 107 137 2414
mp 5401 5402 5403
subst 201 0 137 2414 2749
mp 2123 2414 5405
intro 5406
mp 5397 5404 5407
mp 1578 5395 5408
mp 521 2414 2414
intro 5410
intro 5411
mp 2132 5409 5412
intro 5413
dne 5414
mp 521 5389 5415
mp 2147 2414 2414
intro 5417
intro 5418
mp 2149 2414 5419
intro 5420
dne 5421
mp 1578 5422 5408
mp 1952 2414 2414
intro 5424
intro 5425
mp 2145 5423 5426
intro 5427
dne 5428
mp 1952 5416 5429
mp 114 2414 5430
intro 5431
mp 2138 2414 2414
intro 5433
intro 5434
mp 2149 2414 5435
intro 5436
dne 5437
mp 2123 5438 2414
subst 827 1 17 5439 3478
+ 374 2106
+ 137 48
= 5441 5442
imp 5443 89
all 5444
imp 5445 89
imp 5446 89
all 5447
imp 5448 89
imp 5449 4874
imp 4874 5449
imp 5451 89
imp 5450 5452
+ 522 2106
= 5454 2108
imp 5455 89
all 5456
imp 5457 89
imp 5458 89
all 5459
imp 5460 89
imp 5461 4904
imp 4904 5461
imp 5463 89
imp 5462 5464
imp 5465 89
spec 2121 122 2414
spec 5466 17 5467
mp 5450 2414 2414
intro 5469
intro 5470
mp 5453 5468 5471
intro 5472
dne 5473
+ 522 69
+ 374 70
= 5475 5476
imp 5477 89
all 5478
imp 5479 89
imp 5480 89
all 5481
imp 5482 89
subst 5483 137 0 2414 2414
mp 5449 5474 5484
subst 4904 17 1 5440 5485
mp 2125 2414 2414
intro 5487
intro 5488
mp 2136 2414 5489
intro 5490
dne 5491
mp 2123 5492 2414
subst 1959 122 1 5486 5493
mp 114 2414 5494
intro 5495
mp 5141 5432 5496
intro 5497
dne 5498
intro 5499
mp 2162 2414 5500
= 4309 2154
imp 5502 89
all 5503
imp 5504 89
imp 5505 89
all 5506
imp 5507 89
= 2152 4301
imp 5509 89
all 5510
imp 5511 89
imp 5512 89
all 5513
imp 5514 89
= 5197 4667
imp 5516 89
all 5517
imp 5518 89
imp 5519 89
all 5520
imp 5521 89
imp 5150 5204
imp 5522 5523
spec 5320 5 5321
spec 5524 17 5525
= 5272 4667
imp 5527 89
all 5528
imp 5529 89
imp 5530 89
all 5531
imp 5532 89
imp 5150 5533
spec 5359 5 5360
spec 5534 122 5535
mp 5188 5536 5283
mp 5515 5526 5537
subst 1023 5 1 2414 2524
subst 5381 1 5 5539 5385
mp 5508 5538 5540
intro 5541
mp 2163 5501 5542
intro 5543
intro 5544
intro 5545
gen 5546
gen 5547
gen 5548
gen 5549
gen 5550
mp 2173 5140 5551
intro 5552
* 0 17
+ 137 5554
= 5555 1
= 2107 1
add0 17
law 5558
= 2107 123
spec 49 1 2414
refl 2108
law 5562
subst 5560 48 0 5561 5563
subst 5557 3717 17 5559 5564
subst 5556 2108 17 5565 2414
= 1 5555
= 5555 138
spec 49 5 2414
refl 2107
law 5570
subst 5568 2106 0 5569 5571
subst 5556 3143 122 3149 5572
subst 5567 2107 122 5573 5571
subst 4904 2107 17 5566 5574
mp 4874 2414 5575
intro 5576
gen 5577
mp 2111 2414 5578
intro 5579
dne 5580
mp 37 2414 5581
intro 5582
gen 5583
mp 2114 2414 5584
intro 5585
dne 5586
intro 5587
mp 2116 2414 5588
+ 137 2106
= 5590 2108
imp 5591 89
all 5592
imp 5593 89
imp 5594 89
all 5595
imp 5596 89
+ 17 2106
= 5598 2108
imp 5599 89
all 5600
imp 5601 89
imp 5602 89
all 5603
imp 5604 89
spec 2104 0 2414
spec 5605 5 5606
subst 5597 5 1 2414 5607
intro 5608
mp 2117 5589 5609
intro 5610
gen 5611
gen 5612
mp 2122 5553 5613
intro 5614
+ 5 4842
+ 5 70
= 5616 5617
imp 5618 89
all 5619
imp 5620 89
spec 2101 0 2414
+ 1 4838
= 5623 5623
spec 5619 0 2414
refl 5623
law 5626
mp 5624 5625 5627
intro 5628
mp 5621 5622 5629
intro 5630
gen 5631
gen 5632
mp 2105 5615 5633
intro 5634
= 5293 4667
imp 5636 89
all 5637
imp 5638 89
imp 5639 89
all 5640
+ 374 4721
= 5303 5642
imp 5643 89
all 5644
imp 5645 89
imp 5646 89
all 5647
imp 5648 89
+ 700 5225
+ 522 5227
= 5650 5651
imp 5652 89
all 5653
imp 5654 89
imp 5655 89
all 5656
imp 5657 89
* 700 143
+ 529 5659
= 5660 5642
imp 5661 89
all 5662
imp 5663 89
spec 5656 145 2414
* 529 145
+ 522 5666
* 529 25
+ 137 5668
= 5667 5669
spec 5662 25 2414
= 5660 1
* 529 122
+ 522 5673
+ 5674 4664
* 700 137
+ 529 5676
* 700 17
+ 5677 5678
= 5679 1
* 529 17
+ 374 5681
+ 5682 4664
+ 522 4963
+ 5684 5678
= 5685 1
+ 5293 5681
+ 522 5678
+ 5688 4963
= 5689 1
+ 4667 5681
+ 4720 4963
= 5692 1
* 1 529
* 17 529
+ 5695 137
+ 5694 5696
* 700 145
+ 374 5698
= 1 5699
= 5699 1
+ 5694 5695
+ 137 5702
* 122 700
+ 1349 5704
+ 374 5705
= 5706 1
+ 137 5695
+ 5694 5708
+ 374 5704
+ 1349 5710
+ 1349 1
= 5711 5712
+ 374 1
= 5714 2900
spec 15 137 2414
spec 5715 5695 5716
refl 5709
law 5718
subst 5713 5708 5696 5717 5719
+ 374 5712
+ 1349 5714
= 5721 5722
+ 522 8
+ 522 1
+ 5 5725
= 5724 5726
all 5727
spec 34 137 2414
spec 5728 5694 5729
spec 5723 5695 5730
subst 5707 5709 5697 5720 5731
= 5699 5714
= 5698 1
* 529 42
* 700 2058
= 5736 1
+ 4666 5681
+ 4719 4963
= 5739 1
+ 5694 5681
+ 1349 4963
= 5742 5712
* 1 700
= 4721 5744
spec 66 529 2414
spec 5745 17 5746
refl 5741
law 5748
subst 5743 5681 5695 5747 5749
+ 1 4963
= 5739 5751
spec 5745 1 5746
refl 5738
law 5754
subst 5752 4666 5694 5753 5755
subst 5740 5741 5702 5750 5756
* 700 8
+ 4719 4721
= 5758 5759
* 1161 8
+ 5225 5227
= 5761 5762
all 5763
spec 74 529 2414
spec 5764 1 5765
spec 5760 17 5766
subst 5737 5738 5702 5757 5767
= 5698 4721
+ 1 122
= 123 5770
spec 15 17 2414
spec 5771 1 5772
refl 5668
law 5774
subst 5769 25 42 5773 5775
subst 5734 5735 5702 5768 5776
refl 5669
law 5778
subst 5733 5668 5702 5777 5779
subst 5701 5703 5697 5732 5780
subst 5700 5669 5697 5781 5779
+ 5694 137
+ 5783 5695
+ 1349 374
+ 5785 5704
= 5786 1
+ 5785 1
= 5788 5722
* 17 1161
+ 5790 5
+ 5791 1
+ 5790 8
= 5792 5793
all 5794
spec 23 5694 2414
spec 5795 137 5796
spec 5789 5695 5797
subst 5787 5709 5697 5720 5798
+ 5783 5681
+ 5785 4963
= 5801 5788
refl 5800
law 5803
subst 5802 5681 5695 5747 5804
= 5692 5751
= 4720 1
+ 137 5694
spec 5715 5694 5716
= 4720 5714
refl 4667
law 5811
subst 5810 4666 5694 5753 5812
subst 5807 5808 5783 5809 5813
refl 5691
law 5815
subst 5806 4667 5783 5814 5816
subst 5693 5800 5784 5805 5817
subst 5693 5784 5697 5799 5818
subst 5693 5697 5669 5782 5819
= 5689 5751
refl 5687
law 5822
subst 5821 5293 4667 2414 5823
subst 5690 5691 5669 5820 5824
+ 5695 374
+ 1196 5826
= 1 5689
+ 1196 374
+ 5829 5695
* 17 700
+ 5831 522
+ 5832 5704
= 5833 1
+ 374 5695
+ 1196 5835
+ 522 5704
+ 5831 5837
+ 5831 1
= 5838 5839
+ 1 522
= 5725 5841
spec 15 374 2414
spec 5842 5695 5843
refl 5836
law 5845
subst 5840 5835 5826 5844 5846
+ 5832 1
+ 5831 5725
= 5848 5849
* 122 1161
+ 5851 5
+ 5852 1
+ 5851 8
= 5853 5854
all 5855
spec 23 1196 2414
spec 5856 374 5857
spec 5850 5695 5858
subst 5834 5836 5827 5847 5859
+ 5829 5681
+ 5832 4963
= 5862 5848
refl 5861
law 5864
subst 5863 5681 5695 5747 5865
= 5688 1
+ 374 1196
spec 5842 1196 5843
= 5688 5725
spec 5745 5 5746
refl 5293
law 5872
subst 5870 4664 1196 5871 5873
subst 5867 5868 5829 5869 5874
subst 5821 5293 5829 5875 5823
subst 5690 5861 5830 5866 5876
subst 5690 5830 5827 5860 5877
subst 5828 5687 5827 5878 5823
+ 5826 1196
+ 5704 522
+ 5881 5831
= 5882 1
+ 5695 5829
+ 5704 5839
+ 5704 1
+ 5831 5886
= 5885 5887
* 137 1161
+ 5889 8
+ 5889 1
+ 5 5891
= 5890 5892
all 5893
spec 34 5695 2414
spec 5894 1196 5895
spec 5888 374 5896
+ 5695 5868
+ 522 5831
+ 5704 5899
= 5900 5886
refl 5898
law 5902
subst 5901 5868 5829 5869 5903
+ 5881 1
+ 5704 5725
= 5905 5906
+ 5889 5
+ 5908 1
= 5909 5890
all 5910
spec 23 5695 2414
spec 5911 374 5912
spec 5907 1196 5913
subst 5883 5898 5884 5904 5914
subst 5883 5884 5827 5897 5915
+ 5826 4664
+ 5881 5678
= 5918 5905
refl 5917
law 5920
subst 5919 4664 1196 5871 5921
+ 1 5678
= 5685 5923
= 5684 1
= 5684 5725
refl 5682
law 5927
subst 5926 5681 5695 5747 5928
subst 5925 5835 5826 5844 5929
refl 5683
law 5931
subst 5924 5682 5826 5930 5932
subst 5686 5917 5880 5922 5933
subst 5686 5880 5827 5916 5934
subst 5686 5827 5687 5879 5935
subst 5686 5687 5669 5825 5936
= 5679 5923
refl 5675
law 5939
subst 5938 5674 5682 2414 5940
subst 5680 5683 5669 5937 5941
* 122 529
+ 5943 522
+ 1196 5944
= 1 5679
+ 5944 1196
* 137 700
+ 5948 529
+ 5949 5831
= 5950 1
+ 1196 522
+ 5943 5952
+ 5948 5839
+ 5948 1
+ 5831 5955
= 5954 5956
* 374 1161
+ 5958 8
+ 5958 1
+ 5 5960
= 5959 5961
all 5962
spec 34 5943 2414
spec 5963 1196 5964
spec 5957 522 5965
+ 522 1196
+ 5943 5967
+ 529 5831
+ 5948 5969
= 5970 5955
+ 529 1
+ 1 529
= 5972 5973
spec 15 522 2414
spec 5974 1196 5975
refl 5968
law 5977
subst 5971 5967 5952 5976 5978
+ 5949 1
+ 5948 5972
= 5980 5981
+ 5958 5
+ 5983 1
= 5984 5959
all 5985
spec 23 5943 2414
spec 5986 522 5987
spec 5982 1196 5988
subst 5951 5968 5953 5979 5989
subst 5951 5953 5945 5966 5990
+ 5944 4664
+ 5949 5678
= 5993 5980
refl 5992
law 5995
subst 5994 4664 1196 5871 5996
= 5677 1
+ 522 5943
spec 5974 5943 5975
= 5677 5972
spec 5745 122 5746
refl 5674
law 6003
subst 6001 5673 5943 6002 6004
subst 5998 5999 5944 6000 6005
subst 5938 5674 5944 6006 5940
subst 5680 5992 5947 5997 6007
subst 5680 5947 5945 5991 6008
subst 5946 5675 5945 6009 5940
+ 1196 5943
+ 522 6011
+ 5831 5948
+ 529 6013
= 6014 1
+ 1196 5999
+ 529 5948
+ 5831 6017
= 6018 5839
refl 6016
law 6020
subst 6019 5999 5944 6000 6021
+ 529 5839
+ 5831 5972
= 6023 6024
+ 700 8
+ 700 1
+ 5 6027
= 6026 6028
all 6029
spec 34 522 2414
spec 6030 1196 6031
spec 6025 5943 6032
subst 6015 6016 5945 6022 6033
= 5660 5972
= 5659 1
* 529 2058
* 700 1996
= 6038 1
+ 4664 5673
+ 5678 5676
= 6041 1
+ 1196 5673
+ 5831 5676
= 6044 5839
refl 6043
law 6046
subst 6045 5673 5943 6002 6047
+ 1 5676
= 6041 6049
refl 6040
law 6051
subst 6050 4664 1196 5871 6052
subst 6042 6043 6011 6048 6053
* 700 25
+ 5678 4721
= 6055 6056
spec 5764 5 5765
spec 6057 122 6058
subst 6039 6040 6011 6054 6059
= 5659 4721
spec 3137 5 3138
refl 5666
law 6063
subst 6061 145 2058 6062 6064
subst 6036 6037 6011 6060 6065
refl 5667
law 6067
subst 6035 5666 6011 6066 6068
subst 5672 6012 5945 6034 6069
subst 5672 5945 5675 6010 6070
subst 5672 5675 5669 5942 6071
mp 5670 5671 6072
intro 6073
mp 5664 5665 6074
intro 6075
mp 5658 2414 6076
intro 6077
gen 6078
mp 5638 2414 6079
intro 6080
dne 6081
mp 5649 2414 6082
intro 6083
gen 6084
mp 5641 2414 6085
intro 6086
dne 6087
mp 5522 2414 6088
intro 6089
gen 6090
mp 2013 2414 6091
intro 6092
dne 6093
mp 5515 2414 6094
intro 6095
gen 6096
mp 2016 2414 6097
intro 6098
dne 6099
intro 6100
intro 6101
gen 6102
gen 6103
gen 6104
gen 6105
mp 2095 5635 6106
intro 6107
imp 274 1959
imp 131 6109
spec 224 5 2414
spec 6110 1 6111
+ 5 137
= 675 6113
imp 6114 89
all 6115
imp 6116 89
imp 6117 131
imp 2089 6118
+ 5 374
= 179 6120
imp 6121 89
all 6122
imp 6123 89
imp 6124 118
imp 4317 6125
all 6126
spec 2066 17 2414
spec 6127 5 6128
spec 6119 1 6129
mp 1925 6130 2414
= 123 2058
imp 6132 89
all 6133
imp 6134 89
imp 645 3867
imp 4557 6136
= 572 17
imp 6138 89
all 6139
imp 6140 89
imp 118 4399
imp 6141 6142
all 6143
spec 135 6 2414
spec 6144 17 6145
spec 6137 42 6146
mp 1178 6147 2414
spec 6133 1 2414
mp 3711 6149 5773
intro 6150
mp 6135 6148 6151
mp 2062 6131 6152
mp 118 6112 6153
= 7 1999
imp 6155 89
all 6156
imp 6157 89
= 179 6113
imp 6159 89
all 6160
imp 6161 89
imp 6162 118
imp 2082 6163
spec 6127 1 6128
spec 6164 5 6165
+ 137 2000
= 4464 6167
imp 6168 89
all 6169
imp 6170 89
imp 6171 89
all 6172
imp 6173 89
imp 2089 6174
= 5325 4301
imp 6176 89
all 6177
imp 6178 89
imp 6179 89
all 6180
imp 6181 89
imp 4317 6182
all 6183
spec 1937 17 2414
spec 6184 5 6185
spec 6175 1 6186
mp 1925 6187 2414
mp 1934 6166 6188
= 123 1999
imp 6190 89
all 6191
imp 6192 89
imp 645 196
imp 4266 6194
+ 5 17
imp 118 3867
imp 4262 6197
all 6198
spec 135 203 2414
spec 6199 17 6200
spec 6195 6196 6201
mp 433 6202 2414
= 18 6196
spec 6191 5 2414
spec 5771 5 5772
mp 6204 6205 6206
intro 6207
mp 6193 6203 6208
mp 6158 6189 6209
mp 214 6154 6210
intro 6211
intro 6212
intro 6213
gen 6214
gen 6215
gen 6216
mp 2073 6108 6217
intro 6218
= 179 17
imp 6220 89
all 6221
imp 6222 89
spec 191 5 2414
+ 2058 1
= 6225 17
imp 6226 89
all 6227
imp 6228 89
= 675 1996
imp 6230 89
all 6231
imp 6232 89
+ 1996 1
= 6234 5
imp 6235 89
all 6236
imp 6237 89
imp 6238 3867
imp 6233 6239
spec 6144 42 6145
spec 6240 5 6241
mp 2062 6242 2414
imp 196 6238
imp 2082 6244
+ 17 374
+ 6246 1
= 6247 5
imp 6248 89
all 6249
imp 6250 89
imp 196 6251
imp 4317 6252
all 6253
spec 2056 17 2414
spec 6254 1 6255
spec 6245 5 6256
mp 1934 6257 6188
imp 282 433
spec 569 5 2414
spec 6259 1 6260
mp 210 6261 2414
mp 389 6258 6262
mp 6229 6243 6263
mp 6223 6224 6264
intro 6265
dne 6266
intro 6267
intro 6268
gen 6269
gen 6270
gen 6271
mp 2067 6219 6272
intro 6273
= 25 178
imp 6275 89
all 6276
imp 6277 89
= 123 293
imp 6279 89
all 6280
imp 6281 89
imp 3867 131
imp 6282 6283
= 138 17
imp 6285 89
all 6286
imp 6287 89
imp 118 645
imp 6288 6289
all 6290
spec 135 5 2414
spec 6291 6 6292
spec 6284 1 6293
spec 112 5 2414
mp 6278 6294 6295
mp 196 6296 2414
+ 122 137
+ 6298 1
= 6299 17
imp 6300 89
all 6301
imp 6302 89
= 169 17
imp 6304 89
all 6305
imp 6306 89
= 6299 145
imp 6308 89
all 6309
imp 6310 89
+ 137 374
+ 6312 1
= 6313 143
imp 6314 89
all 6315
imp 6316 89
= 144 5
imp 6318 89
all 6319
imp 6320 89
= 6313 5
imp 6322 89
all 6323
imp 6324 89
imp 6321 6325
imp 6317 6326
+ 374 522
+ 6328 1
= 6329 17
imp 6330 89
all 6331
imp 6332 89
= 6329 5
imp 6334 89
all 6335
imp 6336 89
imp 118 6337
imp 6333 6338
all 6339
spec 135 1999 2414
spec 6340 25 6341
spec 6327 5 6342
= 123 122
imp 6344 89
all 6345
imp 6346 89
= 138 137
imp 6348 89
all 6349
imp 6350 89
= 5714 5
imp 6352 89
all 6353
imp 6354 89
+ 137 5
= 6313 6356
imp 6357 89
all 6358
imp 6359 89
imp 6355 6360
imp 6351 6361
= 5714 374
imp 6363 89
all 6364
imp 6365 89
+ 374 17
+ 6367 1
= 6368 485
imp 6369 89
all 6370
imp 6371 89
imp 118 6372
imp 6366 6373
all 6374
= 5725 122
imp 6376 89
all 6377
imp 6378 89
+ 522 17
+ 6380 1
= 6381 145
imp 6382 89
all 6383
imp 6384 89
imp 118 6385
imp 6379 6386
all 6387
all 6388
spec 154 17 2414
spec 6389 17 6390
spec 6375 122 6391
spec 6362 1 6392
spec 102 17 2414
mp 6347 6393 6394
= 2000 5
imp 6396 89
all 6397
imp 6398 89
imp 202 6355
imp 6399 6400
spec 971 122 2414
spec 6401 1 6402
+ 143 2000
= 2009 6404
imp 6405 89
all 6406
imp 6407 89
imp 6408 89
all 6409
imp 6410 89
imp 6411 4756
imp 4756 6411
imp 6413 89
imp 6412 6414
+ 6367 2153
= 2152 6416
imp 6417 89
all 6418
imp 6419 89
imp 6420 89
all 6421
imp 6422 89
imp 6423 6399
imp 6399 6423
imp 6425 89
imp 6424 6426
imp 6427 89
+ 2031 4666
= 5333 6429
imp 6430 89
all 6431
imp 6432 89
imp 6433 89
all 6434
imp 6435 89
= 2153 5
imp 6437 89
all 6438
imp 6439 89
imp 6436 6440
imp 6440 6436
imp 6442 89
imp 6441 6443
imp 6444 89
all 6445
spec 2046 122 2414
spec 6446 17 6447
spec 6428 1 6448
mp 6412 2414 2414
intro 6450
intro 6451
mp 6415 6449 6452
intro 6453
dne 6454
= 1 145
refl 25
law 6457
subst 6456 25 5 2414 6458
subst 5180 5 25 6459 2414
mp 6411 6455 6460
mp 4756 6403 6461
mp 202 6462 2414
mp 645 6395 6463
mp 6311 6343 6464
= 145 1
imp 6466 6321
spec 120 25 2414
spec 6467 5 6468
mp 115 6469 2414
mp 6307 6465 6470
intro 6471
= 122 1
imp 6473 89
imp 4399 6474
spec 199 17 2414
spec 6475 5 6476
mp 4262 6477 2414
= 3143 1
= 3143 123
subst 827 1 0 2414 3478
refl 3717
law 6482
subst 6480 0 1 6481 6483
subst 6479 25 5 2414 6484
= 1 3143
subst 6486 3717 17 5559 6483
subst 6473 3717 5 6485 6487
mp 37 6478 6488
intro 6489
mp 202 6472 6490
mp 6303 2414 6491
intro 6492
gen 6493
mp 117 6297 6494
intro 6495
dne 6496
intro 6497
intro 6498
gen 6499
gen 6500
gen 6501
mp 2057 6274 6502
intro 6503
imp 4763 4756
spec 1913 17 2414
spec 6505 1 6506
+ 2031 1915
+ 3143 1917
= 6508 6509
imp 6510 89
all 6511
imp 6512 89
imp 6513 89
all 6514
imp 6515 89
+ 1999 1997
+ 3717 2000
= 6517 6518
imp 6519 89
all 6520
imp 6521 89
imp 6522 89
all 6523
imp 6524 89
= 2074 4571
imp 6526 89
all 6527
imp 6528 89
imp 6529 89
all 6530
imp 6531 89
imp 6525 6532
+ 1996 2151
+ 1999 2153
= 6534 6535
imp 6536 89
all 6537
imp 6538 89
imp 6539 89
all 6540
imp 6541 89
imp 6542 4308
all 6543
+ 1996 4664
+ 1999 4666
= 6545 6546
imp 6547 89
all 6548
imp 6549 89
imp 6550 89
all 6551
imp 6552 89
= 5142 5341
imp 6554 89
all 6555
imp 6556 89
imp 6557 89
all 6558
imp 6559 89
imp 6553 6560
all 6561
all 6562
spec 2021 17 2414
spec 6563 1 6564
spec 6544 0 6565
spec 6533 5 6566
+ 137 122
+ 6568 1997
= 6569 2075
imp 6570 89
all 6571
imp 6572 89
imp 6573 89
all 6574
imp 6575 89
= 1 3717
refl 3108
law 6578
subst 6577 3108 5 3721 6579
refl 8
law 6581
spec 6175 8 6186
mp 2039 6583 2414
subst 6174 8 8 6582 6584
subst 6576 5 3108 6580 6585
mp 6516 6567 6586
mp 4452 6507 6587
intro 6588
mp 2040 2414 6589
= 6508 1927
imp 6591 89
all 6592
imp 6593 89
imp 6594 89
all 6595
imp 6596 89
+ 6568 2000
= 4464 6598
imp 6599 89
all 6600
imp 6601 89
imp 6602 89
all 6603
imp 6604 89
imp 6576 6605
spec 6184 8 6185
spec 6606 5 6607
+ 3145 2000
= 4464 6609
imp 6610 89
all 6611
imp 6612 89
imp 6613 89
all 6614
imp 6615 89
imp 6532 6525
imp 4308 6542
all 6618
imp 6560 6553
all 6620
all 6621
spec 2026 17 2414
spec 6622 1 6623
spec 6619 0 6624
spec 6617 5 6625
spec 4764 1 4765
mp 776 6627 2414
mp 4452 6626 6628
subst 6616 8 8 6582 6629
subst 6576 3108 5 3721 6630
mp 6597 6608 6631
intro 6632
mp 2041 6590 6633
intro 6634
gen 6635
gen 6636
gen 6637
mp 2047 6504 6638
intro 6639
= 1916 4445
imp 6641 89
all 6642
imp 6643 89
imp 6644 89
all 6645
imp 6646 89
* 122 0
+ 17 6648
= 6649 1904
imp 6650 89
all 6651
imp 6652 89
spec 6645 0 2414
= 5616 4144
spec 6651 1 2414
= 6649 1
= 158 1
+ 0 158
= 1 6659
= 6659 1
+ 0 3814
spec 3 3814 2414
= 6659 2
= 248 1395
spec 66 17 2414
spec 6665 1 6666
refl 4144
law 6668
subst 6664 70 3814 6667 6669
subst 6661 6662 3814 6663 6670
subst 6660 4144 3814 6671 6669
subst 6658 3814 4144 6672 6667
= 1 158
refl 70
law 6675
subst 6674 70 5 2414 6676
subst 1959 70 4144 6673 6677
= 6649 25
mul0 17
law 6680
refl 5616
law 6682
subst 6679 4842 0 6681 6683
subst 6657 3108 5 3721 6684
subst 6657 5 4144 6678 6685
mp 6655 6656 6686
intro 6687
mp 6653 6654 6688
intro 6689
mp 6647 2414 6690
intro 6691
gen 6692
mp 771 2414 6693
intro 6694
dne 6695
intro 6696
gen 6697
gen 6698
mp 2030 6640 6699
intro 6700
+ 122 374
+ 6702 2151
+ 6298 2153
= 6703 6704
imp 6705 89
all 6706
imp 6707 89
imp 6708 89
all 6709
imp 6710 89
+ 137 522
+ 6712 4664
+ 6312 4666
= 6713 6714
imp 6715 89
all 6716
imp 6717 89
imp 6718 89
all 6719
imp 6720 89
* 522 17
+ 6702 6722
= 6723 6704
imp 6724 89
all 6725
imp 6726 89
spec 6719 5 2414
spec 6725 1 2414
= 6723 1
+ 17 2009
+ 374 6722
+ 122 6732
= 6733 1
+ 17 2010
+ 122 4300
= 6736 1
* 1 374
+ 6738 1999
+ 6298 2151
= 1 6740
= 6740 1
+ 1999 6738
+ 6298 1275
= 6744 1
+ 6738 122
+ 17 6746
+ 1275 1
+ 122 6748
+ 1275 123
= 6749 6750
+ 137 8
+ 5 138
= 6752 6753
all 6754
spec 34 17 2414
spec 6755 6738 6756
spec 6751 122 6757
+ 122 6738
+ 17 6759
+ 137 1275
+ 122 6761
= 6762 123
spec 3137 6738 3138
refl 6760
law 6765
subst 6763 6759 6746 6764 6766
+ 122 138
= 6299 6768
+ 6356 1
= 6770 6752
all 6771
spec 23 17 2414
spec 6772 122 6773
spec 6769 6738 6774
subst 6745 6760 6747 6767 6775
subst 6745 6747 6739 6758 6776
= 6740 6299
* 1 522
= 2153 6779
spec 66 374 2414
spec 6780 1 6781
refl 2001
law 6783
subst 6778 2000 6738 6782 6784
subst 6742 6743 6739 6777 6785
subst 6741 2001 6739 6786 6784
= 6736 123
= 4300 1
= 4300 138
refl 2010
law 6791
subst 6790 2000 6738 6782 6792
subst 6789 6759 6746 6764 6793
refl 6735
law 6795
subst 6788 2010 6746 6794 6796
subst 6737 6747 6739 6758 6797
subst 6737 6739 2001 6787 6798
= 6733 123
refl 6731
law 6801
subst 6800 2009 2010 2414 6802
subst 6734 6735 2001 6799 6803
+ 1119 1996
= 1 6733
+ 1119 137
+ 17 6807
* 17 522
+ 6809 1
+ 122 6810
+ 6809 123
= 6811 6812
spec 6755 1119 6756
spec 6813 137 6814
= 6732 1
+ 137 1119
spec 5715 1119 5716
= 6732 5714
spec 6780 5 6781
refl 2009
law 6821
subst 6819 1997 1119 6820 6822
subst 6816 6817 6807 6818 6823
subst 6800 2009 6807 6824 6802
subst 6734 6808 6805 6815 6825
subst 6806 6731 6805 6826 6802
+ 1996 1119
+ 6702 6809
= 6829 1
+ 17 6817
+ 374 6809
+ 122 6832
= 6833 123
refl 6831
law 6835
subst 6834 6817 6807 6818 6836
+ 6702 1
+ 122 5714
= 6838 6839
spec 6772 137 6773
spec 6840 1119 6841
subst 6830 6831 6808 6837 6842
subst 6830 6808 6805 6815 6843
= 6723 6838
refl 1998
law 6846
subst 6845 1997 1119 6820 6847
subst 6730 6828 6805 6844 6848
subst 6730 6805 6731 6827 6849
subst 6730 6731 2001 6804 6850
mp 2002 6729 6851
intro 6852
mp 6727 6728 6853
intro 6854
mp 6721 2414 6855
intro 6856
gen 6857
mp 2013 2414 6858
intro 6859
dne 6860
mp 6711 2414 6861
intro 6862
gen 6863
mp 2016 2414 6864
intro 6865
dne 6866
intro 6867
gen 6868
gen 6869
gen 6870
gen 6871
mp 2027 6701 6872
intro 6873
= 6732 2154
imp 6875 89
all 6876
imp 6877 89
spec 5290 5 2414
spec 6876 1 2414
= 6731 6735
+ 1 6732
+ 1 4300
= 6882 6883
= 6732 4300
imp 6884 6885
+ 1 5674
= 6887 13
= 5674 5
imp 6888 6889
all 6890
spec 46 2009 2414
spec 6891 2010 6892
spec 6886 17 6893
= 1 6736
subst 6895 6735 6739 6798 6796
subst 6742 6739 6735 6896 6786
subst 6730 2001 6735 6897 2414
= 1 6723
subst 6899 1998 6805 6849 6847
subst 6734 6805 1998 6900 6826
subst 6734 1998 6735 6898 6901
mp 6881 6894 6902
mp 2011 6880 6903
intro 6904
mp 6878 6879 6905
intro 6906
mp 5292 2414 6907
intro 6908
gen 6909
mp 2004 2414 6910
intro 6911
dne 6912
mp 2161 2414 6913
intro 6914
gen 6915
mp 2007 2414 6916
intro 6917
dne 6918
intro 6919
gen 6920
gen 6921
gen 6922
gen 6923
mp 2022 6874 6924
intro 6925
+ 158 1
= 6927 137
imp 6928 89
imp 1785 6929
imp 6930 89
imp 6931 89
all 6932
imp 6933 89
imp 503 6934
imp 6935 89
imp 4505 6936
imp 6937 89
imp 6938 89
all 6939
imp 3444 89
imp 433 6941
imp 6942 89
imp 6943 89
all 6944
imp 6945 89
imp 235 6946
imp 6947 89
imp 1803 6948
imp 6949 89
imp 6950 89
all 6951
imp 6952 89
spec 1811 17 2414
spec 6953 5 6954
= 1916 4477
imp 6956 89
all 6957
imp 6958 89
imp 6959 89
all 6960
imp 6961 89
spec 6960 1 2414
+ 122 4842
= 5617 6964
spec 1986 0 2414
= 1903 1
+ 158 17
= 6968 1
+ 137 6648
= 1 6970
= 6970 1
= 6970 138
refl 6964
law 6974
subst 6973 4842 0 6681 6975
subst 6972 3143 122 3149 6976
subst 6971 6964 122 6977 6975
= 157 374
imp 6979 89
imp 1952 6980
imp 6981 89
imp 6982 89
all 6983
imp 6984 89
imp 369 6985
imp 6986 89
imp 4812 6987
imp 6988 89
imp 2630 2435
= 4525 374
imp 6991 89
all 6992
imp 6993 89
imp 6994 89
imp 1785 6995
imp 6996 89
imp 369 6997
imp 6998 89
imp 6990 6999
imp 7000 89
imp 7001 6928
imp 6989 7002
imp 2123 963
+ 4893 1
= 7005 522
imp 7006 89
imp 4651 7007
imp 7008 89
imp 7009 89
all 7010
imp 7011 89
imp 1578 7012
imp 7013 89
imp 7004 7014
imp 7015 89
imp 2123 3431
= 2139 522
imp 7018 89
all 7019
imp 7020 89
imp 7021 89
imp 1952 7022
imp 7023 89
imp 1578 7024
imp 7025 89
imp 7017 7026
imp 7027 89
imp 7028 1954
imp 7016 7029
all 7030
= 1786 529
imp 7032 89
imp 1785 7033
imp 7034 89
imp 7035 89
all 7036
imp 7037 89
imp 503 7038
imp 7039 89
imp 1781 7040
imp 7041 89
= 1 522
imp 1780 7043
= 1815 529
imp 7045 89
all 7046
imp 7047 89
imp 7048 89
imp 433 7049
imp 7050 89
imp 503 7051
imp 7052 89
imp 7044 7053
imp 7054 89
= 1766 522
imp 7055 7056
imp 7042 7057
all 7058
all 7059
spec 1982 122 2414
spec 7060 17 7061
spec 7031 1 7062
spec 7003 5 7063
mp 6938 7064 2414
mp 2186 7065 2414
subst 6969 122 6964 6978 7066
+ 3814 5
= 1 6968
= 6968 42
refl 1833
law 7071
subst 7070 70 3814 6667 7072
subst 7069 1833 7068 7073 7072
+ 5 3814
spec 3711 3814 3712
= 1903 25
refl 5617
law 7078
subst 7077 70 3814 6667 7079
subst 6967 7075 7068 7076 7080
subst 6967 7068 1833 7074 7081
subst 6967 1833 6964 7067 7082
mp 6965 6966 7083
intro 7084
mp 1988 6963 7085
intro 7086
mp 6962 2414 7087
intro 7088
gen 7089
mp 6940 6955 7090
intro 7091
dne 7092
intro 7093
gen 7094
gen 7095
gen 7096
mp 1995 6926 7097
intro 7098
imp 2630 1780
+ 1943 1
= 7101 374
imp 7102 89
imp 1952 7103
imp 7104 89
imp 7105 89
all 7106
imp 7107 89
imp 369 7108
imp 7109 89
imp 7100 7110
imp 7111 89
imp 7001 1790
imp 7112 7113
imp 369 7114
imp 7028 1957
imp 7016 7116
imp 1578 7117
all 7118
imp 7056 89
imp 433 7120
imp 7121 89
imp 7055 7122
imp 7042 7123
imp 503 7124
all 7125
all 7126
spec 1976 122 2414
spec 7127 17 7128
spec 7119 5 7129
spec 7115 1 7130
mp 503 7131 5107
mp 1797 7132 2414
mp 1826 7133 2414
mp 1767 2414 2414
intro 7135
intro 7136
mp 1769 7134 7137
intro 7138
dne 7139
mp 1767 2414 7140
intro 7141
= 455 1
spec 3 1 2414
= 455 13
= 358 1
= 358 3814
refl 69
law 7148
subst 7147 17 0 2414 7149
subst 7146 2106 0 5569 7150
refl 1766
law 7152
subst 7145 69 0 7151 7153
subst 7143 2 1 7144 7154
subst 7143 1 122 5118 7155
mp 1767 2414 7156
intro 7157
mp 2625 7142 7158
intro 7159
dne 7160
intro 7161
intro 7162
gen 7163
gen 7164
gen 7165
gen 7166
mp 1983 7099 7167
intro 7168
mp 1794 2414 2414
intro 7170
intro 7171
mp 1796 2414 7172
intro 7173
dne 7174
mp 503 7175 2414
= 455 137
imp 7177 89
imp 4266 7178
imp 7179 89
* 374 137
+ 7181 1
= 7182 522
imp 7183 89
imp 4651 7184
imp 7185 89
= 5 17
imp 7187 89
imp 6473 7188
+ 1943 5
= 7190 374
imp 7191 89
imp 521 7192
imp 7193 89
+ 7181 17
= 7195 522
imp 7196 89
imp 5154 7197
imp 7198 89
imp 4903 4954
imp 7199 7200
= 572 529
imp 7202 89
all 7203
imp 7204 89
* 522 374
+ 7206 122
= 7207 529
imp 7208 89
imp 7205 7209
imp 7210 89
imp 2902 6474
imp 7212 89
imp 4925 7213
imp 7211 7214
all 7215
* 529 522
+ 7217 17
= 7218 700
imp 7219 89
imp 4936 7220
imp 7221 89
= 522 5
imp 7223 1960
imp 7224 89
imp 4951 7225
imp 7222 7226
all 7227
all 7228
spec 4982 122 4999
spec 7229 5 7230
spec 7216 1 7231
spec 7201 17 7232
mp 7194 7233 2414
mp 4876 7234 2414
mp 7187 2414 2414
intro 7236
intro 7237
mp 7189 7235 7238
intro 7239
dne 7240
subst 7186 5 17 7241 2414
intro 7242
mp 4876 7243 5015
mp 1948 2414 7244
intro 7245
gen 7246
mp 4869 2414 7247
intro 7248
dne 7249
intro 7250
mp 4870 7251 5029
intro 7252
mp 4266 7253 5037
intro 7254
mp 369 5050 2414
mp 4873 7255 7256
intro 7257
mp 1787 2414 2414
intro 7259
intro 7260
mp 1789 2414 7261
intro 7262
dne 7263
mp 1787 7258 7264
intro 7265
mp 1785 2414 2414
intro 7267
intro 7268
mp 1789 2414 7269
intro 7270
dne 7271
mp 1785 7266 7272
intro 7273
mp 1790 7274 2414
mp 7180 2414 7275
intro 7276
gen 7277
mp 1792 7176 7278
intro 7279
dne 7280
intro 7281
intro 7282
intro 7283
gen 7284
gen 7285
gen 7286
gen 7287
mp 1977 7169 7288
intro 7289
= 374 203
imp 7291 89
all 7292
spec 347 137 2414
spec 4401 137 4406
mp 4391 7295 4416
intro 5013
intro 7297
mp 1947 2414 7298
intro 7299
dne 7300
mp 1942 7296 7301
mp 1578 7294 7302
= 137 17
imp 1958 89
imp 7304 7305
imp 7306 89
= 572 6
imp 7308 89
all 7309
imp 7310 89
* 203 137
+ 7312 122
= 7313 522
imp 7314 89
imp 7311 7315
imp 7316 89
* 203 17
+ 7318 5
= 7319 522
imp 7320 89
imp 183 7321
imp 7322 89
= 123 374
imp 7324 89
all 7325
imp 7326 89
= 5714 122
imp 7328 89
all 7329
imp 7330 89
= 5725 5
imp 7332 89
all 7333
imp 7334 89
= 8 522
imp 7336 89
all 7337
imp 7338 89
imp 7339 4926
imp 7335 7340
spec 224 137 2414
spec 7341 17 7342
= 675 178
imp 7344 89
all 7345
imp 7346 89
* 6 122
+ 7348 17
= 7349 529
+ 58 137
= 7351 529
imp 7352 373
imp 7350 7353
imp 7347 7354
= 572 293
imp 7356 89
all 7357
imp 7358 89
* 178 5
+ 7360 122
= 7361 700
* 178 1
+ 7363 374
= 7364 700
imp 7365 214
imp 7362 7366
imp 7359 7367
all 7368
= 4888 571
imp 7370 89
all 7371
imp 7372 89
+ 2696 137
= 7374 1161
= 597 1161
imp 7376 214
imp 7375 7377
imp 7373 7378
all 7379
all 7380
= 579 4983
= 582 4983
imp 7383 214
imp 7382 7384
imp 577 7385
all 7386
all 7387
all 7388
v n11
= 579 7390
= 582 7390
imp 7392 214
imp 7391 7393
imp 577 7394
all 7395
all 7396
all 7397
all 7398
spec 591 522 2414
spec 7399 1 7400
spec 7389 5 7401
spec 7381 122 7402
spec 7369 17 7403
spec 7355 137 7404
mp 183 7405 2414
mp 7320 7406 2414
mp 7314 7407 2414
mp 7331 7343 7408
= 4888 178
imp 7410 89
all 7411
imp 7412 89
* 6 374
+ 7414 137
= 7415 529
+ 58 17
= 7417 529
imp 7418 7339
imp 7416 7419
imp 7413 7420
= 4910 293
imp 7422 89
all 7423
imp 7424 89
+ 7360 374
= 7426 700
+ 7363 122
= 7428 700
imp 7429 214
imp 7427 7430
imp 7425 7431
all 7432
s 529
+ 7434 1
= 7435 571
imp 7436 89
all 7437
imp 7438 89
+ 2696 522
= 7440 1161
imp 7441 7377
imp 7439 7442
all 7443
all 7444
spec 7389 122 7401
spec 7445 5 7446
spec 7433 137 7447
spec 7421 17 7448
mp 7311 7449 2414
mp 7314 7450 2414
mp 7320 7451 2414
mp 7327 7409 7452
mp 7304 2414 7453
+ 7312 5
= 7313 7455
= 2895 42
imp 7457 7304
spec 2904 5 2905
spec 7458 7312 7459
= 7415 1
= 529 1
= 7349 7417
refl 137
law 7464
subst 3431 137 17 7453 7465
refl 7319
law 7467
subst 7463 17 137 7466 7468
= 1 7349
subst 7470 7319 522 2414 7468
subst 7462 7319 7455 7469 7471
subst 7461 522 7455 7472 2414
mp 7456 7460 7473
mp 1958 7454 7474
intro 7475
intro 7476
mp 7320 2414 2414
intro 7478
intro 7479
mp 7322 2414 7480
intro 7481
dne 7482
mp 7320 7477 7483
intro 7484
mp 183 2414 2414
intro 7486
intro 7487
mp 7322 2414 7488
intro 7489
dne 7490
mp 183 7485 7491
intro 7492
+ 1395 17
= 7494 529
imp 7495 89
imp 3867 7496
imp 7497 89
subst 7498 374 203 2414 2414
mp 7323 7493 7499
intro 7500
mp 7314 2414 2414
intro 7502
intro 7503
mp 7316 2414 7504
intro 7505
dne 7506
mp 7314 7501 7507
intro 7508
mp 7311 2414 2414
intro 7510
intro 7511
mp 7316 2414 7512
intro 7513
dne 7514
mp 7311 7509 7515
intro 7516
= 4888 5
imp 7518 89
all 7519
imp 7520 89
+ 6738 137
= 7522 529
imp 7523 89
imp 7521 7524
imp 7525 89
subst 7526 374 203 2414 2414
mp 7317 7517 7527
mp 7307 2414 7528
intro 7529
gen 7530
mp 7293 7303 7531
intro 7532
dne 7533
intro 7534
intro 7535
gen 7536
gen 7537
gen 7538
gen 7539
gen 7540
gen 7541
mp 1970 7290 7542
intro 7543
= 2074 6167
imp 7545 89
all 7546
imp 7547 89
imp 7548 89
all 7549
imp 7550 89
= 4300 5181
imp 7552 89
all 7553
imp 7554 89
imp 7555 89
all 7556
imp 7557 89
spec 7556 1 2414
= 1918 1916
spec 7546 5 2414
+ 137 4893
= 1 7562
refl 1916
law 7564
subst 7563 1916 1918 2414 7565
mp 7560 7561 7566
intro 7567
mp 7548 7559 7568
intro 7569
mp 7558 2414 7570
intro 7571
gen 7572
mp 1921 2414 7573
intro 7574
dne 7575
mp 7551 2414 7576
intro 7577
gen 7578
mp 1924 2414 7579
intro 7580
dne 7581
intro 7582
gen 7583
gen 7584
gen 7585
mp 1938 7544 7586
intro 7587
= 1917 122
imp 7589 89
all 7590
imp 7591 89
+ 122 156
= 1917 7593
imp 7594 89
all 7595
imp 7596 89
= 1917 156
imp 7598 89
all 7599
imp 7600 89
= 2000 6356
imp 7602 89
all 7603
imp 7604 89
= 2000 137
imp 7606 89
all 7607
imp 7608 89
imp 7605 7609
imp 6399 7610
= 2153 18
imp 7612 89
all 7613
imp 7614 89
= 2153 17
imp 7616 89
all 7617
imp 7618 89
imp 7615 7619
imp 6440 7620
all 7621
spec 1901 122 2414
spec 7622 17 7623
spec 7611 158 7624
= 158 158
spec 7599 5 2414
refl 158
law 7628
mp 7626 7627 7629
intro 7630
mp 7601 7625 7631
= 248 1903
spec 7595 1 2414
= 1915 1
= 1 7593
refl 1903
law 7637
subst 7636 1903 1904 2414 7638
+ 0 1915
= 1 7640
= 7640 1
+ 0 1395
spec 3 1395 2414
= 7640 2
* 1 137
= 1917 7646
spec 66 122 2414
spec 7647 1 7648
refl 1904
law 7650
subst 7645 248 1395 7649 7651
subst 7642 7643 1395 7644 7652
subst 7641 1904 1395 7653 7651
subst 7635 1395 1904 7654 7649
subst 7635 1904 1903 7639 7655
mp 7633 7634 7656
intro 7657
mp 7597 7632 7658
mp 7592 2414 7659
intro 7660
gen 7661
mp 1907 2414 7662
intro 7663
dne 7664
mp 252 2414 7665
intro 7666
gen 7667
mp 1910 2414 7668
intro 7669
dne 7670
intro 7671
gen 7672
gen 7673
mp 1914 7588 7674
intro 7675
= 248 6196
imp 7677 89
all 7678
imp 7679 89
= 1917 17
imp 7681 89
all 7682
imp 7683 89
= 1917 18
imp 7685 89
all 7686
imp 7687 89
imp 7688 4756
imp 7684 7689
= 2000 17
imp 7691 89
all 7692
imp 7693 89
= 2000 18
imp 7695 89
all 7696
imp 7697 89
imp 7698 6399
imp 7694 7699
all 7700
spec 1896 17 2414
spec 7701 1 7702
spec 7690 5 7703
mp 776 7704 2414
spec 3711 1 3712
subst 4756 8 13 7706 2414
mp 7680 7705 7707
intro 7708
intro 7709
gen 7710
gen 7711
gen 7712
mp 1902 7676 7713
intro 7714
= 1917 2031
imp 7716 89
all 7717
= 2000 122
imp 7719 89
all 7720
imp 7721 89
+ 6568 1
= 7723 137
imp 7724 89
all 7725
imp 7726 89
refl 17
law 7728
subst 1813 17 0 2414 7729
spec 97 137 2414
subst 6440 0 17 7730 7731
intro 7732
= 123 0
imp 7734 89
all 7735
imp 7736 89
spec 1887 17 2414
+ 0 137
= 6299 7739
imp 7740 89
all 7741
imp 7742 89
+ 0 5
= 6770 7744
imp 7745 89
all 7746
imp 7747 89
= 138 0
imp 7749 89
all 7750
imp 7751 89
imp 7748 7752
+ 485 1
= 7754 18
imp 7755 89
all 7756
imp 7757 89
= 5714 17
imp 7759 89
all 7760
imp 7761 89
imp 7758 7762
all 7763
spec 176 17 2414
spec 7764 0 7765
spec 7753 122 7766
= 7723 7739
imp 7768 89
all 7769
imp 7770 89
= 6299 6568
imp 7772 89
all 7773
imp 7774 89
+ 374 137
= 6313 7776
imp 7777 89
all 7778
imp 7779 89
+ 7776 1
= 7781 5
imp 7782 89
all 7783
imp 7784 89
imp 7785 6325
imp 7780 7786
+ 0 122
spec 6340 2031 6341
spec 7787 7788 7789
= 1999 2031
= 6298 1
imp 7792 6325
spec 120 1999 2414
spec 7793 2031 7794
= 1 6568
spec 3137 17 3138
refl 2031
law 7798
subst 7796 2031 1999 7797 7799
mp 7791 7795 7800
mp 7775 7790 7801
= 138 7739
imp 7803 89
all 7804
imp 7805 89
= 7781 374
imp 7807 89
all 7808
imp 7809 89
imp 6355 7785
imp 7810 7811
+ 522 374
+ 7813 1
= 7814 17
imp 7815 89
all 7816
imp 7817 89
= 7814 5
imp 7819 89
all 7820
imp 7821 89
imp 118 7822
imp 7818 7823
all 7824
spec 135 2031 2414
spec 7825 122 7826
spec 7812 7788 7827
mp 7727 7828 2414
= 122 7788
imp 4904 6355
spec 120 122 2414
spec 7831 7788 7832
= 1 7739
spec 3 122 2414
refl 7788
law 7836
subst 7834 7788 122 7835 7837
mp 7830 7833 7838
mp 7806 7829 7839
mp 7771 7802 7840
mp 7743 7767 7841
mp 7737 7738 7842
mp 1780 7733 7843
intro 7844
= 4899 137
imp 7846 89
all 7847
imp 7848 89
= 7723 1997
imp 7850 89
all 7851
imp 7852 89
= 7781 6722
imp 7854 89
all 7855
imp 7856 89
+ 6722 1
= 7858 5
imp 7859 89
all 7860
imp 7861 89
imp 7862 7785
imp 7857 7863
spec 7825 1917 7826
spec 7864 122 7865
= 2031 1917
= 6568 1
imp 7868 7785
spec 120 2031 2414
spec 7869 1917 7870
= 1 1997
refl 1917
law 7873
subst 7872 1917 2031 2414 7874
mp 7867 7871 7875
mp 7853 7866 7876
= 7005 137
imp 7878 89
all 7879
imp 7880 89
= 4899 4893
imp 7882 89
all 7883
imp 7884 89
= 7858 4915
imp 7886 89
all 7887
imp 7888 89
+ 4915 1
= 7890 5
imp 7891 89
all 7892
imp 7893 89
imp 7894 7862
imp 7889 7895
+ 5673 1
= 7897 17
imp 7898 89
all 7899
imp 7900 89
= 7897 5
imp 7902 89
all 7903
imp 7904 89
imp 118 7905
imp 7901 7906
all 7907
spec 135 1917 2414
spec 7908 1915 7909
spec 7896 122 7910
= 5725 522
imp 7912 89
all 7913
imp 7914 89
= 7858 2151
imp 7916 89
all 7917
imp 7918 89
imp 118 7919
imp 7915 7920
= 5972 529
imp 7922 89
all 7923
imp 7924 89
+ 5681 1
= 7926 4664
imp 7927 89
all 7928
imp 7929 89
imp 118 7930
imp 7925 7931
all 7932
= 6027 122
imp 7934 89
all 7935
imp 7936 89
+ 5678 1
= 7938 158
imp 7939 89
all 7940
imp 7941 89
imp 118 7942
imp 7937 7943
all 7944
all 7945
spec 167 137 2414
spec 7946 137 7947
spec 7933 1 7948
spec 7921 5 7949
spec 102 137 2414
mp 6366 7950 7951
imp 282 274
spec 216 5 2414
spec 7953 1 7954
mp 210 7955 2414
mp 214 7952 7956
mp 7885 7911 7957
= 1915 122
= 4893 1
imp 7960 7894
spec 120 1915 2414
spec 7961 122 7962
mp 7959 7963 2414
mp 7881 7958 7964
mp 7849 7877 7965
mp 7727 7845 7966
mp 7722 2414 7967
intro 7968
= 2153 137
imp 7970 89
all 7971
imp 7972 89
spec 7971 1 2414
= 6167 6568
+ 1 2151
= 7976 2895
= 2151 137
imp 7977 7978
+ 1 5681
= 7980 13
= 5681 5
imp 7981 7982
all 7983
spec 46 2000 2414
spec 7984 122 7985
spec 7979 137 7986
= 2152 1
+ 4893 2000
+ 4915 2151
= 7990 1
* 374 25
* 522 145
= 7993 1
= 7993 2153
refl 7992
law 7996
subst 7995 25 5 2414 7997
subst 7994 1997 6568 2414 7998
= 1 7993
* 522 123
+ 4915 2153
= 8001 8002
* 529 8
+ 4664 4666
= 8004 8005
all 8006
spec 74 374 2414
spec 8007 17 8008
spec 8003 1 8009
subst 8000 7992 7989 8010 7997
subst 7991 7992 6568 7999 8011
= 2152 7976
= 1 4915
refl 4893
law 8015
subst 8014 4893 137 2414 8016
refl 6167
law 8018
subst 8013 137 4893 8017 8019
subst 7988 7989 6568 8012 8020
mp 7975 7987 8021
mp 7719 7974 8022
intro 8023
mp 7973 2414 8024
intro 8025
gen 8026
mp 117 2414 8027
intro 8028
dne 8029
mp 7722 2414 8030
intro 8031
mp 210 7969 8032
intro 8033
dne 8034
mp 7722 2414 8035
intro 8036
gen 8037
mp 7718 2414 8038
intro 8039
dne 8040
mp 7684 2414 8041
intro 8042
gen 8043
mp 251 2414 8044
intro 8045
dne 8046
intro 8047
intro 8048
gen 8049
gen 8050
gen 8051
mp 1897 7715 8052
intro 8053
mp 1886 3212 2414
mp 107 8055 3241
intro 8056
gen 8057
mp 1888 8054 8058
intro 8059
spec 805 1 2414
subst 1023 5 1872 2414 2524
subst 2952 1872 5 8062 3003
mp 729 8061 8063
intro 8064
mp 807 2414 8065
intro 8066
gen 8067
mp 1875 2414 8068
intro 8069
dne 8070
intro 8071
mp 1877 2414 8072
spec 3502 1 2414
subst 3976 728 5 2414 3001
subst 1959 728 1872 3003 8075
mp 1873 8074 8076
intro 8077
mp 3504 2414 8078
intro 8079
gen 8080
mp 731 2414 8081
intro 8082
dne 8083
intro 8084
mp 1878 8073 8085
intro 8086
gen 8087
mp 1882 8060 8088
intro 8089
= 8 51
imp 8091 89
all 8092
imp 8093 89
spec 223 51 3211
spec 261 51 3217
mp 1864 2414 2414
intro 8097
intro 8098
mp 1866 2414 8099
intro 8100
dne 8101
mp 1855 8102 2881
mp 757 2414 2414
intro 8104
intro 8105
mp 1862 8103 8106
intro 8107
dne 8108
mp 757 8096 8109
mp 8094 8095 8110
spec 2743 1 2744
mp 107 8112 3241
subst 201 0 1 2414 2749
mp 201 2414 8114
intro 8115
mp 2741 8113 8116
mp 239 8111 8117
intro 8118
intro 8119
gen 8120
gen 8121
mp 1871 8090 8122
intro 8123
= 1766 137
imp 8125 89
imp 433 8126
imp 8127 89
imp 8128 89
all 8129
imp 8130 89
imp 8131 89
all 8132
imp 8133 89
imp 239 8134
spec 1778 5 2414
spec 8135 1 8136
mp 239 8137 8117
imp 1826 89
all 8139
imp 8140 89
imp 7001 89
all 8142
imp 8143 89
spec 8142 1 2414
imp 1790 7001
imp 1957 7028
all 8147
imp 7122 7055
all 8149
all 8150
spec 1830 122 2414
spec 8151 17 8152
spec 8148 5 8153
spec 8146 1 8154
mp 1770 8155 2414
mp 1826 8145 8156
intro 8157
mp 8144 2414 8158
intro 8159
gen 8160
mp 1772 2414 8161
intro 8162
dne 8163
mp 8141 2414 8164
intro 8165
gen 8166
mp 1775 8138 8167
intro 8168
dne 8169
mp 1847 2414 8170
intro 8171
= 5 5
imp 201 8173
+ 59 17
= 8175 17
imp 8176 89
all 8177
imp 8178 89
imp 8179 89
imp 196 8180
imp 8181 89
imp 239 8182
imp 8183 89
imp 8174 8184
imp 8185 89
spec 1845 5 2414
intro 2524
mp 8174 2414 8188
spec 4094 1 4095
mp 239 8190 2414
mp 2740 8191 6481
intro 8192
dne 8193
intro 8194
mp 8183 8189 8195
intro 8196
mp 8186 8187 8197
intro 8198
mp 1847 2414 8199
intro 8200
mp 202 8172 8201
intro 8202
dne 8203
gen 8204
gen 8205
mp 1849 8124 8206
intro 8207
spec 4094 17 4095
= 226 178
imp 8210 89
all 8211
imp 8212 89
imp 196 239
imp 8213 8214
spec 4404 203 4405
spec 8215 17 8216
spec 4412 1 4413
mp 107 8218 3241
mp 230 8217 8219
mp 433 2414 2414
intro 8221
intro 8222
mp 1769 2414 8223
intro 8224
dne 8225
mp 433 8220 8226
mp 503 8209 8227
mp 5100 8228 7730
intro 8229
dne 8230
intro 8231
mp 1814 2414 8232
mp 433 2414 8226
spec 1817 5 2414
mp 1769 2414 7137
intro 8236
dne 8237
mp 1767 8235 8238
intro 8239
mp 1819 8234 8240
intro 8241
intro 8242
mp 1823 8233 8243
intro 8244
intro 8245
gen 8246
gen 8247
gen 8248
gen 8249
mp 1831 8208 8250
intro 8251
imp 6940 89
imp 1957 89
all 8254
imp 8255 89
imp 369 8256
imp 8257 89
imp 4524 8258
imp 8259 89
imp 8260 89
all 8261
imp 8262 89
spec 8261 5 2414
imp 1790 7112
imp 1957 7016
all 8266
imp 7122 7042
all 8268
all 8269
spec 1801 122 2414
spec 8270 17 8271
spec 8267 5 8272
spec 8265 1 8273
mp 1770 8274 2414
mp 1797 8264 8275
intro 8276
mp 8263 2414 8277
intro 8278
gen 8279
mp 1772 2414 8280
intro 8281
dne 8282
mp 8253 2414 8283
intro 8284
gen 8285
mp 1775 8138 8286
intro 8287
dne 8288
mp 1810 2414 8289
intro 8290
imp 201 4785
+ 4838 1
= 8293 17
imp 8294 89
imp 389 8295
imp 8296 89
imp 8297 89
all 8298
imp 8299 89
imp 239 8300
imp 8301 89
imp 8292 8302
imp 8303 89
spec 1808 0 2414
mp 8292 2414 4835
mp 8301 8306 8195
intro 8307
mp 8304 8305 8308
intro 8309
mp 1810 2414 8310
intro 8311
mp 202 8291 8312
intro 8313
dne 8314
gen 8315
gen 8316
mp 1812 8252 8317
intro 8318
mp 1781 2414 8232
spec 1791 1 2414
mp 1770 8321 2414
intro 8322
intro 8323
mp 1794 8320 8324
intro 8325
intro 8326
gen 8327
gen 8328
gen 8329
gen 8330
mp 1802 8319 8331
intro 8332
mp 239 2876 2414
imp 6934 89
all 8335
imp 8336 89
imp 6946 89
all 8338
imp 8339 89
subst 1023 5 203 2414 2524
= 7 178
imp 8342 89
all 8343
imp 8344 89
+ 7363 5
= 8346 137
imp 8347 89
all 8348
imp 8349 89
imp 8350 89
imp 8345 8351
imp 8352 89
imp 8353 89
all 8354
spec 310 1 2414
spec 309 17 8356
= 7 571
imp 8358 89
all 8359
imp 8360 89
+ 2696 1
= 8362 374
imp 8363 89
imp 8361 8364
imp 8365 89
imp 8366 89
all 8367
imp 8368 89
imp 8369 89
all 8370
imp 8371 89
= 7 573
imp 8373 89
all 8374
imp 8375 89
+ 578 1
= 8377 522
imp 8378 89
imp 8376 8379
imp 8380 89
imp 8381 89
all 8382
imp 8383 89
imp 8384 89
all 8385
imp 8386 89
spec 8385 1 2414
imp 596 8348
imp 8389 89
spec 8367 5 2414
mp 596 2414 2414
mp 8347 8392 2414
intro 8393
mp 8390 8391 8394
intro 8395
mp 8369 8388 8396
intro 8397
mp 8387 2414 8398
intro 8399
gen 8400
mp 8349 2414 8401
intro 8402
dne 8403
intro 8404
mp 8350 2414 2414
intro 8406
intro 8407
mp 8352 2414 8408
intro 8409
dne 8410
mp 8350 8405 8411
intro 8412
mp 8345 2414 2414
intro 8414
intro 8415
mp 8352 2414 8416
intro 8417
dne 8418
mp 8345 8413 8419
intro 8420
mp 8353 8421 2414
mp 8372 2414 8422
intro 8423
gen 8424
mp 8355 8357 8425
intro 8426
dne 8427
subst 8340 203 5 8341 8428
mp 8337 2414 8429
intro 8430
gen 8431
mp 206 8334 8432
intro 8433
dne 8434
intro 8435
gen 8436
gen 8437
mp 1779 8333 8438
intro 8439
imp 1700 1603
all 8441
all 8442
= 2372 1704
imp 8444 89
all 8445
imp 8446 89
+ 1709 727
= 17 8448
imp 8449 89
all 8450
imp 8451 89
imp 8452 89
imp 8447 8453
imp 8454 89
imp 8455 89
imp 8443 8456
imp 8457 89
imp 8458 89
imp 1114 8459
imp 8460 89
imp 8461 89
all 8462
imp 8463 89
imp 8464 89
all 8465
imp 8466 89
imp 738 2342
imp 2342 738
imp 8469 89
imp 8468 8470
imp 8471 89
imp 1658 8472
imp 8467 8473
= 1607 1704
imp 8475 89
all 8476
imp 8477 89
+ 1709 571
= 17 8479
imp 8480 89
all 8481
imp 8482 89
imp 8483 89
imp 8478 8484
imp 8485 89
imp 8486 89
imp 8443 8487
imp 8488 89
imp 8489 89
imp 1114 8490
imp 8491 89
imp 8492 89
all 8493
imp 8494 89
imp 8495 89
all 8496
imp 8497 89
imp 196 2590
imp 2590 196
imp 8500 89
imp 8499 8501
imp 8502 89
imp 2586 8503
imp 8498 8504
all 8505
imp 196 2342
imp 2342 196
imp 8508 89
imp 8507 8509
imp 8510 89
imp 1658 8511
imp 8498 8512
all 8513
all 8514
spec 1695 51 2414
spec 8515 5 8516
spec 8506 51 8517
spec 8474 1 8518
spec 1729 727 2414
mp 8467 8519 8520
mp 1757 8521 2414
intro 8522
gen 8523
gen 8524
mp 1765 8440 8525
intro 8526
imp 1700 1290
all 8528
all 8529
imp 8530 1718
imp 8531 89
imp 8532 89
imp 1114 8533
imp 8534 89
imp 8535 89
all 8536
imp 8537 89
imp 8538 89
all 8539
imp 8540 89
* 122 137
s 8542
+ 8543 1
= 8544 1704
imp 8545 89
all 8546
imp 8547 89
+ 1709 8542
= 17 8549
imp 8550 89
all 8551
imp 8552 89
imp 8553 89
imp 8548 8554
imp 8555 89
imp 8556 89
imp 8530 8557
imp 8558 89
imp 8559 89
imp 1114 8560
imp 8561 89
imp 8562 89
all 8563
imp 8564 89
imp 8565 89
all 8566
imp 8567 89
imp 1317 8568
spec 1268 1 2414
spec 1267 0 8570
spec 8569 51 8571
spec 1153 1 2414
mp 1153 8572 8573
subst 8541 55 1 2963 8574
gen 8575
mp 1730 8527 8576
intro 8577
= 123 137
imp 8579 89
all 8580
imp 8581 89
imp 8582 89
imp 645 89
imp 8584 1785
spec 569 17 2414
spec 8585 122 8586
spec 6144 1 6145
spec 6198 5 8588
mp 196 8589 2414
= 138 374
imp 8591 89
all 8592
imp 8593 89
= 179 1161
imp 8595 89
all 8596
imp 8597 89
imp 8598 1603
all 8599
all 8600
* 7434 5
s 8602
= 896 8603
imp 8604 89
all 8605
imp 8606 89
* 1 8603
+ 8608 293
= 17 8609
imp 8610 89
all 8611
imp 8612 89
imp 8613 89
imp 8607 8614
imp 8615 89
imp 8616 89
imp 8601 8617
imp 8618 89
imp 8619 89
imp 1114 8620
imp 8621 89
imp 8622 89
all 8623
imp 8624 89
imp 8625 89
all 8626
imp 8627 89
imp 8628 118
imp 1631 8629
imp 8594 8630
= 5714 522
imp 8632 89
all 8633
imp 8634 89
= 1607 8603
imp 8636 89
all 8637
imp 8638 89
+ 8608 571
= 17 8640
imp 8641 89
all 8642
imp 8643 89
imp 8644 89
imp 8639 8645
imp 8646 89
imp 8647 89
imp 8601 8648
imp 8649 89
imp 8650 89
imp 1114 8651
imp 8652 89
imp 8653 89
all 8654
imp 8655 89
imp 8656 89
all 8657
imp 8658 89
= 179 4983
imp 8660 89
all 8661
imp 8662 89
imp 8663 1603
all 8664
all 8665
s 700
* 8667 5
s 8668
= 896 8669
imp 8670 89
all 8671
imp 8672 89
* 1 8669
+ 8674 293
= 17 8675
imp 8676 89
all 8677
imp 8678 89
imp 8679 89
imp 8673 8680
imp 8681 89
imp 8682 89
imp 8666 8683
imp 8684 89
imp 8685 89
imp 1114 8686
imp 8687 89
imp 8688 89
all 8689
imp 8690 89
imp 8691 89
all 8692
imp 8693 89
imp 8694 118
imp 8659 8695
imp 8635 8696
all 8697
= 1607 8669
imp 8699 89
all 8700
imp 8701 89
+ 8674 571
= 17 8703
imp 8704 89
all 8705
imp 8706 89
imp 8707 89
imp 8702 8708
imp 8709 89
imp 8710 89
imp 8666 8711
imp 8712 89
imp 8713 89
imp 1114 8714
imp 8715 89
imp 8716 89
all 8717
imp 8718 89
imp 8719 89
all 8720
imp 8721 89
imp 8722 1659
imp 6379 8723
all 8724
all 8725
spec 1664 17 2414
spec 8726 122 8727
spec 8698 1 8728
spec 8631 5 8729
mp 8582 8730 2414
mp 1658 8731 2414
mp 1631 8732 2414
mp 214 8590 8733
mp 6223 6224 8734
intro 8735
mp 8583 8587 8736
intro 8737
mp 1686 2414 8738
= 4888 137
imp 8740 89
all 8741
imp 8742 89
= 2845 8603
imp 8744 89
all 8745
imp 8746 89
+ 8608 573
= 17 8748
imp 8749 89
all 8750
imp 8751 89
imp 8752 89
imp 8747 8753
imp 8754 89
imp 8755 89
imp 8601 8756
imp 8757 89
imp 8758 89
imp 1114 8759
imp 8760 89
imp 8761 89
all 8762
imp 8763 89
imp 8764 89
all 8765
imp 8766 89
imp 2586 3867
imp 8767 8768
imp 8743 8769
= 4910 374
imp 8771 89
all 8772
imp 8773 89
imp 8628 196
imp 8722 8775
imp 8774 8776
all 8777
= 7435 122
imp 8779 89
all 8780
imp 8781 89
= 179 7390
imp 8783 89
all 8784
imp 8785 89
imp 8786 1603
all 8787
all 8788
s 1161
* 8790 5
s 8791
= 1607 8792
imp 8793 89
all 8794
imp 8795 89
* 1 8792
+ 8797 571
= 17 8798
imp 8799 89
all 8800
imp 8801 89
imp 8802 89
imp 8796 8803
imp 8804 89
imp 8805 89
imp 8789 8806
imp 8807 89
imp 8808 89
imp 1114 8809
imp 8810 89
imp 8811 89
all 8812
imp 8813 89
imp 8814 89
all 8815
imp 8816 89
imp 8817 1679
imp 8782 8818
all 8819
all 8820
spec 1684 122 2414
spec 8821 17 8822
spec 8778 5 8823
spec 8770 1 8824
mp 917 8825 2414
mp 1631 8826 2414
mp 1658 8827 2414
intro 8828
mp 1687 8739 8829
intro 8830
intro 8831
intro 8832
gen 8833
gen 8834
gen 8835
gen 8836
mp 1696 8578 8837
intro 8838
+ 1122 1
= 8840 6
imp 8841 89
all 8842
imp 8843 89
= 896 6
imp 8845 89
all 8846
imp 8847 89
imp 8848 3867
spec 262 6 2414
spec 8849 1 8850
= 675 1522
imp 8852 89
all 8853
imp 8854 89
+ 1527 122
= 17 8856
imp 8857 89
all 8858
imp 8859 89
imp 8860 89
imp 8855 8861
imp 8862 89
imp 8863 89
imp 1606 8864
imp 8865 89
imp 8866 89
imp 1114 8867
imp 8868 89
imp 8869 89
all 8870
imp 8871 89
imp 8872 89
all 8873
imp 8874 89
= 896 5
imp 8876 89
all 8877
imp 8878 89
imp 8875 8879
imp 8767 8880
imp 8743 8881
imp 753 8882
= 572 8669
imp 8884 89
all 8885
imp 8886 89
+ 8674 137
= 17 8888
imp 8889 89
all 8890
imp 8891 89
imp 8892 89
imp 8887 8893
imp 8894 89
imp 8895 89
imp 8666 8896
imp 8897 89
imp 8898 89
imp 1114 8899
imp 8900 89
imp 8901 89
all 8902
imp 8903 89
imp 8904 89
all 8905
imp 8906 89
= 675 8603
imp 8908 89
all 8909
imp 8910 89
+ 8608 122
= 17 8912
imp 8913 89
all 8914
imp 8915 89
imp 8916 89
imp 8911 8917
imp 8918 89
imp 8919 89
imp 8601 8920
imp 8921 89
imp 8922 89
imp 1114 8923
imp 8924 89
imp 8925 89
all 8926
imp 8927 89
imp 8928 89
all 8929
imp 8930 89
imp 8931 196
imp 8907 8932
imp 8774 8933
imp 753 8934
all 8935
= 572 8792
imp 8937 89
all 8938
imp 8939 89
+ 8797 137
= 17 8941
imp 8942 89
all 8943
imp 8944 89
imp 8945 89
imp 8940 8946
imp 8947 89
imp 8948 89
imp 8789 8949
imp 8950 89
imp 8951 89
imp 1114 8952
imp 8953 89
imp 8954 89
all 8955
imp 8956 89
imp 8957 89
all 8958
imp 8959 89
imp 2831 196
imp 8960 8961
imp 8782 8962
imp 753 8963
all 8964
all 8965
imp 1606 1536
imp 8967 89
imp 8968 89
imp 1114 8969
imp 8970 89
imp 8971 89
all 8972
imp 8973 89
imp 8974 89
all 8975
imp 8976 89
imp 8977 8961
imp 917 8978
imp 753 8979
all 8980
all 8981
all 8982
spec 1677 727 2414
spec 8983 122 8984
spec 8966 17 8985
spec 8936 6 8986
spec 8883 203 8987
mp 753 8988 3893
mp 917 8989 2414
mp 1631 8990 2414
mp 1658 8991 2414
mp 8844 8851 8992
intro 8993
intro 8994
intro 8995
gen 8996
gen 8997
gen 8998
gen 8999
mp 1685 8839 9000
intro 9001
* 17 374
+ 9003 1
= 9004 5
imp 9005 89
all 9006
imp 9007 89
= 179 9003
imp 9009 89
all 9010
imp 9011 89
* 122 522
= 675 9013
imp 9014 89
all 9015
imp 9016 89
+ 9013 1
= 9018 5
imp 9019 89
all 9020
imp 9021 89
imp 9022 3867
imp 9017 9023
* 5 137
spec 6144 9025 6145
spec 9024 1 9026
s 3677
+ 9028 1
= 9029 9003
imp 9030 89
all 9031
imp 9032 89
= 179 9028
imp 9034 89
all 9035
imp 9036 89
* 51 122
s 9038
= 675 9039
imp 9040 89
all 9041
imp 9042 89
+ 9039 1
= 9044 5
imp 9045 89
all 9046
imp 9047 89
imp 9048 3867
imp 9043 9049
spec 6144 1101 6145
spec 9050 9025 9051
= 6 1101
imp 3710 3867
spec 120 6 2414
spec 9054 1101 9055
= 1 9028
= 9028 1
= 9028 203
refl 1101
law 9060
subst 9059 1100 5 3683 9061
subst 9058 6 2935 3730 9062
subst 9058 2935 2974 3713 9063
subst 9057 1101 2974 9064 9061
subst 3710 2974 1101 9065 3731
mp 9053 9056 9066
mp 9037 9052 9067
= 7005 9003
imp 9069 89
all 9070
imp 9071 89
= 9029 4893
imp 9073 89
all 9074
imp 9075 89
= 9044 4915
imp 9077 89
all 9078
imp 9079 89
imp 7894 9048
imp 9080 9081
* 51 137
s 9083
+ 9084 1
= 9085 17
imp 9086 89
all 9087
imp 9088 89
= 9085 5
imp 9090 89
all 9091
imp 9092 89
imp 118 9093
imp 9089 9094
all 9095
spec 135 1101 2414
spec 9096 1915 9097
spec 9082 9025 9098
= 25 17
imp 9100 89
all 9101
imp 9102 89
= 734 522
imp 9104 89
all 9105
imp 9106 89
= 9044 2151
imp 9108 89
all 9109
imp 9110 89
imp 131 9111
imp 503 9112
imp 9107 9113
= 734 529
imp 9115 89
all 9116
imp 9117 89
= 9029 4664
imp 9119 89
all 9120
imp 9121 89
imp 118 9122
imp 235 9123
imp 9118 9124
all 9125
= 9029 158
imp 9127 89
all 9128
imp 9129 89
imp 118 9130
imp 235 9131
imp 2342 9132
all 9133
all 9134
spec 929 51 2414
spec 9135 137 9136
spec 9126 5 9137
spec 9114 5 9138
mp 1669 9139 2414
* 5 4983
s 9141
+ 9142 1
= 9143 1124
imp 9144 89
all 9145
imp 9146 89
+ 1129 9141
= 137 9148
imp 9149 89
all 9150
imp 9151 89
imp 9152 89
imp 9147 9153
imp 9154 89
imp 335 9155
imp 8598 9156
all 9157
all 9158
imp 9159 8920
imp 9160 89
imp 9161 89
imp 1114 9162
imp 9163 89
imp 9164 89
all 9165
imp 9166 89
imp 9167 89
all 9168
imp 9169 89
imp 9170 239
* 5 7390
s 9172
+ 9173 1
= 9174 1124
imp 9175 89
all 9176
imp 9177 89
+ 1129 9172
= 137 9179
imp 9180 89
all 9181
imp 9182 89
imp 9183 89
imp 9178 9184
imp 9185 89
imp 335 9186
imp 693 9187
all 9188
all 9189
imp 9190 1215
imp 9191 89
imp 9192 89
imp 1114 9193
imp 9194 89
imp 9195 89
all 9196
imp 9197 89
imp 9198 89
all 9199
imp 9200 89
imp 9201 239
all 9202
spec 1573 137 2414
imp 738 239
imp 1855 9205
spec 4404 727 4405
spec 9206 137 9207
spec 112 51 2414
mp 1855 9208 9209
mp 1669 9210 2414
mp 1578 9204 9211
spec 9203 122 9212
spec 9171 5 9213
mp 1547 9214 2414
mp 235 9140 9215
spec 102 5 2414
mp 9103 9216 9217
mp 9076 9099 9218
= 1915 9025
spec 7961 9025 7962
= 2000 6738
spec 66 137 2414
spec 9222 5 9223
mp 9220 9221 9224
mp 9072 9219 9225
mp 9033 9068 9226
mp 9012 9027 9227
= 179 8667
imp 9229 89
all 9230
imp 9231 89
imp 9232 1452
all 9233
all 9234
* 137 529
s 9236
+ 9237 1
s 1227
* 9239 5
s 9240
= 9238 9241
imp 9242 89
all 9243
imp 9244 89
* 1 9241
+ 9246 9236
= 17 9247
imp 9248 89
all 9249
imp 9250 89
imp 9251 89
imp 9245 9252
imp 9253 89
imp 9254 89
imp 9235 9255
imp 9256 89
imp 9257 89
imp 1114 9258
imp 9259 89
imp 9260 89
all 9261
imp 9262 89
imp 9263 89
all 9264
imp 9265 89
= 179 8790
imp 9267 89
all 9268
imp 9269 89
imp 9270 9156
all 9271
all 9272
* 374 700
s 9274
+ 9275 1
s 7434
* 9277 5
s 9278
= 9276 9279
imp 9280 89
all 9281
imp 9282 89
* 1 9279
+ 9284 9274
= 17 9285
imp 9286 89
all 9287
imp 9288 89
imp 9289 89
imp 9283 9290
imp 9291 89
imp 9292 89
imp 9273 9293
imp 9294 89
imp 9295 89
imp 1114 9296
imp 9297 89
imp 9298 89
all 9299
imp 9300 89
imp 9301 89
all 9302
imp 9303 89
imp 1517 9156
all 9305
all 9306
imp 9307 8864
imp 9308 89
imp 9309 89
imp 1114 9310
imp 9311 89
imp 9312 89
all 9313
imp 9314 89
imp 9315 89
all 9316
imp 9317 89
imp 9318 9022
imp 9304 9319
imp 8743 9320
imp 4634 9321
s 4983
= 179 9323
imp 9324 89
all 9325
imp 9326 89
imp 9327 9187
all 9328
all 9329
s 8667
* 9331 5
s 9332
= 572 9333
imp 9334 89
all 9335
imp 9336 89
* 1 9333
+ 9338 137
= 17 9339
imp 9340 89
all 9341
imp 9342 89
imp 9343 89
imp 9337 9344
imp 9345 89
imp 9346 89
imp 9330 9347
imp 9348 89
imp 9349 89
imp 1114 9350
imp 9351 89
imp 9352 89
all 9353
imp 9354 89
imp 9355 89
all 9356
imp 9357 89
imp 8598 9187
all 9359
all 9360
imp 9361 8920
imp 9362 89
imp 9363 89
imp 1114 9364
imp 9365 89
imp 9366 89
all 9367
imp 9368 89
imp 9369 89
all 9370
imp 9371 89
imp 9372 118
imp 9358 9373
imp 8774 9374
imp 4689 9375
all 9376
= 226 700
imp 9378 89
all 9379
imp 9380 89
s 7390
= 179 9382
imp 9383 89
all 9384
imp 9385 89
v n12
* 5 9387
s 9388
+ 9389 1
= 9390 1124
imp 9391 89
all 9392
imp 9393 89
+ 1129 9388
= 137 9395
imp 9396 89
all 9397
imp 9398 89
imp 9399 89
imp 9394 9400
imp 9401 89
imp 335 9402
imp 9386 9403
all 9404
all 9405
s 8790
* 9407 5
s 9408
= 572 9409
imp 9410 89
all 9411
imp 9412 89
* 1 9409
+ 9414 137
= 17 9415
imp 9416 89
all 9417
imp 9418 89
imp 9419 89
imp 9413 9420
imp 9421 89
imp 9422 89
imp 9406 9423
imp 9424 89
imp 9425 89
imp 1114 9426
imp 9427 89
imp 9428 89
all 9429
imp 9430 89
imp 9431 89
all 9432
imp 9433 89
imp 1348 9403
all 9435
all 9436
imp 9437 1383
imp 9438 89
imp 9439 89
imp 1114 9440
imp 9441 89
imp 9442 89
all 9443
imp 9444 89
imp 9445 89
all 9446
imp 9447 89
imp 9448 118
imp 9434 9449
imp 8782 9450
imp 9381 9451
all 9452
all 9453
= 226 1161
imp 9455 89
all 9456
imp 9457 89
v n13
* 5 9459
s 9460
+ 9461 1
= 9462 1124
imp 9463 89
all 9464
imp 9465 89
+ 1129 9460
= 137 9467
imp 9468 89
all 9469
imp 9470 89
imp 9471 89
imp 9466 9472
imp 9473 89
imp 335 9474
imp 1517 9475
all 9476
all 9477
imp 9478 1536
imp 9479 89
imp 9480 89
imp 1114 9481
imp 9482 89
imp 9483 89
all 9484
imp 9485 89
imp 9486 89
all 9487
imp 9488 89
imp 1348 9475
all 9490
all 9491
imp 9492 1383
imp 9493 89
imp 9494 89
imp 1114 9495
imp 9496 89
imp 9497 89
all 9498
imp 9499 89
imp 9500 89
all 9501
imp 9502 89
imp 9503 118
imp 9489 9504
imp 142 9505
imp 9458 9506
all 9507
all 9508
all 9509
spec 1586 137 2414
spec 9510 293 9511
spec 9454 17 9512
spec 9377 9025 9513
spec 9322 1 9514
mp 1578 9515 9211
mp 917 9516 2414
s 5704
+ 9518 1
= 9519 9279
imp 9520 89
all 9521
imp 9522 89
+ 9284 5704
= 17 9524
imp 9525 89
all 9526
imp 9527 89
imp 9528 89
imp 9523 9529
imp 9530 89
imp 9531 89
imp 9273 9532
imp 9533 89
imp 9534 89
imp 1114 9535
imp 9536 89
imp 9537 89
all 9538
imp 9539 89
imp 9540 89
all 9541
imp 9542 89
imp 9170 9543
imp 1231 9187
all 9545
all 9546
s 5851
+ 9548 1
= 9549 1240
imp 9550 89
all 9551
imp 9552 89
+ 1245 5851
= 17 9554
imp 9555 89
all 9556
imp 9557 89
imp 9558 89
imp 9553 9559
imp 9560 89
imp 9561 89
imp 9547 9562
imp 9563 89
imp 9564 89
imp 1114 9565
imp 9566 89
imp 9567 89
all 9568
imp 9569 89
imp 9570 89
all 9571
imp 9572 89
imp 9201 9573
all 9574
spec 1268 137 2414
spec 9575 122 9576
spec 9544 5 9577
mp 1547 9578 2414
mp 9266 9517 9579
mp 1561 9580 2414
mp 9008 9228 9581
intro 9582
intro 9583
intro 9584
intro 9585
gen 9586
gen 9587
gen 9588
gen 9589
gen 9590
mp 1678 9002 9591
intro 9592
= 675 6
imp 9594 89
all 9595
imp 9596 89
imp 9597 131
spec 262 5 2414
spec 9598 1 9599
= 5714 137
imp 9601 89
all 9602
imp 9603 89
imp 8875 3867
imp 8767 9605
imp 9604 9606
imp 1855 9607
= 5725 374
imp 9609 89
all 9610
imp 9611 89
imp 8931 118
imp 8907 9613
imp 9612 9614
imp 1855 9615
all 9616
= 5972 122
imp 9618 89
all 9619
imp 9620 89
imp 2831 118
imp 8960 9622
imp 9621 9623
imp 1855 9624
all 9625
all 9626
imp 8977 9622
imp 142 9628
imp 1855 9629
all 9630
all 9631
all 9632
spec 1586 727 2414
spec 9633 122 9634
spec 9627 17 9635
spec 9617 6 9636
spec 9608 203 9637
mp 1855 9638 2881
mp 142 9639 2414
mp 1631 9640 2414
mp 1658 9641 2414
mp 183 9600 9642
intro 9643
intro 9644
intro 9645
gen 9646
gen 9647
gen 9648
gen 9649
mp 1665 9593 9650
intro 9651
imp 202 131
imp 776 9653
spec 971 5 2414
spec 9654 1 9655
= 4888 8603
imp 9657 89
all 9658
imp 9659 89
+ 8608 374
= 17 9661
imp 9662 89
all 9663
imp 9664 89
imp 9665 89
imp 9660 9666
imp 9667 89
imp 9668 89
imp 9159 9669
imp 9670 89
imp 9671 89
imp 1114 9672
imp 9673 89
imp 9674 89
all 9675
imp 9676 89
imp 9677 89
all 9678
imp 9679 89
imp 9318 776
imp 9680 9681
imp 9604 9682
imp 8663 9187
all 9684
all 9685
imp 9686 8896
imp 9687 89
imp 9688 89
imp 1114 9689
imp 9690 89
imp 9691 89
all 9692
imp 9693 89
imp 9694 89
all 9695
imp 9696 89
imp 9372 772
imp 9697 9698
imp 9612 9699
all 9700
imp 8786 9403
all 9702
all 9703
imp 9704 8949
imp 9705 89
imp 9706 89
imp 1114 9707
imp 9708 89
imp 9709 89
all 9710
imp 9711 89
imp 9712 89
all 9713
imp 9714 89
imp 9448 772
imp 9715 9716
imp 9621 9717
all 9718
all 9719
imp 9503 772
imp 9489 9721
imp 142 9722
all 9723
all 9724
all 9725
spec 1568 137 2414
spec 9726 122 9727
spec 9720 17 9728
spec 9701 5 9729
spec 9683 1 9730
mp 142 9731 2414
mp 1547 9732 2414
mp 1561 9733 2414
mp 772 9656 9734
imp 9318 239
mp 1578 9204 2414
spec 9203 17 9737
spec 9736 1 9738
mp 1561 9739 2414
mp 239 8190 9740
mp 2740 9741 6481
intro 9742
mp 202 9735 9743
intro 9744
intro 9745
intro 9746
intro 9747
gen 9748
gen 9749
gen 9750
gen 9751
gen 9752
mp 1587 9652 9753
intro 9754
imp 1344 239
all 9756
imp 1571 9757
all 9758
imp 1317 239
all 9760
ind 1571
imp 1118 1211
all 9763
all 9764
imp 9765 1306
imp 9766 89
imp 9767 89
imp 1114 9768
imp 9769 89
imp 9770 89
all 9771
imp 9772 89
imp 9773 89
all 9774
imp 9775 89
imp 9776 825
spec 1319 5 2414
spec 9777 1 9778
mp 1317 9779 2414
subst 827 1 51 9780 3478
spec 102 51 2414
subst 239 51 1 9781 9782
intro 9783
gen 9784
mp 9761 9762 9785
= 179 7434
imp 9787 89
all 9788
imp 9789 89
imp 9790 1364
all 9791
all 9792
* 2844 5
s 9794
= 675 9795
imp 9796 89
all 9797
imp 9798 89
* 1 9795
+ 9800 122
= 17 9801
imp 9802 89
all 9803
imp 9804 89
imp 9805 89
imp 9799 9806
imp 9807 89
imp 9808 89
imp 9793 9809
imp 9810 89
imp 9811 89
imp 1114 9812
imp 9813 89
imp 9814 89
all 9815
imp 9816 89
imp 9817 89
all 9818
imp 9819 89
imp 1520 8864
imp 9821 89
imp 9822 89
imp 1114 9823
imp 9824 89
imp 9825 89
all 9826
imp 9827 89
imp 9828 89
all 9829
imp 9830 89
= 5 7646
imp 9832 89
imp 9831 9833
imp 9834 89
imp 9835 89
all 9836
imp 9837 89
imp 9820 9838
imp 1231 1452
all 9840
all 9841
imp 9842 1333
imp 9843 89
imp 9844 89
imp 1114 9845
imp 9846 89
imp 9847 89
all 9848
imp 9849 89
imp 9850 89
all 9851
imp 9852 89
imp 1348 9156
all 9854
all 9855
imp 9856 1383
imp 9857 89
imp 9858 89
imp 1114 9859
imp 9860 89
imp 9861 89
all 9862
imp 9863 89
imp 9864 89
all 9865
imp 9866 89
= 5 6738
imp 9868 89
imp 9867 9869
imp 9870 89
imp 9871 89
all 9872
imp 9873 89
imp 9853 9874
all 9875
spec 1405 17 2414
spec 9876 5 9877
spec 9839 1 9878
mp 1344 9879 2414
mp 1396 2414 2414
intro 9881
intro 9882
mp 1398 2414 9883
intro 9884
dne 9885
subst 1023 5 1395 9886 2524
spec 246 1 2414
spec 245 122 9888
imp 9831 239
spec 9890 1 2414
mp 1394 2414 2414
intro 9892
intro 9893
mp 1398 2414 9894
intro 9895
dne 9896
mp 1394 9891 9897
mp 239 9889 9898
mp 369 9899 2414
subst 239 1395 5 9887 9900
mp 235 2414 9901
intro 9902
gen 9903
mp 1401 9880 9904
intro 9905
dne 9906
intro 9907
gen 9908
intro 9909
gen 9910
mp 9759 9786 9911
intro 9912
gen 9913
mp 1574 9755 9914
intro 9915
imp 9201 89
all 9917
imp 693 9403
all 9919
all 9920
imp 9921 1215
imp 9922 89
imp 9923 89
imp 1114 9924
imp 9925 89
imp 9926 89
all 9927
imp 9928 89
imp 9929 89
all 9930
imp 9931 89
imp 9932 89
all 9933
imp 9934 89
spec 1273 374 2414
spec 9935 1 9936
imp 9361 9669
imp 9938 89
imp 9939 89
imp 1114 9940
imp 9941 89
imp 9942 89
all 9943
imp 9944 89
imp 9945 89
all 9946
imp 9947 89
s 4915
+ 9949 1
= 9950 8603
imp 9951 89
all 9952
imp 9953 89
+ 8608 4915
= 17 9955
imp 9956 89
all 9957
imp 9958 89
imp 9959 89
imp 9954 9960
imp 9961 89
imp 9962 89
imp 9361 9963
imp 9964 89
imp 9965 89
imp 1114 9966
imp 9967 89
imp 9968 89
all 9969
imp 9970 89
imp 9971 89
all 9972
imp 9973 89
imp 8663 9403
all 9975
all 9976
s 4937
+ 9978 1
= 9979 8669
imp 9980 89
all 9981
imp 9982 89
+ 8674 4937
= 17 9984
imp 9985 89
all 9986
imp 9987 89
imp 9988 89
imp 9983 9989
imp 9990 89
imp 9991 89
imp 9977 9992
imp 9993 89
imp 9994 89
imp 1114 9995
imp 9996 89
imp 9997 89
all 9998
imp 9999 89
imp 10000 89
all 10001
imp 10002 89
= 675 8669
imp 10004 89
all 10005
imp 10006 89
+ 8674 122
= 17 10008
imp 10009 89
all 10010
imp 10011 89
imp 10012 89
imp 10007 10013
imp 10014 89
imp 10015 89
imp 9977 10016
imp 10017 89
imp 10018 89
imp 1114 10019
imp 10020 89
imp 10021 89
all 10022
imp 10023 89
imp 10024 89
all 10025
imp 10026 89
imp 10027 7635
imp 10003 10028
imp 8786 9475
all 10030
all 10031
imp 10032 8949
imp 10033 89
imp 10034 89
imp 1114 10035
imp 10036 89
imp 10037 89
all 10038
imp 10039 89
imp 10040 89
all 10041
imp 10042 89
= 675 8792
imp 10044 89
all 10045
imp 10046 89
+ 8797 122
= 17 10048
imp 10049 89
all 10050
imp 10051 89
imp 10052 89
imp 10047 10053
imp 10054 89
imp 10055 89
imp 10032 10056
imp 10057 89
imp 10058 89
imp 1114 10059
imp 10060 89
imp 10061 89
all 10062
imp 10063 89
imp 10064 89
all 10065
imp 10066 89
imp 10067 114
imp 10043 10068
all 10069
v n14
* 5 10071
s 10072
+ 10073 1
= 10074 1124
imp 10075 89
all 10076
imp 10077 89
+ 1129 10072
= 137 10079
imp 10080 89
all 10081
imp 10082 89
imp 10083 89
imp 10078 10084
imp 10085 89
imp 335 10086
imp 1348 10087
all 10088
all 10089
imp 10090 1419
imp 10091 89
imp 10092 89
imp 1114 10093
imp 10094 89
imp 10095 89
all 10096
imp 10097 89
imp 10098 89
all 10099
imp 10100 89
imp 10090 1383
imp 10102 89
imp 10103 89
imp 1114 10104
imp 10105 89
imp 10106 89
all 10107
imp 10108 89
imp 10109 89
all 10110
imp 10111 89
imp 10112 114
imp 10101 10113
all 10114
all 10115
spec 1435 522 2414
spec 10116 137 10117
spec 10070 248 10118
spec 10029 17 10119
imp 521 9403
all 10121
all 10122
= 9979 2697
imp 10124 89
all 10125
imp 10126 89
+ 2702 4937
= 17 10128
imp 10129 89
all 10130
imp 10131 89
imp 10132 89
imp 10127 10133
imp 10134 89
imp 10135 89
imp 10123 10136
imp 10137 89
imp 10138 89
imp 1114 10139
imp 10140 89
imp 10141 89
all 10142
imp 10143 89
imp 10144 89
all 10145
imp 10146 89
+ 7390 529
= 179 10148
imp 10149 89
all 10150
imp 10151 89
imp 10152 9403
all 10153
all 10154
s 5673
+ 10156 1
+ 1161 374
s 10158
* 10159 5
s 10160
= 10157 10161
imp 10162 89
all 10163
imp 10164 89
* 1 10161
+ 10166 5673
= 17 10167
imp 10168 89
all 10169
imp 10170 89
imp 10171 89
imp 10165 10172
imp 10173 89
imp 10174 89
imp 10155 10175
imp 10176 89
imp 10177 89
imp 1114 10178
imp 10179 89
imp 10180 89
all 10181
imp 10182 89
imp 10183 89
all 10184
imp 10185 89
imp 9448 10186
imp 693 9475
all 10188
all 10189
imp 10190 1215
imp 10191 89
imp 10192 89
imp 1114 10193
imp 10194 89
imp 10195 89
all 10196
imp 10197 89
imp 10198 89
all 10199
imp 10200 89
+ 9387 522
= 179 10202
imp 10203 89
all 10204
imp 10205 89
imp 10206 9475
all 10207
all 10208
s 4963
+ 10210 1
+ 4983 137
s 10212
* 10213 5
s 10214
= 10211 10215
imp 10216 89
all 10217
imp 10218 89
* 1 10215
+ 10220 4963
= 17 10221
imp 10222 89
all 10223
imp 10224 89
imp 10225 89
imp 10219 10226
imp 10227 89
imp 10228 89
imp 10209 10229
imp 10230 89
imp 10231 89
imp 1114 10232
imp 10233 89
imp 10234 89
all 10235
imp 10236 89
imp 10237 89
all 10238
imp 10239 89
imp 10201 10240
all 10241
= 4910 8669
imp 10243 89
all 10244
imp 10245 89
+ 8674 522
= 17 10247
imp 10248 89
all 10249
imp 10250 89
imp 10251 89
imp 10246 10252
imp 10253 89
imp 10254 89
imp 9686 10255
imp 10256 89
imp 10257 89
imp 1114 10258
imp 10259 89
imp 10260 89
all 10261
imp 10262 89
imp 10263 89
all 10264
imp 10265 89
imp 9704 10056
imp 10267 89
imp 10268 89
imp 1114 10269
imp 10270 89
imp 10271 89
all 10272
imp 10273 89
imp 10274 89
all 10275
imp 10276 89
imp 693 10087
all 10278
all 10279
imp 10280 1215
imp 10281 89
imp 10282 89
imp 1114 10283
imp 10284 89
imp 10285 89
all 10286
imp 10287 89
imp 10288 89
all 10289
imp 10290 89
+ 9459 522
= 179 10292
imp 10293 89
all 10294
imp 10295 89
imp 10296 10087
all 10297
all 10298
+ 7390 137
s 10300
* 10301 5
s 10302
= 1477 10303
imp 10304 89
all 10305
imp 10306 89
* 1 10303
+ 10308 1475
= 17 10309
imp 10310 89
all 10311
imp 10312 89
imp 10313 89
imp 10307 10314
imp 10315 89
imp 10316 89
imp 10299 10317
imp 10318 89
imp 10319 89
imp 1114 10320
imp 10321 89
imp 10322 89
all 10323
imp 10324 89
imp 10325 89
all 10326
imp 10327 89
imp 10291 10328
all 10329
all 10330
imp 10277 10331
v n15
* 5 10333
s 10334
+ 10335 1
= 10336 1124
imp 10337 89
all 10338
imp 10339 89
+ 1129 10334
= 137 10341
imp 10342 89
all 10343
imp 10344 89
imp 10345 89
imp 10340 10346
imp 10347 89
imp 335 10348
imp 693 10349
all 10350
all 10351
imp 10352 1215
imp 10353 89
imp 10354 89
imp 1114 10355
imp 10356 89
imp 10357 89
all 10358
imp 10359 89
imp 10360 89
all 10361
imp 10362 89
imp 1471 10349
all 10364
all 10365
imp 10366 1495
imp 10367 89
imp 10368 89
imp 1114 10369
imp 10370 89
imp 10371 89
all 10372
imp 10373 89
imp 10374 89
all 10375
imp 10376 89
imp 10363 10377
all 10378
all 10379
imp 10201 10380
all 10381
spec 1512 522 2414
spec 10382 374 10383
spec 10332 122 10384
mp 10266 10385 2414
spec 10242 5 10386
spec 10187 1 10387
mp 9201 10388 2414
subst 10147 485 137 2414 10389
mp 9974 10120 10390
mp 9948 10391 2414
= 248 248
= 1917 1915
imp 10394 89
spec 10395 1 2414
refl 248
law 10397
mp 10393 10396 10398
intro 10399
subst 6399 248 17 10392 10400
mp 7592 2414 10401
intro 10402
gen 10403
mp 9918 9937 10404
intro 10405
dne 10406
mp 252 2414 10407
intro 10408
gen 10409
mp 141 2414 10410
intro 10411
dne 10412
intro 10413
intro 10414
intro 10415
gen 10416
gen 10417
gen 10418
gen 10419
gen 10420
mp 1569 9916 10421
intro 10422
+ 700 1227
= 179 10424
imp 10425 89
all 10426
imp 10427 89
imp 10428 1452
all 10429
all 10430
+ 522 571
s 10432
* 10433 5
s 10434
= 1477 10435
imp 10436 89
all 10437
imp 10438 89
* 1 10435
+ 10440 1475
= 17 10441
imp 10442 89
all 10443
imp 10444 89
imp 10445 89
imp 10439 10446
imp 10447 89
imp 10448 89
imp 10431 10449
imp 10450 89
imp 10451 89
imp 1114 10452
imp 10453 89
imp 10454 89
all 10455
imp 10456 89
imp 10457 89
all 10458
imp 10459 89
imp 9853 10460
all 10461
imp 1508 10462
all 10463
imp 1118 1364
all 10465
all 10466
imp 10467 1306
imp 10468 89
imp 10469 89
imp 1114 10470
imp 10471 89
imp 10472 89
all 10473
imp 10474 89
imp 10475 89
all 10476
imp 10477 89
+ 529 0
= 179 10479
imp 10480 89
all 10481
imp 10482 89
imp 10483 1364
all 10484
all 10485
s 1943
+ 10487 1
+ 374 0
s 10489
* 10490 5
s 10491
= 10488 10492
imp 10493 89
all 10494
imp 10495 89
* 1 10492
+ 10497 1943
= 17 10498
imp 10499 89
all 10500
imp 10501 89
imp 10502 89
imp 10496 10503
imp 10504 89
imp 10505 89
imp 10486 10506
imp 10507 89
imp 10508 89
imp 1114 10509
imp 10510 89
imp 10511 89
all 10512
imp 10513 89
imp 10514 89
all 10515
imp 10516 89
imp 10478 10517
all 10518
ind 1508
+ 700 0
= 179 10521
imp 10522 89
all 10523
imp 10524 89
imp 10525 1452
all 10526
all 10527
+ 522 0
s 10529
* 10530 5
s 10531
= 675 10532
imp 10533 89
all 10534
imp 10535 89
* 1 10532
+ 10537 122
= 17 10538
imp 10539 89
all 10540
imp 10541 89
imp 10542 89
imp 10536 10543
imp 10544 89
imp 10545 89
imp 10528 10546
imp 10547 89
imp 10548 89
imp 1114 10549
imp 10550 89
imp 10551 89
all 10552
imp 10553 89
imp 10554 89
all 10555
imp 10556 89
= 1 69
imp 1118 1452
all 10559
all 10560
imp 10561 1306
imp 10562 89
imp 10563 89
imp 1114 10564
imp 10565 89
imp 10566 89
all 10567
imp 10568 89
imp 10569 89
all 10570
imp 10571 89
imp 10572 825
spec 1319 122 2414
spec 10573 1 10574
mp 10478 10575 2414
subst 827 1 51 10576 3478
spec 53 5 2414
subst 1048 51 1 10577 10578
refl 59
law 10580
subst 10558 59 5 10579 10581
imp 521 1452
all 10583
all 10584
= 4888 2697
imp 10586 89
all 10587
imp 10588 89
+ 2702 374
= 17 10590
imp 10591 89
all 10592
imp 10593 89
imp 10594 89
imp 10589 10595
imp 10596 89
imp 10597 89
imp 10585 10598
imp 10599 89
imp 10600 89
imp 1114 10601
imp 10602 89
imp 10603 89
all 10604
imp 10605 89
imp 10606 89
all 10607
imp 10608 89
subst 10609 17 3717 6487 2414
subst 10557 5 59 10582 10610
intro 10611
gen 10612
mp 10519 10520 10613
imp 9790 9156
all 10615
all 10616
imp 10617 9809
imp 10618 89
imp 10619 89
imp 1114 10620
imp 10621 89
imp 10622 89
all 10623
imp 10624 89
imp 10625 89
all 10626
imp 10627 89
imp 1517 9187
all 10629
all 10630
imp 10631 8864
imp 10632 89
imp 10633 89
imp 1114 10634
imp 10635 89
imp 10636 89
all 10637
imp 10638 89
imp 10639 89
all 10640
imp 10641 89
= 5 6779
imp 10643 89
imp 10642 10644
imp 10645 89
imp 10646 89
all 10647
imp 10648 89
imp 10628 10649
imp 9547 1333
imp 10651 89
imp 10652 89
imp 1114 10653
imp 10654 89
imp 10655 89
all 10656
imp 10657 89
imp 10658 89
all 10659
imp 10660 89
= 5 5694
imp 10662 89
imp 9448 10663
imp 10664 89
imp 10665 89
all 10666
imp 10667 89
imp 10661 10668
all 10669
spec 1405 137 2414
spec 10670 5 10671
spec 10650 1 10672
mp 9853 10673 2414
+ 1161 7434
= 179 10675
imp 10676 89
all 10677
imp 10678 89
imp 10679 9156
all 10680
all 10681
* 522 137
s 10683
+ 10684 1
+ 529 573
s 10686
* 10687 5
s 10688
= 10685 10689
imp 10690 89
all 10691
imp 10692 89
* 1 10689
+ 10694 10683
= 17 10695
imp 10696 89
all 10697
imp 10698 89
imp 10699 89
imp 10693 10700
imp 10701 89
imp 10702 89
imp 10682 10703
imp 10704 89
imp 10705 89
imp 1114 10706
imp 10707 89
imp 10708 89
all 10709
imp 10710 89
imp 10711 89
all 10712
imp 10713 89
+ 4983 8667
= 179 10715
imp 10716 89
all 10717
imp 10718 89
imp 10719 9187
all 10720
all 10721
s 10424
* 10723 5
s 10724
= 675 10725
imp 10726 89
all 10727
imp 10728 89
* 1 10725
+ 10730 122
= 17 10731
imp 10732 89
all 10733
imp 10734 89
imp 10735 89
imp 10729 10736
imp 10737 89
imp 10738 89
imp 10722 10739
imp 10740 89
imp 10741 89
imp 1114 10742
imp 10743 89
imp 10744 89
all 10745
imp 10746 89
imp 10747 89
all 10748
imp 10749 89
* 248 374
* 1915 522
= 10752 1
* 122 6738
* 137 1275
= 10755 1917
subst 1023 5 6738 2414 2524
refl 10754
law 10758
subst 10756 6738 5 10757 10759
* 1 1235
= 1 10755
= 10755 1
* 1395 374
* 9025 1
* 5 1917
= 10765 10766
spec 86 1 2414
spec 85 122 10768
spec 10767 374 10769
= 10752 6779
refl 10751
law 10772
subst 10771 248 1395 7649 10773
= 1 10752
* 1915 1
* 137 59
= 10776 10777
* 1997 1
* 374 59
= 10779 10780
all 10781
spec 86 122 2414
spec 10782 1 10783
spec 10778 374 10784
subst 10775 10751 10754 10785 10773
subst 10763 10751 10764 10774 10786
subst 10763 10764 10761 10770 10787
subst 10762 10754 10761 10788 10759
subst 10753 10764 10761 10770 10774
subst 10753 10761 10754 10789 10790
subst 10753 10754 158 10760 10791
imp 521 9187
all 10793
all 10794
* 4937 1161
s 10796
+ 10797 1
= 10798 2697
imp 10799 89
all 10800
imp 10801 89
+ 2702 10796
= 17 10803
imp 10804 89
all 10805
imp 10806 89
imp 10807 89
imp 10802 10808
imp 10809 89
imp 10810 89
imp 10795 10811
imp 10812 89
imp 10813 89
imp 1114 10814
imp 10815 89
imp 10816 89
all 10817
imp 10818 89
imp 10819 89
all 10820
imp 10821 89
s 143
+ 137 178
+ 374 122
s 10825
= 10826 1
+ 51 1996
+ 374 293
= 1 10829
= 10829 1
+ 137 3638
+ 374 2892
= 10833 1
+ 51 143
+ 51 10825
= 10836 226
spec 5715 17 5716
refl 10835
law 10839
subst 10837 143 1996 10838 10840
+ 374 226
+ 51 5714
= 10842 10843
spec 5728 51 5729
spec 10844 17 10845
subst 10834 10835 10828 10841 10846
= 10829 5714
= 293 1
spec 5771 51 5772
= 1 3136
= 3136 1
= 3144 203
refl 3718
law 10854
subst 10853 3717 17 5559 10855
addS 17 0
law 10857
subst 10852 3718 178 10856 10858
refl 3714
law 10860
subst 10851 3714 178 10859 10861
subst 10849 3714 3638 10850 10862
refl 10824
law 10864
subst 10848 178 3638 10863 10865
subst 10831 10832 10828 10847 10866
subst 10830 10824 10828 10867 10865
+ 1996 51
+ 6702 51
= 10870 1
+ 17 2908
+ 122 226
+ 51 123
= 10873 10874
spec 6755 51 6756
spec 10875 137 10876
+ 17 3140
+ 374 51
+ 122 10879
= 10880 123
spec 5715 51 5716
refl 10878
law 10883
subst 10881 3140 2908 10882 10884
spec 6840 51 6841
subst 10871 10878 10872 10885 10886
subst 10871 10872 10828 10877 10887
s 1996
= 1 10870
+ 1996 0
s 10891
+ 6702 0
s 10893
= 10894 203
add0 1996
law 10896
refl 10892
law 10898
subst 10895 10891 1996 10897 10899
addS 1996 0
law 10901
subst 10871 10892 10889 10900 10902
refl 10869
law 10904
subst 10890 10869 10889 10903 10905
= 10826 203
refl 10823
law 10908
subst 10907 143 1996 10838 10909
subst 10827 10889 10869 10906 10910
subst 10827 10869 10828 10888 10911
subst 10827 10828 10824 10868 10912
+ 1161 529
= 179 10914
imp 10915 89
all 10916
imp 10917 89
imp 10918 9156
all 10919
all 10920
+ 529 374
s 10922
* 10923 5
s 10924
= 9950 10925
imp 10926 89
all 10927
imp 10928 89
* 1 10925
+ 10930 4915
= 17 10931
imp 10932 89
all 10933
imp 10934 89
imp 10935 89
imp 10929 10936
imp 10937 89
imp 10938 89
imp 10921 10939
imp 10940 89
imp 10941 89
imp 1114 10942
imp 10943 89
imp 10944 89
all 10945
imp 10946 89
imp 10947 89
all 10948
imp 10949 89
+ 4983 700
= 179 10951
imp 10952 89
all 10953
imp 10954 89
imp 10955 9187
all 10956
all 10957
s 1467
* 10959 5
s 10960
= 675 10961
imp 10962 89
all 10963
imp 10964 89
* 1 10961
+ 10966 122
= 17 10967
imp 10968 89
all 10969
imp 10970 89
imp 10971 89
imp 10965 10972
imp 10973 89
imp 10974 89
imp 10958 10975
imp 10976 89
imp 10977 89
imp 1114 10978
imp 10979 89
imp 10980 89
all 10981
imp 10982 89
imp 10983 89
all 10984
imp 10985 89
s 10951
= 179 10987
imp 10988 89
all 10989
imp 10990 89
imp 10991 9187
all 10992
all 10993
s 10959
* 10995 5
s 10996
= 9549 10997
imp 10998 89
all 10999
imp 11000 89
* 1 10997
+ 11002 5851
= 17 11003
imp 11004 89
all 11005
imp 11006 89
imp 11007 89
imp 11001 11008
imp 11009 89
imp 11010 89
imp 10994 11011
imp 11012 89
imp 11013 89
imp 1114 11014
imp 11015 89
imp 11016 89
all 11017
imp 11018 89
imp 11019 89
all 11020
imp 11021 89
imp 10986 11022
imp 1231 9403
all 11024
all 11025
* 122 4983
s 11027
+ 11028 1
= 11029 1240
imp 11030 89
all 11031
imp 11032 89
+ 1245 11027
= 17 11034
imp 11035 89
all 11036
imp 11037 89
imp 11038 89
imp 11033 11039
imp 11040 89
imp 11041 89
imp 11026 11042
imp 11043 89
imp 11044 89
imp 1114 11045
imp 11046 89
imp 11047 89
all 11048
imp 11049 89
imp 11050 89
all 11051
imp 11052 89
imp 9932 11053
all 11054
spec 1268 374 2414
spec 11055 143 11056
spec 11023 248 11057
= 10157 10961
imp 11059 89
all 11060
imp 11061 89
+ 10966 5673
= 17 11063
imp 11064 89
all 11065
imp 11066 89
imp 11067 89
imp 11062 11068
imp 11069 89
imp 11070 89
imp 10958 11071
imp 11072 89
imp 11073 89
imp 1114 11074
imp 11075 89
imp 11076 89
all 11077
imp 11078 89
imp 11079 89
all 11080
imp 11081 89
imp 10642 11082
spec 11083 1 2414
mp 9867 11084 2414
mp 10950 11058 11085
subst 10822 10823 10824 10913 11086
subst 10750 10751 158 10792 11087
intro 11088
mp 9868 2414 2414
intro 11090
intro 11091
mp 9870 2414 11092
intro 11093
dne 11094
mp 9868 11089 11095
intro 11096
mp 9867 2414 2414
intro 11098
intro 11099
mp 9870 2414 11100
intro 11101
dne 11102
mp 9867 11097 11103
intro 11104
mp 9871 11105 2414
mp 10714 2414 11106
intro 11107
gen 11108
mp 9873 10674 11109
intro 11110
dne 11111
intro 11112
gen 11113
intro 11114
gen 11115
mp 10464 10614 11116
intro 11117
gen 11118
gen 11119
gen 11120
mp 1513 10423 11121
intro 11122
= 572 9795
imp 11124 89
all 11125
imp 11126 89
+ 9800 137
= 17 11128
imp 11129 89
all 11130
imp 11131 89
imp 11132 89
imp 11127 11133
imp 11134 89
imp 11135 89
imp 9793 11136
imp 11137 89
imp 11138 89
imp 1114 11139
imp 11140 89
imp 11141 89
all 11142
imp 11143 89
imp 11144 89
all 11145
imp 11146 89
imp 9820 114
imp 11147 11148
all 11149
all 11150
imp 1434 11151
all 11152
= 572 1101
imp 11154 89
all 11155
imp 11156 89
+ 1106 137
= 17 11158
imp 11159 89
all 11160
imp 11161 89
imp 11162 89
imp 11157 11163
imp 11164 89
imp 11165 89
imp 9765 11166
imp 11167 89
imp 11168 89
imp 1114 11169
imp 11170 89
imp 11171 89
all 11172
imp 11173 89
imp 11174 89
all 11175
imp 11176 89
imp 9776 114
imp 11177 11178
all 11179
all 11180
ind 1434
imp 10478 825
spec 1319 17 2414
spec 11183 1 11184
mp 9776 11185 2414
subst 827 1 51 11186 3478
spec 11183 5 11184
mp 11177 11188 2414
subst 1959 51 1 11187 11189
intro 11190
intro 11191
gen 11192
gen 11193
mp 11181 11182 11194
= 17 7646
imp 11196 89
imp 9831 11197
imp 11198 89
imp 11199 89
all 11200
= 675 9241
imp 11202 89
all 11203
imp 11204 89
+ 9246 122
= 17 11206
imp 11207 89
all 11208
imp 11209 89
imp 11210 89
imp 11205 11211
imp 11212 89
imp 11213 89
imp 9235 11214
imp 11215 89
imp 11216 89
imp 1114 11217
imp 11218 89
imp 11219 89
all 11220
imp 11221 89
imp 11222 89
all 11223
imp 11224 89
imp 9170 9869
imp 11226 89
imp 11227 89
all 11228
imp 11229 89
imp 11225 11230
imp 1231 9156
all 11232
all 11233
imp 11234 1333
imp 11235 89
imp 11236 89
imp 1114 11237
imp 11238 89
imp 11239 89
all 11240
imp 11241 89
imp 11242 89
all 11243
imp 11244 89
imp 1348 9187
all 11246
all 11247
imp 11248 1383
imp 11249 89
imp 11250 89
imp 1114 11251
imp 11252 89
imp 11253 89
all 11254
imp 11255 89
imp 11256 89
all 11257
imp 11258 89
imp 11259 10644
imp 11260 89
imp 11261 89
all 11262
imp 11263 89
imp 11245 11264
all 11265
spec 1405 122 2414
spec 11266 17 11267
spec 11231 5 11268
mp 11147 11269 2414
= 17 6738
imp 11271 89
imp 9170 11272
imp 11273 89
imp 11274 89
all 11275
= 572 9241
imp 11277 89
all 11278
imp 11279 89
+ 9246 137
= 17 11281
imp 11282 89
all 11283
imp 11284 89
imp 11285 89
imp 11280 11286
imp 11287 89
imp 11288 89
imp 9235 11289
imp 11290 89
imp 11291 89
imp 1114 11292
imp 11293 89
imp 11294 89
all 11295
imp 11296 89
imp 11297 89
all 11298
imp 11299 89
= 675 9279
imp 11301 89
all 11302
imp 11303 89
+ 9284 122
= 17 11305
imp 11306 89
all 11307
imp 11308 89
imp 11309 89
imp 11304 11310
imp 11311 89
imp 11312 89
imp 9273 11313
imp 11314 89
imp 11315 89
imp 1114 11316
imp 11317 89
imp 11318 89
all 11319
imp 11320 89
imp 11321 89
all 11322
imp 11323 89
imp 9686 10016
imp 11325 89
imp 11326 89
imp 1114 11327
imp 11328 89
imp 11329 89
all 11330
imp 11331 89
imp 11332 89
all 11333
imp 11334 89
imp 11335 10644
imp 11336 89
imp 11337 89
all 11338
imp 11339 89
imp 11324 11340
spec 10670 122 10671
spec 11341 5 11342
mp 11300 11343 2414
= 6809 1
mp 11271 2414 2414
intro 11346
intro 11347
mp 11273 2414 11348
intro 11349
dne 11350
subst 1813 17 6738 11351 7729
= 6809 6779
= 572 8603
imp 11354 89
all 11355
imp 11356 89
+ 8608 137
= 17 11358
imp 11359 89
all 11360
imp 11361 89
imp 11362 89
imp 11357 11363
imp 11364 89
imp 11365 89
imp 9159 11366
imp 11367 89
imp 11368 89
imp 1114 11369
imp 11370 89
imp 11371 89
all 11372
imp 11373 89
imp 11374 89
all 11375
imp 11376 89
= 4888 8669
imp 11378 89
all 11379
imp 11380 89
+ 8674 374
= 17 11382
imp 11383 89
all 11384
imp 11385 89
imp 11386 89
imp 11381 11387
imp 11388 89
imp 11389 89
imp 9686 11390
imp 11391 89
imp 11392 89
imp 1114 11393
imp 11394 89
imp 11395 89
all 11396
imp 11397 89
imp 11398 89
all 11399
imp 11400 89
imp 11335 1959
imp 11401 11402
imp 10277 114
imp 9715 11404
all 11405
spec 11406 5 2414
spec 11403 1 11407
= 122 1119
imp 11409 89
imp 11377 11410
mp 11377 2414 2414
intro 11412
intro 11413
mp 11411 2414 11414
intro 11415
dne 11416
mp 11377 11408 11417
mp 9170 2414 2414
intro 11419
intro 11420
mp 11273 2414 11421
intro 11422
dne 11423
mp 9170 11418 11424
refl 1119
law 11426
subst 11353 5 1 11425 11427
subst 11345 6738 17 11352 11428
mp 11409 2414 2414
intro 11430
intro 11431
mp 11411 2414 11432
intro 11433
dne 11434
subst 4904 1119 17 11429 11435
mp 4874 2414 11436
intro 11437
gen 11438
mp 11276 11344 11439
intro 11440
dne 11441
mp 37 2414 11442
intro 11443
gen 11444
mp 11201 11270 11445
intro 11446
dne 11447
intro 11448
intro 11449
gen 11450
gen 11451
intro 11452
gen 11453
mp 11153 11195 11454
gen 11455
mp 1436 11123 11456
intro 11457
imp 11201 89
= 122 6738
imp 11460 89
imp 9170 11461
imp 11462 89
imp 11463 89
all 11464
imp 11465 89
* 573 17
s 11467
= 7 11468
imp 11469 89
all 11470
imp 11471 89
* 1 11468
+ 11473 5
= 122 11474
imp 11475 89
all 11476
imp 11477 89
imp 11478 89
imp 11472 11479
imp 11480 89
imp 11481 89
all 11482
= 374 328
imp 11484 89
all 11485
imp 11486 89
imp 11487 89
imp 317 11488
imp 11489 89
imp 11490 89
all 11491
imp 11492 89
all 11493
spec 345 5 2414
spec 11494 1 11495
spec 343 122 11496
= 137 6779
imp 11498 89
imp 11335 11499
imp 11500 89
imp 11501 89
all 11502
imp 11503 89
spec 11502 1 2414
= 137 1107
imp 11506 89
all 11507
imp 11508 89
imp 11509 89
imp 1105 11510
imp 11511 89
= 522 328
imp 11513 89
all 11514
imp 11515 89
imp 11516 89
imp 317 11517
imp 11518 89
= 522 1444
imp 11520 89
all 11521
imp 11522 89
imp 11523 89
imp 1443 11524
imp 11525 89
imp 11519 11526
imp 1517 11527
all 11528
all 11529
= 179 1522
imp 11531 89
all 11532
imp 11533 89
+ 1527 17
= 137 11535
imp 11536 89
all 11537
imp 11538 89
imp 11539 89
imp 11534 11540
imp 11541 89
imp 11542 89
imp 11530 11543
imp 11544 89
imp 11545 89
imp 11512 11546
imp 11547 89
imp 11548 89
all 11549
imp 11550 89
spec 9168 17 2414
= 734 9028
imp 11553 89
all 11554
imp 11555 89
* 1 9028
+ 11557 51
= 122 11558
imp 11559 89
all 11560
imp 11561 89
imp 11562 89
imp 11556 11563
imp 11564 89
* 1122 137
s 11566
= 1351 11567
imp 11568 89
all 11569
imp 11570 89
* 1 11567
+ 11572 1349
= 374 11573
imp 11574 89
all 11575
imp 11576 89
imp 11577 89
imp 11571 11578
imp 11579 89
imp 1185 11580
imp 1348 11581
all 11582
all 11583
imp 11584 11482
imp 11585 89
imp 11586 89
imp 11565 11587
imp 11588 89
spec 11549 5 2414
mp 11565 2414 2414
= 675 8667
imp 11592 89
all 11593
imp 11594 89
= 7 394
imp 11596 89
all 11597
imp 11598 89
* 1 394
+ 11600 5
= 522 11601
imp 11602 89
all 11603
imp 11604 89
imp 11605 89
imp 11599 11606
imp 11607 89
* 895 374
s 11609
= 1439 11610
imp 11611 89
all 11612
imp 11613 89
* 1 11610
+ 11615 1437
= 522 11616
imp 11617 89
all 11618
imp 11619 89
imp 11620 89
imp 11614 11621
imp 11622 89
imp 11608 11623
imp 11595 11624
* 1122 522
s 11626
= 9143 11627
imp 11628 89
all 11629
imp 11630 89
* 1 11627
+ 11632 9141
= 529 11633
imp 11634 89
all 11635
imp 11636 89
imp 11637 89
imp 11631 11638
imp 11639 89
imp 538 11640
imp 9270 11641
all 11642
spec 11643 5 2414
spec 11625 1 11644
= 5972 7434
imp 11646 89
all 11647
imp 11648 89
= 6027 5
imp 11650 89
all 11651
imp 11652 89
imp 11653 3867
imp 4936 11654
spec 6144 522 6145
spec 11655 1227 11656
mp 1348 11657 2414
spec 112 522 2414
mp 11649 11658 11659
mp 9790 11645 11660
mp 1185 11661 2414
intro 11662
intro 11663
gen 11664
gen 11665
mp 11584 2414 11666
mp 11481 11667 2414
intro 11668
mp 11586 11591 11669
intro 11670
mp 11589 11590 11671
intro 11672
mp 11551 11552 11673
intro 11674
mp 9170 2414 11675
* 2844 17
s 11677
= 1277 11678
imp 11679 89
all 11680
imp 11681 89
* 1 11678
+ 11683 1275
= 122 11684
imp 11685 89
all 11686
imp 11687 89
imp 11688 89
imp 11682 11689
imp 11690 89
= 572 11678
imp 11692 89
all 11693
imp 11694 89
+ 11683 137
= 122 11696
imp 11697 89
all 11698
imp 11699 89
imp 11700 89
imp 11695 11701
imp 11702 89
* 9239 122
s 11704
= 4888 11705
imp 11706 89
all 11707
imp 11708 89
* 1 11705
+ 11710 374
= 137 11711
imp 11712 89
all 11713
imp 11714 89
imp 11715 89
imp 11709 11716
imp 11717 89
= 7 11705
imp 11719 89
all 11720
imp 11721 89
+ 11710 5
= 137 11723
imp 11724 89
all 11725
imp 11726 89
imp 11727 89
imp 11722 11728
imp 11729 89
imp 11730 4904
imp 11718 11731
* 9277 137
s 11733
= 179 11734
imp 11735 89
all 11736
imp 11737 89
* 1 11734
+ 11739 17
= 374 11740
imp 11741 89
all 11742
imp 11743 89
imp 11744 89
imp 11738 11745
imp 11746 89
= 7 11734
imp 11748 89
all 11749
imp 11750 89
+ 11739 5
= 374 11752
imp 11753 89
all 11754
imp 11755 89
imp 11756 89
imp 11751 11757
imp 11758 89
imp 11759 114
imp 11747 11760
all 11761
= 179 394
imp 11763 89
all 11764
imp 11765 89
+ 11600 17
= 522 11767
imp 11768 89
all 11769
imp 11770 89
imp 11771 89
imp 11766 11772
imp 11773 89
imp 11608 114
imp 11774 11775
all 11776
all 11777
= 529 472
imp 11779 89
all 11780
imp 11781 89
imp 11782 89
imp 470 11783
imp 11784 89
= 529 627
imp 11786 89
all 11787
imp 11788 89
imp 11789 89
imp 626 11790
imp 11791 89
imp 11792 114
imp 11785 11793
all 11794
all 11795
all 11796
spec 640 17 2414
spec 11797 5 11798
spec 11778 571 11799
spec 11762 122 11800
spec 11732 6738 11801
mp 11703 11802 2414
= 4888 573
imp 11804 89
all 11805
imp 11806 89
= 4910 1227
imp 11808 89
all 11809
imp 11810 89
* 1227 122
s 11812
= 7 11813
imp 11814 89
all 11815
imp 11816 89
* 1 11813
+ 11818 5
= 137 11819
imp 11820 89
all 11821
imp 11822 89
imp 11823 89
imp 11817 11824
imp 11825 89
= 1198 11705
imp 11827 89
all 11828
imp 11829 89
+ 11710 1196
= 137 11831
imp 11832 89
all 11833
imp 11834 89
imp 11835 89
imp 11830 11836
imp 11837 89
imp 11826 11838
imp 11811 11839
imp 9790 11581
all 11841
spec 11842 137 2414
spec 11840 1 11843
spec 102 571 2414
mp 11807 11844 11845
mp 11481 11846 2414
mp 11691 11803 11847
mp 11460 11676 11848
intro 11849
mp 11463 11505 11850
intro 11851
mp 11504 2414 11852
intro 11853
gen 11854
mp 11483 11497 11855
intro 11856
dne 11857
intro 11858
mp 1332 2414 2414
intro 11860
intro 11861
mp 1334 2414 11862
intro 11863
dne 11864
mp 1332 11859 11865
intro 11866
mp 1234 2414 2414
intro 11868
intro 11869
mp 1334 2414 11870
intro 11871
dne 11872
mp 1234 11867 11873
intro 11874
mp 1335 2414 2414
intro 11876
intro 11877
mp 1337 2414 11878
intro 11879
dne 11880
mp 1335 11875 11881
intro 11882
mp 1114 2414 2414
intro 11884
intro 11885
mp 1337 2414 11886
intro 11887
dne 11888
mp 1114 11883 11889
intro 11890
mp 1338 11891 2414
mp 11466 2414 11892
intro 11893
gen 11894
mp 1340 2414 11895
intro 11896
dne 11897
mp 11459 2414 11898
intro 11899
gen 11900
mp 1343 2414 11901
intro 11902
dne 11903
intro 11904
gen 11905
gen 11906
gen 11907
mp 1406 11458 11908
intro 11909
= 572 9028
imp 11911 89
all 11912
imp 11913 89
+ 11557 137
= 122 11915
imp 11916 89
all 11917
imp 11918 89
imp 11919 89
imp 11914 11920
imp 11921 89
= 7 9028
imp 11923 89
all 11924
imp 11925 89
+ 11557 5
= 122 11927
imp 11928 89
all 11929
imp 11930 89
imp 11931 89
imp 11926 11932
imp 11933 89
imp 11934 6473
imp 11922 11935
= 179 9039
imp 11937 89
all 11938
imp 11939 89
* 1 9039
+ 11941 17
= 137 11942
imp 11943 89
all 11944
imp 11945 89
imp 11946 89
imp 11940 11947
imp 11948 89
= 7 9039
imp 11950 89
all 11951
imp 11952 89
+ 11941 5
= 137 11954
imp 11955 89
all 11956
imp 11957 89
imp 11958 89
imp 11953 11959
imp 11960 89
imp 11961 114
imp 11949 11962
all 11963
= 522 472
imp 11965 89
all 11966
imp 11967 89
imp 11968 89
imp 470 11969
imp 11970 89
= 522 627
imp 11972 89
all 11973
imp 11974 89
imp 11975 89
imp 626 11976
imp 11977 89
imp 11978 114
imp 11971 11979
all 11980
all 11981
all 11982
spec 640 5 2414
spec 11983 1 11984
spec 638 0 11985
spec 11964 17 11986
spec 11936 51 11987
mp 1305 11988 2414
mp 1114 11989 2414
intro 11990
mp 1305 2414 2414
intro 11992
intro 11993
mp 1307 2414 11994
intro 11995
dne 11996
mp 1305 11991 11997
intro 11998
mp 1293 2414 2414
intro 12000
intro 12001
mp 1307 2414 12002
intro 12003
dne 12004
mp 1293 11999 12005
intro 12006
mp 1308 2414 2414
intro 12008
intro 12009
mp 1310 2414 12010
intro 12011
dne 12012
mp 1308 12007 12013
intro 12014
mp 1310 2414 11886
intro 12016
dne 12017
mp 1114 12015 12018
intro 12019
mp 1311 12020 2414
mp 2386 2414 12021
intro 12022
gen 12023
mp 1313 2414 12024
intro 12025
dne 12026
mp 823 2414 12027
intro 12028
gen 12029
mp 1316 2414 12030
intro 12031
dne 12032
intro 12033
gen 12034
gen 12035
mp 1320 11910 12036
intro 12037
imp 1344 89
all 12039
imp 12040 89
imp 1272 12041
all 12042
imp 1317 89
all 12044
imp 12045 89
ind 1272
spec 12044 51 2414
mp 1153 12048 8573
intro 12049
mp 12046 12047 12050
imp 9820 89
all 12052
imp 12053 89
spec 12052 3814 2414
s 9013
+ 12056 1
= 12057 9795
imp 12058 89
all 12059
imp 12060 89
+ 9800 9013
= 17 12062
imp 12063 89
all 12064
imp 12065 89
imp 12066 89
imp 12061 12067
imp 12068 89
imp 12069 89
imp 9793 12070
imp 12071 89
imp 12072 89
imp 1114 12073
imp 12074 89
imp 12075 89
all 12076
imp 12077 89
imp 12078 89
all 12079
imp 12080 89
imp 1394 12081
s 5943
+ 12083 1
= 12084 1240
imp 12085 89
all 12086
imp 12087 89
+ 1245 5943
= 17 12089
imp 12090 89
all 12091
imp 12092 89
imp 12093 89
imp 12088 12094
imp 12095 89
imp 12096 89
imp 9842 12097
imp 12098 89
imp 12099 89
imp 1114 12100
imp 12101 89
imp 12102 89
all 12103
imp 12104 89
imp 12105 89
all 12106
imp 12107 89
imp 1466 12108
all 12109
spec 1268 17 2414
spec 12110 5 12111
spec 12082 1 12112
mp 1226 12113 2414
mp 1265 12055 12114
intro 12115
mp 12054 2414 12116
intro 12117
gen 12118
mp 1271 2414 12119
intro 12120
dne 12121
intro 12122
gen 12123
mp 12043 12051 12124
gen 12125
mp 1274 12038 12126
intro 12127
* 137 522
s 12129
+ 12130 1
= 12131 9795
imp 12132 89
all 12133
imp 12134 89
+ 9800 12129
= 17 12136
imp 12137 89
all 12138
imp 12139 89
imp 12140 89
imp 12135 12141
imp 12142 89
imp 12143 89
imp 9793 12144
imp 12145 89
imp 12146 89
imp 1114 12147
imp 12148 89
imp 12149 89
all 12150
imp 12151 89
imp 12152 89
all 12153
imp 12154 89
* 374 529
s 12156
+ 12157 1
= 12158 9241
imp 12159 89
all 12160
imp 12161 89
+ 9246 12156
= 17 12163
imp 12164 89
all 12165
imp 12166 89
imp 12167 89
imp 12162 12168
imp 12169 89
imp 12170 89
imp 9235 12171
imp 12172 89
imp 12173 89
imp 1114 12174
imp 12175 89
imp 12176 89
all 12177
imp 12178 89
imp 12179 89
all 12180
imp 12181 89
= 7 391
imp 12183 89
all 12184
imp 12185 89
* 1 391
+ 12187 5
= 522 12188
imp 12189 89
all 12190
imp 12191 89
imp 12192 89
imp 12186 12193
imp 12194 89
imp 12195 335
imp 9232 12196
all 12197
all 12198
imp 12199 89
imp 12170 12200
imp 12201 89
imp 12202 89
all 12203
imp 12204 89
imp 12205 89
all 12206
imp 538 335
imp 9270 12208
all 12209
all 12210
imp 12211 89
imp 11312 12212
imp 12213 89
imp 12214 89
all 12215
imp 12216 89
imp 12217 89
all 12218
imp 12219 89
* 17 137
= 1161 702
imp 12222 89
all 12223
imp 12224 89
imp 12225 89
imp 699 12226
imp 12227 89
imp 12228 335
imp 693 12229
all 12230
all 12231
imp 12232 89
imp 689 12233
imp 12234 89
imp 12235 89
all 12236
imp 12237 89
imp 12238 89
all 12239
imp 12240 89
all 12241
all 12242
spec 725 5 2414
spec 12243 1 12244
spec 723 293 12245
spec 12220 12221 12246
* 522 700
s 12248
+ 12249 1
= 12250 9279
imp 12251 89
all 12252
imp 12253 89
+ 9284 12248
= 17 12255
imp 12256 89
all 12257
imp 12258 89
imp 12259 89
imp 12254 12260
imp 12261 89
imp 12262 89
imp 9273 12263
imp 12264 89
imp 12265 89
imp 1114 12266
imp 12267 89
imp 12268 89
all 12269
imp 12270 89
imp 12271 89
all 12272
imp 12273 89
* 529 1161
s 12275
+ 12276 1
= 12277 9333
imp 12278 89
all 12279
imp 12280 89
+ 9338 12275
= 17 12282
imp 12283 89
all 12284
imp 12285 89
imp 12286 89
imp 12281 12287
imp 12288 89
imp 12289 89
imp 9330 12290
imp 12291 89
imp 12292 89
imp 1114 12293
imp 12294 89
imp 12295 89
all 12296
imp 12297 89
imp 12298 89
all 12299
imp 12300 89
= 122 1107
imp 12302 89
all 12303
imp 12304 89
imp 12305 89
imp 1105 12306
imp 12307 89
= 374 9148
imp 12309 89
all 12310
imp 12311 89
imp 12312 89
imp 9147 12313
imp 12314 89
imp 11490 12315
imp 9270 12316
all 12317
all 12318
= 122 12255
imp 12320 89
all 12321
imp 12322 89
imp 12323 89
imp 12254 12324
imp 12325 89
imp 12326 89
imp 12319 12327
imp 12328 89
imp 12329 89
imp 12308 12330
imp 12331 89
imp 12332 89
all 12333
imp 12334 89
spec 12299 5 2414
spec 12333 1 2414
= 734 9039
imp 12338 89
all 12339
imp 12340 89
+ 11941 51
= 137 12342
imp 12343 89
all 12344
imp 12345 89
imp 12346 89
imp 12341 12347
imp 12348 89
= 226 1227
imp 12350 89
all 12351
imp 12352 89
= 226 7434
imp 12354 89
all 12355
imp 12356 89
= 7 9084
imp 12358 89
all 12359
imp 12360 89
* 1 9084
+ 12362 5
= 374 12363
imp 12364 89
all 12365
imp 12366 89
imp 12367 89
imp 12361 12368
imp 12369 89
imp 12370 11934
imp 12357 12371
spec 12198 0 2414
spec 12372 51 12373
spec 230 374 2414
mp 12353 12374 12375
mp 12349 12376 2414
mp 1114 2414 12377
= 5 529
imp 12379 89
* 1122 374
s 12381
= 1439 12382
imp 12383 89
all 12384
imp 12385 89
* 1 12382
+ 12387 1437
= 522 12388
imp 12389 89
all 12390
imp 12391 89
imp 12392 89
imp 12386 12393
imp 12394 89
= 8840 8667
imp 12396 89
all 12397
imp 12398 89
= 896 8790
imp 12400 89
all 12401
imp 12402 89
* 895 522
s 12404
= 7 12405
imp 12406 89
all 12407
imp 12408 89
* 1 12405
+ 12410 5
= 529 12411
imp 12412 89
all 12413
imp 12414 89
imp 12415 89
imp 12409 12416
imp 12417 89
* 895 137
s 12419
= 7 12420
imp 12421 89
all 12422
imp 12423 89
* 1 12420
+ 12425 5
= 374 12426
imp 12427 89
all 12428
imp 12429 89
imp 12430 89
imp 12424 12431
imp 12432 89
imp 12418 12433
imp 12403 12434
imp 709 12195
imp 9327 12436
all 12437
spec 12438 6 2414
spec 12435 5744 12439
imp 3867 8848
spec 185 6 2414
spec 12441 529 12442
mp 1517 12443 2414
mp 12399 12440 12444
* 293 522
s 12446
= 7 12447
imp 12448 89
all 12449
imp 12450 89
* 1 12447
+ 12452 5
= 529 12453
imp 12454 89
all 12455
imp 12456 89
imp 12457 89
imp 12451 12458
imp 12459 89
= 9143 12405
imp 12461 89
all 12462
imp 12463 89
+ 12410 9141
= 529 12465
imp 12466 89
all 12467
imp 12468 89
imp 12469 89
imp 12464 12470
imp 12471 89
imp 12460 12472
imp 4962 12473
* 1122 529
s 12475
= 9174 12476
imp 12477 89
all 12478
imp 12479 89
* 1 12476
+ 12481 9172
= 700 12482
imp 12483 89
all 12484
imp 12485 89
imp 12486 89
imp 12480 12487
imp 12488 89
imp 709 12489
imp 8663 12490
all 12491
spec 12492 5 2414
spec 12474 1 12493
mp 1517 12494 2414
all 12438
imp 9386 1171
all 12497
all 12498
= 675 8790
imp 12500 89
all 12501
imp 12502 89
imp 634 12460
imp 12503 12504
imp 12499 12505
s 9387
= 179 12507
imp 12508 89
all 12509
imp 12510 89
* 178 1161
s 12512
= 7 12513
imp 12514 89
all 12515
imp 12516 89
* 1 12513
+ 12518 5
= 4983 12519
imp 12520 89
all 12521
imp 12522 89
imp 12523 89
imp 12517 12524
imp 12525 89
imp 12526 709
imp 12511 12527
all 12528
all 12529
imp 12195 709
imp 9327 12531
imp 12530 12532
all 12533
* 178 4983
s 12535
= 7 12536
imp 12537 89
all 12538
imp 12539 89
* 1 12536
+ 12541 5
= 7390 12542
imp 12543 89
all 12544
imp 12545 89
imp 12546 89
imp 12540 12547
imp 12548 89
imp 12549 1170
imp 521 12550
all 12551
all 12552
imp 538 1170
imp 1178 12554
imp 12553 12555
all 12556
all 12557
* 178 7390
s 12559
= 7 12560
imp 12561 89
all 12562
imp 12563 89
* 1 12560
+ 12565 5
= 9387 12566
imp 12567 89
all 12568
imp 12569 89
imp 12570 89
imp 12564 12571
imp 12572 89
= 4983 531
imp 12574 89
all 12575
imp 12576 89
imp 12577 89
imp 528 12578
imp 12579 89
imp 12573 12580
imp 521 12581
all 12582
all 12583
= 700 653
imp 12585 89
all 12586
imp 12587 89
imp 12588 89
imp 651 12589
imp 12590 89
imp 12591 12526
imp 1178 12592
imp 12584 12593
all 12594
all 12595
all 12596
* 178 9387
s 12598
= 7 12599
imp 12600 89
all 12601
imp 12602 89
* 1 12599
+ 12604 5
= 9459 12605
imp 12606 89
all 12607
imp 12608 89
imp 12609 89
imp 12603 12610
imp 12611 89
imp 12612 538
imp 521 12613
all 12614
all 12615
imp 1185 12549
imp 1178 12617
imp 12616 12618
all 12619
all 12620
all 12621
all 12622
= 10071 1163
imp 12624 89
all 12625
imp 12626 89
imp 12627 89
imp 1160 12628
imp 12629 89
imp 12630 538
imp 521 12631
all 12632
all 12633
= 9387 531
imp 12635 89
all 12636
imp 12637 89
imp 12638 89
imp 528 12639
imp 12640 89
imp 1185 12641
imp 1178 12642
imp 12634 12643
all 12644
all 12645
all 12646
all 12647
all 12648
spec 1194 374 2414
spec 12649 137 12650
spec 12623 122 12651
spec 12597 17 12652
spec 12558 7434 12653
spec 12534 5 12654
spec 12506 1 12655
mp 12496 12656 2414
mp 9232 12657 2414
mp 335 12658 2414
mp 12195 12495 12659
mp 12395 12445 12660
intro 12661
= 25 700
imp 12663 89
all 12664
imp 12665 89
imp 1960 3867
imp 131 12667
spec 220 5 2414
spec 12668 529 12669
spec 9598 529 9599
mp 9232 12671 2414
mp 12666 12670 12672
mp 12380 12673 2414
mp 1517 12662 12674
mp 1451 2414 12675
intro 12676
* 17 4983
s 12678
+ 12679 1
s 6
* 12681 137
s 12682
= 12680 12683
imp 12684 89
all 12685
imp 12686 89
* 1 12683
+ 12688 12678
= 374 12689
imp 12690 89
all 12691
imp 12692 89
imp 12693 89
imp 12687 12694
imp 12695 89
subst 1023 5 529 2414 2524
* 9407 137
s 12698
= 9143 12699
imp 12700 89
all 12701
imp 12702 89
* 1 12699
+ 12704 9141
= 374 12705
imp 12706 89
all 12707
imp 12708 89
imp 12709 89
imp 12703 12710
imp 12711 89
* 8667 122
s 12713
= 7 12714
imp 12715 89
all 12716
imp 12717 89
* 1 12714
+ 12719 5
= 137 12720
imp 12721 89
all 12722
imp 12723 89
imp 12724 89
imp 12718 12725
imp 12726 89
= 7435 12714
imp 12728 89
all 12729
imp 12730 89
+ 12719 529
= 137 12732
imp 12733 89
all 12734
imp 12735 89
imp 12736 89
imp 12731 12737
imp 12738 89
+ 8667 1
* 8790 137
s 12741
= 12740 12742
imp 12743 89
all 12744
imp 12745 89
* 1 12742
+ 12747 700
= 374 12748
imp 12749 89
all 12750
imp 12751 89
imp 12752 89
imp 12746 12753
imp 12754 89
= 7 12742
imp 12756 89
all 12757
imp 12758 89
+ 12747 5
= 374 12760
imp 12761 89
all 12762
imp 12763 89
imp 12764 89
imp 12759 12765
imp 12766 89
imp 12767 7462
imp 12755 12768
* 9323 374
s 12770
= 179 12771
imp 12772 89
all 12773
imp 12774 89
* 1 12771
+ 12776 17
= 522 12777
imp 12778 89
all 12779
imp 12780 89
imp 12781 89
imp 12775 12782
imp 12783 89
= 7 12771
imp 12785 89
all 12786
imp 12787 89
+ 12776 5
= 522 12789
imp 12790 89
all 12791
imp 12792 89
imp 12793 89
imp 12788 12794
imp 12795 89
imp 12796 114
imp 12784 12797
all 12798
= 179 12447
imp 12800 89
all 12801
imp 12802 89
+ 12452 17
= 529 12804
imp 12805 89
all 12806
imp 12807 89
imp 12808 89
imp 12803 12809
imp 12810 89
imp 12460 114
imp 12811 12812
all 12813
all 12814
= 700 472
imp 12816 89
all 12817
imp 12818 89
imp 12819 89
imp 470 12820
imp 12821 89
= 700 627
imp 12823 89
all 12824
imp 12825 89
imp 12826 89
imp 626 12827
imp 12828 89
imp 12829 114
imp 12822 12830
all 12831
all 12832
all 12833
spec 640 122 2414
spec 12834 17 12835
spec 12815 529 12836
spec 12799 522 12837
spec 12769 1 12838
* 8667 374
s 12840
= 7435 12841
imp 12842 89
all 12843
imp 12844 89
* 1 12841
+ 12846 529
= 522 12847
imp 12848 89
all 12849
imp 12850 89
imp 12851 89
imp 12845 12852
imp 12853 89
= 12740 8667
imp 12855 89
all 12856
imp 12857 89
+ 8790 1
= 12859 8790
imp 12860 89
all 12861
imp 12862 89
* 8790 522
s 12864
= 7 12865
imp 12866 89
all 12867
imp 12868 89
* 1 12865
+ 12870 5
= 529 12871
imp 12872 89
all 12873
imp 12874 89
imp 12875 89
imp 12869 12876
imp 12877 89
imp 12878 12767
imp 12863 12879
spec 12438 529 2414
spec 12880 522 12881
spec 102 7434 2414
mp 12858 12882 12883
mp 12854 12884 2414
mp 12739 12839 12885
= 179 435
imp 12887 89
all 12888
imp 12889 89
* 1 435
+ 12891 17
= 374 12892
imp 12893 89
all 12894
imp 12895 89
imp 12896 89
imp 12890 12897
imp 12898 89
subst 12899 5 529 2414 2414
mp 12727 12886 12900
subst 12712 522 1 12901 2414
subst 12696 529 5 12697 12902
mp 1451 2414 12903
intro 12904
mp 12380 12677 12905
intro 12906
dne 12907
intro 12908
intro 12909
gen 12910
gen 12911
mp 9235 2414 12912
mp 12170 12913 2414
intro 12914
mp 12173 12378 12915
intro 12916
mp 12176 12337 12917
intro 12918
mp 12335 12336 12919
intro 12920
intro 12921
mp 12199 2414 2414
intro 12923
intro 12924
mp 12201 2414 12925
intro 12926
dne 12927
mp 12199 12922 12928
intro 12929
mp 12170 2414 2414
intro 12931
intro 12932
mp 12201 2414 12933
intro 12934
dne 12935
mp 12170 12930 12936
intro 12937
mp 12202 12938 2414
mp 12301 2414 12939
intro 12940
gen 12941
mp 12204 2414 12942
intro 12943
dne 12944
mp 12274 2414 12945
intro 12946
gen 12947
mp 12207 12247 12948
intro 12949
dne 12950
intro 12951
mp 689 2414 2414
intro 12953
intro 12954
mp 1216 2414 12955
intro 12956
dne 12957
mp 689 12952 12958
intro 12959
mp 1214 2414 2414
intro 12961
intro 12962
mp 1216 2414 12963
intro 12964
dne 12965
mp 1214 12960 12966
intro 12967
mp 1217 2414 2414
intro 12969
intro 12970
mp 1219 2414 12971
intro 12972
dne 12973
mp 1217 12968 12974
intro 12975
mp 1219 2414 11886
intro 12977
dne 12978
mp 1114 12976 12979
intro 12980
mp 1220 12981 2414
mp 12182 2414 12982
intro 12983
gen 12984
mp 1222 2414 12985
intro 12986
dne 12987
mp 12155 2414 12988
intro 12989
gen 12990
mp 1225 2414 12991
intro 12992
dne 12993
intro 12994
gen 12995
gen 12996
gen 12997
mp 1269 12128 12998
intro 12999
* 293 529
s 13001
= 7 13002
imp 13003 89
all 13004
imp 13005 89
* 1 13002
+ 13007 5
= 700 13008
imp 13009 89
all 13010
imp 13011 89
imp 13012 89
imp 13006 13013
imp 13014 89
imp 13015 89
all 13016
imp 1170 89
all 13018
imp 13019 89
= 4983 328
imp 13021 89
all 13022
imp 13023 89
imp 13024 89
imp 317 13025
imp 13026 89
imp 13027 89
all 13028
imp 13029 89
all 13030
spec 345 522 2414
spec 13031 374 13032
spec 13020 5 13033
= 179 13002
imp 13035 89
all 13036
imp 13037 89
+ 13007 17
= 700 13039
imp 13040 89
all 13041
imp 13042 89
imp 13043 89
imp 13038 13044
imp 13045 89
* 571 700
s 13047
= 7 13048
imp 13049 89
all 13050
imp 13051 89
* 1 13048
+ 13053 5
= 1161 13054
imp 13055 89
all 13056
imp 13057 89
imp 13058 89
imp 13052 13059
imp 13060 89
* 571 522
s 13062
= 179 13063
imp 13064 89
all 13065
imp 13066 89
* 1 13063
+ 13068 17
= 529 13069
imp 13070 89
all 13071
imp 13072 89
imp 13073 89
imp 13067 13074
imp 13075 89
= 7 13063
imp 13077 89
all 13078
imp 13079 89
+ 13068 5
= 529 13081
imp 13082 89
all 13083
imp 13084 89
imp 13085 89
imp 13080 13086
imp 13087 89
imp 13088 114
imp 13076 13089
* 573 529
s 13091
= 179 13092
imp 13093 89
all 13094
imp 13095 89
* 1 13092
+ 13097 17
= 700 13098
imp 13099 89
all 13100
imp 13101 89
imp 13102 89
imp 13096 13103
imp 13104 89
= 7 13092
imp 13106 89
all 13107
imp 13108 89
+ 13097 5
= 700 13110
imp 13111 89
all 13112
imp 13113 89
imp 13114 89
imp 13109 13115
imp 13116 89
imp 13117 114
imp 13105 13118
all 13119
* 293 700
s 13121
= 179 13122
imp 13123 89
all 13124
imp 13125 89
* 1 13122
+ 13127 17
= 1161 13128
imp 13129 89
all 13130
imp 13131 89
imp 13132 89
imp 13126 13133
imp 13134 89
= 7 13122
imp 13136 89
all 13137
imp 13138 89
+ 13127 5
= 1161 13140
imp 13141 89
all 13142
imp 13143 89
imp 13144 89
imp 13139 13145
imp 13146 89
imp 13147 114
imp 13135 13148
all 13149
all 13150
= 4983 472
imp 13152 89
all 13153
imp 13154 89
imp 13155 89
imp 470 13156
imp 13157 89
= 4983 627
imp 13159 89
all 13160
imp 13161 89
imp 13162 89
imp 626 13163
imp 13164 89
imp 13165 114
imp 13158 13166
all 13167
all 13168
all 13169
spec 640 374 2414
spec 13170 137 13171
spec 13151 17 13172
spec 13120 1 13173
spec 13090 5 13174
imp 13061 13088
imp 4882 13176
imp 693 12527
all 13178
spec 13179 17 2414
spec 13177 1 13180
mp 4557 13181 2414
mp 13015 13182 2414
mp 11608 13175 13183
mp 11774 13184 2414
subst 13061 1 5 13185 2414
mp 13046 2414 13186
intro 13187
gen 13188
mp 13017 13034 13189
intro 13190
dne 13191
intro 13192
intro 13193
intro 13194
gen 13195
gen 13196
gen 13197
gen 13198
gen 13199
gen 13200
gen 13201
mp 1195 13000 13202
intro 13203
= 51 1107
imp 13205 89
all 13206
imp 13207 89
imp 13208 89
imp 1105 13209
imp 13210 89
= 51 328
imp 13212 89
all 13213
imp 13214 89
imp 13215 89
imp 317 13216
imp 13217 89
s 9025
+ 13219 1
= 13220 1124
imp 13221 89
all 13222
imp 13223 89
+ 1129 9025
= 51 13225
imp 13226 89
all 13227
imp 13228 89
imp 13229 89
imp 13224 13230
imp 13231 89
imp 13218 13232
imp 1118 13233
all 13234
all 13235
imp 13211 89
imp 13236 13237
imp 13238 89
imp 13239 89
imp 13211 13240
imp 13241 89
imp 13242 89
all 13243
imp 13244 89
spec 1151 51 2414
s 855
= 734 13247
imp 13248 89
all 13249
imp 13250 89
* 1 13247
+ 13252 51
= 51 13253
imp 13254 89
all 13255
imp 13256 89
imp 13257 89
imp 13251 13258
imp 13259 89
* 178 51
s 13261
= 7 13262
imp 13263 89
all 13264
imp 13265 89
* 1 13262
+ 13267 5
= 51 13268
imp 13269 89
all 13270
imp 13271 89
imp 13272 89
imp 13266 13273
imp 13274 89
* 5 122
s 13276
+ 13277 1
* 1122 51
s 13279
= 13278 13280
imp 13281 89
all 13282
imp 13283 89
* 1 13280
+ 13285 13276
= 51 13286
imp 13287 89
all 13288
imp 13289 89
imp 13290 89
imp 13284 13291
imp 13292 89
imp 13275 13293
imp 1118 13294
all 13295
all 13296
imp 13260 89
imp 13297 13298
imp 13299 89
imp 13300 89
imp 13260 13301
imp 13302 89
spec 13243 51 2414
+ 727 0
= 13305 13247
spec 13249 0 2414
= 13305 1
= 1 13247
= 13247 1
= 13247 203
refl 13247
law 13312
subst 13311 855 51 3067 13313
subst 13310 727 2953 2999 13314
subst 13309 13247 2953 13315 13313
+ 2953 0
add0 2953
law 13318
= 13305 3106
refl 13305
law 13321
subst 13320 727 2953 2999 13322
subst 13308 13317 2953 13319 13323
subst 13308 2953 13247 13316 13324
mp 13306 13307 13325
intro 13326
mp 13251 2414 13327
* 0 13247
+ 13329 51
= 51 13330
spec 13255 0 2414
= 1 13330
= 13330 1
+ 0 51
spec 3 51 2414
= 13330 2933
= 13329 1
* 0 2953
spec 49 2953 2414
= 13329 48
refl 13329
law 13342
subst 13341 13247 2953 13315 13343
subst 13338 13339 0 13340 13344
refl 13330
law 13346
subst 13337 13329 0 13345 13347
subst 13334 13335 51 13336 13348
subst 13333 13330 51 13349 13347
mp 13331 13332 13350
intro 13351
mp 13257 13328 13352
intro 13353
mp 13260 2414 13354
= 675 0
imp 13356 89
all 13357
imp 13358 89
imp 107 3867
imp 13359 13360
spec 6144 0 6145
spec 13361 5 13362
mp 1118 13363 2414
mp 2739 13364 2746
mp 6223 6224 13365
intro 13366
dne 13367
intro 13368
intro 13369
gen 13370
gen 13371
mp 13297 2414 13372
mp 13260 13373 13354
intro 13374
mp 13300 13355 13375
intro 13376
mp 13303 13304 13377
intro 13378
mp 13245 13246 13379
intro 13380
gen 13381
mp 1154 13204 13382
intro 13383
mp 749 2414 2414
mp 768 2414 2414
mp 822 2414 2414
mp 1066 2414 2414
mp 1087 13388 2414
intro 13389
mp 1090 13387 13390
intro 13391
mp 1093 13386 13392
intro 13393
mp 1096 13385 13394
intro 13395
mp 1099 13384 13396
intro 13397
spec 1077 1 2414
mp 1074 2414 2414
intro 13400
intro 13401
mp 1076 13399 13402
intro 13403
dne 13404
spec 2391 1 2414
mp 738 13406 2414
mp 389 13407 2414
imp 776 772
imp 2210 13409
spec 780 1 2414
spec 779 5 13411
spec 13410 17 13412
mp 278 13413 2414
mp 2210 13414 2414
mp 426 13408 13415
intro 13416
intro 13417
intro 13418
gen 13419
mp 1069 2611 13420
intro 13421
mp 1072 13405 13422
intro 13423
mp 1041 2414 2414
intro 13425
intro 13426
mp 1080 2414 13427
intro 13428
dne 13429
mp 1041 13424 13430
intro 13431
mp 1080 2414 2513
intro 13433
dne 13434
mp 278 13432 13435
intro 13436
mp 1083 2414 2507
intro 13438
dne 13439
mp 1081 13437 13440
intro 13441
mp 1083 2414 2613
intro 13443
dne 13444
mp 738 13442 13445
intro 13446
mp 1084 13447 2414
intro 13448
gen 13449
gen 13450
mp 1087 13398 13451
intro 13452
mp 832 2414 2613
intro 13454
dne 13455
mp 738 2414 13456
spec 847 1 2414
spec 846 5 13458
mp 278 13459 2414
mp 738 13460 2414
mp 389 13461 2414
mp 1029 13462 2414
intro 13463
intro 13464
intro 13465
gen 13466
mp 1069 13457 13467
intro 13468
intro 13469
mp 1073 2414 13470
spec 983 1 2414
mp 738 13472 2414
mp 834 13473 2414
spec 1053 1 2414
mp 738 13475 2414
mp 389 13476 2414
mp 278 13477 2414
intro 13478
mp 974 2414 4422
intro 13480
dne 13481
mp 389 13479 13482
intro 13483
mp 974 2414 2613
intro 13485
dne 13486
mp 738 13484 13487
intro 13488
mp 975 2414 2414
intro 13490
intro 13491
mp 977 2414 13492
intro 13493
dne 13494
mp 975 13489 13495
intro 13496
mp 977 2414 2513
intro 13498
dne 13499
mp 278 13497 13500
intro 13501
mp 978 13502 2414
mp 89 2414 13503
intro 13504
gen 13505
mp 980 13474 13506
intro 13507
dne 13508
intro 13509
dne 13510
intro 13511
mp 1069 2414 2414
intro 13513
intro 13514
mp 1071 2414 13515
intro 13516
dne 13517
mp 1069 13512 13518
intro 13519
mp 1071 2414 2613
intro 13521
dne 13522
mp 738 13520 13523
intro 13524
mp 1072 13525 2414
intro 13526
mp 1074 13471 13527
intro 13528
gen 13529
mp 1078 13453 13530
intro 13531
mp 843 2414 2414
spec 92 5 2414
mp 1051 2414 13534
imp 826 1813
imp 507 13536
all 13537
imp 13538 89
imp 2342 13539
imp 13540 89
spec 846 17 13458
mp 426 13542 2414
mp 738 13543 2414
mp 433 13544 2414
= 675 985
imp 13546 89
all 13547
imp 13548 89
= 572 349
imp 13550 89
all 13551
imp 13552 89
imp 826 2435
imp 378 13554
all 13555
imp 13556 89
imp 2590 13557
imp 13558 89
imp 2475 13559
imp 13553 13560
imp 738 13561
imp 2590 13562
spec 1046 17 2414
spec 13563 5 13564
mp 2342 13565 2414
mp 843 13566 2414
mp 13549 13567 2414
mp 2392 13568 2414
mp 13541 13545 13569
intro 13570
intro 13571
intro 13572
gen 13573
mp 1054 13535 13574
intro 13575
mp 1057 13533 13576
intro 13577
intro 13578
intro 13579
intro 13580
intro 13581
gen 13582
gen 13583
mp 1066 13532 13584
intro 13585
spec 9206 1 9207
mp 1855 13587 9209
mp 738 13588 2414
mp 239 2876 13589
imp 214 2389
imp 738 13591
all 13592
= 572 865
imp 13594 89
all 13595
imp 13596 89
imp 214 2472
imp 738 13598
all 13599
imp 13600 13559
imp 13597 13601
imp 2590 13602
spec 1033 17 2414
spec 13603 1 13604
mp 2342 13605 2414
subst 13553 5 203 2414 2414
mp 998 13606 13607
imp 1785 2472
imp 738 13609
spec 13610 1 2414
mp 738 13611 2414
subst 1813 17 6 2414 7729
spec 185 1 2414
spec 184 5 13614
mp 214 13615 2414
subst 196 6 17 13613 13616
mp 433 13612 13617
intro 13618
intro 13619
gen 13620
mp 13593 13608 13621
mp 13541 2414 13622
intro 13623
gen 13624
mp 206 13590 13625
intro 13626
dne 13627
intro 13628
intro 13629
intro 13630
intro 13631
gen 13632
gen 13633
mp 1047 13586 13634
intro 13635
= 871 137
imp 13637 89
all 13638
imp 13639 89
imp 13597 89
imp 13640 13641
imp 13642 89
imp 13643 118
all 13644
imp 13645 792
imp 738 13646
all 13647
imp 13648 89
imp 843 13649
imp 13650 89
imp 1029 13651
imp 13651 1029
imp 13653 89
imp 13652 13654
spec 1018 5 2414
mp 13653 2414 2414
intro 13657
intro 13658
mp 13655 13656 13659
intro 13660
dne 13661
imp 274 2389
imp 738 13663
spec 13664 1 2414
mp 738 13665 2414
imp 3867 89
imp 13667 274
spec 784 5 2414
spec 13668 1 13669
imp 13643 89
all 13671
spec 912 17 2414
= 572 137
imp 13674 89
all 13675
imp 13676 89
spec 191 122 2414
* 293 293
+ 13679 1
= 13680 137
imp 13681 89
all 13682
imp 13683 89
= 572 13679
imp 13685 89
all 13686
imp 13687 89
* 571 571
= 4888 13689
imp 13690 89
all 13691
imp 13692 89
+ 13689 1
= 13694 5
imp 13695 89
all 13696
imp 13697 89
imp 13698 7521
imp 13693 13699
= 4910 17
imp 13701 89
all 13702
imp 13703 89
= 4910 5
imp 13705 89
all 13706
imp 13707 89
imp 118 13708
imp 13704 13709
all 13710
* 178 178
spec 135 293 2414
spec 13711 13712 13713
spec 13700 122 13714
mp 13688 13715 2414
= 13680 349
imp 13717 89
all 13718
imp 13719 89
= 13694 985
imp 13721 89
all 13722
imp 13723 89
= 986 5
imp 13725 89
all 13726
imp 13727 89
imp 13728 13698
imp 13724 13729
* 573 573
+ 13731 1
= 13732 17
imp 13733 89
all 13734
imp 13735 89
= 13732 5
imp 13737 89
all 13738
imp 13739 89
imp 118 13740
imp 13736 13741
all 13742
* 1 1
spec 135 13712 2414
spec 13743 13744 13745
spec 13730 122 13746
= 13694 69
imp 13748 89
all 13749
imp 13750 89
imp 4399 13751
imp 6141 13752
= 4888 122
imp 13754 89
all 13755
imp 13756 89
+ 11467 1
= 13758 158
imp 13759 89
all 13760
imp 13761 89
imp 118 13762
imp 13757 13763
all 13764
= 4910 122
imp 13766 89
all 13767
imp 13768 89
* 1227 17
+ 13770 1
= 13771 158
imp 13772 89
all 13773
imp 13774 89
imp 118 13775
imp 13769 13776
all 13777
all 13778
spec 167 178 2414
spec 13779 1 13780
spec 13765 178 13781
spec 13753 1 13782
imp 131 4399
imp 917 13784
= 4888 17
imp 13786 89
all 13787
imp 13788 89
imp 118 7521
imp 13789 13790
all 13791
spec 135 178 2414
spec 13792 5 13793
spec 13785 1 13794
mp 4262 13795 2414
= 871 374
imp 13797 89
all 13798
imp 13799 89
= 4888 865
imp 13801 89
all 13802
imp 13803 89
imp 13804 89
imp 13800 13805
imp 13806 89
imp 13807 131
spec 13808 1 2414
mp 13643 13809 2414
mp 118 13796 13810
mp 3867 13783 13811
mp 3867 13812 13811
mp 13720 13747 13813
mp 13640 2414 2414
intro 13815
intro 13816
mp 13642 2414 13817
intro 13818
dne 13819
mp 13640 13814 13820
mp 13684 13716 13821
mp 13677 13678 13822
mp 89 2414 13823
intro 13824
gen 13825
mp 13672 13673 13826
intro 13827
dne 13828
intro 13829
mp 782 13670 13830
mp 214 13666 13831
mp 426 13832 2414
intro 13833
intro 13834
intro 13835
gen 13836
mp 13648 13533 13837
intro 13838
mp 13651 13662 13839
intro 13840
intro 13841
intro 13842
gen 13843
gen 13844
mp 1034 13636 13845
intro 13846
imp 1001 89
all 13848
spec 912 5 2414
imp 3867 834
imp 2342 13851
imp 776 13852
spec 847 5 2414
spec 13853 17 13854
mp 2210 13855 2414
mp 843 13856 2414
imp 196 3867
imp 7347 13858
spec 6144 203 6145
spec 13859 17 13860
imp 131 9597
spec 185 5 2414
spec 13862 1 13863
imp 13643 131
spec 13865 1 2414
mp 1001 13866 2414
mp 118 13864 13867
mp 183 13861 13868
imp 13643 1785
spec 942 17 2414
mp 2342 2414 2414
intro 13872
intro 13873
mp 13540 2414 13874
intro 13875
dne 13876
mp 2342 13871 13877
spec 13870 1 13878
mp 1001 13879 2414
mp 433 13869 13880
mp 1178 13857 13881
mp 13541 13882 2414
mp 89 2414 13883
intro 13884
gen 13885
mp 13849 13850 13886
intro 13887
dne 13888
intro 13889
intro 13890
intro 13891
gen 13892
mp 1010 13457 13893
intro 13894
intro 13895
mp 1014 2414 13896
imp 13807 118
all 13898
imp 13899 2389
imp 738 13900
spec 13901 1 2414
= 51 1
imp 13903 89
imp 13904 738
imp 239 13905
spec 220 51 2414
spec 13906 1 13907
spec 967 1 2414
spec 966 17 13909
= 64 17
spec 424 5 2414
* 5 17
= 13913 1
= 70 3814
spec 66 5 2414
spec 13915 1 13916
subst 10558 59 64 13917 10581
subst 13914 59 17 2414 13918
mp 13911 13912 13919
intro 13920
mp 426 13910 13921
spec 9206 17 9207
mp 1855 13923 9209
mp 2342 13924 2414
mp 503 8209 13925
mp 5100 13926 7730
intro 13927
mp 2625 13922 13928
mp 201 13929 8114
intro 13930
mp 2741 8113 13931
mp 239 13908 13932
imp 3867 1960
spec 199 5 2414
spec 13934 17 13935
mp 1178 13936 2414
subst 827 1 51 2414 3478
subst 1048 51 1 13938 10578
subst 10558 59 5 13939 10581
subst 1959 59 17 2414 13940
mp 7187 13937 13941
intro 13942
refl 51
law 13944
subst 825 51 1 2414 13945
mp 825 13943 13946
intro 13947
mp 13904 13933 13948
mp 738 13902 13949
= 986 137
imp 13951 89
all 13952
imp 13953 89
* 122 122
+ 13955 1
= 13956 374
imp 13957 89
all 13958
imp 13959 89
imp 13960 13808
= 986 522
imp 13962 89
all 13963
imp 13964 89
= 871 522
imp 13966 89
all 13967
imp 13968 89
= 4910 865
imp 13970 89
all 13971
imp 13972 89
imp 13973 89
imp 13969 13974
imp 13975 89
imp 13976 118
imp 13965 13977
all 13978
spec 1005 122 2414
spec 13979 5 13980
spec 13961 1 13981
all 1788
imp 13983 89
= 986 358
imp 13985 89
all 13986
imp 13987 89
= 13956 1943
imp 13989 89
all 13990
imp 13991 89
= 7101 5
imp 13993 89
all 13994
imp 13995 89
= 13956 5
imp 13997 89
all 13998
imp 13999 89
imp 13996 14000
imp 13992 14001
* 137 137
+ 14003 1
= 14004 17
imp 14005 89
all 14006
imp 14007 89
= 14004 5
imp 14009 89
all 14010
imp 14011 89
imp 118 14012
imp 14008 14013
all 14014
spec 135 349 2414
spec 14015 69 14016
spec 14002 122 14017
= 13956 1915
imp 14019 89
all 14020
imp 14021 89
imp 131 14022
imp 8582 14023
= 157 1997
imp 14025 89
all 14026
imp 14027 89
imp 118 14028
imp 8594 14029
all 14030
= 7005 158
imp 14032 89
all 14033
imp 14034 89
imp 118 14035
imp 7331 14036
all 14037
all 14038
spec 167 5 2414
spec 14039 17 14040
spec 14031 5 14041
spec 14024 5 14042
imp 127 89
imp 8584 373
spec 216 17 2414
spec 14045 5 14046
mp 14044 14047 2414
mp 385 14043 14048
mp 9103 14049 9217
mp 13988 14018 14050
= 69 122
imp 7146 13996
spec 120 69 2414
spec 14053 122 14054
mp 14052 14055 2414
mp 13984 14051 14056
mp 13954 13982 14057
mp 13643 14058 2414
intro 14059
gen 14060
mp 13645 13950 14061
mp 426 14062 13921
mp 89 2414 14063
intro 14064
all 13865
spec 13901 5 2414
mp 843 14067 2414
= 13956 137
imp 14069 89
all 14070
imp 14071 89
= 14004 374
imp 14073 89
all 14074
imp 14075 89
imp 13807 645
imp 14076 14077
spec 13979 17 13980
spec 14078 1 14079
= 13956 358
imp 14081 89
all 14082
imp 14083 89
= 14004 1943
imp 14085 89
all 14086
imp 14087 89
imp 13996 14012
imp 14088 14089
* 374 374
+ 14091 1
= 14092 17
imp 14093 89
all 14094
imp 14095 89
= 14092 5
imp 14097 89
all 14098
imp 14099 89
imp 118 14100
imp 14096 14101
all 14102
spec 135 985 2414
spec 14103 69 14104
spec 14090 122 14105
= 14004 1915
imp 14107 89
all 14108
imp 14109 89
imp 645 14110
imp 6351 14111
= 7005 1997
imp 14113 89
all 14114
imp 14115 89
imp 118 14116
imp 6366 14117
all 14118
= 7858 158
imp 14120 89
all 14121
imp 14122 89
imp 118 14123
imp 6379 14124
all 14125
all 14126
spec 167 17 2414
spec 14127 17 14128
spec 14119 17 14129
spec 14112 5 14130
mp 6347 14131 6394
mp 127 14132 2414
mp 14084 14106 14133
mp 13984 14134 14056
mp 14072 14080 14135
mp 13643 14136 2414
intro 14137
gen 14138
mp 14066 14068 14139
mp 2210 14140 2414
mp 89 2414 14141
intro 14142
mp 210 14065 14143
intro 14144
dne 14145
mp 89 2414 14146
intro 14147
gen 14148
mp 277 2414 14149
intro 14150
dne 14151
intro 14152
mp 389 14153 13482
intro 14154
mp 738 14155 13487
intro 14156
mp 975 14157 13495
intro 14158
mp 278 14159 13500
intro 14160
mp 978 14161 2414
mp 89 2414 14162
intro 14163
gen 14164
mp 980 13474 14165
intro 14166
dne 14167
intro 14168
dne 14169
intro 14170
mp 1010 2414 2414
intro 14172
intro 14173
mp 1012 2414 14174
intro 14175
dne 14176
mp 1010 14171 14177
intro 14178
mp 1012 2414 2613
intro 14180
dne 14181
mp 738 14179 14182
intro 14183
mp 1013 14184 2414
intro 14185
mp 1015 13897 14186
intro 14187
gen 14188
mp 1019 13847 14189
intro 14190
spec 784 1 2414
spec 783 5 14192
= 675 122
imp 14194 89
all 14195
imp 14196 89
spec 191 17 2414
+ 865 1
= 14199 122
imp 14200 89
all 14201
imp 14202 89
= 572 13712
imp 14204 89
all 14205
imp 14206 89
+ 13712 1
= 14208 5
imp 14209 89
all 14210
imp 14211 89
imp 14212 4399
imp 14207 14213
* 203 203
spec 13792 14215 13793
spec 14214 17 14216
mp 998 2414 2414
intro 14218
intro 14219
mp 1000 2414 14220
intro 14221
dne 14222
mp 998 14217 14223
= 14199 985
imp 14225 89
all 14226
imp 14227 89
= 14208 13955
imp 14229 89
all 14230
imp 14231 89
imp 14000 14212
imp 14232 14233
= 13680 17
imp 14235 89
all 14236
imp 14237 89
= 13680 5
imp 14239 89
all 14240
imp 14241 89
imp 118 14242
imp 14238 14243
all 14244
spec 135 14215 2414
spec 14245 349 14246
spec 14234 17 14247
= 14208 158
imp 14249 89
all 14250
imp 14251 89
imp 196 14252
imp 1178 14253
* 293 17
+ 14255 1
= 14256 1915
imp 14257 89
all 14258
imp 14259 89
imp 118 14260
imp 4557 14261
all 14262
* 571 17
+ 14264 1
= 14265 158
imp 14266 89
all 14267
imp 14268 89
imp 118 14269
imp 917 14270
all 14271
all 14272
spec 167 203 2414
spec 14273 5 14274
spec 14263 203 14275
spec 14254 5 14276
mp 389 14277 2414
mp 389 14278 2414
mp 14228 14248 14279
mp 990 14280 2414
mp 14203 14224 14281
mp 14197 14198 14282
intro 14283
mp 973 14193 14284
intro 14285
intro 14286
gen 14287
gen 14288
gen 14289
mp 1006 14191 14290
intro 14291
spec 955 1 2414
mp 738 14293 2414
mp 834 14294 2414
imp 433 89
imp 738 14296
imp 14297 89
imp 14298 89
imp 426 14299
imp 14300 89
imp 14301 89
all 14302
imp 14303 89
spec 14302 1 2414
spec 966 5 13909
mp 278 14306 2414
spec 4094 5 4095
spec 9206 5 9207
mp 1855 14309 9209
mp 843 14310 2414
mp 235 14308 14311
subst 1023 5 0 2414 2524
mp 2734 14312 14313
intro 14314
mp 964 14307 14315
mp 201 14316 8114
intro 14317
mp 2741 8113 14318
mp 239 13908 14319
mp 825 2414 13946
intro 14321
mp 13904 14320 14322
mp 738 2414 14323
spec 220 1 2414
spec 219 5 14325
spec 971 1 2414
spec 970 5 14327
mp 278 14328 2414
mp 964 14329 14315
mp 214 14326 14330
mp 944 14331 2414
mp 389 14324 14332
intro 14333
mp 975 2511 14334
intro 14335
mp 978 14305 14336
intro 14337
intro 14338
mp 944 2414 2414
intro 14340
intro 14341
mp 946 2414 14342
intro 14343
dne 14344
mp 944 14339 14345
intro 14346
mp 826 2414 2414
intro 14348
intro 14349
mp 946 2414 14350
intro 14351
dne 14352
mp 826 14347 14353
intro 14354
mp 947 2414 2414
intro 14356
intro 14357
mp 949 2414 14358
intro 14359
dne 14360
mp 947 14355 14361
intro 14362
mp 949 2414 2513
intro 14364
dne 14365
mp 278 14363 14366
intro 14367
mp 950 14368 2414
mp 14304 2414 14369
intro 14370
gen 14371
mp 952 14295 14372
intro 14373
dne 14374
intro 14375
intro 14376
gen 14377
mp 984 14292 14378
intro 14379
= 6927 17
imp 14381 89
all 14382
imp 14383 89
= 123 158
imp 14385 89
all 14386
imp 14387 89
= 138 156
imp 14389 89
all 14390
imp 14391 89
= 157 5
imp 14393 89
all 14394
imp 14395 89
imp 14396 645
imp 14392 14397
imp 118 6355
imp 7762 14399
all 14400
spec 135 17 2414
spec 14401 70 14402
spec 14398 5 14403
= 138 1915
imp 14405 89
all 14406
imp 14407 89
imp 239 14408
spec 269 17 2414
spec 14409 1 14410
mp 239 14411 8117
mp 14388 14404 14412
imp 6658 14396
spec 120 70 2414
spec 14414 5 14415
mp 769 14416 2414
mp 14384 14413 14417
intro 14418
= 158 248
subst 14420 1 0 2414 6676
subst 6658 4842 0 6681 14421
subst 1959 70 0 14422 6677
mp 963 2414 14423
intro 14424
mp 202 14419 14425
mp 127 2414 14426
intro 14427
gen 14428
mp 771 2414 14429
intro 14430
dne 14431
intro 14432
intro 14433
gen 14434
gen 14435
mp 972 14380 14436
intro 14437
spec 961 1 2414
subst 278 5 0 2414 2414
mp 960 14439 14440
mp 201 2414 14441
intro 14442
intro 14443
intro 14444
gen 14445
gen 14446
mp 968 14438 14447
intro 14448
= 1 2106
refl 48
law 14451
subst 14450 48 5 2414 14452
subst 1959 48 0 5561 14453
mp 963 2414 14454
intro 14455
gen 14456
mp 959 2414 14457
intro 14458
dne 14459
intro 14460
gen 14461
mp 962 14449 14462
intro 14463
imp 1023 89
imp 14465 89
imp 826 14466
imp 14467 89
imp 14468 89
imp 426 14469
imp 14470 89
imp 14471 89
all 14472
imp 14473 89
spec 14472 1 2414
mp 944 14348 2414
intro 14476
mp 947 2511 14477
intro 14478
mp 950 14475 14479
intro 14480
mp 14474 2414 14481
intro 14482
dne 14483
intro 14484
intro 14485
gen 14486
mp 830 2611 14487
intro 14488
mp 833 2414 14489
intro 14490
dne 14491
intro 14492
intro 14493
gen 14494
mp 956 14464 14495
intro 14496
imp 1001 433
imp 2342 14498
spec 939 5 2414
spec 14499 1 14500
mp 843 14501 2414
mp 890 14502 2414
intro 14503
gen 14504
intro 14505
gen 14506
mp 943 14497 14507
intro 14508
= 986 17
imp 14510 89
all 14511
imp 14512 89
= 179 985
imp 14514 89
all 14515
imp 14516 89
= 675 13955
imp 14518 89
all 14519
imp 14520 89
imp 14000 3867
imp 14521 14522
spec 6144 349 6145
spec 14523 5 14524
spec 935 5 2414
mp 843 14526 2414
mp 14517 14525 14527
= 986 349
imp 14529 89
all 14530
imp 14531 89
= 13956 985
imp 14533 89
all 14534
imp 14535 89
imp 13728 14000
imp 14536 14537
spec 14015 13744 14016
spec 14538 5 14539
= 13956 69
imp 14541 89
all 14542
imp 14543 89
imp 131 14544
imp 127 14545
spec 14039 1 14040
spec 165 5 14547
spec 14546 1 14548
mp 118 14549 2414
mp 118 14550 2414
mp 14532 14540 14551
mp 883 2414 2414
intro 14553
intro 14554
mp 889 2414 14555
intro 14556
dne 14557
mp 883 14552 14558
mp 14513 14528 14559
mp 6223 6224 14560
intro 14561
mp 210 6261 14562
intro 14563
intro 14564
gen 14565
gen 14566
mp 940 14509 14567
intro 14568
+ 1101 1
= 14570 349
imp 14571 89
all 14572
imp 14573 89
= 7 1101
imp 14575 89
all 14576
imp 14577 89
= 9029 5
imp 14579 89
all 14580
imp 14581 89
imp 14582 196
imp 9037 14583
s 55
spec 6199 14585 6200
spec 14584 13744 14586
= 203 14585
spec 3220 14585 3221
= 1 1101
= 1101 1
= 1101 203
refl 14585
law 14593
subst 14592 55 1 2963 14594
subst 14591 203 2933 3121 14595
subst 14591 2933 226 2939 14596
subst 14590 14585 226 14597 14594
subst 3103 226 14585 14598 3122
mp 14588 14589 14599
mp 14578 14587 14600
= 9029 985
imp 14602 89
all 14603
imp 14604 89
imp 13728 14582
imp 14605 14606
= 9044 17
imp 14608 89
all 14609
imp 14610 89
imp 118 9048
imp 14611 14612
all 14613
spec 135 14585 2414
spec 14614 13744 14615
spec 14607 13744 14616
= 9029 69
imp 14618 89
all 14619
imp 14620 89
imp 118 14621
imp 235 14622
imp 843 14623
spec 9135 1 9136
spec 9134 1 14625
spec 14624 1 14626
mp 738 14627 2414
mp 239 14628 13589
spec 102 1 2414
mp 102 14629 14630
mp 14574 14617 14631
= 13744 13744
= 349 1
imp 14634 13728
spec 120 13744 2414
spec 14635 13744 14636
refl 13744
law 14638
mp 14633 14637 14639
mp 875 14632 14640
mp 14574 14601 14641
intro 14642
gen 14643
mp 936 14569 14644
intro 14645
= 919 14264
imp 14647 89
all 14648
imp 14649 89
* 573 122
= 1477 14651
imp 14652 89
all 14653
imp 14654 89
+ 14651 1
= 14656 5
imp 14657 89
all 14658
imp 14659 89
= 1477 5
imp 14661 89
all 14662
imp 14663 89
imp 14660 14664
imp 14655 14665
= 10685 17
imp 14667 89
all 14668
imp 14669 89
= 10685 5
imp 14671 89
all 14672
imp 14673 89
imp 118 14674
imp 14670 14675
all 14676
s 158
spec 135 14678 2414
spec 14677 2696 14679
spec 14666 70 14680
+ 156 51
+ 14682 1
= 14683 14264
imp 14684 89
all 14685
imp 14686 89
= 919 14682
imp 14688 89
all 14689
imp 14690 89
+ 1475 51
= 1477 14692
imp 14693 89
all 14694
imp 14695 89
+ 14692 1
= 14697 5
imp 14698 89
all 14699
imp 14700 89
imp 14701 14664
imp 14696 14702
+ 158 51
spec 14677 14704 14679
spec 14703 2696 14705
= 14678 14704
= 918 1
imp 14708 14664
spec 120 14678 2414
spec 14709 14704 14710
+ 51 13276
= 1 14682
= 14682 1
+ 13276 51
+ 12221 1
+ 1 12221
= 14716 14717
spec 15 13276 2414
spec 14718 51 14719
= 14682 2933
spec 7647 5 7648
refl 14704
law 14723
subst 14721 158 13276 14722 14724
subst 14714 14715 14712 14720 14725
subst 14713 14704 14712 14726 14724
+ 12221 51
= 1 14728
= 14728 1
+ 13276 0
s 14731
+ 12221 0
s 14733
= 14734 203
add0 13276
law 14736
refl 14732
law 14738
subst 14735 14731 13276 14737 14739
addS 13276 0
law 14741
subst 14730 14732 13277 14740 14742
refl 14715
law 14744
subst 14729 14715 13277 14743 14745
= 918 203
refl 14678
law 14748
subst 14747 158 13276 14722 14749
subst 14708 13277 14715 14746 14750
subst 14708 14715 14712 14720 14751
subst 14708 14712 14704 14727 14752
mp 14707 14711 14753
mp 14691 14706 14754
+ 156 17
+ 14756 1
= 14757 14264
imp 14758 89
all 14759
imp 14760 89
= 14683 14756
imp 14762 89
all 14763
imp 14764 89
+ 1475 122
= 14697 14766
imp 14767 89
all 14768
imp 14769 89
+ 14766 1
= 14771 5
imp 14772 89
all 14773
imp 14774 89
imp 14775 14701
imp 14770 14776
+ 10683 51
+ 14778 1
= 14779 17
imp 14780 89
all 14781
imp 14782 89
= 14779 5
imp 14784 89
all 14785
imp 14786 89
imp 118 14787
imp 14783 14788
all 14789
+ 158 5
spec 135 14704 2414
spec 14790 14791 14792
spec 14777 2696 14793
= 157 156
imp 14795 89
all 14796
imp 14797 89
+ 1475 1
= 14799 1475
imp 14800 89
all 14801
imp 14802 89
+ 1475 5
= 14697 14804
imp 14805 89
all 14806
imp 14807 89
imp 239 14808
imp 14803 14809
+ 10683 1
= 14811 10683
imp 14812 89
all 14813
imp 14814 89
+ 10683 17
+ 14816 1
+ 10683 5
= 14817 14818
imp 14819 89
all 14820
imp 14821 89
imp 118 14822
imp 14815 14823
all 14824
* 529 374
+ 14826 1
= 14827 122
imp 14828 89
all 14829
imp 14830 89
+ 14826 17
+ 14832 1
= 14833 145
imp 14834 89
all 14835
imp 14836 89
imp 118 14837
imp 14831 14838
all 14839
all 14840
spec 154 158 2414
spec 14841 158 14842
spec 14825 51 14843
spec 14810 5 14844
spec 102 158 2414
mp 14798 14845 14846
mp 235 14847 2414
mp 14765 14794 14848
= 14791 2696
= 14756 1
imp 14851 14775
spec 120 14791 2414
spec 14852 2696 14853
+ 5 13276
= 1 14264
= 14264 1
* 2892 5
* 2908 17
= 14859 1
+ 1100 158
+ 3677 156
= 14862 1
+ 5 158
+ 17 156
= 14865 25
refl 14864
law 14867
subst 14866 158 13276 14722 14868
+ 1 156
= 14862 14870
refl 14861
law 14872
subst 14871 1100 5 3683 14873
subst 14863 14864 14855 14869 14874
* 2908 1
+ 55 1917
= 14876 14877
spec 2978 122 2979
spec 14878 5 14879
subst 14860 14861 14855 14875 14880
= 14264 3814
refl 2696
law 14883
subst 14882 293 2892 3159 14884
subst 14857 14858 14855 14881 14885
subst 14856 2696 14855 14886 14884
+ 13276 5
spec 14718 5 14719
= 14756 42
refl 14791
law 14891
subst 14890 158 13276 14722 14892
subst 14851 14888 14855 14889 14893
subst 14851 14855 2696 14887 14894
mp 14850 14854 14895
mp 14761 14849 14896
mp 14687 14755 14897
mp 14650 14681 14898
= 14656 1915
imp 14900 89
all 14901
imp 14902 89
imp 131 14903
imp 8743 14904
= 13771 1997
imp 14906 89
all 14907
imp 14908 89
imp 118 14909
imp 8774 14910
all 14911
* 7434 17
+ 14913 1
= 14914 158
imp 14915 89
all 14916
imp 14917 89
imp 118 14918
imp 8782 14919
all 14920
all 14921
spec 167 293 2414
spec 14922 17 14923
spec 14912 5 14924
spec 14905 1 14925
mp 917 14926 2414
mp 118 14927 2414
mp 14269 14899 14928
intro 14929
intro 14930
intro 14931
gen 14932
gen 14933
gen 14934
gen 14935
mp 930 14646 14936
intro 14937
= 871 178
imp 14939 89
all 14940
imp 14941 89
= 8840 865
imp 14943 89
all 14944
imp 14945 89
imp 14946 89
imp 14942 14947
imp 14948 89
imp 14949 89
all 14950
imp 14951 89
imp 912 14952
all 14953
= 871 0
imp 14955 89
all 14956
imp 14957 89
= 226 865
imp 14959 89
all 14960
imp 14961 89
imp 14962 89
imp 14958 14963
imp 14964 89
imp 14965 89
all 14966
imp 14967 89
ind 912
spec 14966 0 2414
mp 862 14970 2414
intro 14971
mp 14968 14969 14972
= 871 571
imp 14974 89
all 14975
imp 14976 89
= 1607 865
imp 14978 89
all 14979
imp 14980 89
imp 14981 89
imp 14977 14982
imp 14983 89
imp 14984 89
all 14985
imp 14986 89
imp 1001 14987
spec 908 5 2414
spec 14988 1 14989
mp 890 14990 2414
mp 906 2414 14991
intro 14992
gen 14993
mp 911 2414 14994
intro 14995
dne 14996
intro 14997
gen 14998
mp 14954 14973 14999
mp 913 14938 15000
intro 15001
= 14199 178
imp 15003 89
all 15004
imp 15005 89
* 12681 12681
= 8840 15007
imp 15008 89
all 15009
imp 15010 89
imp 15011 89
imp 15006 15012
imp 15013 89
spec 904 203 2414
* 1122 1122
= 7 15016
imp 15017 89
all 15018
imp 15019 89
imp 15020 89
imp 14212 15021
imp 15022 89
= 8 13712
imp 15024 89
all 15025
imp 15026 89
= 865 1
imp 15027 15028
imp 14212 15029
spec 224 14215 2414
spec 15030 6 15031
imp 8879 89
= 8 293
imp 15034 89
all 15035
imp 15036 89
imp 15033 15037
spec 784 6 2414
spec 15038 14215 15039
mp 14947 15040 2414
mp 15006 15032 15041
mp 887 2414 2414
intro 15043
intro 15044
mp 889 2414 15045
intro 15046
dne 15047
mp 887 15042 15048
spec 878 203 2414
subst 15023 14215 6 15049 15050
mp 15014 15015 15051
intro 15052
mp 906 2414 15053
intro 15054
spec 904 1 2414
imp 131 13728
imp 990 15057
= 13956 17
imp 15059 89
all 15060
imp 15061 89
imp 118 14000
imp 15062 15063
all 15064
spec 135 13744 2414
spec 15065 5 15066
spec 15058 6 15067
mp 883 15068 14558
mp 6278 15069 6295
mp 14942 2414 15070
mp 14946 15071 2414
intro 15072
mp 14949 15056 15073
intro 15074
mp 906 2414 15075
intro 15076
mp 14947 15055 15077
intro 15078
dne 15079
intro 15080
gen 15081
gen 15082
mp 909 15002 15083
intro 15084
spec 102 13744 2414
mp 875 2414 15086
spec 869 1 2414
mp 869 15087 15088
intro 15089
gen 15090
mp 879 15085 15091
intro 15092
s 13744
+ 15094 1872
= 15095 14215
spec 867 1872 2414
+ 863 2923
= 15098 1
+ 1 13744
+ 1 15100
+ 51 15101
= 1 865
* 226 226
* 2974 2974
= 15105 1
+ 226 15100
spec 3021 1 3022
spec 3020 15100 15108
* 1 226
+ 3077 15110
* 5 2974
+ 3667 15112
= 15113 1
+ 226 15110
+ 2974 15112
= 15116 3019
= 15112 1
+ 52 13744
+ 2521 349
+ 1 349
= 15120 15121
refl 15119
law 15123
subst 15122 52 1 2534 15124
spec 3052 1 3054
subst 15118 15119 15100 15125 15126
refl 15115
law 15128
subst 15117 15110 15100 15127 15129
+ 1 15112
= 15113 15131
= 3667 1
= 3676 1
+ 51 55
= 3680 226
refl 15135
law 15137
subst 15136 55 1 2963 15138
= 3676 2967
refl 3078
law 15141
subst 15140 855 51 3067 15142
subst 15134 15135 226 15139 15143
spec 3079 1 3085
subst 15133 3078 226 15144 15145
refl 15111
law 15147
subst 15132 3077 226 15146 15148
subst 15114 15115 15107 15130 15149
spec 2977 226 3092
subst 15106 15111 15107 15150 15151
subst 15106 15107 15102 15109 15152
* 226 203
* 2974 6
= 15155 2975
refl 15154
law 15157
subst 15156 203 226 3122 15158
* 1 6
= 865 15160
refl 14215
law 15162
subst 15161 203 226 3122 15163
subst 15028 15154 15104 15159 15164
subst 15028 15104 15102 15153 15165
subst 15103 14215 15102 15166 15163
+ 51 13744
+ 15168 1872
+ 51 349
+ 15170 2923
= 15171 1
+ 13744 1872
+ 51 15173
+ 349 2923
+ 51 15175
= 15176 226
= 15175 1
+ 13744 1
+ 1 15179
+ 349 5
+ 5 15181
= 15182 8
= 871 15121
spec 15 13744 2414
spec 15184 1 15185
refl 15180
law 15187
subst 15183 15179 15100 15186 15188
+ 349 8
+ 5 871
= 15190 15191
+ 985 8
+ 5 986
= 15193 15194
all 15195
spec 34 13744 2414
spec 15196 1 15197
spec 15192 1 15198
subst 15178 15180 15101 15189 15199
refl 15174
law 15201
subst 15177 15173 15101 15200 15202
+ 15170 1
+ 51 871
= 15204 15205
spec 3021 13744 3022
spec 15206 1872 15207
subst 15172 15174 15102 15203 15208
+ 1 2923
= 15098 15210
= 863 1
+ 13744 51
spec 15184 51 15185
+ 349 51
= 1 15215
= 15215 1
+ 13744 0
s 15218
+ 349 0
s 15220
= 15221 203
add0 13744
law 15223
refl 15219
law 15225
subst 15222 15218 13744 15224 15226
addS 13744 0
law 15228
subst 15217 15219 15094 15227 15229
refl 15213
law 15231
subst 15216 15213 15094 15230 15232
subst 15212 15213 15168 15214 15233
refl 15095
law 15235
subst 15211 15094 15168 15234 15236
subst 15099 15169 15102 15209 15237
subst 15099 15102 14215 15167 15238
mp 15096 15097 15239
intro 15240
gen 15241
mp 870 15093 15242
intro 15243
+ 849 0
= 15245 0
spec 852 0 2414
= 15245 1
= 15245 3106
mul0 0
law 15250
refl 15245
law 15252
subst 15249 849 0 15251 15253
subst 15248 3264 0 3269 15254
mp 15246 15247 15255
intro 15256
mp 854 2414 15257
= 2986 855
spec 857 0 2414
= 2986 1
= 1 855
refl 855
law 15263
subst 15262 855 51 3067 15264
subst 15261 51 855 15265 2990
mp 15259 15260 15266
intro 15267
mp 859 15258 15268
intro 15269
mp 862 15244 15270
intro 15271
imp 1960 834
imp 2388 15273
imp 776 15274
spec 838 5 2414
spec 15275 1 15276
mp 772 15277 2414
= 51 5
imp 738 13904
spec 199 51 2414
spec 15280 5 15281
mp 843 15282 2414
mp 15279 15283 2525
intro 15284
mp 824 15278 15285
spec 13934 1 13935
mp 196 15287 2414
mp 197 15286 15288
intro 15289
intro 15290
intro 15291
gen 15292
gen 15293
mp 848 15272 15294
intro 15295
mp 830 2414 2414
intro 15297
intro 15298
mp 832 2414 15299
intro 15300
dne 15301
spec 829 5 15302
mp 772 15303 2414
mp 824 15304 2414
mp 114 2414 15305
intro 15306
intro 15307
intro 15308
intro 15309
gen 15310
gen 15311
mp 839 15296 15312
intro 15313
imp 791 89
= 1 797
imp 15316 89
imp 772 732
imp 807 15318
all 15319
spec 780 727 2414
spec 15320 1 15321
spec 15319 17 15322
= 3625 1
spec 730 6 2414
= 3555 5
imp 15326 89
all 15327
imp 15328 89
= 8 809
imp 15330 89
all 15331
imp 15332 89
spec 223 3599 3211
spec 261 3599 3217
mp 814 15335 2414
mp 15333 15334 15336
imp 2921 89
= 3561 5
imp 15339 89
all 15340
imp 15341 89
imp 3351 89
imp 15343 3581
imp 3577 15344
spec 220 797 2414
spec 15345 1 15346
spec 783 797 14192
mp 15315 15348 2414
mp 15342 15347 15349
subst 3350 797 1 2414 3481
mp 15316 2414 15351
intro 15352
mp 15338 15350 15353
mp 15329 15337 15354
subst 827 1 3599 15355 3478
= 1 809
subst 15357 3599 3634 3826 3823
subst 3636 3634 3599 15358 3741
subst 3636 3599 1 15356 15359
mp 15324 15325 15360
intro 15361
mp 732 15323 15362
mp 426 15363 2414
mp 4048 2414 15364
intro 15365
mp 792 2414 15366
intro 15367
subst 827 1 797 2414 3478
subst 2389 797 1 15369 2414
mp 792 2414 15370
intro 15371
mp 15317 15368 15372
intro 15373
dne 15374
mp 792 2414 15375
intro 15376
= 7 3566
imp 15378 89
all 15379
imp 15380 89
imp 15381 2389
imp 738 15382
spec 15383 1 2414
mp 738 15384 2414
mp 791 15385 2414
mp 792 2414 15386
intro 15387
mp 15315 15377 15388
intro 15389
dne 15390
intro 15391
intro 15392
gen 15393
intro 15394
intro 15395
intro 15396
gen 15397
gen 15398
mp 822 15314 15399
intro 15400
mp 196 2414 3897
intro 15402
dne 15403
intro 15404
gen 15405
gen 15406
mp 785 15401 15407
intro 15408
= 10777 17
spec 7720 59 2414
* 374 69
= 15412 1
* 4893 5
= 15414 1
= 15414 64
refl 10776
law 15417
subst 15416 1915 122 2414 15418
subst 15415 248 17 2414 15419
= 1 15414
* 4893 1
* 374 70
= 15422 15423
* 2151 1
* 522 59
= 15425 15426
all 15427
spec 86 137 2414
spec 15428 5 15429
spec 15424 1 15430
subst 15421 10776 10777 15431 15418
subst 15413 10776 17 15420 15432
mp 15410 15411 15433
intro 15434
mp 7722 2414 15435
intro 15436
gen 15437
mp 251 2414 15438
intro 15439
dne 15440
mp 7684 2414 15441
intro 15442
gen 15443
mp 251 2414 15444
intro 15445
dne 15446
intro 15447
intro 15448
gen 15449
gen 15450
gen 15451
mp 781 15409 15452
intro 15453
mp 753 2414 3893
mp 732 2414 2414
spec 191 1 2414
= 179 727
imp 15458 89
all 15459
imp 15460 89
imp 738 196
imp 15461 15462
spec 6199 727 6200
spec 15463 1 15464
mp 757 15465 2414
mp 738 15466 2414
mp 190 15457 15467
intro 15468
dne 15469
intro 15470
intro 15471
gen 15472
mp 760 15456 15473
intro 15474
mp 763 15455 15475
intro 15476
intro 15477
gen 15478
mp 768 15454 15479
intro 15480
= 8 727
imp 15482 89
all 15483
imp 15484 89
spec 223 727 3211
spec 261 727 3217
mp 743 15487 2414
mp 15485 15486 15488
mp 738 15489 2414
subst 827 1 727 15490 3478
subst 792 727 1 15491 2414
intro 15492
intro 15493
gen 15494
intro 15495
gen 15496
mp 749 15481 15497
intro 15498
imp 373 278
imp 239 15500
all 15501
= 6368 5
imp 15503 89
all 15504
imp 15505 89
imp 15506 89
imp 15502 15507
imp 15508 89
imp 15509 89
imp 239 15510
imp 15511 89
imp 15512 89
all 15513
+ 522 122
+ 15515 1
= 15516 5
imp 15517 89
all 15518
imp 15519 89
imp 15520 89
imp 281 15521
imp 15522 89
imp 15523 89
imp 239 15524
imp 15525 89
imp 15526 89
all 15527
imp 15528 89
spec 291 123 2414
spec 15529 5 15530
imp 1170 335
imp 1348 15532
all 15533
all 15534
imp 15535 89
imp 1418 15536
imp 15537 89
imp 15538 89
all 15539
imp 15540 89
imp 15541 89
all 15542
imp 15543 89
imp 709 660
imp 693 15545
all 15546
all 15547
imp 15548 89
all 15549
= 8 374
imp 15551 89
all 15552
imp 15553 89
imp 15554 278
imp 239 15555
all 15556
imp 1170 660
imp 1348 15558
all 15559
all 15560
imp 15561 89
all 15562
imp 15563 89
imp 7335 15564
imp 15557 15565
imp 239 15566
= 5972 5
imp 15568 89
all 15569
imp 15570 89
imp 12526 660
imp 521 15572
all 15573
all 15574
imp 15575 89
all 15576
imp 15577 89
imp 15571 15578
imp 281 15579
imp 239 15580
all 15581
= 7390 531
imp 15583 89
all 15584
imp 15585 89
imp 15586 89
imp 528 15587
imp 15588 89
imp 15589 660
imp 521 15590
all 15591
all 15592
imp 15593 89
all 15594
imp 15595 89
imp 11653 15596
imp 281 15597
imp 239 15598
all 15599
all 15600
spec 673 137 2414
spec 15601 122 15602
spec 15582 17 15603
spec 15567 1 15604
mp 239 15605 2414
mp 15502 15606 2414
= 5714 6367
imp 15608 89
all 15609
imp 15610 89
= 5725 15515
imp 15612 89
all 15613
imp 15614 89
imp 15520 7335
imp 15615 15616
= 5972 17
imp 15618 89
all 15619
imp 15620 89
imp 118 15571
imp 15621 15622
all 15623
spec 135 137 2414
spec 15624 6356 15625
spec 15617 1 15626
= 6356 6356
spec 15609 5 2414
refl 6356
law 15630
mp 15628 15629 15631
intro 15632
mp 15611 15627 15633
mp 15506 15634 2414
mp 6355 15607 15635
= 4888 1522
imp 15637 89
all 15638
imp 15639 89
+ 1527 374
= 17 15641
imp 15642 89
all 15643
imp 15644 89
imp 15645 89
imp 15640 15646
imp 15647 89
imp 12526 335
imp 1517 15649
all 15650
all 15651
imp 15652 89
imp 15648 15653
imp 15654 89
imp 15655 89
all 15656
imp 15657 89
imp 15658 89
all 15659
imp 15660 89
s 14651
= 572 15662
imp 15663 89
all 15664
imp 15665 89
* 1 15662
+ 15667 137
= 5 15668
imp 15669 89
all 15670
imp 15671 89
imp 15672 89
imp 15666 15673
imp 15674 89
= 137 12188
imp 15676 89
all 15677
imp 15678 89
imp 15679 89
imp 12186 15680
imp 15681 89
= 122 12188
imp 15683 89
all 15684
imp 15685 89
imp 15686 89
imp 12186 15687
imp 15688 89
imp 15682 15689
imp 1348 15690
all 15691
all 15692
imp 15693 89
imp 15675 15694
imp 15695 89
imp 15696 89
all 15697
imp 15554 426
imp 239 15699
all 15700
imp 7339 507
imp 239 15702
all 15703
* 1227 137
s 15705
= 179 15706
imp 15707 89
all 15708
imp 15709 89
* 1 15706
+ 15711 17
= 5 15712
imp 15713 89
all 15714
imp 15715 89
imp 15716 89
imp 15710 15717
imp 15718 89
= 374 531
imp 15720 89
all 15721
imp 15722 89
imp 15723 89
imp 528 15724
imp 15725 89
imp 15726 545
imp 1517 15727
all 15728
all 15729
imp 15730 89
imp 15719 15731
imp 15732 89
imp 15733 89
all 15734
imp 15735 89
imp 274 15736
imp 15704 15737
imp 503 15738
imp 274 378
imp 239 15740
all 15741
= 5 11767
imp 15743 89
all 15744
imp 15745 89
imp 15746 89
imp 11766 15747
imp 15748 89
= 522 702
imp 15750 89
all 15751
imp 15752 89
imp 15753 89
imp 699 15754
imp 15755 89
= 122 702
imp 15757 89
all 15758
imp 15759 89
imp 15760 89
imp 699 15761
imp 15762 89
imp 15756 15763
imp 521 15764
all 15765
all 15766
imp 15767 89
imp 15749 15768
imp 15769 89
imp 15770 89
all 15771
imp 15772 89
imp 373 15773
imp 15742 15774
imp 369 15775
all 15776
spec 561 1 2414
spec 560 5 15778
spec 15777 122 15779
spec 15739 17 15780
mp 235 15781 2414
mp 15701 15782 2414
= 15516 17
imp 15784 89
all 15785
imp 15786 89
= 123 15515
imp 15788 89
all 15789
imp 15790 89
+ 529 137
= 138 15792
imp 15793 89
all 15794
imp 15795 89
+ 15792 1
= 15797 5
imp 15798 89
all 15799
imp 15800 89
imp 15801 645
imp 15796 15802
spec 14401 6367 14402
spec 15803 5 15804
= 6246 6367
spec 15789 374 2414
spec 5771 374 5772
mp 15806 15807 15808
intro 15809
mp 15791 15805 15810
mp 15787 15811 2414
mp 127 15783 15812
= 4910 8603
imp 15814 89
all 15815
imp 15816 89
+ 8608 522
= 17 15818
imp 15819 89
all 15820
imp 15821 89
imp 15822 89
imp 15817 15823
imp 15824 89
imp 12549 335
imp 8598 15826
all 15827
all 15828
imp 15829 89
imp 15825 15830
imp 15831 89
imp 15832 89
all 15833
imp 15834 89
imp 15835 89
all 15836
imp 15837 89
spec 15836 1 2414
imp 1170 15689
imp 1348 15840
all 15841
all 15842
imp 15843 89
imp 15675 15844
imp 15845 89
spec 15656 17 2414
mp 15675 2414 2414
= 374 12453
imp 15849 89
all 15850
imp 15851 89
imp 15852 89
imp 12451 15853
imp 15854 89
= 137 12453
imp 15856 89
all 15857
imp 15858 89
imp 15859 89
imp 12451 15860
imp 15861 89
imp 15855 15862
imp 4936 15863
= 374 702
imp 15865 89
all 15866
imp 15867 89
imp 15868 89
imp 699 15869
imp 15870 89
imp 15756 15871
imp 8598 15872
all 15873
spec 15874 5 2414
spec 15864 1 15875
mp 1348 15876 2414
* 293 1161
s 15878
= 7 15879
imp 15880 89
all 15881
imp 15882 89
* 1 15879
+ 15884 5
= 4983 15885
imp 15886 89
all 15887
imp 15888 89
imp 15889 89
imp 15883 15890
imp 15891 89
imp 15892 15855
imp 4936 15893
imp 12549 15756
imp 8598 15895
all 15896
spec 15897 5 2414
spec 15894 1 15898
mp 1348 15899 2414
mp 1170 15900 2414
mp 15682 15877 15901
intro 15902
intro 15903
gen 15904
gen 15905
mp 15843 15848 15906
intro 15907
mp 15846 15847 15908
intro 15909
mp 15658 15839 15910
intro 15911
intro 15912
mp 15693 2414 2414
intro 15914
intro 15915
mp 15695 2414 15916
intro 15917
dne 15918
mp 15693 15913 15919
intro 15920
intro 15848
intro 15922
mp 15695 2414 15923
intro 15924
dne 15925
mp 15675 15921 15926
intro 15927
mp 15696 15928 2414
mp 15838 2414 15929
intro 15930
gen 15931
mp 15698 15813 15932
intro 15933
dne 15934
mp 15661 2414 15935
intro 15936
gen 15937
mp 15550 15636 15938
intro 15939
dne 15940
intro 15941
mp 15506 2414 2414
intro 15943
intro 15944
mp 15508 2414 15945
intro 15946
dne 15947
mp 15506 15942 15948
intro 15949
mp 15502 2414 2414
intro 15951
intro 15952
mp 15508 2414 15953
intro 15954
dne 15955
mp 15502 15950 15956
intro 15957
mp 15509 2414 2414
intro 15959
intro 15960
mp 15511 2414 15961
intro 15962
dne 15963
mp 15509 15958 15964
intro 15965
mp 239 2414 2414
intro 15967
intro 15968
mp 15511 2414 15969
intro 15970
dne 15971
mp 239 15966 15972
intro 15973
mp 15512 15974 2414
mp 15544 2414 15975
intro 15976
gen 15977
mp 15514 15531 15978
intro 15979
dne 15980
gen 15981
gen 15982
gen 15983
gen 15984
mp 726 15499 15985
intro 15986
imp 709 15689
imp 4266 15988
all 15989
all 15990
imp 15991 89
all 15992
imp 15993 89
imp 274 15994
all 15995
spec 15995 5 2414
mp 9103 15997 9217
intro 15998
= 179 571
imp 16000 89
all 16001
imp 16002 89
imp 16003 15988
all 16004
all 16005
imp 16006 89
all 16007
imp 16008 89
imp 433 16009
imp 15995 16010
all 16011
imp 1118 661
all 16013
all 16014
imp 16015 89
all 16016
imp 16017 89
imp 2739 16018
ind 15995
= 0 328
imp 16021 89
all 16022
imp 16023 89
imp 16024 89
imp 317 16025
imp 16026 89
imp 12195 16027
imp 1118 16028
all 16029
all 16030
spec 16016 0 2414
mp 16031 16032 13372
intro 16033
intro 16034
mp 16019 16020 16035
mp 274 2414 2414
imp 1170 545
imp 2776 16038
all 16039
all 16040
imp 16041 89
all 16042
imp 16043 89
imp 12460 89
all 16045
imp 709 89
all 16047
imp 16048 89
= 1161 328
imp 16050 89
all 16051
imp 16052 89
imp 16053 89
imp 317 16054
imp 16055 89
imp 16056 89
all 16057
imp 16058 89
all 16059
spec 345 374 2414
spec 16060 137 16061
spec 16049 5 16062
imp 12526 15763
imp 1231 16064
all 16065
all 16066
imp 16067 89
all 16068
imp 16069 89
* 571 374
s 16071
= 179 16072
imp 16073 89
all 16074
imp 16075 89
* 1 16072
+ 16077 17
= 5 16078
imp 16079 89
all 16080
imp 16081 89
imp 16082 89
imp 16076 16083
imp 16084 89
imp 15871 15763
imp 693 16086
all 16087
all 16088
imp 16089 89
imp 16085 16090
imp 16091 89
imp 16092 89
all 16093
= 59 522
imp 16095 89
all 16096
imp 16097 89
imp 15554 16098
imp 239 16099
all 16100
* 573 522
s 16102
= 179 16103
imp 16104 89
all 16105
imp 16106 89
* 1 16103
+ 16108 17
= 5 16109
imp 16110 89
all 16111
imp 16112 89
imp 16113 89
imp 16107 16114
imp 16115 89
= 522 1163
imp 16117 89
all 16118
imp 16119 89
imp 16120 89
imp 1160 16121
imp 16122 89
= 122 1163
imp 16124 89
all 16125
imp 16126 89
imp 16127 89
imp 1160 16128
imp 16129 89
imp 16123 16130
imp 1348 16131
all 16132
all 16133
imp 16134 89
imp 16116 16135
imp 16136 89
imp 16137 89
all 16138
imp 16139 89
imp 15554 16140
imp 16101 16141
imp 1578 16142
= 59 529
imp 16144 89
all 16145
imp 16146 89
imp 274 16147
imp 239 16148
all 16149
= 5 13039
imp 16151 89
all 16152
imp 16153 89
imp 16154 89
imp 13038 16155
imp 16156 89
= 529 12519
imp 16158 89
all 16159
imp 16160 89
imp 16161 89
imp 12517 16162
imp 16163 89
= 122 12519
imp 16165 89
all 16166
imp 16167 89
imp 16168 89
imp 12517 16169
imp 16170 89
imp 16164 16171
imp 521 16172
all 16173
all 16174
imp 16175 89
imp 16157 16176
imp 16177 89
imp 16178 89
all 16179
imp 16180 89
imp 7339 16181
imp 16150 16182
imp 4634 16183
all 16184
= 700 531
imp 16186 89
all 16187
imp 16188 89
imp 16189 89
imp 528 16190
imp 16191 89
imp 16192 545
imp 521 16193
all 16194
all 16195
imp 16196 89
imp 517 16197
imp 16198 89
imp 16199 89
all 16200
imp 16201 89
imp 274 16202
imp 510 16203
imp 503 16204
all 16205
all 16206
spec 561 5 2414
spec 16207 122 16208
spec 16185 17 16209
spec 16143 1 16210
mp 369 16211 2414
= 8 529
imp 16213 89
all 16214
imp 16215 89
imp 16216 16098
imp 239 16217
spec 16218 1 2414
mp 239 16219 2414
= 138 522
imp 16221 89
all 16222
imp 16223 89
= 25 374
imp 16225 89
all 16226
imp 16227 89
imp 6355 118
imp 16228 16229
spec 135 1 2414
spec 134 122 16231
spec 16230 374 16232
mp 373 16233 2414
mp 16224 16234 2414
mp 7339 16220 16235
intro 16236
intro 16237
gen 16238
mp 381 16212 16239
= 5972 137
imp 16241 89
all 16242
imp 16243 89
imp 11653 118
imp 12666 16245
spec 134 522 16231
spec 16246 122 16247
* 571 529
s 16249
= 7 16250
imp 16251 89
all 16252
imp 16253 89
* 1 16250
+ 16255 5
= 700 16256
imp 16257 89
all 16258
imp 16259 89
imp 16260 89
imp 16254 16261
imp 16262 89
= 8 700
imp 16264 89
all 16265
imp 16266 89
imp 16263 16267
= 8 1161
imp 16269 89
all 16270
imp 16271 89
imp 1170 16272
all 16273
= 8 4983
imp 16275 89
all 16276
imp 16277 89
imp 13027 16278
all 16279
all 16280
spec 566 522 2414
spec 16281 374 16282
spec 16274 17 16283
spec 16268 1 16284
mp 12460 16285 2414
mp 16216 16248 16286
mp 16244 16287 2414
mp 373 16240 16288
imp 12549 16130
imp 9790 16290
all 16291
all 16292
imp 16293 89
all 16294
imp 16295 89
spec 16294 1 2414
imp 4586 89
= 675 529
imp 16299 89
all 16300
imp 16301 89
= 522 13140
imp 16303 89
all 16304
imp 16305 89
imp 16306 89
imp 13139 16307
imp 16308 89
= 137 13140
imp 16310 89
all 16311
imp 16312 89
imp 16313 89
imp 13139 16314
imp 16315 89
imp 16309 16316
imp 16302 16317
= 374 12519
imp 16319 89
all 16320
imp 16321 89
imp 16322 89
imp 12517 16323
imp 16324 89
imp 16164 16325
imp 1517 16326
all 16327
spec 16328 5 2414
spec 16318 1 16329
mp 693 16330 2414
* 293 4983
s 16332
= 7 16333
imp 16334 89
all 16335
imp 16336 89
* 1 16333
+ 16338 5
= 7390 16339
imp 16340 89
all 16341
imp 16342 89
imp 16343 89
imp 16337 16344
imp 16345 89
imp 16346 16309
imp 16302 16347
imp 12573 16164
imp 1517 16349
all 16350
spec 16351 5 2414
spec 16348 1 16352
mp 693 16353 2414
mp 12526 16354 2414
mp 15871 16331 16355
intro 16356
= 25 522
imp 16358 89
all 16359
imp 16360 89
spec 12668 374 12669
spec 9598 374 9599
mp 1231 16363 2414
mp 16361 16362 16364
mp 16298 16365 2414
mp 693 16357 16366
mp 15763 2414 16367
intro 16368
* 6 700
s 16370
= 179 16371
imp 16372 89
all 16373
imp 16374 89
* 1 16371
+ 16376 17
= 137 16377
imp 16378 89
all 16379
imp 16380 89
imp 16381 89
imp 16375 16382
imp 16383 89
subst 1023 5 374 2414 2524
* 1227 1161
s 16386
= 7 16387
imp 16388 89
all 16389
imp 16390 89
* 1 16387
+ 16392 5
= 4983 16393
imp 16394 89
all 16395
imp 16396 89
imp 16397 89
imp 16391 16398
imp 16399 89
* 7434 700
s 16401
= 7 16402
imp 16403 89
all 16404
imp 16405 89
* 1 16402
+ 16407 5
= 137 16408
imp 16409 89
all 16410
imp 16411 89
imp 16412 89
imp 16406 16413
imp 16414 89
= 572 16387
imp 16416 89
all 16417
imp 16418 89
+ 16392 137
= 4983 16420
imp 16421 89
all 16422
imp 16423 89
imp 16424 89
imp 16419 16425
imp 16426 89
* 7434 4983
s 16428
= 4888 16429
imp 16430 89
all 16431
imp 16432 89
* 1 16429
+ 16434 374
= 7390 16435
imp 16436 89
all 16437
imp 16438 89
imp 16439 89
imp 16433 16440
imp 16441 89
= 7 16429
imp 16443 89
all 16444
imp 16445 89
+ 16434 5
= 7390 16447
imp 16448 89
all 16449
imp 16450 89
imp 16451 89
imp 16446 16452
imp 16453 89
imp 16454 4904
imp 16442 16455
* 8667 7390
s 16457
= 179 16458
imp 16459 89
all 16460
imp 16461 89
* 1 16458
+ 16463 17
= 9387 16464
imp 16465 89
all 16466
imp 16467 89
imp 16468 89
imp 16462 16469
imp 16470 89
= 7 16458
imp 16472 89
all 16473
imp 16474 89
+ 16463 5
= 9387 16476
imp 16477 89
all 16478
imp 16479 89
imp 16480 89
imp 16475 16481
imp 16482 89
imp 16483 114
imp 16471 16484
all 16485
* 293 9387
s 16487
= 179 16488
imp 16489 89
all 16490
imp 16491 89
* 1 16488
+ 16493 17
= 9459 16494
imp 16495 89
all 16496
imp 16497 89
imp 16498 89
imp 16492 16499
imp 16500 89
= 7 16488
imp 16502 89
all 16503
imp 16504 89
+ 16493 5
= 9459 16506
imp 16507 89
all 16508
imp 16509 89
imp 16510 89
imp 16505 16511
imp 16512 89
imp 16513 114
imp 16501 16514
all 16515
all 16516
= 10071 472
imp 16518 89
all 16519
imp 16520 89
imp 16521 89
imp 470 16522
imp 16523 89
= 10071 627
imp 16525 89
all 16526
imp 16527 89
imp 16528 89
imp 626 16529
imp 16530 89
imp 16531 114
imp 16524 16532
all 16533
all 16534
all 16535
spec 640 1161 2414
spec 16536 700 16537
spec 16517 374 16538
spec 16486 122 16539
spec 16456 1 16540
mp 16427 16541 2414
mp 16400 16542 2414
subst 16415 122 1 16543 2414
intro 16544
* 6 4983
s 16546
= 179 16547
imp 16548 89
all 16549
imp 16550 89
* 1 16547
+ 16552 17
= 7390 16553
imp 16554 89
all 16555
imp 16556 89
imp 16557 89
imp 16551 16558
imp 16559 89
refl 374
law 16561
subst 7043 374 5 16385 16562
subst 16560 5 374 16563 2414
mp 16400 16545 16564
subst 16384 374 5 16385 16565
mp 15763 2414 16566
intro 16567
mp 16298 16369 16568
intro 16569
dne 16570
intro 16571
intro 16572
gen 16573
gen 16574
mp 16067 16297 16575
intro 16576
intro 16577
mp 16089 2414 2414
intro 16579
intro 16580
mp 16091 2414 16581
intro 16582
dne 16583
mp 16089 16578 16584
intro 16585
mp 16085 2414 2414
intro 16587
intro 16588
mp 16091 2414 16589
intro 16590
dne 16591
mp 16085 16586 16592
intro 16593
mp 16092 16594 2414
mp 16296 2414 16595
intro 16596
gen 16597
mp 16094 16289 16598
intro 16599
dne 16600
mp 16070 2414 16601
intro 16602
gen 16603
mp 16046 16063 16604
intro 16605
dne 16606
mp 16044 2414 16607
intro 16608
gen 16609
mp 15993 16037 16610
intro 16611
dne 16612
intro 16613
imp 196 118
imp 6278 16615
spec 134 203 16231
spec 16616 17 16617
spec 112 1 2414
mp 112 16618 16619
mp 433 16620 2414
mp 274 16614 16621
intro 16622
intro 16623
gen 16624
mp 16012 16036 16625
mp 15996 15999 16626
intro 16627
intro 16628
intro 16629
gen 16630
gen 16631
gen 16632
gen 16633
mp 674 15987 16634
intro 16635
+ 480 5
= 16637 374
imp 16638 89
all 16639
imp 16640 89
imp 16641 89
imp 626 16642
imp 16643 89
+ 480 17
= 16645 374
imp 16646 89
all 16647
imp 16648 89
imp 16649 89
imp 470 16650
imp 16651 89
= 675 16072
imp 16653 89
all 16654
imp 16655 89
* 16072 1
+ 16657 122
= 16658 522
imp 16659 89
all 16660
imp 16661 89
imp 16662 89
imp 16656 16663
imp 16664 89
= 7 16072
imp 16666 89
all 16667
imp 16668 89
+ 16657 5
= 16670 522
imp 16671 89
all 16672
imp 16673 89
imp 16674 89
imp 16669 16675
imp 16676 89
imp 16677 1959
imp 16665 16678
* 16103 1
+ 16680 17
= 16681 529
imp 16682 89
all 16683
imp 16684 89
imp 16685 89
imp 16107 16686
imp 16687 89
= 7 16103
imp 16689 89
all 16690
imp 16691 89
+ 16680 5
= 16693 529
imp 16694 89
all 16695
imp 16696 89
imp 16697 89
imp 16692 16698
imp 16699 89
imp 16700 114
imp 16688 16701
all 16702
= 597 700
imp 16704 89
all 16705
imp 16706 89
imp 16707 89
imp 596 16708
imp 16709 89
= 299 700
imp 16711 89
all 16712
imp 16713 89
imp 16714 89
imp 297 16715
imp 16716 89
imp 16717 114
imp 16710 16718
all 16719
all 16720
spec 616 137 2414
spec 16721 312 16722
spec 16703 5 16723
spec 16679 1 16724
+ 16077 5
= 522 16726
imp 16727 89
all 16728
imp 16729 89
imp 16730 89
imp 16669 16731
imp 16732 89
imp 16733 16677
* 524 1
+ 16735 5
= 16736 529
imp 16737 89
all 16738
imp 16739 89
imp 16740 89
imp 528 16741
imp 16742 89
imp 538 16743
all 16744
= 700 328
imp 16746 89
all 16747
imp 16748 89
imp 16749 89
imp 317 16750
imp 16751 89
= 319 700
imp 16753 89
all 16754
imp 16755 89
imp 16756 89
imp 317 16757
imp 16758 89
imp 16752 16759
all 16760
all 16761
spec 621 137 2414
spec 16762 122 16763
spec 16745 17 16764
spec 16734 5 16765
mp 479 16766 2414
mp 16652 16725 16767
spec 16734 1 16765
mp 634 16769 2414
mp 16644 16768 16770
intro 16771
intro 16772
gen 16773
gen 16774
gen 16775
gen 16776
gen 16777
mp 641 16636 16778
intro 16779
mp 317 2414 2414
intro 16781
intro 16782
mp 334 2414 16783
intro 16784
dne 16785
mp 317 2414 16786
mp 332 2414 2414
intro 16788
intro 16789
mp 334 2414 16790
intro 16791
dne 16792
spec 16647 1 2414
* 438 5
+ 16795 17
= 16796 1
subst 3431 137 328 2414 7465
= 16796 42
= 480 471
spec 66 313 2414
spec 16800 1 16801
refl 319
law 16803
subst 16799 318 327 16802 16804
subst 16797 328 137 16798 16805
mp 320 16794 16806
intro 16807
mp 16649 2414 16808
intro 16809
gen 16810
mp 331 16793 16811
intro 16812
dne 16813
mp 323 16787 16814
intro 16815
intro 16816
gen 16817
gen 16818
gen 16819
gen 16820
mp 622 16780 16821
intro 16822
imp 583 89
all 16824
+ 578 17
= 579 16826
= 2895 5770
= 137 122
imp 16828 16829
spec 2904 17 2905
spec 16830 578 16831
+ 11467 137
= 16833 1
= 522 1
* 573 1
+ 16836 122
+ 11467 122
= 16837 16838
= 675 573
imp 16840 89
all 16841
imp 16842 89
= 572 1227
imp 16844 89
all 16845
imp 16846 89
+ 1368 122
= 16848 522
+ 16836 137
= 16850 522
imp 16851 214
imp 16849 16852
imp 16847 16853
= 4888 7434
imp 16855 89
all 16856
imp 16857 89
+ 1521 137
= 16859 529
* 1227 1
+ 16861 374
= 16862 529
imp 16863 214
imp 16860 16864
imp 16858 16865
all 16866
= 4910 8667
imp 16868 89
all 16869
imp 16870 89
+ 8602 374
= 16872 700
* 7434 1
+ 16874 17
= 16875 700
imp 16876 214
imp 16873 16877
imp 16871 16878
all 16879
all 16880
= 572 8790
imp 16882 89
all 16883
imp 16884 89
+ 8668 122
= 16886 1161
* 8667 1
+ 16888 17
= 16889 1161
imp 16890 214
imp 16887 16891
imp 16885 16892
all 16893
all 16894
all 16895
all 7389
spec 591 374 2414
spec 16897 137 16898
spec 16896 17 16899
spec 16881 122 16900
spec 16867 1 16901
spec 16854 5 16902
mp 16843 16903 2414
mp 583 16904 2414
mp 580 16905 2414
mp 118 6112 16906
= 4888 1227
imp 16908 89
all 16909
imp 16910 89
= 16833 522
= 16837 522
imp 16913 274
imp 16912 16914
imp 16911 16915
= 4910 7434
imp 16917 89
all 16918
imp 16919 89
+ 1521 374
= 16921 529
+ 16861 137
= 16923 529
imp 16924 214
imp 16922 16925
imp 16920 16926
all 16927
= 7435 8667
imp 16929 89
all 16930
imp 16931 89
+ 8602 522
= 16933 700
imp 16934 16877
imp 16932 16935
all 16936
all 16937
spec 16896 122 16899
spec 16938 17 16939
spec 16928 5 16940
spec 16916 1 16941
mp 577 16942 2414
mp 580 16943 2414
mp 583 16944 2414
mp 214 16907 16945
subst 1023 5 1 16946 2524
subst 827 1 5 16947 3478
refl 16826
law 16949
subst 16839 5 1 16948 16950
= 1 16848
refl 582
law 16953
subst 16952 582 374 2414 16954
subst 16835 582 16826 16951 16955
subst 16834 374 16826 16956 2414
mp 16827 16832 16957
mp 4874 2414 16958
intro 16959
gen 16960
mp 16825 2414 16961
intro 16962
dne 16963
mp 37 2414 16964
intro 16965
gen 16966
mp 600 2414 16967
intro 16968
dne 16969
intro 16970
mp 608 2414 2414
intro 16972
intro 16973
mp 610 2414 16974
intro 16975
dne 16976
mp 608 16971 16977
intro 16978
mp 297 2414 2414
intro 16980
intro 16981
mp 610 2414 16982
intro 16983
dne 16984
mp 297 16979 16985
intro 16986
mp 611 16987 2414
intro 16988
mp 601 2414 2414
intro 16990
intro 16991
mp 603 2414 16992
intro 16993
dne 16994
mp 601 16989 16995
intro 16996
intro 8392
intro 16998
mp 603 2414 16999
intro 17000
dne 17001
mp 596 16997 17002
intro 17003
mp 604 17004 2414
intro 17005
intro 17006
gen 17007
gen 17008
gen 17009
gen 17010
mp 617 16823 17011
intro 17012
s 16833
+ 17014 1
= 17015 16833
imp 17016 89
all 17017
imp 17018 89
spec 191 579 2414
+ 16848 1
= 17021 16833
imp 17022 89
all 17023
imp 17024 89
= 17015 16848
imp 17026 89
all 17027
imp 17028 89
+ 11812 374
s 17030
+ 17031 1
+ 13770 137
= 17032 17033
imp 17034 89
all 17035
imp 17036 89
+ 17033 1
= 17038 5
imp 17039 89
all 17040
imp 17041 89
= 17032 5
imp 17043 89
all 17044
imp 17045 89
imp 17042 17046
imp 17037 17047
* 7434 137
+ 17049 522
s 17050
+ 17051 1
= 17052 17
imp 17053 89
all 17054
imp 17055 89
= 17052 5
imp 17057 89
all 17058
imp 17059 89
imp 118 17060
imp 17056 17061
all 17062
s 579
spec 135 17064 2414
spec 17063 582 17065
spec 17048 579 17066
+ 11467 573
+ 17068 1
= 17069 16848
imp 17070 89
all 17071
imp 17072 89
= 17015 17068
imp 17074 89
all 17075
imp 17076 89
+ 11812 1227
= 17032 17078
imp 17079 89
all 17080
imp 17081 89
+ 17078 1
= 17083 5
imp 17084 89
all 17085
imp 17086 89
imp 17087 17046
imp 17082 17088
+ 578 571
spec 17063 17090 17065
spec 17089 582 17091
+ 11467 571
+ 17093 1
= 17094 17068
imp 17095 89
all 17096
imp 17097 89
= 17015 17093
imp 17099 89
all 17100
imp 17101 89
+ 11812 573
= 17032 17103
imp 17104 89
all 17105
imp 17106 89
+ 17103 1
= 17108 5
imp 17109 89
all 17110
imp 17111 89
imp 17112 17046
imp 17107 17113
+ 578 293
spec 17063 17115 17065
spec 17114 17090 17116
= 17064 17115
= 17014 1
imp 17119 17046
spec 120 17064 2414
spec 17120 17115 17121
= 1 17093
addS 578 122
law 17124
refl 17115
law 17126
subst 17123 17115 17064 17125 17127
mp 17118 17122 17128
mp 17102 17117 17129
= 13758 11467
imp 17131 89
all 17132
imp 17133 89
+ 11812 1
= 17135 11812
imp 17136 89
all 17137
imp 17138 89
+ 11812 5
= 17108 17140
imp 17141 89
all 17142
imp 17143 89
imp 7521 17144
imp 17139 17145
+ 17049 1
= 17147 17049
imp 17148 89
all 17149
imp 17150 89
+ 17049 17
+ 17152 1
+ 17049 5
= 17153 17154
imp 17155 89
all 17156
imp 17157 89
imp 118 17158
imp 17151 17159
all 17160
+ 12840 1
= 17162 122
imp 17163 89
all 17164
imp 17165 89
+ 12840 17
+ 17167 1
= 17168 145
imp 17169 89
all 17170
imp 17171 89
imp 118 17172
imp 17166 17173
all 17174
all 17175
spec 154 578 2414
spec 17176 578 17177
spec 17161 293 17178
spec 17146 571 17179
spec 102 578 2414
mp 17134 17180 17181
mp 577 17182 2414
mp 17098 17130 17183
mp 17077 17092 17184
+ 1368 1
= 17186 16848
imp 17187 89
all 17188
imp 17189 89
= 17069 1368
imp 17191 89
all 17192
imp 17193 89
= 17083 13770
imp 17195 89
all 17196
imp 17197 89
= 13771 5
imp 17199 89
all 17200
imp 17201 89
imp 17202 17087
imp 17198 17203
+ 17049 7434
+ 17205 1
= 17206 17
imp 17207 89
all 17208
imp 17209 89
= 17206 5
imp 17211 89
all 17212
imp 17213 89
imp 118 17214
imp 17210 17215
all 17216
spec 135 17090 2414
spec 17217 581 17218
spec 17204 582 17219
* 573 178
+ 17221 1
= 17222 1368
imp 17223 89
all 17224
imp 17225 89
= 17069 17221
imp 17227 89
all 17228
imp 17229 89
* 1227 293
= 17083 17231
imp 17232 89
all 17233
imp 17234 89
+ 17231 1
= 17236 5
imp 17237 89
all 17238
imp 17239 89
imp 17240 17087
imp 17235 17241
* 571 6
spec 17217 17243 17218
spec 17242 581 17244
= 17090 17243
= 17068 1
imp 17247 17087
spec 120 17090 2414
spec 17248 17243 17249
= 1 17221
mulS 571 5
law 17252
refl 17243
law 17254
subst 17251 17243 17090 17253 17255
mp 17246 17250 17256
mp 17230 17245 17257
= 17236 1521
imp 17259 89
all 17260
imp 17261 89
imp 3867 17262
imp 11811 17263
= 7435 7434
imp 17265 89
all 17266
imp 17267 89
= 14914 8602
imp 17269 89
all 17270
imp 17271 89
imp 118 17272
imp 17268 17273
all 17274
= 12740 122
imp 17276 89
all 17277
imp 17278 89
* 8667 17
+ 17280 1
= 17281 158
imp 17282 89
all 17283
imp 17284 89
imp 118 17285
imp 17279 17286
all 17287
all 17288
spec 167 571 2414
spec 17289 571 17290
spec 17275 6 17291
spec 17264 1 17292
mp 11807 17293 11845
mp 196 17294 2414
mp 17226 17258 17295
mp 17194 17220 17296
= 582 582
spec 17188 17 2414
mp 17298 17299 16954
intro 17300
mp 17190 17297 17301
mp 17073 17185 17302
mp 17029 17067 17303
= 582 579
= 16848 1
imp 17306 17042
spec 120 582 2414
spec 17307 579 17308
= 1 16833
refl 579
law 17311
subst 17310 579 374 2414 17312
subst 17306 374 579 17313 2414
mp 17305 17309 17314
mp 17025 17304 17315
mp 17019 17020 17316
intro 17317
mp 196 17318 3897
intro 17319
dne 17320
intro 17321
intro 17322
intro 17323
gen 17324
gen 17325
gen 17326
gen 17327
gen 17328
gen 17329
mp 592 17013 17330
intro 17331
mp 214 14326 7956
imp 1959 131
spec 120 5 2414
spec 17334 1 17335
subst 827 1 5 2414 3478
mp 114 17336 17337
mp 118 2414 17338
intro 17339
mp 944 17333 17340
intro 17341
gen 17342
gen 17343
mp 570 17332 17344
intro 17345
+ 5 327
= 17347 137
spec 16226 327 2414
* 5 438
+ 17 17350
= 17351 1
spec 3711 327 3712
subst 17352 328 137 16798 17353
mp 17348 17349 17354
intro 17355
mp 16228 2414 17356
intro 17357
gen 17358
mp 331 16793 17359
intro 17360
dne 17361
intro 17362
gen 17363
gen 17364
gen 17365
gen 17366
mp 567 17346 17367
intro 17368
s 7414
* 17370 1
* 16072 17
s 17372
= 17371 17373
imp 17374 89
all 17375
imp 17376 89
imp 1785 17377
all 17378
imp 17379 89
all 17380
imp 214 378
imp 239 17382
all 17383
* 6 522
s 17385
* 17386 1
* 12447 17
s 17388
= 17387 17389
imp 17390 89
all 17391
imp 17392 89
imp 433 17393
all 17394
imp 17395 89
all 17396
imp 17397 89
imp 17384 17398
imp 369 17399
spec 452 17 2414
spec 17400 5 17401
mp 503 17402 2414
mp 510 17403 2414
+ 16077 122
= 5 17405
imp 17406 89
all 17407
imp 17408 89
imp 17409 89
imp 16656 17410
imp 17411 89
imp 709 15763
imp 693 17413
all 17414
all 17415
imp 17416 89
imp 17412 17417
imp 17418 89
imp 17419 89
all 17420
imp 17421 89
s 16795
* 437 374
+ 17424 17
* 17423 17425
+ 374 17426
= 17427 472
imp 17428 89
all 17429
imp 17430 89
imp 17431 89
imp 470 17432
imp 17433 89
* 16103 122
s 17435
* 16102 529
+ 17437 137
* 17436 17438
+ 529 17439
= 17440 531
imp 17441 89
all 17442
imp 17443 89
imp 17444 89
imp 528 17445
imp 17446 89
imp 538 17447
imp 521 17448
all 17449
all 17450
imp 17451 89
imp 17434 17452
imp 17453 89
s 318
* 312 137
+ 17456 5
* 17455 17457
+ 137 17458
spec 17420 17459 2414
= 25 437
imp 17461 89
all 17462
imp 17463 89
spec 13862 312 13863
= 138 437
imp 17466 89
all 17467
imp 17468 89
= 25 137
imp 17470 89
all 17471
imp 17472 89
imp 6355 131
imp 7327 17474
spec 6291 122 6292
spec 17475 312 17476
mp 17473 17477 2414
+ 9083 1
= 17479 437
imp 17480 89
all 17481
imp 17482 89
= 138 9083
imp 17484 89
all 17485
imp 17486 89
* 51 374
= 5714 17488
imp 17489 89
all 17490
imp 17491 89
+ 17488 1
= 17493 5
imp 17494 89
all 17495
imp 17496 89
imp 17497 6355
imp 17492 17498
= 5725 17
imp 17500 89
all 17501
imp 17502 89
imp 118 7335
imp 17503 17504
all 17505
spec 135 122 2414
spec 17506 9038 17507
spec 17499 312 17508
= 122 9038
spec 7831 9038 7832
= 1 9083
spec 56 122 2414
refl 9038
law 17514
subst 17512 9038 122 17513 17515
mp 17510 17511 17516
mp 17487 17509 17517
= 17493 578
imp 17519 89
all 17520
imp 17521 89
imp 6355 17522
imp 4395 17523
= 226 573
imp 17525 89
all 17526
imp 17527 89
+ 3677 1
= 17529 1368
imp 17530 89
all 17531
imp 17532 89
imp 118 17533
imp 17528 17534
all 17535
= 17529 158
imp 17537 89
all 17538
imp 17539 89
imp 118 17540
imp 503 17541
all 17542
all 17543
spec 167 51 2414
spec 17544 178 17545
spec 17536 122 17546
spec 17524 122 17547
spec 230 17 2414
mp 4391 17548 17549
spec 102 122 2414
mp 6351 17550 17551
mp 17483 17518 17552
mp 17469 17478 17553
mp 17464 17465 17554
mp 470 2414 17555
* 1 17457
+ 17557 137
* 17558 313
+ 17559 5
= 17459 17560
spec 17429 17558 2414
s 480
* 17563 17425
+ 374 17564
* 1 17425
+ 17566 374
* 17567 438
+ 17568 17
= 17565 17569
s 16657
* 16071 522
+ 17572 5
* 17571 17573
+ 522 17574
* 1 17573
+ 17576 522
* 17577 16072
+ 17578 5
= 17575 17579
all 17580
s 16680
* 16102 17
+ 17583 5
* 17582 17584
+ 17 17585
* 1 17584
+ 17587 17
* 17588 16103
+ 17589 5
= 17586 17590
all 17591
all 17592
spec 465 312 2414
spec 17593 137 17594
spec 17581 5 17595
spec 17570 1 17596
mp 17561 17562 17597
intro 17598
mp 17431 17556 17599
intro 17600
mp 17434 2414 17601
= 16735 17439
imp 17603 89
all 17604
imp 17605 89
* 13002 1
= 17607 5
imp 17608 89
all 17609
imp 17610 89
+ 700 5
= 17612 13039
imp 17613 89
all 17614
imp 17615 89
imp 17616 89
imp 13038 17617
imp 17618 89
imp 17611 17619
imp 13046 17620
+ 17572 122
* 17373 17622
= 179 13048
imp 17624 89
all 17625
imp 17626 89
+ 13053 17
= 1161 17628
imp 17629 89
all 17630
imp 17631 89
imp 17632 89
imp 17627 17633
imp 17634 89
* 13048 1
= 17636 5
imp 17637 89
all 17638
imp 17639 89
+ 1161 5
= 17641 17628
imp 17642 89
all 17643
imp 17644 89
imp 17645 89
imp 17627 17646
imp 17647 89
imp 17640 17648
imp 17635 17649
all 17650
= 179 15879
imp 17652 89
all 17653
imp 17654 89
+ 15884 17
= 4983 17656
imp 17657 89
all 17658
imp 17659 89
imp 17660 89
imp 17655 17661
imp 17662 89
* 15879 1
= 17664 5
imp 17665 89
all 17666
imp 17667 89
+ 4983 5
= 17669 17656
imp 17670 89
all 17671
imp 17672 89
imp 17673 89
imp 17655 17674
imp 17675 89
imp 17668 17676
imp 17663 17677
all 17678
all 17679
= 7390 472
imp 17681 89
all 17682
imp 17683 89
imp 17684 89
imp 470 17685
imp 17686 89
+ 7390 5
= 17688 472
imp 17689 89
all 17690
imp 17691 89
imp 17692 89
imp 470 17693
imp 17694 89
imp 484 17695
imp 17687 17696
all 17697
all 17698
all 17699
spec 498 522 2414
spec 17700 374 17701
spec 17680 5 17702
spec 17651 1 17703
spec 17621 17623 17704
mp 538 17705 2414
= 16735 17436
imp 17707 89
all 17708
imp 17709 89
* 1227 529
s 17711
* 17712 137
s 17713
= 17607 17714
imp 17715 89
all 17716
imp 17717 89
* 17714 5
= 17607 17719
imp 17720 89
all 17721
imp 17722 89
imp 17718 17723
= 17636 17
imp 17725 89
all 17726
imp 17727 89
= 17636 69
imp 17729 89
all 17730
imp 17731 89
imp 17728 17732
all 17733
spec 259 17370 2414
spec 17734 17373 17735
spec 17724 17622 17736
* 6 529
s 17738
* 17739 1
= 17740 17714
imp 17741 89
all 17742
imp 17743 89
imp 4651 17744
spec 17745 5 2414
mp 521 17746 2414
mp 17710 17737 17747
mp 17606 17706 17748
intro 17749
intro 17750
gen 17751
gen 17752
mp 17451 17602 17753
intro 17754
mp 17454 17460 17755
intro 17756
mp 17422 2414 17757
intro 17758
gen 17759
mp 17381 17404 17760
intro 17761
dne 17762
intro 17763
intro 17764
intro 17765
gen 17766
gen 17767
gen 17768
gen 17769
mp 562 17369 17770
intro 17771
mp 470 2414 2414
intro 17773
intro 17774
mp 478 2414 17775
intro 17776
dne 17777
mp 470 2414 17778
mp 476 2414 2414
intro 17780
intro 17781
mp 478 2414 17782
intro 17783
dne 17784
= 6380 17405
imp 17786 89
all 17787
imp 17788 89
= 16657 17
imp 17790 89
all 17791
+ 529 122
+ 16108 137
= 17793 17794
imp 17795 89
all 17796
imp 17797 89
* 8 16072
+ 17799 122
= 6380 17800
spec 17796 8 2414
* 18 16103
+ 17803 137
= 5770 17804
* 5 16072
+ 17806 122
= 1 529
refl 522
law 17809
subst 17808 522 17807 2414 17810
* 17 16103
+ 17812 137
+ 17813 1
= 17814 17804
* 16103 5
= 1 17816
refl 16657
law 17818
subst 17817 16657 17 2414 17819
subst 1813 17 16657 17820 7729
+ 17813 17816
= 17822 1
* 137 374
* 1 17824
* 5 17824
+ 1119 122
+ 17826 17827
+ 5 17828
+ 6738 17829
+ 17825 17830
+ 1 17831
= 1 17804
= 17804 1
+ 17826 1119
+ 5 17835
+ 6738 17836
+ 17825 17837
+ 1 17838
+ 17839 122
* 374 522
* 5 17841
* 17 17841
+ 17843 6809
+ 17 17844
+ 1275 17845
+ 17842 17846
+ 5 17847
+ 17848 137
= 17849 1
+ 17838 122
+ 1 17851
+ 17847 137
+ 5 17853
= 17854 8
= 17853 1
+ 17837 122
+ 17825 17857
+ 17846 137
+ 17842 17859
+ 17842 1
= 17860 17861
= 17859 1
+ 17836 122
+ 6738 17864
+ 17845 137
+ 1275 17866
= 17867 6748
= 17866 1
+ 17835 122
+ 5 17870
+ 17844 137
+ 17 17872
= 17873 25
+ 17844 1
+ 17843 6810
= 17875 17876
* 522 529
* 122 17878
+ 17879 5
+ 17880 1
+ 17879 8
= 17881 17882
all 17883
spec 23 17826 2414
spec 17884 1119 17885
spec 17877 122 17886
refl 17871
law 17888
subst 17874 17870 17828 17887 17889
+ 17845 1
+ 17 17875
= 17891 17892
spec 3762 17835 3763
spec 17893 122 17894
subst 17869 17871 17829 17890 17895
refl 17865
law 17897
subst 17868 17864 17829 17896 17898
+ 17846 1
+ 1275 17891
= 17900 17901
+ 5695 5
+ 17903 1
+ 5695 8
= 17904 17905
all 17906
spec 23 6738 2414
spec 17907 17836 17908
spec 17902 122 17909
subst 17863 17865 17830 17899 17910
refl 17858
law 17912
subst 17862 17857 17830 17911 17913
+ 17847 1
+ 17842 17900
= 17915 17916
* 17 17878
+ 17918 5
+ 17919 1
+ 17918 8
= 17920 17921
all 17922
spec 23 17825 2414
spec 17923 17837 17924
spec 17917 122 17925
subst 17856 17858 17831 17914 17926
refl 17852
law 17928
subst 17855 17851 17831 17927 17929
+ 17848 1
+ 5 17915
= 17931 17932
spec 22 17838 2946
spec 17933 122 17934
subst 17850 17852 17832 17930 17935
= 17804 2895
= 17803 1
+ 17824 374
+ 51 17939
* 13 17940
+ 17841 522
+ 51 17942
* 6196 17943
= 17944 1
+ 17825 6738
+ 1 17946
+ 17947 17836
+ 17842 1275
+ 5 17949
+ 17950 17845
= 17951 1
+ 17946 17836
+ 1 17953
+ 17949 17845
+ 5 17955
= 17956 8
+ 17949 1
+ 17842 6748
= 17958 17959
spec 17923 6738 17924
spec 17960 17836 17961
refl 17954
law 17963
subst 17957 17953 17838 17962 17964
+ 17950 1
+ 5 17958
= 17966 17967
spec 22 17946 2946
spec 17968 17836 17969
subst 17952 17954 17839 17965 17970
* 1 17940
* 5 17940
+ 17972 17973
* 5 17943
* 17 17943
+ 17975 17976
= 17977 1
+ 17947 17973
+ 17950 17976
= 17980 17966
= 17976 1
* 5 17939
+ 2521 17983
* 17 51
* 17 17942
+ 17985 17986
= 17987 1
+ 5 17983
+ 17 17986
= 17990 25
+ 17841 1
* 17 17992
+ 17843 70
= 17993 17994
* 122 8
+ 158 248
= 17996 17997
all 17998
spec 74 5 2414
spec 17999 17824 18000
spec 17995 374 18001
refl 17989
law 18003
subst 17991 17983 17835 18002 18004
+ 1 17986
= 17987 18006
refl 17984
law 18008
subst 18007 2521 5 10578 18009
subst 17988 17989 17836 18005 18010
* 17 226
+ 17985 70
= 18012 18013
spec 17999 51 18000
spec 18014 17939 18015
subst 17982 17984 17836 18011 18016
refl 17979
law 18018
subst 17981 17973 17836 18017 18019
+ 1 17976
= 17977 18021
= 17975 1
* 1 17939
+ 52 18024
* 5 17942
+ 2521 18026
= 18027 1
+ 1 18024
+ 5 18026
= 18030 8
* 5 17992
+ 17842 59
= 18032 18033
spec 73 17824 3053
spec 18034 374 18035
refl 18029
law 18037
subst 18031 18024 17946 18036 18038
+ 1 18026
= 18027 18040
refl 18025
law 18042
subst 18041 52 1 2534 18043
subst 18028 18029 17947 18039 18044
spec 3052 17939 3054
subst 18023 18025 17947 18045 18046
refl 17974
law 18048
subst 18022 17972 17947 18047 18049
subst 17978 17979 17948 18020 18050
* 6196 1
+ 59 70
= 18052 18053
spec 80 1 2414
spec 79 5 18055
spec 18054 17940 18056
subst 17945 17974 17948 18051 18057
subst 17945 17948 17839 17971 18058
* 13 16072
* 6196 16103
= 18061 18052
= 16103 1
+ 17939 51
+ 17942 51
= 18065 1
+ 51 374
+ 17824 18067
+ 17841 226
+ 51 17992
= 18069 18070
+ 17878 8
+ 17878 1
+ 5 18073
= 18072 18074
all 18075
spec 34 17824 2414
spec 18076 51 18077
spec 18071 374 18078
+ 17824 10879
+ 522 51
+ 17841 18081
= 18082 17992
spec 5842 51 5843
refl 18080
law 18085
subst 18083 10879 18067 18084 18086
+ 17942 1
+ 17841 5725
= 18088 18089
+ 17878 5
+ 18091 1
= 18092 18072
all 18093
spec 23 17824 2414
spec 18094 374 18095
spec 18090 51 18096
subst 18066 18080 18068 18087 18097
subst 18066 18068 17940 18079 18098
s 17939
= 1 18065
+ 17939 0
s 18102
+ 17942 0
s 18104
= 18105 203
add0 17939
law 18107
refl 18103
law 18109
subst 18106 18102 17939 18108 18110
addS 17939 0
law 18112
subst 18066 18103 18100 18111 18113
refl 18064
law 18115
subst 18101 18064 18100 18114 18116
= 16103 203
= 16102 1
* 2908 374
* 18067 522
= 18121 1
+ 374 17824
spec 5842 17824 5843
+ 17488 17824
* 51 522
+ 18126 17841
+ 1 17841
= 18127 18128
spec 56 374 2414
refl 18125
law 18131
subst 18129 17488 374 18130 18132
* 18067 1
+ 55 2000
= 18134 18135
spec 2978 137 2979
spec 18136 374 18137
subst 18122 18125 18123 18133 18138
subst 18122 18123 17939 18124 18139
= 16102 6779
= 573 1
= 1 10879
= 10879 1
= 10490 203
add0 137
law 18146
refl 3146
law 18148
subst 18145 3145 137 18147 18149
addS 137 0
law 18151
subst 18144 3146 571 18150 18152
refl 3140
law 18154
subst 18143 3140 571 18153 18155
subst 18142 3140 2908 10882 18156
refl 16071
law 18158
subst 18141 571 2908 18157 18159
subst 18119 18120 17939 18140 18160
refl 16072
law 18162
subst 18118 16071 17939 18161 18163
subst 18063 18100 18064 18117 18164
subst 18063 18064 17940 18099 18165
refl 18060
law 18167
subst 18062 16072 17940 18166 18168
= 17803 16108
refl 17799
law 18171
subst 18170 8 13 7706 18172
subst 17938 18060 17941 18169 18173
subst 17938 17941 17839 18059 18174
refl 17800
law 18176
subst 17937 17799 17839 18175 18177
subst 17834 17840 17832 17936 18178
subst 17833 17800 17832 18179 18177
+ 17829 17947
+ 6809 137
+ 17843 18182
+ 17 18183
+ 18184 17950
= 18185 1
+ 6738 17828
+ 17825 18187
+ 1 18188
+ 5 18189
+ 1275 18183
+ 17842 18191
+ 5 18192
+ 17 18193
= 18194 1
+ 5 18188
+ 1 18196
+ 17 18192
+ 5 18198
= 18199 8
= 18198 1
+ 5 18187
+ 17825 18202
+ 17 18191
+ 17842 18204
= 18205 17861
+ 17 6748
+ 1275 25
= 18207 18208
spec 3655 6738 3656
spec 18209 17828 18210
refl 18203
law 18212
subst 18206 18202 17830 18211 18213
+ 17 17861
+ 17842 25
= 18215 18216
spec 3655 17825 3656
spec 18217 18187 18218
subst 18201 18203 17831 18214 18219
refl 18197
law 18221
subst 18200 18196 17831 18220 18222
spec 3655 1 3656
spec 32 18188 18224
subst 18195 18197 17832 18223 18225
+ 17828 17947
+ 5 18227
+ 18183 17950
+ 17 18229
= 18230 25
= 18229 1
+ 6738 17827
+ 17825 18233
+ 1 18234
+ 17826 18235
+ 1275 18182
+ 17842 18237
+ 5 18238
+ 17843 18239
= 18240 1
+ 17826 18234
+ 1 18242
+ 17843 18238
+ 5 18244
= 18245 8
= 18244 1
+ 17826 18233
+ 17825 18248
+ 17843 18237
+ 17842 18250
= 18251 17861
+ 17843 6748
+ 17843 1
+ 1275 18254
= 18253 18255
+ 17879 1
+ 5 18257
= 17882 18258
all 18259
spec 34 17826 2414
spec 18260 6738 18261
spec 18256 17827 18262
refl 18249
law 18264
subst 18252 18248 18187 18263 18265
+ 17843 17861
+ 17842 18254
= 18267 18268
spec 18260 17825 18261
spec 18269 18233 18270
subst 18247 18249 18188 18266 18271
refl 18243
law 18273
subst 18246 18242 18188 18272 18274
+ 17843 8
+ 5 18254
= 18276 18277
spec 18260 1 18261
spec 18278 18234 18279
subst 18241 18243 18189 18275 18280
+ 17827 17947
+ 17826 18282
+ 18182 17950
+ 17843 18284
= 18285 18254
= 18284 1
+ 17825 6746
+ 1 18288
+ 1119 18289
+ 1275 137
+ 17842 18291
+ 5 18292
+ 6809 18293
= 18294 1
+ 1119 18288
+ 1 18296
+ 6809 18292
+ 5 18298
= 18299 8
= 18298 1
+ 1119 6746
+ 17825 18302
+ 6809 18291
+ 17842 18304
= 18305 17861
+ 6809 6748
+ 1275 6810
= 18307 18308
+ 5943 8
+ 5943 1
+ 5 18311
= 18310 18312
all 18313
spec 34 1119 2414
spec 18314 6738 18315
spec 18309 122 18316
refl 18303
law 18318
subst 18306 18302 18233 18317 18319
+ 6809 17861
+ 17842 6810
= 18321 18322
spec 18314 17825 18315
spec 18323 6746 18324
subst 18301 18303 18234 18320 18325
refl 18297
law 18327
subst 18300 18296 18234 18326 18328
+ 6809 8
+ 5 6810
= 18330 18331
spec 18314 1 18315
spec 18332 18288 18333
subst 18295 18297 18235 18329 18334
+ 122 17947
+ 1119 18336
+ 137 17950
+ 6809 18338
= 18339 6810
= 18338 1
+ 122 17946
+ 1 18342
+ 137 17949
+ 5 18344
= 18345 8
= 18344 1
+ 17825 6759
+ 17842 6761
= 18349 17861
refl 18348
law 18351
subst 18350 6759 6746 6764 18352
+ 137 17861
+ 17842 138
= 18354 18355
+ 374 8
+ 5 5714
= 18357 18358
all 18359
spec 34 122 2414
spec 18360 17825 18361
spec 18356 6738 18362
subst 18347 18348 18288 18353 18363
refl 18343
law 18365
subst 18346 18342 18288 18364 18366
spec 18360 1 18361
spec 6754 17946 18368
subst 18341 18343 18289 18367 18369
refl 18337
law 18371
subst 18340 18336 18289 18370 18372
+ 18182 1
+ 6809 138
= 18374 18375
+ 5943 5
+ 18377 1
= 18378 18310
all 18379
spec 23 1119 2414
spec 18380 122 18381
spec 18376 17947 18382
subst 18287 18337 18290 18373 18383
subst 18287 18290 18235 18335 18384
refl 18283
law 18386
subst 18286 18282 18235 18385 18387
+ 18183 1
+ 17843 18374
= 18389 18390
spec 17884 17827 17885
spec 18391 17947 18392
subst 18232 18283 18236 18388 18393
subst 18232 18236 18189 18281 18394
refl 18228
law 18396
subst 18231 18227 18189 18395 18397
+ 18184 1
+ 17 18389
= 18399 18400
spec 3762 17828 3763
spec 18401 17947 18402
subst 18186 18228 18190 18398 18403
subst 18186 18190 17832 18226 18404
+ 17829 16657
+ 18184 17816
= 18407 18399
= 17816 1
* 17940 1
* 17943 5
= 18411 1
* 17939 1
+ 55 18413
* 17942 5
+ 1100 18415
= 18416 1
+ 1 18413
+ 5 18415
= 18419 8
= 18415 1
* 17824 1
+ 18422 2000
* 17841 5
+ 18424 2151
= 18425 1
+ 17825 2000
+ 17842 2151
= 18428 17861
refl 18427
law 18430
subst 18429 2000 6738 6782 18431
= 18425 7976
= 18424 1
* 137 6738
* 374 1275
= 18436 1
* 7646 374
* 1119 1
* 5 2000
= 18439 18440
spec 85 137 10768
spec 18441 374 18442
* 1917 374
* 1997 522
= 18445 6779
spec 9222 1 9223
refl 18444
law 18448
subst 18446 1917 7646 18447 18449
= 1 18445
spec 15428 1 15429
spec 10781 374 18452
subst 18451 18444 18435 18453 18449
subst 18437 18444 18438 18450 18454
subst 18437 18438 17825 18443 18455
* 137 2000
* 374 2151
= 18458 2000
refl 18457
law 18460
subst 18459 2000 6738 6782 18461
* 17841 1
* 374 2153
= 18463 18464
spec 15428 374 15429
spec 18465 1 18466
subst 18434 18457 18435 18462 18467
subst 18434 18435 17825 18456 18468
refl 18423
law 18470
subst 18433 18422 17825 18469 18471
subst 18426 18427 17946 18432 18472
* 17942 1
+ 18463 2153
= 18474 18475
* 18091 1
* 17878 1
+ 18478 59
= 18477 18479
all 18480
spec 80 17824 2414
spec 18481 374 18482
spec 18476 1 18483
subst 18421 18423 17946 18473 18484
refl 18418
law 18486
subst 18420 18413 17946 18485 18487
+ 1 18415
= 18416 18489
refl 18414
law 18491
subst 18490 55 1 2963 18492
subst 18417 18418 17947 18488 18493
* 17943 1
+ 55 18474
= 18495 18496
spec 2978 17939 2979
spec 18497 1 18498
subst 18412 18414 17947 18494 18499
= 17816 64
subst 18501 16072 17940 18166 17819
subst 18409 18410 17947 18500 18502
refl 18406
law 18504
subst 18408 16657 17947 18503 18505
+ 1 17816
= 17822 18507
= 17813 1
= 17813 2895
= 17812 1
= 17812 70
refl 17806
law 18513
subst 18512 16072 17940 18166 18514
subst 18511 17973 17836 18017 18515
refl 17807
law 18517
subst 18510 17806 17836 18516 18518
subst 18509 17864 17829 17896 18519
+ 17807 16657
refl 18521
law 18522
subst 18508 17807 17829 18520 18523
subst 17823 18406 18181 18506 18524
subst 17823 18181 17832 18405 18525
subst 17823 17832 17800 18180 18526
subst 17815 16657 17 17821 18527
subst 17805 17807 522 17811 18528
mp 17801 17802 18529
intro 18530
mp 17798 2414 18531
intro 18532
gen 18533
mp 17792 2414 18534
intro 18535
dne 18536
mp 17789 2414 18537
intro 18538
gen 18539
mp 475 17785 18540
intro 18541
dne 18542
mp 489 17779 18543
intro 18544
intro 18545
intro 18546
gen 18547
gen 18548
gen 18549
gen 18550
gen 18551
mp 499 17772 18552
intro 18553
* 676 1944
+ 122 18555
= 18556 1
* 1 13276
* 17 122
* 1 18559
* 17 13955
* 1 18561
+ 17 18559
+ 5 18563
+ 18562 18564
+ 18560 18565
+ 18558 18566
+ 64 18567
* 5 1944
+ 18569 122
* 18570 571
+ 18571 17
= 1 18572
= 18572 1
+ 18562 18563
+ 18560 18575
+ 18558 18576
+ 64 18577
+ 18578 5
* 5 12221
* 5 8542
* 122 14003
* 5 18582
+ 122 8542
+ 18583 18584
+ 18581 18585
+ 18580 18586
+ 13913 18587
+ 18588 17
= 18589 1
+ 18577 5
+ 64 18591
+ 18587 17
+ 13913 18593
+ 13913 1
= 18594 18595
= 18593 1
+ 18576 5
+ 18558 18598
+ 18586 17
+ 18580 18600
+ 18580 1
= 18601 18602
= 18600 1
+ 18575 5
+ 18560 18605
+ 18585 17
+ 18581 18607
+ 18581 1
= 18608 18609
= 18607 1
+ 18563 5
+ 18562 18612
+ 18584 17
+ 18583 18614
+ 18583 1
= 18615 18616
= 18614 1
+ 5 18559
+ 17 18619
+ 122 25
+ 17 123
= 18621 18622
spec 6755 5 6756
spec 18623 18559 18624
+ 18559 5
+ 17 18626
+ 8542 17
+ 122 18628
= 18629 123
+ 8542 1
+ 1 8542
= 18631 18632
spec 15 18559 2414
spec 18633 5 18634
refl 18627
law 18636
subst 18630 18626 18619 18635 18637
+ 18584 1
+ 122 18631
= 18639 18640
spec 6772 18559 6773
spec 18641 5 18642
subst 18618 18627 18620 18638 18643
subst 18618 18620 18564 18625 18644
refl 18613
law 18646
subst 18617 18612 18564 18645 18647
+ 18585 1
+ 18583 18639
= 18649 18650
* 137 14091
* 17 18652
+ 18653 5
+ 18654 1
+ 18653 8
= 18655 18656
all 18657
spec 23 18562 2414
spec 18658 18563 18659
spec 18651 5 18660
subst 18611 18613 18565 18648 18661
refl 18606
law 18663
subst 18610 18605 18565 18662 18664
+ 18586 1
+ 18581 18649
= 18666 18667
* 17 17824
+ 18669 5
+ 18670 1
+ 18669 8
= 18671 18672
all 18673
spec 23 18560 2414
spec 18674 18575 18675
spec 18668 5 18676
subst 18604 18606 18566 18665 18677
refl 18599
law 18679
subst 18603 18598 18566 18678 18680
+ 18587 1
+ 18580 18666
= 18682 18683
* 17 1235
+ 18685 5
+ 18686 1
+ 18685 8
= 18687 18688
all 18689
spec 23 18558 2414
spec 18690 18576 18691
spec 18684 5 18692
subst 18597 18599 18567 18681 18693
refl 18592
law 18695
subst 18596 18591 18567 18694 18696
+ 18588 1
+ 13913 18682
= 18698 18699
+ 18626 1
+ 18559 8
= 18701 18702
all 18703
spec 23 64 2414
spec 18704 18577 18705
spec 18700 5 18706
subst 18590 18592 18568 18697 18707
= 18572 42
= 18571 1
+ 18560 17
+ 64 18711
* 18712 2892
+ 18581 122
+ 13913 18714
* 18715 2908
= 18716 1
+ 64 18558
+ 18718 18576
+ 13913 18580
+ 18720 1
+ 13913 18602
= 18721 18722
spec 18704 18558 18705
spec 18723 18576 18724
* 64 2892
* 18711 2892
+ 18726 18727
* 13913 2908
* 18714 2908
+ 18729 18730
= 18731 1
+ 18718 18727
+ 18720 18730
= 18734 18721
= 18730 1
+ 18560 18562
+ 18737 18563
+ 18581 18583
+ 18739 1
+ 18581 18616
= 18740 18741
spec 18674 18562 18675
spec 18742 18563 18743
* 18560 2892
* 17 2892
+ 18745 18746
* 18581 2908
* 122 2908
+ 18748 18749
= 18750 1
+ 18737 18746
+ 18739 18749
= 18753 18740
= 18749 1
+ 17985 18559
* 122 51
+ 18757 8542
= 18758 18632
spec 53 17 2414
refl 18756
law 18761
subst 18759 17985 17 18760 18762
* 122 226
+ 18757 248
= 18764 18765
* 137 8
+ 1915 1917
= 18767 18768
all 18769
spec 74 17 2414
spec 18770 51 18771
spec 18766 122 18772
subst 18755 18756 18563 18763 18773
refl 18752
law 18775
subst 18754 18746 18563 18774 18776
+ 1 18749
= 18750 18778
= 18748 1
* 18560 51
* 18560 122
+ 18781 18782
* 18581 51
* 18581 137
+ 18784 18785
= 18786 1
+ 18560 18782
+ 18581 18785
= 18789 18609
= 18785 1
* 18559 122
* 1 18792
* 8542 137
* 5 18794
= 18795 59
* 8542 1
* 122 1917
= 18797 18798
all 10778
spec 86 17 2414
spec 18800 122 18801
spec 18799 122 18802
refl 18793
law 18804
subst 18796 18792 18561 18803 18805
* 18581 1
* 5 18797
= 18807 18808
spec 85 18559 10768
spec 18809 122 18810
subst 18791 18793 18562 18806 18811
refl 18788
law 18813
subst 18790 18782 18562 18812 18814
+ 1 18785
= 18786 18816
spec 53 18560 2414
refl 18783
law 18819
subst 18817 18781 18560 18818 18820
subst 18787 18788 18737 18815 18821
* 18581 226
+ 18784 18807
= 18823 18824
* 18669 8
* 18669 5
* 18669 1
+ 18827 18828
= 18826 18829
all 18830
spec 74 18560 2414
spec 18831 51 18832
spec 18825 122 18833
subst 18780 18783 18737 18822 18834
refl 18747
law 18836
subst 18779 18745 18737 18835 18837
subst 18751 18752 18738 18777 18838
* 18714 1
+ 18807 248
= 18840 18841
* 18670 1
+ 18828 59
= 18843 18844
all 18845
spec 80 18560 2414
spec 18846 17 18847
spec 18842 2892 18848
subst 18736 18747 18738 18839 18849
subst 18736 18738 18576 18744 18850
refl 18733
law 18852
subst 18735 18727 18576 18851 18853
+ 1 18730
= 18731 18855
= 18729 1
* 64 51
* 64 122
+ 18858 18859
* 13913 51
* 13913 137
+ 18861 18862
= 18863 1
+ 64 18859
+ 13913 18862
= 18866 18595
* 13913 1
* 5 70
= 18868 18869
spec 85 5 10768
spec 18870 122 18871
refl 18865
law 18873
subst 18867 18859 18558 18872 18874
+ 1 18862
= 18863 18876
spec 53 64 2414
refl 18860
law 18879
subst 18877 18858 64 18878 18880
subst 18864 18865 18718 18875 18881
* 13913 226
+ 18861 18868
= 18883 18884
* 18559 8
* 18559 5
* 18559 1
+ 18887 18888
= 18886 18889
all 18890
spec 74 64 2414
spec 18891 51 18892
spec 18885 122 18893
subst 18857 18860 18718 18882 18894
refl 18728
law 18896
subst 18856 18726 18718 18895 18897
subst 18732 18733 18719 18854 18898
* 18715 1
+ 18868 18840
= 18900 18901
* 18626 1
+ 18888 59
= 18903 18904
all 18905
spec 80 64 2414
spec 18906 18711 18907
spec 18902 2892 18908
subst 18717 18728 18719 18899 18909
subst 18717 18719 18578 18725 18910
* 18712 293
* 18715 571
= 18913 18900
refl 18912
law 18915
subst 18914 293 2892 3159 18916
* 1 571
= 18571 18918
= 18570 1
+ 64 18560
+ 18921 17
+ 13913 18581
+ 18923 1
+ 13913 18609
= 18924 18925
spec 18704 18560 18705
spec 18926 17 18927
= 18570 5770
= 18569 1
* 1 18619
* 5 25
+ 13913 59
= 18932 18933
spec 73 5 3053
spec 18934 18559 18935
= 18569 59
= 1944 1
= 1944 42
spec 7647 17 7648
refl 455
law 18941
subst 18939 358 18559 18940 18942
subst 18938 18626 18619 18635 18943
refl 458
law 18945
subst 18937 455 18619 18944 18946
subst 18930 18931 18921 18936 18947
refl 459
law 18949
subst 18929 458 18921 18948 18950
subst 18920 18922 18712 18928 18951
refl 460
law 18953
subst 18919 459 18712 18952 18954
subst 18710 18912 18713 18917 18955
subst 18710 18713 18578 18911 18956
refl 461
law 18958
subst 18709 460 18578 18957 18959
subst 18574 18579 18568 18708 18960
subst 18573 461 18568 18961 18959
+ 18562 18619
+ 18560 18963
+ 18558 18964
+ 64 18965
+ 17 18966
+ 17 8542
+ 18583 18968
+ 18581 18969
+ 18580 18970
+ 13913 18971
+ 122 18972
= 18973 1
+ 17 18965
+ 64 18975
+ 122 18971
+ 13913 18977
= 18978 18595
= 18977 1
+ 17 18964
+ 18558 18981
+ 122 18970
+ 18580 18983
= 18984 18602
= 18983 1
+ 17 18963
+ 18560 18987
+ 122 18969
+ 18581 18989
= 18990 18609
= 18989 1
+ 18562 18620
+ 122 18968
+ 18583 18994
= 18995 18616
refl 18993
law 18997
subst 18996 18620 18564 18625 18998
+ 122 18616
+ 18583 123
= 19000 19001
spec 6755 18562 6756
spec 19002 18619 19003
subst 18992 18993 18565 18999 19004
refl 18988
law 19006
subst 18991 18987 18565 19005 19007
+ 122 18609
+ 18581 123
= 19009 19010
spec 6755 18560 6756
spec 19011 18963 19012
subst 18986 18988 18566 19008 19013
refl 18982
law 19015
subst 18985 18981 18566 19014 19016
+ 122 18602
+ 18580 123
= 19018 19019
spec 6755 18558 6756
spec 19020 18964 19021
subst 18980 18982 18567 19017 19022
refl 18976
law 19024
subst 18979 18975 18567 19023 19025
+ 122 18595
+ 13913 123
= 19027 19028
spec 6755 64 6756
spec 19029 18965 19030
subst 18974 18976 18568 19026 19031
= 18556 123
= 18555 1
+ 1 1395
+ 51 19035
* 19036 18619
+ 5 9025
+ 51 19038
* 19039 18968
= 19040 1
+ 18558 18737
+ 64 19042
+ 18619 19043
+ 18580 18739
+ 13913 19045
+ 18968 19046
= 19047 1
+ 18562 18559
+ 18560 19049
+ 18558 19050
+ 64 19051
+ 5 19052
+ 18583 8542
+ 18581 19054
+ 18580 19055
+ 13913 19056
+ 17 19057
= 19058 1
+ 5 19051
+ 64 19060
+ 17 19056
+ 13913 19062
= 19063 18595
= 19062 1
+ 5 19050
+ 18558 19066
+ 17 19055
+ 18580 19068
= 19069 18602
= 19068 1
+ 5 19049
+ 18560 19072
+ 17 19054
+ 18581 19074
= 19075 18609
+ 17 18616
+ 18583 25
= 19077 19078
spec 3655 18562 3656
spec 19079 18559 19080
refl 19073
law 19082
subst 19076 19072 18963 19081 19083
+ 17 18609
+ 18581 25
= 19085 19086
spec 3655 18560 3656
spec 19087 19049 19088
subst 19071 19073 18964 19084 19089
refl 19067
law 19091
subst 19070 19066 18964 19090 19092
+ 17 18602
+ 18580 25
= 19094 19095
spec 3655 18558 3656
spec 19096 19050 19097
subst 19065 19067 18965 19093 19098
refl 19061
law 19100
subst 19064 19060 18965 19099 19101
+ 17 18595
+ 13913 25
= 19103 19104
spec 3655 64 3656
spec 19105 19051 19106
subst 19059 19061 18966 19102 19107
+ 18559 19043
+ 5 19109
+ 8542 19046
+ 17 19111
= 19112 25
= 19111 1
+ 18559 19042
+ 64 19115
+ 8542 19045
+ 13913 19117
= 19118 18595
= 19117 1
+ 18559 18737
+ 18558 19121
+ 8542 18739
+ 18580 19123
= 19124 18602
= 19123 1
+ 18559 18562
+ 18560 19127
+ 8542 18583
+ 18581 19129
= 19130 18609
spec 18633 18562 18634
refl 19128
law 19133
subst 19131 19127 19049 19132 19134
+ 8542 18609
+ 18581 18631
= 19136 19137
+ 17824 8
+ 17824 1
+ 5 19140
= 19139 19141
all 19142
spec 34 18559 2414
spec 19143 18560 19144
spec 19138 18562 19145
subst 19126 19128 19050 19135 19146
refl 19122
law 19148
subst 19125 19121 19050 19147 19149
+ 8542 18602
+ 18580 18631
= 19151 19152
spec 19143 18558 19144
spec 19153 18737 19154
subst 19120 19122 19051 19150 19155
refl 19116
law 19157
subst 19119 19115 19051 19156 19158
+ 8542 18595
+ 13913 18631
= 19160 19161
spec 19143 64 19144
spec 19162 19042 19163
subst 19114 19116 19052 19159 19164
refl 19110
law 19166
subst 19113 19109 19052 19165 19167
+ 18968 1
+ 17 18631
= 19169 19170
spec 3762 18559 3763
spec 19171 19043 19172
subst 19048 19110 19053 19168 19173
subst 19048 19053 18966 19108 19174
* 51 18619
* 19035 18619
+ 19176 19177
* 51 18968
* 19038 18968
+ 19179 19180
= 19181 1
+ 18619 19177
+ 18968 19180
= 19184 19169
= 19180 1
+ 18558 18562
+ 18921 19187
+ 18580 18583
+ 18923 19189
= 19190 1
+ 18560 19187
+ 64 19192
+ 18581 19189
+ 13913 19194
= 19195 18595
+ 18581 18602
+ 18580 18609
= 19197 19198
+ 18669 1
+ 5 19200
= 18672 19201
all 19202
spec 34 18560 2414
spec 19203 18558 19204
spec 19199 18562 19205
refl 19193
law 19207
subst 19196 19192 19042 19206 19208
spec 18926 19187 18927
subst 19191 19193 19043 19209 19210
* 1395 18619
+ 18931 19212
* 5 18968
* 9025 18968
+ 19214 19215
= 19216 1
+ 18921 19212
+ 18923 19215
= 19219 18924
= 19215 1
* 1395 5
* 1395 18559
+ 19222 19223
* 9025 17
* 9025 8542
+ 19225 19226
= 19227 1
+ 18558 19223
+ 18580 19226
= 19230 18602
= 19226 1
* 122 18559
* 1 19233
* 137 8542
* 5 19235
= 19236 59
= 19235 1
* 358 122
* 1943 137
= 19240 7646
refl 19239
law 19242
subst 19241 358 18559 18940 19243
= 1 19240
* 1943 1
* 137 248
= 19246 19247
spec 10782 17 10783
spec 19248 122 19249
subst 19245 19239 19233 19250 19243
subst 19238 19239 18792 19244 19251
subst 19238 18792 18561 18803 19252
refl 19234
law 19254
subst 19237 19233 18561 19253 19255
spec 10767 18559 10769
subst 19232 19234 18562 19256 19257
refl 19229
law 19259
subst 19231 19223 18562 19258 19260
+ 1 19226
= 19227 19262
= 19225 1
* 1 158
* 5 156
= 19266 59
refl 19265
law 19268
subst 19267 158 13276 14722 19269
spec 10767 5 10769
subst 19264 19265 18558 19270 19271
refl 19224
law 19273
subst 19263 19222 18558 19272 19274
subst 19228 19229 19187 19261 19275
* 9025 25
+ 19225 10765
= 19277 19278
* 9003 8
* 9003 5
* 9003 1
+ 19281 19282
= 19280 19283
all 19284
spec 74 1395 2414
spec 19285 5 19286
spec 19279 18559 19287
subst 19221 19224 19187 19276 19288
refl 19218
law 19290
subst 19220 19212 19187 19289 19291
+ 1 19215
= 19216 19293
refl 19213
law 19295
subst 19294 18931 18921 18936 19296
subst 19217 19218 19188 19292 19297
* 19038 1
+ 59 10765
= 19299 19300
spec 79 1395 18055
spec 19301 18619 19302
subst 19186 19213 19188 19298 19303
subst 19186 19188 19043 19211 19304
refl 19183
law 19306
subst 19185 19177 19043 19305 19307
+ 1 19180
= 19181 19309
= 19179 1
* 51 18559
+ 1100 19312
* 51 8542
+ 3677 19314
= 19315 1
+ 5 19312
+ 17 19314
= 19318 25
spec 56 18559 2414
refl 19317
law 19321
subst 19319 19312 18559 19320 19322
+ 1 19314
= 19315 19324
refl 19313
law 19326
subst 19325 1100 5 3683 19327
subst 19316 19317 18619 19323 19328
* 51 25
+ 3677 55
= 19330 19331
spec 3083 5 3084
spec 19332 18559 19333
subst 19311 19313 18619 19329 19334
refl 19178
law 19336
subst 19310 19176 18619 19335 19337
subst 19182 19183 19044 19308 19338
* 19039 1
+ 55 19299
= 19340 19341
spec 2978 19035 2979
spec 19342 18619 19343
subst 19041 19178 19044 19339 19344
subst 19041 19044 18966 19175 19345
* 19036 455
* 19039 1944
= 19348 19340
refl 19347
law 19350
subst 19349 455 18619 18944 19351
* 1 1944
= 18555 19353
= 676 1
+ 19035 51
+ 19038 51
= 19357 1
+ 51 1395
+ 1 19359
spec 2929 1395 2931
+ 1395 51
+ 1 19362
+ 9025 51
+ 5 19364
= 19365 8
+ 9025 1
+ 1 9025
= 19367 19368
spec 15 1395 2414
spec 19369 51 19370
refl 19363
law 19372
subst 19366 19362 19359 19371 19373
+ 19038 1
+ 5 19367
= 19375 19376
spec 22 1395 2946
spec 19377 51 19378
subst 19358 19363 19360 19374 19379
subst 19358 19360 19036 19361 19380
s 19035
= 1 19357
+ 19035 0
s 19384
+ 19038 0
s 19386
= 19387 203
add0 19035
law 19389
refl 19385
law 19391
subst 19388 19384 19035 19390 19392
addS 19035 0
law 19394
subst 19358 19385 19382 19393 19395
refl 19356
law 19397
subst 19383 19356 19382 19396 19398
= 676 203
= 578 1
* 2892 1
* 2908 5
= 19403 1
+ 55 248
+ 1100 1915
= 19406 1
+ 1 248
+ 5 1915
= 19409 8
refl 19408
law 19411
subst 19410 248 1395 7649 19412
+ 1 1915
= 19406 19414
refl 19405
law 19416
subst 19415 55 1 2963 19417
subst 19407 19408 19035 19413 19418
spec 14878 1 14879
subst 19404 19405 19035 19419 19420
= 578 64
refl 298
law 19423
subst 19422 293 2892 3159 19424
subst 19401 19402 19035 19421 19425
refl 454
law 19427
subst 19400 298 19035 19426 19428
subst 19355 19382 19356 19399 19429
subst 19355 19356 19036 19381 19430
refl 456
law 19432
subst 19354 454 19036 19431 19433
subst 19034 19347 19037 19352 19434
subst 19034 19037 18966 19346 19435
refl 457
law 19437
subst 19033 456 18966 19436 19438
subst 18557 18967 18568 19032 19439
subst 18557 18568 461 18962 19440
gen 19441
gen 19442
gen 19443
gen 19444
mp 466 18554 19445
intro 19446
imp 433 17377
all 19448
imp 19449 89
all 19450
imp 19451 89
imp 214 19452
all 19453
spec 19453 1 2414
mp 102 19455 14630
intro 19456
imp 297 17377
all 19458
imp 19459 89
all 19460
imp 19461 89
imp 389 19462
imp 19453 19463
all 19464
= 7 0
imp 19466 89
all 19467
imp 19468 89
imp 19469 444
all 19470
imp 19471 89
all 19472
imp 19473 89
imp 107 19474
ind 19453
s 7348
* 19477 1
* 313 0
s 19479
= 19478 19480
imp 19481 89
all 19482
imp 19483 89
imp 19469 19484
all 19485
spec 19472 0 2414
imp 107 196
imp 1118 19488
spec 6199 0 6200
spec 19489 1 19490
mp 19469 19491 2414
mp 107 19492 3241
mp 190 15457 19493
intro 19494
dne 19495
intro 19496
gen 19497
mp 19486 19487 19498
intro 19499
intro 19500
mp 19475 19476 19501
spec 16616 5 16617
mp 112 19503 16619
mp 389 19504 2414
mp 214 2414 19505
* 16103 17
s 19507
= 17387 19508
imp 19509 89
all 19510
imp 19511 89
imp 8361 19512
all 19513
imp 19514 89
all 19515
imp 19516 89
* 394 5
= 19518 17571
imp 19519 89
all 19520
imp 19521 89
imp 19522 89
all 19523
* 524 5
= 19525 17582
imp 19526 89
all 19527
imp 19528 89
imp 19529 89
all 19530
imp 19531 89
imp 1785 19532
imp 6351 19533
imp 16101 19534
imp 1578 19535
imp 7339 16147
imp 239 19537
all 19538
* 695 5
s 17607
= 19540 19541
imp 19542 89
all 19543
imp 19544 89
imp 19545 89
all 19546
imp 19547 89
imp 389 19548
imp 16228 19549
imp 19539 19550
imp 4634 19551
all 19552
= 59 700
imp 19554 89
all 19555
imp 19556 89
imp 373 19557
imp 239 19558
all 19559
* 1156 5
* 13122 1
s 19562
= 19561 19563
imp 19564 89
all 19565
imp 19566 89
imp 19567 89
all 19568
imp 19569 89
imp 389 19570
imp 385 19571
imp 19560 19572
imp 4689 19573
all 19574
all 19575
spec 410 122 2414
spec 19576 17 19577
spec 19553 17 19578
spec 19536 5 19579
mp 369 19580 2414
mp 381 19581 2414
mp 6347 19582 6394
mp 1178 19583 2414
* 17712 17
s 19585
= 17740 19586
imp 19587 89
all 19588
imp 19589 89
imp 8376 19590
all 19591
imp 19592 89
all 19593
imp 19594 89
= 7 1227
imp 19596 89
all 19597
imp 19598 89
* 16371 1
* 16402 17
s 19601
= 19600 19602
imp 19603 89
all 19604
imp 19605 89
imp 19599 19606
all 19607
imp 19608 89
all 19609
imp 19610 89
* 137 19586
+ 19612 17
* 17712 19613
s 19614
= 17740 19615
imp 19616 89
all 19617
imp 19618 89
imp 8376 19619
all 19620
* 17 17571
+ 19622 1
spec 19609 19623 2414
* 1156 1
= 19625 5
imp 19626 89
all 19627
imp 19628 89
s 17816
* 17436 19630
* 122 19630
+ 19632 5
* 16103 19633
s 19634
= 1 19615
* 17712 1
s 19637
* 137 19638
+ 19639 1
* 17712 19640
s 19641
* 17714 19638
= 19642 19643
* 16402 1
s 19645
* 5 19646
+ 19647 1
* 16402 19648
s 19649
* 16402 5
s 19651
* 19652 19646
= 19650 19653
all 19654
spec 421 16103 2414
spec 19655 122 19656
spec 19644 5 19657
refl 19635
law 19659
subst 19636 19635 19631 19658 19660
imp 2435 89
* 17714 19586
= 17740 19663
imp 19664 89
all 19665
imp 19666 89
* 16402 374
s 19668
= 19625 19669
imp 19670 89
all 19671
imp 19672 89
* 19669 5
= 19625 19674
imp 19675 89
all 19676
imp 19677 89
imp 19673 19678
= 17664 17
imp 19680 89
all 19681
imp 19682 89
= 17664 69
imp 19684 89
all 19685
imp 19686 89
imp 19683 19687
all 19688
* 203 522
s 19690
spec 259 19691 2414
spec 19689 17436 19692
spec 19679 19630 19693
= 19600 19669
imp 19695 89
all 19696
imp 19697 89
imp 4651 19698
spec 19699 1 2414
spec 219 137 14325
spec 261 137 3217
mp 8376 19702 2414
mp 15554 19701 19703
mp 19662 19704 2414
mp 1952 19700 19705
mp 17744 19694 19706
mp 19667 2414 19707
intro 19708
* 16402 122
s 19710
* 19669 19711
= 19600 19712
imp 19713 89
all 19714
imp 19715 89
subst 827 1 137 2414 3478
* 1227 700
s 19718
* 19719 1
= 19720 5
imp 19721 89
all 19722
imp 19723 89
* 19630 17436
= 1 19663
* 17714 1
* 1 17714
= 19727 19728
spec 66 17436 2414
spec 19729 19630 19730
refl 19631
law 19732
subst 19726 19631 19725 19731 19733
* 13092 1
= 19735 19586
imp 19736 89
all 19737
imp 19738 89
= 19720 19711
imp 19740 89
all 19741
imp 19742 89
* 19711 5
= 19720 19744
imp 19745 89
all 19746
imp 19747 89
imp 19743 19748
* 7434 1161
s 19750
* 19751 1
= 19752 17
imp 19753 89
all 19754
imp 19755 89
= 19752 69
imp 19757 89
all 19758
imp 19759 89
imp 19756 19760
all 19761
spec 259 13063 2414
spec 19762 19630 19763
spec 19749 17436 19764
* 13063 17
= 19766 19630
spec 19737 17 2414
mp 19767 19768 2414
intro 19769
mp 19739 19765 19770
subst 19724 19725 19631 19734 19771
subst 19716 137 1 19717 19772
mp 19667 2414 19773
intro 19774
mp 19662 19709 19775
intro 19776
dne 19777
subst 19629 19631 19635 19661 19778
intro 19779
gen 19780
mp 19621 19624 19781
intro 19782
mp 19611 2414 19783
intro 19784
gen 19785
mp 19521 2414 19786
intro 19787
dne 19788
mp 19595 2414 19789
intro 19790
gen 19791
mp 19524 19584 19792
intro 19793
dne 19794
mp 19517 2414 19795
intro 19796
gen 19797
mp 19451 19506 19798
intro 19799
dne 19800
intro 19801
intro 19802
gen 19803
mp 19465 19502 19804
mp 19454 19457 19805
intro 19806
intro 19807
gen 19808
gen 19809
mp 453 19447 19810
intro 19811
* 17 14678
+ 19813 5
* 122 19814
s 19815
= 19816 1
* 5 985
* 1 19818
+ 3814 13913
+ 19819 19820
+ 51 19821
s 358
* 19823 14678
= 1 19824
= 19824 1
+ 51 13913
+ 51 3814
* 19827 19828
+ 51 18559
* 19830 14712
= 19831 1
+ 19819 13913
+ 19828 19833
* 5 18561
+ 19835 18559
+ 14712 19836
= 19837 1
+ 3814 19833
+ 51 19839
+ 13276 19836
+ 51 19841
= 19842 226
+ 19835 1
+ 13276 19844
+ 13276 1
+ 19835 19846
= 19845 19847
+ 12221 8
+ 5 14716
= 19849 19850
all 19851
spec 34 3814 2414
spec 19852 19819 19853
spec 19848 13913 19854
refl 19840
law 19856
subst 19843 19839 19821 19855 19857
+ 14712 1
+ 51 19846
= 19859 19860
spec 3021 3814 3022
spec 19861 19833 19862
subst 19838 19840 19822 19858 19863
* 51 19828
* 13913 19828
+ 19865 19866
* 51 14712
* 18559 14712
+ 19868 19869
= 19870 1
+ 19828 19866
+ 14712 19869
= 19873 19859
= 19869 1
+ 13913 19819
+ 18559 1
+ 1 18559
= 19877 19878
spec 15 13913 2414
spec 19879 19819 19880
* 13913 3814
+ 18861 19882
* 18559 51
* 18559 13276
+ 19884 19885
= 19886 1
+ 13913 19882
+ 18559 19885
= 19889 19877
= 19885 1
* 1 985
* 5 19892
* 5 13955
* 17 19894
= 19895 1
* 64 985
spec 18870 985 18871
* 59 985
* 69 13955
* 1 13955
= 19900 19901
refl 19899
law 19903
subst 19902 59 64 13917 19904
= 1 19900
* 158 1
* 122 59
= 19907 19908
all 19909
spec 86 5 2414
spec 19910 1 19911
spec 84 985 19912
subst 19906 19899 19893 19913 19904
subst 19896 19899 19897 19905 19914
subst 19896 19897 19819 19898 19915
* 17 3814
* 5 19917
* 122 13276
* 17 19919
= 19920 70
= 19919 1
* 3814 17
* 13276 1
* 5 248
= 19924 19925
spec 85 17 10768
spec 19926 17 19927
* 70 17
* 158 122
= 19930 1395
refl 19929
law 19932
subst 19931 70 3814 6667 19933
= 1 19930
spec 18800 1 18801
spec 19909 17 19936
subst 19935 19929 19917 19937 19933
subst 19922 19929 19923 19934 19938
subst 19922 19923 19892 19928 19939
refl 19918
law 19941
subst 19921 19917 19892 19940 19942
* 17 248
= 18888 19944
spec 19910 17 19911
spec 19945 3814 19946
subst 19891 19918 19893 19943 19947
subst 19891 19893 19819 19916 19948
refl 19888
law 19950
subst 19890 19882 19819 19949 19951
+ 1 19885
= 19886 19953
spec 53 13913 2414
refl 19883
law 19956
subst 19954 18861 13913 19955 19957
subst 19887 19888 19876 19952 19958
* 18559 226
+ 19884 18888
= 19960 19961
* 8542 8
* 8542 5
+ 19964 18797
= 19963 19965
all 19966
spec 74 13913 2414
spec 19967 51 19968
spec 19962 3814 19969
subst 19875 19883 19876 19959 19970
subst 19875 19876 19833 19881 19971
refl 19872
law 19973
subst 19874 19866 19833 19972 19974
+ 1 19869
= 19870 19976
= 19868 1
* 51 3814
+ 855 19979
* 51 13276
+ 855 19981
= 19982 1
+ 51 19979
+ 51 19981
= 19985 226
spec 56 3814 2414
refl 19984
law 19988
subst 19986 19979 3814 19987 19989
+ 1 19981
= 19982 19991
refl 19980
law 19993
subst 19992 855 51 3067 19994
subst 19983 19984 19828 19990 19995
spec 3079 3814 3085
subst 19978 19980 19828 19996 19997
refl 19867
law 19999
subst 19977 19865 19828 19998 20000
subst 19871 19872 19834 19975 20001
* 19830 1
+ 55 18888
= 20003 20004
spec 2978 13913 2979
spec 20005 19828 20006
subst 19832 19867 19834 20002 20007
subst 19832 19834 19822 19864 20008
* 19827 412
* 19830 14678
= 20011 20003
= 14678 1
+ 3814 51
+ 1 13276
= 19846 20015
spec 15 3814 2414
spec 20016 51 20017
s 3814
= 1 14715
= 14715 1
+ 3814 0
s 20022
= 14732 203
add0 3814
law 20025
refl 20023
law 20027
subst 20024 20022 3814 20026 20028
addS 3814 0
law 20030
subst 20021 20023 20019 20029 20031
refl 20014
law 20033
subst 20020 20014 20019 20032 20034
= 14678 203
refl 412
law 20037
subst 20036 70 3814 6667 20038
subst 20013 20019 20014 20035 20039
subst 20013 20014 19828 20018 20040
refl 20010
law 20042
subst 20012 412 19828 20041 20043
* 1 14678
= 19824 20045
= 19823 1
+ 13913 51
spec 19879 51 19880
s 13913
+ 18559 51
= 1 20051
= 20051 1
+ 13913 0
s 20054
+ 18559 0
s 20056
= 20057 203
add0 13913
law 20059
refl 20055
law 20061
subst 20058 20054 13913 20060 20062
addS 13913 0
law 20064
subst 20053 20055 20050 20063 20065
refl 20048
law 20067
subst 20052 20048 20050 20066 20068
= 19823 203
spec 6665 5 6666
refl 417
law 20072
subst 20070 69 13913 20071 20073
subst 20047 20050 20048 20069 20074
subst 20047 20048 19827 20049 20075
refl 418
law 20077
subst 20046 417 19827 20076 20078
subst 19826 20010 19829 20044 20079
subst 19826 19829 19822 20009 20080
subst 19825 418 19822 20081 20078
+ 19821 51
+ 13276 18559
+ 19835 20084
+ 20085 51
= 20086 1
+ 51 19820
+ 19819 20088
+ 19835 226
+ 51 19844
= 20090 20091
* 17 18582
+ 20093 8
+ 20093 1
+ 5 20095
= 20094 20096
all 20097
spec 34 19819 2414
spec 20098 51 20099
spec 20092 19820 20100
+ 19820 51
+ 19819 20102
+ 20084 51
+ 19835 20104
= 20105 19844
= 20104 1
+ 3814 19827
+ 13276 226
= 20109 19860
spec 19852 51 19853
spec 20110 13913 20111
+ 3814 20048
+ 13276 20051
= 20114 19846
refl 20113
law 20116
subst 20115 20048 19827 20049 20117
+ 20084 1
+ 13276 19877
= 20119 20120
+ 12221 5
+ 20122 1
= 20123 19849
all 20124
spec 23 3814 2414
spec 20125 13913 20126
spec 20121 51 20127
subst 20107 20113 20108 20118 20128
subst 20107 20108 20088 20112 20129
refl 20103
law 20131
subst 20106 20102 20088 20130 20132
+ 20085 1
+ 19835 20119
= 20134 20135
+ 20093 5
+ 20137 1
= 20138 20094
all 20139
spec 23 19819 2414
spec 20140 19820 20141
spec 20136 51 20142
subst 20087 20103 20089 20133 20143
subst 20087 20089 19822 20101 20144
s 19821
= 1 20086
+ 19821 0
s 20148
+ 20085 0
s 20150
= 20151 203
add0 19821
law 20153
refl 20149
law 20155
subst 20152 20148 19821 20154 20156
addS 19821 0
law 20158
subst 20087 20149 20146 20157 20159
refl 20083
law 20161
subst 20147 20083 20146 20160 20162
= 19816 203
= 19815 1
* 1 13913
+ 20166 5
+ 1 20167
* 17 20168
* 5 18559
+ 20170 17
+ 5 20171
* 122 20172
= 20173 1
* 17 20167
+ 70 20175
* 122 20171
+ 158 20177
= 20178 1
+ 3814 20175
+ 13276 20177
= 20181 19846
= 20177 1
* 17 20166
+ 20184 69
* 122 20170
+ 20186 358
= 20187 1
+ 19819 69
+ 19835 358
= 20190 19844
refl 20189
law 20192
subst 20191 69 13913 20071 20193
+ 1 358
= 20187 20195
= 20186 1
* 17 13913
* 1 20198
* 5 19233
= 20200 59
= 19233 1
* 13913 17
spec 19945 17 19946
* 69 17
= 19239 1395
refl 20205
law 20207
subst 20206 69 13913 20071 20208
= 1 19239
* 358 1
* 122 70
= 20211 20212
spec 18800 5 18801
spec 20213 17 20214
subst 20210 20205 20198 20215 20208
subst 20202 20205 20203 20209 20216
subst 20202 20203 19818 20204 20217
refl 20199
law 20219
subst 20201 20198 19818 20218 20220
* 3814 13913
spec 19926 13913 19927
* 70 13913
* 158 18559
= 20225 18560
refl 20224
law 20227
subst 20226 70 3814 6667 20228
= 1 20225
spec 19909 13913 19936
subst 20230 20224 20184 20231 20228
subst 20197 20224 20222 20229 20232
subst 20197 20222 20199 20223 20233
subst 20197 20199 19819 20221 20234
refl 20185
law 20236
subst 20196 20184 19819 20235 20237
subst 20188 20189 19833 20194 20238
+ 20170 1
* 122 20240
+ 20186 248
= 20241 20242
spec 18770 20166 18771
spec 20243 5 20244
subst 20183 20185 19833 20239 20245
refl 20180
law 20247
subst 20182 20175 19833 20246 20248
+ 1 20177
= 20178 20250
refl 20176
law 20252
subst 20251 70 3814 6667 20253
subst 20179 20180 19839 20249 20254
spec 18770 1 18771
spec 17998 20167 20256
subst 20174 20176 19839 20255 20257
subst 20174 19839 19821 19855 20258
= 19815 248
= 19814 1
+ 20167 1
+ 20171 5
= 20263 1
+ 20166 13
+ 20170 8
+ 5 20240
= 20266 20267
* 17 8542
+ 20269 8
+ 20269 1
+ 5 20271
= 20270 20272
all 20273
spec 34 20166 2414
spec 20274 1 20275
spec 20268 5 20276
+ 20166 8
+ 20170 18
= 20279 20240
refl 20278
law 20281
subst 20280 8 13 7706 20282
+ 20171 1
+ 20170 25
= 20284 20285
+ 20269 5
+ 20287 1
= 20288 20270
all 20289
spec 23 20166 2414
spec 20290 5 20291
spec 20286 1 20292
subst 20264 20278 20265 20283 20293
subst 20264 20265 20168 20277 20294
= 19814 13
= 19813 1
* 5 19828
* 17 14712
= 20299 1
+ 5 20166
spec 3711 20166 3712
* 5 3814
+ 2521 20303
* 17 13276
+ 17985 20305
= 20306 1
+ 5 20303
+ 17 20305
= 20309 25
= 20305 1
* 64 17
spec 18870 17 18871
* 59 17
* 69 122
= 20315 1395
refl 20314
law 20317
subst 20316 59 64 13917 20318
= 1 20315
spec 84 17 19912
subst 20320 20314 20303 20321 20318
subst 20311 20314 20312 20319 20322
subst 20311 20312 20166 20313 20323
refl 20308
law 20325
subst 20310 20303 20166 20324 20326
+ 1 20305
= 20306 20328
refl 20304
law 20330
subst 20329 2521 5 10578 20331
subst 20307 20308 20301 20327 20332
spec 18014 3814 18015
subst 20300 20304 20301 20333 20334
subst 20300 20301 20167 20302 20335
= 19813 70
refl 413
law 20338
subst 20337 412 19828 20041 20339
subst 20297 20298 20167 20336 20340
refl 414
law 20342
subst 20296 413 20167 20341 20343
subst 20261 20262 20168 20295 20344
refl 415
law 20346
subst 20260 414 20168 20345 20347
subst 20165 20169 19821 20259 20348
refl 416
law 20350
subst 20164 415 19821 20349 20351
subst 19817 20146 20083 20163 20352
subst 19817 20083 19822 20145 20353
subst 19817 19822 418 20082 20354
gen 20355
gen 20356
gen 20357
mp 422 19812 20358
intro 20359
* 12447 5
* 13063 1
s 20362
= 20361 20363
imp 20364 89
all 20365
imp 20366 89
imp 20367 89
all 20368
imp 20369 89
= 58 374
imp 20371 89
all 20372
spec 16100 203 2414
spec 230 1 2414
mp 230 20374 20375
spec 6195 122 6201
+ 203 5
= 20378 17
spec 431 5 2414
+ 6 17
= 20381 1
+ 51 13
+ 178 5
= 1 20384
= 20384 1
+ 3638 5
= 20387 1
+ 51 18
= 20389 226
refl 2928
law 20391
subst 20390 8 13 7706 20392
spec 3663 1 3664
subst 20388 2928 20383 20393 20394
= 20384 13
refl 7
law 20397
subst 20396 6 2974 3731 20398
subst 20386 3019 20383 20395 20399
subst 20385 7 20383 20400 20398
+ 226 5
spec 3020 5 15108
= 20381 42
refl 20378
law 20405
subst 20404 203 226 3122 20406
subst 20382 20402 20383 20403 20407
subst 20382 20383 7 20401 20408
subst 20382 7 17 2414 20409
mp 20379 20380 20410
intro 20411
mp 433 20377 20412
mp 8582 20413 2414
mp 1785 20376 20414
* 16250 5
s 19735
= 20416 20417
imp 20418 89
all 20419
imp 20420 89
imp 20421 89
all 20422
imp 20423 89
* 12447 1
* 12446 12446
* 12446 20426
s 20427
= 20425 20428
imp 20429 89
all 20430
= 226 12446
imp 20432 89
all 20433
imp 20434 89
spec 356 390 2414
= 226 578
imp 20437 89
all 20438
imp 20439 89
imp 239 20440
imp 4395 20441
spec 246 178 2414
spec 20442 374 20443
mp 4391 20444 17549
mp 4634 20445 2414
mp 20435 20436 20446
* 573 700
s 20448
* 20449 5
s 19720
= 20450 20451
imp 20452 89
all 20453
imp 20454 89
imp 20455 89
all 20456
imp 20457 89
* 571 16249
* 14264 20459
+ 20460 5
* 16250 20461
= 20462 20417
imp 20463 89
all 20464
imp 20465 89
* 293 12446
* 2696 20467
+ 20468 1
spec 20456 20469 2414
* 12447 20469
* 13063 20468
s 20472
= 20471 20473
spec 20464 20468 2414
= 20462 1
* 12447 20468
+ 20477 20425
* 16250 20460
+ 20479 20416
= 20480 1
+ 20477 20428
* 16249 16249
* 16249 20483
s 20484
+ 20479 20485
= 20486 1
* 523 20468
s 20488
+ 20477 20489
* 13001 20460
s 20491
+ 20479 20492
= 20493 1
+ 12447 523
* 20495 20468
s 20496
+ 16250 13001
* 20498 20460
s 20499
* 1 20460
s 20501
= 20500 20502
= 1 13092
= 13092 1
+ 293 178
* 20506 522
s 20507
+ 571 293
* 20509 529
s 20510
= 20511 1
+ 12446 523
s 20513
= 1 20498
+ 16250 1
+ 16249 1
s 20517
= 20516 20518
spec 11 12446 2414
spec 20519 523 20520
refl 20495
law 20522
subst 20515 20495 20514 20521 20523
= 20511 203
* 20509 1
+ 581 298
= 20526 20527
+ 573 5
* 20529 1
+ 16836 59
= 20530 20531
all 20532
spec 80 293 2414
spec 20533 178 20534
spec 20528 522 20535
refl 20508
law 20537
subst 20525 20507 20513 20536 20538
subst 20512 20514 20495 20524 20539
s 5694
= 13092 20541
+ 293 17
s 20543
= 1 20509
addS 293 17
law 20546
refl 20506
law 20548
subst 20545 20506 20544 20547 20549
= 573 203
+ 571 122
= 1 20552
refl 20543
law 20554
subst 20553 20543 137 2414 20555
refl 571
law 20557
subst 20551 137 20543 20556 20558
subst 18142 20544 20506 20550 20559
refl 13063
law 20561
subst 20542 571 20506 20560 20562
subst 20505 20508 20495 20540 20563
subst 20504 13063 20495 20564 20562
refl 20497
law 20566
subst 20503 20495 13063 20565 20567
+ 20477 20488
s 20569
+ 20479 20491
s 20571
= 20572 203
= 1 20499
* 20498 1
* 16250 1
* 13001 1
+ 20576 20577
= 20575 20578
+ 20449 5
* 20580 1
* 20449 1
+ 20582 59
= 20581 20583
all 20584
spec 80 12447 2414
spec 20585 523 20586
spec 20579 20468 20587
refl 20496
law 20589
subst 20574 20496 20569 20588 20590
refl 20570
law 20592
subst 20573 20569 20496 20591 20593
addS 20477 20488
law 20595
subst 20494 20570 20497 20594 20596
subst 20494 20497 20473 20568 20597
+ 20479 203
= 20486 20599
= 1 20491
= 20491 1
* 178 2696
* 522 20467
* 20603 20604
* 529 20459
* 1 20606
= 20607 20484
* 293 14264
= 1 20609
= 20609 1
* 293 7360
* 571 14255
= 20613 581
refl 20612
law 20615
subst 20614 7360 522 2414 20616
+ 20170 13276
+ 13913 20618
+ 5 20619
= 1 20613
= 20613 1
+ 5 13913
* 2892 20623
* 2908 18563
= 20625 1
+ 20623 20618
+ 18563 1
+ 17 19877
= 20628 20629
spec 3762 13913 3763
spec 20630 20618 20631
* 51 20623
* 122 20623
+ 20633 20634
* 51 18563
* 137 18563
+ 20636 20637
= 20638 1
+ 20623 20634
+ 18563 20637
= 20641 20628
= 20637 1
+ 13276 20170
spec 14718 20170 14719
* 122 13913
+ 158 20646
* 137 18559
+ 156 20648
= 20649 1
+ 13276 20646
+ 12221 20648
= 20652 14716
= 20648 1
* 5 358
* 17 1943
= 20656 70
refl 20655
law 20658
subst 20657 358 18559 18940 20659
* 13276 17
* 12221 1
* 17 1917
= 20662 20663
spec 19910 122 19911
spec 20664 17 20665
* 158 17
* 156 122
= 20668 1395
refl 20667
law 20670
subst 20669 158 13276 14722 20671
= 1 20668
* 156 1
* 137 70
= 20674 20675
spec 10782 5 10783
spec 20676 17 20677
subst 20673 20667 20646 20678 20671
subst 20654 20667 20661 20672 20679
subst 20654 20661 20655 20666 20680
subst 20654 20655 20170 20660 20681
refl 20651
law 20683
subst 20653 20646 20170 20682 20684
+ 1 20648
= 20649 20686
refl 20647
law 20688
subst 20687 158 13276 14722 20689
subst 20650 20651 20644 20685 20690
* 137 25
+ 156 1917
= 20692 20693
* 374 8
+ 1997 2000
= 20695 20696
all 20697
spec 74 122 2414
spec 20698 5 20699
spec 20694 13913 20700
subst 20643 20647 20644 20691 20701
subst 20643 20644 20618 20645 20702
refl 20640
law 20704
subst 20642 20634 20618 20703 20705
+ 1 20637
= 20638 20707
= 20636 1
* 51 13913
+ 1100 20710
+ 3677 19312
= 20712 1
+ 5 20710
+ 17 19312
= 20715 25
spec 56 13913 2414
refl 20714
law 20718
subst 20716 20710 13913 20717 20719
+ 1 19312
= 20712 20721
refl 20711
law 20723
subst 20722 1100 5 3683 20724
subst 20713 20714 20623 20720 20725
spec 19332 13913 19333
subst 20709 20711 20623 20726 20727
refl 20635
law 20729
subst 20708 20633 20623 20728 20730
subst 20639 20640 20627 20706 20731
spec 14878 20623 14879
subst 20626 20635 20627 20732 20733
subst 20626 20627 20620 20632 20734
* 2892 7360
* 2908 14255
= 20737 14876
= 14255 1
* 3638 5
* 2892 17
= 20741 1
+ 1100 69
+ 3677 358
= 20744 1
+ 5 69
+ 17 358
= 20747 25
refl 20746
law 20749
subst 20748 69 13913 20071 20750
= 20744 20195
refl 20743
law 20753
subst 20752 1100 5 3683 20754
subst 20745 20746 20623 20751 20755
= 19402 19405
spec 2978 17 2979
spec 20757 5 20758
subst 20742 20743 20623 20756 20759
= 14255 3814
refl 7360
law 20762
subst 20761 178 3638 10863 20763
subst 20739 20740 20623 20760 20764
refl 20736
law 20766
subst 20738 7360 20623 20765 20767
* 1 14255
= 20613 20769
subst 20770 293 2892 3159 20616
subst 20622 20736 20624 20768 20771
subst 20622 20624 20620 20735 20772
subst 20621 20612 20620 20773 20616
* 3638 14855
+ 17 12221
* 2892 20776
= 20777 1
+ 13913 20170
+ 14855 20779
+ 18559 20269
+ 20776 20781
= 20782 1
+ 13276 20779
+ 5 20784
+ 12221 20781
+ 17 20786
= 20787 25
= 20786 1
+ 13913 20644
+ 12221 20269
+ 18559 20791
= 20792 19877
refl 20790
law 20794
subst 20793 20644 20618 20645 20795
+ 12221 19877
+ 18559 14716
= 20797 20798
+ 1235 8
+ 1235 1
+ 5 20801
= 20800 20802
all 20803
spec 34 13276 2414
spec 20804 13913 20805
spec 20799 20170 20806
subst 20789 20790 20619 20796 20807
refl 20785
law 20809
subst 20788 20784 20619 20808 20810
+ 20776 1
+ 17 14716
= 20812 20813
spec 3762 13276 3763
spec 20814 20779 20815
subst 20783 20785 20620 20811 20816
* 51 14855
* 17 14855
+ 20818 20819
* 51 20776
* 122 20776
+ 20821 20822
= 20823 1
+ 14855 20819
+ 20776 20822
= 20826 20812
= 20822 1
+ 69 20305
* 122 12221
+ 358 20830
= 20831 1
+ 13913 20305
+ 18559 20830
= 20834 19877
= 20830 1
* 13913 122
spec 19945 122 19946
* 358 137
= 20839 7646
refl 20315
law 20841
subst 20840 69 13913 20071 20842
= 1 20839
spec 20213 122 20214
subst 20844 20315 20305 20845 20842
subst 20836 20315 20837 20843 20846
subst 20836 20837 20170 20838 20847
refl 20833
law 20849
subst 20835 20305 20170 20848 20850
+ 1 20830
= 20831 20852
refl 20829
law 20854
subst 20853 69 13913 20071 20855
subst 20832 20833 20779 20851 20856
* 122 25
+ 358 248
= 20858 20859
spec 18770 5 18771
spec 20860 13276 20861
subst 20828 20829 20779 20857 20862
refl 20825
law 20864
subst 20827 20819 20779 20863 20865
+ 1 20822
= 20823 20867
= 20821 1
+ 1100 19981
* 51 12221
+ 3677 20871
= 20872 1
+ 5 19981
+ 17 20871
= 20875 25
spec 56 13276 2414
refl 20874
law 20878
subst 20876 19981 13276 20877 20879
+ 1 20871
= 20872 20881
refl 20870
law 20883
subst 20882 1100 5 3683 20884
subst 20873 20874 14855 20880 20885
spec 19332 13276 19333
subst 20869 20870 14855 20886 20887
refl 20820
law 20889
subst 20868 20818 14855 20888 20890
subst 20824 20825 20780 20866 20891
spec 20757 14855 20758
subst 20778 20820 20780 20892 20893
subst 20778 20780 20620 20817 20894
* 3638 2696
* 2892 14264
= 20897 19402
refl 20896
law 20899
subst 20898 2696 14855 14886 20900
* 1 14264
= 20609 20902
refl 20603
law 20904
subst 20903 178 3638 10863 20905
subst 20611 20896 20775 20901 20906
subst 20611 20775 20620 20895 20907
subst 20611 20620 20612 20774 20908
subst 20611 20612 12446 20617 20909
subst 20610 20603 12446 20910 20905
* 16249 1
= 20912 20484
= 1 20606
= 20606 1
* 522 293
* 20916 12446
* 529 571
* 20918 16249
* 1 16249
= 20919 20920
= 4666 5694
spec 66 522 2414
spec 20922 293 20923
refl 20917
law 20925
subst 20921 20916 12446 20924 20926
= 1 20919
* 20918 1
* 529 581
= 20929 20930
* 4719 1
* 700 59
= 20932 20933
all 20934
spec 86 522 2414
spec 20935 293 20936
spec 20931 12446 20937
subst 20928 20917 20604 20938 20926
subst 20915 20917 20426 20927 20939
refl 20604
law 20941
subst 20914 20604 20426 20940 20942
refl 20427
law 20944
subst 20913 20426 20604 20943 20945
subst 20608 12446 20603 20911 20946
* 14264 1
* 13001 20948
* 20609 4666
= 20949 20950
* 13047 59
* 578 4721
= 20952 20953
all 20954
* 11467 59
* 1368 70
= 20956 20957
all 20958
all 20959
spec 364 178 2414
spec 20960 522 20961
spec 20955 2696 20962
spec 20951 20467 20963
subst 20602 20605 20427 20947 20964
refl 20488
law 20966
subst 20601 20488 20427 20965 20967
refl 20482
law 20969
subst 20600 20427 20488 20968 20970
subst 20487 20490 20473 20598 20971
+ 20479 1
= 20480 20973
refl 20478
law 20975
subst 20974 20425 20428 2414 20976
subst 20481 20482 20473 20972 20977
+ 20460 1
* 16250 20979
+ 20479 20576
= 20980 20981
* 20449 8
+ 20450 20582
= 20983 20984
all 20985
spec 74 12447 2414
spec 20986 20468 20987
spec 20982 1 20988
subst 20476 20478 20473 20978 20989
mp 20474 20475 20990
intro 20991
mp 20466 20470 20992
intro 20993
mp 20458 2414 20994
intro 20995
gen 20996
mp 20431 20447 20997
intro 20998
dne 20999
mp 20424 2414 21000
intro 21001
gen 21002
mp 20373 20415 21003
intro 21004
dne 21005
mp 20370 2414 21006
intro 21007
gen 21008
mp 388 2414 21009
intro 21010
dne 21011
intro 21012
intro 21013
intro 21014
intro 21015
gen 21016
gen 21017
gen 21018
gen 21019
mp 411 20360 21020
intro 21021
* 1943 69
= 21023 1
* 122 83
* 122 69
* 137 21026
= 21027 1
* 122 18869
* 156 158
= 1 21030
spec 20676 70 20677
refl 360
law 21033
subst 21031 360 21029 21032 21034
= 21027 1917
= 21026 1
* 17 158
= 1 21038
= 21038 1
= 21038 70
refl 18869
law 21042
subst 21041 70 3814 6667 21043
subst 21040 20303 20166 20324 21044
subst 21039 18869 20166 21045 21043
* 17 64
= 20646 1
* 1 69
= 20655 59
refl 21049
law 21051
subst 21050 69 13913 20071 21052
* 3814 5
spec 19926 5 19927
* 70 5
= 20667 3814
refl 21056
law 21058
subst 21057 70 3814 6667 21059
= 1 20667
spec 19909 5 19936
subst 21061 21056 21047 21062 21059
subst 21048 21056 21054 21060 21063
subst 21048 21054 21049 21055 21064
subst 21048 21049 20166 21053 21065
= 21026 248
refl 83
law 21068
subst 21067 59 64 13917 21069
subst 21037 21047 20166 21066 21070
subst 21037 20166 18869 21046 21071
refl 21025
law 21073
subst 21036 83 18869 21072 21074
subst 21028 21029 360 21035 21075
spec 19248 59 19249
subst 21024 21025 360 21076 21077
gen 21078
gen 21079
gen 21080
gen 21081
mp 365 21022 21082
intro 21083
* 17 985
s 21085
= 7363 21086
imp 21087 89
all 21088
imp 21089 89
s 59
* 6 21091
= 21092 351
spec 21088 21091 2414
s 64
* 203 21095
* 1 13744
s 21097
= 21096 21098
* 6 5
s 21100
* 12681 21101
= 21102 1
+ 13744 21097
+ 13744 21104
+ 13744 21105
+ 1 21106
+ 1 21107
+ 1 21108
+ 51 21109
+ 51 21110
* 203 14215
s 21112
* 6 865
s 21114
= 1 21115
= 21115 1
+ 21110 51
+ 349 350
+ 349 21119
+ 349 21120
+ 5 21121
+ 5 21122
+ 5 21123
+ 51 21124
+ 21125 51
= 21126 1
+ 21109 51
+ 51 21128
+ 21124 51
+ 51 21130
= 21131 226
= 21130 1
+ 51 21108
+ 1 21134
spec 2929 21108 2931
+ 21108 51
+ 1 21137
+ 21123 51
+ 5 21139
= 21140 8
= 21139 1
+ 51 21107
+ 1 21143
spec 2929 21107 2931
+ 21107 51
+ 1 21146
+ 21122 51
+ 5 21148
= 21149 8
= 21148 1
+ 51 21106
+ 1 21152
spec 2929 21106 2931
+ 21106 51
+ 1 21155
+ 21121 51
+ 5 21157
= 21158 8
= 21157 1
+ 51 21105
+ 13744 21161
+ 349 226
= 21163 15205
spec 15196 51 15197
spec 21164 21105 21165
+ 21105 51
+ 13744 21167
+ 21120 51
+ 349 21169
= 21170 871
= 21169 1
+ 51 21104
+ 13744 21173
spec 21164 21104 21165
+ 21104 51
+ 13744 21176
+ 21119 51
+ 349 21178
= 21179 871
= 21178 1
+ 51 21097
+ 13744 21182
spec 21164 21097 21165
+ 21097 51
+ 13744 21185
+ 350 51
+ 349 21187
= 21188 871
+ 350 1
+ 1 350
= 21190 21191
spec 15 21097 2414
spec 21192 51 21193
refl 21186
law 21195
subst 21189 21185 21182 21194 21196
+ 21119 1
+ 349 21190
= 21198 21199
+ 985 5
+ 21201 1
= 21202 15193
all 21203
spec 23 13744 2414
spec 21204 21097 21205
spec 21200 51 21206
subst 21181 21186 21183 21197 21207
subst 21181 21183 21173 21184 21208
refl 21177
law 21210
subst 21180 21176 21173 21209 21211
+ 21120 1
+ 349 21198
= 21213 21214
spec 21204 21104 21205
spec 21215 51 21216
subst 21172 21177 21174 21212 21217
subst 21172 21174 21161 21175 21218
refl 21168
law 21220
subst 21171 21167 21161 21219 21221
+ 21121 1
+ 349 21213
= 21223 21224
spec 21204 21105 21205
spec 21225 51 21226
subst 21160 21168 21162 21222 21227
subst 21160 21162 21152 21166 21228
refl 21156
law 21230
subst 21159 21155 21152 21229 21231
+ 21122 1
+ 5 21223
= 21233 21234
spec 22 21106 2946
spec 21235 51 21236
subst 21151 21156 21153 21232 21237
subst 21151 21153 21143 21154 21238
refl 21147
law 21240
subst 21150 21146 21143 21239 21241
+ 21123 1
+ 5 21233
= 21243 21244
spec 22 21107 2946
spec 21245 51 21246
subst 21142 21147 21144 21242 21247
subst 21142 21144 21134 21145 21248
refl 21138
law 21250
subst 21141 21137 21134 21249 21251
+ 21124 1
+ 5 21243
= 21253 21254
spec 22 21108 2946
spec 21255 51 21256
subst 21133 21138 21135 21252 21257
subst 21133 21135 21110 21136 21258
refl 21129
law 21260
subst 21132 21128 21110 21259 21261
+ 21125 1
+ 51 21253
= 21263 21264
spec 3021 21109 3022
spec 21265 51 21266
subst 21127 21129 21111 21262 21267
s 21110
= 1 21126
+ 21110 0
s 21271
+ 21125 0
s 21273
= 21274 203
add0 21110
law 21276
refl 21272
law 21278
subst 21275 21271 21110 21277 21279
addS 21110 0
law 21281
subst 21127 21272 21269 21280 21282
refl 21118
law 21284
subst 21270 21118 21269 21283 21285
= 21115 203
= 21114 1
* 226 15102
+ 5 349
+ 5 21290
+ 51 21291
* 2974 21292
= 21293 1
+ 1 21105
+ 15102 21295
+ 5 21120
+ 21292 21297
= 21298 1
+ 15101 21295
+ 51 21300
+ 21291 21297
+ 51 21302
= 21303 226
= 21302 1
+ 15100 21295
+ 1 21306
+ 21290 21297
+ 5 21308
= 21309 8
= 21308 1
+ 13744 21295
+ 1 21312
+ 349 21297
+ 5 21314
= 21315 8
spec 15192 21105 15198
refl 21313
law 21318
subst 21316 21312 21107 21317 21319
+ 21290 1
= 21321 15191
spec 22 13744 2946
spec 21322 21295 21323
subst 21311 21313 21108 21320 21324
refl 21307
law 21326
subst 21310 21306 21108 21325 21327
+ 21291 1
+ 5 21321
= 21329 21330
spec 22 15100 2946
spec 21331 21295 21332
subst 21305 21307 21109 21328 21333
refl 21301
law 21335
subst 21304 21300 21109 21334 21336
+ 21292 1
+ 51 21329
= 21338 21339
spec 3021 15101 3022
spec 21340 21295 21341
subst 21299 21301 21110 21337 21342
* 51 15102
* 1 15102
+ 21344 21345
* 51 21292
* 5 21292
+ 21347 21348
= 21349 1
+ 15102 21345
+ 21292 21348
= 21352 21338
= 21348 1
* 1 15101
+ 52 21355
* 5 21291
+ 2521 21357
= 21358 1
+ 1 21355
+ 5 21357
= 21361 8
= 21357 1
* 1 15100
+ 13744 21364
* 5 21290
+ 349 21366
= 21367 871
* 5 8
+ 349 59
= 21369 21370
spec 73 1 3053
spec 21371 13744 21372
refl 21365
law 21374
subst 21368 21364 21104 21373 21375
spec 21371 15100 21372
subst 21363 21365 21105 21376 21377
refl 21360
law 21379
subst 21362 21355 21105 21378 21380
+ 1 21357
= 21358 21382
refl 21356
law 21384
subst 21383 52 1 2534 21385
subst 21359 21360 21295 21381 21386
spec 3052 15101 3054
subst 21354 21356 21295 21387 21388
refl 21351
law 21390
subst 21353 21345 21295 21389 21391
+ 1 21348
= 21349 21393
= 21347 1
* 51 15101
+ 855 21396
* 51 21291
+ 855 21398
= 21399 1
+ 51 21396
+ 51 21398
= 21402 226
= 21398 1
* 51 15100
+ 55 21405
* 51 21290
+ 1100 21407
= 21408 1
+ 1 21405
+ 5 21407
= 21411 8
= 21407 1
* 51 13744
+ 55 21414
* 51 349
+ 1100 21416
= 21417 1
+ 1 21414
+ 5 21416
= 21420 8
spec 56 13744 2414
refl 21419
law 21423
subst 21421 21414 13744 21422 21424
+ 1 21416
= 21417 21426
refl 21415
law 21428
subst 21427 55 1 2963 21429
subst 21418 21419 15100 21425 21430
spec 3083 1 3084
spec 3082 13744 21432
subst 21413 21415 15100 21431 21433
refl 21410
law 21435
subst 21412 21405 15100 21434 21436
+ 1 21407
= 21408 21438
refl 21406
law 21440
subst 21439 55 1 2963 21441
subst 21409 21410 15101 21437 21442
spec 3082 15100 21432
subst 21404 21406 15101 21443 21444
refl 21401
law 21446
subst 21403 21396 15101 21445 21447
+ 1 21398
= 21399 21449
refl 21397
law 21451
subst 21450 855 51 3067 21452
subst 21400 21401 15102 21448 21453
spec 3079 15101 3085
subst 21395 21397 15102 21454 21455
refl 21346
law 21457
subst 21394 21344 15102 21456 21458
subst 21350 21351 21296 21392 21459
spec 2977 15102 3092
subst 21294 21346 21296 21460 21461
subst 21294 21296 21110 21343 21462
* 226 14215
* 2974 865
= 21465 2975
refl 21464
law 21467
subst 21466 14215 15102 15166 21468
* 1 865
= 21114 21470
refl 21112
law 21472
subst 21471 203 226 3122 21473
subst 21288 21464 21289 21469 21474
subst 21288 21289 21110 21463 21475
refl 21113
law 21477
subst 21287 21112 21110 21476 21478
subst 21117 21269 21118 21286 21479
subst 21117 21118 21111 21268 21480
subst 21116 21113 21111 21481 21478
+ 51 15100
* 3017 21483
+ 51 2974
+ 51 21290
* 21485 21486
= 21487 1
+ 1 21295
+ 51 21489
+ 21483 21490
+ 5 21297
+ 51 21492
+ 21486 21493
= 21494 1
+ 15100 21490
+ 51 21496
+ 21290 21493
+ 51 21498
= 21499 226
= 21498 1
+ 13744 21490
+ 1 21502
+ 349 21493
+ 5 21504
= 21505 8
= 21504 1
+ 13744 21489
+ 51 21508
+ 349 21492
+ 51 21510
= 21511 226
= 21510 1
spec 15192 21295 15198
subst 21513 21313 21108 21320 21514
refl 21509
law 21516
subst 21512 21508 21108 21515 21517
spec 21164 21489 21165
subst 21507 21509 21134 21518 21519
refl 21503
law 21521
subst 21506 21502 21134 21520 21522
spec 21322 21490 21323
subst 21501 21503 21135 21523 21524
subst 21501 21135 21110 21136 21525
refl 21497
law 21527
subst 21500 21496 21110 21526 21528
+ 21486 1
+ 51 21321
= 21530 21531
spec 3021 15100 3022
spec 21532 21490 21533
subst 21495 21497 21111 21529 21534
* 51 21483
* 226 21483
+ 21536 21537
* 51 21486
* 2974 21486
+ 21539 21540
= 21541 1
+ 21483 21537
+ 21486 21540
= 21544 21530
= 21540 1
+ 1 21104
+ 21483 21547
+ 5 21119
+ 21486 21549
= 21550 1
+ 15100 21547
+ 51 21552
+ 21290 21549
+ 51 21554
= 21555 226
= 21554 1
+ 13744 21547
+ 1 21558
+ 349 21549
+ 5 21560
= 21561 8
spec 15192 21104 15198
refl 21559
law 21564
subst 21562 21558 21295 21563 21565
spec 21322 21547 21323
subst 21557 21559 21489 21566 21567
refl 21553
law 21569
subst 21556 21552 21489 21568 21570
spec 21532 21547 21533
subst 21551 21553 21490 21571 21572
* 1 21483
+ 21536 21574
* 5 21486
+ 21539 21576
= 21577 1
+ 21483 21574
+ 21486 21576
= 21580 21530
= 21576 1
+ 52 21364
+ 2521 21366
= 21584 1
+ 1 21364
+ 5 21366
= 21587 8
refl 21586
law 21589
subst 21588 21364 21104 21373 21590
+ 1 21366
= 21584 21592
refl 21583
law 21594
subst 21593 52 1 2534 21595
subst 21585 21586 21547 21591 21596
spec 3052 15100 3054
subst 21582 21583 21547 21597 21598
refl 21579
law 21600
subst 21581 21574 21547 21599 21601
+ 1 21576
= 21577 21603
= 21539 1
+ 855 21405
+ 855 21407
= 21607 1
+ 51 21405
+ 51 21407
= 21610 226
refl 21609
law 21612
subst 21611 21405 15100 21434 21613
= 21607 21438
refl 21606
law 21616
subst 21615 855 51 3067 21617
subst 21608 21609 21483 21614 21618
spec 3079 15100 3085
subst 21605 21606 21483 21619 21620
refl 21575
law 21622
subst 21604 21536 21483 21621 21623
subst 21578 21579 21548 21602 21624
spec 2977 21483 3092
subst 21546 21575 21548 21625 21626
subst 21546 21548 21490 21573 21627
refl 21543
law 21629
subst 21545 21537 21490 21628 21630
+ 1 21540
= 21541 21632
refl 21538
law 21634
subst 21633 21536 21483 21621 21635
subst 21542 21543 21491 21631 21636
* 21485 1
+ 55 2975
= 21638 21639
spec 2978 226 2979
spec 21640 21483 21641
subst 21488 21538 21491 21637 21642
subst 21488 21491 21111 21535 21643
* 203 1
s 21645
* 3017 21646
* 21485 21101
= 21648 21638
= 21101 1
+ 15100 51
+ 21290 51
= 21652 1
+ 1 15168
spec 2929 13744 2931
+ 1 15213
+ 5 15215
= 21657 8
refl 21656
law 21659
subst 21658 15213 15168 15214 21660
spec 21322 51 21323
subst 21653 21656 21654 21661 21662
subst 21653 21654 21483 21655 21663
s 15100
= 1 21652
+ 15100 0
s 21667
+ 21290 0
s 21669
= 21670 203
add0 15100
law 21672
refl 21668
law 21674
subst 21671 21667 15100 21673 21675
addS 15100 0
law 21677
subst 21653 21668 21665 21676 21678
refl 21651
law 21680
subst 21666 21651 21665 21679 21681
= 21101 203
= 21100 1
* 226 1
* 2974 5
= 21686 1
+ 55 13744
+ 1100 349
= 21689 15121
refl 21688
law 21691
subst 21690 55 1 2963 21692
spec 2977 1 3092
subst 21687 21688 15100 21693 21694
= 21100 64
refl 21645
law 21697
subst 21696 203 226 3122 21698
subst 21684 21685 15100 21695 21699
refl 21646
law 21701
subst 21683 21645 15100 21700 21702
subst 21650 21665 21651 21682 21703
subst 21650 21651 21483 21664 21704
refl 21647
law 21706
subst 21649 21646 21483 21705 21707
* 1 21101
= 21102 21709
s 203
= 12681 1
+ 226 51
+ 2974 51
= 21714 1
+ 51 2933
+ 51 2935
= 21717 226
refl 21716
law 21719
subst 21718 2933 226 2939 21720
spec 3020 51 15108
subst 21715 21716 3017 21721 21722
s 226
= 1 21714
+ 226 0
s 21726
+ 2974 0
s 21728
= 21729 203
add0 226
law 21731
refl 21727
law 21733
subst 21730 21726 226 21732 21734
addS 226 0
law 21736
subst 21715 21727 21724 21735 21737
refl 21713
law 21739
subst 21725 21713 21724 21738 21740
= 12681 203
refl 21711
law 21743
subst 21742 203 226 3122 21744
subst 21712 21724 21713 21741 21745
subst 21712 21713 3017 21723 21746
* 21711 21646
refl 21748
law 21749
subst 21710 21711 3017 21747 21750
subst 21103 21647 21484 21708 21751
subst 21103 21484 21111 21644 21752
subst 21103 21111 21113 21482 21753
subst 21099 203 5 8341 21754
mp 21093 21094 21755
intro 21756
mp 21090 2414 21757
intro 21758
gen 21759
mp 206 8334 21760
intro 21761
dne 21762
intro 21763
gen 21764
mp 357 21084 21765
intro 21766
spec 208 1 2414
mp 202 21768 8193
intro 21769
gen 21770
mp 348 21767 21771
intro 21772
imp 326 89
all 21774
= 16637 17
imp 21776 89
all 21777
imp 21778 89
imp 21779 89
imp 626 21780
imp 21781 89
imp 21782 89
all 21783
imp 21784 89
* 203 5
spec 310 21786 2414
spec 21785 17 21787
imp 634 89
all 21789
imp 21790 89
spec 21789 1 2414
imp 16644 634
* 391 1
+ 21794 5
= 21795 522
imp 21796 89
all 21797
imp 21798 89
imp 21799 89
imp 12186 21800
imp 21801 89
imp 21802 12195
all 21803
= 319 529
imp 21805 89
all 21806
imp 21807 89
imp 21808 89
imp 317 21809
imp 21810 89
= 529 328
imp 21812 89
all 21813
imp 21814 89
imp 21815 89
imp 317 21816
imp 21817 89
imp 21811 21818
all 21819
all 21820
spec 339 122 2414
spec 21821 17 21822
spec 21804 5 21823
spec 21793 1 21824
mp 326 21825 2414
mp 335 21792 21826
intro 21827
mp 21791 2414 21828
intro 21829
gen 21830
mp 21775 21788 21831
intro 21832
dne 21833
gen 21834
gen 21835
gen 21836
mp 346 21773 21837
intro 21838
mp 325 2414 16783
intro 21840
dne 21841
mp 317 2414 21842
mp 323 2414 2414
intro 21844
intro 21845
mp 325 2414 21846
intro 21847
dne 21848
spec 474 1 2414
= 1 16796
subst 21851 319 137 2414 16804
subst 4926 319 328 16805 21852
mp 329 21850 21853
intro 21854
mp 476 2414 21855
intro 21856
gen 21857
mp 322 21849 21858
intro 21859
dne 21860
mp 332 21843 21861
intro 21862
intro 21863
gen 21864
gen 21865
gen 21866
gen 21867
mp 340 21839 21868
intro 21869
= 299 178
imp 21871 89
all 21872
imp 21873 89
imp 21874 89
imp 297 21875
imp 21876 89
imp 21877 89
all 21878
imp 21879 89
imp 309 21880
all 21881
= 8346 0
imp 21883 89
all 21884
imp 21885 89
imp 21886 89
imp 8345 21887
imp 21888 89
imp 21889 89
all 21890
imp 21891 89
ind 309
+ 58 0
= 21894 0
imp 21895 89
all 21896
imp 21897 89
imp 21898 89
imp 230 21899
imp 21900 89
spec 21890 0 2414
mp 230 2414 20375
* 203 0
+ 21904 0
= 21905 0
spec 21896 0 2414
* 6 0
+ 21908 0
= 21909 1
mul0 203
law 21911
add0 21904
law 21913
subst 21910 21904 0 21912 21914
mp 21906 21907 21915
intro 21916
mp 21898 21903 21917
intro 21918
mp 21901 21902 21919
intro 21920
mp 21892 21893 21921
+ 581 5
= 21923 293
imp 21924 89
all 21925
imp 21926 89
imp 21927 89
imp 8361 21928
imp 21929 89
imp 21930 89
all 21931
imp 21932 89
mp 303 2414 2414
intro 21934
intro 21935
mp 305 2414 21936
intro 21937
dne 21938
+ 16836 5
= 21940 571
imp 21941 89
all 21942
imp 21943 89
imp 21944 89
imp 8376 21945
imp 21946 89
imp 21947 89
all 21948
imp 21949 89
= 6 293
imp 21951 89
= 8840 571
imp 21953 89
all 21954
imp 21955 89
+ 581 178
= 21957 293
imp 21958 89
all 21959
imp 21960 89
imp 21961 89
imp 21956 21962
imp 21963 89
spec 21948 6 2414
imp 3710 89
imp 21966 8879
imp 3867 21967
spec 220 6 2414
spec 21968 293 21969
mp 16003 21970 2414
mp 21952 21971 2414
mp 21956 2414 21972
+ 298 6
= 21974 178
spec 21959 1 2414
+ 578 178
= 21977 1
s 299
s 16826
= 21980 203
refl 21979
law 21982
subst 21981 299 17 2414 21983
addS 298 5
law 21985
subst 21978 21979 178 21984 21986
mp 21975 21976 21987
intro 21988
mp 21961 21973 21989
intro 21990
mp 21964 21965 21991
intro 21992
mp 21950 2414 21993
intro 21994
+ 581 0
= 21996 293
imp 21997 89
all 21998
imp 21999 89
imp 22000 89
imp 4395 22001
imp 22002 89
spec 21948 0 2414
spec 230 122 2414
mp 4395 2414 22005
* 293 203
+ 22007 0
= 22008 178
spec 21998 203 2414
+ 17243 0
= 22011 1
+ 298 293
= 17090 1
+ 64 1
+ 64 178
= 22015 22016
= 1 178
refl 6
law 22019
subst 22018 6 293 2414 22020
subst 3135 293 6 22021 3161
+ 58 6
refl 22023
law 22024
subst 22017 6 293 22022 22025
subst 22014 21974 178 21987 22026
mulS 293 1
law 22028
add0 22007
law 22030
subst 22012 22007 22013 22029 22031
subst 22012 22013 178 22027 22032
mp 22009 22010 22033
intro 22034
mp 22000 22006 22035
intro 22036
mp 22003 22004 22037
intro 22038
mp 21950 2414 22039
intro 22040
mp 21952 21995 22041
intro 22042
dne 22043
mp 21950 2414 22044
intro 22045
gen 22046
mp 302 21939 22047
intro 22048
dne 22049
intro 22050
mp 305 2414 16982
intro 22052
dne 22053
mp 297 22051 22054
mp 21933 2414 22055
intro 22056
gen 22057
mp 308 2414 22058
intro 22059
dne 22060
intro 22061
gen 22062
mp 21882 21922 22063
gen 22064
mp 311 21870 22065
intro 22066
imp 15037 278
imp 239 22068
all 22069
imp 22070 282
imp 22071 89
imp 22072 89
imp 239 22073
imp 22074 89
imp 22075 89
all 22076
imp 22077 89
imp 290 22078
all 22079
imp 1886 278
imp 239 22081
all 22082
imp 22083 210
imp 22084 89
imp 22085 89
imp 239 22086
imp 22087 89
imp 22088 89
all 22089
imp 22090 89
ind 290
= 59 178
imp 22093 89
all 22094
imp 22095 89
imp 1886 22096
imp 239 22097
all 22098
imp 112 89
imp 22099 22100
imp 22101 89
imp 22102 89
imp 230 22103
imp 22104 89
spec 22089 203 2414
= 226 0
imp 22107 89
all 22108
imp 22109 89
spec 191 0 2414
spec 4404 1 4405
spec 4403 0 22112
mp 239 22113 2414
mp 1886 22114 2414
mp 22110 22111 22115
intro 22116
dne 22117
intro 22118
intro 22119
gen 22120
mp 22099 2414 22121
mp 112 22122 16619
intro 22123
mp 22102 21903 22124
intro 22125
mp 22105 22106 22126
intro 22127
mp 22091 22092 22128
= 8 571
imp 22130 89
all 22131
imp 22132 89
imp 22133 278
imp 239 22134
all 22135
imp 22136 8584
imp 22137 89
imp 22138 89
imp 239 22139
imp 22140 89
imp 22141 89
all 22142
imp 22143 89
* 5 178
= 226 22145
imp 22146 89
all 22147
imp 22148 89
* 17 293
= 59 22150
imp 22151 89
all 22152
imp 22153 89
imp 15037 22154
imp 239 22155
all 22156
= 123 22145
imp 22158 89
all 22159
imp 22160 89
imp 22161 89
imp 22157 22162
imp 22163 89
imp 22164 89
imp 22149 22165
imp 22166 89
spec 22142 15160 2414
spec 245 6 9888
mp 239 22169 2414
spec 230 5 2414
mp 8213 22170 22171
mp 22149 2414 22172
imp 22018 89
= 70 158
imp 22175 89
all 22176
imp 22177 89
imp 2210 22178
spec 259 1 2414
spec 258 5 22180
spec 22179 178 22181
imp 373 426
imp 239 22183
spec 22184 1 2414
mp 239 22185 2414
spec 261 17 3217
spec 219 178 14325
mp 15037 22188 2414
mp 22174 22189 2414
mp 297 22187 22190
mp 274 22186 22191
mp 278 22182 22192
mp 22154 2414 22193
intro 22194
= 64 22145
spec 22152 5 2414
= 3814 22150
subst 827 1 178 2414 3478
* 1 293
= 298 22200
spec 66 178 2414
spec 22201 5 22202
subst 22198 178 1 22199 22203
mp 22196 22197 22204
intro 22205
mp 22154 2414 22206
intro 22207
mp 22174 22195 22208
intro 22209
dne 22210
intro 22211
intro 22212
gen 22213
mp 22157 2414 22214
= 8 22145
imp 22216 89
all 22217
imp 22218 89
spec 14401 1 14402
spec 6290 15160 22220
mp 131 22221 2414
spec 269 1 2414
spec 268 6 22223
mp 8213 22224 22171
mp 22219 22222 22225
mp 22161 22215 22226
intro 22227
mp 22164 22173 22228
intro 22229
mp 22167 22168 22230
intro 22231
intro 22232
mp 131 2414 2414
intro 22234
intro 22235
mp 283 2414 22236
intro 22237
dne 22238
mp 131 22233 22239
intro 22240
mp 281 2414 2414
intro 22242
intro 22243
mp 283 2414 22244
intro 22245
dne 22246
mp 281 22241 22247
intro 22248
mp 284 2414 2414
intro 22250
intro 22251
mp 286 2414 22252
intro 22253
dne 22254
mp 284 22249 22255
intro 22256
mp 286 2414 15969
intro 22258
dne 22259
mp 239 22257 22260
intro 22261
mp 287 22262 2414
mp 22144 2414 22263
intro 22264
gen 22265
mp 289 2414 22266
intro 22267
dne 22268
intro 22269
gen 22270
mp 22080 22129 22271
gen 22272
mp 292 22067 22273
intro 22274
+ 17985 1
= 22276 69
imp 22277 89
all 22278
imp 22279 89
= 25 17985
imp 22281 89
all 22282
imp 22283 89
= 123 18757
imp 22285 89
all 22286
imp 22287 89
+ 18757 1
= 22289 5
imp 22290 89
all 22291
imp 22292 89
imp 22293 131
imp 22288 22294
spec 6291 2521 6292
spec 22295 59 22296
= 5 2521
spec 17334 2521 17335
= 1 17985
refl 2521
law 22301
subst 22300 2521 5 10578 22302
mp 22298 22299 22303
mp 22284 22297 22304
= 22289 158
imp 22306 89
all 22307
imp 22308 89
imp 239 22309
imp 6347 22310
= 157 1915
imp 22312 89
all 22313
imp 22314 89
imp 118 22315
imp 6351 22316
all 22317
spec 14039 5 14040
spec 22318 51 22319
spec 22311 1 22320
mp 9103 22321 9217
mp 239 22322 2414
mp 22280 22305 22323
intro 22324
gen 22325
gen 22326
mp 270 22275 22327
intro 22328
+ 3714 1
= 22330 2935
imp 22331 89
all 22332
imp 22333 89
= 6770 18
imp 22335 89
all 22336
imp 22337 89
imp 22338 6288
all 22339
spec 176 5 2414
spec 22340 1 22341
spec 174 51 22342
= 179 2935
imp 22344 89
all 22345
imp 22346 89
= 22330 178
imp 22348 89
all 22349
imp 22350 89
+ 3136 1
= 22352 293
imp 22353 89
all 22354
imp 22355 89
= 22352 5
imp 22357 89
all 22358
imp 22359 89
imp 3867 22360
imp 22356 22361
+ 3140 1
= 22363 17
imp 22364 89
all 22365
imp 22366 89
= 22363 5
imp 22368 89
all 22369
imp 22370 89
imp 118 22371
imp 22367 22372
all 22373
spec 135 2935 2414
spec 22374 6 22375
spec 22362 2933 22376
= 2935 6
imp 3716 22360
spec 120 2935 2414
spec 22379 6 22380
subst 22018 6 2974 3731 22020
subst 3716 2974 6 22382 3713
mp 22378 22381 22383
mp 22351 22377 22384
= 7 2935
imp 22386 89
all 22387
imp 22388 89
spec 13859 2933 13860
mp 183 22390 2414
= 203 2933
spec 3220 2933 3221
subst 3104 2933 226 2939 3120
subst 3103 226 2933 22394 3122
mp 22392 22393 22395
mp 22389 22391 22396
mp 22347 22385 22397
mp 22334 22343 22398
intro 22399
gen 22400
gen 22401
mp 263 22329 22402
intro 22403
= 1917 358
imp 22405 89
all 22406
imp 22407 89
* 122 64
= 22409 69
spec 22406 64 2414
* 137 13913
= 22412 1
* 248 5
* 1915 17
= 22415 3814
refl 22414
law 22417
subst 22416 248 17 2414 22418
= 1 22415
spec 10778 5 10784
subst 22420 22414 22409 22421 22418
subst 22413 22414 69 22419 22422
mp 22410 22411 22423
intro 22424
mp 22408 2414 22425
intro 22426
gen 22427
mp 251 2414 22428
intro 22429
dne 22430
intro 22431
gen 22432
gen 22433
gen 22434
mp 260 22404 22435
intro 22436
+ 855 1
= 22438 69
imp 22439 89
all 22440
imp 22441 89
= 22438 5
imp 22443 89
all 22444
imp 22445 89
imp 22446 239
imp 859 22447
spec 4404 855 4405
spec 22448 59 22449
= 51 855
imp 13903 239
spec 120 51 2414
spec 22452 855 22453
mp 22451 22454 15265
mp 859 22450 22455
= 22438 158
imp 22457 89
all 22458
imp 22459 89
imp 239 22460
imp 503 22461
= 17529 1915
imp 22463 89
all 22464
imp 22465 89
imp 118 22466
imp 369 22467
all 22468
spec 17544 5 17545
spec 22469 51 22470
spec 22462 1 22471
mp 235 22472 2414
mp 239 22473 2414
mp 22442 22456 22474
intro 22475
intro 22476
gen 22477
gen 22478
mp 247 22437 22479
intro 22480
gen 8219
mp 231 22481 22482
intro 22483
spec 12668 1 12669
mp 118 22485 2414
mp 197 22486 2414
mp 196 8589 22487
mp 214 22488 2414
mp 6223 6224 22489
intro 22490
dne 22491
intro 22492
intro 22493
gen 22494
gen 22495
mp 225 22484 22496
intro 22497
mp 202 21768 2414
spec 915 1 2414
+ 571 5
= 22501 1
= 1 143
refl 145
law 22504
subst 22503 145 17 2414 22505
subst 1813 17 145 22506 7729
= 22501 138
+ 51 5770
+ 122 203
+ 137 6
= 1 22511
= 22511 1
+ 137 2974
= 22514 1
+ 51 6356
= 22516 226
spec 3137 1 3138
refl 10874
law 22519
subst 22517 123 5770 22518 22520
+ 137 226
+ 51 138
= 22522 22523
spec 18360 51 18361
spec 22524 1 22525
subst 22515 10874 22509 22521 22526
= 22511 138
refl 22510
law 22529
subst 22528 203 226 3122 22530
subst 22513 10873 22509 22527 22531
subst 22512 22510 22509 22532 22530
+ 2892 1
+ 2908 5
= 22535 1
+ 2908 1
= 22537 22523
spec 3021 122 3022
spec 22538 1 22539
subst 22536 10874 22509 22521 22540
= 22501 13
refl 675
law 22543
subst 22542 293 2892 3159 22544
subst 22502 22534 22509 22541 22545
subst 22502 22509 22510 22533 22546
subst 22508 203 5 8341 22547
subst 22502 145 17 22507 22548
mp 4259 22500 22549
intro 22550
mp 917 2414 22551
intro 22552
gen 22553
mp 206 22499 22554
intro 22555
dne 22556
mp 4262 2414 22557
intro 22558
= 122 123
subst 22560 0 1 6481 6487
subst 6473 25 5 2414 22561
mp 37 2414 22562
intro 22563
dne 22564
mp 4262 2414 22565
intro 22566
mp 202 22559 22567
intro 22568
dne 22569
mp 4262 2414 22570
intro 22571
gen 22572
mp 117 2414 22573
intro 22574
dne 22575
intro 22576
intro 22577
gen 22578
gen 22579
mp 221 22498 22580
intro 22581
= 8 178
imp 22583 89
all 22584
imp 22585 89
imp 782 22586
all 22587
imp 216 22588
all 22589
imp 107 89
imp 22591 1886
all 22592
ind 216
mp 107 2414 3241
intro 22595
dne 22596
intro 22597
gen 22598
mp 22593 22594 22599
= 25 293
imp 22601 89
all 22602
imp 22603 89
spec 184 17 13614
spec 14045 1 2414
imp 645 7311
spec 185 17 2414
spec 22607 1 22608
mp 131 22609 2414
subst 4399 203 5 8341 22610
mp 4262 2414 22611
intro 22612
mp 282 22606 22613
mp 274 22605 22614
subst 22133 203 5 8341 22615
mp 22604 2414 22616
intro 22617
gen 22618
mp 206 22499 22619
intro 22620
dne 22621
mp 22586 2414 22622
intro 22623
spec 107 6 2414
subst 15037 0 1 6481 22625
mp 22586 2414 22626
intro 22627
mp 202 22624 22628
intro 22629
dne 22630
intro 22631
gen 22632
intro 22633
gen 22634
mp 22590 22600 22635
mp 217 22582 22636
intro 22637
= 203 0
imp 22639 89
= 6 203
imp 22641 89
all 22642
imp 22643 89
imp 22640 22644
imp 208 22645
all 22646
imp 4785 89
= 0 203
imp 22649 89
all 22650
imp 22651 89
imp 22648 22652
ind 208
mp 4785 2414 2749
intro 22655
dne 22656
intro 22657
mp 22653 22654 22658
= 203 203
spec 22642 1 2414
refl 203
law 22662
mp 22660 22661 22663
intro 22664
intro 22665
intro 22666
gen 22667
mp 22647 22659 22668
mp 209 22638 22669
intro 22670
spec 120 1 2414
spec 119 5 22672
mp 827 22673 5539
mp 214 8590 22674
mp 6223 6224 22675
intro 22676
intro 22677
gen 22678
gen 22679
mp 200 22671 22680
intro 22681
nz 1
law 22683
+ 5 203
= 22685 3108
+ 1 6
= 22687 3106
= 6 0
imp 22688 22689
+ 1 178
= 22691 13
= 178 5
imp 22692 22693
all 22694
spec 46 203 2414
spec 22695 0 22696
spec 22690 5 22697
+ 17 6
= 22699 1
subst 20386 5 3108 6580 2414
+ 17 2974
= 22702 1
spec 3651 1 3657
subst 22703 2928 20383 20393 22704
= 22699 25
refl 22685
law 22707
subst 22706 203 226 3122 22708
subst 22700 2927 20383 22705 22709
subst 22700 20383 7 20401 22710
subst 22700 7 3108 22701 22711
mp 22686 22698 22712
mp 22639 22684 22713
mp 89 2414 22714
intro 22715
gen 22716
mp 189 2414 22717
intro 22718
dne 22719
intro 22720
gen 22721
mp 192 22682 22722
intro 22723
spec 7345 1 2414
+ 293 5
= 22726 203
subst 1023 5 25 6459 2524
= 22726 1
+ 51 42
s 25
s 145
= 1 22732
= 22732 1
+ 42 51
+ 2058 51
= 22736 1
+ 1 3638
spec 2929 17 2931
+ 1 3714
+ 5 3136
= 22741 8
refl 22740
law 22743
subst 22742 3714 3638 10850 22744
= 6225 3653
spec 22 17 2946
spec 22746 51 22747
subst 22737 22740 22738 22745 22748
subst 22737 22738 22730 22739 22749
s 42
= 1 22736
+ 42 0
s 22753
+ 2058 0
s 22755
= 22756 203
add0 42
law 22758
refl 22754
law 22760
subst 22757 22753 42 22759 22761
addS 42 0
law 22763
subst 22737 22754 22751 22762 22764
refl 22735
law 22766
subst 22752 22735 22751 22765 22767
= 22732 203
refl 22731
law 22770
subst 22769 25 42 5773 22771
subst 22734 22751 22735 22768 22772
subst 22734 22735 22730 22750 22773
subst 22733 22731 22730 22774 22771
+ 2892 5
= 22776 1
+ 51 145
= 22778 226
refl 3650
law 22780
subst 22779 25 42 5773 22781
= 22534 10874
spec 3021 17 3022
spec 22783 1 22784
subst 22777 3650 22730 22782 22785
= 22726 13
refl 179
law 22788
subst 22787 178 3638 10863 22789
subst 22729 3662 22730 22786 22790
subst 22729 22730 22731 22775 22791
subst 22727 25 5 22728 22792
mp 180 22725 22793
intro 22794
mp 7347 2414 22795
intro 22796
gen 22797
mp 117 2414 22798
intro 22799
dne 22800
intro 22801
gen 22802
gen 22803
mp 186 22724 22804
intro 22805
spec 140 1 2414
+ 123 5
= 22808 18
= 6770 123
= 6356 122
imp 22810 22811
= 6368 8
= 6367 5
imp 22813 22814
all 22815
spec 40 123 2414
spec 22816 17 22817
spec 22812 5 22818
+ 6356 17
= 22820 1
+ 1 2058
+ 143 5
= 1 22823
= 22823 1
+ 1996 5
= 22826 1
+ 5 5770
spec 32 122 18224
+ 17 6356
= 22830 25
refl 3653
law 22832
subst 22831 123 5770 22518 22833
+ 17 138
= 6234 22835
spec 3762 122 3763
spec 22836 1 22837
subst 22827 3653 22828 22834 22838
subst 22827 22828 22822 22829 22839
= 22823 13
refl 169
law 22842
subst 22841 145 2058 6062 22843
subst 22825 6225 22822 22840 22844
subst 22824 169 22822 22845 22843
+ 5770 5
+ 6113 17
= 22848 1
+ 1 145
+ 5 143
= 22851 8
refl 22850
law 22853
subst 22852 145 2058 6062 22854
+ 6113 1
= 22856 6753
spec 22 122 2946
spec 22857 5 22858
subst 22849 22850 22822 22855 22859
= 22820 42
refl 22808
law 22862
subst 22861 123 5770 22518 22863
subst 22821 22847 22822 22860 22864
subst 22821 22822 169 22846 22865
subst 22821 169 18 2414 22866
mp 22809 22819 22867
mp 124 22807 22868
intro 22869
mp 142 2414 22870
intro 22871
gen 22872
mp 172 2414 22873
intro 22874
dne 22875
intro 22876
gen 22877
gen 22878
gen 22879
mp 177 22806 22880
intro 22881
= 14799 156
imp 22883 89
all 22884
imp 22885 89
= 14811 1475
imp 22887 89
all 22888
imp 22889 89
+ 13276 1917
+ 1475 22891
= 22892 156
spec 22888 22891 2414
+ 12221 64
+ 10683 22895
= 22896 1395
= 1 6380
refl 485
law 22899
subst 22898 485 137 2414 22900
subst 3431 137 485 22901 7465
* 6380 5
+ 12221 22903
+ 10683 22904
* 6380 1
= 22905 22906
= 1 6356
refl 123
law 22909
subst 22908 123 17 2414 22910
subst 1813 17 123 22911 7729
= 22905 1
+ 13276 1235
+ 6738 22914
+ 64 22915
* 485 123
* 6380 6356
= 1 22918
= 22918 1
* 6120 5770
+ 17 522
* 22922 6113
= 22923 1
+ 64 13276
+ 6738 1235
+ 22925 22926
+ 13913 12221
+ 1275 12129
+ 22928 22929
= 22930 1
+ 13276 22926
+ 64 22932
+ 12221 22929
+ 13913 22934
= 22935 18595
+ 12221 6748
+ 1275 14716
= 22937 22938
spec 20804 6738 20805
spec 22939 1235 22940
refl 22933
law 22942
subst 22936 22932 22915 22941 22943
+ 22928 1
+ 13913 14716
= 22945 22946
spec 18704 13276 18705
spec 22947 22926 22948
subst 22931 22933 22916 22944 22949
* 5 5770
* 374 5770
+ 22951 22952
* 17 6113
* 522 6113
+ 22954 22955
= 22956 1
+ 22925 22952
+ 22928 22955
= 22959 22945
= 22955 1
+ 2000 1475
+ 2151 10683
= 22963 1
+ 6738 1475
+ 1275 10683
= 22966 6748
spec 6780 122 6781
refl 22965
law 22969
subst 22967 1475 1235 22968 22970
+ 1 10683
= 22963 22972
refl 22962
law 22974
subst 22973 2000 6738 6782 22975
subst 22964 22965 22926 22971 22976
* 522 8
+ 2151 2153
= 22978 22979
spec 8007 1 8008
spec 22980 122 22981
subst 22961 22962 22926 22977 22982
refl 22958
law 22984
subst 22960 22952 22926 22983 22985
+ 1 22955
= 22956 22987
= 22954 1
+ 59 13276
+ 69 12221
= 22991 14717
refl 22990
law 22993
subst 22992 59 64 13917 22994
spec 17999 1 18000
spec 72 122 22996
subst 22989 22990 22925 22995 22997
refl 22953
law 22999
subst 22988 22951 22925 22998 23000
subst 22957 22958 22927 22986 23001
* 22922 1
+ 70 2153
= 23003 23004
* 145 1
+ 248 59
= 23006 23007
all 23008
spec 80 5 2414
spec 23009 374 23010
spec 23005 5770 23011
subst 22924 22953 22927 23002 23012
subst 22924 22927 22916 22950 23013
* 6120 123
* 22922 6356
= 23016 23003
refl 23015
law 23018
subst 23017 123 5770 22518 23019
* 1 6356
= 22918 23021
spec 5842 5 5843
refl 22917
law 23024
subst 23022 485 6120 23023 23025
subst 22920 23015 22921 23020 23026
subst 22920 22921 22916 23014 23027
subst 22919 22917 22916 23028 23025
+ 6738 13276
+ 64 23030
+ 1235 23031
+ 1275 12221
+ 13913 23033
+ 12129 23034
= 23035 1
+ 1235 23030
+ 64 23037
+ 12129 23033
+ 13913 23039
= 23040 18595
= 23039 1
+ 1235 13276
+ 6738 23043
+ 12129 12221
+ 1275 23045
= 23046 6748
+ 12129 1
+ 1 12129
= 23048 23049
spec 15 1235 2414
spec 23050 13276 23051
refl 23044
law 23053
subst 23047 23043 22914 23052 23054
+ 12129 6748
+ 1275 23048
= 23056 23057
+ 12156 8
+ 12156 1
+ 5 23060
= 23059 23061
all 23062
spec 34 1235 2414
spec 23063 6738 23064
spec 23058 13276 23065
subst 23042 23044 22915 23055 23066
refl 23038
law 23068
subst 23041 23037 22915 23067 23069
+ 12129 18595
+ 13913 23048
= 23071 23072
spec 23063 64 23064
spec 23073 23030 23074
subst 23036 23038 22916 23070 23075
* 485 1
+ 13276 23077
+ 1235 23078
+ 12129 22904
= 23080 23048
= 22904 1
+ 64 6738
+ 13276 23083
+ 13913 1275
+ 12221 23085
= 23086 1
+ 13276 6738
+ 64 23088
+ 12221 1275
+ 13913 23090
= 23091 18595
spec 14718 6738 14719
refl 23089
law 23094
subst 23092 23088 23030 23093 23095
+ 12221 18595
= 23097 22946
spec 20804 64 20805
spec 23098 6738 23099
subst 23087 23089 23031 23096 23100
= 22904 14716
= 22903 1
* 6120 1
* 22922 5
= 23105 1
+ 59 2000
+ 69 2151
= 23108 1
+ 64 2000
+ 13913 2151
= 23111 18595
refl 23110
law 23113
subst 23112 2000 6738 6782 23114
= 23108 7976
refl 23107
law 23117
subst 23116 59 64 13917 23118
subst 23109 23110 23083 23115 23119
spec 23005 1 23011
subst 23106 23107 23083 23120 23121
= 22903 64
refl 23077
law 23124
subst 23123 485 6120 23023 23125
subst 23103 23104 23083 23122 23126
refl 23078
law 23128
subst 23102 23077 23083 23127 23129
subst 23082 23084 23031 23101 23130
refl 23079
law 23132
subst 23081 23078 23031 23131 23133
+ 1 22904
= 22905 23135
+ 1475 23078
refl 23137
law 23138
subst 23136 1475 1235 22968 23139
subst 22913 23079 23032 23134 23140
subst 22913 23032 22916 23076 23141
subst 22913 22916 22917 23029 23142
subst 22907 123 17 22912 23143
subst 22897 485 137 22902 23144
mp 22893 22894 23145
intro 23146
mp 22890 2414 23147
intro 23148
gen 23149
mp 126 2414 23150
intro 23151
dne 23152
mp 22886 2414 23153
intro 23154
gen 23155
mp 141 2414 23156
intro 23157
dne 23158
intro 23159
intro 23160
gen 23161
gen 23162
gen 23163
gen 23164
mp 168 22882 23165
intro 23166
+ 10825 1
= 23168 143
imp 23169 89
all 23170
imp 23171 89
+ 1478 1
= 23173 10825
imp 23174 89
all 23175
imp 23176 89
+ 10825 8
= 23178 143
spec 23175 8 2414
+ 1478 18
= 23181 5770
= 23181 6381
= 23181 1
+ 5 6702
+ 1 23185
+ 485 123
+ 6380 6356
= 1 23188
= 23188 1
+ 6120 5770
+ 22922 6113
= 23192 1
+ 1 6702
+ 5 23194
spec 32 6702 18224
+ 374 5770
+ 5 23197
+ 522 6113
+ 17 23199
= 23200 25
= 23199 1
+ 1 10825
+ 5 1478
= 23204 8
spec 5842 122 5843
refl 23203
law 23207
subst 23205 10825 6702 23206 23208
+ 529 8
+ 5 5972
= 23210 23211
all 23212
spec 34 374 2414
spec 23213 1 23214
spec 5727 122 23215
subst 23202 23203 23194 23209 23216
refl 23198
law 23218
subst 23201 23197 23194 23217 23219
+ 22922 1
+ 17 5725
= 23221 23222
spec 3762 374 3763
spec 23223 5770 23224
subst 23193 23198 23195 23220 23225
subst 23193 23195 23186 23196 23226
+ 6120 123
+ 22922 6356
= 23229 23221
refl 23228
law 23231
subst 23230 123 5770 22518 23232
+ 1 6356
= 23188 23234
refl 23187
law 23236
subst 23235 485 6120 23023 23237
subst 23190 23228 23191 23233 23238
subst 23190 23191 23186 23227 23239
subst 23189 23187 23186 23240 23237
+ 6702 13
+ 6712 6196
= 23243 1
+ 1 6120
+ 122 23245
+ 5 22922
+ 137 23247
= 23248 1
+ 122 6120
+ 1 23250
+ 137 22922
+ 5 23252
= 23253 8
+ 137 25
= 23255 22835
spec 18360 5 18361
spec 23256 374 23257
refl 23251
law 23259
subst 23254 23250 23185 23258 23260
spec 6754 6120 18368
subst 23249 23251 23186 23261 23262
+ 374 13
+ 122 23264
+ 522 6196
+ 137 23266
= 23267 138
= 23266 1
+ 1 485
+ 5 6380
= 23271 8
refl 23270
law 23273
subst 23272 485 6120 23023 23274
spec 5727 5 23215
subst 23269 23270 23245 23275 23276
refl 23265
law 23278
subst 23268 23264 23245 23277 23279
+ 6712 1
+ 137 5725
= 23281 23282
= 7754 18357
all 23284
spec 23 122 2414
spec 23285 374 23286
spec 23283 13 23287
subst 23244 23265 23246 23280 23288
subst 23244 23246 23186 23263 23289
+ 6702 8
+ 6712 18
= 23292 23281
refl 23291
law 23294
subst 23293 8 13 7706 23295
+ 1 18
= 23181 23297
refl 23178
law 23299
subst 23298 10825 6702 23206 23300
subst 23184 23291 23242 23296 23301
subst 23184 23242 23186 23290 23302
subst 23184 23186 23187 23241 23303
subst 23183 123 17 22912 23304
subst 23182 485 137 22902 23305
mp 23179 23180 23306
intro 23307
mp 23177 2414 23308
intro 23309
gen 23310
mp 126 2414 23311
intro 23312
dne 23313
mp 23172 2414 23314
intro 23315
gen 23316
mp 141 2414 23317
intro 23318
dne 23319
intro 23320
intro 23321
gen 23322
gen 23323
gen 23324
gen 23325
mp 155 23167 23326
intro 23327
= 6752 17
spec 7329 8 2414
+ 374 18
= 23331 1
= 23331 13
= 1 6367
subst 23334 6356 122 2414 15631
refl 122
law 23336
subst 2435 122 6356 23335 23337
+ 1 6113
+ 6367 5
= 1 23340
= 23340 1
+ 6246 5
= 23343 1
+ 5 2895
spec 32 137 18224
+ 17 485
= 23347 25
spec 5715 1 5716
refl 6753
law 23350
subst 23348 138 2895 23349 23351
+ 17 5714
= 6247 23353
spec 3762 137 3763
spec 23354 1 23355
subst 23344 6753 23345 23352 23356
subst 23344 23345 23339 23346 23357
= 23340 13
spec 5715 5 5716
refl 6770
law 23361
subst 23359 6356 6113 23360 23362
subst 23342 22856 23339 23358 23363
subst 23341 6770 23339 23364 23362
+ 137 13
+ 374 6196
= 23367 1
+ 5 6367
= 23369 8
refl 23234
law 23371
subst 23370 6356 6113 23360 23372
spec 5728 1 5729
spec 18359 5 23374
subst 23368 23234 23339 23373 23375
= 23331 5714
refl 6752
law 23378
subst 23377 8 13 7706 23379
subst 23332 23366 23339 23376 23380
subst 23332 23339 6770 23365 23381
subst 23333 6356 122 23338 23382
subst 23332 123 17 22912 23383
mp 23329 23330 23384
intro 23385
mp 7331 2414 23386
intro 23387
gen 23388
mp 126 2414 23389
intro 23390
dne 23391
mp 6288 2414 23392
intro 23393
gen 23394
mp 126 2414 23395
intro 23396
dne 23397
intro 23398
intro 23399
gen 23400
gen 23401
gen 23402
mp 136 23328 23403
intro 23404
= 3108 1
spec 116 0 2414
= 3717 1
subst 23408 5 1 2414 3721
mp 23406 23407 23409
intro 23410
intro 23411
gen 23412
gen 23413
mp 121 23405 23414
intro 23415
= 2933 203
spec 110 51 2414
= 1 6
subst 23419 203 226 3122 22663
subst 3105 226 203 23420 2939
mp 23417 23418 23421
intro 23422
gen 23423
mp 113 23416 23424
intro 23425
spec 105 1 2414
mp 3 23427 7144
intro 23428
gen 23429
mp 108 23426 23430
intro 23431
= 3106 1
spec 100 0 2414
mp 23433 23434 3112
intro 23435
gen 23436
mp 103 23432 23437
intro 23438
* 1 0
= 23440 0
spec 95 0 2414
mul0 1
law 23443
mp 23441 23442 23444
intro 23445
gen 23446
mp 98 23439 23447
intro 23448
spec 90 51 2414
mp 53 23450 2534
intro 23451
gen 23452
mp 93 23449 23453
intro 23454
* 69 203
* 5 203
* 17 23457
= 23456 23458
imp 84 23459
all 23460
* 59 0
* 5 23440
= 23462 23463
ind 84
* 69 0
= 23466 1
= 4842 70
= 1 4838
refl 23440
law 23470
subst 23469 23440 0 23444 23471
refl 4838
law 23473
subst 23468 0 23440 23472 23474
= 1 4842
subst 23476 4838 0 4847 23474
subst 2740 4838 23463 23475 23477
mul0 59
law 23479
subst 23467 0 23463 23478 23480
mp 23464 23465 23481
* 358 6
= 23483 1
+ 82 69
* 358 5
+ 23486 358
= 23487 1
+ 83 69
+ 21026 358
= 23490 1
+ 59 5
* 17 23492
+ 69 17
* 122 23494
= 23495 248
* 17 6
= 1 23497
mulS 5 1
law 23499
refl 23457
law 23501
subst 23498 23457 23492 23500 23502
refl 23493
law 23504
subst 23496 23492 23457 23503 23505
= 1 23495
* 122 1766
+ 21026 248
= 23508 23509
spec 18770 59 18771
spec 23510 5 23511
subst 23507 23493 23489 23512 23505
subst 23491 23493 23458 23506 23513
= 23487 20195
refl 23485
law 23516
subst 23515 82 83 2414 23517
subst 23488 23489 23458 23514 23518
mulS 69 1
law 23520
subst 23484 23485 23458 23519 23521
intro 23522
gen 23523
mp 23461 23482 23524
gen 23525
gen 23526
mp 87 23455 23527
intro 23528
* 2031 5
= 23530 1
* 1 18
* 5 2031
= 23533 1
+ 3814 64
+ 13276 13913
= 23536 1
+ 70 64
+ 158 13913
= 23539 6927
spec 66 1 2414
spec 65 5 23541
refl 23538
law 23543
subst 23540 64 59 23542 23544
+ 1 13913
= 23536 23546
spec 65 17 23541
refl 23535
law 23549
subst 23547 3814 70 23548 23550
subst 23537 23538 77 23545 23551
* 5 123
+ 13276 59
= 23553 23554
spec 73 17 3053
spec 23555 5 23556
subst 23534 23535 77 23552 23557
* 2031 1
* 1 2031
= 23559 23560
spec 66 18 2414
spec 23561 1 23562
subst 23531 23532 77 23558 23563
gen 23564
gen 23565
gen 23566
mp 81 23529 23567
intro 23568
* 17 22685
* 17 203
+ 69 23571
= 23570 23572
imp 72 23573
all 23574
* 5 3106
+ 59 4838
= 23576 23577
ind 72
* 17 3108
= 23580 1
= 69 1
+ 59 0
+ 69 0
= 23584 1766
refl 23583
law 23586
subst 23585 0 4838 23477 23587
= 1 23584
add0 59
law 23590
subst 23589 23583 59 23591 23587
subst 23582 23583 23577 23588 23592
= 23580 70
refl 23576
law 23595
subst 23594 3106 1 3112 23596
subst 23581 59 23577 23593 23597
mp 23578 23579 23598
* 122 22699
= 23600 1
* 17 9
s 18
* 122 23603
= 23604 1
+ 68 17
* 122 18
+ 23607 122
= 23608 1
+ 71 17
+ 358 158
+ 23611 122
= 23612 1
+ 70 17
+ 69 23614
+ 158 122
+ 358 23616
= 23617 1786
* 122 6
= 1 23619
mulS 17 1
law 23621
refl 23571
law 23623
subst 23620 23571 23614 23622 23624
refl 23615
law 23626
subst 23618 23614 23571 23625 23627
+ 23611 1
+ 358 6927
= 23629 23630
+ 7190 1
+ 1943 8
= 23632 23633
all 23634
spec 23 69 2414
spec 23635 70 23636
spec 23631 17 23637
subst 23613 23615 23572 23628 23638
= 23608 5770
refl 23606
law 23641
subst 23640 68 71 2414 23642
subst 23609 23610 23572 23639 23643
mulS 17 8
law 23645
subst 23605 23606 23572 23644 23646
= 23600 248
addS 5 1
law 23649
refl 23570
law 23651
subst 23648 22685 9 23650 23652
subst 23601 23602 23572 23647 23653
intro 23654
gen 23655
mp 23575 23599 23656
gen 23657
gen 23658
mp 75 23569 23659
intro 23660
= 23457 21786
imp 65 23662
all 23663
= 23440 48
ind 65
= 4838 1
subst 14450 48 0 5561 14452
subst 23667 0 48 23668 23444
mp 23665 23666 23669
= 23497 1
= 23494 1
+ 64 5
* 6 17
= 1 23674
spec 62 1 2414
spec 61 5 23676
refl 21786
law 23678
subst 23675 21786 23673 23677 23679
= 23494 42
refl 23492
law 23682
subst 23681 59 64 2414 23683
subst 23672 23673 21786 23680 23684
subst 23671 23492 21786 23685 23500
intro 23686
gen 23687
mp 23664 23670 23688
gen 23689
mp 67 23661 23690
intro 23691
* 6 203
+ 23457 203
= 23693 23694
imp 61 23695
all 23696
+ 23440 0
= 21904 23698
ind 61
= 21908 1
= 1 4839
add0 23440
law 23703
refl 23698
law 23705
subst 23702 23698 23440 23704 23706
subst 2740 23440 23698 23707 23472
subst 23701 0 23698 23708 21912
mp 23699 23700 23709
* 178 6
= 23711 1
+ 7360 178
= 23713 1
+ 60 6
+ 69 5
+ 23716 178
= 23717 1
+ 60 5
s 23719
+ 23716 17
s 23721
= 23722 1
+ 23492 1
s 23724
+ 23494 5
s 23726
= 23727 1
+ 23492 203
+ 23494 6
= 23730 22687
refl 23729
law 23732
subst 23731 23492 23457 23503 23733
= 1 23730
addS 23492 1
law 23736
subst 23735 23729 23725 23737 23733
subst 23728 23729 23694 23734 23738
= 23722 203
+ 23716 1
+ 1766 5
= 23741 23742
+ 455 1
+ 1786 5
= 23744 23745
all 23746
spec 29 59 2414
spec 23747 1 23748
spec 23743 5 23749
refl 23720
law 23751
subst 23740 23719 23724 23750 23752
subst 23723 23725 23694 23739 23753
addS 60 5
law 23755
subst 23718 23720 23694 23754 23756
= 23713 22691
subst 23758 58 60 2414 22025
subst 23714 23715 23694 23757 23759
mulS 6 1
law 23761
subst 23712 22023 23694 23760 23762
intro 23763
gen 23764
mp 23697 23710 23765
gen 23766
mp 63 23692 23767
intro 23768
* 51 203
= 23770 203
imp 56 23771
all 23772
* 51 0
= 23774 0
ind 56
mul0 51
law 23777
mp 23775 23776 23778
* 51 6
= 23780 1
+ 55 51
+ 1100 51
= 23783 1
+ 55 0
s 23785
+ 1100 0
s 23787
= 23788 1
subst 14592 55 1 2414 14594
= 23788 203
add0 55
law 23792
refl 23786
law 23794
subst 23791 23785 55 23793 23795
subst 23789 14585 203 23790 23796
addS 55 0
law 23798
subst 23784 23786 203 23797 23799
mulS 51 1
law 23801
subst 23781 23782 203 23800 23802
intro 23803
gen 23804
mp 23773 23779 23805
mp 57 23769 23806
intro 23807
+ 23440 1
+ 4838 5
= 23810 1
= 23810 13
refl 23809
law 23813
subst 23812 23440 0 23444 23814
subst 23811 2 1 7144 23815
mulS 1 0
law 23817
subst 2522 23809 1 23816 23818
gen 23819
mp 54 23808 23820
intro 23821
* 0 203
= 23823 0
imp 49 23824
all 23825
= 849 0
ind 49
mp 23827 23828 15251
* 0 6
= 23830 1
+ 48 0
+ 2106 0
= 23833 1
add0 48
law 23835
subst 23834 48 0 2414 23836
mulS 0 1
law 23838
subst 23831 23832 0 23837 23839
intro 23840
gen 23841
mp 23826 23829 23842
mp 50 23822 23843
intro 23844
= 123 25
imp 23846 4874
= 138 8
imp 23848 4952
all 23849
spec 40 17 2414
spec 23850 5 23851
spec 23847 1 23852
= 2058 1
spec 14 5 2938
subst 23854 13 8 23855 2414
subst 6466 42 8 23856 5773
mp 36 23853 23857
intro 23858
gen 23859
gen 23860
gen 23861
mp 47 23845 23862
intro 23863
+ 17 203
= 23865 22685
imp 23866 37
imp 38 23867
all 23868
= 3108 3106
imp 23870 114
ind 38
subst 23408 3106 1 3112 2414
subst 1959 3108 1 23873 6580
intro 23874
mp 23871 23872 23875
= 22731 9
inj 25 8
law 23878
+ 122 6
= 23880 1
subst 23881 22685 9 23650 2414
= 1 23880
addS 17 1
law 23884
refl 23865
law 23886
subst 23883 23865 22731 23885 23887
subst 22734 23865 9 23882 23888
mp 23877 23879 23889
mp 36 2414 23890
intro 23891
intro 23892
gen 23893
mp 23869 23876 23894
gen 23895
gen 23896
mp 41 23864 23897
intro 23898
+ 122 18
= 23900 1
+ 2031 5
= 23902 1
+ 6196 1
= 2048 18622
spec 3762 17 3763
spec 23905 1 23906
= 23902 13
refl 19
law 23909
subst 23908 18 6196 6206 23910
subst 23903 23904 31 23907 23911
= 1 23902
+ 2031 1
= 23914 18621
spec 6772 5 6773
spec 23915 1 23916
subst 23913 19 20 23917 23910
subst 23901 19 31 23912 23918
gen 23919
gen 23920
gen 23921
mp 35 23899 23922
intro 23923
+ 17 13
+ 145 17
= 1 23926
spec 6772 1 6773
spec 3761 5 23928
refl 26
law 23930
subst 23927 26 23925 23929 23931
= 23900 123
refl 20
law 23934
subst 23933 8 13 7706 23935
subst 23901 23925 26 23932 23936
subst 23903 20 26 23937 23917
gen 23938
gen 23939
gen 23940
mp 30 23924 23941
intro 23942
+ 18 203
+ 17 22685
= 23944 23945
imp 21 23946
all 23947
+ 8 0
+ 5 3106
= 23949 23950
ind 21
+ 18 0
= 23953 1
= 18 25
= 1 3108
refl 3106
law 23957
subst 23956 3106 1 3112 23958
subst 23955 1 3106 23959 6582
add0 8
law 23961
subst 23954 8 23950 23960 23962
mp 23951 23952 23963
+ 2031 6
= 23965 1
s 19
s 23902
= 23968 1
s 20
s 23900
= 23971 1
+ 17 9
+ 122 23603
= 23974 123
= 1 22699
subst 23976 22685 9 23650 22708
refl 23973
law 23978
subst 23975 9 22685 23977 23979
= 1 23974
addS 17 8
law 23982
subst 23981 23973 23970 23983 23979
subst 23972 23973 23945 23980 23984
= 23968 203
refl 23967
law 23987
subst 23986 19 20 2414 23988
subst 23969 23970 23945 23985 23989
addS 18 1
law 23991
subst 23966 23967 23945 23990 23992
intro 23993
gen 23994
mp 23948 23964 23995
gen 23996
gen 23997
mp 24 23943 23998
intro 23999
= 22685 20378
imp 14 24001
all 24002
= 3106 2
ind 14
= 1 7744
refl 2
law 24007
subst 24006 2 1 7144 24008
subst 23406 1 2 24009 3112
mp 24004 24005 24010
= 23603 1
s 13
= 1 20381
spec 11 1 2414
spec 10 5 24015
subst 24014 20378 24013 24016 20406
= 23603 203
refl 9
law 24019
subst 24018 8 13 2414 24020
subst 24012 24013 20378 24017 24021
subst 22700 9 20378 24022 23650
intro 24023
gen 24024
mp 24003 24011 24025
gen 24026
mp 16 24000 24027
intro 24028
+ 6 203
s 22685
= 24030 24031
imp 10 24032
all 24033
+ 203 0
= 24035 3107
ind 10
+ 6 0
= 24038 1
subst 22641 1 3106 23959 22663
add0 203
law 24041
subst 24039 203 3107 24040 24042
mp 24036 24037 24043
+ 178 6
= 24045 1
s 7
s 20384
= 24048 1
s 9
s 23603
= 24051 203
refl 24050
law 24053
subst 24052 9 22685 23977 24054
= 24048 203
refl 24047
law 24057
subst 24056 7 9 2414 24058
subst 24049 24050 24031 24055 24059
addS 6 1
law 24061
subst 24046 24047 24031 24060 24062
intro 24063
gen 24064
mp 24034 24044 24065
gen 24066
mp 12 24029 24067
intro 24068
+ 0 203
= 24070 203
imp 3 24071
all 24072
= 3264 0
ind 3
mp 24074 24075 3269
+ 0 6
= 24077 1
s 2
s 7744
= 24080 203
refl 24079
law 24082
subst 24081 2 1 2414 24083
addS 0 1
law 24085
subst 24078 24079 203 24084 24086
intro 24087
gen 24088
mp 24073 24076 24089
mp 4 24069 24090"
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
noncomputable def part7 := take Peanis.Theory.pa part6.rest 9
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 13
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 8
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 9
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 10
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 14
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 8
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 7
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 6
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 9
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 3
theorem result17 : part17.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part17.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 9 result7
    (link Peanis.Theory.pa target part7.rest 13 result8
    (link Peanis.Theory.pa target part8.rest 8 result9
    (link Peanis.Theory.pa target part9.rest 9 result10
    (link Peanis.Theory.pa target part10.rest 10 result11
    (link Peanis.Theory.pa target part11.rest 14 result12
    (link Peanis.Theory.pa target part12.rest 8 result13
    (link Peanis.Theory.pa target part13.rest 7 result14
    (link Peanis.Theory.pa target part14.rest 6 result15
    (link Peanis.Theory.pa target part15.rest 9 result16
    (link Peanis.Theory.pa target part16.rest 3 result17 bodyOk))))))))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((((∀ n0 : Nat, ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) * n2) = n0) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) = n0) → False)) → False) → False) → (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (n1 * n1)) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((((∀ n2 : Nat, (((n0 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ n1)) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + (Nat.succ n1))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n1 = (Nat.succ 0)) → (n2 = (Nat.succ 0))) → ((((n1 = (Nat.succ 0)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n2) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n3) = n2) → False)) → False))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) → ((((n0 = (Nat.succ 0)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → (((((∀ n3 : Nat, (((n1 * n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → (((((n1 = 0) → (n2 = n0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, ((((n1 * n3) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n2 = 0)))))) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → False) → (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0))))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0)))) ∧ ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → (((∃ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) * n2) = n0)) → False) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) * n2) = n0)) → False) → (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n0) + n2) = (n1 * n1))) → ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ ((∃ n2 : Nat, ((n0 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ n1)) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + (Nat.succ n1))))))))) → ((((n1 = (Nat.succ 0)) → (n2 = (Nat.succ 0))) ∧ (((n1 = (Nat.succ 0)) → False) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ ((∃ n3 : Nat, ((n2 * n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n2)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → False)))))))) → (∃ n3 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n3) = n2)))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) ∧ (((n0 = (Nat.succ 0)) → False) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ ((∃ n3 : Nat, ((n1 * n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) → ((∃ n4 : Nat, ((n3 * n4) = n0)) → False)))))))) → ((((n1 = 0) → (n2 = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) ∧ (∃ n3 : Nat, (((n1 * n3) + n2) = n0))))) → (n2 = 0))))))))) :=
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
