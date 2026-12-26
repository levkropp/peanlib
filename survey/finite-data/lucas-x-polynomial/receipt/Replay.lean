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
  peanis_table% "v n6
z
= 0 1
v n3
v n5
= 3 4
imp 2 5
s 1
v n0
+ 7 8
v n7
= 9 10
bot
imp 11 12
all 13
imp 14 12
v n4
s 16
+ 17 8
= 18 10
imp 19 12
all 20
imp 21 12
* 10 8
+ 23 16
= 24 0
imp 25 12
all 26
imp 27 12
imp 28 12
imp 22 29
imp 30 12
imp 15 31
imp 32 12
imp 6 33
imp 34 12
v n2
= 36 16
imp 2 37
s 3
+ 39 8
= 40 10
imp 41 12
all 42
imp 43 12
+ 23 3
= 45 4
imp 46 12
all 47
imp 48 12
imp 49 12
imp 44 50
imp 51 12
imp 15 52
imp 53 12
imp 38 54
imp 55 12
v n1
+ 4 16
= 57 58
imp 2 59
s 36
+ 61 8
= 62 10
imp 63 12
all 64
imp 65 12
+ 23 36
+ 0 4
= 67 68
imp 69 12
all 70
imp 71 12
imp 72 12
imp 66 73
imp 74 12
imp 15 75
imp 76 12
imp 60 77
imp 78 12
+ 3 36
= 8 80
imp 2 81
s 57
+ 83 8
= 84 10
imp 85 12
all 86
imp 87 12
+ 23 57
+ 16 3
= 89 90
imp 91 12
all 92
imp 93 12
imp 94 12
imp 88 95
imp 96 12
imp 15 97
imp 98 12
imp 82 99
imp 100 12
= 57 8
imp 101 102
imp 79 103
imp 56 104
imp 35 105
all 106
all 107
all 108
all 109
all 110
all 111
all 112
* 4 16
= 57 114
imp 2 115
* 0 4
= 67 117
imp 118 12
all 119
imp 120 12
imp 121 12
imp 66 122
imp 123 12
imp 15 124
imp 125 12
imp 116 126
imp 127 12
* 3 36
= 8 129
imp 2 130
* 16 3
= 89 132
imp 133 12
all 134
imp 135 12
imp 136 12
imp 88 137
imp 138 12
imp 15 139
imp 140 12
imp 131 141
imp 142 12
imp 143 102
imp 128 144
imp 56 145
imp 35 146
all 147
all 148
all 149
all 150
all 151
all 152
all 153
= 57 1
= 8 36
imp 155 156
= 9 36
imp 158 12
all 159
imp 160 12
= 84 36
imp 162 12
all 163
imp 164 12
* 36 8
+ 166 57
= 167 3
imp 168 12
all 169
imp 170 12
imp 171 12
imp 165 172
imp 173 12
imp 161 174
imp 175 12
imp 157 176
imp 177 12
= 40 36
imp 179 12
all 180
imp 181 12
imp 182 156
imp 178 183
all 184
all 185
all 186
v n11
+ 10 3
* 188 189
v n10
+ 0 36
* 191 192
+ 190 193
s 7
s 195
v n9
* 196 197
v n8
* 1 199
+ 198 200
+ 4 57
* 201 202
* 196 199
* 1 197
+ 204 205
+ 16 8
* 206 207
+ 203 208
+ 194 209
* 188 0
* 191 10
+ 211 212
* 201 16
* 206 4
+ 214 215
+ 213 216
* 188 36
* 191 3
+ 218 219
* 201 8
* 206 57
+ 221 222
+ 220 223
+ 217 224
+ 210 225
* 188 192
* 191 189
+ 227 228
* 201 207
* 206 202
+ 230 231
+ 229 232
* 188 10
* 191 0
+ 234 235
* 201 4
* 206 16
+ 237 238
+ 236 239
* 188 3
* 191 36
+ 241 242
* 201 57
* 206 8
+ 244 245
+ 243 246
+ 240 247
+ 233 248
= 226 249
* 188 202
* 191 207
+ 251 252
* 197 189
* 199 192
+ 254 255
+ 253 256
* 188 16
* 191 4
+ 258 259
* 197 0
* 199 10
+ 261 262
+ 260 263
* 188 8
* 191 57
+ 265 266
* 197 36
* 199 3
+ 268 269
+ 267 270
+ 264 271
+ 257 272
* 188 207
* 191 202
+ 274 275
* 197 192
* 199 189
+ 277 278
+ 276 279
* 188 4
* 191 16
+ 281 282
* 197 10
* 199 0
+ 284 285
+ 283 286
* 188 57
* 191 8
+ 288 289
* 197 3
* 199 36
+ 291 292
+ 290 293
+ 287 294
+ 280 295
= 273 296
imp 297 12
imp 250 298
imp 299 12
all 300
all 301
all 302
all 303
all 304
all 305
all 306
all 307
all 308
all 309
all 310
all 311
+ 188 10
* 313 3
+ 191 0
* 315 36
+ 314 316
+ 197 4
* 196 318
+ 199 16
* 1 320
+ 319 321
* 322 57
* 196 320
* 1 318
+ 324 325
* 326 8
+ 323 327
+ 317 328
* 10 36
* 0 3
+ 330 331
* 196 4
* 1 16
+ 333 334
* 335 8
* 196 16
* 1 4
+ 337 338
* 339 57
+ 336 340
+ 332 341
+ 224 342
+ 329 343
* 313 36
* 315 3
+ 345 346
* 322 8
* 326 57
+ 348 349
+ 347 350
* 10 3
* 0 36
+ 352 353
* 335 57
* 339 8
+ 355 356
+ 354 357
+ 247 358
+ 351 359
= 344 360
* 313 57
* 315 8
+ 362 363
* 318 3
* 320 36
+ 365 366
+ 364 367
* 0 57
+ 23 369
* 4 36
+ 371 132
+ 370 372
+ 271 373
+ 368 374
* 313 8
* 315 57
+ 376 377
* 318 36
* 320 3
+ 379 380
+ 378 381
* 10 57
* 0 8
+ 383 384
* 4 3
* 16 36
+ 386 387
+ 385 388
+ 294 389
+ 382 390
= 375 391
imp 392 12
imp 361 393
imp 394 12
all 395
all 396
all 397
all 398
all 399
all 400
all 401
all 402
all 403
all 404
all 405
all 406
* 7 1
* 1 1
+ 408 409
* 196 1
+ 411 409
* 412 7
* 412 1
+ 413 414
+ 410 415
* 416 1
+ 414 413
+ 410 418
* 419 1
+ 417 420
* 7 7
+ 422 409
+ 409 409
+ 423 424
* 196 425
* 1 7
+ 408 427
+ 428 424
* 1 429
+ 426 430
* 431 7
* 196 429
* 1 425
+ 433 434
* 435 1
+ 432 436
+ 421 437
+ 438 1
* 431 1
* 435 7
+ 440 441
+ 421 442
+ 443 196
= 439 444
* 416 7
+ 446 420
* 425 1
* 429 1
+ 448 449
+ 447 450
+ 451 1
* 419 7
+ 417 453
+ 454 450
+ 455 1
= 452 456
imp 457 12
imp 445 458
imp 459 12
+ 7 1
* 7 461
+ 1 1
* 1 463
+ 462 464
+ 1 7
* 412 466
* 412 463
+ 467 468
+ 465 469
* 470 461
* 7 463
* 1 461
+ 472 473
+ 468 467
+ 474 475
* 476 463
+ 471 477
* 7 466
+ 479 464
+ 473 464
+ 480 481
* 196 482
* 1 466
+ 472 484
+ 464 473
+ 485 486
* 1 487
+ 483 488
* 489 466
* 196 487
* 1 482
+ 491 492
* 493 463
+ 490 494
+ 478 495
* 195 1
* 1 195
+ 497 498
+ 499 418
+ 496 500
* 470 463
* 476 461
+ 502 503
* 489 463
* 493 466
+ 505 506
+ 504 507
* 195 195
+ 509 409
+ 510 415
+ 508 511
= 501 512
* 470 466
+ 514 477
* 482 461
* 487 463
+ 516 517
+ 515 518
+ 497 427
+ 409 498
+ 520 521
+ 519 522
* 476 466
+ 502 524
* 482 463
* 487 461
+ 526 527
+ 525 528
* 195 7
+ 530 409
+ 498 409
+ 531 532
+ 529 533
= 523 534
imp 535 12
imp 513 536
imp 537 12
imp 538 12
imp 460 539
imp 540 12
imp 541 12
imp 407 542
imp 543 12
imp 544 12
imp 312 545
imp 546 12
imp 547 12
imp 187 548
imp 549 12
imp 550 12
imp 154 551
imp 552 12
imp 553 12
imp 113 554
imp 555 12"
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
= 221 5
imp 222 89
all 223
imp 224 89
= 25 69
imp 226 89
all 227
imp 228 89
imp 225 229
all 230
all 231
= 70 5
imp 233 89
all 234
imp 235 89
imp 197 113
imp 236 237
all 238
all 239
= 8 0
imp 241 89
all 242
imp 243 89
imp 244 196
all 245
* 117 1
= 247 17
imp 248 89
all 249
imp 250 89
= 247 18
imp 252 89
all 253
imp 254 89
= 247 5
imp 256 89
all 257
imp 258 89
imp 255 259
imp 251 260
all 261
all 262
all 263
imp 255 251
imp 259 265
all 266
all 267
all 268
+ 17 153
+ 0 247
= 270 271
imp 272 89
all 273
imp 274 89
imp 275 89
all 276
imp 277 89
imp 278 236
all 279
all 280
+ 17 132
v n5
* 283 5
+ 282 284
+ 17 117
* 283 1
+ 286 287
= 285 288
imp 289 89
all 290
imp 291 89
imp 292 89
all 293
imp 294 89
+ 132 284
+ 117 287
= 296 297
imp 298 89
all 299
imp 300 89
imp 301 89
all 302
imp 303 89
imp 295 304
all 305
all 306
all 307
all 308
* 132 5
+ 117 310
* 132 1
+ 17 312
= 311 313
imp 314 89
all 315
imp 316 89
imp 317 89
all 318
imp 319 89
+ 17 310
+ 117 312
= 321 322
imp 323 89
all 324
imp 325 89
imp 326 89
all 327
imp 328 89
imp 320 329
all 330
all 331
all 332
imp 304 295
all 334
all 335
all 336
all 337
imp 236 278
all 339
all 340
+ 117 17
+ 342 312
= 311 343
imp 344 89
all 345
imp 346 89
imp 347 89
all 348
imp 349 89
imp 350 259
imp 259 350
imp 352 89
imp 351 353
imp 354 89
all 355
all 356
all 357
+ 286 1
= 359 5
imp 360 89
all 361
imp 362 89
imp 191 363
imp 320 364
all 365
all 366
all 367
= 7 17
imp 369 89
all 370
imp 371 89
imp 205 372
all 373
all 374
+ 5 117
= 174 376
imp 377 89
all 378
imp 379 89
imp 380 113
imp 320 381
all 382
all 383
all 384
= 174 117
imp 386 89
all 387
imp 388 89
= 7 117
imp 390 89
all 391
imp 392 89
imp 393 109
imp 389 394
imp 320 395
all 396
all 397
all 398
+ 117 284
+ 17 287
= 400 401
imp 402 89
all 403
imp 404 89
imp 405 89
all 406
imp 407 89
= 296 401
imp 409 89
all 410
imp 411 89
imp 412 89
all 413
imp 414 89
imp 408 415
imp 304 416
all 417
all 418
all 419
all 420
imp 225 202
all 422
= 221 6
imp 424 89
all 425
imp 426 89
all 427
s 117
= 7 429
imp 430 89
all 431
imp 432 89
* 429 1
+ 434 5
= 435 17
imp 436 89
all 437
imp 438 89
imp 439 89
imp 433 440
imp 441 89
imp 442 89
all 443
imp 444 89
all 445
all 446
+ 69 1
= 448 117
imp 449 89
imp 393 450
imp 451 89
imp 452 89
all 453
imp 454 89
imp 455 89
all 456
imp 457 89
imp 225 458
all 459
all 460
= 17 0
= 5 0
imp 462 463
= 221 117
imp 465 89
all 466
imp 467 89
= 7 132
imp 469 89
all 470
imp 471 89
* 117 17
+ 473 1
= 474 132
imp 475 89
imp 472 476
imp 477 89
imp 478 89
all 479
imp 480 89
imp 468 481
imp 482 89
imp 464 483
imp 484 89
imp 452 485
all 486
all 487
all 488
all 489
imp 463 196
= 221 17
imp 492 89
all 493
imp 494 89
imp 495 455
imp 496 89
imp 491 497
imp 498 89
imp 499 89
all 500
imp 501 89
all 502
all 503
s 132
+ 505 1
s 283
= 506 507
imp 508 89
all 509
imp 510 89
* 505 5
+ 512 117
= 513 283
* 505 1
+ 515 17
= 516 283
imp 517 209
imp 514 518
imp 511 519
all 520
all 521
all 522
all 523
all 524
all 525
+ 429 1
= 527 283
imp 528 89
all 529
imp 530 89
* 132 117
+ 532 17
= 533 283
imp 534 89
imp 531 535
imp 536 89
= 7 283
imp 538 89
all 539
imp 540 89
+ 310 1
= 542 283
imp 543 89
imp 541 544
imp 545 89
= 117 5
= 17 1
imp 548 89
imp 547 549
imp 550 89
imp 546 551
imp 537 552
all 553
all 554
all 555
all 556
all 557
all 558
= 1 117
imp 462 560
+ 247 5
= 562 132
imp 563 89
all 564
imp 565 89
imp 566 89
imp 393 567
imp 568 89
imp 468 569
imp 570 89
imp 561 571
imp 572 89
imp 573 452
imp 485 574
imp 468 575
all 576
all 577
all 578
all 579
imp 573 449
imp 485 581
all 582
all 583
all 584
all 585
= 1 17
imp 463 587
+ 70 5
= 589 117
imp 590 89
all 591
imp 592 89
imp 593 89
imp 372 594
imp 595 89
imp 495 596
imp 597 89
imp 588 598
imp 599 89
+ 132 247
= 270 601
imp 602 89
all 603
imp 604 89
imp 605 89
all 606
imp 607 89
imp 600 608
all 609
all 610
all 611
+ 17 247
= 270 613
imp 614 89
all 615
imp 616 89
imp 617 89
all 618
imp 619 89
all 620
all 621
* 0 5
+ 117 623
+ 17 48
= 624 625
imp 626 89
all 627
imp 628 89
imp 629 89
all 630
imp 631 89
imp 632 109
imp 109 632
imp 634 89
imp 633 635
imp 636 89
all 637
all 638
= 132 0
= 5 117
imp 640 641
= 221 283
imp 643 89
all 644
imp 645 89
= 174 283
imp 647 89
all 648
imp 649 89
+ 287 17
= 651 132
imp 652 89
all 653
imp 654 89
imp 655 89
imp 650 656
imp 657 89
imp 646 658
imp 659 89
imp 642 660
imp 661 89
imp 640 587
+ 287 5
= 664 117
imp 665 89
all 666
imp 667 89
imp 668 89
imp 541 669
imp 670 89
imp 646 671
imp 672 89
imp 663 673
imp 674 89
v n6
* 676 5
+ 283 677
* 676 1
+ 132 679
= 678 680
imp 681 89
all 682
imp 683 89
imp 684 89
all 685
imp 686 89
imp 687 109
imp 109 687
imp 689 89
imp 688 690
imp 691 89
imp 675 692
imp 662 693
all 694
all 695
all 696
all 697
all 698
+ 138 284
+ 342 287
= 700 701
imp 702 89
all 703
imp 704 89
imp 705 89
all 706
imp 707 89
imp 304 708
all 709
all 710
all 711
all 712
+ 117 677
+ 17 679
= 714 715
imp 716 89
all 717
imp 718 89
imp 719 89
all 720
imp 721 89
+ 283 117
+ 723 677
+ 138 679
= 724 725
imp 726 89
all 727
imp 728 89
imp 729 89
all 730
imp 731 89
imp 722 732
imp 687 733
all 734
all 735
all 736
all 737
all 738
= 676 0
= 117 283
imp 740 741
v n7
= 221 743
imp 744 89
all 745
imp 746 89
= 506 743
imp 748 89
all 749
imp 750 89
* 743 1
+ 752 132
= 753 676
imp 754 89
all 755
imp 756 89
imp 757 89
imp 751 758
imp 759 89
imp 747 760
imp 761 89
imp 742 762
imp 763 89
= 17 132
imp 740 765
= 527 743
imp 767 89
all 768
imp 769 89
+ 752 117
= 771 283
imp 772 89
all 773
imp 774 89
imp 775 89
imp 770 776
imp 777 89
imp 747 778
imp 779 89
imp 766 780
imp 781 89
+ 283 132
= 5 783
imp 740 784
= 174 743
imp 786 89
all 787
imp 788 89
+ 752 17
+ 676 283
= 790 791
imp 792 89
all 793
imp 794 89
imp 795 89
imp 789 796
imp 797 89
imp 747 798
imp 799 89
imp 785 800
imp 801 89
= 1 342
imp 740 803
= 7 743
imp 805 89
all 806
imp 807 89
+ 752 5
+ 132 117
= 809 810
imp 811 89
all 812
imp 813 89
imp 814 89
imp 808 815
imp 816 89
imp 747 817
imp 818 89
imp 804 819
imp 820 89
imp 821 109
imp 802 822
imp 782 823
imp 764 824
all 825
all 826
all 827
all 828
all 829
all 830
all 831
+ 151 284
+ 473 287
= 833 834
imp 835 89
all 836
imp 837 89
imp 838 89
all 839
imp 840 89
imp 304 841
all 842
all 843
all 844
all 845
* 17 132
+ 847 284
* 17 117
+ 849 287
= 848 850
imp 851 89
all 852
imp 853 89
imp 854 89
all 855
imp 856 89
imp 304 857
all 858
all 859
all 860
all 861
* 283 117
+ 863 677
+ 151 679
= 864 865
imp 866 89
all 867
imp 868 89
imp 869 89
all 870
imp 871 89
imp 722 872
imp 687 873
all 874
all 875
all 876
all 877
all 878
* 283 132
= 5 880
imp 740 881
* 676 283
= 790 883
imp 884 89
all 885
imp 886 89
imp 887 89
imp 789 888
imp 889 89
imp 747 890
imp 891 89
imp 882 892
imp 893 89
= 1 473
imp 740 895
= 809 532
imp 897 89
all 898
imp 899 89
imp 900 89
imp 808 901
imp 902 89
imp 747 903
imp 904 89
imp 896 905
imp 906 89
imp 907 109
imp 894 908
imp 782 909
imp 764 910
all 911
all 912
all 913
all 914
all 915
all 916
all 917
imp 462 641
+ 247 17
= 920 132
imp 921 89
all 922
imp 923 89
imp 924 89
imp 389 925
imp 926 89
imp 468 927
imp 928 89
imp 919 929
imp 930 89
imp 573 109
imp 931 932
all 933
all 934
all 935
all 936
imp 452 573
all 938
all 939
all 940
all 941
= 527 17
imp 943 89
all 944
imp 945 89
imp 946 587
imp 600 947
all 948
all 949
all 950
v n11
+ 743 117
* 952 953
v n10
+ 676 17
* 955 956
+ 954 957
s 51
s 959
v n9
* 960 961
v n8
* 0 963
+ 962 964
+ 283 5
* 965 966
* 960 963
* 0 961
+ 968 969
* 970 133
+ 967 971
+ 958 972
* 952 676
* 955 743
+ 974 975
* 965 132
* 970 283
+ 977 978
+ 976 979
* 952 17
* 955 117
+ 981 982
* 965 1
* 970 5
+ 984 985
+ 983 986
+ 980 987
+ 973 988
* 952 956
* 955 953
+ 990 991
* 965 133
* 970 966
+ 993 994
+ 992 995
* 952 743
* 955 676
+ 997 998
* 965 283
* 970 132
+ 1000 1001
+ 999 1002
* 952 117
* 955 17
+ 1004 1005
* 965 5
* 970 1
+ 1007 1008
+ 1006 1009
+ 1003 1010
+ 996 1011
= 989 1012
* 952 966
* 955 133
+ 1014 1015
* 961 953
* 963 956
+ 1017 1018
+ 1016 1019
* 952 132
* 955 283
+ 1021 1022
* 961 676
* 963 743
+ 1024 1025
+ 1023 1026
* 952 1
* 955 5
+ 1028 1029
* 961 17
* 963 117
+ 1031 1032
+ 1030 1033
+ 1027 1034
+ 1020 1035
* 952 133
* 955 966
+ 1037 1038
* 961 956
* 963 953
+ 1040 1041
+ 1039 1042
* 952 283
* 955 132
+ 1044 1045
* 961 743
* 963 676
+ 1047 1048
+ 1046 1049
* 952 5
* 955 1
+ 1051 1052
* 961 117
* 963 17
+ 1054 1055
+ 1053 1056
+ 1050 1057
+ 1043 1058
= 1036 1059
imp 1060 89
imp 1013 1061
imp 1062 89
all 1063
all 1064
all 1065
all 1066
all 1067
all 1068
all 1069
all 1070
all 1071
all 1072
all 1073
all 1074
+ 952 743
* 1076 117
+ 955 676
* 1078 17
+ 1077 1079
+ 961 283
* 960 1081
+ 963 132
* 0 1083
+ 1082 1084
* 1085 5
* 960 1083
* 0 1081
+ 1087 1088
* 1089 1
+ 1086 1090
+ 1080 1091
* 743 17
* 676 117
+ 1093 1094
* 960 283
* 0 132
+ 1096 1097
* 1098 1
* 960 132
* 0 283
+ 1100 1101
* 1102 5
+ 1099 1103
+ 1095 1104
+ 987 1105
+ 1092 1106
* 1076 17
* 1078 117
+ 1108 1109
* 1085 1
* 1089 5
+ 1111 1112
+ 1110 1113
* 743 117
* 676 17
+ 1115 1116
* 1098 5
* 1102 1
+ 1118 1119
+ 1117 1120
+ 1010 1121
+ 1114 1122
= 1107 1123
* 1076 5
* 1078 1
+ 1125 1126
* 1081 117
* 1083 17
+ 1128 1129
+ 1127 1130
+ 752 677
* 283 17
+ 1133 532
+ 1132 1134
+ 1034 1135
+ 1131 1136
* 1076 1
* 1078 5
+ 1138 1139
* 1081 17
* 1083 117
+ 1141 1142
+ 1140 1143
* 743 5
+ 1145 679
+ 863 151
+ 1146 1147
+ 1057 1148
+ 1144 1149
= 1137 1150
imp 1151 89
imp 1124 1152
imp 1153 89
all 1154
all 1155
all 1156
all 1157
all 1158
all 1159
all 1160
all 1161
all 1162
all 1163
all 1164
all 1165
* 51 0
* 0 0
+ 1167 1168
* 960 0
+ 1170 1168
* 1171 51
* 1171 0
+ 1172 1173
+ 1169 1174
* 1175 0
+ 1173 1172
+ 1169 1177
* 1178 0
+ 1176 1179
* 51 51
+ 1181 1168
+ 1168 1168
+ 1182 1183
* 960 1184
* 0 51
+ 1167 1186
+ 1187 1183
* 0 1188
+ 1185 1189
* 1190 51
* 960 1188
* 0 1184
+ 1192 1193
* 1194 0
+ 1191 1195
+ 1180 1196
+ 1197 0
* 1190 0
* 1194 51
+ 1199 1200
+ 1180 1201
+ 1202 960
= 1198 1203
* 1175 51
+ 1205 1179
* 1184 0
* 1188 0
+ 1207 1208
+ 1206 1209
+ 1210 0
* 1178 51
+ 1176 1212
+ 1213 1209
+ 1214 0
= 1211 1215
imp 1216 89
imp 1204 1217
imp 1218 89
+ 51 0
* 51 1220
+ 0 0
* 0 1222
+ 1221 1223
+ 0 51
* 1171 1225
* 1171 1222
+ 1226 1227
+ 1224 1228
* 1229 1220
* 51 1222
* 0 1220
+ 1231 1232
+ 1227 1226
+ 1233 1234
* 1235 1222
+ 1230 1236
* 51 1225
+ 1238 1223
+ 1232 1223
+ 1239 1240
* 960 1241
* 0 1225
+ 1231 1243
+ 1223 1232
+ 1244 1245
* 0 1246
+ 1242 1247
* 1248 1225
* 960 1246
* 0 1241
+ 1250 1251
* 1252 1222
+ 1249 1253
+ 1237 1254
* 959 0
* 0 959
+ 1256 1257
+ 1258 1177
+ 1255 1259
* 1229 1222
* 1235 1220
+ 1261 1262
* 1248 1222
* 1252 1225
+ 1264 1265
+ 1263 1266
* 959 959
+ 1268 1168
+ 1269 1174
+ 1267 1270
= 1260 1271
* 1229 1225
+ 1273 1236
* 1241 1220
* 1246 1222
+ 1275 1276
+ 1274 1277
+ 1256 1186
+ 1168 1257
+ 1279 1280
+ 1278 1281
* 1235 1225
+ 1261 1283
* 1241 1222
* 1246 1220
+ 1285 1286
+ 1284 1287
* 959 51
+ 1289 1168
+ 1257 1168
+ 1290 1291
+ 1288 1292
= 1282 1293
imp 1294 89
imp 1272 1295
imp 1296 89
imp 1297 89
imp 1219 1298
imp 1299 89
imp 1300 89
imp 1166 1301
imp 1302 89
imp 1303 89
imp 1075 1304
imp 1305 89
imp 1306 89
imp 951 1307
imp 1308 89
imp 1309 89
imp 918 1310
imp 1311 89
hyp
mp 832 1313 1313
mp 918 1313 1313
mp 951 1313 1313
mp 1075 1313 1313
mp 1166 1313 1313
mp 1219 1313 1313
mp 1297 1319 1313
intro 1320
mp 1300 1318 1321
intro 1322
mp 1303 1317 1323
intro 1324
mp 1306 1316 1325
intro 1326
mp 1309 1315 1327
intro 1328
mp 1312 1314 1329
intro 1330
intro 1331
= 1260 1
+ 51 51
+ 51 1334
+ 51 1335
= 1 1271
= 1271 1
+ 0 1336
spec 3 1336 1313
+ 0 1270
= 1341 2
= 1270 1
+ 1336 0
add0 1336
law 1345
+ 1336 1174
+ 1336 1
= 1347 1348
= 1174 1
add0 0
law 1351
+ 0 1173
= 1353 2
= 1173 1
mul0 0
law 1356
* 1 0
= 1173 1358
= 1171 1
+ 0 1168
= 1361 2
refl 1361
law 1363
subst 1362 1168 0 1357 1364
+ 1 1168
= 1171 1366
= 1170 1
* 1335 0
mul0 1335
law 1370
= 1170 1358
= 960 1
+ 1334 51
+ 1334 1
+ 51 221
= 1375 1376
+ 51 5
+ 1378 1
+ 51 8
= 1379 1380
all 1381
spec 23 51 1313
spec 1382 51 1383
spec 1377 51 1384
s 1334
= 1 1374
= 1374 1
+ 1334 0
s 1389
= 1390 198
add0 1334
law 1392
refl 1390
law 1394
subst 1391 1389 1334 1393 1395
addS 1334 0
law 1397
subst 1388 1390 1386 1396 1398
refl 1374
law 1400
subst 1387 1374 1386 1399 1401
= 960 198
= 1 1334
= 1334 1
s 1220
= 1406 198
add0 51
law 1408
refl 1406
law 1410
subst 1407 1220 51 1409 1411
addS 51 0
law 1413
subst 1405 1406 959 1412 1414
refl 1334
law 1416
subst 1404 1334 959 1415 1417
refl 960
law 1419
subst 1403 959 1334 1418 1420
subst 1373 1386 1374 1402 1421
subst 1373 1374 1335 1385 1422
refl 1170
law 1424
subst 1372 960 1335 1423 1425
subst 1368 1369 0 1371 1426
refl 1171
law 1428
subst 1367 1170 0 1427 1429
subst 1360 1361 1222 1365 1430
subst 1360 1222 0 1352 1431
refl 1173
law 1433
subst 1359 1171 0 1432 1434
subst 1355 1168 0 1357 1435
refl 1353
law 1437
subst 1354 1173 0 1436 1438
+ 1 1173
= 1174 1440
= 1172 1
spec 49 51 1313
= 1172 52
refl 1172
law 1445
subst 1444 1171 0 1432 1446
subst 1442 1186 0 1443 1447
refl 1174
law 1449
subst 1441 1172 0 1448 1450
subst 1350 1353 1222 1439 1451
subst 1350 1222 0 1352 1452
refl 1347
law 1454
subst 1349 1174 0 1453 1455
+ 1 1174
= 1270 1457
= 1269 1
+ 1336 1168
= 1460 1348
refl 1460
law 1462
subst 1461 1168 0 1357 1463
= 1269 1366
= 1268 1
* 1334 1334
= 1467 1
+ 1334 1334
spec 1377 1334 1384
* 51 1334
+ 1471 1471
= 1472 1
+ 1334 1471
= 1474 1375
= 1471 1
+ 1181 1181
= 1477 1
+ 51 1181
= 1479 221
spec 56 51 1313
refl 1479
law 1482
subst 1480 1181 51 1481 1483
+ 1 1181
= 1477 1485
refl 1477
law 1487
subst 1486 1181 51 1481 1488
subst 1478 1479 1334 1484 1489
* 51 221
+ 1181 55
= 1491 1492
* 51 8
* 51 5
+ 1495 55
= 1494 1496
all 1497
spec 74 51 1313
spec 1498 51 1499
spec 1493 51 1500
subst 1476 1477 1334 1490 1501
refl 1474
law 1503
subst 1475 1471 1334 1502 1504
+ 1 1471
= 1472 1506
refl 1472
law 1508
subst 1507 1471 1334 1502 1509
subst 1473 1474 1469 1505 1510
* 1334 1
+ 55 55
= 1512 1513
* 1378 1
+ 55 59
= 1515 1516
all 1517
spec 80 51 1313
spec 1518 51 1519
spec 1514 1334 1520
subst 1468 1472 1469 1511 1521
subst 1468 1469 1336 1470 1522
* 1334 959
= 1524 1512
refl 1524
law 1526
subst 1525 959 1334 1418 1527
* 1 959
= 1268 1529
refl 1268
law 1531
subst 1530 959 1334 1418 1532
subst 1466 1524 1467 1528 1533
subst 1466 1467 1336 1523 1534
refl 1269
law 1536
subst 1465 1268 1336 1535 1537
subst 1459 1460 1344 1464 1538
subst 1459 1344 1336 1346 1539
refl 1270
law 1541
subst 1458 1269 1336 1540 1542
subst 1343 1347 1344 1456 1543
subst 1343 1344 1336 1346 1544
refl 1341
law 1546
subst 1342 1270 1336 1545 1547
+ 1 1270
= 1271 1549
= 1267 1
+ 0 1266
= 1552 2
= 1266 1
+ 0 1265
= 1555 2
= 1265 1
= 1243 48
spec 3 51 1313
refl 1243
law 1560
subst 1558 1225 51 1559 1561
* 1 1225
= 1265 1563
= 1252 1
+ 0 1251
= 1566 2
= 1251 1
= 1251 48
= 1241 1
+ 51 1240
= 1571 221
= 1240 1
+ 0 1223
= 1574 2
= 1223 1
= 1223 48
refl 1223
law 1578
subst 1577 1222 0 1352 1579
subst 1576 1168 0 1357 1580
refl 1574
law 1582
subst 1575 1223 0 1581 1583
+ 1 1223
= 1240 1585
= 1232 1
= 1232 48
refl 1232
law 1589
subst 1588 1220 51 1409 1590
subst 1587 1186 0 1443 1591
refl 1240
law 1593
subst 1586 1232 0 1592 1594
subst 1573 1574 1222 1584 1595
subst 1573 1222 0 1352 1596
refl 1571
law 1598
subst 1572 1240 0 1597 1599
+ 1 1240
= 1241 1601
= 1239 1
+ 51 1223
= 1604 221
refl 1604
law 1606
subst 1605 1223 0 1581 1607
= 1239 1585
= 1238 1
= 1238 55
refl 1238
law 1612
subst 1611 1225 51 1559 1613
subst 1610 1181 51 1481 1614
refl 1239
law 1616
subst 1609 1238 51 1615 1617
subst 1603 1604 1220 1608 1618
subst 1603 1220 51 1409 1619
refl 1241
law 1621
subst 1602 1239 51 1620 1622
subst 1570 1571 1220 1600 1623
subst 1570 1220 51 1409 1624
refl 1251
law 1626
subst 1569 1241 51 1625 1627
subst 1568 1186 0 1443 1628
refl 1566
law 1630
subst 1567 1251 0 1629 1631
+ 1 1251
= 1252 1633
= 1250 1
* 1335 1246
* 1335 1
= 1636 1637
= 1246 1
+ 0 1245
= 1640 2
= 1245 1
+ 0 1232
= 1643 2
refl 1643
law 1645
subst 1644 1232 0 1592 1646
+ 1 1232
= 1245 1648
refl 1245
law 1650
subst 1649 1223 0 1581 1651
subst 1642 1643 1222 1647 1652
subst 1642 1222 0 1352 1653
refl 1640
law 1655
subst 1641 1245 0 1654 1656
+ 1 1245
= 1246 1658
= 1244 1
+ 0 1243
= 1661 2
= 1243 1
subst 1663 1186 0 1443 1562
refl 1661
law 1665
subst 1662 1243 0 1664 1666
+ 1 1243
= 1244 1668
= 1231 1
mul0 51
law 1671
= 1231 55
refl 1231
law 1674
subst 1673 1222 0 1352 1675
subst 1670 1167 0 1672 1676
refl 1244
law 1678
subst 1669 1231 0 1677 1679
subst 1660 1661 1222 1667 1680
subst 1660 1222 0 1352 1681
refl 1246
law 1683
subst 1659 1244 0 1682 1684
subst 1639 1640 1222 1657 1685
subst 1639 1222 0 1352 1686
refl 1636
law 1688
subst 1638 1246 0 1687 1689
* 1 1246
= 1250 1691
refl 1250
law 1693
subst 1692 960 1335 1423 1694
subst 1635 1636 1369 1690 1695
subst 1635 1369 0 1371 1696
refl 1252
law 1698
subst 1634 1250 0 1697 1699
subst 1565 1566 1222 1632 1700
subst 1565 1222 0 1352 1701
refl 1265
law 1703
subst 1564 1252 0 1702 1704
subst 1557 1243 1186 1562 1705
subst 1557 1186 0 1443 1706
refl 1555
law 1708
subst 1556 1265 0 1707 1709
+ 1 1265
= 1266 1711
= 1264 1
* 1335 1222
= 1714 1637
refl 1714
law 1716
subst 1715 1222 0 1352 1717
* 1 1222
= 1264 1719
= 1248 1
+ 1335 0
add0 1335
law 1723
+ 1335 1247
+ 1335 1
= 1725 1726
= 1247 1
= 1247 48
refl 1247
law 1730
subst 1729 1246 0 1687 1731
subst 1728 1168 0 1357 1732
refl 1725
law 1734
subst 1727 1247 0 1733 1735
+ 1 1247
= 1248 1737
= 1242 1
* 1335 51
= 1740 1
* 1334 51
+ 1181 1742
= 1743 1
+ 51 1742
= 1745 221
= 1742 1
spec 1514 51 1520
subst 1747 1477 1334 1490 1748
refl 1745
law 1750
subst 1746 1742 1334 1749 1751
+ 1 1742
= 1743 1753
refl 1743
law 1755
subst 1754 1181 51 1481 1756
subst 1744 1745 1335 1752 1757
+ 55 1512
= 1637 1759
spec 1518 1334 1519
spec 1760 51 1761
subst 1741 1743 1335 1758 1762
* 1335 1241
= 1764 1637
refl 1764
law 1766
subst 1765 1241 51 1625 1767
* 1 1241
= 1242 1769
refl 1242
law 1771
subst 1770 960 1335 1423 1772
subst 1739 1764 1740 1768 1773
subst 1739 1740 1335 1763 1774
refl 1248
law 1776
subst 1738 1242 1335 1775 1777
subst 1721 1725 1722 1736 1778
subst 1721 1722 1335 1724 1779
refl 1264
law 1781
subst 1720 1248 1335 1780 1782
subst 1713 1714 1369 1718 1783
subst 1713 1369 0 1371 1784
refl 1266
law 1786
subst 1712 1264 0 1785 1787
subst 1554 1555 1222 1710 1788
subst 1554 1222 0 1352 1789
refl 1552
law 1791
subst 1553 1266 0 1790 1792
+ 1 1266
= 1267 1794
= 1263 1
+ 0 1262
= 1797 2
= 1262 1
* 1 1220
= 1262 1800
= 1235 1
+ 0 1234
= 1803 2
= 1234 1
+ 0 1226
= 1806 2
= 1226 1
= 1226 1563
refl 1226
law 1810
subst 1809 1171 0 1432 1811
subst 1808 1243 1186 1562 1812
subst 1808 1186 0 1443 1813
refl 1806
law 1815
subst 1807 1226 0 1814 1816
+ 1 1226
= 1234 1818
= 1227 1
= 1227 1719
refl 1227
law 1822
subst 1821 1171 0 1432 1823
subst 1820 1223 1168 1580 1824
subst 1820 1168 0 1357 1825
refl 1234
law 1827
subst 1819 1227 0 1826 1828
subst 1805 1806 1222 1817 1829
subst 1805 1222 0 1352 1830
refl 1803
law 1832
subst 1804 1234 0 1831 1833
+ 1 1234
= 1235 1835
= 1233 1
= 1233 1648
refl 1233
law 1839
subst 1838 1231 0 1677 1840
subst 1837 1643 1222 1647 1841
subst 1837 1222 0 1352 1842
refl 1235
law 1844
subst 1836 1233 0 1843 1845
subst 1802 1803 1222 1834 1846
subst 1802 1222 0 1352 1847
refl 1262
law 1849
subst 1801 1235 0 1848 1850
subst 1799 1232 1186 1591 1851
subst 1799 1186 0 1443 1852
refl 1797
law 1854
subst 1798 1262 0 1853 1855
+ 1 1262
= 1263 1857
= 1261 1
= 1261 1719
= 1229 1
+ 51 1228
= 1862 221
= 1228 1
+ 0 1227
= 1865 2
refl 1865
law 1867
subst 1866 1227 0 1826 1868
+ 1 1227
= 1228 1870
refl 1228
law 1872
subst 1871 1226 0 1814 1873
subst 1864 1865 1222 1869 1874
subst 1864 1222 0 1352 1875
refl 1862
law 1877
subst 1863 1228 0 1876 1878
+ 1 1228
= 1229 1880
= 1224 1
= 1224 1585
= 1221 1
= 1221 55
refl 1221
law 1886
subst 1885 1220 51 1409 1887
subst 1884 1181 51 1481 1888
refl 1224
law 1890
subst 1883 1221 51 1889 1891
subst 1882 1604 1220 1608 1892
subst 1882 1220 51 1409 1893
refl 1229
law 1895
subst 1881 1224 51 1894 1896
subst 1861 1862 1220 1879 1897
subst 1861 1220 51 1409 1898
refl 1261
law 1900
subst 1860 1229 51 1899 1901
subst 1859 1231 1167 1676 1902
subst 1859 1167 0 1672 1903
refl 1263
law 1905
subst 1858 1261 0 1904 1906
subst 1796 1797 1222 1856 1907
subst 1796 1222 0 1352 1908
refl 1267
law 1910
subst 1795 1263 0 1909 1911
subst 1551 1552 1222 1793 1912
subst 1551 1222 0 1352 1913
refl 1271
law 1915
subst 1550 1267 0 1914 1916
subst 1338 1341 1339 1548 1917
subst 1338 1339 1336 1340 1918
subst 1337 1271 1336 1919 1916
+ 1336 1259
= 1921 1348
= 1259 1
+ 0 1177
= 1924 2
= 1177 1
+ 0 1172
= 1927 2
refl 1927
law 1929
subst 1928 1172 0 1448 1930
+ 1 1172
= 1177 1932
refl 1177
law 1934
subst 1933 1173 0 1436 1935
subst 1926 1927 1222 1931 1936
subst 1926 1222 0 1352 1937
refl 1924
law 1939
subst 1925 1177 0 1938 1940
+ 1 1177
= 1259 1942
= 1258 1
+ 0 1257
= 1945 2
= 1257 1
* 0 1334
spec 49 1334 1313
= 1257 48
refl 1257
law 1951
subst 1950 959 1334 1418 1952
subst 1947 1948 0 1949 1953
refl 1945
law 1955
subst 1946 1257 0 1954 1956
+ 1 1257
= 1258 1958
= 1256 1
* 1334 0
mul0 1334
law 1962
= 1256 1358
refl 1256
law 1965
subst 1964 959 1334 1418 1966
subst 1960 1961 0 1963 1967
refl 1258
law 1969
subst 1959 1256 0 1968 1970
subst 1944 1945 1222 1957 1971
subst 1944 1222 0 1352 1972
refl 1259
law 1974
subst 1943 1258 0 1973 1975
subst 1923 1924 1222 1941 1976
subst 1923 1222 0 1352 1977
refl 1921
law 1979
subst 1922 1259 0 1978 1980
+ 1 1259
= 1260 1982
= 1255 1
+ 51 1254
= 1985 221
= 1254 1
+ 1335 1253
= 1988 1726
= 1253 1
= 1253 1719
refl 1253
law 1992
subst 1991 1252 0 1702 1993
subst 1990 1223 1168 1580 1994
subst 1990 1168 0 1357 1995
refl 1988
law 1997
subst 1989 1253 0 1996 1998
+ 1 1253
= 1254 2000
= 1249 1
* 1335 1225
= 2003 1637
refl 2003
law 2005
subst 2004 1225 51 1559 2006
= 1249 1563
refl 1249
law 2009
subst 2008 1248 1335 1780 2010
subst 2002 2003 1740 2007 2011
subst 2002 1740 1335 1763 2012
refl 1254
law 2014
subst 2001 1249 1335 2013 2015
subst 1987 1988 1722 1999 2016
subst 1987 1722 1335 1724 2017
refl 1985
law 2019
subst 1986 1254 1335 2018 2020
+ 1 1254
= 1255 2022
= 1237 1
+ 51 1236
= 2025 221
= 1236 1
= 1236 1719
refl 1236
law 2029
subst 2028 1235 0 1848 2030
subst 2027 1223 1168 1580 2031
subst 2027 1168 0 1357 2032
refl 2025
law 2034
subst 2026 1236 0 2033 2035
+ 1 1236
= 1237 2037
= 1230 1
= 1230 1800
refl 1230
law 2041
subst 2040 1229 51 1899 2042
subst 2039 1221 1181 1888 2043
subst 2039 1181 51 1481 2044
refl 1237
law 2046
subst 2038 1230 51 2045 2047
subst 2024 2025 1220 2036 2048
subst 2024 1220 51 1409 2049
refl 1255
law 2051
subst 2023 1237 51 2050 2052
subst 1984 1985 1336 2021 2053
refl 1260
law 2055
subst 1983 1255 1336 2054 2056
subst 1333 1921 1344 1981 2057
subst 1333 1344 1336 1346 2058
subst 1333 1336 1271 1920 2059
mp 1272 1313 2060
= 1282 1
= 1 1293
= 1293 1
+ 0 1334
spec 3 1334 1313
+ 0 1292
= 2067 2
= 1292 1
+ 1334 1291
= 2070 1375
= 1291 1
= 1291 1366
refl 1291
law 2074
subst 2073 1257 0 1954 2075
subst 2072 1361 1222 1365 2076
subst 2072 1222 0 1352 2077
refl 2070
law 2079
subst 2071 1291 0 2078 2080
+ 1 1291
= 1292 2082
= 1290 1
+ 1334 1168
= 2085 1375
refl 2085
law 2087
subst 2086 1168 0 1357 2088
= 1290 1366
= 1289 1
= 1289 52
refl 1289
law 2093
subst 2092 959 1334 1418 2094
subst 2091 1742 1334 1749 2095
refl 1290
law 2097
subst 2090 1289 1334 2096 2098
subst 2084 2085 1389 2089 2099
subst 2084 1389 1334 1393 2100
refl 1292
law 2102
subst 2083 1290 1334 2101 2103
subst 2069 2070 1389 2081 2104
subst 2069 1389 1334 1393 2105
refl 2067
law 2107
subst 2068 1292 1334 2106 2108
+ 1 1292
= 1293 2110
= 1288 1
+ 0 1287
= 2113 2
= 1287 1
+ 0 1286
= 2116 2
= 1286 1
= 1286 1800
refl 1286
law 2120
subst 2119 1246 0 1687 2121
subst 2118 1232 1186 1591 2122
subst 2118 1186 0 1443 2123
refl 2116
law 2125
subst 2117 1286 0 2124 2126
+ 1 1286
= 1287 2128
= 1285 1
= 1285 1719
refl 1285
law 2132
subst 2131 1241 51 1625 2133
subst 2130 1231 1167 1676 2134
subst 2130 1167 0 1672 2135
refl 1287
law 2137
subst 2129 1285 0 2136 2138
subst 2115 2116 1222 2127 2139
subst 2115 1222 0 1352 2140
refl 2113
law 2142
subst 2114 1287 0 2141 2143
+ 1 1287
= 1288 2145
= 1284 1
+ 0 1283
= 2148 2
= 1283 1
= 1283 1563
refl 1283
law 2152
subst 2151 1235 0 1848 2153
subst 2150 1243 1186 1562 2154
subst 2150 1186 0 1443 2155
refl 2148
law 2157
subst 2149 1283 0 2156 2158
+ 1 1283
= 1284 2160
refl 1284
law 2162
subst 2161 1261 0 1904 2163
subst 2147 2148 1222 2159 2164
subst 2147 1222 0 1352 2165
refl 1288
law 2167
subst 2146 1284 0 2166 2168
subst 2112 2113 1222 2144 2169
subst 2112 1222 0 1352 2170
refl 1293
law 2172
subst 2111 1288 0 2171 2173
subst 2064 2067 2065 2109 2174
subst 2064 2065 1334 2066 2175
subst 2063 1293 1334 2176 2173
+ 1334 1281
= 2178 1375
= 1281 1
+ 0 1280
= 2181 2
= 1280 1
= 1280 1958
refl 1280
law 2185
subst 2184 1168 0 1357 2186
subst 2183 1945 1222 1957 2187
subst 2183 1222 0 1352 2188
refl 2181
law 2190
subst 2182 1280 0 2189 2191
+ 1 1280
= 1281 2193
= 1279 1
+ 0 1186
= 2196 2
refl 2196
law 2198
subst 2197 1186 0 1443 2199
+ 1 1186
= 1279 2201
refl 1279
law 2203
subst 2202 1256 0 1968 2204
subst 2195 2196 1222 2200 2205
subst 2195 1222 0 1352 2206
refl 1281
law 2208
subst 2194 1279 0 2207 2209
subst 2180 2181 1222 2192 2210
subst 2180 1222 0 1352 2211
refl 2178
law 2213
subst 2179 1281 0 2212 2214
+ 1 1281
= 1282 2216
= 1278 1
+ 51 1277
= 2219 221
= 1277 1
+ 51 1276
= 2222 221
= 1276 1
= 1276 1719
refl 1276
law 2226
subst 2225 1246 0 1687 2227
subst 2224 1223 1168 1580 2228
subst 2224 1168 0 1357 2229
refl 2222
law 2231
subst 2223 1276 0 2230 2232
+ 1 1276
= 1277 2234
= 1275 1
= 1275 1800
refl 1275
law 2238
subst 2237 1241 51 1625 2239
subst 2236 1221 1181 1888 2240
subst 2236 1181 51 1481 2241
refl 1277
law 2243
subst 2235 1275 51 2242 2244
subst 2221 2222 1220 2233 2245
subst 2221 1220 51 1409 2246
refl 2219
law 2248
subst 2220 1277 51 2247 2249
+ 1 1277
= 1278 2251
= 1274 1
= 1274 2037
= 1273 1
= 1273 1563
refl 1273
law 2257
subst 2256 1229 51 1899 2258
subst 2255 1238 1181 1614 2259
subst 2255 1181 51 1481 2260
refl 1274
law 2262
subst 2254 1273 51 2261 2263
subst 2253 2025 1220 2036 2264
subst 2253 1220 51 1409 2265
refl 1278
law 2267
subst 2252 1274 51 2266 2268
subst 2218 2219 1334 2250 2269
refl 1282
law 2271
subst 2217 1278 1334 2270 2272
subst 2062 2178 1389 2215 2273
subst 2062 1389 1334 1393 2274
subst 2062 1334 1293 2177 2275
mp 1294 2061 2276
intro 2277
mp 1297 1332 2278
intro 2279
= 1198 1
= 1 1203
= 1203 1
+ 0 1335
spec 3 1335 1313
+ 0 960
= 2286 2
refl 2286
law 2288
subst 2287 960 1335 1423 2289
+ 1 960
= 1203 2291
= 1202 1
+ 0 1201
= 2294 2
= 1201 1
+ 0 1200
= 2297 2
= 1200 1
= 1200 52
= 1194 1
+ 0 1193
= 2302 2
= 1193 1
= 1193 48
= 1184 1
+ 51 1183
= 2307 221
= 1183 1
= 1183 1366
refl 1183
law 2311
subst 2310 1168 0 1357 2312
subst 2309 1361 1222 1365 2313
subst 2309 1222 0 1352 2314
refl 2307
law 2316
subst 2308 1183 0 2315 2317
+ 1 1183
= 1184 2319
= 1182 1
+ 51 1168
= 2322 221
refl 2322
law 2324
subst 2323 1168 0 1357 2325
= 1182 1366
refl 1182
law 2328
subst 2327 1181 51 1481 2329
subst 2321 2322 1220 2326 2330
subst 2321 1220 51 1409 2331
refl 1184
law 2333
subst 2320 1182 51 2332 2334
subst 2306 2307 1220 2318 2335
subst 2306 1220 51 1409 2336
refl 1193
law 2338
subst 2305 1184 51 2337 2339
subst 2304 1186 0 1443 2340
refl 2302
law 2342
subst 2303 1193 0 2341 2343
+ 1 1193
= 1194 2345
= 1192 1
* 1335 1188
= 2348 1637
= 1188 1
+ 0 1183
= 2351 2
refl 2351
law 2353
subst 2352 1183 0 2315 2354
= 1188 2319
= 1187 1
= 1187 2201
refl 1187
law 2359
subst 2358 1167 0 1672 2360
subst 2357 2196 1222 2200 2361
subst 2357 1222 0 1352 2362
refl 1188
law 2364
subst 2356 1187 0 2363 2365
subst 2350 2351 1222 2355 2366
subst 2350 1222 0 1352 2367
refl 2348
law 2369
subst 2349 1188 0 2368 2370
* 1 1188
= 1192 2372
refl 1192
law 2374
subst 2373 960 1335 1423 2375
subst 2347 2348 1369 2371 2376
subst 2347 1369 0 1371 2377
refl 1194
law 2379
subst 2346 1192 0 2378 2380
subst 2301 2302 1222 2344 2381
subst 2301 1222 0 1352 2382
refl 1200
law 2384
subst 2300 1194 0 2383 2385
subst 2299 1186 0 1443 2386
refl 2297
law 2388
subst 2298 1200 0 2387 2389
+ 1 1200
= 1201 2391
= 1199 1
= 1199 1358
= 1190 1
+ 1335 1189
= 2396 1726
= 1189 1
= 1189 48
refl 1189
law 2400
subst 2399 1188 0 2368 2401
subst 2398 1168 0 1357 2402
refl 2396
law 2404
subst 2397 1189 0 2403 2405
+ 1 1189
= 1190 2407
= 1185 1
* 1335 1184
= 2410 1637
refl 2410
law 2412
subst 2411 1184 51 2337 2413
* 1 1184
= 1185 2415
refl 1185
law 2417
subst 2416 960 1335 1423 2418
subst 2409 2410 1740 2414 2419
subst 2409 1740 1335 1763 2420
refl 1190
law 2422
subst 2408 1185 1335 2421 2423
subst 2395 2396 1722 2406 2424
subst 2395 1722 1335 1724 2425
refl 1199
law 2427
subst 2394 1190 1335 2426 2428
subst 2393 1369 0 1371 2429
refl 1201
law 2431
subst 2392 1199 0 2430 2432
subst 2296 2297 1222 2390 2433
subst 2296 1222 0 1352 2434
refl 2294
law 2436
subst 2295 1201 0 2435 2437
+ 1 1201
= 1202 2439
= 1180 1
+ 0 1179
= 2442 2
= 1179 1
= 1179 1358
= 1178 1
= 1178 1942
= 1169 1
= 1169 1366
refl 1169
law 2450
subst 2449 1167 0 1672 2451
subst 2448 1361 1222 1365 2452
subst 2448 1222 0 1352 2453
refl 1178
law 2455
subst 2447 1169 0 2454 2456
subst 2446 1924 1222 1941 2457
subst 2446 1222 0 1352 2458
refl 1179
law 2460
subst 2445 1178 0 2459 2461
subst 2444 1168 0 1357 2462
refl 2442
law 2464
subst 2443 1179 0 2463 2465
+ 1 1179
= 1180 2467
= 1176 1
= 1176 1358
= 1175 1
+ 0 1174
= 2472 2
refl 2472
law 2474
subst 2473 1174 0 1453 2475
= 1175 1457
refl 1175
law 2478
subst 2477 1169 0 2454 2479
subst 2471 2472 1222 2476 2480
subst 2471 1222 0 1352 2481
refl 1176
law 2483
subst 2470 1175 0 2482 2484
subst 2469 1168 0 1357 2485
refl 1180
law 2487
subst 2468 1176 0 2486 2488
subst 2441 2442 1222 2466 2489
subst 2441 1222 0 1352 2490
refl 1202
law 2492
subst 2440 1180 0 2491 2493
subst 2293 2294 1222 2438 2494
subst 2293 1222 0 1352 2495
refl 1203
law 2497
subst 2292 1202 0 2496 2498
subst 2283 2286 2284 2290 2499
subst 2283 2284 1335 2285 2500
subst 2282 1203 1335 2501 2498
+ 1 0
= 1198 2503
= 1197 1
+ 0 1196
= 2506 2
= 1196 1
+ 1335 1195
= 2509 1726
= 1195 1
= 1195 1358
refl 1195
law 2513
subst 2512 1194 0 2383 2514
subst 2511 1168 0 1357 2515
refl 2509
law 2517
subst 2510 1195 0 2516 2518
+ 1 1195
= 1196 2520
= 1191 1
= 1191 52
refl 1191
law 2524
subst 2523 1190 1335 2426 2525
subst 2522 1740 1335 1763 2526
refl 1196
law 2528
subst 2521 1191 1335 2527 2529
subst 2508 2509 1722 2519 2530
subst 2508 1722 1335 1724 2531
refl 2506
law 2533
subst 2507 1196 1335 2532 2534
+ 1 1196
= 1197 2536
refl 1197
law 2538
subst 2537 1180 0 2491 2539
subst 2505 2506 2284 2535 2540
subst 2505 2284 1335 2285 2541
refl 1198
law 2543
subst 2504 1197 1335 2542 2544
subst 2281 1722 1335 1724 2545
subst 2281 1335 1203 2502 2546
mp 1204 1313 2547
= 1211 1
= 1 1215
= 1215 1
= 1215 2503
= 1214 1
+ 0 1209
= 2554 2
= 1209 1
+ 0 1208
= 2557 2
= 1208 1
= 1208 1358
refl 1208
law 2561
subst 2560 1188 0 2368 2562
subst 2559 1168 0 1357 2563
refl 2557
law 2565
subst 2558 1208 0 2564 2566
+ 1 1208
= 1209 2568
= 1207 1
= 1207 1358
refl 1207
law 2572
subst 2571 1184 51 2337 2573
subst 2570 1167 0 1672 2574
refl 1209
law 2576
subst 2569 1207 0 2575 2577
subst 2556 2557 1222 2567 2578
subst 2556 1222 0 1352 2579
refl 2554
law 2581
subst 2555 1209 0 2580 2582
+ 1 1209
= 1214 2584
= 1213 1
+ 0 1212
= 2587 2
= 1212 1
= 1212 52
refl 1212
law 2591
subst 2590 1178 0 2459 2592
subst 2589 1186 0 1443 2593
refl 2587
law 2595
subst 2588 1212 0 2594 2596
+ 1 1212
= 1213 2598
refl 1213
law 2600
subst 2599 1176 0 2486 2601
subst 2586 2587 1222 2597 2602
subst 2586 1222 0 1352 2603
refl 1214
law 2605
subst 2585 1213 0 2604 2606
subst 2553 2554 1222 2583 2607
subst 2553 1222 0 1352 2608
refl 1215
law 2610
subst 2552 1214 0 2609 2611
subst 2551 1222 0 1352 2612
subst 2550 1215 0 2613 2611
= 1211 2503
= 1210 1
= 1210 2584
= 1206 1
= 1206 2467
= 1205 1
= 1205 52
refl 1205
law 2622
subst 2621 1175 0 2482 2623
subst 2620 1186 0 1443 2624
refl 1206
law 2626
subst 2619 1205 0 2625 2627
subst 2618 2442 1222 2466 2628
subst 2618 1222 0 1352 2629
refl 1210
law 2631
subst 2617 1206 0 2630 2632
subst 2616 2554 1222 2583 2633
subst 2616 1222 0 1352 2634
refl 1211
law 2636
subst 2615 1210 0 2635 2637
subst 2549 1222 0 1352 2638
subst 2549 0 1215 2614 2639
mp 1216 2548 2640
intro 2641
mp 1219 2280 2642
intro 2643
v n12
+ 2645 963
* 2646 132
+ 2647 1077
* 960 1078
+ 2649 1088
* 2650 17
* 0 1078
+ 1082 2652
* 2653 5
+ 2651 2654
+ 2648 2655
* 2645 117
+ 2657 1021
* 960 955
+ 2659 969
* 2660 5
* 0 955
+ 962 2662
* 2663 17
+ 2661 2664
+ 2658 2665
* 743 132
+ 1032 2667
* 960 676
+ 2669 1101
* 2670 5
* 0 676
+ 1096 2672
* 2673 17
+ 2671 2674
+ 2668 2675
+ 2666 2676
+ 2656 2677
= 2678 1
* 1 132
* 1 283
* 1 963
* 1 961
* 5 132
* 5 283
* 5 963
* 5 961
* 17 676
* 17 743
* 17 955
* 17 952
* 117 676
* 117 743
* 117 955
* 117 952
+ 2694 2695
+ 2693 2696
+ 2692 2697
+ 2691 2698
+ 2690 2699
+ 2689 2700
+ 2688 2701
+ 2687 2702
+ 2687 2703
+ 2687 2704
+ 2686 2705
+ 2686 2706
+ 2686 2707
+ 2685 2708
+ 2685 2709
+ 2685 2710
+ 2684 2711
+ 2684 2712
+ 2684 2713
+ 2683 2714
+ 2683 2715
+ 2683 2716
+ 2682 2717
+ 2682 2718
+ 2682 2719
+ 2681 2720
+ 2681 2721
+ 2681 2722
+ 2680 2723
+ 2680 2724
+ 2680 2725
* 2646 117
* 1076 132
+ 2727 2728
* 2650 5
* 2653 17
+ 2730 2731
+ 2729 2732
* 2645 132
+ 2734 1004
* 2660 17
* 2663 5
+ 2736 2737
+ 2735 2738
* 963 132
+ 2740 1115
* 2670 17
* 2673 5
+ 2742 2743
+ 2741 2744
+ 2739 2745
+ 2733 2746
= 1 2747
= 2747 1
+ 2692 2694
+ 2691 2750
+ 2689 2751
+ 2686 2752
+ 2686 2753
+ 2686 2754
+ 2684 2755
+ 2684 2756
+ 2684 2757
+ 2683 2758
+ 2683 2759
+ 2683 2760
+ 2681 2761
+ 2681 2762
+ 2681 2763
+ 2693 2695
+ 2690 2765
+ 2688 2766
+ 2687 2767
+ 2687 2768
+ 2687 2769
+ 2685 2770
+ 2685 2771
+ 2685 2772
+ 2682 2773
+ 2682 2774
+ 2682 2775
+ 2680 2776
+ 2680 2777
+ 2680 2778
+ 2764 2779
* 5 676
* 5 955
* 17 283
* 17 961
* 117 963
* 117 2645
* 132 743
* 132 952
+ 2787 2788
+ 2786 2789
+ 2785 2790
+ 2784 2791
+ 2784 2792
+ 2784 2793
+ 2783 2794
+ 2783 2795
+ 2783 2796
+ 2782 2797
+ 2782 2798
+ 2782 2799
+ 2781 2800
+ 2781 2801
+ 2781 2802
* 132 963
* 132 2645
+ 2804 2805
+ 2695 2806
+ 2693 2807
+ 2690 2808
+ 2690 2809
+ 2690 2810
+ 2688 2811
+ 2688 2812
+ 2688 2813
+ 2687 2814
+ 2687 2815
+ 2687 2816
+ 2685 2817
+ 2685 2818
+ 2685 2819
+ 2803 2820
= 2821 1
+ 2680 2722
+ 2680 2823
+ 2680 2824
+ 2681 2825
+ 2788 2805
+ 2804 2827
+ 2787 2828
+ 2786 2829
+ 2695 2830
+ 2785 2831
+ 2693 2832
+ 2690 2833
+ 2690 2834
+ 2690 2835
+ 2784 2836
+ 2784 2837
+ 2784 2838
+ 2688 2839
+ 2688 2840
+ 2688 2841
+ 2783 2842
+ 2783 2843
+ 2783 2844
+ 2782 2845
+ 2782 2846
+ 2782 2847
+ 2687 2848
+ 2687 2849
+ 2687 2850
+ 2781 2851
+ 2781 2852
+ 2685 2853
+ 2685 2854
+ 2685 2855
+ 2781 2856
= 2857 1
+ 2681 2824
+ 2680 2859
+ 2781 2855
+ 2685 2861
+ 2685 1
= 2862 2863
= 2861 1
+ 2681 2823
+ 2680 2866
+ 2781 2854
+ 2685 2868
= 2869 2863
+ 2781 2863
+ 2781 1
+ 2685 2872
= 2871 2873
+ 2689 8
+ 2689 1
+ 5 2876
= 2875 2877
all 2878
spec 34 2681 1313
spec 2879 2680 2880
spec 2874 2722 2881
refl 2867
law 2883
subst 2870 2866 2724 2882 2884
spec 2874 2823 2881
subst 2865 2867 2725 2885 2886
refl 2860
law 2888
subst 2864 2859 2725 2887 2889
spec 2874 2824 2881
subst 2858 2860 2726 2890 2891
+ 2763 2779
+ 2681 2893
+ 2802 2820
+ 2781 2895
= 2896 2872
= 2895 1
+ 2680 2721
+ 2680 2899
+ 2680 2900
+ 2681 2901
+ 2685 2852
+ 2685 2903
+ 2685 2904
+ 2781 2905
= 2906 1
+ 2681 2900
+ 2680 2908
+ 2781 2904
+ 2685 2910
= 2911 2863
= 2910 1
+ 2681 2899
+ 2680 2914
+ 2781 2903
+ 2685 2916
= 2917 2863
spec 2874 2721 2881
refl 2915
law 2920
subst 2918 2914 2823 2919 2921
spec 2874 2899 2881
subst 2913 2915 2824 2922 2923
refl 2909
law 2925
subst 2912 2908 2824 2924 2926
spec 2874 2900 2881
subst 2907 2909 2825 2927 2928
+ 2762 2779
+ 2681 2930
+ 2801 2820
+ 2781 2932
= 2933 2872
= 2932 1
+ 2680 2720
+ 2680 2936
+ 2680 2937
+ 2681 2938
+ 2685 2851
+ 2685 2940
+ 2685 2941
+ 2781 2942
= 2943 1
+ 2681 2937
+ 2680 2945
+ 2781 2941
+ 2685 2947
= 2948 2863
= 2947 1
+ 2681 2936
+ 2680 2951
+ 2781 2940
+ 2685 2953
= 2954 2863
spec 2874 2720 2881
refl 2952
law 2957
subst 2955 2951 2899 2956 2958
spec 2874 2936 2881
subst 2950 2952 2900 2959 2960
refl 2946
law 2962
subst 2949 2945 2900 2961 2963
spec 2874 2937 2881
subst 2944 2946 2901 2964 2965
+ 2761 2779
+ 2681 2967
+ 2800 2820
+ 2781 2969
= 2970 2872
= 2969 1
+ 2682 2716
+ 2682 2973
+ 2682 2974
+ 2680 2975
+ 2680 2976
+ 2680 2977
+ 2683 2978
+ 2687 2847
+ 2687 2980
+ 2687 2981
+ 2685 2982
+ 2685 2983
+ 2685 2984
+ 2782 2985
= 2986 1
+ 2683 2977
+ 2680 2988
+ 2782 2984
+ 2685 2990
= 2991 2863
= 2990 1
+ 2683 2976
+ 2680 2994
+ 2782 2983
+ 2685 2996
= 2997 2863
= 2996 1
+ 2683 2975
+ 2680 3000
+ 2782 2982
+ 2685 3002
= 3003 2863
= 3002 1
+ 2683 2974
+ 2682 3006
+ 2782 2981
+ 2687 3008
+ 2687 1
= 3009 3010
= 3008 1
+ 2683 2973
+ 2682 3013
+ 2782 2980
+ 2687 3015
= 3016 3010
+ 2782 3010
+ 2782 1
+ 2687 3019
= 3018 3020
+ 2691 8
+ 2691 1
+ 5 3023
= 3022 3024
all 3025
spec 34 2683 1313
spec 3026 2682 3027
spec 3021 2716 3028
refl 3014
law 3030
subst 3017 3013 2718 3029 3031
spec 3021 2973 3028
subst 3012 3014 2719 3032 3033
refl 3007
law 3035
subst 3011 3006 2719 3034 3036
spec 3021 2974 3028
subst 3005 3007 2720 3037 3038
refl 3001
law 3040
subst 3004 3000 2720 3039 3041
+ 2782 2863
+ 2685 3019
= 3043 3044
spec 3026 2680 3027
spec 3045 2975 3046
subst 2999 3001 2936 3042 3047
refl 2995
law 3049
subst 2998 2994 2936 3048 3050
spec 3045 2976 3046
subst 2993 2995 2937 3051 3052
refl 2989
law 3054
subst 2992 2988 2937 3053 3055
spec 3045 2977 3046
subst 2987 2989 2938 3056 3057
+ 2760 2779
+ 2683 3059
+ 2799 2820
+ 2782 3061
= 3062 3019
= 3061 1
+ 2682 2715
+ 2682 3065
+ 2682 3066
+ 2680 3067
+ 2680 3068
+ 2680 3069
+ 2683 3070
+ 2687 2846
+ 2687 3072
+ 2687 3073
+ 2685 3074
+ 2685 3075
+ 2685 3076
+ 2782 3077
= 3078 1
+ 2683 3069
+ 2680 3080
+ 2782 3076
+ 2685 3082
= 3083 2863
= 3082 1
+ 2683 3068
+ 2680 3086
+ 2782 3075
+ 2685 3088
= 3089 2863
= 3088 1
+ 2683 3067
+ 2680 3092
+ 2782 3074
+ 2685 3094
= 3095 2863
= 3094 1
+ 2683 3066
+ 2682 3098
+ 2782 3073
+ 2687 3100
= 3101 3010
= 3100 1
+ 2683 3065
+ 2682 3104
+ 2782 3072
+ 2687 3106
= 3107 3010
spec 3021 2715 3028
refl 3105
law 3110
subst 3108 3104 2973 3109 3111
spec 3021 3065 3028
subst 3103 3105 2974 3112 3113
refl 3099
law 3115
subst 3102 3098 2974 3114 3116
spec 3021 3066 3028
subst 3097 3099 2975 3117 3118
refl 3093
law 3120
subst 3096 3092 2975 3119 3121
spec 3045 3067 3046
subst 3091 3093 2976 3122 3123
refl 3087
law 3125
subst 3090 3086 2976 3124 3126
spec 3045 3068 3046
subst 3085 3087 2977 3127 3128
refl 3081
law 3130
subst 3084 3080 2977 3129 3131
spec 3045 3069 3046
subst 3079 3081 2978 3132 3133
+ 2759 2779
+ 2683 3135
+ 2798 2820
+ 2782 3137
= 3138 3019
= 3137 1
+ 2682 2714
+ 2682 3141
+ 2682 3142
+ 2680 3143
+ 2680 3144
+ 2680 3145
+ 2683 3146
+ 2687 2845
+ 2687 3148
+ 2687 3149
+ 2685 3150
+ 2685 3151
+ 2685 3152
+ 2782 3153
= 3154 1
+ 2683 3145
+ 2680 3156
+ 2782 3152
+ 2685 3158
= 3159 2863
= 3158 1
+ 2683 3144
+ 2680 3162
+ 2782 3151
+ 2685 3164
= 3165 2863
= 3164 1
+ 2683 3143
+ 2680 3168
+ 2782 3150
+ 2685 3170
= 3171 2863
= 3170 1
+ 2683 3142
+ 2682 3174
+ 2782 3149
+ 2687 3176
= 3177 3010
= 3176 1
+ 2683 3141
+ 2682 3180
+ 2782 3148
+ 2687 3182
= 3183 3010
spec 3021 2714 3028
refl 3181
law 3186
subst 3184 3180 3065 3185 3187
spec 3021 3141 3028
subst 3179 3181 3066 3188 3189
refl 3175
law 3191
subst 3178 3174 3066 3190 3192
spec 3021 3142 3028
subst 3173 3175 3067 3193 3194
refl 3169
law 3196
subst 3172 3168 3067 3195 3197
spec 3045 3143 3046
subst 3167 3169 3068 3198 3199
refl 3163
law 3201
subst 3166 3162 3068 3200 3202
spec 3045 3144 3046
subst 3161 3163 3069 3203 3204
refl 3157
law 3206
subst 3160 3156 3069 3205 3207
spec 3045 3145 3046
subst 3155 3157 3070 3208 3209
+ 2758 2779
+ 2683 3211
+ 2797 2820
+ 2782 3213
= 3214 3019
= 3213 1
+ 2682 2713
+ 2682 3217
+ 2682 3218
+ 2680 3219
+ 2680 3220
+ 2680 3221
+ 2684 3222
+ 2687 2844
+ 2687 3224
+ 2687 3225
+ 2685 3226
+ 2685 3227
+ 2685 3228
+ 2783 3229
= 3230 1
+ 2684 3221
+ 2680 3232
+ 2783 3228
+ 2685 3234
= 3235 2863
= 3234 1
+ 2684 3220
+ 2680 3238
+ 2783 3227
+ 2685 3240
= 3241 2863
= 3240 1
+ 2684 3219
+ 2680 3244
+ 2783 3226
+ 2685 3246
= 3247 2863
= 3246 1
+ 2684 3218
+ 2682 3250
+ 2783 3225
+ 2687 3252
= 3253 3010
= 3252 1
+ 2684 3217
+ 2682 3256
+ 2783 3224
+ 2687 3258
= 3259 3010
+ 2783 3010
+ 2783 1
+ 2687 3262
= 3261 3263
+ 2692 8
+ 2692 1
+ 5 3266
= 3265 3267
all 3268
spec 34 2684 1313
spec 3269 2682 3270
spec 3264 2713 3271
refl 3257
law 3273
subst 3260 3256 3141 3272 3274
spec 3264 3217 3271
subst 3255 3257 3142 3275 3276
refl 3251
law 3278
subst 3254 3250 3142 3277 3279
spec 3264 3218 3271
subst 3249 3251 3143 3280 3281
refl 3245
law 3283
subst 3248 3244 3143 3282 3284
+ 2783 2863
+ 2685 3262
= 3286 3287
spec 3269 2680 3270
spec 3288 3219 3289
subst 3243 3245 3144 3285 3290
refl 3239
law 3292
subst 3242 3238 3144 3291 3293
spec 3288 3220 3289
subst 3237 3239 3145 3294 3295
refl 3233
law 3297
subst 3236 3232 3145 3296 3298
spec 3288 3221 3289
subst 3231 3233 3146 3299 3300
+ 2757 2779
+ 2684 3302
+ 2796 2820
+ 2783 3304
= 3305 3262
= 3304 1
+ 2682 2712
+ 2682 3308
+ 2682 3309
+ 2680 3310
+ 2680 3311
+ 2680 3312
+ 2684 3313
+ 2687 2843
+ 2687 3315
+ 2687 3316
+ 2685 3317
+ 2685 3318
+ 2685 3319
+ 2783 3320
= 3321 1
+ 2684 3312
+ 2680 3323
+ 2783 3319
+ 2685 3325
= 3326 2863
= 3325 1
+ 2684 3311
+ 2680 3329
+ 2783 3318
+ 2685 3331
= 3332 2863
= 3331 1
+ 2684 3310
+ 2680 3335
+ 2783 3317
+ 2685 3337
= 3338 2863
= 3337 1
+ 2684 3309
+ 2682 3341
+ 2783 3316
+ 2687 3343
= 3344 3010
= 3343 1
+ 2684 3308
+ 2682 3347
+ 2783 3315
+ 2687 3349
= 3350 3010
spec 3264 2712 3271
refl 3348
law 3353
subst 3351 3347 3217 3352 3354
spec 3264 3308 3271
subst 3346 3348 3218 3355 3356
refl 3342
law 3358
subst 3345 3341 3218 3357 3359
spec 3264 3309 3271
subst 3340 3342 3219 3360 3361
refl 3336
law 3363
subst 3339 3335 3219 3362 3364
spec 3288 3310 3289
subst 3334 3336 3220 3365 3366
refl 3330
law 3368
subst 3333 3329 3220 3367 3369
spec 3288 3311 3289
subst 3328 3330 3221 3370 3371
refl 3324
law 3373
subst 3327 3323 3221 3372 3374
spec 3288 3312 3289
subst 3322 3324 3222 3375 3376
+ 2756 2779
+ 2684 3378
+ 2795 2820
+ 2783 3380
= 3381 3262
= 3380 1
+ 2682 2711
+ 2682 3384
+ 2682 3385
+ 2680 3386
+ 2680 3387
+ 2680 3388
+ 2684 3389
+ 2687 2842
+ 2687 3391
+ 2687 3392
+ 2685 3393
+ 2685 3394
+ 2685 3395
+ 2783 3396
= 3397 1
+ 2684 3388
+ 2680 3399
+ 2783 3395
+ 2685 3401
= 3402 2863
= 3401 1
+ 2684 3387
+ 2680 3405
+ 2783 3394
+ 2685 3407
= 3408 2863
= 3407 1
+ 2684 3386
+ 2680 3411
+ 2783 3393
+ 2685 3413
= 3414 2863
= 3413 1
+ 2684 3385
+ 2682 3417
+ 2783 3392
+ 2687 3419
= 3420 3010
= 3419 1
+ 2684 3384
+ 2682 3423
+ 2783 3391
+ 2687 3425
= 3426 3010
spec 3264 2711 3271
refl 3424
law 3429
subst 3427 3423 3308 3428 3430
spec 3264 3384 3271
subst 3422 3424 3309 3431 3432
refl 3418
law 3434
subst 3421 3417 3309 3433 3435
spec 3264 3385 3271
subst 3416 3418 3310 3436 3437
refl 3412
law 3439
subst 3415 3411 3310 3438 3440
spec 3288 3386 3289
subst 3410 3412 3311 3441 3442
refl 3406
law 3444
subst 3409 3405 3311 3443 3445
spec 3288 3387 3289
subst 3404 3406 3312 3446 3447
refl 3400
law 3449
subst 3403 3399 3312 3448 3450
spec 3288 3388 3289
subst 3398 3400 3313 3451 3452
+ 2755 2779
+ 2684 3454
+ 2794 2820
+ 2783 3456
= 3457 3262
= 3456 1
+ 2685 2707
+ 2685 3460
+ 2685 3461
+ 2682 3462
+ 2682 3463
+ 2682 3464
+ 2680 3465
+ 2680 3466
+ 2680 3467
+ 2686 3468
+ 2688 2838
+ 2688 3470
+ 2688 3471
+ 2687 3472
+ 2687 3473
+ 2687 3474
+ 2685 3475
+ 2685 3476
+ 2685 3477
+ 2784 3478
= 3479 1
+ 2686 3467
+ 2680 3481
+ 2784 3477
+ 2685 3483
= 3484 2863
= 3483 1
+ 2686 3466
+ 2680 3487
+ 2784 3476
+ 2685 3489
= 3490 2863
= 3489 1
+ 2686 3465
+ 2680 3493
+ 2784 3475
+ 2685 3495
= 3496 2863
= 3495 1
+ 2686 3464
+ 2682 3499
+ 2784 3474
+ 2687 3501
= 3502 3010
= 3501 1
+ 2686 3463
+ 2682 3505
+ 2784 3473
+ 2687 3507
= 3508 3010
= 3507 1
+ 2686 3462
+ 2682 3511
+ 2784 3472
+ 2687 3513
= 3514 3010
= 3513 1
+ 2686 3461
+ 2685 3517
+ 2784 3471
+ 2688 3519
+ 2688 1
= 3520 3521
= 3519 1
+ 2686 3460
+ 2685 3524
+ 2784 3470
+ 2688 3526
= 3527 3521
+ 2784 3521
+ 2784 1
+ 2688 3530
= 3529 3531
+ 2694 8
+ 2694 1
+ 5 3534
= 3533 3535
all 3536
spec 34 2686 1313
spec 3537 2685 3538
spec 3532 2707 3539
refl 3525
law 3541
subst 3528 3524 2709 3540 3542
spec 3532 3460 3539
subst 3523 3525 2710 3543 3544
refl 3518
law 3546
subst 3522 3517 2710 3545 3547
spec 3532 3461 3539
subst 3516 3518 2711 3548 3549
refl 3512
law 3551
subst 3515 3511 2711 3550 3552
+ 2784 3010
+ 2687 3530
= 3554 3555
spec 3537 2682 3538
spec 3556 3462 3557
subst 3510 3512 3384 3553 3558
refl 3506
law 3560
subst 3509 3505 3384 3559 3561
spec 3556 3463 3557
subst 3504 3506 3385 3562 3563
refl 3500
law 3565
subst 3503 3499 3385 3564 3566
spec 3556 3464 3557
subst 3498 3500 3386 3567 3568
refl 3494
law 3570
subst 3497 3493 3386 3569 3571
+ 2784 2863
+ 2685 3530
= 3573 3574
spec 3537 2680 3538
spec 3575 3465 3576
subst 3492 3494 3387 3572 3577
refl 3488
law 3579
subst 3491 3487 3387 3578 3580
spec 3575 3466 3576
subst 3486 3488 3388 3581 3582
refl 3482
law 3584
subst 3485 3481 3388 3583 3585
spec 3575 3467 3576
subst 3480 3482 3389 3586 3587
+ 2754 2779
+ 2686 3589
+ 2793 2820
+ 2784 3591
= 3592 3530
= 3591 1
+ 2685 2706
+ 2685 3595
+ 2685 3596
+ 2682 3597
+ 2682 3598
+ 2682 3599
+ 2680 3600
+ 2680 3601
+ 2680 3602
+ 2686 3603
+ 2688 2837
+ 2688 3605
+ 2688 3606
+ 2687 3607
+ 2687 3608
+ 2687 3609
+ 2685 3610
+ 2685 3611
+ 2685 3612
+ 2784 3613
= 3614 1
+ 2686 3602
+ 2680 3616
+ 2784 3612
+ 2685 3618
= 3619 2863
= 3618 1
+ 2686 3601
+ 2680 3622
+ 2784 3611
+ 2685 3624
= 3625 2863
= 3624 1
+ 2686 3600
+ 2680 3628
+ 2784 3610
+ 2685 3630
= 3631 2863
= 3630 1
+ 2686 3599
+ 2682 3634
+ 2784 3609
+ 2687 3636
= 3637 3010
= 3636 1
+ 2686 3598
+ 2682 3640
+ 2784 3608
+ 2687 3642
= 3643 3010
= 3642 1
+ 2686 3597
+ 2682 3646
+ 2784 3607
+ 2687 3648
= 3649 3010
= 3648 1
+ 2686 3596
+ 2685 3652
+ 2784 3606
+ 2688 3654
= 3655 3521
= 3654 1
+ 2686 3595
+ 2685 3658
+ 2784 3605
+ 2688 3660
= 3661 3521
spec 3532 2706 3539
refl 3659
law 3664
subst 3662 3658 3460 3663 3665
spec 3532 3595 3539
subst 3657 3659 3461 3666 3667
refl 3653
law 3669
subst 3656 3652 3461 3668 3670
spec 3532 3596 3539
subst 3651 3653 3462 3671 3672
refl 3647
law 3674
subst 3650 3646 3462 3673 3675
spec 3556 3597 3557
subst 3645 3647 3463 3676 3677
refl 3641
law 3679
subst 3644 3640 3463 3678 3680
spec 3556 3598 3557
subst 3639 3641 3464 3681 3682
refl 3635
law 3684
subst 3638 3634 3464 3683 3685
spec 3556 3599 3557
subst 3633 3635 3465 3686 3687
refl 3629
law 3689
subst 3632 3628 3465 3688 3690
spec 3575 3600 3576
subst 3627 3629 3466 3691 3692
refl 3623
law 3694
subst 3626 3622 3466 3693 3695
spec 3575 3601 3576
subst 3621 3623 3467 3696 3697
refl 3617
law 3699
subst 3620 3616 3467 3698 3700
spec 3575 3602 3576
subst 3615 3617 3468 3701 3702
+ 2753 2779
+ 2686 3704
+ 2792 2820
+ 2784 3706
= 3707 3530
= 3706 1
+ 2685 2705
+ 2685 3710
+ 2685 3711
+ 2682 3712
+ 2682 3713
+ 2682 3714
+ 2680 3715
+ 2680 3716
+ 2680 3717
+ 2686 3718
+ 2688 2836
+ 2688 3720
+ 2688 3721
+ 2687 3722
+ 2687 3723
+ 2687 3724
+ 2685 3725
+ 2685 3726
+ 2685 3727
+ 2784 3728
= 3729 1
+ 2686 3717
+ 2680 3731
+ 2784 3727
+ 2685 3733
= 3734 2863
= 3733 1
+ 2686 3716
+ 2680 3737
+ 2784 3726
+ 2685 3739
= 3740 2863
= 3739 1
+ 2686 3715
+ 2680 3743
+ 2784 3725
+ 2685 3745
= 3746 2863
= 3745 1
+ 2686 3714
+ 2682 3749
+ 2784 3724
+ 2687 3751
= 3752 3010
= 3751 1
+ 2686 3713
+ 2682 3755
+ 2784 3723
+ 2687 3757
= 3758 3010
= 3757 1
+ 2686 3712
+ 2682 3761
+ 2784 3722
+ 2687 3763
= 3764 3010
= 3763 1
+ 2686 3711
+ 2685 3767
+ 2784 3721
+ 2688 3769
= 3770 3521
= 3769 1
+ 2686 3710
+ 2685 3773
+ 2784 3720
+ 2688 3775
= 3776 3521
spec 3532 2705 3539
refl 3774
law 3779
subst 3777 3773 3595 3778 3780
spec 3532 3710 3539
subst 3772 3774 3596 3781 3782
refl 3768
law 3784
subst 3771 3767 3596 3783 3785
spec 3532 3711 3539
subst 3766 3768 3597 3786 3787
refl 3762
law 3789
subst 3765 3761 3597 3788 3790
spec 3556 3712 3557
subst 3760 3762 3598 3791 3792
refl 3756
law 3794
subst 3759 3755 3598 3793 3795
spec 3556 3713 3557
subst 3754 3756 3599 3796 3797
refl 3750
law 3799
subst 3753 3749 3599 3798 3800
spec 3556 3714 3557
subst 3748 3750 3600 3801 3802
refl 3744
law 3804
subst 3747 3743 3600 3803 3805
spec 3575 3715 3576
subst 3742 3744 3601 3806 3807
refl 3738
law 3809
subst 3741 3737 3601 3808 3810
spec 3575 3716 3576
subst 3736 3738 3602 3811 3812
refl 3732
law 3814
subst 3735 3731 3602 3813 3815
spec 3575 3717 3576
subst 3730 3732 3603 3816 3817
+ 2752 2779
+ 2686 3819
+ 2791 2820
+ 2784 3821
= 3822 3530
= 3821 1
+ 2688 2700
+ 2687 3825
+ 2687 3826
+ 2687 3827
+ 2685 3828
+ 2685 3829
+ 2685 3830
+ 2682 3831
+ 2682 3832
+ 2682 3833
+ 2680 3834
+ 2680 3835
+ 2680 3836
+ 2689 3837
+ 2693 2831
+ 2690 3839
+ 2690 3840
+ 2690 3841
+ 2688 3842
+ 2688 3843
+ 2688 3844
+ 2687 3845
+ 2687 3846
+ 2687 3847
+ 2685 3848
+ 2685 3849
+ 2685 3850
+ 2785 3851
= 3852 1
+ 2689 3836
+ 2680 3854
+ 2785 3850
+ 2685 3856
= 3857 2863
= 3856 1
+ 2689 3835
+ 2680 3860
+ 2785 3849
+ 2685 3862
= 3863 2863
= 3862 1
+ 2689 3834
+ 2680 3866
+ 2785 3848
+ 2685 3868
= 3869 2863
= 3868 1
+ 2689 3833
+ 2682 3872
+ 2785 3847
+ 2687 3874
= 3875 3010
= 3874 1
+ 2689 3832
+ 2682 3878
+ 2785 3846
+ 2687 3880
= 3881 3010
= 3880 1
+ 2689 3831
+ 2682 3884
+ 2785 3845
+ 2687 3886
= 3887 3010
= 3886 1
+ 2689 3830
+ 2685 3890
+ 2785 3844
+ 2688 3892
= 3893 3521
= 3892 1
+ 2689 3829
+ 2685 3896
+ 2785 3843
+ 2688 3898
= 3899 3521
= 3898 1
+ 2689 3828
+ 2685 3902
+ 2785 3842
+ 2688 3904
= 3905 3521
= 3904 1
+ 2689 3827
+ 2687 3908
+ 2785 3841
+ 2690 3910
+ 2690 1
= 3911 3912
= 3910 1
+ 2689 3826
+ 2687 3915
+ 2785 3840
+ 2690 3917
= 3918 3912
= 3917 1
+ 2689 3825
+ 2687 3921
+ 2785 3839
+ 2690 3923
= 3924 3912
+ 2693 1
+ 2785 3926
+ 2785 1
+ 2693 3928
= 3927 3929
* 132 961
+ 3931 8
+ 3931 1
+ 5 3933
= 3932 3934
all 3935
spec 34 2689 1313
spec 3936 2688 3937
spec 3930 2700 3938
refl 3922
law 3940
subst 3925 3921 2702 3939 3941
+ 2785 3912
+ 2690 3928
= 3943 3944
spec 3936 2687 3937
spec 3945 3825 3946
subst 3920 3922 2703 3942 3947
refl 3916
law 3949
subst 3919 3915 2703 3948 3950
spec 3945 3826 3946
subst 3914 3916 2704 3951 3952
refl 3909
law 3954
subst 3913 3908 2704 3953 3955
spec 3945 3827 3946
subst 3907 3909 2705 3956 3957
refl 3903
law 3959
subst 3906 3902 2705 3958 3960
+ 2785 3521
+ 2688 3928
= 3962 3963
spec 3936 2685 3937
spec 3964 3828 3965
subst 3901 3903 3710 3961 3966
refl 3897
law 3968
subst 3900 3896 3710 3967 3969
spec 3964 3829 3965
subst 3895 3897 3711 3970 3971
refl 3891
law 3973
subst 3894 3890 3711 3972 3974
spec 3964 3830 3965
subst 3889 3891 3712 3975 3976
refl 3885
law 3978
subst 3888 3884 3712 3977 3979
+ 2785 3010
+ 2687 3928
= 3981 3982
spec 3936 2682 3937
spec 3983 3831 3984
subst 3883 3885 3713 3980 3985
refl 3879
law 3987
subst 3882 3878 3713 3986 3988
spec 3983 3832 3984
subst 3877 3879 3714 3989 3990
refl 3873
law 3992
subst 3876 3872 3714 3991 3993
spec 3983 3833 3984
subst 3871 3873 3715 3994 3995
refl 3867
law 3997
subst 3870 3866 3715 3996 3998
+ 2785 2863
+ 2685 3928
= 4000 4001
spec 3936 2680 3937
spec 4002 3834 4003
subst 3865 3867 3716 3999 4004
refl 3861
law 4006
subst 3864 3860 3716 4005 4007
spec 4002 3835 4003
subst 3859 3861 3717 4008 4009
refl 3855
law 4011
subst 3858 3854 3717 4010 4012
spec 4002 3836 4003
subst 3853 3855 3718 4013 4014
+ 2751 2779
+ 2689 4016
+ 2790 2820
+ 2785 4018
= 4019 3928
= 4018 1
+ 2690 2698
+ 2688 4022
+ 2687 4023
+ 2687 4024
+ 2687 4025
+ 2685 4026
+ 2685 4027
+ 2685 4028
+ 2682 4029
+ 2682 4030
+ 2682 4031
+ 2680 4032
+ 2680 4033
+ 2680 4034
+ 2691 4035
+ 2695 2829
+ 2693 4037
+ 2690 4038
+ 2690 4039
+ 2690 4040
+ 2688 4041
+ 2688 4042
+ 2688 4043
+ 2687 4044
+ 2687 4045
+ 2687 4046
+ 2685 4047
+ 2685 4048
+ 2685 4049
+ 2786 4050
= 4051 1
+ 2691 4034
+ 2680 4053
+ 2786 4049
+ 2685 4055
= 4056 2863
= 4055 1
+ 2691 4033
+ 2680 4059
+ 2786 4048
+ 2685 4061
= 4062 2863
= 4061 1
+ 2691 4032
+ 2680 4065
+ 2786 4047
+ 2685 4067
= 4068 2863
= 4067 1
+ 2691 4031
+ 2682 4071
+ 2786 4046
+ 2687 4073
= 4074 3010
= 4073 1
+ 2691 4030
+ 2682 4077
+ 2786 4045
+ 2687 4079
= 4080 3010
= 4079 1
+ 2691 4029
+ 2682 4083
+ 2786 4044
+ 2687 4085
= 4086 3010
= 4085 1
+ 2691 4028
+ 2685 4089
+ 2786 4043
+ 2688 4091
= 4092 3521
= 4091 1
+ 2691 4027
+ 2685 4095
+ 2786 4042
+ 2688 4097
= 4098 3521
= 4097 1
+ 2691 4026
+ 2685 4101
+ 2786 4041
+ 2688 4103
= 4104 3521
= 4103 1
+ 2691 4025
+ 2687 4107
+ 2786 4040
+ 2690 4109
= 4110 3912
= 4109 1
+ 2691 4024
+ 2687 4113
+ 2786 4039
+ 2690 4115
= 4116 3912
= 4115 1
+ 2691 4023
+ 2687 4119
+ 2786 4038
+ 2690 4121
= 4122 3912
= 4121 1
+ 2691 4022
+ 2688 4125
+ 2786 4037
+ 2693 4127
= 4128 3926
+ 2695 1
+ 2786 4130
+ 2786 1
+ 2695 4132
= 4131 4133
v n13
* 132 4135
+ 4136 8
+ 4136 1
+ 5 4138
= 4137 4139
all 4140
spec 34 2691 1313
spec 4141 2690 4142
spec 4134 2698 4143
refl 4126
law 4145
subst 4129 4125 2700 4144 4146
+ 2786 3926
+ 2693 4132
= 4148 4149
spec 4141 2688 4142
spec 4150 4022 4151
subst 4124 4126 3825 4147 4152
refl 4120
law 4154
subst 4123 4119 3825 4153 4155
+ 2786 3912
+ 2690 4132
= 4157 4158
spec 4141 2687 4142
spec 4159 4023 4160
subst 4118 4120 3826 4156 4161
refl 4114
law 4163
subst 4117 4113 3826 4162 4164
spec 4159 4024 4160
subst 4112 4114 3827 4165 4166
refl 4108
law 4168
subst 4111 4107 3827 4167 4169
spec 4159 4025 4160
subst 4106 4108 3828 4170 4171
refl 4102
law 4173
subst 4105 4101 3828 4172 4174
+ 2786 3521
+ 2688 4132
= 4176 4177
spec 4141 2685 4142
spec 4178 4026 4179
subst 4100 4102 3829 4175 4180
refl 4096
law 4182
subst 4099 4095 3829 4181 4183
spec 4178 4027 4179
subst 4094 4096 3830 4184 4185
refl 4090
law 4187
subst 4093 4089 3830 4186 4188
spec 4178 4028 4179
subst 4088 4090 3831 4189 4190
refl 4084
law 4192
subst 4087 4083 3831 4191 4193
+ 2786 3010
+ 2687 4132
= 4195 4196
spec 4141 2682 4142
spec 4197 4029 4198
subst 4082 4084 3832 4194 4199
refl 4078
law 4201
subst 4081 4077 3832 4200 4202
spec 4197 4030 4198
subst 4076 4078 3833 4203 4204
refl 4072
law 4206
subst 4075 4071 3833 4205 4207
spec 4197 4031 4198
subst 4070 4072 3834 4208 4209
refl 4066
law 4211
subst 4069 4065 3834 4210 4212
+ 2786 2863
+ 2685 4132
= 4214 4215
spec 4141 2680 4142
spec 4216 4032 4217
subst 4064 4066 3835 4213 4218
refl 4060
law 4220
subst 4063 4059 3835 4219 4221
spec 4216 4033 4217
subst 4058 4060 3836 4222 4223
refl 4054
law 4225
subst 4057 4053 3836 4224 4226
spec 4216 4034 4217
subst 4052 4054 3837 4227 4228
+ 2750 2779
+ 2691 4230
+ 2789 2820
+ 2786 4232
= 4233 4132
= 4232 1
+ 2690 2697
+ 2688 4236
+ 2687 4237
+ 2687 4238
+ 2687 4239
+ 2685 4240
+ 2685 4241
+ 2685 4242
+ 2682 4243
+ 2682 4244
+ 2682 4245
+ 2680 4246
+ 2680 4247
+ 2680 4248
+ 2692 4249
+ 2695 2828
+ 2693 4251
+ 2690 4252
+ 2690 4253
+ 2690 4254
+ 2688 4255
+ 2688 4256
+ 2688 4257
+ 2687 4258
+ 2687 4259
+ 2687 4260
+ 2685 4261
+ 2685 4262
+ 2685 4263
+ 2787 4264
= 4265 1
+ 2692 4248
+ 2680 4267
+ 2787 4263
+ 2685 4269
= 4270 2863
= 4269 1
+ 2692 4247
+ 2680 4273
+ 2787 4262
+ 2685 4275
= 4276 2863
= 4275 1
+ 2692 4246
+ 2680 4279
+ 2787 4261
+ 2685 4281
= 4282 2863
= 4281 1
+ 2692 4245
+ 2682 4285
+ 2787 4260
+ 2687 4287
= 4288 3010
= 4287 1
+ 2692 4244
+ 2682 4291
+ 2787 4259
+ 2687 4293
= 4294 3010
= 4293 1
+ 2692 4243
+ 2682 4297
+ 2787 4258
+ 2687 4299
= 4300 3010
= 4299 1
+ 2692 4242
+ 2685 4303
+ 2787 4257
+ 2688 4305
= 4306 3521
= 4305 1
+ 2692 4241
+ 2685 4309
+ 2787 4256
+ 2688 4311
= 4312 3521
= 4311 1
+ 2692 4240
+ 2685 4315
+ 2787 4255
+ 2688 4317
= 4318 3521
= 4317 1
+ 2692 4239
+ 2687 4321
+ 2787 4254
+ 2690 4323
= 4324 3912
= 4323 1
+ 2692 4238
+ 2687 4327
+ 2787 4253
+ 2690 4329
= 4330 3912
= 4329 1
+ 2692 4237
+ 2687 4333
+ 2787 4252
+ 2690 4335
= 4336 3912
= 4335 1
+ 2692 4236
+ 2688 4339
+ 2787 4251
+ 2693 4341
= 4342 3926
+ 2787 4130
+ 2787 1
+ 2695 4345
= 4344 4346
* 283 963
+ 4348 8
+ 4348 1
+ 5 4350
= 4349 4351
all 4352
spec 34 2692 1313
spec 4353 2690 4354
spec 4347 2697 4355
refl 4340
law 4357
subst 4343 4339 4022 4356 4358
+ 2787 3926
+ 2693 4345
= 4360 4361
spec 4353 2688 4354
spec 4362 4236 4363
subst 4338 4340 4023 4359 4364
refl 4334
law 4366
subst 4337 4333 4023 4365 4367
+ 2787 3912
+ 2690 4345
= 4369 4370
spec 4353 2687 4354
spec 4371 4237 4372
subst 4332 4334 4024 4368 4373
refl 4328
law 4375
subst 4331 4327 4024 4374 4376
spec 4371 4238 4372
subst 4326 4328 4025 4377 4378
refl 4322
law 4380
subst 4325 4321 4025 4379 4381
spec 4371 4239 4372
subst 4320 4322 4026 4382 4383
refl 4316
law 4385
subst 4319 4315 4026 4384 4386
+ 2787 3521
+ 2688 4345
= 4388 4389
spec 4353 2685 4354
spec 4390 4240 4391
subst 4314 4316 4027 4387 4392
refl 4310
law 4394
subst 4313 4309 4027 4393 4395
spec 4390 4241 4391
subst 4308 4310 4028 4396 4397
refl 4304
law 4399
subst 4307 4303 4028 4398 4400
spec 4390 4242 4391
subst 4302 4304 4029 4401 4402
refl 4298
law 4404
subst 4301 4297 4029 4403 4405
+ 2787 3010
+ 2687 4345
= 4407 4408
spec 4353 2682 4354
spec 4409 4243 4410
subst 4296 4298 4030 4406 4411
refl 4292
law 4413
subst 4295 4291 4030 4412 4414
spec 4409 4244 4410
subst 4290 4292 4031 4415 4416
refl 4286
law 4418
subst 4289 4285 4031 4417 4419
spec 4409 4245 4410
subst 4284 4286 4032 4420 4421
refl 4280
law 4423
subst 4283 4279 4032 4422 4424
+ 2787 2863
+ 2685 4345
= 4426 4427
spec 4353 2680 4354
spec 4428 4246 4429
subst 4278 4280 4033 4425 4430
refl 4274
law 4432
subst 4277 4273 4033 4431 4433
spec 4428 4247 4429
subst 4272 4274 4034 4434 4435
refl 4268
law 4437
subst 4271 4267 4034 4436 4438
spec 4428 4248 4429
subst 4266 4268 4035 4439 4440
+ 2694 2779
+ 2692 4442
+ 2788 2820
+ 2787 4444
= 4445 4345
= 4444 1
+ 2694 2778
+ 2680 4448
+ 2788 2819
+ 2685 4450
= 4451 2863
= 4450 1
+ 2694 2777
+ 2680 4454
+ 2788 2818
+ 2685 4456
= 4457 2863
= 4456 1
+ 2694 2776
+ 2680 4460
+ 2788 2817
+ 2685 4462
= 4463 2863
= 4462 1
+ 2694 2775
+ 2682 4466
+ 2788 2816
+ 2687 4468
= 4469 3010
= 4468 1
+ 2694 2774
+ 2682 4472
+ 2788 2815
+ 2687 4474
= 4475 3010
= 4474 1
+ 2694 2773
+ 2682 4478
+ 2788 2814
+ 2687 4480
= 4481 3010
= 4480 1
+ 2694 2772
+ 2685 4484
+ 2788 2813
+ 2688 4486
= 4487 3521
= 4486 1
+ 2694 2771
+ 2685 4490
+ 2788 2812
+ 2688 4492
= 4493 3521
= 4492 1
+ 2694 2770
+ 2685 4496
+ 2788 2811
+ 2688 4498
= 4499 3521
= 4498 1
+ 2694 2769
+ 2687 4502
+ 2788 2810
+ 2690 4504
= 4505 3912
= 4504 1
+ 2694 2768
+ 2687 4508
+ 2788 2809
+ 2690 4510
= 4511 3912
= 4510 1
+ 2694 2767
+ 2687 4514
+ 2788 2808
+ 2690 4516
= 4517 3912
= 4516 1
+ 2694 2766
+ 2688 4520
+ 2788 2807
+ 2693 4522
= 4523 3926
= 4522 1
+ 2694 2765
+ 2690 4526
+ 2788 2806
+ 2695 4528
= 4529 4130
+ 2804 1
+ 2788 4531
+ 2788 1
+ 2804 4533
= 4532 4534
* 283 2645
+ 4536 8
+ 4536 1
+ 5 4538
= 4537 4539
all 4540
spec 34 2694 1313
spec 4541 2693 4542
spec 4535 2695 4543
refl 4527
law 4545
subst 4530 4526 2697 4544 4546
+ 2788 4130
+ 2695 4533
= 4548 4549
spec 4541 2690 4542
spec 4550 2765 4551
subst 4525 4527 4236 4547 4552
refl 4521
law 4554
subst 4524 4520 4236 4553 4555
+ 2788 3926
+ 2693 4533
= 4557 4558
spec 4541 2688 4542
spec 4559 2766 4560
subst 4519 4521 4237 4556 4561
refl 4515
law 4563
subst 4518 4514 4237 4562 4564
+ 2788 3912
+ 2690 4533
= 4566 4567
spec 4541 2687 4542
spec 4568 2767 4569
subst 4513 4515 4238 4565 4570
refl 4509
law 4572
subst 4512 4508 4238 4571 4573
spec 4568 2768 4569
subst 4507 4509 4239 4574 4575
refl 4503
law 4577
subst 4506 4502 4239 4576 4578
spec 4568 2769 4569
subst 4501 4503 4240 4579 4580
refl 4497
law 4582
subst 4500 4496 4240 4581 4583
+ 2788 3521
+ 2688 4533
= 4585 4586
spec 4541 2685 4542
spec 4587 2770 4588
subst 4495 4497 4241 4584 4589
refl 4491
law 4591
subst 4494 4490 4241 4590 4592
spec 4587 2771 4588
subst 4489 4491 4242 4593 4594
refl 4485
law 4596
subst 4488 4484 4242 4595 4597
spec 4587 2772 4588
subst 4483 4485 4243 4598 4599
refl 4479
law 4601
subst 4482 4478 4243 4600 4602
+ 2788 3010
+ 2687 4533
= 4604 4605
spec 4541 2682 4542
spec 4606 2773 4607
subst 4477 4479 4244 4603 4608
refl 4473
law 4610
subst 4476 4472 4244 4609 4611
spec 4606 2774 4607
subst 4471 4473 4245 4612 4613
refl 4467
law 4615
subst 4470 4466 4245 4614 4616
spec 4606 2775 4607
subst 4465 4467 4246 4617 4618
refl 4461
law 4620
subst 4464 4460 4246 4619 4621
+ 2788 2863
+ 2685 4533
= 4623 4624
spec 4541 2680 4542
spec 4625 2776 4626
subst 4459 4461 4247 4622 4627
refl 4455
law 4629
subst 4458 4454 4247 4628 4630
spec 4625 2777 4626
subst 4453 4455 4248 4631 4632
refl 4449
law 4634
subst 4452 4448 4248 4633 4635
spec 4625 2778 4626
subst 4447 4449 4249 4636 4637
refl 4443
law 4639
subst 4446 4442 4249 4638 4640
+ 2789 1
+ 2787 4533
= 4642 4643
+ 4348 5
+ 4645 1
= 4646 4349
all 4647
spec 23 2692 1313
spec 4648 2694 4649
spec 4644 2779 4650
subst 4235 4443 4250 4641 4651
subst 4235 4250 4035 4441 4652
refl 4231
law 4654
subst 4234 4230 4035 4653 4655
+ 2790 1
+ 2786 4642
= 4657 4658
+ 4136 5
+ 4660 1
= 4661 4137
all 4662
spec 23 2691 1313
spec 4663 2750 4664
spec 4659 2779 4665
subst 4021 4231 4036 4656 4666
subst 4021 4036 3837 4229 4667
refl 4017
law 4669
subst 4020 4016 3837 4668 4670
+ 2791 1
+ 2785 4657
= 4672 4673
+ 3931 5
+ 4675 1
= 4676 3932
all 4677
spec 23 2689 1313
spec 4678 2751 4679
spec 4674 2779 4680
subst 3824 4017 3838 4671 4681
subst 3824 3838 3718 4015 4682
refl 3820
law 4684
subst 3823 3819 3718 4683 4685
+ 2792 1
+ 2784 4672
= 4687 4688
+ 2694 5
+ 4690 1
= 4691 3533
all 4692
spec 23 2686 1313
spec 4693 2752 4694
spec 4689 2779 4695
subst 3709 3820 3719 4686 4696
subst 3709 3719 3603 3818 4697
refl 3705
law 4699
subst 3708 3704 3603 4698 4700
+ 2793 1
+ 2784 4687
= 4702 4703
spec 4693 2753 4694
spec 4704 2779 4705
subst 3594 3705 3604 4701 4706
subst 3594 3604 3468 3703 4707
refl 3590
law 4709
subst 3593 3589 3468 4708 4710
+ 2794 1
+ 2784 4702
= 4712 4713
spec 4693 2754 4694
spec 4714 2779 4715
subst 3459 3590 3469 4711 4716
subst 3459 3469 3389 3588 4717
refl 3455
law 4719
subst 3458 3454 3389 4718 4720
+ 2795 1
+ 2783 4712
= 4722 4723
+ 2692 5
+ 4725 1
= 4726 3265
all 4727
spec 23 2684 1313
spec 4728 2755 4729
spec 4724 2779 4730
subst 3383 3455 3390 4721 4731
subst 3383 3390 3313 3453 4732
refl 3379
law 4734
subst 3382 3378 3313 4733 4735
+ 2796 1
+ 2783 4722
= 4737 4738
spec 4728 2756 4729
spec 4739 2779 4740
subst 3307 3379 3314 4736 4741
subst 3307 3314 3222 3377 4742
refl 3303
law 4744
subst 3306 3302 3222 4743 4745
+ 2797 1
+ 2783 4737
= 4747 4748
spec 4728 2757 4729
spec 4749 2779 4750
subst 3216 3303 3223 4746 4751
subst 3216 3223 3146 3301 4752
refl 3212
law 4754
subst 3215 3211 3146 4753 4755
+ 2798 1
+ 2782 4747
= 4757 4758
+ 2691 5
+ 4760 1
= 4761 3022
all 4762
spec 23 2683 1313
spec 4763 2758 4764
spec 4759 2779 4765
subst 3140 3212 3147 4756 4766
subst 3140 3147 3070 3210 4767
refl 3136
law 4769
subst 3139 3135 3070 4768 4770
+ 2799 1
+ 2782 4757
= 4772 4773
spec 4763 2759 4764
spec 4774 2779 4775
subst 3064 3136 3071 4771 4776
subst 3064 3071 2978 3134 4777
refl 3060
law 4779
subst 3063 3059 2978 4778 4780
+ 2800 1
+ 2782 4772
= 4782 4783
spec 4763 2760 4764
spec 4784 2779 4785
subst 2972 3060 2979 4781 4786
subst 2972 2979 2938 3058 4787
refl 2968
law 4789
subst 2971 2967 2938 4788 4790
+ 2801 1
+ 2781 4782
= 4792 4793
+ 2689 5
+ 4795 1
= 4796 2875
all 4797
spec 23 2681 1313
spec 4798 2761 4799
spec 4794 2779 4800
subst 2935 2968 2939 4791 4801
subst 2935 2939 2901 2966 4802
refl 2931
law 4804
subst 2934 2930 2901 4803 4805
+ 2802 1
+ 2781 4792
= 4807 4808
spec 4798 2762 4799
spec 4809 2779 4810
subst 2898 2931 2902 4806 4811
subst 2898 2902 2825 2929 4812
refl 2894
law 4814
subst 2897 2893 2825 4813 4815
+ 2803 1
+ 2781 4807
= 4817 4818
spec 4798 2763 4799
spec 4819 2779 4820
subst 2822 2894 2826 4816 4821
subst 2822 2826 2726 2892 4822
+ 2764 1122
+ 2803 2746
= 4825 4817
= 2746 1
+ 2690 2695
+ 2687 4828
+ 2687 4829
+ 2687 4830
+ 2682 4831
+ 2682 4832
+ 2682 4833
+ 2688 2693
+ 2685 4835
+ 2685 4836
+ 2685 4837
+ 2680 4838
+ 2680 4839
+ 2680 4840
+ 4834 4841
+ 2695 2805
+ 2690 4843
+ 2690 4844
+ 2690 4845
+ 2687 4846
+ 2687 4847
+ 2687 4848
+ 2693 2804
+ 2688 4850
+ 2688 4851
+ 2688 4852
+ 2685 4853
+ 2685 4854
+ 2685 4855
+ 4849 4856
= 4857 1
+ 2680 2775
+ 2680 4859
+ 2680 4860
+ 2682 4861
+ 2685 2816
+ 2685 4863
+ 2685 4864
+ 2687 4865
= 4866 1
+ 2682 4860
+ 2680 4868
+ 2687 4864
+ 2685 4870
= 4871 2863
= 4870 1
+ 2682 4859
+ 2680 4874
+ 2687 4863
+ 2685 4876
= 4877 2863
+ 2687 2863
+ 2685 3010
= 4879 4880
+ 2690 8
+ 5 3912
= 4882 4883
all 4884
spec 34 2682 1313
spec 4885 2680 4886
spec 4881 2775 4887
refl 4875
law 4889
subst 4878 4874 2777 4888 4890
spec 4881 4859 4887
subst 4873 4875 2778 4891 4892
refl 4869
law 4894
subst 4872 4868 2778 4893 4895
spec 4881 4860 4887
subst 4867 4869 2779 4896 4897
+ 4833 4841
+ 2682 4899
+ 4848 4856
+ 2687 4901
= 4902 3010
= 4901 1
+ 2680 2774
+ 2680 4905
+ 2680 4906
+ 2682 4907
+ 2685 2815
+ 2685 4909
+ 2685 4910
+ 2687 4911
= 4912 1
+ 2682 4906
+ 2680 4914
+ 2687 4910
+ 2685 4916
= 4917 2863
= 4916 1
+ 2682 4905
+ 2680 4920
+ 2687 4909
+ 2685 4922
= 4923 2863
spec 4881 2774 4887
refl 4921
law 4926
subst 4924 4920 4859 4925 4927
spec 4881 4905 4887
subst 4919 4921 4860 4928 4929
refl 4915
law 4931
subst 4918 4914 4860 4930 4932
spec 4881 4906 4887
subst 4913 4915 4861 4933 4934
+ 4832 4841
+ 2682 4936
+ 4847 4856
+ 2687 4938
= 4939 3010
= 4938 1
+ 2680 2773
+ 2680 4942
+ 2680 4943
+ 2682 4944
+ 2685 2814
+ 2685 4946
+ 2685 4947
+ 2687 4948
= 4949 1
+ 2682 4943
+ 2680 4951
+ 2687 4947
+ 2685 4953
= 4954 2863
= 4953 1
+ 2682 4942
+ 2680 4957
+ 2687 4946
+ 2685 4959
= 4960 2863
spec 4881 2773 4887
refl 4958
law 4963
subst 4961 4957 4905 4962 4964
spec 4881 4942 4887
subst 4956 4958 4906 4965 4966
refl 4952
law 4968
subst 4955 4951 4906 4967 4969
spec 4881 4943 4887
subst 4950 4952 4907 4970 4971
+ 4831 4841
+ 2682 4973
+ 4846 4856
+ 2687 4975
= 4976 3010
= 4975 1
+ 2685 2769
+ 2685 4979
+ 2685 4980
+ 2680 4981
+ 2680 4982
+ 2680 4983
+ 2687 4984
+ 2688 2810
+ 2688 4986
+ 2688 4987
+ 2685 4988
+ 2685 4989
+ 2685 4990
+ 2690 4991
= 4992 1
+ 2687 4983
+ 2680 4994
+ 2690 4990
+ 2685 4996
= 4997 2863
= 4996 1
+ 2687 4982
+ 2680 5000
+ 2690 4989
+ 2685 5002
= 5003 2863
= 5002 1
+ 2687 4981
+ 2680 5006
+ 2690 4988
+ 2685 5008
= 5009 2863
= 5008 1
+ 2687 4980
+ 2685 5012
+ 2690 4987
+ 2688 5014
= 5015 3521
= 5014 1
+ 2687 4979
+ 2685 5018
+ 2690 4986
+ 2688 5020
= 5021 3521
+ 2690 3521
+ 2688 3912
= 5023 5024
+ 2695 8
+ 5 4130
= 5026 5027
all 5028
spec 34 2687 1313
spec 5029 2685 5030
spec 5025 2769 5031
refl 5019
law 5033
subst 5022 5018 2771 5032 5034
spec 5025 4979 5031
subst 5017 5019 2772 5035 5036
refl 5013
law 5038
subst 5016 5012 2772 5037 5039
spec 5025 4980 5031
subst 5011 5013 2773 5040 5041
refl 5007
law 5043
subst 5010 5006 2773 5042 5044
+ 2690 2863
+ 2685 3912
= 5046 5047
spec 5029 2680 5030
spec 5048 4981 5049
subst 5005 5007 4942 5045 5050
refl 5001
law 5052
subst 5004 5000 4942 5051 5053
spec 5048 4982 5049
subst 4999 5001 4943 5054 5055
refl 4995
law 5057
subst 4998 4994 4943 5056 5058
spec 5048 4983 5049
subst 4993 4995 4944 5059 5060
+ 4830 4841
+ 2687 5062
+ 4845 4856
+ 2690 5064
= 5065 3912
= 5064 1
+ 2685 2768
+ 2685 5068
+ 2685 5069
+ 2680 5070
+ 2680 5071
+ 2680 5072
+ 2687 5073
+ 2688 2809
+ 2688 5075
+ 2688 5076
+ 2685 5077
+ 2685 5078
+ 2685 5079
+ 2690 5080
= 5081 1
+ 2687 5072
+ 2680 5083
+ 2690 5079
+ 2685 5085
= 5086 2863
= 5085 1
+ 2687 5071
+ 2680 5089
+ 2690 5078
+ 2685 5091
= 5092 2863
= 5091 1
+ 2687 5070
+ 2680 5095
+ 2690 5077
+ 2685 5097
= 5098 2863
= 5097 1
+ 2687 5069
+ 2685 5101
+ 2690 5076
+ 2688 5103
= 5104 3521
= 5103 1
+ 2687 5068
+ 2685 5107
+ 2690 5075
+ 2688 5109
= 5110 3521
spec 5025 2768 5031
refl 5108
law 5113
subst 5111 5107 4979 5112 5114
spec 5025 5068 5031
subst 5106 5108 4980 5115 5116
refl 5102
law 5118
subst 5105 5101 4980 5117 5119
spec 5025 5069 5031
subst 5100 5102 4981 5120 5121
refl 5096
law 5123
subst 5099 5095 4981 5122 5124
spec 5048 5070 5049
subst 5094 5096 4982 5125 5126
refl 5090
law 5128
subst 5093 5089 4982 5127 5129
spec 5048 5071 5049
subst 5088 5090 4983 5130 5131
refl 5084
law 5133
subst 5087 5083 4983 5132 5134
spec 5048 5072 5049
subst 5082 5084 4984 5135 5136
+ 4829 4841
+ 2687 5138
+ 4844 4856
+ 2690 5140
= 5141 3912
= 5140 1
+ 2685 2767
+ 2685 5144
+ 2685 5145
+ 2680 5146
+ 2680 5147
+ 2680 5148
+ 2687 5149
+ 2688 2808
+ 2688 5151
+ 2688 5152
+ 2685 5153
+ 2685 5154
+ 2685 5155
+ 2690 5156
= 5157 1
+ 2687 5148
+ 2680 5159
+ 2690 5155
+ 2685 5161
= 5162 2863
= 5161 1
+ 2687 5147
+ 2680 5165
+ 2690 5154
+ 2685 5167
= 5168 2863
= 5167 1
+ 2687 5146
+ 2680 5171
+ 2690 5153
+ 2685 5173
= 5174 2863
= 5173 1
+ 2687 5145
+ 2685 5177
+ 2690 5152
+ 2688 5179
= 5180 3521
= 5179 1
+ 2687 5144
+ 2685 5183
+ 2690 5151
+ 2688 5185
= 5186 3521
spec 5025 2767 5031
refl 5184
law 5189
subst 5187 5183 5068 5188 5190
spec 5025 5144 5031
subst 5182 5184 5069 5191 5192
refl 5178
law 5194
subst 5181 5177 5069 5193 5195
spec 5025 5145 5031
subst 5176 5178 5070 5196 5197
refl 5172
law 5199
subst 5175 5171 5070 5198 5200
spec 5048 5146 5049
subst 5170 5172 5071 5201 5202
refl 5166
law 5204
subst 5169 5165 5071 5203 5205
spec 5048 5147 5049
subst 5164 5166 5072 5206 5207
refl 5160
law 5209
subst 5163 5159 5072 5208 5210
spec 5048 5148 5049
subst 5158 5160 5073 5211 5212
+ 4828 4841
+ 2687 5214
+ 4843 4856
+ 2690 5216
= 5217 3912
= 5216 1
+ 2688 2765
+ 2685 5220
+ 2685 5221
+ 2685 5222
+ 2680 5223
+ 2680 5224
+ 2680 5225
+ 2690 5226
+ 2693 2806
+ 2688 5228
+ 2688 5229
+ 2688 5230
+ 2685 5231
+ 2685 5232
+ 2685 5233
+ 2695 5234
= 5235 1
+ 2690 5225
+ 2680 5237
+ 2695 5233
+ 2685 5239
= 5240 2863
= 5239 1
+ 2690 5224
+ 2680 5243
+ 2695 5232
+ 2685 5245
= 5246 2863
= 5245 1
+ 2690 5223
+ 2680 5249
+ 2695 5231
+ 2685 5251
= 5252 2863
= 5251 1
+ 2690 5222
+ 2685 5255
+ 2695 5230
+ 2688 5257
= 5258 3521
= 5257 1
+ 2690 5221
+ 2685 5261
+ 2695 5229
+ 2688 5263
= 5264 3521
= 5263 1
+ 2690 5220
+ 2685 5267
+ 2695 5228
+ 2688 5269
= 5270 3521
+ 2695 3926
+ 2693 4130
= 5272 5273
+ 2805 8
+ 2805 1
+ 5 5276
= 5275 5277
all 5278
spec 34 2690 1313
spec 5279 2688 5280
spec 5274 2765 5281
refl 5268
law 5283
subst 5271 5267 2767 5282 5284
+ 2695 3521
+ 2688 4130
= 5286 5287
spec 5279 2685 5280
spec 5288 5220 5289
subst 5266 5268 5144 5285 5290
refl 5262
law 5292
subst 5265 5261 5144 5291 5293
spec 5288 5221 5289
subst 5260 5262 5145 5294 5295
refl 5256
law 5297
subst 5259 5255 5145 5296 5298
spec 5288 5222 5289
subst 5254 5256 5146 5299 5300
refl 5250
law 5302
subst 5253 5249 5146 5301 5303
+ 2695 2863
+ 2685 4130
= 5305 5306
spec 5279 2680 5280
spec 5307 5223 5308
subst 5248 5250 5147 5304 5309
refl 5244
law 5311
subst 5247 5243 5147 5310 5312
spec 5307 5224 5308
subst 5242 5244 5148 5313 5314
refl 5238
law 5316
subst 5241 5237 5148 5315 5317
spec 5307 5225 5308
subst 5236 5238 5149 5318 5319
+ 2695 4841
+ 2690 5321
+ 2805 4856
+ 2695 5323
= 5324 4130
= 5323 1
+ 2695 4840
+ 2680 5327
+ 2805 4855
+ 2685 5329
= 5330 2863
= 5329 1
+ 2695 4839
+ 2680 5333
+ 2805 4854
+ 2685 5335
= 5336 2863
= 5335 1
+ 2695 4838
+ 2680 5339
+ 2805 4853
+ 2685 5341
= 5342 2863
= 5341 1
+ 2695 4837
+ 2685 5345
+ 2805 4852
+ 2688 5347
= 5348 3521
= 5347 1
+ 2695 4836
+ 2685 5351
+ 2805 4851
+ 2688 5353
= 5354 3521
= 5353 1
+ 2695 4835
+ 2685 5357
+ 2805 4850
+ 2688 5359
= 5360 3521
= 5359 1
+ 2695 2693
+ 2688 5363
+ 2805 2804
+ 2693 5365
= 5366 3926
+ 1 2805
= 5276 5368
spec 15 2695 1313
spec 5369 2693 5370
refl 5364
law 5372
subst 5367 5363 2765 5371 5373
+ 2805 3926
+ 2693 5276
= 5375 5376
* 283 4135
+ 5378 8
+ 5378 1
+ 5 5380
= 5379 5381
all 5382
spec 34 2695 1313
spec 5383 2688 5384
spec 5377 2693 5385
subst 5362 5364 5220 5374 5386
refl 5358
law 5388
subst 5361 5357 5220 5387 5389
+ 2805 3521
+ 2688 5276
= 5391 5392
spec 5383 2685 5384
spec 5393 4835 5394
subst 5356 5358 5221 5390 5395
refl 5352
law 5397
subst 5355 5351 5221 5396 5398
spec 5393 4836 5394
subst 5350 5352 5222 5399 5400
refl 5346
law 5402
subst 5349 5345 5222 5401 5403
spec 5393 4837 5394
subst 5344 5346 5223 5404 5405
refl 5340
law 5407
subst 5343 5339 5223 5406 5408
+ 2805 2863
+ 2685 5276
= 5410 5411
spec 5383 2680 5384
spec 5412 4838 5413
subst 5338 5340 5224 5409 5414
refl 5334
law 5416
subst 5337 5333 5224 5415 5417
spec 5412 4839 5413
subst 5332 5334 5225 5418 5419
refl 5328
law 5421
subst 5331 5327 5225 5420 5422
spec 5412 4840 5413
subst 5326 5328 5226 5423 5424
refl 5322
law 5426
subst 5325 5321 5226 5425 5427
+ 4843 1
+ 2695 5276
= 5429 5430
+ 2805 5
+ 5432 1
= 5433 5275
all 5434
spec 23 2690 1313
spec 5435 2695 5436
spec 5431 4841 5437
subst 5219 5322 5227 5428 5438
subst 5219 5227 5149 5320 5439
refl 5215
law 5441
subst 5218 5214 5149 5440 5442
+ 4844 1
+ 2690 5429
= 5444 5445
+ 2695 5
+ 5447 1
= 5448 5026
all 5449
spec 23 2687 1313
spec 5450 4828 5451
spec 5446 4841 5452
subst 5143 5215 5150 5443 5453
subst 5143 5150 5073 5213 5454
refl 5139
law 5456
subst 5142 5138 5073 5455 5457
+ 4845 1
+ 2690 5444
= 5459 5460
spec 5450 4829 5451
spec 5461 4841 5462
subst 5067 5139 5074 5458 5463
subst 5067 5074 4984 5137 5464
refl 5063
law 5466
subst 5066 5062 4984 5465 5467
+ 4846 1
+ 2690 5459
= 5469 5470
spec 5450 4830 5451
spec 5471 4841 5472
subst 4978 5063 4985 5468 5473
subst 4978 4985 4944 5061 5474
refl 4974
law 5476
subst 4977 4973 4944 5475 5477
+ 4847 1
+ 2687 5469
= 5479 5480
+ 2690 5
+ 5482 1
= 5483 4882
all 5484
spec 23 2682 1313
spec 5485 4831 5486
spec 5481 4841 5487
subst 4941 4974 4945 5478 5488
subst 4941 4945 4907 4972 5489
refl 4937
law 5491
subst 4940 4936 4907 5490 5492
+ 4848 1
+ 2687 5479
= 5494 5495
spec 5485 4832 5486
spec 5496 4841 5497
subst 4904 4937 4908 5493 5498
subst 4904 4908 4861 4935 5499
refl 4900
law 5501
subst 4903 4899 4861 5500 5502
+ 4849 1
+ 2687 5494
= 5504 5505
spec 5485 4833 5486
spec 5506 4841 5507
subst 4858 4900 4862 5503 5508
subst 4858 4862 2779 4898 5509
+ 4834 1121
+ 4849 2745
= 5512 5504
= 2745 1
+ 2685 2685
+ 2685 5515
+ 2680 5516
+ 2680 5517
+ 2680 5518
+ 4835 5519
+ 2688 2688
+ 2688 5521
+ 2685 5522
+ 2685 5523
+ 2685 5524
+ 4850 5525
= 5526 1
+ 2685 2693
+ 2685 5528
+ 2685 5529
+ 2680 5530
+ 2680 5531
+ 2680 5532
+ 2688 5533
+ 2688 2804
+ 2688 5535
+ 2688 5536
+ 2685 5537
+ 2685 5538
+ 2685 5539
+ 2693 5540
= 5541 1
+ 2688 5532
+ 2680 5543
+ 2693 5539
+ 2685 5545
= 5546 2863
= 5545 1
+ 2688 5531
+ 2680 5549
+ 2693 5538
+ 2685 5551
= 5552 2863
= 5551 1
+ 2688 5530
+ 2680 5555
+ 2693 5537
+ 2685 5557
= 5558 2863
= 5557 1
+ 2688 5529
+ 2685 5561
+ 2693 5536
+ 2688 5563
= 5564 3521
= 5563 1
+ 2688 5528
+ 2685 5567
+ 2693 5535
+ 2688 5569
= 5570 3521
+ 2693 3521
+ 2688 3926
= 5572 5573
+ 2804 8
+ 5 4531
= 5575 5576
all 5577
spec 34 2688 1313
spec 5578 2685 5579
spec 5574 2693 5580
refl 5568
law 5582
subst 5571 5567 4836 5581 5583
spec 5574 5528 5580
subst 5566 5568 4837 5584 5585
refl 5562
law 5587
subst 5565 5561 4837 5586 5588
spec 5574 5529 5580
subst 5560 5562 4838 5589 5590
refl 5556
law 5592
subst 5559 5555 4838 5591 5593
+ 2693 2863
+ 2685 3926
= 5595 5596
spec 5578 2680 5579
spec 5597 5530 5598
subst 5554 5556 4839 5594 5599
refl 5550
law 5601
subst 5553 5549 4839 5600 5602
spec 5597 5531 5598
subst 5548 5550 4840 5603 5604
refl 5544
law 5606
subst 5547 5543 4840 5605 5607
spec 5597 5532 5598
subst 5542 5544 4841 5608 5609
+ 2693 5519
+ 2688 5611
+ 2804 5525
+ 2693 5613
= 5614 3926
= 5613 1
+ 2693 5518
+ 2680 5617
+ 2804 5524
+ 2685 5619
= 5620 2863
= 5619 1
+ 2693 5517
+ 2680 5623
+ 2804 5523
+ 2685 5625
= 5626 2863
= 5625 1
+ 2693 5516
+ 2680 5629
+ 2804 5522
+ 2685 5631
= 5632 2863
= 5631 1
+ 2693 5515
+ 2685 5635
+ 2804 5521
+ 2688 5637
= 5638 3521
= 5637 1
+ 2693 2685
+ 2685 5641
+ 2804 2688
+ 2688 5643
= 5644 3521
+ 1 2804
= 4531 5646
spec 15 2693 1313
spec 5647 2685 5648
refl 5642
law 5650
subst 5645 5641 5528 5649 5651
+ 2804 3521
+ 2688 4531
= 5653 5654
* 283 961
+ 5656 8
+ 5656 1
+ 5 5658
= 5657 5659
all 5660
spec 34 2693 1313
spec 5661 2685 5662
spec 5655 2685 5663
subst 5640 5642 5529 5652 5664
refl 5636
law 5666
subst 5639 5635 5529 5665 5667
spec 5655 5515 5663
subst 5634 5636 5530 5668 5669
refl 5630
law 5671
subst 5633 5629 5530 5670 5672
+ 2804 2863
+ 2685 4531
= 5674 5675
spec 5661 2680 5662
spec 5676 5516 5677
subst 5628 5630 5531 5673 5678
refl 5624
law 5680
subst 5627 5623 5531 5679 5681
spec 5676 5517 5677
subst 5622 5624 5532 5682 5683
refl 5618
law 5685
subst 5621 5617 5532 5684 5686
spec 5676 5518 5677
subst 5616 5618 5533 5687 5688
refl 5612
law 5690
subst 5615 5611 5533 5689 5691
+ 4850 1
+ 2693 4531
= 5693 5694
+ 2804 5
+ 5696 1
= 5697 5575
all 5698
spec 23 2688 1313
spec 5699 2693 5700
spec 5695 5519 5701
subst 5527 5612 5534 5692 5702
subst 5527 5534 4841 5610 5703
+ 4835 1120
+ 4850 2744
= 5706 5693
= 2744 1
+ 2680 2680
+ 2680 5709
+ 5516 5710
+ 5522 5516
= 5712 1
+ 2680 5515
+ 2680 5714
+ 2680 5715
+ 2685 5716
+ 2685 5521
+ 2685 5718
+ 2685 5719
+ 2688 5720
= 5721 1
+ 2685 5715
+ 2680 5723
+ 2688 5719
+ 2685 5725
= 5726 2863
= 5725 1
+ 2685 5714
+ 2680 5729
+ 2688 5718
+ 2685 5731
= 5732 2863
+ 2688 2863
+ 2685 3521
= 5734 5735
+ 2693 8
+ 5 3926
= 5737 5738
all 5739
spec 34 2685 1313
spec 5740 2680 5741
spec 5736 5515 5742
refl 5730
law 5744
subst 5733 5729 5517 5743 5745
spec 5736 5714 5742
subst 5728 5730 5518 5746 5747
refl 5724
law 5749
subst 5727 5723 5518 5748 5750
spec 5736 5715 5742
subst 5722 5724 5519 5751 5752
+ 5515 5710
+ 2685 5754
+ 5521 5516
+ 2688 5756
= 5757 3521
= 5756 1
+ 2680 2685
+ 2680 5760
+ 2680 5761
+ 2685 5762
+ 2685 2688
+ 2685 5764
+ 2685 5765
+ 2688 5766
= 5767 1
+ 2685 5761
+ 2680 5769
+ 2688 5765
+ 2685 5771
= 5772 2863
= 5771 1
+ 2685 5760
+ 2680 5775
+ 2688 5764
+ 2685 5777
= 5778 2863
spec 5736 2685 5742
refl 5776
law 5781
subst 5779 5775 5714 5780 5782
spec 5736 5760 5742
subst 5774 5776 5715 5783 5784
refl 5770
law 5786
subst 5773 5769 5715 5785 5787
spec 5736 5761 5742
subst 5768 5770 5716 5788 5789
+ 2685 5710
+ 2685 5791
+ 2688 5516
+ 2688 5793
= 5794 3521
= 5793 1
+ 2685 5709
+ 2680 5797
+ 2688 5515
+ 2685 5799
= 5800 2863
= 5799 1
+ 2685 2680
+ 2680 5803
+ 2688 2685
+ 2685 5805
= 5806 2863
+ 1 2688
= 3521 5808
spec 15 2685 1313
spec 5809 2680 5810
refl 5804
law 5812
subst 5807 5803 5760 5811 5813
spec 5736 2680 5742
subst 5802 5804 5761 5814 5815
refl 5798
law 5817
subst 5801 5797 5761 5816 5818
spec 5736 5709 5742
subst 5796 5798 5762 5819 5820
refl 5792
law 5822
subst 5795 5791 5762 5821 5823
+ 5521 1
+ 2688 3521
= 5825 5826
+ 2693 5
+ 5828 1
= 5829 5737
all 5830
spec 23 2685 1313
spec 5831 2685 5832
spec 5827 5710 5833
subst 5759 5792 5763 5824 5834
subst 5759 5763 5716 5790 5835
refl 5755
law 5837
subst 5758 5754 5716 5836 5838
+ 5522 1
+ 2688 5825
= 5840 5841
spec 5831 5515 5832
spec 5842 5710 5843
subst 5713 5755 5717 5839 5844
subst 5713 5717 5519 5753 5845
+ 5516 1119
+ 5522 2743
= 5848 5840
= 2743 1
+ 132 132
+ 132 5851
* 5852 1
+ 283 283
+ 283 5854
* 5855 5
= 5856 1
* 5851 1
+ 312 5858
* 5854 5
+ 284 5860
= 5861 1
+ 2680 5858
+ 2685 5860
= 5864 2863
= 5860 1
+ 312 312
+ 284 284
= 5868 1
+ 2680 312
+ 2685 284
= 5871 2863
= 287 2681
spec 66 132 1313
spec 5873 1 5874
refl 5870
law 5876
subst 5872 312 2680 5875 5877
+ 1 284
= 5868 5879
refl 5867
law 5881
subst 5880 312 2680 5875 5882
subst 5869 5870 5709 5878 5883
* 5854 1
+ 287 287
= 5885 5886
+ 676 5
* 5888 1
+ 679 59
= 5889 5890
all 5891
spec 80 132 1313
spec 5892 132 5893
spec 5887 1 5894
subst 5866 5867 5709 5884 5895
refl 5863
law 5897
subst 5865 5858 5709 5896 5898
+ 1 5860
= 5861 5900
refl 5859
law 5902
subst 5901 312 2680 5875 5903
subst 5862 5863 5710 5899 5904
* 5855 1
+ 287 5885
= 5906 5907
spec 5892 5851 5893
spec 5908 1 5909
subst 5857 5859 5710 5905 5910
= 2743 64
= 2673 1
+ 5852 0
add0 5852
law 5915
+ 5852 1101
+ 5855 2672
+ 5855 1
= 5918 5919
spec 49 283 1313
refl 5917
law 5922
subst 5920 1101 0 5921 5923
+ 1 2672
= 2673 5925
= 1096 1
* 1335 132
* 1335 283
= 5929 1
* 51 132
* 1334 132
+ 5931 5932
* 51 283
* 1334 283
+ 5934 5935
= 5936 1
+ 132 5932
+ 283 5935
+ 283 1
= 5939 5940
= 5935 1
+ 5931 5931
+ 5934 5934
= 5944 1
+ 132 5931
+ 283 5934
= 5947 5940
spec 56 132 1313
refl 5946
law 5950
subst 5948 5931 132 5949 5951
+ 1 5934
= 5944 5953
refl 5943
law 5955
subst 5954 5931 132 5949 5956
subst 5945 5946 5851 5952 5957
spec 1514 132 1520
subst 5942 5943 5851 5958 5959
refl 5938
law 5961
subst 5941 5932 5851 5960 5962
+ 1 5935
= 5936 5964
refl 5933
law 5966
subst 5965 5931 132 5949 5967
subst 5937 5938 5852 5963 5968
spec 1760 132 1761
subst 5930 5933 5852 5969 5970
= 1096 2681
refl 1100
law 5973
subst 5972 960 1335 1423 5974
subst 5927 5928 5852 5971 5975
refl 1102
law 5977
subst 5926 1100 5852 5976 5978
subst 5913 5917 5914 5924 5979
subst 5913 5914 5852 5916 5980
refl 1119
law 5982
subst 5912 1102 5852 5981 5983
subst 5850 5853 5710 5911 5984
refl 5847
law 5986
subst 5849 1119 5710 5985 5987
+ 1 2743
= 2744 5989
= 2742 1
+ 676 676
+ 676 5992
* 5993 17
= 5994 1
* 5992 17
+ 1116 5996
= 5997 1
+ 2688 5996
= 5999 3521
= 5996 1
+ 1116 1116
= 6002 1
+ 2688 1116
= 6004 3521
* 1 676
= 679 6006
spec 66 283 1313
spec 6007 5 6008
refl 5871
law 6010
subst 6005 284 2685 6009 6011
+ 1 1116
= 6002 6013
refl 5868
law 6015
subst 6014 284 2685 6009 6016
subst 6003 5871 5515 6012 6017
* 5992 1
+ 679 679
= 6019 6020
+ 743 5
* 6022 1
+ 752 59
= 6023 6024
all 6025
spec 80 283 1313
spec 6026 283 6027
spec 6021 5 6028
subst 6001 5868 5515 6018 6029
refl 5864
law 6031
subst 6000 5860 5515 6030 6032
+ 1 5996
= 5997 6034
refl 5861
law 6036
subst 6035 284 2685 6009 6037
subst 5998 5864 5516 6033 6038
* 5993 1
+ 679 6019
= 6040 6041
spec 6026 5854 6027
spec 6042 5 6043
subst 5995 5861 5516 6039 6044
* 1 17
= 2742 6046
= 2670 1
+ 5855 0
add0 5855
law 6050
+ 5855 1097
+ 5993 1101
+ 5993 1
= 6053 6054
spec 49 132 1313
refl 6052
law 6057
subst 6055 1097 0 6056 6058
+ 1 1101
= 2670 6060
= 2669 1
* 1335 676
= 6063 1
* 51 676
* 1334 676
+ 6065 6066
= 6067 1
+ 676 6066
+ 676 1
= 6069 6070
= 6066 1
+ 6065 6065
= 6073 1
+ 676 6065
= 6075 6070
spec 56 283 1313
refl 5947
law 6078
subst 6076 5934 283 6077 6079
+ 1 6065
= 6073 6081
refl 5944
law 6083
subst 6082 5934 283 6077 6084
subst 6074 5947 5854 6080 6085
spec 1514 283 1520
subst 6072 5944 5854 6086 6087
refl 5939
law 6089
subst 6071 5935 5854 6088 6090
+ 1 6066
= 6067 6092
refl 5936
law 6094
subst 6093 5934 283 6077 6095
subst 6068 5939 5855 6091 6096
spec 1760 283 1761
subst 6064 5936 5855 6097 6098
= 2669 6006
refl 1096
law 6101
subst 6100 960 1335 1423 6102
subst 6062 5929 5855 6099 6103
refl 1098
law 6105
subst 6061 1096 5855 6104 6106
subst 6048 6052 6049 6059 6107
subst 6048 6049 5855 6051 6108
refl 1118
law 6110
subst 6047 1098 5855 6109 6111
subst 5991 5856 5516 6045 6112
refl 1120
law 6114
subst 5990 1118 5516 6113 6115
subst 5708 5847 5711 5988 6116
subst 5708 5711 5519 5846 6117
refl 5705
law 6119
subst 5707 1120 5519 6118 6120
+ 1 2744
= 2745 6122
= 2741 1
+ 2693 2688
spec 5647 2688 5648
+ 2693 1116
+ 2804 1115
= 6128 4531
* 1 743
= 752 6130
spec 66 676 1313
spec 6131 17 6132
refl 6127
law 6134
subst 6129 1116 2688 6133 6135
+ 1 1115
= 2741 6137
* 963 1
= 6139 2682
spec 66 743 1313
spec 6140 117 6141
refl 1117
law 6143
subst 6138 1115 2693 6142 6144
subst 6124 6127 6125 6136 6145
subst 6124 6125 4835 6126 6146
refl 1121
law 6148
subst 6123 1117 4835 6147 6149
subst 5514 5705 5520 6121 6150
subst 5514 5520 4841 5704 6151
refl 5511
law 6153
subst 5513 1121 4841 6152 6154
+ 1 2745
= 2746 6156
= 2739 1
+ 2687 2687
+ 2687 6159
+ 2682 6160
+ 2682 6161
+ 2682 6162
+ 4828 6163
+ 2690 2690
+ 2690 6165
+ 2687 6166
+ 2687 6167
+ 2687 6168
+ 4843 6169
= 6170 1
+ 2687 2695
+ 2687 6172
+ 2687 6173
+ 2682 6174
+ 2682 6175
+ 2682 6176
+ 2690 6177
+ 2690 2805
+ 2690 6179
+ 2690 6180
+ 2687 6181
+ 2687 6182
+ 2687 6183
+ 2695 6184
= 6185 1
+ 2690 6176
+ 2682 6187
+ 2695 6183
+ 2687 6189
= 6190 3010
= 6189 1
+ 2690 6175
+ 2682 6193
+ 2695 6182
+ 2687 6195
= 6196 3010
= 6195 1
+ 2690 6174
+ 2682 6199
+ 2695 6181
+ 2687 6201
= 6202 3010
= 6201 1
+ 2690 6173
+ 2687 6205
+ 2695 6180
+ 2690 6207
= 6208 3912
= 6207 1
+ 2690 6172
+ 2687 6211
+ 2695 6179
+ 2690 6213
= 6214 3912
+ 2695 3912
+ 2690 4130
= 6216 6217
spec 5279 2687 5280
spec 6218 2695 6219
refl 6212
law 6221
subst 6215 6211 4829 6220 6222
spec 6218 6172 6219
subst 6210 6212 4830 6223 6224
refl 6206
law 6226
subst 6209 6205 4830 6225 6227
spec 6218 6173 6219
subst 6204 6206 4831 6228 6229
refl 6200
law 6231
subst 6203 6199 4831 6230 6232
+ 2695 3010
+ 2687 4130
= 6234 6235
spec 5279 2682 5280
spec 6236 6174 6237
subst 6198 6200 4832 6233 6238
refl 6194
law 6240
subst 6197 6193 4832 6239 6241
spec 6236 6175 6237
subst 6192 6194 4833 6242 6243
refl 6188
law 6245
subst 6191 6187 4833 6244 6246
spec 6236 6176 6237
subst 6186 6188 4834 6247 6248
+ 2695 6163
+ 2690 6250
+ 2805 6169
+ 2695 6252
= 6253 4130
= 6252 1
+ 2695 6162
+ 2682 6256
+ 2805 6168
+ 2687 6258
= 6259 3010
= 6258 1
+ 2695 6161
+ 2682 6262
+ 2805 6167
+ 2687 6264
= 6265 3010
= 6264 1
+ 2695 6160
+ 2682 6268
+ 2805 6166
+ 2687 6270
= 6271 3010
= 6270 1
+ 2695 6159
+ 2687 6274
+ 2805 6165
+ 2690 6276
= 6277 3912
= 6276 1
+ 2695 2687
+ 2687 6280
+ 2805 2690
+ 2690 6282
= 6283 3912
spec 5369 2687 5370
refl 6281
law 6286
subst 6284 6280 6172 6285 6287
+ 2805 3912
+ 2690 5276
= 6289 6290
spec 5383 2687 5384
spec 6291 2687 6292
subst 6279 6281 6173 6288 6293
refl 6275
law 6295
subst 6278 6274 6173 6294 6296
spec 6291 6159 6292
subst 6273 6275 6174 6297 6298
refl 6269
law 6300
subst 6272 6268 6174 6299 6301
+ 2805 3010
+ 2687 5276
= 6303 6304
spec 5383 2682 5384
spec 6305 6160 6306
subst 6267 6269 6175 6302 6307
refl 6263
law 6309
subst 6266 6262 6175 6308 6310
spec 6305 6161 6306
subst 6261 6263 6176 6311 6312
refl 6257
law 6314
subst 6260 6256 6176 6313 6315
spec 6305 6162 6306
subst 6255 6257 6177 6316 6317
refl 6251
law 6319
subst 6254 6250 6177 6318 6320
spec 5431 6163 5437
subst 6171 6251 6178 6321 6322
subst 6171 6178 4834 6249 6323
+ 4828 1009
+ 4843 2738
= 6326 5429
= 2738 1
+ 2682 2682
+ 2682 6329
+ 6160 6330
+ 6166 6160
= 6332 1
+ 2682 6159
+ 2682 6334
+ 2682 6335
+ 2687 6336
+ 2687 6165
+ 2687 6338
+ 2687 6339
+ 2690 6340
= 6341 1
+ 2687 6335
+ 2682 6343
+ 2690 6339
+ 2687 6345
= 6346 3010
= 6345 1
+ 2687 6334
+ 2682 6349
+ 2690 6338
+ 2687 6351
= 6352 3010
+ 2690 3010
+ 2687 3912
= 6354 6355
spec 5029 2682 5030
spec 6356 6159 6357
refl 6350
law 6359
subst 6353 6349 6161 6358 6360
spec 6356 6334 6357
subst 6348 6350 6162 6361 6362
refl 6344
law 6364
subst 6347 6343 6162 6363 6365
spec 6356 6335 6357
subst 6342 6344 6163 6366 6367
+ 6159 6330
+ 2687 6369
+ 6165 6160
+ 2690 6371
= 6372 3912
= 6371 1
+ 2682 2687
+ 2682 6375
+ 2682 6376
+ 2687 6377
+ 2687 2690
+ 2687 6379
+ 2687 6380
+ 2690 6381
= 6382 1
+ 2687 6376
+ 2682 6384
+ 2690 6380
+ 2687 6386
= 6387 3010
= 6386 1
+ 2687 6375
+ 2682 6390
+ 2690 6379
+ 2687 6392
= 6393 3010
spec 6356 2687 6357
refl 6391
law 6396
subst 6394 6390 6334 6395 6397
spec 6356 6375 6357
subst 6389 6391 6335 6398 6399
refl 6385
law 6401
subst 6388 6384 6335 6400 6402
spec 6356 6376 6357
subst 6383 6385 6336 6403 6404
+ 2687 6330
+ 2687 6406
+ 2690 6160
+ 2690 6408
= 6409 3912
= 6408 1
+ 2687 6329
+ 2682 6412
+ 2690 6159
+ 2687 6414
= 6415 3010
= 6414 1
+ 2687 2682
+ 2682 6418
+ 2690 2687
+ 2687 6420
= 6421 3010
+ 1 2690
= 3912 6423
spec 15 2687 1313
spec 6424 2682 6425
refl 6419
law 6427
subst 6422 6418 6375 6426 6428
spec 6356 2682 6357
subst 6417 6419 6376 6429 6430
refl 6413
law 6432
subst 6416 6412 6376 6431 6433
spec 6356 6329 6357
subst 6411 6413 6377 6434 6435
refl 6407
law 6437
subst 6410 6406 6377 6436 6438
+ 6165 1
+ 2690 3912
= 6440 6441
spec 5450 2687 5451
spec 6442 6330 6443
subst 6374 6407 6378 6439 6444
subst 6374 6378 6336 6405 6445
refl 6370
law 6447
subst 6373 6369 6336 6446 6448
+ 6166 1
+ 2690 6440
= 6450 6451
spec 5450 6159 5451
spec 6452 6330 6453
subst 6333 6370 6337 6449 6454
subst 6333 6337 6163 6368 6455
+ 6160 1008
+ 6166 2737
= 6458 6450
= 2737 1
+ 963 963
+ 963 6461
* 6462 1
+ 961 961
+ 961 6464
* 6465 5
= 6466 1
* 6461 1
+ 6139 6468
* 961 5
* 6464 5
+ 6470 6471
= 6472 1
+ 2682 6468
+ 2687 6471
= 6475 3010
= 6471 1
+ 6139 6139
+ 6470 6470
= 6479 1
+ 2682 6139
+ 2687 6470
= 6482 3010
* 961 1
= 6484 2683
spec 66 963 1313
spec 6485 1 6486
refl 6481
law 6488
subst 6483 6139 2682 6487 6489
+ 1 6470
= 6479 6491
refl 6478
law 6493
subst 6492 6139 2682 6487 6494
subst 6480 6481 6329 6490 6495
* 6464 1
+ 6484 6484
= 6497 6498
+ 955 5
* 6500 1
+ 1052 59
= 6501 6502
all 6503
spec 80 963 1313
spec 6504 963 6505
spec 6499 1 6506
subst 6477 6478 6329 6496 6507
refl 6474
law 6509
subst 6476 6468 6329 6508 6510
+ 1 6471
= 6472 6512
refl 6469
law 6514
subst 6513 6139 2682 6487 6515
subst 6473 6474 6330 6511 6516
* 6465 1
+ 6484 6497
= 6518 6519
spec 6504 6461 6505
spec 6520 1 6521
subst 6467 6469 6330 6517 6522
= 2737 64
= 2663 1
+ 6462 0
add0 6462
law 6527
+ 6462 969
+ 6465 2662
+ 6465 1
= 6530 6531
spec 49 961 1313
refl 6529
law 6534
subst 6532 969 0 6533 6535
+ 1 2662
= 2663 6537
= 962 1
* 1335 963
* 1335 961
= 6541 1
* 51 963
* 1334 963
+ 6543 6544
* 51 961
* 1334 961
+ 6546 6547
= 6548 1
+ 963 6544
+ 961 6547
+ 961 1
= 6551 6552
= 6547 1
+ 6543 6543
+ 6546 6546
= 6556 1
+ 963 6543
+ 961 6546
= 6559 6552
spec 56 963 1313
refl 6558
law 6562
subst 6560 6543 963 6561 6563
+ 1 6546
= 6556 6565
refl 6555
law 6567
subst 6566 6543 963 6561 6568
subst 6557 6558 6461 6564 6569
spec 1514 963 1520
subst 6554 6555 6461 6570 6571
refl 6550
law 6573
subst 6553 6544 6461 6572 6574
+ 1 6547
= 6548 6576
refl 6545
law 6578
subst 6577 6543 963 6561 6579
subst 6549 6550 6462 6575 6580
spec 1760 963 1761
subst 6542 6545 6462 6581 6582
= 962 2683
refl 968
law 6585
subst 6584 960 1335 1423 6586
subst 6539 6540 6462 6583 6587
refl 970
law 6589
subst 6538 968 6462 6588 6590
subst 6525 6529 6526 6536 6591
subst 6525 6526 6462 6528 6592
refl 1008
law 6594
subst 6524 970 6462 6593 6595
subst 6460 6463 6330 6523 6596
refl 6457
law 6598
subst 6459 1008 6330 6597 6599
+ 1 2737
= 2738 6601
= 2736 1
+ 955 955
+ 955 6604
* 6605 17
= 6606 1
* 6604 17
+ 1005 6608
= 6609 1
+ 2690 6608
= 6611 3912
= 6608 1
+ 1005 1005
= 6614 1
+ 2690 1005
= 6616 3912
* 1 955
= 1052 6618
spec 66 961 1313
spec 6619 5 6620
refl 6482
law 6622
subst 6617 6470 2687 6621 6623
+ 1 1005
= 6614 6625
refl 6479
law 6627
subst 6626 6470 2687 6621 6628
subst 6615 6482 6159 6624 6629
* 6604 1
+ 1052 1052
= 6631 6632
+ 952 5
* 6634 1
+ 1028 59
= 6635 6636
all 6637
spec 80 961 1313
spec 6638 961 6639
spec 6633 5 6640
subst 6613 6479 6159 6630 6641
refl 6475
law 6643
subst 6612 6471 6159 6642 6644
+ 1 6608
= 6609 6646
refl 6472
law 6648
subst 6647 6470 2687 6621 6649
subst 6610 6475 6160 6645 6650
* 6605 1
+ 1052 6631
= 6652 6653
spec 6638 6464 6639
spec 6654 5 6655
subst 6607 6472 6160 6651 6656
= 2736 6046
= 2660 1
+ 6465 0
add0 6465
law 6661
+ 6465 964
+ 6605 969
+ 6605 1
= 6664 6665
spec 49 963 1313
refl 6663
law 6668
subst 6666 964 0 6667 6669
+ 1 969
= 2660 6671
= 2659 1
* 1335 955
= 6674 1
* 51 955
* 1334 955
+ 6676 6677
= 6678 1
+ 955 6677
+ 955 1
= 6680 6681
= 6677 1
+ 6676 6676
= 6684 1
+ 955 6676
= 6686 6681
spec 56 961 1313
refl 6559
law 6689
subst 6687 6546 961 6688 6690
+ 1 6676
= 6684 6692
refl 6556
law 6694
subst 6693 6546 961 6688 6695
subst 6685 6559 6464 6691 6696
spec 1514 961 1520
subst 6683 6556 6464 6697 6698
refl 6551
law 6700
subst 6682 6547 6464 6699 6701
+ 1 6677
= 6678 6703
refl 6548
law 6705
subst 6704 6546 961 6688 6706
subst 6679 6551 6465 6702 6707
spec 1760 961 1761
subst 6675 6548 6465 6708 6709
= 2659 6618
refl 962
law 6712
subst 6711 960 1335 1423 6713
subst 6673 6541 6465 6710 6714
refl 965
law 6716
subst 6672 962 6465 6715 6717
subst 6659 6663 6660 6670 6718
subst 6659 6660 6465 6662 6719
refl 1007
law 6721
subst 6658 965 6465 6720 6722
subst 6603 6466 6160 6657 6723
refl 1009
law 6725
subst 6602 1007 6160 6724 6726
subst 6328 6457 6331 6600 6727
subst 6328 6331 6163 6456 6728
refl 6325
law 6730
subst 6327 1009 6163 6729 6731
+ 1 2738
= 2739 6733
= 2735 1
+ 2695 2690
spec 5369 2690 5370
+ 2695 1005
+ 2805 1004
= 6739 5276
* 1 952
= 1028 6741
spec 66 955 1313
spec 6742 17 6743
refl 6738
law 6745
subst 6740 1005 2690 6744 6746
+ 1 1004
= 2735 6748
* 2645 1
* 1 2645
= 6750 6751
spec 66 952 1313
spec 6752 117 6753
refl 1006
law 6755
subst 6749 1004 2695 6754 6756
subst 6735 6738 6736 6747 6757
subst 6735 6736 4828 6737 6758
refl 1010
law 6760
subst 6734 1006 4828 6759 6761
subst 6158 6325 6164 6732 6762
subst 6158 6164 4834 6324 6763
refl 1122
law 6765
subst 6157 1010 4834 6764 6766
subst 4827 5511 4842 6155 6767
subst 4827 4842 2779 5510 6768
refl 4824
law 6770
subst 4826 1122 2779 6769 6771
+ 1 2746
= 2747 6773
= 2733 1
+ 2686 2686
+ 2686 6776
+ 2684 6777
+ 2684 6778
+ 2684 6779
+ 2683 6780
+ 2683 6781
+ 2683 6782
+ 2681 6783
+ 2681 6784
+ 2681 6785
+ 2752 6786
+ 2784 2784
+ 2784 6788
+ 2783 6789
+ 2783 6790
+ 2783 6791
+ 2782 6792
+ 2782 6793
+ 2782 6794
+ 2781 6795
+ 2781 6796
+ 2781 6797
+ 2791 6798
= 6799 1
+ 2686 2751
+ 2686 6801
+ 2686 6802
+ 2684 6803
+ 2684 6804
+ 2684 6805
+ 2683 6806
+ 2683 6807
+ 2683 6808
+ 2681 6809
+ 2681 6810
+ 2681 6811
+ 2689 6812
+ 2784 2790
+ 2784 6814
+ 2784 6815
+ 2783 6816
+ 2783 6817
+ 2783 6818
+ 2782 6819
+ 2782 6820
+ 2782 6821
+ 2781 6822
+ 2781 6823
+ 2781 6824
+ 2785 6825
= 6826 1
+ 2689 6811
+ 2681 6828
+ 2785 6824
+ 2781 6830
= 6831 2872
= 6830 1
+ 2689 6810
+ 2681 6834
+ 2785 6823
+ 2781 6836
= 6837 2872
= 6836 1
+ 2689 6809
+ 2681 6840
+ 2785 6822
+ 2781 6842
= 6843 2872
= 6842 1
+ 2689 6808
+ 2683 6846
+ 2785 6821
+ 2782 6848
= 6849 3019
= 6848 1
+ 2689 6807
+ 2683 6852
+ 2785 6820
+ 2782 6854
= 6855 3019
= 6854 1
+ 2689 6806
+ 2683 6858
+ 2785 6819
+ 2782 6860
= 6861 3019
= 6860 1
+ 2689 6805
+ 2684 6864
+ 2785 6818
+ 2783 6866
= 6867 3262
= 6866 1
+ 2689 6804
+ 2684 6870
+ 2785 6817
+ 2783 6872
= 6873 3262
= 6872 1
+ 2689 6803
+ 2684 6876
+ 2785 6816
+ 2783 6878
= 6879 3262
= 6878 1
+ 2689 6802
+ 2686 6882
+ 2785 6815
+ 2784 6884
= 6885 3530
= 6884 1
+ 2689 6801
+ 2686 6888
+ 2785 6814
+ 2784 6890
= 6891 3530
+ 2785 3530
+ 2784 3928
= 6893 6894
spec 3936 2686 3937
spec 6895 2751 6896
refl 6889
law 6898
subst 6892 6888 2753 6897 6899
spec 6895 6801 6896
subst 6887 6889 2754 6900 6901
refl 6883
law 6903
subst 6886 6882 2754 6902 6904
spec 6895 6802 6896
subst 6881 6883 2755 6905 6906
refl 6877
law 6908
subst 6880 6876 2755 6907 6909
+ 2785 3262
+ 2783 3928
= 6911 6912
spec 3936 2684 3937
spec 6913 6803 6914
subst 6875 6877 2756 6910 6915
refl 6871
law 6917
subst 6874 6870 2756 6916 6918
spec 6913 6804 6914
subst 6869 6871 2757 6919 6920
refl 6865
law 6922
subst 6868 6864 2757 6921 6923
spec 6913 6805 6914
subst 6863 6865 2758 6924 6925
refl 6859
law 6927
subst 6862 6858 2758 6926 6928
+ 2785 3019
+ 2782 3928
= 6930 6931
spec 3936 2683 3937
spec 6932 6806 6933
subst 6857 6859 2759 6929 6934
refl 6853
law 6936
subst 6856 6852 2759 6935 6937
spec 6932 6807 6933
subst 6851 6853 2760 6938 6939
refl 6847
law 6941
subst 6850 6846 2760 6940 6942
spec 6932 6808 6933
subst 6845 6847 2761 6943 6944
refl 6841
law 6946
subst 6844 6840 2761 6945 6947
+ 2785 2872
+ 2781 3928
= 6949 6950
spec 3936 2681 3937
spec 6951 6809 6952
subst 6839 6841 2762 6948 6953
refl 6835
law 6955
subst 6838 6834 2762 6954 6956
spec 6951 6810 6952
subst 6833 6835 2763 6957 6958
refl 6829
law 6960
subst 6832 6828 2763 6959 6961
spec 6951 6811 6952
subst 6827 6829 2764 6962 6963
+ 2751 6786
+ 2689 6965
+ 2790 6798
+ 2785 6967
= 6968 3928
= 6967 1
+ 2686 2750
+ 2686 6971
+ 2686 6972
+ 2684 6973
+ 2684 6974
+ 2684 6975
+ 2683 6976
+ 2683 6977
+ 2683 6978
+ 2681 6979
+ 2681 6980
+ 2681 6981
+ 2691 6982
+ 2784 2789
+ 2784 6984
+ 2784 6985
+ 2783 6986
+ 2783 6987
+ 2783 6988
+ 2782 6989
+ 2782 6990
+ 2782 6991
+ 2781 6992
+ 2781 6993
+ 2781 6994
+ 2786 6995
= 6996 1
+ 2691 6981
+ 2681 6998
+ 2786 6994
+ 2781 7000
= 7001 2872
= 7000 1
+ 2691 6980
+ 2681 7004
+ 2786 6993
+ 2781 7006
= 7007 2872
= 7006 1
+ 2691 6979
+ 2681 7010
+ 2786 6992
+ 2781 7012
= 7013 2872
= 7012 1
+ 2691 6978
+ 2683 7016
+ 2786 6991
+ 2782 7018
= 7019 3019
= 7018 1
+ 2691 6977
+ 2683 7022
+ 2786 6990
+ 2782 7024
= 7025 3019
= 7024 1
+ 2691 6976
+ 2683 7028
+ 2786 6989
+ 2782 7030
= 7031 3019
= 7030 1
+ 2691 6975
+ 2684 7034
+ 2786 6988
+ 2783 7036
= 7037 3262
= 7036 1
+ 2691 6974
+ 2684 7040
+ 2786 6987
+ 2783 7042
= 7043 3262
= 7042 1
+ 2691 6973
+ 2684 7046
+ 2786 6986
+ 2783 7048
= 7049 3262
= 7048 1
+ 2691 6972
+ 2686 7052
+ 2786 6985
+ 2784 7054
= 7055 3530
= 7054 1
+ 2691 6971
+ 2686 7058
+ 2786 6984
+ 2784 7060
= 7061 3530
+ 2786 3530
+ 2784 4132
= 7063 7064
spec 4141 2686 4142
spec 7065 2750 7066
refl 7059
law 7068
subst 7062 7058 6801 7067 7069
spec 7065 6971 7066
subst 7057 7059 6802 7070 7071
refl 7053
law 7073
subst 7056 7052 6802 7072 7074
spec 7065 6972 7066
subst 7051 7053 6803 7075 7076
refl 7047
law 7078
subst 7050 7046 6803 7077 7079
+ 2786 3262
+ 2783 4132
= 7081 7082
spec 4141 2684 4142
spec 7083 6973 7084
subst 7045 7047 6804 7080 7085
refl 7041
law 7087
subst 7044 7040 6804 7086 7088
spec 7083 6974 7084
subst 7039 7041 6805 7089 7090
refl 7035
law 7092
subst 7038 7034 6805 7091 7093
spec 7083 6975 7084
subst 7033 7035 6806 7094 7095
refl 7029
law 7097
subst 7032 7028 6806 7096 7098
+ 2786 3019
+ 2782 4132
= 7100 7101
spec 4141 2683 4142
spec 7102 6976 7103
subst 7027 7029 6807 7099 7104
refl 7023
law 7106
subst 7026 7022 6807 7105 7107
spec 7102 6977 7103
subst 7021 7023 6808 7108 7109
refl 7017
law 7111
subst 7020 7016 6808 7110 7112
spec 7102 6978 7103
subst 7015 7017 6809 7113 7114
refl 7011
law 7116
subst 7014 7010 6809 7115 7117
+ 2786 2872
+ 2781 4132
= 7119 7120
spec 4141 2681 4142
spec 7121 6979 7122
subst 7009 7011 6810 7118 7123
refl 7005
law 7125
subst 7008 7004 6810 7124 7126
spec 7121 6980 7122
subst 7003 7005 6811 7127 7128
refl 6999
law 7130
subst 7002 6998 6811 7129 7131
spec 7121 6981 7122
subst 6997 6999 6812 7132 7133
+ 2750 6786
+ 2691 7135
+ 2789 6798
+ 2786 7137
= 7138 4132
= 7137 1
+ 2686 2694
+ 2686 7141
+ 2686 7142
+ 2684 7143
+ 2684 7144
+ 2684 7145
+ 2683 7146
+ 2683 7147
+ 2683 7148
+ 2681 7149
+ 2681 7150
+ 2681 7151
+ 2692 7152
+ 2784 2788
+ 2784 7154
+ 2784 7155
+ 2783 7156
+ 2783 7157
+ 2783 7158
+ 2782 7159
+ 2782 7160
+ 2782 7161
+ 2781 7162
+ 2781 7163
+ 2781 7164
+ 2787 7165
= 7166 1
+ 2692 7151
+ 2681 7168
+ 2787 7164
+ 2781 7170
= 7171 2872
= 7170 1
+ 2692 7150
+ 2681 7174
+ 2787 7163
+ 2781 7176
= 7177 2872
= 7176 1
+ 2692 7149
+ 2681 7180
+ 2787 7162
+ 2781 7182
= 7183 2872
= 7182 1
+ 2692 7148
+ 2683 7186
+ 2787 7161
+ 2782 7188
= 7189 3019
= 7188 1
+ 2692 7147
+ 2683 7192
+ 2787 7160
+ 2782 7194
= 7195 3019
= 7194 1
+ 2692 7146
+ 2683 7198
+ 2787 7159
+ 2782 7200
= 7201 3019
= 7200 1
+ 2692 7145
+ 2684 7204
+ 2787 7158
+ 2783 7206
= 7207 3262
= 7206 1
+ 2692 7144
+ 2684 7210
+ 2787 7157
+ 2783 7212
= 7213 3262
= 7212 1
+ 2692 7143
+ 2684 7216
+ 2787 7156
+ 2783 7218
= 7219 3262
= 7218 1
+ 2692 7142
+ 2686 7222
+ 2787 7155
+ 2784 7224
= 7225 3530
= 7224 1
+ 2692 7141
+ 2686 7228
+ 2787 7154
+ 2784 7230
= 7231 3530
+ 2787 3530
+ 2784 4345
= 7233 7234
spec 4353 2686 4354
spec 7235 2694 7236
refl 7229
law 7238
subst 7232 7228 6971 7237 7239
spec 7235 7141 7236
subst 7227 7229 6972 7240 7241
refl 7223
law 7243
subst 7226 7222 6972 7242 7244
spec 7235 7142 7236
subst 7221 7223 6973 7245 7246
refl 7217
law 7248
subst 7220 7216 6973 7247 7249
+ 2787 3262
+ 2783 4345
= 7251 7252
spec 4353 2684 4354
spec 7253 7143 7254
subst 7215 7217 6974 7250 7255
refl 7211
law 7257
subst 7214 7210 6974 7256 7258
spec 7253 7144 7254
subst 7209 7211 6975 7259 7260
refl 7205
law 7262
subst 7208 7204 6975 7261 7263
spec 7253 7145 7254
subst 7203 7205 6976 7264 7265
refl 7199
law 7267
subst 7202 7198 6976 7266 7268
+ 2787 3019
+ 2782 4345
= 7270 7271
spec 4353 2683 4354
spec 7272 7146 7273
subst 7197 7199 6977 7269 7274
refl 7193
law 7276
subst 7196 7192 6977 7275 7277
spec 7272 7147 7273
subst 7191 7193 6978 7278 7279
refl 7187
law 7281
subst 7190 7186 6978 7280 7282
spec 7272 7148 7273
subst 7185 7187 6979 7283 7284
refl 7181
law 7286
subst 7184 7180 6979 7285 7287
+ 2787 2872
+ 2781 4345
= 7289 7290
spec 4353 2681 4354
spec 7291 7149 7292
subst 7179 7181 6980 7288 7293
refl 7175
law 7295
subst 7178 7174 6980 7294 7296
spec 7291 7150 7292
subst 7173 7175 6981 7297 7298
refl 7169
law 7300
subst 7172 7168 6981 7299 7301
spec 7291 7151 7292
subst 7167 7169 6982 7302 7303
+ 2694 6786
+ 2692 7305
+ 2788 6798
+ 2787 7307
= 7308 4345
= 7307 1
+ 2694 6785
+ 2681 7311
+ 2788 6797
+ 2781 7313
= 7314 2872
= 7313 1
+ 2694 6784
+ 2681 7317
+ 2788 6796
+ 2781 7319
= 7320 2872
= 7319 1
+ 2694 6783
+ 2681 7323
+ 2788 6795
+ 2781 7325
= 7326 2872
= 7325 1
+ 2694 6782
+ 2683 7329
+ 2788 6794
+ 2782 7331
= 7332 3019
= 7331 1
+ 2694 6781
+ 2683 7335
+ 2788 6793
+ 2782 7337
= 7338 3019
= 7337 1
+ 2694 6780
+ 2683 7341
+ 2788 6792
+ 2782 7343
= 7344 3019
= 7343 1
+ 2694 6779
+ 2684 7347
+ 2788 6791
+ 2783 7349
= 7350 3262
= 7349 1
+ 2694 6778
+ 2684 7353
+ 2788 6790
+ 2783 7355
= 7356 3262
= 7355 1
+ 2694 6777
+ 2684 7359
+ 2788 6789
+ 2783 7361
= 7362 3262
= 7361 1
+ 2694 6776
+ 2686 7365
+ 2788 6788
+ 2784 7367
= 7368 3530
= 7367 1
+ 2694 2686
+ 2686 7371
+ 2788 2784
+ 2784 7373
= 7374 3530
+ 1 2788
= 4533 7376
spec 15 2694 1313
spec 7377 2686 7378
refl 7372
law 7380
subst 7375 7371 7141 7379 7381
+ 2788 3530
+ 2784 4533
= 7383 7384
spec 4541 2686 4542
spec 7385 2686 7386
subst 7370 7372 7142 7382 7387
refl 7366
law 7389
subst 7369 7365 7142 7388 7390
spec 7385 6776 7386
subst 7364 7366 7143 7391 7392
refl 7360
law 7394
subst 7363 7359 7143 7393 7395
+ 2788 3262
+ 2783 4533
= 7397 7398
spec 4541 2684 4542
spec 7399 6777 7400
subst 7358 7360 7144 7396 7401
refl 7354
law 7403
subst 7357 7353 7144 7402 7404
spec 7399 6778 7400
subst 7352 7354 7145 7405 7406
refl 7348
law 7408
subst 7351 7347 7145 7407 7409
spec 7399 6779 7400
subst 7346 7348 7146 7410 7411
refl 7342
law 7413
subst 7345 7341 7146 7412 7414
+ 2788 3019
+ 2782 4533
= 7416 7417
spec 4541 2683 4542
spec 7418 6780 7419
subst 7340 7342 7147 7415 7420
refl 7336
law 7422
subst 7339 7335 7147 7421 7423
spec 7418 6781 7419
subst 7334 7336 7148 7424 7425
refl 7330
law 7427
subst 7333 7329 7148 7426 7428
spec 7418 6782 7419
subst 7328 7330 7149 7429 7430
refl 7324
law 7432
subst 7327 7323 7149 7431 7433
+ 2788 2872
+ 2781 4533
= 7435 7436
spec 4541 2681 4542
spec 7437 6783 7438
subst 7322 7324 7150 7434 7439
refl 7318
law 7441
subst 7321 7317 7150 7440 7442
spec 7437 6784 7438
subst 7316 7318 7151 7443 7444
refl 7312
law 7446
subst 7315 7311 7151 7445 7447
spec 7437 6785 7438
subst 7310 7312 7152 7448 7449
refl 7306
law 7451
subst 7309 7305 7152 7450 7452
spec 4644 6786 4650
subst 7140 7306 7153 7453 7454
subst 7140 7153 6982 7304 7455
refl 7136
law 7457
subst 7139 7135 6982 7456 7458
spec 4659 6786 4665
subst 6970 7136 6983 7459 7460
subst 6970 6983 6812 7134 7461
refl 6966
law 7463
subst 6969 6965 6812 7462 7464
spec 4674 6786 4680
subst 6800 6966 6813 7465 7466
subst 6800 6813 2764 6964 7467
+ 2752 1113
+ 2791 2732
= 7470 4672
= 2732 1
+ 2683 2683
+ 2683 7473
+ 2681 7474
+ 2681 7475
+ 2681 7476
+ 7477 6780
+ 2782 2782
+ 2782 7479
+ 2781 7480
+ 2781 7481
+ 2781 7482
+ 7483 6792
= 7484 1
+ 7476 6780
+ 2681 7486
+ 7482 6792
+ 2781 7488
= 7489 2872
= 7488 1
+ 7475 6780
+ 2681 7492
+ 7481 6792
+ 2781 7494
= 7495 2872
= 7494 1
+ 7474 6780
+ 2681 7498
+ 7480 6792
+ 2781 7500
= 7501 2872
= 7500 1
+ 7473 6780
+ 2683 7504
+ 7479 6792
+ 2782 7506
= 7507 3019
+ 7479 1
+ 2782 3019
= 7509 7510
spec 4763 2683 4764
spec 7511 6780 7512
refl 7505
law 7514
subst 7508 7504 6782 7513 7515
+ 7480 1
+ 2782 7509
= 7517 7518
spec 4763 7473 4764
spec 7519 6780 7520
subst 7503 7505 6783 7516 7521
refl 7499
law 7523
subst 7502 7498 6783 7522 7524
+ 7481 1
+ 2781 7517
= 7526 7527
spec 4798 7474 4799
spec 7528 6780 7529
subst 7497 7499 6784 7525 7530
refl 7493
law 7532
subst 7496 7492 6784 7531 7533
+ 7482 1
+ 2781 7526
= 7535 7536
spec 4798 7475 4799
spec 7537 6780 7538
subst 7491 7493 6785 7534 7539
refl 7487
law 7541
subst 7490 7486 6785 7540 7542
+ 7483 1
+ 2781 7535
= 7544 7545
spec 4798 7476 4799
spec 7546 6780 7547
subst 7485 7487 6786 7543 7548
+ 7477 1112
+ 7483 2731
= 7551 7544
= 2731 1
+ 132 6462
+ 132 7554
+ 132 7555
* 7556 5
+ 283 6465
+ 283 7558
+ 283 7559
* 7560 17
= 7561 1
* 7555 5
+ 310 7563
* 7559 17
+ 1133 7565
= 7566 1
+ 2684 7563
+ 2783 7565
= 7569 3262
= 7565 1
* 7554 5
+ 310 7572
* 7558 17
+ 1133 7574
= 7575 1
+ 2684 7572
+ 2783 7574
= 7578 3262
= 7574 1
* 6462 5
+ 310 7581
* 6465 17
+ 1133 7583
= 7584 1
+ 2684 7581
+ 2783 7583
= 7587 3262
= 7583 1
* 963 5
* 6461 5
+ 7590 7591
* 6464 17
+ 1031 7593
= 7594 1
+ 2686 7591
+ 2784 7593
= 7597 3530
= 7593 1
+ 7590 7590
+ 1031 1031
= 7601 1
+ 2686 7590
+ 2784 1031
= 7604 3530
spec 6485 5 6486
refl 7603
law 7607
subst 7605 7590 2686 7606 7608
+ 1 1031
= 7601 7610
refl 7600
law 7612
subst 7611 7590 2686 7606 7613
subst 7602 7603 6776 7609 7614
spec 6499 5 6506
subst 7599 7600 6776 7615 7616
refl 7596
law 7618
subst 7598 7591 6776 7617 7619
+ 1 7593
= 7594 7621
refl 7592
law 7623
subst 7622 7590 2686 7606 7624
subst 7595 7596 6777 7620 7625
spec 6520 5 6521
subst 7589 7592 6777 7626 7627
refl 7586
law 7629
subst 7588 7581 6777 7628 7630
+ 1 7583
= 7584 7632
spec 5873 5 5874
refl 7582
law 7635
subst 7633 310 2684 7634 7636
subst 7585 7586 6778 7631 7637
* 7558 1
+ 287 6518
= 7639 7640
spec 5892 6462 5893
spec 7641 5 7642
subst 7580 7582 6778 7638 7643
refl 7577
law 7645
subst 7579 7572 6778 7644 7646
+ 1 7574
= 7575 7648
refl 7573
law 7650
subst 7649 310 2684 7634 7651
subst 7576 7577 6779 7647 7652
* 7559 1
+ 287 7639
= 7654 7655
spec 5892 7554 5893
spec 7656 5 7657
subst 7571 7573 6779 7653 7658
refl 7568
law 7660
subst 7570 7563 6779 7659 7661
+ 1 7565
= 7566 7663
refl 7564
law 7665
subst 7664 310 2684 7634 7666
subst 7567 7568 6780 7662 7667
* 7560 1
+ 287 7654
= 7669 7670
spec 5892 7555 5893
spec 7671 5 7672
subst 7562 7564 6780 7668 7673
= 2731 6046
= 2653 1
+ 7556 0
add0 7556
law 7678
+ 7556 1088
+ 7560 2652
+ 7560 1
= 7681 7682
= 2652 1
+ 283 961
* 0 7685
spec 49 7685 1313
= 2652 48
+ 1 955
= 6681 7689
spec 15 961 1313
spec 7690 283 7691
refl 1088
law 7693
subst 7688 1081 7685 7692 7694
subst 7684 7686 0 7687 7695
refl 7680
law 7697
subst 7683 1088 0 7696 7698
+ 1 2652
= 2653 7700
= 1082 1
+ 132 963
* 1335 7703
* 1335 7685
= 7705 1
+ 132 6461
+ 132 7707
+ 7703 7708
+ 283 6464
+ 283 7710
+ 7685 7711
= 7712 1
+ 963 7708
+ 132 7714
+ 961 7711
+ 283 7716
= 7717 5940
= 7716 1
+ 963 7707
+ 132 7720
+ 961 7710
+ 283 7722
= 7723 5940
+ 961 5940
+ 283 6552
= 7725 7726
+ 955 8
+ 5 6681
= 7728 7729
all 7730
spec 34 963 1313
spec 7731 132 7732
spec 7727 6461 7733
refl 7721
law 7735
subst 7724 7720 7554 7734 7736
spec 7727 7707 7733
subst 7719 7721 7555 7737 7738
refl 7715
law 7740
subst 7718 7714 7555 7739 7741
+ 7685 1
= 7743 7726
+ 5888 1
+ 676 8
= 7745 7746
all 7747
spec 23 132 1313
spec 7748 963 7749
spec 7744 7708 7750
subst 7713 7715 7556 7742 7751
* 51 7703
* 1334 7703
+ 7753 7754
* 51 7685
* 1334 7685
+ 7756 7757
= 7758 1
+ 7703 7754
+ 7685 7757
= 7761 7743
= 7757 1
+ 7703 7703
+ 7685 7685
= 7765 1
+ 963 7703
+ 132 7767
+ 961 7685
+ 283 7769
= 7770 5940
spec 7727 963 7733
refl 7768
law 7773
subst 7771 7767 7707 7772 7774
spec 7744 7703 7750
subst 7766 7768 7708 7775 7776
+ 7753 7753
+ 7756 7756
= 7779 1
+ 7703 7753
+ 7685 7756
= 7782 7743
= 7756 1
+ 5931 6543
+ 5934 6546
= 7786 1
+ 132 6543
+ 283 6546
= 7789 5940
refl 7788
law 7791
subst 7790 6543 963 6561 7792
= 7786 6565
refl 7785
law 7795
subst 7794 5931 132 5949 7796
subst 7787 7788 7703 7793 7797
* 51 5940
+ 5934 55
= 7799 7800
spec 1498 132 1499
spec 7801 963 7802
subst 7784 7785 7703 7798 7803
refl 7781
law 7805
subst 7783 7753 7703 7804 7806
+ 1 7756
= 7779 7808
refl 7778
law 7810
subst 7809 7753 7703 7804 7811
subst 7780 7781 7764 7807 7812
spec 1514 7703 1520
subst 7763 7778 7764 7813 7814
subst 7763 7764 7708 7777 7815
refl 7760
law 7817
subst 7762 7754 7708 7816 7818
+ 1 7757
= 7758 7820
refl 7755
law 7822
subst 7821 7753 7703 7804 7823
subst 7759 7760 7709 7819 7824
spec 1760 7703 1761
subst 7706 7755 7709 7825 7826
subst 7706 7709 7556 7752 7827
* 1335 1083
* 1335 1081
= 7830 1637
+ 1 961
= 6552 7832
spec 15 963 1313
spec 7833 132 7834
refl 7829
law 7836
subst 7831 1083 7703 7835 7837
* 1 1081
= 1082 7839
refl 1087
law 7841
subst 7840 960 1335 1423 7842
subst 7702 7829 7704 7838 7843
subst 7702 7704 7556 7828 7844
refl 1089
law 7846
subst 7701 1087 7556 7845 7847
subst 7676 7680 7677 7699 7848
subst 7676 7677 7556 7679 7849
refl 1112
law 7851
subst 7675 1089 7556 7850 7852
subst 7553 7557 6780 7674 7853
refl 7550
law 7855
subst 7552 1112 6780 7854 7856
+ 1 2731
= 2732 7858
= 2730 1
+ 676 6605
+ 676 7861
+ 676 7862
* 7863 5
= 7864 1
* 7862 5
+ 677 7866
= 7867 1
+ 2681 7654
+ 2781 7866
= 7870 2872
= 7866 1
* 7861 5
+ 677 7873
= 7874 1
+ 2681 7639
+ 2781 7873
= 7877 2872
= 7873 1
* 6605 5
+ 677 7880
= 7881 1
+ 2681 6518
+ 2781 7880
= 7884 2872
= 7880 1
* 6604 5
+ 1029 7887
= 7888 1
+ 2683 6497
+ 2782 7887
= 7891 3019
= 7887 1
+ 1029 1029
= 7894 1
+ 2683 6484
+ 2782 1029
= 7897 3019
spec 6619 1 6620
refl 7896
law 7900
subst 7898 6484 2683 7899 7901
+ 1 1029
= 7894 7903
refl 6498
law 7905
subst 7904 6484 2683 7899 7906
subst 7895 7896 7473 7902 7907
spec 6633 1 6640
subst 7893 6498 7473 7908 7909
refl 7890
law 7911
subst 7892 6497 7473 7910 7912
+ 1 7887
= 7888 7914
refl 6519
law 7916
subst 7915 6484 2683 7899 7917
subst 7889 7890 7474 7913 7918
spec 6654 1 6655
subst 7886 6519 7474 7919 7920
refl 7883
law 7922
subst 7885 6518 7474 7921 7923
+ 1 7880
= 7881 7925
spec 6007 1 6008
refl 7640
law 7928
subst 7926 287 2681 7927 7929
subst 7882 7883 7475 7924 7930
* 7861 1
+ 679 6652
= 7932 7933
spec 6026 6465 6027
spec 7934 1 7935
subst 7879 7640 7475 7931 7936
refl 7876
law 7938
subst 7878 7639 7475 7937 7939
+ 1 7873
= 7874 7941
refl 7655
law 7943
subst 7942 287 2681 7927 7944
subst 7875 7876 7476 7940 7945
* 7862 1
+ 679 7932
= 7947 7948
spec 6026 7558 6027
spec 7949 1 7950
subst 7872 7655 7476 7946 7951
refl 7869
law 7953
subst 7871 7654 7476 7952 7954
+ 1 7866
= 7867 7956
refl 7670
law 7958
subst 7957 287 2681 7927 7959
subst 7868 7869 7477 7955 7960
* 7863 1
+ 679 7947
= 7962 7963
spec 6026 7559 6027
spec 7964 1 7965
subst 7865 7670 7477 7961 7966
= 2730 64
= 2650 1
+ 7560 0
add0 7560
law 7971
+ 7560 1084
+ 7863 1088
+ 7863 1
= 7974 7975
= 1088 1
* 0 7703
spec 49 7703 1313
= 1088 48
refl 1084
law 7981
subst 7980 1083 7703 7835 7982
subst 7977 7978 0 7979 7983
refl 7973
law 7985
subst 7976 1084 0 7984 7986
+ 1 1088
= 2650 7988
= 2649 1
+ 676 955
* 1335 7991
= 7992 1
+ 676 6604
+ 676 7994
+ 7991 7995
= 7996 1
+ 955 7995
+ 676 7998
= 7999 6070
= 7998 1
+ 955 7994
+ 676 8002
= 8003 6070
+ 955 6070
+ 676 6681
= 8005 8006
+ 952 8
+ 952 1
+ 5 8009
= 8008 8010
all 8011
spec 34 961 1313
spec 8012 283 8013
spec 8007 6464 8014
refl 7723
law 8016
subst 8004 7722 7558 8015 8017
spec 8007 7710 8014
subst 8001 7723 7559 8018 8019
refl 7717
law 8021
subst 8000 7716 7559 8020 8022
+ 7991 1
= 8024 8006
+ 6022 1
+ 743 8
= 8026 8027
all 8028
spec 23 283 1313
spec 8029 961 8030
spec 8025 7711 8031
subst 7997 7717 7560 8023 8032
* 51 7991
* 1334 7991
+ 8034 8035
= 8036 1
+ 7991 8035
= 8038 8024
= 8035 1
+ 7991 7991
= 8041 1
+ 955 7991
+ 676 8043
= 8044 6070
spec 8007 961 8014
refl 7770
law 8047
subst 8045 7769 7710 8046 8048
spec 8025 7685 8031
subst 8042 7770 7711 8049 8050
+ 8034 8034
= 8052 1
+ 7991 8034
= 8054 8024
= 8034 1
+ 6065 6676
= 8057 1
+ 676 6676
= 8059 6070
refl 7789
law 8061
subst 8060 6546 961 6688 8062
= 8057 6692
refl 7786
law 8065
subst 8064 5934 283 6077 8066
subst 8058 7789 7685 8063 8067
* 51 6070
+ 6065 55
= 8069 8070
spec 1498 283 1499
spec 8071 961 8072
subst 8056 7786 7685 8068 8073
refl 7782
law 8075
subst 8055 7756 7685 8074 8076
+ 1 8034
= 8052 8078
refl 7779
law 8080
subst 8079 7756 7685 8074 8081
subst 8053 7782 7765 8077 8082
spec 1514 7685 1520
subst 8040 7779 7765 8083 8084
subst 8040 7765 7711 8051 8085
refl 7761
law 8087
subst 8039 7757 7711 8086 8088
+ 1 8035
= 8036 8090
refl 7758
law 8092
subst 8091 7756 7685 8074 8093
subst 8037 7761 7712 8089 8094
spec 1760 7685 1761
subst 7993 7758 7712 8095 8096
subst 7993 7712 7560 8033 8097
* 1335 1078
= 8099 1637
refl 7830
law 8101
subst 8100 1081 7685 7692 8102
* 1 1078
= 2649 8104
refl 1082
law 8106
subst 8105 960 1335 1423 8107
subst 7990 7830 7705 8103 8108
subst 7990 7705 7560 8098 8109
refl 1085
law 8111
subst 7989 1082 7560 8110 8112
subst 7969 7973 7970 7987 8113
subst 7969 7970 7560 7972 8114
refl 1111
law 8116
subst 7968 1085 7560 8115 8117
subst 7860 7669 7477 7967 8118
refl 1113
law 8120
subst 7859 1111 7477 8119 8121
subst 7472 7550 7478 7857 8122
subst 7472 7478 6786 7549 8123
refl 7469
law 8125
subst 7471 1113 6786 8124 8126
+ 1 2732
= 2733 8128
= 2729 1
+ 2689 2691
+ 8131 2750
+ 2785 2786
+ 8133 1
+ 2785 4132
= 8134 8135
spec 4678 2691 4679
spec 8136 2750 8137
+ 8131 1109
+ 8133 2728
= 8140 8134
= 2728 1
* 7991 117
+ 743 952
* 8144 132
= 8145 1
+ 1094 982
+ 2667 1021
= 8148 1
+ 2692 982
+ 2787 1021
= 8151 4345
spec 6742 117 6743
refl 8150
law 8154
subst 8152 982 2694 8153 8155
+ 1 1021
= 8148 8157
spec 6131 117 6132
refl 8147
law 8160
subst 8158 1094 2692 8159 8161
subst 8149 8150 2750 8156 8162
* 8144 1
+ 752 1028
= 8164 8165
+ 963 5
* 8167 1
+ 6139 59
= 8168 8169
all 8170
spec 80 676 1313
spec 8171 955 8172
spec 8166 117 8173
subst 8146 8147 2750 8163 8174
= 2728 2680
+ 1 952
= 8009 8177
spec 15 955 1313
spec 8178 676 8179
refl 1109
law 8181
subst 8176 1078 7991 8180 8182
subst 8142 8143 2750 8175 8183
refl 8139
law 8185
subst 8141 1109 2750 8184 8186
+ 1 2728
= 2729 8188
= 2727 1
* 8144 17
+ 963 2645
* 8192 117
= 8193 1
+ 1093 981
+ 1032 2657
= 8196 1
+ 2689 981
+ 2785 2657
= 8199 3928
spec 6752 17 6753
refl 8198
law 8202
subst 8200 981 2691 8201 8203
+ 1 2657
= 8196 8205
spec 6140 17 6141
refl 8195
law 8208
subst 8206 1093 2689 8207 8209
subst 8197 8198 8131 8204 8210
* 8192 1
+ 6139 6750
= 8212 8213
+ 961 5
* 8215 1
+ 6484 59
= 8216 8217
all 8218
spec 80 743 1313
spec 8219 952 8220
spec 8214 17 8221
subst 8194 8195 8131 8211 8222
* 1 117
= 2727 8224
+ 2645 1
+ 1 2645
= 8226 8227
spec 15 952 1313
spec 8228 743 8229
refl 1108
law 8231
subst 8225 1076 8144 8230 8232
subst 8190 8191 8131 8223 8233
refl 1110
law 8235
subst 8189 1108 8131 8234 8236
subst 8130 8139 8132 8187 8237
subst 8130 8132 2752 8138 8238
refl 1114
law 8240
subst 8129 1110 2752 8239 8241
subst 6775 7469 6787 8127 8242
subst 6775 6787 2764 7468 8243
refl 1123
law 8245
subst 6774 1114 2764 8244 8246
subst 2749 4824 2780 6772 8247
subst 2749 2780 2726 4823 8248
subst 2748 1123 2726 8249 8246
+ 2779 2764
+ 2820 2803
= 8252 1
+ 2778 2764
+ 2680 8254
+ 2819 2803
+ 2685 8256
= 8257 2863
= 8256 1
+ 2777 2764
+ 2680 8260
+ 2818 2803
+ 2685 8262
= 8263 2863
= 8262 1
+ 2776 2764
+ 2680 8266
+ 2817 2803
+ 2685 8268
= 8269 2863
= 8268 1
+ 2681 2719
+ 2681 8272
+ 2681 8273
+ 2682 8274
+ 2781 2850
+ 2781 8276
+ 2781 8277
+ 2687 8278
= 8279 1
+ 2682 8273
+ 2681 8281
+ 2687 8277
+ 2781 8283
= 8284 2872
= 8283 1
+ 2682 8272
+ 2681 8287
+ 2687 8276
+ 2781 8289
= 8290 2872
+ 2687 2872
+ 2781 3010
= 8292 8293
spec 4885 2681 4886
spec 8294 2719 8295
refl 8288
law 8297
subst 8291 8287 2721 8296 8298
spec 8294 8272 8295
subst 8286 8288 2722 8299 8300
refl 8282
law 8302
subst 8285 8281 2722 8301 8303
spec 8294 8273 8295
subst 8280 8282 2723 8304 8305
+ 2775 2764
+ 2682 8307
+ 2816 2803
+ 2687 8309
= 8310 3010
= 8309 1
+ 2681 2718
+ 2681 8313
+ 2681 8314
+ 2682 8315
+ 2781 2849
+ 2781 8317
+ 2781 8318
+ 2687 8319
= 8320 1
+ 2682 8314
+ 2681 8322
+ 2687 8318
+ 2781 8324
= 8325 2872
= 8324 1
+ 2682 8313
+ 2681 8328
+ 2687 8317
+ 2781 8330
= 8331 2872
spec 8294 2718 8295
refl 8329
law 8334
subst 8332 8328 8272 8333 8335
spec 8294 8313 8295
subst 8327 8329 8273 8336 8337
refl 8323
law 8339
subst 8326 8322 8273 8338 8340
spec 8294 8314 8295
subst 8321 8323 8274 8341 8342
+ 2774 2764
+ 2682 8344
+ 2815 2803
+ 2687 8346
= 8347 3010
= 8346 1
+ 2681 2717
+ 2681 8350
+ 2681 8351
+ 2682 8352
+ 2781 2848
+ 2781 8354
+ 2781 8355
+ 2687 8356
= 8357 1
+ 2682 8351
+ 2681 8359
+ 2687 8355
+ 2781 8361
= 8362 2872
= 8361 1
+ 2682 8350
+ 2681 8365
+ 2687 8354
+ 2781 8367
= 8368 2872
spec 8294 2717 8295
refl 8366
law 8371
subst 8369 8365 8313 8370 8372
spec 8294 8350 8295
subst 8364 8366 8314 8373 8374
refl 8360
law 8376
subst 8363 8359 8314 8375 8377
spec 8294 8351 8295
subst 8358 8360 8315 8378 8379
+ 2773 2764
+ 2682 8381
+ 2814 2803
+ 2687 8383
= 8384 3010
= 8383 1
+ 2684 2710
+ 2684 8387
+ 2684 8388
+ 2683 8389
+ 2683 8390
+ 2683 8391
+ 2681 8392
+ 2681 8393
+ 2681 8394
+ 2685 8395
+ 2783 2841
+ 2783 8397
+ 2783 8398
+ 2782 8399
+ 2782 8400
+ 2782 8401
+ 2781 8402
+ 2781 8403
+ 2781 8404
+ 2688 8405
= 8406 1
+ 2685 8394
+ 2681 8408
+ 2688 8404
+ 2781 8410
= 8411 2872
= 8410 1
+ 2685 8393
+ 2681 8414
+ 2688 8403
+ 2781 8416
= 8417 2872
= 8416 1
+ 2685 8392
+ 2681 8420
+ 2688 8402
+ 2781 8422
= 8423 2872
= 8422 1
+ 2685 8391
+ 2683 8426
+ 2688 8401
+ 2782 8428
= 8429 3019
= 8428 1
+ 2685 8390
+ 2683 8432
+ 2688 8400
+ 2782 8434
= 8435 3019
= 8434 1
+ 2685 8389
+ 2683 8438
+ 2688 8399
+ 2782 8440
= 8441 3019
= 8440 1
+ 2685 8388
+ 2684 8444
+ 2688 8398
+ 2783 8446
= 8447 3262
= 8446 1
+ 2685 8387
+ 2684 8450
+ 2688 8397
+ 2783 8452
= 8453 3262
+ 2688 3262
+ 2783 3521
= 8455 8456
spec 5740 2684 5741
spec 8457 2710 8458
refl 8451
law 8460
subst 8454 8450 2712 8459 8461
spec 8457 8387 8458
subst 8449 8451 2713 8462 8463
refl 8445
law 8465
subst 8448 8444 2713 8464 8466
spec 8457 8388 8458
subst 8443 8445 2714 8467 8468
refl 8439
law 8470
subst 8442 8438 2714 8469 8471
+ 2688 3019
+ 2782 3521
= 8473 8474
spec 5740 2683 5741
spec 8475 8389 8476
subst 8437 8439 2715 8472 8477
refl 8433
law 8479
subst 8436 8432 2715 8478 8480
spec 8475 8390 8476
subst 8431 8433 2716 8481 8482
refl 8427
law 8484
subst 8430 8426 2716 8483 8485
spec 8475 8391 8476
subst 8425 8427 2717 8486 8487
refl 8421
law 8489
subst 8424 8420 2717 8488 8490
+ 2688 2872
+ 2781 3521
= 8492 8493
spec 5740 2681 5741
spec 8494 8392 8495
subst 8419 8421 8350 8491 8496
refl 8415
law 8498
subst 8418 8414 8350 8497 8499
spec 8494 8393 8495
subst 8413 8415 8351 8500 8501
refl 8409
law 8503
subst 8412 8408 8351 8502 8504
spec 8494 8394 8495
subst 8407 8409 8352 8505 8506
+ 2772 2764
+ 2685 8508
+ 2813 2803
+ 2688 8510
= 8511 3521
= 8510 1
+ 2684 2709
+ 2684 8514
+ 2684 8515
+ 2683 8516
+ 2683 8517
+ 2683 8518
+ 2681 8519
+ 2681 8520
+ 2681 8521
+ 2685 8522
+ 2783 2840
+ 2783 8524
+ 2783 8525
+ 2782 8526
+ 2782 8527
+ 2782 8528
+ 2781 8529
+ 2781 8530
+ 2781 8531
+ 2688 8532
= 8533 1
+ 2685 8521
+ 2681 8535
+ 2688 8531
+ 2781 8537
= 8538 2872
= 8537 1
+ 2685 8520
+ 2681 8541
+ 2688 8530
+ 2781 8543
= 8544 2872
= 8543 1
+ 2685 8519
+ 2681 8547
+ 2688 8529
+ 2781 8549
= 8550 2872
= 8549 1
+ 2685 8518
+ 2683 8553
+ 2688 8528
+ 2782 8555
= 8556 3019
= 8555 1
+ 2685 8517
+ 2683 8559
+ 2688 8527
+ 2782 8561
= 8562 3019
= 8561 1
+ 2685 8516
+ 2683 8565
+ 2688 8526
+ 2782 8567
= 8568 3019
= 8567 1
+ 2685 8515
+ 2684 8571
+ 2688 8525
+ 2783 8573
= 8574 3262
= 8573 1
+ 2685 8514
+ 2684 8577
+ 2688 8524
+ 2783 8579
= 8580 3262
spec 8457 2709 8458
refl 8578
law 8583
subst 8581 8577 8387 8582 8584
spec 8457 8514 8458
subst 8576 8578 8388 8585 8586
refl 8572
law 8588
subst 8575 8571 8388 8587 8589
spec 8457 8515 8458
subst 8570 8572 8389 8590 8591
refl 8566
law 8593
subst 8569 8565 8389 8592 8594
spec 8475 8516 8476
subst 8564 8566 8390 8595 8596
refl 8560
law 8598
subst 8563 8559 8390 8597 8599
spec 8475 8517 8476
subst 8558 8560 8391 8600 8601
refl 8554
law 8603
subst 8557 8553 8391 8602 8604
spec 8475 8518 8476
subst 8552 8554 8392 8605 8606
refl 8548
law 8608
subst 8551 8547 8392 8607 8609
spec 8494 8519 8495
subst 8546 8548 8393 8610 8611
refl 8542
law 8613
subst 8545 8541 8393 8612 8614
spec 8494 8520 8495
subst 8540 8542 8394 8615 8616
refl 8536
law 8618
subst 8539 8535 8394 8617 8619
spec 8494 8521 8495
subst 8534 8536 8395 8620 8621
+ 2771 2764
+ 2685 8623
+ 2812 2803
+ 2688 8625
= 8626 3521
= 8625 1
+ 2684 2708
+ 2684 8629
+ 2684 8630
+ 2683 8631
+ 2683 8632
+ 2683 8633
+ 2681 8634
+ 2681 8635
+ 2681 8636
+ 2685 8637
+ 2783 2839
+ 2783 8639
+ 2783 8640
+ 2782 8641
+ 2782 8642
+ 2782 8643
+ 2781 8644
+ 2781 8645
+ 2781 8646
+ 2688 8647
= 8648 1
+ 2685 8636
+ 2681 8650
+ 2688 8646
+ 2781 8652
= 8653 2872
= 8652 1
+ 2685 8635
+ 2681 8656
+ 2688 8645
+ 2781 8658
= 8659 2872
= 8658 1
+ 2685 8634
+ 2681 8662
+ 2688 8644
+ 2781 8664
= 8665 2872
= 8664 1
+ 2685 8633
+ 2683 8668
+ 2688 8643
+ 2782 8670
= 8671 3019
= 8670 1
+ 2685 8632
+ 2683 8674
+ 2688 8642
+ 2782 8676
= 8677 3019
= 8676 1
+ 2685 8631
+ 2683 8680
+ 2688 8641
+ 2782 8682
= 8683 3019
= 8682 1
+ 2685 8630
+ 2684 8686
+ 2688 8640
+ 2783 8688
= 8689 3262
= 8688 1
+ 2685 8629
+ 2684 8692
+ 2688 8639
+ 2783 8694
= 8695 3262
spec 8457 2708 8458
refl 8693
law 8698
subst 8696 8692 8514 8697 8699
spec 8457 8629 8458
subst 8691 8693 8515 8700 8701
refl 8687
law 8703
subst 8690 8686 8515 8702 8704
spec 8457 8630 8458
subst 8685 8687 8516 8705 8706
refl 8681
law 8708
subst 8684 8680 8516 8707 8709
spec 8475 8631 8476
subst 8679 8681 8517 8710 8711
refl 8675
law 8713
subst 8678 8674 8517 8712 8714
spec 8475 8632 8476
subst 8673 8675 8518 8715 8716
refl 8669
law 8718
subst 8672 8668 8518 8717 8719
spec 8475 8633 8476
subst 8667 8669 8519 8720 8721
refl 8663
law 8723
subst 8666 8662 8519 8722 8724
spec 8494 8634 8495
subst 8661 8663 8520 8725 8726
refl 8657
law 8728
subst 8660 8656 8520 8727 8729
spec 8494 8635 8495
subst 8655 8657 8521 8730 8731
refl 8651
law 8733
subst 8654 8650 8521 8732 8734
spec 8494 8636 8495
subst 8649 8651 8522 8735 8736
+ 2770 2764
+ 2685 8738
+ 2811 2803
+ 2688 8740
= 8741 3521
= 8740 1
+ 2686 2704
+ 2686 8744
+ 2686 8745
+ 2684 8746
+ 2684 8747
+ 2684 8748
+ 2683 8749
+ 2683 8750
+ 2683 8751
+ 2681 8752
+ 2681 8753
+ 2681 8754
+ 2687 8755
+ 2784 2835
+ 2784 8757
+ 2784 8758
+ 2783 8759
+ 2783 8760
+ 2783 8761
+ 2782 8762
+ 2782 8763
+ 2782 8764
+ 2781 8765
+ 2781 8766
+ 2781 8767
+ 2690 8768
= 8769 1
+ 2687 8754
+ 2681 8771
+ 2690 8767
+ 2781 8773
= 8774 2872
= 8773 1
+ 2687 8753
+ 2681 8777
+ 2690 8766
+ 2781 8779
= 8780 2872
= 8779 1
+ 2687 8752
+ 2681 8783
+ 2690 8765
+ 2781 8785
= 8786 2872
= 8785 1
+ 2687 8751
+ 2683 8789
+ 2690 8764
+ 2782 8791
= 8792 3019
= 8791 1
+ 2687 8750
+ 2683 8795
+ 2690 8763
+ 2782 8797
= 8798 3019
= 8797 1
+ 2687 8749
+ 2683 8801
+ 2690 8762
+ 2782 8803
= 8804 3019
= 8803 1
+ 2687 8748
+ 2684 8807
+ 2690 8761
+ 2783 8809
= 8810 3262
= 8809 1
+ 2687 8747
+ 2684 8813
+ 2690 8760
+ 2783 8815
= 8816 3262
= 8815 1
+ 2687 8746
+ 2684 8819
+ 2690 8759
+ 2783 8821
= 8822 3262
= 8821 1
+ 2687 8745
+ 2686 8825
+ 2690 8758
+ 2784 8827
= 8828 3530
= 8827 1
+ 2687 8744
+ 2686 8831
+ 2690 8757
+ 2784 8833
= 8834 3530
+ 2690 3530
+ 2784 3912
= 8836 8837
spec 5029 2686 5030
spec 8838 2704 8839
refl 8832
law 8841
subst 8835 8831 2706 8840 8842
spec 8838 8744 8839
subst 8830 8832 2707 8843 8844
refl 8826
law 8846
subst 8829 8825 2707 8845 8847
spec 8838 8745 8839
subst 8824 8826 2708 8848 8849
refl 8820
law 8851
subst 8823 8819 2708 8850 8852
+ 2690 3262
+ 2783 3912
= 8854 8855
spec 5029 2684 5030
spec 8856 8746 8857
subst 8818 8820 8629 8853 8858
refl 8814
law 8860
subst 8817 8813 8629 8859 8861
spec 8856 8747 8857
subst 8812 8814 8630 8862 8863
refl 8808
law 8865
subst 8811 8807 8630 8864 8866
spec 8856 8748 8857
subst 8806 8808 8631 8867 8868
refl 8802
law 8870
subst 8805 8801 8631 8869 8871
+ 2690 3019
+ 2782 3912
= 8873 8874
spec 5029 2683 5030
spec 8875 8749 8876
subst 8800 8802 8632 8872 8877
refl 8796
law 8879
subst 8799 8795 8632 8878 8880
spec 8875 8750 8876
subst 8794 8796 8633 8881 8882
refl 8790
law 8884
subst 8793 8789 8633 8883 8885
spec 8875 8751 8876
subst 8788 8790 8634 8886 8887
refl 8784
law 8889
subst 8787 8783 8634 8888 8890
+ 2690 2872
+ 2781 3912
= 8892 8893
spec 5029 2681 5030
spec 8894 8752 8895
subst 8782 8784 8635 8891 8896
refl 8778
law 8898
subst 8781 8777 8635 8897 8899
spec 8894 8753 8895
subst 8776 8778 8636 8900 8901
refl 8772
law 8903
subst 8775 8771 8636 8902 8904
spec 8894 8754 8895
subst 8770 8772 8637 8905 8906
+ 2769 2764
+ 2687 8908
+ 2810 2803
+ 2690 8910
= 8911 3912
= 8910 1
+ 2686 2703
+ 2686 8914
+ 2686 8915
+ 2684 8916
+ 2684 8917
+ 2684 8918
+ 2683 8919
+ 2683 8920
+ 2683 8921
+ 2681 8922
+ 2681 8923
+ 2681 8924
+ 2687 8925
+ 2784 2834
+ 2784 8927
+ 2784 8928
+ 2783 8929
+ 2783 8930
+ 2783 8931
+ 2782 8932
+ 2782 8933
+ 2782 8934
+ 2781 8935
+ 2781 8936
+ 2781 8937
+ 2690 8938
= 8939 1
+ 2687 8924
+ 2681 8941
+ 2690 8937
+ 2781 8943
= 8944 2872
= 8943 1
+ 2687 8923
+ 2681 8947
+ 2690 8936
+ 2781 8949
= 8950 2872
= 8949 1
+ 2687 8922
+ 2681 8953
+ 2690 8935
+ 2781 8955
= 8956 2872
= 8955 1
+ 2687 8921
+ 2683 8959
+ 2690 8934
+ 2782 8961
= 8962 3019
= 8961 1
+ 2687 8920
+ 2683 8965
+ 2690 8933
+ 2782 8967
= 8968 3019
= 8967 1
+ 2687 8919
+ 2683 8971
+ 2690 8932
+ 2782 8973
= 8974 3019
= 8973 1
+ 2687 8918
+ 2684 8977
+ 2690 8931
+ 2783 8979
= 8980 3262
= 8979 1
+ 2687 8917
+ 2684 8983
+ 2690 8930
+ 2783 8985
= 8986 3262
= 8985 1
+ 2687 8916
+ 2684 8989
+ 2690 8929
+ 2783 8991
= 8992 3262
= 8991 1
+ 2687 8915
+ 2686 8995
+ 2690 8928
+ 2784 8997
= 8998 3530
= 8997 1
+ 2687 8914
+ 2686 9001
+ 2690 8927
+ 2784 9003
= 9004 3530
spec 8838 2703 8839
refl 9002
law 9007
subst 9005 9001 8744 9006 9008
spec 8838 8914 8839
subst 9000 9002 8745 9009 9010
refl 8996
law 9012
subst 8999 8995 8745 9011 9013
spec 8838 8915 8839
subst 8994 8996 8746 9014 9015
refl 8990
law 9017
subst 8993 8989 8746 9016 9018
spec 8856 8916 8857
subst 8988 8990 8747 9019 9020
refl 8984
law 9022
subst 8987 8983 8747 9021 9023
spec 8856 8917 8857
subst 8982 8984 8748 9024 9025
refl 8978
law 9027
subst 8981 8977 8748 9026 9028
spec 8856 8918 8857
subst 8976 8978 8749 9029 9030
refl 8972
law 9032
subst 8975 8971 8749 9031 9033
spec 8875 8919 8876
subst 8970 8972 8750 9034 9035
refl 8966
law 9037
subst 8969 8965 8750 9036 9038
spec 8875 8920 8876
subst 8964 8966 8751 9039 9040
refl 8960
law 9042
subst 8963 8959 8751 9041 9043
spec 8875 8921 8876
subst 8958 8960 8752 9044 9045
refl 8954
law 9047
subst 8957 8953 8752 9046 9048
spec 8894 8922 8895
subst 8952 8954 8753 9049 9050
refl 8948
law 9052
subst 8951 8947 8753 9051 9053
spec 8894 8923 8895
subst 8946 8948 8754 9054 9055
refl 8942
law 9057
subst 8945 8941 8754 9056 9058
spec 8894 8924 8895
subst 8940 8942 8755 9059 9060
+ 2768 2764
+ 2687 9062
+ 2809 2803
+ 2690 9064
= 9065 3912
= 9064 1
+ 2686 2702
+ 2686 9068
+ 2686 9069
+ 2684 9070
+ 2684 9071
+ 2684 9072
+ 2683 9073
+ 2683 9074
+ 2683 9075
+ 2681 9076
+ 2681 9077
+ 2681 9078
+ 2687 9079
+ 2784 2833
+ 2784 9081
+ 2784 9082
+ 2783 9083
+ 2783 9084
+ 2783 9085
+ 2782 9086
+ 2782 9087
+ 2782 9088
+ 2781 9089
+ 2781 9090
+ 2781 9091
+ 2690 9092
= 9093 1
+ 2687 9078
+ 2681 9095
+ 2690 9091
+ 2781 9097
= 9098 2872
= 9097 1
+ 2687 9077
+ 2681 9101
+ 2690 9090
+ 2781 9103
= 9104 2872
= 9103 1
+ 2687 9076
+ 2681 9107
+ 2690 9089
+ 2781 9109
= 9110 2872
= 9109 1
+ 2687 9075
+ 2683 9113
+ 2690 9088
+ 2782 9115
= 9116 3019
= 9115 1
+ 2687 9074
+ 2683 9119
+ 2690 9087
+ 2782 9121
= 9122 3019
= 9121 1
+ 2687 9073
+ 2683 9125
+ 2690 9086
+ 2782 9127
= 9128 3019
= 9127 1
+ 2687 9072
+ 2684 9131
+ 2690 9085
+ 2783 9133
= 9134 3262
= 9133 1
+ 2687 9071
+ 2684 9137
+ 2690 9084
+ 2783 9139
= 9140 3262
= 9139 1
+ 2687 9070
+ 2684 9143
+ 2690 9083
+ 2783 9145
= 9146 3262
= 9145 1
+ 2687 9069
+ 2686 9149
+ 2690 9082
+ 2784 9151
= 9152 3530
= 9151 1
+ 2687 9068
+ 2686 9155
+ 2690 9081
+ 2784 9157
= 9158 3530
spec 8838 2702 8839
refl 9156
law 9161
subst 9159 9155 8914 9160 9162
spec 8838 9068 8839
subst 9154 9156 8915 9163 9164
refl 9150
law 9166
subst 9153 9149 8915 9165 9167
spec 8838 9069 8839
subst 9148 9150 8916 9168 9169
refl 9144
law 9171
subst 9147 9143 8916 9170 9172
spec 8856 9070 8857
subst 9142 9144 8917 9173 9174
refl 9138
law 9176
subst 9141 9137 8917 9175 9177
spec 8856 9071 8857
subst 9136 9138 8918 9178 9179
refl 9132
law 9181
subst 9135 9131 8918 9180 9182
spec 8856 9072 8857
subst 9130 9132 8919 9183 9184
refl 9126
law 9186
subst 9129 9125 8919 9185 9187
spec 8875 9073 8876
subst 9124 9126 8920 9188 9189
refl 9120
law 9191
subst 9123 9119 8920 9190 9192
spec 8875 9074 8876
subst 9118 9120 8921 9193 9194
refl 9114
law 9196
subst 9117 9113 8921 9195 9197
spec 8875 9075 8876
subst 9112 9114 8922 9198 9199
refl 9108
law 9201
subst 9111 9107 8922 9200 9202
spec 8894 9076 8895
subst 9106 9108 8923 9203 9204
refl 9102
law 9206
subst 9105 9101 8923 9205 9207
spec 8894 9077 8895
subst 9100 9102 8924 9208 9209
refl 9096
law 9211
subst 9099 9095 8924 9210 9212
spec 8894 9078 8895
subst 9094 9096 8925 9213 9214
+ 2767 2764
+ 2687 9216
+ 2808 2803
+ 2690 9218
= 9219 3912
= 9218 1
+ 2686 2701
+ 2686 9222
+ 2686 9223
+ 2684 9224
+ 2684 9225
+ 2684 9226
+ 2683 9227
+ 2683 9228
+ 2683 9229
+ 2681 9230
+ 2681 9231
+ 2681 9232
+ 2688 9233
+ 2784 2832
+ 2784 9235
+ 2784 9236
+ 2783 9237
+ 2783 9238
+ 2783 9239
+ 2782 9240
+ 2782 9241
+ 2782 9242
+ 2781 9243
+ 2781 9244
+ 2781 9245
+ 2693 9246
= 9247 1
+ 2688 9232
+ 2681 9249
+ 2693 9245
+ 2781 9251
= 9252 2872
= 9251 1
+ 2688 9231
+ 2681 9255
+ 2693 9244
+ 2781 9257
= 9258 2872
= 9257 1
+ 2688 9230
+ 2681 9261
+ 2693 9243
+ 2781 9263
= 9264 2872
= 9263 1
+ 2688 9229
+ 2683 9267
+ 2693 9242
+ 2782 9269
= 9270 3019
= 9269 1
+ 2688 9228
+ 2683 9273
+ 2693 9241
+ 2782 9275
= 9276 3019
= 9275 1
+ 2688 9227
+ 2683 9279
+ 2693 9240
+ 2782 9281
= 9282 3019
= 9281 1
+ 2688 9226
+ 2684 9285
+ 2693 9239
+ 2783 9287
= 9288 3262
= 9287 1
+ 2688 9225
+ 2684 9291
+ 2693 9238
+ 2783 9293
= 9294 3262
= 9293 1
+ 2688 9224
+ 2684 9297
+ 2693 9237
+ 2783 9299
= 9300 3262
= 9299 1
+ 2688 9223
+ 2686 9303
+ 2693 9236
+ 2784 9305
= 9306 3530
= 9305 1
+ 2688 9222
+ 2686 9309
+ 2693 9235
+ 2784 9311
= 9312 3530
+ 2693 3530
+ 2784 3926
= 9314 9315
spec 5578 2686 5579
spec 9316 2701 9317
refl 9310
law 9319
subst 9313 9309 9068 9318 9320
spec 9316 9222 9317
subst 9308 9310 9069 9321 9322
refl 9304
law 9324
subst 9307 9303 9069 9323 9325
spec 9316 9223 9317
subst 9302 9304 9070 9326 9327
refl 9298
law 9329
subst 9301 9297 9070 9328 9330
+ 2693 3262
+ 2783 3926
= 9332 9333
spec 5578 2684 5579
spec 9334 9224 9335
subst 9296 9298 9071 9331 9336
refl 9292
law 9338
subst 9295 9291 9071 9337 9339
spec 9334 9225 9335
subst 9290 9292 9072 9340 9341
refl 9286
law 9343
subst 9289 9285 9072 9342 9344
spec 9334 9226 9335
subst 9284 9286 9073 9345 9346
refl 9280
law 9348
subst 9283 9279 9073 9347 9349
+ 2693 3019
+ 2782 3926
= 9351 9352
spec 5578 2683 5579
spec 9353 9227 9354
subst 9278 9280 9074 9350 9355
refl 9274
law 9357
subst 9277 9273 9074 9356 9358
spec 9353 9228 9354
subst 9272 9274 9075 9359 9360
refl 9268
law 9362
subst 9271 9267 9075 9361 9363
spec 9353 9229 9354
subst 9266 9268 9076 9364 9365
refl 9262
law 9367
subst 9265 9261 9076 9366 9368
+ 2693 2872
+ 2781 3926
= 9370 9371
spec 5578 2681 5579
spec 9372 9230 9373
subst 9260 9262 9077 9369 9374
refl 9256
law 9376
subst 9259 9255 9077 9375 9377
spec 9372 9231 9373
subst 9254 9256 9078 9378 9379
refl 9250
law 9381
subst 9253 9249 9078 9380 9382
spec 9372 9232 9373
subst 9248 9250 9079 9383 9384
+ 2766 2764
+ 2688 9386
+ 2807 2803
+ 2693 9388
= 9389 3926
= 9388 1
+ 2689 2699
+ 2686 9392
+ 2686 9393
+ 2686 9394
+ 2684 9395
+ 2684 9396
+ 2684 9397
+ 2683 9398
+ 2683 9399
+ 2683 9400
+ 2681 9401
+ 2681 9402
+ 2681 9403
+ 2690 9404
+ 2785 2830
+ 2784 9406
+ 2784 9407
+ 2784 9408
+ 2783 9409
+ 2783 9410
+ 2783 9411
+ 2782 9412
+ 2782 9413
+ 2782 9414
+ 2781 9415
+ 2781 9416
+ 2781 9417
+ 2695 9418
= 9419 1
+ 2690 9403
+ 2681 9421
+ 2695 9417
+ 2781 9423
= 9424 2872
= 9423 1
+ 2690 9402
+ 2681 9427
+ 2695 9416
+ 2781 9429
= 9430 2872
= 9429 1
+ 2690 9401
+ 2681 9433
+ 2695 9415
+ 2781 9435
= 9436 2872
= 9435 1
+ 2690 9400
+ 2683 9439
+ 2695 9414
+ 2782 9441
= 9442 3019
= 9441 1
+ 2690 9399
+ 2683 9445
+ 2695 9413
+ 2782 9447
= 9448 3019
= 9447 1
+ 2690 9398
+ 2683 9451
+ 2695 9412
+ 2782 9453
= 9454 3019
= 9453 1
+ 2690 9397
+ 2684 9457
+ 2695 9411
+ 2783 9459
= 9460 3262
= 9459 1
+ 2690 9396
+ 2684 9463
+ 2695 9410
+ 2783 9465
= 9466 3262
= 9465 1
+ 2690 9395
+ 2684 9469
+ 2695 9409
+ 2783 9471
= 9472 3262
= 9471 1
+ 2690 9394
+ 2686 9475
+ 2695 9408
+ 2784 9477
= 9478 3530
= 9477 1
+ 2690 9393
+ 2686 9481
+ 2695 9407
+ 2784 9483
= 9484 3530
= 9483 1
+ 2690 9392
+ 2686 9487
+ 2695 9406
+ 2784 9489
= 9490 3530
+ 2695 3928
+ 2785 4130
= 9492 9493
spec 5279 2689 5280
spec 9494 2699 9495
refl 9488
law 9497
subst 9491 9487 2701 9496 9498
+ 2695 3530
+ 2784 4130
= 9500 9501
spec 5279 2686 5280
spec 9502 9392 9503
subst 9486 9488 9222 9499 9504
refl 9482
law 9506
subst 9485 9481 9222 9505 9507
spec 9502 9393 9503
subst 9480 9482 9223 9508 9509
refl 9476
law 9511
subst 9479 9475 9223 9510 9512
spec 9502 9394 9503
subst 9474 9476 9224 9513 9514
refl 9470
law 9516
subst 9473 9469 9224 9515 9517
+ 2695 3262
+ 2783 4130
= 9519 9520
spec 5279 2684 5280
spec 9521 9395 9522
subst 9468 9470 9225 9518 9523
refl 9464
law 9525
subst 9467 9463 9225 9524 9526
spec 9521 9396 9522
subst 9462 9464 9226 9527 9528
refl 9458
law 9530
subst 9461 9457 9226 9529 9531
spec 9521 9397 9522
subst 9456 9458 9227 9532 9533
refl 9452
law 9535
subst 9455 9451 9227 9534 9536
+ 2695 3019
+ 2782 4130
= 9538 9539
spec 5279 2683 5280
spec 9540 9398 9541
subst 9450 9452 9228 9537 9542
refl 9446
law 9544
subst 9449 9445 9228 9543 9545
spec 9540 9399 9541
subst 9444 9446 9229 9546 9547
refl 9440
law 9549
subst 9443 9439 9229 9548 9550
spec 9540 9400 9541
subst 9438 9440 9230 9551 9552
refl 9434
law 9554
subst 9437 9433 9230 9553 9555
+ 2695 2872
+ 2781 4130
= 9557 9558
spec 5279 2681 5280
spec 9559 9401 9560
subst 9432 9434 9231 9556 9561
refl 9428
law 9563
subst 9431 9427 9231 9562 9564
spec 9559 9402 9560
subst 9426 9428 9232 9565 9566
refl 9422
law 9568
subst 9425 9421 9232 9567 9569
spec 9559 9403 9560
subst 9420 9422 9233 9570 9571
+ 2765 2764
+ 2690 9573
+ 2806 2803
+ 2695 9575
= 9576 4130
= 9575 1
+ 2692 2696
+ 2691 9579
+ 2689 9580
+ 2686 9581
+ 2686 9582
+ 2686 9583
+ 2684 9584
+ 2684 9585
+ 2684 9586
+ 2683 9587
+ 2683 9588
+ 2683 9589
+ 2681 9590
+ 2681 9591
+ 2681 9592
+ 2693 9593
+ 2787 2827
+ 2786 9595
+ 2785 9596
+ 2784 9597
+ 2784 9598
+ 2784 9599
+ 2783 9600
+ 2783 9601
+ 2783 9602
+ 2782 9603
+ 2782 9604
+ 2782 9605
+ 2781 9606
+ 2781 9607
+ 2781 9608
+ 2804 9609
= 9610 1
+ 2693 9592
+ 2681 9612
+ 2804 9608
+ 2781 9614
= 9615 2872
= 9614 1
+ 2693 9591
+ 2681 9618
+ 2804 9607
+ 2781 9620
= 9621 2872
= 9620 1
+ 2693 9590
+ 2681 9624
+ 2804 9606
+ 2781 9626
= 9627 2872
= 9626 1
+ 2693 9589
+ 2683 9630
+ 2804 9605
+ 2782 9632
= 9633 3019
= 9632 1
+ 2693 9588
+ 2683 9636
+ 2804 9604
+ 2782 9638
= 9639 3019
= 9638 1
+ 2693 9587
+ 2683 9642
+ 2804 9603
+ 2782 9644
= 9645 3019
= 9644 1
+ 2693 9586
+ 2684 9648
+ 2804 9602
+ 2783 9650
= 9651 3262
= 9650 1
+ 2693 9585
+ 2684 9654
+ 2804 9601
+ 2783 9656
= 9657 3262
= 9656 1
+ 2693 9584
+ 2684 9660
+ 2804 9600
+ 2783 9662
= 9663 3262
= 9662 1
+ 2693 9583
+ 2686 9666
+ 2804 9599
+ 2784 9668
= 9669 3530
= 9668 1
+ 2693 9582
+ 2686 9672
+ 2804 9598
+ 2784 9674
= 9675 3530
= 9674 1
+ 2693 9581
+ 2686 9678
+ 2804 9597
+ 2784 9680
= 9681 3530
= 9680 1
+ 2693 9580
+ 2689 9684
+ 2804 9596
+ 2785 9686
= 9687 3928
= 9686 1
+ 2693 9579
+ 2691 9690
+ 2804 9595
+ 2786 9692
= 9693 4132
+ 2804 4345
+ 2787 4531
= 9695 9696
spec 5661 2692 5662
spec 9697 2696 9698
refl 9691
law 9700
subst 9694 9690 2698 9699 9701
+ 2804 4132
+ 2786 4531
= 9703 9704
spec 5661 2691 5662
spec 9705 9579 9706
subst 9689 9691 2699 9702 9707
refl 9685
law 9709
subst 9688 9684 2699 9708 9710
+ 2804 3928
+ 2785 4531
= 9712 9713
spec 5661 2689 5662
spec 9714 9580 9715
subst 9683 9685 9392 9711 9716
refl 9679
law 9718
subst 9682 9678 9392 9717 9719
+ 2804 3530
+ 2784 4531
= 9721 9722
spec 5661 2686 5662
spec 9723 9581 9724
subst 9677 9679 9393 9720 9725
refl 9673
law 9727
subst 9676 9672 9393 9726 9728
spec 9723 9582 9724
subst 9671 9673 9394 9729 9730
refl 9667
law 9732
subst 9670 9666 9394 9731 9733
spec 9723 9583 9724
subst 9665 9667 9395 9734 9735
refl 9661
law 9737
subst 9664 9660 9395 9736 9738
+ 2804 3262
+ 2783 4531
= 9740 9741
spec 5661 2684 5662
spec 9742 9584 9743
subst 9659 9661 9396 9739 9744
refl 9655
law 9746
subst 9658 9654 9396 9745 9747
spec 9742 9585 9743
subst 9653 9655 9397 9748 9749
refl 9649
law 9751
subst 9652 9648 9397 9750 9752
spec 9742 9586 9743
subst 9647 9649 9398 9753 9754
refl 9643
law 9756
subst 9646 9642 9398 9755 9757
+ 2804 3019
+ 2782 4531
= 9759 9760
spec 5661 2683 5662
spec 9761 9587 9762
subst 9641 9643 9399 9758 9763
refl 9637
law 9765
subst 9640 9636 9399 9764 9766
spec 9761 9588 9762
subst 9635 9637 9400 9767 9768
refl 9631
law 9770
subst 9634 9630 9400 9769 9771
spec 9761 9589 9762
subst 9629 9631 9401 9772 9773
refl 9625
law 9775
subst 9628 9624 9401 9774 9776
+ 2804 2872
+ 2781 4531
= 9778 9779
spec 5661 2681 5662
spec 9780 9590 9781
subst 9623 9625 9402 9777 9782
refl 9619
law 9784
subst 9622 9618 9402 9783 9785
spec 9780 9591 9781
subst 9617 9619 9403 9786 9787
refl 9613
law 9789
subst 9616 9612 9403 9788 9790
spec 9780 9592 9781
subst 9611 9613 9404 9791 9792
+ 2695 2764
+ 2693 9794
+ 2805 2803
+ 2804 9796
= 9797 4531
= 9796 1
+ 2695 2763
+ 2681 9800
+ 2805 2802
+ 2781 9802
= 9803 2872
= 9802 1
+ 2695 2762
+ 2681 9806
+ 2805 2801
+ 2781 9808
= 9809 2872
= 9808 1
+ 2695 2761
+ 2681 9812
+ 2805 2800
+ 2781 9814
= 9815 2872
= 9814 1
+ 2695 2760
+ 2683 9818
+ 2805 2799
+ 2782 9820
= 9821 3019
= 9820 1
+ 2695 2759
+ 2683 9824
+ 2805 2798
+ 2782 9826
= 9827 3019
= 9826 1
+ 2695 2758
+ 2683 9830
+ 2805 2797
+ 2782 9832
= 9833 3019
= 9832 1
+ 2695 2757
+ 2684 9836
+ 2805 2796
+ 2783 9838
= 9839 3262
= 9838 1
+ 2695 2756
+ 2684 9842
+ 2805 2795
+ 2783 9844
= 9845 3262
= 9844 1
+ 2695 2755
+ 2684 9848
+ 2805 2794
+ 2783 9850
= 9851 3262
= 9850 1
+ 2695 2754
+ 2686 9854
+ 2805 2793
+ 2784 9856
= 9857 3530
= 9856 1
+ 2695 2753
+ 2686 9860
+ 2805 2792
+ 2784 9862
= 9863 3530
= 9862 1
+ 2695 2752
+ 2686 9866
+ 2805 2791
+ 2784 9868
= 9869 3530
= 9868 1
+ 2695 2751
+ 2689 9872
+ 2805 2790
+ 2785 9874
= 9875 3928
= 9874 1
+ 2695 2750
+ 2691 9878
+ 2805 2789
+ 2786 9880
= 9881 4132
= 9880 1
+ 2695 2694
+ 2692 9884
+ 2805 2788
+ 2787 9886
= 9887 4345
spec 5369 2694 5370
refl 9885
law 9890
subst 9888 9884 2696 9889 9891
+ 2805 4345
+ 2787 5276
= 9893 9894
spec 5383 2692 5384
spec 9895 2694 9896
subst 9883 9885 9579 9892 9897
refl 9879
law 9899
subst 9882 9878 9579 9898 9900
+ 2805 4132
+ 2786 5276
= 9902 9903
spec 5383 2691 5384
spec 9904 2750 9905
subst 9877 9879 9580 9901 9906
refl 9873
law 9908
subst 9876 9872 9580 9907 9909
+ 2805 3928
+ 2785 5276
= 9911 9912
spec 5383 2689 5384
spec 9913 2751 9914
subst 9871 9873 9581 9910 9915
refl 9867
law 9917
subst 9870 9866 9581 9916 9918
+ 2805 3530
+ 2784 5276
= 9920 9921
spec 5383 2686 5384
spec 9922 2752 9923
subst 9865 9867 9582 9919 9924
refl 9861
law 9926
subst 9864 9860 9582 9925 9927
spec 9922 2753 9923
subst 9859 9861 9583 9928 9929
refl 9855
law 9931
subst 9858 9854 9583 9930 9932
spec 9922 2754 9923
subst 9853 9855 9584 9933 9934
refl 9849
law 9936
subst 9852 9848 9584 9935 9937
+ 2805 3262
+ 2783 5276
= 9939 9940
spec 5383 2684 5384
spec 9941 2755 9942
subst 9847 9849 9585 9938 9943
refl 9843
law 9945
subst 9846 9842 9585 9944 9946
spec 9941 2756 9942
subst 9841 9843 9586 9947 9948
refl 9837
law 9950
subst 9840 9836 9586 9949 9951
spec 9941 2757 9942
subst 9835 9837 9587 9952 9953
refl 9831
law 9955
subst 9834 9830 9587 9954 9956
+ 2805 3019
+ 2782 5276
= 9958 9959
spec 5383 2683 5384
spec 9960 2758 9961
subst 9829 9831 9588 9957 9962
refl 9825
law 9964
subst 9828 9824 9588 9963 9965
spec 9960 2759 9961
subst 9823 9825 9589 9966 9967
refl 9819
law 9969
subst 9822 9818 9589 9968 9970
spec 9960 2760 9961
subst 9817 9819 9590 9971 9972
refl 9813
law 9974
subst 9816 9812 9590 9973 9975
+ 2805 2872
+ 2781 5276
= 9977 9978
spec 5383 2681 5384
spec 9979 2761 9980
subst 9811 9813 9591 9976 9981
refl 9807
law 9983
subst 9810 9806 9591 9982 9984
spec 9979 2762 9980
subst 9805 9807 9592 9985 9986
refl 9801
law 9988
subst 9804 9800 9592 9987 9989
spec 9979 2763 9980
subst 9799 9801 9593 9990 9991
refl 9795
law 9993
subst 9798 9794 9593 9992 9994
+ 2806 1
+ 2804 5276
= 9996 9997
+ 5656 5
+ 9999 1
= 10000 5657
all 10001
spec 23 2693 1313
spec 10002 2695 10003
spec 9998 2764 10004
subst 9578 9795 9594 9995 10005
subst 9578 9594 9404 9793 10006
refl 9574
law 10008
subst 9577 9573 9404 10007 10009
+ 2807 1
+ 2695 9996
= 10011 10012
spec 5435 2765 5436
spec 10013 2764 10014
subst 9391 9574 9405 10010 10015
subst 9391 9405 9233 9572 10016
refl 9387
law 10018
subst 9390 9386 9233 10017 10019
+ 2808 1
+ 2693 10011
= 10021 10022
spec 5699 2766 5700
spec 10023 2764 10024
subst 9221 9387 9234 10020 10025
subst 9221 9234 9079 9385 10026
refl 9217
law 10028
subst 9220 9216 9079 10027 10029
+ 2809 1
+ 2690 10021
= 10031 10032
spec 5450 2767 5451
spec 10033 2764 10034
subst 9067 9217 9080 10030 10035
subst 9067 9080 8925 9215 10036
refl 9063
law 10038
subst 9066 9062 8925 10037 10039
+ 2810 1
+ 2690 10031
= 10041 10042
spec 5450 2768 5451
spec 10043 2764 10044
subst 8913 9063 8926 10040 10045
subst 8913 8926 8755 9061 10046
refl 8909
law 10048
subst 8912 8908 8755 10047 10049
+ 2811 1
+ 2690 10041
= 10051 10052
spec 5450 2769 5451
spec 10053 2764 10054
subst 8743 8909 8756 10050 10055
subst 8743 8756 8637 8907 10056
refl 8739
law 10058
subst 8742 8738 8637 10057 10059
+ 2812 1
+ 2688 10051
= 10061 10062
spec 5831 2770 5832
spec 10063 2764 10064
subst 8628 8739 8638 10060 10065
subst 8628 8638 8522 8737 10066
refl 8624
law 10068
subst 8627 8623 8522 10067 10069
+ 2813 1
+ 2688 10061
= 10071 10072
spec 5831 2771 5832
spec 10073 2764 10074
subst 8513 8624 8523 10070 10075
subst 8513 8523 8395 8622 10076
refl 8509
law 10078
subst 8512 8508 8395 10077 10079
+ 2814 1
+ 2688 10071
= 10081 10082
spec 5831 2772 5832
spec 10083 2764 10084
subst 8386 8509 8396 10080 10085
subst 8386 8396 8352 8507 10086
refl 8382
law 10088
subst 8385 8381 8352 10087 10089
+ 2815 1
+ 2687 10081
= 10091 10092
spec 5485 2773 5486
spec 10093 2764 10094
subst 8349 8382 8353 10090 10095
subst 8349 8353 8315 8380 10096
refl 8345
law 10098
subst 8348 8344 8315 10097 10099
+ 2816 1
+ 2687 10091
= 10101 10102
spec 5485 2774 5486
spec 10103 2764 10104
subst 8312 8345 8316 10100 10105
subst 8312 8316 8274 8343 10106
refl 8308
law 10108
subst 8311 8307 8274 10107 10109
+ 2817 1
+ 2687 10101
= 10111 10112
spec 5485 2775 5486
spec 10113 2764 10114
subst 8271 8308 8275 10110 10115
subst 8271 8275 2723 8306 10116
refl 8267
law 10118
subst 8270 8266 2723 10117 10119
+ 2818 1
+ 2685 10111
= 10121 10122
+ 2688 5
+ 10124 1
+ 2688 8
= 10125 10126
all 10127
spec 23 2680 1313
spec 10128 2776 10129
spec 10123 2764 10130
subst 8265 8267 2724 10120 10131
refl 8261
law 10133
subst 8264 8260 2724 10132 10134
+ 2819 1
+ 2685 10121
= 10136 10137
spec 10128 2777 10129
spec 10138 2764 10139
subst 8259 8261 2725 10135 10140
refl 8255
law 10142
subst 8258 8254 2725 10141 10143
+ 2820 1
+ 2685 10136
= 10145 10146
spec 10128 2778 10129
spec 10147 2764 10148
subst 8253 8255 2726 10144 10149
+ 2779 1106
+ 2820 2677
= 10152 10145
= 2677 1
+ 2691 2694
+ 2686 10155
+ 2686 10156
+ 2686 10157
+ 2683 10158
+ 2683 10159
+ 2683 10160
+ 2689 2692
+ 2684 10162
+ 2684 10163
+ 2684 10164
+ 2681 10165
+ 2681 10166
+ 2681 10167
+ 10161 10168
+ 2786 2788
+ 2784 10170
+ 2784 10171
+ 2784 10172
+ 2782 10173
+ 2782 10174
+ 2782 10175
+ 2785 2787
+ 2783 10177
+ 2783 10178
+ 2783 10179
+ 2781 10180
+ 2781 10181
+ 2781 10182
+ 10176 10183
= 10184 1
+ 2681 2760
+ 2681 10186
+ 2681 10187
+ 2683 10188
+ 2781 2799
+ 2781 10190
+ 2781 10191
+ 2782 10192
= 10193 1
+ 2683 10187
+ 2681 10195
+ 2782 10191
+ 2781 10197
= 10198 2872
= 10197 1
+ 2683 10186
+ 2681 10201
+ 2782 10190
+ 2781 10203
= 10204 2872
+ 2782 2872
+ 2781 3019
= 10206 10207
spec 3026 2681 3027
spec 10208 2760 10209
refl 10202
law 10211
subst 10205 10201 2762 10210 10212
spec 10208 10186 10209
subst 10200 10202 2763 10213 10214
refl 10196
law 10216
subst 10199 10195 2763 10215 10217
spec 10208 10187 10209
subst 10194 10196 2764 10218 10219
+ 10160 10168
+ 2683 10221
+ 10175 10183
+ 2782 10223
= 10224 3019
= 10223 1
+ 2681 2759
+ 2681 10227
+ 2681 10228
+ 2683 10229
+ 2781 2798
+ 2781 10231
+ 2781 10232
+ 2782 10233
= 10234 1
+ 2683 10228
+ 2681 10236
+ 2782 10232
+ 2781 10238
= 10239 2872
= 10238 1
+ 2683 10227
+ 2681 10242
+ 2782 10231
+ 2781 10244
= 10245 2872
spec 10208 2759 10209
refl 10243
law 10248
subst 10246 10242 10186 10247 10249
spec 10208 10227 10209
subst 10241 10243 10187 10250 10251
refl 10237
law 10253
subst 10240 10236 10187 10252 10254
spec 10208 10228 10209
subst 10235 10237 10188 10255 10256
+ 10159 10168
+ 2683 10258
+ 10174 10183
+ 2782 10260
= 10261 3019
= 10260 1
+ 2681 2758
+ 2681 10264
+ 2681 10265
+ 2683 10266
+ 2781 2797
+ 2781 10268
+ 2781 10269
+ 2782 10270
= 10271 1
+ 2683 10265
+ 2681 10273
+ 2782 10269
+ 2781 10275
= 10276 2872
= 10275 1
+ 2683 10264
+ 2681 10279
+ 2782 10268
+ 2781 10281
= 10282 2872
spec 10208 2758 10209
refl 10280
law 10285
subst 10283 10279 10227 10284 10286
spec 10208 10264 10209
subst 10278 10280 10228 10287 10288
refl 10274
law 10290
subst 10277 10273 10228 10289 10291
spec 10208 10265 10209
subst 10272 10274 10229 10292 10293
+ 10158 10168
+ 2683 10295
+ 10173 10183
+ 2782 10297
= 10298 3019
= 10297 1
+ 2684 2754
+ 2684 10301
+ 2684 10302
+ 2681 10303
+ 2681 10304
+ 2681 10305
+ 2686 10306
+ 2783 2793
+ 2783 10308
+ 2783 10309
+ 2781 10310
+ 2781 10311
+ 2781 10312
+ 2784 10313
= 10314 1
+ 2686 10305
+ 2681 10316
+ 2784 10312
+ 2781 10318
= 10319 2872
= 10318 1
+ 2686 10304
+ 2681 10322
+ 2784 10311
+ 2781 10324
= 10325 2872
= 10324 1
+ 2686 10303
+ 2681 10328
+ 2784 10310
+ 2781 10330
= 10331 2872
= 10330 1
+ 2686 10302
+ 2684 10334
+ 2784 10309
+ 2783 10336
= 10337 3262
= 10336 1
+ 2686 10301
+ 2684 10340
+ 2784 10308
+ 2783 10342
= 10343 3262
+ 2784 3262
+ 2783 3530
= 10345 10346
spec 3537 2684 3538
spec 10347 2754 10348
refl 10341
law 10350
subst 10344 10340 2756 10349 10351
spec 10347 10301 10348
subst 10339 10341 2757 10352 10353
refl 10335
law 10355
subst 10338 10334 2757 10354 10356
spec 10347 10302 10348
subst 10333 10335 2758 10357 10358
refl 10329
law 10360
subst 10332 10328 2758 10359 10361
+ 2784 2872
+ 2781 3530
= 10363 10364
spec 3537 2681 3538
spec 10365 10303 10366
subst 10327 10329 10264 10362 10367
refl 10323
law 10369
subst 10326 10322 10264 10368 10370
spec 10365 10304 10366
subst 10321 10323 10265 10371 10372
refl 10317
law 10374
subst 10320 10316 10265 10373 10375
spec 10365 10305 10366
subst 10315 10317 10266 10376 10377
+ 10157 10168
+ 2686 10379
+ 10172 10183
+ 2784 10381
= 10382 3530
= 10381 1
+ 2684 2753
+ 2684 10385
+ 2684 10386
+ 2681 10387
+ 2681 10388
+ 2681 10389
+ 2686 10390
+ 2783 2792
+ 2783 10392
+ 2783 10393
+ 2781 10394
+ 2781 10395
+ 2781 10396
+ 2784 10397
= 10398 1
+ 2686 10389
+ 2681 10400
+ 2784 10396
+ 2781 10402
= 10403 2872
= 10402 1
+ 2686 10388
+ 2681 10406
+ 2784 10395
+ 2781 10408
= 10409 2872
= 10408 1
+ 2686 10387
+ 2681 10412
+ 2784 10394
+ 2781 10414
= 10415 2872
= 10414 1
+ 2686 10386
+ 2684 10418
+ 2784 10393
+ 2783 10420
= 10421 3262
= 10420 1
+ 2686 10385
+ 2684 10424
+ 2784 10392
+ 2783 10426
= 10427 3262
spec 10347 2753 10348
refl 10425
law 10430
subst 10428 10424 10301 10429 10431
spec 10347 10385 10348
subst 10423 10425 10302 10432 10433
refl 10419
law 10435
subst 10422 10418 10302 10434 10436
spec 10347 10386 10348
subst 10417 10419 10303 10437 10438
refl 10413
law 10440
subst 10416 10412 10303 10439 10441
spec 10365 10387 10366
subst 10411 10413 10304 10442 10443
refl 10407
law 10445
subst 10410 10406 10304 10444 10446
spec 10365 10388 10366
subst 10405 10407 10305 10447 10448
refl 10401
law 10450
subst 10404 10400 10305 10449 10451
spec 10365 10389 10366
subst 10399 10401 10306 10452 10453
+ 10156 10168
+ 2686 10455
+ 10171 10183
+ 2784 10457
= 10458 3530
= 10457 1
+ 2684 2752
+ 2684 10461
+ 2684 10462
+ 2681 10463
+ 2681 10464
+ 2681 10465
+ 2686 10466
+ 2783 2791
+ 2783 10468
+ 2783 10469
+ 2781 10470
+ 2781 10471
+ 2781 10472
+ 2784 10473
= 10474 1
+ 2686 10465
+ 2681 10476
+ 2784 10472
+ 2781 10478
= 10479 2872
= 10478 1
+ 2686 10464
+ 2681 10482
+ 2784 10471
+ 2781 10484
= 10485 2872
= 10484 1
+ 2686 10463
+ 2681 10488
+ 2784 10470
+ 2781 10490
= 10491 2872
= 10490 1
+ 2686 10462
+ 2684 10494
+ 2784 10469
+ 2783 10496
= 10497 3262
= 10496 1
+ 2686 10461
+ 2684 10500
+ 2784 10468
+ 2783 10502
= 10503 3262
spec 10347 2752 10348
refl 10501
law 10506
subst 10504 10500 10385 10505 10507
spec 10347 10461 10348
subst 10499 10501 10386 10508 10509
refl 10495
law 10511
subst 10498 10494 10386 10510 10512
spec 10347 10462 10348
subst 10493 10495 10387 10513 10514
refl 10489
law 10516
subst 10492 10488 10387 10515 10517
spec 10365 10463 10366
subst 10487 10489 10388 10518 10519
refl 10483
law 10521
subst 10486 10482 10388 10520 10522
spec 10365 10464 10366
subst 10481 10483 10389 10523 10524
refl 10477
law 10526
subst 10480 10476 10389 10525 10527
spec 10365 10465 10366
subst 10475 10477 10390 10528 10529
+ 10155 10168
+ 2686 10531
+ 10170 10183
+ 2784 10533
= 10534 3530
= 10533 1
+ 2689 2750
+ 2684 10537
+ 2684 10538
+ 2684 10539
+ 2681 10540
+ 2681 10541
+ 2681 10542
+ 2691 10543
+ 2785 2789
+ 2783 10545
+ 2783 10546
+ 2783 10547
+ 2781 10548
+ 2781 10549
+ 2781 10550
+ 2786 10551
= 10552 1
+ 2691 10542
+ 2681 10554
+ 2786 10550
+ 2781 10556
= 10557 2872
= 10556 1
+ 2691 10541
+ 2681 10560
+ 2786 10549
+ 2781 10562
= 10563 2872
= 10562 1
+ 2691 10540
+ 2681 10566
+ 2786 10548
+ 2781 10568
= 10569 2872
= 10568 1
+ 2691 10539
+ 2684 10572
+ 2786 10547
+ 2783 10574
= 10575 3262
= 10574 1
+ 2691 10538
+ 2684 10578
+ 2786 10546
+ 2783 10580
= 10581 3262
= 10580 1
+ 2691 10537
+ 2684 10584
+ 2786 10545
+ 2783 10586
= 10587 3262
+ 2786 3928
= 10589 8135
spec 4141 2689 4142
spec 10590 2750 10591
refl 10585
law 10593
subst 10588 10584 2752 10592 10594
spec 7083 10537 7084
subst 10583 10585 10461 10595 10596
refl 10579
law 10598
subst 10582 10578 10461 10597 10599
spec 7083 10538 7084
subst 10577 10579 10462 10600 10601
refl 10573
law 10603
subst 10576 10572 10462 10602 10604
spec 7083 10539 7084
subst 10571 10573 10463 10605 10606
refl 10567
law 10608
subst 10570 10566 10463 10607 10609
spec 7121 10540 7122
subst 10565 10567 10464 10610 10611
refl 10561
law 10613
subst 10564 10560 10464 10612 10614
spec 7121 10541 7122
subst 10559 10561 10465 10615 10616
refl 10555
law 10618
subst 10558 10554 10465 10617 10619
spec 7121 10542 7122
subst 10553 10555 10466 10620 10621
+ 2694 10168
+ 2691 10623
+ 2788 10183
+ 2786 10625
= 10626 4132
= 10625 1
+ 2694 10167
+ 2681 10629
+ 2788 10182
+ 2781 10631
= 10632 2872
= 10631 1
+ 2694 10166
+ 2681 10635
+ 2788 10181
+ 2781 10637
= 10638 2872
= 10637 1
+ 2694 10165
+ 2681 10641
+ 2788 10180
+ 2781 10643
= 10644 2872
= 10643 1
+ 2694 10164
+ 2684 10647
+ 2788 10179
+ 2783 10649
= 10650 3262
= 10649 1
+ 2694 10163
+ 2684 10653
+ 2788 10178
+ 2783 10655
= 10656 3262
= 10655 1
+ 2694 10162
+ 2684 10659
+ 2788 10177
+ 2783 10661
= 10662 3262
= 10661 1
+ 2694 2692
+ 2689 10665
+ 2788 2787
+ 2785 10667
= 10668 3928
spec 7377 2692 7378
refl 10666
law 10671
subst 10669 10665 2750 10670 10672
+ 2788 3928
+ 2785 4533
= 10674 10675
spec 4541 2689 4542
spec 10676 2692 10677
subst 10664 10666 10537 10673 10678
refl 10660
law 10680
subst 10663 10659 10537 10679 10681
spec 7399 10162 7400
subst 10658 10660 10538 10682 10683
refl 10654
law 10685
subst 10657 10653 10538 10684 10686
spec 7399 10163 7400
subst 10652 10654 10539 10687 10688
refl 10648
law 10690
subst 10651 10647 10539 10689 10691
spec 7399 10164 7400
subst 10646 10648 10540 10692 10693
refl 10642
law 10695
subst 10645 10641 10540 10694 10696
spec 7437 10165 7438
subst 10640 10642 10541 10697 10698
refl 10636
law 10700
subst 10639 10635 10541 10699 10701
spec 7437 10166 7438
subst 10634 10636 10542 10702 10703
refl 10630
law 10705
subst 10633 10629 10542 10704 10706
spec 7437 10167 7438
subst 10628 10630 10543 10707 10708
refl 10624
law 10710
subst 10627 10623 10543 10709 10711
+ 10170 1
+ 2786 4533
= 10713 10714
spec 4663 2694 4664
spec 10715 10168 10716
subst 10536 10624 10544 10712 10717
subst 10536 10544 10466 10622 10718
refl 10532
law 10720
subst 10535 10531 10466 10719 10721
+ 10171 1
+ 2784 10713
= 10723 10724
spec 4693 10155 4694
spec 10725 10168 10726
subst 10460 10532 10467 10722 10727
subst 10460 10467 10390 10530 10728
refl 10456
law 10730
subst 10459 10455 10390 10729 10731
+ 10172 1
+ 2784 10723
= 10733 10734
spec 4693 10156 4694
spec 10735 10168 10736
subst 10384 10456 10391 10732 10737
subst 10384 10391 10306 10454 10738
refl 10380
law 10740
subst 10383 10379 10306 10739 10741
+ 10173 1
+ 2784 10733
= 10743 10744
spec 4693 10157 4694
spec 10745 10168 10746
subst 10300 10380 10307 10742 10747
subst 10300 10307 10266 10378 10748
refl 10296
law 10750
subst 10299 10295 10266 10749 10751
+ 10174 1
+ 2782 10743
= 10753 10754
spec 4763 10158 4764
spec 10755 10168 10756
subst 10263 10296 10267 10752 10757
subst 10263 10267 10229 10294 10758
refl 10259
law 10760
subst 10262 10258 10229 10759 10761
+ 10175 1
+ 2782 10753
= 10763 10764
spec 4763 10159 4764
spec 10765 10168 10766
subst 10226 10259 10230 10762 10767
subst 10226 10230 10188 10257 10768
refl 10222
law 10770
subst 10225 10221 10188 10769 10771
+ 10176 1
+ 2782 10763
= 10773 10774
spec 4763 10160 4764
spec 10775 10168 10776
subst 10185 10222 10189 10772 10777
subst 10185 10189 2764 10220 10778
+ 10161 1105
+ 10176 2676
= 10781 10773
= 2676 1
+ 2684 2684
+ 2684 10784
+ 2681 10785
+ 2681 10786
+ 2681 10787
+ 10162 10788
+ 2783 2783
+ 2783 10790
+ 2781 10791
+ 2781 10792
+ 2781 10793
+ 10177 10794
= 10795 1
+ 2684 2692
+ 2684 10797
+ 2684 10798
+ 2681 10799
+ 2681 10800
+ 2681 10801
+ 2689 10802
+ 2783 2787
+ 2783 10804
+ 2783 10805
+ 2781 10806
+ 2781 10807
+ 2781 10808
+ 2785 10809
= 10810 1
+ 2689 10801
+ 2681 10812
+ 2785 10808
+ 2781 10814
= 10815 2872
= 10814 1
+ 2689 10800
+ 2681 10818
+ 2785 10807
+ 2781 10820
= 10821 2872
= 10820 1
+ 2689 10799
+ 2681 10824
+ 2785 10806
+ 2781 10826
= 10827 2872
= 10826 1
+ 2689 10798
+ 2684 10830
+ 2785 10805
+ 2783 10832
= 10833 3262
= 10832 1
+ 2689 10797
+ 2684 10836
+ 2785 10804
+ 2783 10838
= 10839 3262
spec 6913 2692 6914
refl 10837
law 10842
subst 10840 10836 10163 10841 10843
spec 6913 10797 6914
subst 10835 10837 10164 10844 10845
refl 10831
law 10847
subst 10834 10830 10164 10846 10848
spec 6913 10798 6914
subst 10829 10831 10165 10849 10850
refl 10825
law 10852
subst 10828 10824 10165 10851 10853
spec 6951 10799 6952
subst 10823 10825 10166 10854 10855
refl 10819
law 10857
subst 10822 10818 10166 10856 10858
spec 6951 10800 6952
subst 10817 10819 10167 10859 10860
refl 10813
law 10862
subst 10816 10812 10167 10861 10863
spec 6951 10801 6952
subst 10811 10813 10168 10864 10865
+ 2692 10788
+ 2689 10867
+ 2787 10794
+ 2785 10869
= 10870 3928
= 10869 1
+ 2692 10787
+ 2681 10873
+ 2787 10793
+ 2781 10875
= 10876 2872
= 10875 1
+ 2692 10786
+ 2681 10879
+ 2787 10792
+ 2781 10881
= 10882 2872
= 10881 1
+ 2692 10785
+ 2681 10885
+ 2787 10791
+ 2781 10887
= 10888 2872
= 10887 1
+ 2692 10784
+ 2684 10891
+ 2787 10790
+ 2783 10893
= 10894 3262
= 10893 1
+ 2692 2684
+ 2684 10897
+ 2787 2783
+ 2783 10899
= 10900 3262
+ 1 2787
= 4345 10902
spec 15 2692 1313
spec 10903 2684 10904
refl 10898
law 10906
subst 10901 10897 10797 10905 10907
spec 7253 2684 7254
subst 10896 10898 10798 10908 10909
refl 10892
law 10911
subst 10895 10891 10798 10910 10912
spec 7253 10784 7254
subst 10890 10892 10799 10913 10914
refl 10886
law 10916
subst 10889 10885 10799 10915 10917
spec 7291 10785 7292
subst 10884 10886 10800 10918 10919
refl 10880
law 10921
subst 10883 10879 10800 10920 10922
spec 7291 10786 7292
subst 10878 10880 10801 10923 10924
refl 10874
law 10926
subst 10877 10873 10801 10925 10927
spec 7291 10787 7292
subst 10872 10874 10802 10928 10929
refl 10868
law 10931
subst 10871 10867 10802 10930 10932
+ 10177 1
+ 2785 4345
= 10934 10935
spec 4678 2692 4679
spec 10936 10788 10937
subst 10796 10868 10803 10933 10938
subst 10796 10803 10168 10866 10939
+ 10162 1104
+ 10177 2675
= 10942 10934
= 2675 1
+ 2681 2681
+ 2681 10945
+ 10946 10785
+ 2781 2781
+ 2781 10948
+ 10949 10791
= 10950 1
+ 10945 10785
+ 2681 10952
+ 10948 10791
+ 2781 10954
= 10955 2872
+ 10948 1
+ 2781 2872
= 10957 10958
spec 4798 2681 4799
spec 10959 10785 10960
refl 10953
law 10962
subst 10956 10952 10787 10961 10963
+ 10949 1
+ 2781 10957
= 10965 10966
spec 4798 10945 4799
spec 10967 10785 10968
subst 10951 10953 10788 10964 10969
+ 10946 1103
+ 10949 2674
= 10972 10965
= 2674 1
* 5852 5
* 5855 17
= 10976 1
* 5851 5
+ 310 10978
* 5854 17
+ 1133 10980
= 10981 1
+ 2684 10978
+ 2783 10980
= 10984 3262
= 10980 1
+ 310 310
+ 1133 1133
= 10988 1
+ 2684 310
+ 2783 1133
= 10991 3262
refl 10990
law 10993
subst 10992 310 2684 7634 10994
+ 1 1133
= 10988 10996
refl 10987
law 10998
subst 10997 310 2684 7634 10999
subst 10989 10990 10784 10995 11000
spec 5887 5 5894
subst 10986 10987 10784 11001 11002
refl 10983
law 11004
subst 10985 10978 10784 11003 11005
+ 1 10980
= 10981 11007
refl 10979
law 11009
subst 11008 310 2684 7634 11010
subst 10982 10983 10785 11006 11011
spec 5908 5 5909
subst 10977 10979 10785 11012 11013
= 2674 6046
refl 1103
law 11016
subst 11015 1102 5852 5981 11017
subst 10974 10975 10785 11014 11018
refl 10971
law 11020
subst 10973 1103 10785 11019 11021
+ 1 2674
= 2675 11023
= 2671 1
* 5993 5
= 11026 1
* 5992 5
+ 677 11028
= 11029 1
+ 2681 5885
+ 2781 11028
= 11032 2872
= 11028 1
+ 677 677
= 11035 1
+ 2681 287
+ 2781 677
= 11038 2872
refl 11037
law 11040
subst 11039 287 2681 7927 11041
+ 1 677
= 11035 11043
refl 5886
law 11045
subst 11044 287 2681 7927 11046
subst 11036 11037 10945 11042 11047
spec 6021 1 6028
subst 11034 5886 10945 11048 11049
refl 11031
law 11051
subst 11033 5885 10945 11050 11052
+ 1 11028
= 11029 11054
refl 5907
law 11056
subst 11055 287 2681 7927 11057
subst 11030 11031 10946 11053 11058
spec 6042 1 6043
subst 11027 5907 10946 11059 11060
= 2671 64
refl 1099
law 11063
subst 11062 1098 5855 6109 11064
subst 11025 5906 10946 11061 11065
refl 1104
law 11067
subst 11024 1099 10946 11066 11068
subst 10944 10971 10947 11022 11069
subst 10944 10947 10788 10970 11070
refl 10941
law 11072
subst 10943 1104 10788 11071 11073
+ 1 2675
= 2676 11075
= 2668 1
+ 2689 1094
+ 2785 2667
= 11079 3928
refl 11078
law 11081
subst 11080 1094 2692 8159 11082
+ 1 2667
= 2668 11084
refl 1095
law 11086
subst 11085 1093 2689 8207 11087
subst 11077 11078 10162 11083 11088
refl 1105
law 11090
subst 11076 1095 10162 11089 11091
subst 10783 10941 10789 11074 11092
subst 10783 10789 10168 10940 11093
refl 10780
law 11095
subst 10782 1105 10168 11094 11096
+ 1 2676
= 2677 11098
= 2666 1
+ 2683 6777
+ 2683 11101
+ 2683 11102
+ 10155 11103
+ 2782 6789
+ 2782 11105
+ 2782 11106
+ 10170 11107
= 11108 1
+ 2683 7143
+ 2683 11110
+ 2683 11111
+ 2691 11112
+ 2782 7156
+ 2782 11114
+ 2782 11115
+ 2786 11116
= 11117 1
+ 2691 11111
+ 2683 11119
+ 2786 11115
+ 2782 11121
= 11122 3019
= 11121 1
+ 2691 11110
+ 2683 11125
+ 2786 11114
+ 2782 11127
= 11128 3019
= 11127 1
+ 2691 7143
+ 2683 11131
+ 2786 7156
+ 2782 11133
= 11134 3019
= 11133 1
+ 2691 7142
+ 2686 11137
+ 2786 7155
+ 2784 11139
= 11140 3530
= 11139 1
+ 2691 7141
+ 2686 11143
+ 2786 7154
+ 2784 11145
= 11146 3530
spec 7065 2694 7066
refl 11144
law 11149
subst 11147 11143 10156 11148 11150
spec 7065 7141 7066
subst 11142 11144 10157 11151 11152
refl 11138
law 11154
subst 11141 11137 10157 11153 11155
spec 7065 7142 7066
subst 11136 11138 10158 11156 11157
refl 11132
law 11159
subst 11135 11131 10158 11158 11160
spec 7102 7143 7103
subst 11130 11132 10159 11161 11162
refl 11126
law 11164
subst 11129 11125 10159 11163 11165
spec 7102 11110 7103
subst 11124 11126 10160 11166 11167
refl 11120
law 11169
subst 11123 11119 10160 11168 11170
spec 7102 11111 7103
subst 11118 11120 10161 11171 11172
+ 2694 11103
+ 2691 11174
+ 2788 11107
+ 2786 11176
= 11177 4132
= 11176 1
+ 2694 11102
+ 2683 11180
+ 2788 11106
+ 2782 11182
= 11183 3019
= 11182 1
+ 2694 11101
+ 2683 11186
+ 2788 11105
+ 2782 11188
= 11189 3019
= 11188 1
+ 2683 7359
+ 2782 7361
= 11193 3019
refl 11192
law 11195
subst 11194 7359 7143 7393 11196
spec 7418 6777 7419
subst 11191 11192 11110 11197 11198
refl 11187
law 11200
subst 11190 11186 11110 11199 11201
spec 7418 11101 7419
subst 11185 11187 11111 11202 11203
refl 11181
law 11205
subst 11184 11180 11111 11204 11206
spec 7418 11102 7419
subst 11179 11181 11112 11207 11208
refl 11175
law 11210
subst 11178 11174 11112 11209 11211
spec 10715 11103 10716
subst 11109 11175 11113 11212 11213
subst 11109 11113 10161 11173 11214
+ 10155 986
+ 10170 2665
= 11217 10713
= 2665 1
+ 7474 6777
+ 7480 6789
= 11221 1
+ 7473 6777
+ 2683 11223
+ 7479 6789
+ 2782 11225
= 11226 3019
spec 7511 6777 7512
refl 11224
law 11229
subst 11227 11223 11102 11228 11230
spec 7519 6777 7520
subst 11222 11224 11103 11231 11232
+ 7474 985
+ 7480 2664
= 11235 7517
= 2664 1
= 2664 6046
refl 985
law 11239
subst 11238 970 6462 6593 11240
subst 11237 7581 6777 7628 11241
refl 11234
law 11243
subst 11236 985 6777 11242 11244
+ 1 2664
= 2665 11246
= 2661 1
= 2661 64
refl 984
law 11250
subst 11249 965 6465 6720 11251
subst 11248 6518 7474 7921 11252
refl 986
law 11254
subst 11247 984 7474 11253 11255
subst 11219 11234 11220 11245 11256
subst 11219 11220 11103 11233 11257
refl 11216
law 11259
subst 11218 986 11103 11258 11260
+ 1 2665
= 2666 11262
= 2658 1
+ 2691 982
+ 2786 1021
= 11266 4132
refl 11265
law 11268
subst 11267 982 2694 8153 11269
= 2658 8157
refl 983
law 11272
subst 11271 981 2691 8201 11273
subst 11264 11265 10155 11270 11274
refl 987
law 11276
subst 11263 983 10155 11275 11277
subst 11100 11216 11104 11261 11278
subst 11100 11104 10161 11215 11279
refl 1106
law 11281
subst 11099 987 10161 11280 11282
subst 10154 10780 10169 11097 11283
subst 10154 10169 2764 10779 11284
refl 10151
law 11286
subst 10153 1106 2764 11285 11287
+ 1 2677
= 2678 11289
= 2656 1
+ 2685 6160
+ 2685 11292
+ 2685 11293
+ 2682 11294
+ 2682 11295
+ 2682 11296
+ 2680 11297
+ 2680 11298
+ 2680 11299
+ 2767 11300
+ 2688 6166
+ 2688 11302
+ 2688 11303
+ 2687 11304
+ 2687 11305
+ 2687 11306
+ 2685 11307
+ 2685 11308
+ 2685 11309
+ 2808 11310
= 11311 1
+ 2687 2766
+ 2687 11313
+ 2687 11314
+ 2685 11315
+ 2685 11316
+ 2685 11317
+ 2682 11318
+ 2682 11319
+ 2682 11320
+ 2680 11321
+ 2680 11322
+ 2680 11323
+ 2688 11324
+ 2690 2807
+ 2690 11326
+ 2690 11327
+ 2688 11328
+ 2688 11329
+ 2688 11330
+ 2687 11331
+ 2687 11332
+ 2687 11333
+ 2685 11334
+ 2685 11335
+ 2685 11336
+ 2693 11337
= 11338 1
+ 2688 11323
+ 2680 11340
+ 2693 11336
+ 2685 11342
= 11343 2863
= 11342 1
+ 2688 11322
+ 2680 11346
+ 2693 11335
+ 2685 11348
= 11349 2863
= 11348 1
+ 2688 11321
+ 2680 11352
+ 2693 11334
+ 2685 11354
= 11355 2863
= 11354 1
+ 2688 11320
+ 2682 11358
+ 2693 11333
+ 2687 11360
= 11361 3010
= 11360 1
+ 2688 11319
+ 2682 11364
+ 2693 11332
+ 2687 11366
= 11367 3010
= 11366 1
+ 2688 11318
+ 2682 11370
+ 2693 11331
+ 2687 11372
= 11373 3010
= 11372 1
+ 2688 11317
+ 2685 11376
+ 2693 11330
+ 2688 11378
= 11379 3521
= 11378 1
+ 2688 11316
+ 2685 11382
+ 2693 11329
+ 2688 11384
= 11385 3521
= 11384 1
+ 2688 11315
+ 2685 11388
+ 2693 11328
+ 2688 11390
= 11391 3521
= 11390 1
+ 2688 11314
+ 2687 11394
+ 2693 11327
+ 2690 11396
= 11397 3912
= 11396 1
+ 2688 11313
+ 2687 11400
+ 2693 11326
+ 2690 11402
= 11403 3912
+ 2693 3912
+ 2690 3926
= 11405 11406
spec 5578 2687 5579
spec 11407 2766 11408
refl 11401
law 11410
subst 11404 11400 2768 11409 11411
spec 11407 11313 11408
subst 11399 11401 2769 11412 11413
refl 11395
law 11415
subst 11398 11394 2769 11414 11416
spec 11407 11314 11408
subst 11393 11395 2770 11417 11418
refl 11389
law 11420
subst 11392 11388 2770 11419 11421
spec 5574 11315 5580
subst 11387 11389 2771 11422 11423
refl 11383
law 11425
subst 11386 11382 2771 11424 11426
spec 5574 11316 5580
subst 11381 11383 2772 11427 11428
refl 11377
law 11430
subst 11380 11376 2772 11429 11431
spec 5574 11317 5580
subst 11375 11377 2773 11432 11433
refl 11371
law 11435
subst 11374 11370 2773 11434 11436
+ 2693 3010
+ 2687 3926
= 11438 11439
spec 5578 2682 5579
spec 11440 11318 11441
subst 11369 11371 2774 11437 11442
refl 11365
law 11444
subst 11368 11364 2774 11443 11445
spec 11440 11319 11441
subst 11363 11365 2775 11446 11447
refl 11359
law 11449
subst 11362 11358 2775 11448 11450
spec 11440 11320 11441
subst 11357 11359 2776 11451 11452
refl 11353
law 11454
subst 11356 11352 2776 11453 11455
spec 5597 11321 5598
subst 11351 11353 2777 11456 11457
refl 11347
law 11459
subst 11350 11346 2777 11458 11460
spec 5597 11322 5598
subst 11345 11347 2778 11461 11462
refl 11341
law 11464
subst 11344 11340 2778 11463 11465
spec 5597 11323 5598
subst 11339 11341 2779 11466 11467
+ 2766 11300
+ 2688 11469
+ 2807 11310
+ 2693 11471
= 11472 3926
= 11471 1
+ 2687 2765
+ 2687 11475
+ 2687 11476
+ 2685 11477
+ 2685 11478
+ 2685 11479
+ 2682 11480
+ 2682 11481
+ 2682 11482
+ 2680 11483
+ 2680 11484
+ 2680 11485
+ 2690 11486
+ 2690 2806
+ 2690 11488
+ 2690 11489
+ 2688 11490
+ 2688 11491
+ 2688 11492
+ 2687 11493
+ 2687 11494
+ 2687 11495
+ 2685 11496
+ 2685 11497
+ 2685 11498
+ 2695 11499
= 11500 1
+ 2690 11485
+ 2680 11502
+ 2695 11498
+ 2685 11504
= 11505 2863
= 11504 1
+ 2690 11484
+ 2680 11508
+ 2695 11497
+ 2685 11510
= 11511 2863
= 11510 1
+ 2690 11483
+ 2680 11514
+ 2695 11496
+ 2685 11516
= 11517 2863
= 11516 1
+ 2690 11482
+ 2682 11520
+ 2695 11495
+ 2687 11522
= 11523 3010
= 11522 1
+ 2690 11481
+ 2682 11526
+ 2695 11494
+ 2687 11528
= 11529 3010
= 11528 1
+ 2690 11480
+ 2682 11532
+ 2695 11493
+ 2687 11534
= 11535 3010
= 11534 1
+ 2690 11479
+ 2685 11538
+ 2695 11492
+ 2688 11540
= 11541 3521
= 11540 1
+ 2690 11478
+ 2685 11544
+ 2695 11491
+ 2688 11546
= 11547 3521
= 11546 1
+ 2690 11477
+ 2685 11550
+ 2695 11490
+ 2688 11552
= 11553 3521
= 11552 1
+ 2690 11476
+ 2687 11556
+ 2695 11489
+ 2690 11558
= 11559 3912
= 11558 1
+ 2690 11475
+ 2687 11562
+ 2695 11488
+ 2690 11564
= 11565 3912
spec 6218 2765 6219
refl 11563
law 11568
subst 11566 11562 11313 11567 11569
spec 6218 11475 6219
subst 11561 11563 11314 11570 11571
refl 11557
law 11573
subst 11560 11556 11314 11572 11574
spec 6218 11476 6219
subst 11555 11557 11315 11575 11576
refl 11551
law 11578
subst 11554 11550 11315 11577 11579
spec 5288 11477 5289
subst 11549 11551 11316 11580 11581
refl 11545
law 11583
subst 11548 11544 11316 11582 11584
spec 5288 11478 5289
subst 11543 11545 11317 11585 11586
refl 11539
law 11588
subst 11542 11538 11317 11587 11589
spec 5288 11479 5289
subst 11537 11539 11318 11590 11591
refl 11533
law 11593
subst 11536 11532 11318 11592 11594
spec 6236 11480 6237
subst 11531 11533 11319 11595 11596
refl 11527
law 11598
subst 11530 11526 11319 11597 11599
spec 6236 11481 6237
subst 11525 11527 11320 11600 11601
refl 11521
law 11603
subst 11524 11520 11320 11602 11604
spec 6236 11482 6237
subst 11519 11521 11321 11605 11606
refl 11515
law 11608
subst 11518 11514 11321 11607 11609
spec 5307 11483 5308
subst 11513 11515 11322 11610 11611
refl 11509
law 11613
subst 11512 11508 11322 11612 11614
spec 5307 11484 5308
subst 11507 11509 11323 11615 11616
refl 11503
law 11618
subst 11506 11502 11323 11617 11619
spec 5307 11485 5308
subst 11501 11503 11324 11620 11621
+ 2765 11300
+ 2690 11623
+ 2806 11310
+ 2695 11625
= 11626 4130
= 11625 1
+ 2685 6174
+ 2685 11629
+ 2685 11630
+ 2682 11631
+ 2682 11632
+ 2682 11633
+ 2680 11634
+ 2680 11635
+ 2680 11636
+ 2693 11637
+ 2688 6181
+ 2688 11639
+ 2688 11640
+ 2687 11641
+ 2687 11642
+ 2687 11643
+ 2685 11644
+ 2685 11645
+ 2685 11646
+ 2804 11647
= 11648 1
+ 2693 11636
+ 2680 11650
+ 2804 11646
+ 2685 11652
= 11653 2863
= 11652 1
+ 2693 11635
+ 2680 11656
+ 2804 11645
+ 2685 11658
= 11659 2863
= 11658 1
+ 2693 11634
+ 2680 11662
+ 2804 11644
+ 2685 11664
= 11665 2863
= 11664 1
+ 2693 11633
+ 2682 11668
+ 2804 11643
+ 2687 11670
= 11671 3010
= 11670 1
+ 2693 11632
+ 2682 11674
+ 2804 11642
+ 2687 11676
= 11677 3010
= 11676 1
+ 2693 11631
+ 2682 11680
+ 2804 11641
+ 2687 11682
= 11683 3010
= 11682 1
+ 2693 11630
+ 2685 11686
+ 2804 11640
+ 2688 11688
= 11689 3521
= 11688 1
+ 2693 11629
+ 2685 11692
+ 2804 11639
+ 2688 11694
= 11695 3521
= 11694 1
+ 2693 6174
+ 2685 11698
+ 2804 6181
+ 2688 11700
= 11701 3521
= 11700 1
+ 2693 6173
+ 2687 11704
+ 2804 6180
+ 2690 11706
= 11707 3912
= 11706 1
+ 2693 6172
+ 2687 11710
+ 2804 6179
+ 2690 11712
= 11713 3912
+ 2804 3912
+ 2690 4531
= 11715 11716
spec 5661 2687 5662
spec 11717 2695 11718
refl 11711
law 11720
subst 11714 11710 11475 11719 11721
spec 11717 6172 11718
subst 11709 11711 11476 11722 11723
refl 11705
law 11725
subst 11708 11704 11476 11724 11726
spec 11717 6173 11718
subst 11703 11705 11477 11727 11728
refl 11699
law 11730
subst 11702 11698 11477 11729 11731
spec 5655 6174 5663
subst 11697 11699 11478 11732 11733
refl 11693
law 11735
subst 11696 11692 11478 11734 11736
spec 5655 11629 5663
subst 11691 11693 11479 11737 11738
refl 11687
law 11740
subst 11690 11686 11479 11739 11741
spec 5655 11630 5663
subst 11685 11687 11480 11742 11743
refl 11681
law 11745
subst 11684 11680 11480 11744 11746
+ 2804 3010
+ 2687 4531
= 11748 11749
spec 5661 2682 5662
spec 11750 11631 11751
subst 11679 11681 11481 11747 11752
refl 11675
law 11754
subst 11678 11674 11481 11753 11755
spec 11750 11632 11751
subst 11673 11675 11482 11756 11757
refl 11669
law 11759
subst 11672 11668 11482 11758 11760
spec 11750 11633 11751
subst 11667 11669 11483 11761 11762
refl 11663
law 11764
subst 11666 11662 11483 11763 11765
spec 5676 11634 5677
subst 11661 11663 11484 11766 11767
refl 11657
law 11769
subst 11660 11656 11484 11768 11770
spec 5676 11635 5677
subst 11655 11657 11485 11771 11772
refl 11651
law 11774
subst 11654 11650 11485 11773 11775
spec 5676 11636 5677
subst 11649 11651 11486 11776 11777
+ 2695 11300
+ 2693 11779
+ 2805 11310
+ 2804 11781
= 11782 4531
= 11781 1
+ 2695 11299
+ 2680 11785
+ 2805 11309
+ 2685 11787
= 11788 2863
= 11787 1
+ 2695 11298
+ 2680 11791
+ 2805 11308
+ 2685 11793
= 11794 2863
= 11793 1
+ 2695 11297
+ 2680 11797
+ 2805 11307
+ 2685 11799
= 11800 2863
= 11799 1
+ 2695 11296
+ 2682 11803
+ 2805 11306
+ 2687 11805
= 11806 3010
= 11805 1
+ 2695 11295
+ 2682 11809
+ 2805 11305
+ 2687 11811
= 11812 3010
= 11811 1
+ 2695 11294
+ 2682 11815
+ 2805 11304
+ 2687 11817
= 11818 3010
= 11817 1
+ 2695 11293
+ 2685 11821
+ 2805 11303
+ 2688 11823
= 11824 3521
= 11823 1
+ 2695 11292
+ 2685 11827
+ 2805 11302
+ 2688 11829
= 11830 3521
= 11829 1
+ 2685 6268
+ 2688 6270
= 11834 3521
refl 11833
law 11836
subst 11835 6268 6174 6299 11837
spec 5393 6160 5394
subst 11832 11833 11629 11838 11839
refl 11828
law 11841
subst 11831 11827 11629 11840 11842
spec 5393 11292 5394
subst 11826 11828 11630 11843 11844
refl 11822
law 11846
subst 11825 11821 11630 11845 11847
spec 5393 11293 5394
subst 11820 11822 11631 11848 11849
refl 11816
law 11851
subst 11819 11815 11631 11850 11852
spec 6305 11294 6306
subst 11814 11816 11632 11853 11854
refl 11810
law 11856
subst 11813 11809 11632 11855 11857
spec 6305 11295 6306
subst 11808 11810 11633 11858 11859
refl 11804
law 11861
subst 11807 11803 11633 11860 11862
spec 6305 11296 6306
subst 11802 11804 11634 11863 11864
refl 11798
law 11866
subst 11801 11797 11634 11865 11867
spec 5412 11297 5413
subst 11796 11798 11635 11868 11869
refl 11792
law 11871
subst 11795 11791 11635 11870 11872
spec 5412 11298 5413
subst 11790 11792 11636 11873 11874
refl 11786
law 11876
subst 11789 11785 11636 11875 11877
spec 5412 11299 5413
subst 11784 11786 11637 11878 11879
refl 11780
law 11881
subst 11783 11779 11637 11880 11882
spec 9998 11300 10004
subst 11628 11780 11638 11883 11884
subst 11628 11638 11486 11778 11885
refl 11624
law 11887
subst 11627 11623 11486 11886 11888
spec 10013 11300 10014
subst 11474 11624 11487 11889 11890
subst 11474 11487 11324 11622 11891
refl 11470
law 11893
subst 11473 11469 11324 11892 11894
spec 10023 11300 10024
subst 11312 11470 11325 11895 11896
subst 11312 11325 2779 11468 11897
+ 2767 1091
+ 2808 2655
= 11900 10021
= 2655 1
+ 2680 6330
+ 2680 11903
+ 2680 11904
+ 11294 11905
+ 11304 11294
= 11907 1
+ 2682 11293
+ 2682 11909
+ 2682 11910
+ 2680 11911
+ 2680 11912
+ 2680 11913
+ 2685 11914
+ 2687 11303
+ 2687 11916
+ 2687 11917
+ 2685 11918
+ 2685 11919
+ 2685 11920
+ 2688 11921
= 11922 1
+ 2685 11913
+ 2680 11924
+ 2688 11920
+ 2685 11926
= 11927 2863
= 11926 1
+ 2685 11912
+ 2680 11930
+ 2688 11919
+ 2685 11932
= 11933 2863
= 11932 1
+ 2685 11911
+ 2680 11936
+ 2688 11918
+ 2685 11938
= 11939 2863
= 11938 1
+ 2685 11910
+ 2682 11942
+ 2688 11917
+ 2687 11944
= 11945 3010
= 11944 1
+ 2685 11909
+ 2682 11948
+ 2688 11916
+ 2687 11950
= 11951 3010
+ 2688 3010
+ 2687 3521
= 11953 11954
spec 5740 2682 5741
spec 11955 11293 11956
refl 11949
law 11958
subst 11952 11948 11295 11957 11959
spec 11955 11909 11956
subst 11947 11949 11296 11960 11961
refl 11943
law 11963
subst 11946 11942 11296 11962 11964
spec 11955 11910 11956
subst 11941 11943 11297 11965 11966
refl 11937
law 11968
subst 11940 11936 11297 11967 11969
spec 5736 11911 5742
subst 11935 11937 11298 11970 11971
refl 11931
law 11973
subst 11934 11930 11298 11972 11974
spec 5736 11912 5742
subst 11929 11931 11299 11975 11976
refl 11925
law 11978
subst 11928 11924 11299 11977 11979
spec 5736 11913 5742
subst 11923 11925 11300 11980 11981
+ 11293 11905
+ 2685 11983
+ 11303 11294
+ 2688 11985
= 11986 3521
= 11985 1
+ 2682 11292
+ 2682 11989
+ 2682 11990
+ 2680 11991
+ 2680 11992
+ 2680 11993
+ 2685 11994
+ 2687 11302
+ 2687 11996
+ 2687 11997
+ 2685 11998
+ 2685 11999
+ 2685 12000
+ 2688 12001
= 12002 1
+ 2685 11993
+ 2680 12004
+ 2688 12000
+ 2685 12006
= 12007 2863
= 12006 1
+ 2685 11992
+ 2680 12010
+ 2688 11999
+ 2685 12012
= 12013 2863
= 12012 1
+ 2685 11991
+ 2680 12016
+ 2688 11998
+ 2685 12018
= 12019 2863
= 12018 1
+ 2685 11990
+ 2682 12022
+ 2688 11997
+ 2687 12024
= 12025 3010
= 12024 1
+ 2685 11989
+ 2682 12028
+ 2688 11996
+ 2687 12030
= 12031 3010
spec 11955 11292 11956
refl 12029
law 12034
subst 12032 12028 11909 12033 12035
spec 11955 11989 11956
subst 12027 12029 11910 12036 12037
refl 12023
law 12039
subst 12026 12022 11910 12038 12040
spec 11955 11990 11956
subst 12021 12023 11911 12041 12042
refl 12017
law 12044
subst 12020 12016 11911 12043 12045
spec 5736 11991 5742
subst 12015 12017 11912 12046 12047
refl 12011
law 12049
subst 12014 12010 11912 12048 12050
spec 5736 11992 5742
subst 12009 12011 11913 12051 12052
refl 12005
law 12054
subst 12008 12004 11913 12053 12055
spec 5736 11993 5742
subst 12003 12005 11914 12056 12057
+ 11292 11905
+ 2685 12059
+ 11302 11294
+ 2688 12061
= 12062 3521
= 12061 1
+ 2680 6163
+ 2680 12065
+ 2680 12066
+ 2685 12067
+ 2685 6169
+ 2685 12069
+ 2685 12070
+ 2688 12071
= 12072 1
+ 2685 12066
+ 2680 12074
+ 2688 12070
+ 2685 12076
= 12077 2863
= 12076 1
+ 2685 12065
+ 2680 12080
+ 2688 12069
+ 2685 12082
= 12083 2863
= 12082 1
+ 2685 6163
+ 2680 12086
+ 2688 6169
+ 2685 12088
= 12089 2863
= 12088 1
+ 2685 6162
+ 2682 12092
+ 2688 6168
+ 2687 12094
= 12095 3010
= 12094 1
+ 2685 6161
+ 2682 12098
+ 2688 6167
+ 2687 12100
= 12101 3010
spec 11955 6160 11956
refl 12099
law 12104
subst 12102 12098 11989 12103 12105
spec 11955 6161 11956
subst 12097 12099 11990 12106 12107
refl 12093
law 12109
subst 12096 12092 11990 12108 12110
spec 11955 6162 11956
subst 12091 12093 11991 12111 12112
refl 12087
law 12114
subst 12090 12086 11991 12113 12115
spec 5736 6163 5742
subst 12085 12087 11992 12116 12117
refl 12081
law 12119
subst 12084 12080 11992 12118 12120
spec 5736 12065 5742
subst 12079 12081 11993 12121 12122
refl 12075
law 12124
subst 12078 12074 11993 12123 12125
spec 5736 12066 5742
subst 12073 12075 11994 12126 12127
+ 6160 11905
+ 2685 12129
+ 6166 11294
+ 2688 12131
= 12132 3521
= 12131 1
+ 2680 6336
+ 2680 12135
+ 2680 12136
+ 2687 12137
+ 2685 6340
+ 2685 12139
+ 2685 12140
+ 2690 12141
= 12142 1
+ 2687 12136
+ 2680 12144
+ 2690 12140
+ 2685 12146
= 12147 2863
= 12146 1
+ 2687 12135
+ 2680 12150
+ 2690 12139
+ 2685 12152
= 12153 2863
= 12152 1
+ 2680 6337
+ 2685 6341
= 12157 2863
refl 12156
law 12159
subst 12158 6337 6163 6368 12160
spec 5048 6336 5049
subst 12155 12156 12065 12161 12162
refl 12151
law 12164
subst 12154 12150 12065 12163 12165
spec 5048 12135 5049
subst 12149 12151 12066 12166 12167
refl 12145
law 12169
subst 12148 12144 12066 12168 12170
spec 5048 12136 5049
subst 12143 12145 12067 12171 12172
+ 6159 11905
+ 2687 12174
+ 6165 11294
+ 2690 12176
= 12177 3912
= 12176 1
+ 2680 6377
+ 2680 12180
+ 2680 12181
+ 2687 12182
+ 2685 6381
+ 2685 12184
+ 2685 12185
+ 2690 12186
= 12187 1
+ 2687 12181
+ 2680 12189
+ 2690 12185
+ 2685 12191
= 12192 2863
= 12191 1
+ 2687 12180
+ 2680 12195
+ 2690 12184
+ 2685 12197
= 12198 2863
= 12197 1
+ 2680 6378
+ 2685 6382
= 12202 2863
refl 12201
law 12204
subst 12203 6378 6336 6405 12205
spec 5048 6377 5049
subst 12200 12201 12135 12206 12207
refl 12196
law 12209
subst 12199 12195 12135 12208 12210
spec 5048 12180 5049
subst 12194 12196 12136 12211 12212
refl 12190
law 12214
subst 12193 12189 12136 12213 12215
spec 5048 12181 5049
subst 12188 12190 12137 12216 12217
+ 2687 11905
+ 2687 12219
+ 2690 11294
+ 2690 12221
= 12222 3912
= 12221 1
+ 2687 11904
+ 2680 12225
+ 2690 11293
+ 2685 12227
= 12228 2863
= 12227 1
+ 2687 11903
+ 2680 12231
+ 2690 11292
+ 2685 12233
= 12234 2863
= 12233 1
+ 2680 6406
+ 2685 6408
= 12238 2863
refl 12237
law 12240
subst 12239 6406 6377 6436 12241
spec 5048 6330 5049
subst 12236 12237 12180 12242 12243
refl 12232
law 12245
subst 12235 12231 12180 12244 12246
spec 5048 11903 5049
subst 12230 12232 12181 12247 12248
refl 12226
law 12250
subst 12229 12225 12181 12249 12251
spec 5048 11904 5049
subst 12224 12226 12182 12252 12253
refl 12220
law 12255
subst 12223 12219 12182 12254 12256
spec 6442 11905 6443
subst 12179 12220 12183 12257 12258
subst 12179 12183 12137 12218 12259
refl 12175
law 12261
subst 12178 12174 12137 12260 12262
spec 6452 11905 6453
subst 12134 12175 12138 12263 12264
subst 12134 12138 12067 12173 12265
refl 12130
law 12267
subst 12133 12129 12067 12266 12268
+ 11302 1
+ 2688 6450
= 12270 12271
spec 5831 6160 5832
spec 12272 11905 12273
subst 12064 12130 12068 12269 12274
subst 12064 12068 11994 12128 12275
refl 12060
law 12277
subst 12063 12059 11994 12276 12278
+ 11303 1
+ 2688 12270
= 12280 12281
spec 5831 11292 5832
spec 12282 11905 12283
subst 11988 12060 11995 12279 12284
subst 11988 11995 11914 12058 12285
refl 11984
law 12287
subst 11987 11983 11914 12286 12288
+ 11304 1
+ 2688 12280
= 12290 12291
spec 5831 11293 5832
spec 12292 11905 12293
subst 11908 11984 11915 12289 12294
subst 11908 11915 11300 11982 12295
+ 11294 1090
+ 11304 2654
= 12298 12290
= 2654 1
* 7556 1
* 7560 5
= 12302 1
* 7555 1
+ 312 12304
* 7559 5
+ 284 12306
= 12307 1
+ 2680 12304
+ 2685 12306
= 12310 2863
= 12306 1
* 7554 1
+ 312 12313
* 7558 5
+ 284 12315
= 12316 1
+ 2680 12313
+ 2685 12315
= 12319 2863
= 12315 1
+ 312 6463
+ 284 6466
= 12323 1
+ 2680 6463
+ 2685 6466
= 12326 2863
refl 12325
law 12328
subst 12327 6463 6330 6523 12329
+ 1 6466
= 12323 12331
refl 12322
law 12333
subst 12332 312 2680 5875 12334
subst 12324 12325 11903 12330 12335
spec 7641 1 7642
subst 12321 12322 11903 12336 12337
refl 12318
law 12339
subst 12320 12313 11903 12338 12340
+ 1 12315
= 12316 12342
refl 12314
law 12344
subst 12343 312 2680 5875 12345
subst 12317 12318 11904 12341 12346
spec 7656 1 7657
subst 12312 12314 11904 12347 12348
refl 12309
law 12350
subst 12311 12304 11904 12349 12351
+ 1 12306
= 12307 12353
refl 12305
law 12355
subst 12354 312 2680 5875 12356
subst 12308 12309 11905 12352 12357
spec 7671 1 7672
subst 12303 12305 11905 12358 12359
= 2654 64
refl 1090
law 12362
subst 12361 1089 7556 7850 12363
subst 12300 12301 11905 12360 12364
refl 12297
law 12366
subst 12299 1090 11905 12365 12367
+ 1 2654
= 2655 12369
= 2651 1
* 7863 17
= 12372 1
* 7862 17
+ 1116 12374
= 12375 1
+ 2688 12374
= 12377 3521
= 12374 1
* 7861 17
+ 1116 12380
= 12381 1
+ 2688 12380
= 12383 3521
= 12380 1
+ 1116 6606
= 12386 1
+ 2688 6606
= 12388 3521
refl 12326
law 12390
subst 12389 6466 6160 6657 12391
+ 1 6606
= 12386 12393
refl 12323
law 12395
subst 12394 284 2685 6009 12396
subst 12387 12326 11292 12392 12397
spec 7934 5 7935
subst 12385 12323 11292 12398 12399
refl 12319
law 12401
subst 12384 12315 11292 12400 12402
+ 1 12380
= 12381 12404
refl 12316
law 12406
subst 12405 284 2685 6009 12407
subst 12382 12319 11293 12403 12408
spec 7949 5 7950
subst 12379 12316 11293 12409 12410
refl 12310
law 12412
subst 12378 12306 11293 12411 12413
+ 1 12374
= 12375 12415
refl 12307
law 12417
subst 12416 284 2685 6009 12418
subst 12376 12310 11294 12414 12419
spec 7964 5 7965
subst 12373 12307 11294 12420 12421
= 2651 6046
refl 1086
law 12424
subst 12423 1085 7560 8115 12425
subst 12371 12302 11294 12422 12426
refl 1091
law 12428
subst 12370 1086 11294 12427 12429
subst 11902 12297 11906 12368 12430
subst 11902 11906 11300 12296 12431
refl 11899
law 12433
subst 11901 1091 11300 12432 12434
+ 1 2655
= 2656 12436
= 2648 1
+ 2688 2690
+ 2765 12439
+ 2806 2765
= 12441 1
+ 2688 4828
+ 2693 12443
+ 2693 4843
+ 2804 12445
= 12446 1
+ 2693 4828
+ 2688 12448
+ 2804 4843
+ 2693 12450
= 12451 3926
+ 2804 4130
+ 2695 4531
= 12453 12454
spec 5661 2690 5662
spec 12455 2695 12456
refl 12449
law 12458
subst 12452 12448 2766 12457 12459
+ 2804 3926
= 12461 5694
spec 5661 2688 5662
spec 12462 4828 12463
subst 12447 12449 2767 12460 12464
+ 2695 12439
+ 2693 12466
+ 2805 2765
+ 2804 12468
= 12469 4531
= 12468 1
+ 2688 6736
+ 2805 2695
+ 2693 12473
= 12474 3926
refl 12472
law 12476
subst 12475 6736 4828 6737 12477
spec 5377 2690 5385
subst 12471 12472 12443 12478 12479
refl 12467
law 12481
subst 12470 12466 12443 12480 12482
spec 9998 12439 10004
subst 12442 12467 12444 12483 12484
subst 12442 12444 2767 12465 12485
+ 2765 1079
+ 2806 1077
= 12488 9996
= 1077 1
* 7991 17
* 8144 117
= 12492 1
+ 1116 1005
+ 1115 1004
= 12495 1
+ 2688 1005
+ 2693 1004
= 12498 3926
refl 12497
law 12500
subst 12499 1005 2690 6744 12501
= 12495 6748
refl 12494
law 12504
subst 12503 1116 2688 6133 12505
subst 12496 12497 12439 12502 12506
spec 8166 17 8173
subst 12493 12494 12439 12507 12508
= 1077 8224
refl 1079
law 12511
subst 12510 1078 7991 8180 12512
subst 12490 12491 12439 12509 12513
refl 12487
law 12515
subst 12489 1079 12439 12514 12516
+ 1 1077
= 2648 12518
= 2647 1
* 8192 132
= 12521 1
+ 2740 2734
= 12523 1
+ 2804 2734
= 12525 4531
refl 12498
law 12527
subst 12526 1004 2695 6754 12528
+ 1 2734
= 12523 12530
refl 12495
law 12532
subst 12531 1115 2693 6142 12533
subst 12524 12498 2765 12529 12534
spec 8214 117 8221
subst 12522 12495 2765 12535 12536
= 2647 2680
refl 1077
law 12539
subst 12538 1076 8144 8230 12540
subst 12520 12492 2765 12537 12541
refl 1080
law 12543
subst 12519 1077 2765 12542 12544
subst 12438 12487 12440 12517 12545
subst 12438 12440 2767 12486 12546
refl 1092
law 12548
subst 12437 1080 2767 12547 12549
subst 11291 11899 11301 12435 12550
subst 11291 11301 2779 11898 12551
refl 1107
law 12553
subst 11290 1092 2779 12552 12554
subst 2679 10151 8251 11288 12555
subst 2679 8251 2726 10150 12556
subst 2679 2726 1123 8250 12557
mp 1124 1313 12558
* 2646 17
+ 12560 1125
* 1078 132
+ 12562 1128
+ 12561 12563
* 2645 5
+ 12565 981
* 961 132
+ 982 12567
+ 12566 12568
+ 7590 1093
+ 1094 880
+ 12570 12571
+ 12569 12572
+ 12564 12573
= 12574 1
* 5 743
* 5 952
* 17 963
* 117 132
* 117 283
* 117 961
+ 2785 12581
+ 12580 12582
+ 12579 12583
+ 2784 12584
+ 12578 12585
+ 2783 12586
+ 847 12587
+ 12577 12588
+ 2782 12589
+ 12576 12590
+ 2781 12591
+ 6741 12592
+ 6618 12593
+ 6130 12594
+ 6006 12595
* 2646 5
+ 12597 1108
* 1081 132
+ 1109 12599
+ 12598 12600
* 2645 17
+ 12602 1051
+ 1045 1054
+ 12603 12604
+ 1055 1145
* 676 132
+ 12607 863
+ 12606 12608
+ 12605 12609
+ 12601 12610
= 1 12611
= 12611 1
+ 12579 2785
+ 2784 12614
+ 2783 12615
+ 2782 12616
+ 2781 12617
+ 6741 12618
+ 6130 12619
+ 12580 12581
+ 12578 12621
+ 847 12622
+ 12577 12623
+ 12576 12624
+ 6618 12625
+ 6006 12626
+ 12620 12627
* 5 2645
* 132 283
+ 12630 3931
+ 2694 12631
+ 2692 12632
+ 2691 12633
+ 2689 12634
+ 12629 12635
+ 2686 12636
* 17 2645
* 132 676
* 132 955
+ 12639 12640
+ 12581 12641
+ 12580 12642
+ 12638 12643
+ 12578 12644
+ 12577 12645
+ 12576 12646
+ 12637 12647
= 12648 1
+ 6006 12594
+ 6130 12650
+ 12576 1
+ 2686 12652
+ 2686 1
+ 12576 12654
= 12653 12655
+ 2784 8
+ 5 3530
= 12657 12658
all 12659
spec 34 6130 1313
spec 12660 6006 12661
spec 12656 12594 12662
+ 12619 12627
+ 6130 12664
+ 12636 12647
+ 2686 12666
= 12667 12654
= 12666 1
+ 6618 12592
+ 6006 12670
+ 6741 12671
+ 3931 12640
+ 12639 12673
+ 12630 12674
+ 2694 12675
+ 12581 12676
+ 2692 12677
+ 12580 12678
+ 12638 12679
+ 2691 12680
+ 12578 12681
+ 2689 12682
+ 12577 12683
+ 12576 12684
+ 12629 12685
= 12686 1
+ 6741 12670
+ 6006 12688
+ 12629 12684
+ 12576 12690
= 12691 12652
+ 12577 1
+ 12629 12693
+ 12629 1
+ 12577 12695
= 12694 12696
* 17 4135
+ 12698 8
+ 12698 1
+ 5 12700
= 12699 12701
all 12702
spec 34 6741 1313
spec 12703 6618 12704
spec 12697 12592 12705
refl 12689
law 12707
subst 12692 12688 12594 12706 12708
+ 12629 12652
+ 12576 12695
= 12710 12711
spec 12703 6006 12704
spec 12712 12670 12713
subst 12687 12689 12650 12709 12714
+ 12618 12627
+ 6741 12716
+ 12635 12647
+ 12629 12718
= 12719 12695
= 12718 1
+ 6618 12591
+ 6006 12722
+ 2781 12723
+ 12577 12682
+ 12576 12725
+ 2689 12726
= 12727 1
+ 2781 12722
+ 6006 12729
+ 2689 12725
+ 12576 12731
= 12732 12652
+ 2689 12693
+ 12577 2876
= 12734 12735
+ 2785 8
+ 5 3928
= 12737 12738
all 12739
spec 34 2781 1313
spec 12740 6618 12741
spec 12736 12591 12742
refl 12730
law 12744
subst 12733 12729 12670 12743 12745
+ 2689 12652
+ 12576 2876
= 12747 12748
spec 12740 6006 12741
spec 12749 12722 12750
subst 12728 12730 12671 12746 12751
+ 12617 12627
+ 2781 12753
+ 12634 12647
+ 2689 12755
= 12756 2876
= 12755 1
+ 12576 12589
+ 6618 12759
+ 6006 12760
+ 2782 12761
+ 12578 12680
+ 12577 12763
+ 12576 12764
+ 2691 12765
= 12766 1
+ 2782 12760
+ 6006 12768
+ 2691 12764
+ 12576 12770
= 12771 12652
= 12770 1
+ 2782 12759
+ 6618 12774
+ 2691 12763
+ 12577 12776
= 12777 12693
+ 12578 1
+ 2691 12779
+ 12578 3023
= 12780 12781
+ 2786 8
+ 5 4132
= 12783 12784
all 12785
spec 34 2782 1313
spec 12786 12576 12787
spec 12782 12589 12788
refl 12775
law 12790
subst 12778 12774 12591 12789 12791
+ 2691 12693
+ 12577 3023
= 12793 12794
spec 12786 6618 12787
spec 12795 12759 12796
subst 12773 12775 12722 12792 12797
refl 12769
law 12799
subst 12772 12768 12722 12798 12800
+ 2691 12652
+ 12576 3023
= 12802 12803
spec 12786 6006 12787
spec 12804 12760 12805
subst 12767 12769 12723 12801 12806
+ 12616 12627
+ 2782 12808
+ 12633 12647
+ 2691 12810
= 12811 3023
= 12810 1
+ 847 12586
+ 12577 12814
+ 12576 12815
+ 6618 12816
+ 6006 12817
+ 2783 12818
+ 12580 12677
+ 12638 12820
+ 12578 12821
+ 12577 12822
+ 12576 12823
+ 2692 12824
= 12825 1
+ 2783 12817
+ 6006 12827
+ 2692 12823
+ 12576 12829
= 12830 12652
= 12829 1
+ 2783 12816
+ 6618 12833
+ 2692 12822
+ 12577 12835
= 12836 12693
= 12835 1
+ 2783 12815
+ 12576 12839
+ 2692 12821
+ 12578 12841
= 12842 12779
= 12841 1
+ 2783 12814
+ 12577 12845
+ 2692 12820
+ 12638 12847
+ 12638 1
= 12848 12849
+ 12580 1
+ 2692 12851
+ 12580 3266
= 12852 12853
+ 2787 8
+ 5 4345
= 12855 12856
all 12857
spec 34 2783 1313
spec 12858 847 12859
spec 12854 12586 12860
refl 12846
law 12862
subst 12850 12845 12588 12861 12863
+ 2692 12849
+ 12638 3266
= 12865 12866
spec 12858 12577 12859
spec 12867 12814 12868
subst 12844 12846 12589 12864 12869
refl 12840
law 12871
subst 12843 12839 12589 12870 12872
+ 2692 12779
+ 12578 3266
= 12874 12875
spec 12858 12576 12859
spec 12876 12815 12877
subst 12838 12840 12759 12873 12878
refl 12834
law 12880
subst 12837 12833 12759 12879 12881
+ 2692 12693
+ 12577 3266
= 12883 12884
spec 12858 6618 12859
spec 12885 12816 12886
subst 12832 12834 12760 12882 12887
refl 12828
law 12889
subst 12831 12827 12760 12888 12890
+ 2692 12652
+ 12576 3266
= 12892 12893
spec 12858 6006 12859
spec 12894 12817 12895
subst 12826 12828 12761 12891 12896
+ 12615 12627
+ 2783 12898
+ 12632 12647
+ 2692 12900
= 12901 3266
= 12900 1
+ 12578 12584
+ 847 12904
+ 12577 12905
+ 12576 12906
+ 6618 12907
+ 6006 12908
+ 2784 12909
+ 12581 12675
+ 12580 12911
+ 12638 12912
+ 12578 12913
+ 12577 12914
+ 12576 12915
+ 2694 12916
= 12917 1
+ 2784 12908
+ 6006 12919
+ 2694 12915
+ 12576 12921
= 12922 12652
= 12921 1
+ 2784 12907
+ 6618 12925
+ 2694 12914
+ 12577 12927
= 12928 12693
= 12927 1
+ 2784 12906
+ 12576 12931
+ 2694 12913
+ 12578 12933
= 12934 12779
= 12933 1
+ 2784 12905
+ 12577 12937
+ 2694 12912
+ 12638 12939
= 12940 12849
= 12939 1
+ 2784 12904
+ 847 12943
+ 2694 12911
+ 12580 12945
= 12946 12851
+ 12581 1
+ 2694 12948
+ 12581 3534
= 12949 12950
+ 2788 8
+ 5 4533
= 12952 12953
all 12954
spec 34 2784 1313
spec 12955 12578 12956
spec 12951 12584 12957
refl 12944
law 12959
subst 12947 12943 12586 12958 12960
+ 2694 12851
+ 12580 3534
= 12962 12963
spec 12955 847 12956
spec 12964 12904 12965
subst 12942 12944 12814 12961 12966
refl 12938
law 12968
subst 12941 12937 12814 12967 12969
+ 2694 12849
+ 12638 3534
= 12971 12972
spec 12955 12577 12956
spec 12973 12905 12974
subst 12936 12938 12815 12970 12975
refl 12932
law 12977
subst 12935 12931 12815 12976 12978
+ 2694 12779
+ 12578 3534
= 12980 12981
spec 12955 12576 12956
spec 12982 12906 12983
subst 12930 12932 12816 12979 12984
refl 12926
law 12986
subst 12929 12925 12816 12985 12987
+ 2694 12693
+ 12577 3534
= 12989 12990
spec 12955 6618 12956
spec 12991 12907 12992
subst 12924 12926 12817 12988 12993
refl 12920
law 12995
subst 12923 12919 12817 12994 12996
+ 2694 12652
+ 12576 3534
= 12998 12999
spec 12955 6006 12956
spec 13000 12908 13001
subst 12918 12920 12818 12997 13002
+ 12614 12627
+ 2784 13004
+ 12631 12647
+ 2694 13006
= 13007 3534
= 13006 1
+ 12578 12583
+ 847 13010
+ 12577 13011
+ 12576 13012
+ 6618 13013
+ 6006 13014
+ 12579 13015
+ 12581 12674
+ 12580 13017
+ 12638 13018
+ 12578 13019
+ 12577 13020
+ 12576 13021
+ 12630 13022
= 13023 1
+ 12579 13014
+ 6006 13025
+ 12630 13021
+ 12576 13027
= 13028 12652
= 13027 1
+ 12579 13013
+ 6618 13031
+ 12630 13020
+ 12577 13033
= 13034 12693
= 13033 1
+ 12579 13012
+ 12576 13037
+ 12630 13019
+ 12578 13039
= 13040 12779
= 13039 1
+ 12579 13011
+ 12577 13043
+ 12630 13018
+ 12638 13045
= 13046 12849
= 13045 1
+ 12579 13010
+ 847 13049
+ 12630 13017
+ 12580 13051
= 13052 12851
+ 12630 12948
+ 12630 1
+ 12581 13055
= 13054 13056
* 283 676
+ 13058 8
+ 13058 1
+ 5 13060
= 13059 13061
all 13062
spec 34 12579 1313
spec 13063 12578 13064
spec 13057 12583 13065
refl 13050
law 13067
subst 13053 13049 12904 13066 13068
+ 12630 12851
+ 12580 13055
= 13070 13071
spec 13063 847 13064
spec 13072 13010 13073
subst 13048 13050 12905 13069 13074
refl 13044
law 13076
subst 13047 13043 12905 13075 13077
+ 12630 12849
+ 12638 13055
= 13079 13080
spec 13063 12577 13064
spec 13081 13011 13082
subst 13042 13044 12906 13078 13083
refl 13038
law 13085
subst 13041 13037 12906 13084 13086
+ 12630 12779
+ 12578 13055
= 13088 13089
spec 13063 12576 13064
spec 13090 13012 13091
subst 13036 13038 12907 13087 13092
refl 13032
law 13094
subst 13035 13031 12907 13093 13095
+ 12630 12693
+ 12577 13055
= 13097 13098
spec 13063 6618 13064
spec 13099 13013 13100
subst 13030 13032 12908 13096 13101
refl 13026
law 13103
subst 13029 13025 12908 13102 13104
+ 12630 12652
+ 12576 13055
= 13106 13107
spec 13063 6006 13064
spec 13108 13014 13109
subst 13024 13026 12909 13105 13110
+ 2785 12627
+ 12579 13112
+ 3931 12647
+ 12630 13114
= 13115 13055
= 13114 1
+ 2785 12626
+ 6006 13118
+ 3931 12646
+ 12576 13120
= 13121 12652
= 13120 1
+ 2785 12625
+ 6618 13124
+ 3931 12645
+ 12577 13126
= 13127 12693
= 13126 1
+ 2785 12624
+ 12576 13130
+ 3931 12644
+ 12578 13132
= 13133 12779
= 13132 1
+ 2785 12623
+ 12577 13136
+ 3931 12643
+ 12638 13138
= 13139 12849
= 13138 1
+ 2785 12622
+ 847 13142
+ 3931 12642
+ 12580 13144
= 13145 12851
= 13144 1
+ 2785 12621
+ 12578 13148
+ 3931 12641
+ 12581 13150
= 13151 12948
+ 12639 1
+ 3931 13153
+ 12639 3933
= 13154 13155
* 283 955
+ 13157 8
+ 13157 1
+ 5 13159
= 13158 13160
all 13161
spec 34 2785 1313
spec 13162 12580 13163
spec 13156 12581 13164
refl 13149
law 13166
subst 13152 13148 12583 13165 13167
+ 3931 12948
+ 12581 3933
= 13169 13170
spec 13162 12578 13163
spec 13171 12621 13172
subst 13147 13149 13010 13168 13173
refl 13143
law 13175
subst 13146 13142 13010 13174 13176
+ 3931 12851
+ 12580 3933
= 13178 13179
spec 13162 847 13163
spec 13180 12622 13181
subst 13141 13143 13011 13177 13182
refl 13137
law 13184
subst 13140 13136 13011 13183 13185
+ 3931 12849
+ 12638 3933
= 13187 13188
spec 13162 12577 13163
spec 13189 12623 13190
subst 13135 13137 13012 13186 13191
refl 13131
law 13193
subst 13134 13130 13012 13192 13194
+ 3931 12779
+ 12578 3933
= 13196 13197
spec 13162 12576 13163
spec 13198 12624 13199
subst 13129 13131 13013 13195 13200
refl 13125
law 13202
subst 13128 13124 13013 13201 13203
+ 3931 12693
+ 12577 3933
= 13205 13206
spec 13162 6618 13163
spec 13207 12625 13208
subst 13123 13125 13014 13204 13209
refl 13119
law 13211
subst 13122 13118 13014 13210 13212
+ 3931 12652
+ 12576 3933
= 13214 13215
spec 13162 6006 13163
spec 13216 12626 13217
subst 13117 13119 13015 13213 13218
refl 13113
law 13220
subst 13116 13112 13015 13219 13221
+ 12631 1
+ 12630 3933
= 13223 13224
+ 13058 5
+ 13226 1
= 13227 13059
all 13228
spec 23 12579 1313
spec 13229 2785 13230
spec 13225 12627 13231
subst 13009 13113 13016 13222 13232
subst 13009 13016 12909 13111 13233
refl 13005
law 13235
subst 13008 13004 12909 13234 13236
+ 12632 1
+ 2694 13223
= 13238 13239
+ 2788 5
+ 13241 1
= 13242 12952
all 13243
spec 23 2784 1313
spec 13244 12614 13245
spec 13240 12627 13246
subst 12903 13005 12910 13237 13247
subst 12903 12910 12818 13003 13248
refl 12899
law 13250
subst 12902 12898 12818 13249 13251
+ 12633 1
+ 2692 13238
= 13253 13254
+ 2787 5
+ 13256 1
= 13257 12855
all 13258
spec 23 2783 1313
spec 13259 12615 13260
spec 13255 12627 13261
subst 12813 12899 12819 13252 13262
subst 12813 12819 12761 12897 13263
refl 12809
law 13265
subst 12812 12808 12761 13264 13266
+ 12634 1
+ 2691 13253
= 13268 13269
+ 2786 5
+ 13271 1
= 13272 12783
all 13273
spec 23 2782 1313
spec 13274 12616 13275
spec 13270 12627 13276
subst 12758 12809 12762 13267 13277
subst 12758 12762 12723 12807 13278
refl 12754
law 13280
subst 12757 12753 12723 13279 13281
+ 12635 1
+ 2689 13268
= 13283 13284
+ 2785 5
+ 13286 1
= 13287 12737
all 13288
spec 23 2781 1313
spec 13289 12617 13290
spec 13285 12627 13291
subst 12721 12754 12724 13282 13292
subst 12721 12724 12671 12752 13293
refl 12717
law 13295
subst 12720 12716 12671 13294 13296
+ 12636 1
+ 12629 13283
= 13298 13299
+ 12698 5
+ 13301 1
= 13302 12699
all 13303
spec 23 6741 1313
spec 13304 12618 13305
spec 13300 12627 13306
subst 12669 12717 12672 13297 13307
subst 12669 12672 12650 12715 13308
refl 12665
law 13310
subst 12668 12664 12650 13309 13311
+ 12637 1
+ 2686 13298
= 13313 13314
+ 2784 5
+ 13316 1
= 13317 12657
all 13318
spec 23 6130 1313
spec 13319 12619 13320
spec 13315 12627 13321
subst 12649 12665 12651 13312 13322
subst 12649 12651 12596 12663 13323
+ 12620 1149
+ 12637 12610
= 13326 13313
= 12610 1
+ 12578 12581
+ 12577 13329
+ 6618 13330
+ 847 12580
+ 12576 13332
+ 6006 13333
+ 13331 13334
+ 12581 12640
+ 12638 13336
+ 12577 13337
+ 12580 12639
+ 12578 13339
+ 12576 13340
+ 13338 13341
= 13342 1
+ 6006 12625
+ 6618 13344
+ 12577 12652
+ 12576 12693
= 13346 13347
+ 12638 8
+ 5 12849
= 13349 13350
all 13351
spec 34 6618 1313
spec 13352 6006 13353
spec 13348 12625 13354
+ 13330 13334
+ 6618 13356
+ 13337 13341
+ 12577 13358
= 13359 12693
= 13358 1
+ 12576 12623
+ 6006 13362
+ 12577 13363
+ 12578 12643
+ 12576 13365
+ 12638 13366
= 13367 1
+ 12577 13362
+ 6006 13369
+ 12638 13365
+ 12576 13371
= 13372 12652
+ 12638 12779
+ 12578 12849
= 13374 13375
* 117 4135
+ 13377 8
+ 13377 1
+ 5 13379
= 13378 13380
all 13381
spec 34 12577 1313
spec 13382 12576 13383
spec 13376 12623 13384
refl 13370
law 13386
subst 13373 13369 12625 13385 13387
+ 12638 12652
+ 12576 12849
= 13389 13390
spec 13382 6006 13383
spec 13391 13362 13392
subst 13368 13370 13344 13388 13393
+ 13329 13334
+ 12577 13395
+ 13336 13341
+ 12638 13397
= 13398 12849
= 13397 1
+ 847 12621
+ 12576 13401
+ 6006 13402
+ 12578 13403
+ 12580 12641
+ 12578 13405
+ 12576 13406
+ 12581 13407
= 13408 1
+ 12578 13402
+ 6006 13410
+ 12581 13406
+ 12576 13412
= 13413 12652
= 13412 1
+ 12578 13401
+ 12576 13416
+ 12581 13405
+ 12578 13418
= 13419 12779
+ 12581 12851
+ 12580 12948
= 13421 13422
+ 12640 8
+ 12640 1
+ 5 13425
= 13424 13426
all 13427
spec 34 12578 1313
spec 13428 847 13429
spec 13423 12621 13430
refl 13417
law 13432
subst 13420 13416 12623 13431 13433
+ 12581 12779
+ 12578 12948
= 13435 13436
spec 13428 12576 13429
spec 13437 13401 13438
subst 13415 13417 13362 13434 13439
refl 13411
law 13441
subst 13414 13410 13362 13440 13442
+ 12581 12652
+ 12576 12948
= 13444 13445
spec 13428 6006 13429
spec 13446 13402 13447
subst 13409 13411 13363 13443 13448
+ 12581 13334
+ 12578 13450
+ 12640 13341
+ 12581 13452
= 13453 12948
= 13452 1
+ 12581 13333
+ 6006 13456
+ 12640 13340
+ 12576 13458
= 13459 12652
= 13458 1
+ 12581 13332
+ 12576 13462
+ 12640 13339
+ 12578 13464
= 13465 12779
= 13464 1
+ 12581 12580
+ 847 13468
+ 12640 12639
+ 12580 13470
= 13471 12851
+ 1 12640
= 13425 13473
spec 15 12581 1313
spec 13474 12580 13475
refl 13469
law 13477
subst 13472 13468 12621 13476 13478
+ 12640 12851
+ 12580 13425
= 13480 13481
* 283 952
+ 13483 8
+ 13483 1
+ 5 13485
= 13484 13486
all 13487
spec 34 12581 1313
spec 13488 847 13489
spec 13482 12580 13490
subst 13467 13469 13401 13479 13491
refl 13463
law 13493
subst 13466 13462 13401 13492 13494
+ 12640 12779
+ 12578 13425
= 13496 13497
spec 13488 12576 13489
spec 13498 13332 13499
subst 13461 13463 13402 13495 13500
refl 13457
law 13502
subst 13460 13456 13402 13501 13503
+ 12640 12652
+ 12576 13425
= 13505 13506
spec 13488 6006 13489
spec 13507 13333 13508
subst 13455 13457 13403 13504 13509
refl 13451
law 13511
subst 13454 13450 13403 13510 13512
+ 13336 1
+ 12581 13425
= 13514 13515
+ 12640 5
+ 13517 1
= 13518 13424
all 13519
spec 23 12578 1313
spec 13520 12581 13521
spec 13516 13334 13522
subst 13400 13451 13404 13513 13523
subst 13400 13404 13363 13449 13524
refl 13396
law 13526
subst 13399 13395 13363 13525 13527
+ 13337 1
+ 12638 13514
= 13529 13530
+ 13377 5
+ 13532 1
= 13533 13378
all 13534
spec 23 12577 1313
spec 13535 13329 13536
spec 13531 13334 13537
subst 13361 13396 13364 13528 13538
subst 13361 13364 13344 13394 13539
refl 13357
law 13541
subst 13360 13356 13344 13540 13542
+ 13338 1
+ 12577 13529
= 13544 13545
+ 12638 5
+ 13547 1
= 13548 13349
all 13549
spec 23 6618 1313
spec 13550 13330 13551
spec 13546 13334 13552
subst 13343 13357 13345 13543 13553
subst 13343 13345 12627 13355 13554
+ 13331 1148
+ 13338 12609
= 13557 13544
= 12609 1
+ 6006 12576
+ 13560 13332
+ 12576 12578
+ 13562 1
+ 12576 12779
= 13563 13564
+ 12578 5
+ 13566 1
+ 12578 8
= 13567 13568
all 13569
spec 23 6006 1313
spec 13570 12576 13571
spec 13565 13332 13572
+ 13560 1147
+ 13562 12608
= 13575 13563
= 12608 1
+ 12580 847
+ 1 12639
= 13153 13579
spec 15 12580 1313
spec 13580 847 13581
+ 12580 151
+ 12639 863
= 13584 13153
spec 5873 17 5874
refl 13583
law 13587
subst 13585 151 847 13586 13588
+ 1 863
= 12608 13590
spec 6007 117 6008
refl 1147
law 13593
subst 13591 863 12580 13592 13594
subst 13577 13583 13578 13589 13595
subst 13577 13578 13332 13582 13596
refl 13574
law 13598
subst 13576 1147 13332 13597 13599
+ 1 12608
= 12609 13601
= 12606 1
+ 12576 6006
+ 1 12578
= 12779 13605
spec 15 12576 1313
spec 13606 6006 13607
+ 12576 679
+ 12578 1145
= 13610 12779
spec 6131 1 6132
refl 13609
law 13613
subst 13611 679 6006 13612 13614
+ 1 1145
= 12606 13616
spec 6140 5 6141
refl 1146
law 13619
subst 13617 1145 12576 13618 13620
subst 13603 13609 13604 13615 13621
subst 13603 13604 13560 13608 13622
refl 1148
law 13624
subst 13602 1146 13560 13623 13625
subst 13559 13574 13561 13600 13626
subst 13559 13561 13334 13573 13627
refl 13556
law 13629
subst 13558 1148 13334 13628 13630
+ 1 12609
= 12610 13632
= 12605 1
+ 6618 12577
+ 13635 13329
+ 12577 12638
+ 13637 1
+ 12577 12849
= 13638 13639
spec 13550 12577 13551
spec 13640 13329 13641
+ 13635 1056
+ 13637 12604
= 13644 13638
= 12604 1
+ 12581 12578
spec 13474 12578 13475
+ 12581 1055
+ 12640 1054
= 13650 13425
spec 6485 17 6486
refl 13649
law 13653
subst 13651 1055 12578 13652 13654
+ 1 1054
= 12604 13656
spec 6619 117 6620
refl 1056
law 13659
subst 13657 1054 12581 13658 13660
subst 13646 13649 13647 13655 13661
subst 13646 13647 13329 13648 13662
refl 13643
law 13664
subst 13645 1056 13329 13663 13665
+ 1 12604
= 12605 13667
= 12603 1
+ 12577 6618
+ 1 12638
= 12849 13671
spec 15 12577 1313
spec 13672 6618 13673
+ 12577 1052
+ 12638 1051
= 13676 12849
spec 6742 1 6743
refl 13675
law 13679
subst 13677 1052 6618 13678 13680
+ 1 1051
= 12603 13682
spec 6752 5 6753
refl 1053
law 13685
subst 13683 1051 12577 13684 13686
subst 13669 13675 13670 13681 13687
subst 13669 13670 13635 13674 13688
refl 1057
law 13690
subst 13668 1053 13635 13689 13691
subst 13634 13643 13636 13666 13692
subst 13634 13636 13331 13642 13693
refl 1149
law 13695
subst 13633 1057 13331 13694 13696
subst 13328 13556 13335 13631 13697
subst 13328 13335 12627 13555 13698
refl 13325
law 13700
subst 13327 1149 12627 13699 13701
+ 1 12610
= 12611 13703
= 12601 1
+ 2781 2782
+ 6741 13706
+ 6130 13707
+ 13708 12616
+ 12629 8131
+ 2686 13710
+ 13711 12633
= 13712 1
+ 13707 12616
+ 6130 13714
+ 13710 12633
+ 2686 13716
= 13717 12654
= 13716 1
+ 13706 12616
+ 6741 13720
+ 8131 12633
+ 12629 13722
= 13723 12695
+ 8131 1
+ 2689 3023
= 13725 13726
spec 13289 2782 13290
spec 13727 12616 13728
refl 13721
law 13730
subst 13724 13720 12618 13729 13731
+ 13710 1
+ 12629 13725
= 13733 13734
spec 13304 13706 13305
spec 13735 12616 13736
subst 13719 13721 12619 13732 13737
refl 13715
law 13739
subst 13718 13714 12619 13738 13740
+ 13711 1
+ 2686 13733
= 13742 13743
spec 13319 13707 13320
spec 13744 12616 13745
subst 13713 13715 12620 13741 13746
+ 13708 1143
+ 13711 12600
= 13749 13742
= 12600 1
+ 2783 2784
+ 13752 12614
+ 2750 1
+ 2692 3534
= 13754 13755
spec 13259 2784 13260
spec 13756 12614 13757
+ 13752 1142
+ 2750 12599
= 13760 13754
= 12599 1
* 7703 117
* 7685 132
= 13764 1
+ 532 1032
+ 880 12567
= 13767 1
+ 12579 1032
+ 12630 12567
= 13770 13055
spec 6485 117 6486
refl 13769
law 13773
subst 13771 1032 2785 13772 13774
+ 1 12567
= 13767 13776
spec 5873 117 5874
refl 13766
law 13779
subst 13777 532 12579 13778 13780
subst 13768 13769 12614 13775 13781
* 7685 1
+ 287 6484
= 13783 13784
spec 5892 963 5893
spec 13785 117 13786
subst 13765 13766 12614 13782 13787
= 12599 2680
refl 1142
law 13790
subst 13789 1083 7703 7835 13791
subst 13762 13763 12614 13788 13792
refl 13759
law 13794
subst 13761 1142 12614 13793 13795
+ 1 12599
= 12600 13797
= 1109 1
* 7685 17
= 8143 1
+ 1133 1031
= 8147 1
+ 2783 1031
= 8150 3266
spec 6619 17 6620
refl 13804
law 13807
subst 13805 1031 2784 13806 13808
+ 1 982
= 8147 13810
spec 6007 17 6008
refl 13802
law 13813
subst 13811 1133 2783 13812 13814
subst 13803 13804 13752 13809 13815
* 7991 1
+ 679 1052
= 13817 13818
spec 6026 961 6027
spec 13819 17 13820
subst 13801 13802 13752 13816 13821
= 1109 8224
refl 1141
law 13824
subst 13823 1081 7685 7692 13825
subst 13799 13800 13752 13822 13826
refl 1143
law 13828
subst 13798 1141 13752 13827 13829
subst 13751 13759 13753 13796 13830
subst 13751 13753 12616 13758 13831
refl 13748
law 13833
subst 13750 1143 12616 13832 13834
+ 1 12600
= 12601 13836
= 12598 1
+ 6130 6741
+ 13839 13706
+ 2686 12629
+ 13841 1
+ 2686 12695
= 13842 13843
spec 13319 6741 13320
spec 13844 13706 13845
+ 13839 1139
+ 13841 1108
= 13848 13842
= 1108 1
* 7991 5
= 8191 1
+ 677 1029
= 8195 1
+ 2781 1029
= 8198 2876
spec 6742 5 6743
refl 13855
law 13858
subst 13856 1029 2782 13857 13859
+ 1 981
= 8195 13861
spec 6131 5 6132
refl 13853
law 13864
subst 13862 677 2781 13863 13865
subst 13854 13855 13706 13860 13866
spec 8166 5 8173
subst 13852 13853 13706 13867 13868
= 1108 6046
refl 1139
law 13871
subst 13870 1078 7991 8180 13872
subst 13850 13851 13706 13869 13873
refl 13847
law 13875
subst 13849 1139 13706 13874 13876
+ 1 1108
= 12598 13878
= 12597 1
* 8192 5
= 13881 1
+ 7590 12565
= 13883 1
+ 6130 1028
+ 2686 12565
= 13886 12654
spec 6752 1 6753
refl 13885
law 13889
subst 13887 1028 6741 13888 13890
+ 1 12565
= 13883 13892
spec 6140 1 6141
refl 8165
law 13895
subst 13893 752 6130 13894 13896
subst 13884 13885 13839 13891 13897
spec 8214 1 8221
subst 13882 8165 13839 13898 13899
= 12597 64
refl 1138
law 13902
subst 13901 1076 8144 8230 13903
subst 13880 8164 13839 13900 13904
refl 1140
law 13906
subst 13879 1138 13839 13905 13907
subst 13838 13847 13840 13877 13908
subst 13838 13840 13708 13846 13909
refl 1144
law 13911
subst 13837 1140 13708 13910 13912
subst 13705 13748 13709 13835 13913
subst 13705 13709 12620 13747 13914
refl 1150
law 13916
subst 13704 1144 12620 13915 13917
subst 12613 13325 12628 13702 13918
subst 12613 12628 12596 13324 13919
subst 12612 1150 12596 13920 13917
+ 12627 12620
+ 12647 12637
= 13923 1
+ 12626 12620
+ 6006 13925
+ 12646 12637
+ 12576 13927
= 13928 12652
= 13927 1
+ 6130 12593
+ 6618 13931
+ 12577 12654
+ 2686 12693
= 13933 13934
spec 13352 6130 13353
spec 13935 12593 13936
+ 12625 12620
+ 6618 13938
+ 12645 12637
+ 12577 13940
= 13941 12693
= 13940 1
+ 2781 12590
+ 6741 13944
+ 6130 13945
+ 12576 13946
+ 2689 12681
+ 12629 13948
+ 2686 13949
+ 12578 13950
= 13951 1
+ 12576 13945
+ 6130 13953
+ 12578 13949
+ 2686 13955
= 13956 12654
= 13955 1
+ 12576 13944
+ 6741 13959
+ 12578 13948
+ 12629 13961
= 13962 12695
+ 12578 2876
+ 2689 12779
= 13964 13965
+ 12581 8
+ 5 12948
= 13967 13968
all 13969
spec 34 12576 1313
spec 13970 2781 13971
spec 13966 12590 13972
refl 13960
law 13974
subst 13963 13959 12592 13973 13975
+ 12578 12695
+ 12629 12779
= 13977 13978
spec 13970 6741 13971
spec 13979 13944 13980
subst 13958 13960 12593 13976 13981
refl 13954
law 13983
subst 13957 13953 12593 13982 13984
+ 12578 12654
+ 2686 12779
= 13986 13987
spec 13970 6130 13971
spec 13988 13945 13989
subst 13952 13954 13931 13985 13990
+ 12624 12620
+ 12576 13992
+ 12644 12637
+ 12578 13994
= 13995 12779
= 13994 1
+ 2782 12588
+ 2781 13998
+ 6741 13999
+ 6130 14000
+ 12577 14001
+ 2691 12679
+ 2689 14003
+ 12629 14004
+ 2686 14005
+ 12638 14006
= 14007 1
+ 12577 14000
+ 6130 14009
+ 12638 14005
+ 2686 14011
= 14012 12654
= 14011 1
+ 12577 13999
+ 6741 14015
+ 12638 14004
+ 12629 14017
= 14018 12695
= 14017 1
+ 12577 13998
+ 2781 14021
+ 12638 14003
+ 2689 14023
= 14024 2876
+ 12638 3023
+ 2691 12849
= 14026 14027
spec 13382 2782 13383
spec 14028 12588 14029
refl 14022
law 14031
subst 14025 14021 12590 14030 14032
+ 12638 2876
+ 2689 12849
= 14034 14035
spec 13382 2781 13383
spec 14036 13998 14037
subst 14020 14022 13944 14033 14038
refl 14016
law 14040
subst 14019 14015 13944 14039 14041
+ 12638 12695
+ 12629 12849
= 14043 14044
spec 13382 6741 13383
spec 14045 13999 14046
subst 14014 14016 13945 14042 14047
refl 14010
law 14049
subst 14013 14009 13945 14048 14050
+ 12638 12654
+ 2686 12849
= 14052 14053
spec 13382 6130 13383
spec 14054 14000 14055
subst 14008 14010 13946 14051 14056
+ 12623 12620
+ 12577 14058
+ 12643 12637
+ 12638 14060
= 14061 12849
= 14060 1
+ 2782 12587
+ 2781 14064
+ 6741 14065
+ 6130 14066
+ 847 14067
+ 2691 12678
+ 2689 14069
+ 12629 14070
+ 2686 14071
+ 12580 14072
= 14073 1
+ 847 14066
+ 6130 14075
+ 12580 14071
+ 2686 14077
= 14078 12654
= 14077 1
+ 847 14065
+ 6741 14081
+ 12580 14070
+ 12629 14083
= 14084 12695
= 14083 1
+ 847 14064
+ 2781 14087
+ 12580 14069
+ 2689 14089
= 14090 2876
+ 12580 3023
+ 2691 12851
= 14092 14093
+ 12639 8
+ 5 13153
= 14095 14096
all 14097
spec 34 847 1313
spec 14098 2782 14099
spec 14094 12587 14100
refl 14088
law 14102
subst 14091 14087 13998 14101 14103
+ 12580 2876
+ 2689 12851
= 14105 14106
spec 14098 2781 14099
spec 14107 14064 14108
subst 14086 14088 13999 14104 14109
refl 14082
law 14111
subst 14085 14081 13999 14110 14112
+ 12580 12695
+ 12629 12851
= 14114 14115
spec 14098 6741 14099
spec 14116 14065 14117
subst 14080 14082 14000 14113 14118
refl 14076
law 14120
subst 14079 14075 14000 14119 14121
+ 12580 12654
+ 2686 12851
= 14123 14124
spec 14098 6130 14099
spec 14125 14066 14126
subst 14074 14076 14001 14122 14127
+ 12622 12620
+ 847 14129
+ 12642 12637
+ 12580 14131
= 14132 12851
= 14131 1
+ 2783 12585
+ 2782 14135
+ 2781 14136
+ 6741 14137
+ 6130 14138
+ 12578 14139
+ 2692 12676
+ 2691 14141
+ 2689 14142
+ 12629 14143
+ 2686 14144
+ 12581 14145
= 14146 1
+ 12578 14138
+ 6130 14148
+ 12581 14144
+ 2686 14150
= 14151 12654
= 14150 1
+ 12578 14137
+ 6741 14154
+ 12581 14143
+ 12629 14156
= 14157 12695
= 14156 1
+ 12578 14136
+ 2781 14160
+ 12581 14142
+ 2689 14162
= 14163 2876
= 14162 1
+ 12578 14135
+ 2782 14166
+ 12581 14141
+ 2691 14168
= 14169 3023
+ 12581 3266
+ 2692 12948
= 14171 14172
spec 13428 2783 13429
spec 14173 12585 14174
refl 14167
law 14176
subst 14170 14166 12587 14175 14177
+ 12581 3023
+ 2691 12948
= 14179 14180
spec 13428 2782 13429
spec 14181 14135 14182
subst 14165 14167 14064 14178 14183
refl 14161
law 14185
subst 14164 14160 14064 14184 14186
+ 12581 2876
+ 2689 12948
= 14188 14189
spec 13428 2781 13429
spec 14190 14136 14191
subst 14159 14161 14065 14187 14192
refl 14155
law 14194
subst 14158 14154 14065 14193 14195
+ 12581 12695
+ 12629 12948
= 14197 14198
spec 13428 6741 13429
spec 14199 14137 14200
subst 14153 14155 14066 14196 14201
refl 14149
law 14203
subst 14152 14148 14066 14202 14204
+ 12581 12654
+ 2686 12948
= 14206 14207
spec 13428 6130 13429
spec 14208 14138 14209
subst 14147 14149 14067 14205 14210
+ 12621 12620
+ 12578 14212
+ 12641 12637
+ 12581 14214
= 14215 12948
= 14214 1
+ 12579 12582
+ 2784 14218
+ 2783 14219
+ 2782 14220
+ 2781 14221
+ 6741 14222
+ 6130 14223
+ 12580 14224
+ 12630 12673
+ 2694 14226
+ 2692 14227
+ 2691 14228
+ 2689 14229
+ 12629 14230
+ 2686 14231
+ 12639 14232
= 14233 1
+ 12580 14223
+ 6130 14235
+ 12639 14231
+ 2686 14237
= 14238 12654
= 14237 1
+ 12580 14222
+ 6741 14241
+ 12639 14230
+ 12629 14243
= 14244 12695
= 14243 1
+ 12580 14221
+ 2781 14247
+ 12639 14229
+ 2689 14249
= 14250 2876
= 14249 1
+ 12580 14220
+ 2782 14253
+ 12639 14228
+ 2691 14255
= 14256 3023
= 14255 1
+ 12580 14219
+ 2783 14259
+ 12639 14227
+ 2692 14261
= 14262 3266
= 14261 1
+ 12580 14218
+ 2784 14265
+ 12639 14226
+ 2694 14267
= 14268 3534
+ 12639 13055
+ 12630 13153
= 14270 14271
* 283 743
+ 14273 8
+ 14273 1
+ 5 14275
= 14274 14276
all 14277
spec 34 12580 1313
spec 14278 12579 14279
spec 14272 12582 14280
refl 14266
law 14282
subst 14269 14265 12584 14281 14283
+ 12639 3534
+ 2694 13153
= 14285 14286
spec 14278 2784 14279
spec 14287 14218 14288
subst 14264 14266 12585 14284 14289
refl 14260
law 14291
subst 14263 14259 12585 14290 14292
+ 12639 3266
+ 2692 13153
= 14294 14295
spec 14278 2783 14279
spec 14296 14219 14297
subst 14258 14260 14135 14293 14298
refl 14254
law 14300
subst 14257 14253 14135 14299 14301
+ 12639 3023
+ 2691 13153
= 14303 14304
spec 14278 2782 14279
spec 14305 14220 14306
subst 14252 14254 14136 14302 14307
refl 14248
law 14309
subst 14251 14247 14136 14308 14310
+ 12639 2876
+ 2689 13153
= 14312 14313
spec 14278 2781 14279
spec 14314 14221 14315
subst 14246 14248 14137 14311 14316
refl 14242
law 14318
subst 14245 14241 14137 14317 14319
+ 12639 12695
+ 12629 13153
= 14321 14322
spec 14278 6741 14279
spec 14323 14222 14324
subst 14240 14242 14138 14320 14325
refl 14236
law 14327
subst 14239 14235 14138 14326 14328
+ 12639 12654
+ 2686 13153
= 14330 14331
spec 14278 6130 14279
spec 14332 14223 14333
subst 14234 14236 14139 14329 14334
+ 12581 12620
+ 12580 14336
+ 12640 12637
+ 12639 14338
= 14339 13153
= 14338 1
+ 12581 12619
+ 6130 14342
+ 12640 12636
+ 2686 14344
= 14345 12654
= 14344 1
+ 12581 12618
+ 6741 14348
+ 12640 12635
+ 12629 14350
= 14351 12695
= 14350 1
+ 12581 12617
+ 2781 14354
+ 12640 12634
+ 2689 14356
= 14357 2876
= 14356 1
+ 12581 12616
+ 2782 14360
+ 12640 12633
+ 2691 14362
= 14363 3023
= 14362 1
+ 12581 12615
+ 2783 14366
+ 12640 12632
+ 2692 14368
= 14369 3266
= 14368 1
+ 12581 12614
+ 2784 14372
+ 12640 12631
+ 2694 14374
= 14375 3534
= 14374 1
+ 12581 2785
+ 12579 14378
+ 12640 3931
+ 12630 14380
= 14381 13055
spec 13474 2785 13475
refl 14379
law 14384
subst 14382 14378 12582 14383 14385
+ 12640 13055
+ 12630 13425
= 14387 14388
spec 13488 12579 13489
spec 14389 2785 14390
subst 14377 14379 14218 14386 14391
refl 14373
law 14393
subst 14376 14372 14218 14392 14394
+ 12640 3534
+ 2694 13425
= 14396 14397
spec 13488 2784 13489
spec 14398 12614 14399
subst 14371 14373 14219 14395 14400
refl 14367
law 14402
subst 14370 14366 14219 14401 14403
+ 12640 3266
+ 2692 13425
= 14405 14406
spec 13488 2783 13489
spec 14407 12615 14408
subst 14365 14367 14220 14404 14409
refl 14361
law 14411
subst 14364 14360 14220 14410 14412
+ 12640 3023
+ 2691 13425
= 14414 14415
spec 13488 2782 13489
spec 14416 12616 14417
subst 14359 14361 14221 14413 14418
refl 14355
law 14420
subst 14358 14354 14221 14419 14421
+ 12640 2876
+ 2689 13425
= 14423 14424
spec 13488 2781 13489
spec 14425 12617 14426
subst 14353 14355 14222 14422 14427
refl 14349
law 14429
subst 14352 14348 14222 14428 14430
+ 12640 12695
+ 12629 13425
= 14432 14433
spec 13488 6741 13489
spec 14434 12618 14435
subst 14347 14349 14223 14431 14436
refl 14343
law 14438
subst 14346 14342 14223 14437 14439
+ 12640 12654
+ 2686 13425
= 14441 14442
spec 13488 6130 13489
spec 14443 12619 14444
subst 14341 14343 14224 14440 14445
refl 14337
law 14447
subst 14340 14336 14224 14446 14448
+ 12641 1
+ 12639 13425
= 14450 14451
+ 14273 5
+ 14453 1
= 14454 14274
all 14455
spec 23 12580 1313
spec 14456 12581 14457
spec 14452 12620 14458
subst 14217 14337 14225 14449 14459
subst 14217 14225 14139 14335 14460
refl 14213
law 14462
subst 14216 14212 14139 14461 14463
+ 12642 1
+ 12581 14450
= 14465 14466
spec 13520 12621 13521
spec 14467 12620 14468
subst 14134 14213 14140 14464 14469
subst 14134 14140 14067 14211 14470
refl 14130
law 14472
subst 14133 14129 14067 14471 14473
+ 12643 1
+ 12580 14465
= 14475 14476
+ 12639 5
+ 14478 1
= 14479 14095
all 14480
spec 23 847 1313
spec 14481 12622 14482
spec 14477 12620 14483
subst 14063 14130 14068 14474 14484
subst 14063 14068 14001 14128 14485
refl 14059
law 14487
subst 14062 14058 14001 14486 14488
+ 12644 1
+ 12638 14475
= 14490 14491
spec 13535 12623 13536
spec 14492 12620 14493
subst 13997 14059 14002 14489 14494
subst 13997 14002 13946 14057 14495
refl 13993
law 14497
subst 13996 13992 13946 14496 14498
+ 12645 1
+ 12578 14490
= 14500 14501
+ 12581 5
+ 14503 1
= 14504 13967
all 14505
spec 23 12576 1313
spec 14506 12624 14507
spec 14502 12620 14508
subst 13943 13993 13947 14499 14509
subst 13943 13947 13931 13991 14510
refl 13939
law 14512
subst 13942 13938 13931 14511 14513
+ 12646 1
+ 12577 14500
= 14515 14516
spec 13550 12625 13551
spec 14517 12620 14518
subst 13930 13939 13932 14514 14519
subst 13930 13932 12595 13937 14520
refl 13926
law 14522
subst 13929 13925 12595 14521 14523
+ 12647 1
+ 12576 14515
= 14525 14526
spec 13570 12626 13571
spec 14527 12620 14528
subst 13924 13926 12596 14524 14529
+ 12627 1136
+ 12647 12573
= 14532 14525
= 12573 1
+ 2784 2785
+ 2782 14535
+ 6741 14536
+ 2783 12579
+ 2781 14538
+ 6130 14539
+ 14537 14540
+ 2694 3931
+ 2691 14542
+ 12629 14543
+ 2692 12630
+ 2689 14545
+ 2686 14546
+ 14544 14547
= 14548 1
+ 6130 12618
+ 6741 14550
+ 12629 12654
= 14552 13843
spec 12703 6130 12704
spec 14553 12618 14554
+ 14536 14540
+ 6741 14556
+ 14543 14547
+ 12629 14558
= 14559 12695
= 14558 1
+ 2781 12616
+ 6130 14562
+ 2782 14563
+ 2689 12633
+ 2686 14565
+ 2691 14566
= 14567 1
+ 2782 14562
+ 6130 14569
+ 2691 14565
+ 2686 14571
= 14572 12654
+ 2691 2876
= 14574 13726
spec 12786 2781 12787
spec 14575 12616 14576
refl 14570
law 14578
subst 14573 14569 12618 14577 14579
+ 2691 12654
+ 2686 3023
= 14581 14582
spec 12786 6130 12787
spec 14583 14562 14584
subst 14568 14570 14550 14580 14585
+ 14535 14540
+ 2782 14587
+ 14542 14547
+ 2691 14589
= 14590 3023
= 14589 1
+ 2783 12614
+ 2781 14593
+ 6130 14594
+ 2784 14595
+ 2692 12631
+ 2689 14597
+ 2686 14598
+ 2694 14599
= 14600 1
+ 2784 14594
+ 6130 14602
+ 2694 14598
+ 2686 14604
= 14605 12654
= 14604 1
+ 2784 14593
+ 2781 14608
+ 2694 14597
+ 2689 14610
= 14611 2876
+ 2694 3266
= 14613 13755
spec 12955 2783 12956
spec 14614 12614 14615
refl 14609
law 14617
subst 14612 14608 12616 14616 14618
+ 2694 2876
+ 2689 3534
= 14620 14621
spec 12955 2781 12956
spec 14622 14593 14623
subst 14607 14609 14562 14619 14624
refl 14603
law 14626
subst 14606 14602 14562 14625 14627
+ 2694 12654
+ 2686 3534
= 14629 14630
spec 12955 6130 12956
spec 14631 14594 14632
subst 14601 14603 14563 14628 14633
+ 2785 14540
+ 2784 14635
+ 3931 14547
+ 2694 14637
= 14638 3534
= 14637 1
+ 2785 14539
+ 6130 14641
+ 3931 14546
+ 2686 14643
= 14644 12654
= 14643 1
+ 2785 14538
+ 2781 14647
+ 3931 14545
+ 2689 14649
= 14650 2876
= 14649 1
+ 2785 12579
+ 2783 14653
+ 3931 12630
+ 2692 14655
= 14656 3266
+ 1 3931
= 3933 14658
spec 15 2785 1313
spec 14659 12579 14660
refl 14654
law 14662
subst 14657 14653 12614 14661 14663
+ 3931 3266
+ 2692 3933
= 14665 14666
spec 13162 2783 13163
spec 14667 12579 14668
subst 14652 14654 14593 14664 14669
refl 14648
law 14671
subst 14651 14647 14593 14670 14672
+ 3931 2876
+ 2689 3933
= 14674 14675
spec 13162 2781 13163
spec 14676 14538 14677
subst 14646 14648 14594 14673 14678
refl 14642
law 14680
subst 14645 14641 14594 14679 14681
+ 3931 12654
+ 2686 3933
= 14683 14684
spec 13162 6130 13163
spec 14685 14539 14686
subst 14640 14642 14595 14682 14687
refl 14636
law 14689
subst 14639 14635 14595 14688 14690
+ 14542 1
+ 2694 3933
= 14692 14693
spec 13244 2785 13245
spec 14694 14540 14695
subst 14592 14636 14596 14691 14696
subst 14592 14596 14563 14634 14697
refl 14588
law 14699
subst 14591 14587 14563 14698 14700
+ 14543 1
+ 2691 14692
= 14702 14703
spec 13274 14535 13275
spec 14704 14540 14705
subst 14561 14588 14564 14701 14706
subst 14561 14564 14550 14586 14707
refl 14557
law 14709
subst 14560 14556 14550 14708 14710
+ 14544 1
+ 12629 14702
= 14712 14713
spec 13304 14536 13305
spec 14714 14540 14715
subst 14549 14557 14551 14711 14716
subst 14549 14551 12620 14555 14717
+ 14537 1135
+ 14544 12572
= 14720 14712
= 12572 1
+ 6130 2781
+ 14723 14538
+ 2686 2689
+ 14725 1
+ 2686 2876
= 14726 14727
spec 13319 2781 13320
spec 14728 14538 14729
+ 14723 1134
+ 14725 12571
= 14732 14726
= 12571 1
+ 2783 532
+ 2692 880
= 14736 3266
refl 14735
law 14738
subst 14737 532 12579 13778 14739
+ 1 880
= 12571 14741
refl 1134
law 14743
subst 14742 1133 2783 13812 14744
subst 14734 14735 14538 14740 14745
refl 14731
law 14747
subst 14733 1134 14538 14746 14748
+ 1 12571
= 12572 14750
= 12570 1
+ 6130 677
+ 2686 1093
= 14754 12654
refl 14753
law 14756
subst 14755 677 2781 13863 14757
+ 1 1093
= 12570 14759
refl 1132
law 14761
subst 14760 752 6130 13894 14762
subst 14752 14753 14723 14758 14763
refl 1135
law 14765
subst 14751 1132 14723 14764 14766
subst 14722 14731 14724 14749 14767
subst 14722 14724 14540 14730 14768
refl 14719
law 14770
subst 14721 1135 14540 14769 14771
+ 1 12572
= 12573 14773
= 12569 1
+ 6741 2782
+ 14776 14535
+ 12629 2691
+ 14778 1
+ 12629 3023
= 14779 14780
spec 13304 2782 13305
spec 14781 14535 14782
+ 14776 1033
+ 14778 12568
= 14785 14779
= 12568 1
+ 2784 1032
+ 2694 12567
= 14789 3534
refl 14788
law 14791
subst 14790 1032 2785 13772 14792
= 12568 13776
refl 1033
law 14795
subst 14794 1031 2784 13806 14796
subst 14787 14788 14535 14793 14797
refl 14784
law 14799
subst 14786 1033 14535 14798 14800
+ 1 12568
= 12569 14802
= 12566 1
+ 6741 1029
+ 12629 981
= 14806 12695
refl 14805
law 14808
subst 14807 1029 2782 13857 14809
= 12566 13861
refl 1030
law 14812
subst 14811 1028 6741 13888 14813
subst 14804 14805 14776 14810 14814
refl 1034
law 14816
subst 14803 1030 14776 14815 14817
subst 14775 14784 14777 14801 14818
subst 14775 14777 14537 14783 14819
refl 1136
law 14821
subst 14774 1034 14537 14820 14822
subst 14534 14719 14541 14772 14823
subst 14534 14541 12620 14718 14824
refl 14531
law 14826
subst 14533 1136 12620 14825 14827
+ 1 12573
= 12574 14829
= 12564 1
+ 12576 12577
+ 6618 14832
+ 6006 14833
+ 14834 12623
+ 12578 12638
+ 12577 14836
+ 12576 14837
+ 14838 12643
= 14839 1
+ 14833 12623
+ 6006 14841
+ 14837 12643
+ 12576 14843
= 14844 12652
= 14843 1
+ 14832 12623
+ 6618 14847
+ 14836 12643
+ 12577 14849
= 14850 12693
+ 14836 1
= 14852 13375
spec 14506 12577 14507
spec 14853 12623 14854
refl 14848
law 14856
subst 14851 14847 12625 14855 14857
+ 14837 1
+ 12577 14852
= 14859 14860
spec 13550 14832 13551
spec 14861 12623 14862
subst 14846 14848 12626 14858 14863
refl 14842
law 14865
subst 14845 14841 12626 14864 14866
+ 14838 1
+ 12576 14859
= 14868 14869
spec 13570 14833 13571
spec 14870 12623 14871
subst 14840 14842 12627 14867 14872
+ 14834 1130
+ 14838 12563
= 14875 14868
= 12563 1
+ 847 12578
+ 12621 14878
+ 12641 12621
= 14880 1
+ 847 13329
+ 12580 14882
+ 12580 13336
+ 12639 14884
= 14885 1
+ 12580 13329
+ 847 14887
+ 12639 13336
+ 12580 14889
= 14890 12851
+ 12639 12948
+ 12581 13153
= 14892 14893
spec 14278 12578 14279
spec 14894 12581 14895
refl 14888
law 14897
subst 14891 14887 12622 14896 14898
+ 12639 12851
+ 12580 13153
= 14900 14901
spec 14278 847 14279
spec 14902 13329 14903
subst 14886 14888 12623 14899 14904
+ 12581 14878
+ 12580 14906
+ 12640 12621
+ 12639 14908
= 14909 13153
= 14908 1
+ 847 13647
+ 12640 12581
+ 12580 14913
= 14914 12851
refl 14912
law 14916
subst 14915 13647 13329 13648 14917
spec 13482 12578 13490
subst 14911 14912 14882 14918 14919
refl 14907
law 14921
subst 14910 14906 14882 14920 14922
spec 14452 14878 14458
subst 14881 14907 14883 14923 14924
subst 14881 14883 12623 14905 14925
+ 12621 1129
+ 12641 1128
= 14928 14450
= 1128 1
* 7703 17
* 7685 117
= 14932 1
+ 151 1055
+ 863 1054
= 14935 1
+ 847 1055
+ 12580 1054
= 14938 12851
refl 14937
law 14940
subst 14939 1055 12578 13652 14941
= 14935 13656
refl 14934
law 14944
subst 14943 151 847 13586 14945
subst 14936 14937 14878 14942 14946
spec 13785 17 13786
subst 14933 14934 14878 14947 14948
= 1128 8224
refl 1129
law 14951
subst 14950 1083 7703 7835 14952
subst 14930 14931 14878 14949 14953
refl 14927
law 14955
subst 14929 1129 14878 14954 14956
+ 1 1128
= 12563 14958
= 12562 1
* 7991 132
= 14961 1
+ 12607 1045
= 14963 1
+ 12639 1045
= 14965 13153
refl 14938
law 14967
subst 14966 1054 12581 13658 14968
+ 1 1045
= 14963 14970
refl 14935
law 14972
subst 14971 863 12580 13592 14973
subst 14964 14938 12621 14969 14974
spec 13819 117 13820
subst 14962 14935 12621 14975 14976
= 12562 2680
refl 1128
law 14979
subst 14978 1081 7685 7692 14980
subst 14960 14932 12621 14977 14981
refl 1130
law 14983
subst 14959 1128 12621 14982 14984
subst 14877 14927 14879 14957 14985
subst 14877 14879 12623 14926 14986
refl 14874
law 14988
subst 14876 1130 12623 14987 14989
+ 1 12563
= 12564 14991
= 12561 1
+ 6006 6618
+ 14832 14994
+ 14836 14832
= 14996 1
+ 6006 13635
+ 12576 14998
+ 12576 13637
+ 12578 15000
= 15001 1
+ 12576 13635
+ 6006 15003
+ 12578 13637
+ 12576 15005
= 15006 12652
+ 12578 12693
+ 12577 12779
= 15008 15009
spec 13970 6618 13971
spec 15010 12577 15011
refl 15004
law 15013
subst 15007 15003 14833 15012 15014
+ 12578 12652
= 15016 13564
spec 13970 6006 13971
spec 15017 13635 15018
subst 15002 15004 14834 15015 15019
+ 12577 14994
+ 12576 15021
+ 12638 14832
+ 12578 15023
= 15024 12779
= 15023 1
+ 6006 13670
+ 12638 12577
+ 12576 15028
= 15029 12652
refl 15027
law 15031
subst 15030 13670 13635 13674 15032
spec 13391 6618 13392
subst 15026 15027 14998 15033 15034
refl 15022
law 15036
subst 15025 15021 14998 15035 15037
spec 14853 14994 14854
subst 14997 15022 14999 15038 15039
subst 14997 14999 14834 15020 15040
+ 14832 1126
+ 14836 1125
= 15043 14852
= 1125 1
* 8144 5
= 15046 1
+ 1145 1051
= 15048 1
+ 6006 1052
+ 12576 1051
= 15051 12652
refl 15050
law 15053
subst 15052 1052 6618 13678 15054
= 15048 13682
refl 13818
law 15057
subst 15056 679 6006 13612 15058
subst 15049 15050 14994 15055 15059
spec 8166 1 8173
subst 15047 13818 14994 15060 15061
= 1125 64
refl 1126
law 15064
subst 15063 1078 7991 8180 15065
subst 15045 13817 14994 15062 15066
refl 15042
law 15068
subst 15044 1126 14994 15067 15069
+ 1 1125
= 12561 15071
= 12560 1
* 8192 17
= 15074 1
+ 1055 12602
= 15076 1
+ 12578 12602
= 15078 12779
refl 15051
law 15080
subst 15079 1051 12577 13684 15081
+ 1 12602
= 15076 15083
refl 15048
law 15085
subst 15084 1145 12576 13618 15086
subst 15077 15051 14832 15082 15087
spec 8214 5 8221
subst 15075 15048 14832 15088 15089
= 12560 6046
refl 1125
law 15092
subst 15091 1076 8144 8230 15093
subst 15073 15046 14832 15090 15094
refl 1127
law 15096
subst 15072 1125 14832 15095 15097
subst 14993 15042 14995 15070 15098
subst 14993 14995 14834 15041 15099
refl 1131
law 15101
subst 14992 1127 14834 15100 15102
subst 14831 14874 14835 14990 15103
subst 14831 14835 12627 14873 15104
refl 1137
law 15106
subst 14830 1131 12627 15105 15107
subst 12575 14531 13922 14828 15108
subst 12575 13922 12596 14530 15109
subst 12575 12596 1150 13921 15110
mp 1151 12559 15111
intro 15112
gen 15113
gen 15114
gen 15115
gen 15116
gen 15117
gen 15118
gen 15119
gen 15120
gen 15121
gen 15122
gen 15123
gen 15124
mp 1166 2644 15125
intro 15126
* 2645 1083
+ 15128 954
* 2660 956
* 2663 966
+ 15130 15131
+ 15129 15132
* 2645 743
* 952 963
+ 15134 15135
* 2660 283
* 2663 676
+ 15137 15138
+ 15136 15139
+ 15140 2666
+ 15133 15141
= 15142 1
* 676 955
* 676 952
* 743 955
* 743 952
+ 15146 15147
+ 15145 15148
+ 15144 15149
+ 5656 15150
+ 5656 15151
+ 5656 15152
+ 4348 15153
+ 4348 15154
+ 4348 15155
+ 3931 15156
+ 3931 15157
+ 3931 15158
+ 2804 15159
+ 2804 15160
+ 2804 15161
+ 2695 15162
+ 2694 15163
+ 2691 15164
+ 2690 15165
+ 2687 15166
+ 2687 15167
+ 2687 15168
+ 2686 15169
+ 2686 15170
+ 2686 15171
+ 2683 15172
+ 2683 15173
+ 2683 15174
+ 2682 15175
+ 2682 15176
+ 2682 15177
* 2645 953
* 952 1083
+ 15179 15180
* 2660 966
* 2663 956
+ 15182 15183
+ 15181 15184
* 2645 963
+ 15186 997
* 2660 676
* 2663 283
+ 15188 15189
+ 15187 15190
+ 15191 2739
+ 15185 15192
= 1 15193
= 15193 1
+ 15145 15146
+ 4348 15196
+ 4348 15197
+ 4348 15198
+ 3931 15199
+ 3931 15200
+ 3931 15201
+ 2694 15202
+ 2691 15203
+ 2686 15204
+ 2686 15205
+ 2686 15206
+ 2683 15207
+ 2683 15208
+ 2683 15209
+ 15144 15147
+ 5656 15211
+ 5656 15212
+ 5656 15213
+ 2804 15214
+ 2804 15215
+ 2804 15216
+ 2695 15217
+ 2690 15218
+ 2687 15219
+ 2687 15220
+ 2687 15221
+ 2682 15222
+ 2682 15223
+ 2682 15224
+ 15210 15225
* 676 961
* 743 2645
* 963 952
+ 15228 15229
+ 15227 15230
+ 15227 15231
+ 15227 15232
+ 13157 15233
+ 13157 15234
+ 13157 15235
+ 2788 15236
+ 2786 15237
+ 2784 15238
+ 2784 15239
+ 2784 15240
+ 2782 15241
+ 2782 15242
+ 2782 15243
* 963 2645
+ 15147 15245
+ 15144 15246
+ 15144 15247
+ 15144 15248
+ 5656 15249
+ 5656 15250
+ 5656 15251
+ 2805 15252
+ 2695 15253
+ 2690 15254
+ 2690 15255
+ 2690 15256
+ 2687 15257
+ 2687 15258
+ 2687 15259
+ 15244 15260
= 15261 1
+ 2682 15174
+ 2682 15263
+ 2682 15264
+ 2683 15265
+ 15229 15245
+ 15228 15267
+ 15147 15268
+ 15144 15269
+ 15144 15270
+ 15144 15271
+ 15227 15272
+ 15227 15273
+ 15227 15274
+ 13157 15275
+ 13157 15276
+ 13157 15277
+ 5656 15278
+ 5656 15279
+ 5656 15280
+ 2805 15281
+ 2788 15282
+ 2786 15283
+ 2695 15284
+ 2690 15285
+ 2690 15286
+ 2690 15287
+ 2784 15288
+ 2784 15289
+ 2784 15290
+ 2782 15291
+ 2782 15292
+ 2687 15293
+ 2687 15294
+ 2687 15295
+ 2782 15296
= 15297 1
+ 2683 15264
+ 2682 15299
+ 2782 15295
+ 2687 15301
= 15302 3010
= 15301 1
+ 2683 15263
+ 2682 15305
+ 2782 15294
+ 2687 15307
= 15308 3010
spec 3021 15174 3028
refl 15306
law 15311
subst 15309 15305 15176 15310 15312
spec 3021 15263 3028
subst 15304 15306 15177 15313 15314
refl 15300
law 15316
subst 15303 15299 15177 15315 15317
spec 3021 15264 3028
subst 15298 15300 15178 15318 15319
+ 15209 15225
+ 2683 15321
+ 15243 15260
+ 2782 15323
= 15324 3019
= 15323 1
+ 2682 15173
+ 2682 15327
+ 2682 15328
+ 2683 15329
+ 2687 15292
+ 2687 15331
+ 2687 15332
+ 2782 15333
= 15334 1
+ 2683 15328
+ 2682 15336
+ 2782 15332
+ 2687 15338
= 15339 3010
= 15338 1
+ 2683 15327
+ 2682 15342
+ 2782 15331
+ 2687 15344
= 15345 3010
spec 3021 15173 3028
refl 15343
law 15348
subst 15346 15342 15263 15347 15349
spec 3021 15327 3028
subst 15341 15343 15264 15350 15351
refl 15337
law 15353
subst 15340 15336 15264 15352 15354
spec 3021 15328 3028
subst 15335 15337 15265 15355 15356
+ 15208 15225
+ 2683 15358
+ 15242 15260
+ 2782 15360
= 15361 3019
= 15360 1
+ 2682 15172
+ 2682 15364
+ 2682 15365
+ 2683 15366
+ 2687 15291
+ 2687 15368
+ 2687 15369
+ 2782 15370
= 15371 1
+ 2683 15365
+ 2682 15373
+ 2782 15369
+ 2687 15375
= 15376 3010
= 15375 1
+ 2683 15364
+ 2682 15379
+ 2782 15368
+ 2687 15381
= 15382 3010
spec 3021 15172 3028
refl 15380
law 15385
subst 15383 15379 15327 15384 15386
spec 3021 15364 3028
subst 15378 15380 15328 15387 15388
refl 15374
law 15390
subst 15377 15373 15328 15389 15391
spec 3021 15365 3028
subst 15372 15374 15329 15392 15393
+ 15207 15225
+ 2683 15395
+ 15241 15260
+ 2782 15397
= 15398 3019
= 15397 1
+ 2682 15171
+ 2682 15401
+ 2682 15402
+ 2686 15403
+ 2687 15290
+ 2687 15405
+ 2687 15406
+ 2784 15407
= 15408 1
+ 2686 15402
+ 2682 15410
+ 2784 15406
+ 2687 15412
= 15413 3010
= 15412 1
+ 2686 15401
+ 2682 15416
+ 2784 15405
+ 2687 15418
= 15419 3010
spec 3556 15171 3557
refl 15417
law 15422
subst 15420 15416 15364 15421 15423
spec 3556 15401 3557
subst 15415 15417 15365 15424 15425
refl 15411
law 15427
subst 15414 15410 15365 15426 15428
spec 3556 15402 3557
subst 15409 15411 15366 15429 15430
+ 15206 15225
+ 2686 15432
+ 15240 15260
+ 2784 15434
= 15435 3530
= 15434 1
+ 2682 15170
+ 2682 15438
+ 2682 15439
+ 2686 15440
+ 2687 15289
+ 2687 15442
+ 2687 15443
+ 2784 15444
= 15445 1
+ 2686 15439
+ 2682 15447
+ 2784 15443
+ 2687 15449
= 15450 3010
= 15449 1
+ 2686 15438
+ 2682 15453
+ 2784 15442
+ 2687 15455
= 15456 3010
spec 3556 15170 3557
refl 15454
law 15459
subst 15457 15453 15401 15458 15460
spec 3556 15438 3557
subst 15452 15454 15402 15461 15462
refl 15448
law 15464
subst 15451 15447 15402 15463 15465
spec 3556 15439 3557
subst 15446 15448 15403 15466 15467
+ 15205 15225
+ 2686 15469
+ 15239 15260
+ 2784 15471
= 15472 3530
= 15471 1
+ 2682 15169
+ 2682 15475
+ 2682 15476
+ 2686 15477
+ 2687 15288
+ 2687 15479
+ 2687 15480
+ 2784 15481
= 15482 1
+ 2686 15476
+ 2682 15484
+ 2784 15480
+ 2687 15486
= 15487 3010
= 15486 1
+ 2686 15475
+ 2682 15490
+ 2784 15479
+ 2687 15492
= 15493 3010
spec 3556 15169 3557
refl 15491
law 15496
subst 15494 15490 15438 15495 15497
spec 3556 15475 3557
subst 15489 15491 15439 15498 15499
refl 15485
law 15501
subst 15488 15484 15439 15500 15502
spec 3556 15476 3557
subst 15483 15485 15440 15503 15504
+ 15204 15225
+ 2686 15506
+ 15238 15260
+ 2784 15508
= 15509 3530
= 15508 1
+ 2690 15164
+ 2687 15512
+ 2687 15513
+ 2687 15514
+ 2682 15515
+ 2682 15516
+ 2682 15517
+ 2691 15518
+ 2695 15283
+ 2690 15520
+ 2690 15521
+ 2690 15522
+ 2687 15523
+ 2687 15524
+ 2687 15525
+ 2786 15526
= 15527 1
+ 2691 15517
+ 2682 15529
+ 2786 15525
+ 2687 15531
= 15532 3010
= 15531 1
+ 2691 15516
+ 2682 15535
+ 2786 15524
+ 2687 15537
= 15538 3010
= 15537 1
+ 2691 15515
+ 2682 15541
+ 2786 15523
+ 2687 15543
= 15544 3010
= 15543 1
+ 2691 15514
+ 2687 15547
+ 2786 15522
+ 2690 15549
= 15550 3912
= 15549 1
+ 2691 15513
+ 2687 15553
+ 2786 15521
+ 2690 15555
= 15556 3912
= 15555 1
+ 2691 15512
+ 2687 15559
+ 2786 15520
+ 2690 15561
= 15562 3912
spec 4134 15164 4143
refl 15560
law 15565
subst 15563 15559 15166 15564 15566
spec 4159 15512 4160
subst 15558 15560 15167 15567 15568
refl 15554
law 15570
subst 15557 15553 15167 15569 15571
spec 4159 15513 4160
subst 15552 15554 15168 15572 15573
refl 15548
law 15575
subst 15551 15547 15168 15574 15576
spec 4159 15514 4160
subst 15546 15548 15169 15577 15578
refl 15542
law 15580
subst 15545 15541 15169 15579 15581
spec 4197 15515 4198
subst 15540 15542 15475 15582 15583
refl 15536
law 15585
subst 15539 15535 15475 15584 15586
spec 4197 15516 4198
subst 15534 15536 15476 15587 15588
refl 15530
law 15590
subst 15533 15529 15476 15589 15591
spec 4197 15517 4198
subst 15528 15530 15477 15592 15593
+ 15203 15225
+ 2691 15595
+ 15237 15260
+ 2786 15597
= 15598 4132
= 15597 1
+ 2690 15163
+ 2687 15601
+ 2687 15602
+ 2687 15603
+ 2682 15604
+ 2682 15605
+ 2682 15606
+ 2694 15607
+ 2695 15282
+ 2690 15609
+ 2690 15610
+ 2690 15611
+ 2687 15612
+ 2687 15613
+ 2687 15614
+ 2788 15615
= 15616 1
+ 2694 15606
+ 2682 15618
+ 2788 15614
+ 2687 15620
= 15621 3010
= 15620 1
+ 2694 15605
+ 2682 15624
+ 2788 15613
+ 2687 15626
= 15627 3010
= 15626 1
+ 2694 15604
+ 2682 15630
+ 2788 15612
+ 2687 15632
= 15633 3010
= 15632 1
+ 2694 15603
+ 2687 15636
+ 2788 15611
+ 2690 15638
= 15639 3912
= 15638 1
+ 2694 15602
+ 2687 15642
+ 2788 15610
+ 2690 15644
= 15645 3912
= 15644 1
+ 2694 15601
+ 2687 15648
+ 2788 15609
+ 2690 15650
= 15651 3912
spec 4550 15163 4551
refl 15649
law 15654
subst 15652 15648 15512 15653 15655
spec 4568 15601 4569
subst 15647 15649 15513 15656 15657
refl 15643
law 15659
subst 15646 15642 15513 15658 15660
spec 4568 15602 4569
subst 15641 15643 15514 15661 15662
refl 15637
law 15664
subst 15640 15636 15514 15663 15665
spec 4568 15603 4569
subst 15635 15637 15515 15666 15667
refl 15631
law 15669
subst 15634 15630 15515 15668 15670
spec 4606 15604 4607
subst 15629 15631 15516 15671 15672
refl 15625
law 15674
subst 15628 15624 15516 15673 15675
spec 4606 15605 4607
subst 15623 15625 15517 15676 15677
refl 15619
law 15679
subst 15622 15618 15517 15678 15680
spec 4606 15606 4607
subst 15617 15619 15518 15681 15682
+ 15202 15225
+ 2694 15684
+ 15236 15260
+ 2788 15686
= 15687 4533
= 15686 1
+ 2804 15158
+ 2804 15690
+ 2804 15691
+ 2695 15692
+ 2690 15693
+ 2687 15694
+ 2687 15695
+ 2687 15696
+ 2682 15697
+ 2682 15698
+ 2682 15699
+ 3931 15700
+ 5656 15277
+ 5656 15702
+ 5656 15703
+ 2805 15704
+ 2695 15705
+ 2690 15706
+ 2690 15707
+ 2690 15708
+ 2687 15709
+ 2687 15710
+ 2687 15711
+ 13157 15712
= 15713 1
+ 3931 15699
+ 2682 15715
+ 13157 15711
+ 2687 15717
= 15718 3010
= 15717 1
+ 3931 15698
+ 2682 15721
+ 13157 15710
+ 2687 15723
= 15724 3010
= 15723 1
+ 3931 15697
+ 2682 15727
+ 13157 15709
+ 2687 15729
= 15730 3010
= 15729 1
+ 3931 15696
+ 2687 15733
+ 13157 15708
+ 2690 15735
= 15736 3912
= 15735 1
+ 3931 15695
+ 2687 15739
+ 13157 15707
+ 2690 15741
= 15742 3912
= 15741 1
+ 3931 15694
+ 2687 15745
+ 13157 15706
+ 2690 15747
= 15748 3912
= 15747 1
+ 3931 15693
+ 2690 15751
+ 13157 15705
+ 2695 15753
= 15754 4130
= 15753 1
+ 3931 15692
+ 2695 15757
+ 13157 15704
+ 2805 15759
= 15760 5276
= 15759 1
+ 3931 15691
+ 2804 15763
+ 13157 15703
+ 5656 15765
= 15766 5658
= 15765 1
+ 3931 15690
+ 2804 15769
+ 13157 15702
+ 5656 15771
= 15772 5658
+ 13157 5658
+ 5656 13159
= 15774 15775
+ 15145 8
+ 15145 1
+ 5 15778
= 15777 15779
all 15780
spec 34 3931 1313
spec 15781 2804 15782
spec 15776 15158 15783
refl 15770
law 15785
subst 15773 15769 15160 15784 15786
spec 15776 15690 15783
subst 15768 15770 15161 15787 15788
refl 15764
law 15790
subst 15767 15763 15161 15789 15791
spec 15776 15691 15783
subst 15762 15764 15162 15792 15793
refl 15758
law 15795
subst 15761 15757 15162 15794 15796
+ 13157 5276
+ 2805 13159
= 15798 15799
spec 15781 2695 15782
spec 15800 15692 15801
subst 15756 15758 15163 15797 15802
refl 15752
law 15804
subst 15755 15751 15163 15803 15805
+ 13157 4130
+ 2695 13159
= 15807 15808
spec 15781 2690 15782
spec 15809 15693 15810
subst 15750 15752 15601 15806 15811
refl 15746
law 15813
subst 15749 15745 15601 15812 15814
+ 13157 3912
+ 2690 13159
= 15816 15817
spec 15781 2687 15782
spec 15818 15694 15819
subst 15744 15746 15602 15815 15820
refl 15740
law 15822
subst 15743 15739 15602 15821 15823
spec 15818 15695 15819
subst 15738 15740 15603 15824 15825
refl 15734
law 15827
subst 15737 15733 15603 15826 15828
spec 15818 15696 15819
subst 15732 15734 15604 15829 15830
refl 15728
law 15832
subst 15731 15727 15604 15831 15833
+ 13157 3010
+ 2687 13159
= 15835 15836
spec 15781 2682 15782
spec 15837 15697 15838
subst 15726 15728 15605 15834 15839
refl 15722
law 15841
subst 15725 15721 15605 15840 15842
spec 15837 15698 15838
subst 15720 15722 15606 15843 15844
refl 15716
law 15846
subst 15719 15715 15606 15845 15847
spec 15837 15699 15838
subst 15714 15716 15607 15848 15849
+ 15201 15225
+ 3931 15851
+ 15235 15260
+ 13157 15853
= 15854 13159
= 15853 1
+ 2804 15157
+ 2804 15857
+ 2804 15858
+ 2695 15859
+ 2690 15860
+ 2687 15861
+ 2687 15862
+ 2687 15863
+ 2682 15864
+ 2682 15865
+ 2682 15866
+ 3931 15867
+ 5656 15276
+ 5656 15869
+ 5656 15870
+ 2805 15871
+ 2695 15872
+ 2690 15873
+ 2690 15874
+ 2690 15875
+ 2687 15876
+ 2687 15877
+ 2687 15878
+ 13157 15879
= 15880 1
+ 3931 15866
+ 2682 15882
+ 13157 15878
+ 2687 15884
= 15885 3010
= 15884 1
+ 3931 15865
+ 2682 15888
+ 13157 15877
+ 2687 15890
= 15891 3010
= 15890 1
+ 3931 15864
+ 2682 15894
+ 13157 15876
+ 2687 15896
= 15897 3010
= 15896 1
+ 3931 15863
+ 2687 15900
+ 13157 15875
+ 2690 15902
= 15903 3912
= 15902 1
+ 3931 15862
+ 2687 15906
+ 13157 15874
+ 2690 15908
= 15909 3912
= 15908 1
+ 3931 15861
+ 2687 15912
+ 13157 15873
+ 2690 15914
= 15915 3912
= 15914 1
+ 3931 15860
+ 2690 15918
+ 13157 15872
+ 2695 15920
= 15921 4130
= 15920 1
+ 3931 15859
+ 2695 15924
+ 13157 15871
+ 2805 15926
= 15927 5276
= 15926 1
+ 3931 15858
+ 2804 15930
+ 13157 15870
+ 5656 15932
= 15933 5658
= 15932 1
+ 3931 15857
+ 2804 15936
+ 13157 15869
+ 5656 15938
= 15939 5658
spec 15776 15157 15783
refl 15937
law 15942
subst 15940 15936 15690 15941 15943
spec 15776 15857 15783
subst 15935 15937 15691 15944 15945
refl 15931
law 15947
subst 15934 15930 15691 15946 15948
spec 15776 15858 15783
subst 15929 15931 15692 15949 15950
refl 15925
law 15952
subst 15928 15924 15692 15951 15953
spec 15800 15859 15801
subst 15923 15925 15693 15954 15955
refl 15919
law 15957
subst 15922 15918 15693 15956 15958
spec 15809 15860 15810
subst 15917 15919 15694 15959 15960
refl 15913
law 15962
subst 15916 15912 15694 15961 15963
spec 15818 15861 15819
subst 15911 15913 15695 15964 15965
refl 15907
law 15967
subst 15910 15906 15695 15966 15968
spec 15818 15862 15819
subst 15905 15907 15696 15969 15970
refl 15901
law 15972
subst 15904 15900 15696 15971 15973
spec 15818 15863 15819
subst 15899 15901 15697 15974 15975
refl 15895
law 15977
subst 15898 15894 15697 15976 15978
spec 15837 15864 15838
subst 15893 15895 15698 15979 15980
refl 15889
law 15982
subst 15892 15888 15698 15981 15983
spec 15837 15865 15838
subst 15887 15889 15699 15984 15985
refl 15883
law 15987
subst 15886 15882 15699 15986 15988
spec 15837 15866 15838
subst 15881 15883 15700 15989 15990
+ 15200 15225
+ 3931 15992
+ 15234 15260
+ 13157 15994
= 15995 13159
= 15994 1
+ 2804 15156
+ 2804 15998
+ 2804 15999
+ 2695 16000
+ 2690 16001
+ 2687 16002
+ 2687 16003
+ 2687 16004
+ 2682 16005
+ 2682 16006
+ 2682 16007
+ 3931 16008
+ 5656 15275
+ 5656 16010
+ 5656 16011
+ 2805 16012
+ 2695 16013
+ 2690 16014
+ 2690 16015
+ 2690 16016
+ 2687 16017
+ 2687 16018
+ 2687 16019
+ 13157 16020
= 16021 1
+ 3931 16007
+ 2682 16023
+ 13157 16019
+ 2687 16025
= 16026 3010
= 16025 1
+ 3931 16006
+ 2682 16029
+ 13157 16018
+ 2687 16031
= 16032 3010
= 16031 1
+ 3931 16005
+ 2682 16035
+ 13157 16017
+ 2687 16037
= 16038 3010
= 16037 1
+ 3931 16004
+ 2687 16041
+ 13157 16016
+ 2690 16043
= 16044 3912
= 16043 1
+ 3931 16003
+ 2687 16047
+ 13157 16015
+ 2690 16049
= 16050 3912
= 16049 1
+ 3931 16002
+ 2687 16053
+ 13157 16014
+ 2690 16055
= 16056 3912
= 16055 1
+ 3931 16001
+ 2690 16059
+ 13157 16013
+ 2695 16061
= 16062 4130
= 16061 1
+ 3931 16000
+ 2695 16065
+ 13157 16012
+ 2805 16067
= 16068 5276
= 16067 1
+ 3931 15999
+ 2804 16071
+ 13157 16011
+ 5656 16073
= 16074 5658
= 16073 1
+ 3931 15998
+ 2804 16077
+ 13157 16010
+ 5656 16079
= 16080 5658
spec 15776 15156 15783
refl 16078
law 16083
subst 16081 16077 15857 16082 16084
spec 15776 15998 15783
subst 16076 16078 15858 16085 16086
refl 16072
law 16088
subst 16075 16071 15858 16087 16089
spec 15776 15999 15783
subst 16070 16072 15859 16090 16091
refl 16066
law 16093
subst 16069 16065 15859 16092 16094
spec 15800 16000 15801
subst 16064 16066 15860 16095 16096
refl 16060
law 16098
subst 16063 16059 15860 16097 16099
spec 15809 16001 15810
subst 16058 16060 15861 16100 16101
refl 16054
law 16103
subst 16057 16053 15861 16102 16104
spec 15818 16002 15819
subst 16052 16054 15862 16105 16106
refl 16048
law 16108
subst 16051 16047 15862 16107 16109
spec 15818 16003 15819
subst 16046 16048 15863 16110 16111
refl 16042
law 16113
subst 16045 16041 15863 16112 16114
spec 15818 16004 15819
subst 16040 16042 15864 16115 16116
refl 16036
law 16118
subst 16039 16035 15864 16117 16119
spec 15837 16005 15838
subst 16034 16036 15865 16120 16121
refl 16030
law 16123
subst 16033 16029 15865 16122 16124
spec 15837 16006 15838
subst 16028 16030 15866 16125 16126
refl 16024
law 16128
subst 16027 16023 15866 16127 16129
spec 15837 16007 15838
subst 16022 16024 15867 16130 16131
+ 15199 15225
+ 3931 16133
+ 15233 15260
+ 13157 16135
= 16136 13159
= 16135 1
+ 2804 15155
+ 2804 16139
+ 2804 16140
+ 2695 16141
+ 2690 16142
+ 2687 16143
+ 2687 16144
+ 2687 16145
+ 2682 16146
+ 2682 16147
+ 2682 16148
+ 4348 16149
+ 5656 15274
+ 5656 16151
+ 5656 16152
+ 2805 16153
+ 2695 16154
+ 2690 16155
+ 2690 16156
+ 2690 16157
+ 2687 16158
+ 2687 16159
+ 2687 16160
+ 15227 16161
= 16162 1
+ 4348 16148
+ 2682 16164
+ 15227 16160
+ 2687 16166
= 16167 3010
= 16166 1
+ 4348 16147
+ 2682 16170
+ 15227 16159
+ 2687 16172
= 16173 3010
= 16172 1
+ 4348 16146
+ 2682 16176
+ 15227 16158
+ 2687 16178
= 16179 3010
= 16178 1
+ 4348 16145
+ 2687 16182
+ 15227 16157
+ 2690 16184
= 16185 3912
= 16184 1
+ 4348 16144
+ 2687 16188
+ 15227 16156
+ 2690 16190
= 16191 3912
= 16190 1
+ 4348 16143
+ 2687 16194
+ 15227 16155
+ 2690 16196
= 16197 3912
= 16196 1
+ 4348 16142
+ 2690 16200
+ 15227 16154
+ 2695 16202
= 16203 4130
= 16202 1
+ 4348 16141
+ 2695 16206
+ 15227 16153
+ 2805 16208
= 16209 5276
= 16208 1
+ 4348 16140
+ 2804 16212
+ 15227 16152
+ 5656 16214
= 16215 5658
= 16214 1
+ 4348 16139
+ 2804 16218
+ 15227 16151
+ 5656 16220
= 16221 5658
+ 15227 5658
+ 15227 1
+ 5656 16224
= 16223 16225
+ 15146 8
+ 15146 1
+ 5 16228
= 16227 16229
all 16230
spec 34 4348 1313
spec 16231 2804 16232
spec 16226 15155 16233
refl 16219
law 16235
subst 16222 16218 15998 16234 16236
spec 16226 16139 16233
subst 16217 16219 15999 16237 16238
refl 16213
law 16240
subst 16216 16212 15999 16239 16241
spec 16226 16140 16233
subst 16211 16213 16000 16242 16243
refl 16207
law 16245
subst 16210 16206 16000 16244 16246
+ 15227 5276
+ 2805 16224
= 16248 16249
spec 16231 2695 16232
spec 16250 16141 16251
subst 16205 16207 16001 16247 16252
refl 16201
law 16254
subst 16204 16200 16001 16253 16255
+ 15227 4130
+ 2695 16224
= 16257 16258
spec 16231 2690 16232
spec 16259 16142 16260
subst 16199 16201 16002 16256 16261
refl 16195
law 16263
subst 16198 16194 16002 16262 16264
+ 15227 3912
+ 2690 16224
= 16266 16267
spec 16231 2687 16232
spec 16268 16143 16269
subst 16193 16195 16003 16265 16270
refl 16189
law 16272
subst 16192 16188 16003 16271 16273
spec 16268 16144 16269
subst 16187 16189 16004 16274 16275
refl 16183
law 16277
subst 16186 16182 16004 16276 16278
spec 16268 16145 16269
subst 16181 16183 16005 16279 16280
refl 16177
law 16282
subst 16180 16176 16005 16281 16283
+ 15227 3010
+ 2687 16224
= 16285 16286
spec 16231 2682 16232
spec 16287 16146 16288
subst 16175 16177 16006 16284 16289
refl 16171
law 16291
subst 16174 16170 16006 16290 16292
spec 16287 16147 16288
subst 16169 16171 16007 16293 16294
refl 16165
law 16296
subst 16168 16164 16007 16295 16297
spec 16287 16148 16288
subst 16163 16165 16008 16298 16299
+ 15198 15225
+ 4348 16301
+ 15232 15260
+ 15227 16303
= 16304 16224
= 16303 1
+ 2804 15154
+ 2804 16307
+ 2804 16308
+ 2695 16309
+ 2690 16310
+ 2687 16311
+ 2687 16312
+ 2687 16313
+ 2682 16314
+ 2682 16315
+ 2682 16316
+ 4348 16317
+ 5656 15273
+ 5656 16319
+ 5656 16320
+ 2805 16321
+ 2695 16322
+ 2690 16323
+ 2690 16324
+ 2690 16325
+ 2687 16326
+ 2687 16327
+ 2687 16328
+ 15227 16329
= 16330 1
+ 4348 16316
+ 2682 16332
+ 15227 16328
+ 2687 16334
= 16335 3010
= 16334 1
+ 4348 16315
+ 2682 16338
+ 15227 16327
+ 2687 16340
= 16341 3010
= 16340 1
+ 4348 16314
+ 2682 16344
+ 15227 16326
+ 2687 16346
= 16347 3010
= 16346 1
+ 4348 16313
+ 2687 16350
+ 15227 16325
+ 2690 16352
= 16353 3912
= 16352 1
+ 4348 16312
+ 2687 16356
+ 15227 16324
+ 2690 16358
= 16359 3912
= 16358 1
+ 4348 16311
+ 2687 16362
+ 15227 16323
+ 2690 16364
= 16365 3912
= 16364 1
+ 4348 16310
+ 2690 16368
+ 15227 16322
+ 2695 16370
= 16371 4130
= 16370 1
+ 4348 16309
+ 2695 16374
+ 15227 16321
+ 2805 16376
= 16377 5276
= 16376 1
+ 4348 16308
+ 2804 16380
+ 15227 16320
+ 5656 16382
= 16383 5658
= 16382 1
+ 4348 16307
+ 2804 16386
+ 15227 16319
+ 5656 16388
= 16389 5658
spec 16226 15154 16233
refl 16387
law 16392
subst 16390 16386 16139 16391 16393
spec 16226 16307 16233
subst 16385 16387 16140 16394 16395
refl 16381
law 16397
subst 16384 16380 16140 16396 16398
spec 16226 16308 16233
subst 16379 16381 16141 16399 16400
refl 16375
law 16402
subst 16378 16374 16141 16401 16403
spec 16250 16309 16251
subst 16373 16375 16142 16404 16405
refl 16369
law 16407
subst 16372 16368 16142 16406 16408
spec 16259 16310 16260
subst 16367 16369 16143 16409 16410
refl 16363
law 16412
subst 16366 16362 16143 16411 16413
spec 16268 16311 16269
subst 16361 16363 16144 16414 16415
refl 16357
law 16417
subst 16360 16356 16144 16416 16418
spec 16268 16312 16269
subst 16355 16357 16145 16419 16420
refl 16351
law 16422
subst 16354 16350 16145 16421 16423
spec 16268 16313 16269
subst 16349 16351 16146 16424 16425
refl 16345
law 16427
subst 16348 16344 16146 16426 16428
spec 16287 16314 16288
subst 16343 16345 16147 16429 16430
refl 16339
law 16432
subst 16342 16338 16147 16431 16433
spec 16287 16315 16288
subst 16337 16339 16148 16434 16435
refl 16333
law 16437
subst 16336 16332 16148 16436 16438
spec 16287 16316 16288
subst 16331 16333 16149 16439 16440
+ 15197 15225
+ 4348 16442
+ 15231 15260
+ 15227 16444
= 16445 16224
= 16444 1
+ 2804 15153
+ 2804 16448
+ 2804 16449
+ 2695 16450
+ 2690 16451
+ 2687 16452
+ 2687 16453
+ 2687 16454
+ 2682 16455
+ 2682 16456
+ 2682 16457
+ 4348 16458
+ 5656 15272
+ 5656 16460
+ 5656 16461
+ 2805 16462
+ 2695 16463
+ 2690 16464
+ 2690 16465
+ 2690 16466
+ 2687 16467
+ 2687 16468
+ 2687 16469
+ 15227 16470
= 16471 1
+ 4348 16457
+ 2682 16473
+ 15227 16469
+ 2687 16475
= 16476 3010
= 16475 1
+ 4348 16456
+ 2682 16479
+ 15227 16468
+ 2687 16481
= 16482 3010
= 16481 1
+ 4348 16455
+ 2682 16485
+ 15227 16467
+ 2687 16487
= 16488 3010
= 16487 1
+ 4348 16454
+ 2687 16491
+ 15227 16466
+ 2690 16493
= 16494 3912
= 16493 1
+ 4348 16453
+ 2687 16497
+ 15227 16465
+ 2690 16499
= 16500 3912
= 16499 1
+ 4348 16452
+ 2687 16503
+ 15227 16464
+ 2690 16505
= 16506 3912
= 16505 1
+ 4348 16451
+ 2690 16509
+ 15227 16463
+ 2695 16511
= 16512 4130
= 16511 1
+ 4348 16450
+ 2695 16515
+ 15227 16462
+ 2805 16517
= 16518 5276
= 16517 1
+ 4348 16449
+ 2804 16521
+ 15227 16461
+ 5656 16523
= 16524 5658
= 16523 1
+ 4348 16448
+ 2804 16527
+ 15227 16460
+ 5656 16529
= 16530 5658
spec 16226 15153 16233
refl 16528
law 16533
subst 16531 16527 16307 16532 16534
spec 16226 16448 16233
subst 16526 16528 16308 16535 16536
refl 16522
law 16538
subst 16525 16521 16308 16537 16539
spec 16226 16449 16233
subst 16520 16522 16309 16540 16541
refl 16516
law 16543
subst 16519 16515 16309 16542 16544
spec 16250 16450 16251
subst 16514 16516 16310 16545 16546
refl 16510
law 16548
subst 16513 16509 16310 16547 16549
spec 16259 16451 16260
subst 16508 16510 16311 16550 16551
refl 16504
law 16553
subst 16507 16503 16311 16552 16554
spec 16268 16452 16269
subst 16502 16504 16312 16555 16556
refl 16498
law 16558
subst 16501 16497 16312 16557 16559
spec 16268 16453 16269
subst 16496 16498 16313 16560 16561
refl 16492
law 16563
subst 16495 16491 16313 16562 16564
spec 16268 16454 16269
subst 16490 16492 16314 16565 16566
refl 16486
law 16568
subst 16489 16485 16314 16567 16569
spec 16287 16455 16288
subst 16484 16486 16315 16570 16571
refl 16480
law 16573
subst 16483 16479 16315 16572 16574
spec 16287 16456 16288
subst 16478 16480 16316 16575 16576
refl 16474
law 16578
subst 16477 16473 16316 16577 16579
spec 16287 16457 16288
subst 16472 16474 16317 16580 16581
+ 15196 15225
+ 4348 16583
+ 15230 15260
+ 15227 16585
= 16586 16224
= 16585 1
+ 15144 15148
+ 5656 16589
+ 5656 16590
+ 5656 16591
+ 2804 16592
+ 2804 16593
+ 2804 16594
+ 2695 16595
+ 2690 16596
+ 2687 16597
+ 2687 16598
+ 2687 16599
+ 2682 16600
+ 2682 16601
+ 2682 16602
+ 15145 16603
+ 15147 15267
+ 15144 16605
+ 15144 16606
+ 15144 16607
+ 5656 16608
+ 5656 16609
+ 5656 16610
+ 2805 16611
+ 2695 16612
+ 2690 16613
+ 2690 16614
+ 2690 16615
+ 2687 16616
+ 2687 16617
+ 2687 16618
+ 15228 16619
= 16620 1
+ 15145 16602
+ 2682 16622
+ 15228 16618
+ 2687 16624
= 16625 3010
= 16624 1
+ 15145 16601
+ 2682 16628
+ 15228 16617
+ 2687 16630
= 16631 3010
= 16630 1
+ 15145 16600
+ 2682 16634
+ 15228 16616
+ 2687 16636
= 16637 3010
= 16636 1
+ 15145 16599
+ 2687 16640
+ 15228 16615
+ 2690 16642
= 16643 3912
= 16642 1
+ 15145 16598
+ 2687 16646
+ 15228 16614
+ 2690 16648
= 16649 3912
= 16648 1
+ 15145 16597
+ 2687 16652
+ 15228 16613
+ 2690 16654
= 16655 3912
= 16654 1
+ 15145 16596
+ 2690 16658
+ 15228 16612
+ 2695 16660
= 16661 4130
= 16660 1
+ 15145 16595
+ 2695 16664
+ 15228 16611
+ 2805 16666
= 16667 5276
= 16666 1
+ 15145 16594
+ 2804 16670
+ 15228 16610
+ 5656 16672
= 16673 5658
= 16672 1
+ 15145 16593
+ 2804 16676
+ 15228 16609
+ 5656 16678
= 16679 5658
= 16678 1
+ 15145 16592
+ 2804 16682
+ 15228 16608
+ 5656 16684
= 16685 5658
= 16684 1
+ 15145 16591
+ 5656 16688
+ 15228 16607
+ 15144 16690
+ 15144 1
= 16691 16692
= 16690 1
+ 15145 16590
+ 5656 16695
+ 15228 16606
+ 15144 16697
= 16698 16692
= 16697 1
+ 15145 16589
+ 5656 16701
+ 15228 16605
+ 15144 16703
= 16704 16692
+ 15147 1
+ 15228 16706
+ 15228 1
+ 15147 16708
= 16707 16709
* 963 4135
+ 16711 8
+ 16711 1
+ 5 16713
= 16712 16714
all 16715
spec 34 15145 1313
spec 16716 15144 16717
spec 16710 15148 16718
refl 16702
law 16720
subst 16705 16701 15150 16719 16721
+ 15228 16692
+ 15144 16708
= 16723 16724
spec 16716 5656 16717
spec 16725 16589 16726
subst 16700 16702 15151 16722 16727
refl 16696
law 16729
subst 16699 16695 15151 16728 16730
spec 16725 16590 16726
subst 16694 16696 15152 16731 16732
refl 16689
law 16734
subst 16693 16688 15152 16733 16735
spec 16725 16591 16726
subst 16687 16689 15153 16736 16737
refl 16683
law 16739
subst 16686 16682 15153 16738 16740
+ 15228 5658
+ 5656 16708
= 16742 16743
spec 16716 2804 16717
spec 16744 16592 16745
subst 16681 16683 16448 16741 16746
refl 16677
law 16748
subst 16680 16676 16448 16747 16749
spec 16744 16593 16745
subst 16675 16677 16449 16750 16751
refl 16671
law 16753
subst 16674 16670 16449 16752 16754
spec 16744 16594 16745
subst 16669 16671 16450 16755 16756
refl 16665
law 16758
subst 16668 16664 16450 16757 16759
+ 15228 5276
+ 2805 16708
= 16761 16762
spec 16716 2695 16717
spec 16763 16595 16764
subst 16663 16665 16451 16760 16765
refl 16659
law 16767
subst 16662 16658 16451 16766 16768
+ 15228 4130
+ 2695 16708
= 16770 16771
spec 16716 2690 16717
spec 16772 16596 16773
subst 16657 16659 16452 16769 16774
refl 16653
law 16776
subst 16656 16652 16452 16775 16777
+ 15228 3912
+ 2690 16708
= 16779 16780
spec 16716 2687 16717
spec 16781 16597 16782
subst 16651 16653 16453 16778 16783
refl 16647
law 16785
subst 16650 16646 16453 16784 16786
spec 16781 16598 16782
subst 16645 16647 16454 16787 16788
refl 16641
law 16790
subst 16644 16640 16454 16789 16791
spec 16781 16599 16782
subst 16639 16641 16455 16792 16793
refl 16635
law 16795
subst 16638 16634 16455 16794 16796
+ 15228 3010
+ 2687 16708
= 16798 16799
spec 16716 2682 16717
spec 16800 16600 16801
subst 16633 16635 16456 16797 16802
refl 16629
law 16804
subst 16632 16628 16456 16803 16805
spec 16800 16601 16801
subst 16627 16629 16457 16806 16807
refl 16623
law 16809
subst 16626 16622 16457 16808 16810
spec 16800 16602 16801
subst 16621 16623 16458 16811 16812
+ 15146 15225
+ 15145 16814
+ 15229 15260
+ 15228 16816
= 16817 16708
= 16816 1
+ 15146 15224
+ 2682 16820
+ 15229 15259
+ 2687 16822
= 16823 3010
= 16822 1
+ 15146 15223
+ 2682 16826
+ 15229 15258
+ 2687 16828
= 16829 3010
= 16828 1
+ 15146 15222
+ 2682 16832
+ 15229 15257
+ 2687 16834
= 16835 3010
= 16834 1
+ 15146 15221
+ 2687 16838
+ 15229 15256
+ 2690 16840
= 16841 3912
= 16840 1
+ 15146 15220
+ 2687 16844
+ 15229 15255
+ 2690 16846
= 16847 3912
= 16846 1
+ 15146 15219
+ 2687 16850
+ 15229 15254
+ 2690 16852
= 16853 3912
= 16852 1
+ 15146 15218
+ 2690 16856
+ 15229 15253
+ 2695 16858
= 16859 4130
= 16858 1
+ 15146 15217
+ 2695 16862
+ 15229 15252
+ 2805 16864
= 16865 5276
= 16864 1
+ 15146 15216
+ 2804 16868
+ 15229 15251
+ 5656 16870
= 16871 5658
= 16870 1
+ 15146 15215
+ 2804 16874
+ 15229 15250
+ 5656 16876
= 16877 5658
= 16876 1
+ 15146 15214
+ 2804 16880
+ 15229 15249
+ 5656 16882
= 16883 5658
= 16882 1
+ 15146 15213
+ 5656 16886
+ 15229 15248
+ 15144 16888
= 16889 16692
= 16888 1
+ 15146 15212
+ 5656 16892
+ 15229 15247
+ 15144 16894
= 16895 16692
= 16894 1
+ 15146 15211
+ 5656 16898
+ 15229 15246
+ 15144 16900
= 16901 16692
+ 15229 16706
+ 15229 1
+ 15147 16904
= 16903 16905
* 961 2645
+ 16907 8
+ 16907 1
+ 5 16909
= 16908 16910
all 16911
spec 34 15146 1313
spec 16912 15144 16913
spec 16906 15147 16914
refl 16899
law 16916
subst 16902 16898 16589 16915 16917
+ 15229 16692
+ 15144 16904
= 16919 16920
spec 16912 5656 16913
spec 16921 15211 16922
subst 16897 16899 16590 16918 16923
refl 16893
law 16925
subst 16896 16892 16590 16924 16926
spec 16921 15212 16922
subst 16891 16893 16591 16927 16928
refl 16887
law 16930
subst 16890 16886 16591 16929 16931
spec 16921 15213 16922
subst 16885 16887 16592 16932 16933
refl 16881
law 16935
subst 16884 16880 16592 16934 16936
+ 15229 5658
+ 5656 16904
= 16938 16939
spec 16912 2804 16913
spec 16940 15214 16941
subst 16879 16881 16593 16937 16942
refl 16875
law 16944
subst 16878 16874 16593 16943 16945
spec 16940 15215 16941
subst 16873 16875 16594 16946 16947
refl 16869
law 16949
subst 16872 16868 16594 16948 16950
spec 16940 15216 16941
subst 16867 16869 16595 16951 16952
refl 16863
law 16954
subst 16866 16862 16595 16953 16955
+ 15229 5276
+ 2805 16904
= 16957 16958
spec 16912 2695 16913
spec 16959 15217 16960
subst 16861 16863 16596 16956 16961
refl 16857
law 16963
subst 16860 16856 16596 16962 16964
+ 15229 4130
+ 2695 16904
= 16966 16967
spec 16912 2690 16913
spec 16968 15218 16969
subst 16855 16857 16597 16965 16970
refl 16851
law 16972
subst 16854 16850 16597 16971 16973
+ 15229 3912
+ 2690 16904
= 16975 16976
spec 16912 2687 16913
spec 16977 15219 16978
subst 16849 16851 16598 16974 16979
refl 16845
law 16981
subst 16848 16844 16598 16980 16982
spec 16977 15220 16978
subst 16843 16845 16599 16983 16984
refl 16839
law 16986
subst 16842 16838 16599 16985 16987
spec 16977 15221 16978
subst 16837 16839 16600 16988 16989
refl 16833
law 16991
subst 16836 16832 16600 16990 16992
+ 15229 3010
+ 2687 16904
= 16994 16995
spec 16912 2682 16913
spec 16996 15222 16997
subst 16831 16833 16601 16993 16998
refl 16827
law 17000
subst 16830 16826 16601 16999 17001
spec 16996 15223 16997
subst 16825 16827 16602 17002 17003
refl 16821
law 17005
subst 16824 16820 16602 17004 17006
spec 16996 15224 16997
subst 16819 16821 16603 17007 17008
refl 16815
law 17010
subst 16818 16814 16603 17009 17011
+ 15230 1
+ 15228 16904
= 17013 17014
+ 16711 5
+ 17016 1
= 17017 16712
all 17018
spec 23 15145 1313
spec 17019 15146 17020
spec 17015 15225 17021
subst 16588 16815 16604 17012 17022
subst 16588 16604 16458 16813 17023
refl 16584
law 17025
subst 16587 16583 16458 17024 17026
+ 15231 1
+ 15227 17013
= 17028 17029
+ 15146 5
+ 17031 1
= 17032 16227
all 17033
spec 23 4348 1313
spec 17034 15196 17035
spec 17030 15225 17036
subst 16447 16584 16459 17027 17037
subst 16447 16459 16317 16582 17038
refl 16443
law 17040
subst 16446 16442 16317 17039 17041
+ 15232 1
+ 15227 17028
= 17043 17044
spec 17034 15197 17035
spec 17045 15225 17046
subst 16306 16443 16318 17042 17047
subst 16306 16318 16149 16441 17048
refl 16302
law 17050
subst 16305 16301 16149 17049 17051
+ 15233 1
+ 15227 17043
= 17053 17054
spec 17034 15198 17035
spec 17055 15225 17056
subst 16138 16302 16150 17052 17057
subst 16138 16150 16008 16300 17058
refl 16134
law 17060
subst 16137 16133 16008 17059 17061
+ 15234 1
+ 13157 17053
= 17063 17064
+ 15145 5
+ 17066 1
= 17067 15777
all 17068
spec 23 3931 1313
spec 17069 15199 17070
spec 17065 15225 17071
subst 15997 16134 16009 17062 17072
subst 15997 16009 15867 16132 17073
refl 15993
law 17075
subst 15996 15992 15867 17074 17076
+ 15235 1
+ 13157 17063
= 17078 17079
spec 17069 15200 17070
spec 17080 15225 17081
subst 15856 15993 15868 17077 17082
subst 15856 15868 15700 15991 17083
refl 15852
law 17085
subst 15855 15851 15700 17084 17086
+ 15236 1
+ 13157 17078
= 17088 17089
spec 17069 15201 17070
spec 17090 15225 17091
subst 15689 15852 15701 17087 17092
subst 15689 15701 15607 15850 17093
refl 15685
law 17095
subst 15688 15684 15607 17094 17096
+ 15237 1
+ 2788 17088
= 17098 17099
+ 4536 5
+ 17101 1
= 17102 4537
all 17103
spec 23 2694 1313
spec 17104 15202 17105
spec 17100 15225 17106
subst 15600 15685 15608 17097 17107
subst 15600 15608 15518 15683 17108
refl 15596
law 17110
subst 15599 15595 15518 17109 17111
+ 15238 1
+ 2786 17098
= 17113 17114
spec 4663 15203 4664
spec 17115 15225 17116
subst 15511 15596 15519 17112 17117
subst 15511 15519 15477 15594 17118
refl 15507
law 17120
subst 15510 15506 15477 17119 17121
+ 15239 1
+ 2784 17113
= 17123 17124
spec 4693 15204 4694
spec 17125 15225 17126
subst 15474 15507 15478 17122 17127
subst 15474 15478 15440 15505 17128
refl 15470
law 17130
subst 15473 15469 15440 17129 17131
+ 15240 1
+ 2784 17123
= 17133 17134
spec 4693 15205 4694
spec 17135 15225 17136
subst 15437 15470 15441 17132 17137
subst 15437 15441 15403 15468 17138
refl 15433
law 17140
subst 15436 15432 15403 17139 17141
+ 15241 1
+ 2784 17133
= 17143 17144
spec 4693 15206 4694
spec 17145 15225 17146
subst 15400 15433 15404 17142 17147
subst 15400 15404 15366 15431 17148
refl 15396
law 17150
subst 15399 15395 15366 17149 17151
+ 15242 1
+ 2782 17143
= 17153 17154
spec 4763 15207 4764
spec 17155 15225 17156
subst 15363 15396 15367 17152 17157
subst 15363 15367 15329 15394 17158
refl 15359
law 17160
subst 15362 15358 15329 17159 17161
+ 15243 1
+ 2782 17153
= 17163 17164
spec 4763 15208 4764
spec 17165 15225 17166
subst 15326 15359 15330 17162 17167
subst 15326 15330 15265 15357 17168
refl 15322
law 17170
subst 15325 15321 15265 17169 17171
+ 15244 1
+ 2782 17163
= 17173 17174
spec 4763 15209 4764
spec 17175 15225 17176
subst 15262 15322 15266 17172 17177
subst 15262 15266 15178 15320 17178
+ 15210 1011
+ 15244 15192
= 17181 17173
= 15192 1
+ 15217 4834
+ 15252 4849
= 17185 1
+ 2695 15216
+ 2690 17187
+ 2687 17188
+ 2687 17189
+ 2687 17190
+ 2682 17191
+ 2682 17192
+ 2682 17193
+ 2804 17194
+ 2805 15251
+ 2695 17196
+ 2690 17197
+ 2690 17198
+ 2690 17199
+ 2687 17200
+ 2687 17201
+ 2687 17202
+ 5656 17203
= 17204 1
+ 2804 17193
+ 2682 17206
+ 5656 17202
+ 2687 17208
= 17209 3010
= 17208 1
+ 2804 17192
+ 2682 17212
+ 5656 17201
+ 2687 17214
= 17215 3010
= 17214 1
+ 2804 17191
+ 2682 17218
+ 5656 17200
+ 2687 17220
= 17221 3010
= 17220 1
+ 2804 17190
+ 2687 17224
+ 5656 17199
+ 2690 17226
= 17227 3912
= 17226 1
+ 2804 17189
+ 2687 17230
+ 5656 17198
+ 2690 17232
= 17233 3912
= 17232 1
+ 2804 17188
+ 2687 17236
+ 5656 17197
+ 2690 17238
= 17239 3912
= 17238 1
+ 2804 17187
+ 2690 17242
+ 5656 17196
+ 2695 17244
= 17245 4130
+ 5656 5276
+ 2805 5658
= 17247 17248
+ 15144 8
+ 5 16692
= 17250 17251
all 17252
spec 34 2804 1313
spec 17253 2695 17254
spec 17249 15216 17255
refl 17243
law 17257
subst 17246 17242 15218 17256 17258
+ 5656 4130
+ 2695 5658
= 17260 17261
spec 17253 2690 17254
spec 17262 17187 17263
subst 17241 17243 15219 17259 17264
refl 17237
law 17266
subst 17240 17236 15219 17265 17267
+ 5656 3912
+ 2690 5658
= 17269 17270
spec 17253 2687 17254
spec 17271 17188 17272
subst 17235 17237 15220 17268 17273
refl 17231
law 17275
subst 17234 17230 15220 17274 17276
spec 17271 17189 17272
subst 17229 17231 15221 17277 17278
refl 17225
law 17280
subst 17228 17224 15221 17279 17281
spec 17271 17190 17272
subst 17223 17225 15222 17282 17283
refl 17219
law 17285
subst 17222 17218 15222 17284 17286
+ 5656 3010
+ 2687 5658
= 17288 17289
spec 17253 2682 17254
spec 17290 17191 17291
subst 17217 17219 15223 17287 17292
refl 17213
law 17294
subst 17216 17212 15223 17293 17295
spec 17290 17192 17291
subst 17211 17213 15224 17296 17297
refl 17207
law 17299
subst 17210 17206 15224 17298 17300
spec 17290 17193 17291
subst 17205 17207 15225 17301 17302
+ 15216 4834
+ 2804 17304
+ 15251 4849
+ 5656 17306
= 17307 5658
= 17306 1
+ 2695 15215
+ 2690 17310
+ 2687 17311
+ 2687 17312
+ 2687 17313
+ 2682 17314
+ 2682 17315
+ 2682 17316
+ 2804 17317
+ 2805 15250
+ 2695 17319
+ 2690 17320
+ 2690 17321
+ 2690 17322
+ 2687 17323
+ 2687 17324
+ 2687 17325
+ 5656 17326
= 17327 1
+ 2804 17316
+ 2682 17329
+ 5656 17325
+ 2687 17331
= 17332 3010
= 17331 1
+ 2804 17315
+ 2682 17335
+ 5656 17324
+ 2687 17337
= 17338 3010
= 17337 1
+ 2804 17314
+ 2682 17341
+ 5656 17323
+ 2687 17343
= 17344 3010
= 17343 1
+ 2804 17313
+ 2687 17347
+ 5656 17322
+ 2690 17349
= 17350 3912
= 17349 1
+ 2804 17312
+ 2687 17353
+ 5656 17321
+ 2690 17355
= 17356 3912
= 17355 1
+ 2804 17311
+ 2687 17359
+ 5656 17320
+ 2690 17361
= 17362 3912
= 17361 1
+ 2804 17310
+ 2690 17365
+ 5656 17319
+ 2695 17367
= 17368 4130
spec 17249 15215 17255
refl 17366
law 17371
subst 17369 17365 17187 17370 17372
spec 17262 17310 17263
subst 17364 17366 17188 17373 17374
refl 17360
law 17376
subst 17363 17359 17188 17375 17377
spec 17271 17311 17272
subst 17358 17360 17189 17378 17379
refl 17354
law 17381
subst 17357 17353 17189 17380 17382
spec 17271 17312 17272
subst 17352 17354 17190 17383 17384
refl 17348
law 17386
subst 17351 17347 17190 17385 17387
spec 17271 17313 17272
subst 17346 17348 17191 17388 17389
refl 17342
law 17391
subst 17345 17341 17191 17390 17392
spec 17290 17314 17291
subst 17340 17342 17192 17393 17394
refl 17336
law 17396
subst 17339 17335 17192 17395 17397
spec 17290 17315 17291
subst 17334 17336 17193 17398 17399
refl 17330
law 17401
subst 17333 17329 17193 17400 17402
spec 17290 17316 17291
subst 17328 17330 17194 17403 17404
+ 15215 4834
+ 2804 17406
+ 15250 4849
+ 5656 17408
= 17409 5658
= 17408 1
+ 2695 15214
+ 2690 17412
+ 2687 17413
+ 2687 17414
+ 2687 17415
+ 2682 17416
+ 2682 17417
+ 2682 17418
+ 2804 17419
+ 2805 15249
+ 2695 17421
+ 2690 17422
+ 2690 17423
+ 2690 17424
+ 2687 17425
+ 2687 17426
+ 2687 17427
+ 5656 17428
= 17429 1
+ 2804 17418
+ 2682 17431
+ 5656 17427
+ 2687 17433
= 17434 3010
= 17433 1
+ 2804 17417
+ 2682 17437
+ 5656 17426
+ 2687 17439
= 17440 3010
= 17439 1
+ 2804 17416
+ 2682 17443
+ 5656 17425
+ 2687 17445
= 17446 3010
= 17445 1
+ 2804 17415
+ 2687 17449
+ 5656 17424
+ 2690 17451
= 17452 3912
= 17451 1
+ 2804 17414
+ 2687 17455
+ 5656 17423
+ 2690 17457
= 17458 3912
= 17457 1
+ 2804 17413
+ 2687 17461
+ 5656 17422
+ 2690 17463
= 17464 3912
= 17463 1
+ 2804 17412
+ 2690 17467
+ 5656 17421
+ 2695 17469
= 17470 4130
spec 17249 15214 17255
refl 17468
law 17473
subst 17471 17467 17310 17472 17474
spec 17262 17412 17263
subst 17466 17468 17311 17475 17476
refl 17462
law 17478
subst 17465 17461 17311 17477 17479
spec 17271 17413 17272
subst 17460 17462 17312 17480 17481
refl 17456
law 17483
subst 17459 17455 17312 17482 17484
spec 17271 17414 17272
subst 17454 17456 17313 17485 17486
refl 17450
law 17488
subst 17453 17449 17313 17487 17489
spec 17271 17415 17272
subst 17448 17450 17314 17490 17491
refl 17444
law 17493
subst 17447 17443 17314 17492 17494
spec 17290 17416 17291
subst 17442 17444 17315 17495 17496
refl 17438
law 17498
subst 17441 17437 17315 17497 17499
spec 17290 17417 17291
subst 17436 17438 17316 17500 17501
refl 17432
law 17503
subst 17435 17431 17316 17502 17504
spec 17290 17418 17291
subst 17430 17432 17317 17505 17506
+ 15214 4834
+ 2804 17508
+ 15249 4849
+ 5656 17510
= 17511 5658
= 17510 1
+ 2695 15213
+ 2690 17514
+ 2687 17515
+ 2687 17516
+ 2687 17517
+ 2682 17518
+ 2682 17519
+ 2682 17520
+ 5656 17521
+ 2805 15248
+ 2695 17523
+ 2690 17524
+ 2690 17525
+ 2690 17526
+ 2687 17527
+ 2687 17528
+ 2687 17529
+ 15144 17530
= 17531 1
+ 5656 17520
+ 2682 17533
+ 15144 17529
+ 2687 17535
= 17536 3010
= 17535 1
+ 5656 17519
+ 2682 17539
+ 15144 17528
+ 2687 17541
= 17542 3010
= 17541 1
+ 5656 17518
+ 2682 17545
+ 15144 17527
+ 2687 17547
= 17548 3010
= 17547 1
+ 5656 17517
+ 2687 17551
+ 15144 17526
+ 2690 17553
= 17554 3912
= 17553 1
+ 5656 17516
+ 2687 17557
+ 15144 17525
+ 2690 17559
= 17560 3912
= 17559 1
+ 5656 17515
+ 2687 17563
+ 15144 17524
+ 2690 17565
= 17566 3912
= 17565 1
+ 5656 17514
+ 2690 17569
+ 15144 17523
+ 2695 17571
= 17572 4130
+ 15144 5276
+ 2805 16692
= 17574 17575
+ 15147 8
+ 5 16706
= 17577 17578
all 17579
spec 34 5656 1313
spec 17580 2695 17581
spec 17576 15213 17582
refl 17570
law 17584
subst 17573 17569 17412 17583 17585
+ 15144 4130
+ 2695 16692
= 17587 17588
spec 17580 2690 17581
spec 17589 17514 17590
subst 17568 17570 17413 17586 17591
refl 17564
law 17593
subst 17567 17563 17413 17592 17594
+ 15144 3912
+ 2690 16692
= 17596 17597
spec 17580 2687 17581
spec 17598 17515 17599
subst 17562 17564 17414 17595 17600
refl 17558
law 17602
subst 17561 17557 17414 17601 17603
spec 17598 17516 17599
subst 17556 17558 17415 17604 17605
refl 17552
law 17607
subst 17555 17551 17415 17606 17608
spec 17598 17517 17599
subst 17550 17552 17416 17609 17610
refl 17546
law 17612
subst 17549 17545 17416 17611 17613
+ 15144 3010
+ 2687 16692
= 17615 17616
spec 17580 2682 17581
spec 17617 17518 17618
subst 17544 17546 17417 17614 17619
refl 17540
law 17621
subst 17543 17539 17417 17620 17622
spec 17617 17519 17618
subst 17538 17540 17418 17623 17624
refl 17534
law 17626
subst 17537 17533 17418 17625 17627
spec 17617 17520 17618
subst 17532 17534 17419 17628 17629
+ 15213 4834
+ 5656 17631
+ 15248 4849
+ 15144 17633
= 17634 16692
= 17633 1
+ 2695 15212
+ 2690 17637
+ 2687 17638
+ 2687 17639
+ 2687 17640
+ 2682 17641
+ 2682 17642
+ 2682 17643
+ 5656 17644
+ 2805 15247
+ 2695 17646
+ 2690 17647
+ 2690 17648
+ 2690 17649
+ 2687 17650
+ 2687 17651
+ 2687 17652
+ 15144 17653
= 17654 1
+ 5656 17643
+ 2682 17656
+ 15144 17652
+ 2687 17658
= 17659 3010
= 17658 1
+ 5656 17642
+ 2682 17662
+ 15144 17651
+ 2687 17664
= 17665 3010
= 17664 1
+ 5656 17641
+ 2682 17668
+ 15144 17650
+ 2687 17670
= 17671 3010
= 17670 1
+ 5656 17640
+ 2687 17674
+ 15144 17649
+ 2690 17676
= 17677 3912
= 17676 1
+ 5656 17639
+ 2687 17680
+ 15144 17648
+ 2690 17682
= 17683 3912
= 17682 1
+ 5656 17638
+ 2687 17686
+ 15144 17647
+ 2690 17688
= 17689 3912
= 17688 1
+ 5656 17637
+ 2690 17692
+ 15144 17646
+ 2695 17694
= 17695 4130
spec 17576 15212 17582
refl 17693
law 17698
subst 17696 17692 17514 17697 17699
spec 17589 17637 17590
subst 17691 17693 17515 17700 17701
refl 17687
law 17703
subst 17690 17686 17515 17702 17704
spec 17598 17638 17599
subst 17685 17687 17516 17705 17706
refl 17681
law 17708
subst 17684 17680 17516 17707 17709
spec 17598 17639 17599
subst 17679 17681 17517 17710 17711
refl 17675
law 17713
subst 17678 17674 17517 17712 17714
spec 17598 17640 17599
subst 17673 17675 17518 17715 17716
refl 17669
law 17718
subst 17672 17668 17518 17717 17719
spec 17617 17641 17618
subst 17667 17669 17519 17720 17721
refl 17663
law 17723
subst 17666 17662 17519 17722 17724
spec 17617 17642 17618
subst 17661 17663 17520 17725 17726
refl 17657
law 17728
subst 17660 17656 17520 17727 17729
spec 17617 17643 17618
subst 17655 17657 17521 17730 17731
+ 15212 4834
+ 5656 17733
+ 15247 4849
+ 15144 17735
= 17736 16692
= 17735 1
+ 2695 15211
+ 2690 17739
+ 2687 17740
+ 2687 17741
+ 2687 17742
+ 2682 17743
+ 2682 17744
+ 2682 17745
+ 5656 17746
+ 2805 15246
+ 2695 17748
+ 2690 17749
+ 2690 17750
+ 2690 17751
+ 2687 17752
+ 2687 17753
+ 2687 17754
+ 15144 17755
= 17756 1
+ 5656 17745
+ 2682 17758
+ 15144 17754
+ 2687 17760
= 17761 3010
= 17760 1
+ 5656 17744
+ 2682 17764
+ 15144 17753
+ 2687 17766
= 17767 3010
= 17766 1
+ 5656 17743
+ 2682 17770
+ 15144 17752
+ 2687 17772
= 17773 3010
= 17772 1
+ 5656 17742
+ 2687 17776
+ 15144 17751
+ 2690 17778
= 17779 3912
= 17778 1
+ 5656 17741
+ 2687 17782
+ 15144 17750
+ 2690 17784
= 17785 3912
= 17784 1
+ 5656 17740
+ 2687 17788
+ 15144 17749
+ 2690 17790
= 17791 3912
= 17790 1
+ 5656 17739
+ 2690 17794
+ 15144 17748
+ 2695 17796
= 17797 4130
spec 17576 15211 17582
refl 17795
law 17800
subst 17798 17794 17637 17799 17801
spec 17589 17739 17590
subst 17793 17795 17638 17802 17803
refl 17789
law 17805
subst 17792 17788 17638 17804 17806
spec 17598 17740 17599
subst 17787 17789 17639 17807 17808
refl 17783
law 17810
subst 17786 17782 17639 17809 17811
spec 17598 17741 17599
subst 17781 17783 17640 17812 17813
refl 17777
law 17815
subst 17780 17776 17640 17814 17816
spec 17598 17742 17599
subst 17775 17777 17641 17817 17818
refl 17771
law 17820
subst 17774 17770 17641 17819 17821
spec 17617 17743 17618
subst 17769 17771 17642 17822 17823
refl 17765
law 17825
subst 17768 17764 17642 17824 17826
spec 17617 17744 17618
subst 17763 17765 17643 17827 17828
refl 17759
law 17830
subst 17762 17758 17643 17829 17831
spec 17617 17745 17618
subst 17757 17759 17644 17832 17833
+ 15211 4834
+ 5656 17835
+ 15246 4849
+ 15144 17837
= 17838 16692
= 17837 1
+ 2695 15147
+ 2690 17841
+ 2687 17842
+ 2687 17843
+ 2687 17844
+ 2682 17845
+ 2682 17846
+ 2682 17847
+ 15144 17848
+ 2805 15245
+ 2695 17850
+ 2690 17851
+ 2690 17852
+ 2690 17853
+ 2687 17854
+ 2687 17855
+ 2687 17856
+ 15147 17857
= 17858 1
+ 15144 17847
+ 2682 17860
+ 15147 17856
+ 2687 17862
= 17863 3010
= 17862 1
+ 15144 17846
+ 2682 17866
+ 15147 17855
+ 2687 17868
= 17869 3010
= 17868 1
+ 15144 17845
+ 2682 17872
+ 15147 17854
+ 2687 17874
= 17875 3010
= 17874 1
+ 15144 17844
+ 2687 17878
+ 15147 17853
+ 2690 17880
= 17881 3912
= 17880 1
+ 15144 17843
+ 2687 17884
+ 15147 17852
+ 2690 17886
= 17887 3912
= 17886 1
+ 15144 17842
+ 2687 17890
+ 15147 17851
+ 2690 17892
= 17893 3912
= 17892 1
+ 15144 17841
+ 2690 17896
+ 15147 17850
+ 2695 17898
= 17899 4130
+ 15147 5276
+ 2805 16706
= 17901 17902
+ 15245 8
+ 15245 1
+ 5 17905
= 17904 17906
all 17907
spec 34 15144 1313
spec 17908 2695 17909
spec 17903 15147 17910
refl 17897
law 17912
subst 17900 17896 17739 17911 17913
+ 15147 4130
+ 2695 16706
= 17915 17916
spec 17908 2690 17909
spec 17917 17841 17918
subst 17895 17897 17740 17914 17919
refl 17891
law 17921
subst 17894 17890 17740 17920 17922
+ 15147 3912
+ 2690 16706
= 17924 17925
spec 17908 2687 17909
spec 17926 17842 17927
subst 17889 17891 17741 17923 17928
refl 17885
law 17930
subst 17888 17884 17741 17929 17931
spec 17926 17843 17927
subst 17883 17885 17742 17932 17933
refl 17879
law 17935
subst 17882 17878 17742 17934 17936
spec 17926 17844 17927
subst 17877 17879 17743 17937 17938
refl 17873
law 17940
subst 17876 17872 17743 17939 17941
+ 15147 3010
+ 2687 16706
= 17943 17944
spec 17908 2682 17909
spec 17945 17845 17946
subst 17871 17873 17744 17942 17947
refl 17867
law 17949
subst 17870 17866 17744 17948 17950
spec 17945 17846 17946
subst 17865 17867 17745 17951 17952
refl 17861
law 17954
subst 17864 17860 17745 17953 17955
spec 17945 17847 17946
subst 17859 17861 17746 17956 17957
+ 15147 4834
+ 15144 17959
+ 15245 4849
+ 15147 17961
= 17962 16706
= 17961 1
+ 15147 4833
+ 2682 17965
+ 15245 4848
+ 2687 17967
= 17968 3010
= 17967 1
+ 15147 4832
+ 2682 17971
+ 15245 4847
+ 2687 17973
= 17974 3010
= 17973 1
+ 15147 4831
+ 2682 17977
+ 15245 4846
+ 2687 17979
= 17980 3010
= 17979 1
+ 15147 4830
+ 2687 17983
+ 15245 4845
+ 2690 17985
= 17986 3912
= 17985 1
+ 15147 4829
+ 2687 17989
+ 15245 4844
+ 2690 17991
= 17992 3912
= 17991 1
+ 15147 4828
+ 2687 17995
+ 15245 4843
+ 2690 17997
= 17998 3912
= 17997 1
+ 15147 2695
+ 2690 18001
+ 15245 2805
+ 2695 18003
= 18004 4130
+ 1 15245
= 17905 18006
spec 15 15147 1313
spec 18007 2695 18008
refl 18002
law 18010
subst 18005 18001 17841 18009 18011
+ 15245 4130
+ 2695 17905
= 18013 18014
* 961 4135
+ 18016 8
+ 18016 1
+ 5 18018
= 18017 18019
all 18020
spec 34 15147 1313
spec 18021 2690 18022
spec 18015 2695 18023
subst 18000 18002 17842 18012 18024
refl 17996
law 18026
subst 17999 17995 17842 18025 18027
+ 15245 3912
+ 2690 17905
= 18029 18030
spec 18021 2687 18022
spec 18031 4828 18032
subst 17994 17996 17843 18028 18033
refl 17990
law 18035
subst 17993 17989 17843 18034 18036
spec 18031 4829 18032
subst 17988 17990 17844 18037 18038
refl 17984
law 18040
subst 17987 17983 17844 18039 18041
spec 18031 4830 18032
subst 17982 17984 17845 18042 18043
refl 17978
law 18045
subst 17981 17977 17845 18044 18046
+ 15245 3010
+ 2687 17905
= 18048 18049
spec 18021 2682 18022
spec 18050 4831 18051
subst 17976 17978 17846 18047 18052
refl 17972
law 18054
subst 17975 17971 17846 18053 18055
spec 18050 4832 18051
subst 17970 17972 17847 18056 18057
refl 17966
law 18059
subst 17969 17965 17847 18058 18060
spec 18050 4833 18051
subst 17964 17966 17848 18061 18062
refl 17960
law 18064
subst 17963 17959 17848 18063 18065
+ 15246 1
+ 15147 17905
= 18067 18068
+ 15245 5
+ 18070 1
= 18071 17904
all 18072
spec 23 15144 1313
spec 18073 15147 18074
spec 18069 4834 18075
subst 17840 17960 17849 18066 18076
subst 17840 17849 17746 17958 18077
refl 17836
law 18079
subst 17839 17835 17746 18078 18080
+ 15247 1
+ 15144 18067
= 18082 18083
+ 15147 5
+ 18085 1
= 18086 17577
all 18087
spec 23 5656 1313
spec 18088 15211 18089
spec 18084 4834 18090
subst 17738 17836 17747 18081 18091
subst 17738 17747 17644 17834 18092
refl 17734
law 18094
subst 17737 17733 17644 18093 18095
+ 15248 1
+ 15144 18082
= 18097 18098
spec 18088 15212 18089
spec 18099 4834 18100
subst 17636 17734 17645 18096 18101
subst 17636 17645 17521 17732 18102
refl 17632
law 18104
subst 17635 17631 17521 18103 18105
+ 15249 1
+ 15144 18097
= 18107 18108
spec 18088 15213 18089
spec 18109 4834 18110
subst 17513 17632 17522 18106 18111
subst 17513 17522 17419 17630 18112
refl 17509
law 18114
subst 17512 17508 17419 18113 18115
+ 15250 1
+ 5656 18107
= 18117 18118
+ 15144 5
+ 18120 1
= 18121 17250
all 18122
spec 23 2804 1313
spec 18123 15214 18124
spec 18119 4834 18125
subst 17411 17509 17420 18116 18126
subst 17411 17420 17317 17507 18127
refl 17407
law 18129
subst 17410 17406 17317 18128 18130
+ 15251 1
+ 5656 18117
= 18132 18133
spec 18123 15215 18124
spec 18134 4834 18135
subst 17309 17407 17318 18131 18136
subst 17309 17318 17194 17405 18137
refl 17305
law 18139
subst 17308 17304 17194 18138 18140
+ 15252 1
+ 5656 18132
= 18142 18143
spec 18123 15216 18124
spec 18144 4834 18145
subst 17186 17305 17195 18141 18146
subst 17186 17195 15225 17303 18147
+ 15217 1010
+ 15252 2739
= 18150 18142
refl 18149
law 18152
subst 18151 1010 4834 6764 18153
+ 1 2739
= 15192 18155
= 15191 1
+ 5656 5656
+ 5656 18158
+ 2804 18159
+ 2804 18160
+ 2804 18161
+ 15211 18162
+ 15144 15144
+ 15144 18164
+ 5656 18165
+ 5656 18166
+ 5656 18167
+ 15246 18168
= 18169 1
+ 5656 15147
+ 5656 18171
+ 5656 18172
+ 2804 18173
+ 2804 18174
+ 2804 18175
+ 15144 18176
+ 15144 15245
+ 15144 18178
+ 15144 18179
+ 5656 18180
+ 5656 18181
+ 5656 18182
+ 15147 18183
= 18184 1
+ 15144 18175
+ 2804 18186
+ 15147 18182
+ 5656 18188
= 18189 5658
= 18188 1
+ 15144 18174
+ 2804 18192
+ 15147 18181
+ 5656 18194
= 18195 5658
= 18194 1
+ 15144 18173
+ 2804 18198
+ 15147 18180
+ 5656 18200
= 18201 5658
= 18200 1
+ 15144 18172
+ 5656 18204
+ 15147 18179
+ 15144 18206
= 18207 16692
= 18206 1
+ 15144 18171
+ 5656 18210
+ 15147 18178
+ 15144 18212
= 18213 16692
+ 15147 16692
+ 15144 16706
= 18215 18216
spec 17908 5656 17909
spec 18217 15147 18218
refl 18211
law 18220
subst 18214 18210 15212 18219 18221
spec 18217 18171 18218
subst 18209 18211 15213 18222 18223
refl 18205
law 18225
subst 18208 18204 15213 18224 18226
spec 18217 18172 18218
subst 18203 18205 15214 18227 18228
refl 18199
law 18230
subst 18202 18198 15214 18229 18231
+ 15147 5658
+ 5656 16706
= 18233 18234
spec 17908 2804 17909
spec 18235 18173 18236
subst 18197 18199 15215 18232 18237
refl 18193
law 18239
subst 18196 18192 15215 18238 18240
spec 18235 18174 18236
subst 18191 18193 15216 18241 18242
refl 18187
law 18244
subst 18190 18186 15216 18243 18245
spec 18235 18175 18236
subst 18185 18187 15217 18246 18247
+ 15147 18162
+ 15144 18249
+ 15245 18168
+ 15147 18251
= 18252 16706
= 18251 1
+ 15147 18161
+ 2804 18255
+ 15245 18167
+ 5656 18257
= 18258 5658
= 18257 1
+ 15147 18160
+ 2804 18261
+ 15245 18166
+ 5656 18263
= 18264 5658
= 18263 1
+ 15147 18159
+ 2804 18267
+ 15245 18165
+ 5656 18269
= 18270 5658
= 18269 1
+ 15147 18158
+ 5656 18273
+ 15245 18164
+ 15144 18275
= 18276 16692
= 18275 1
+ 15147 5656
+ 5656 18279
+ 15245 15144
+ 15144 18281
= 18282 16692
spec 18007 5656 18008
refl 18280
law 18285
subst 18283 18279 18171 18284 18286
+ 15245 16692
+ 15144 17905
= 18288 18289
spec 18021 5656 18022
spec 18290 5656 18291
subst 18278 18280 18172 18287 18292
refl 18274
law 18294
subst 18277 18273 18172 18293 18295
spec 18290 18158 18291
subst 18272 18274 18173 18296 18297
refl 18268
law 18299
subst 18271 18267 18173 18298 18300
+ 15245 5658
+ 5656 17905
= 18302 18303
spec 18021 2804 18022
spec 18304 18159 18305
subst 18266 18268 18174 18301 18306
refl 18262
law 18308
subst 18265 18261 18174 18307 18309
spec 18304 18160 18305
subst 18260 18262 18175 18310 18311
refl 18256
law 18313
subst 18259 18255 18175 18312 18314
spec 18304 18161 18305
subst 18254 18256 18176 18315 18316
refl 18250
law 18318
subst 18253 18249 18176 18317 18319
spec 18069 18162 18075
subst 18170 18250 18177 18320 18321
subst 18170 18177 15217 18248 18322
+ 15211 1002
+ 15246 15190
= 18325 18067
= 15190 1
+ 2804 2804
+ 2804 18328
+ 18159 18329
+ 18165 18159
= 18331 1
+ 2804 18158
+ 2804 18333
+ 2804 18334
+ 5656 18335
+ 5656 18164
+ 5656 18337
+ 5656 18338
+ 15144 18339
= 18340 1
+ 5656 18334
+ 2804 18342
+ 15144 18338
+ 5656 18344
= 18345 5658
= 18344 1
+ 5656 18333
+ 2804 18348
+ 15144 18337
+ 5656 18350
= 18351 5658
+ 15144 5658
+ 5656 16692
= 18353 18354
spec 17580 2804 17581
spec 18355 18158 18356
refl 18349
law 18358
subst 18352 18348 18160 18357 18359
spec 18355 18333 18356
subst 18347 18349 18161 18360 18361
refl 18343
law 18363
subst 18346 18342 18161 18362 18364
spec 18355 18334 18356
subst 18341 18343 18162 18365 18366
+ 18158 18329
+ 5656 18368
+ 18164 18159
+ 15144 18370
= 18371 16692
= 18370 1
+ 2804 5656
+ 2804 18374
+ 2804 18375
+ 5656 18376
+ 5656 15144
+ 5656 18378
+ 5656 18379
+ 15144 18380
= 18381 1
+ 5656 18375
+ 2804 18383
+ 15144 18379
+ 5656 18385
= 18386 5658
= 18385 1
+ 5656 18374
+ 2804 18389
+ 15144 18378
+ 5656 18391
= 18392 5658
spec 18355 5656 18356
refl 18390
law 18395
subst 18393 18389 18333 18394 18396
spec 18355 18374 18356
subst 18388 18390 18334 18397 18398
refl 18384
law 18400
subst 18387 18383 18334 18399 18401
spec 18355 18375 18356
subst 18382 18384 18335 18402 18403
+ 5656 18329
+ 5656 18405
+ 15144 18159
+ 15144 18407
= 18408 16692
= 18407 1
+ 5656 18328
+ 2804 18411
+ 15144 18158
+ 5656 18413
= 18414 5658
= 18413 1
+ 5656 2804
+ 2804 18417
+ 15144 5656
+ 5656 18419
= 18420 5658
+ 1 15144
= 16692 18422
spec 15 5656 1313
spec 18423 2804 18424
refl 18418
law 18426
subst 18421 18417 18374 18425 18427
spec 18355 2804 18356
subst 18416 18418 18375 18428 18429
refl 18412
law 18431
subst 18415 18411 18375 18430 18432
spec 18355 18328 18356
subst 18410 18412 18376 18433 18434
refl 18406
law 18436
subst 18409 18405 18376 18435 18437
+ 18164 1
+ 15144 16692
= 18439 18440
spec 18088 5656 18089
spec 18441 18329 18442
subst 18373 18406 18377 18438 18443
subst 18373 18377 18335 18404 18444
refl 18369
law 18446
subst 18372 18368 18335 18445 18447
+ 18165 1
+ 15144 18439
= 18449 18450
spec 18088 18158 18089
spec 18451 18329 18452
subst 18332 18369 18336 18448 18453
subst 18332 18336 18162 18367 18454
+ 18159 1001
+ 18165 15189
= 18457 18449
= 15189 1
* 6462 132
* 6465 283
= 18461 1
* 6461 132
+ 2740 18463
* 961 283
* 6464 283
+ 18465 18466
= 18467 1
+ 2804 18463
+ 5656 18466
= 18470 5658
= 18466 1
+ 2740 2740
+ 18465 18465
= 18474 1
+ 2804 2740
+ 5656 18465
= 18477 5658
spec 6485 132 6486
refl 18476
law 18480
subst 18478 2740 2804 18479 18481
+ 1 18465
= 18474 18483
refl 18473
law 18485
subst 18484 2740 2804 18479 18486
subst 18475 18476 18328 18482 18487
spec 6499 132 6506
subst 18472 18473 18328 18488 18489
refl 18469
law 18491
subst 18471 18463 18328 18490 18492
+ 1 18466
= 18467 18494
refl 18464
law 18496
subst 18495 2740 2804 18479 18497
subst 18468 18469 18329 18493 18498
spec 6520 132 6521
subst 18462 18464 18329 18499 18500
= 15189 2681
refl 1001
law 18503
subst 18502 970 6462 6593 18504
subst 18459 18460 18329 18501 18505
refl 18456
law 18507
subst 18458 1001 18329 18506 18508
+ 1 15189
= 15190 18510
= 15188 1
* 6605 676
= 18513 1
* 6604 676
+ 998 18515
= 18516 1
+ 15144 18515
= 18518 16692
= 18515 1
+ 998 998
= 18521 1
+ 15144 998
= 18523 16692
spec 6619 283 6620
refl 18477
law 18526
subst 18524 18465 5656 18525 18527
+ 1 998
= 18521 18529
refl 18474
law 18531
subst 18530 18465 5656 18525 18532
subst 18522 18477 18158 18528 18533
spec 6633 283 6640
subst 18520 18474 18158 18534 18535
refl 18470
law 18537
subst 18519 18466 18158 18536 18538
+ 1 18515
= 18516 18540
refl 18467
law 18542
subst 18541 18465 5656 18525 18543
subst 18517 18470 18159 18539 18544
spec 6654 283 6655
subst 18514 18467 18159 18545 18546
= 15188 6006
refl 1000
law 18549
subst 18548 965 6465 6720 18550
subst 18512 18461 18159 18547 18551
refl 1002
law 18553
subst 18511 1000 18159 18552 18554
subst 18327 18456 18330 18509 18555
subst 18327 18330 18162 18455 18556
refl 18324
law 18558
subst 18326 1002 18162 18557 18559
+ 1 15190
= 15191 18561
= 15187 1
+ 15147 15144
spec 18007 15144 18008
+ 15147 998
+ 15245 997
= 18567 17905
spec 6742 676 6743
refl 18566
law 18570
subst 18568 998 15144 18569 18571
+ 1 997
= 15187 18573
spec 6752 743 6753
refl 999
law 18576
subst 18574 997 15147 18575 18577
subst 18563 18566 18564 18572 18578
subst 18563 18564 15211 18565 18579
refl 1003
law 18581
subst 18562 999 15211 18580 18582
subst 18157 18324 18163 18560 18583
subst 18157 18163 15217 18323 18584
refl 1011
law 18586
subst 18156 1003 15217 18585 18587
subst 17183 18149 17184 18154 18588
subst 17183 17184 15225 18148 18589
refl 17180
law 18591
subst 17182 1011 15225 18590 18592
+ 1 15192
= 15193 18594
= 15185 1
+ 2694 15196
+ 2691 18597
+ 4348 4348
+ 4348 18599
+ 3931 18600
+ 3931 18601
+ 3931 18602
+ 2686 18603
+ 2686 18604
+ 2686 18605
+ 2683 18606
+ 2683 18607
+ 2683 18608
+ 18598 18609
+ 2788 15230
+ 2786 18611
+ 15227 15227
+ 15227 18613
+ 13157 18614
+ 13157 18615
+ 13157 18616
+ 2784 18617
+ 2784 18618
+ 2784 18619
+ 2782 18620
+ 2782 18621
+ 2782 18622
+ 18612 18623
= 18624 1
+ 2686 15203
+ 2686 18626
+ 2686 18627
+ 2683 18628
+ 2683 18629
+ 2683 18630
+ 2691 18631
+ 2784 15237
+ 2784 18633
+ 2784 18634
+ 2782 18635
+ 2782 18636
+ 2782 18637
+ 2786 18638
= 18639 1
+ 2691 18630
+ 2683 18641
+ 2786 18637
+ 2782 18643
= 18644 3019
= 18643 1
+ 2691 18629
+ 2683 18647
+ 2786 18636
+ 2782 18649
= 18650 3019
= 18649 1
+ 2691 18628
+ 2683 18653
+ 2786 18635
+ 2782 18655
= 18656 3019
= 18655 1
+ 2691 18627
+ 2686 18659
+ 2786 18634
+ 2784 18661
= 18662 3530
= 18661 1
+ 2691 18626
+ 2686 18665
+ 2786 18633
+ 2784 18667
= 18668 3530
spec 7065 15203 7066
refl 18666
law 18671
subst 18669 18665 15205 18670 18672
spec 7065 18626 7066
subst 18664 18666 15206 18673 18674
refl 18660
law 18676
subst 18663 18659 15206 18675 18677
spec 7065 18627 7066
subst 18658 18660 15207 18678 18679
refl 18654
law 18681
subst 18657 18653 15207 18680 18682
spec 7102 18628 7103
subst 18652 18654 15208 18683 18684
refl 18648
law 18686
subst 18651 18647 15208 18685 18687
spec 7102 18629 7103
subst 18646 18648 15209 18688 18689
refl 18642
law 18691
subst 18645 18641 15209 18690 18692
spec 7102 18630 7103
subst 18640 18642 15210 18693 18694
+ 18597 18609
+ 2691 18696
+ 18611 18623
+ 2786 18698
= 18699 4132
= 18698 1
+ 2686 15202
+ 2686 18702
+ 2686 18703
+ 2683 18704
+ 2683 18705
+ 2683 18706
+ 2694 18707
+ 2784 15236
+ 2784 18709
+ 2784 18710
+ 2782 18711
+ 2782 18712
+ 2782 18713
+ 2788 18714
= 18715 1
+ 2694 18706
+ 2683 18717
+ 2788 18713
+ 2782 18719
= 18720 3019
= 18719 1
+ 2694 18705
+ 2683 18723
+ 2788 18712
+ 2782 18725
= 18726 3019
= 18725 1
+ 2694 18704
+ 2683 18729
+ 2788 18711
+ 2782 18731
= 18732 3019
= 18731 1
+ 2694 18703
+ 2686 18735
+ 2788 18710
+ 2784 18737
= 18738 3530
= 18737 1
+ 2694 18702
+ 2686 18741
+ 2788 18709
+ 2784 18743
= 18744 3530
spec 7385 15202 7386
refl 18742
law 18747
subst 18745 18741 18626 18746 18748
spec 7385 18702 7386
subst 18740 18742 18627 18749 18750
refl 18736
law 18752
subst 18739 18735 18627 18751 18753
spec 7385 18703 7386
subst 18734 18736 18628 18754 18755
refl 18730
law 18757
subst 18733 18729 18628 18756 18758
spec 7418 18704 7419
subst 18728 18730 18629 18759 18760
refl 18724
law 18762
subst 18727 18723 18629 18761 18763
spec 7418 18705 7419
subst 18722 18724 18630 18764 18765
refl 18718
law 18767
subst 18721 18717 18630 18766 18768
spec 7418 18706 7419
subst 18716 18718 18631 18769 18770
+ 15196 18609
+ 2694 18772
+ 15230 18623
+ 2788 18774
= 18775 4533
= 18774 1
+ 4348 15146
+ 4348 18778
+ 4348 18779
+ 3931 18780
+ 3931 18781
+ 3931 18782
+ 2686 18783
+ 2686 18784
+ 2686 18785
+ 2683 18786
+ 2683 18787
+ 2683 18788
+ 15145 18789
+ 15227 15229
+ 15227 18791
+ 15227 18792
+ 13157 18793
+ 13157 18794
+ 13157 18795
+ 2784 18796
+ 2784 18797
+ 2784 18798
+ 2782 18799
+ 2782 18800
+ 2782 18801
+ 15228 18802
= 18803 1
+ 15145 18788
+ 2683 18805
+ 15228 18801
+ 2782 18807
= 18808 3019
= 18807 1
+ 15145 18787
+ 2683 18811
+ 15228 18800
+ 2782 18813
= 18814 3019
= 18813 1
+ 15145 18786
+ 2683 18817
+ 15228 18799
+ 2782 18819
= 18820 3019
= 18819 1
+ 15145 18785
+ 2686 18823
+ 15228 18798
+ 2784 18825
= 18826 3530
= 18825 1
+ 15145 18784
+ 2686 18829
+ 15228 18797
+ 2784 18831
= 18832 3530
= 18831 1
+ 15145 18783
+ 2686 18835
+ 15228 18796
+ 2784 18837
= 18838 3530
= 18837 1
+ 15145 18782
+ 3931 18841
+ 15228 18795
+ 13157 18843
= 18844 13159
= 18843 1
+ 15145 18781
+ 3931 18847
+ 15228 18794
+ 13157 18849
= 18850 13159
= 18849 1
+ 15145 18780
+ 3931 18853
+ 15228 18793
+ 13157 18855
= 18856 13159
= 18855 1
+ 15145 18779
+ 4348 18859
+ 15228 18792
+ 15227 18861
= 18862 16224
= 18861 1
+ 15145 18778
+ 4348 18865
+ 15228 18791
+ 15227 18867
= 18868 16224
+ 15228 16224
+ 15227 16708
= 18870 18871
spec 16716 4348 16717
spec 18872 15146 18873
refl 18866
law 18875
subst 18869 18865 15197 18874 18876
spec 18872 18778 18873
subst 18864 18866 15198 18877 18878
refl 18860
law 18880
subst 18863 18859 15198 18879 18881
spec 18872 18779 18873
subst 18858 18860 15199 18882 18883
refl 18854
law 18885
subst 18857 18853 15199 18884 18886
+ 15228 13159
+ 13157 16708
= 18888 18889
spec 16716 3931 16717
spec 18890 18780 18891
subst 18852 18854 15200 18887 18892
refl 18848
law 18894
subst 18851 18847 15200 18893 18895
spec 18890 18781 18891
subst 18846 18848 15201 18896 18897
refl 18842
law 18899
subst 18845 18841 15201 18898 18900
spec 18890 18782 18891
subst 18840 18842 15202 18901 18902
refl 18836
law 18904
subst 18839 18835 15202 18903 18905
+ 15228 3530
+ 2784 16708
= 18907 18908
spec 16716 2686 16717
spec 18909 18783 18910
subst 18834 18836 18702 18906 18911
refl 18830
law 18913
subst 18833 18829 18702 18912 18914
spec 18909 18784 18910
subst 18828 18830 18703 18915 18916
refl 18824
law 18918
subst 18827 18823 18703 18917 18919
spec 18909 18785 18910
subst 18822 18824 18704 18920 18921
refl 18818
law 18923
subst 18821 18817 18704 18922 18924
+ 15228 3019
+ 2782 16708
= 18926 18927
spec 16716 2683 16717
spec 18928 18786 18929
subst 18816 18818 18705 18925 18930
refl 18812
law 18932
subst 18815 18811 18705 18931 18933
spec 18928 18787 18929
subst 18810 18812 18706 18934 18935
refl 18806
law 18937
subst 18809 18805 18706 18936 18938
spec 18928 18788 18929
subst 18804 18806 18707 18939 18940
+ 15146 18609
+ 15145 18942
+ 15229 18623
+ 15228 18944
= 18945 16708
= 18944 1
+ 15146 18608
+ 2683 18948
+ 15229 18622
+ 2782 18950
= 18951 3019
= 18950 1
+ 15146 18607
+ 2683 18954
+ 15229 18621
+ 2782 18956
= 18957 3019
= 18956 1
+ 15146 18606
+ 2683 18960
+ 15229 18620
+ 2782 18962
= 18963 3019
= 18962 1
+ 15146 18605
+ 2686 18966
+ 15229 18619
+ 2784 18968
= 18969 3530
= 18968 1
+ 15146 18604
+ 2686 18972
+ 15229 18618
+ 2784 18974
= 18975 3530
= 18974 1
+ 15146 18603
+ 2686 18978
+ 15229 18617
+ 2784 18980
= 18981 3530
= 18980 1
+ 15146 18602
+ 3931 18984
+ 15229 18616
+ 13157 18986
= 18987 13159
= 18986 1
+ 15146 18601
+ 3931 18990
+ 15229 18615
+ 13157 18992
= 18993 13159
= 18992 1
+ 15146 18600
+ 3931 18996
+ 15229 18614
+ 13157 18998
= 18999 13159
= 18998 1
+ 15146 18599
+ 4348 19002
+ 15229 18613
+ 15227 19004
= 19005 16224
= 19004 1
+ 15146 4348
+ 4348 19008
+ 15229 15227
+ 15227 19010
= 19011 16224
+ 1 15229
= 16904 19013
spec 15 15146 1313
spec 19014 4348 19015
refl 19009
law 19017
subst 19012 19008 18778 19016 19018
+ 15229 16224
+ 15227 16904
= 19020 19021
spec 16912 4348 16913
spec 19022 4348 19023
subst 19007 19009 18779 19019 19024
refl 19003
law 19026
subst 19006 19002 18779 19025 19027
spec 19022 18599 19023
subst 19001 19003 18780 19028 19029
refl 18997
law 19031
subst 19000 18996 18780 19030 19032
+ 15229 13159
+ 13157 16904
= 19034 19035
spec 16912 3931 16913
spec 19036 18600 19037
subst 18995 18997 18781 19033 19038
refl 18991
law 19040
subst 18994 18990 18781 19039 19041
spec 19036 18601 19037
subst 18989 18991 18782 19042 19043
refl 18985
law 19045
subst 18988 18984 18782 19044 19046
spec 19036 18602 19037
subst 18983 18985 18783 19047 19048
refl 18979
law 19050
subst 18982 18978 18783 19049 19051
+ 15229 3530
+ 2784 16904
= 19053 19054
spec 16912 2686 16913
spec 19055 18603 19056
subst 18977 18979 18784 19052 19057
refl 18973
law 19059
subst 18976 18972 18784 19058 19060
spec 19055 18604 19056
subst 18971 18973 18785 19061 19062
refl 18967
law 19064
subst 18970 18966 18785 19063 19065
spec 19055 18605 19056
subst 18965 18967 18786 19066 19067
refl 18961
law 19069
subst 18964 18960 18786 19068 19070
+ 15229 3019
+ 2782 16904
= 19072 19073
spec 16912 2683 16913
spec 19074 18606 19075
subst 18959 18961 18787 19071 19076
refl 18955
law 19078
subst 18958 18954 18787 19077 19079
spec 19074 18607 19075
subst 18953 18955 18788 19080 19081
refl 18949
law 19083
subst 18952 18948 18788 19082 19084
spec 19074 18608 19075
subst 18947 18949 18789 19085 19086
refl 18943
law 19088
subst 18946 18942 18789 19087 19089
spec 17015 18609 17021
subst 18777 18943 18790 19090 19091
subst 18777 18790 18707 18941 19092
refl 18773
law 19094
subst 18776 18772 18707 19093 19095
+ 18611 1
+ 2788 17013
= 19097 19098
spec 17104 15196 17105
spec 19099 18609 19100
subst 18701 18773 18708 19096 19101
subst 18701 18708 18631 18771 19102
refl 18697
law 19104
subst 18700 18696 18631 19103 19105
+ 18612 1
+ 2786 19097
= 19107 19108
spec 4663 18597 4664
spec 19109 18609 19110
subst 18625 18697 18632 19106 19111
subst 18625 18632 15210 18695 19112
+ 18598 995
+ 18612 15184
= 19115 19107
= 15184 1
+ 3931 3931
+ 3931 19118
+ 2683 19119
+ 2683 19120
+ 2683 19121
+ 2686 18600
+ 2686 19123
+ 2686 19124
+ 19122 19125
+ 13157 13157
+ 13157 19127
+ 2782 19128
+ 2782 19129
+ 2782 19130
+ 2784 18614
+ 2784 19132
+ 2784 19133
+ 19131 19134
= 19135 1
+ 19121 19125
+ 2683 19137
+ 19130 19134
+ 2782 19139
= 19140 3019
= 19139 1
+ 19120 19125
+ 2683 19143
+ 19129 19134
+ 2782 19145
= 19146 3019
= 19145 1
+ 19119 19125
+ 2683 19149
+ 19128 19134
+ 2782 19151
= 19152 3019
= 19151 1
+ 2686 18602
+ 2686 19155
+ 2686 19156
+ 3931 19157
+ 2784 18616
+ 2784 19159
+ 2784 19160
+ 13157 19161
= 19162 1
+ 3931 19156
+ 2686 19164
+ 13157 19160
+ 2784 19166
= 19167 3530
= 19166 1
+ 3931 19155
+ 2686 19170
+ 13157 19159
+ 2784 19172
= 19173 3530
+ 13157 3530
+ 2784 13159
= 19175 19176
spec 15781 2686 15782
spec 19177 18602 19178
refl 19171
law 19180
subst 19174 19170 18604 19179 19181
spec 19177 19155 19178
subst 19169 19171 18605 19182 19183
refl 19165
law 19185
subst 19168 19164 18605 19184 19186
spec 19177 19156 19178
subst 19163 19165 18606 19187 19188
+ 19118 19125
+ 3931 19190
+ 19127 19134
+ 13157 19192
= 19193 13159
= 19192 1
+ 2686 18601
+ 2686 19196
+ 2686 19197
+ 3931 19198
+ 2784 18615
+ 2784 19200
+ 2784 19201
+ 13157 19202
= 19203 1
+ 3931 19197
+ 2686 19205
+ 13157 19201
+ 2784 19207
= 19208 3530
= 19207 1
+ 3931 19196
+ 2686 19211
+ 13157 19200
+ 2784 19213
= 19214 3530
spec 19177 18601 19178
refl 19212
law 19217
subst 19215 19211 19155 19216 19218
spec 19177 19196 19178
subst 19210 19212 19156 19219 19220
refl 19206
law 19222
subst 19209 19205 19156 19221 19223
spec 19177 19197 19178
subst 19204 19206 19157 19224 19225
+ 3931 19125
+ 3931 19227
+ 13157 19134
+ 13157 19229
= 19230 13159
= 19229 1
+ 3931 19124
+ 2686 19233
+ 13157 19133
+ 2784 19235
= 19236 3530
= 19235 1
+ 3931 19123
+ 2686 19239
+ 13157 19132
+ 2784 19241
= 19242 3530
spec 19177 18600 19178
refl 19240
law 19245
subst 19243 19239 19196 19244 19246
spec 19177 19123 19178
subst 19238 19240 19197 19247 19248
refl 19234
law 19250
subst 19237 19233 19197 19249 19251
spec 19177 19124 19178
subst 19232 19234 19198 19252 19253
refl 19228
law 19255
subst 19231 19227 19198 19254 19256
+ 19127 1
+ 13157 13159
= 19258 19259
spec 17069 3931 17070
spec 19260 19125 19261
subst 19195 19228 19199 19257 19262
subst 19195 19199 19157 19226 19263
refl 19191
law 19265
subst 19194 19190 19157 19264 19266
+ 19128 1
+ 13157 19258
= 19268 19269
spec 17069 19118 17070
spec 19270 19125 19271
subst 19154 19191 19158 19267 19272
subst 19154 19158 18606 19189 19273
refl 19150
law 19275
subst 19153 19149 18606 19274 19276
+ 19129 1
+ 2782 19268
= 19278 19279
spec 4763 19119 4764
spec 19280 19125 19281
subst 19148 19150 18607 19277 19282
refl 19144
law 19284
subst 19147 19143 18607 19283 19285
+ 19130 1
+ 2782 19278
= 19287 19288
spec 4763 19120 4764
spec 19289 19125 19290
subst 19142 19144 18608 19286 19291
refl 19138
law 19293
subst 19141 19137 18608 19292 19294
+ 19131 1
+ 2782 19287
= 19296 19297
spec 4763 19121 4764
spec 19298 19125 19299
subst 19136 19138 18609 19295 19300
+ 19122 994
+ 19131 15183
= 19303 19296
= 15183 1
+ 5 283
* 6462 19306
+ 17 676
* 6465 19308
= 19309 1
+ 2686 4348
+ 2686 18599
+ 2686 19312
+ 19311 19313
+ 2784 15227
+ 2784 18613
+ 2784 19316
+ 19315 19317
= 19318 1
+ 4348 19313
+ 2686 19320
+ 15227 19317
+ 2784 19322
= 19323 3530
= 19322 1
+ 4348 19312
+ 2686 19326
+ 15227 19316
+ 2784 19328
= 19329 3530
+ 15227 3530
+ 2784 16224
= 19331 19332
spec 16231 2686 16232
spec 19333 18599 19334
refl 19327
law 19336
subst 19330 19326 19123 19335 19337
spec 19333 19312 19334
subst 19325 19327 19124 19338 19339
refl 19321
law 19341
subst 19324 19320 19124 19340 19342
+ 19315 1
= 19344 19332
spec 4693 4348 4694
spec 19345 19313 19346
subst 19319 19321 19125 19343 19347
* 963 19306
* 6461 19306
+ 19349 19350
* 961 19308
* 6464 19308
+ 19352 19353
= 19354 1
+ 19311 19350
+ 19315 19353
= 19357 19344
= 19353 1
+ 19311 19311
+ 19315 19315
= 19361 1
+ 4348 19311
+ 2686 19363
+ 15227 19315
+ 2784 19365
= 19366 3530
spec 19333 4348 19334
refl 19364
law 19369
subst 19367 19363 19312 19368 19370
spec 19345 19311 19346
subst 19362 19364 19313 19371 19372
+ 19349 19349
+ 19352 19352
= 19375 1
+ 19311 19349
+ 19315 19352
= 19378 19344
= 19352 1
* 963 283
+ 7590 19381
+ 1031 1024
= 19383 1
+ 2686 19381
+ 2784 1024
= 19386 3530
spec 6485 283 6486
refl 19385
law 19389
subst 19387 19381 4348 19388 19390
+ 1 1024
= 19383 19392
refl 19382
law 19394
subst 19393 7590 2686 7606 19395
subst 19384 19385 19311 19391 19396
* 961 25
+ 1031 6484
= 19398 19399
* 955 8
+ 1029 1052
= 19401 19402
all 19403
spec 74 963 1313
spec 19404 5 19405
spec 19400 283 19406
subst 19380 19382 19311 19397 19407
refl 19377
law 19409
subst 19379 19349 19311 19408 19410
+ 1 19352
= 19375 19412
refl 19374
law 19414
subst 19413 19349 19311 19408 19415
subst 19376 19377 19360 19411 19416
spec 6499 19306 6506
subst 19359 19374 19360 19417 19418
subst 19359 19360 19313 19373 19419
refl 19356
law 19421
subst 19358 19350 19313 19420 19422
+ 1 19353
= 19354 19424
refl 19351
law 19426
subst 19425 19349 19311 19408 19427
subst 19355 19356 19314 19423 19428
spec 6520 19306 6521
subst 19310 19351 19314 19429 19430
subst 19310 19314 19125 19348 19431
* 6462 966
* 6465 956
= 19434 6518
+ 1 676
= 6070 19436
spec 15 283 1313
spec 19437 5 19438
refl 19433
law 19440
subst 19435 966 19306 19439 19441
* 1 956
= 15183 19443
refl 994
law 19445
subst 19444 970 6462 6593 19446
subst 19305 19433 19307 19442 19447
subst 19305 19307 19125 19432 19448
refl 19302
law 19450
subst 19304 994 19125 19449 19451
+ 1 15183
= 15184 19453
= 15182 1
+ 1 132
* 6465 19456
* 6605 19306
= 19458 1
+ 2683 3931
+ 2683 19118
+ 2683 19461
+ 19460 19462
+ 2782 13157
+ 2782 19127
+ 2782 19465
+ 19464 19466
= 19467 1
+ 3931 19462
+ 2683 19469
+ 13157 19466
+ 2782 19471
= 19472 3019
= 19471 1
+ 3931 19461
+ 2683 19475
+ 13157 19465
+ 2782 19477
= 19478 3019
+ 13157 3019
+ 2782 13159
= 19480 19481
spec 15781 2683 15782
spec 19482 19118 19483
refl 19476
law 19485
subst 19479 19475 19120 19484 19486
spec 19482 19461 19483
subst 19474 19476 19121 19487 19488
refl 19470
law 19490
subst 19473 19469 19121 19489 19491
+ 19464 1
= 19493 19481
spec 4763 3931 4764
spec 19494 19462 19495
subst 19468 19470 19122 19492 19496
* 961 19456
* 6464 19456
+ 19498 19499
* 955 19306
* 6604 19306
+ 19501 19502
= 19503 1
+ 19460 19499
+ 19464 19502
= 19506 19493
= 19502 1
+ 19460 19460
+ 19464 19464
= 19510 1
+ 3931 19460
+ 2683 19512
+ 13157 19464
+ 2782 19514
= 19515 3019
spec 19482 3931 19483
refl 19513
law 19518
subst 19516 19512 19461 19517 19519
spec 19494 19460 19495
subst 19511 19513 19462 19520 19521
+ 19498 19498
+ 19501 19501
= 19524 1
+ 19460 19498
+ 19464 19501
= 19527 19493
= 19501 1
+ 6484 12567
+ 1029 1022
= 19531 1
+ 2683 12567
+ 2782 1022
= 19534 3019
spec 6619 132 6620
refl 19533
law 19537
subst 19535 12567 3931 19536 19538
+ 1 1022
= 19531 19540
refl 19530
law 19542
subst 19541 6484 2683 7899 19543
subst 19532 19533 19460 19539 19544
* 952 8
+ 1051 1028
= 19546 19547
all 19548
spec 74 961 1313
spec 19549 1 19550
spec 19403 132 19551
subst 19529 19530 19460 19545 19552
refl 19526
law 19554
subst 19528 19498 19460 19553 19555
+ 1 19501
= 19524 19557
refl 19523
law 19559
subst 19558 19498 19460 19553 19560
subst 19525 19526 19509 19556 19561
spec 6633 19456 6640
subst 19508 19523 19509 19562 19563
subst 19508 19509 19462 19522 19564
refl 19505
law 19566
subst 19507 19499 19462 19565 19567
+ 1 19502
= 19503 19569
refl 19500
law 19571
subst 19570 19498 19460 19553 19572
subst 19504 19505 19463 19568 19573
spec 6654 19456 6655
subst 19459 19500 19463 19574 19575
subst 19459 19463 19122 19497 19576
* 6465 133
* 6605 966
= 19579 6652
+ 1 283
= 5940 19581
spec 15 132 1313
spec 19582 1 19583
refl 19578
law 19585
subst 19580 133 19456 19584 19586
* 1 966
= 15182 19588
refl 993
law 19590
subst 19589 965 6465 6720 19591
subst 19455 19578 19457 19587 19592
subst 19455 19457 19122 19577 19593
refl 995
law 19595
subst 19454 993 19122 19594 19596
subst 19117 19302 19126 19452 19597
subst 19117 19126 18609 19301 19598
refl 19114
law 19600
subst 19116 995 18609 19599 19601
+ 1 15184
= 15185 19603
= 15181 1
+ 2691 15145
+ 2694 15146
+ 19606 19607
+ 2786 15228
+ 2788 15229
+ 19609 19610
= 19611 1
+ 15145 19607
+ 2691 19613
+ 15228 19610
+ 2786 19615
= 19616 4132
+ 15228 4533
+ 2788 16708
= 19618 19619
spec 16716 2694 16717
spec 19620 15146 19621
refl 19614
law 19623
subst 19617 19613 18597 19622 19624
+ 19609 1
+ 2786 16708
= 19626 19627
spec 4663 15145 4664
spec 19628 19607 19629
subst 19612 19614 18598 19625 19630
+ 19606 991
+ 19609 15180
= 19633 19626
= 15180 1
+ 117 743
* 955 19636
* 952 7703
= 19638 1
+ 982 975
+ 1021 15135
= 19641 1
+ 2694 975
+ 2788 15135
= 19644 4533
spec 6742 743 6743
refl 19643
law 19647
subst 19645 975 15146 19646 19648
+ 1 15135
= 19641 19650
refl 19640
law 19652
subst 19651 982 2694 8153 19653
subst 19642 19643 19607 19649 19654
+ 1021 1028
= 1037 19656
* 2645 8
+ 12565 6750
= 19658 19659
all 19660
spec 74 955 1313
spec 19661 117 19662
spec 19657 743 19663
subst 19639 19640 19607 19655 19664
= 15180 1028
+ 963 1
+ 1 963
= 19667 19668
spec 15 743 1313
spec 19669 117 19670
refl 991
law 19672
subst 19666 953 19636 19671 19673
subst 19635 19637 19607 19665 19674
refl 19632
law 19676
subst 19634 991 19607 19675 19677
+ 1 15180
= 15181 19679
= 15179 1
* 952 19308
* 2645 19636
= 19683 1
+ 981 974
+ 2657 15134
= 19686 1
+ 2691 974
+ 2786 15134
= 19689 4132
spec 6752 676 6753
refl 19688
law 19692
subst 19690 974 15145 19691 19693
+ 1 15134
= 19686 19695
refl 19685
law 19697
subst 19696 981 2691 8201 19698
subst 19687 19688 19606 19694 19699
* 2645 118
+ 2657 6750
= 19701 19702
* 4135 8
* 4135 5
* 4135 1
+ 19705 19706
= 19704 19707
all 19708
spec 74 952 1313
spec 19709 17 19710
spec 19703 676 19711
subst 19684 19685 19606 19700 19712
= 15179 6750
+ 743 1
+ 1 743
= 19715 19716
spec 15 676 1313
spec 19717 17 19718
refl 990
law 19720
subst 19714 956 19308 19719 19721
subst 19681 19682 19606 19713 19722
refl 992
law 19724
subst 19680 990 19606 19723 19725
subst 19605 19632 19608 19678 19726
subst 19605 19608 18598 19631 19727
refl 996
law 19729
subst 19604 992 18598 19728 19730
subst 18596 19114 18610 19602 19731
subst 18596 18610 15210 19113 19732
refl 1012
law 19734
subst 18595 996 15210 19733 19735
subst 15195 17180 15226 18593 19736
subst 15195 15226 15178 17179 19737
subst 15194 1012 15178 19738 19735
+ 15225 15210
+ 15260 15244
= 19741 1
+ 15224 15210
+ 2682 19743
+ 15259 15244
+ 2687 19745
= 19746 3010
= 19745 1
+ 15223 15210
+ 2682 19749
+ 15258 15244
+ 2687 19751
= 19752 3010
= 19751 1
+ 15222 15210
+ 2682 19755
+ 15257 15244
+ 2687 19757
= 19758 3010
= 19757 1
+ 2686 15168
+ 2686 19761
+ 2686 19762
+ 2683 19763
+ 2683 19764
+ 2683 19765
+ 2687 19766
+ 2784 15287
+ 2784 19768
+ 2784 19769
+ 2782 19770
+ 2782 19771
+ 2782 19772
+ 2690 19773
= 19774 1
+ 2687 19765
+ 2683 19776
+ 2690 19772
+ 2782 19778
= 19779 3019
= 19778 1
+ 2687 19764
+ 2683 19782
+ 2690 19771
+ 2782 19784
= 19785 3019
= 19784 1
+ 2687 19763
+ 2683 19788
+ 2690 19770
+ 2782 19790
= 19791 3019
= 19790 1
+ 2687 19762
+ 2686 19794
+ 2690 19769
+ 2784 19796
= 19797 3530
= 19796 1
+ 2687 19761
+ 2686 19800
+ 2690 19768
+ 2784 19802
= 19803 3530
spec 8838 15168 8839
refl 19801
law 19806
subst 19804 19800 15170 19805 19807
spec 8838 19761 8839
subst 19799 19801 15171 19808 19809
refl 19795
law 19811
subst 19798 19794 15171 19810 19812
spec 8838 19762 8839
subst 19793 19795 15172 19813 19814
refl 19789
law 19816
subst 19792 19788 15172 19815 19817
spec 8875 19763 8876
subst 19787 19789 15173 19818 19819
refl 19783
law 19821
subst 19786 19782 15173 19820 19822
spec 8875 19764 8876
subst 19781 19783 15174 19823 19824
refl 19777
law 19826
subst 19780 19776 15174 19825 19827
spec 8875 19765 8876
subst 19775 19777 15175 19828 19829
+ 15221 15210
+ 2687 19831
+ 15256 15244
+ 2690 19833
= 19834 3912
= 19833 1
+ 2686 15167
+ 2686 19837
+ 2686 19838
+ 2683 19839
+ 2683 19840
+ 2683 19841
+ 2687 19842
+ 2784 15286
+ 2784 19844
+ 2784 19845
+ 2782 19846
+ 2782 19847
+ 2782 19848
+ 2690 19849
= 19850 1
+ 2687 19841
+ 2683 19852
+ 2690 19848
+ 2782 19854
= 19855 3019
= 19854 1
+ 2687 19840
+ 2683 19858
+ 2690 19847
+ 2782 19860
= 19861 3019
= 19860 1
+ 2687 19839
+ 2683 19864
+ 2690 19846
+ 2782 19866
= 19867 3019
= 19866 1
+ 2687 19838
+ 2686 19870
+ 2690 19845
+ 2784 19872
= 19873 3530
= 19872 1
+ 2687 19837
+ 2686 19876
+ 2690 19844
+ 2784 19878
= 19879 3530
spec 8838 15167 8839
refl 19877
law 19882
subst 19880 19876 19761 19881 19883
spec 8838 19837 8839
subst 19875 19877 19762 19884 19885
refl 19871
law 19887
subst 19874 19870 19762 19886 19888
spec 8838 19838 8839
subst 19869 19871 19763 19889 19890
refl 19865
law 19892
subst 19868 19864 19763 19891 19893
spec 8875 19839 8876
subst 19863 19865 19764 19894 19895
refl 19859
law 19897
subst 19862 19858 19764 19896 19898
spec 8875 19840 8876
subst 19857 19859 19765 19899 19900
refl 19853
law 19902
subst 19856 19852 19765 19901 19903
spec 8875 19841 8876
subst 19851 19853 19766 19904 19905
+ 15220 15210
+ 2687 19907
+ 15255 15244
+ 2690 19909
= 19910 3912
= 19909 1
+ 2686 15166
+ 2686 19913
+ 2686 19914
+ 2683 19915
+ 2683 19916
+ 2683 19917
+ 2687 19918
+ 2784 15285
+ 2784 19920
+ 2784 19921
+ 2782 19922
+ 2782 19923
+ 2782 19924
+ 2690 19925
= 19926 1
+ 2687 19917
+ 2683 19928
+ 2690 19924
+ 2782 19930
= 19931 3019
= 19930 1
+ 2687 19916
+ 2683 19934
+ 2690 19923
+ 2782 19936
= 19937 3019
= 19936 1
+ 2687 19915
+ 2683 19940
+ 2690 19922
+ 2782 19942
= 19943 3019
= 19942 1
+ 2687 19914
+ 2686 19946
+ 2690 19921
+ 2784 19948
= 19949 3530
= 19948 1
+ 2687 19913
+ 2686 19952
+ 2690 19920
+ 2784 19954
= 19955 3530
spec 8838 15166 8839
refl 19953
law 19958
subst 19956 19952 19837 19957 19959
spec 8838 19913 8839
subst 19951 19953 19838 19960 19961
refl 19947
law 19963
subst 19950 19946 19838 19962 19964
spec 8838 19914 8839
subst 19945 19947 19839 19965 19966
refl 19941
law 19968
subst 19944 19940 19839 19967 19969
spec 8875 19915 8876
subst 19939 19941 19840 19970 19971
refl 19935
law 19973
subst 19938 19934 19840 19972 19974
spec 8875 19916 8876
subst 19933 19935 19841 19975 19976
refl 19929
law 19978
subst 19932 19928 19841 19977 19979
spec 8875 19917 8876
subst 19927 19929 19842 19980 19981
+ 15219 15210
+ 2687 19983
+ 15254 15244
+ 2690 19985
= 19986 3912
= 19985 1
+ 2686 15165
+ 2686 19989
+ 2686 19990
+ 2683 19991
+ 2683 19992
+ 2683 19993
+ 2690 19994
+ 2784 15284
+ 2784 19996
+ 2784 19997
+ 2782 19998
+ 2782 19999
+ 2782 20000
+ 2695 20001
= 20002 1
+ 2690 19993
+ 2683 20004
+ 2695 20000
+ 2782 20006
= 20007 3019
= 20006 1
+ 2690 19992
+ 2683 20010
+ 2695 19999
+ 2782 20012
= 20013 3019
= 20012 1
+ 2690 19991
+ 2683 20016
+ 2695 19998
+ 2782 20018
= 20019 3019
= 20018 1
+ 2690 19990
+ 2686 20022
+ 2695 19997
+ 2784 20024
= 20025 3530
= 20024 1
+ 2690 19989
+ 2686 20028
+ 2695 19996
+ 2784 20030
= 20031 3530
spec 9502 15165 9503
refl 20029
law 20034
subst 20032 20028 19913 20033 20035
spec 9502 19989 9503
subst 20027 20029 19914 20036 20037
refl 20023
law 20039
subst 20026 20022 19914 20038 20040
spec 9502 19990 9503
subst 20021 20023 19915 20041 20042
refl 20017
law 20044
subst 20020 20016 19915 20043 20045
spec 9540 19991 9541
subst 20015 20017 19916 20046 20047
refl 20011
law 20049
subst 20014 20010 19916 20048 20050
spec 9540 19992 9541
subst 20009 20011 19917 20051 20052
refl 20005
law 20054
subst 20008 20004 19917 20053 20055
spec 9540 19993 9541
subst 20003 20005 19918 20056 20057
+ 15218 15210
+ 2690 20059
+ 15253 15244
+ 2695 20061
= 20062 4130
= 20061 1
+ 2694 15162
+ 2691 20065
+ 2686 20066
+ 2686 20067
+ 2686 20068
+ 2683 20069
+ 2683 20070
+ 2683 20071
+ 2695 20072
+ 2788 15281
+ 2786 20074
+ 2784 20075
+ 2784 20076
+ 2784 20077
+ 2782 20078
+ 2782 20079
+ 2782 20080
+ 2805 20081
= 20082 1
+ 2695 20071
+ 2683 20084
+ 2805 20080
+ 2782 20086
= 20087 3019
= 20086 1
+ 2695 20070
+ 2683 20090
+ 2805 20079
+ 2782 20092
= 20093 3019
= 20092 1
+ 2695 20069
+ 2683 20096
+ 2805 20078
+ 2782 20098
= 20099 3019
= 20098 1
+ 2695 20068
+ 2686 20102
+ 2805 20077
+ 2784 20104
= 20105 3530
= 20104 1
+ 2695 20067
+ 2686 20108
+ 2805 20076
+ 2784 20110
= 20111 3530
= 20110 1
+ 2695 20066
+ 2686 20114
+ 2805 20075
+ 2784 20116
= 20117 3530
= 20116 1
+ 2695 20065
+ 2691 20120
+ 2805 20074
+ 2786 20122
= 20123 4132
+ 2805 4533
+ 2788 5276
= 20125 20126
spec 5383 2694 5384
spec 20127 15162 20128
refl 20121
law 20130
subst 20124 20120 15164 20129 20131
spec 9904 20065 9905
subst 20119 20121 15165 20132 20133
refl 20115
law 20135
subst 20118 20114 15165 20134 20136
spec 9922 20066 9923
subst 20113 20115 19989 20137 20138
refl 20109
law 20140
subst 20112 20108 19989 20139 20141
spec 9922 20067 9923
subst 20107 20109 19990 20142 20143
refl 20103
law 20145
subst 20106 20102 19990 20144 20146
spec 9922 20068 9923
subst 20101 20103 19991 20147 20148
refl 20097
law 20150
subst 20100 20096 19991 20149 20151
spec 9960 20069 9961
subst 20095 20097 19992 20152 20153
refl 20091
law 20155
subst 20094 20090 19992 20154 20156
spec 9960 20070 9961
subst 20089 20091 19993 20157 20158
refl 20085
law 20160
subst 20088 20084 19993 20159 20161
spec 9960 20071 9961
subst 20083 20085 19994 20162 20163
+ 15217 15210
+ 2695 20165
+ 15252 15244
+ 2805 20167
= 20168 5276
= 20167 1
+ 2694 15161
+ 2691 20171
+ 2686 20172
+ 2686 20173
+ 2686 20174
+ 2683 20175
+ 2683 20176
+ 2683 20177
+ 2804 20178
+ 2788 15280
+ 2786 20180
+ 2784 20181
+ 2784 20182
+ 2784 20183
+ 2782 20184
+ 2782 20185
+ 2782 20186
+ 5656 20187
= 20188 1
+ 2804 20177
+ 2683 20190
+ 5656 20186
+ 2782 20192
= 20193 3019
= 20192 1
+ 2804 20176
+ 2683 20196
+ 5656 20185
+ 2782 20198
= 20199 3019
= 20198 1
+ 2804 20175
+ 2683 20202
+ 5656 20184
+ 2782 20204
= 20205 3019
= 20204 1
+ 2804 20174
+ 2686 20208
+ 5656 20183
+ 2784 20210
= 20211 3530
= 20210 1
+ 2804 20173
+ 2686 20214
+ 5656 20182
+ 2784 20216
= 20217 3530
= 20216 1
+ 2804 20172
+ 2686 20220
+ 5656 20181
+ 2784 20222
= 20223 3530
= 20222 1
+ 2804 20171
+ 2691 20226
+ 5656 20180
+ 2786 20228
= 20229 4132
+ 5656 4533
+ 2788 5658
= 20231 20232
spec 17253 2694 17254
spec 20233 15161 20234
refl 20227
law 20236
subst 20230 20226 20065 20235 20237
+ 5656 4132
+ 2786 5658
= 20239 20240
spec 17253 2691 17254
spec 20241 20171 20242
subst 20225 20227 20066 20238 20243
refl 20221
law 20245
subst 20224 20220 20066 20244 20246
+ 5656 3530
+ 2784 5658
= 20248 20249
spec 17253 2686 17254
spec 20250 20172 20251
subst 20219 20221 20067 20247 20252
refl 20215
law 20254
subst 20218 20214 20067 20253 20255
spec 20250 20173 20251
subst 20213 20215 20068 20256 20257
refl 20209
law 20259
subst 20212 20208 20068 20258 20260
spec 20250 20174 20251
subst 20207 20209 20069 20261 20262
refl 20203
law 20264
subst 20206 20202 20069 20263 20265
+ 5656 3019
+ 2782 5658
= 20267 20268
spec 17253 2683 17254
spec 20269 20175 20270
subst 20201 20203 20070 20266 20271
refl 20197
law 20273
subst 20200 20196 20070 20272 20274
spec 20269 20176 20270
subst 20195 20197 20071 20275 20276
refl 20191
law 20278
subst 20194 20190 20071 20277 20279
spec 20269 20177 20270
subst 20189 20191 20072 20280 20281
+ 15216 15210
+ 2804 20283
+ 15251 15244
+ 5656 20285
= 20286 5658
= 20285 1
+ 2694 15160
+ 2691 20289
+ 2686 20290
+ 2686 20291
+ 2686 20292
+ 2683 20293
+ 2683 20294
+ 2683 20295
+ 2804 20296
+ 2788 15279
+ 2786 20298
+ 2784 20299
+ 2784 20300
+ 2784 20301
+ 2782 20302
+ 2782 20303
+ 2782 20304
+ 5656 20305
= 20306 1
+ 2804 20295
+ 2683 20308
+ 5656 20304
+ 2782 20310
= 20311 3019
= 20310 1
+ 2804 20294
+ 2683 20314
+ 5656 20303
+ 2782 20316
= 20317 3019
= 20316 1
+ 2804 20293
+ 2683 20320
+ 5656 20302
+ 2782 20322
= 20323 3019
= 20322 1
+ 2804 20292
+ 2686 20326
+ 5656 20301
+ 2784 20328
= 20329 3530
= 20328 1
+ 2804 20291
+ 2686 20332
+ 5656 20300
+ 2784 20334
= 20335 3530
= 20334 1
+ 2804 20290
+ 2686 20338
+ 5656 20299
+ 2784 20340
= 20341 3530
= 20340 1
+ 2804 20289
+ 2691 20344
+ 5656 20298
+ 2786 20346
= 20347 4132
spec 20233 15160 20234
refl 20345
law 20350
subst 20348 20344 20171 20349 20351
spec 20241 20289 20242
subst 20343 20345 20172 20352 20353
refl 20339
law 20355
subst 20342 20338 20172 20354 20356
spec 20250 20290 20251
subst 20337 20339 20173 20357 20358
refl 20333
law 20360
subst 20336 20332 20173 20359 20361
spec 20250 20291 20251
subst 20331 20333 20174 20362 20363
refl 20327
law 20365
subst 20330 20326 20174 20364 20366
spec 20250 20292 20251
subst 20325 20327 20175 20367 20368
refl 20321
law 20370
subst 20324 20320 20175 20369 20371
spec 20269 20293 20270
subst 20319 20321 20176 20372 20373
refl 20315
law 20375
subst 20318 20314 20176 20374 20376
spec 20269 20294 20270
subst 20313 20315 20177 20377 20378
refl 20309
law 20380
subst 20312 20308 20177 20379 20381
spec 20269 20295 20270
subst 20307 20309 20178 20382 20383
+ 15215 15210
+ 2804 20385
+ 15250 15244
+ 5656 20387
= 20388 5658
= 20387 1
+ 2694 15159
+ 2691 20391
+ 2686 20392
+ 2686 20393
+ 2686 20394
+ 2683 20395
+ 2683 20396
+ 2683 20397
+ 2804 20398
+ 2788 15278
+ 2786 20400
+ 2784 20401
+ 2784 20402
+ 2784 20403
+ 2782 20404
+ 2782 20405
+ 2782 20406
+ 5656 20407
= 20408 1
+ 2804 20397
+ 2683 20410
+ 5656 20406
+ 2782 20412
= 20413 3019
= 20412 1
+ 2804 20396
+ 2683 20416
+ 5656 20405
+ 2782 20418
= 20419 3019
= 20418 1
+ 2804 20395
+ 2683 20422
+ 5656 20404
+ 2782 20424
= 20425 3019
= 20424 1
+ 2804 20394
+ 2686 20428
+ 5656 20403
+ 2784 20430
= 20431 3530
= 20430 1
+ 2804 20393
+ 2686 20434
+ 5656 20402
+ 2784 20436
= 20437 3530
= 20436 1
+ 2804 20392
+ 2686 20440
+ 5656 20401
+ 2784 20442
= 20443 3530
= 20442 1
+ 2804 20391
+ 2691 20446
+ 5656 20400
+ 2786 20448
= 20449 4132
spec 20233 15159 20234
refl 20447
law 20452
subst 20450 20446 20289 20451 20453
spec 20241 20391 20242
subst 20445 20447 20290 20454 20455
refl 20441
law 20457
subst 20444 20440 20290 20456 20458
spec 20250 20392 20251
subst 20439 20441 20291 20459 20460
refl 20435
law 20462
subst 20438 20434 20291 20461 20463
spec 20250 20393 20251
subst 20433 20435 20292 20464 20465
refl 20429
law 20467
subst 20432 20428 20292 20466 20468
spec 20250 20394 20251
subst 20427 20429 20293 20469 20470
refl 20423
law 20472
subst 20426 20422 20293 20471 20473
spec 20269 20395 20270
subst 20421 20423 20294 20474 20475
refl 20417
law 20477
subst 20420 20416 20294 20476 20478
spec 20269 20396 20270
subst 20415 20417 20295 20479 20480
refl 20411
law 20482
subst 20414 20410 20295 20481 20483
spec 20269 20397 20270
subst 20409 20411 20296 20484 20485
+ 15214 15210
+ 2804 20487
+ 15249 15244
+ 5656 20489
= 20490 5658
= 20489 1
+ 4348 15152
+ 4348 20493
+ 4348 20494
+ 3931 20495
+ 3931 20496
+ 3931 20497
+ 2694 20498
+ 2691 20499
+ 2686 20500
+ 2686 20501
+ 2686 20502
+ 2683 20503
+ 2683 20504
+ 2683 20505
+ 5656 20506
+ 15227 15271
+ 15227 20508
+ 15227 20509
+ 13157 20510
+ 13157 20511
+ 13157 20512
+ 2788 20513
+ 2786 20514
+ 2784 20515
+ 2784 20516
+ 2784 20517
+ 2782 20518
+ 2782 20519
+ 2782 20520
+ 15144 20521
= 20522 1
+ 5656 20505
+ 2683 20524
+ 15144 20520
+ 2782 20526
= 20527 3019
= 20526 1
+ 5656 20504
+ 2683 20530
+ 15144 20519
+ 2782 20532
= 20533 3019
= 20532 1
+ 5656 20503
+ 2683 20536
+ 15144 20518
+ 2782 20538
= 20539 3019
= 20538 1
+ 5656 20502
+ 2686 20542
+ 15144 20517
+ 2784 20544
= 20545 3530
= 20544 1
+ 5656 20501
+ 2686 20548
+ 15144 20516
+ 2784 20550
= 20551 3530
= 20550 1
+ 5656 20500
+ 2686 20554
+ 15144 20515
+ 2784 20556
= 20557 3530
= 20556 1
+ 5656 20499
+ 2691 20560
+ 15144 20514
+ 2786 20562
= 20563 4132
= 20562 1
+ 5656 20498
+ 2694 20566
+ 15144 20513
+ 2788 20568
= 20569 4533
= 20568 1
+ 5656 20497
+ 3931 20572
+ 15144 20512
+ 13157 20574
= 20575 13159
= 20574 1
+ 5656 20496
+ 3931 20578
+ 15144 20511
+ 13157 20580
= 20581 13159
= 20580 1
+ 5656 20495
+ 3931 20584
+ 15144 20510
+ 13157 20586
= 20587 13159
= 20586 1
+ 5656 20494
+ 4348 20590
+ 15144 20509
+ 15227 20592
= 20593 16224
= 20592 1
+ 5656 20493
+ 4348 20596
+ 15144 20508
+ 15227 20598
= 20599 16224
+ 15144 16224
+ 15227 16692
= 20601 20602
spec 17580 4348 17581
spec 20603 15152 20604
refl 20597
law 20606
subst 20600 20596 15154 20605 20607
spec 20603 20493 20604
subst 20595 20597 15155 20608 20609
refl 20591
law 20611
subst 20594 20590 15155 20610 20612
spec 20603 20494 20604
subst 20589 20591 15156 20613 20614
refl 20585
law 20616
subst 20588 20584 15156 20615 20617
+ 15144 13159
+ 13157 16692
= 20619 20620
spec 17580 3931 17581
spec 20621 20495 20622
subst 20583 20585 15157 20618 20623
refl 20579
law 20625
subst 20582 20578 15157 20624 20626
spec 20621 20496 20622
subst 20577 20579 15158 20627 20628
refl 20573
law 20630
subst 20576 20572 15158 20629 20631
spec 20621 20497 20622
subst 20571 20573 15159 20632 20633
refl 20567
law 20635
subst 20570 20566 15159 20634 20636
+ 15144 4533
+ 2788 16692
= 20638 20639
spec 17580 2694 17581
spec 20640 20498 20641
subst 20565 20567 20391 20637 20642
refl 20561
law 20644
subst 20564 20560 20391 20643 20645
+ 15144 4132
+ 2786 16692
= 20647 20648
spec 17580 2691 17581
spec 20649 20499 20650
subst 20559 20561 20392 20646 20651
refl 20555
law 20653
subst 20558 20554 20392 20652 20654
+ 15144 3530
+ 2784 16692
= 20656 20657
spec 17580 2686 17581
spec 20658 20500 20659
subst 20553 20555 20393 20655 20660
refl 20549
law 20662
subst 20552 20548 20393 20661 20663
spec 20658 20501 20659
subst 20547 20549 20394 20664 20665
refl 20543
law 20667
subst 20546 20542 20394 20666 20668
spec 20658 20502 20659
subst 20541 20543 20395 20669 20670
refl 20537
law 20672
subst 20540 20536 20395 20671 20673
+ 15144 3019
+ 2782 16692
= 20675 20676
spec 17580 2683 17581
spec 20677 20503 20678
subst 20535 20537 20396 20674 20679
refl 20531
law 20681
subst 20534 20530 20396 20680 20682
spec 20677 20504 20678
subst 20529 20531 20397 20683 20684
refl 20525
law 20686
subst 20528 20524 20397 20685 20687
spec 20677 20505 20678
subst 20523 20525 20398 20688 20689
+ 15213 15210
+ 5656 20691
+ 15248 15244
+ 15144 20693
= 20694 16692
= 20693 1
+ 4348 15151
+ 4348 20697
+ 4348 20698
+ 3931 20699
+ 3931 20700
+ 3931 20701
+ 2694 20702
+ 2691 20703
+ 2686 20704
+ 2686 20705
+ 2686 20706
+ 2683 20707
+ 2683 20708
+ 2683 20709
+ 5656 20710
+ 15227 15270
+ 15227 20712
+ 15227 20713
+ 13157 20714
+ 13157 20715
+ 13157 20716
+ 2788 20717
+ 2786 20718
+ 2784 20719
+ 2784 20720
+ 2784 20721
+ 2782 20722
+ 2782 20723
+ 2782 20724
+ 15144 20725
= 20726 1
+ 5656 20709
+ 2683 20728
+ 15144 20724
+ 2782 20730
= 20731 3019
= 20730 1
+ 5656 20708
+ 2683 20734
+ 15144 20723
+ 2782 20736
= 20737 3019
= 20736 1
+ 5656 20707
+ 2683 20740
+ 15144 20722
+ 2782 20742
= 20743 3019
= 20742 1
+ 5656 20706
+ 2686 20746
+ 15144 20721
+ 2784 20748
= 20749 3530
= 20748 1
+ 5656 20705
+ 2686 20752
+ 15144 20720
+ 2784 20754
= 20755 3530
= 20754 1
+ 5656 20704
+ 2686 20758
+ 15144 20719
+ 2784 20760
= 20761 3530
= 20760 1
+ 5656 20703
+ 2691 20764
+ 15144 20718
+ 2786 20766
= 20767 4132
= 20766 1
+ 5656 20702
+ 2694 20770
+ 15144 20717
+ 2788 20772
= 20773 4533
= 20772 1
+ 5656 20701
+ 3931 20776
+ 15144 20716
+ 13157 20778
= 20779 13159
= 20778 1
+ 5656 20700
+ 3931 20782
+ 15144 20715
+ 13157 20784
= 20785 13159
= 20784 1
+ 5656 20699
+ 3931 20788
+ 15144 20714
+ 13157 20790
= 20791 13159
= 20790 1
+ 5656 20698
+ 4348 20794
+ 15144 20713
+ 15227 20796
= 20797 16224
= 20796 1
+ 5656 20697
+ 4348 20800
+ 15144 20712
+ 15227 20802
= 20803 16224
spec 20603 15151 20604
refl 20801
law 20806
subst 20804 20800 20493 20805 20807
spec 20603 20697 20604
subst 20799 20801 20494 20808 20809
refl 20795
law 20811
subst 20798 20794 20494 20810 20812
spec 20603 20698 20604
subst 20793 20795 20495 20813 20814
refl 20789
law 20816
subst 20792 20788 20495 20815 20817
spec 20621 20699 20622
subst 20787 20789 20496 20818 20819
refl 20783
law 20821
subst 20786 20782 20496 20820 20822
spec 20621 20700 20622
subst 20781 20783 20497 20823 20824
refl 20777
law 20826
subst 20780 20776 20497 20825 20827
spec 20621 20701 20622
subst 20775 20777 20498 20828 20829
refl 20771
law 20831
subst 20774 20770 20498 20830 20832
spec 20640 20702 20641
subst 20769 20771 20499 20833 20834
refl 20765
law 20836
subst 20768 20764 20499 20835 20837
spec 20649 20703 20650
subst 20763 20765 20500 20838 20839
refl 20759
law 20841
subst 20762 20758 20500 20840 20842
spec 20658 20704 20659
subst 20757 20759 20501 20843 20844
refl 20753
law 20846
subst 20756 20752 20501 20845 20847
spec 20658 20705 20659
subst 20751 20753 20502 20848 20849
refl 20747
law 20851
subst 20750 20746 20502 20850 20852
spec 20658 20706 20659
subst 20745 20747 20503 20853 20854
refl 20741
law 20856
subst 20744 20740 20503 20855 20857
spec 20677 20707 20678
subst 20739 20741 20504 20858 20859
refl 20735
law 20861
subst 20738 20734 20504 20860 20862
spec 20677 20708 20678
subst 20733 20735 20505 20863 20864
refl 20729
law 20866
subst 20732 20728 20505 20865 20867
spec 20677 20709 20678
subst 20727 20729 20506 20868 20869
+ 15212 15210
+ 5656 20871
+ 15247 15244
+ 15144 20873
= 20874 16692
= 20873 1
+ 4348 15150
+ 4348 20877
+ 4348 20878
+ 3931 20879
+ 3931 20880
+ 3931 20881
+ 2694 20882
+ 2691 20883
+ 2686 20884
+ 2686 20885
+ 2686 20886
+ 2683 20887
+ 2683 20888
+ 2683 20889
+ 5656 20890
+ 15227 15269
+ 15227 20892
+ 15227 20893
+ 13157 20894
+ 13157 20895
+ 13157 20896
+ 2788 20897
+ 2786 20898
+ 2784 20899
+ 2784 20900
+ 2784 20901
+ 2782 20902
+ 2782 20903
+ 2782 20904
+ 15144 20905
= 20906 1
+ 5656 20889
+ 2683 20908
+ 15144 20904
+ 2782 20910
= 20911 3019
= 20910 1
+ 5656 20888
+ 2683 20914
+ 15144 20903
+ 2782 20916
= 20917 3019
= 20916 1
+ 5656 20887
+ 2683 20920
+ 15144 20902
+ 2782 20922
= 20923 3019
= 20922 1
+ 5656 20886
+ 2686 20926
+ 15144 20901
+ 2784 20928
= 20929 3530
= 20928 1
+ 5656 20885
+ 2686 20932
+ 15144 20900
+ 2784 20934
= 20935 3530
= 20934 1
+ 5656 20884
+ 2686 20938
+ 15144 20899
+ 2784 20940
= 20941 3530
= 20940 1
+ 5656 20883
+ 2691 20944
+ 15144 20898
+ 2786 20946
= 20947 4132
= 20946 1
+ 5656 20882
+ 2694 20950
+ 15144 20897
+ 2788 20952
= 20953 4533
= 20952 1
+ 5656 20881
+ 3931 20956
+ 15144 20896
+ 13157 20958
= 20959 13159
= 20958 1
+ 5656 20880
+ 3931 20962
+ 15144 20895
+ 13157 20964
= 20965 13159
= 20964 1
+ 5656 20879
+ 3931 20968
+ 15144 20894
+ 13157 20970
= 20971 13159
= 20970 1
+ 5656 20878
+ 4348 20974
+ 15144 20893
+ 15227 20976
= 20977 16224
= 20976 1
+ 5656 20877
+ 4348 20980
+ 15144 20892
+ 15227 20982
= 20983 16224
spec 20603 15150 20604
refl 20981
law 20986
subst 20984 20980 20697 20985 20987
spec 20603 20877 20604
subst 20979 20981 20698 20988 20989
refl 20975
law 20991
subst 20978 20974 20698 20990 20992
spec 20603 20878 20604
subst 20973 20975 20699 20993 20994
refl 20969
law 20996
subst 20972 20968 20699 20995 20997
spec 20621 20879 20622
subst 20967 20969 20700 20998 20999
refl 20963
law 21001
subst 20966 20962 20700 21000 21002
spec 20621 20880 20622
subst 20961 20963 20701 21003 21004
refl 20957
law 21006
subst 20960 20956 20701 21005 21007
spec 20621 20881 20622
subst 20955 20957 20702 21008 21009
refl 20951
law 21011
subst 20954 20950 20702 21010 21012
spec 20640 20882 20641
subst 20949 20951 20703 21013 21014
refl 20945
law 21016
subst 20948 20944 20703 21015 21017
spec 20649 20883 20650
subst 20943 20945 20704 21018 21019
refl 20939
law 21021
subst 20942 20938 20704 21020 21022
spec 20658 20884 20659
subst 20937 20939 20705 21023 21024
refl 20933
law 21026
subst 20936 20932 20705 21025 21027
spec 20658 20885 20659
subst 20931 20933 20706 21028 21029
refl 20927
law 21031
subst 20930 20926 20706 21030 21032
spec 20658 20886 20659
subst 20925 20927 20707 21033 21034
refl 20921
law 21036
subst 20924 20920 20707 21035 21037
spec 20677 20887 20678
subst 20919 20921 20708 21038 21039
refl 20915
law 21041
subst 20918 20914 20708 21040 21042
spec 20677 20888 20678
subst 20913 20915 20709 21043 21044
refl 20909
law 21046
subst 20912 20908 20709 21045 21047
spec 20677 20889 20678
subst 20907 20909 20710 21048 21049
+ 15211 15210
+ 5656 21051
+ 15246 15244
+ 15144 21053
= 21054 16692
= 21053 1
+ 4348 15149
+ 4348 21057
+ 4348 21058
+ 3931 21059
+ 3931 21060
+ 3931 21061
+ 2694 21062
+ 2691 21063
+ 2686 21064
+ 2686 21065
+ 2686 21066
+ 2683 21067
+ 2683 21068
+ 2683 21069
+ 15144 21070
+ 15227 15268
+ 15227 21072
+ 15227 21073
+ 13157 21074
+ 13157 21075
+ 13157 21076
+ 2788 21077
+ 2786 21078
+ 2784 21079
+ 2784 21080
+ 2784 21081
+ 2782 21082
+ 2782 21083
+ 2782 21084
+ 15147 21085
= 21086 1
+ 15144 21069
+ 2683 21088
+ 15147 21084
+ 2782 21090
= 21091 3019
= 21090 1
+ 15144 21068
+ 2683 21094
+ 15147 21083
+ 2782 21096
= 21097 3019
= 21096 1
+ 15144 21067
+ 2683 21100
+ 15147 21082
+ 2782 21102
= 21103 3019
= 21102 1
+ 15144 21066
+ 2686 21106
+ 15147 21081
+ 2784 21108
= 21109 3530
= 21108 1
+ 15144 21065
+ 2686 21112
+ 15147 21080
+ 2784 21114
= 21115 3530
= 21114 1
+ 15144 21064
+ 2686 21118
+ 15147 21079
+ 2784 21120
= 21121 3530
= 21120 1
+ 15144 21063
+ 2691 21124
+ 15147 21078
+ 2786 21126
= 21127 4132
= 21126 1
+ 15144 21062
+ 2694 21130
+ 15147 21077
+ 2788 21132
= 21133 4533
= 21132 1
+ 15144 21061
+ 3931 21136
+ 15147 21076
+ 13157 21138
= 21139 13159
= 21138 1
+ 15144 21060
+ 3931 21142
+ 15147 21075
+ 13157 21144
= 21145 13159
= 21144 1
+ 15144 21059
+ 3931 21148
+ 15147 21074
+ 13157 21150
= 21151 13159
= 21150 1
+ 15144 21058
+ 4348 21154
+ 15147 21073
+ 15227 21156
= 21157 16224
= 21156 1
+ 15144 21057
+ 4348 21160
+ 15147 21072
+ 15227 21162
= 21163 16224
+ 15147 16224
+ 15227 16706
= 21165 21166
spec 17908 4348 17909
spec 21167 15149 21168
refl 21161
law 21170
subst 21164 21160 20877 21169 21171
spec 21167 21057 21168
subst 21159 21161 20878 21172 21173
refl 21155
law 21175
subst 21158 21154 20878 21174 21176
spec 21167 21058 21168
subst 21153 21155 20879 21177 21178
refl 21149
law 21180
subst 21152 21148 20879 21179 21181
+ 15147 13159
+ 13157 16706
= 21183 21184
spec 17908 3931 17909
spec 21185 21059 21186
subst 21147 21149 20880 21182 21187
refl 21143
law 21189
subst 21146 21142 20880 21188 21190
spec 21185 21060 21186
subst 21141 21143 20881 21191 21192
refl 21137
law 21194
subst 21140 21136 20881 21193 21195
spec 21185 21061 21186
subst 21135 21137 20882 21196 21197
refl 21131
law 21199
subst 21134 21130 20882 21198 21200
+ 15147 4533
+ 2788 16706
= 21202 21203
spec 17908 2694 17909
spec 21204 21062 21205
subst 21129 21131 20883 21201 21206
refl 21125
law 21208
subst 21128 21124 20883 21207 21209
+ 15147 4132
+ 2786 16706
= 21211 21212
spec 17908 2691 17909
spec 21213 21063 21214
subst 21123 21125 20884 21210 21215
refl 21119
law 21217
subst 21122 21118 20884 21216 21218
+ 15147 3530
+ 2784 16706
= 21220 21221
spec 17908 2686 17909
spec 21222 21064 21223
subst 21117 21119 20885 21219 21224
refl 21113
law 21226
subst 21116 21112 20885 21225 21227
spec 21222 21065 21223
subst 21111 21113 20886 21228 21229
refl 21107
law 21231
subst 21110 21106 20886 21230 21232
spec 21222 21066 21223
subst 21105 21107 20887 21233 21234
refl 21101
law 21236
subst 21104 21100 20887 21235 21237
+ 15147 3019
+ 2782 16706
= 21239 21240
spec 17908 2683 17909
spec 21241 21067 21242
subst 21099 21101 20888 21238 21243
refl 21095
law 21245
subst 21098 21094 20888 21244 21246
spec 21241 21068 21242
subst 21093 21095 20889 21247 21248
refl 21089
law 21250
subst 21092 21088 20889 21249 21251
spec 21241 21069 21242
subst 21087 21089 20890 21252 21253
+ 15147 15210
+ 15144 21255
+ 15245 15244
+ 15147 21257
= 21258 16706
= 21257 1
+ 15147 15209
+ 2683 21261
+ 15245 15243
+ 2782 21263
= 21264 3019
= 21263 1
+ 15147 15208
+ 2683 21267
+ 15245 15242
+ 2782 21269
= 21270 3019
= 21269 1
+ 15147 15207
+ 2683 21273
+ 15245 15241
+ 2782 21275
= 21276 3019
= 21275 1
+ 15147 15206
+ 2686 21279
+ 15245 15240
+ 2784 21281
= 21282 3530
= 21281 1
+ 15147 15205
+ 2686 21285
+ 15245 15239
+ 2784 21287
= 21288 3530
= 21287 1
+ 15147 15204
+ 2686 21291
+ 15245 15238
+ 2784 21293
= 21294 3530
= 21293 1
+ 15147 15203
+ 2691 21297
+ 15245 15237
+ 2786 21299
= 21300 4132
= 21299 1
+ 15147 15202
+ 2694 21303
+ 15245 15236
+ 2788 21305
= 21306 4533
= 21305 1
+ 15147 15201
+ 3931 21309
+ 15245 15235
+ 13157 21311
= 21312 13159
= 21311 1
+ 15147 15200
+ 3931 21315
+ 15245 15234
+ 13157 21317
= 21318 13159
= 21317 1
+ 15147 15199
+ 3931 21321
+ 15245 15233
+ 13157 21323
= 21324 13159
= 21323 1
+ 15147 15198
+ 4348 21327
+ 15245 15232
+ 15227 21329
= 21330 16224
= 21329 1
+ 15147 15197
+ 4348 21333
+ 15245 15231
+ 15227 21335
= 21336 16224
= 21335 1
+ 15147 15196
+ 4348 21339
+ 15245 15230
+ 15227 21341
= 21342 16224
= 21341 1
+ 15147 15146
+ 15145 21345
+ 15245 15229
+ 15228 21347
= 21348 16708
spec 18007 15146 18008
refl 21346
law 21351
subst 21349 21345 15148 21350 21352
+ 15245 16708
+ 15228 17905
= 21354 21355
spec 18021 15145 18022
spec 21356 15146 21357
subst 21344 21346 15149 21353 21358
refl 21340
law 21360
subst 21343 21339 15149 21359 21361
+ 15245 16224
+ 15227 17905
= 21363 21364
spec 18021 4348 18022
spec 21365 15196 21366
subst 21338 21340 21057 21362 21367
refl 21334
law 21369
subst 21337 21333 21057 21368 21370
spec 21365 15197 21366
subst 21332 21334 21058 21371 21372
refl 21328
law 21374
subst 21331 21327 21058 21373 21375
spec 21365 15198 21366
subst 21326 21328 21059 21376 21377
refl 21322
law 21379
subst 21325 21321 21059 21378 21380
+ 15245 13159
+ 13157 17905
= 21382 21383
spec 18021 3931 18022
spec 21384 15199 21385
subst 21320 21322 21060 21381 21386
refl 21316
law 21388
subst 21319 21315 21060 21387 21389
spec 21384 15200 21385
subst 21314 21316 21061 21390 21391
refl 21310
law 21393
subst 21313 21309 21061 21392 21394
spec 21384 15201 21385
subst 21308 21310 21062 21395 21396
refl 21304
law 21398
subst 21307 21303 21062 21397 21399
+ 15245 4533
+ 2788 17905
= 21401 21402
spec 18021 2694 18022
spec 21403 15202 21404
subst 21302 21304 21063 21400 21405
refl 21298
law 21407
subst 21301 21297 21063 21406 21408
+ 15245 4132
+ 2786 17905
= 21410 21411
spec 18021 2691 18022
spec 21412 15203 21413
subst 21296 21298 21064 21409 21414
refl 21292
law 21416
subst 21295 21291 21064 21415 21417
+ 15245 3530
+ 2784 17905
= 21419 21420
spec 18021 2686 18022
spec 21421 15204 21422
subst 21290 21292 21065 21418 21423
refl 21286
law 21425
subst 21289 21285 21065 21424 21426
spec 21421 15205 21422
subst 21284 21286 21066 21427 21428
refl 21280
law 21430
subst 21283 21279 21066 21429 21431
spec 21421 15206 21422
subst 21278 21280 21067 21432 21433
refl 21274
law 21435
subst 21277 21273 21067 21434 21436
+ 15245 3019
+ 2782 17905
= 21438 21439
spec 18021 2683 18022
spec 21440 15207 21441
subst 21272 21274 21068 21437 21442
refl 21268
law 21444
subst 21271 21267 21068 21443 21445
spec 21440 15208 21441
subst 21266 21268 21069 21446 21447
refl 21262
law 21449
subst 21265 21261 21069 21448 21450
spec 21440 15209 21441
subst 21260 21262 21070 21451 21452
refl 21256
law 21454
subst 21259 21255 21070 21453 21455
spec 18069 15210 18075
subst 21056 21256 21071 21456 21457
subst 21056 21071 20890 21254 21458
refl 21052
law 21460
subst 21055 21051 20890 21459 21461
spec 18084 15210 18090
subst 20876 21052 20891 21462 21463
subst 20876 20891 20710 21050 21464
refl 20872
law 21466
subst 20875 20871 20710 21465 21467
spec 18099 15210 18100
subst 20696 20872 20711 21468 21469
subst 20696 20711 20506 20870 21470
refl 20692
law 21472
subst 20695 20691 20506 21471 21473
spec 18109 15210 18110
subst 20492 20692 20507 21474 21475
subst 20492 20507 20398 20690 21476
refl 20488
law 21478
subst 20491 20487 20398 21477 21479
spec 18119 15210 18125
subst 20390 20488 20399 21480 21481
subst 20390 20399 20296 20486 21482
refl 20386
law 21484
subst 20389 20385 20296 21483 21485
spec 18134 15210 18135
subst 20288 20386 20297 21486 21487
subst 20288 20297 20178 20384 21488
refl 20284
law 21490
subst 20287 20283 20178 21489 21491
spec 18144 15210 18145
subst 20170 20284 20179 21492 21493
subst 20170 20179 20072 20282 21494
refl 20166
law 21496
subst 20169 20165 20072 21495 21497
+ 15253 1
+ 2805 18142
= 21499 21500
+ 5378 5
+ 21502 1
= 21503 5379
all 21504
spec 23 2695 1313
spec 21505 15217 21506
spec 21501 15210 21507
subst 20064 20166 20073 21498 21508
subst 20064 20073 19994 20164 21509
refl 20060
law 21511
subst 20063 20059 19994 21510 21512
+ 15254 1
+ 2695 21499
= 21514 21515
spec 5435 15218 5436
spec 21516 15210 21517
subst 19988 20060 19995 21513 21518
subst 19988 19995 19918 20058 21519
refl 19984
law 21521
subst 19987 19983 19918 21520 21522
+ 15255 1
+ 2690 21514
= 21524 21525
spec 5450 15219 5451
spec 21526 15210 21527
subst 19912 19984 19919 21523 21528
subst 19912 19919 19842 19982 21529
refl 19908
law 21531
subst 19911 19907 19842 21530 21532
+ 15256 1
+ 2690 21524
= 21534 21535
spec 5450 15220 5451
spec 21536 15210 21537
subst 19836 19908 19843 21533 21538
subst 19836 19843 19766 19906 21539
refl 19832
law 21541
subst 19835 19831 19766 21540 21542
+ 15257 1
+ 2690 21534
= 21544 21545
spec 5450 15221 5451
spec 21546 15210 21547
subst 19760 19832 19767 21543 21548
subst 19760 19767 15175 19830 21549
refl 19756
law 21551
subst 19759 19755 15175 21550 21552
+ 15258 1
+ 2687 21544
= 21554 21555
spec 5485 15222 5486
spec 21556 15210 21557
subst 19754 19756 15176 21553 21558
refl 19750
law 21560
subst 19753 19749 15176 21559 21561
+ 15259 1
+ 2687 21554
= 21563 21564
spec 5485 15223 5486
spec 21565 15210 21566
subst 19748 19750 15177 21562 21567
refl 19744
law 21569
subst 19747 19743 15177 21568 21570
+ 15260 1
+ 2687 21563
= 21572 21573
spec 5485 15224 5486
spec 21574 15210 21575
subst 19742 19744 15178 21571 21576
+ 15225 988
+ 15260 15141
= 21579 21572
= 15141 1
+ 15202 10161
+ 15236 10176
= 21583 1
+ 2694 15201
+ 2691 21585
+ 2686 21586
+ 2686 21587
+ 2686 21588
+ 2683 21589
+ 2683 21590
+ 2683 21591
+ 3931 21592
+ 2788 15235
+ 2786 21594
+ 2784 21595
+ 2784 21596
+ 2784 21597
+ 2782 21598
+ 2782 21599
+ 2782 21600
+ 13157 21601
= 21602 1
+ 3931 21591
+ 2683 21604
+ 13157 21600
+ 2782 21606
= 21607 3019
= 21606 1
+ 3931 21590
+ 2683 21610
+ 13157 21599
+ 2782 21612
= 21613 3019
= 21612 1
+ 3931 21589
+ 2683 21616
+ 13157 21598
+ 2782 21618
= 21619 3019
= 21618 1
+ 3931 21588
+ 2686 21622
+ 13157 21597
+ 2784 21624
= 21625 3530
= 21624 1
+ 3931 21587
+ 2686 21628
+ 13157 21596
+ 2784 21630
= 21631 3530
= 21630 1
+ 3931 21586
+ 2686 21634
+ 13157 21595
+ 2784 21636
= 21637 3530
= 21636 1
+ 3931 21585
+ 2691 21640
+ 13157 21594
+ 2786 21642
= 21643 4132
+ 13157 4533
+ 2788 13159
= 21645 21646
spec 15781 2694 15782
spec 21647 15201 21648
refl 21641
law 21650
subst 21644 21640 15203 21649 21651
+ 13157 4132
+ 2786 13159
= 21653 21654
spec 15781 2691 15782
spec 21655 21585 21656
subst 21639 21641 15204 21652 21657
refl 21635
law 21659
subst 21638 21634 15204 21658 21660
spec 19177 21586 19178
subst 21633 21635 15205 21661 21662
refl 21629
law 21664
subst 21632 21628 15205 21663 21665
spec 19177 21587 19178
subst 21627 21629 15206 21666 21667
refl 21623
law 21669
subst 21626 21622 15206 21668 21670
spec 19177 21588 19178
subst 21621 21623 15207 21671 21672
refl 21617
law 21674
subst 21620 21616 15207 21673 21675
spec 19482 21589 19483
subst 21615 21617 15208 21676 21677
refl 21611
law 21679
subst 21614 21610 15208 21678 21680
spec 19482 21590 19483
subst 21609 21611 15209 21681 21682
refl 21605
law 21684
subst 21608 21604 15209 21683 21685
spec 19482 21591 19483
subst 21603 21605 15210 21686 21687
+ 15201 10161
+ 3931 21689
+ 15235 10176
+ 13157 21691
= 21692 13159
= 21691 1
+ 2694 15200
+ 2691 21695
+ 2686 21696
+ 2686 21697
+ 2686 21698
+ 2683 21699
+ 2683 21700
+ 2683 21701
+ 3931 21702
+ 2788 15234
+ 2786 21704
+ 2784 21705
+ 2784 21706
+ 2784 21707
+ 2782 21708
+ 2782 21709
+ 2782 21710
+ 13157 21711
= 21712 1
+ 3931 21701
+ 2683 21714
+ 13157 21710
+ 2782 21716
= 21717 3019
= 21716 1
+ 3931 21700
+ 2683 21720
+ 13157 21709
+ 2782 21722
= 21723 3019
= 21722 1
+ 3931 21699
+ 2683 21726
+ 13157 21708
+ 2782 21728
= 21729 3019
= 21728 1
+ 3931 21698
+ 2686 21732
+ 13157 21707
+ 2784 21734
= 21735 3530
= 21734 1
+ 3931 21697
+ 2686 21738
+ 13157 21706
+ 2784 21740
= 21741 3530
= 21740 1
+ 3931 21696
+ 2686 21744
+ 13157 21705
+ 2784 21746
= 21747 3530
= 21746 1
+ 3931 21695
+ 2691 21750
+ 13157 21704
+ 2786 21752
= 21753 4132
spec 21647 15200 21648
refl 21751
law 21756
subst 21754 21750 21585 21755 21757
spec 21655 21695 21656
subst 21749 21751 21586 21758 21759
refl 21745
law 21761
subst 21748 21744 21586 21760 21762
spec 19177 21696 19178
subst 21743 21745 21587 21763 21764
refl 21739
law 21766
subst 21742 21738 21587 21765 21767
spec 19177 21697 19178
subst 21737 21739 21588 21768 21769
refl 21733
law 21771
subst 21736 21732 21588 21770 21772
spec 19177 21698 19178
subst 21731 21733 21589 21773 21774
refl 21727
law 21776
subst 21730 21726 21589 21775 21777
spec 19482 21699 19483
subst 21725 21727 21590 21778 21779
refl 21721
law 21781
subst 21724 21720 21590 21780 21782
spec 19482 21700 19483
subst 21719 21721 21591 21783 21784
refl 21715
law 21786
subst 21718 21714 21591 21785 21787
spec 19482 21701 19483
subst 21713 21715 21592 21788 21789
+ 15200 10161
+ 3931 21791
+ 15234 10176
+ 13157 21793
= 21794 13159
= 21793 1
+ 2694 15199
+ 2691 21797
+ 2686 21798
+ 2686 21799
+ 2686 21800
+ 2683 21801
+ 2683 21802
+ 2683 21803
+ 3931 21804
+ 2788 15233
+ 2786 21806
+ 2784 21807
+ 2784 21808
+ 2784 21809
+ 2782 21810
+ 2782 21811
+ 2782 21812
+ 13157 21813
= 21814 1
+ 3931 21803
+ 2683 21816
+ 13157 21812
+ 2782 21818
= 21819 3019
= 21818 1
+ 3931 21802
+ 2683 21822
+ 13157 21811
+ 2782 21824
= 21825 3019
= 21824 1
+ 3931 21801
+ 2683 21828
+ 13157 21810
+ 2782 21830
= 21831 3019
= 21830 1
+ 3931 21800
+ 2686 21834
+ 13157 21809
+ 2784 21836
= 21837 3530
= 21836 1
+ 3931 21799
+ 2686 21840
+ 13157 21808
+ 2784 21842
= 21843 3530
= 21842 1
+ 3931 21798
+ 2686 21846
+ 13157 21807
+ 2784 21848
= 21849 3530
= 21848 1
+ 3931 21797
+ 2691 21852
+ 13157 21806
+ 2786 21854
= 21855 4132
spec 21647 15199 21648
refl 21853
law 21858
subst 21856 21852 21695 21857 21859
spec 21655 21797 21656
subst 21851 21853 21696 21860 21861
refl 21847
law 21863
subst 21850 21846 21696 21862 21864
spec 19177 21798 19178
subst 21845 21847 21697 21865 21866
refl 21841
law 21868
subst 21844 21840 21697 21867 21869
spec 19177 21799 19178
subst 21839 21841 21698 21870 21871
refl 21835
law 21873
subst 21838 21834 21698 21872 21874
spec 19177 21800 19178
subst 21833 21835 21699 21875 21876
refl 21829
law 21878
subst 21832 21828 21699 21877 21879
spec 19482 21801 19483
subst 21827 21829 21700 21880 21881
refl 21823
law 21883
subst 21826 21822 21700 21882 21884
spec 19482 21802 19483
subst 21821 21823 21701 21885 21886
refl 21817
law 21888
subst 21820 21816 21701 21887 21889
spec 19482 21803 19483
subst 21815 21817 21702 21890 21891
+ 15199 10161
+ 3931 21893
+ 15233 10176
+ 13157 21895
= 21896 13159
= 21895 1
+ 2694 15198
+ 2691 21899
+ 2686 21900
+ 2686 21901
+ 2686 21902
+ 2683 21903
+ 2683 21904
+ 2683 21905
+ 4348 21906
+ 2788 15232
+ 2786 21908
+ 2784 21909
+ 2784 21910
+ 2784 21911
+ 2782 21912
+ 2782 21913
+ 2782 21914
+ 15227 21915
= 21916 1
+ 4348 21905
+ 2683 21918
+ 15227 21914
+ 2782 21920
= 21921 3019
= 21920 1
+ 4348 21904
+ 2683 21924
+ 15227 21913
+ 2782 21926
= 21927 3019
= 21926 1
+ 4348 21903
+ 2683 21930
+ 15227 21912
+ 2782 21932
= 21933 3019
= 21932 1
+ 4348 21902
+ 2686 21936
+ 15227 21911
+ 2784 21938
= 21939 3530
= 21938 1
+ 4348 21901
+ 2686 21942
+ 15227 21910
+ 2784 21944
= 21945 3530
= 21944 1
+ 4348 21900
+ 2686 21948
+ 15227 21909
+ 2784 21950
= 21951 3530
= 21950 1
+ 4348 21899
+ 2691 21954
+ 15227 21908
+ 2786 21956
= 21957 4132
+ 15227 4533
+ 2788 16224
= 21959 21960
spec 16231 2694 16232
spec 21961 15198 21962
refl 21955
law 21964
subst 21958 21954 21797 21963 21965
+ 15227 4132
+ 2786 16224
= 21967 21968
spec 16231 2691 16232
spec 21969 21899 21970
subst 21953 21955 21798 21966 21971
refl 21949
law 21973
subst 21952 21948 21798 21972 21974
spec 19333 21900 19334
subst 21947 21949 21799 21975 21976
refl 21943
law 21978
subst 21946 21942 21799 21977 21979
spec 19333 21901 19334
subst 21941 21943 21800 21980 21981
refl 21937
law 21983
subst 21940 21936 21800 21982 21984
spec 19333 21902 19334
subst 21935 21937 21801 21985 21986
refl 21931
law 21988
subst 21934 21930 21801 21987 21989
+ 15227 3019
+ 2782 16224
= 21991 21992
spec 16231 2683 16232
spec 21993 21903 21994
subst 21929 21931 21802 21990 21995
refl 21925
law 21997
subst 21928 21924 21802 21996 21998
spec 21993 21904 21994
subst 21923 21925 21803 21999 22000
refl 21919
law 22002
subst 21922 21918 21803 22001 22003
spec 21993 21905 21994
subst 21917 21919 21804 22004 22005
+ 15198 10161
+ 4348 22007
+ 15232 10176
+ 15227 22009
= 22010 16224
= 22009 1
+ 2694 15197
+ 2691 22013
+ 2686 22014
+ 2686 22015
+ 2686 22016
+ 2683 22017
+ 2683 22018
+ 2683 22019
+ 4348 22020
+ 2788 15231
+ 2786 22022
+ 2784 22023
+ 2784 22024
+ 2784 22025
+ 2782 22026
+ 2782 22027
+ 2782 22028
+ 15227 22029
= 22030 1
+ 4348 22019
+ 2683 22032
+ 15227 22028
+ 2782 22034
= 22035 3019
= 22034 1
+ 4348 22018
+ 2683 22038
+ 15227 22027
+ 2782 22040
= 22041 3019
= 22040 1
+ 4348 22017
+ 2683 22044
+ 15227 22026
+ 2782 22046
= 22047 3019
= 22046 1
+ 4348 22016
+ 2686 22050
+ 15227 22025
+ 2784 22052
= 22053 3530
= 22052 1
+ 4348 22015
+ 2686 22056
+ 15227 22024
+ 2784 22058
= 22059 3530
= 22058 1
+ 4348 22014
+ 2686 22062
+ 15227 22023
+ 2784 22064
= 22065 3530
= 22064 1
+ 4348 22013
+ 2691 22068
+ 15227 22022
+ 2786 22070
= 22071 4132
spec 21961 15197 21962
refl 22069
law 22074
subst 22072 22068 21899 22073 22075
spec 21969 22013 21970
subst 22067 22069 21900 22076 22077
refl 22063
law 22079
subst 22066 22062 21900 22078 22080
spec 19333 22014 19334
subst 22061 22063 21901 22081 22082
refl 22057
law 22084
subst 22060 22056 21901 22083 22085
spec 19333 22015 19334
subst 22055 22057 21902 22086 22087
refl 22051
law 22089
subst 22054 22050 21902 22088 22090
spec 19333 22016 19334
subst 22049 22051 21903 22091 22092
refl 22045
law 22094
subst 22048 22044 21903 22093 22095
spec 21993 22017 21994
subst 22043 22045 21904 22096 22097
refl 22039
law 22099
subst 22042 22038 21904 22098 22100
spec 21993 22018 21994
subst 22037 22039 21905 22101 22102
refl 22033
law 22104
subst 22036 22032 21905 22103 22105
spec 21993 22019 21994
subst 22031 22033 21906 22106 22107
+ 15197 10161
+ 4348 22109
+ 15231 10176
+ 15227 22111
= 22112 16224
= 22111 1
+ 2686 18598
+ 2686 22115
+ 2686 22116
+ 2683 22117
+ 2683 22118
+ 2683 22119
+ 4348 22120
+ 2784 18612
+ 2784 22122
+ 2784 22123
+ 2782 22124
+ 2782 22125
+ 2782 22126
+ 15227 22127
= 22128 1
+ 4348 22119
+ 2683 22130
+ 15227 22126
+ 2782 22132
= 22133 3019
= 22132 1
+ 4348 22118
+ 2683 22136
+ 15227 22125
+ 2782 22138
= 22139 3019
= 22138 1
+ 4348 22117
+ 2683 22142
+ 15227 22124
+ 2782 22144
= 22145 3019
= 22144 1
+ 4348 22116
+ 2686 22148
+ 15227 22123
+ 2784 22150
= 22151 3530
= 22150 1
+ 4348 22115
+ 2686 22154
+ 15227 22122
+ 2784 22156
= 22157 3530
= 22156 1
+ 4348 18598
+ 2686 22160
+ 15227 18612
+ 2784 22162
= 22163 3530
= 22162 1
+ 4348 18597
+ 2691 22166
+ 15227 18611
+ 2786 22168
= 22169 4132
spec 21961 15196 21962
refl 22167
law 22172
subst 22170 22166 22013 22171 22173
spec 21969 18597 21970
subst 22165 22167 22014 22174 22175
refl 22161
law 22177
subst 22164 22160 22014 22176 22178
spec 19333 18598 19334
subst 22159 22161 22015 22179 22180
refl 22155
law 22182
subst 22158 22154 22015 22181 22183
spec 19333 22115 19334
subst 22153 22155 22016 22184 22185
refl 22149
law 22187
subst 22152 22148 22016 22186 22188
spec 19333 22116 19334
subst 22147 22149 22017 22189 22190
refl 22143
law 22192
subst 22146 22142 22017 22191 22193
spec 21993 22117 21994
subst 22141 22143 22018 22194 22195
refl 22137
law 22197
subst 22140 22136 22018 22196 22198
spec 21993 22118 21994
subst 22135 22137 22019 22199 22200
refl 22131
law 22202
subst 22134 22130 22019 22201 22203
spec 21993 22119 21994
subst 22129 22131 22020 22204 22205
+ 15196 10161
+ 4348 22207
+ 15230 10176
+ 15227 22209
= 22210 16224
= 22209 1
+ 2691 19607
+ 2686 22213
+ 2686 22214
+ 2686 22215
+ 2683 22216
+ 2683 22217
+ 2683 22218
+ 15145 22219
+ 2786 19610
+ 2784 22221
+ 2784 22222
+ 2784 22223
+ 2782 22224
+ 2782 22225
+ 2782 22226
+ 15228 22227
= 22228 1
+ 15145 22218
+ 2683 22230
+ 15228 22226
+ 2782 22232
= 22233 3019
= 22232 1
+ 15145 22217
+ 2683 22236
+ 15228 22225
+ 2782 22238
= 22239 3019
= 22238 1
+ 15145 22216
+ 2683 22242
+ 15228 22224
+ 2782 22244
= 22245 3019
= 22244 1
+ 15145 22215
+ 2686 22248
+ 15228 22223
+ 2784 22250
= 22251 3530
= 22250 1
+ 15145 22214
+ 2686 22254
+ 15228 22222
+ 2784 22256
= 22257 3530
= 22256 1
+ 15145 22213
+ 2686 22260
+ 15228 22221
+ 2784 22262
= 22263 3530
= 22262 1
+ 15228 4132
= 22266 19627
spec 16716 2691 16717
spec 22267 19607 22268
subst 22265 19614 18598 19625 22269
refl 22261
law 22271
subst 22264 22260 18598 22270 22272
spec 18909 22213 18910
subst 22259 22261 22115 22273 22274
refl 22255
law 22276
subst 22258 22254 22115 22275 22277
spec 18909 22214 18910
subst 22253 22255 22116 22278 22279
refl 22249
law 22281
subst 22252 22248 22116 22280 22282
spec 18909 22215 18910
subst 22247 22249 22117 22283 22284
refl 22243
law 22286
subst 22246 22242 22117 22285 22287
spec 18928 22216 18929
subst 22241 22243 22118 22288 22289
refl 22237
law 22291
subst 22240 22236 22118 22290 22292
spec 18928 22217 18929
subst 22235 22237 22119 22293 22294
refl 22231
law 22296
subst 22234 22230 22119 22295 22297
spec 18928 22218 18929
subst 22229 22231 22120 22298 22299
+ 15146 10161
+ 15145 22301
+ 15229 10176
+ 15228 22303
= 22304 16708
= 22303 1
+ 15146 10160
+ 2683 22307
+ 15229 10175
+ 2782 22309
= 22310 3019
= 22309 1
+ 15146 10159
+ 2683 22313
+ 15229 10174
+ 2782 22315
= 22316 3019
= 22315 1
+ 15146 10158
+ 2683 22319
+ 15229 10173
+ 2782 22321
= 22322 3019
= 22321 1
+ 15146 10157
+ 2686 22325
+ 15229 10172
+ 2784 22327
= 22328 3530
= 22327 1
+ 15146 10156
+ 2686 22331
+ 15229 10171
+ 2784 22333
= 22334 3530
= 22333 1
+ 15146 10155
+ 2686 22337
+ 15229 10170
+ 2784 22339
= 22340 3530
= 22339 1
+ 15146 2694
+ 2691 22343
+ 15229 2788
+ 2786 22345
= 22346 4132
spec 19014 2694 19015
refl 22344
law 22349
subst 22347 22343 19607 22348 22350
+ 15229 4132
+ 2786 16904
= 22352 22353
spec 16912 2691 16913
spec 22354 2694 22355
subst 22342 22344 22213 22351 22356
refl 22338
law 22358
subst 22341 22337 22213 22357 22359
spec 19055 10155 19056
subst 22336 22338 22214 22360 22361
refl 22332
law 22363
subst 22335 22331 22214 22362 22364
spec 19055 10156 19056
subst 22330 22332 22215 22365 22366
refl 22326
law 22368
subst 22329 22325 22215 22367 22369
spec 19055 10157 19056
subst 22324 22326 22216 22370 22371
refl 22320
law 22373
subst 22323 22319 22216 22372 22374
spec 19074 10158 19075
subst 22318 22320 22217 22375 22376
refl 22314
law 22378
subst 22317 22313 22217 22377 22379
spec 19074 10159 19075
subst 22312 22314 22218 22380 22381
refl 22308
law 22383
subst 22311 22307 22218 22382 22384
spec 19074 10160 19075
subst 22306 22308 22219 22385 22386
refl 22302
law 22388
subst 22305 22301 22219 22387 22389
spec 17015 10161 17021
subst 22212 22302 22220 22390 22391
subst 22212 22220 22120 22300 22392
refl 22208
law 22394
subst 22211 22207 22120 22393 22395
spec 17030 10161 17036
subst 22114 22208 22121 22396 22397
subst 22114 22121 22020 22206 22398
refl 22110
law 22400
subst 22113 22109 22020 22399 22401
spec 17045 10161 17046
subst 22012 22110 22021 22402 22403
subst 22012 22021 21906 22108 22404
refl 22008
law 22406
subst 22011 22007 21906 22405 22407
spec 17055 10161 17056
subst 21898 22008 21907 22408 22409
subst 21898 21907 21804 22006 22410
refl 21894
law 22412
subst 21897 21893 21804 22411 22413
spec 17065 10161 17071
subst 21796 21894 21805 22414 22415
subst 21796 21805 21702 21892 22416
refl 21792
law 22418
subst 21795 21791 21702 22417 22419
spec 17080 10161 17081
subst 21694 21792 21703 22420 22421
subst 21694 21703 21592 21790 22422
refl 21690
law 22424
subst 21693 21689 21592 22423 22425
spec 17090 10161 17091
subst 21584 21690 21593 22426 22427
subst 21584 21593 15210 21688 22428
+ 15202 987
+ 15236 2666
= 22431 17088
refl 22430
law 22433
subst 22432 987 10161 11280 22434
+ 1 2666
= 15141 22436
= 15140 1
+ 15196 18603
+ 15230 18617
= 22440 1
+ 15145 18978
+ 15228 18980
= 22443 16708
refl 22442
law 22445
subst 22444 18978 18783 19049 22446
spec 17015 18603 17021
subst 22441 22442 18835 22447 22448
subst 22441 18835 15202 18903 22449
+ 15196 979
+ 15230 15139
= 22452 17013
= 15139 1
+ 19119 18600
+ 19128 18614
= 22456 1
+ 19118 18600
+ 3931 22458
+ 19127 18614
+ 13157 22460
= 22461 13159
spec 19260 18600 19261
refl 22459
law 22464
subst 22462 22458 18602 22463 22465
spec 19270 18600 19271
subst 22457 22459 18603 22466 22467
+ 19119 978
+ 19128 15138
= 22470 19268
= 15138 1
* 6462 283
* 6465 676
= 22474 1
* 6461 283
+ 19381 22476
* 6464 676
+ 1024 22478
= 22479 1
+ 4348 22476
+ 15227 22478
= 22482 16224
= 22478 1
+ 19381 19381
+ 1024 1024
= 22486 1
+ 4348 19381
+ 15227 1024
= 22489 16224
refl 22488
law 22491
subst 22490 19381 4348 19388 22492
= 22486 19392
refl 22485
law 22495
subst 22494 19381 4348 19388 22496
subst 22487 22488 18599 22493 22497
spec 6499 283 6506
subst 22484 22485 18599 22498 22499
refl 22481
law 22501
subst 22483 22476 18599 22500 22502
+ 1 22478
= 22479 22504
refl 22477
law 22506
subst 22505 19381 4348 19388 22507
subst 22480 22481 18600 22503 22508
spec 6520 283 6521
subst 22475 22477 18600 22509 22510
= 15138 6006
refl 978
law 22513
subst 22512 970 6462 6593 22514
subst 22472 22473 18600 22511 22515
refl 22469
law 22517
subst 22471 978 18600 22516 22518
+ 1 15138
= 15139 22520
= 15137 1
* 6465 132
* 6605 283
= 22524 1
* 6464 132
+ 12567 22526
* 6604 283
+ 1022 22528
= 22529 1
+ 3931 22526
+ 13157 22528
= 22532 13159
= 22528 1
+ 12567 12567
+ 1022 1022
= 22536 1
+ 3931 12567
+ 13157 1022
= 22539 13159
refl 22538
law 22541
subst 22540 12567 3931 19536 22542
= 22536 19540
refl 22535
law 22545
subst 22544 12567 3931 19536 22546
subst 22537 22538 19118 22543 22547
spec 6633 132 6640
subst 22534 22535 19118 22548 22549
refl 22531
law 22551
subst 22533 22526 19118 22550 22552
+ 1 22528
= 22529 22554
refl 22527
law 22556
subst 22555 12567 3931 19536 22557
subst 22530 22531 19119 22553 22558
spec 6654 132 6655
subst 22525 22527 19119 22559 22560
= 15137 2681
refl 977
law 22563
subst 22562 965 6465 6720 22564
subst 22522 22523 19119 22561 22565
refl 979
law 22567
subst 22521 977 19119 22566 22568
subst 22454 22469 22455 22519 22569
subst 22454 22455 18603 22468 22570
refl 22451
law 22572
subst 22453 979 18603 22571 22573
+ 1 15139
= 15140 22575
= 15136 1
+ 15145 975
+ 15228 15135
= 22579 16708
refl 22578
law 22581
subst 22580 975 15146 19646 22582
= 15136 19650
refl 976
law 22585
subst 22584 974 15145 19691 22586
subst 22577 22578 15196 22583 22587
refl 980
law 22589
subst 22576 976 15196 22588 22590
subst 22438 22451 22439 22574 22591
subst 22438 22439 15202 22450 22592
refl 988
law 22594
subst 22437 980 15202 22593 22595
subst 21581 22430 21582 22435 22596
subst 21581 21582 15210 22429 22597
refl 21578
law 22599
subst 21580 988 15210 22598 22600
+ 1 15141
= 15142 22602
= 15133 1
+ 2687 18162
+ 2687 22605
+ 2687 22606
+ 2682 22607
+ 2682 22608
+ 2682 22609
+ 17740 22610
+ 2690 18168
+ 2690 22612
+ 2690 22613
+ 2687 22614
+ 2687 22615
+ 2687 22616
+ 17749 22617
= 22618 1
+ 2687 15218
+ 2687 22620
+ 2687 22621
+ 2682 22622
+ 2682 22623
+ 2682 22624
+ 2690 22625
+ 2690 15253
+ 2690 22627
+ 2690 22628
+ 2687 22629
+ 2687 22630
+ 2687 22631
+ 2695 22632
= 22633 1
+ 2690 22624
+ 2682 22635
+ 2695 22631
+ 2687 22637
= 22638 3010
= 22637 1
+ 2690 22623
+ 2682 22641
+ 2695 22630
+ 2687 22643
= 22644 3010
= 22643 1
+ 2690 22622
+ 2682 22647
+ 2695 22629
+ 2687 22649
= 22650 3010
= 22649 1
+ 2690 22621
+ 2687 22653
+ 2695 22628
+ 2690 22655
= 22656 3912
= 22655 1
+ 2690 22620
+ 2687 22659
+ 2695 22627
+ 2690 22661
= 22662 3912
spec 6218 15218 6219
refl 22660
law 22665
subst 22663 22659 15220 22664 22666
spec 6218 22620 6219
subst 22658 22660 15221 22667 22668
refl 22654
law 22670
subst 22657 22653 15221 22669 22671
spec 6218 22621 6219
subst 22652 22654 15222 22672 22673
refl 22648
law 22675
subst 22651 22647 15222 22674 22676
spec 6236 22622 6237
subst 22646 22648 15223 22677 22678
refl 22642
law 22680
subst 22645 22641 15223 22679 22681
spec 6236 22623 6237
subst 22640 22642 15224 22682 22683
refl 22636
law 22685
subst 22639 22635 15224 22684 22686
spec 6236 22624 6237
subst 22634 22636 15225 22687 22688
+ 17739 22610
+ 2690 22690
+ 17748 22617
+ 2695 22692
= 22693 4130
= 22692 1
+ 2687 15217
+ 2687 22696
+ 2687 22697
+ 2682 22698
+ 2682 22699
+ 2682 22700
+ 2695 22701
+ 2690 15252
+ 2690 22703
+ 2690 22704
+ 2687 22705
+ 2687 22706
+ 2687 22707
+ 2805 22708
= 22709 1
+ 2695 22700
+ 2682 22711
+ 2805 22707
+ 2687 22713
= 22714 3010
= 22713 1
+ 2695 22699
+ 2682 22717
+ 2805 22706
+ 2687 22719
= 22720 3010
= 22719 1
+ 2695 22698
+ 2682 22723
+ 2805 22705
+ 2687 22725
= 22726 3010
= 22725 1
+ 2695 22697
+ 2687 22729
+ 2805 22704
+ 2690 22731
= 22732 3912
= 22731 1
+ 2695 22696
+ 2687 22735
+ 2805 22703
+ 2690 22737
= 22738 3912
spec 6291 15217 6292
refl 22736
law 22741
subst 22739 22735 22620 22740 22742
spec 6291 22696 6292
subst 22734 22736 22621 22743 22744
refl 22730
law 22746
subst 22733 22729 22621 22745 22747
spec 6291 22697 6292
subst 22728 22730 22622 22748 22749
refl 22724
law 22751
subst 22727 22723 22622 22750 22752
spec 6305 22698 6306
subst 22722 22724 22623 22753 22754
refl 22718
law 22756
subst 22721 22717 22623 22755 22757
spec 6305 22699 6306
subst 22716 22718 22624 22758 22759
refl 22712
law 22761
subst 22715 22711 22624 22760 22762
spec 6305 22700 6306
subst 22710 22712 22625 22763 22764
+ 15211 22610
+ 2695 22766
+ 15246 22617
+ 2805 22768
= 22769 5276
= 22768 1
+ 2687 18176
+ 2687 22772
+ 2687 22773
+ 2682 22774
+ 2682 22775
+ 2682 22776
+ 15144 22777
+ 2690 18183
+ 2690 22779
+ 2690 22780
+ 2687 22781
+ 2687 22782
+ 2687 22783
+ 15147 22784
= 22785 1
+ 15144 22776
+ 2682 22787
+ 15147 22783
+ 2687 22789
= 22790 3010
= 22789 1
+ 15144 22775
+ 2682 22793
+ 15147 22782
+ 2687 22795
= 22796 3010
= 22795 1
+ 15144 22774
+ 2682 22799
+ 15147 22781
+ 2687 22801
= 22802 3010
= 22801 1
+ 15144 22773
+ 2687 22805
+ 15147 22780
+ 2690 22807
= 22808 3912
= 22807 1
+ 15144 22772
+ 2687 22811
+ 15147 22779
+ 2690 22813
= 22814 3912
= 22813 1
+ 2687 18177
+ 2690 18184
= 22818 3912
refl 22817
law 22820
subst 22819 18177 15217 18248 22821
spec 17926 18176 17927
subst 22816 22817 22696 22822 22823
refl 22812
law 22825
subst 22815 22811 22696 22824 22826
spec 17926 22772 17927
subst 22810 22812 22697 22827 22828
refl 22806
law 22830
subst 22809 22805 22697 22829 22831
spec 17926 22773 17927
subst 22804 22806 22698 22832 22833
refl 22800
law 22835
subst 22803 22799 22698 22834 22836
spec 17945 22774 17946
subst 22798 22800 22699 22837 22838
refl 22794
law 22840
subst 22797 22793 22699 22839 22841
spec 17945 22775 17946
subst 22792 22794 22700 22842 22843
refl 22788
law 22845
subst 22791 22787 22700 22844 22846
spec 17945 22776 17946
subst 22786 22788 22701 22847 22848
+ 15147 22610
+ 15144 22850
+ 15245 22617
+ 15147 22852
= 22853 16706
= 22852 1
+ 15147 22609
+ 2682 22856
+ 15245 22616
+ 2687 22858
= 22859 3010
= 22858 1
+ 15147 22608
+ 2682 22862
+ 15245 22615
+ 2687 22864
= 22865 3010
= 22864 1
+ 15147 22607
+ 2682 22868
+ 15245 22614
+ 2687 22870
= 22871 3010
= 22870 1
+ 15147 22606
+ 2687 22874
+ 15245 22613
+ 2690 22876
= 22877 3912
= 22876 1
+ 15147 22605
+ 2687 22880
+ 15245 22612
+ 2690 22882
= 22883 3912
= 22882 1
+ 2687 18249
+ 2690 18251
= 22887 3912
refl 22886
law 22889
subst 22888 18249 18176 18317 22890
spec 18031 18162 18032
subst 22885 22886 22772 22891 22892
refl 22881
law 22894
subst 22884 22880 22772 22893 22895
spec 18031 22605 18032
subst 22879 22881 22773 22896 22897
refl 22875
law 22899
subst 22878 22874 22773 22898 22900
spec 18031 22606 18032
subst 22873 22875 22774 22901 22902
refl 22869
law 22904
subst 22872 22868 22774 22903 22905
spec 18050 22607 18051
subst 22867 22869 22775 22906 22907
refl 22863
law 22909
subst 22866 22862 22775 22908 22910
spec 18050 22608 18051
subst 22861 22863 22776 22911 22912
refl 22857
law 22914
subst 22860 22856 22776 22913 22915
spec 18050 22609 18051
subst 22855 22857 22777 22916 22917
refl 22851
law 22919
subst 22854 22850 22777 22918 22920
spec 18069 22610 18075
subst 22771 22851 22778 22921 22922
subst 22771 22778 22701 22849 22923
refl 22767
law 22925
subst 22770 22766 22701 22924 22926
+ 17748 1
+ 2805 18067
= 22928 22929
spec 21505 15211 21506
spec 22930 22610 22931
subst 22695 22767 22702 22927 22932
subst 22695 22702 22625 22765 22933
refl 22691
law 22935
subst 22694 22690 22625 22934 22936
+ 17749 1
+ 2695 22928
= 22938 22939
spec 5435 17739 5436
spec 22940 22610 22941
subst 22619 22691 22626 22937 22942
subst 22619 22626 15225 22689 22943
+ 17740 972
+ 17749 15132
= 22946 22938
= 15132 1
+ 2687 18159
+ 2687 22949
+ 2687 22950
+ 2682 18329
+ 2682 22952
+ 2682 22953
+ 22951 22954
+ 2690 18165
+ 2690 22956
+ 2690 22957
+ 22958 22951
= 22959 1
+ 2682 22606
+ 2682 22961
+ 2682 22962
+ 2687 22963
+ 2687 22613
+ 2687 22965
+ 2687 22966
+ 2690 22967
= 22968 1
+ 2687 22962
+ 2682 22970
+ 2690 22966
+ 2687 22972
= 22973 3010
= 22972 1
+ 2687 22961
+ 2682 22976
+ 2690 22965
+ 2687 22978
= 22979 3010
spec 6356 22606 6357
refl 22977
law 22982
subst 22980 22976 22608 22981 22983
spec 6356 22961 6357
subst 22975 22977 22609 22984 22985
refl 22971
law 22987
subst 22974 22970 22609 22986 22988
spec 6356 22962 6357
subst 22969 22971 22610 22989 22990
+ 22950 22954
+ 2687 22992
+ 22957 22951
+ 2690 22994
= 22995 3912
= 22994 1
+ 2682 22605
+ 2682 22998
+ 2682 22999
+ 2687 23000
+ 2687 22612
+ 2687 23002
+ 2687 23003
+ 2690 23004
= 23005 1
+ 2687 22999
+ 2682 23007
+ 2690 23003
+ 2687 23009
= 23010 3010
= 23009 1
+ 2687 22998
+ 2682 23013
+ 2690 23002
+ 2687 23015
= 23016 3010
spec 6356 22605 6357
refl 23014
law 23019
subst 23017 23013 22961 23018 23020
spec 6356 22998 6357
subst 23012 23014 22962 23021 23022
refl 23008
law 23024
subst 23011 23007 22962 23023 23025
spec 6356 22999 6357
subst 23006 23008 22963 23026 23027
+ 22949 22954
+ 2687 23029
+ 22956 22951
+ 2690 23031
= 23032 3912
= 23031 1
+ 2682 18162
+ 2682 23035
+ 2682 23036
+ 2687 23037
+ 2687 18168
+ 2687 23039
+ 2687 23040
+ 2690 23041
= 23042 1
+ 2687 23036
+ 2682 23044
+ 2690 23040
+ 2687 23046
= 23047 3010
= 23046 1
+ 2687 23035
+ 2682 23050
+ 2690 23039
+ 2687 23052
= 23053 3010
spec 6356 18162 6357
refl 23051
law 23056
subst 23054 23050 22998 23055 23057
spec 6356 23035 6357
subst 23049 23051 22999 23058 23059
refl 23045
law 23061
subst 23048 23044 22999 23060 23062
spec 6356 23036 6357
subst 23043 23045 23000 23063 23064
+ 18159 22954
+ 2687 23066
+ 18165 22951
+ 2690 23068
= 23069 3912
= 23068 1
+ 2682 18335
+ 2682 23072
+ 2682 23073
+ 5656 23074
+ 2687 18339
+ 2687 23076
+ 2687 23077
+ 15144 23078
= 23079 1
+ 5656 23073
+ 2682 23081
+ 15144 23077
+ 2687 23083
= 23084 3010
= 23083 1
+ 5656 23072
+ 2682 23087
+ 15144 23076
+ 2687 23089
= 23090 3010
= 23089 1
+ 2682 18336
+ 2687 18340
= 23094 3010
refl 23093
law 23096
subst 23095 18336 18162 18367 23097
spec 17617 18335 17618
subst 23092 23093 23035 23098 23099
refl 23088
law 23101
subst 23091 23087 23035 23100 23102
spec 17617 23072 17618
subst 23086 23088 23036 23103 23104
refl 23082
law 23106
subst 23085 23081 23036 23105 23107
spec 17617 23073 17618
subst 23080 23082 23037 23108 23109
+ 18158 22954
+ 5656 23111
+ 18164 22951
+ 15144 23113
= 23114 16692
= 23113 1
+ 2682 18376
+ 2682 23117
+ 2682 23118
+ 5656 23119
+ 2687 18380
+ 2687 23121
+ 2687 23122
+ 15144 23123
= 23124 1
+ 5656 23118
+ 2682 23126
+ 15144 23122
+ 2687 23128
= 23129 3010
= 23128 1
+ 5656 23117
+ 2682 23132
+ 15144 23121
+ 2687 23134
= 23135 3010
= 23134 1
+ 2682 18377
+ 2687 18381
= 23139 3010
refl 23138
law 23141
subst 23140 18377 18335 18404 23142
spec 17617 18376 17618
subst 23137 23138 23072 23143 23144
refl 23133
law 23146
subst 23136 23132 23072 23145 23147
spec 17617 23117 17618
subst 23131 23133 23073 23148 23149
refl 23127
law 23151
subst 23130 23126 23073 23150 23152
spec 17617 23118 17618
subst 23125 23127 23074 23153 23154
+ 5656 22954
+ 5656 23156
+ 15144 22951
+ 15144 23158
= 23159 16692
= 23158 1
+ 5656 22953
+ 2682 23162
+ 15144 22950
+ 2687 23164
= 23165 3010
= 23164 1
+ 5656 22952
+ 2682 23168
+ 15144 22949
+ 2687 23170
= 23171 3010
= 23170 1
+ 2682 18405
+ 2687 18407
= 23175 3010
refl 23174
law 23177
subst 23176 18405 18376 18435 23178
spec 17617 18329 17618
subst 23173 23174 23117 23179 23180
refl 23169
law 23182
subst 23172 23168 23117 23181 23183
spec 17617 22952 17618
subst 23167 23169 23118 23184 23185
refl 23163
law 23187
subst 23166 23162 23118 23186 23188
spec 17617 22953 17618
subst 23161 23163 23119 23189 23190
refl 23157
law 23192
subst 23160 23156 23119 23191 23193
spec 18441 22954 18442
subst 23116 23157 23120 23194 23195
subst 23116 23120 23074 23155 23196
refl 23112
law 23198
subst 23115 23111 23074 23197 23199
spec 18451 22954 18452
subst 23071 23112 23075 23200 23201
subst 23071 23075 23037 23110 23202
refl 23067
law 23204
subst 23070 23066 23037 23203 23205
+ 22956 1
+ 2690 18449
= 23207 23208
spec 5450 18159 5451
spec 23209 22954 23210
subst 23034 23067 23038 23206 23211
subst 23034 23038 23000 23065 23212
refl 23030
law 23214
subst 23033 23029 23000 23213 23215
+ 22957 1
+ 2690 23207
= 23217 23218
spec 5450 22949 5451
spec 23219 22954 23220
subst 22997 23030 23001 23216 23221
subst 22997 23001 22963 23028 23222
refl 22993
law 23224
subst 22996 22992 22963 23223 23225
+ 22958 1
+ 2690 23217
= 23227 23228
spec 5450 22950 5451
spec 23229 22954 23230
subst 22960 22993 22964 23226 23231
subst 22960 22964 22610 22991 23232
+ 22951 971
+ 22958 15131
= 23235 23227
= 15131 1
* 6462 19456
* 6465 19306
= 23239 1
+ 2682 2804
+ 2682 18328
+ 2682 23242
+ 23241 23243
+ 2687 5656
+ 2687 18158
+ 2687 23246
+ 23245 23247
= 23248 1
+ 2804 23243
+ 2682 23250
+ 5656 23247
+ 2687 23252
= 23253 3010
= 23252 1
+ 2804 23242
+ 2682 23256
+ 5656 23246
+ 2687 23258
= 23259 3010
spec 17290 18328 17291
refl 23257
law 23262
subst 23260 23256 22952 23261 23263
spec 17290 23242 17291
subst 23255 23257 22953 23264 23265
refl 23251
law 23267
subst 23254 23250 22953 23266 23268
+ 23245 1
= 23270 17289
spec 5485 2804 5486
spec 23271 23243 23272
subst 23249 23251 22954 23269 23273
* 963 19456
* 6461 19456
+ 23275 23276
* 961 19306
* 6464 19306
+ 23278 23279
= 23280 1
+ 23241 23276
+ 23245 23279
= 23283 23270
= 23279 1
+ 23241 23241
+ 23245 23245
= 23287 1
+ 2804 23241
+ 2682 23289
+ 5656 23245
+ 2687 23291
= 23292 3010
spec 17290 2804 17291
refl 23290
law 23295
subst 23293 23289 23242 23294 23296
spec 23271 23241 23272
subst 23288 23290 23243 23297 23298
+ 23275 23275
+ 23278 23278
= 23301 1
+ 23241 23275
+ 23245 23278
= 23304 23270
= 23278 1
+ 6139 2740
+ 6470 18465
= 23308 1
+ 2682 2740
+ 2687 18465
= 23311 3010
refl 23310
law 23313
subst 23312 2740 2804 18479 23314
= 23308 18483
refl 23307
law 23317
subst 23316 6139 2682 6487 23318
subst 23309 23310 23241 23315 23319
* 961 8
+ 6470 6484
= 23321 23322
spec 19404 1 19405
spec 23323 132 23324
subst 23306 23307 23241 23320 23325
refl 23303
law 23327
subst 23305 23275 23241 23326 23328
+ 1 23278
= 23301 23330
refl 23300
law 23332
subst 23331 23275 23241 23326 23333
subst 23302 23303 23286 23329 23334
spec 6499 19456 6506
subst 23285 23300 23286 23335 23336
subst 23285 23286 23243 23299 23337
refl 23282
law 23339
subst 23284 23276 23243 23338 23340
+ 1 23279
= 23280 23342
refl 23277
law 23344
subst 23343 23275 23241 23326 23345
subst 23281 23282 23244 23341 23346
spec 6520 19456 6521
subst 23240 23277 23244 23347 23348
subst 23240 23244 22954 23274 23349
* 6462 133
* 6465 966
= 23352 6518
refl 23351
law 23354
subst 23353 133 19456 19584 23355
= 15131 19588
refl 971
law 23358
subst 23357 970 6462 6593 23359
subst 23237 23351 23238 23356 23360
subst 23237 23238 22954 23350 23361
refl 23234
law 23363
subst 23236 971 22954 23362 23364
+ 1 15131
= 15132 23366
= 15130 1
* 6605 19308
= 23369 1
+ 2690 15144
+ 2690 18164
+ 2690 23372
+ 23371 23373
= 23374 1
+ 15144 23373
+ 2690 23376
= 23377 3912
= 23376 1
+ 15144 23372
+ 2690 23380
= 23381 3912
spec 17598 18158 17599
refl 23259
law 23384
subst 23382 23258 22949 23383 23385
spec 17598 23246 17599
subst 23379 23259 22950 23386 23387
refl 23253
law 23389
subst 23378 23252 22950 23388 23390
+ 23371 1
= 23392 17597
spec 5450 5656 5451
spec 23393 23247 23394
subst 23375 23253 22951 23391 23395
* 955 19308
* 6604 19308
+ 23397 23398
= 23399 1
+ 23371 23398
= 23401 23392
= 23398 1
+ 23371 23371
= 23404 1
+ 15144 23371
+ 2690 23406
= 23407 3912
spec 17598 5656 17599
refl 23292
law 23410
subst 23408 23291 23246 23409 23411
spec 23393 23245 23394
subst 23405 23292 23247 23412 23413
+ 23397 23397
= 23415 1
+ 23371 23397
= 23417 23392
= 23397 1
+ 1005 998
= 23420 1
+ 2690 998
= 23422 3912
refl 23311
law 23424
subst 23423 18465 5656 18525 23425
= 23420 18529
refl 23308
law 23428
subst 23427 6470 2687 6621 23429
subst 23421 23311 23245 23426 23430
* 955 25
+ 1005 1052
= 23432 23433
spec 19549 5 19550
spec 23434 283 23435
subst 23419 23308 23245 23431 23436
refl 23304
law 23438
subst 23418 23278 23245 23437 23439
+ 1 23397
= 23415 23441
refl 23301
law 23443
subst 23442 23278 23245 23437 23444
subst 23416 23304 23287 23440 23445
spec 6633 19306 6640
subst 23403 23301 23287 23446 23447
subst 23403 23287 23247 23414 23448
refl 23283
law 23450
subst 23402 23279 23247 23449 23451
+ 1 23398
= 23399 23453
refl 23280
law 23455
subst 23454 23278 23245 23437 23456
subst 23400 23283 23248 23452 23457
spec 6654 19306 6655
subst 23370 23280 23248 23458 23459
subst 23370 23248 22951 23396 23460
* 6605 956
= 23462 6652
refl 23352
law 23464
subst 23463 966 19306 19439 23465
= 15130 19443
refl 967
law 23468
subst 23467 965 6465 6720 23469
subst 23368 23352 23239 23466 23470
subst 23368 23239 22951 23461 23471
refl 972
law 23473
subst 23367 967 22951 23472 23474
subst 22948 23234 22955 23365 23475
subst 22948 22955 22610 23233 23476
refl 22945
law 23478
subst 22947 972 22610 23477 23479
+ 1 15132
= 15133 23481
= 15129 1
+ 17841 23371
+ 17850 17841
= 23485 1
+ 2690 15211
+ 2695 23487
+ 2805 4130
= 23489 5430
spec 5383 2690 5384
spec 23490 15211 23491
+ 15147 23371
+ 2695 23493
+ 15245 17841
+ 2805 23495
= 23496 5276
= 23495 1
+ 2690 18564
+ 15245 15147
+ 2695 23500
= 23501 4130
refl 23499
law 23503
subst 23502 18564 15211 18565 23504
spec 18015 15144 18023
subst 23498 23499 23487 23505 23506
refl 23494
law 23508
subst 23497 23493 23487 23507 23509
+ 17850 1
+ 2805 17905
= 23511 23512
spec 21505 15147 21506
spec 23513 23371 23514
subst 23486 23494 23488 23510 23515
subst 23486 23488 17740 23492 23516
+ 17841 957
+ 17850 954
= 23519 23511
= 954 1
* 952 19636
= 23522 1
+ 1004 997
= 23524 1
+ 2695 997
= 23526 4130
refl 23422
law 23528
subst 23527 998 15144 18569 23529
= 23524 18573
refl 23420
law 23532
subst 23531 1005 2690 6744 23533
subst 23525 23422 23371 23530 23534
* 952 118
+ 1004 1028
= 23536 23537
spec 19661 17 19662
spec 23538 676 23539
subst 23523 23420 23371 23535 23540
= 954 1028
refl 957
law 23543
subst 23542 956 19308 19719 23544
subst 23521 23397 23371 23541 23545
refl 23518
law 23547
subst 23520 957 23371 23546 23548
+ 1 954
= 15129 23550
= 15128 1
* 2645 7703
= 23553 1
+ 2734 15186
= 23555 1
+ 2805 15186
= 23557 5276
refl 23526
law 23559
subst 23558 997 15147 18575 23560
+ 1 15186
= 23555 23562
refl 23524
law 23564
subst 23563 1004 2695 6754 23565
subst 23556 23526 17841 23561 23566
* 2645 133
+ 2734 6750
= 23568 23569
spec 19709 117 19710
spec 23570 743 23571
subst 23554 23524 17841 23567 23572
= 15128 6750
refl 954
law 23575
subst 23574 953 19636 19671 23576
subst 23552 23522 17841 23573 23577
refl 958
law 23579
subst 23551 954 17841 23578 23580
subst 23483 23518 23484 23549 23581
subst 23483 23484 17740 23517 23582
refl 973
law 23584
subst 23482 958 17740 23583 23585
subst 22604 22945 22611 23480 23586
subst 22604 22611 15225 22944 23587
refl 989
law 23589
subst 22603 973 15225 23588 23590
subst 15143 21578 19740 22601 23591
subst 15143 19740 15178 21577 23592
subst 15143 15178 1012 19739 23593
mp 1013 1313 23594
* 2645 956
+ 23596 1014
* 955 1083
+ 23598 1017
+ 23597 23599
* 2645 283
+ 23601 974
* 961 963
+ 975 23603
+ 23602 23604
+ 23605 12569
+ 23600 23606
= 23607 1
* 676 963
* 743 963
* 743 961
+ 23610 23611
+ 15227 23612
+ 23609 23613
+ 13483 23614
+ 13157 23615
+ 2788 23616
+ 12640 23617
+ 12581 23618
+ 2785 23619
+ 2784 23620
+ 12578 23621
+ 12577 23622
+ 2782 23623
+ 6741 23624
+ 6618 23625
* 2645 966
+ 23627 990
* 961 1083
+ 991 23629
+ 23628 23630
* 2645 676
+ 23632 1044
* 955 963
+ 23634 1047
+ 23633 23635
+ 23636 12605
+ 23631 23637
= 1 23638
= 23638 1
+ 15227 23610
+ 13157 23641
+ 2788 23642
+ 2785 23643
+ 2784 23644
+ 2782 23645
+ 6741 23646
+ 23609 23611
+ 13483 23648
+ 12640 23649
+ 12581 23650
+ 12578 23651
+ 12577 23652
+ 6618 23653
+ 23647 23654
* 963 961
+ 15146 23656
+ 15145 23657
+ 4536 23658
+ 3931 23659
+ 2694 23660
+ 2691 23661
+ 12629 23662
* 676 2645
* 963 955
+ 23611 23665
+ 23664 23666
+ 13483 23667
+ 12640 23668
+ 12581 23669
+ 12638 23670
+ 12577 23671
+ 23663 23672
= 23673 1
+ 6618 23624
+ 6741 23675
spec 12697 23624 12705
+ 23646 23654
+ 6741 23678
+ 23662 23672
+ 12629 23680
= 23681 12695
= 23680 1
+ 6618 23623
+ 2782 23684
spec 12795 23623 12796
+ 23645 23654
+ 2782 23687
+ 23661 23672
+ 2691 23689
= 23690 3023
= 23689 1
+ 12578 23620
+ 12577 23693
+ 6618 23694
+ 2784 23695
+ 23656 23665
+ 15146 23697
+ 23611 23698
+ 23664 23699
+ 15145 23700
+ 4536 23701
+ 13483 23702
+ 12640 23703
+ 3931 23704
+ 12581 23705
+ 12638 23706
+ 12577 23707
+ 2694 23708
= 23709 1
+ 2784 23694
+ 6618 23711
+ 2694 23707
+ 12577 23713
= 23714 12693
= 23713 1
+ 2784 23693
+ 12577 23717
+ 2694 23706
+ 12638 23719
= 23720 12849
spec 12951 23620 12957
refl 23718
law 23723
subst 23721 23717 23622 23722 23724
spec 12973 23693 12974
subst 23716 23718 23623 23725 23726
refl 23712
law 23728
subst 23715 23711 23623 23727 23729
spec 12991 23694 12992
subst 23710 23712 23684 23730 23731
+ 23644 23654
+ 2784 23733
+ 23660 23672
+ 2694 23735
= 23736 3534
= 23735 1
+ 12578 23619
+ 12577 23739
+ 6618 23740
+ 2785 23741
+ 12581 23704
+ 12638 23743
+ 12577 23744
+ 3931 23745
= 23746 1
+ 2785 23740
+ 6618 23748
+ 3931 23744
+ 12577 23750
= 23751 12693
= 23750 1
+ 2785 23739
+ 12577 23754
+ 3931 23743
+ 12638 23756
= 23757 12849
spec 13171 23619 13172
refl 23755
law 23760
subst 23758 23754 23693 23759 23761
spec 13189 23739 13190
subst 23753 23755 23694 23762 23763
refl 23749
law 23765
subst 23752 23748 23694 23764 23766
spec 13207 23740 13208
subst 23747 23749 23695 23767 23768
+ 23643 23654
+ 2785 23770
+ 23659 23672
+ 3931 23772
= 23773 3933
= 23772 1
+ 12640 23616
+ 12581 23776
+ 12578 23777
+ 12577 23778
+ 6618 23779
+ 2788 23780
+ 13483 23701
+ 12640 23782
+ 12581 23783
+ 12638 23784
+ 12577 23785
+ 4536 23786
= 23787 1
+ 2788 23779
+ 6618 23789
+ 4536 23785
+ 12577 23791
= 23792 12693
= 23791 1
+ 2788 23778
+ 12577 23795
+ 4536 23784
+ 12638 23797
= 23798 12849
= 23797 1
+ 2788 23777
+ 12578 23801
+ 4536 23783
+ 12581 23803
= 23804 12948
= 23803 1
+ 2788 23776
+ 12581 23807
+ 4536 23782
+ 12640 23809
= 23810 13425
+ 4536 13485
+ 13483 4538
= 23812 23813
* 676 4135
+ 23815 8
+ 23815 1
+ 5 23817
= 23816 23818
all 23819
spec 34 2788 1313
spec 23820 12640 23821
spec 23814 23616 23822
refl 23808
law 23824
subst 23811 23807 23618 23823 23825
+ 4536 13425
+ 12640 4538
= 23827 23828
spec 23820 12581 23821
spec 23829 23776 23830
subst 23806 23808 23619 23826 23831
refl 23802
law 23833
subst 23805 23801 23619 23832 23834
+ 4536 12948
+ 12581 4538
= 23836 23837
spec 23820 12578 23821
spec 23838 23777 23839
subst 23800 23802 23739 23835 23840
refl 23796
law 23842
subst 23799 23795 23739 23841 23843
+ 4536 12849
+ 12638 4538
= 23845 23846
spec 23820 12577 23821
spec 23847 23778 23848
subst 23794 23796 23740 23844 23849
refl 23790
law 23851
subst 23793 23789 23740 23850 23852
+ 4536 12693
+ 12577 4538
= 23854 23855
spec 23820 6618 23821
spec 23856 23779 23857
subst 23788 23790 23741 23853 23858
+ 23642 23654
+ 2788 23860
+ 23658 23672
+ 4536 23862
= 23863 4538
= 23862 1
+ 12640 23615
+ 12581 23866
+ 12578 23867
+ 12577 23868
+ 6618 23869
+ 13157 23870
+ 13483 23700
+ 12640 23872
+ 12581 23873
+ 12638 23874
+ 12577 23875
+ 15145 23876
= 23877 1
+ 13157 23869
+ 6618 23879
+ 15145 23875
+ 12577 23881
= 23882 12693
= 23881 1
+ 13157 23868
+ 12577 23885
+ 15145 23874
+ 12638 23887
= 23888 12849
= 23887 1
+ 13157 23867
+ 12578 23891
+ 15145 23873
+ 12581 23893
= 23894 12948
= 23893 1
+ 13157 23866
+ 12581 23897
+ 15145 23872
+ 12640 23899
= 23900 13425
+ 15145 13485
+ 13483 15778
= 23902 23903
+ 15228 8
+ 5 16708
= 23905 23906
all 23907
spec 34 13157 1313
spec 23908 12640 23909
spec 23904 23615 23910
refl 23898
law 23912
subst 23901 23897 23776 23911 23913
+ 15145 13425
+ 12640 15778
= 23915 23916
spec 23908 12581 23909
spec 23917 23866 23918
subst 23896 23898 23777 23914 23919
refl 23892
law 23921
subst 23895 23891 23777 23920 23922
+ 15145 12948
+ 12581 15778
= 23924 23925
spec 23908 12578 23909
spec 23926 23867 23927
subst 23890 23892 23778 23923 23928
refl 23886
law 23930
subst 23889 23885 23778 23929 23931
+ 15145 12849
+ 12638 15778
= 23933 23934
spec 23908 12577 23909
spec 23935 23868 23936
subst 23884 23886 23779 23932 23937
refl 23880
law 23939
subst 23883 23879 23779 23938 23940
+ 15145 12693
+ 12577 15778
= 23942 23943
spec 23908 6618 23909
spec 23944 23869 23945
subst 23878 23880 23780 23941 23946
+ 23641 23654
+ 13157 23948
+ 23657 23672
+ 15145 23950
= 23951 15778
= 23950 1
+ 23609 23612
+ 13483 23954
+ 12640 23955
+ 12581 23956
+ 12578 23957
+ 12577 23958
+ 6618 23959
+ 15227 23960
+ 23611 23697
+ 23664 23962
+ 13483 23963
+ 12640 23964
+ 12581 23965
+ 12638 23966
+ 12577 23967
+ 15146 23968
= 23969 1
+ 15227 23959
+ 6618 23971
+ 15146 23967
+ 12577 23973
= 23974 12693
= 23973 1
+ 15227 23958
+ 12577 23977
+ 15146 23966
+ 12638 23979
= 23980 12849
= 23979 1
+ 15227 23957
+ 12578 23983
+ 15146 23965
+ 12581 23985
= 23986 12948
= 23985 1
+ 15227 23956
+ 12581 23989
+ 15146 23964
+ 12640 23991
= 23992 13425
= 23991 1
+ 15227 23955
+ 12640 23995
+ 15146 23963
+ 13483 23997
= 23998 13485
= 23997 1
+ 15227 23954
+ 13483 24001
+ 15146 23962
+ 23664 24003
+ 23664 1
= 24004 24005
+ 23611 1
+ 15146 24007
+ 23611 16228
= 24008 24009
+ 15229 8
+ 5 16904
= 24011 24012
all 24013
spec 34 15227 1313
spec 24014 23609 24015
spec 24010 23612 24016
refl 24002
law 24018
subst 24006 24001 23614 24017 24019
+ 15146 24005
+ 23664 16228
= 24021 24022
spec 24014 13483 24015
spec 24023 23954 24024
subst 24000 24002 23615 24020 24025
refl 23996
law 24027
subst 23999 23995 23615 24026 24028
+ 15146 13485
+ 13483 16228
= 24030 24031
spec 24014 12640 24015
spec 24032 23955 24033
subst 23994 23996 23866 24029 24034
refl 23990
law 24036
subst 23993 23989 23866 24035 24037
+ 15146 13425
+ 12640 16228
= 24039 24040
spec 24014 12581 24015
spec 24041 23956 24042
subst 23988 23990 23867 24038 24043
refl 23984
law 24045
subst 23987 23983 23867 24044 24046
+ 15146 12948
+ 12581 16228
= 24048 24049
spec 24014 12578 24015
spec 24050 23957 24051
subst 23982 23984 23868 24047 24052
refl 23978
law 24054
subst 23981 23977 23868 24053 24055
+ 15146 12849
+ 12638 16228
= 24057 24058
spec 24014 12577 24015
spec 24059 23958 24060
subst 23976 23978 23869 24056 24061
refl 23972
law 24063
subst 23975 23971 23869 24062 24064
+ 15146 12693
+ 12577 16228
= 24066 24067
spec 24014 6618 24015
spec 24068 23959 24069
subst 23970 23972 23870 24065 24070
+ 23610 23654
+ 15227 24072
+ 23656 23672
+ 15146 24074
= 24075 16228
= 24074 1
+ 23610 23653
+ 6618 24078
+ 23656 23671
+ 12577 24080
= 24081 12693
= 24080 1
+ 23610 23652
+ 12577 24084
+ 23656 23670
+ 12638 24086
= 24087 12849
= 24086 1
+ 23610 23651
+ 12578 24090
+ 23656 23669
+ 12581 24092
= 24093 12948
= 24092 1
+ 23610 23650
+ 12581 24096
+ 23656 23668
+ 12640 24098
= 24099 13425
= 24098 1
+ 23610 23649
+ 12640 24102
+ 23656 23667
+ 13483 24104
= 24105 13485
= 24104 1
+ 23610 23648
+ 13483 24108
+ 23656 23666
+ 23664 24110
= 24111 24005
+ 23656 24007
+ 23656 1
+ 23611 24114
= 24113 24115
* 961 955
+ 24117 8
+ 24117 1
+ 5 24119
= 24118 24120
all 24121
spec 34 23610 1313
spec 24122 23609 24123
spec 24116 23611 24124
refl 24109
law 24126
subst 24112 24108 23954 24125 24127
+ 23656 24005
+ 23664 24114
= 24129 24130
spec 24122 13483 24123
spec 24131 23648 24132
subst 24107 24109 23955 24128 24133
refl 24103
law 24135
subst 24106 24102 23955 24134 24136
+ 23656 13485
+ 13483 24114
= 24138 24139
spec 24122 12640 24123
spec 24140 23649 24141
subst 24101 24103 23956 24137 24142
refl 24097
law 24144
subst 24100 24096 23956 24143 24145
+ 23656 13425
+ 12640 24114
= 24147 24148
spec 24122 12581 24123
spec 24149 23650 24150
subst 24095 24097 23957 24146 24151
refl 24091
law 24153
subst 24094 24090 23957 24152 24154
+ 23656 12948
+ 12581 24114
= 24156 24157
spec 24122 12578 24123
spec 24158 23651 24159
subst 24089 24091 23958 24155 24160
refl 24085
law 24162
subst 24088 24084 23958 24161 24163
+ 23656 12849
+ 12638 24114
= 24165 24166
spec 24122 12577 24123
spec 24167 23652 24168
subst 24083 24085 23959 24164 24169
refl 24079
law 24171
subst 24082 24078 23959 24170 24172
+ 23656 12693
+ 12577 24114
= 24174 24175
spec 24122 6618 24123
spec 24176 23653 24177
subst 24077 24079 23960 24173 24178
refl 24073
law 24180
subst 24076 24072 23960 24179 24181
+ 23657 1
+ 15146 24114
= 24183 24184
+ 15229 5
+ 24186 1
= 24187 24011
all 24188
spec 23 15227 1313
spec 24189 23610 24190
spec 24185 23654 24191
subst 23953 24073 23961 24182 24192
subst 23953 23961 23870 24071 24193
refl 23949
law 24195
subst 23952 23948 23870 24194 24196
+ 23658 1
+ 15145 24183
= 24198 24199
+ 15228 5
+ 24201 1
= 24202 23905
all 24203
spec 23 13157 1313
spec 24204 23641 24205
spec 24200 23654 24206
subst 23865 23949 23871 24197 24207
subst 23865 23871 23780 23947 24208
refl 23861
law 24210
subst 23864 23860 23780 24209 24211
+ 23659 1
+ 4536 24198
= 24213 24214
+ 23815 5
+ 24216 1
= 24217 23816
all 24218
spec 23 2788 1313
spec 24219 23642 24220
spec 24215 23654 24221
subst 23775 23861 23781 24212 24222
subst 23775 23781 23741 23859 24223
refl 23771
law 24225
subst 23774 23770 23741 24224 24226
+ 23660 1
+ 3931 24213
= 24228 24229
+ 13157 5
+ 24231 1
= 24232 13158
all 24233
spec 23 2785 1313
spec 24234 23643 24235
spec 24230 23654 24236
subst 23738 23771 23742 24227 24237
subst 23738 23742 23695 23769 24238
refl 23734
law 24240
subst 23737 23733 23695 24239 24241
+ 23661 1
+ 2694 24228
= 24243 24244
spec 13244 23644 13245
spec 24245 23654 24246
subst 23692 23734 23696 24242 24247
subst 23692 23696 23684 23732 24248
refl 23688
law 24250
subst 23691 23687 23684 24249 24251
+ 23662 1
+ 2691 24243
= 24253 24254
spec 13274 23645 13275
spec 24255 23654 24256
subst 23683 23688 23685 24252 24257
subst 23683 23685 23675 23686 24258
refl 23679
law 24260
subst 23682 23678 23675 24259 24261
+ 23663 1
+ 12629 24253
= 24263 24264
spec 13304 23646 13305
spec 24265 23654 24266
subst 23674 23679 23676 24262 24267
subst 23674 23676 23626 23677 24268
+ 23647 1058
+ 23663 23637
= 24271 24263
= 23637 1
+ 23650 13331
+ 23668 13338
= 24275 1
+ 12581 23649
+ 12578 24277
+ 12577 24278
+ 6618 24279
+ 12640 24280
+ 12640 23667
+ 12581 24282
+ 12638 24283
+ 12577 24284
+ 13483 24285
= 24286 1
+ 12640 24279
+ 6618 24288
+ 13483 24284
+ 12577 24290
= 24291 12693
= 24290 1
+ 12640 24278
+ 12577 24294
+ 13483 24283
+ 12638 24296
= 24297 12849
= 24296 1
+ 12640 24277
+ 12578 24300
+ 13483 24282
+ 12581 24302
= 24303 12948
+ 13483 13425
+ 12640 13485
= 24305 24306
+ 23664 8
+ 5 24005
= 24308 24309
all 24310
spec 34 12640 1313
spec 24311 12581 24312
spec 24307 23649 24313
refl 24301
law 24315
subst 24304 24300 23651 24314 24316
+ 13483 12948
+ 12581 13485
= 24318 24319
spec 24311 12578 24312
spec 24320 24277 24321
subst 24299 24301 23652 24317 24322
refl 24295
law 24324
subst 24298 24294 23652 24323 24325
+ 13483 12849
+ 12638 13485
= 24327 24328
spec 24311 12577 24312
spec 24329 24278 24330
subst 24293 24295 23653 24326 24331
refl 24289
law 24333
subst 24292 24288 23653 24332 24334
+ 13483 12693
+ 12577 13485
= 24336 24337
spec 24311 6618 24312
spec 24338 24279 24339
subst 24287 24289 23654 24335 24340
+ 23649 13331
+ 12640 24342
+ 23667 13338
+ 13483 24344
= 24345 13485
= 24344 1
+ 12581 23648
+ 12578 24348
+ 12577 24349
+ 6618 24350
+ 13483 24351
+ 12640 23666
+ 12581 24353
+ 12638 24354
+ 12577 24355
+ 23664 24356
= 24357 1
+ 13483 24350
+ 6618 24359
+ 23664 24355
+ 12577 24361
= 24362 12693
= 24361 1
+ 13483 24349
+ 12577 24365
+ 23664 24354
+ 12638 24367
= 24368 12849
= 24367 1
+ 13483 24348
+ 12578 24371
+ 23664 24353
+ 12581 24373
= 24374 12948
+ 23664 13425
+ 12640 24005
= 24376 24377
* 743 4135
+ 24379 8
+ 24379 1
+ 5 24381
= 24380 24382
all 24383
spec 34 13483 1313
spec 24384 12581 24385
spec 24378 23648 24386
refl 24372
law 24388
subst 24375 24371 24277 24387 24389
+ 23664 12948
+ 12581 24005
= 24391 24392
spec 24384 12578 24385
spec 24393 24348 24394
subst 24370 24372 24278 24390 24395
refl 24366
law 24397
subst 24369 24365 24278 24396 24398
+ 23664 12849
+ 12638 24005
= 24400 24401
spec 24384 12577 24385
spec 24402 24349 24403
subst 24364 24366 24279 24399 24404
refl 24360
law 24406
subst 24363 24359 24279 24405 24407
+ 23664 12693
+ 12577 24005
= 24409 24410
spec 24384 6618 24385
spec 24411 24350 24412
subst 24358 24360 24280 24408 24413
+ 23648 13331
+ 13483 24415
+ 23666 13338
+ 23664 24417
= 24418 24005
= 24417 1
+ 12581 23611
+ 12578 24421
+ 12577 24422
+ 6618 24423
+ 23609 24424
+ 12640 23665
+ 12581 24426
+ 12638 24427
+ 12577 24428
+ 23611 24429
= 24430 1
+ 23609 24423
+ 6618 24432
+ 23611 24428
+ 12577 24434
= 24435 12693
= 24434 1
+ 23609 24422
+ 12577 24438
+ 23611 24427
+ 12638 24440
= 24441 12849
= 24440 1
+ 23609 24421
+ 12578 24444
+ 23611 24426
+ 12581 24446
= 24447 12948
+ 23611 13425
+ 12640 24007
= 24449 24450
+ 23665 8
+ 23665 1
+ 5 24453
= 24452 24454
all 24455
spec 34 23609 1313
spec 24456 12581 24457
spec 24451 23611 24458
refl 24445
law 24460
subst 24448 24444 24348 24459 24461
+ 23611 12948
+ 12581 24007
= 24463 24464
spec 24456 12578 24457
spec 24465 24421 24466
subst 24443 24445 24349 24462 24467
refl 24439
law 24469
subst 24442 24438 24349 24468 24470
+ 23611 12849
+ 12638 24007
= 24472 24473
spec 24456 12577 24457
spec 24474 24422 24475
subst 24437 24439 24350 24471 24476
refl 24433
law 24478
subst 24436 24432 24350 24477 24479
+ 23611 12693
+ 12577 24007
= 24481 24482
spec 24456 6618 24457
spec 24483 24423 24484
subst 24431 24433 24351 24480 24485
+ 23611 13331
+ 23609 24487
+ 23665 13338
+ 23611 24489
= 24490 24007
= 24489 1
+ 23611 13330
+ 6618 24493
+ 23665 13337
+ 12577 24495
= 24496 12693
= 24495 1
+ 23611 13329
+ 12577 24499
+ 23665 13336
+ 12638 24501
= 24502 12849
= 24501 1
+ 23611 12581
+ 12578 24505
+ 23665 12640
+ 12581 24507
= 24508 12948
+ 1 23665
= 24453 24510
spec 15 23611 1313
spec 24511 12581 24512
refl 24506
law 24514
subst 24509 24505 24421 24513 24515
+ 23665 12948
+ 12581 24453
= 24517 24518
* 961 952
+ 24520 8
+ 24520 1
+ 5 24522
= 24521 24523
all 24524
spec 34 23611 1313
spec 24525 12578 24526
spec 24519 12581 24527
subst 24504 24506 24422 24516 24528
refl 24500
law 24530
subst 24503 24499 24422 24529 24531
+ 23665 12849
+ 12638 24453
= 24533 24534
spec 24525 12577 24526
spec 24535 13329 24536
subst 24498 24500 24423 24532 24537
refl 24494
law 24539
subst 24497 24493 24423 24538 24540
+ 23665 12693
+ 12577 24453
= 24542 24543
spec 24525 6618 24526
spec 24544 13330 24545
subst 24492 24494 24424 24541 24546
refl 24488
law 24548
subst 24491 24487 24424 24547 24549
+ 23666 1
+ 23611 24453
= 24551 24552
+ 23665 5
+ 24554 1
= 24555 24452
all 24556
spec 23 23609 1313
spec 24557 23611 24558
spec 24553 13331 24559
subst 24420 24488 24425 24550 24560
subst 24420 24425 24351 24486 24561
refl 24416
law 24563
subst 24419 24415 24351 24562 24564
+ 23667 1
+ 23664 24551
= 24566 24567
+ 24379 5
+ 24569 1
= 24570 24380
all 24571
spec 23 13483 1313
spec 24572 23648 24573
spec 24568 13331 24574
subst 24347 24416 24352 24565 24575
subst 24347 24352 24280 24414 24576
refl 24343
law 24578
subst 24346 24342 24280 24577 24579
+ 23668 1
+ 13483 24566
= 24581 24582
+ 23664 5
+ 24584 1
= 24585 24308
all 24586
spec 23 12640 1313
spec 24587 23649 24588
spec 24583 13331 24589
subst 24276 24343 24281 24580 24590
subst 24276 24281 23654 24341 24591
+ 23650 1057
+ 23668 12605
= 24594 24581
refl 24593
law 24596
subst 24595 1057 13331 13694 24597
+ 1 12605
= 23637 24599
= 23636 1
+ 12640 13483
+ 24602 23648
+ 13483 23664
+ 24604 1
+ 13483 24005
= 24605 24606
spec 24587 13483 24588
spec 24607 23648 24608
+ 24602 1049
+ 24604 23635
= 24611 24605
= 23635 1
+ 23611 23609
spec 24511 23609 24512
+ 23611 1048
+ 23665 1047
= 24617 24453
spec 6485 676 6486
refl 24616
law 24620
subst 24618 1048 23609 24619 24621
+ 1 1047
= 23635 24623
spec 6619 743 6620
refl 1049
law 24626
subst 24624 1047 23611 24625 24627
subst 24613 24616 24614 24622 24628
subst 24613 24614 23648 24615 24629
refl 24610
law 24631
subst 24612 1049 23648 24630 24632
+ 1 23635
= 23636 24634
= 23633 1
+ 13483 12640
+ 1 23664
= 24005 24638
spec 15 13483 1313
spec 24639 12640 24640
+ 13483 1045
+ 23664 1044
= 24643 24005
spec 6742 132 6743
refl 24642
law 24646
subst 24644 1045 12640 24645 24647
+ 1 1044
= 23633 24649
spec 6752 283 6753
refl 1046
law 24652
subst 24650 1044 13483 24651 24653
subst 24636 24642 24637 24648 24654
subst 24636 24637 24602 24641 24655
refl 1050
law 24657
subst 24635 1046 24602 24656 24658
subst 24601 24610 24603 24633 24659
subst 24601 24603 23650 24609 24660
refl 1058
law 24662
subst 24600 1050 23650 24661 24663
subst 24273 24593 24274 24598 24664
subst 24273 24274 23654 24592 24665
refl 24270
law 24667
subst 24272 1058 23654 24666 24668
+ 1 23637
= 23638 24670
= 23631 1
+ 2788 13157
+ 2782 24673
+ 6741 24674
+ 2785 23641
+ 2784 24676
+ 24675 24677
+ 4536 15145
+ 2691 24679
+ 12629 24680
+ 3931 23657
+ 2694 24682
+ 24681 24683
= 24684 1
+ 24674 24677
+ 6741 24686
+ 24680 24683
+ 12629 24688
= 24689 12695
= 24688 1
+ 24673 24677
+ 2782 24692
+ 24679 24683
+ 2691 24694
= 24695 3023
= 24694 1
+ 2785 23642
+ 2784 24698
+ 2788 24699
+ 3931 23658
+ 2694 24701
+ 4536 24702
= 24703 1
+ 2788 24698
+ 2784 24705
+ 4536 24701
+ 2694 24707
= 24708 3534
+ 4536 3933
+ 3931 4538
= 24710 24711
spec 23820 2785 23821
spec 24712 23642 24713
refl 24706
law 24715
subst 24709 24705 23644 24714 24716
+ 4536 3534
+ 2694 4538
= 24718 24719
spec 23820 2784 23821
spec 24720 24698 24721
subst 24704 24706 23645 24717 24722
+ 13157 24677
+ 2788 24724
+ 15145 24683
+ 4536 24726
= 24727 4538
= 24726 1
+ 13157 24676
+ 2784 24730
+ 15145 24682
+ 2694 24732
= 24733 3534
+ 15145 3933
+ 3931 15778
= 24735 24736
spec 23908 2785 23909
spec 24737 23641 24738
refl 24731
law 24740
subst 24734 24730 24698 24739 24741
+ 15145 3534
+ 2694 15778
= 24743 24744
spec 23908 2784 23909
spec 24745 24676 24746
subst 24729 24731 24699 24742 24747
refl 24725
law 24749
subst 24728 24724 24699 24748 24750
+ 24679 1
+ 4536 15778
= 24752 24753
spec 24219 13157 24220
spec 24754 24677 24755
subst 24697 24725 24700 24751 24756
subst 24697 24700 23645 24723 24757
refl 24693
law 24759
subst 24696 24692 23645 24758 24760
+ 24680 1
+ 2691 24752
= 24762 24763
spec 13274 24673 13275
spec 24764 24677 24765
subst 24691 24693 23646 24761 24766
refl 24687
law 24768
subst 24690 24686 23646 24767 24769
+ 24681 1
+ 12629 24762
= 24771 24772
spec 13304 24674 13305
spec 24773 24677 24774
subst 24685 24687 23647 24770 24775
+ 24675 1042
+ 24681 23630
= 24778 24771
= 23630 1
+ 2785 23610
+ 19315 24781
+ 3931 23656
+ 19607 24783
= 24784 1
+ 15227 24781
+ 2784 24786
+ 15146 24783
+ 2694 24788
= 24789 3534
+ 15146 3933
+ 3931 16228
= 24791 24792
spec 24014 2785 24015
spec 24793 23610 24794
refl 24787
law 24796
subst 24790 24786 24676 24795 24797
+ 19607 1
+ 2694 16228
= 24799 24800
spec 13244 15227 13245
spec 24801 24781 24802
subst 24785 24787 24677 24798 24803
+ 19315 1041
+ 19607 23629
= 24806 24799
= 23629 1
* 963 19636
* 961 7703
= 24810 1
+ 1032 1025
+ 12567 23603
= 24813 1
+ 2785 1025
+ 3931 23603
= 24816 3933
spec 6485 743 6486
refl 24815
law 24819
subst 24817 1025 23610 24818 24820
+ 1 23603
= 24813 24822
refl 24812
law 24824
subst 24823 1032 2785 13772 24825
subst 24814 24815 24781 24821 24826
* 961 133
+ 12567 6484
= 24828 24829
spec 19404 117 19405
spec 24830 743 24831
subst 24811 24812 24781 24827 24832
= 23629 6484
refl 1041
law 24835
subst 24834 953 19636 19671 24836
subst 24808 24809 24781 24833 24837
refl 24805
law 24839
subst 24807 1041 24781 24838 24840
+ 1 23629
= 23630 24842
= 991 1
= 19637 1
= 19640 1
= 19643 3534
spec 6619 676 6620
refl 19386
law 24849
subst 24847 1024 15227 24848 24850
+ 1 975
= 19640 24852
refl 19383
law 24854
subst 24853 1031 2784 13806 24855
subst 24846 19386 19315 24851 24856
* 955 118
+ 982 1052
= 24858 24859
spec 19549 17 19550
spec 24860 676 24861
subst 24845 19383 19315 24857 24862
= 991 1052
refl 1040
law 24865
subst 24864 956 19308 19719 24866
subst 24844 19352 19315 24863 24867
refl 1042
law 24869
subst 24843 1040 19315 24868 24870
subst 24780 24805 24782 24841 24871
subst 24780 24782 24677 24804 24872
refl 24777
law 24874
subst 24779 1042 24677 24873 24875
+ 1 23630
= 23631 24877
= 23628 1
+ 6741 2788
+ 24880 19464
+ 12629 4536
+ 24882 19606
= 24883 1
+ 2788 19464
+ 6741 24885
+ 4536 19606
+ 12629 24887
= 24888 12695
+ 4536 3023
+ 2691 4538
= 24890 24891
spec 23820 2782 23821
spec 24892 13157 24893
refl 24886
law 24895
subst 24889 24885 24674 24894 24896
+ 24882 1
+ 12629 4538
= 24898 24899
spec 13304 2788 13305
spec 24900 19464 24901
subst 24884 24886 24675 24897 24902
+ 24880 1038
+ 24882 990
= 24905 24898
= 990 1
= 19682 1
= 19685 1
= 19688 3023
spec 6742 283 6743
refl 19534
law 24912
subst 24910 1022 13157 24911 24913
+ 1 974
= 19685 24915
refl 19531
law 24917
subst 24916 1029 2782 13857 24918
subst 24909 19534 19464 24914 24919
* 952 25
+ 981 1028
= 24921 24922
spec 19661 5 19662
spec 24923 283 24924
subst 24908 19531 19464 24920 24925
= 990 1028
refl 1038
law 24928
subst 24927 966 19306 19439 24929
subst 24907 19501 19464 24926 24930
refl 24904
law 24932
subst 24906 1038 19464 24931 24933
+ 1 990
= 23628 24935
= 23627 1
* 952 19456
* 2645 19306
= 24939 1
+ 1028 1021
+ 12565 23601
= 24942 1
+ 6741 1021
+ 12629 23601
= 24945 12695
spec 6752 132 6753
refl 24944
law 24948
subst 24946 1021 2788 24947 24949
+ 1 23601
= 24942 24951
refl 24941
law 24953
subst 24952 1028 6741 13888 24954
subst 24943 24944 24880 24950 24955
spec 19709 1 19710
spec 19660 132 24957
subst 24940 24941 24880 24956 24958
= 23627 6750
refl 1037
law 24961
subst 24960 133 19456 19584 24962
subst 24937 24938 24880 24959 24963
refl 1039
law 24965
subst 24936 1037 24880 24964 24966
subst 24879 24904 24881 24934 24967
subst 24879 24881 24675 24903 24968
refl 1043
law 24970
subst 24878 1039 24675 24969 24971
subst 24672 24777 24678 24876 24972
subst 24672 24678 23647 24776 24973
refl 1059
law 24975
subst 24671 1043 23647 24974 24976
subst 23640 24270 23655 24669 24977
subst 23640 23655 23626 24269 24978
subst 23639 1059 23626 24979 24976
+ 23654 23647
+ 23672 23663
= 24982 1
+ 23653 23647
+ 6618 24984
+ 23671 23663
+ 12577 24986
= 24987 12693
= 24986 1
+ 2782 23622
+ 6741 24990
+ 12577 24991
+ 2694 23705
+ 12581 24993
+ 2691 24994
+ 12629 24995
+ 12638 24996
= 24997 1
+ 12577 24990
+ 6741 24999
+ 12638 24995
+ 12629 25001
= 25002 12695
spec 14028 23622 14029
refl 25000
law 25005
subst 25003 24999 23624 25004 25006
spec 14045 24990 14046
subst 24998 25000 23625 25007 25008
+ 23652 23647
+ 12577 25010
+ 23670 23663
+ 12638 25012
= 25013 12849
= 25012 1
+ 2782 23621
+ 6741 25016
+ 12578 25017
+ 2691 24993
+ 12629 25019
+ 12581 25020
= 25021 1
+ 12578 25016
+ 6741 25023
+ 12581 25019
+ 12629 25025
= 25026 12695
spec 14181 23621 14182
refl 25024
law 25029
subst 25027 25023 24990 25028 25030
spec 14199 25016 14200
subst 25022 25024 24991 25031 25032
+ 23651 23647
+ 12578 25034
+ 23669 23663
+ 12581 25036
= 25037 12948
= 25036 1
+ 2785 23618
+ 2784 25040
+ 2782 25041
+ 6741 25042
+ 12581 25043
+ 3931 23703
+ 2694 25045
+ 2691 25046
+ 12629 25047
+ 12640 25048
= 25049 1
+ 12581 25042
+ 6741 25051
+ 12640 25047
+ 12629 25053
= 25054 12695
= 25053 1
+ 12581 25041
+ 2782 25057
+ 12640 25046
+ 2691 25059
= 25060 3023
= 25059 1
+ 12581 25040
+ 2784 25063
+ 12640 25045
+ 2694 25065
= 25066 3534
+ 12640 3933
+ 3931 13425
= 25068 25069
spec 13488 2785 13489
spec 25070 23618 25071
refl 25064
law 25073
subst 25067 25063 23620 25072 25074
spec 14398 25040 14399
subst 25062 25064 23621 25075 25076
refl 25058
law 25078
subst 25061 25057 23621 25077 25079
spec 14416 25041 14417
subst 25056 25058 25016 25080 25081
refl 25052
law 25083
subst 25055 25051 25016 25082 25084
spec 14434 25042 14435
subst 25050 25052 25017 25085 25086
+ 23650 23647
+ 12581 25088
+ 23668 23663
+ 12640 25090
= 25091 13425
= 25090 1
+ 2785 23617
+ 2784 25094
+ 2782 25095
+ 6741 25096
+ 12640 25097
+ 3931 23702
+ 2694 25099
+ 2691 25100
+ 12629 25101
+ 13483 25102
= 25103 1
+ 12640 25096
+ 6741 25105
+ 13483 25101
+ 12629 25107
= 25108 12695
= 25107 1
+ 12640 25095
+ 2782 25111
+ 13483 25100
+ 2691 25113
= 25114 3023
= 25113 1
+ 12640 25094
+ 2784 25117
+ 13483 25099
+ 2694 25119
= 25120 3534
+ 13483 3933
+ 3931 13485
= 25122 25123
spec 24311 2785 24312
spec 25124 23617 25125
refl 25118
law 25127
subst 25121 25117 25040 25126 25128
+ 13483 3534
+ 2694 13485
= 25130 25131
spec 24311 2784 24312
spec 25132 25094 25133
subst 25116 25118 25041 25129 25134
refl 25112
law 25136
subst 25115 25111 25041 25135 25137
+ 13483 3023
+ 2691 13485
= 25139 25140
spec 24311 2782 24312
spec 25141 25095 25142
subst 25110 25112 25042 25138 25143
refl 25106
law 25145
subst 25109 25105 25042 25144 25146
+ 13483 12695
+ 12629 13485
= 25148 25149
spec 24311 6741 24312
spec 25150 25096 25151
subst 25104 25106 25043 25147 25152
+ 23649 23647
+ 12640 25154
+ 23667 23663
+ 13483 25156
= 25157 13485
= 25156 1
+ 13157 23614
+ 2788 25160
+ 2785 25161
+ 2784 25162
+ 2782 25163
+ 6741 25164
+ 13483 25165
+ 15145 23699
+ 4536 25167
+ 3931 25168
+ 2694 25169
+ 2691 25170
+ 12629 25171
+ 23664 25172
= 25173 1
+ 13483 25164
+ 6741 25175
+ 23664 25171
+ 12629 25177
= 25178 12695
= 25177 1
+ 13483 25163
+ 2782 25181
+ 23664 25170
+ 2691 25183
= 25184 3023
= 25183 1
+ 13483 25162
+ 2784 25187
+ 23664 25169
+ 2694 25189
= 25190 3534
= 25189 1
+ 13483 25161
+ 2785 25193
+ 23664 25168
+ 3931 25195
= 25196 3933
= 25195 1
+ 13483 25160
+ 2788 25199
+ 23664 25167
+ 4536 25201
= 25202 4538
+ 23664 15778
+ 15145 24005
= 25204 25205
spec 24384 13157 24385
spec 25206 23614 25207
refl 25200
law 25209
subst 25203 25199 23616 25208 25210
+ 23664 4538
+ 4536 24005
= 25212 25213
spec 24384 2788 24385
spec 25214 25160 25215
subst 25198 25200 23617 25211 25216
refl 25194
law 25218
subst 25197 25193 23617 25217 25219
+ 23664 3933
+ 3931 24005
= 25221 25222
spec 24384 2785 24385
spec 25223 25161 25224
subst 25192 25194 25094 25220 25225
refl 25188
law 25227
subst 25191 25187 25094 25226 25228
+ 23664 3534
+ 2694 24005
= 25230 25231
spec 24384 2784 24385
spec 25232 25162 25233
subst 25186 25188 25095 25229 25234
refl 25182
law 25236
subst 25185 25181 25095 25235 25237
+ 23664 3023
+ 2691 24005
= 25239 25240
spec 24384 2782 24385
spec 25241 25163 25242
subst 25180 25182 25096 25238 25243
refl 25176
law 25245
subst 25179 25175 25096 25244 25246
+ 23664 12695
+ 12629 24005
= 25248 25249
spec 24384 6741 24385
spec 25250 25164 25251
subst 25174 25176 25097 25247 25252
+ 23648 23647
+ 13483 25254
+ 23666 23663
+ 23664 25256
= 25257 24005
= 25256 1
+ 13157 23613
+ 2788 25260
+ 2785 25261
+ 2784 25262
+ 2782 25263
+ 6741 25264
+ 23609 25265
+ 15145 23698
+ 4536 25267
+ 3931 25268
+ 2694 25269
+ 2691 25270
+ 12629 25271
+ 23611 25272
= 25273 1
+ 23609 25264
+ 6741 25275
+ 23611 25271
+ 12629 25277
= 25278 12695
= 25277 1
+ 23609 25263
+ 2782 25281
+ 23611 25270
+ 2691 25283
= 25284 3023
= 25283 1
+ 23609 25262
+ 2784 25287
+ 23611 25269
+ 2694 25289
= 25290 3534
= 25289 1
+ 23609 25261
+ 2785 25293
+ 23611 25268
+ 3931 25295
= 25296 3933
= 25295 1
+ 23609 25260
+ 2788 25299
+ 23611 25267
+ 4536 25301
= 25302 4538
+ 23611 15778
+ 15145 24007
= 25304 25305
spec 24456 13157 24457
spec 25306 23613 25307
refl 25300
law 25309
subst 25303 25299 25160 25308 25310
+ 23611 4538
+ 4536 24007
= 25312 25313
spec 24456 2788 24457
spec 25314 25260 25315
subst 25298 25300 25161 25311 25316
refl 25294
law 25318
subst 25297 25293 25161 25317 25319
+ 23611 3933
+ 3931 24007
= 25321 25322
spec 24456 2785 24457
spec 25323 25261 25324
subst 25292 25294 25162 25320 25325
refl 25288
law 25327
subst 25291 25287 25162 25326 25328
+ 23611 3534
+ 2694 24007
= 25330 25331
spec 24456 2784 24457
spec 25332 25262 25333
subst 25286 25288 25163 25329 25334
refl 25282
law 25336
subst 25285 25281 25163 25335 25337
+ 23611 3023
+ 2691 24007
= 25339 25340
spec 24456 2782 24457
spec 25341 25263 25342
subst 25280 25282 25164 25338 25343
refl 25276
law 25345
subst 25279 25275 25164 25344 25346
+ 23611 12695
+ 12629 24007
= 25348 25349
spec 24456 6741 24457
spec 25350 25264 25351
subst 25274 25276 25165 25347 25352
+ 23611 23647
+ 23609 25354
+ 23665 23663
+ 23611 25356
= 25357 24007
= 25356 1
+ 23611 23646
+ 6741 25360
+ 23665 23662
+ 12629 25362
= 25363 12695
= 25362 1
+ 23611 23645
+ 2782 25366
+ 23665 23661
+ 2691 25368
= 25369 3023
= 25368 1
+ 23611 23644
+ 2784 25372
+ 23665 23660
+ 2694 25374
= 25375 3534
= 25374 1
+ 23611 23643
+ 2785 25378
+ 23665 23659
+ 3931 25380
= 25381 3933
= 25380 1
+ 23611 23642
+ 2788 25384
+ 23665 23658
+ 4536 25386
= 25387 4538
= 25386 1
+ 23611 23641
+ 13157 25390
+ 23665 23657
+ 15145 25392
= 25393 15778
= 25392 1
+ 23611 23610
+ 15227 25396
+ 23665 23656
+ 15146 25398
= 25399 16228
spec 24511 23610 24512
refl 25397
law 25402
subst 25400 25396 23612 25401 25403
+ 23665 16228
+ 15146 24453
= 25405 25406
spec 24525 15227 24526
spec 25407 23610 25408
subst 25395 25397 23613 25404 25409
refl 25391
law 25411
subst 25394 25390 23613 25410 25412
+ 23665 15778
+ 15145 24453
= 25414 25415
spec 24525 13157 24526
spec 25416 23641 25417
subst 25389 25391 25260 25413 25418
refl 25385
law 25420
subst 25388 25384 25260 25419 25421
+ 23665 4538
+ 4536 24453
= 25423 25424
spec 24525 2788 24526
spec 25425 23642 25426
subst 25383 25385 25261 25422 25427
refl 25379
law 25429
subst 25382 25378 25261 25428 25430
+ 23665 3933
+ 3931 24453
= 25432 25433
spec 24525 2785 24526
spec 25434 23643 25435
subst 25377 25379 25262 25431 25436
refl 25373
law 25438
subst 25376 25372 25262 25437 25439
+ 23665 3534
+ 2694 24453
= 25441 25442
spec 24525 2784 24526
spec 25443 23644 25444
subst 25371 25373 25263 25440 25445
refl 25367
law 25447
subst 25370 25366 25263 25446 25448
+ 23665 3023
+ 2691 24453
= 25450 25451
spec 24525 2782 24526
spec 25452 23645 25453
subst 25365 25367 25264 25449 25454
refl 25361
law 25456
subst 25364 25360 25264 25455 25457
+ 23665 12695
+ 12629 24453
= 25459 25460
spec 24525 6741 24526
spec 25461 23646 25462
subst 25359 25361 25265 25458 25463
refl 25355
law 25465
subst 25358 25354 25265 25464 25466
spec 24553 23647 24559
subst 25259 25355 25266 25467 25468
subst 25259 25266 25165 25353 25469
refl 25255
law 25471
subst 25258 25254 25165 25470 25472
spec 24568 23647 24574
subst 25159 25255 25166 25473 25474
subst 25159 25166 25097 25253 25475
refl 25155
law 25477
subst 25158 25154 25097 25476 25478
spec 24583 23647 24589
subst 25093 25155 25098 25479 25480
subst 25093 25098 25043 25153 25481
refl 25089
law 25483
subst 25092 25088 25043 25482 25484
+ 23669 1
+ 12640 24581
= 25486 25487
+ 13483 5
+ 25489 1
= 25490 13484
all 25491
spec 23 12581 1313
spec 25492 23650 25493
spec 25488 23647 25494
subst 25039 25089 25044 25485 25495
subst 25039 25044 25017 25087 25496
refl 25035
law 25498
subst 25038 25034 25017 25497 25499
+ 23670 1
+ 12581 25486
= 25501 25502
spec 13520 23651 13521
spec 25503 23647 25504
subst 25015 25035 25018 25500 25505
subst 25015 25018 24991 25033 25506
refl 25011
law 25508
subst 25014 25010 24991 25507 25509
+ 23671 1
+ 12638 25501
= 25511 25512
spec 13535 23652 13536
spec 25513 23647 25514
subst 24989 25011 24992 25510 25515
subst 24989 24992 23625 25009 25516
refl 24985
law 25518
subst 24988 24984 23625 25517 25519
+ 23672 1
+ 12577 25511
= 25521 25522
spec 13550 23653 13551
spec 25523 23647 25524
subst 24983 24985 23626 25520 25525
+ 23654 1035
+ 23672 23606
= 25528 25521
= 23606 1
+ 23643 14537
+ 23659 14544
= 25532 1
+ 2782 24699
+ 6741 25534
+ 2788 25535
+ 2691 24702
+ 12629 25537
+ 4536 25538
= 25539 1
+ 2788 25534
+ 6741 25541
+ 4536 25537
+ 12629 25543
= 25544 12695
= 25543 1
+ 2782 24700
+ 2691 24703
= 25548 3023
refl 25547
law 25550
subst 25549 24700 23645 24723 25551
spec 24892 24699 24893
subst 25546 25547 23646 25552 25553
refl 25542
law 25555
subst 25545 25541 23646 25554 25556
+ 4536 12695
= 25558 24899
spec 23820 6741 23821
spec 25559 25534 25560
subst 25540 25542 23647 25557 25561
+ 23642 14537
+ 2788 25563
+ 23658 14544
+ 4536 25565
= 25566 4538
= 25565 1
+ 2782 24677
+ 6741 25569
+ 13157 25570
+ 2691 24683
+ 12629 25572
+ 15145 25573
= 25574 1
+ 13157 25569
+ 6741 25576
+ 15145 25572
+ 12629 25578
= 25579 12695
= 25578 1
+ 2782 24724
+ 2691 24726
= 25583 3023
refl 25582
law 25585
subst 25584 24724 24699 24748 25586
+ 15145 3023
+ 2691 15778
= 25588 25589
spec 23908 2782 23909
spec 25590 24677 25591
subst 25581 25582 25534 25587 25592
refl 25577
law 25594
subst 25580 25576 25534 25593 25595
+ 15145 12695
+ 12629 15778
= 25597 25598
spec 23908 6741 23909
spec 25599 25569 25600
subst 25575 25577 25535 25596 25601
+ 23641 14537
+ 13157 25603
+ 23657 14544
+ 15145 25605
= 25606 15778
= 25605 1
+ 2784 24781
+ 2782 25609
+ 6741 25610
+ 15227 25611
+ 2694 24783
+ 2691 25613
+ 12629 25614
+ 15146 25615
= 25616 1
+ 15227 25610
+ 6741 25618
+ 15146 25614
+ 12629 25620
= 25621 12695
= 25620 1
+ 15227 25609
+ 2782 25624
+ 15146 25613
+ 2691 25626
= 25627 3023
= 25626 1
+ 15146 3534
= 25630 24800
spec 24014 2784 24015
spec 25631 24781 25632
subst 25629 24787 24677 24798 25633
refl 25625
law 25635
subst 25628 25624 24677 25634 25636
+ 15146 3023
+ 2691 16228
= 25638 25639
spec 24014 2782 24015
spec 25640 25609 25641
subst 25623 25625 25569 25637 25642
refl 25619
law 25644
subst 25622 25618 25569 25643 25645
+ 15146 12695
+ 12629 16228
= 25647 25648
spec 24014 6741 24015
spec 25649 25610 25650
subst 25617 25619 25570 25646 25651
+ 23610 14537
+ 15227 25653
+ 23656 14544
+ 15146 25655
= 25656 16228
= 25655 1
+ 23610 14536
+ 6741 25659
+ 23656 14543
+ 12629 25661
= 25662 12695
= 25661 1
+ 23610 14535
+ 2782 25665
+ 23656 14542
+ 2691 25667
= 25668 3023
= 25667 1
+ 23610 2785
+ 2784 25671
+ 23656 3931
+ 2694 25673
= 25674 3534
+ 1 23656
= 24114 25676
spec 15 23610 1313
spec 25677 2785 25678
refl 25672
law 25680
subst 25675 25671 24781 25679 25681
+ 23656 3534
+ 2694 24114
= 25683 25684
spec 24122 2784 24123
spec 25685 2785 25686
subst 25670 25672 25609 25682 25687
refl 25666
law 25689
subst 25669 25665 25609 25688 25690
+ 23656 3023
+ 2691 24114
= 25692 25693
spec 24122 2782 24123
spec 25694 14535 25695
subst 25664 25666 25610 25691 25696
refl 25660
law 25698
subst 25663 25659 25610 25697 25699
+ 23656 12695
+ 12629 24114
= 25701 25702
spec 24122 6741 24123
spec 25703 14536 25704
subst 25658 25660 25611 25700 25705
refl 25654
law 25707
subst 25657 25653 25611 25706 25708
spec 24185 14537 24191
subst 25608 25654 25612 25709 25710
subst 25608 25612 25570 25652 25711
refl 25604
law 25713
subst 25607 25603 25570 25712 25714
spec 24200 14537 24206
subst 25568 25604 25571 25715 25716
subst 25568 25571 25535 25602 25717
refl 25564
law 25719
subst 25567 25563 25535 25718 25720
spec 24215 14537 24221
subst 25533 25564 25536 25721 25722
subst 25533 25536 23647 25562 25723
+ 23643 1034
+ 23659 12569
= 25726 24213
refl 25725
law 25728
subst 25727 1034 14537 14820 25729
+ 1 12569
= 23606 25731
= 23605 1
+ 24673 23641
spec 24754 23641 24755
+ 24673 1026
+ 24679 23604
= 25737 24752
= 23604 1
+ 15227 1025
+ 15146 23603
= 25741 16228
refl 25740
law 25743
subst 25742 1025 23610 24818 25744
= 23604 24822
refl 1026
law 25747
subst 25746 1024 15227 24848 25748
subst 25739 25740 23641 25745 25749
refl 25736
law 25751
subst 25738 1026 23641 25750 25752
+ 1 23604
= 23605 25754
= 23602 1
+ 2788 1022
+ 4536 974
= 25758 4538
refl 25757
law 25760
subst 25759 1022 13157 24911 25761
= 23602 24915
refl 1023
law 25764
subst 25763 1021 2788 24947 25765
subst 25756 25757 24673 25762 25766
refl 1027
law 25768
subst 25755 1023 24673 25767 25769
subst 25733 25736 25734 25753 25770
subst 25733 25734 23643 25735 25771
refl 1035
law 25773
subst 25732 1027 23643 25772 25774
subst 25530 25725 25531 25730 25775
subst 25530 25531 23647 25724 25776
refl 25527
law 25778
subst 25529 1035 23647 25777 25779
+ 1 23606
= 23607 25781
= 23600 1
+ 12577 24602
+ 6618 25784
+ 25785 24349
+ 12638 24604
+ 12577 25787
+ 25788 24354
= 25789 1
+ 25784 24349
+ 6618 25791
+ 25787 24354
+ 12577 25793
= 25794 12693
= 25793 1
+ 24602 24349
+ 12577 25797
+ 24604 24354
+ 12638 25799
= 25800 12849
= 25799 1
+ 12640 24365
+ 13483 24367
= 25804 13485
refl 25803
law 25806
subst 25805 24365 24278 24396 25807
spec 24607 24349 24608
subst 25802 25803 24294 25808 25809
subst 25802 24294 23652 24323 25810
refl 25798
law 25812
subst 25801 25797 23652 25811 25813
+ 25787 1
+ 12638 24605
= 25815 25816
spec 13535 24602 13536
spec 25817 24349 25818
subst 25796 25798 23653 25814 25819
refl 25792
law 25821
subst 25795 25791 23653 25820 25822
+ 25788 1
+ 12577 25815
= 25824 25825
spec 13550 25784 13551
spec 25826 24349 25827
subst 25790 25792 23654 25823 25828
+ 25785 1019
+ 25788 23599
= 25831 25824
= 23599 1
+ 12578 23609
+ 24421 25834
+ 24426 24421
= 25836 1
+ 12578 23648
+ 12581 25838
+ 12640 12948
= 25840 13515
spec 13488 12578 13489
spec 25841 23648 25842
+ 23611 25834
+ 12581 25844
+ 23665 24421
+ 12640 25846
= 25847 13425
= 25846 1
+ 12578 24614
+ 23665 23611
+ 12581 25851
= 25852 12948
refl 25850
law 25854
subst 25853 24614 23648 24615 25855
spec 24519 23609 24527
subst 25849 25850 25838 25856 25857
refl 25845
law 25859
subst 25848 25844 25838 25858 25860
+ 24426 1
+ 12640 24453
= 25862 25863
spec 25492 23611 25493
spec 25864 25834 25865
subst 25837 25845 25839 25861 25866
subst 25837 25839 24349 25843 25867
+ 24421 1018
+ 24426 1017
= 25870 25862
= 1017 1
* 963 19308
* 961 19636
= 25874 1
+ 1055 1048
+ 1054 1047
= 25877 1
+ 12578 1048
+ 12581 1047
= 25880 12948
refl 25879
law 25882
subst 25881 1048 23609 24619 25883
= 25877 24623
refl 25876
law 25886
subst 25885 1055 12578 13652 25887
subst 25878 25879 25834 25884 25888
* 961 118
+ 1054 6484
= 25890 25891
spec 19404 17 19405
spec 25892 676 25893
subst 25875 25876 25834 25889 25894
= 1017 6484
refl 1018
law 25897
subst 25896 956 19308 19719 25898
subst 25872 25873 25834 25895 25899
refl 25869
law 25901
subst 25871 1018 25834 25900 25902
+ 1 1017
= 23599 25904
= 23598 1
* 955 7703
= 25907 1
+ 1045 23634
= 25909 1
+ 12640 23634
= 25911 13425
refl 25880
law 25913
subst 25912 1047 23611 24625 25914
+ 1 23634
= 25909 25916
refl 25877
law 25918
subst 25917 1054 12581 13658 25919
subst 25910 25880 24421 25915 25920
+ 1045 1052
= 1015 25922
spec 19549 117 19550
spec 25923 743 25924
subst 25908 25877 24421 25921 25925
= 23598 1052
refl 1017
law 25928
subst 25927 953 19636 19671 25929
subst 25906 25874 24421 25926 25930
refl 1019
law 25932
subst 25905 1017 24421 25931 25933
subst 25833 25869 25835 25903 25934
subst 25833 25835 24349 25868 25935
refl 25830
law 25937
subst 25832 1019 24349 25936 25938
+ 1 23599
= 23600 25940
= 23597 1
+ 12577 13483
+ 6618 12640
+ 25943 25944
+ 12638 23664
+ 25946 25943
= 25947 1
+ 6618 24602
+ 12577 25949
+ 12638 12693
= 25951 13639
spec 13382 6618 13383
spec 25952 24602 25953
+ 13483 25944
+ 12577 25955
+ 23664 25943
+ 12638 25957
= 25958 12849
= 25957 1
+ 6618 24637
+ 23664 13483
+ 12577 25962
= 25963 12693
refl 25961
law 25965
subst 25964 24637 24602 24641 25966
spec 24411 12640 24412
subst 25960 25961 25949 25967 25968
refl 25956
law 25970
subst 25959 25955 25949 25969 25971
+ 25946 1
= 25973 24401
spec 13535 13483 13536
spec 25974 25944 25975
subst 25948 25956 25950 25972 25976
subst 25948 25950 25785 25954 25977
+ 25943 1015
+ 25946 1014
= 25980 25973
= 1014 1
* 955 19456
* 952 19306
= 25984 1
+ 1052 1045
+ 1051 1044
= 25987 1
+ 6618 1045
+ 12577 1044
= 25990 12693
refl 25989
law 25992
subst 25991 1045 12640 24645 25993
= 25987 24649
refl 25986
law 25996
subst 25995 1052 6618 13678 25997
subst 25988 25989 25944 25994 25998
spec 19661 1 19662
spec 19548 132 26000
subst 25985 25986 25944 25999 26001
= 1014 1028
refl 1015
law 26004
subst 26003 133 19456 19584 26005
subst 25982 25983 25944 26002 26006
refl 25979
law 26008
subst 25981 1015 25944 26007 26009
+ 1 1014
= 23597 26011
= 23596 1
* 2645 19308
= 26014 1
+ 12602 23632
= 26016 1
+ 12638 23632
= 26018 12849
refl 25990
law 26020
subst 26019 1044 13483 24651 26021
+ 1 23632
= 26016 26023
refl 25987
law 26025
subst 26024 1051 12577 13684 26026
subst 26017 25990 25943 26022 26027
* 2645 25
+ 12602 6750
= 26029 26030
spec 19709 5 19710
spec 26031 283 26032
subst 26015 25987 25943 26028 26033
= 23596 6750
refl 1014
law 26036
subst 26035 966 19306 19439 26037
subst 26013 25984 25943 26034 26038
refl 1016
law 26040
subst 26012 1014 25943 26039 26041
subst 25942 25979 25945 26010 26042
subst 25942 25945 25785 25978 26043
refl 1020
law 26045
subst 25941 1016 25785 26044 26046
subst 25783 25830 25786 25939 26047
subst 25783 25786 23654 25829 26048
refl 1036
law 26050
subst 25782 1020 23654 26049 26051
subst 23608 25527 24981 25780 26052
subst 23608 24981 23626 25526 26053
subst 23608 23626 1059 24980 26054
mp 1060 23595 26055
intro 26056
gen 26057
gen 26058
gen 26059
gen 26060
gen 26061
gen 26062
gen 26063
gen 26064
gen 26065
gen 26066
gen 26067
gen 26068
mp 1075 15127 26069
intro 26070
= 17 17
imp 463 26072
+ 70 117
= 26074 117
imp 26075 89
all 26076
imp 26077 89
imp 26078 89
imp 946 26079
imp 26080 89
imp 495 26081
imp 26082 89
imp 26073 26083
imp 26084 89
= 117 0
= 5 132
imp 26086 26087
= 221 132
imp 26089 89
all 26090
imp 26091 89
= 174 132
imp 26093 89
all 26094
imp 26095 89
+ 312 17
= 26097 283
imp 26098 89
all 26099
imp 26100 89
imp 26101 89
imp 26096 26102
imp 26103 89
imp 26092 26104
imp 26105 89
imp 26088 26106
imp 26107 89
= 1 132
imp 26086 26109
+ 312 5
= 26111 283
imp 26112 89
all 26113
imp 26114 89
imp 26115 89
imp 472 26116
imp 26117 89
imp 26092 26118
imp 26119 89
imp 26110 26120
imp 26121 89
imp 26122 109
imp 26108 26123
all 26124
= 5 283
imp 462 26126
= 920 676
imp 26128 89
all 26129
imp 26130 89
imp 26131 89
imp 389 26132
imp 26133 89
imp 468 26134
imp 26135 89
imp 26127 26136
imp 26137 89
= 1 283
imp 462 26139
= 562 676
imp 26141 89
all 26142
imp 26143 89
imp 26144 89
imp 393 26145
imp 26146 89
imp 468 26147
imp 26148 89
imp 26140 26149
imp 26150 89
imp 26151 109
imp 26138 26152
all 26153
all 26154
spec 936 17 1313
spec 26155 5 26156
spec 26125 1 26157
spec 933 17 26158
mp 600 26159 1313
* 5 0
+ 26161 17
= 26162 17
imp 26163 89
imp 946 26164
imp 26165 89
* 17 0
+ 26167 1
= 26168 117
imp 26169 89
imp 393 26170
imp 26171 89
imp 26172 573
+ 153 1
= 26174 132
imp 26175 89
imp 472 26176
imp 26177 89
imp 26178 26122
all 26179
= 448 283
imp 26181 89
imp 393 26182
imp 26183 89
imp 26184 26151
all 26185
all 26186
spec 941 17 1313
spec 26187 5 26188
spec 26180 0 26189
spec 26173 17 26190
mp 946 1313 1313
+ 26167 117
= 26193 1
+ 0 17
spec 3 17 1313
+ 1 117
= 26193 26197
mul0 5
law 26199
refl 26162
law 26201
subst 26198 26161 0 26200 26202
subst 26194 26195 17 26196 26203
mp 26163 26192 26204
intro 26205
mp 26166 26191 26206
mp 26085 26160 26207
intro 26208
intro 26209
gen 26210
gen 26211
gen 26212
mp 951 26071 26213
intro 26214
= 0 17
= 0 1
imp 26217 89
imp 225 26218
spec 194 0 1313
spec 26219 17 26220
= 221 173
imp 26222 89
all 26223
imp 26224 89
imp 191 225
imp 26225 26226
imp 113 225
imp 495 26228
all 26229
spec 130 51 1313
spec 26230 198 26231
spec 26227 17 26232
imp 102 427
spec 180 0 1313
spec 26234 1 26235
spec 102 1 1313
mp 102 26236 26237
mp 427 26233 26238
mp 393 1313 1313
intro 26240
intro 26241
mp 451 1313 26242
intro 26243
dne 26244
mp 393 26239 26245
mp 468 26221 26246
refl 17
law 26248
subst 560 17 0 1313 26249
mp 26216 26247 26250
intro 26251
dne 26252
intro 26253
mp 561 1313 26254
mp 393 1313 26245
spec 564 5 1313
mp 449 1313 1313
intro 26258
intro 26259
mp 451 1313 26260
intro 26261
dne 26262
mp 449 26257 26263
intro 26264
mp 566 26256 26265
intro 26266
intro 26267
mp 570 26255 26268
intro 26269
intro 26270
gen 26271
gen 26272
gen 26273
gen 26274
mp 942 26215 26275
intro 26276
imp 462 89
= 527 132
imp 26279 89
all 26280
imp 26281 89
imp 26282 922
imp 26283 89
= 117 17
imp 531 26099
imp 26286 89
imp 26285 89
imp 109 26288
= 506 283
imp 26290 89
all 26291
imp 26292 89
+ 310 117
= 26294 283
imp 26295 89
imp 26293 26296
imp 26297 89
+ 507 1
= 26299 676
imp 26300 89
all 26301
imp 26302 89
+ 1133 132
= 26304 676
imp 26305 89
imp 26303 26306
imp 26307 89
= 7 676
imp 26309 89
all 26310
imp 26311 89
+ 284 1
= 26313 676
imp 26314 89
imp 26312 26315
imp 26316 89
= 132 1
imp 26318 89
imp 37 26319
imp 26320 89
imp 26317 26321
imp 26308 26322
s 676
+ 26324 1
= 26325 743
imp 26326 89
all 26327
imp 26328 89
+ 1094 283
= 26330 743
imp 26331 89
imp 26329 26332
imp 26333 89
+ 677 1
= 26335 743
imp 26336 89
imp 808 26337
imp 26338 89
= 283 1
imp 26340 89
imp 547 26341
imp 26342 89
imp 26339 26343
imp 26334 26344
all 26345
= 527 963
imp 26347 89
all 26348
imp 26349 89
+ 2667 17
= 26351 963
imp 26352 89
imp 26350 26353
imp 26354 89
= 7 963
imp 26356 89
all 26357
imp 26358 89
+ 1145 1
= 26360 963
imp 26361 89
imp 26359 26362
imp 26363 89
= 132 5
imp 26365 549
imp 26366 89
imp 26364 26367
imp 26355 26368
all 26369
all 26370
= 527 961
imp 26372 89
all 26373
imp 26374 89
+ 1032 17
= 26376 961
imp 26377 89
imp 26375 26378
imp 26379 89
= 7 961
imp 26381 89
all 26382
imp 26383 89
+ 7590 1
= 26385 961
imp 26386 89
imp 26384 26387
imp 26388 89
imp 26389 551
imp 26380 26390
all 26391
all 26392
all 26393
= 533 955
imp 26395 89
imp 531 26396
imp 26397 89
= 542 955
imp 26399 89
imp 541 26400
imp 26401 89
imp 26402 551
imp 26398 26403
all 26404
all 26405
all 26406
all 26407
spec 558 283 1313
spec 26408 132 26409
spec 26394 5 26410
spec 26371 117 26411
spec 26346 1 26412
spec 26323 17 26413
mp 26298 26414 1313
mp 26287 26415 1313
mp 26285 1313 1313
intro 26417
intro 26418
mp 26289 26416 26419
intro 26420
dne 26421
intro 26422
mp 531 1313 1313
mp 26098 26424 1313
intro 26425
mp 26287 26423 26426
mp 26285 1313 26427
intro 26428
gen 26429
mp 26100 1313 26430
intro 26431
dne 26432
intro 26433
mp 26101 1313 1313
intro 26435
intro 26436
mp 26103 1313 26437
intro 26438
dne 26439
mp 26101 26434 26440
intro 26441
mp 26096 1313 1313
intro 26443
intro 26444
mp 26103 1313 26445
intro 26446
dne 26447
mp 26096 26442 26448
intro 26449
mp 26105 1313 1313
intro 26451
intro 26452
mp 26107 1313 26453
intro 26454
dne 26455
= 0 117
imp 26457 89
= 2 132
imp 26459 89
all 26460
imp 26461 89
imp 26218 225
imp 102 26463
spec 215 0 1313
spec 26464 117 26465
spec 102 117 1313
mp 26462 26466 26467
refl 0
law 26469
subst 196 0 117 1313 26470
mp 26086 1313 26471
intro 26472
mp 26458 26468 26473
mp 26092 26456 26474
mp 26104 26450 26475
intro 26476
mp 26282 1313 1313
mp 921 26478 1313
intro 26479
mp 26284 26477 26480
mp 37 1313 26481
intro 26482
gen 26483
mp 923 1313 26484
intro 26485
dne 26486
intro 26487
mp 924 1313 1313
intro 26489
intro 26490
mp 926 1313 26491
intro 26492
dne 26493
mp 924 26488 26494
intro 26495
mp 389 1313 1313
intro 26497
intro 26498
mp 926 1313 26499
intro 26500
dne 26501
mp 389 26496 26502
intro 26503
mp 928 1313 1313
intro 26505
intro 26506
mp 930 1313 26507
intro 26508
dne 26509
imp 26216 89
= 2 117
imp 26512 89
all 26513
imp 26514 89
spec 26464 17 26465
spec 102 17 1313
mp 26515 26516 26517
subst 196 0 17 1313 26470
mp 462 1313 26519
intro 26520
mp 26511 26518 26521
mp 468 26510 26522
mp 927 26504 26523
mp 109 1313 26524
intro 26525
= 1 5
mp 561 1313 1313
intro 26528
intro 26529
mp 572 1313 26530
intro 26531
dne 26532
mp 462 26533 1313
refl 1
law 26535
subst 26527 1 117 26534 26536
mp 919 1313 1313
intro 26538
intro 26539
mp 930 1313 26540
intro 26541
dne 26542
mp 462 26543 1313
subst 548 117 1 26537 26544
mp 109 1313 26545
intro 26546
mp 26278 26526 26547
intro 26548
dne 26549
intro 26550
intro 26551
gen 26552
gen 26553
gen 26554
gen 26555
mp 937 26277 26556
intro 26557
+ 880 7590
* 743 676
+ 26560 6139
= 26559 26561
imp 26562 89
all 26563
imp 26564 89
imp 26565 89
all 26566
imp 26567 89
imp 26568 26527
imp 26527 26568
imp 26570 89
imp 26569 26571
= 743 0
= 5 532
imp 26573 26574
= 221 963
imp 26576 89
all 26577
imp 26578 89
= 174 963
imp 26580 89
all 26581
imp 26582 89
+ 6139 17
= 26584 880
imp 26585 89
all 26586
imp 26587 89
imp 26588 89
imp 26583 26589
imp 26590 89
imp 26579 26591
imp 26592 89
imp 26575 26593
imp 26594 89
= 1 883
imp 26573 26596
+ 6139 5
= 26598 26560
imp 26599 89
all 26600
imp 26601 89
imp 26602 89
imp 26359 26603
imp 26604 89
imp 26579 26605
imp 26606 89
imp 26597 26607
imp 26608 89
+ 883 6470
+ 1025 6484
= 26610 26611
imp 26612 89
all 26613
imp 26614 89
imp 26615 89
all 26616
imp 26617 89
imp 26618 109
imp 109 26618
imp 26620 89
imp 26619 26621
imp 26622 89
imp 26609 26623
imp 26595 26624
= 963 0
imp 26626 881
= 221 961
imp 26628 89
all 26629
imp 26630 89
= 174 961
imp 26632 89
all 26633
imp 26634 89
+ 6484 17
= 26636 883
imp 26637 89
all 26638
imp 26639 89
imp 26640 89
imp 26635 26641
imp 26642 89
imp 26631 26643
imp 26644 89
imp 26627 26645
imp 26646 89
= 1 26560
imp 26626 26648
+ 6484 5
= 26650 1025
imp 26651 89
all 26652
imp 26653 89
imp 26654 89
imp 26384 26655
imp 26656 89
imp 26631 26657
imp 26658 89
imp 26649 26659
imp 26660 89
+ 26560 1029
+ 23603 1052
= 26662 26663
imp 26664 89
all 26665
imp 26666 89
imp 26667 89
all 26668
imp 26669 89
imp 26670 109
imp 109 26670
imp 26672 89
imp 26671 26673
imp 26674 89
imp 26661 26675
imp 26647 26676
all 26677
= 961 0
= 5 883
imp 26679 26680
= 221 955
imp 26682 89
all 26683
imp 26684 89
= 174 955
imp 26686 89
all 26687
imp 26688 89
+ 1052 17
= 26690 26560
imp 26691 89
all 26692
imp 26693 89
imp 26694 89
imp 26689 26695
imp 26696 89
imp 26685 26697
imp 26698 89
imp 26681 26699
imp 26700 89
imp 26679 587
= 7 955
imp 26703 89
all 26704
imp 26705 89
+ 1052 5
= 26707 117
imp 26708 89
all 26709
imp 26710 89
imp 26711 89
imp 26706 26712
imp 26713 89
imp 26685 26714
imp 26715 89
imp 26702 26716
imp 26717 89
+ 1025 1051
+ 132 1028
= 26719 26720
imp 26721 89
all 26722
imp 26723 89
imp 26724 89
all 26725
imp 26726 89
imp 26727 109
imp 109 26727
imp 26729 89
imp 26728 26730
imp 26731 89
imp 26718 26732
imp 26701 26733
all 26734
all 26735
= 955 0
imp 26737 641
= 221 952
imp 26739 89
all 26740
imp 26741 89
= 174 952
imp 26743 89
all 26744
imp 26745 89
+ 1028 17
= 26747 132
imp 26748 89
all 26749
imp 26750 89
imp 26751 89
imp 26746 26752
imp 26753 89
imp 26742 26754
imp 26755 89
imp 26738 26756
imp 26757 89
imp 26737 587
= 7 952
imp 26760 89
all 26761
imp 26762 89
+ 1028 5
= 26764 117
imp 26765 89
all 26766
imp 26767 89
imp 26768 89
imp 26763 26769
imp 26770 89
imp 26742 26771
imp 26772 89
imp 26759 26773
imp 26774 89
+ 283 12565
+ 132 6750
= 26776 26777
imp 26778 89
all 26779
imp 26780 89
imp 26781 89
all 26782
imp 26783 89
imp 26784 109
imp 109 26784
imp 26786 89
imp 26785 26787
imp 26788 89
imp 26775 26789
imp 26758 26790
all 26791
all 26792
all 26793
spec 698 676 1313
spec 26794 473 26795
spec 26736 880 26796
spec 26678 1 26797
spec 26625 5 26798
mp 907 26799 1313
mp 894 26800 1313
mp 26569 1313 1313
intro 26802
intro 26803
mp 26572 26801 26804
intro 26805
dne 26806
+ 132 7590
+ 676 6139
= 26808 26809
imp 26810 89
all 26811
imp 26812 89
imp 26813 89
all 26814
imp 26815 89
+ 283 7590
+ 743 6139
= 26817 26818
imp 26819 89
all 26820
imp 26821 89
imp 26822 89
all 26823
imp 26824 89
+ 676 6470
+ 963 6484
= 26826 26827
imp 26828 89
all 26829
imp 26830 89
imp 26831 89
all 26832
imp 26833 89
+ 283 6470
+ 17 6484
= 26835 26836
imp 26837 89
all 26838
imp 26839 89
imp 26840 89
all 26841
imp 26842 89
+ 1055 6484
= 26610 26844
imp 26845 89
all 26846
imp 26847 89
imp 26848 89
all 26849
imp 26850 89
imp 26843 26851
imp 26834 26852
+ 743 1029
+ 961 1052
= 26854 26855
imp 26856 89
all 26857
imp 26858 89
imp 26859 89
all 26860
imp 26861 89
+ 117 1029
+ 17 1052
= 26863 26864
imp 26865 89
all 26866
imp 26867 89
imp 26868 89
all 26869
imp 26870 89
+ 1115 1029
+ 1031 1052
= 26872 26873
imp 26874 89
all 26875
imp 26876 89
imp 26877 89
all 26878
imp 26879 89
imp 26871 26880
imp 26862 26881
all 26882
+ 963 1051
= 26884 26720
imp 26885 89
all 26886
imp 26887 89
imp 26888 89
all 26889
imp 26890 89
+ 117 1051
+ 17 1028
= 26892 26893
imp 26894 89
all 26895
imp 26896 89
imp 26897 89
all 26898
imp 26899 89
+ 1032 1051
+ 151 1028
= 26901 26902
imp 26903 89
all 26904
imp 26905 89
imp 26906 89
all 26907
imp 26908 89
imp 26900 26909
imp 26891 26910
all 26911
all 26912
+ 117 12565
+ 17 6750
= 26914 26915
imp 26916 89
all 26917
imp 26918 89
imp 26919 89
all 26920
imp 26921 89
+ 863 12565
+ 151 6750
= 26923 26924
imp 26925 89
all 26926
imp 26927 89
imp 26928 89
all 26929
imp 26930 89
imp 26922 26931
imp 26784 26932
all 26933
all 26934
all 26935
spec 878 676 1313
spec 26936 117 26937
spec 26913 283 26938
spec 26883 17 26939
spec 26853 132 26940
= 1 676
imp 26573 26942
= 26598 743
imp 26944 89
all 26945
imp 26946 89
imp 26947 89
imp 26359 26948
imp 26949 89
imp 26579 26950
imp 26951 89
imp 26943 26952
imp 26953 89
+ 17 6470
= 26955 26827
imp 26956 89
all 26957
imp 26958 89
imp 26959 89
all 26960
imp 26961 89
imp 26954 26962
= 1 743
imp 463 26964
= 589 963
imp 26966 89
all 26967
imp 26968 89
imp 26969 89
imp 372 26970
imp 26971 89
imp 495 26972
imp 26973 89
imp 26965 26974
imp 26975 89
+ 961 247
= 270 26977
imp 26978 89
all 26979
imp 26980 89
imp 26981 89
all 26982
imp 26983 89
imp 26976 26984
all 26985
spec 611 283 1313
spec 26986 676 26987
spec 26963 117 26988
mp 764 26989 1313
mp 26825 26941 26990
imp 26573 26139
= 26598 676
imp 26993 89
all 26994
imp 26995 89
imp 26996 89
imp 26359 26997
imp 26998 89
imp 26579 26999
imp 27000 89
imp 26992 27001
imp 27002 89
+ 743 6484
= 26955 27004
imp 27005 89
all 27006
imp 27007 89
imp 27008 89
all 27009
imp 27010 89
imp 27003 27011
imp 463 26942
= 589 743
imp 27014 89
all 27015
imp 27016 89
imp 27017 89
imp 372 27018
imp 27019 89
imp 495 27020
imp 27021 89
imp 27013 27022
imp 27023 89
+ 963 247
= 270 27025
imp 27026 89
all 27027
imp 27028 89
imp 27029 89
all 27030
imp 27031 89
imp 27024 27032
all 27033
spec 611 132 1313
spec 27034 676 27035
spec 27012 17 27036
mp 782 27037 1313
mp 26816 26991 27038
mp 26568 26807 27039
subst 26527 1 5 27040 26536
intro 27041
intro 27042
intro 27043
intro 27044
gen 27045
gen 27046
gen 27047
gen 27048
gen 27049
gen 27050
gen 27051
mp 918 26558 27052
intro 27053
+ 532 677
= 27055 865
imp 27056 89
all 27057
imp 27058 89
imp 27059 89
all 27060
imp 27061 89
+ 532 679
= 864 27063
imp 27064 89
all 27065
imp 27066 89
imp 27067 89
all 27068
imp 27069 89
+ 12607 1145
+ 880 752
= 27071 27072
imp 27073 89
all 27074
imp 27075 89
imp 27076 89
all 27077
imp 27078 89
+ 880 1145
+ 17 752
= 27080 27081
imp 27082 89
all 27083
imp 27084 89
imp 27085 89
all 27086
imp 27087 89
= 27071 27081
imp 27089 89
all 27090
imp 27091 89
imp 27092 89
all 27093
imp 27094 89
imp 27088 27095
imp 27079 27096
* 743 283
+ 27098 7590
+ 117 6139
= 27099 27100
imp 27101 89
all 27102
imp 27103 89
imp 27104 89
all 27105
imp 27106 89
+ 117 7590
+ 17 6139
= 27108 27109
imp 27110 89
all 27111
imp 27112 89
imp 27113 89
all 27114
imp 27115 89
= 27099 27109
imp 27117 89
all 27118
imp 27119 89
imp 27120 89
all 27121
imp 27122 89
imp 27116 27123
imp 27107 27124
all 27125
+ 132 6470
+ 117 6484
= 27127 27128
imp 27129 89
all 27130
imp 27131 89
imp 27132 89
all 27133
imp 27134 89
+ 117 6470
= 27136 26836
imp 27137 89
all 27138
imp 27139 89
imp 27140 89
all 27141
imp 27142 89
= 27127 26836
imp 27144 89
all 27145
imp 27146 89
imp 27147 89
all 27148
imp 27149 89
imp 27143 27150
imp 27135 27151
all 27152
all 27153
spec 420 132 1313
spec 27154 153 27155
spec 27126 69 27156
spec 27097 70 27157
+ 676 1145
+ 283 752
= 27159 27160
imp 27161 89
all 27162
imp 27163 89
imp 27164 89
all 27165
imp 27166 89
+ 1116 1145
+ 1133 752
= 27168 27169
imp 27170 89
all 27171
imp 27172 89
imp 27173 89
all 27174
imp 27175 89
imp 27167 27176
+ 743 7590
= 27178 27100
imp 27179 89
all 27180
imp 27181 89
imp 27182 89
all 27183
imp 27184 89
+ 1093 7590
+ 473 6139
= 27186 27187
imp 27188 89
all 27189
imp 27190 89
imp 27191 89
all 27192
imp 27193 89
imp 27185 27194
all 27195
+ 151 6470
+ 473 6484
= 27197 27198
imp 27199 89
all 27200
imp 27201 89
imp 27202 89
all 27203
imp 27204 89
imp 27135 27205
all 27206
all 27207
spec 845 132 1313
spec 27208 117 27209
spec 27196 17 27210
spec 27177 5 27211
mp 687 27212 1313
mp 27070 27158 27213
+ 132 1145
+ 117 752
= 27215 27216
imp 27217 89
all 27218
imp 27219 89
imp 27220 89
all 27221
imp 27222 89
+ 847 1145
+ 849 752
= 27224 27225
imp 27226 89
all 27227
imp 27228 89
imp 27229 89
all 27230
imp 27231 89
imp 27223 27232
= 26817 27100
imp 27234 89
all 27235
imp 27236 89
imp 27237 89
all 27238
imp 27239 89
+ 2783 7590
+ 849 6139
= 27241 27242
imp 27243 89
all 27244
imp 27245 89
imp 27246 89
all 27247
imp 27248 89
imp 27240 27249
all 27250
+ 847 6470
+ 849 6484
= 27252 27253
imp 27254 89
all 27255
imp 27256 89
imp 27257 89
all 27258
imp 27259 89
imp 27135 27260
all 27261
all 27262
spec 861 132 1313
spec 27263 5 27264
spec 27251 1 27265
spec 27233 17 27266
mp 722 27267 1313
mp 27062 27214 27268
intro 27269
intro 27270
gen 27271
gen 27272
gen 27273
gen 27274
gen 27275
mp 879 27054 27276
intro 27277
+ 12580 677
+ 12579 679
= 27279 27280
imp 27281 89
all 27282
imp 27283 89
imp 27284 89
all 27285
imp 27286 89
+ 12639 1145
+ 12630 752
= 27288 27289
imp 27290 89
all 27291
imp 27292 89
imp 27293 89
all 27294
imp 27295 89
* 676 473
+ 12580 27297
= 27298 27280
imp 27299 89
all 27300
imp 27301 89
spec 27294 69 1313
* 283 69
+ 847 27304
* 283 70
+ 849 27306
= 27305 27307
spec 27300 70 1313
= 27298 1
* 17 296
+ 283 1116
* 117 27312
= 27313 1
* 17 297
+ 132 677
* 117 27316
= 27317 1
* 1 2783
+ 27319 849
* 676 153
+ 12579 27321
= 1 27322
= 27322 1
+ 849 27319
+ 12579 1
+ 1 12579
= 27326 27327
spec 15 849 1313
spec 27328 27319 27329
= 27322 27326
= 27321 1
* 283 6046
* 5 117
* 676 27334
= 27335 1
* 1 1133
* 5 1094
= 27338 59
refl 27337
law 27340
subst 27339 1133 2783 13812 27341
* 2681 17
* 2781 1
* 5 679
= 27344 27345
spec 86 1 1313
spec 85 283 27347
spec 27346 17 27348
* 287 17
* 677 117
= 27351 8224
refl 27350
law 27353
subst 27352 287 2681 7927 27354
= 1 27351
* 677 1
* 676 59
= 27357 27358
* 1145 1
* 743 59
= 27360 27361
all 27362
spec 86 283 1313
spec 27363 1 27364
spec 27359 17 27365
subst 27356 27350 27333 27366 27354
subst 27336 27350 27343 27355 27367
subst 27336 27343 27337 27349 27368
subst 27336 27337 27319 27342 27369
= 27321 679
= 247 8224
spec 66 17 1313
spec 27372 1 27373
refl 27306
law 27375
subst 27371 70 6046 27374 27376
subst 27332 27333 27319 27370 27377
refl 27307
law 27379
subst 27331 27306 27319 27378 27380
subst 27324 27325 27320 27330 27381
subst 27323 27307 27320 27382 27380
+ 2681 117
* 17 27384
+ 2781 132
* 117 27386
= 27387 1
* 17 2681
+ 27389 849
* 117 2781
+ 27391 12579
= 27392 27327
= 27391 1
* 6046 283
* 27334 1
* 5 247
= 27396 27397
spec 85 17 27347
spec 27398 283 27399
* 70 283
* 153 676
= 27402 6006
refl 27401
law 27404
subst 27403 70 6046 27374 27405
= 1 27402
* 153 1
* 117 59
= 27408 27409
* 310 1
* 132 59
= 27411 27412
all 27413
spec 86 17 1313
spec 27414 1 27415
spec 27410 283 27416
subst 27407 27401 27389 27417 27405
subst 27394 27401 27395 27406 27418
subst 27394 27395 27319 27400 27419
refl 27390
law 27421
subst 27393 27389 27319 27420 27422
* 117 2872
+ 27391 247
= 27424 27425
* 132 8
+ 310 312
= 27427 27428
all 27429
spec 74 17 1313
spec 27430 2681 27431
spec 27426 117 27432
subst 27388 27390 27320 27423 27433
= 27317 247
= 27316 1
+ 117 2681
= 133 19456
spec 15 117 1313
spec 27438 2681 27439
= 27316 133
refl 297
law 27442
subst 27441 287 2681 7927 27443
subst 27436 27437 27384 27440 27444
refl 27315
law 27446
subst 27435 297 27384 27445 27447
subst 27318 27385 27320 27434 27448
subst 27318 27320 27307 27383 27449
= 27313 247
refl 27311
law 27452
subst 27451 296 297 1313 27453
subst 27314 27315 27307 27450 27454
* 5 2783
+ 27456 847
= 1 27313
+ 2685 132
* 17 27459
+ 2688 283
* 117 27461
= 27462 1
* 17 2685
+ 27464 847
* 117 2688
+ 27466 12580
+ 1 12580
= 27467 27468
= 27466 1
* 5 17
* 27471 283
* 849 1
* 17 247
= 27473 27474
all 27410
spec 86 5 1313
spec 27476 17 27477
spec 27475 283 27478
* 69 283
* 473 676
= 27481 6006
spec 27372 5 27373
refl 27480
law 27484
subst 27482 69 27471 27483 27485
= 1 27481
* 473 1
* 117 70
= 27488 27489
spec 27414 5 27415
spec 27490 283 27491
subst 27487 27480 27464 27492 27485
subst 27470 27480 27472 27486 27493
subst 27470 27472 27456 27479 27494
refl 27465
law 27496
subst 27469 27464 27456 27495 27497
* 117 3521
+ 27466 247
= 27499 27500
spec 27430 2685 27431
spec 27501 132 27502
subst 27463 27465 27457 27498 27503
= 27312 1
+ 132 2685
spec 19582 2685 19583
= 27312 5940
refl 296
law 27509
subst 27508 284 2685 6009 27510
subst 27505 27506 27459 27507 27511
subst 27451 296 27459 27512 27453
subst 27314 27460 27457 27504 27513
subst 27458 27311 27457 27514 27453
+ 847 27456
= 12851 27468
spec 15 847 1313
spec 27517 27456 27518
= 27298 12851
= 27297 1
* 283 27471
* 676 849
= 27523 1
* 5 1133
* 17 1094
= 27526 70
refl 27525
law 27528
subst 27527 1133 2783 13812 27529
* 2685 17
* 2688 1
* 17 679
= 27532 27533
spec 27476 283 27477
spec 27534 17 27535
* 284 17
* 1116 117
= 27538 8224
refl 27537
law 27540
subst 27539 284 2685 6009 27541
= 1 27538
* 1116 1
* 676 70
= 27544 27545
spec 27363 5 27364
spec 27546 17 27547
subst 27543 27537 27522 27548 27541
subst 27524 27537 27531 27542 27549
subst 27524 27531 27525 27536 27550
subst 27524 27525 27456 27530 27551
= 27297 679
refl 27304
law 27554
subst 27553 69 27471 27483 27555
subst 27521 27522 27456 27552 27556
refl 27305
law 27558
subst 27520 27304 27456 27557 27559
subst 27310 27516 27457 27519 27560
subst 27310 27457 27311 27515 27561
subst 27310 27311 27307 27455 27562
mp 27308 27309 27563
intro 27564
mp 27302 27303 27565
intro 27566
mp 27296 1313 27567
intro 27568
gen 27569
mp 300 1313 27570
intro 27571
dne 27572
mp 27287 1313 27573
intro 27574
gen 27575
mp 303 1313 27576
intro 27577
dne 27578
intro 27579
gen 27580
gen 27581
gen 27582
gen 27583
mp 862 27278 27584
intro 27585
+ 863 27297
= 27587 27063
imp 27588 89
all 27589
imp 27590 89
spec 27077 69 1313
+ 151 27304
+ 473 27306
= 27593 27594
spec 27589 70 1313
= 27587 1
* 296 17
* 27312 117
= 27599 1
* 297 17
* 27316 117
= 27602 1
+ 532 27321
= 1 27604
= 27604 1
+ 1 27321
= 27604 27607
= 312 2680
spec 66 117 1313
spec 27609 17 27610
refl 27594
law 27612
subst 27608 473 849 27611 27613
subst 27606 27307 27325 27381 27614
subst 27606 27325 27320 27330 27615
subst 27605 27594 27320 27616 27613
* 27384 17
* 27386 117
= 27619 1
+ 27343 473
* 2781 117
+ 27622 532
= 27623 1
+ 27319 473
* 5 2692
+ 27626 532
+ 27626 1
= 27627 27628
refl 27625
law 27630
subst 27629 473 849 27611 27631
+ 1 532
= 27623 27633
= 27622 1
subst 27635 27337 27319 27342 27349
refl 27621
law 27637
subst 27634 27343 27319 27636 27638
subst 27624 27625 27320 27632 27639
* 27386 1
+ 27344 312
= 27641 27642
* 4795 1
* 2689 1
+ 27645 59
= 27644 27646
all 27647
spec 80 2681 1313
spec 27648 117 27649
spec 27643 17 27650
subst 27620 27621 27320 27640 27651
= 27602 8224
refl 27601
law 27654
subst 27653 297 27384 27445 27655
subst 27603 27618 27320 27652 27656
subst 27603 27320 27594 27617 27657
= 27599 8224
refl 27598
law 27660
subst 27659 296 297 1313 27661
subst 27600 27601 27594 27658 27662
= 1 27599
* 27459 17
* 27461 117
= 27666 1
+ 27531 151
* 2688 117
+ 27669 863
= 27670 1
+ 27456 151
* 17 2692
+ 27673 863
+ 27673 1
= 27674 27675
refl 27672
law 27677
subst 27676 151 847 13586 27678
= 27670 13590
= 27669 1
subst 27681 27525 27456 27530 27536
refl 27668
law 27683
subst 27680 27531 27456 27682 27684
subst 27671 27672 27457 27679 27685
* 27461 1
+ 27532 287
= 27687 27688
* 5828 1
* 2693 1
+ 27691 59
= 27690 27692
all 27693
spec 80 2685 1313
spec 27694 132 27695
spec 27689 17 27696
subst 27667 27668 27457 27686 27697
subst 27659 296 27459 27512 27661
subst 27600 27665 27457 27698 27699
subst 27664 27598 27457 27700 27661
+ 1 27297
= 27587 27702
refl 27593
law 27704
subst 27703 151 847 13586 27705
subst 27597 27305 27516 27560 27706
subst 27597 27516 27457 27519 27707
subst 27597 27457 27598 27701 27708
subst 27597 27598 27594 27663 27709
mp 27595 27596 27710
intro 27711
mp 27591 27592 27712
intro 27713
mp 27079 1313 27714
intro 27715
gen 27716
mp 300 1313 27717
intro 27718
dne 27719
mp 27070 1313 27720
intro 27721
gen 27722
mp 303 1313 27723
intro 27724
dne 27725
intro 27726
gen 27727
gen 27728
gen 27729
gen 27730
mp 846 27586 27731
intro 27732
+ 783 7590
+ 743 676
+ 27735 6139
= 27734 27736
imp 27737 89
all 27738
imp 27739 89
imp 27740 89
all 27741
imp 27742 89
imp 27743 26527
imp 26527 27743
imp 27745 89
imp 27744 27746
= 5 810
imp 26573 27748
= 26584 783
imp 27750 89
all 27751
imp 27752 89
imp 27753 89
imp 26583 27754
imp 27755 89
imp 26579 27756
imp 27757 89
imp 27749 27758
imp 27759 89
= 1 791
imp 26573 27761
= 26598 27735
imp 27763 89
all 27764
imp 27765 89
imp 27766 89
imp 26359 27767
imp 27768 89
imp 26579 27769
imp 27770 89
imp 27762 27771
imp 27772 89
+ 791 6470
+ 963 743
+ 27775 6484
= 27774 27776
imp 27777 89
all 27778
imp 27779 89
imp 27780 89
all 27781
imp 27782 89
imp 27783 109
imp 109 27783
imp 27785 89
imp 27784 27786
imp 27787 89
imp 27773 27788
imp 27760 27789
imp 26626 784
= 26636 791
imp 27792 89
all 27793
imp 27794 89
imp 27795 89
imp 26635 27796
imp 27797 89
imp 26631 27798
imp 27799 89
imp 27791 27800
imp 27801 89
= 1 27735
imp 26626 27803
= 26650 27775
imp 27805 89
all 27806
imp 27807 89
imp 27808 89
imp 26384 27809
imp 27810 89
imp 26631 27811
imp 27812 89
imp 27804 27813
imp 27814 89
+ 27735 1029
+ 961 963
+ 27817 1052
= 27816 27818
imp 27819 89
all 27820
imp 27821 89
imp 27822 89
all 27823
imp 27824 89
imp 27825 109
imp 109 27825
imp 27827 89
imp 27826 27828
imp 27829 89
imp 27815 27830
imp 27802 27831
all 27832
= 5 791
imp 26679 27834
= 26690 27735
imp 27836 89
all 27837
imp 27838 89
imp 27839 89
imp 26689 27840
imp 27841 89
imp 26685 27842
imp 27843 89
imp 27835 27844
imp 27845 89
+ 27775 1051
= 27847 26720
imp 27848 89
all 27849
imp 27850 89
imp 27851 89
all 27852
imp 27853 89
imp 27854 109
imp 109 27854
imp 27856 89
imp 27855 27857
imp 27858 89
imp 26718 27859
imp 27846 27860
all 27861
all 27862
spec 26794 342 26795
spec 27863 783 27864
spec 27833 1 27865
spec 27790 5 27866
mp 821 27867 1313
mp 802 27868 1313
mp 27744 1313 1313
intro 27870
intro 27871
mp 27747 27869 27872
intro 27873
dne 27874
+ 963 17
+ 27876 6484
= 27774 27877
imp 27878 89
all 27879
imp 27880 89
imp 27881 89
all 27882
imp 27883 89
imp 26843 27884
imp 26834 27885
+ 953 1029
+ 961 17
+ 27888 1052
= 27887 27889
imp 27890 89
all 27891
imp 27892 89
imp 27893 89
all 27894
imp 27895 89
imp 26871 27896
imp 26862 27897
all 27898
+ 963 117
+ 27900 1051
+ 138 1028
= 27901 27902
imp 27903 89
all 27904
imp 27905 89
imp 27906 89
all 27907
imp 27908 89
imp 26900 27909
imp 26891 27910
all 27911
all 27912
+ 723 12565
+ 138 6750
= 27914 27915
imp 27916 89
all 27917
imp 27918 89
imp 27919 89
all 27920
imp 27921 89
imp 26922 27922
imp 26784 27923
all 27924
all 27925
all 27926
spec 738 676 1313
spec 27927 117 27928
spec 27913 283 27929
spec 27899 17 27930
spec 27886 132 27931
mp 26825 27932 26990
mp 26816 27933 27038
mp 27743 27875 27934
subst 26527 1 5 27935 26536
intro 27936
intro 27937
intro 27938
intro 27939
gen 27940
gen 27941
gen 27942
gen 27943
gen 27944
gen 27945
gen 27946
mp 832 27733 27947
intro 27948
+ 810 677
= 27950 725
imp 27951 89
all 27952
imp 27953 89
imp 27954 89
all 27955
imp 27956 89
+ 810 679
= 724 27958
imp 27959 89
all 27960
imp 27961 89
imp 27962 89
all 27963
imp 27964 89
+ 676 132
+ 27966 1145
+ 783 752
= 27967 27968
imp 27969 89
all 27970
imp 27971 89
imp 27972 89
all 27973
imp 27974 89
+ 783 1145
= 27976 27081
imp 27977 89
all 27978
imp 27979 89
imp 27980 89
all 27981
imp 27982 89
= 27967 27081
imp 27984 89
all 27985
imp 27986 89
imp 27987 89
all 27988
imp 27989 89
imp 27983 27990
imp 27975 27991
+ 743 283
+ 27993 7590
= 27994 27100
imp 27995 89
all 27996
imp 27997 89
imp 27998 89
all 27999
imp 28000 89
= 27994 27109
imp 28002 89
all 28003
imp 28004 89
imp 28005 89
all 28006
imp 28007 89
imp 27116 28008
imp 28001 28009
all 28010
spec 27154 140 27155
spec 28011 18 28012
spec 27992 25 28013
+ 956 1145
+ 283 17
+ 28016 752
= 28015 28017
imp 28018 89
all 28019
imp 28020 89
imp 28021 89
all 28022
imp 28023 89
imp 27167 28024
+ 743 17
+ 28026 7590
+ 342 6139
= 28027 28028
imp 28029 89
all 28030
imp 28031 89
imp 28032 89
all 28033
imp 28034 89
imp 27185 28035
all 28036
+ 138 6470
+ 342 6484
= 28038 28039
imp 28040 89
all 28041
imp 28042 89
imp 28043 89
all 28044
imp 28045 89
imp 27135 28046
all 28047
all 28048
spec 712 132 1313
spec 28049 117 28050
spec 28037 17 28051
spec 28025 5 28052
mp 687 28053 1313
mp 27965 28014 28054
+ 282 1145
+ 286 752
= 28056 28057
imp 28058 89
all 28059
imp 28060 89
imp 28061 89
all 28062
imp 28063 89
imp 27223 28064
+ 17 283
+ 28066 7590
+ 286 6139
= 28067 28068
imp 28069 89
all 28070
imp 28071 89
imp 28072 89
all 28073
imp 28074 89
imp 27240 28075
all 28076
+ 282 6470
+ 286 6484
= 28078 28079
imp 28080 89
all 28081
imp 28082 89
imp 28083 89
all 28084
imp 28085 89
imp 27135 28086
all 28087
all 28088
spec 337 132 1313
spec 28089 5 28090
spec 28077 1 28091
spec 28065 17 28092
mp 722 28093 1313
mp 27957 28055 28094
intro 28095
intro 28096
gen 28097
gen 28098
gen 28099
gen 28100
gen 28101
mp 739 27949 28102
intro 28103
+ 723 1116
= 28105 27958
imp 28106 89
all 28107
imp 28108 89
spec 27973 5 1313
spec 28107 1 1313
= 28105 1
+ 296 17
+ 27312 117
= 28114 1
+ 297 17
+ 27316 117
= 28117 1
+ 2681 286
= 1 27950
= 27950 1
+ 286 2681
+ 117 132
+ 28123 2781
= 28124 1
+ 17 27384
+ 117 2872
+ 2781 118
= 28127 28128
+ 132 8
+ 5 133
= 28130 28131
all 28132
spec 34 17 1313
spec 28133 2681 28134
spec 28129 117 28135
+ 17 27437
+ 132 2781
+ 117 28138
= 28139 118
refl 28137
law 28141
subst 28140 27437 27384 27440 28142
+ 28123 1
+ 117 133
= 28144 28145
+ 132 5
+ 28147 1
= 28148 28130
all 28149
spec 23 17 1313
spec 28150 117 28151
spec 28146 2681 28152
subst 28125 28137 28126 28143 28153
subst 28125 28126 28119 28136 28154
+ 28123 677
= 28156 28144
refl 288
law 28158
subst 28157 287 2681 7927 28159
= 27950 11043
spec 27438 17 27439
refl 701
law 28163
subst 28161 342 286 28162 28164
subst 28121 288 28122 28160 28165
subst 28121 28122 28119 28155 28166
subst 28120 701 28119 28167 28164
+ 27384 17
+ 27386 117
= 28170 1
+ 2681 342
+ 2781 810
= 28173 2872
refl 28172
law 28175
subst 28174 342 286 28162 28176
+ 27386 1
+ 2781 133
= 28178 28179
spec 4798 117 4799
spec 28180 17 28181
subst 28171 28172 28119 28177 28182
= 28117 26197
refl 28116
law 28185
subst 28184 297 27384 27445 28186
subst 28118 28169 28119 28183 28187
subst 28118 28119 701 28168 28188
= 28114 26197
refl 28113
law 28191
subst 28190 296 297 1313 28192
subst 28115 28116 701 28189 28193
+ 2685 282
= 1 28114
+ 27459 17
+ 27461 117
= 28198 1
+ 2685 138
+ 2688 723
= 28201 3521
spec 19582 17 19583
refl 28200
law 28204
subst 28202 138 282 28203 28205
+ 27461 1
+ 2688 5940
= 28207 28208
spec 5831 132 5832
spec 28209 17 28210
subst 28199 28200 28195 28206 28211
subst 28190 296 27459 27512 28192
subst 28115 28197 28195 28212 28213
subst 28196 28113 28195 28214 28192
+ 282 2685
+ 117 283
+ 28217 2688
= 28218 1
+ 17 27459
+ 117 3521
+ 2688 118
= 28221 28222
spec 28133 2685 28134
spec 28223 132 28224
+ 17 27506
+ 283 2688
+ 117 28227
= 28228 118
refl 28226
law 28230
subst 28229 27506 27459 27507 28231
+ 28217 1
+ 117 5940
= 28233 28234
spec 28150 132 28151
spec 28235 2685 28236
subst 28219 28226 28220 28232 28237
subst 28219 28220 28195 28225 28238
+ 28217 1116
= 28240 28233
refl 285
law 28242
subst 28241 284 2685 6009 28243
= 28105 6013
refl 700
law 28246
subst 28245 138 282 28203 28247
subst 28112 285 28216 28244 28248
subst 28112 28216 28195 28239 28249
subst 28112 28195 28113 28215 28250
subst 28112 28113 701 28194 28251
mp 702 28111 28252
intro 28253
mp 28109 28110 28254
intro 28255
mp 27975 1313 28256
intro 28257
gen 28258
mp 300 1313 28259
intro 28260
dne 28261
mp 27965 1313 28262
intro 28263
gen 28264
mp 303 1313 28265
intro 28266
dne 28267
intro 28268
gen 28269
gen 28270
gen 28271
gen 28272
mp 713 28104 28273
intro 28274
imp 640 89
= 27215 27081
imp 28277 89
all 28278
imp 28279 89
imp 28280 89
all 28281
imp 28282 89
= 527 676
imp 28284 89
all 28285
imp 28286 89
imp 26312 548
imp 28287 28288
imp 28283 28289
imp 808 109
imp 789 28291
imp 27116 28292
all 28293
spec 398 132 1313
spec 28294 5 28295
spec 28290 1 28296
= 678 715
imp 28298 89
all 28299
imp 28300 89
imp 28301 89
all 28302
imp 28303 89
+ 283 679
= 714 28305
imp 28306 89
all 28307
imp 28308 89
imp 28309 89
all 28310
imp 28311 89
+ 676 752
= 27215 28313
imp 28314 89
all 28315
imp 28316 89
imp 28317 89
all 28318
imp 28319 89
= 27159 27081
imp 28321 89
all 28322
imp 28323 89
imp 28324 89
all 28325
imp 28326 89
imp 28327 28283
imp 28320 28328
= 26817 27109
imp 28330 89
all 28331
imp 28332 89
imp 28333 89
all 28334
imp 28335 89
imp 27116 28336
imp 27240 28337
all 28338
spec 27154 5 27155
spec 28339 117 28340
spec 28329 1 28341
= 283 0
imp 28343 26109
= 221 676
imp 28345 89
all 28346
imp 28347 89
+ 679 5
= 28349 283
imp 28350 89
all 28351
imp 28352 89
imp 28353 89
imp 26312 28354
imp 28355 89
imp 28348 28356
imp 28357 89
imp 28344 28358
imp 28359 89
+ 17 1145
= 28361 28313
imp 28362 89
all 28363
imp 28364 89
imp 28365 89
all 28366
imp 28367 89
imp 28360 28368
imp 463 26139
= 589 676
imp 28371 89
all 28372
imp 28373 89
imp 28374 89
imp 372 28375
imp 28376 89
imp 495 28377
imp 28378 89
imp 28370 28379
imp 28380 89
+ 743 247
= 270 28382
imp 28383 89
all 28384
imp 28385 89
imp 28386 89
all 28387
imp 28388 89
imp 28381 28389
all 28390
spec 611 117 1313
spec 28391 132 28392
spec 28369 5 28393
mp 662 28394 1313
mp 28312 28342 28395
= 27316 715
imp 28397 89
all 28398
imp 28399 89
imp 28400 89
all 28401
imp 28402 89
+ 283 1145
= 28404 27081
imp 28405 89
all 28406
imp 28407 89
imp 28408 89
all 28409
imp 28410 89
imp 28411 28327
imp 27167 28412
= 27178 27109
imp 28414 89
all 28415
imp 28416 89
imp 28417 89
all 28418
imp 28419 89
imp 27116 28420
imp 27185 28421
all 28422
spec 27154 117 27155
spec 28423 17 28424
spec 28413 1 28425
mp 687 28426 1313
+ 17 677
= 28428 680
imp 28429 89
all 28430
imp 28431 89
imp 28432 89
all 28433
imp 28434 89
+ 117 1145
= 28436 27081
imp 28437 89
all 28438
imp 28439 89
imp 28440 89
all 28441
imp 28442 89
= 28361 27216
imp 28444 89
all 28445
imp 28446 89
imp 28447 89
all 28448
imp 28449 89
imp 28443 28450
+ 17 7590
= 28452 27100
imp 28453 89
all 28454
imp 28455 89
imp 28456 89
all 28457
imp 28458 89
imp 27116 28459
all 28460
spec 332 132 1313
spec 28461 1 28462
spec 28451 17 28463
imp 28343 560
= 28349 132
imp 28466 89
all 28467
imp 28468 89
imp 28469 89
imp 26312 28470
imp 28471 89
imp 28348 28472
imp 28473 89
imp 28465 28474
imp 28475 89
= 28361 27160
imp 28477 89
all 28478
imp 28479 89
imp 28480 89
all 28481
imp 28482 89
imp 28476 28483
imp 463 26109
= 589 283
imp 28486 89
all 28487
imp 28488 89
imp 28489 89
imp 372 28490
imp 28491 89
imp 495 28492
imp 28493 89
imp 28485 28494
imp 28495 89
+ 676 247
= 270 28497
imp 28498 89
all 28499
imp 28500 89
imp 28501 89
all 28502
imp 28503 89
imp 28496 28504
all 28505
spec 611 17 1313
spec 28506 132 28507
spec 28484 1 28508
mp 675 28509 1313
mp 28435 28464 28510
mp 28403 28427 28511
mp 28304 28396 28512
mp 722 28297 28513
mp 659 1313 1313
intro 28515
intro 28516
mp 661 1313 28517
intro 28518
dne 28519
= 0 132
imp 28521 89
= 2 283
imp 28523 89
all 28524
imp 28525 89
spec 26464 132 26465
spec 102 132 1313
mp 28526 28527 28528
subst 196 0 132 1313 26470
mp 640 1313 28530
intro 28531
mp 28522 28529 28532
mp 646 28520 28533
mp 650 1313 1313
intro 28535
intro 28536
mp 657 28534 28537
intro 28538
dne 28539
mp 650 28514 28540
mp 672 1313 1313
intro 28542
intro 28543
mp 674 1313 28544
intro 28545
dne 28546
mp 646 28547 28533
mp 541 1313 1313
intro 28549
intro 28550
mp 670 28548 28551
intro 28552
dne 28553
mp 541 28541 28554
mp 109 1313 28555
intro 28556
mp 663 1313 1313
intro 28558
intro 28559
mp 674 1313 28560
intro 28561
dne 28562
mp 640 28563 1313
subst 26527 1 17 28564 26536
+ 283 623
+ 132 48
= 28566 28567
imp 28568 89
all 28569
imp 28570 89
imp 28571 89
all 28572
imp 28573 89
imp 28574 26285
imp 26285 28574
imp 28576 89
imp 28575 28577
+ 676 623
= 28579 625
imp 28580 89
all 28581
imp 28582 89
imp 28583 89
all 28584
imp 28585 89
imp 28586 26318
imp 26318 28586
imp 28588 89
imp 28587 28589
imp 28590 89
spec 638 117 1313
spec 28591 17 28592
mp 28575 1313 1313
intro 28594
intro 28595
mp 28578 28593 28596
intro 28597
dne 28598
+ 676 69
+ 283 70
= 28600 28601
imp 28602 89
all 28603
imp 28604 89
imp 28605 89
all 28606
imp 28607 89
subst 28608 132 0 1313 1313
mp 28574 28599 28609
subst 26318 17 1 28565 28610
mp 642 1313 1313
intro 28612
intro 28613
mp 661 1313 28614
intro 28615
dne 28616
mp 640 28617 1313
subst 548 117 1 28611 28618
mp 109 1313 28619
intro 28620
mp 28276 28557 28621
intro 28622
dne 28623
intro 28624
mp 688 1313 28625
= 714 680
imp 28627 89
all 28628
imp 28629 89
imp 28630 89
all 28631
imp 28632 89
+ 117 679
= 678 28634
imp 28635 89
all 28636
imp 28637 89
imp 28638 89
all 28639
imp 28640 89
+ 132 752
= 27159 28642
imp 28643 89
all 28644
imp 28645 89
imp 28646 89
all 28647
imp 28648 89
imp 28283 28327
imp 28649 28650
spec 28423 5 28424
spec 28651 17 28652
= 28361 28642
imp 28654 89
all 28655
imp 28656 89
imp 28657 89
all 28658
imp 28659 89
imp 28283 28660
spec 28461 5 28462
spec 28661 117 28662
mp 28312 28663 28395
mp 28641 28653 28664
refl 5
law 28666
subst 587 5 1 1313 28667
subst 28483 1 5 28668 28510
mp 28633 28665 28669
intro 28670
mp 689 28626 28671
intro 28672
intro 28673
intro 28674
gen 28675
gen 28676
gen 28677
gen 28678
gen 28679
mp 699 28275 28680
intro 28681
* 0 17
+ 132 28683
= 28684 1
= 624 1
+ 17 0
add0 17
law 28688
= 624 118
spec 49 1 1313
refl 625
law 28692
subst 28690 48 0 28691 28693
subst 28686 28687 17 28689 28694
subst 28685 625 17 28695 1313
= 1 28684
+ 117 0
add0 117
law 28699
= 28684 133
spec 49 5 1313
refl 624
law 28703
subst 28701 623 0 28702 28704
subst 28685 28698 117 28700 28705
subst 28697 624 117 28706 28704
subst 26318 624 17 28696 28707
mp 26285 1313 28708
intro 28709
gen 28710
mp 628 1313 28711
intro 28712
dne 28713
mp 37 1313 28714
intro 28715
gen 28716
mp 631 1313 28717
intro 28718
dne 28719
intro 28720
mp 633 1313 28721
+ 132 623
= 28723 625
imp 28724 89
all 28725
imp 28726 89
imp 28727 89
all 28728
imp 28729 89
+ 17 623
= 28731 625
imp 28732 89
all 28733
imp 28734 89
imp 28735 89
all 28736
imp 28737 89
spec 621 0 1313
spec 28738 5 28739
subst 28730 5 1 1313 28740
intro 28741
mp 634 28722 28742
intro 28743
gen 28744
gen 28745
mp 639 28682 28746
intro 28747
+ 5 26167
+ 5 70
= 28749 28750
imp 28751 89
all 28752
imp 28753 89
spec 618 0 1313
+ 1 26161
= 28756 28756
spec 28752 0 1313
refl 28756
law 28759
mp 28757 28758 28760
intro 28761
mp 28754 28755 28762
intro 28763
gen 28764
gen 28765
mp 622 28748 28766
intro 28767
imp 462 196
imp 26178 89
all 28770
imp 28771 89
imp 468 28772
imp 28773 89
imp 28769 28774
imp 28775 89
imp 28776 89
all 28777
imp 26184 89
all 28779
imp 28780 89
imp 495 28781
imp 28782 89
imp 491 28783
imp 28784 89
imp 28785 89
all 28786
imp 28787 89
spec 503 17 1313
spec 28788 5 28789
+ 283 312
= 311 28791
imp 28792 89
all 28793
imp 28794 89
imp 28795 89
all 28796
imp 28797 89
spec 28796 1 1313
+ 117 26167
= 28750 28800
spec 603 0 1313
= 270 1
+ 153 17
= 28804 1
* 117 0
+ 132 28806
= 1 28807
= 28807 1
= 28807 133
mul0 17
law 28811
refl 28800
law 28813
subst 28810 26167 0 28812 28814
subst 28809 28698 117 28700 28815
subst 28808 28800 117 28816 28814
imp 26086 463
= 152 283
imp 28819 89
imp 541 28820
imp 28821 89
imp 28822 89
all 28823
imp 28824 89
imp 26092 28825
imp 28826 89
imp 28818 28827
imp 28828 89
imp 26122 26175
imp 28829 28830
imp 640 463
+ 1133 1
= 28833 676
imp 28834 89
imp 26312 28835
imp 28836 89
imp 28837 89
all 28838
imp 28839 89
imp 646 28840
imp 28841 89
imp 28832 28842
imp 28843 89
imp 640 26139
= 664 676
imp 28846 89
all 28847
imp 28848 89
imp 28849 89
imp 541 28850
imp 28851 89
imp 646 28852
imp 28853 89
imp 28845 28854
imp 28855 89
imp 28856 543
imp 28844 28857
all 28858
= 474 743
imp 28860 89
imp 472 28861
imp 28862 89
imp 28863 89
all 28864
imp 28865 89
imp 468 28866
imp 28867 89
imp 464 28868
imp 28869 89
imp 462 26942
= 562 743
imp 28872 89
all 28873
imp 28874 89
imp 28875 89
imp 393 28876
imp 28877 89
imp 468 28878
imp 28879 89
imp 28871 28880
imp 28881 89
= 448 676
imp 28882 28883
imp 28870 28884
all 28885
all 28886
spec 585 117 1313
spec 28887 17 28888
spec 28859 1 28889
spec 28831 5 28890
mp 28776 28891 1313
mp 931 28892 1313
subst 28805 117 28800 28817 28893
+ 6046 5
= 1 28804
= 28804 42
refl 589
law 28898
subst 28897 70 6046 27374 28899
subst 28896 589 28895 28900 28899
+ 5 6046
= 25 42
spec 15 5 1313
spec 28903 6046 28904
= 270 25
refl 28750
law 28907
subst 28906 70 6046 27374 28908
subst 28803 28902 28895 28905 28909
subst 28803 28895 589 28901 28910
subst 28803 589 28800 28894 28911
mp 28801 28802 28912
intro 28913
mp 605 28799 28914
intro 28915
mp 28798 1313 28916
intro 28917
gen 28918
mp 28778 28790 28919
intro 28920
dne 28921
intro 28922
gen 28923
gen 28924
gen 28925
mp 612 28768 28926
intro 28927
imp 26086 462
+ 532 1
= 28930 283
imp 28931 89
imp 541 28932
imp 28933 89
imp 28934 89
all 28935
imp 28936 89
imp 26092 28937
imp 28938 89
imp 28929 28939
imp 28940 89
imp 26122 478
imp 28941 28942
imp 26092 28943
imp 28856 546
imp 28844 28945
imp 646 28946
all 28947
imp 28883 89
imp 393 28949
imp 28950 89
imp 28882 28951
imp 28870 28952
imp 468 28953
all 28954
all 28955
spec 579 117 1313
spec 28956 17 28957
spec 28948 5 28958
spec 28944 1 28959
mp 468 28960 26522
mp 485 28961 1313
mp 573 28962 1313
mp 451 28963 26260
intro 28964
dne 28965
mp 449 1313 28966
intro 28967
+ 473 5
= 28969 1
spec 3 1 1313
= 28969 13
= 473 1
= 473 6046
refl 69
law 28975
subst 28974 17 0 1313 28976
subst 28973 623 0 28702 28977
refl 448
law 28979
subst 28972 69 0 28978 28980
subst 28970 2 1 28971 28981
subst 28970 1 117 26534 28982
mp 449 1313 28983
intro 28984
mp 26278 28968 28985
intro 28986
dne 28987
intro 28988
intro 28989
gen 28990
gen 28991
gen 28992
gen 28993
mp 586 28928 28994
intro 28995
mp 482 1313 1313
intro 28997
intro 28998
mp 484 1313 28999
intro 29000
dne 29001
mp 468 29002 1313
= 28969 132
imp 29004 89
imp 26096 29005
imp 29006 89
+ 880 1
= 29008 676
imp 29009 89
imp 26312 29010
imp 29011 89
= 117 1
= 5 17
imp 29014 89
imp 29013 29015
+ 532 5
= 29017 283
imp 29018 89
imp 650 29019
imp 29020 89
+ 880 17
= 29022 676
imp 29023 89
imp 28287 29024
imp 29025 89
imp 26317 26367
imp 29026 29027
+ 883 117
= 29029 743
imp 29030 89
imp 751 29031
imp 29032 89
= 283 5
imp 29013 89
imp 29034 29035
imp 29036 89
imp 26339 29037
imp 29033 29038
all 29039
+ 26560 17
= 29041 963
imp 29042 89
imp 26350 29043
imp 29044 89
= 676 5
imp 29046 549
imp 29047 89
imp 26364 29048
imp 29045 29049
all 29050
all 29051
spec 26394 117 26410
spec 29052 5 29053
spec 29040 1 29054
spec 29028 17 29055
mp 29021 29056 1313
mp 26287 29057 1313
mp 29014 1313 1313
intro 29059
intro 29060
mp 29016 29058 29061
intro 29062
dne 29063
subst 29012 5 17 29064 1313
intro 29065
mp 26287 29066 26426
mp 537 1313 29067
intro 29068
gen 29069
mp 26100 1313 29070
intro 29071
dne 29072
intro 29073
mp 26101 29074 26440
intro 29075
mp 26096 29076 26448
intro 29077
mp 26092 26456 1313
mp 26104 29078 29079
intro 29080
mp 475 1313 1313
intro 29082
intro 29083
mp 477 1313 29084
intro 29085
dne 29086
mp 475 29081 29087
intro 29088
mp 472 1313 1313
intro 29090
intro 29091
mp 477 1313 29092
intro 29093
dne 29094
mp 472 29089 29095
intro 29096
mp 478 29097 1313
mp 29007 1313 29098
intro 29099
gen 29100
mp 480 29003 29101
intro 29102
dne 29103
intro 29104
intro 29105
intro 29106
gen 29107
gen 29108
gen 29109
gen 29110
mp 580 28996 29111
intro 29112
= 283 198
imp 29114 89
all 29115
spec 422 132 1313
= 221 429
imp 29118 89
all 29119
imp 29120 89
= 221 505
imp 29122 89
all 29123
imp 29124 89
= 506 5
imp 29126 89
all 29127
imp 29128 89
imp 29129 225
imp 29125 29130
spec 26230 173 26231
spec 29131 132 29132
spec 26234 17 26235
mp 26515 29134 26517
mp 29121 29133 29135
intro 26424
intro 29137
mp 536 1313 29138
intro 29139
dne 29140
mp 531 29136 29141
mp 646 29117 29142
= 132 17
imp 547 89
imp 29144 29145
imp 29146 89
= 506 6
imp 29148 89
all 29149
imp 29150 89
* 198 132
+ 29152 117
= 29153 676
imp 29154 89
imp 29151 29155
imp 29156 89
* 198 17
+ 29158 5
= 29159 676
imp 29160 89
imp 178 29161
imp 29162 89
= 118 283
imp 29164 89
all 29165
imp 29166 89
= 5940 117
imp 29168 89
all 29169
imp 29170 89
= 6070 5
imp 29172 89
all 29173
imp 29174 89
= 8 676
imp 29176 89
all 29177
imp 29178 89
imp 29179 26340
imp 29175 29180
spec 219 132 1313
spec 29181 17 29182
= 527 173
imp 29184 89
all 29185
imp 29186 89
* 6 117
+ 29188 17
= 29189 743
+ 58 132
= 29191 743
= 8 132
imp 29193 89
all 29194
imp 29195 89
imp 29192 29196
imp 29190 29197
imp 29187 29198
= 506 429
imp 29200 89
all 29201
imp 29202 89
* 173 5
+ 29204 117
= 29205 963
* 173 1
+ 29207 283
= 29208 963
imp 29209 209
imp 29206 29210
imp 29203 29211
all 29212
= 26299 505
imp 29214 89
all 29215
imp 29216 89
* 429 5
+ 29218 132
= 29219 961
+ 434 17
= 29221 961
imp 29222 209
imp 29220 29223
imp 29217 29224
all 29225
all 29226
= 513 955
= 516 955
imp 29229 209
imp 29228 29230
imp 511 29231
all 29232
all 29233
all 29234
= 513 952
= 516 952
imp 29237 209
imp 29236 29238
imp 511 29239
all 29240
all 29241
all 29242
all 29243
spec 525 676 1313
spec 29244 1 29245
spec 29235 5 29246
spec 29227 117 29247
spec 29213 17 29248
spec 29199 132 29249
mp 178 29250 1313
mp 29160 29251 1313
mp 29154 29252 1313
mp 29171 29183 29253
= 26299 173
imp 29255 89
all 29256
imp 29257 89
* 6 283
+ 29259 132
= 29260 743
+ 58 17
= 29262 743
imp 29263 29179
imp 29261 29264
imp 29258 29265
= 26325 429
imp 29267 89
all 29268
imp 29269 89
+ 29204 283
= 29271 963
+ 29207 117
= 29273 963
imp 29274 209
imp 29272 29275
imp 29270 29276
all 29277
s 743
+ 29279 1
= 29280 505
imp 29281 89
all 29282
imp 29283 89
+ 29218 676
= 29285 961
imp 29286 29223
imp 29284 29287
all 29288
all 29289
spec 29235 117 29246
spec 29290 5 29291
spec 29278 132 29292
spec 29266 17 29293
mp 29151 29294 1313
mp 29154 29295 1313
mp 29160 29296 1313
mp 29167 29254 29297
mp 29144 1313 29298
+ 29152 5
= 29153 29300
= 19456 42
imp 29302 29144
= 19581 13
imp 29304 29034
all 29305
spec 46 117 1313
spec 29306 5 29307
spec 29303 29152 29308
= 29260 1
= 743 1
= 29189 29262
refl 132
law 29313
subst 26139 132 17 29298 29314
refl 29159
law 29316
subst 29312 17 132 29315 29317
= 1 29189
subst 29319 29159 676 1313 29317
subst 29311 29159 29300 29318 29320
subst 29310 676 29300 29321 1313
mp 29301 29309 29322
mp 547 29299 29323
intro 29324
intro 29325
mp 29160 1313 1313
intro 29327
intro 29328
mp 29162 1313 29329
intro 29330
dne 29331
mp 29160 29326 29332
intro 29333
mp 178 1313 1313
intro 29335
intro 29336
mp 29162 1313 29337
intro 29338
dne 29339
mp 178 29334 29340
intro 29341
= 527 5
imp 29343 89
all 29344
imp 29345 89
+ 8224 17
= 29347 743
imp 29348 89
imp 29346 29349
imp 29350 89
subst 29351 283 198 1313 1313
mp 29163 29342 29352
intro 29353
mp 29154 1313 1313
intro 29355
intro 29356
mp 29156 1313 29357
intro 29358
dne 29359
mp 29154 29354 29360
intro 29361
mp 29151 1313 1313
intro 29363
intro 29364
mp 29156 1313 29365
intro 29366
dne 29367
mp 29151 29362 29368
intro 29369
= 26299 5
imp 29371 89
all 29372
imp 29373 89
+ 2681 132
= 29375 743
imp 29376 89
imp 29374 29377
imp 29378 89
subst 29379 283 198 1313 1313
mp 29157 29370 29380
mp 29147 1313 29381
intro 29382
gen 29383
mp 29116 29143 29384
intro 29385
dne 29386
intro 29387
intro 29388
gen 29389
gen 29390
gen 29391
gen 29392
gen 29393
gen 29394
mp 559 29113 29395
intro 29396
* 507 17
+ 29398 132
s 29399
+ 29400 1
= 29401 29399
imp 29402 89
all 29403
imp 29404 89
spec 186 513 1313
* 507 5
+ 29407 117
+ 29408 1
= 29409 29399
imp 29410 89
all 29411
imp 29412 89
= 29401 29408
imp 29414 89
all 29415
imp 29416 89
* 26324 117
+ 29418 283
s 29419
+ 29420 1
* 26324 17
+ 29422 132
= 29421 29423
imp 29424 89
all 29425
imp 29426 89
+ 29423 1
= 29428 5
imp 29429 89
all 29430
imp 29431 89
= 29421 5
imp 29433 89
all 29434
imp 29435 89
imp 29432 29436
imp 29427 29437
* 29279 132
+ 29439 676
s 29440
+ 29441 1
= 29442 17
imp 29443 89
all 29444
imp 29445 89
= 29442 5
imp 29447 89
all 29448
imp 29449 89
imp 113 29450
imp 29446 29451
all 29452
s 513
spec 130 29454 1313
spec 29453 516 29455
spec 29438 513 29456
+ 29398 507
+ 29458 1
= 29459 29408
imp 29460 89
all 29461
imp 29462 89
= 29401 29458
imp 29464 89
all 29465
imp 29466 89
+ 29418 26324
= 29421 29468
imp 29469 89
all 29470
imp 29471 89
+ 29468 1
= 29473 5
imp 29474 89
all 29475
imp 29476 89
imp 29477 29436
imp 29472 29478
+ 512 505
spec 29453 29480 29455
spec 29479 516 29481
+ 29398 505
+ 29483 1
= 29484 29458
imp 29485 89
all 29486
imp 29487 89
= 29401 29483
imp 29489 89
all 29490
imp 29491 89
+ 29418 507
= 29421 29493
imp 29494 89
all 29495
imp 29496 89
+ 29493 1
= 29498 5
imp 29499 89
all 29500
imp 29501 89
imp 29502 29436
imp 29497 29503
+ 512 429
spec 29453 29505 29455
spec 29504 29480 29506
= 29454 29505
= 29400 1
imp 29509 29436
spec 115 29454 1313
spec 29510 29505 29511
= 1 29483
addS 512 117
law 29514
refl 29505
law 29516
subst 29513 29505 29454 29515 29517
mp 29508 29512 29518
mp 29492 29507 29519
+ 29398 1
= 29521 29398
imp 29522 89
all 29523
imp 29524 89
+ 29418 1
= 29526 29418
imp 29527 89
all 29528
imp 29529 89
+ 29418 5
= 29498 29531
imp 29532 89
all 29533
imp 29534 89
imp 29374 29535
imp 29530 29536
+ 29439 1
= 29538 29439
imp 29539 89
all 29540
imp 29541 89
+ 29439 17
+ 29543 1
+ 29439 5
= 29544 29545
imp 29546 89
all 29547
imp 29548 89
imp 113 29549
imp 29542 29550
all 29551
s 963
* 29553 283
+ 29554 1
= 29555 117
imp 29556 89
all 29557
imp 29558 89
+ 29554 17
+ 29560 1
= 29561 140
imp 29562 89
all 29563
imp 29564 89
imp 113 29565
imp 29559 29566
all 29567
all 29568
spec 149 512 1313
spec 29569 512 29570
spec 29552 429 29571
spec 29537 505 29572
spec 97 512 1313
mp 29525 29573 29574
mp 511 29575 1313
mp 29488 29520 29576
mp 29467 29482 29577
+ 29407 1
= 29579 29408
imp 29580 89
all 29581
imp 29582 89
= 29459 29407
imp 29584 89
all 29585
imp 29586 89
= 29473 29422
imp 29588 89
all 29589
imp 29590 89
+ 29422 1
= 29592 5
imp 29593 89
all 29594
imp 29595 89
imp 29596 29477
imp 29591 29597
+ 29439 29279
+ 29599 1
= 29600 17
imp 29601 89
all 29602
imp 29603 89
= 29600 5
imp 29605 89
all 29606
imp 29607 89
imp 113 29608
imp 29604 29609
all 29610
spec 130 29480 1313
spec 29611 515 29612
spec 29598 516 29613
* 507 173
+ 29615 1
= 29616 29407
imp 29617 89
all 29618
imp 29619 89
= 29459 29615
imp 29621 89
all 29622
imp 29623 89
* 26324 429
= 29473 29625
imp 29626 89
all 29627
imp 29628 89
+ 29625 1
= 29630 5
imp 29631 89
all 29632
imp 29633 89
imp 29634 29477
imp 29629 29635
* 505 6
spec 29611 29637 29612
spec 29636 515 29638
= 29480 29637
= 29458 1
imp 29641 29477
spec 115 29480 1313
spec 29642 29637 29643
= 1 29615
mulS 505 5
law 29646
refl 29637
law 29648
subst 29645 29637 29480 29647 29649
mp 29640 29644 29650
mp 29624 29639 29651
= 26299 507
imp 29653 89
all 29654
imp 29655 89
= 26325 26324
imp 29657 89
all 29658
imp 29659 89
* 26324 5
= 29630 29661
imp 29662 89
all 29663
imp 29664 89
imp 29346 29665
imp 29660 29666
= 29280 29279
imp 29668 89
all 29669
imp 29670 89
* 29279 17
+ 29672 1
* 29279 5
= 29673 29674
imp 29675 89
all 29676
imp 29677 89
imp 113 29678
imp 29671 29679
all 29680
+ 29553 1
= 29682 117
imp 29683 89
all 29684
imp 29685 89
* 29553 17
+ 29687 1
= 29688 153
imp 29689 89
all 29690
imp 29691 89
imp 113 29692
imp 29686 29693
all 29694
all 29695
spec 162 505 1313
spec 29696 505 29697
spec 29681 6 29698
spec 29667 1 29699
spec 97 505 1313
mp 29656 29700 29701
mp 191 29702 1313
mp 29620 29652 29703
mp 29587 29614 29704
= 516 516
spec 29581 17 1313
refl 516
law 29708
mp 29706 29707 29709
intro 29710
mp 29583 29705 29711
mp 29463 29578 29712
mp 29417 29457 29713
= 516 513
= 29408 1
imp 29716 29432
spec 115 516 1313
spec 29717 513 29718
= 1 29399
refl 513
law 29721
subst 29720 513 283 1313 29722
subst 29716 283 513 29723 1313
mp 29715 29719 29724
mp 29413 29714 29725
mp 29405 29406 29726
intro 29727
imp 209 89
spec 374 1 1313
spec 373 5 29730
mp 29729 29731 1313
mp 191 29728 29732
intro 29733
dne 29734
intro 29735
intro 29736
intro 29737
gen 29738
gen 29739
gen 29740
gen 29741
gen 29742
gen 29743
mp 526 29397 29744
intro 29745
= 448 132
imp 29747 89
imp 393 29748
imp 29749 89
imp 29750 89
all 29751
imp 29752 89
imp 29753 89
all 29754
imp 29755 89
imp 225 29756
spec 460 5 1313
spec 29757 1 29758
spec 26464 1 26465
mp 102 29760 26237
subst 196 0 1 1313 26470
mp 196 1313 29762
intro 29763
mp 26218 29761 29764
mp 225 29759 29765
imp 28778 89
imp 26086 196
imp 546 89
all 29769
imp 29770 89
imp 26092 29771
imp 29772 89
imp 29768 29773
imp 29774 89
imp 29775 89
all 29776
imp 29777 89
spec 29776 5 1313
imp 478 28941
imp 546 28844
all 29781
imp 28951 28870
all 29783
all 29784
spec 489 117 1313
spec 29785 17 29786
spec 29782 5 29787
spec 29780 1 29788
mp 452 29789 1313
mp 485 29779 29790
intro 29791
mp 29778 1313 29792
intro 29793
gen 29794
mp 454 1313 29795
intro 29796
dne 29797
mp 29767 1313 29798
intro 29799
gen 29800
mp 457 29766 29801
intro 29802
dne 29803
mp 502 1313 29804
intro 29805
= 0 0
imp 196 29807
+ 26161 1
= 29809 17
imp 29810 89
imp 372 29811
imp 29812 89
imp 29813 89
all 29814
imp 29815 89
imp 225 29816
imp 29817 89
imp 29808 29818
imp 29819 89
spec 500 0 1313
intro 26470
mp 29808 1313 29822
spec 26219 1 26220
mp 225 29824 1313
subst 26527 1 0 1313 26536
mp 26217 29825 29826
intro 29827
dne 29828
intro 29829
mp 29817 29823 29830
intro 29831
mp 29820 29821 29832
intro 29833
mp 502 1313 29834
intro 29835
mp 197 29806 29836
intro 29837
dne 29838
gen 29839
gen 29840
mp 504 29746 29841
intro 29842
mp 464 1313 26254
spec 479 1 1313
mp 452 29845 1313
intro 29846
intro 29847
mp 482 29844 29848
intro 29849
intro 29850
gen 29851
gen 29852
gen 29853
gen 29854
mp 490 29843 29855
intro 29856
spec 422 1 1313
mp 225 29858 1313
imp 28772 89
all 29860
imp 29861 89
imp 28781 89
all 29863
imp 29864 89
subst 587 5 198 1313 28667
= 7 173
imp 29867 89
all 29868
imp 29869 89
+ 29207 5
= 29871 132
imp 29872 89
all 29873
imp 29874 89
imp 29875 89
imp 29870 29876
imp 29877 89
imp 29878 89
all 29879
spec 446 1 1313
spec 445 17 29881
= 7 505
imp 29883 89
all 29884
imp 29885 89
+ 29218 1
= 29887 283
imp 29888 89
imp 29886 29889
imp 29890 89
imp 29891 89
all 29892
imp 29893 89
imp 29894 89
all 29895
imp 29896 89
= 7 507
imp 29898 89
all 29899
imp 29900 89
+ 512 1
= 29902 676
imp 29903 89
imp 29901 29904
imp 29905 89
imp 29906 89
all 29907
imp 29908 89
imp 29909 89
all 29910
imp 29911 89
spec 29910 1 1313
= 174 429
imp 29914 89
all 29915
imp 29916 89
imp 29917 29873
imp 29918 89
spec 29892 5 1313
mp 29917 1313 1313
mp 29872 29921 1313
intro 29922
mp 29919 29920 29923
intro 29924
mp 29894 29913 29925
intro 29926
mp 29912 1313 29927
intro 29928
gen 29929
mp 29874 1313 29930
intro 29931
dne 29932
intro 29933
mp 29875 1313 1313
intro 29935
intro 29936
mp 29877 1313 29937
intro 29938
dne 29939
mp 29875 29934 29940
intro 29941
mp 29870 1313 1313
intro 29943
intro 29944
mp 29877 1313 29945
intro 29946
dne 29947
mp 29870 29942 29948
intro 29949
mp 29878 29950 1313
mp 29897 1313 29951
intro 29952
gen 29953
mp 29880 29882 29954
intro 29955
dne 29956
subst 29865 198 5 29866 29957
mp 29862 1313 29958
intro 29959
gen 29960
mp 201 29859 29961
intro 29962
dne 29963
intro 29964
gen 29965
gen 29966
mp 461 29857 29967
intro 29968
= 435 173
imp 29970 89
all 29971
imp 29972 89
imp 29973 89
imp 433 29974
imp 29975 89
imp 29976 89
all 29977
imp 29978 89
imp 445 29979
all 29980
= 29871 0
imp 29982 89
all 29983
imp 29984 89
imp 29985 89
imp 29870 29986
imp 29987 89
imp 29988 89
all 29989
imp 29990 89
ind 445
+ 58 0
= 29993 0
imp 29994 89
all 29995
imp 29996 89
imp 29997 89
imp 427 29998
imp 29999 89
spec 29989 0 1313
spec 427 1 1313
mp 427 1313 30002
* 198 0
+ 30004 0
= 30005 0
spec 29995 0 1313
* 6 0
+ 30008 0
= 30009 1
mul0 198
law 30011
add0 30004
law 30013
subst 30010 30004 0 30012 30014
mp 30006 30007 30015
intro 30016
mp 29997 30003 30017
intro 30018
mp 30000 30001 30019
intro 30020
mp 29991 29992 30021
+ 515 5
= 30023 429
imp 30024 89
all 30025
imp 30026 89
imp 30027 89
imp 29886 30028
imp 30029 89
imp 30030 89
all 30031
imp 30032 89
mp 439 1313 1313
intro 30034
intro 30035
mp 441 1313 30036
intro 30037
dne 30038
* 507 1
+ 30040 5
= 30041 505
imp 30042 89
all 30043
imp 30044 89
imp 30045 89
imp 29901 30046
imp 30047 89
imp 30048 89
all 30049
imp 30050 89
= 6 429
imp 30052 89
s 173
+ 30054 1
= 30055 505
imp 30056 89
all 30057
imp 30058 89
+ 515 173
= 30060 429
imp 30061 89
all 30062
imp 30063 89
imp 30064 89
imp 30059 30065
imp 30066 89
spec 30049 6 1313
= 174 505
imp 30069 89
all 30070
imp 30071 89
= 173 1
imp 30073 89
s 429
+ 30075 1
= 30076 5
imp 30077 89
all 30078
imp 30079 89
imp 30074 30080
imp 29346 30081
spec 215 6 1313
spec 30082 429 30083
mp 30072 30084 1313
mp 30053 30085 1313
mp 30059 1313 30086
+ 434 6
= 30088 173
spec 30062 1 1313
+ 512 173
= 30091 1
s 435
+ 512 17
s 30094
= 30095 198
refl 30093
law 30097
subst 30096 435 17 1313 30098
addS 434 5
law 30100
subst 30092 30093 173 30099 30101
mp 30089 30090 30102
intro 30103
mp 30064 30087 30104
intro 30105
mp 30067 30068 30106
intro 30107
mp 30051 1313 30108
intro 30109
+ 515 0
= 30111 429
imp 30112 89
all 30113
imp 30114 89
imp 30115 89
imp 29125 30116
imp 30117 89
spec 30049 0 1313
spec 427 117 1313
mp 29125 1313 30120
* 429 198
+ 30122 0
= 30123 173
spec 30113 198 1313
+ 29637 0
= 30126 1
+ 434 429
= 29480 1
+ 64 1
+ 64 173
= 30130 30131
= 1 505
= 1 173
refl 6
law 30135
subst 30134 6 429 1313 30136
refl 429
law 30138
subst 30133 429 6 30137 30139
+ 58 6
refl 30141
law 30142
subst 30132 6 429 30140 30143
subst 30129 30088 173 30102 30144
mulS 429 1
law 30146
add0 30122
law 30148
subst 30127 30122 30128 30147 30149
subst 30127 30128 173 30145 30150
mp 30124 30125 30151
intro 30152
mp 30115 30121 30153
intro 30154
mp 30118 30119 30155
intro 30156
mp 30051 1313 30157
intro 30158
mp 30053 30110 30159
intro 30160
dne 30161
mp 30051 1313 30162
intro 30163
gen 30164
mp 438 30039 30165
intro 30166
dne 30167
intro 30168
mp 433 1313 1313
intro 30170
intro 30171
mp 441 1313 30172
intro 30173
dne 30174
mp 433 30169 30175
mp 30033 1313 30176
intro 30177
gen 30178
mp 444 1313 30179
intro 30180
dne 30181
intro 30182
gen 30183
mp 29981 30022 30184
gen 30185
mp 447 29969 30186
intro 30187
gen 26238
mp 428 30188 30189
intro 30190
spec 203 1 1313
mp 197 30192 29828
intro 30193
gen 30194
mp 423 30191 30195
intro 30196
= 28404 28642
imp 30198 89
all 30199
imp 30200 89
imp 30201 89
all 30202
+ 283 6139
= 27178 30204
imp 30205 89
all 30206
imp 30207 89
imp 30208 89
all 30209
imp 30210 89
+ 963 6470
+ 676 6484
= 30212 30213
imp 30214 89
all 30215
imp 30216 89
imp 30217 89
all 30218
imp 30219 89
* 963 138
+ 743 30221
= 30222 30204
imp 30223 89
all 30224
imp 30225 89
spec 30218 140 1313
* 743 140
+ 676 30228
* 743 25
+ 132 30230
= 30229 30231
spec 30224 25 1313
= 30222 1
+ 676 1115
+ 30235 1145
+ 743 2740
+ 30237 1055
= 30238 1
+ 283 1093
+ 30240 1145
+ 676 1032
+ 30242 1055
= 30243 1
+ 28404 1093
+ 676 1055
+ 30246 1032
= 30247 1
+ 28642 1093
+ 26817 1032
= 30250 1
+ 2689 132
+ 6130 30252
* 963 140
+ 283 30254
= 1 30255
= 30255 1
+ 6130 2689
+ 132 30258
+ 2686 2785
+ 283 30260
= 30261 1
+ 132 2689
+ 6130 30263
+ 283 2785
+ 2686 30265
= 30266 12654
spec 19582 2689 19583
refl 30264
law 30269
subst 30267 30263 30252 30268 30270
+ 283 12654
+ 2686 5940
= 30272 30273
+ 5 6070
= 7746 30275
all 30276
spec 34 132 1313
spec 30277 6130 30278
spec 30274 2689 30279
subst 30262 30264 30253 30271 30280
= 30255 5940
= 30254 1
* 743 42
* 963 376
= 30285 1
+ 752 1093
+ 7590 1032
= 30288 1
+ 6130 1093
+ 2686 1032
= 30291 12654
refl 30290
law 30293
subst 30292 1093 2689 8207 30294
+ 1 1032
= 30288 30296
refl 30287
law 30298
subst 30297 752 6130 13894 30299
subst 30289 30290 30258 30295 30300
* 963 8
+ 7590 6139
= 30302 30303
all 23323
spec 74 743 1313
spec 30305 1 30306
spec 30304 17 30307
subst 30286 30287 30258 30301 30308
= 30254 6139
= 118 26197
spec 15 17 1313
spec 30311 1 30312
refl 30230
law 30314
subst 30310 25 42 30313 30315
subst 30283 30284 30258 30309 30316
refl 30231
law 30318
subst 30282 30230 30258 30317 30319
subst 30257 30259 30253 30281 30320
subst 30256 30231 30253 30321 30319
+ 6130 132
+ 30323 2689
+ 2686 283
+ 30325 2785
= 30326 1
+ 30325 1
= 30328 30273
spec 13319 132 13320
spec 30329 2689 30330
subst 30327 30264 30253 30271 30331
+ 30323 1093
+ 30325 1032
= 30334 30328
refl 30333
law 30336
subst 30335 1093 2689 8207 30337
= 30250 30296
= 26817 1
+ 132 6130
spec 19582 6130 19583
= 26817 5940
refl 28642
law 30344
subst 30343 752 6130 13894 30345
subst 30340 30341 30323 30342 30346
refl 30249
law 30348
subst 30339 28642 30323 30347 30349
subst 30251 30333 30324 30338 30350
subst 30251 30324 30253 30332 30351
subst 30251 30253 30231 30322 30352
= 30247 30296
refl 30245
law 30355
subst 30354 28404 28642 1313 30356
subst 30248 30249 30231 30353 30357
+ 2689 283
+ 12576 30359
= 1 30247
+ 12576 283
+ 30362 2689
+ 12578 676
+ 30364 2785
= 30365 1
+ 283 2689
+ 12576 30367
+ 676 2785
+ 12578 30369
= 30370 12779
spec 19437 2689 19438
refl 30368
law 30373
subst 30371 30367 30359 30372 30374
+ 30364 1
+ 12578 6070
= 30376 30377
spec 14506 283 14507
spec 30378 2689 30379
subst 30366 30368 30360 30375 30380
+ 30362 1093
+ 30364 1032
= 30383 30376
refl 30382
law 30385
subst 30384 1093 2689 8207 30386
= 30246 1
+ 283 12576
spec 19437 12576 19438
= 30246 6070
refl 28404
law 30392
subst 30391 1145 12576 13618 30393
subst 30388 30389 30362 30390 30394
subst 30354 28404 30362 30395 30356
subst 30248 30382 30363 30387 30396
subst 30248 30363 30360 30381 30397
subst 30361 30245 30360 30398 30356
+ 30359 12576
+ 2785 676
+ 30401 12578
= 30402 1
+ 2689 30362
+ 2785 12779
+ 12578 3928
= 30405 30406
spec 3936 12576 3937
spec 30407 283 30408
+ 2689 30389
+ 676 12578
+ 2785 30411
= 30412 3928
refl 30410
law 30414
subst 30413 30389 30362 30390 30415
+ 30401 1
+ 2785 6070
= 30417 30418
spec 4678 283 4679
spec 30419 12576 30420
subst 30403 30410 30404 30416 30421
subst 30403 30404 30360 30409 30422
+ 30359 1145
+ 30401 1055
= 30425 30417
refl 30424
law 30427
subst 30426 1145 12576 13618 30428
+ 1 1055
= 30243 30430
= 30242 1
= 30242 6070
refl 30240
law 30434
subst 30433 1093 2689 8207 30435
subst 30432 30367 30359 30372 30436
refl 30241
law 30438
subst 30431 30240 30359 30437 30439
subst 30244 30424 30400 30429 30440
subst 30244 30400 30360 30423 30441
subst 30244 30360 30245 30399 30442
subst 30244 30245 30231 30358 30443
= 30238 30430
refl 30236
law 30446
subst 30445 30235 30240 1313 30447
subst 30239 30241 30231 30444 30448
+ 2693 676
+ 12576 30450
= 1 30238
+ 30450 12576
+ 2804 743
+ 30454 12578
= 30455 1
+ 12576 676
+ 2693 30457
+ 2804 12779
+ 12578 4531
= 30459 30460
spec 5661 12576 5662
spec 30461 676 30462
+ 676 12576
+ 2693 30464
+ 743 12578
+ 2804 30466
= 30467 4531
spec 19717 12576 19718
refl 30465
law 30470
subst 30468 30464 30457 30469 30471
+ 30454 1
+ 2804 19715
= 30473 30474
spec 10002 676 10003
spec 30475 12576 30476
subst 30456 30465 30458 30472 30477
subst 30456 30458 30451 30463 30478
+ 30450 1145
+ 30454 1055
= 30481 30473
refl 30480
law 30483
subst 30482 1145 12576 13618 30484
= 30237 1
+ 676 2693
spec 19717 2693 19718
= 30237 19715
refl 30235
law 30490
subst 30489 1115 2693 6142 30491
subst 30486 30487 30450 30488 30492
subst 30445 30235 30450 30493 30447
subst 30239 30480 30453 30485 30494
subst 30239 30453 30451 30479 30495
subst 30452 30236 30451 30496 30447
+ 12576 2693
+ 676 30498
+ 12578 2804
+ 743 30500
= 30501 1
+ 12576 30487
+ 743 2804
+ 12578 30504
= 30505 12779
refl 30503
law 30507
subst 30506 30487 30450 30488 30508
+ 743 12779
+ 12578 19715
= 30510 30511
+ 963 8
+ 5 19667
= 30513 30514
all 30515
spec 34 676 1313
spec 30516 12576 30517
spec 30512 2693 30518
subst 30502 30503 30451 30509 30519
= 30222 19715
= 30221 1
* 743 376
* 963 282
= 30524 1
+ 1145 1115
+ 1055 2740
= 30527 1
+ 12576 1115
+ 12578 2740
= 30530 12779
refl 30529
law 30532
subst 30531 1115 2693 6142 30533
+ 1 2740
= 30527 30535
refl 30526
law 30537
subst 30536 1145 12576 13618 30538
subst 30528 30529 30498 30534 30539
* 963 25
+ 1055 6139
= 30541 30542
spec 30305 5 30306
spec 30543 117 30544
subst 30525 30526 30498 30540 30545
= 30221 6139
spec 27438 5 27439
refl 30228
law 30549
subst 30547 140 376 30548 30550
subst 30522 30523 30498 30546 30551
refl 30229
law 30553
subst 30521 30228 30498 30552 30554
subst 30234 30499 30451 30520 30555
subst 30234 30451 30236 30497 30556
subst 30234 30236 30231 30449 30557
mp 30232 30233 30558
intro 30559
mp 30226 30227 30560
intro 30561
mp 30220 1313 30562
intro 30563
gen 30564
mp 30200 1313 30565
intro 30566
dne 30567
mp 30211 1313 30568
intro 30569
gen 30570
mp 30203 1313 30571
intro 30572
dne 30573
mp 28649 1313 30574
intro 30575
gen 30576
mp 300 1313 30577
intro 30578
dne 30579
mp 28641 1313 30580
intro 30581
gen 30582
mp 303 1313 30583
intro 30584
dne 30585
intro 30586
intro 30587
gen 30588
gen 30589
gen 30590
gen 30591
mp 421 30197 30592
intro 30593
= 8 117
imp 30595 89
all 30596
imp 30597 89
imp 30598 548
imp 126 30599
spec 219 5 1313
spec 30600 1 30601
+ 5 132
= 527 30603
imp 30604 89
all 30605
imp 30606 89
imp 30607 126
imp 415 30608
= 174 19306
imp 30610 89
all 30611
imp 30612 89
imp 30613 113
imp 722 30614
all 30615
spec 384 17 1313
spec 30616 5 30617
spec 30609 1 30618
mp 320 30619 1313
= 118 376
imp 30621 89
all 30622
imp 30623 89
= 133 5
imp 30625 89
all 30626
imp 30627 89
imp 30628 29346
imp 26282 30629
= 506 17
imp 30631 89
all 30632
imp 30633 89
imp 113 29129
imp 30634 30635
all 30636
spec 130 6 1313
spec 30637 17 30638
spec 30630 42 30639
mp 389 30640 1313
spec 30622 1 1313
mp 28903 30642 30313
intro 30643
mp 30624 30641 30644
mp 380 30620 30645
mp 113 30602 30646
= 7 286
imp 30648 89
all 30649
imp 30650 89
= 174 30603
imp 30652 89
all 30653
imp 30654 89
imp 30655 113
imp 408 30656
spec 30616 1 30617
spec 30657 5 30658
+ 17 284
+ 132 287
= 30660 30661
imp 30662 89
all 30663
imp 30664 89
imp 30665 89
all 30666
imp 30667 89
imp 415 30668
= 28428 28634
imp 30670 89
all 30671
imp 30672 89
imp 30673 89
all 30674
imp 30675 89
imp 722 30676
all 30677
spec 332 17 1313
spec 30678 5 30679
spec 30669 1 30680
mp 320 30681 1313
mp 329 30659 30682
= 118 286
imp 30684 89
all 30685
imp 30686 89
imp 30628 191
imp 26096 30688
+ 5 17
imp 113 29346
imp 946 30691
all 30692
spec 130 198 1313
spec 30693 17 30694
spec 30689 30690 30695
mp 393 30696 1313
= 18 30690
spec 30685 5 1313
spec 30311 5 30312
mp 30698 30699 30700
intro 30701
mp 30687 30697 30702
mp 30651 30683 30703
mp 209 30647 30704
intro 30705
intro 30706
intro 30707
gen 30708
gen 30709
gen 30710
mp 399 30594 30711
intro 30712
= 174 17
imp 30714 89
all 30715
imp 30716 89
spec 186 5 1313
+ 376 1
= 30719 17
imp 30720 89
all 30721
imp 30722 89
= 527 282
imp 30724 89
all 30725
imp 30726 89
+ 282 1
= 30728 5
imp 30729 89
all 30730
imp 30731 89
imp 30732 29346
imp 30727 30733
spec 30637 42 30638
spec 30734 5 30735
mp 380 30736 1313
imp 191 30732
imp 408 30738
+ 28066 1
= 30740 5
imp 30741 89
all 30742
imp 30743 89
imp 191 30744
imp 722 30745
all 30746
spec 367 17 1313
spec 30747 1 30748
spec 30739 5 30749
mp 329 30750 30682
imp 126 89
imp 30752 393
spec 374 5 1313
spec 30753 1 30754
mp 205 30755 1313
mp 372 30751 30756
mp 30723 30737 30757
mp 30717 30718 30758
intro 30759
dne 30760
intro 30761
intro 30762
gen 30763
gen 30764
gen 30765
mp 385 30713 30766
intro 30767
imp 26527 89
spec 215 1 1313
spec 214 5 30770
imp 30752 30598
spec 211 5 1313
spec 30772 1 30773
mp 205 30774 1313
mp 209 30771 30775
imp 548 126
spec 115 5 1313
spec 30777 1 30778
subst 26527 1 5 1313 26536
mp 109 30779 30780
mp 113 1313 30781
intro 30782
mp 30769 30776 30783
intro 30784
gen 30785
gen 30786
mp 375 30768 30787
intro 30788
= 25 173
imp 30790 89
all 30791
imp 30792 89
= 118 429
imp 30794 89
all 30795
imp 30796 89
imp 29346 126
imp 30797 30798
= 133 17
imp 30800 89
all 30801
imp 30802 89
imp 113 30628
imp 30803 30804
all 30805
spec 130 5 1313
spec 30806 6 30807
spec 30799 1 30808
spec 107 5 1313
mp 30793 30809 30810
mp 191 30811 1313
= 28144 17
imp 30813 89
all 30814
imp 30815 89
= 164 17
imp 30817 89
all 30818
imp 30819 89
= 28144 140
imp 30821 89
all 30822
imp 30823 89
+ 132 283
+ 30825 1
= 30826 138
imp 30827 89
all 30828
imp 30829 89
= 139 5
imp 30831 89
all 30832
imp 30833 89
= 30826 5
imp 30835 89
all 30836
imp 30837 89
imp 30834 30838
imp 30830 30839
+ 283 676
+ 30841 1
= 30842 17
imp 30843 89
all 30844
imp 30845 89
= 30842 5
imp 30847 89
all 30848
imp 30849 89
imp 113 30850
imp 30846 30851
all 30852
spec 130 286 1313
spec 30853 25 30854
spec 30840 5 30855
= 118 117
imp 30857 89
all 30858
imp 30859 89
= 133 132
imp 30861 89
all 30862
imp 30863 89
= 5940 5
imp 30865 89
all 30866
imp 30867 89
= 30826 28147
imp 30869 89
all 30870
imp 30871 89
imp 30868 30872
imp 30864 30873
= 5940 283
imp 30875 89
all 30876
imp 30877 89
+ 28016 1
= 30879 966
imp 30880 89
all 30881
imp 30882 89
imp 113 30883
imp 30878 30884
all 30885
= 6070 117
imp 30887 89
all 30888
imp 30889 89
+ 956 1
= 30891 140
imp 30892 89
all 30893
imp 30894 89
imp 113 30895
imp 30890 30896
all 30897
all 30898
spec 149 17 1313
spec 30899 17 30900
spec 30886 117 30901
spec 30874 1 30902
spec 97 17 1313
mp 30860 30903 30904
= 312 5
imp 30906 89
all 30907
imp 30908 89
= 287 5
imp 30910 89
all 30911
imp 30912 89
imp 197 30868
imp 30913 30914
spec 239 117 1313
spec 30915 1 30916
+ 138 287
= 296 30918
imp 30919 89
all 30920
imp 30921 89
imp 30922 89
all 30923
imp 30924 89
imp 30925 30909
imp 30909 30925
imp 30927 89
imp 30926 30928
+ 28016 679
= 678 30930
imp 30931 89
all 30932
imp 30933 89
imp 30934 89
all 30935
imp 30936 89
imp 30937 30913
imp 30913 30937
imp 30939 89
imp 30938 30940
imp 30941 89
+ 342 752
= 28436 30943
imp 30944 89
all 30945
imp 30946 89
imp 30947 89
all 30948
imp 30949 89
= 679 5
imp 30951 89
all 30952
imp 30953 89
imp 30950 30954
imp 30954 30950
imp 30956 89
imp 30955 30957
imp 30958 89
all 30959
spec 357 117 1313
spec 30960 17 30961
spec 30942 1 30962
mp 30926 1313 1313
intro 30964
intro 30965
mp 30929 30963 30966
intro 30967
dne 30968
= 1 140
refl 25
law 30971
subst 30970 25 5 1313 30972
subst 28304 5 25 30973 1313
mp 30925 30969 30974
mp 30909 30917 30975
mp 197 30976 1313
mp 30628 30905 30977
mp 30824 30856 30978
= 140 1
imp 30980 30834
spec 115 25 1313
spec 30981 5 30982
mp 110 30983 1313
mp 30820 30979 30984
intro 30985
imp 29129 29035
spec 194 17 1313
spec 30987 5 30988
mp 946 30989 1313
= 28698 1
= 28698 118
refl 28687
law 30993
subst 30992 0 1 29826 30994
subst 30991 25 5 1313 30995
= 1 28698
subst 30997 28687 17 28689 30994
subst 29013 28687 5 30996 30998
mp 37 30990 30999
intro 31000
mp 197 30986 31001
mp 30816 1313 31002
intro 31003
gen 31004
mp 112 30812 31005
intro 31006
dne 31007
intro 31008
intro 31009
gen 31010
gen 31011
gen 31012
mp 368 30789 31013
intro 31014
+ 0 312
= 321 31016
imp 31017 89
all 31018
imp 31019 89
imp 31020 89
all 31021
imp 31022 89
+ 0 287
= 30660 31024
imp 31025 89
all 31026
imp 31027 89
imp 31028 89
all 31029
imp 31030 89
imp 31031 30909
spec 280 17 1313
spec 31032 1 31033
+ 342 310
+ 28698 312
= 31035 31036
imp 31037 89
all 31038
imp 31039 89
imp 31040 89
all 31041
imp 31042 89
+ 286 284
+ 28687 287
= 31044 31045
imp 31046 89
all 31047
imp 31048 89
imp 31049 89
all 31050
imp 31051 89
= 400 31024
imp 31053 89
all 31054
imp 31055 89
imp 31056 89
all 31057
imp 31058 89
imp 31052 31059
+ 282 677
+ 286 679
= 31061 31062
imp 31063 89
all 31064
imp 31065 89
imp 31066 89
all 31067
imp 31068 89
= 27316 28634
imp 31070 89
all 31071
imp 31072 89
imp 31073 89
all 31074
imp 31075 89
imp 31069 31076
all 31077
imp 28064 27223
all 31079
all 31080
spec 308 17 1313
spec 31081 1 31082
spec 31078 0 31083
spec 31060 5 31084
+ 810 284
= 31086 401
imp 31087 89
all 31088
imp 31089 89
imp 31090 89
all 31091
imp 31092 89
+ 5 0
= 1 28687
add0 5
law 31096
refl 31094
law 31098
subst 31095 31094 5 31097 31099
refl 8
law 31101
spec 30669 8 30680
mp 350 31103 1313
subst 30668 8 8 31102 31104
subst 31093 5 31094 31100 31105
mp 31043 31085 31106
mp 31023 31034 31107
intro 31108
mp 351 1313 31109
= 31035 322
imp 31111 89
all 31112
imp 31113 89
imp 31114 89
all 31115
imp 31116 89
+ 810 287
= 30660 31118
imp 31119 89
all 31120
imp 31121 89
imp 31122 89
all 31123
imp 31124 89
imp 31093 31125
spec 30678 8 30679
spec 31126 5 31127
+ 132 0
+ 31129 287
= 30660 31130
imp 31131 89
all 31132
imp 31133 89
imp 31134 89
all 31135
imp 31136 89
imp 31059 31052
imp 31076 31069
all 31139
all 28065
all 31141
spec 337 17 1313
spec 31142 1 31143
spec 31140 0 31144
spec 31138 5 31145
imp 30909 31031
spec 340 17 1313
spec 31147 1 31148
mp 259 31149 1313
mp 31023 31146 31150
subst 31137 8 8 31102 31151
subst 31093 31094 5 31097 31152
mp 31117 31128 31153
intro 31154
mp 352 31110 31155
intro 31156
gen 31157
gen 31158
gen 31159
mp 358 31015 31160
intro 31161
= 311 31016
imp 31163 89
all 31164
imp 31165 89
imp 31166 89
all 31167
imp 31168 89
+ 17 28806
= 31170 271
imp 31171 89
all 31172
imp 31173 89
spec 31167 0 1313
+ 0 70
= 28749 31176
spec 31172 1 1313
= 31170 1
= 153 1
+ 0 153
= 1 31181
= 31181 1
+ 0 6046
spec 3 6046 1313
= 31181 2
refl 31176
law 31187
subst 31186 70 6046 27374 31188
subst 31183 31184 6046 31185 31189
subst 31182 31176 6046 31190 31188
subst 31180 6046 31176 31191 27374
= 1 153
refl 70
law 31194
subst 31193 70 5 1313 31195
subst 548 70 31176 31192 31196
= 31170 25
refl 28749
law 31199
subst 31198 26167 0 28812 31200
subst 31179 31094 5 31097 31201
subst 31179 5 31176 31197 31202
mp 31177 31178 31203
intro 31204
mp 31174 31175 31205
intro 31206
mp 31169 1313 31207
intro 31208
gen 31209
mp 235 1313 31210
intro 31211
dne 31212
intro 31213
gen 31214
gen 31215
mp 341 31162 31216
intro 31217
+ 28217 677
+ 28123 679
= 31219 31220
imp 31221 89
all 31222
imp 31223 89
imp 31224 89
all 31225
imp 31226 89
+ 132 676
+ 31228 1145
+ 30825 752
= 31229 31230
imp 31231 89
all 31232
imp 31233 89
imp 31234 89
all 31235
imp 31236 89
= 28240 31220
imp 31238 89
all 31239
imp 31240 89
spec 31235 5 1313
spec 31239 1 1313
= 28240 1
+ 17 296
+ 117 27312
= 31246 1
+ 17 297
+ 117 27316
= 31249 1
= 1 28156
= 28156 1
subst 31252 28122 28119 28155 28160
subst 31251 288 28119 31253 28159
= 31249 118
refl 31248
law 31256
subst 31255 297 27384 27445 31257
subst 31250 28126 28119 28136 31258
subst 31250 28119 288 31254 31259
= 31246 118
refl 31245
law 31262
subst 31261 296 297 1313 31263
subst 31247 31248 288 31260 31264
= 1 31246
subst 31261 296 27459 27512 31263
subst 31247 28220 28195 28225 31267
subst 31266 31245 28195 31268 31263
subst 31244 28216 28195 28239 28244
subst 31244 28195 31245 31269 31270
subst 31244 31245 288 31265 31271
mp 289 31243 31272
intro 31273
mp 31241 31242 31274
intro 31275
mp 31237 1313 31276
intro 31277
gen 31278
mp 300 1313 31279
intro 31280
dne 31281
mp 31227 1313 31282
intro 31283
gen 31284
mp 303 1313 31285
intro 31286
dne 31287
intro 31288
gen 31289
gen 31290
gen 31291
gen 31292
mp 338 31218 31293
intro 31294
= 400 30661
imp 31296 89
all 31297
imp 31298 89
imp 31299 89
all 31300
imp 31301 89
= 27316 28305
imp 31303 89
all 31304
imp 31305 89
imp 31306 89
all 31307
imp 31308 89
spec 31307 1 1313
= 313 311
spec 31297 5 1313
+ 132 1133
= 1 31313
refl 311
law 31315
subst 31314 311 313 1313 31316
mp 31311 31312 31317
intro 31318
mp 31299 31310 31319
intro 31320
mp 31309 1313 31321
intro 31322
gen 31323
mp 316 1313 31324
intro 31325
dne 31326
mp 31302 1313 31327
intro 31328
gen 31329
mp 319 1313 31330
intro 31331
dne 31332
intro 31333
gen 31334
gen 31335
gen 31336
mp 333 31295 31337
intro 31338
= 27312 680
imp 31340 89
all 31341
imp 31342 89
spec 27165 5 1313
spec 31341 1 1313
= 31245 31248
+ 1 27312
+ 1 27316
= 31347 31348
= 27312 27316
imp 31349 31350
+ 1 30235
= 31352 13
= 30235 5
imp 31353 31354
all 31355
spec 46 296 1313
spec 31356 297 31357
spec 31351 17 31358
= 1 31249
subst 31360 31248 28119 31259 31257
subst 31252 28119 31248 31361 31253
subst 31244 288 31248 31362 1313
= 1 28240
subst 31364 285 28195 31270 28243
subst 31247 28195 285 31365 31268
subst 31247 285 31248 31363 31366
mp 31346 31359 31367
mp 298 31345 31368
intro 31369
mp 31343 31344 31370
intro 31371
mp 27167 1313 31372
intro 31373
gen 31374
mp 291 1313 31375
intro 31376
dne 31377
mp 687 1313 31378
intro 31379
gen 31380
mp 294 1313 31381
intro 31382
dne 31383
intro 31384
gen 31385
gen 31386
gen 31387
gen 31388
mp 309 31339 31389
intro 31390
= 312 117
imp 31392 89
all 31393
imp 31394 89
+ 117 151
= 312 31396
imp 31397 89
all 31398
imp 31399 89
= 312 151
imp 31401 89
all 31402
imp 31403 89
= 287 28147
imp 31405 89
all 31406
imp 31407 89
= 287 132
imp 31409 89
all 31410
imp 31411 89
imp 31408 31412
imp 30913 31413
= 679 18
imp 31415 89
all 31416
imp 31417 89
= 679 17
imp 31419 89
all 31420
imp 31421 89
imp 31418 31422
imp 30954 31423
all 31424
spec 268 117 1313
spec 31425 17 31426
spec 31414 153 31427
= 153 153
spec 31402 5 1313
refl 153
law 31431
mp 31429 31430 31432
intro 31433
mp 31404 31428 31434
= 247 270
spec 31398 1 1313
= 310 1
= 1 31396
refl 270
law 31440
subst 31439 270 271 1313 31441
+ 0 310
= 1 31443
= 31443 1
+ 0 8224
spec 3 8224 1313
= 31443 2
spec 27609 1 27610
refl 271
law 31450
subst 31448 247 8224 31449 31451
subst 31445 31446 8224 31447 31452
subst 31444 271 8224 31453 31451
subst 31438 8224 271 31454 31449
subst 31438 271 270 31442 31455
mp 31436 31437 31456
intro 31457
mp 31400 31435 31458
mp 31395 1313 31459
intro 31460
gen 31461
mp 274 1313 31462
intro 31463
dne 31464
mp 251 1313 31465
intro 31466
gen 31467
mp 277 1313 31468
intro 31469
dne 31470
intro 31471
gen 31472
gen 31473
mp 281 31391 31474
intro 31475
= 247 30690
imp 31477 89
all 31478
imp 31479 89
= 312 17
imp 31481 89
all 31482
imp 31483 89
= 312 18
imp 31485 89
all 31486
imp 31487 89
imp 31488 30909
imp 31484 31489
= 287 17
imp 31491 89
all 31492
imp 31493 89
= 287 18
imp 31495 89
all 31496
imp 31497 89
imp 31498 30913
imp 31494 31499
all 31500
spec 263 17 1313
spec 31501 1 31502
spec 31490 5 31503
mp 259 31504 1313
spec 28903 1 28904
subst 30909 8 13 31506 1313
mp 31480 31505 31507
intro 31508
intro 31509
gen 31510
gen 31511
gen 31512
mp 269 31476 31513
intro 31514
= 312 342
imp 31516 89
all 31517
= 287 117
imp 31519 89
all 31520
imp 31521 89
+ 810 1
= 31523 132
imp 31524 89
all 31525
imp 31526 89
spec 92 132 1313
subst 30954 0 17 26250 31528
intro 31529
= 118 0
imp 31531 89
all 31532
imp 31533 89
spec 245 17 1313
+ 0 132
= 28144 31536
imp 31537 89
all 31538
imp 31539 89
+ 0 5
= 28148 31541
imp 31542 89
all 31543
imp 31544 89
= 133 0
imp 31546 89
all 31547
imp 31548 89
imp 31545 31549
+ 966 1
= 31551 18
imp 31552 89
all 31553
imp 31554 89
= 5940 17
imp 31556 89
all 31557
imp 31558 89
imp 31555 31559
all 31560
spec 171 17 1313
spec 31561 0 31562
spec 31550 117 31563
= 31523 31536
imp 31565 89
all 31566
imp 31567 89
= 28144 810
imp 31569 89
all 31570
imp 31571 89
= 30826 783
imp 31573 89
all 31574
imp 31575 89
+ 783 1
= 31577 5
imp 31578 89
all 31579
imp 31580 89
imp 31581 30838
imp 31576 31582
+ 0 117
spec 30853 342 30854
spec 31583 31584 31585
= 286 342
= 28123 1
imp 31588 30838
spec 115 286 1313
spec 31589 342 31590
= 1 810
refl 342
law 31593
subst 31592 342 286 28162 31594
mp 31587 31591 31595
mp 31572 31586 31596
= 133 31536
imp 31598 89
all 31599
imp 31600 89
= 31577 283
imp 31602 89
all 31603
imp 31604 89
imp 30868 31581
imp 31605 31606
+ 791 1
= 31608 17
imp 31609 89
all 31610
imp 31611 89
= 31608 5
imp 31613 89
all 31614
imp 31615 89
imp 113 31616
imp 31612 31617
all 31618
spec 130 342 1313
spec 31619 117 31620
spec 31607 31584 31621
mp 31527 31622 1313
= 117 31584
imp 26318 30868
spec 115 117 1313
spec 31625 31584 31626
= 1 31536
spec 3 117 1313
refl 31584
law 31630
subst 31628 31584 117 31629 31631
mp 31624 31627 31632
mp 31601 31623 31633
mp 31568 31597 31634
mp 31540 31564 31635
mp 31534 31535 31636
mp 462 31530 31637
intro 31638
= 26313 132
imp 31640 89
all 31641
imp 31642 89
= 31523 284
imp 31644 89
all 31645
imp 31646 89
= 31577 1116
imp 31648 89
all 31649
imp 31650 89
+ 1116 1
= 31652 5
imp 31653 89
all 31654
imp 31655 89
imp 31656 31581
imp 31651 31657
spec 31619 312 31620
spec 31658 117 31659
= 342 312
= 810 1
imp 31662 31581
spec 115 342 1313
spec 31663 312 31664
= 1 284
refl 312
law 31667
subst 31666 312 342 1313 31668
mp 31661 31665 31669
mp 31647 31660 31670
= 28833 132
imp 31672 89
all 31673
imp 31674 89
= 26313 1133
imp 31676 89
all 31677
imp 31678 89
= 31652 1094
imp 31680 89
all 31681
imp 31682 89
+ 1094 1
= 31684 5
imp 31685 89
all 31686
imp 31687 89
imp 31688 31656
imp 31683 31689
+ 1115 1
= 31691 17
imp 31692 89
all 31693
imp 31694 89
= 31691 5
imp 31696 89
all 31697
imp 31698 89
imp 113 31699
imp 31695 31700
all 31701
spec 130 312 1313
spec 31702 310 31703
spec 31690 117 31704
= 6070 676
imp 31706 89
all 31707
imp 31708 89
= 31652 677
imp 31710 89
all 31711
imp 31712 89
imp 113 31713
imp 31709 31714
= 19715 743
imp 31716 89
all 31717
imp 31718 89
+ 1093 1
= 31720 1145
imp 31721 89
all 31722
imp 31723 89
imp 113 31724
imp 31719 31725
all 31726
= 19667 117
imp 31728 89
all 31729
imp 31730 89
+ 1055 1
= 31732 153
imp 31733 89
all 31734
imp 31735 89
imp 113 31736
imp 31731 31737
all 31738
all 31739
spec 162 132 1313
spec 31740 132 31741
spec 31727 1 31742
spec 31715 5 31743
spec 97 132 1313
mp 30878 31744 31745
mp 209 31746 30775
mp 31679 31705 31747
= 310 117
= 1133 1
imp 31750 31688
spec 115 310 1313
spec 31751 117 31752
mp 31749 31753 1313
mp 31675 31748 31754
mp 31643 31671 31755
mp 31527 31639 31756
mp 31522 1313 31757
intro 31758
= 679 132
imp 31760 89
all 31761
imp 31762 89
spec 31761 1 1313
= 30661 810
= 11043 19456
= 677 132
imp 31766 31767
= 14759 13
= 1093 5
imp 31769 31770
all 31771
spec 46 287 1313
spec 31772 117 31773
spec 31768 132 31774
= 678 1
+ 1133 287
+ 1094 677
= 31778 1
* 283 25
* 676 140
= 31781 1
= 31781 679
refl 31780
law 31784
subst 31783 25 5 1313 31785
subst 31782 284 810 1313 31786
= 1 31781
* 676 118
+ 1094 679
= 31789 31790
* 743 8
+ 1145 752
= 31792 31793
all 31794
spec 74 283 1313
spec 31795 17 31796
spec 31791 1 31797
subst 31788 31780 31777 31798 31785
subst 31779 31780 810 31787 31799
= 678 11043
= 1 1094
refl 1133
law 31803
subst 31802 1133 132 1313 31804
refl 30661
law 31806
subst 31801 132 1133 31805 31807
subst 31776 31777 810 31800 31808
mp 31765 31775 31809
mp 31519 31764 31810
intro 31811
mp 31763 1313 31812
intro 31813
gen 31814
mp 112 1313 31815
intro 31816
dne 31817
mp 31522 1313 31818
intro 31819
mp 205 31759 31820
intro 31821
dne 31822
mp 31522 1313 31823
intro 31824
gen 31825
mp 31518 1313 31826
intro 31827
dne 31828
mp 31484 1313 31829
intro 31830
gen 31831
mp 250 1313 31832
intro 31833
dne 31834
intro 31835
intro 31836
gen 31837
gen 31838
gen 31839
mp 264 31515 31840
intro 31841
spec 219 1 1313
spec 218 0 31843
mp 244 31844 1313
mp 102 31845 26237
intro 31846
gen 31847
mp 246 31842 31848
intro 31849
= 26174 17
imp 31851 89
all 31852
imp 31853 89
= 118 153
imp 31855 89
all 31856
imp 31857 89
= 133 151
imp 31859 89
all 31860
imp 31861 89
= 152 5
imp 31863 89
all 31864
imp 31865 89
imp 31866 30628
imp 31862 31867
imp 113 30868
imp 31559 31869
all 31870
spec 130 17 1313
spec 31871 70 31872
spec 31868 5 31873
= 133 310
imp 31875 89
all 31876
imp 31877 89
imp 225 31878
spec 231 17 1313
spec 31879 1 31880
mp 225 31881 29765
mp 31858 31874 31882
imp 31180 31866
spec 115 70 1313
spec 31884 5 31885
mp 233 31886 1313
mp 31854 31883 31887
intro 31888
= 153 247
subst 31890 1 0 1313 31195
subst 31180 26167 0 28812 31891
subst 548 70 0 31892 31196
mp 463 1313 31893
intro 31894
mp 197 31889 31895
mp 122 1313 31896
intro 31897
gen 31898
mp 235 1313 31899
intro 31900
dne 31901
intro 31902
intro 31903
gen 31904
gen 31905
mp 240 31850 31906
intro 31907
* 17 51
+ 31909 1
= 31910 69
imp 31911 89
all 31912
imp 31913 89
= 25 31909
imp 31915 89
all 31916
imp 31917 89
* 117 51
= 118 31919
imp 31920 89
all 31921
imp 31922 89
+ 31919 1
= 31924 5
imp 31925 89
all 31926
imp 31927 89
imp 31928 126
imp 31923 31929
* 5 51
spec 30806 31931 30807
spec 31930 59 31932
= 5 31931
spec 30777 31931 30778
= 1 31909
spec 53 5 1313
refl 31931
law 31938
subst 31936 31931 5 31937 31939
mp 31934 31935 31940
mp 31918 31933 31941
= 25 17
imp 31943 89
all 31944
imp 31945 89
= 31924 153
imp 31947 89
all 31948
imp 31949 89
imp 225 31950
imp 30860 31951
= 152 310
imp 31953 89
all 31954
imp 31955 89
imp 113 31956
imp 30864 31957
all 31958
= 28833 153
imp 31960 89
all 31961
imp 31962 89
imp 113 31963
imp 29171 31964
all 31965
all 31966
spec 162 5 1313
spec 31967 5 31968
spec 31959 51 31969
spec 31952 1 31970
spec 97 5 1313
mp 31946 31971 31972
mp 225 31973 1313
mp 31914 31942 31974
intro 31975
gen 31976
gen 31977
mp 232 31908 31978
intro 31979
spec 30637 1 30638
spec 30692 5 31981
imp 549 29346
imp 126 31983
spec 215 5 1313
spec 31984 1 31985
mp 113 31986 1313
mp 192 31987 1313
mp 191 31982 31988
mp 209 31989 1313
mp 30717 30718 31990
intro 31991
dne 31992
intro 31993
intro 31994
gen 31995
gen 31996
mp 220 31980 31997
intro 31998
mp 197 30192 1313
= 506 117
imp 32001 89
all 32002
imp 32003 89
spec 32002 1 1313
+ 505 5
= 32006 1
= 1 138
refl 140
law 32009
subst 32008 140 17 1313 32010
subst 560 17 140 32011 26249
= 32006 133
+ 51 26197
+ 117 198
+ 132 6
= 1 32016
= 32016 1
+ 117 221
+ 132 1378
= 32020 1
+ 51 118
+ 51 28147
= 32023 221
spec 27438 1 27439
refl 32022
law 32026
subst 32024 118 26197 32025 32027
+ 132 221
+ 51 133
= 32029 32030
+ 283 8
+ 5 5940
= 32032 32033
all 32034
spec 34 117 1313
spec 32035 51 32036
spec 32031 1 32037
subst 32021 32022 32014 32028 32038
= 32016 133
= 6 1
+ 1 51
spec 15 1 1313
spec 14 51 32043
+ 5 51
= 1 32045
= 32045 1
s 2503
s 31094
= 32049 198
add0 1
law 32051
refl 32048
law 32053
subst 32050 2503 1 32052 32054
addS 1 0
law 32056
subst 32047 32048 198 32055 32057
refl 32042
law 32059
subst 32046 32042 198 32058 32060
subst 32041 32042 221 32044 32061
refl 32015
law 32063
subst 32040 198 221 32062 32064
subst 32018 32019 32014 32039 32065
subst 32017 32015 32014 32066 32064
+ 51 117
+ 32068 1
+ 51 132
+ 32070 5
= 32071 1
+ 32070 1
= 32073 32030
spec 1382 117 1383
spec 32074 1 32075
subst 32072 32022 32014 32028 32076
= 32006 13
= 505 1
+ 117 51
spec 27438 51 27439
+ 132 51
= 1 32082
= 32082 1
s 28698
s 31129
= 32086 198
refl 32085
law 32088
subst 32087 28698 117 28700 32089
addS 117 0
law 32091
subst 32084 32085 429 32090 32092
refl 32080
law 32094
subst 32083 32080 429 32093 32095
subst 32079 32080 32068 32081 32096
refl 527
law 32098
subst 32078 429 32068 32097 32099
subst 32007 32069 32014 32077 32100
subst 32007 32014 32015 32067 32101
subst 32013 198 5 29866 32102
subst 32007 140 17 32012 32103
mp 943 32005 32104
intro 32105
mp 32004 1313 32106
intro 32107
gen 32108
mp 201 32000 32109
intro 32110
dne 32111
mp 946 1313 32112
intro 32113
= 117 118
subst 32115 0 1 29826 30998
subst 29013 25 5 1313 32116
mp 37 1313 32117
intro 32118
dne 32119
mp 946 1313 32120
intro 32121
mp 197 32114 32122
intro 32123
dne 32124
mp 946 1313 32125
intro 32126
gen 32127
mp 112 1313 32128
intro 32129
dne 32130
intro 32131
intro 32132
gen 32133
gen 32134
mp 216 31999 32135
intro 32136
imp 191 89
= 8 173
imp 32139 89
all 32140
imp 32141 89
imp 32138 32142
all 32143
imp 211 32144
all 32145
imp 102 89
imp 32147 244
all 32148
ind 211
mp 102 1313 26237
intro 32151
dne 32152
intro 32153
gen 32154
mp 32149 32150 32155
= 25 429
imp 32157 89
all 32158
imp 32159 89
= 8 505
imp 32161 89
all 32162
imp 32163 89
spec 180 1 1313
spec 179 17 32165
imp 30628 89
imp 32167 29196
spec 32168 1 1313
imp 30628 29151
spec 180 17 1313
spec 32170 1 32171
mp 126 32172 1313
subst 29129 198 5 29866 32173
mp 946 1313 32174
intro 32175
mp 30752 32169 32176
mp 30598 32166 32177
subst 32164 198 5 29866 32178
mp 32160 1313 32179
intro 32180
gen 32181
mp 201 32000 32182
intro 32183
dne 32184
mp 32142 1313 32185
intro 32186
= 8 429
imp 32188 89
all 32189
imp 32190 89
spec 102 6 1313
subst 32191 0 1 29826 32192
mp 32142 1313 32193
intro 32194
mp 197 32187 32195
intro 32196
dne 32197
intro 32198
gen 32199
intro 32200
gen 32201
mp 32146 32156 32202
mp 212 32137 32203
intro 32204
= 198 0
imp 32206 89
= 6 198
imp 32208 89
all 32209
imp 32210 89
imp 32207 32211
imp 203 32212
all 32213
imp 29807 89
= 0 198
imp 32216 89
all 32217
imp 32218 89
imp 32215 32219
ind 203
mp 29807 1313 26470
intro 32222
dne 32223
intro 32224
mp 32220 32221 32225
= 198 198
spec 32209 1 1313
refl 198
law 32229
mp 32227 32228 32230
intro 32231
intro 32232
intro 32233
gen 32234
mp 32214 32226 32235
mp 204 32205 32236
intro 32237
mp 191 31982 1313
spec 115 1 1313
spec 114 5 32240
mp 26527 32241 28668
mp 209 32239 32242
mp 30717 30718 32243
intro 32244
intro 32245
gen 32246
gen 32247
mp 195 32238 32248
intro 32249
nz 1
law 32251
+ 5 198
= 32253 31094
+ 1 6
= 32255 2503
= 6 0
imp 32256 32257
+ 1 173
= 32259 13
= 173 5
imp 32260 32261
all 32262
spec 46 198 1313
spec 32263 0 32264
spec 32258 5 32265
+ 17 6
= 32267 1
+ 173 5
= 32269 1
subst 32270 5 31094 31100 1313
+ 51 13
= 1 32269
+ 51 17
+ 32274 5
= 32275 1
+ 51 18
= 32277 221
refl 1380
law 32279
subst 32278 8 13 31506 32280
+ 32274 1
+ 51 25
= 32282 32283
spec 1382 5 1383
spec 32284 1 32285
subst 32276 1380 32272 32281 32286
= 32269 13
spec 28903 51 28904
+ 17 51
= 1 32290
= 32290 1
s 28687
= 32293 198
refl 32049
law 32295
subst 32294 31094 5 31097 32296
addS 5 0
law 32298
subst 32292 32049 6 32297 32299
refl 32045
law 32301
subst 32291 32045 6 32300 32302
subst 30073 32045 1378 32289 32303
refl 7
law 32305
subst 32288 6 1378 32304 32306
subst 32270 1379 32272 32287 32307
subst 32273 7 32272 32308 32306
+ 5 221
+ 17 1378
= 32311 1
+ 17 221
= 32313 32283
+ 117 8
+ 5 118
= 32315 32316
all 32317
spec 34 5 1313
spec 32318 51 32319
spec 32314 1 32320
subst 32312 1380 32272 32281 32321
= 32267 25
refl 32253
law 32324
subst 32323 198 221 32062 32325
subst 32268 32310 32272 32322 32326
subst 32268 32272 7 32309 32327
subst 32268 7 31094 32271 32328
mp 32254 32266 32329
mp 32206 32252 32330
mp 89 1313 32331
intro 32332
gen 32333
mp 184 1313 32334
intro 32335
dne 32336
intro 32337
gen 32338
mp 187 32250 32339
intro 32340
spec 29185 1 1313
+ 429 5
= 32343 198
subst 587 5 25 30973 28667
= 32343 1
+ 51 42
s 25
s 140
= 1 32349
= 32349 1
+ 42 51
+ 376 51
= 32353 1
+ 1 32274
= 32310 1380
spec 34 1 1313
spec 33 51 32357
spec 32356 17 32358
+ 1 32290
+ 5 32080
= 32361 8
spec 30311 51 30312
refl 32360
law 32364
subst 32362 32290 32274 32363 32365
= 30719 32316
spec 23 1 1313
spec 22 17 32368
spec 32367 51 32369
subst 32354 32360 32355 32366 32370
subst 32354 32355 32347 32359 32371
s 42
= 1 32353
+ 42 0
s 32375
+ 376 0
s 32377
= 32378 198
add0 42
law 32380
refl 32376
law 32382
subst 32379 32375 42 32381 32383
addS 42 0
law 32385
subst 32354 32376 32373 32384 32386
refl 32352
law 32388
subst 32374 32352 32373 32387 32389
= 32349 198
refl 32348
law 32392
subst 32391 25 42 30313 32393
subst 32351 32373 32352 32390 32394
subst 32351 32352 32347 32372 32395
subst 32350 32348 32347 32396 32393
+ 32068 5
= 32398 1
+ 51 140
= 32400 221
refl 32283
law 32402
subst 32401 25 42 30313 32403
= 32069 32022
spec 1382 17 1383
spec 32405 1 32406
subst 32399 32283 32347 32404 32407
= 32343 13
= 429 1
= 1 32080
= 32080 1
= 32085 198
refl 32293
law 32414
subst 32413 28687 17 28689 32415
addS 17 0
law 32417
subst 32412 32293 173 32416 32418
refl 32290
law 32420
subst 32411 32290 173 32419 32421
subst 32410 32290 32274 32363 32422
refl 174
law 32424
subst 32409 173 32274 32423 32425
subst 32346 32282 32347 32408 32426
subst 32346 32347 32348 32397 32427
subst 32344 25 5 32345 32428
mp 175 32342 32429
intro 32430
mp 29187 1313 32431
intro 32432
gen 32433
mp 112 1313 32434
intro 32435
dne 32436
intro 32437
gen 32438
gen 32439
mp 181 32341 32440
intro 32441
spec 135 1 1313
+ 118 5
= 32444 18
= 28148 118
= 28147 117
imp 32446 32447
= 30879 8
= 28016 5
imp 32449 32450
all 32451
spec 40 118 1313
spec 32452 17 32453
spec 32448 5 32454
+ 28147 17
= 32456 1
+ 1 376
+ 138 5
= 1 32459
= 32459 1
+ 282 5
= 32462 1
+ 5 26197
spec 32318 1 32319
spec 32 117 32465
+ 17 28147
= 32467 25
refl 32316
law 32469
subst 32468 118 26197 32025 32470
+ 17 133
= 30728 32472
= 164 32315
all 32474
spec 23 5 1313
spec 32475 117 32476
spec 32473 1 32477
subst 32463 32316 32464 32471 32478
subst 32463 32464 32458 32466 32479
= 32459 13
refl 164
law 32482
subst 32481 140 376 30548 32483
subst 32461 30719 32458 32480 32484
subst 32460 164 32458 32485 32483
+ 26197 5
+ 30603 17
= 32488 1
+ 1 140
+ 5 138
= 32491 8
refl 32490
law 32493
subst 32492 140 376 30548 32494
+ 30603 1
= 32496 28131
spec 22 117 32368
spec 32497 5 32498
subst 32489 32490 32458 32495 32499
= 32456 42
refl 32444
law 32502
subst 32501 118 26197 32025 32503
subst 32457 32487 32458 32500 32504
subst 32457 32458 164 32486 32505
subst 32457 164 18 1313 32506
mp 32445 32455 32507
mp 119 32443 32508
intro 32509
mp 137 1313 32510
intro 32511
gen 32512
mp 167 1313 32513
intro 32514
dne 32515
intro 32516
gen 32517
gen 32518
gen 32519
mp 172 32442 32520
intro 32521
+ 863 1
= 32523 151
imp 32524 89
all 32525
imp 32526 89
+ 12607 1
= 32528 863
imp 32529 89
all 32530
imp 32531 89
+ 27334 312
+ 863 32533
= 32534 151
spec 32530 32533 1313
+ 847 64
+ 12607 32537
= 32538 8224
= 1 956
refl 966
law 32541
subst 32540 966 132 1313 32542
subst 26139 132 966 32543 29314
* 956 5
+ 847 32545
+ 12607 32546
* 956 1
= 32547 32548
= 1 28147
refl 118
law 32551
subst 32550 118 17 1313 32552
subst 560 17 118 32553 26249
= 32547 1
+ 27334 12580
+ 2681 32556
+ 64 32557
* 966 118
* 956 28147
= 1 32560
= 32560 1
* 19306 26197
* 19308 30603
= 32564 1
+ 64 27334
+ 2681 12580
+ 32566 32567
+ 27471 847
+ 2781 12639
+ 32569 32570
= 32571 1
+ 27334 32567
+ 64 32573
+ 847 32570
+ 27471 32575
+ 27471 1
= 32576 32577
+ 847 2872
+ 847 1
+ 2781 32580
= 32579 32581
+ 12580 8
+ 5 12851
= 32583 32584
all 32585
spec 34 27334 1313
spec 32586 2681 32587
spec 32582 12580 32588
refl 32574
law 32590
subst 32578 32573 32557 32589 32591
+ 32569 1
+ 27471 32580
= 32593 32594
+ 849 5
+ 32596 1
+ 849 8
= 32597 32598
all 32599
spec 23 64 1313
spec 32600 27334 32601
spec 32595 32567 32602
subst 32572 32574 32558 32592 32603
* 5 26197
* 283 26197
+ 32605 32606
* 17 30603
* 676 30603
+ 32608 32609
= 32610 1
+ 32566 32606
+ 32569 32609
= 32613 32593
= 32609 1
+ 287 863
+ 677 12607
= 32617 1
+ 2681 863
+ 2781 12607
= 32620 2872
refl 32619
law 32622
subst 32621 863 12580 13592 32623
+ 1 12607
= 32617 32625
refl 32616
law 32627
subst 32626 287 2681 7927 32628
subst 32618 32619 32567 32624 32629
* 676 8
+ 677 679
= 32631 32632
spec 31795 1 31796
spec 32633 117 32634
subst 32615 32616 32567 32630 32635
refl 32612
law 32637
subst 32614 32606 32567 32636 32638
+ 1 32609
= 32610 32640
= 32608 1
+ 59 27334
+ 69 847
+ 1 847
= 32644 32645
= 70 6046
spec 66 5 1313
spec 32647 1 32648
refl 32643
law 32650
subst 32646 59 64 32649 32651
* 117 8
+ 153 247
= 32653 32654
all 32655
spec 74 5 1313
spec 32656 1 32657
spec 72 117 32658
subst 32642 32643 32566 32652 32659
refl 32607
law 32661
subst 32641 32605 32566 32660 32662
subst 32611 32612 32568 32639 32663
* 19308 1
+ 70 679
= 32665 32666
* 140 1
+ 247 59
= 32668 32669
all 32670
spec 80 5 1313
spec 32671 283 32672
spec 32667 26197 32673
subst 32565 32607 32568 32664 32674
subst 32565 32568 32558 32604 32675
* 19306 118
* 19308 28147
= 32678 32665
refl 32677
law 32680
subst 32679 118 26197 32025 32681
* 1 28147
= 32560 32683
refl 32559
law 32685
subst 32684 966 19306 19439 32686
subst 32562 32677 32563 32682 32687
subst 32562 32563 32558 32676 32688
subst 32561 32559 32558 32689 32686
+ 2681 27334
+ 64 32691
+ 12580 32692
+ 2781 847
+ 27471 32694
+ 12639 32695
= 32696 1
+ 12580 32691
+ 64 32698
+ 12639 32694
+ 27471 32700
= 32701 32577
= 32700 1
+ 12580 27334
+ 2681 32704
+ 12639 847
+ 2781 32706
= 32707 2872
spec 13580 27334 13581
refl 32705
law 32710
subst 32708 32704 32556 32709 32711
+ 12639 2872
+ 2781 13153
= 32713 32714
spec 14278 2681 14279
spec 32715 27334 32716
subst 32703 32705 32557 32712 32717
refl 32699
law 32719
subst 32702 32698 32557 32718 32720
+ 12639 32577
+ 27471 13153
= 32722 32723
spec 14278 64 14279
spec 32724 32691 32725
subst 32697 32699 32558 32721 32726
* 966 1
+ 27334 32728
+ 12580 32729
+ 12639 32546
= 32731 13153
= 32546 1
+ 64 2681
+ 27334 32734
+ 27471 2781
+ 847 32736
= 32737 1
+ 27334 2681
+ 64 32739
+ 847 2781
+ 27471 32741
= 32742 32577
= 32580 32645
spec 15 27334 1313
spec 32744 2681 32745
refl 32740
law 32747
subst 32743 32739 32691 32746 32748
+ 847 32577
= 32750 32594
spec 32586 64 32587
spec 32751 2681 32752
subst 32738 32740 32692 32749 32753
= 32546 32580
= 32545 1
* 19306 1
* 19308 5
= 32758 1
+ 59 287
+ 69 677
= 32761 1
+ 64 287
+ 27471 677
= 32764 32577
refl 32763
law 32766
subst 32765 287 2681 7927 32767
= 32761 11043
refl 32760
law 32770
subst 32769 59 64 32649 32771
subst 32762 32763 32734 32768 32772
spec 32667 1 32673
subst 32759 32760 32734 32773 32774
= 32545 64
refl 32728
law 32777
subst 32776 966 19306 19439 32778
subst 32756 32757 32734 32775 32779
refl 32729
law 32781
subst 32755 32728 32734 32780 32782
subst 32733 32735 32692 32754 32783
refl 32730
law 32785
subst 32732 32729 32692 32784 32786
+ 1 32546
= 32547 32788
+ 863 32729
refl 32790
law 32791
subst 32789 863 12580 13592 32792
subst 32555 32730 32693 32787 32793
subst 32555 32693 32558 32727 32794
subst 32555 32558 32559 32690 32795
subst 32549 118 17 32554 32796
subst 32539 966 132 32544 32797
mp 32535 32536 32798
intro 32799
mp 32532 1313 32800
intro 32801
gen 32802
mp 121 1313 32803
intro 32804
dne 32805
mp 32527 1313 32806
intro 32807
gen 32808
mp 136 1313 32809
intro 32810
dne 32811
intro 32812
intro 32813
gen 32814
gen 32815
gen 32816
gen 32817
mp 163 32522 32818
intro 32819
+ 723 1
= 32821 138
imp 32822 89
all 32823
imp 32824 89
+ 27966 1
= 32826 723
imp 32827 89
all 32828
imp 32829 89
+ 723 8
= 32831 138
spec 32828 8 1313
+ 27966 18
= 32834 26197
= 32834 30891
= 32834 1
+ 5 28217
+ 1 32838
+ 966 118
+ 956 28147
= 1 32841
= 32841 1
+ 19306 26197
+ 19308 30603
= 32845 1
+ 1 28217
+ 5 32847
spec 32 28217 32465
+ 283 26197
+ 5 32850
+ 676 30603
+ 17 32852
= 32853 25
= 32852 1
+ 1 723
+ 5 27966
= 32857 8
spec 19437 117 19438
refl 32856
law 32860
subst 32858 723 28217 32859 32861
+ 5 19715
= 8027 32863
all 32864
spec 34 283 1313
spec 32865 1 32866
spec 30276 117 32867
subst 32855 32856 32847 32862 32868
refl 32851
law 32870
subst 32854 32850 32847 32869 32871
+ 19308 1
+ 17 6070
= 32873 32874
spec 32475 283 32476
spec 32875 26197 32876
subst 32846 32851 32848 32872 32877
subst 32846 32848 32839 32849 32878
+ 19306 118
+ 19308 28147
= 32881 32873
refl 32880
law 32883
subst 32882 118 26197 32025 32884
+ 1 28147
= 32841 32886
refl 32840
law 32888
subst 32887 966 19306 19439 32889
subst 32843 32880 32844 32885 32890
subst 32843 32844 32839 32879 32891
subst 32842 32840 32839 32892 32889
+ 28217 13
+ 31228 30690
= 32895 1
+ 1 19306
+ 117 32897
+ 5 19308
+ 132 32899
= 32900 1
+ 117 19306
+ 1 32902
+ 132 19308
+ 5 32904
= 32905 8
+ 132 25
= 32907 32472
spec 32035 5 32036
spec 32908 283 32909
refl 32903
law 32911
subst 32906 32902 32838 32910 32912
spec 32035 1 32036
spec 28132 19306 32914
subst 32901 32903 32839 32913 32915
+ 283 13
+ 117 32917
+ 676 30690
+ 132 32919
= 32920 133
= 32919 1
+ 1 966
+ 5 956
= 32924 8
refl 32923
law 32926
subst 32925 966 19306 19439 32927
spec 30276 5 32867
subst 32922 32923 32897 32928 32929
refl 32918
law 32931
subst 32921 32917 32897 32930 32932
+ 31228 1
+ 132 6070
= 32934 32935
= 31551 32032
all 32937
spec 23 117 1313
spec 32938 283 32939
spec 32936 13 32940
subst 32896 32918 32898 32933 32941
subst 32896 32898 32839 32916 32942
+ 28217 8
+ 31228 18
= 32945 32934
refl 32944
law 32947
subst 32946 8 13 31506 32948
+ 1 18
= 32834 32950
refl 32831
law 32952
subst 32951 723 28217 32859 32953
subst 32837 32944 32894 32949 32954
subst 32837 32894 32839 32943 32955
subst 32837 32839 32840 32893 32956
subst 32836 118 17 32554 32957
subst 32835 966 132 32544 32958
mp 32832 32833 32959
intro 32960
mp 32830 1313 32961
intro 32962
gen 32963
mp 121 1313 32964
intro 32965
dne 32966
mp 32825 1313 32967
intro 32968
gen 32969
mp 136 1313 32970
intro 32971
dne 32972
intro 32973
intro 32974
gen 32975
gen 32976
gen 32977
gen 32978
mp 150 32820 32979
intro 32980
= 28130 17
spec 29169 8 1313
+ 283 18
= 32984 1
= 32984 13
= 1 28016
refl 28147
law 32988
subst 32987 28147 117 1313 32989
refl 117
law 32991
subst 26109 117 28147 32990 32992
+ 1 30603
+ 28016 5
= 1 32995
= 32995 1
+ 28066 5
= 32998 1
+ 5 19456
spec 32 132 32465
+ 17 966
= 33002 25
refl 28131
law 33004
subst 33003 133 19456 19584 33005
+ 17 5940
= 30740 33007
spec 32475 132 32476
spec 33008 1 33009
subst 32999 28131 33000 33006 33010
subst 32999 33000 32994 33001 33011
= 32995 13
spec 19582 5 19583
refl 28148
law 33015
subst 33013 28147 30603 33014 33016
subst 32997 32496 32994 33012 33017
subst 32996 28148 32994 33018 33016
+ 132 13
+ 283 30690
= 33021 1
+ 5 28016
= 33023 8
refl 32886
law 33025
subst 33024 28147 30603 33014 33026
spec 30277 1 30278
spec 32034 5 33028
subst 33022 32886 32994 33027 33029
= 32984 5940
refl 28130
law 33032
subst 33031 8 13 31506 33033
subst 32985 33020 32994 33030 33034
subst 32985 32994 28148 33019 33035
subst 32986 28147 117 32993 33036
subst 32985 118 17 32554 33037
mp 32982 32983 33038
intro 33039
mp 29171 1313 33040
intro 33041
gen 33042
mp 121 1313 33043
intro 33044
dne 33045
mp 30803 1313 33046
intro 33047
gen 33048
mp 121 1313 33049
intro 33050
dne 33051
intro 33052
intro 33053
gen 33054
gen 33055
gen 33056
mp 131 32981 33057
intro 33058
= 31094 1
spec 111 0 1313
= 28687 1
subst 33062 5 1 1313 31097
mp 33060 33061 33063
intro 33064
intro 33065
gen 33066
gen 33067
mp 116 33059 33068
intro 33069
= 32042 198
spec 105 51 1313
= 1 6
subst 33073 198 221 32062 32230
subst 32047 221 198 33074 32044
mp 33071 33072 33075
intro 33076
gen 33077
mp 108 33070 33078
intro 33079
spec 100 1 1313
mp 3 33081 28971
intro 33082
gen 33083
mp 103 33080 33084
intro 33085
= 2503 1
spec 95 0 1313
mp 33087 33088 32052
intro 33089
gen 33090
mp 98 33086 33091
intro 33092
= 1358 0
spec 90 0 1313
mul0 1
law 33096
mp 33094 33095 33097
intro 33098
gen 33099
mp 93 33093 33100
intro 33101
* 69 198
* 5 198
* 17 33104
= 33103 33105
imp 84 33106
all 33107
* 59 0
* 5 1358
= 33109 33110
ind 84
* 69 0
= 33113 1
= 26167 70
= 1 26161
refl 1358
law 33117
subst 33116 1358 0 33097 33118
refl 26161
law 33120
subst 33115 0 1358 33119 33121
= 1 26167
subst 33123 26161 0 26200 33121
subst 26217 26161 33110 33122 33124
mul0 59
law 33126
subst 33114 0 33110 33125 33127
mp 33111 33112 33128
* 473 6
= 33130 1
+ 82 69
* 473 5
+ 33133 473
= 33134 1
+ 83 69
* 117 69
+ 33137 473
= 33138 1
+ 59 5
* 17 33140
+ 69 17
* 117 33142
= 33143 247
* 17 6
= 1 33145
mulS 5 1
law 33147
refl 33104
law 33149
subst 33146 33104 33140 33148 33150
refl 33141
law 33152
subst 33144 33140 33104 33151 33153
= 1 33143
* 117 448
+ 33137 247
= 33156 33157
spec 27430 59 27431
spec 33158 5 33159
subst 33155 33141 33136 33160 33153
subst 33139 33141 33105 33154 33161
+ 1 473
= 33134 33163
refl 33132
law 33165
subst 33164 82 83 1313 33166
subst 33135 33136 33105 33162 33167
mulS 69 1
law 33169
subst 33131 33132 33105 33168 33170
intro 33171
gen 33172
mp 33108 33129 33173
gen 33174
gen 33175
mp 87 33102 33176
intro 33177
* 342 5
= 33179 1
* 1 18
* 5 342
= 33182 1
+ 6046 64
+ 27334 27471
= 33185 1
+ 70 64
+ 153 27471
= 33188 26174
spec 66 1 1313
spec 65 5 33190
refl 33187
law 33192
subst 33189 64 59 33191 33193
+ 1 27471
= 33185 33195
spec 65 17 33190
refl 33184
law 33198
subst 33196 6046 70 33197 33199
subst 33186 33187 77 33194 33200
* 5 118
+ 27334 59
= 33202 33203
spec 74 1 1313
spec 73 17 33205
spec 33204 5 33206
subst 33183 33184 77 33201 33207
* 342 1
* 1 342
= 33209 33210
spec 66 18 1313
spec 33211 1 33212
subst 33180 33181 77 33208 33213
gen 33214
gen 33215
gen 33216
mp 81 33178 33217
intro 33218
* 17 32253
* 17 198
+ 69 33221
= 33220 33222
imp 72 33223
all 33224
* 5 2503
+ 59 26161
= 33226 33227
ind 72
* 17 31094
= 33230 1
= 69 1
+ 59 0
+ 69 0
= 33234 448
refl 33233
law 33236
subst 33235 0 26161 33124 33237
= 1 33234
add0 59
law 33240
subst 33239 33233 59 33241 33237
subst 33232 33233 33227 33238 33242
= 33230 70
refl 33226
law 33245
subst 33244 2503 1 32052 33246
subst 33231 59 33227 33243 33247
mp 33228 33229 33248
* 117 32267
= 33250 1
* 17 9
s 18
* 117 33253
= 33254 1
+ 68 17
* 117 18
+ 33257 117
= 33258 1
+ 71 17
+ 473 153
+ 33261 117
= 33262 1
+ 70 17
+ 69 33264
+ 153 117
+ 473 33266
= 33267 474
* 117 6
= 1 33269
mulS 17 1
law 33271
refl 33221
law 33273
subst 33270 33221 33264 33272 33274
refl 33265
law 33276
subst 33268 33264 33221 33275 33277
+ 33261 1
+ 473 26174
= 33279 33280
+ 29017 1
+ 532 8
= 33282 33283
all 33284
spec 23 69 1313
spec 33285 70 33286
spec 33281 17 33287
subst 33263 33265 33222 33278 33288
= 33258 26197
refl 33256
law 33291
subst 33290 68 71 1313 33292
subst 33259 33260 33222 33289 33293
mulS 17 8
law 33295
subst 33255 33256 33222 33294 33296
= 33250 247
addS 5 1
law 33299
refl 33220
law 33301
subst 33298 32253 9 33300 33302
subst 33251 33252 33222 33297 33303
intro 33304
gen 33305
mp 33225 33249 33306
gen 33307
gen 33308
mp 75 33219 33309
intro 33310
* 198 5
= 33104 33312
imp 65 33313
all 33314
= 1358 48
ind 65
= 26161 1
= 1 623
refl 48
law 33320
subst 33319 48 0 28691 33321
subst 33318 0 48 33322 33097
mp 33316 33317 33323
= 33145 1
= 33142 1
+ 64 5
* 6 17
= 1 33328
spec 62 1 1313
spec 61 5 33330
refl 33312
law 33332
subst 33329 33312 33327 33331 33333
= 33142 42
refl 33140
law 33336
subst 33335 59 64 1313 33337
subst 33326 33327 33312 33334 33338
subst 33325 33140 33312 33339 33148
intro 33340
gen 33341
mp 33315 33324 33342
gen 33343
mp 67 33311 33344
intro 33345
* 6 198
+ 33104 198
= 33347 33348
imp 61 33349
all 33350
+ 1358 0
= 30004 33352
ind 61
= 30008 1
+ 26161 0
= 1 33356
add0 1358
law 33358
refl 33352
law 33360
subst 33357 33352 1358 33359 33361
subst 26217 1358 33352 33362 33119
subst 33355 0 33352 33363 30012
mp 33353 33354 33364
* 173 6
= 33366 1
+ 29204 173
= 33368 1
+ 60 6
+ 69 5
+ 33371 173
= 33372 1
+ 60 5
s 33374
+ 33371 17
s 33376
= 33377 1
+ 33140 1
s 33379
+ 33142 5
s 33381
= 33382 1
+ 33140 198
+ 33142 6
= 33385 32255
refl 33384
law 33387
subst 33386 33140 33104 33151 33388
= 1 33385
addS 33140 1
law 33391
subst 33390 33384 33380 33392 33388
subst 33383 33384 33348 33389 33393
= 33377 198
+ 33371 1
+ 448 5
= 33396 33397
+ 28969 1
+ 474 5
= 33399 33400
all 33401
spec 29 59 1313
spec 33402 1 33403
spec 33398 5 33404
refl 33375
law 33406
subst 33395 33374 33379 33405 33407
subst 33378 33380 33348 33394 33408
addS 60 5
law 33410
subst 33373 33375 33348 33409 33411
= 33368 32259
subst 33413 58 60 1313 30143
subst 33369 33370 33348 33412 33414
mulS 6 1
law 33416
subst 33367 30141 33348 33415 33417
intro 33418
gen 33419
mp 33351 33365 33420
gen 33421
mp 63 33346 33422
intro 33423
* 51 198
= 33425 198
imp 56 33426
all 33427
= 1167 0
ind 56
mp 33429 33430 1672
* 51 6
= 33432 1
+ 55 51
+ 1495 51
= 33435 1
+ 55 0
s 33437
+ 1495 0
s 33439
= 33440 1
s 55
s 1495
= 33443 198
refl 33442
law 33445
subst 33444 55 1 1313 33446
= 33440 198
add0 55
law 33449
refl 33438
law 33451
subst 33448 33437 55 33450 33452
subst 33441 33442 198 33447 33453
addS 55 0
law 33455
subst 33436 33438 198 33454 33456
mulS 51 1
law 33458
subst 33433 33434 198 33457 33459
intro 33460
gen 33461
mp 33428 33431 33462
mp 57 33424 33463
intro 33464
= 31931 1
+ 1358 1
+ 26161 5
= 33468 1
= 33468 13
refl 33467
law 33471
subst 33470 1358 0 33097 33472
subst 33469 2 1 28971 33473
mulS 1 0
law 33475
subst 33466 33467 1 33474 33476
gen 33477
mp 54 33465 33478
intro 33479
* 0 198
= 33481 0
imp 49 33482
all 33483
= 1168 0
ind 49
mp 33485 33486 1357
* 0 6
= 33488 1
+ 48 0
+ 623 0
= 33491 1
add0 48
law 33493
subst 33492 48 0 1313 33494
mulS 0 1
law 33496
subst 33489 33490 0 33495 33497
intro 33498
gen 33499
mp 33484 33487 33500
mp 50 33480 33501
intro 33502
= 118 25
imp 33504 26285
= 133 8
imp 33506 26365
all 33507
spec 40 17 1313
spec 33508 5 33509
spec 33505 1 33510
= 376 1
spec 14 5 32043
subst 33512 13 8 33513 1313
subst 30980 42 8 33514 30313
mp 36 33511 33515
intro 33516
gen 33517
gen 33518
gen 33519
mp 47 33503 33520
intro 33521
+ 17 198
= 33523 32253
imp 33524 37
imp 38 33525
all 33526
= 31094 2503
imp 33528 109
ind 38
subst 33062 2503 1 32052 1313
subst 548 31094 1 33531 31100
intro 33532
mp 33529 33530 33533
= 32348 9
inj 25 8
law 33536
+ 117 6
= 33538 1
subst 33539 32253 9 33300 1313
= 1 33538
addS 17 1
law 33542
refl 33523
law 33544
subst 33541 33523 32348 33543 33545
subst 32351 33523 9 33540 33546
mp 33535 33537 33547
mp 36 1313 33548
intro 33549
intro 33550
gen 33551
mp 33527 33534 33552
gen 33553
gen 33554
mp 41 33522 33555
intro 33556
+ 117 18
= 33558 1
+ 342 5
= 33560 1
+ 30690 1
+ 17 118
= 359 33563
spec 32475 17 32476
spec 33564 1 33565
= 33560 13
refl 19
law 33568
subst 33567 18 30690 30700 33569
subst 33561 33562 31 33566 33570
= 1 33560
+ 342 1
+ 117 25
= 33573 33574
spec 28150 5 28151
spec 33575 1 33576
subst 33572 19 20 33577 33569
subst 33559 19 31 33571 33578
gen 33579
gen 33580
gen 33581
mp 35 33557 33582
intro 33583
+ 17 13
+ 140 17
= 1 33586
spec 28150 1 28151
spec 32474 5 33588
refl 26
law 33590
subst 33587 26 33585 33589 33591
= 33558 118
refl 20
law 33594
subst 33593 8 13 31506 33595
subst 33559 33585 26 33592 33596
subst 33561 20 26 33597 33577
gen 33598
gen 33599
gen 33600
mp 30 33584 33601
intro 33602
+ 18 198
+ 17 32253
= 33604 33605
imp 21 33606
all 33607
+ 8 0
+ 5 2503
= 33609 33610
ind 21
+ 18 0
= 33613 1
= 18 25
= 1 31094
refl 2503
law 33617
subst 33616 2503 1 32052 33618
subst 33615 1 2503 33619 31102
add0 8
law 33621
subst 33614 8 33610 33620 33622
mp 33611 33612 33623
+ 342 6
= 33625 1
s 19
s 33560
= 33628 1
s 20
s 33558
= 33631 1
+ 17 9
+ 117 33253
= 33634 118
= 1 32267
subst 33636 32253 9 33300 32325
refl 33633
law 33638
subst 33635 9 32253 33637 33639
= 1 33634
addS 17 8
law 33642
subst 33641 33633 33630 33643 33639
subst 33632 33633 33605 33640 33644
= 33628 198
refl 33627
law 33647
subst 33646 19 20 1313 33648
subst 33629 33630 33605 33645 33649
addS 18 1
law 33651
subst 33626 33627 33605 33650 33652
intro 33653
gen 33654
mp 33608 33624 33655
gen 33656
gen 33657
mp 24 33603 33658
intro 33659
+ 198 5
= 32253 33661
imp 14 33662
all 33663
= 2503 2
ind 14
= 1 31541
refl 2
law 33668
subst 33667 2 1 28971 33669
subst 33060 1 2 33670 32052
mp 33665 33666 33671
= 33253 1
s 13
+ 6 17
= 1 33675
spec 11 1 1313
spec 10 5 33677
refl 33661
law 33679
subst 33676 33661 33674 33678 33680
= 33253 198
refl 9
law 33683
subst 33682 8 13 1313 33684
subst 33673 33674 33661 33681 33685
subst 32268 9 33661 33686 33300
intro 33687
gen 33688
mp 33664 33672 33689
gen 33690
mp 16 33660 33691
intro 33692
+ 6 198
s 32253
= 33694 33695
imp 10 33696
all 33697
+ 198 0
= 33699 32048
ind 10
+ 6 0
= 33702 1
subst 32208 1 2503 33619 32230
add0 198
law 33705
subst 33703 198 32048 33704 33706
mp 33700 33701 33707
+ 173 6
= 33709 1
s 7
s 32269
= 33712 1
s 9
s 33253
= 33715 198
refl 33714
law 33717
subst 33716 9 32253 33637 33718
= 33712 198
refl 33711
law 33721
subst 33720 7 9 1313 33722
subst 33713 33714 33695 33719 33723
addS 6 1
law 33725
subst 33710 33711 33695 33724 33726
intro 33727
gen 33728
mp 33698 33708 33729
gen 33730
mp 12 33693 33731
intro 33732
+ 0 198
= 33734 198
imp 3 33735
all 33736
= 1222 0
ind 3
mp 33738 33739 1352
+ 0 6
= 33741 1
s 2
s 31541
= 33744 198
refl 33743
law 33746
subst 33745 2 1 1313 33747
addS 0 1
law 33749
subst 33742 33743 198 33748 33750
intro 33751
gen 33752
mp 33737 33740 33753
mp 4 33733 33754"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 8
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 7
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 7
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 3
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 1
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 1
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 8 result3
    (link Peanis.Theory.pa target part3.rest 7 result4
    (link Peanis.Theory.pa target part4.rest 7 result5
    (link Peanis.Theory.pa target part5.rest 3 result6
    (link Peanis.Theory.pa target part6.rest 1 result7
    (link Peanis.Theory.pa target part7.rest 1 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 1 result10 bodyOk)))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((n0 = 0) → (n3 = n1)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n0) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = n0) → False)) → False) → (((∀ n7 : Nat, ((((n0 * n7) + n3) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n4 = n2)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n0) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = n0) → False)) → False) → (((∀ n7 : Nat, ((((n0 * n7) + n4) = n2) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n5 = (n1 + n2))) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n0) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((∀ n7 : Nat, ((((n0 * n7) + n5) = (n1 + n2)) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n6 = (n3 + n4))) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n0) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n0) → False)) → False) → (((∀ n7 : Nat, ((((n0 * n7) + n6) = (n3 + n4)) → False)) → False) → False)) → False)) → False)) → False) → (n5 = n6)))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((n0 = 0) → (n3 = n1)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n0) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = n0) → False)) → False) → (((∀ n7 : Nat, ((((n0 * n7) + n3) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n4 = n2)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n0) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = n0) → False)) → False) → (((∀ n7 : Nat, ((((n0 * n7) + n4) = n2) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n5 = (n1 * n2))) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n0) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((∀ n7 : Nat, ((((n0 * n7) + n5) = (n1 * n2)) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n6 = (n3 * n4))) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n0) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n0) → False)) → False) → (((∀ n7 : Nat, ((((n0 * n7) + n6) = (n3 * n4)) → False)) → False) → False)) → False)) → False)) → False) → (n5 = n6)))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n1 = 0) → (n2 = n0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, ((((n1 * n3) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (n2 = n0)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((((((n0 * (n4 + n8)) + (n1 * (n5 + n9))) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * n2) + (0 * n3)) * (n6 + n10)) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * n3) + (0 * n2)) * (n7 + n11)))) + ((((n0 * n5) + (n1 * n4)) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * n2) + (0 * n3)) * n7) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * n3) + (0 * n2)) * n6))) + (((n0 * n9) + (n1 * n8)) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * n2) + (0 * n3)) * n11) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * n3) + (0 * n2)) * n10))))) = ((((n0 * (n5 + n9)) + (n1 * (n4 + n8))) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * n2) + (0 * n3)) * (n7 + n11)) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * n3) + (0 * n2)) * (n6 + n10)))) + ((((n0 * n4) + (n1 * n5)) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * n2) + (0 * n3)) * n6) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * n3) + (0 * n2)) * n7))) + (((n0 * n8) + (n1 * n9)) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * n2) + (0 * n3)) * n10) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * n3) + (0 * n2)) * n11)))))) → ((((((n0 * (n6 + n10)) + (n1 * (n7 + n11))) + ((n2 * (n4 + n8)) + (n3 * (n5 + n9)))) + ((((n0 * n7) + (n1 * n6)) + ((n2 * n5) + (n3 * n4))) + (((n0 * n11) + (n1 * n10)) + ((n2 * n9) + (n3 * n8))))) = ((((n0 * (n7 + n11)) + (n1 * (n6 + n10))) + ((n2 * (n5 + n9)) + (n3 * (n4 + n8)))) + ((((n0 * n6) + (n1 * n7)) + ((n2 * n4) + (n3 * n5))) + (((n0 * n10) + (n1 * n11)) + ((n2 * n8) + (n3 * n9)))))) → False)) → False))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((((((((n0 + n4) * n8) + ((n1 + n5) * n9)) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * (n2 + n6)) + (0 * (n3 + n7))) * n10) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * (n3 + n7)) + (0 * (n2 + n6))) * n11))) + ((((n0 * n9) + (n1 * n8)) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * n2) + (0 * n3)) * n11) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * n3) + (0 * n2)) * n10))) + (((n4 * n9) + (n5 * n8)) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * n6) + (0 * n7)) * n11) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * n7) + (0 * n6)) * n10))))) = (((((n0 + n4) * n9) + ((n1 + n5) * n8)) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * (n2 + n6)) + (0 * (n3 + n7))) * n11) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * (n3 + n7)) + (0 * (n2 + n6))) * n10))) + ((((n0 * n8) + (n1 * n9)) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * n2) + (0 * n3)) * n10) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * n3) + (0 * n2)) * n11))) + (((n4 * n8) + (n5 * n9)) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * n6) + (0 * n7)) * n10) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * n7) + (0 * n6)) * n11)))))) → (((((((n0 + n4) * n10) + ((n1 + n5) * n11)) + (((n2 + n6) * n8) + ((n3 + n7) * n9))) + ((((n0 * n11) + (n1 * n10)) + ((n2 * n9) + (n3 * n8))) + (((n4 * n11) + (n5 * n10)) + ((n6 * n9) + (n7 * n8))))) = (((((n0 + n4) * n11) + ((n1 + n5) * n10)) + (((n2 + n6) * n9) + ((n3 + n7) * n8))) + ((((n0 * n10) + (n1 * n11)) + ((n2 * n8) + (n3 * n9))) + (((n4 * n10) + (n5 * n11)) + ((n6 * n8) + (n7 * n9)))))) → False)) → False))))))))))))) → ((((((((((((((Nat.succ 0) * 0) + (0 * 0)) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * (Nat.succ 0)) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * 0))) * 0) + (((((Nat.succ 0) * 0) + (0 * 0)) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * 0) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * (Nat.succ 0)))) * 0)) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * ((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + ((0 * 0) + (0 * 0)))) + (0 * ((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + ((0 * 0) + (0 * 0))))) * (Nat.succ 0)) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * ((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + ((0 * 0) + (0 * 0)))) + (0 * ((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + ((0 * 0) + (0 * 0))))) * 0))) + 0) = ((((((((Nat.succ 0) * 0) + (0 * 0)) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * (Nat.succ 0)) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * 0))) * 0) + (((((Nat.succ 0) * 0) + (0 * 0)) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * 0) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * (Nat.succ 0)))) * 0)) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * ((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + ((0 * 0) + (0 * 0)))) + (0 * ((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + ((0 * 0) + (0 * 0))))) * 0) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * ((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + ((0 * 0) + (0 * 0)))) + (0 * ((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + ((0 * 0) + (0 * 0))))) * (Nat.succ 0)))) + (Nat.succ (Nat.succ (Nat.succ 0))))) → ((((((((((Nat.succ 0) * 0) + (0 * 0)) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * (Nat.succ 0)) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * 0))) * (Nat.succ 0)) + (((((Nat.succ 0) * 0) + (0 * 0)) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * 0) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * (Nat.succ 0)))) * 0)) + ((((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + ((0 * 0) + (0 * 0))) * 0) + (((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + ((0 * 0) + (0 * 0))) * 0))) + 0) = ((((((((Nat.succ 0) * 0) + (0 * 0)) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * (Nat.succ 0)) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * 0))) * 0) + (((((Nat.succ 0) * 0) + (0 * 0)) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * 0) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * (Nat.succ 0)))) * (Nat.succ 0))) + ((((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + ((0 * 0) + (0 * 0))) * 0) + (((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + ((0 * 0) + (0 * 0))) * 0))) + 0)) → False)) → False) → ((((((((((((Nat.succ 0) * ((Nat.succ 0) + 0)) + (0 * (0 + 0))) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * (0 + (Nat.succ 0))) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * (0 + 0)))) * ((Nat.succ 0) + 0)) + (((((Nat.succ 0) * (0 + 0)) + (0 * ((Nat.succ 0) + 0))) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * (0 + 0)) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * (0 + (Nat.succ 0))))) * (0 + 0))) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * ((((Nat.succ 0) * (0 + (Nat.succ 0))) + (0 * (0 + 0))) + ((0 * ((Nat.succ 0) + 0)) + (0 * (0 + 0))))) + (0 * ((((Nat.succ 0) * (0 + 0)) + (0 * (0 + (Nat.succ 0)))) + ((0 * (0 + 0)) + (0 * ((Nat.succ 0) + 0)))))) * (0 + (Nat.succ 0))) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * ((((Nat.succ 0) * (0 + 0)) + (0 * (0 + (Nat.succ 0)))) + ((0 * (0 + 0)) + (0 * ((Nat.succ 0) + 0))))) + (0 * ((((Nat.succ 0) * (0 + (Nat.succ 0))) + (0 * (0 + 0))) + ((0 * ((Nat.succ 0) + 0)) + (0 * (0 + 0)))))) * (0 + 0)))) + ((((Nat.succ (Nat.succ 0)) * 0) + (0 * (Nat.succ (Nat.succ 0)))) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * 0) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * (Nat.succ 0))))) = ((((((((Nat.succ 0) * ((Nat.succ 0) + 0)) + (0 * (0 + 0))) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * (0 + (Nat.succ 0))) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * (0 + 0)))) * (0 + 0)) + (((((Nat.succ 0) * (0 + 0)) + (0 * ((Nat.succ 0) + 0))) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * (0 + 0)) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * (0 + (Nat.succ 0))))) * ((Nat.succ 0) + 0))) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * ((((Nat.succ 0) * (0 + (Nat.succ 0))) + (0 * (0 + 0))) + ((0 * ((Nat.succ 0) + 0)) + (0 * (0 + 0))))) + (0 * ((((Nat.succ 0) * (0 + 0)) + (0 * (0 + (Nat.succ 0)))) + ((0 * (0 + 0)) + (0 * ((Nat.succ 0) + 0)))))) * (0 + 0)) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * ((((Nat.succ 0) * (0 + 0)) + (0 * (0 + (Nat.succ 0)))) + ((0 * (0 + 0)) + (0 * ((Nat.succ 0) + 0))))) + (0 * ((((Nat.succ 0) * (0 + (Nat.succ 0))) + (0 * (0 + 0))) + ((0 * ((Nat.succ 0) + 0)) + (0 * (0 + 0)))))) * (0 + (Nat.succ 0))))) + ((((Nat.succ (Nat.succ 0)) * (Nat.succ (Nat.succ 0))) + (0 * 0)) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * (Nat.succ 0)) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * 0))))) → ((((((((((Nat.succ 0) * ((Nat.succ 0) + 0)) + (0 * (0 + 0))) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * (0 + (Nat.succ 0))) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * (0 + 0)))) * (0 + (Nat.succ 0))) + (((((Nat.succ 0) * (0 + 0)) + (0 * ((Nat.succ 0) + 0))) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * (0 + 0)) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * (0 + (Nat.succ 0))))) * (0 + 0))) + ((((((Nat.succ 0) * (0 + (Nat.succ 0))) + (0 * (0 + 0))) + ((0 * ((Nat.succ 0) + 0)) + (0 * (0 + 0)))) * ((Nat.succ 0) + 0)) + (((((Nat.succ 0) * (0 + 0)) + (0 * (0 + (Nat.succ 0)))) + ((0 * (0 + 0)) + (0 * ((Nat.succ 0) + 0)))) * (0 + 0)))) + ((((Nat.succ (Nat.succ 0)) * 0) + (0 * (Nat.succ 0))) + ((0 * 0) + (0 * (Nat.succ (Nat.succ 0)))))) = ((((((((Nat.succ 0) * ((Nat.succ 0) + 0)) + (0 * (0 + 0))) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * (0 + (Nat.succ 0))) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * (0 + 0)))) * (0 + 0)) + (((((Nat.succ 0) * (0 + 0)) + (0 * ((Nat.succ 0) + 0))) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * (0 + 0)) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * (0 + (Nat.succ 0))))) * (0 + (Nat.succ 0)))) + ((((((Nat.succ 0) * (0 + (Nat.succ 0))) + (0 * (0 + 0))) + ((0 * ((Nat.succ 0) + 0)) + (0 * (0 + 0)))) * (0 + 0)) + (((((Nat.succ 0) * (0 + 0)) + (0 * (0 + (Nat.succ 0)))) + ((0 * (0 + 0)) + (0 * ((Nat.succ 0) + 0)))) * ((Nat.succ 0) + 0)))) + ((((Nat.succ (Nat.succ 0)) * (Nat.succ 0)) + (0 * 0)) + ((0 * (Nat.succ (Nat.succ 0))) + (0 * 0))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((n0 = 0) → (n3 = n1)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n0)) → ((∃ n7 : Nat, (((Nat.succ n3) + n7) = n0)) ∧ (∃ n7 : Nat, (((n0 * n7) + n3) = n1))))) → ((((n0 = 0) → (n4 = n2)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n0)) → ((∃ n7 : Nat, (((Nat.succ n4) + n7) = n0)) ∧ (∃ n7 : Nat, (((n0 * n7) + n4) = n2))))) → ((((n0 = 0) → (n5 = (n1 + n2))) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n0)) → ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) ∧ (∃ n7 : Nat, (((n0 * n7) + n5) = (n1 + n2)))))) → ((((n0 = 0) → (n6 = (n3 + n4))) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n0)) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n0)) ∧ (∃ n7 : Nat, (((n0 * n7) + n6) = (n3 + n4)))))) → (n5 = n6)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((n0 = 0) → (n3 = n1)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n0)) → ((∃ n7 : Nat, (((Nat.succ n3) + n7) = n0)) ∧ (∃ n7 : Nat, (((n0 * n7) + n3) = n1))))) → ((((n0 = 0) → (n4 = n2)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n0)) → ((∃ n7 : Nat, (((Nat.succ n4) + n7) = n0)) ∧ (∃ n7 : Nat, (((n0 * n7) + n4) = n2))))) → ((((n0 = 0) → (n5 = (n1 * n2))) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n0)) → ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) ∧ (∃ n7 : Nat, (((n0 * n7) + n5) = (n1 * n2)))))) → ((((n0 = 0) → (n6 = (n3 * n4))) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n0)) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n0)) ∧ (∃ n7 : Nat, (((n0 * n7) + n6) = (n3 * n4)))))) → (n5 = n6)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n1 = 0) → (n2 = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) ∧ (∃ n3 : Nat, (((n1 * n3) + n2) = n0))))) → ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (n2 = n0)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((((((n0 * (n4 + n8)) + (n1 * (n5 + n9))) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * n2) + (0 * n3)) * (n6 + n10)) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * n3) + (0 * n2)) * (n7 + n11)))) + ((((n0 * n5) + (n1 * n4)) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * n2) + (0 * n3)) * n7) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * n3) + (0 * n2)) * n6))) + (((n0 * n9) + (n1 * n8)) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * n2) + (0 * n3)) * n11) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * n3) + (0 * n2)) * n10))))) = ((((n0 * (n5 + n9)) + (n1 * (n4 + n8))) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * n2) + (0 * n3)) * (n7 + n11)) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * n3) + (0 * n2)) * (n6 + n10)))) + ((((n0 * n4) + (n1 * n5)) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * n2) + (0 * n3)) * n6) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * n3) + (0 * n2)) * n7))) + (((n0 * n8) + (n1 * n9)) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * n2) + (0 * n3)) * n10) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * n3) + (0 * n2)) * n11)))))) ∧ (((((n0 * (n6 + n10)) + (n1 * (n7 + n11))) + ((n2 * (n4 + n8)) + (n3 * (n5 + n9)))) + ((((n0 * n7) + (n1 * n6)) + ((n2 * n5) + (n3 * n4))) + (((n0 * n11) + (n1 * n10)) + ((n2 * n9) + (n3 * n8))))) = ((((n0 * (n7 + n11)) + (n1 * (n6 + n10))) + ((n2 * (n5 + n9)) + (n3 * (n4 + n8)))) + ((((n0 * n6) + (n1 * n7)) + ((n2 * n4) + (n3 * n5))) + (((n0 * n10) + (n1 * n11)) + ((n2 * n8) + (n3 * n9))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((((((n0 + n4) * n8) + ((n1 + n5) * n9)) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * (n2 + n6)) + (0 * (n3 + n7))) * n10) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * (n3 + n7)) + (0 * (n2 + n6))) * n11))) + ((((n0 * n9) + (n1 * n8)) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * n2) + (0 * n3)) * n11) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * n3) + (0 * n2)) * n10))) + (((n4 * n9) + (n5 * n8)) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * n6) + (0 * n7)) * n11) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * n7) + (0 * n6)) * n10))))) = (((((n0 + n4) * n9) + ((n1 + n5) * n8)) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * (n2 + n6)) + (0 * (n3 + n7))) * n11) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * (n3 + n7)) + (0 * (n2 + n6))) * n10))) + ((((n0 * n8) + (n1 * n9)) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * n2) + (0 * n3)) * n10) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * n3) + (0 * n2)) * n11))) + (((n4 * n8) + (n5 * n9)) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * n6) + (0 * n7)) * n10) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * n7) + (0 * n6)) * n11)))))) ∧ ((((((n0 + n4) * n10) + ((n1 + n5) * n11)) + (((n2 + n6) * n8) + ((n3 + n7) * n9))) + ((((n0 * n11) + (n1 * n10)) + ((n2 * n9) + (n3 * n8))) + (((n4 * n11) + (n5 * n10)) + ((n6 * n9) + (n7 * n8))))) = (((((n0 + n4) * n11) + ((n1 + n5) * n10)) + (((n2 + n6) * n9) + ((n3 + n7) * n8))) + ((((n0 * n10) + (n1 * n11)) + ((n2 * n8) + (n3 * n9))) + (((n4 * n10) + (n5 * n11)) + ((n6 * n8) + (n7 * n9))))))))))))))))))) ∧ (((((((((((Nat.succ 0) * 0) + (0 * 0)) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * (Nat.succ 0)) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * 0))) * 0) + (((((Nat.succ 0) * 0) + (0 * 0)) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * 0) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * (Nat.succ 0)))) * 0)) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * ((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + ((0 * 0) + (0 * 0)))) + (0 * ((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + ((0 * 0) + (0 * 0))))) * (Nat.succ 0)) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * ((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + ((0 * 0) + (0 * 0)))) + (0 * ((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + ((0 * 0) + (0 * 0))))) * 0))) + 0) = ((((((((Nat.succ 0) * 0) + (0 * 0)) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * (Nat.succ 0)) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * 0))) * 0) + (((((Nat.succ 0) * 0) + (0 * 0)) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * 0) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * (Nat.succ 0)))) * 0)) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * ((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + ((0 * 0) + (0 * 0)))) + (0 * ((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + ((0 * 0) + (0 * 0))))) * 0) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * ((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + ((0 * 0) + (0 * 0)))) + (0 * ((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + ((0 * 0) + (0 * 0))))) * (Nat.succ 0)))) + (Nat.succ (Nat.succ (Nat.succ 0))))) ∧ (((((((((Nat.succ 0) * 0) + (0 * 0)) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * (Nat.succ 0)) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * 0))) * (Nat.succ 0)) + (((((Nat.succ 0) * 0) + (0 * 0)) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * 0) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * (Nat.succ 0)))) * 0)) + ((((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + ((0 * 0) + (0 * 0))) * 0) + (((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + ((0 * 0) + (0 * 0))) * 0))) + 0) = ((((((((Nat.succ 0) * 0) + (0 * 0)) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * (Nat.succ 0)) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * 0))) * 0) + (((((Nat.succ 0) * 0) + (0 * 0)) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * 0) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * (Nat.succ 0)))) * (Nat.succ 0))) + ((((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + ((0 * 0) + (0 * 0))) * 0) + (((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + ((0 * 0) + (0 * 0))) * 0))) + 0))) ∧ ((((((((((Nat.succ 0) * ((Nat.succ 0) + 0)) + (0 * (0 + 0))) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * (0 + (Nat.succ 0))) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * (0 + 0)))) * ((Nat.succ 0) + 0)) + (((((Nat.succ 0) * (0 + 0)) + (0 * ((Nat.succ 0) + 0))) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * (0 + 0)) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * (0 + (Nat.succ 0))))) * (0 + 0))) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * ((((Nat.succ 0) * (0 + (Nat.succ 0))) + (0 * (0 + 0))) + ((0 * ((Nat.succ 0) + 0)) + (0 * (0 + 0))))) + (0 * ((((Nat.succ 0) * (0 + 0)) + (0 * (0 + (Nat.succ 0)))) + ((0 * (0 + 0)) + (0 * ((Nat.succ 0) + 0)))))) * (0 + (Nat.succ 0))) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * ((((Nat.succ 0) * (0 + 0)) + (0 * (0 + (Nat.succ 0)))) + ((0 * (0 + 0)) + (0 * ((Nat.succ 0) + 0))))) + (0 * ((((Nat.succ 0) * (0 + (Nat.succ 0))) + (0 * (0 + 0))) + ((0 * ((Nat.succ 0) + 0)) + (0 * (0 + 0)))))) * (0 + 0)))) + ((((Nat.succ (Nat.succ 0)) * 0) + (0 * (Nat.succ (Nat.succ 0)))) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * 0) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * (Nat.succ 0))))) = ((((((((Nat.succ 0) * ((Nat.succ 0) + 0)) + (0 * (0 + 0))) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * (0 + (Nat.succ 0))) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * (0 + 0)))) * (0 + 0)) + (((((Nat.succ 0) * (0 + 0)) + (0 * ((Nat.succ 0) + 0))) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * (0 + 0)) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * (0 + (Nat.succ 0))))) * ((Nat.succ 0) + 0))) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * ((((Nat.succ 0) * (0 + (Nat.succ 0))) + (0 * (0 + 0))) + ((0 * ((Nat.succ 0) + 0)) + (0 * (0 + 0))))) + (0 * ((((Nat.succ 0) * (0 + 0)) + (0 * (0 + (Nat.succ 0)))) + ((0 * (0 + 0)) + (0 * ((Nat.succ 0) + 0)))))) * (0 + 0)) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * ((((Nat.succ 0) * (0 + 0)) + (0 * (0 + (Nat.succ 0)))) + ((0 * (0 + 0)) + (0 * ((Nat.succ 0) + 0))))) + (0 * ((((Nat.succ 0) * (0 + (Nat.succ 0))) + (0 * (0 + 0))) + ((0 * ((Nat.succ 0) + 0)) + (0 * (0 + 0)))))) * (0 + (Nat.succ 0))))) + ((((Nat.succ (Nat.succ 0)) * (Nat.succ (Nat.succ 0))) + (0 * 0)) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * (Nat.succ 0)) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * 0))))) ∧ (((((((((Nat.succ 0) * ((Nat.succ 0) + 0)) + (0 * (0 + 0))) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * (0 + (Nat.succ 0))) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * (0 + 0)))) * (0 + (Nat.succ 0))) + (((((Nat.succ 0) * (0 + 0)) + (0 * ((Nat.succ 0) + 0))) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * (0 + 0)) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * (0 + (Nat.succ 0))))) * (0 + 0))) + ((((((Nat.succ 0) * (0 + (Nat.succ 0))) + (0 * (0 + 0))) + ((0 * ((Nat.succ 0) + 0)) + (0 * (0 + 0)))) * ((Nat.succ 0) + 0)) + (((((Nat.succ 0) * (0 + 0)) + (0 * (0 + (Nat.succ 0)))) + ((0 * (0 + 0)) + (0 * ((Nat.succ 0) + 0)))) * (0 + 0)))) + ((((Nat.succ (Nat.succ 0)) * 0) + (0 * (Nat.succ 0))) + ((0 * 0) + (0 * (Nat.succ (Nat.succ 0)))))) = ((((((((Nat.succ 0) * ((Nat.succ 0) + 0)) + (0 * (0 + 0))) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * (0 + (Nat.succ 0))) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * (0 + 0)))) * (0 + 0)) + (((((Nat.succ 0) * (0 + 0)) + (0 * ((Nat.succ 0) + 0))) + (((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * (0 + 0)) + ((((Nat.succ (Nat.succ (Nat.succ 0))) * 0) + (0 * 0)) * (0 + (Nat.succ 0))))) * (0 + (Nat.succ 0)))) + ((((((Nat.succ 0) * (0 + (Nat.succ 0))) + (0 * (0 + 0))) + ((0 * ((Nat.succ 0) + 0)) + (0 * (0 + 0)))) * (0 + 0)) + (((((Nat.succ 0) * (0 + 0)) + (0 * (0 + (Nat.succ 0)))) + ((0 * (0 + 0)) + (0 * ((Nat.succ 0) + 0)))) * ((Nat.succ 0) + 0)))) + ((((Nat.succ (Nat.succ 0)) * (Nat.succ 0)) + (0 * 0)) + ((0 * (Nat.succ (Nat.succ 0))) + (0 * 0)))))))))))) :=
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
