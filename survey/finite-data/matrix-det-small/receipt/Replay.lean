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
s 0
v n0
+ 1 2
z
s 4
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
* 6 0
+ 12 2
= 13 4
imp 14 8
imp 11 15
imp 16 8
= 2 4
imp 17 18
all 19
all 20
= 3 5
imp 22 8
all 23
imp 24 8
imp 25 18
all 26
v n5
s 28
+ 29 2
= 30 6
imp 31 8
all 32
imp 33 8
v n4
s 35
+ 36 2
= 37 6
imp 38 8
all 39
imp 40 8
v n3
= 35 42
imp 43 8
= 37 28
imp 45 8
all 46
imp 47 8
v n2
= 49 5
imp 48 50
+ 28 2
= 52 35
imp 53 8
all 54
imp 55 8
= 49 4
imp 56 57
imp 58 8
imp 51 59
imp 60 8
+ 4 49
= 13 62
imp 63 8
imp 11 64
imp 65 8
= 35 4
= 42 5
imp 18 8
imp 68 69
imp 70 8
imp 71 8
imp 67 72
imp 73 8
imp 74 8
= 35 5
= 42 4
= 2 5
imp 78 8
imp 77 79
imp 80 8
imp 81 8
imp 76 82
imp 83 8
imp 84 8
imp 85 8
imp 75 86
imp 87 8
imp 88 8
imp 66 89
imp 61 90
imp 44 91
imp 41 92
imp 34 93
all 94
all 95
all 96
all 97
all 98
v n8
s 100
+ 101 2
s 6
= 102 103
imp 104 8
all 105
imp 106 8
v n7
s 108
+ 109 2
= 110 103
imp 111 8
all 112
imp 113 8
v n6
s 115
+ 116 2
= 117 103
imp 118 8
all 119
imp 120 8
= 108 115
imp 122 8
= 108 28
imp 124 8
= 115 28
imp 126 8
= 110 100
imp 128 8
all 129
imp 130 8
imp 131 76
+ 100 2
= 133 108
imp 134 8
all 135
imp 136 8
imp 137 67
imp 138 8
imp 132 139
imp 140 8
= 117 100
imp 142 8
all 143
imp 144 8
imp 145 68
= 133 115
imp 147 8
all 148
imp 149 8
imp 150 77
imp 151 8
imp 146 152
imp 153 8
= 117 108
imp 155 8
all 156
imp 157 8
imp 158 50
+ 108 2
= 160 115
imp 161 8
all 162
imp 163 8
imp 164 57
imp 165 8
imp 159 166
imp 167 8
+ 4 35
+ 169 42
+ 170 49
= 13 171
imp 172 8
imp 11 173
imp 174 8
= 108 4
= 115 5
= 28 6
imp 178 69
imp 179 8
imp 180 8
imp 177 181
imp 182 8
imp 183 8
imp 176 184
imp 185 8
imp 186 8
= 115 6
= 28 5
imp 189 79
imp 190 8
imp 191 8
imp 188 192
imp 193 8
imp 194 8
imp 176 195
imp 196 8
imp 197 8
= 108 5
= 115 4
imp 178 79
imp 201 8
imp 202 8
imp 200 203
imp 204 8
imp 205 8
imp 199 206
imp 207 8
imp 208 8
= 28 4
imp 210 69
imp 211 8
imp 212 8
imp 188 213
imp 214 8
imp 215 8
imp 199 216
imp 217 8
imp 218 8
= 108 6
imp 189 69
imp 221 8
imp 222 8
imp 200 223
imp 224 8
imp 225 8
imp 220 226
imp 227 8
imp 228 8
imp 210 79
imp 230 8
imp 231 8
imp 177 232
imp 233 8
imp 234 8
imp 220 235
imp 236 8
imp 237 8
imp 238 8
imp 229 239
imp 240 8
imp 241 8
imp 219 242
imp 243 8
imp 244 8
imp 209 245
imp 246 8
imp 247 8
imp 198 248
imp 249 8
imp 250 8
imp 187 251
imp 252 8
imp 253 8
imp 175 254
imp 168 255
imp 154 256
imp 141 257
imp 127 258
imp 125 259
imp 123 260
imp 121 261
imp 114 262
imp 107 263
all 264
all 265
all 266
all 267
all 268
all 269
all 270
all 271
imp 272 8
imp 99 273
imp 274 8
imp 275 8
imp 27 276
imp 277 8
imp 278 8
imp 21 279
imp 280 8"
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
* 51 1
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
= 8 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 2 5
imp 85 80
all 86
imp 87 80
all 88
= 8 6
imp 90 80
all 91
imp 92 80
all 93
= 5 1
= 25 5
imp 96 80
all 97
imp 98 80
imp 95 99
all 100
all 101
v n3
+ 103 1
= 104 17
imp 105 80
all 106
imp 107 80
= 104 5
imp 109 80
all 110
imp 111 80
imp 99 112
imp 108 113
all 114
all 115
all 116
v n4
+ 118 1
= 119 103
imp 120 80
all 121
imp 122 80
+ 118 17
+ 124 1
+ 103 5
= 125 126
imp 127 80
all 128
imp 129 80
imp 99 130
imp 123 131
all 132
all 133
all 134
all 135
* 118 17
+ 137 1
* 103 5
= 138 139
imp 140 80
all 141
imp 142 80
imp 99 143
imp 123 144
all 145
all 146
all 147
all 148
+ 126 1
= 150 18
imp 151 80
all 152
imp 153 80
imp 154 108
all 155
all 156
all 157
s 17
+ 159 1
= 160 6
imp 161 80
all 162
imp 163 80
imp 99 164
all 165
all 166
= 7 5
imp 168 80
all 169
imp 170 80
imp 171 80
all 172
= 160 5
imp 174 80
all 175
imp 176 80
imp 95 80
imp 177 178
all 179
all 180
= 1 0
imp 182 80
s 1
= 5 184
imp 185 80
all 186
imp 187 80
imp 183 188
all 189
imp 99 80
= 8 17
imp 192 80
all 193
imp 194 80
imp 191 195
all 196
all 197
imp 178 177
imp 99 199
all 200
all 201
imp 195 95
imp 99 203
all 204
all 205
+ 51 1
= 207 5
imp 208 80
all 209
imp 210 80
imp 211 188
all 212
= 7 17
imp 214 80
all 215
imp 216 80
imp 191 217
all 218
all 219
s 118
+ 221 1
v n5
s 223
= 222 224
imp 225 80
all 226
imp 227 80
* 221 5
+ 229 103
= 230 223
* 221 1
+ 232 17
= 233 223
imp 234 195
imp 231 235
imp 228 236
all 237
all 238
all 239
all 240
all 241
all 242
s 103
+ 244 1
= 245 223
imp 246 80
all 247
imp 248 80
* 118 103
+ 250 17
= 251 223
imp 252 80
imp 249 253
imp 254 80
= 7 223
imp 256 80
all 257
imp 258 80
* 118 5
+ 260 1
= 261 223
imp 262 80
imp 259 263
imp 264 80
= 103 5
= 17 1
imp 267 80
imp 266 268
imp 269 80
imp 265 270
imp 255 271
all 272
all 273
all 274
all 275
all 276
all 277
s 51
= 7 279
imp 280 80
all 281
imp 282 80
* 279 5
+ 284 1
= 285 0
imp 286 80
imp 283 287
imp 288 80
imp 289 182
all 290
all 291
= 8 0
imp 293 80
all 294
imp 295 80
imp 296 182
all 297
imp 164 99
all 299
all 300
= 7 51
imp 302 80
all 303
imp 304 80
imp 305 182
all 306
imp 183 80
imp 305 308
all 309
= 1 51
imp 311 80
imp 312 80
imp 183 313
imp 283 314
all 315
= 118 51
= 103 0
= 222 223
imp 319 80
all 320
imp 321 80
= 17 51
imp 322 323
+ 223 1
= 325 118
imp 326 80
all 327
imp 328 80
= 17 0
imp 329 330
imp 331 80
imp 324 332
imp 333 80
+ 0 17
= 285 335
imp 336 80
imp 283 337
imp 338 80
imp 339 311
imp 334 340
imp 318 341
imp 317 342
all 343
all 344
all 345
all 346
all 347
= 118 0
= 103 51
imp 339 182
imp 334 351
imp 350 352
imp 349 353
all 354
all 355
all 356
all 357
all 358
+ 224 1
= 360 279
imp 361 80
all 362
imp 363 80
= 222 279
imp 365 80
all 366
imp 367 80
= 118 103
imp 369 80
imp 350 183
imp 371 80
imp 372 80
imp 349 373
imp 374 80
imp 375 80
imp 318 312
imp 377 80
imp 378 80
imp 317 379
imp 380 80
imp 381 80
imp 382 80
imp 376 383
imp 384 80
imp 385 80
imp 339 386
imp 334 387
imp 370 388
imp 368 389
imp 364 390
all 391
all 392
all 393
all 394
all 395
s 279
= 7 397
imp 398 80
all 399
imp 400 80
= 1 279
imp 402 80
imp 403 80
imp 312 404
imp 183 405
imp 401 406
all 407
v n7
= 409 279
v n6
= 411 51
= 223 0
s 409
+ 414 1
v n8
= 415 416
imp 417 80
all 418
imp 419 80
imp 420 317
+ 416 1
= 422 409
imp 423 80
all 424
imp 425 80
imp 426 349
imp 427 80
imp 421 428
imp 429 80
s 411
+ 431 1
= 432 416
imp 433 80
all 434
imp 435 80
imp 436 350
= 422 411
imp 438 80
all 439
imp 440 80
imp 441 318
imp 442 80
imp 437 443
imp 444 80
= 432 409
imp 446 80
all 447
imp 448 80
imp 449 323
+ 409 1
= 451 411
imp 452 80
all 453
imp 454 80
imp 455 330
imp 456 80
imp 450 457
imp 458 80
+ 0 118
+ 460 103
+ 461 17
= 285 462
imp 463 80
imp 283 464
imp 465 80
imp 466 311
imp 459 467
imp 445 468
imp 430 469
imp 413 470
imp 412 471
imp 410 472
all 473
all 474
all 475
all 476
all 477
all 478
all 479
all 480
= 411 0
= 223 51
imp 466 182
imp 459 484
imp 445 485
imp 430 486
imp 483 487
imp 482 488
imp 410 489
all 490
all 491
all 492
all 493
all 494
all 495
all 496
all 497
= 409 51
= 411 279
imp 413 487
imp 500 501
imp 499 502
all 503
all 504
all 505
all 506
all 507
all 508
all 509
all 510
= 223 279
imp 512 470
imp 482 513
imp 499 514
all 515
all 516
all 517
all 518
all 519
all 520
all 521
all 522
= 409 0
imp 483 470
imp 500 525
imp 524 526
all 527
all 528
all 529
all 530
all 531
all 532
all 533
all 534
imp 512 487
imp 412 536
imp 524 537
all 538
all 539
all 540
all 541
all 542
all 543
all 544
all 545
s 416
+ 547 1
= 548 397
imp 549 80
all 550
imp 551 80
= 415 397
imp 553 80
all 554
imp 555 80
= 432 397
imp 557 80
all 558
imp 559 80
= 409 411
imp 561 80
= 409 223
imp 563 80
= 411 223
imp 565 80
imp 512 183
imp 567 80
imp 568 80
imp 412 569
imp 570 80
imp 571 80
imp 524 572
imp 573 80
imp 574 80
imp 483 312
imp 576 80
imp 577 80
imp 500 578
imp 579 80
imp 580 80
imp 524 581
imp 582 80
imp 583 80
imp 512 312
imp 585 80
imp 586 80
imp 482 587
imp 588 80
imp 589 80
imp 499 590
imp 591 80
imp 592 80
imp 413 183
imp 594 80
imp 595 80
imp 500 596
imp 597 80
imp 598 80
imp 499 599
imp 600 80
imp 601 80
imp 483 183
imp 603 80
imp 604 80
imp 482 605
imp 606 80
imp 607 80
imp 410 608
imp 609 80
imp 610 80
imp 413 312
imp 612 80
imp 613 80
imp 412 614
imp 615 80
imp 616 80
imp 410 617
imp 618 80
imp 619 80
imp 620 80
imp 611 621
imp 622 80
imp 623 80
imp 602 624
imp 625 80
imp 626 80
imp 593 627
imp 628 80
imp 629 80
imp 584 630
imp 631 80
imp 632 80
imp 575 633
imp 634 80
imp 635 80
imp 466 636
imp 459 637
imp 445 638
imp 430 639
imp 566 640
imp 564 641
imp 562 642
imp 560 643
imp 556 644
imp 552 645
all 646
all 647
all 648
all 649
all 650
all 651
all 652
all 653
imp 654 80
imp 396 655
imp 656 80
imp 657 80
imp 307 658
imp 659 80
hyp
mp 292 661 661
mp 307 661 661
mp 396 661 661
mp 654 664 661
intro 665
mp 657 663 666
intro 667
mp 660 662 668
intro 669
intro 670
imp 524 80
imp 499 80
imp 410 80
spec 407 409 661
mp 552 675 661
mp 672 676 661
mp 673 677 661
mp 674 678 661
mp 80 661 679
intro 680
imp 482 80
imp 412 80
imp 500 80
spec 407 411 661
mp 556 685 661
mp 682 686 661
mp 683 687 661
mp 684 688 661
mp 80 661 689
intro 690
imp 413 80
imp 483 80
imp 512 80
spec 407 223 661
mp 560 695 661
mp 692 696 661
mp 693 697 661
mp 694 698 661
mp 80 661 699
intro 700
= 416 1
= 1 409
refl 411
law 704
subst 703 411 279 661 705
subst 702 279 411 706 661
mp 561 661 707
mp 80 661 708
intro 709
mp 694 701 710
intro 711
dne 712
mp 80 661 713
intro 714
mp 693 715 710
intro 716
dne 717
mp 80 661 718
intro 719
mp 692 720 710
intro 721
dne 722
mp 80 661 723
intro 724
mp 684 691 725
intro 726
dne 727
mp 80 661 728
intro 729
= 1 411
refl 223
law 732
subst 731 223 279 661 733
subst 702 279 223 734 661
mp 563 661 735
mp 80 661 736
intro 737
mp 694 701 738
intro 739
dne 740
mp 80 661 741
intro 742
= 409 1
subst 731 223 51 661 733
subst 744 51 223 745 661
mp 565 661 746
mp 80 661 747
intro 748
mp 693 743 749
intro 750
dne 751
mp 80 661 752
intro 753
mp 410 661 661
mp 412 661 661
mp 413 661 661
= 416 279
v n9
= 548 759
imp 760 80
all 761
imp 762 80
imp 763 483
+ 759 1
= 765 416
imp 766 80
all 767
imp 768 80
imp 769 413
imp 770 80
imp 764 771
imp 772 80
= 415 759
imp 774 80
all 775
imp 776 80
imp 777 317
= 765 409
imp 779 80
all 780
imp 781 80
imp 782 349
imp 783 80
imp 778 784
imp 785 80
imp 420 350
imp 426 318
imp 788 80
imp 787 789
imp 790 80
* 279 17
+ 792 1
+ 0 223
+ 794 118
+ 795 103
= 793 796
imp 797 80
imp 283 798
imp 799 80
imp 800 311
imp 791 801
imp 786 802
imp 773 803
imp 482 804
imp 499 805
imp 758 806
= 759 279
= 416 51
s 759
+ 810 1
v n10
= 811 812
imp 813 80
all 814
imp 815 80
imp 816 412
+ 812 1
= 818 759
imp 819 80
all 820
imp 821 80
imp 822 482
imp 823 80
imp 817 824
imp 825 80
= 548 812
imp 827 80
all 828
imp 829 80
imp 830 483
= 818 416
imp 832 80
all 833
imp 834 80
imp 835 413
imp 836 80
imp 831 837
imp 838 80
imp 763 317
imp 769 349
imp 841 80
imp 840 842
imp 843 80
+ 0 411
+ 845 223
+ 846 118
= 285 847
imp 848 80
imp 283 849
imp 850 80
imp 851 311
imp 844 852
imp 839 853
imp 826 854
imp 524 855
imp 809 856
imp 808 857
all 858
= 812 279
= 759 51
= 416 0
s 812
+ 863 1
v n11
= 864 865
imp 866 80
all 867
imp 868 80
imp 869 499
+ 865 1
= 871 812
imp 872 80
all 873
imp 874 80
imp 875 524
imp 876 80
imp 870 877
imp 878 80
= 811 865
imp 880 80
all 881
imp 882 80
imp 883 412
= 871 759
imp 885 80
all 886
imp 887 80
imp 888 482
imp 889 80
imp 884 890
imp 891 80
imp 816 323
imp 822 330
imp 894 80
imp 893 895
imp 896 80
+ 0 409
+ 898 411
+ 899 17
= 285 900
imp 901 80
imp 283 902
imp 903 80
imp 904 311
imp 897 905
imp 892 906
imp 879 907
imp 862 908
imp 861 909
imp 860 910
all 911
all 912
= 865 279
= 812 51
= 759 0
s 865
+ 917 1
v n12
= 918 919
imp 920 80
all 921
imp 922 80
imp 923 809
+ 919 1
= 925 865
imp 926 80
all 927
imp 928 80
imp 929 862
imp 930 80
imp 924 931
imp 932 80
= 864 919
imp 934 80
all 935
imp 936 80
imp 937 350
= 925 812
imp 939 80
all 940
imp 941 80
imp 942 318
imp 943 80
imp 938 944
imp 945 80
imp 869 323
imp 875 330
imp 948 80
imp 947 949
imp 950 80
+ 0 416
+ 952 103
+ 953 17
= 285 954
imp 955 80
imp 283 956
imp 957 80
imp 958 311
imp 951 959
imp 946 960
imp 933 961
imp 916 962
imp 915 963
imp 914 964
all 965
all 966
all 967
= 919 279
= 865 51
= 812 0
s 919
+ 972 1
v n13
= 973 974
imp 975 80
all 976
imp 977 80
imp 978 317
+ 974 1
= 980 919
imp 981 80
all 982
imp 983 80
imp 984 349
imp 985 80
imp 979 986
imp 987 80
= 918 974
imp 989 80
all 990
imp 991 80
imp 992 350
= 980 865
imp 994 80
all 995
imp 996 80
imp 997 318
imp 998 80
imp 993 999
imp 1000 80
imp 923 323
imp 929 330
imp 1003 80
imp 1002 1004
imp 1005 80
imp 1006 467
imp 1001 1007
imp 988 1008
imp 971 1009
imp 970 1010
imp 969 1011
all 1012
all 1013
all 1014
all 1015
= 974 279
= 919 51
s 974
+ 1019 1
v n14
= 1020 1021
imp 1022 80
all 1023
imp 1024 80
imp 1025 317
+ 1021 1
= 1027 974
imp 1028 80
all 1029
imp 1030 80
imp 1031 349
imp 1032 80
imp 1026 1033
imp 1034 80
= 432 1021
imp 1036 80
all 1037
imp 1038 80
imp 1039 350
= 1027 411
imp 1041 80
all 1042
imp 1043 80
imp 1044 318
imp 1045 80
imp 1040 1046
imp 1047 80
= 432 974
imp 1049 80
all 1050
imp 1051 80
imp 1052 323
= 980 411
imp 1054 80
all 1055
imp 1056 80
imp 1057 330
imp 1058 80
imp 1053 1059
imp 1060 80
imp 1061 467
imp 1048 1062
imp 1035 1063
imp 413 1064
imp 1018 1065
imp 1017 1066
all 1067
all 1068
all 1069
all 1070
all 1071
= 1021 279
v n15
= 415 1074
imp 1075 80
all 1076
imp 1077 80
imp 1078 317
+ 1074 1
= 1080 409
imp 1081 80
all 1082
imp 1083 80
imp 1084 349
imp 1085 80
imp 1079 1086
imp 1087 80
= 432 1074
imp 1089 80
all 1090
imp 1091 80
imp 1092 350
= 1080 411
imp 1094 80
all 1095
imp 1096 80
imp 1097 318
imp 1098 80
imp 1093 1099
imp 1100 80
imp 1101 468
imp 1088 1102
imp 413 1103
imp 412 1104
imp 1073 1105
all 1106
all 1107
all 1108
all 1109
all 1110
all 1111
spec 480 409 661
spec 1112 411 1113
spec 1072 223 1114
spec 1016 118 1115
spec 968 103 1116
spec 913 17 1117
spec 859 5 1118
spec 807 1 1119
mp 410 1120 661
mp 412 1121 661
mp 413 1122 661
mp 430 1123 661
mp 445 1124 661
mp 459 1125 661
mp 466 1126 661
mp 311 757 1127
intro 1128
mp 613 756 1129
intro 1130
mp 616 755 1131
intro 1132
mp 619 661 1133
mp 80 661 1134
intro 1135
mp 692 754 1136
intro 1137
dne 1138
mp 80 661 1139
intro 1140
mp 683 730 1141
intro 1142
dne 1143
mp 80 661 1144
intro 1145
mp 482 661 661
mp 483 661 661
imp 800 182
imp 791 1149
imp 786 1150
imp 773 1151
imp 412 1152
imp 524 1153
imp 758 1154
imp 851 182
imp 844 1156
imp 839 1157
imp 826 1158
imp 499 1159
imp 862 1160
imp 808 1161
all 1162
imp 904 182
imp 897 1164
imp 892 1165
imp 879 1166
imp 809 1167
imp 916 1168
imp 860 1169
all 1170
all 1171
imp 958 182
imp 951 1173
imp 946 1174
imp 933 1175
imp 861 1176
imp 971 1177
imp 914 1178
all 1179
all 1180
all 1181
= 865 0
imp 1006 484
imp 1001 1184
imp 988 1185
imp 915 1186
imp 1183 1187
imp 969 1188
all 1189
all 1190
all 1191
all 1192
= 919 0
imp 1061 484
imp 1048 1195
imp 1035 1196
imp 483 1197
imp 1194 1198
imp 1017 1199
all 1200
all 1201
all 1202
all 1203
all 1204
imp 1101 485
imp 1088 1206
imp 483 1207
imp 482 1208
imp 1073 1209
all 1210
all 1211
all 1212
all 1213
all 1214
all 1215
spec 497 409 661
spec 1216 411 1217
spec 1205 223 1218
spec 1193 118 1219
spec 1182 103 1220
spec 1172 17 1221
spec 1163 5 1222
spec 1155 1 1223
mp 410 1224 661
mp 482 1225 661
mp 483 1226 661
mp 430 1227 661
mp 445 1228 661
mp 459 1229 661
mp 466 1230 661
mp 182 1148 1231
intro 1232
mp 604 1147 1233
intro 1234
mp 607 755 1235
intro 1236
mp 610 661 1237
mp 80 661 1238
intro 1239
mp 693 743 1240
intro 1241
dne 1242
mp 80 661 1243
intro 1244
subst 731 223 0 661 733
subst 744 0 223 1246 661
mp 565 661 1247
mp 80 661 1248
intro 1249
mp 692 1245 1250
intro 1251
dne 1252
mp 80 661 1253
intro 1254
mp 682 1146 1255
intro 1256
dne 1257
mp 80 661 1258
intro 1259
mp 674 681 1260
intro 1261
dne 1262
mp 80 661 1263
intro 1264
subst 744 279 223 734 661
mp 565 661 1266
mp 80 661 1267
intro 1268
mp 694 701 1269
intro 1270
dne 1271
mp 80 661 1272
intro 1273
subst 702 51 223 745 661
mp 563 661 1275
mp 80 661 1276
intro 1277
mp 693 1274 1278
intro 1279
dne 1280
mp 80 661 1281
intro 1282
mp 499 661 661
mp 500 661 661
imp 482 1152
imp 410 1286
imp 809 1287
imp 524 1159
imp 758 1289
imp 861 1290
all 1291
imp 862 1167
imp 808 1293
imp 915 1294
all 1295
all 1296
imp 916 1176
imp 860 1298
imp 970 1299
all 1300
all 1301
all 1302
imp 971 1186
imp 914 1304
imp 1018 1305
all 1306
all 1307
all 1308
all 1309
= 974 51
imp 413 1197
imp 969 1312
imp 1311 1313
all 1314
all 1315
all 1316
all 1317
all 1318
= 1021 51
imp 413 1207
imp 500 1321
imp 1320 1322
all 1323
all 1324
all 1325
all 1326
all 1327
all 1328
spec 510 409 661
spec 1329 411 1330
spec 1319 223 1331
spec 1310 118 1332
spec 1303 103 1333
spec 1297 17 1334
spec 1292 5 1335
spec 1288 1 1336
mp 499 1337 661
mp 500 1338 661
mp 413 1339 661
mp 430 1340 661
mp 445 1341 661
mp 459 1342 661
mp 466 1343 661
mp 182 757 1344
intro 1345
mp 595 1285 1346
intro 1347
mp 598 1284 1348
intro 1349
mp 601 661 1350
mp 80 661 1351
intro 1352
mp 692 1283 1353
intro 1354
dne 1355
mp 80 661 1356
intro 1357
mp 684 691 1358
intro 1359
dne 1360
mp 80 661 1361
intro 1362
subst 703 411 51 661 705
subst 702 51 411 1364 661
mp 561 661 1365
mp 80 661 1366
intro 1367
mp 694 701 1368
intro 1369
dne 1370
mp 80 661 1371
intro 1372
mp 693 1373 1368
intro 1374
dne 1375
mp 80 661 1376
intro 1377
mp 692 1378 1368
intro 1379
dne 1380
mp 80 661 1381
intro 1382
mp 683 1363 1383
intro 1384
dne 1385
mp 80 661 1386
intro 1387
mp 512 661 661
imp 500 804
imp 524 1390
imp 809 1391
imp 410 855
imp 862 1393
imp 861 1394
all 1395
imp 758 908
imp 916 1397
imp 915 1398
all 1399
all 1400
imp 808 962
imp 971 1402
imp 970 1403
all 1404
all 1405
all 1406
imp 860 1009
imp 1183 1408
imp 1018 1409
all 1410
all 1411
all 1412
all 1413
imp 512 1064
imp 1194 1415
imp 1311 1416
all 1417
all 1418
all 1419
all 1420
all 1421
imp 512 1103
imp 482 1423
imp 1320 1424
all 1425
all 1426
all 1427
all 1428
all 1429
all 1430
spec 522 409 661
spec 1431 411 1432
spec 1422 223 1433
spec 1414 118 1434
spec 1407 103 1435
spec 1401 17 1436
spec 1396 5 1437
spec 1392 1 1438
mp 499 1439 661
mp 482 1440 661
mp 512 1441 661
mp 430 1442 661
mp 445 1443 661
mp 459 1444 661
mp 466 1445 661
mp 311 1389 1446
intro 1447
mp 586 1147 1448
intro 1449
mp 589 1284 1450
intro 1451
mp 592 661 1452
mp 80 661 1453
intro 1454
mp 694 701 1455
intro 1456
dne 1457
mp 80 661 1458
intro 1459
mp 693 1460 1278
intro 1461
dne 1462
mp 80 661 1463
intro 1464
mp 692 1465 1250
intro 1466
dne 1467
mp 80 661 1468
intro 1469
mp 682 1388 1470
intro 1471
dne 1472
mp 80 661 1473
intro 1474
mp 673 1265 1475
intro 1476
dne 1477
mp 80 661 1478
intro 1479
mp 524 661 661
imp 412 804
imp 410 1482
imp 862 1483
imp 499 855
imp 758 1485
imp 916 1486
all 1487
imp 809 908
imp 808 1489
imp 971 1490
all 1491
all 1492
imp 861 962
imp 860 1494
imp 1183 1495
all 1496
all 1497
all 1498
imp 915 1009
imp 914 1500
imp 1194 1501
all 1502
all 1503
all 1504
all 1505
= 974 0
imp 483 1064
imp 969 1508
imp 1507 1509
all 1510
all 1511
all 1512
all 1513
all 1514
= 1021 0
imp 483 1103
imp 500 1517
imp 1516 1518
all 1519
all 1520
all 1521
all 1522
all 1523
all 1524
spec 534 409 661
spec 1525 411 1526
spec 1515 223 1527
spec 1506 118 1528
spec 1499 103 1529
spec 1493 17 1530
spec 1488 5 1531
spec 1484 1 1532
mp 524 1533 661
mp 500 1534 661
mp 483 1535 661
mp 430 1536 661
mp 445 1537 661
mp 459 1538 661
mp 466 1539 661
mp 311 1148 1540
intro 1541
mp 577 1285 1542
intro 1543
mp 580 1481 1544
intro 1545
mp 583 661 1546
mp 80 661 1547
intro 1548
mp 693 1274 1549
intro 1550
dne 1551
mp 80 661 1552
intro 1553
subst 702 0 223 1246 661
mp 563 661 1555
mp 80 661 1556
intro 1557
mp 692 1554 1558
intro 1559
dne 1560
mp 80 661 1561
intro 1562
mp 684 691 1563
intro 1564
dne 1565
mp 80 661 1566
intro 1567
imp 500 1152
imp 499 1569
imp 862 1570
imp 410 1159
imp 809 1572
imp 916 1573
all 1574
imp 758 1167
imp 861 1576
imp 971 1577
all 1578
all 1579
imp 808 1176
imp 915 1581
imp 1183 1582
all 1583
all 1584
all 1585
imp 860 1186
imp 970 1587
imp 1194 1588
all 1589
all 1590
all 1591
all 1592
imp 512 1197
imp 1018 1594
imp 1507 1595
all 1596
all 1597
all 1598
all 1599
all 1600
imp 512 1207
imp 412 1602
imp 1516 1603
all 1604
all 1605
all 1606
all 1607
all 1608
all 1609
spec 545 409 661
spec 1610 411 1611
spec 1601 223 1612
spec 1593 118 1613
spec 1586 103 1614
spec 1580 17 1615
spec 1575 5 1616
spec 1571 1 1617
mp 524 1618 661
mp 412 1619 661
mp 512 1620 661
mp 430 1621 661
mp 445 1622 661
mp 459 1623 661
mp 466 1624 661
mp 182 1389 1625
intro 1626
mp 568 756 1627
intro 1628
mp 571 1481 1629
intro 1630
mp 574 661 1631
mp 80 661 1632
intro 1633
mp 694 701 1634
intro 1635
dne 1636
mp 80 661 1637
intro 1638
mp 693 1639 749
intro 1640
dne 1641
mp 80 661 1642
intro 1643
mp 692 1644 1558
intro 1645
dne 1646
mp 80 661 1647
intro 1648
mp 683 1568 1649
intro 1650
dne 1651
mp 80 661 1652
intro 1653
subst 703 411 0 661 705
subst 702 0 411 1655 661
mp 561 661 1656
mp 80 661 1657
intro 1658
mp 694 701 1659
intro 1660
dne 1661
mp 80 661 1662
intro 1663
mp 693 1664 1659
intro 1665
dne 1666
mp 80 661 1667
intro 1668
mp 692 1669 1659
intro 1670
dne 1671
mp 80 661 1672
intro 1673
mp 682 1654 1674
intro 1675
dne 1676
mp 80 661 1677
intro 1678
mp 672 1480 1679
intro 1680
dne 1681
intro 1682
mp 620 661 661
intro 1684
intro 1685
mp 622 661 1686
intro 1687
dne 1688
mp 620 1683 1689
intro 1690
mp 611 661 661
intro 1692
intro 1693
mp 622 661 1694
intro 1695
dne 1696
mp 611 1691 1697
intro 1698
mp 623 661 661
intro 1700
intro 1701
mp 625 661 1702
intro 1703
dne 1704
mp 623 1699 1705
intro 1706
mp 602 661 661
intro 1708
intro 1709
mp 625 661 1710
intro 1711
dne 1712
mp 602 1707 1713
intro 1714
mp 626 661 661
intro 1716
intro 1717
mp 628 661 1718
intro 1719
dne 1720
mp 626 1715 1721
intro 1722
mp 593 661 661
intro 1724
intro 1725
mp 628 661 1726
intro 1727
dne 1728
mp 593 1723 1729
intro 1730
mp 629 661 661
intro 1732
intro 1733
mp 631 661 1734
intro 1735
dne 1736
mp 629 1731 1737
intro 1738
mp 584 661 661
intro 1740
intro 1741
mp 631 661 1742
intro 1743
dne 1744
mp 584 1739 1745
intro 1746
mp 632 661 661
intro 1748
intro 1749
mp 634 661 1750
intro 1751
dne 1752
mp 632 1747 1753
intro 1754
mp 575 661 661
intro 1756
intro 1757
mp 634 661 1758
intro 1759
dne 1760
mp 575 1755 1761
intro 1762
mp 635 1763 661
intro 1764
intro 1765
intro 1766
intro 1767
intro 1768
intro 1769
intro 1770
intro 1771
intro 1772
intro 1773
intro 1774
gen 1775
gen 1776
gen 1777
gen 1778
gen 1779
gen 1780
gen 1781
gen 1782
mp 654 671 1783
intro 1784
= 462 0
= 5 0
imp 1787 183
= 207 279
imp 1789 80
all 1790
imp 1791 80
* 279 0
+ 1793 0
= 1794 0
imp 1795 80
imp 1792 1796
imp 1797 80
= 160 279
imp 1799 80
all 1800
imp 1801 80
+ 792 5
= 1803 0
imp 1804 80
imp 1802 1805
imp 1806 80
+ 1793 1
= 1808 0
imp 1809 80
imp 283 1810
imp 1811 80
imp 330 178
imp 1813 80
imp 1812 1814
imp 1807 1815
= 245 279
imp 1817 80
all 1818
imp 1819 80
* 279 103
+ 1821 17
= 1822 0
imp 1823 80
imp 1820 1824
imp 1825 80
imp 289 270
imp 1826 1827
all 1828
* 279 118
+ 1830 17
= 1831 0
imp 1832 80
imp 1820 1833
imp 1834 80
= 118 5
imp 1836 268
imp 1837 80
imp 289 1838
imp 1835 1839
all 1840
all 1841
all 1829
all 1843
= 251 0
imp 1845 80
imp 249 1846
imp 1847 80
= 261 0
imp 1849 80
imp 259 1850
imp 1851 80
imp 1852 270
imp 1848 1853
all 1854
all 1855
all 1856
all 1857
spec 277 0 661
spec 1858 279 1859
spec 1844 5 1860
spec 1842 1 1861
spec 1829 0 1862
spec 1816 0 1863
= 1803 1
imp 1865 80
imp 1802 1866
imp 1867 80
subst 1868 462 0 661 661
mp 289 1864 1869
= 207 51
imp 1871 80
all 1872
imp 1873 80
imp 211 211
imp 1874 1875
= 207 17
imp 1877 80
all 1878
imp 1879 80
imp 99 211
imp 1880 1881
all 1882
spec 116 51 661
spec 1883 51 1884
spec 1876 279 1885
spec 83 51 661
mp 1874 1886 1887
spec 93 51 661
mp 1792 1888 1889
mp 1792 661 1890
= 1794 1
+ 0 0
add0 0
law 1894
+ 1 0
= 1794 1896
= 1793 1
+ 51 51
* 1899 0
mul0 1899
law 1901
* 1 0
= 1793 1903
= 1 1899
= 1899 1
+ 51 0
s 1907
= 1908 184
add0 51
law 1910
refl 1908
law 1912
subst 1909 1907 51 1911 1913
addS 51 0
law 1915
subst 1906 1908 279 1914 1916
refl 1899
law 1918
subst 1905 1899 279 1917 1919
refl 1793
law 1921
subst 1904 279 1899 1920 1922
subst 1898 1900 0 1902 1923
refl 1794
law 1925
subst 1897 1793 0 1924 1926
subst 1892 1893 0 1895 1927
mp 1795 1891 1928
intro 1929
mp 1798 1870 1930
mp 182 661 661
intro 1932
intro 1933
mp 1788 1931 1934
intro 1935
dne 1936
intro 1937
+ 2 118
+ 1939 103
= 1940 0
= 1 223
refl 118
law 1943
subst 1942 118 0 661 1944
+ 1893 1
+ 1946 103
= 1947 0
= 1 118
refl 103
law 1950
subst 1949 103 0 661 1951
+ 1893 0
+ 1953 1
= 1954 0
= 1 103
refl 17
law 1957
subst 1956 17 0 661 1958
+ 1953 0
= 1960 1
= 1960 1896
= 1953 1
= 1953 1896
refl 1953
law 1965
subst 1964 1893 0 1895 1966
subst 1963 1893 0 1895 1967
refl 1960
law 1969
subst 1962 1953 0 1968 1970
subst 1961 1893 0 1895 1971
subst 1955 0 17 1959 1972
subst 1948 0 103 1952 1973
subst 1941 0 118 1945 1974
mp 1786 1938 1975
intro 1976
mp 456 661 661
intro 1978
intro 1979
mp 458 661 1980
intro 1981
dne 1982
= 8 409
imp 1984 80
all 1985
imp 1986 80
subst 211 279 223 734 1890
subst 1987 51 411 1364 1988
mp 455 1983 1989
mp 330 1977 1990
intro 1991
mp 442 661 661
intro 1993
intro 1994
mp 444 661 1995
intro 1996
dne 1997
= 1 416
refl 409
law 2000
subst 1999 409 0 661 2001
= 2 51
imp 2003 80
all 2004
imp 2005 80
imp 211 88
imp 2006 2007
= 2 17
imp 2009 80
all 2010
imp 2011 80
imp 99 88
imp 2012 2013
all 2014
spec 116 0 661
spec 2015 51 2016
spec 2008 279 2017
= 2 0
imp 2019 80
all 2020
imp 2021 80
imp 88 88
imp 2022 2023
spec 2015 0 2016
spec 2024 51 2025
spec 83 0 661
mp 2022 2026 2027
spec 93 0 661
mp 2006 2028 2029
mp 2006 2018 2030
mp 1792 2031 1889
subst 88 279 223 734 2032
subst 1987 0 409 2002 2033
mp 441 1998 2034
mp 318 1992 2035
intro 2036
mp 427 661 661
intro 2038
intro 2039
mp 429 661 2040
intro 2041
dne 2042
= 8 416
imp 2044 80
all 2045
imp 2046 80
subst 88 51 411 1364 2030
subst 2047 0 409 2002 2048
mp 426 2043 2049
mp 349 2037 2050
intro 2051
intro 2052
intro 2053
intro 2054
intro 2055
intro 2056
intro 2057
gen 2058
gen 2059
gen 2060
gen 2061
gen 2062
gen 2063
gen 2064
gen 2065
mp 546 1785 2066
intro 2067
= 462 51
imp 1787 312
+ 279 1
= 2071 279
imp 2072 80
all 2073
imp 2074 80
+ 1793 51
= 2076 51
imp 2077 80
imp 2075 2078
imp 2079 80
= 285 51
imp 2081 80
imp 283 2082
imp 2083 80
= 1803 51
imp 2085 80
imp 1802 2086
imp 2087 80
= 1808 51
imp 2089 80
imp 283 2090
imp 2091 80
imp 2092 1814
imp 2088 2093
= 1822 51
imp 2095 80
imp 1820 2096
imp 2097 80
imp 2084 270
imp 2098 2099
all 2100
= 1831 51
imp 2102 80
imp 1820 2103
imp 2104 80
imp 2084 1838
imp 2105 2106
all 2107
all 2108
all 2101
all 2110
= 251 51
imp 2112 80
imp 249 2113
imp 2114 80
= 261 51
imp 2116 80
imp 259 2117
imp 2118 80
imp 2119 270
imp 2115 2120
all 2121
all 2122
all 2123
all 2124
spec 277 51 661
spec 2125 279 2126
spec 2111 5 2127
spec 2109 1 2128
spec 2101 0 2129
spec 2094 51 2130
subst 1868 462 51 661 661
mp 2084 2131 2132
spec 83 279 661
mp 2075 661 2134
= 2076 1
+ 0 51
spec 3 51 661
+ 1 51
= 2076 2139
refl 2076
law 2141
subst 2140 1793 0 1924 2142
subst 2136 2137 51 2138 2143
mp 2077 2135 2144
intro 2145
mp 2080 2133 2146
mp 311 661 661
intro 2148
intro 2149
mp 2070 2147 2150
intro 2151
dne 2152
intro 2153
= 1940 51
= 1947 51
= 1954 51
subst 1956 17 51 661 1958
+ 1953 51
= 2159 1
= 2159 2139
refl 2159
law 2162
subst 2161 1953 0 1968 2163
subst 2160 2137 51 2138 2164
subst 2157 51 17 2158 2165
subst 2156 0 103 1952 2166
subst 2155 0 118 1945 2167
mp 2069 2154 2168
intro 2169
mp 450 661 661
intro 2171
intro 2172
mp 458 661 2173
intro 2174
dne 2175
= 7 416
imp 2177 80
all 2178
imp 2179 80
= 2071 5
imp 2181 80
all 2182
imp 2183 80
subst 2184 279 411 706 2134
subst 2180 51 223 745 2185
mp 449 2176 2186
mp 323 2170 2187
intro 2188
subst 88 51 223 745 2030
subst 1987 0 409 2002 2190
mp 441 1998 2191
mp 318 2189 2192
intro 2193
subst 88 279 411 706 2032
subst 2047 0 409 2002 2195
mp 426 2043 2196
mp 349 2194 2197
intro 2198
intro 2199
intro 2200
intro 2201
intro 2202
intro 2203
intro 2204
gen 2205
gen 2206
gen 2207
gen 2208
gen 2209
gen 2210
gen 2211
gen 2212
mp 535 2068 2213
intro 2214
subst 1942 118 51 661 1944
+ 2137 1
+ 2217 103
= 2218 51
+ 2137 0
+ 2220 1
= 2221 51
+ 2220 0
= 2223 1
= 2223 1896
= 2220 1
= 2220 1896
refl 2220
law 2228
subst 2227 2137 51 2138 2229
subst 2226 1907 51 1911 2230
refl 2223
law 2232
subst 2225 2220 51 2231 2233
subst 2224 1907 51 1911 2234
subst 2222 0 17 1959 2235
subst 2219 0 103 1952 2236
subst 2155 51 118 2216 2237
mp 2069 2154 2238
intro 2239
subst 1987 0 411 1655 2033
mp 455 1983 2241
mp 330 2240 2242
intro 2243
subst 1999 409 51 661 2001
subst 1987 51 409 2245 1988
mp 441 1998 2246
mp 318 2244 2247
intro 2248
mp 421 661 661
intro 2250
intro 2251
mp 429 661 2252
intro 2253
dne 2254
= 7 759
imp 2256 80
all 2257
imp 2258 80
subst 211 51 409 2245 1887
subst 2259 0 411 1655 2260
mp 420 2255 2261
mp 317 2249 2262
intro 2263
intro 2264
intro 2265
intro 2266
intro 2267
intro 2268
intro 2269
gen 2270
gen 2271
gen 2272
gen 2273
gen 2274
gen 2275
gen 2276
gen 2277
mp 523 2215 2278
intro 2279
= 462 279
= 5 51
imp 2282 183
* 279 51
+ 2284 0
= 2285 279
imp 2286 80
imp 1792 2287
imp 2288 80
= 285 279
imp 2290 80
imp 283 2291
imp 2292 80
= 1803 279
imp 2294 80
imp 1802 2295
imp 2296 80
+ 2284 1
= 2298 279
imp 2299 80
imp 283 2300
imp 2301 80
imp 323 178
imp 2303 80
imp 2302 2304
imp 2297 2305
= 1822 279
imp 2307 80
imp 1820 2308
imp 2309 80
imp 2293 270
imp 2310 2311
all 2312
= 1831 279
imp 2314 80
imp 1820 2315
imp 2316 80
imp 2293 1838
imp 2317 2318
all 2319
all 2320
all 2313
all 2322
= 251 279
imp 2324 80
imp 249 2325
imp 2326 80
= 261 279
imp 2328 80
imp 259 2329
imp 2330 80
imp 2331 270
imp 2327 2332
all 2333
all 2334
all 2335
all 2336
spec 277 279 661
spec 2337 279 2338
spec 2323 5 2339
spec 2321 1 2340
spec 2313 51 2341
spec 2306 0 2342
subst 1868 462 279 661 661
mp 2293 2343 2344
= 2285 1
refl 279
law 2347
subst 402 279 1899 1920 2348
+ 1899 0
add0 1899
law 2351
= 2285 1896
= 2284 1
* 1899 51
= 2355 1
* 51 51
+ 2357 2357
= 2358 1
+ 51 2357
= 2360 207
spec 53 51 661
refl 2360
law 2363
subst 2361 2357 51 2362 2364
+ 1 2357
= 2358 2366
refl 2358
law 2368
subst 2367 2357 51 2362 2369
subst 2359 2360 1899 2365 2370
* 1899 1
+ 52 52
= 2372 2373
+ 51 5
* 2375 1
+ 52 56
= 2376 2377
all 2378
spec 77 51 661
spec 2379 51 2380
spec 2374 51 2381
subst 2356 2358 1899 2371 2382
* 1 51
= 2284 2384
refl 2284
law 2386
subst 2385 279 1899 1920 2387
subst 2354 2355 1899 2383 2388
refl 2285
law 2390
subst 2353 2284 1899 2389 2391
subst 2346 2350 1899 2352 2392
subst 2346 1899 279 2349 2393
mp 2286 1891 2394
intro 2395
mp 2289 2345 2396
mp 2283 2397 1934
intro 2398
dne 2399
intro 2400
= 1940 279
= 1947 279
subst 1949 103 51 661 1951
+ 1893 51
+ 2405 1
= 2406 279
+ 2405 51
= 2408 1
= 2408 2139
= 2405 1
= 2405 2139
refl 2405
law 2413
subst 2412 1893 0 1895 2414
subst 2411 2137 51 2138 2415
refl 2408
law 2417
subst 2410 2405 51 2416 2418
subst 2409 1899 279 2349 2419
subst 2407 51 17 2158 2420
subst 2403 51 103 2404 2421
subst 2402 0 118 1945 2422
mp 2281 2401 2423
intro 2424
subst 211 279 411 706 1890
subst 2180 0 223 1246 2426
mp 449 2176 2427
mp 323 2425 2428
intro 2429
mp 437 661 661
intro 2431
intro 2432
mp 444 661 2433
intro 2434
dne 2435
subst 2259 0 223 1246 2260
mp 436 2436 2437
mp 350 2430 2438
intro 2439
subst 2047 51 409 2245 2426
mp 426 2043 2441
mp 349 2440 2442
intro 2443
intro 2444
intro 2445
intro 2446
intro 2447
intro 2448
intro 2449
gen 2450
gen 2451
gen 2452
gen 2453
gen 2454
gen 2455
gen 2456
gen 2457
mp 511 2280 2458
intro 2459
= 2218 279
+ 2137 51
+ 2462 1
= 2463 279
+ 2462 0
= 2465 1
= 2465 1896
= 2462 2139
refl 2462
law 2469
subst 2468 2137 51 2138 2470
refl 2465
law 2472
subst 2467 2462 1899 2471 2473
subst 2466 2350 1899 2352 2474
subst 2466 1899 279 2349 2475
subst 2464 0 17 1959 2476
subst 2461 51 103 2404 2477
subst 2402 51 118 2216 2478
mp 2281 2401 2479
intro 2480
subst 1987 0 411 1655 2190
mp 455 1983 2482
mp 330 2481 2483
intro 2484
subst 1999 409 279 661 2001
subst 2184 279 409 2486 2134
subst 2259 51 223 745 2487
mp 436 2436 2488
mp 350 2485 2489
intro 2490
subst 211 279 409 2486 1890
subst 2259 0 411 1655 2492
mp 420 2255 2493
mp 317 2491 2494
intro 2495
intro 2496
intro 2497
intro 2498
intro 2499
intro 2500
intro 2501
gen 2502
gen 2503
gen 2504
gen 2505
gen 2506
gen 2507
gen 2508
gen 2509
mp 498 2460 2510
intro 2511
= 462 397
imp 2282 312
+ 2284 51
= 2515 397
imp 2516 80
imp 2075 2517
imp 2518 80
= 285 397
imp 2520 80
imp 283 2521
imp 2522 80
= 1803 397
imp 2524 80
imp 1802 2525
imp 2526 80
= 2298 397
imp 2528 80
imp 283 2529
imp 2530 80
imp 2531 2304
imp 2527 2532
= 1822 397
imp 2534 80
imp 1820 2535
imp 2536 80
imp 2523 270
imp 2537 2538
all 2539
= 1831 397
imp 2541 80
imp 1820 2542
imp 2543 80
imp 2523 1838
imp 2544 2545
all 2546
all 2547
all 2540
all 2549
= 251 397
imp 2551 80
imp 249 2552
imp 2553 80
= 261 397
imp 2555 80
imp 259 2556
imp 2557 80
imp 2558 270
imp 2554 2559
all 2560
all 2561
all 2562
all 2563
spec 277 397 661
spec 2564 279 2565
spec 2550 5 2566
spec 2548 1 2567
spec 2540 51 2568
spec 2533 51 2569
subst 1868 462 397 661 661
mp 2523 2570 2571
= 2515 1
+ 51 1899
= 1 397
= 397 1
+ 1899 51
+ 1899 1
+ 51 207
= 2578 2579
+ 2375 1
+ 51 8
= 2581 2582
all 2583
spec 23 51 661
spec 2584 51 2585
spec 2580 51 2586
s 1899
= 1 2577
= 2577 1
s 2350
= 2591 184
refl 2591
law 2593
subst 2592 2350 1899 2352 2594
addS 1899 0
law 2596
subst 2590 2591 2588 2595 2597
refl 2577
law 2599
subst 2589 2577 2588 2598 2600
= 397 184
refl 397
law 2603
subst 2602 279 1899 1920 2604
subst 2576 2588 2577 2601 2605
subst 2576 2577 2574 2587 2606
subst 2575 397 2574 2607 2604
= 2515 2139
refl 2515
law 2610
subst 2609 2284 1899 2389 2611
subst 2573 2577 2574 2587 2612
subst 2573 2574 397 2608 2613
mp 2516 2135 2614
intro 2615
mp 2519 2572 2616
mp 2514 2617 2150
intro 2618
dne 2619
intro 2620
= 1940 397
= 2218 397
= 2463 397
+ 2462 51
= 2625 1
= 2625 2139
refl 2625
law 2628
subst 2627 2462 1899 2471 2629
subst 2626 2577 2574 2587 2630
subst 2626 2574 397 2608 2631
subst 2624 51 17 2158 2632
subst 2623 51 103 2404 2633
subst 2622 51 118 2216 2634
mp 2513 2621 2635
intro 2636
subst 211 51 411 1364 1887
subst 2180 0 223 1246 2638
mp 449 2176 2639
mp 323 2637 2640
intro 2641
subst 2259 0 223 1246 2492
mp 436 2436 2643
mp 350 2642 2644
intro 2645
subst 2259 51 411 1364 2487
mp 420 2255 2647
mp 317 2646 2648
intro 2649
intro 2650
intro 2651
intro 2652
intro 2653
intro 2654
intro 2655
gen 2656
gen 2657
gen 2658
gen 2659
gen 2660
gen 2661
gen 2662
gen 2663
mp 481 2512 2664
intro 2665
spec 189 1 661
mp 183 2667 661
spec 315 1 661
s 6
+ 2670 1
= 2671 397
imp 2672 80
all 2673
imp 2674 80
s 159
+ 2676 1
= 2677 6
imp 2678 80
all 2679
imp 2680 80
imp 2681 177
spec 300 184 661
spec 2682 279 2683
subst 401 5 184 661 661
mp 2675 2684 2685
mp 283 2669 2686
= 184 51
= 1 5
refl 1
law 2690
subst 2689 1 0 661 2691
refl 51
law 2693
subst 2688 0 1 2692 2694
subst 267 184 51 2695 661
mp 2282 661 2696
intro 2697
mp 183 2687 2698
= 5 279
= 184 279
subst 2689 1 51 661 2691
subst 2701 51 1 2702 2348
subst 267 184 279 2703 661
mp 2700 661 2704
intro 2705
mp 312 2699 2706
mp 80 661 2707
intro 2708
gen 2709
mp 187 2668 2710
intro 2711
dne 2712
intro 2713
intro 2714
intro 2715
intro 2716
gen 2717
mp 408 2666 2718
intro 2719
imp 349 80
imp 317 80
spec 315 118 661
mp 364 2723 661
mp 2721 2724 661
mp 2722 2725 661
mp 80 661 2726
intro 2727
imp 318 80
imp 350 80
spec 315 103 661
mp 368 2731 661
mp 2729 2732 661
mp 2730 2733 661
mp 80 661 2734
intro 2735
= 223 1
subst 2737 51 103 2404 661
mp 369 661 2738
mp 80 661 2739
intro 2740
mp 2730 2736 2741
intro 2742
dne 2743
mp 80 661 2744
intro 2745
mp 317 661 661
mp 318 661 661
= 360 411
imp 2749 80
all 2750
imp 2751 80
imp 2752 350
+ 411 1
= 2754 223
imp 2755 80
all 2756
imp 2757 80
imp 2758 318
imp 2759 80
imp 2753 2760
imp 2761 80
+ 0 103
= 793 2763
imp 2764 80
imp 283 2765
imp 2766 80
imp 2767 311
imp 2762 2768
imp 349 2769
imp 483 2770
imp 449 317
imp 455 349
imp 2773 80
imp 2772 2774
imp 2775 80
= 285 460
imp 2777 80
imp 283 2778
imp 2779 80
imp 2780 311
imp 2776 2781
imp 413 2782
imp 412 2783
all 2784
imp 420 323
imp 426 330
imp 2787 80
imp 2786 2788
imp 2789 80
imp 2790 340
imp 482 2791
imp 499 2792
all 2793
all 2794
= 222 759
imp 2796 80
all 2797
imp 2798 80
imp 2799 323
= 765 118
imp 2801 80
all 2802
imp 2803 80
imp 2804 330
imp 2805 80
imp 2800 2806
imp 2807 80
imp 2808 340
imp 318 2809
imp 809 2810
all 2811
all 2812
all 2813
spec 347 118 661
spec 2814 103 2815
spec 2795 17 2816
spec 2785 5 2817
spec 2771 1 2818
mp 317 2819 661
mp 318 2820 661
mp 334 2821 661
mp 339 2822 661
mp 311 2748 2823
intro 2824
mp 378 2747 2825
intro 2826
mp 381 661 2827
mp 80 661 2828
intro 2829
mp 2729 2746 2830
intro 2831
dne 2832
mp 80 661 2833
intro 2834
mp 2722 2728 2835
intro 2836
dne 2837
mp 80 661 2838
intro 2839
mp 349 661 661
mp 350 661 661
imp 2767 182
imp 2762 2843
imp 317 2844
imp 413 2845
imp 2780 182
imp 2776 2847
imp 483 2848
imp 482 2849
all 2850
imp 2790 351
imp 412 2852
imp 524 2853
all 2854
all 2855
imp 2808 351
imp 350 2857
imp 862 2858
all 2859
all 2860
all 2861
spec 358 118 661
spec 2862 103 2863
spec 2856 17 2864
spec 2851 5 2865
spec 2846 1 2866
mp 349 2867 661
mp 350 2868 661
mp 334 2869 661
mp 339 2870 661
mp 182 2842 2871
intro 2872
mp 372 2841 2873
intro 2874
mp 375 661 2875
mp 80 661 2876
intro 2877
mp 2730 2736 2878
intro 2879
dne 2880
mp 80 661 2881
intro 2882
subst 2737 0 103 1952 661
mp 369 661 2884
mp 80 661 2885
intro 2886
mp 2729 2883 2887
intro 2888
dne 2889
mp 80 661 2890
intro 2891
mp 2721 2840 2892
intro 2893
dne 2894
intro 2895
mp 382 661 661
intro 2897
intro 2898
mp 384 661 2899
intro 2900
dne 2901
mp 382 2896 2902
intro 2903
mp 376 661 661
intro 2905
intro 2906
mp 384 661 2907
intro 2908
dne 2909
mp 376 2904 2910
intro 2911
mp 385 2912 661
intro 2913
intro 2914
intro 2915
intro 2916
intro 2917
intro 2918
gen 2919
gen 2920
gen 2921
gen 2922
gen 2923
mp 396 2720 2924
intro 2925
= 335 0
subst 1868 335 0 661 661
mp 289 1864 2928
mp 1798 2929 1930
mp 1788 2930 1934
intro 2931
dne 2932
intro 2933
subst 2019 0 17 1959 1895
mp 2927 2934 2935
intro 2936
mp 331 661 661
intro 2938
intro 2939
mp 333 661 2940
intro 2941
dne 2942
= 8 223
imp 2944 80
all 2945
imp 2946 80
subst 88 51 103 2404 2030
subst 2947 0 118 1945 2948
mp 329 2943 2949
mp 330 2937 2950
intro 2951
intro 2952
intro 2953
intro 2954
gen 2955
gen 2956
gen 2957
gen 2958
gen 2959
mp 359 2926 2960
intro 2961
= 335 51
subst 1868 335 51 661 661
mp 2084 2131 2964
mp 2080 2965 2146
mp 2070 2966 2150
intro 2967
dne 2968
intro 2969
subst 2003 51 17 2158 2138
mp 2963 2970 2971
intro 2972
mp 324 661 661
intro 2974
intro 2975
mp 333 661 2976
intro 2977
dne 2978
= 7 411
imp 2980 80
all 2981
imp 2982 80
subst 211 51 118 2216 1887
subst 2983 0 103 1952 2984
mp 322 2979 2985
mp 323 2973 2986
intro 2987
intro 2988
intro 2989
intro 2990
gen 2991
gen 2992
gen 2993
gen 2994
gen 2995
mp 348 2962 2996
intro 2997
spec 309 1 661
= 2671 279
imp 3000 80
all 3001
imp 3002 80
spec 2682 51 2683
subst 283 5 184 661 661
mp 3003 3004 3005
mp 305 2999 3006
mp 183 3007 2698
mp 80 661 3008
intro 3009
gen 3010
mp 187 2668 3011
intro 3012
dne 3013
intro 3014
intro 3015
intro 3016
gen 3017
mp 316 2998 3018
intro 3019
spec 297 1 661
spec 300 1 661
spec 299 0 3022
mp 305 3023 661
mp 296 3021 3024
mp 182 661 3025
intro 3026
intro 3027
gen 3028
mp 310 3020 3029
intro 3030
intro 3025
gen 3032
mp 307 3031 3033
intro 3034
+ 17 51
+ 3036 1
+ 5 51
= 3037 3038
imp 3039 80
all 3040
imp 3041 80
+ 118 5
+ 3043 1
= 3044 18
imp 3045 80
all 3046
imp 3047 80
= 119 17
imp 3049 80
all 3050
imp 3051 80
imp 3048 3052
all 3053
spec 157 5 661
spec 3054 1 3055
spec 155 51 3056
= 160 3038
imp 3058 80
all 3059
imp 3060 80
= 3037 159
imp 3062 80
all 3063
imp 3064 80
+ 103 51
+ 3066 1
= 3067 244
imp 3068 80
all 3069
imp 3070 80
= 245 5
imp 3072 80
all 3073
imp 3074 80
= 3067 5
imp 3076 80
all 3077
imp 3078 80
imp 3075 3079
imp 3071 3080
+ 118 51
+ 3082 1
= 3083 17
imp 3084 80
all 3085
imp 3086 80
= 3083 5
imp 3088 80
all 3089
imp 3090 80
imp 99 3091
imp 3087 3092
all 3093
spec 116 3038 661
spec 3094 6 3095
spec 3081 2139 3096
= 3038 6
= 3036 1
imp 3099 3079
spec 101 3038 661
spec 3100 6 3101
= 1 159
= 159 1
= 25 42
spec 15 5 661
spec 3105 51 3106
= 1 3036
+ 5 0
s 3109
+ 17 0
s 3111
= 3112 184
add0 5
law 3114
refl 3110
law 3116
subst 3113 3109 5 3115 3117
addS 5 0
law 3119
subst 3099 3110 6 3118 3120
refl 3038
law 3122
subst 3108 3038 6 3121 3123
subst 3104 3038 2375 3107 3124
refl 6
law 3126
subst 3103 6 2375 3125 3127
subst 3099 2375 6 3128 3107
mp 3098 3102 3129
mp 3065 3097 3130
= 7 3038
imp 3132 80
all 3133
imp 3134 80
= 245 159
imp 3136 80
all 3137
imp 3138 80
imp 177 3075
imp 3139 3140
= 222 17
imp 3142 80
all 3143
imp 3144 80
= 222 5
imp 3146 80
all 3147
imp 3148 80
imp 99 3149
imp 3145 3150
all 3151
spec 116 6 661
spec 3152 184 3153
spec 3141 2139 3154
mp 164 3155 661
= 184 2139
= 6 1
imp 3158 177
spec 101 184 661
spec 3159 2139 3160
= 1 3038
spec 15 1 661
spec 14 51 3163
refl 2139
law 3165
subst 3162 2139 207 3164 3166
= 3038 1
s 1896
= 3110 184
add0 1
law 3171
refl 3169
law 3173
subst 3170 1896 1 3172 3174
addS 1 0
law 3176
subst 3168 3169 184 3175 3177
subst 3162 2139 184 3178 3166
subst 3158 2139 207 3164 3179
subst 3158 207 2139 3167 3180
mp 3157 3161 3181
mp 3135 3156 3182
mp 3061 3131 3183
mp 3042 3057 3184
intro 3185
gen 3186
gen 3187
mp 301 3035 3188
intro 3189
spec 205 1 661
spec 204 0 3191
mp 296 3192 661
spec 88 1 661
mp 88 3193 3194
intro 3195
gen 3196
mp 298 3190 3197
intro 3198
mp 289 1864 661
mp 1798 3200 1930
mp 1788 3201 1934
intro 3202
dne 3203
intro 3204
gen 3205
gen 3206
mp 292 3199 3207
intro 3208
= 223 184
imp 3210 80
all 3211
= 207 223
imp 3213 80
all 3214
imp 3215 80
spec 212 118 661
= 207 244
imp 3218 80
all 3219
imp 3220 80
= 207 221
imp 3222 80
all 3223
imp 3224 80
imp 3149 211
imp 3225 3226
spec 1883 159 1884
spec 3227 118 3228
= 2 103
imp 3230 80
all 3231
imp 3232 80
= 207 6
imp 3234 80
all 3235
imp 3236 80
imp 88 3237
spec 166 0 661
spec 3238 17 3239
spec 88 17 661
mp 3233 3240 3241
mp 3221 3229 3242
mp 249 661 661
intro 3244
intro 3245
mp 254 661 3246
intro 3247
dne 3248
mp 249 3243 3249
mp 3216 3217 3250
= 118 17
imp 266 80
imp 3252 3253
imp 3254 80
= 222 6
imp 3256 80
all 3257
imp 3258 80
* 184 118
+ 3260 103
= 3261 411
imp 3262 80
imp 3259 3263
imp 3264 80
* 184 17
+ 3266 5
= 3267 411
imp 3268 80
imp 164 3269
imp 3270 80
= 104 223
imp 3272 80
all 3273
imp 3274 80
= 325 103
imp 3276 80
all 3277
imp 3278 80
= 2754 5
imp 3280 80
all 3281
imp 3282 80
= 8 411
imp 3284 80
all 3285
imp 3286 80
imp 3287 2737
imp 3283 3288
spec 205 118 661
spec 3289 17 3290
* 6 103
+ 3292 17
= 3293 409
+ 55 118
= 3295 409
= 8 118
imp 3297 80
all 3298
imp 3299 80
imp 3296 3300
imp 3294 3301
imp 3139 3302
= 222 244
imp 3304 80
all 3305
imp 3306 80
* 159 5
+ 3308 103
= 3309 416
* 159 1
+ 3311 223
= 3312 416
imp 3313 195
imp 3310 3314
imp 3307 3315
all 3316
= 360 221
imp 3318 80
all 3319
imp 3320 80
* 244 5
+ 3322 118
= 3323 759
* 244 1
+ 3325 17
= 3326 759
imp 3327 195
imp 3324 3328
imp 3321 3329
all 3330
all 3331
= 230 812
= 233 812
imp 3334 195
imp 3333 3335
imp 228 3336
all 3337
all 3338
all 3339
= 230 865
= 233 865
imp 3342 195
imp 3341 3343
imp 228 3344
all 3345
all 3346
all 3347
all 3348
spec 242 411 661
spec 3349 1 3350
spec 3340 5 3351
spec 3332 103 3352
spec 3317 17 3353
spec 3303 118 3354
mp 164 3355 661
mp 3268 3356 661
mp 3262 3357 661
mp 3279 3291 3358
= 360 159
imp 3360 80
all 3361
imp 3362 80
* 6 223
+ 3364 118
= 3365 409
+ 55 17
= 3367 409
imp 3368 3287
imp 3366 3369
imp 3363 3370
= 432 244
imp 3372 80
all 3373
imp 3374 80
+ 3308 223
= 3376 416
+ 3311 103
= 3378 416
imp 3379 195
imp 3377 3380
imp 3375 3381
all 3382
= 415 221
imp 3384 80
all 3385
imp 3386 80
+ 3322 411
= 3388 759
imp 3389 3328
imp 3387 3390
all 3391
all 3392
spec 3340 103 3351
spec 3393 5 3394
spec 3383 118 3395
spec 3371 17 3396
mp 3259 3397 661
mp 3262 3398 661
mp 3268 3399 661
mp 3275 3359 3400
mp 3252 661 3401
+ 3260 5
= 3261 3403
+ 1 118
= 3405 42
imp 3406 3252
+ 1 223
= 3408 13
= 223 5
imp 3409 3410
all 3411
spec 46 103 661
spec 3412 5 3413
spec 3407 3260 3414
= 3365 1
= 3293 3367
subst 1942 118 17 3401 1944
refl 3267
law 3419
subst 3417 17 118 3418 3420
= 1 3293
subst 3422 3267 411 661 3420
subst 744 3267 3403 3421 3423
subst 3416 411 3403 3424 661
mp 3404 3415 3425
mp 266 3402 3426
intro 3427
intro 3428
mp 3268 661 661
intro 3430
intro 3431
mp 3270 661 3432
intro 3433
dne 3434
mp 3268 3429 3435
intro 3436
mp 164 661 661
intro 3438
intro 3439
mp 3270 661 3440
intro 3441
dne 3442
mp 164 3437 3443
intro 3444
* 1 103
+ 3446 17
= 3447 409
imp 3448 80
imp 3075 3449
imp 3450 80
subst 3451 223 184 661 661
mp 3271 3445 3452
intro 3453
mp 3262 661 661
intro 3455
intro 3456
mp 3264 661 3457
intro 3458
dne 3459
mp 3262 3454 3460
intro 3461
mp 3259 661 661
intro 3463
intro 3464
mp 3264 661 3465
intro 3466
dne 3467
mp 3259 3462 3468
intro 3469
= 360 5
imp 3471 80
all 3472
imp 3473 80
* 1 223
+ 3475 118
= 3476 409
imp 3477 80
imp 3474 3478
imp 3479 80
subst 3480 223 184 661 661
mp 3265 3470 3481
mp 3255 661 3482
intro 3483
gen 3484
mp 3212 3251 3485
intro 3486
dne 3487
intro 3488
intro 3489
gen 3490
gen 3491
gen 3492
gen 3493
gen 3494
gen 3495
mp 278 3209 3496
intro 3497
* 224 17
+ 3499 118
s 3500
+ 3501 1
= 3502 3500
imp 3503 80
all 3504
imp 3505 80
spec 172 230 661
* 224 5
+ 3508 103
+ 3509 1
= 3510 3500
imp 3511 80
all 3512
imp 3513 80
= 3502 3509
imp 3515 80
all 3516
imp 3517 80
* 431 103
+ 3519 223
s 3520
+ 3521 1
* 431 17
+ 3523 118
= 3522 3524
imp 3525 80
all 3526
imp 3527 80
+ 3524 1
= 3529 5
imp 3530 80
all 3531
imp 3532 80
= 3522 5
imp 3534 80
all 3535
imp 3536 80
imp 3533 3537
imp 3528 3538
* 414 118
+ 3540 411
s 3541
+ 3542 1
= 3543 17
imp 3544 80
all 3545
imp 3546 80
= 3543 5
imp 3548 80
all 3549
imp 3550 80
imp 99 3551
imp 3547 3552
all 3553
s 230
spec 116 3555 661
spec 3554 233 3556
spec 3539 230 3557
+ 3499 224
+ 3559 1
= 3560 3509
imp 3561 80
all 3562
imp 3563 80
= 3502 3559
imp 3565 80
all 3566
imp 3567 80
+ 3519 431
= 3522 3569
imp 3570 80
all 3571
imp 3572 80
+ 3569 1
= 3574 5
imp 3575 80
all 3576
imp 3577 80
imp 3578 3537
imp 3573 3579
+ 229 221
spec 3554 3581 3556
spec 3580 233 3582
+ 3499 221
+ 3584 1
= 3585 3559
imp 3586 80
all 3587
imp 3588 80
= 3502 3584
imp 3590 80
all 3591
imp 3592 80
+ 3519 224
= 3522 3594
imp 3595 80
all 3596
imp 3597 80
+ 3594 1
= 3599 5
imp 3600 80
all 3601
imp 3602 80
imp 3603 3537
imp 3598 3604
+ 229 244
spec 3554 3606 3556
spec 3605 3581 3607
= 3555 3606
= 3501 1
imp 3610 3537
spec 101 3555 661
spec 3611 3606 3612
= 1 3584
addS 229 103
law 3615
refl 3606
law 3617
subst 3614 3606 3555 3616 3618
mp 3609 3613 3619
mp 3593 3608 3620
+ 3499 1
= 3622 3499
imp 3623 80
all 3624
imp 3625 80
+ 3519 1
= 3627 3519
imp 3628 80
all 3629
imp 3630 80
+ 3519 5
= 3599 3632
imp 3633 80
all 3634
imp 3635 80
imp 3474 3636
imp 3631 3637
+ 3540 1
= 3639 3540
imp 3640 80
all 3641
imp 3642 80
+ 3540 17
+ 3644 1
+ 3540 5
= 3645 3646
imp 3647 80
all 3648
imp 3649 80
imp 99 3650
imp 3643 3651
all 3652
* 547 223
+ 3654 1
= 3655 103
imp 3656 80
all 3657
imp 3658 80
+ 3654 17
+ 3660 1
= 3661 126
imp 3662 80
all 3663
imp 3664 80
imp 99 3665
imp 3659 3666
all 3667
all 3668
spec 135 229 661
spec 3669 229 3670
spec 3653 244 3671
spec 3638 221 3672
spec 83 229 661
mp 3626 3673 3674
mp 228 3675 661
mp 3589 3621 3676
mp 3568 3583 3677
+ 3508 1
= 3679 3509
imp 3680 80
all 3681
imp 3682 80
= 3560 3508
imp 3684 80
all 3685
imp 3686 80
= 3574 3523
imp 3688 80
all 3689
imp 3690 80
+ 3523 1
= 3692 5
imp 3693 80
all 3694
imp 3695 80
imp 3696 3578
imp 3691 3697
+ 3540 414
+ 3699 1
= 3700 17
imp 3701 80
all 3702
imp 3703 80
= 3700 5
imp 3705 80
all 3706
imp 3707 80
imp 99 3708
imp 3704 3709
all 3710
spec 116 3581 661
spec 3711 232 3712
spec 3698 233 3713
* 224 159
+ 3715 1
= 3716 3508
imp 3717 80
all 3718
imp 3719 80
= 3560 3715
imp 3721 80
all 3722
imp 3723 80
* 431 244
= 3574 3725
imp 3726 80
all 3727
imp 3728 80
+ 3725 1
= 3730 5
imp 3731 80
all 3732
imp 3733 80
imp 3734 3578
imp 3729 3735
* 221 6
spec 3711 3737 3712
spec 3736 232 3738
= 3581 3737
= 3559 1
imp 3741 3578
spec 101 3581 661
spec 3742 3737 3743
= 1 3715
mulS 221 5
law 3746
refl 3737
law 3748
subst 3745 3737 3581 3747 3749
mp 3740 3744 3750
mp 3724 3739 3751
= 360 224
imp 3753 80
all 3754
imp 3755 80
= 432 431
imp 3757 80
all 3758
imp 3759 80
* 431 5
= 3730 3761
imp 3762 80
all 3763
imp 3764 80
imp 3075 3765
imp 3760 3766
= 415 414
imp 3768 80
all 3769
imp 3770 80
* 414 17
+ 3772 1
* 414 5
= 3773 3774
imp 3775 80
all 3776
imp 3777 80
imp 99 3778
imp 3771 3779
all 3780
= 548 103
imp 3782 80
all 3783
imp 3784 80
* 547 17
+ 3786 1
= 3787 139
imp 3788 80
all 3789
imp 3790 80
imp 99 3791
imp 3785 3792
all 3793
all 3794
spec 148 221 661
spec 3795 221 3796
spec 3781 6 3797
spec 3767 1 3798
spec 83 221 661
mp 3756 3799 3800
mp 177 3801 661
mp 3720 3752 3802
mp 3687 3714 3803
= 233 233
spec 3681 17 661
refl 233
law 3807
mp 3805 3806 3808
intro 3809
mp 3683 3804 3810
mp 3564 3678 3811
mp 3518 3558 3812
= 233 230
= 3509 1
imp 3815 3533
spec 101 233 661
spec 3816 230 3817
= 1 3500
refl 230
law 3820
subst 3819 230 223 661 3821
subst 3815 223 230 3822 661
mp 3814 3818 3823
mp 3514 3813 3824
mp 3506 3507 3825
intro 3826
imp 195 80
spec 219 1 661
spec 218 5 3829
mp 3828 3830 661
mp 177 3827 3831
intro 3832
dne 3833
intro 3834
intro 3835
intro 3836
gen 3837
gen 3838
gen 3839
gen 3840
gen 3841
gen 3842
mp 243 3498 3843
intro 3844
imp 2689 80
spec 201 1 661
spec 200 5 3847
imp 112 80
= 8 103
imp 3850 80
all 3851
imp 3852 80
imp 3849 3853
spec 197 5 661
spec 3854 1 3855
mp 191 3856 661
mp 195 3848 3857
imp 267 112
spec 101 5 661
spec 3859 1 3860
subst 2689 1 5 661 2691
mp 95 3861 3862
mp 99 661 3863
intro 3864
mp 3846 3858 3865
intro 3866
gen 3867
gen 3868
mp 220 3845 3869
intro 3870
= 0 1
imp 3872 80
imp 211 3873
spec 180 0 661
spec 3874 1 3875
mp 211 3876 661
mp 3872 3877 2692
intro 3878
mp 183 2667 3879
intro 3880
gen 3881
mp 213 3871 3882
intro 3883
= 160 17
imp 3885 80
all 3886
imp 3887 80
spec 172 5 661
= 245 17
imp 3890 80
all 3891
imp 3892 80
imp 99 3075
imp 3893 3894
spec 3152 1 3153
spec 3895 5 3896
imp 268 3075
imp 112 3898
spec 201 5 661
spec 3899 1 3900
mp 99 3901 661
mp 178 3902 661
mp 177 3897 3903
mp 195 3904 661
mp 3888 3889 3905
intro 3906
dne 3907
intro 3908
intro 3909
gen 3910
gen 3911
mp 206 3884 3912
intro 3913
= 222 103
imp 3915 80
all 3916
imp 3917 80
spec 3916 1 661
+ 221 5
= 3920 1
= 1 124
refl 126
law 3923
subst 3922 126 17 661 3924
subst 1956 17 126 3925 1958
= 3920 119
= 1 17
refl 5
law 3929
subst 3928 5 184 661 3930
+ 1 103
+ 51 3932
+ 103 184
+ 118 6
= 1 3935
= 3935 1
+ 103 207
+ 118 2375
= 3939 1
+ 51 104
+ 51 3043
= 3942 207
= 119 3405
spec 15 103 661
spec 3944 1 3945
refl 3941
law 3947
subst 3943 104 3932 3946 3948
+ 118 207
+ 51 119
= 3950 3951
+ 223 8
+ 5 325
= 3953 3954
all 3955
spec 34 103 661
spec 3956 51 3957
spec 3952 1 3958
subst 3940 3941 3933 3949 3959
= 3935 119
refl 3934
law 3962
subst 3961 184 207 3180 3963
subst 3937 3938 3933 3960 3964
subst 3936 3934 3933 3965 3963
+ 51 103
+ 3967 1
+ 51 118
+ 3969 5
= 3970 1
+ 3969 1
= 3972 3951
spec 2584 103 2585
spec 3973 1 3974
subst 3971 3941 3933 3949 3975
= 3920 13
= 221 1
spec 3944 51 3945
= 1 3082
= 3082 1
+ 103 0
s 3982
+ 118 0
s 3984
= 3985 184
add0 103
law 3987
refl 3983
law 3989
subst 3986 3982 103 3988 3990
addS 103 0
law 3992
subst 3981 3983 244 3991 3993
refl 3066
law 3995
subst 3980 3066 244 3994 3996
subst 3978 3066 3967 3979 3997
refl 245
law 3999
subst 3977 244 3967 3998 4000
subst 3921 3968 3933 3976 4001
subst 3921 3933 3934 3966 4002
subst 3927 184 5 3931 4003
subst 3921 126 17 3926 4004
mp 3890 3919 4005
intro 4006
mp 3918 661 4007
intro 4008
gen 4009
mp 187 2668 4010
intro 4011
dne 4012
mp 3893 661 4013
intro 4014
= 103 1
= 103 104
= 1 3982
add0 17
law 4019
refl 3111
law 4021
subst 4018 3111 17 4020 4022
subst 4017 0 1 2692 4023
subst 4016 25 5 661 4024
mp 37 661 4025
intro 4026
dne 4027
mp 3893 661 4028
intro 4029
mp 183 4015 4030
intro 4031
dne 4032
mp 3893 661 4033
intro 4034
gen 4035
mp 98 661 4036
intro 4037
dne 4038
intro 4039
intro 4040
gen 4041
gen 4042
mp 202 3914 4043
intro 4044
imp 177 80
= 8 159
imp 4047 80
all 4048
imp 4049 80
imp 4046 4050
all 4051
imp 197 4052
all 4053
imp 88 80
imp 4055 296
all 4056
ind 197
mp 88 661 3194
intro 4059
dne 4060
intro 4061
gen 4062
mp 4057 4058 4063
= 25 244
imp 4065 80
all 4066
imp 4067 80
= 8 221
imp 4069 80
all 4070
imp 4071 80
spec 166 1 661
spec 165 17 4073
= 119 5
imp 4075 80
all 4076
imp 4077 80
imp 4078 80
imp 4079 3300
spec 4080 1 661
imp 4078 3259
spec 166 17 661
spec 4082 1 4083
mp 112 4084 661
subst 3149 184 5 3931 4085
mp 3893 661 4086
intro 4087
mp 3849 4081 4088
mp 3853 4074 4089
subst 4072 184 5 3931 4090
mp 4068 661 4091
intro 4092
gen 4093
mp 187 2668 4094
intro 4095
dne 4096
mp 4050 661 4097
intro 4098
= 8 244
imp 4100 80
all 4101
imp 4102 80
spec 88 6 661
subst 4103 0 1 2692 4104
mp 4050 661 4105
intro 4106
mp 183 4099 4107
intro 4108
dne 4109
intro 4110
gen 4111
intro 4112
gen 4113
mp 4054 4064 4114
mp 198 4045 4115
intro 4116
= 184 0
imp 4118 80
= 6 184
imp 4120 80
all 4121
imp 4122 80
imp 4119 4123
imp 189 4124
all 4125
= 0 0
imp 4127 80
= 0 184
imp 4129 80
all 4130
imp 4131 80
imp 4128 4132
ind 189
refl 0
law 4135
mp 4127 661 4136
intro 4137
dne 4138
intro 4139
mp 4133 4134 4140
= 184 184
spec 4121 1 661
refl 184
law 4144
mp 4142 4143 4145
intro 4146
intro 4147
intro 4148
gen 4149
mp 4126 4141 4150
mp 190 4117 4151
intro 4152
mp 177 3897 661
spec 101 1 661
spec 100 5 4155
subst 3928 5 1 661 3930
mp 2689 4156 4157
mp 195 4154 4158
mp 3888 3889 4159
intro 4160
intro 4161
gen 4162
gen 4163
mp 181 4153 4164
intro 4165
nz 1
law 4167
+ 5 184
= 4169 3109
+ 1 6
= 4171 1896
= 6 0
imp 4172 4173
+ 1 159
= 4175 13
= 159 5
imp 4176 4177
all 4178
spec 46 184 661
spec 4179 0 4180
spec 4174 5 4181
+ 17 6
= 4183 1
+ 159 5
= 4185 1
= 1 3111
refl 3109
law 4188
subst 4187 3109 5 3115 4189
subst 4186 5 3109 4190 661
+ 51 13
= 1 4185
+ 51 17
+ 4194 5
= 4195 1
+ 51 18
= 4197 207
spec 3105 1 3106
refl 2582
law 4200
subst 4198 8 13 4199 4201
+ 4194 1
+ 51 25
= 4203 4204
spec 2584 5 2585
spec 4205 1 4206
subst 4196 2582 4192 4202 4207
= 4185 13
refl 7
law 4210
subst 4209 6 2375 3125 4211
subst 4186 2581 4192 4208 4212
subst 4193 7 4192 4213 4211
+ 5 207
+ 17 2375
= 4216 1
+ 17 207
= 4218 4204
+ 103 8
+ 5 104
= 4220 4221
all 4222
spec 34 5 661
spec 4223 51 4224
spec 4219 1 4225
subst 4217 2582 4192 4202 4226
= 4183 25
refl 4169
law 4229
subst 4228 184 207 3180 4230
subst 4184 4215 4192 4227 4231
subst 4184 4192 7 4214 4232
subst 4184 7 3109 4191 4233
mp 4170 4182 4234
mp 4118 4168 4235
mp 80 661 4236
intro 4237
gen 4238
mp 170 661 4239
intro 4240
dne 4241
intro 4242
gen 4243
mp 173 4166 4244
intro 4245
spec 3137 1 661
+ 244 5
= 4248 184
= 1 126
refl 25
law 4251
subst 4250 25 5 661 4252
subst 3928 5 25 4253 3930
= 4248 1
+ 51 42
s 25
s 126
= 1 4258
= 4258 1
+ 42 51
+ 5 103
+ 4262 51
= 4263 1
+ 1 4194
= 4215 2582
spec 34 1 661
spec 33 51 4267
spec 4266 17 4268
+ 1 3036
+ 5 3066
= 4271 8
= 104 3932
spec 15 17 661
spec 4273 51 4274
refl 4270
law 4276
subst 4272 3036 4194 4275 4277
+ 4262 1
= 4279 4221
spec 23 1 661
spec 22 17 4281
spec 4280 51 4282
subst 4264 4270 4265 4278 4283
subst 4264 4265 4256 4269 4284
s 42
= 1 4263
+ 42 0
s 4288
+ 4262 0
s 4290
= 4291 184
add0 42
law 4293
refl 4289
law 4295
subst 4292 4288 42 4294 4296
addS 42 0
law 4298
subst 4264 4289 4286 4297 4299
refl 4261
law 4301
subst 4287 4261 4286 4300 4302
= 4258 184
spec 4273 1 4274
refl 4257
law 4306
subst 4304 25 42 4305 4307
subst 4260 4286 4261 4303 4308
subst 4260 4261 4256 4285 4309
subst 4259 4257 4256 4310 4307
+ 3967 5
= 4312 1
+ 51 126
= 4314 207
refl 4204
law 4316
subst 4315 25 42 4305 4317
= 3968 3941
spec 2584 17 2585
spec 4319 1 4320
subst 4313 4204 4256 4318 4321
= 4248 13
= 244 1
= 1 3066
= 3066 1
= 3983 184
refl 3112
law 4328
subst 4327 3111 17 4020 4329
addS 17 0
law 4331
subst 4326 3112 159 4330 4332
refl 3036
law 4334
subst 4325 3036 159 4333 4335
subst 4324 3036 4194 4275 4336
refl 160
law 4338
subst 4323 159 4194 4337 4339
subst 4255 4203 4256 4322 4340
subst 4255 4256 4257 4311 4341
subst 4249 25 5 4254 4342
mp 161 4247 4343
intro 4344
mp 3139 661 4345
intro 4346
gen 4347
mp 98 661 4348
intro 4349
dne 4350
intro 4351
gen 4352
gen 4353
mp 167 4246 4354
intro 4355
spec 121 1 661
+ 104 5
= 4358 18
= 3044 104
= 3043 103
imp 4360 4361
+ 223 17
+ 4363 1
= 4364 8
= 4363 5
imp 4365 4366
all 4367
spec 40 104 661
spec 4368 17 4369
spec 4362 5 4370
+ 3043 17
= 4372 1
+ 1 4262
+ 124 5
= 1 4375
= 4375 1
+ 17 118
+ 4378 5
= 4379 1
+ 5 3932
spec 4223 1 4224
spec 32 103 4382
+ 17 3043
= 4384 25
refl 4221
law 4386
subst 4385 104 3932 3946 4387
+ 4378 1
+ 17 119
= 4389 4390
= 150 4220
all 4392
spec 23 5 661
spec 4393 103 4394
spec 4391 1 4395
subst 4380 4221 4381 4388 4396
subst 4380 4381 4374 4383 4397
= 4375 13
spec 3944 5 3945
refl 150
law 4401
subst 4399 126 4262 4400 4402
subst 4377 4279 4374 4398 4403
subst 4376 150 4374 4404 4402
+ 3932 5
+ 5 118
+ 4407 17
= 4408 1
+ 1 126
+ 5 124
= 4411 8
refl 4410
law 4413
subst 4412 126 4262 4400 4414
+ 4407 1
+ 5 119
= 4416 4417
spec 22 103 4281
spec 4418 5 4419
subst 4409 4410 4374 4415 4420
= 4372 42
refl 4358
law 4423
subst 4422 104 3932 3946 4424
subst 4373 4406 4374 4421 4425
subst 4373 4374 150 4405 4426
subst 4373 150 18 661 4427
mp 4359 4371 4428
mp 105 4357 4429
intro 4430
mp 123 661 4431
intro 4432
gen 4433
mp 153 661 4434
intro 4435
dne 4436
intro 4437
gen 4438
gen 4439
gen 4440
mp 158 4356 4441
intro 4442
* 223 103
+ 4444 1
= 4445 137
imp 4446 80
all 4447
imp 4448 80
* 411 118
+ 4450 1
= 4451 4444
imp 4452 80
all 4453
imp 4454 80
* 5 103
* 118 1
+ 4456 4457
+ 4444 4458
= 4459 137
spec 4453 4458 661
* 17 118
+ 4462 61
+ 4450 4463
= 4464 3446
+ 223 5
+ 411 17
= 1 4467
refl 4466
law 4469
subst 4468 4466 118 661 4470
subst 1942 118 4466 4471 1944
* 4467 5
+ 4462 4473
+ 4450 4474
* 4467 1
= 4475 4476
= 1 3043
refl 104
law 4479
subst 4478 104 17 661 4480
subst 1956 17 104 4481 1958
= 4475 1
* 103 223
+ 4456 4484
+ 3475 4485
+ 61 4486
* 4466 104
* 4467 3043
= 1 4489
= 4489 1
+ 5 223
* 4492 3932
+ 17 411
* 4494 4407
= 4495 1
+ 61 4456
+ 3475 4484
+ 4497 4498
* 5 17
+ 4500 4462
* 5 411
* 118 411
+ 4502 4503
+ 4501 4504
= 4505 1
+ 4456 4498
+ 61 4507
+ 4462 4504
+ 4500 4509
+ 4500 1
= 4510 4511
+ 4502 1
+ 4462 4513
+ 4462 1
+ 4502 4515
= 4514 4516
+ 4484 8
+ 4484 1
+ 5 4519
= 4518 4520
all 4521
spec 34 4456 661
spec 4522 3475 4523
spec 4517 4484 4524
refl 4508
law 4526
subst 4512 4507 4486 4525 4527
+ 4501 1
+ 4500 4515
= 4529 4530
* 17 103
+ 4532 5
+ 4533 1
+ 4532 8
= 4534 4535
all 4536
spec 23 61 661
spec 4537 4456 4538
spec 4531 4498 4539
subst 4506 4508 4487 4528 4540
* 5 3932
* 223 3932
+ 4542 4543
* 17 4407
* 411 4407
+ 4545 4546
= 4547 1
+ 4497 4543
+ 4501 4546
= 4550 4529
= 4546 1
* 223 1
+ 4553 4444
* 411 5
+ 4555 4450
= 4556 1
+ 3475 4444
+ 4502 4450
= 4559 4513
* 411 1
* 1 411
= 4561 4562
spec 63 223 661
spec 4563 103 4564
refl 4558
law 4566
subst 4560 4444 4484 4565 4567
+ 1 4450
= 4556 4569
spec 4563 1 4564
refl 4554
law 4572
subst 4570 4553 3475 4571 4573
subst 4557 4558 4498 4568 4574
* 411 8
+ 4555 4561
= 4576 4577
* 409 8
* 409 5
* 409 1
+ 4580 4581
= 4579 4582
all 4583
spec 71 223 661
spec 4584 1 4585
spec 4578 103 4586
subst 4552 4554 4498 4575 4587
refl 4549
law 4589
subst 4551 4543 4498 4588 4590
+ 1 4546
= 4547 4592
= 4545 1
+ 56 4456
+ 66 4462
+ 1 4462
= 4596 4597
* 1 17
= 67 4599
spec 63 5 661
spec 4600 1 4601
refl 4595
law 4603
subst 4598 56 61 4602 4604
* 103 8
* 103 1
+ 139 4607
= 4606 4608
all 4609
spec 71 5 661
spec 4610 1 4611
spec 69 103 4612
subst 4594 4595 4497 4605 4613
refl 4544
law 4615
subst 4593 4542 4497 4614 4616
subst 4548 4549 4499 4591 4617
* 4494 1
+ 67 4561
= 4619 4620
* 126 1
+ 4607 56
= 4622 4623
all 4624
spec 77 5 661
spec 4625 223 4626
spec 4621 3932 4627
subst 4496 4544 4499 4618 4628
subst 4496 4499 4487 4541 4629
* 4492 104
* 4494 3043
= 4632 4619
refl 4631
law 4634
subst 4633 104 3932 3946 4635
* 1 3043
= 4489 4637
+ 1 411
= 2754 4639
spec 15 223 661
spec 4640 5 4641
refl 4488
law 4643
subst 4638 4466 4492 4642 4644
subst 4491 4631 4493 4636 4645
subst 4491 4493 4487 4630 4646
subst 4490 4488 4487 4647 4644
+ 3475 4456
+ 61 4649
+ 4484 4650
+ 4502 4462
+ 4500 4652
+ 4503 4653
= 4654 1
+ 4484 4649
+ 61 4656
+ 4503 4652
+ 4500 4658
= 4659 4511
= 4658 1
+ 4484 4456
+ 3475 4662
+ 4503 4462
+ 4502 4664
= 4665 4513
+ 4503 1
+ 1 4503
= 4667 4668
spec 15 4484 661
spec 4669 4456 4670
refl 4663
law 4672
subst 4666 4662 4485 4671 4673
+ 4503 4513
+ 4502 4667
= 4675 4676
* 223 409
+ 4678 8
+ 4678 1
+ 5 4680
= 4679 4681
all 4682
spec 34 4484 661
spec 4683 3475 4684
spec 4677 4456 4685
subst 4661 4663 4486 4674 4686
refl 4657
law 4688
subst 4660 4656 4486 4687 4689
+ 4503 4511
+ 4500 4667
= 4691 4692
spec 4683 61 4684
spec 4693 4649 4694
subst 4655 4657 4487 4690 4695
* 4466 1
+ 4456 4697
+ 4484 4698
+ 4503 4474
= 4700 4667
= 4474 1
+ 61 3475
+ 4456 4703
+ 4500 4502
+ 4462 4705
= 4706 1
+ 4456 3475
+ 61 4708
+ 4462 4502
+ 4500 4710
= 4711 4511
= 4515 4597
spec 15 4456 661
spec 4713 3475 4714
refl 4709
law 4716
subst 4712 4708 4649 4715 4717
+ 4462 4511
= 4719 4530
spec 4522 61 4523
spec 4720 3475 4721
subst 4707 4709 4650 4718 4722
= 4474 4515
= 4473 1
* 4492 1
* 4494 5
= 4727 1
+ 56 4553
+ 66 4555
= 4730 1
+ 61 4553
+ 4500 4555
= 4733 4511
refl 4732
law 4735
subst 4734 4553 3475 4571 4736
+ 1 4555
= 4730 4738
refl 4729
law 4740
subst 4739 56 61 4602 4741
subst 4731 4732 4703 4737 4742
spec 4621 1 4627
subst 4728 4729 4703 4743 4744
= 4473 61
refl 4697
law 4747
subst 4746 4466 4492 4642 4748
subst 4725 4726 4703 4745 4749
refl 4698
law 4751
subst 4724 4697 4703 4750 4752
subst 4702 4704 4650 4723 4753
refl 4699
law 4755
subst 4701 4698 4650 4754 4756
+ 1 4474
= 4475 4758
+ 4444 4698
refl 4760
law 4761
subst 4759 4444 4484 4565 4762
subst 4483 4699 4651 4757 4763
subst 4483 4651 4487 4696 4764
subst 4483 4487 4488 4648 4765
subst 4477 104 17 4482 4766
subst 4465 4466 118 4472 4767
mp 4460 4461 4768
intro 4769
mp 4455 661 4770
intro 4771
gen 4772
mp 107 661 4773
intro 4774
dne 4775
mp 4449 661 4776
intro 4777
gen 4778
mp 122 661 4779
intro 4780
dne 4781
intro 4782
intro 4783
gen 4784
gen 4785
gen 4786
gen 4787
mp 149 4443 4788
intro 4789
+ 223 103
+ 4791 1
= 4792 124
imp 4793 80
all 4794
imp 4795 80
+ 411 118
+ 4797 1
= 4798 4791
imp 4799 80
all 4800
imp 4801 80
+ 4791 8
= 4803 124
spec 4800 8 661
+ 4797 18
= 4806 3932
+ 4467 1
= 4806 4808
= 4806 1
+ 103 223
+ 5 4811
+ 1 4812
+ 4466 104
+ 4467 3043
= 1 4815
= 4815 1
+ 4492 3932
+ 4494 4407
= 4819 1
+ 1 4811
+ 5 4821
spec 32 4811 4382
+ 223 3932
+ 5 4824
+ 411 4407
+ 17 4826
= 4827 25
= 4826 1
+ 1 4791
+ 5 4797
= 4831 8
spec 4640 103 4641
refl 4830
law 4834
subst 4832 4791 4811 4833 4835
+ 411 8
+ 5 2754
= 4837 4838
+ 409 8
+ 5 451
= 4840 4841
all 4842
spec 34 223 661
spec 4843 1 4844
spec 4839 103 4845
subst 4829 4830 4821 4836 4846
refl 4825
law 4848
subst 4828 4824 4821 4847 4849
+ 4494 1
+ 17 2754
= 4851 4852
spec 4393 223 4394
spec 4853 3932 4854
subst 4820 4825 4822 4850 4855
subst 4820 4822 4813 4823 4856
+ 4492 104
+ 4494 3043
= 4859 4851
refl 4858
law 4861
subst 4860 104 3932 3946 4862
+ 1 3043
= 4815 4864
refl 4814
law 4866
subst 4865 4466 4492 4642 4867
subst 4817 4858 4818 4863 4868
subst 4817 4818 4813 4857 4869
subst 4816 4814 4813 4870 4867
+ 4811 13
+ 118 411
+ 5 17
+ 4873 4874
= 4875 1
+ 1 4492
+ 103 4877
+ 5 4494
+ 118 4879
= 4880 1
+ 103 4492
+ 1 4882
+ 118 4494
+ 5 4884
= 4885 8
+ 118 25
= 4887 4390
spec 3956 5 3957
spec 4888 223 4889
refl 4883
law 4891
subst 4886 4882 4812 4890 4892
+ 118 8
= 4894 4417
spec 3956 1 3957
spec 4895 4492 4896
subst 4881 4883 4813 4893 4897
+ 223 13
+ 103 4899
+ 411 4874
+ 118 4901
= 4902 119
= 4901 1
+ 1 4466
+ 5 4467
= 4906 8
refl 4905
law 4908
subst 4907 4466 4492 4642 4909
spec 4839 5 4845
subst 4904 4905 4877 4910 4911
refl 4900
law 4913
subst 4903 4899 4877 4912 4914
+ 4873 1
+ 118 2754
= 4916 4917
+ 4466 1
= 4919 3953
all 4920
spec 23 103 661
spec 4921 223 4922
spec 4918 13 4923
subst 4876 4900 4878 4915 4924
subst 4876 4878 4813 4898 4925
+ 4811 8
+ 4873 18
= 4928 4916
refl 4927
law 4930
subst 4929 8 13 4199 4931
+ 1 18
= 4806 4933
refl 4803
law 4935
subst 4934 4791 4811 4833 4936
subst 4810 4927 4872 4932 4937
subst 4810 4872 4813 4926 4938
subst 4810 4813 4814 4871 4939
subst 4809 104 17 4482 4940
subst 4807 4466 118 4472 4941
mp 4804 4805 4942
intro 4943
mp 4802 661 4944
intro 4945
gen 4946
mp 107 661 4947
intro 4948
dne 4949
mp 4796 661 4950
intro 4951
gen 4952
mp 122 661 4953
intro 4954
dne 4955
intro 4956
intro 4957
gen 4958
gen 4959
gen 4960
gen 4961
mp 136 4790 4962
intro 4963
= 4894 17
spec 3277 8 661
+ 223 18
= 4967 1
= 4967 13
= 1 4363
refl 3043
law 4971
subst 4970 3043 103 661 4972
subst 1949 103 3043 4973 1951
+ 1 4407
+ 4363 5
= 1 4976
= 4976 1
+ 17 223
+ 4979 5
= 4980 1
+ 5 3405
spec 32 118 4382
+ 17 4466
= 4984 25
= 325 3408
spec 15 118 661
spec 4986 1 4987
refl 4417
law 4989
subst 4985 119 3405 4988 4990
+ 4979 1
+ 17 325
= 4992 4993
spec 4393 118 4394
spec 4994 1 4995
subst 4981 4417 4982 4991 4996
subst 4981 4982 4975 4983 4997
= 4976 13
spec 4986 5 4987
refl 3044
law 5001
subst 4999 3043 4407 5000 5002
subst 4978 4416 4975 4998 5003
subst 4977 3044 4975 5004 5002
+ 118 13
+ 223 4874
= 5007 1
+ 5 4363
= 5009 8
refl 4864
law 5011
subst 5010 3043 4407 5000 5012
all 4839
spec 34 118 661
spec 5014 1 5015
spec 3955 5 5016
subst 5008 4864 4975 5013 5017
= 4967 325
refl 4894
law 5020
subst 5019 8 13 4199 5021
subst 4968 5006 4975 5018 5022
subst 4968 4975 3044 5005 5023
subst 4969 3043 103 4974 5024
subst 4968 104 17 4482 5025
mp 4965 4966 5026
intro 5027
mp 3279 661 5028
intro 5029
gen 5030
mp 107 661 5031
intro 5032
dne 5033
mp 3052 661 5034
intro 5035
gen 5036
mp 107 661 5037
intro 5038
dne 5039
intro 5040
intro 5041
gen 5042
gen 5043
gen 5044
mp 117 4964 5045
intro 5046
= 3109 1
spec 97 0 661
= 3111 1
subst 5050 5 1 661 3115
mp 5048 5049 5051
intro 5052
intro 5053
gen 5054
gen 5055
mp 102 5047 5056
intro 5057
= 2139 184
spec 91 51 661
= 1 6
subst 5061 184 207 3180 4145
subst 3168 207 184 5062 3164
mp 5059 5060 5063
intro 5064
gen 5065
mp 94 5058 5066
intro 5067
spec 86 1 661
spec 3 1 661
mp 3 5069 5070
intro 5071
gen 5072
mp 89 5068 5073
intro 5074
= 1896 1
spec 81 0 661
mp 5076 5077 3172
intro 5078
gen 5079
mp 84 5075 5080
intro 5081
+ 103 17
* 5083 5
= 5084 1
* 1 18
* 5 5083
= 5087 1
+ 4599 61
+ 4456 4500
= 5090 1
+ 67 61
+ 139 4500
+ 139 1
= 5093 5094
spec 63 1 661
spec 62 5 5096
refl 5092
law 5098
subst 5095 61 56 5097 5099
+ 1 4500
= 5090 5101
spec 62 17 5096
refl 5089
law 5104
subst 5102 4599 67 5103 5105
subst 5091 5092 74 5100 5106
* 5 104
+ 4456 56
= 5108 5109
spec 71 1 661
spec 70 17 5111
spec 5110 5 5112
subst 5088 5089 74 5107 5113
* 5083 1
* 1 5083
= 5115 5116
spec 63 18 661
spec 5117 1 5118
subst 5085 5086 74 5114 5119
gen 5120
gen 5121
gen 5122
mp 78 5082 5123
intro 5124
* 17 4169
* 17 184
+ 66 5127
= 5126 5128
imp 69 5129
all 5130
* 5 1896
* 5 0
+ 56 5133
= 5132 5134
ind 69
* 17 3109
= 5137 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 5141 5142
* 17 0
= 1 5144
mul0 5
law 5146
refl 5133
law 5148
subst 5145 5133 0 5147 5149
refl 5140
law 5151
subst 5143 0 5133 5150 5152
= 1 5141
add0 56
law 5155
subst 5154 5140 56 5156 5152
subst 5139 5140 5134 5153 5157
= 5137 67
refl 5132
law 5160
subst 5159 1896 1 3172 5161
subst 5138 56 5134 5158 5162
mp 5135 5136 5163
* 103 4183
= 5165 1
* 17 9
s 18
* 103 5168
= 5169 1
+ 65 17
* 103 18
+ 5172 103
= 5173 1
+ 68 17
* 103 17
+ 5176 139
+ 5177 103
= 5178 1
+ 67 17
+ 66 5180
+ 139 103
+ 5176 5182
+ 5176 1
= 5183 5184
* 103 6
= 1 5186
mulS 17 1
law 5188
refl 5127
law 5190
subst 5187 5127 5180 5189 5191
refl 5181
law 5193
subst 5185 5180 5127 5192 5194
+ 5177 1
+ 5176 5094
= 5196 5197
+ 250 5
+ 5199 1
+ 250 8
= 5200 5201
all 5202
spec 23 66 661
spec 5203 67 5204
spec 5198 17 5205
subst 5179 5181 5128 5195 5206
= 5173 3932
refl 5171
law 5209
subst 5208 65 68 661 5210
subst 5174 5175 5128 5207 5211
mulS 17 8
law 5213
subst 5170 5171 5128 5212 5214
= 5165 4607
addS 5 1
law 5217
refl 5126
law 5219
subst 5216 4169 9 5218 5220
subst 5166 5167 5128 5215 5221
intro 5222
gen 5223
mp 5131 5164 5224
gen 5225
gen 5226
mp 72 5125 5227
intro 5228
* 5 184
* 184 5
= 5230 5231
imp 62 5232
all 5233
= 1903 48
ind 62
= 5133 1
* 0 5
= 1 5238
spec 49 1 661
refl 48
law 5241
subst 5239 48 0 5240 5242
mul0 1
law 5244
subst 5237 0 48 5243 5245
mp 5235 5236 5246
* 17 6
= 5248 1
+ 56 5
+ 66 17
= 5251 1
+ 61 5
* 6 17
= 1 5254
spec 59 1 661
spec 58 5 5256
refl 5231
law 5258
subst 5255 5231 5253 5257 5259
= 5251 42
refl 5250
law 5262
subst 5261 56 61 661 5263
subst 5252 5253 5231 5260 5264
mulS 5 1
law 5266
subst 5249 5250 5231 5265 5267
intro 5268
gen 5269
mp 5234 5247 5270
gen 5271
mp 64 5229 5272
intro 5273
* 6 184
+ 5230 184
= 5275 5276
imp 58 5277
all 5278
* 184 0
+ 1903 0
= 5280 5281
ind 58
* 6 0
= 5284 1
+ 5133 0
= 1 5286
add0 1903
law 5288
refl 5281
law 5290
subst 5287 5281 1903 5289 5291
= 1 5133
refl 1903
law 5294
subst 5293 1903 0 5245 5295
subst 3872 1903 5281 5292 5296
mul0 184
law 5298
subst 5285 0 5281 5297 5299
mp 5282 5283 5300
* 159 6
= 5302 1
+ 55 6
+ 3308 159
= 5305 1
+ 57 6
+ 66 5
+ 5308 159
= 5309 1
+ 57 5
s 5311
+ 5308 17
s 5313
= 5314 1
+ 5250 1
s 5316
+ 5251 5
s 5318
= 5319 1
+ 5250 184
+ 5251 6
= 5322 4171
= 1 5248
refl 5230
law 5325
subst 5324 5230 5250 5267 5326
refl 5321
law 5328
subst 5323 5250 5230 5327 5329
= 1 5322
addS 5250 1
law 5332
subst 5331 5321 5317 5333 5329
subst 5320 5321 5276 5330 5334
= 5314 184
+ 5308 1
+ 5142 5
= 5337 5338
+ 5176 5
+ 5340 1
+ 5184 5
= 5341 5342
all 5343
spec 29 56 661
spec 5344 1 5345
spec 5339 5 5346
refl 5312
law 5348
subst 5336 5311 5316 5347 5349
subst 5315 5317 5276 5335 5350
addS 57 5
law 5352
subst 5310 5312 5276 5351 5353
= 5305 4175
refl 5304
law 5356
subst 5355 55 57 661 5357
subst 5306 5307 5276 5354 5358
mulS 6 1
law 5360
subst 5303 5304 5276 5359 5361
intro 5362
gen 5363
mp 5279 5301 5364
gen 5365
mp 60 5274 5366
intro 5367
* 51 184
= 5369 184
imp 53 5370
all 5371
* 51 0
= 5373 0
ind 53
mul0 51
law 5376
mp 5374 5375 5377
* 51 6
= 5379 1
+ 52 51
* 51 5
+ 5382 51
= 5383 1
+ 52 0
s 5385
+ 5382 0
s 5387
= 5388 1
s 52
s 5382
= 5391 184
refl 5390
law 5393
subst 5392 52 1 661 5394
= 5388 184
add0 52
law 5397
refl 5386
law 5399
subst 5396 5385 52 5398 5400
subst 5389 5390 184 5395 5401
addS 52 0
law 5403
subst 5384 5386 184 5402 5404
mulS 51 1
law 5406
subst 5380 5381 184 5405 5407
intro 5408
gen 5409
mp 5372 5378 5410
mp 54 5368 5411
intro 5412
* 0 184
= 5414 0
imp 49 5415
all 5416
* 0 0
= 5418 0
ind 49
mul0 0
law 5421
mp 5419 5420 5422
* 0 6
= 5424 1
+ 48 0
+ 5238 0
= 5427 1
add0 48
law 5429
subst 5428 48 0 661 5430
mulS 0 1
law 5432
subst 5425 5426 0 5431 5433
intro 5434
gen 5435
mp 5417 5423 5436
mp 50 5413 5437
intro 5438
= 104 25
= 103 17
imp 5440 5441
= 119 8
imp 5443 1836
all 5444
spec 40 17 661
spec 5445 5 5446
spec 5442 1 5447
= 126 1
= 4262 1
spec 14 5 3163
subst 5450 13 8 5451 661
subst 5449 42 8 5452 4305
mp 36 5448 5453
intro 5454
gen 5455
gen 5456
gen 5457
mp 47 5439 5458
intro 5459
+ 17 184
= 5461 4169
imp 5462 37
imp 38 5463
all 5464
= 3109 1896
imp 5466 95
ind 38
subst 5050 1896 1 3172 661
subst 267 3109 1 5469 4190
intro 5470
mp 5467 5468 5471
= 4257 9
inj 25 8
law 5474
+ 103 6
= 5476 1
subst 5477 4169 9 5218 661
= 1 5476
addS 17 1
law 5480
refl 5461
law 5482
subst 5479 5461 4257 5481 5483
subst 4260 5461 9 5478 5484
mp 5473 5475 5485
mp 36 661 5486
intro 5487
intro 5488
gen 5489
mp 5465 5472 5490
gen 5491
gen 5492
mp 41 5460 5493
intro 5494
+ 103 18
= 5496 1
+ 5083 5
= 5498 1
+ 4874 1
+ 17 103
+ 5501 1
+ 17 104
= 5502 5503
spec 4393 17 4394
spec 5504 1 5505
= 5498 13
spec 4273 5 4274
refl 19
law 5509
subst 5507 18 4874 5508 5510
subst 5499 5500 31 5506 5511
= 1 5498
+ 5083 1
+ 103 25
= 5514 5515
= 3044 4894
all 5517
spec 23 17 661
spec 5518 5 5519
spec 5516 1 5520
subst 5513 19 20 5521 5510
subst 5497 19 31 5512 5522
gen 5523
gen 5524
gen 5525
mp 35 5495 5526
intro 5527
+ 17 13
+ 126 17
= 1 5530
spec 5518 1 5519
spec 4392 5 5532
refl 26
law 5534
subst 5531 26 5529 5533 5535
= 5496 104
refl 20
law 5538
subst 5537 8 13 4199 5539
subst 5497 5529 26 5536 5540
subst 5499 20 26 5541 5521
gen 5542
gen 5543
gen 5544
mp 30 5528 5545
intro 5546
+ 18 184
+ 17 4169
= 5548 5549
imp 21 5550
all 5551
+ 8 0
+ 5 1896
= 5553 5554
ind 21
+ 18 0
= 5557 1
= 18 25
= 1 3109
refl 1896
law 5561
subst 5560 1896 1 3172 5562
refl 8
law 5564
subst 5559 1 1896 5563 5565
add0 8
law 5567
subst 5558 8 5554 5566 5568
mp 5555 5556 5569
+ 5083 6
= 5571 1
s 19
s 5498
= 5574 1
s 20
s 5496
= 5577 1
+ 17 9
+ 103 5168
= 5580 104
= 1 4183
subst 5582 4169 9 5218 4230
refl 5579
law 5584
subst 5581 9 4169 5583 5585
= 1 5580
addS 17 8
law 5588
subst 5587 5579 5576 5589 5585
subst 5578 5579 5549 5586 5590
= 5574 184
refl 5573
law 5593
subst 5592 19 20 661 5594
subst 5575 5576 5549 5591 5595
addS 18 1
law 5597
subst 5572 5573 5549 5596 5598
intro 5599
gen 5600
mp 5552 5570 5601
gen 5602
gen 5603
mp 24 5547 5604
intro 5605
+ 184 5
= 4169 5607
imp 14 5608
all 5609
= 1896 2
ind 14
+ 0 5
= 1 5613
refl 2
law 5615
subst 5614 2 1 5070 5616
subst 5048 1 2 5617 3172
mp 5611 5612 5618
= 5168 1
s 13
+ 6 17
= 1 5622
spec 11 1 661
spec 10 5 5624
refl 5607
law 5626
subst 5623 5607 5621 5625 5627
= 5168 184
refl 9
law 5630
subst 5629 8 13 661 5631
subst 5620 5621 5607 5628 5632
subst 4184 9 5607 5633 5218
intro 5634
gen 5635
mp 5610 5619 5636
gen 5637
mp 16 5606 5638
intro 5639
+ 6 184
s 4169
= 5641 5642
imp 10 5643
all 5644
+ 184 0
= 5646 3169
ind 10
+ 6 0
= 5649 1
subst 4120 1 1896 5563 4145
add0 184
law 5652
subst 5650 184 3169 5651 5653
mp 5647 5648 5654
+ 159 6
= 5656 1
s 7
s 4185
= 5659 1
s 9
s 5168
= 5662 184
refl 5661
law 5664
subst 5663 9 4169 5583 5665
= 5659 184
refl 5658
law 5668
subst 5667 7 9 661 5669
subst 5660 5661 5642 5666 5670
addS 6 1
law 5672
subst 5657 5658 5642 5671 5673
intro 5674
gen 5675
mp 5645 5655 5676
gen 5677
mp 12 5640 5678
intro 5679
+ 0 184
= 5681 184
imp 3 5682
all 5683
= 1893 0
ind 3
mp 5685 5686 1895
+ 0 6
= 5688 1
s 2
s 5613
= 5691 184
refl 5690
law 5693
subst 5692 2 1 661 5694
addS 0 1
law 5696
subst 5689 5690 184 5695 5697
intro 5698
gen 5699
mp 5684 5687 5700
mp 4 5680 5701"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 4
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 1
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 1
theorem result5 : part5.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part5.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 4 result3
    (link Peanis.Theory.pa target part3.rest 1 result4
    (link Peanis.Theory.pa target part4.rest 1 result5 bodyOk))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n0) + n1) = 0) → False)) → False) → (n1 = 0)))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ n0) + n1) = (Nat.succ 0)) → False)) → False) → (n0 = 0))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((n0 = n1) → False) → ((((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n0) → False)) → False) → (n2 = (Nat.succ 0))) → ((((∀ n5 : Nat, (((n0 + n5) = n1) → False)) → False) → (n2 = 0)) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n3) + n4) = (0 + n2)) → False)) → False) → (((((((n0 = 0) → ((((n1 = (Nat.succ 0)) → ((n4 = 0) → False)) → False) → False)) → False) → False) → (((((n0 = (Nat.succ 0)) → ((((n1 = 0) → ((n4 = (Nat.succ 0)) → False)) → False) → False)) → False) → False) → False)) → False) → False))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n0) + n8) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n8 : Nat, ((((Nat.succ n1) + n8) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n8 : Nat, ((((Nat.succ n2) + n8) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → (((n0 = n1) → False) → (((n0 = n2) → False) → (((n1 = n2) → False) → ((((((∀ n8 : Nat, ((((Nat.succ n1) + n8) = n0) → False)) → False) → (n3 = (Nat.succ 0))) → ((((∀ n8 : Nat, (((n0 + n8) = n1) → False)) → False) → (n3 = 0)) → False)) → False) → ((((((∀ n8 : Nat, ((((Nat.succ n2) + n8) = n0) → False)) → False) → (n4 = (Nat.succ 0))) → ((((∀ n8 : Nat, (((n0 + n8) = n2) → False)) → False) → (n4 = 0)) → False)) → False) → ((((((∀ n8 : Nat, ((((Nat.succ n2) + n8) = n1) → False)) → False) → (n5 = (Nat.succ 0))) → ((((∀ n8 : Nat, (((n1 + n8) = n2) → False)) → False) → (n5 = 0)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n6) + n7) = (((0 + n3) + n4) + n5)) → False)) → False) → (((((((n0 = 0) → ((((n1 = (Nat.succ 0)) → ((((n2 = (Nat.succ (Nat.succ 0))) → ((n7 = 0) → False)) → False) → False)) → False) → False)) → False) → False) → (((((((n0 = 0) → ((((n1 = (Nat.succ (Nat.succ 0))) → ((((n2 = (Nat.succ 0)) → ((n7 = (Nat.succ 0)) → False)) → False) → False)) → False) → False)) → False) → False) → (((((((n0 = (Nat.succ 0)) → ((((n1 = 0) → ((((n2 = (Nat.succ (Nat.succ 0))) → ((n7 = (Nat.succ 0)) → False)) → False) → False)) → False) → False)) → False) → False) → (((((((n0 = (Nat.succ 0)) → ((((n1 = (Nat.succ (Nat.succ 0))) → ((((n2 = 0) → ((n7 = 0) → False)) → False) → False)) → False) → False)) → False) → False) → (((((((n0 = (Nat.succ (Nat.succ 0))) → ((((n1 = 0) → ((((n2 = (Nat.succ 0)) → ((n7 = 0) → False)) → False) → False)) → False) → False)) → False) → False) → (((((n0 = (Nat.succ (Nat.succ 0))) → ((((n1 = (Nat.succ 0)) → ((((n2 = 0) → ((n7 = (Nat.succ 0)) → False)) → False) → False)) → False) → False)) → False) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False))))))))))))))))))) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n0) + n1) = 0)) → (n1 = 0)))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ n0) + n1) = (Nat.succ 0))) → (n0 = 0))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n0) + n5) = (Nat.succ (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ (Nat.succ 0)))) → (((n0 = n1) → False) → ((((∃ n5 : Nat, (((Nat.succ n1) + n5) = n0)) → (n2 = (Nat.succ 0))) ∧ ((∃ n5 : Nat, ((n0 + n5) = n1)) → (n2 = 0))) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n3) + n4) = (0 + n2))) → (((((n0 = 0) ∧ ((n1 = (Nat.succ 0)) ∧ (n4 = 0))) → False) ∧ (((n0 = (Nat.succ 0)) ∧ ((n1 = 0) ∧ (n4 = (Nat.succ 0)))) → False)) → False))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n0) + n8) = (Nat.succ (Nat.succ (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ n1) + n8) = (Nat.succ (Nat.succ (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ n2) + n8) = (Nat.succ (Nat.succ (Nat.succ 0))))) → (((n0 = n1) → False) → (((n0 = n2) → False) → (((n1 = n2) → False) → ((((∃ n8 : Nat, (((Nat.succ n1) + n8) = n0)) → (n3 = (Nat.succ 0))) ∧ ((∃ n8 : Nat, ((n0 + n8) = n1)) → (n3 = 0))) → ((((∃ n8 : Nat, (((Nat.succ n2) + n8) = n0)) → (n4 = (Nat.succ 0))) ∧ ((∃ n8 : Nat, ((n0 + n8) = n2)) → (n4 = 0))) → ((((∃ n8 : Nat, (((Nat.succ n2) + n8) = n1)) → (n5 = (Nat.succ 0))) ∧ ((∃ n8 : Nat, ((n1 + n8) = n2)) → (n5 = 0))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n6) + n7) = (((0 + n3) + n4) + n5))) → (((((n0 = 0) ∧ ((n1 = (Nat.succ 0)) ∧ ((n2 = (Nat.succ (Nat.succ 0))) ∧ (n7 = 0)))) → False) ∧ ((((n0 = 0) ∧ ((n1 = (Nat.succ (Nat.succ 0))) ∧ ((n2 = (Nat.succ 0)) ∧ (n7 = (Nat.succ 0))))) → False) ∧ ((((n0 = (Nat.succ 0)) ∧ ((n1 = 0) ∧ ((n2 = (Nat.succ (Nat.succ 0))) ∧ (n7 = (Nat.succ 0))))) → False) ∧ ((((n0 = (Nat.succ 0)) ∧ ((n1 = (Nat.succ (Nat.succ 0))) ∧ ((n2 = 0) ∧ (n7 = 0)))) → False) ∧ ((((n0 = (Nat.succ (Nat.succ 0))) ∧ ((n1 = 0) ∧ ((n2 = (Nat.succ 0)) ∧ (n7 = 0)))) → False) ∧ (((n0 = (Nat.succ (Nat.succ 0))) ∧ ((n1 = (Nat.succ 0)) ∧ ((n2 = 0) ∧ (n7 = (Nat.succ 0))))) → False)))))) → False)))))))))))))))))))))) :=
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
