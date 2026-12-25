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
  peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n1
= 4 5
bot
imp 6 7
all 8
imp 9 7
* 5 3
v n2
= 11 12
imp 13 7
all 14
imp 15 7
s 5
+ 17 3
= 18 12
imp 19 7
all 20
imp 21 7
v n3
= 11 23
imp 24 7
all 25
imp 26 7
imp 27 7
imp 22 28
imp 10 29
all 30
= 3 1
imp 32 7
= 3 5
imp 33 34
imp 16 35
all 36
imp 37 7
imp 10 38
imp 39 7
imp 31 40
imp 16 41
imp 10 42
all 43
all 44
* 2 3
= 46 5
imp 47 7
all 48
imp 49 7
imp 50 7
s 2
= 18 52
imp 53 7
all 54
imp 55 7
imp 16 7
imp 56 57
imp 10 58
all 59
imp 51 60
all 61
v n4
= 18 63
imp 64 7
all 65
imp 66 7
imp 67 28
imp 10 68
all 69
imp 67 57
imp 10 71
all 72
imp 70 73
imp 16 74
all 75
all 76
all 77
+ 52 3
= 79 5
imp 80 7
all 81
imp 82 7
+ 46 1
= 5 84
imp 85 7
all 86
imp 87 7
+ 12 2
= 18 89
imp 90 7
all 91
imp 92 7
imp 93 28
imp 10 94
all 95
imp 57 96
imp 31 97
imp 88 98
imp 83 99
all 100
all 101
= 4 23
imp 103 7
all 104
imp 105 7
= 11 63
imp 107 7
all 108
imp 109 7
= 3 23
imp 33 111
imp 110 112
all 113
imp 114 7
imp 106 115
imp 116 7
* 12 5
= 118 23
* 23 3
= 120 12
imp 121 7
all 122
imp 123 7
imp 124 7
* 5 5
* 126 3
= 127 63
imp 128 7
all 129
imp 130 7
= 127 12
imp 132 7
all 133
imp 134 7
imp 131 135
imp 125 136
imp 119 137
imp 40 138
imp 117 139
all 140
all 141
all 142
all 143
= 5 0
imp 145 7
s 12
+ 147 3
= 148 126
imp 149 7
all 150
imp 151 7
= 127 23
imp 153 7
all 154
imp 155 7
imp 156 7
imp 40 157
all 158
imp 31 159
imp 152 160
imp 146 161
all 162
all 163
imp 158 7
imp 165 7
all 166
imp 167 7
imp 135 168
imp 33 169
all 170
all 171
= 12 0
= 3 0
imp 173 174
+ 1 3
= 176 23
imp 177 7
all 178
imp 179 7
* 23 5
+ 181 3
= 182 12
imp 183 7
imp 67 184
imp 185 7
imp 186 7
all 187
imp 188 7
imp 180 189
imp 190 7
imp 175 191
imp 192 7
* 12 3
= 194 5
imp 193 195
imp 124 196
all 197
all 198
all 199
= 4 2
imp 201 7
all 202
imp 203 7
= 11 2
imp 205 7
all 206
imp 207 7
= 3 2
imp 33 209
imp 208 210
all 211
imp 212 7
imp 204 213
imp 214 7
= 4 12
imp 216 7
all 217
imp 218 7
= 3 12
imp 33 220
imp 27 221
all 222
imp 223 7
imp 219 224
imp 225 7
imp 195 7
all 227
imp 228 7
= 5 3
imp 229 230
imp 230 229
imp 232 7
imp 231 233
imp 234 7
imp 40 235
imp 226 236
all 237
all 238
imp 239 7
imp 215 240
imp 241 7
imp 242 7
imp 200 243
imp 244 7
imp 245 7
imp 172 246
imp 247 7
imp 248 7
imp 164 249
imp 250 7
imp 251 7
imp 144 252
imp 253 7
imp 254 7
imp 102 255
imp 256 7
imp 257 7
imp 78 258
imp 259 7
imp 260 7
imp 62 261
imp 262 7
imp 263 7
imp 45 264
imp 265 7
imp 135 7
imp 40 267
all 268
imp 40 269
all 270
* 23 12
= 127 272
imp 273 7
all 274
imp 275 7
imp 276 7
imp 40 277
all 278
imp 16 32
imp 27 280
all 281
imp 269 7
imp 159 283
imp 284 7
imp 285 7
imp 282 286
imp 287 7
imp 279 288
imp 288 279
imp 290 7
imp 289 291
imp 292 7
all 293
all 294
= 12 1
imp 296 7
* 1 5
s 298
= 4 299
imp 300 7
all 301
imp 302 7
* 3 299
+ 304 1
= 12 305
imp 306 7
all 307
imp 308 7
imp 309 7
imp 303 310
imp 311 7
v n6
= 148 313
imp 314 7
all 315
imp 316 7
* 147 23
s 318
= 18 319
imp 320 7
all 321
imp 322 7
* 3 319
+ 324 5
= 63 325
imp 326 7
all 327
imp 328 7
imp 329 7
imp 323 330
imp 331 7
v n7
* 5 333
s 334
+ 335 3
s 147
* 337 23
s 338
= 336 339
imp 340 7
all 341
imp 342 7
* 3 339
+ 344 334
= 63 345
imp 346 7
all 347
imp 348 7
imp 349 7
imp 343 350
imp 351 7
imp 332 352
imp 317 353
all 354
all 355
s 23
+ 357 3
s 63
* 359 5
s 360
= 358 361
imp 362 7
all 363
imp 364 7
* 3 361
+ 366 23
= 12 367
imp 368 7
all 369
imp 370 7
imp 371 7
imp 365 372
imp 373 7
imp 374 7
imp 356 375
imp 376 7
imp 377 7
imp 312 378
imp 379 7
imp 380 7
all 381
imp 382 7
imp 383 7
all 384
imp 385 7
imp 131 7
imp 40 387
all 388
= 5 1
imp 390 7
imp 389 391
imp 392 7
imp 269 393
imp 393 269
imp 395 7
imp 394 396
imp 397 7
imp 386 398
imp 146 399
imp 297 400
all 401
all 402
all 403
+ 5 3
= 405 12
imp 406 7
all 407
imp 408 7
imp 409 7
imp 156 410
imp 411 7
imp 412 7
imp 40 413
imp 414 7
imp 415 7
all 416
imp 417 7
imp 135 418
imp 10 419
all 420
all 421
imp 386 7
all 423
imp 424 7
all 425
all 426
imp 427 7
imp 422 428
imp 429 7
imp 430 7
imp 404 431
imp 432 7
imp 433 7
imp 295 434
imp 435 7
imp 436 7
imp 271 437
imp 438 7
imp 439 7
imp 266 440
imp 441 7
* 147 333
s 443
= 18 444
imp 445 7
all 446
imp 447 7
v n8
* 3 444
+ 450 5
= 449 451
imp 452 7
all 453
imp 454 7
imp 455 7
imp 448 456
imp 457 7
imp 458 332
imp 317 459
all 460
all 461
imp 462 7
imp 374 463
imp 464 7
imp 465 7
all 466
imp 467 7
imp 468 7
all 469
imp 470 7
all 471
all 472
all 473
all 474
* 1 313
s 476
= 4 477
imp 478 7
all 479
imp 480 7
* 3 477
+ 482 1
= 333 483
imp 484 7
all 485
imp 486 7
imp 487 7
imp 481 488
imp 489 7
* 1 63
s 491
= 4 492
imp 493 7
all 494
imp 495 7
v n5
* 3 492
+ 498 1
= 497 499
imp 500 7
all 501
imp 502 7
imp 503 7
imp 496 504
imp 505 7
* 357 313
s 507
= 148 508
imp 509 7
all 510
imp 511 7
* 3 508
+ 513 12
= 333 514
imp 515 7
all 516
imp 517 7
imp 518 7
imp 512 519
imp 520 7
* 357 63
s 522
= 18 523
imp 524 7
all 525
imp 526 7
* 3 523
+ 528 5
= 497 529
imp 530 7
all 531
imp 532 7
imp 533 7
imp 527 534
imp 535 7
= 358 313
imp 537 7
all 538
imp 539 7
v n9
* 357 541
s 542
= 148 543
imp 544 7
all 545
imp 546 7
v n10
* 3 543
+ 549 12
= 548 550
imp 551 7
all 552
imp 553 7
imp 554 7
imp 547 555
imp 556 7
* 357 333
s 558
= 18 559
imp 560 7
all 561
imp 562 7
* 3 559
+ 564 5
= 449 565
imp 566 7
all 567
imp 568 7
imp 569 7
imp 563 570
imp 571 7
imp 145 173
= 176 12
imp 574 7
all 575
imp 576 7
= 18 23
imp 578 7
all 579
imp 580 7
* 12 23
+ 582 3
= 583 5
imp 584 7
imp 581 585
imp 586 7
imp 587 7
all 588
imp 589 7
imp 577 590
imp 591 7
imp 573 592
imp 593 7
* 12 63
s 595
+ 596 3
s 497
s 598
v n11
* 599 600
s 601
= 597 602
imp 603 7
all 604
imp 605 7
v n12
* 3 602
+ 608 595
= 607 609
imp 610 7
all 611
imp 612 7
imp 613 7
imp 606 614
imp 615 7
* 599 541
s 617
= 18 618
imp 619 7
all 620
imp 621 7
* 3 618
+ 623 5
= 548 624
imp 625 7
all 626
imp 627 7
imp 628 7
imp 622 629
imp 630 7
imp 631 7
imp 616 632
imp 633 7
imp 634 7
imp 229 635
imp 636 7
imp 637 7
imp 594 638
imp 639 7
imp 640 7
all 641
imp 642 7
imp 643 7
all 644
imp 645 7
imp 572 646
imp 557 647
imp 540 648
all 649
all 650
all 651
imp 652 230
imp 536 653
imp 521 654
imp 506 655
imp 490 656
all 657
all 658
all 659
all 660
all 661
all 662
all 663
* 1 497
s 665
= 4 666
imp 667 7
all 668
imp 669 7
* 3 666
+ 671 1
= 313 672
imp 673 7
all 674
imp 675 7
imp 676 7
imp 670 677
imp 678 7
* 147 497
s 680
= 18 681
imp 682 7
all 683
imp 684 7
* 3 681
+ 686 5
= 313 687
imp 688 7
all 689
imp 690 7
imp 691 7
imp 685 692
imp 693 7
= 358 497
imp 695 7
all 696
imp 697 7
* 357 449
s 699
= 148 700
imp 701 7
all 702
imp 703 7
* 3 700
+ 705 12
= 541 706
imp 707 7
all 708
imp 709 7
imp 710 7
imp 704 711
imp 712 7
= 18 508
imp 714 7
all 715
imp 716 7
+ 513 5
= 333 718
imp 719 7
all 720
imp 721 7
imp 722 7
imp 717 723
imp 724 7
* 5 12
s 726
+ 727 3
s 357
* 729 449
s 730
= 728 731
imp 732 7
all 733
imp 734 7
* 3 731
+ 736 726
= 541 737
imp 738 7
all 739
imp 740 7
imp 741 7
imp 735 742
imp 743 7
imp 725 744
imp 713 745
imp 698 746
all 747
all 748
all 749
= 148 63
imp 751 7
all 752
imp 753 7
imp 694 27
imp 754 755
all 756
all 757
imp 750 758
imp 694 759
imp 679 760
all 761
all 762
all 763
all 764
all 765
all 766
= 18 2
imp 768 7
all 769
imp 770 7
imp 771 57
imp 10 772
all 773
imp 774 7
imp 50 775
imp 776 7
imp 777 7
imp 204 778
imp 779 7
imp 50 780
all 781
* 2 12
+ 783 1
= 18 784
imp 785 7
all 786
imp 787 7
imp 788 28
imp 10 789
all 790
* 2 5
+ 792 1
* 793 3
= 794 12
imp 795 7
all 796
imp 797 7
imp 798 7
= 46 12
imp 800 7
all 801
imp 802 7
imp 803 7
s 784
s 805
= 18 806
imp 807 7
all 808
imp 809 7
imp 810 28
imp 10 811
all 812
imp 804 813
imp 799 814
imp 791 815
all 816
all 817
= 194 12
imp 819 7
all 820
imp 821 7
imp 581 28
imp 10 823
all 824
imp 825 7
imp 822 826
imp 827 7
imp 828 7
imp 219 829
imp 830 7
imp 31 831
imp 152 832
imp 10 833
imp 219 834
all 835
all 836
imp 31 7
imp 16 838
imp 839 7
imp 840 7
imp 10 841
imp 842 7
imp 843 40
all 844
all 845
* 729 541
s 847
= 728 848
imp 849 7
all 850
imp 851 7
* 3 848
+ 853 726
= 548 854
imp 855 7
all 856
imp 857 7
imp 858 7
imp 852 859
imp 860 7
imp 572 861
imp 557 862
imp 540 863
all 864
all 865
all 866
= 148 497
imp 868 7
all 869
imp 870 7
* 147 313
s 872
= 18 873
imp 874 7
all 875
imp 876 7
* 3 873
+ 878 5
= 333 879
imp 880 7
all 881
imp 882 7
imp 883 7
imp 877 884
imp 885 7
imp 886 40
imp 871 887
all 888
all 889
* 17 497
s 891
= 358 892
imp 893 7
all 894
imp 895 7
* 3 892
+ 897 23
= 313 898
imp 899 7
all 900
imp 901 7
imp 902 7
imp 896 903
imp 904 7
imp 905 7
imp 67 906
imp 907 7
imp 908 7
all 909
imp 910 7
imp 890 911
imp 867 912
imp 229 913
imp 725 914
imp 490 915
imp 226 916
all 917
all 918
all 919
all 920
all 921
all 922
all 923
= 118 194
imp 925 230
imp 180 926
all 927
all 928
all 929
imp 215 7
imp 930 931
imp 932 7
imp 933 7
imp 924 934
imp 935 7
imp 936 7
imp 846 937
imp 938 7
imp 939 7
imp 837 940
imp 941 7
imp 942 7
imp 818 943
imp 944 7
imp 945 7
imp 782 946
imp 947 7
imp 948 7
imp 62 949
imp 950 7
imp 951 7
imp 767 952
imp 953 7
imp 954 7
imp 664 955
imp 956 7
imp 957 7
imp 475 958
imp 959 7
= 2 0
+ 12 1
= 5 962
imp 961 963
= 176 2
imp 965 7
all 966
imp 967 7
= 148 2
imp 969 7
all 970
imp 971 7
+ 46 12
+ 23 1
= 973 974
imp 975 7
all 976
imp 977 7
imp 978 7
imp 972 979
imp 980 7
imp 968 981
imp 982 7
imp 964 983
imp 984 7
imp 961 220
+ 46 5
= 987 23
imp 988 7
all 989
imp 990 7
imp 991 7
imp 771 992
imp 993 7
imp 968 994
imp 995 7
imp 986 996
imp 997 7
= 405 1
imp 998 999
imp 985 1000
all 1001
all 1002
all 1003
imp 1004 7
imp 960 1005
imp 1006 7
imp 1007 7
imp 442 1008
imp 1009 7"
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
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 8 6
imp 114 89
all 115
imp 116 89
all 117
= 5 1
= 25 5
imp 120 89
all 121
imp 122 89
imp 119 123
all 124
all 125
v n3
+ 127 1
= 128 17
imp 129 89
all 130
imp 131 89
= 128 5
imp 133 89
all 134
imp 135 89
imp 123 136
imp 132 137
all 138
all 139
all 140
v n4
+ 142 1
= 143 127
imp 144 89
all 145
imp 146 89
+ 142 17
+ 148 1
+ 127 5
= 149 150
imp 151 89
all 152
imp 153 89
imp 123 154
imp 147 155
all 156
all 157
all 158
all 159
* 142 17
+ 161 1
* 127 5
= 162 163
imp 164 89
all 165
imp 166 89
imp 123 167
imp 147 168
all 169
all 170
all 171
all 172
+ 150 1
= 174 18
imp 175 89
all 176
imp 177 89
imp 178 132
all 179
all 180
all 181
s 17
+ 183 1
= 184 6
imp 185 89
all 186
imp 187 89
imp 123 188
all 189
all 190
= 7 5
imp 192 89
all 193
imp 194 89
imp 195 89
all 196
= 184 5
imp 198 89
all 199
imp 200 89
imp 119 89
imp 201 202
all 203
all 204
= 1 0
imp 206 89
s 1
= 5 208
imp 209 89
all 210
imp 211 89
imp 207 212
all 213
imp 123 89
= 8 17
imp 216 89
all 217
imp 218 89
imp 215 219
all 220
all 221
imp 202 201
imp 123 223
all 224
all 225
imp 219 119
imp 123 227
all 228
all 229
= 8 0
imp 231 206
all 232
all 233
* 17 208
* 5 208
= 235 236
imp 237 37
imp 132 238
all 239
all 240
all 241
all 238
all 243
all 244
= 48 5
imp 246 89
all 247
imp 248 89
imp 249 206
all 250
+ 51 1
= 252 5
imp 253 89
all 254
imp 255 89
= 25 69
imp 257 89
all 258
imp 259 89
imp 256 260
all 261
all 262
= 70 5
imp 264 89
all 265
imp 266 89
imp 207 123
imp 267 268
all 269
all 270
* 127 1
= 272 17
imp 273 89
all 274
imp 275 89
= 272 5
imp 277 89
all 278
imp 279 89
imp 267 280
imp 276 281
all 282
all 283
all 284
s 51
+ 286 1
= 287 5
imp 288 89
all 289
imp 290 89
= 59 17
imp 292 89
all 293
imp 294 89
= 7 17
imp 296 89
all 297
imp 298 89
= 59 127
imp 300 89
all 301
imp 302 89
imp 303 89
imp 299 304
imp 291 305
all 306
= 1 51
imp 308 89
= 1 5
imp 309 310
imp 295 311
all 312
imp 313 89
imp 291 314
imp 315 89
imp 307 316
imp 295 317
imp 291 318
all 319
all 320
imp 188 123
all 322
all 323
* 286 1
= 325 5
imp 326 89
all 327
imp 328 89
imp 329 89
s 286
= 7 331
imp 332 89
all 333
imp 334 89
imp 295 89
imp 335 336
imp 291 337
all 338
imp 330 339
all 340
= 7 142
imp 342 89
all 343
imp 344 89
imp 345 304
imp 291 346
all 347
imp 345 336
imp 291 349
all 350
imp 348 351
imp 295 352
all 353
all 354
all 355
imp 215 299
all 357
all 358
imp 201 89
imp 360 219
all 361
all 362
+ 331 1
= 364 5
imp 365 89
all 366
imp 367 89
+ 325 51
= 5 369
imp 370 89
all 371
imp 372 89
+ 17 286
= 7 374
imp 375 89
all 376
imp 377 89
imp 378 304
imp 291 379
all 380
imp 336 381
imp 307 382
imp 373 383
imp 368 384
all 385
all 386
imp 231 89
all 388
imp 389 89
imp 390 206
all 391
imp 295 295
imp 102 393
all 394
imp 395 89
imp 92 396
imp 397 89
imp 398 89
imp 102 399
imp 400 89
all 401
imp 256 212
all 403
= 252 6
imp 405 89
all 406
imp 407 89
all 408
s 127
= 7 410
imp 411 89
all 412
imp 413 89
* 410 1
+ 415 5
= 416 17
imp 417 89
all 418
imp 419 89
imp 420 89
imp 414 421
imp 422 89
imp 423 89
all 424
imp 425 89
all 426
all 427
= 7 127
imp 429 89
all 430
imp 431 89
+ 69 1
= 433 127
imp 434 89
imp 432 435
imp 436 89
imp 437 89
all 438
imp 439 89
imp 440 89
all 441
imp 442 89
imp 256 443
all 444
all 445
= 17 0
= 1 127
imp 447 448
= 252 127
imp 450 89
all 451
imp 452 89
+ 272 5
= 454 142
imp 455 89
all 456
imp 457 89
imp 458 89
imp 432 459
imp 460 89
imp 453 461
imp 462 89
imp 449 463
imp 464 89
imp 437 465
all 466
all 467
all 468
all 469
= 5 0
= 1 17
imp 471 472
= 252 17
imp 474 89
all 475
imp 476 89
+ 70 5
= 478 127
imp 479 89
all 480
imp 481 89
imp 482 89
imp 299 483
imp 484 89
imp 477 485
imp 486 89
imp 473 487
imp 488 89
imp 489 89
all 490
imp 491 89
all 492
all 493
= 59 142
imp 495 89
all 496
imp 497 89
imp 303 295
imp 498 499
all 500
imp 501 89
imp 295 502
imp 503 89
imp 504 89
imp 303 505
imp 506 89
imp 498 295
imp 303 508
all 509
imp 510 89
imp 303 511
imp 512 89
imp 513 89
imp 295 514
imp 515 89
imp 507 516
all 517
all 518
all 519
= 272 18
imp 521 89
all 522
imp 523 89
imp 524 280
imp 276 525
all 526
all 527
all 528
imp 524 276
imp 280 530
all 531
all 532
all 533
+ 17 163
+ 0 272
= 535 536
imp 537 89
all 538
imp 539 89
imp 540 89
all 541
imp 542 89
imp 543 267
all 544
all 545
v n5
* 547 5
+ 142 548
* 547 1
+ 127 550
= 549 551
imp 552 89
all 553
imp 554 89
imp 555 89
all 556
imp 557 89
+ 127 548
+ 17 550
= 559 560
imp 561 89
all 562
imp 563 89
imp 564 89
all 565
imp 566 89
= 549 560
imp 568 89
all 569
imp 570 89
imp 571 89
all 572
imp 573 89
imp 567 574
imp 558 575
all 576
all 577
all 578
all 579
* 142 5
+ 127 581
* 142 1
+ 17 583
= 582 584
imp 585 89
all 586
imp 587 89
imp 588 89
all 589
imp 590 89
+ 17 581
+ 127 583
= 592 593
imp 594 89
all 595
imp 596 89
imp 597 89
all 598
imp 599 89
imp 591 600
all 601
all 602
all 603
= 583 127
imp 605 89
all 606
imp 607 89
imp 591 567
imp 608 609
all 610
all 611
all 612
all 613
imp 267 543
all 615
all 616
= 59 547
imp 618 89
all 619
imp 620 89
imp 621 295
imp 498 622
all 623
imp 624 89
imp 498 625
imp 626 89
imp 627 89
imp 303 628
imp 629 89
imp 303 622
all 631
imp 632 89
imp 498 633
imp 634 89
imp 635 89
imp 295 636
imp 637 89
imp 630 638
imp 558 639
all 640
all 641
all 642
all 643
imp 447 471
* 127 17
+ 646 1
= 647 142
imp 648 89
imp 345 649
imp 650 89
imp 651 89
all 652
imp 653 89
imp 453 654
imp 655 89
imp 645 656
imp 657 89
imp 437 658
all 659
all 660
all 661
all 662
imp 471 206
imp 477 440
imp 665 89
imp 664 666
imp 667 89
imp 668 89
all 669
imp 670 89
all 671
all 672
s 142
+ 674 1
s 547
= 675 676
imp 677 89
all 678
imp 679 89
* 674 5
+ 681 127
= 682 547
* 674 1
+ 684 17
= 685 547
imp 686 219
imp 683 687
imp 680 688
all 689
all 690
all 691
all 692
all 693
all 694
+ 410 1
= 696 547
imp 697 89
all 698
imp 699 89
* 142 127
+ 701 17
= 702 547
imp 703 89
imp 700 704
imp 705 89
= 7 547
imp 707 89
all 708
imp 709 89
+ 581 1
= 711 547
imp 712 89
imp 710 713
imp 714 89
= 127 5
= 17 1
imp 717 89
imp 716 718
imp 719 89
imp 715 720
imp 706 721
all 722
all 723
all 724
all 725
all 726
all 727
imp 465 437
imp 658 729
imp 453 730
all 731
all 732
all 733
all 734
imp 465 434
imp 658 736
all 737
all 738
all 739
all 740
+ 142 272
= 535 742
imp 743 89
all 744
imp 745 89
imp 746 89
all 747
imp 748 89
imp 489 749
all 750
all 751
all 752
= 127 0
= 5 17
imp 754 755
= 252 142
imp 757 89
all 758
imp 759 89
= 184 142
imp 761 89
all 762
imp 763 89
+ 583 17
= 765 127
imp 766 89
all 767
imp 768 89
imp 769 89
imp 764 770
imp 771 89
imp 760 772
imp 773 89
imp 756 774
imp 775 89
imp 621 508
all 777
imp 778 89
imp 303 779
imp 780 89
imp 781 89
imp 498 782
imp 783 89
imp 638 784
imp 776 785
all 786
all 787
all 788
all 789
= 25 127
imp 791 89
all 792
imp 793 89
imp 507 89
all 795
imp 796 89
imp 794 797
all 798
all 799
all 800
all 797
all 802
* 646 1
= 804 163
imp 805 89
all 806
imp 807 89
imp 267 808
all 809
all 810
all 811
imp 447 89
imp 808 267
imp 813 814
all 815
all 816
all 817
= 272 547
imp 819 89
all 820
imp 821 89
= 272 142
imp 823 89
all 824
imp 825 89
v n6
= 59 827
imp 828 89
all 829
imp 830 89
imp 621 498
imp 831 832
all 833
imp 834 89
imp 826 835
imp 836 89
imp 837 89
imp 822 838
imp 839 89
* 17 547
= 59 841
imp 842 89
all 843
imp 844 89
* 17 142
= 59 846
imp 847 89
all 848
imp 849 89
* 17 127
= 59 851
imp 852 89
all 853
imp 854 89
imp 850 855
imp 845 856
imp 840 857
all 858
all 859
all 860
all 861
all 862
imp 119 267
all 864
all 865
imp 295 308
imp 303 867
all 868
= 55 17
imp 870 89
all 871
imp 872 89
= 59 51
imp 874 89
all 875
imp 876 89
imp 295 877
imp 303 878
all 879
imp 880 89
imp 97 881
imp 882 89
imp 883 89
imp 873 884
imp 885 89
imp 869 886
all 887
all 888
= 272 69
imp 890 89
all 891
imp 892 89
imp 276 893
all 894
all 895
all 896
imp 303 308
imp 295 898
all 899
= 59 646
imp 901 89
all 902
imp 903 89
imp 904 303
imp 303 904
imp 906 89
imp 905 907
imp 908 89
imp 900 909
all 910
all 911
all 912
imp 498 867
all 914
imp 869 915
imp 276 916
all 917
all 918
all 919
imp 498 308
imp 295 921
all 922
imp 904 295
imp 295 904
imp 925 89
imp 924 926
imp 927 89
imp 923 928
all 929
all 930
all 931
imp 869 900
all 933
all 934
= 59 701
imp 936 89
all 937
imp 938 89
imp 939 867
all 940
imp 869 89
imp 915 942
imp 943 89
imp 941 944
imp 944 941
imp 946 89
imp 945 947
imp 948 89
all 949
all 950
all 951
= 287 17
imp 953 89
all 954
imp 955 89
imp 309 472
imp 303 957
all 958
imp 959 89
imp 956 960
imp 961 89
imp 267 89
imp 869 963
imp 963 869
imp 965 89
imp 964 966
imp 967 89
imp 962 968
all 969
all 970
imp 267 119
imp 864 89
imp 972 973
imp 974 89
imp 316 975
imp 962 976
all 977
all 978
= 287 127
imp 980 89
all 981
imp 982 89
imp 309 448
imp 498 984
all 985
imp 986 89
imp 983 987
imp 988 89
= 69 127
imp 276 89
* 5 5
* 992 1
= 993 142
imp 994 89
all 995
imp 996 89
= 993 17
imp 998 89
all 999
imp 1000 89
imp 997 1001
imp 991 1002
imp 990 1003
imp 316 1004
imp 989 1005
all 1006
all 1007
all 1008
all 1009
imp 316 291
all 1011
imp 471 89
= 184 992
imp 1014 89
all 1015
imp 1016 89
= 993 127
imp 1018 89
all 1019
imp 1020 89
imp 1021 89
imp 316 1022
all 1023
imp 307 1024
imp 1017 1025
imp 1013 1026
all 1027
all 1028
imp 316 89
imp 310 89
imp 1031 89
imp 309 1032
imp 1033 89
imp 1034 89
imp 295 1035
imp 1036 89
imp 1037 89
all 1038
imp 1039 89
imp 1030 1040
imp 291 1041
all 1042
imp 207 1013
imp 267 1044
all 1045
all 1046
imp 299 89
imp 291 1048
imp 1049 89
imp 1050 89
imp 295 1051
imp 1052 89
imp 1053 89
all 1054
imp 1055 89
imp 1030 1056
imp 291 1057
all 1058
* 0 0
+ 1060 1
= 1061 0
imp 1062 89
all 1063
imp 1064 89
* 51 51
= 252 1066
imp 1067 89
all 1068
imp 1069 89
imp 1070 89
imp 1065 1071
imp 1072 89
s 992
+ 1074 1
* 6 6
= 1075 1076
imp 1077 89
all 1078
imp 1079 89
all 1080
+ 992 1
= 1082 992
imp 1083 89
all 1084
imp 1085 89
imp 1080 89
imp 1086 1087
imp 1088 89
all 1089
= 1082 17
imp 1091 89
all 1092
imp 1093 89
= 184 1076
imp 1095 89
all 1096
imp 1097 89
imp 1098 89
imp 1094 1099
imp 1100 89
= 1082 410
imp 1102 89
all 1103
imp 1104 89
s 410
+ 1106 1
= 1107 1076
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
imp 1105 1112
imp 1113 89
imp 1114 89
all 1115
imp 1116 89
imp 1101 1117
all 1118
all 1119
imp 1101 89
all 1121
imp 1122 89
all 1123
= 5 51
imp 1125 89
imp 202 1030
imp 1126 1127
imp 267 1128
all 1129
all 1130
imp 201 1030
imp 956 1132
imp 267 1133
all 1134
all 1135
= 675 127
imp 1137 89
all 1138
imp 1139 89
s 161
+ 1141 1
= 1142 163
imp 1143 89
all 1144
imp 1145 89
imp 123 1146
imp 477 1147
imp 1140 1148
all 1149
all 1150
all 1151
all 1152
= 7 992
imp 1154 89
all 1155
imp 1156 89
imp 291 1157
all 1158
imp 1101 299
imp 956 1160
all 1161
all 1162
all 1160
imp 291 1164
all 1165
* 17 17
+ 1167 1
= 1168 127
imp 1169 89
all 1170
imp 1171 89
= 1082 127
imp 1173 89
all 1174
imp 1175 89
= 696 1076
imp 1177 89
all 1178
imp 1179 89
imp 1180 89
imp 1176 1181
imp 1182 89
imp 1183 123
imp 1172 1184
all 1185
all 1186
all 1187
all 1184
imp 1189 336
imp 291 1190
all 1191
imp 1192 89
imp 291 1193
imp 1194 89
imp 316 1195
imp 1195 316
imp 1197 89
imp 1196 1198
imp 1199 89
all 1200
imp 219 304
imp 291 1202
all 1203
imp 1204 962
imp 1098 1205
imp 956 1206
all 1207
all 1208
= 287 286
imp 1210 89
all 1211
imp 1212 89
= 59 286
imp 1214 89
all 1215
imp 1216 89
= 1 286
imp 309 1218
imp 1217 1219
all 1220
imp 1221 89
imp 1213 1222
imp 1223 89
imp 316 336
imp 1225 89
imp 1226 89
all 1227
imp 1228 89
imp 309 1229
all 1230
imp 295 119
imp 267 1232
all 1233
all 1234
imp 877 308
all 1236
imp 877 89
imp 316 1238
all 1239
imp 1229 309
imp 1241 89
imp 1230 1242
imp 1243 89
all 1244
imp 1023 89
imp 1246 89
all 1247
imp 1248 89
imp 1001 1249
imp 309 1250
all 1251
all 1252
imp 447 206
+ 163 1
= 1255 142
imp 1256 89
imp 345 1257
imp 1258 89
imp 1259 89
all 1260
imp 1261 89
imp 453 1262
imp 1263 89
imp 1254 1264
imp 1265 89
imp 1266 119
imp 658 1267
all 1268
all 1269
all 1270
all 1271
= 1255 17
imp 1273 89
imp 345 1274
imp 1275 89
imp 1276 89
all 1277
imp 1278 89
imp 453 1279
imp 1280 89
imp 1254 1281
imp 1282 89
imp 1283 264
imp 276 1284
all 1285
all 1286
all 1287
imp 316 256
all 1289
imp 1001 89
imp 316 1291
all 1292
imp 316 1293
all 1294
imp 280 89
imp 893 89
imp 1296 1297
imp 991 1298
imp 989 1299
all 1300
all 1301
all 1302
imp 498 898
all 1304
imp 1305 868
all 1306
all 1307
all 1308
= 993 646
imp 1310 89
all 1311
imp 1312 89
imp 1313 89
imp 316 1314
all 1315
imp 1293 89
imp 1024 1317
imp 1318 89
imp 1319 89
imp 869 1320
imp 1321 89
imp 1316 1322
imp 1322 1316
imp 1324 89
imp 1323 1325
imp 1326 89
all 1327
all 1328
* 51 5
s 1330
= 287 1331
imp 1332 89
all 1333
imp 1334 89
* 1 1331
+ 1336 51
= 17 1337
imp 1338 89
all 1339
imp 1340 89
imp 1341 89
imp 1335 1342
imp 1343 89
= 184 0
imp 1345 89
all 1346
imp 1347 89
* 183 127
s 1349
= 7 1350
imp 1351 89
all 1352
imp 1353 89
* 1 1350
+ 1355 5
= 142 1356
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
imp 1354 1361
imp 1362 89
* 5 547
s 1364
+ 1365 1
s 183
* 1367 127
s 1368
= 1366 1369
imp 1370 89
all 1371
imp 1372 89
* 1 1369
+ 1374 1364
= 142 1375
imp 1376 89
all 1377
imp 1378 89
imp 1379 89
imp 1373 1380
imp 1381 89
imp 1363 1382
imp 1348 1383
all 1384
all 1385
imp 1344 89
imp 1386 1387
imp 1388 89
imp 1389 89
imp 1344 1390
imp 1391 89
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
all 1396
imp 1397 89
all 1398
= 252 69
imp 1400 89
all 1401
imp 1402 89
imp 256 1403
imp 477 1404
all 1405
all 1406
= 8 127
imp 1408 89
all 1409
imp 1410 89
imp 1411 295
imp 256 1412
all 1413
imp 136 89
imp 1414 1415
imp 1416 89
imp 1417 89
imp 256 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
all 1423
all 1424
* 1350 1
+ 1426 5
= 1427 142
imp 1428 89
all 1429
imp 1430 89
imp 1431 89
imp 1354 1432
imp 1433 89
imp 1434 1363
all 1435
all 1436
all 1437
all 1438
imp 1363 89
all 1440
imp 1441 89
all 1442
all 1443
all 1444
* 5 992
s 1446
= 58 1447
imp 1448 89
all 1449
imp 1450 89
imp 256 1451
all 1452
* 646 59
* 163 70
= 1454 1455
all 1456
all 1457
all 1458
all 1459
= 8 142
imp 1461 89
all 1462
imp 1463 89
imp 1464 621
imp 256 1465
all 1466
* 183 547
s 1468
* 1469 5
* 410 547
s 1471
* 1472 1
s 1473
= 1470 1474
imp 1475 89
all 1476
imp 1477 89
imp 1478 89
all 1479
imp 1480 89
imp 299 1481
imp 794 1482
imp 1467 1483
imp 760 1484
all 1485
all 1486
all 1487
all 1488
s 70
* 5 1490
+ 1491 1
* 17 1492
s 1493
s 69
* 1495 1490
= 1494 1496
all 1497
all 1498
all 1499
imp 219 303
imp 256 1501
all 1502
* 6 142
s 1504
* 1505 1
* 410 142
s 1507
* 1508 17
s 1509
= 1506 1510
imp 1511 89
all 1512
imp 1513 89
imp 432 1514
all 1515
imp 1516 89
all 1517
imp 1518 89
imp 1503 1519
imp 477 1520
all 1521
all 1522
s 415
+ 646 5
* 1524 1525
+ 17 1526
* 1 1525
+ 1528 17
* 1529 410
+ 1530 5
= 1527 1531
all 1532
all 1533
all 1534
all 1535
= 184 1508
imp 1537 89
all 1538
imp 1539 89
* 1 1508
+ 1541 17
= 547 1542
imp 1543 89
all 1544
imp 1545 89
imp 1546 89
imp 1540 1547
imp 1548 89
* 1508 1
= 1550 5
imp 1551 89
all 1552
imp 1553 89
+ 547 5
= 1555 1542
imp 1556 89
all 1557
imp 1558 89
imp 1559 89
imp 1540 1560
imp 1561 89
imp 1554 1562
imp 1549 1563
all 1564
all 1565
all 1566
all 1567
all 1568
imp 1411 498
imp 256 1570
all 1571
= 5 1542
imp 1573 89
all 1574
imp 1575 89
imp 1576 89
imp 1540 1577
imp 1578 89
= 184 547
imp 1580 89
all 1581
imp 1582 89
* 183 827
s 1584
= 7 1585
imp 1586 89
all 1587
imp 1588 89
v n7
* 1 1585
+ 1591 5
= 1590 1592
imp 1593 89
all 1594
imp 1595 89
imp 1596 89
imp 1589 1597
imp 1598 89
= 127 1592
imp 1600 89
all 1601
imp 1602 89
imp 1603 89
imp 1589 1604
imp 1605 89
imp 1599 1606
imp 1583 1607
all 1608
all 1609
imp 1610 89
imp 1579 1611
imp 1612 89
imp 1613 89
all 1614
imp 1615 89
imp 1411 1616
imp 1572 1617
imp 453 1618
all 1619
all 1620
all 1621
all 1622
imp 1363 1464
all 1624
all 1625
all 1626
all 1627
= 184 410
imp 1629 89
all 1630
imp 1631 89
+ 415 17
= 1633 142
imp 1634 89
all 1635
imp 1636 89
imp 1637 89
imp 1632 1638
imp 1639 89
= 416 142
imp 1641 89
all 1642
imp 1643 89
imp 1644 89
imp 414 1645
imp 1646 89
imp 1647 119
imp 1640 1648
all 1649
all 1650
all 1651
all 1652
imp 1363 1434
all 1654
all 1655
all 1656
all 1657
= 7 1508
imp 1659 89
all 1660
imp 1661 89
+ 1541 5
= 547 1663
imp 1664 89
all 1665
imp 1666 89
imp 1667 89
imp 1662 1668
imp 1669 89
imp 1670 119
imp 1549 1671
all 1672
all 1673
all 1674
all 1675
all 1676
= 143 5
imp 1678 89
all 1679
imp 1680 89
* 183 142
s 1682
= 7 1683
imp 1684 89
all 1685
imp 1686 89
* 1 1683
+ 1688 5
= 127 1689
imp 1690 89
all 1691
imp 1692 89
imp 1693 89
imp 1687 1694
imp 1695 89
imp 1599 1696
imp 1583 1697
all 1698
all 1699
imp 1700 89
all 1701
imp 1702 89
imp 1681 1703
imp 1414 1704
imp 256 1705
all 1706
all 1707
all 1708
all 1709
s 681
= 696 1711
imp 1712 89
all 1713
imp 1714 89
* 1 1711
+ 1716 127
= 17 1717
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
imp 1715 1722
imp 1723 89
= 184 827
imp 1725 89
all 1726
imp 1727 89
* 183 1590
s 1729
= 7 1730
imp 1731 89
all 1732
imp 1733 89
v n8
* 1 1730
+ 1736 5
= 1735 1737
imp 1738 89
all 1739
imp 1740 89
imp 1741 89
imp 1734 1742
imp 1743 89
imp 1744 1363
imp 1728 1745
all 1746
all 1747
imp 1748 89
imp 1724 1749
imp 1750 89
imp 1751 89
all 1752
imp 1753 89
imp 1754 89
all 1755
imp 1756 89
all 1757
all 1758
all 1759
all 1760
* 183 1735
s 1762
= 7 1763
imp 1764 89
all 1765
imp 1766 89
v n9
* 1 1763
+ 1769 5
= 1768 1770
imp 1771 89
all 1772
imp 1773 89
imp 1774 89
imp 1767 1775
imp 1776 89
imp 1777 1599
imp 1583 1778
all 1779
all 1780
= 184 127
imp 1782 89
all 1783
imp 1784 89
= 547 1689
imp 1786 89
all 1787
imp 1788 89
imp 1789 89
imp 1687 1790
imp 1791 89
imp 1792 1599
imp 1785 1793
imp 1781 1794
all 1795
all 1796
all 1797
all 1798
all 1799
all 1800
all 1801
* 5 1590
s 1803
+ 1804 1
= 1805 1369
imp 1806 89
all 1807
imp 1808 89
+ 1374 1803
= 142 1810
imp 1811 89
all 1812
imp 1813 89
imp 1814 89
imp 1809 1815
imp 1816 89
imp 1363 1817
imp 1728 1818
all 1819
all 1820
imp 1724 89
imp 1821 1822
imp 1823 89
imp 1824 89
imp 1344 1825
imp 1826 89
imp 1827 89
all 1828
imp 1829 89
imp 1830 89
all 1831
imp 1832 89
s 827
= 184 1834
imp 1835 89
all 1836
imp 1837 89
imp 1838 1818
all 1839
all 1840
* 127 547
s 1842
+ 1843 1
s 674
* 1845 5
s 1846
= 1844 1847
imp 1848 89
all 1849
imp 1850 89
* 1 1847
+ 1852 1842
= 17 1853
imp 1854 89
all 1855
imp 1856 89
imp 1857 89
imp 1851 1858
imp 1859 89
imp 1860 89
imp 1841 1861
imp 1862 89
imp 1863 89
imp 1344 1864
imp 1865 89
imp 1866 89
all 1867
imp 1868 89
imp 1869 89
all 1870
imp 1871 89
imp 1833 1872
all 1873
all 1874
all 1875
imp 1833 89
all 1877
imp 1878 89
all 1879
all 1880
* 5 827
s 1882
+ 1883 1
= 1884 1369
imp 1885 89
all 1886
imp 1887 89
+ 1374 1882
= 142 1889
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
imp 1888 1894
imp 1895 89
imp 1363 1896
imp 1348 1897
all 1898
all 1899
= 696 1331
imp 1901 89
all 1902
imp 1903 89
+ 1336 127
= 17 1905
imp 1906 89
all 1907
imp 1908 89
imp 1909 89
imp 1904 1910
imp 1911 89
imp 1912 89
imp 1900 1913
imp 1914 89
imp 1915 89
imp 1344 1916
imp 1917 89
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
all 1922
imp 1923 89
imp 1924 308
all 1925
all 1926
= 696 1847
imp 1928 89
all 1929
imp 1930 89
+ 1852 127
= 17 1932
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
imp 1931 1937
imp 1938 89
imp 1939 89
imp 1841 1940
imp 1941 89
imp 1942 89
imp 1344 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
imp 1948 89
all 1949
imp 1950 89
= 184 1590
imp 1952 89
all 1953
imp 1954 89
* 5 1735
s 1956
+ 1957 1
= 1958 1369
imp 1959 89
all 1960
imp 1961 89
+ 1374 1956
= 142 1963
imp 1964 89
all 1965
imp 1966 89
imp 1967 89
imp 1962 1968
imp 1969 89
imp 1363 1970
imp 1955 1971
all 1972
all 1973
* 676 5
s 1975
= 696 1976
imp 1977 89
all 1978
imp 1979 89
* 1 1976
+ 1981 127
= 17 1982
imp 1983 89
all 1984
imp 1985 89
imp 1986 89
imp 1980 1987
imp 1988 89
imp 1989 89
imp 1974 1990
imp 1991 89
imp 1992 89
imp 1344 1993
imp 1994 89
imp 1995 89
all 1996
imp 1997 89
imp 1998 89
all 1999
imp 2000 89
* 1 127
= 5 2002
imp 2003 89
imp 2001 2004
imp 2005 89
imp 2006 89
all 2007
imp 2008 89
imp 1951 2009
all 2010
all 2011
all 2012
= 675 1976
imp 2014 89
all 2015
imp 2016 89
+ 1981 142
= 17 2018
imp 2019 89
all 2020
imp 2021 89
imp 2022 89
imp 2017 2023
imp 2024 89
imp 2025 89
imp 1974 2026
imp 2027 89
imp 2028 89
imp 1344 2029
imp 2030 89
imp 2031 89
all 2032
imp 2033 89
imp 2034 89
all 2035
imp 2036 89
imp 2001 119
imp 2037 2038
all 2039
all 2040
all 2041
all 2042
* 5 1768
s 2044
+ 2045 1
= 2046 1369
imp 2047 89
all 2048
imp 2049 89
+ 1374 2044
= 142 2051
imp 2052 89
all 2053
imp 2054 89
imp 2055 89
imp 2050 2056
imp 2057 89
imp 1363 2058
imp 1728 2059
all 2060
all 2061
imp 2062 1822
imp 2063 89
imp 2064 89
imp 1344 2065
imp 2066 89
imp 2067 89
all 2068
imp 2069 89
imp 2070 89
all 2071
imp 2072 89
+ 1735 827
= 184 2074
imp 2075 89
all 2076
imp 2077 89
imp 2078 2059
all 2079
all 2080
* 547 127
s 2082
+ 2083 1
+ 827 142
s 2085
* 2086 5
s 2087
= 2084 2088
imp 2089 89
all 2090
imp 2091 89
* 1 2088
+ 2093 2082
= 17 2094
imp 2095 89
all 2096
imp 2097 89
imp 2098 89
imp 2092 2099
imp 2100 89
imp 2101 89
imp 2081 2102
imp 2103 89
imp 2104 89
imp 1344 2105
imp 2106 89
imp 2107 89
all 2108
imp 2109 89
imp 2110 89
all 2111
imp 2112 89
imp 2073 2113
all 2114
all 2115
imp 1833 2116
all 2117
all 2118
all 2119
= 184 1735
imp 2121 89
all 2122
imp 2123 89
imp 2124 2059
all 2125
all 2126
* 1834 5
s 2128
= 675 2129
imp 2130 89
all 2131
imp 2132 89
* 1 2129
+ 2134 142
= 17 2135
imp 2136 89
all 2137
imp 2138 89
imp 2139 89
imp 2133 2140
imp 2141 89
imp 2142 89
imp 2127 2143
imp 2144 89
imp 2145 89
imp 1344 2146
imp 2147 89
imp 2148 89
all 2149
imp 2150 89
imp 2151 89
all 2152
imp 2153 89
imp 1955 2059
all 2155
all 2156
imp 2157 1990
imp 2158 89
imp 2159 89
imp 1344 2160
imp 2161 89
imp 2162 89
all 2163
imp 2164 89
imp 2165 89
all 2166
imp 2167 89
imp 2168 267
imp 2154 2169
imp 147 2170
all 2171
all 2172
all 2173
all 2174
all 2175
= 184 51
imp 2177 89
all 2178
imp 2179 89
imp 2180 1383
all 2181
all 2182
* 286 5
s 2184
= 696 2185
imp 2186 89
all 2187
imp 2188 89
* 1 2185
+ 2190 127
= 17 2191
imp 2192 89
all 2193
imp 2194 89
imp 2195 89
imp 2189 2196
imp 2197 89
imp 2198 89
imp 2183 2199
imp 2200 89
imp 2201 89
imp 1344 2202
imp 2203 89
imp 2204 89
all 2205
imp 2206 89
imp 2207 89
all 2208
imp 2209 89
all 2210
= 17 51
imp 2212 89
imp 997 89
imp 316 2214
all 2215
imp 2216 1126
imp 2217 89
imp 1293 2218
imp 2218 1293
imp 2220 89
imp 2219 2221
imp 2222 89
imp 1833 2223
imp 1013 2224
imp 2213 2225
all 2226
all 2227
all 2228
imp 219 89
imp 1021 2230
imp 2231 89
imp 2232 89
imp 316 2233
imp 2234 89
imp 2235 89
all 2236
imp 2237 89
imp 1001 2238
imp 291 2239
all 2240
all 2241
imp 979 89
imp 1224 2243
imp 2244 89
imp 2245 89
imp 1288 2246
imp 2247 89
imp 2248 89
imp 1253 2249
imp 2250 89
imp 2251 89
imp 1029 2252
imp 2253 89
imp 2254 89
imp 1010 2255
imp 2256 89
imp 2257 89
imp 387 2258
imp 2259 89
imp 2260 89
imp 356 2261
imp 2262 89
imp 2263 89
imp 341 2264
imp 2265 89
imp 2266 89
imp 321 2267
imp 2268 89
imp 1881 89
imp 2242 2270
imp 2271 89
imp 2272 89
imp 2229 2273
imp 2274 89
imp 2275 89
imp 1329 2276
imp 2277 89
imp 2278 89
imp 1295 2279
imp 2280 89
imp 2281 89
imp 2269 2282
imp 2283 89
* 51 827
s 2285
= 287 2286
imp 2287 89
all 2288
imp 2289 89
* 1 2286
+ 2291 51
= 1590 2292
imp 2293 89
all 2294
imp 2295 89
imp 2296 89
imp 2290 2297
imp 2298 89
* 51 142
s 2300
= 287 2301
imp 2302 89
all 2303
imp 2304 89
* 1 2301
+ 2306 51
= 547 2307
imp 2308 89
all 2309
imp 2310 89
imp 2311 89
imp 2305 2312
imp 2313 89
* 410 827
s 2315
= 184 2316
imp 2317 89
all 2318
imp 2319 89
* 1 2316
+ 2321 17
= 1590 2322
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
imp 2320 2327
imp 2328 89
= 696 827
imp 2330 89
all 2331
imp 2332 89
* 410 1768
s 2334
= 184 2335
imp 2336 89
all 2337
imp 2338 89
v n10
* 1 2335
+ 2341 17
= 2340 2342
imp 2343 89
all 2344
imp 2345 89
imp 2346 89
imp 2339 2347
imp 2348 89
* 410 1590
s 2350
= 7 2351
imp 2352 89
all 2353
imp 2354 89
* 1 2351
+ 2356 5
= 1735 2357
imp 2358 89
all 2359
imp 2360 89
imp 2361 89
imp 2355 2362
imp 2363 89
imp 471 447
+ 851 1
= 2366 5
imp 2367 89
imp 432 2368
imp 2369 89
imp 2370 89
all 2371
imp 2372 89
imp 477 2373
imp 2374 89
imp 2365 2375
imp 2376 89
s 846
+ 2378 1
s 676
v n11
* 2380 2381
s 2382
= 2379 2383
imp 2384 89
all 2385
imp 2386 89
v n12
* 1 2383
+ 2389 846
= 2388 2390
imp 2391 89
all 2392
imp 2393 89
imp 2394 89
imp 2387 2395
imp 2396 89
* 2380 1768
s 2398
= 7 2399
imp 2400 89
all 2401
imp 2402 89
* 1 2399
+ 2404 5
= 2340 2405
imp 2406 89
all 2407
imp 2408 89
imp 2409 89
imp 2403 2410
imp 2411 89
imp 2412 89
imp 2397 2413
imp 2414 89
imp 2415 89
imp 267 2416
imp 2417 89
imp 2418 89
imp 2377 2419
imp 2420 89
imp 2421 89
all 2422
imp 2423 89
imp 2424 89
all 2425
imp 2426 89
imp 2364 2427
imp 2349 2428
imp 2333 2429
all 2430
all 2431
all 2432
imp 2433 119
imp 1670 2434
imp 2329 2435
imp 2314 2436
imp 2299 2437
all 2438
all 2439
all 2440
all 2441
all 2442
all 2443
all 2444
* 51 547
s 2446
= 287 2447
imp 2448 89
all 2449
imp 2450 89
* 1 2447
+ 2452 51
= 827 2453
imp 2454 89
all 2455
imp 2456 89
imp 2457 89
imp 2451 2458
imp 2459 89
= 7 1469
imp 2461 89
all 2462
imp 2463 89
* 1 1469
+ 2465 5
= 827 2466
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
imp 2464 2471
imp 2472 89
* 410 1735
s 2474
= 184 2475
imp 2476 89
all 2477
imp 2478 89
* 1 2475
+ 2480 17
= 1768 2481
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
imp 2479 2486
imp 2487 89
= 7 2316
imp 2489 89
all 2490
imp 2491 89
+ 2321 5
= 1590 2493
imp 2494 89
all 2495
imp 2496 89
imp 2497 89
imp 2492 2498
imp 2499 89
* 5 17
s 2501
+ 2502 1
* 1106 1735
s 2504
= 2503 2505
imp 2506 89
all 2507
imp 2508 89
* 1 2505
+ 2510 2501
= 1768 2511
imp 2512 89
all 2513
imp 2514 89
imp 2515 89
imp 2509 2516
imp 2517 89
imp 2500 2518
imp 2488 2519
imp 700 2520
all 2521
all 2522
all 2523
imp 2473 303
imp 764 2525
all 2526
all 2527
imp 2524 2528
imp 2473 2529
imp 2460 2530
all 2531
all 2532
all 2533
all 2534
all 2535
all 2536
= 7 286
imp 2538 89
all 2539
imp 2540 89
imp 2541 336
imp 291 2542
all 2543
imp 2544 89
imp 329 2545
imp 2546 89
imp 2547 89
imp 1213 2548
imp 2549 89
imp 329 2550
all 2551
* 286 17
+ 2553 51
= 7 2554
imp 2555 89
all 2556
imp 2557 89
imp 2558 304
imp 291 2559
all 2560
+ 2184 51
* 2562 1
= 2563 17
imp 2564 89
all 2565
imp 2566 89
imp 2567 89
= 325 17
imp 2569 89
all 2570
imp 2571 89
imp 2572 89
s 2554
s 2574
= 7 2575
imp 2576 89
all 2577
imp 2578 89
imp 2579 304
imp 291 2580
all 2581
imp 2573 2582
imp 2568 2583
imp 2561 2584
all 2585
all 2586
imp 307 962
imp 1017 2588
imp 291 2589
imp 956 2590
all 2591
all 2592
= 70 17
imp 2594 89
all 2595
imp 2596 89
imp 432 304
imp 291 2598
all 2599
imp 2600 89
imp 2597 2601
imp 2602 89
imp 2603 89
imp 956 2604
imp 2605 89
imp 307 2606
imp 1017 2607
imp 291 2608
imp 956 2609
all 2610
all 2611
imp 299 336
imp 291 2613
all 2614
imp 2615 89
imp 291 2616
imp 2617 89
imp 316 2618
imp 2618 316
imp 2620 89
imp 2619 2621
imp 2622 89
all 2623
imp 307 89
imp 295 2625
imp 2626 89
imp 2627 89
imp 291 2628
imp 2629 89
imp 2630 316
all 2631
all 2632
imp 991 280
imp 893 2634
imp 2634 893
imp 2636 89
imp 2635 2637
imp 2638 89
imp 989 2639
all 2640
all 2641
all 2642
* 1106 1768
s 2644
= 2503 2645
imp 2646 89
all 2647
imp 2648 89
* 1 2645
+ 2650 2501
= 2340 2651
imp 2652 89
all 2653
imp 2654 89
imp 2655 89
imp 2649 2656
imp 2657 89
imp 2364 2658
imp 2349 2659
imp 2333 2660
all 2661
all 2662
all 2663
imp 1599 316
imp 1583 2665
all 2666
all 2667
* 6 547
s 2669
= 696 2670
imp 2671 89
all 2672
imp 2673 89
* 1 2670
+ 2675 127
= 827 2676
imp 2677 89
all 2678
imp 2679 89
imp 2680 89
imp 2674 2681
imp 2682 89
imp 2683 89
imp 345 2684
imp 2685 89
imp 2686 89
all 2687
imp 2688 89
imp 2668 2689
imp 2664 2690
imp 267 2691
imp 2500 2692
imp 2299 2693
imp 962 2694
all 2695
all 2696
all 2697
all 2698
all 2699
all 2700
all 2701
= 69 70
imp 2703 119
imp 453 2704
all 2705
all 2706
all 2707
imp 1224 89
imp 2708 2709
imp 2710 89
imp 2711 89
imp 2702 2712
imp 2713 89
imp 2714 89
imp 2633 2715
imp 2716 89
imp 2717 89
imp 2612 2718
imp 2719 89
imp 2720 89
imp 2587 2721
imp 2722 89
imp 2723 89
imp 2552 2724
imp 2725 89
imp 2726 89
imp 341 2727
imp 2728 89
imp 2729 89
imp 2537 2730
imp 2731 89
imp 2732 89
imp 2445 2733
imp 2734 89
imp 2735 89
imp 1761 2736
imp 2737 89
+ 127 17
= 2739 8
imp 717 2740
imp 716 2741
all 2742
all 2743
all 2744
all 2745
= 286 0
imp 2747 310
= 252 286
imp 2749 89
all 2750
imp 2751 89
+ 325 5
= 2753 17
imp 2754 89
all 2755
imp 2756 89
imp 2757 89
imp 2541 2758
imp 2759 89
imp 2752 2760
imp 2761 89
imp 2748 2762
imp 2763 89
imp 207 308
imp 2764 2765
all 2766
all 2767
+ 1 1
= 5 2769
imp 2770 89
all 2771
imp 2772 89
imp 2773 329
imp 329 2773
imp 2775 89
imp 2774 2776
imp 2777 89
all 2778
+ 17 142
+ 2780 548
+ 17 127
+ 2782 550
= 2781 2783
imp 2784 89
all 2785
imp 2786 89
imp 2787 89
all 2788
imp 2789 89
imp 2790 558
all 2791
all 2792
all 2793
all 2794
imp 558 2790
all 2796
all 2797
all 2798
all 2799
+ 2739 583
= 582 2801
imp 2802 89
all 2803
imp 2804 89
imp 2805 89
all 2806
imp 2807 89
imp 2808 280
imp 280 2808
imp 2810 89
imp 2809 2811
imp 2812 89
all 2813
all 2814
all 2815
+ 2782 1
= 2817 5
imp 2818 89
all 2819
imp 2820 89
imp 201 2821
imp 591 2822
all 2823
all 2824
all 2825
+ 5 127
= 184 2827
imp 2828 89
all 2829
imp 2830 89
imp 2831 123
imp 591 2832
all 2833
all 2834
all 2835
imp 432 119
imp 1785 2837
imp 591 2838
all 2839
all 2840
all 2841
+ 17 272
= 535 2843
imp 2844 89
all 2845
imp 2846 89
imp 2847 89
all 2848
imp 2849 89
all 2850
all 2851
* 0 5
+ 127 2853
+ 17 48
= 2854 2855
imp 2856 89
all 2857
imp 2858 89
imp 2859 89
all 2860
imp 2861 89
imp 2862 119
imp 119 2862
imp 2864 89
imp 2863 2865
imp 2866 89
all 2867
all 2868
= 142 0
= 5 127
imp 2870 2871
= 252 547
imp 2873 89
all 2874
imp 2875 89
+ 550 17
= 2877 142
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
imp 1583 2882
imp 2883 89
imp 2876 2884
imp 2885 89
imp 2872 2886
imp 2887 89
imp 2870 472
+ 550 5
= 2890 127
imp 2891 89
all 2892
imp 2893 89
imp 2894 89
imp 710 2895
imp 2896 89
imp 2876 2897
imp 2898 89
imp 2889 2899
imp 2900 89
* 827 5
+ 547 2902
* 827 1
+ 142 2904
= 2903 2905
imp 2906 89
all 2907
imp 2908 89
imp 2909 89
all 2910
imp 2911 89
imp 2912 119
imp 119 2912
imp 2914 89
imp 2913 2915
imp 2916 89
imp 2901 2917
imp 2888 2918
all 2919
all 2920
all 2921
all 2922
all 2923
imp 447 2871
+ 272 17
= 2926 142
imp 2927 89
all 2928
imp 2929 89
imp 2930 89
imp 1785 2931
imp 2932 89
imp 453 2933
imp 2934 89
imp 2925 2935
imp 2936 89
imp 465 119
imp 2937 2938
all 2939
all 2940
all 2941
all 2942
= 478 0
imp 2944 89
all 2945
imp 2946 89
imp 2947 89
imp 299 2948
imp 2949 89
imp 477 2950
imp 2951 89
imp 664 2952
imp 2953 89
imp 2954 206
all 2955
all 2956
= 70 127
imp 2958 89
all 2959
imp 2960 89
imp 206 2961
imp 2961 206
imp 2963 89
imp 2962 2964
imp 2965 89
imp 489 2966
all 2967
all 2968
all 2969
+ 142 69
+ 127 70
= 2971 2972
imp 2973 89
all 2974
imp 2975 89
imp 2976 89
all 2977
imp 2978 89
imp 471 448
= 478 142
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
imp 299 2985
imp 2986 89
imp 477 2987
imp 2988 89
imp 2980 2989
imp 2990 89
imp 2991 472
all 2992
imp 201 2993
imp 2979 2994
all 2995
all 2996
all 2997
imp 2764 206
all 2999
imp 2773 3000
imp 3000 2773
imp 3002 89
imp 3001 3003
imp 3004 89
all 3005
imp 2773 89
imp 2764 308
all 3008
imp 3007 3009
imp 3009 3007
imp 3011 89
imp 3010 3012
imp 3013 89
all 3014
= 51 2769
imp 3016 89
all 3017
imp 3018 89
imp 3019 89
+ 127 2184
+ 17 325
= 3021 3022
imp 3023 89
all 3024
imp 3025 89
imp 3026 89
all 3027
imp 3028 89
= 17 2769
imp 3030 89
all 3031
imp 3032 89
imp 3033 2773
imp 2773 3033
imp 3035 89
imp 3034 3036
imp 3037 89
imp 3029 3038
imp 3038 3029
imp 3040 89
imp 3039 3041
imp 3042 89
all 3043
all 3044
+ 148 548
+ 2739 550
= 3046 3047
imp 3048 89
all 3049
imp 3050 89
imp 3051 89
all 3052
imp 3053 89
imp 3054 558
all 3055
all 3056
all 3057
all 3058
imp 558 3054
all 3060
all 3061
all 3062
all 3063
= 18 2769
imp 3065 89
all 3066
imp 3067 89
imp 3068 3038
imp 3038 3068
imp 3070 89
imp 3069 3071
imp 3072 89
all 3073
all 3074
+ 5 51
= 3076 2769
imp 3077 89
all 3078
imp 3079 89
imp 3080 3007
imp 3007 3080
imp 3082 89
imp 3081 3083
imp 3084 89
all 3085
imp 2747 755
= 184 286
imp 3088 89
all 3089
imp 3090 89
+ 325 17
= 3092 127
imp 3093 89
all 3094
imp 3095 89
imp 3096 89
imp 3091 3097
imp 3098 89
imp 2752 3099
imp 3100 89
imp 3087 3101
imp 3102 89
+ 17 51
= 1 3104
imp 2747 3105
+ 127 51
= 2753 3107
imp 3108 89
all 3109
imp 3110 89
imp 3111 89
imp 2541 3112
imp 3113 89
imp 2752 3114
imp 3115 89
imp 3106 3116
imp 3117 89
= 8 51
imp 3118 3119
imp 3103 3120
all 3121
all 3122
all 3123
= 5 3104
imp 2747 3125
= 3092 3107
imp 3127 89
all 3128
imp 3129 89
imp 3130 89
imp 3091 3131
imp 3132 89
imp 2752 3133
imp 3134 89
imp 3126 3135
imp 3136 89
imp 2747 472
= 2753 127
imp 3139 89
all 3140
imp 3141 89
imp 3142 89
imp 2541 3143
imp 3144 89
imp 2752 3145
imp 3146 89
imp 3138 3147
imp 3148 89
imp 3149 3119
imp 3137 3150
all 3151
all 3152
all 3153
imp 3154 89
imp 2738 3155
imp 3156 89
hyp
mp 2284 3158 3158
mp 2738 3158 3158
mp 3154 3160 3158
intro 3161
mp 3157 3159 3162
intro 3163
intro 3164
= 18 1
imp 2747 2871
= 3092 142
imp 3168 89
all 3169
imp 3170 89
imp 3171 89
imp 3091 3172
imp 3173 89
imp 2752 3174
imp 3175 89
imp 3167 3176
imp 3177 89
= 1 3107
imp 2747 3179
+ 142 51
= 2753 3181
imp 3182 89
all 3183
imp 3184 89
imp 3185 89
imp 2541 3186
imp 3187 89
imp 2752 3188
imp 3189 89
imp 3180 3190
imp 3191 89
imp 3192 3119
imp 3178 3193
= 5 142
imp 2747 3195
= 3092 547
imp 3197 89
all 3198
imp 3199 89
imp 3200 89
imp 3091 3201
imp 3202 89
imp 2752 3203
imp 3204 89
imp 3196 3205
imp 3206 89
= 1 3181
imp 2747 3208
+ 547 51
= 2753 3210
imp 3211 89
all 3212
imp 3213 89
imp 3214 89
imp 2541 3215
imp 3216 89
imp 2752 3217
imp 3218 89
imp 3209 3219
imp 3220 89
imp 3221 3119
imp 3207 3222
all 3223
spec 3123 17 3158
spec 3224 1 3225
spec 3194 5 3226
mp 3149 3227 3158
mp 3137 3228 3158
= 25 42
spec 15 5 3158
spec 3230 1 3231
subst 3166 13 51 3229 3232
intro 3233
intro 3234
gen 3235
gen 3236
gen 3237
mp 3154 3165 3238
intro 3239
= 127 2769
imp 3241 89
all 3242
imp 3243 89
imp 3244 89
+ 51 0
add0 51
law 3247
= 18 252
imp 119 3249
imp 2212 3250
= 142 5
= 148 8
imp 717 3253
imp 3252 3254
all 3255
all 3256
spec 2745 5 3158
spec 3257 1 3258
spec 2743 51 3259
spec 3251 0 3260
imp 2747 448
= 2753 142
imp 3263 89
all 3264
imp 3265 89
imp 3266 89
imp 2541 3267
imp 3268 89
imp 2752 3269
imp 3270 89
imp 3262 3271
imp 3272 89
imp 3273 308
all 3274
imp 3245 3275
imp 3275 3245
imp 3277 89
imp 3276 3278
spec 3014 17 3158
mp 3276 3158 3158
intro 3281
intro 3282
mp 3279 3280 3283
intro 3284
dne 3285
mp 3245 3286 3158
spec 3274 5 3287
mp 3103 3288 3158
mp 1125 3261 3289
imp 3192 206
= 3107 2769
imp 3292 89
all 3293
imp 3294 89
all 3291
imp 3295 3296
imp 3296 3295
imp 3298 89
imp 3297 3299
spec 3005 3104 3158
mp 3297 3158 3158
intro 3302
intro 3303
mp 3300 3301 3304
intro 3305
dne 3306
imp 3295 3245
imp 3245 3295
imp 3309 89
imp 3308 3310
spec 3085 17 3158
mp 3309 3158 3158
intro 3313
intro 3314
mp 3311 3312 3315
intro 3316
dne 3317
mp 3245 3318 3158
mp 3295 3307 3319
spec 3291 1 3320
mp 3118 3321 3158
mp 206 3290 3322
subst 3166 3246 51 3248 3323
mp 3119 3158 3324
intro 3325
+ 0 51
spec 3 51 3158
= 18 2
imp 119 3329
imp 447 3330
spec 2743 0 3259
spec 3331 51 3332
imp 3273 206
all 3334
imp 3244 3335
imp 3335 3244
imp 3337 89
imp 3336 3338
spec 3005 17 3158
mp 3336 3158 3158
intro 3341
intro 3342
mp 3339 3340 3343
intro 3344
dne 3345
mp 3244 3346 3158
spec 3334 5 3347
mp 3103 3348 3158
mp 471 3333 3349
imp 3192 308
imp 3295 89
all 3351
imp 3352 3353
imp 3353 3352
imp 3355 89
imp 3354 3356
spec 3014 3104 3158
mp 3354 3158 3158
intro 3359
intro 3360
mp 3357 3358 3361
intro 3362
dne 3363
mp 3308 3158 3158
intro 3365
intro 3366
mp 3311 3312 3367
intro 3368
dne 3369
mp 3295 3370 3158
mp 3244 3371 3158
intro 3372
mp 3352 3364 3373
spec 3351 1 3374
mp 3118 3375 3158
mp 308 3350 3376
subst 3166 3327 51 3328 3377
mp 3119 3158 3378
intro 3379
mp 3245 3326 3380
intro 3381
dne 3382
intro 3383
intro 3384
gen 3385
gen 3386
gen 3387
mp 3124 3240 3388
intro 3389
imp 2773 3019
imp 3019 2773
imp 3392 89
imp 3391 3393
imp 3394 89
imp 3080 3395
imp 3395 3080
imp 3397 89
imp 3396 3398
spec 3074 1 3158
spec 3073 51 3400
mp 3396 3158 3158
intro 3402
intro 3403
mp 3399 3401 3404
intro 3405
dne 3406
mp 3080 3407 3158
mp 3391 3158 3158
intro 3409
intro 3410
mp 3394 3408 3411
intro 3412
dne 3413
mp 2773 3414 3158
mp 3019 3158 3415
intro 3416
intro 3417
mp 3081 3158 3418
mp 3397 3158 3158
intro 3420
intro 3421
mp 3399 3401 3422
intro 3423
dne 3424
mp 2773 3158 3158
intro 3426
dne 3427
intro 3428
mp 3391 3158 3429
mp 3019 3158 3158
intro 3431
dne 3432
intro 3433
mp 3392 3430 3434
intro 3435
mp 3395 3425 3436
intro 3437
mp 3082 3419 3438
intro 3439
gen 3440
mp 3086 3390 3441
intro 3442
+ 142 2184
= 3444 3022
imp 3445 89
all 3446
imp 3447 89
imp 3448 89
all 3449
imp 3450 89
imp 3244 2773
imp 2773 3244
imp 3453 89
imp 3452 3454
imp 3455 89
imp 3451 3456
imp 3456 3451
imp 3458 89
imp 3457 3459
imp 3460 89
spec 3044 5 3158
spec 3461 1 3462
mp 3039 3158 3158
intro 3464
intro 3465
mp 3042 3463 3466
intro 3467
dne 3468
+ 2739 2184
+ 17 17
+ 3471 325
= 3470 3472
imp 3473 89
all 3474
imp 3475 89
imp 3476 89
all 3477
imp 3478 89
+ 148 2184
+ 2739 325
= 3480 3481
imp 3482 89
all 3483
imp 3484 89
imp 3485 89
all 3486
imp 3487 89
+ 127 325
= 3444 3489
imp 3490 89
all 3491
imp 3492 89
imp 3493 89
all 3494
imp 3495 89
imp 3488 3496
+ 547 17
+ 3498 2184
= 3499 3481
imp 3500 89
all 3501
imp 3502 89
imp 3503 89
all 3504
imp 3505 89
+ 547 2184
= 3507 3489
imp 3508 89
all 3509
imp 3510 89
imp 3511 89
all 3512
imp 3513 89
imp 3506 3514
all 3515
all 3497
all 3517
spec 3058 286 3158
spec 3518 5 3519
spec 3516 1 3520
spec 3497 1 3521
+ 0 2184
= 3523 3472
imp 3524 89
all 3525
imp 3526 89
imp 3527 89
all 3528
imp 3529 89
+ 0 325
= 3470 3531
imp 3532 89
all 3533
imp 3534 89
imp 3535 89
all 3536
imp 3537 89
+ 142 127
+ 3539 2184
= 3540 3531
imp 3541 89
all 3542
imp 3543 89
imp 3544 89
all 3545
imp 3546 89
= 3523 3022
imp 3548 89
all 3549
imp 3550 89
imp 3551 89
all 3552
imp 3553 89
= 3540 3022
imp 3555 89
all 3556
imp 3557 89
imp 3558 89
all 3559
imp 3560 89
imp 3554 3561
imp 3547 3562
+ 547 142
+ 3564 2184
= 3565 3489
imp 3566 89
all 3567
imp 3568 89
imp 3569 89
all 3570
imp 3571 89
= 3565 3022
imp 3573 89
all 3574
imp 3575 89
imp 3576 89
all 3577
imp 3578 89
imp 3029 3579
imp 3572 3580
all 3581
imp 3029 3451
imp 3496 3583
all 3584
all 3585
spec 579 286 3158
spec 3586 8 3587
spec 3582 0 3588
spec 3563 2769 3589
= 325 18
imp 3591 89
all 3592
imp 3593 89
+ 17 2184
= 3595 3531
imp 3596 89
all 3597
imp 3598 89
imp 3599 89
all 3600
imp 3601 89
imp 329 3602
spec 616 286 3158
spec 3603 8 3604
imp 3068 3594
imp 3594 3068
imp 3607 89
imp 3606 3608
spec 2778 8 3158
mp 3606 3158 3158
intro 3611
intro 3612
mp 3609 3610 3613
intro 3614
dne 3615
mp 3068 3616 3158
mp 3594 3605 3617
mp 3538 3590 3618
+ 3471 2184
= 3620 3531
imp 3621 89
all 3622
imp 3623 89
imp 3624 89
all 3625
imp 3626 89
+ 127 127
+ 3628 2184
= 3629 3022
imp 3630 89
all 3631
imp 3632 89
imp 3633 89
all 3634
imp 3635 89
+ 3628 325
= 3595 3637
imp 3638 89
all 3639
imp 3640 89
imp 3641 89
all 3642
imp 3643 89
imp 3636 3644
= 3595 3489
imp 3646 89
all 3647
imp 3648 89
imp 3649 89
all 3650
imp 3651 89
imp 3029 3652
all 3653
spec 603 286 3158
spec 3654 2769 3655
spec 3645 0 3656
+ 5 5
= 325 3658
imp 3659 89
all 3660
imp 3661 89
spec 3603 2769 3604
= 3658 2769
imp 3664 89
all 3665
imp 3666 89
imp 3667 3662
imp 3662 3667
imp 3669 89
imp 3668 3670
spec 2778 2769 3158
mp 3668 3158 3158
intro 3673
intro 3674
mp 3671 3672 3675
intro 3676
dne 3677
= 2769 2769
spec 3665 1 3158
refl 2769
law 3681
mp 3679 3680 3682
intro 3683
mp 3667 3678 3684
mp 3662 3663 3685
mp 3627 3657 3686
mp 3530 3619 3687
mp 3479 3522 3688
mp 3029 3469 3689
intro 3690
mp 3069 3158 3691
mp 3607 3158 3158
intro 3693
intro 3694
mp 3609 3610 3695
intro 3696
dne 3697
imp 3602 329
spec 545 286 3158
spec 3699 8 3700
= 3540 3637
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
all 3706
imp 3707 89
imp 3636 3561
imp 3708 3709
spec 3582 2769 3588
spec 3710 0 3711
imp 3496 3488
imp 3514 3506
all 3714
all 3713
all 3716
spec 3063 286 3158
spec 3717 5 3718
spec 3715 1 3719
spec 3713 1 3720
mp 3040 3158 3158
intro 3722
intro 3723
mp 3042 3463 3724
intro 3725
dne 3726
mp 3038 3727 3158
mp 3029 3721 3728
mp 3479 3712 3729
mp 3627 3730 3686
mp 3538 3701 3731
mp 3594 3698 3732
intro 3733
mp 3070 3692 3734
intro 3735
gen 3736
gen 3737
mp 3075 3443 3738
intro 3739
+ 547 127
+ 3741 2902
+ 3539 2904
= 3742 3743
imp 3744 89
all 3745
imp 3746 89
imp 3747 89
all 3748
imp 3749 89
* 1590 5
+ 2085 3751
* 1590 1
+ 3564 3753
= 3752 3754
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
all 3759
imp 3760 89
* 827 17
+ 3741 3762
= 3763 3743
imp 3764 89
all 3765
imp 3766 89
spec 3759 5 3158
spec 3765 1 3158
= 3763 1
+ 549 17
+ 547 3762
+ 3772 127
= 3773 1
+ 551 17
+ 142 2902
+ 3776 127
= 3777 1
* 1 547
+ 3779 2782
+ 3539 2902
= 1 3781
= 3781 1
+ 2782 3779
+ 127 142
+ 3785 1882
= 3786 1
+ 3779 127
+ 17 3788
+ 1882 1
+ 127 3790
+ 1882 128
= 3791 3792
+ 142 8
+ 5 143
= 3794 3795
all 3796
spec 34 17 3158
spec 3797 3779 3798
spec 3793 127 3799
+ 127 3779
+ 17 3801
+ 142 1882
+ 127 3803
= 3804 128
+ 1 142
= 143 3806
spec 15 127 3158
spec 3807 3779 3808
refl 3802
law 3810
subst 3805 3801 3788 3809 3811
+ 3785 1
+ 127 143
= 3813 3814
+ 142 5
+ 3816 1
= 3817 3794
all 3818
spec 23 17 3158
spec 3819 127 3820
spec 3815 3779 3821
subst 3787 3802 3789 3812 3822
subst 3787 3789 3780 3800 3823
+ 3785 2902
= 3825 3813
* 1 827
= 2904 3827
spec 66 547 3158
spec 3828 1 3829
refl 2783
law 3831
subst 3826 550 3779 3830 3832
+ 1 2902
= 3781 3834
spec 3807 17 3808
refl 3047
law 3837
subst 3835 2739 2782 3836 3838
subst 3783 2783 3784 3833 3839
subst 3783 3784 3780 3824 3840
subst 3782 3047 3780 3841 3838
+ 3788 17
+ 1882 142
+ 3844 127
= 3845 1
+ 3779 2739
+ 1882 3539
= 3848 3790
refl 3847
law 3850
subst 3849 2739 2782 3836 3851
+ 3844 1
+ 1882 143
= 3853 3854
* 17 1590
+ 3856 5
+ 3857 1
+ 3856 8
= 3858 3859
all 3860
spec 23 3779 3158
spec 3861 127 3862
spec 3855 17 3863
subst 3846 3847 3780 3852 3864
+ 1 127
= 3777 3866
= 3776 1
= 3776 143
refl 551
law 3870
subst 3869 550 3779 3830 3871
subst 3868 3801 3788 3809 3872
refl 3775
law 3874
subst 3867 551 3788 3873 3875
subst 3778 3843 3780 3865 3876
subst 3778 3780 3047 3842 3877
= 3773 3866
refl 3771
law 3880
subst 3879 549 551 3158 3881
subst 3774 3775 3047 3878 3882
+ 1364 2780
= 1 3773
+ 1364 142
+ 3886 17
* 17 827
+ 3888 547
+ 3889 127
= 3890 1
+ 1364 148
+ 3888 3741
+ 3888 1
= 3893 3894
+ 547 1
+ 1 547
= 3896 3897
spec 15 142 3158
spec 3898 17 3899
refl 3892
law 3901
subst 3895 148 2780 3900 3902
+ 3889 1
+ 3888 3896
= 3904 3905
* 127 1590
+ 3907 5
+ 3908 1
+ 3907 8
= 3909 3910
all 3911
spec 23 1364 3158
spec 3912 142 3913
spec 3906 17 3914
subst 3891 3892 3884 3903 3915
= 3772 1
+ 142 1364
spec 3898 1364 3899
= 3772 3896
spec 3828 5 3829
refl 549
law 3922
subst 3920 548 1364 3921 3923
subst 3917 3918 3886 3919 3924
subst 3879 549 3886 3925 3881
subst 3774 3887 3884 3916 3926
subst 3885 3771 3884 3927 3881
+ 2780 1364
+ 127 547
+ 3930 3888
= 3931 1
+ 17 3886
+ 127 3894
+ 3888 128
= 3934 3935
spec 3797 1364 3798
spec 3936 142 3937
+ 17 3918
+ 547 3888
+ 127 3940
= 3941 128
refl 3939
law 3943
subst 3942 3918 3886 3919 3944
+ 3930 1
+ 127 3896
= 3946 3947
spec 3819 142 3820
spec 3948 1364 3949
subst 3932 3939 3933 3945 3950
subst 3932 3933 3884 3938 3951
+ 3930 3762
= 3953 3946
refl 2781
law 3955
subst 3954 548 1364 3921 3956
+ 1 3762
= 3763 3958
refl 3046
law 3960
subst 3959 148 2780 3900 3961
subst 3770 2781 3929 3957 3962
subst 3770 3929 3884 3952 3963
subst 3770 3884 3771 3928 3964
subst 3770 3771 3047 3883 3965
mp 3048 3769 3966
intro 3967
mp 3767 3768 3968
intro 3969
mp 3761 3158 3970
intro 3971
gen 3972
mp 554 3158 3973
intro 3974
dne 3975
mp 3750 3158 3976
intro 3977
gen 3978
mp 557 3158 3979
intro 3980
dne 3981
intro 3982
gen 3983
gen 3984
gen 3985
gen 3986
mp 3064 3740 3987
intro 3988
+ 827 3751
+ 547 3753
= 3990 3991
imp 3992 89
all 3993
imp 3994 89
imp 3995 89
all 3996
imp 3997 89
= 3772 2905
imp 3999 89
all 4000
imp 4001 89
spec 3996 5 3158
spec 4000 1 3158
+ 17 549
+ 17 551
= 4005 4006
+ 1 3772
+ 1 3776
= 4008 4009
= 3772 3776
imp 4010 4011
* 1590 127
+ 827 4013
+ 1 4014
= 4015 13
= 4014 5
imp 4016 4017
all 4018
spec 46 549 3158
spec 4019 551 4020
spec 4012 17 4021
+ 127 3772
= 4023 1
+ 127 3776
= 1 4025
= 4025 1
= 4025 128
refl 4006
law 4029
subst 4028 551 3788 3873 4030
subst 4027 3789 3780 3800 4031
subst 4026 4006 3780 4032 4030
subst 3783 3780 4006 4033 3841
subst 3770 3047 4006 4034 3158
= 1 3763
subst 4036 3046 3884 3964 3961
= 4023 128
refl 4005
law 4039
subst 4038 549 3886 3925 4040
subst 4024 3933 3884 3938 4041
subst 4024 3884 3046 4037 4042
subst 4024 3046 4006 4035 4043
mp 4007 4022 4044
mp 552 4004 4045
intro 4046
mp 4002 4003 4047
intro 4048
mp 3998 3158 4049
intro 4050
gen 4051
mp 3050 3158 4052
intro 4053
dne 4054
mp 2912 3158 4055
intro 4056
gen 4057
mp 3053 3158 4058
intro 4059
dne 4060
intro 4061
gen 4062
gen 4063
gen 4064
gen 4065
mp 3059 3989 4066
intro 4067
spec 2778 1 3158
mp 2775 3158 3158
intro 4070
intro 4071
mp 2777 4069 4072
intro 4073
dne 4074
spec 3699 1 3700
= 3021 3531
imp 4077 89
all 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
+ 142 325
= 3021 4084
imp 4085 89
all 4086
imp 4087 89
imp 4088 89
all 4089
imp 4090 89
imp 3451 3029
imp 4091 4092
spec 3586 1 3587
spec 3585 5 4094
spec 4093 0 4095
= 3595 4084
imp 4097 89
all 4098
imp 4099 89
imp 4100 89
all 4101
imp 4102 89
imp 3451 4103
spec 3654 5 3655
spec 4104 1 4105
mp 3029 4106 3158
mp 3652 4096 4107
spec 3603 5 3604
imp 3033 2572
imp 2572 3033
imp 4111 89
imp 4110 4112
spec 2778 5 3158
mp 4110 3158 3158
intro 4115
intro 4116
mp 4113 4114 4117
intro 4118
dne 4119
mp 3033 4120 3158
mp 2572 4109 4121
mp 4083 4108 4122
mp 3602 4076 4123
mp 329 4075 4124
intro 4125
mp 3034 3158 4126
mp 4111 3158 3158
intro 4128
intro 4129
mp 4113 4114 4130
intro 4131
dne 4132
spec 3699 5 3700
= 3507 3022
imp 4135 89
all 4136
imp 4137 89
imp 4138 89
all 4139
imp 4140 89
imp 3029 4141
imp 3514 4142
all 4143
spec 3586 5 3587
spec 4144 1 4145
spec 3584 0 4146
spec 3654 1 3655
spec 3653 5 4148
mp 3652 4149 4107
mp 3029 4147 4150
spec 3603 1 3604
mp 2774 3158 3158
intro 4153
intro 4154
mp 2777 4069 4155
intro 4156
dne 4157
mp 2773 4158 3158
mp 329 4152 4159
mp 3602 4151 4160
mp 4083 4134 4161
mp 2572 4133 4162
intro 4163
mp 3035 4127 4164
intro 4165
intro 4166
mp 3039 3158 4167
imp 3033 89
+ 51 2184
= 4170 3022
imp 4171 89
all 4172
imp 4173 89
imp 4174 89
all 4175
imp 4176 89
+ 51 325
= 3021 4178
imp 4179 89
all 4180
imp 4181 89
imp 4182 89
all 4183
imp 4184 89
= 3444 4178
imp 4186 89
all 4187
imp 4188 89
imp 4189 89
all 4190
imp 4191 89
imp 4177 3451
imp 4192 4193
spec 4144 51 4145
spec 4194 1 4195
imp 3149 89
all 4197
imp 2991 89
all 4199
imp 4200 89
spec 493 5 3158
spec 4201 286 4202
spec 3274 1 3287
mp 3149 4204 3158
spec 3653 17 4148
+ 547 325
= 3595 4207
imp 4208 89
all 4209
imp 4210 89
imp 4211 89
all 4212
imp 4213 89
imp 3273 4214
= 1 142
imp 471 4216
= 478 547
imp 4218 89
all 4219
imp 4220 89
imp 4221 89
imp 299 4222
imp 4223 89
imp 477 4224
imp 4225 89
imp 4217 4226
imp 4227 89
+ 827 272
= 535 4229
imp 4230 89
all 4231
imp 4232 89
imp 4233 89
all 4234
imp 4235 89
imp 4228 4236
all 4237
spec 752 17 3158
spec 4238 286 4239
spec 4215 1 4240
mp 3149 4241 3158
mp 4103 4206 4242
subst 4141 1 51 4205 4243
mp 4192 3158 4244
intro 4245
gen 4246
mp 4198 4203 4247
intro 4248
dne 4249
mp 4185 4196 4250
= 3595 4178
imp 4252 89
all 4253
imp 4254 89
imp 4255 89
all 4256
imp 4257 89
spec 3653 51 4148
imp 2764 89
all 4260
spec 493 1 3158
spec 492 286 4262
imp 3149 308
all 4264
imp 4169 4265
imp 4265 4169
imp 4267 89
imp 4266 4268
spec 3014 5 3158
mp 4266 3158 3158
intro 4271
intro 4272
mp 4269 4270 4273
intro 4274
dne 4275
imp 3244 3033
imp 3033 3244
imp 4278 89
imp 4277 4279
mp 4278 3158 3158
intro 4281
intro 4282
mp 4280 3158 4283
intro 4284
dne 4285
mp 3033 4286 3158
mp 3244 3158 4287
intro 4288
mp 4169 4276 4289
spec 4264 1 4290
mp 2764 4291 3158
imp 3149 4103
+ 547 272
= 535 4294
imp 4295 89
all 4296
imp 4297 89
imp 4298 89
all 4299
imp 4300 89
imp 2991 4301
all 4302
spec 752 5 3158
spec 4303 286 4304
spec 4293 1 4305
mp 2764 4306 3158
mp 3652 4149 4307
subst 3451 1 51 4292 4308
mp 4185 3158 4309
intro 4310
gen 4311
mp 4261 4263 4312
intro 4313
dne 4314
mp 4258 4259 4315
mp 4177 4251 4316
mp 3029 3158 4317
intro 4318
= 3444 3531
imp 4320 89
all 4321
imp 4322 89
imp 4323 89
all 4324
imp 4325 89
imp 3554 3451
imp 4326 4327
spec 4144 0 4145
spec 4328 1 4329
mp 4083 4330 4122
spec 3653 0 4148
mp 3034 3158 3158
intro 4333
intro 4334
mp 3037 3158 4335
intro 4336
dne 4337
mp 3033 4338 3158
mp 2773 4158 4339
mp 329 4152 4340
mp 3602 4332 4341
mp 3554 4331 4342
mp 3029 3158 4343
intro 4344
mp 4169 4319 4345
intro 4346
dne 4347
intro 4348
mp 3040 4168 4349
intro 4350
gen 4351
gen 4352
mp 3045 4068 4353
intro 4354
imp 2747 308
= 2753 51
imp 4357 89
all 4358
imp 4359 89
imp 4360 89
imp 2541 4361
imp 4362 89
imp 2752 4363
imp 4364 89
imp 4356 4365
imp 4366 89
imp 4367 308
all 4368
imp 3020 4369
imp 4369 3020
imp 4371 89
imp 4370 4372
spec 3014 51 3158
mp 4371 3158 3158
intro 4375
intro 4376
mp 4373 4374 4377
intro 4378
dne 4379
= 4170 4178
imp 4381 89
all 4382
imp 4383 89
imp 4384 89
all 4385
imp 4386 89
+ 51 69
+ 51 70
= 4388 4389
imp 4390 89
all 4391
imp 4392 89
imp 4393 89
all 4394
imp 4395 89
imp 471 308
= 478 51
imp 4398 89
all 4399
imp 4400 89
imp 4401 89
imp 299 4402
imp 4403 89
imp 477 4404
imp 4405 89
imp 4397 4406
imp 4407 89
imp 4408 308
all 4409
imp 291 4410
imp 4396 4411
= 4388 2972
imp 4413 89
all 4414
imp 4415 89
imp 4416 89
all 4417
imp 4418 89
imp 4408 472
all 4420
imp 201 4421
imp 4419 4422
all 4423
spec 2997 51 3158
spec 4424 51 4425
spec 4412 286 4426
= 3595 3022
imp 4428 89
all 4429
imp 4430 89
imp 4431 89
all 4432
imp 4433 89
spec 2851 286 3158
spec 4434 51 4435
mp 4387 4427 4436
+ 286 0
= 4438 286
spec 1211 0 3158
= 4438 1
+ 51 51
= 1 4442
= 4442 1
s 3246
= 4445 208
refl 4445
law 4447
subst 4446 3246 51 3248 4448
addS 51 0
law 4450
subst 4444 4445 286 4449 4451
refl 4442
law 4453
subst 4443 4442 286 4452 4454
refl 286
law 4456
subst 1218 286 4442 4455 4457
+ 4442 0
add0 4442
law 4460
+ 1 0
= 4438 4462
refl 4438
law 4464
subst 4463 286 4442 4455 4465
subst 4441 4459 4442 4461 4466
subst 4441 4442 286 4458 4467
mp 4439 4440 4468
intro 4469
mp 1213 4437 4470
mp 4369 4380 4471
mp 3020 4355 4472
intro 4473
imp 3149 2765
spec 2767 5 3158
spec 4475 1 4476
mp 2764 4477 3158
imp 206 2572
imp 2572 206
imp 4480 89
imp 4479 4481
= 325 127
imp 4483 89
all 4484
imp 4485 89
imp 206 4486
imp 4486 206
imp 4488 89
imp 4487 4489
imp 4490 89
imp 3149 4491
= 70 142
imp 4493 89
all 4494
imp 4495 89
imp 206 4496
imp 4496 206
imp 4498 89
imp 4497 4499
imp 4500 89
imp 2991 4501
all 4502
spec 2969 5 3158
spec 4503 286 4504
spec 4492 1 4505
mp 2764 4506 3158
mp 4479 3158 3158
intro 4508
intro 4509
mp 4482 4507 4510
intro 4511
dne 4512
mp 206 4513 3158
mp 2572 4133 4514
mp 3033 3158 4515
intro 4516
mp 207 4478 4517
intro 4518
gen 4519
intro 4520
mp 3010 3158 4521
= 0 51
= 252 51
imp 4524 89
all 4525
imp 4526 89
= 0 1
imp 4528 89
imp 256 4529
spec 204 0 3158
spec 4530 51 4531
spec 408 0 3158
mp 4527 4532 4533
spec 4264 1 3158
mp 2764 4535 3158
imp 3149 206
all 4537
imp 3033 4538
imp 4538 3033
imp 4540 89
imp 4539 4541
spec 3005 5 3158
mp 4539 3158 3158
intro 4544
intro 4545
mp 4542 4543 4546
intro 4547
dne 4548
mp 3033 4549 3158
spec 4537 1 4550
mp 2764 4551 3158
refl 1
law 4553
subst 310 1 0 4552 4554
subst 4528 1 51 4536 4555
mp 4523 4534 4556
mp 89 3158 4557
intro 4558
gen 4559
mp 4261 4263 4560
intro 4561
dne 4562
intro 4563
intro 4564
mp 3011 4522 4565
intro 4566
gen 4567
mp 3015 4474 4568
intro 4569
+ 127 69
+ 0 70
= 4571 4572
imp 4573 89
all 4574
imp 4575 89
imp 4576 89
all 4577
imp 4578 89
imp 489 206
all 4580
imp 256 4581
imp 4579 4582
spec 2997 1 3158
spec 2996 0 4584
spec 4583 286 4585
mp 3602 4586 4160
= 4442 286
spec 2750 51 3158
mp 4588 4589 4458
intro 4590
mp 2752 4587 4591
intro 4592
mp 3001 3158 4593
spec 4537 1 3158
mp 2764 4595 3158
subst 3451 1 0 4596 4308
mp 4083 3158 4597
intro 4598
gen 4599
mp 4261 4263 4600
intro 4601
dne 4602
mp 3602 4076 4603
mp 329 4075 4604
intro 4605
mp 3002 4594 4606
intro 4607
gen 4608
mp 3006 4570 4609
intro 4610
= 696 17
imp 4612 89
all 4613
imp 4614 89
imp 345 119
imp 764 4616
imp 567 4617
all 4618
spec 2841 5 3158
spec 4619 1 4620
spec 2839 17 4621
+ 547 163
= 4623 742
imp 4624 89
all 4625
imp 4626 89
imp 4627 89
all 4628
imp 4629 89
+ 827 583
= 582 4631
imp 4632 89
all 4633
imp 4634 89
imp 4635 89
all 4636
imp 4637 89
+ 827 581
= 4639 584
imp 4640 89
all 4641
imp 4642 89
imp 4643 89
all 4644
imp 4645 89
imp 4646 591
imp 4638 4647
+ 127 2904
= 3776 4649
imp 4650 89
all 4651
imp 4652 89
imp 4653 89
all 4654
imp 4655 89
+ 127 2902
+ 17 2904
= 4657 4658
imp 4659 89
all 4660
imp 4661 89
imp 4662 89
all 4663
imp 4664 89
= 3776 4658
imp 4666 89
all 4667
imp 4668 89
imp 4669 89
all 4670
imp 4671 89
imp 4665 4672
imp 4656 4673
all 4674
all 4675
spec 579 5 3158
spec 4676 1 4677
spec 577 127 4678
spec 4648 17 4679
imp 447 4216
= 454 547
imp 4682 89
all 4683
imp 4684 89
imp 4685 89
imp 432 4686
imp 4687 89
imp 453 4688
imp 4689 89
imp 4681 4690
imp 4691 89
= 592 4631
imp 4693 89
all 4694
imp 4695 89
imp 4696 89
all 4697
imp 4698 89
imp 4692 4699
= 1 547
imp 471 4701
= 478 827
imp 4703 89
all 4704
imp 4705 89
imp 4706 89
imp 299 4707
imp 4708 89
imp 477 4709
imp 4710 89
imp 4702 4711
imp 4712 89
+ 1590 272
= 535 4714
imp 4715 89
all 4716
imp 4717 89
imp 4718 89
all 4719
imp 4720 89
imp 4713 4721
all 4722
spec 752 127 3158
spec 4723 5 4724
spec 4700 1 4725
mp 2991 4726 3158
mp 4301 4680 4727
mp 4630 4728 3158
mp 749 4622 4729
mp 2988 3158 3158
intro 4731
intro 4732
mp 2990 3158 4733
intro 4734
dne 4735
= 252 410
imp 4737 89
all 4738
imp 4739 89
= 252 674
imp 4741 89
all 4742
imp 4743 89
= 675 5
imp 4745 89
all 4746
imp 4747 89
imp 4748 256
imp 4744 4749
imp 123 256
imp 477 4751
all 4752
spec 140 51 3158
spec 4753 183 4754
spec 4750 5 4755
= 2 127
imp 4757 89
all 4758
imp 4759 89
imp 112 408
spec 190 0 3158
spec 4761 17 4762
spec 112 17 3158
mp 4760 4763 4764
mp 4740 4756 4765
mp 4615 4766 3158
mp 477 4736 4767
mp 299 3158 3158
intro 4769
intro 4770
mp 2986 4768 4771
intro 4772
dne 4773
mp 299 4730 4774
mp 4615 4775 3158
intro 4776
gen 4777
intro 4778
intro 4779
gen 4780
gen 4781
gen 4782
mp 2998 4611 4783
intro 4784
+ 142 163
= 4786 536
imp 4787 89
all 4788
imp 4789 89
imp 4790 89
all 4791
imp 4792 89
+ 0 583
= 592 4794
imp 4795 89
all 4796
imp 4797 89
imp 4798 89
all 4799
imp 4800 89
imp 4801 280
spec 545 5 3158
spec 4802 17 4803
+ 547 581
= 4805 584
imp 4806 89
all 4807
imp 4808 89
imp 4809 89
all 4810
imp 4811 89
+ 17 548
= 4813 551
imp 4814 89
all 4815
imp 4816 89
imp 4817 89
all 4818
imp 4819 89
imp 567 4820
all 4821
spec 603 5 3158
spec 4822 1 4823
spec 601 17 4824
+ 547 583
= 592 4826
imp 4827 89
all 4828
imp 4829 89
imp 4830 89
all 4831
imp 4832 89
imp 465 4833
spec 4238 5 4239
spec 4834 1 4835
mp 489 4836 3158
mp 749 4825 4837
subst 4812 1 0 3158 4838
mp 4793 4804 4839
intro 4840
mp 2962 3158 4841
= 454 0
imp 4843 89
all 4844
imp 4845 89
imp 4846 89
imp 432 4847
imp 4848 89
imp 453 4849
imp 4850 89
imp 1254 4851
imp 4852 89
imp 4853 89
all 4854
imp 2954 89
all 4856
imp 4857 89
spec 493 0 3158
spec 4858 5 4859
imp 754 206
+ 583 5
= 4862 0
imp 4863 89
all 4864
imp 4865 89
imp 4866 89
imp 345 4867
imp 4868 89
imp 760 4869
imp 4870 89
imp 4861 4871
imp 4872 89
imp 4873 206
spec 2956 17 3158
spec 4874 1 4875
mp 4853 4876 3158
= 4805 4794
imp 4878 89
all 4879
imp 4880 89
imp 4881 89
all 4882
imp 4883 89
imp 4884 119
imp 119 4884
imp 4886 89
imp 4885 4887
= 17 142
imp 754 4889
= 696 142
imp 4891 89
all 4892
imp 4893 89
+ 583 127
= 4895 547
imp 4896 89
all 4897
imp 4898 89
imp 4899 89
imp 4894 4900
imp 4901 89
imp 760 4902
imp 4903 89
imp 4890 4904
imp 4905 89
+ 827 548
+ 0 550
= 4907 4908
imp 4909 89
all 4910
imp 4911 89
imp 4912 89
all 4913
imp 4914 89
imp 4915 717
imp 717 4915
imp 4917 89
imp 4916 4918
imp 4919 89
imp 4873 4920
imp 4906 4921
= 5 547
imp 2870 4923
= 2877 827
imp 4925 89
all 4926
imp 4927 89
imp 4928 89
imp 1583 4929
imp 4930 89
imp 2876 4931
imp 4932 89
imp 4924 4933
imp 4934 89
imp 2870 206
= 2890 0
imp 4937 89
all 4938
imp 4939 89
imp 4940 89
imp 710 4941
imp 4942 89
imp 2876 4943
imp 4944 89
imp 4936 4945
imp 4946 89
+ 1590 2902
+ 0 2904
= 4948 4949
imp 4950 89
all 4951
imp 4952 89
imp 4953 89
all 4954
imp 4955 89
imp 4956 119
imp 119 4956
imp 4958 89
imp 4957 4959
imp 4960 89
imp 4947 4961
imp 4935 4962
all 4963
= 547 0
= 5 827
imp 4965 4966
= 252 827
imp 4968 89
all 4969
imp 4970 89
+ 2904 17
= 4972 1590
imp 4973 89
all 4974
imp 4975 89
imp 4976 89
imp 1728 4977
imp 4978 89
imp 4971 4979
imp 4980 89
imp 4967 4981
imp 4982 89
imp 4965 472
= 7 827
imp 4985 89
all 4986
imp 4987 89
+ 2904 5
= 4989 127
imp 4990 89
all 4991
imp 4992 89
imp 4993 89
imp 4988 4994
imp 4995 89
imp 4971 4996
imp 4997 89
imp 4984 4998
imp 4999 89
+ 1735 3751
+ 142 3753
= 5001 5002
imp 5003 89
all 5004
imp 5005 89
imp 5006 89
all 5007
imp 5008 89
imp 5009 119
imp 119 5009
imp 5011 89
imp 5010 5012
imp 5013 89
imp 5000 5014
imp 4983 5015
all 5016
all 5017
= 827 0
imp 5019 2871
= 252 1590
imp 5021 89
all 5022
imp 5023 89
+ 3753 17
= 5025 142
imp 5026 89
all 5027
imp 5028 89
imp 5029 89
imp 1955 5030
imp 5031 89
imp 5024 5032
imp 5033 89
imp 5020 5034
imp 5035 89
imp 5019 472
= 7 1590
imp 5038 89
all 5039
imp 5040 89
+ 3753 5
= 5042 127
imp 5043 89
all 5044
imp 5045 89
imp 5046 89
imp 5041 5047
imp 5048 89
imp 5024 5049
imp 5050 89
imp 5037 5051
imp 5052 89
* 1735 5
+ 547 5054
* 1735 1
+ 142 5056
= 5055 5057
imp 5058 89
all 5059
imp 5060 89
imp 5061 89
all 5062
imp 5063 89
imp 5064 119
imp 119 5064
imp 5066 89
imp 5065 5067
imp 5068 89
imp 5053 5069
imp 5036 5070
all 5071
all 5072
all 5073
spec 2923 17 3158
spec 5074 127 5075
spec 5018 0 5076
spec 4964 5 5077
spec 4922 1 5078
mp 2937 5079 3158
mp 4853 5080 3158
mp 4885 3158 3158
intro 5082
intro 5083
mp 4888 5081 5084
intro 5085
dne 5086
= 583 5
imp 5088 89
all 5089
imp 5090 89
= 4813 4908
imp 5092 89
all 5093
imp 5094 89
imp 5095 89
all 5096
imp 5097 89
imp 5091 5098
spec 616 17 3158
spec 5099 127 5100
mp 826 5101 3158
mp 4884 5087 5102
subst 717 1 0 4877 5103
mp 471 3158 5104
intro 5105
gen 5106
mp 4855 4860 5107
intro 5108
dne 5109
intro 5110
mp 2963 4842 5111
intro 5112
intro 5113
gen 5114
gen 5115
gen 5116
mp 2970 4785 5117
intro 5118
= 0 0
imp 471 5120
+ 70 0
= 5122 0
imp 5123 89
all 5124
imp 5125 89
imp 5126 89
imp 477 5127
imp 5128 89
imp 477 5129
imp 5130 89
imp 5121 5131
imp 5132 89
= 2926 0
imp 5134 89
all 5135
imp 5136 89
imp 5137 89
imp 1785 5138
imp 5139 89
imp 453 5140
imp 5141 89
imp 645 5142
imp 5143 89
imp 4853 119
imp 5144 5145
imp 754 471
= 765 0
imp 5148 89
all 5149
imp 5150 89
imp 5151 89
imp 764 5152
imp 5153 89
imp 760 5154
imp 5155 89
imp 5147 5156
imp 5157 89
imp 4873 119
imp 5158 5159
all 5160
all 5146
all 5162
spec 2942 0 3158
spec 5163 5 5164
spec 5161 1 5165
spec 5146 0 5166
mp 2954 5167 3158
refl 0
law 5169
intro 5170
mp 5121 3158 5171
mp 477 3158 3158
* 5 0
+ 5174 0
= 5175 0
spec 5124 0 3158
* 17 0
+ 5178 0
= 5179 1
+ 0 0
add0 0
law 5182
= 5179 4462
mul0 5
law 5185
refl 5175
law 5187
subst 5184 5174 0 5186 5188
subst 5180 5181 0 5183 5189
mp 5176 5177 5190
intro 5191
mp 5126 5173 5192
intro 5193
intro 5194
mp 5130 5172 5195
intro 5196
mp 5133 5168 5197
intro 5198
gen 5199
gen 5200
mp 2957 5119 5201
intro 5202
imp 4894 2928
imp 5204 89
= 765 547
imp 5206 89
all 5207
imp 5208 89
imp 5209 89
imp 764 5210
imp 5211 89
= 127 17
imp 700 5207
imp 5214 89
imp 5213 89
imp 119 5216
= 675 547
imp 5218 89
all 5219
imp 5220 89
+ 581 127
= 5222 547
imp 5223 89
imp 5221 5224
imp 5225 89
+ 676 1
= 5227 827
imp 5228 89
all 5229
imp 5230 89
* 547 17
+ 5232 142
= 5233 827
imp 5234 89
imp 5231 5235
imp 5236 89
+ 548 1
= 5238 827
imp 5239 89
imp 4988 5240
imp 5241 89
= 142 1
imp 5243 89
imp 37 5244
imp 5245 89
imp 5242 5246
imp 5237 5247
+ 1834 1
= 5249 1590
imp 5250 89
all 5251
imp 5252 89
* 827 127
+ 5254 547
= 5255 1590
imp 5256 89
imp 5253 5257
imp 5258 89
+ 2902 1
= 5260 1590
imp 5261 89
imp 5041 5262
imp 5263 89
= 547 1
imp 5265 89
imp 716 5266
imp 5267 89
imp 5264 5268
imp 5259 5269
all 5270
= 696 1735
imp 5272 89
all 5273
imp 5274 89
* 1590 142
+ 5276 17
= 5277 1735
imp 5278 89
imp 5275 5279
imp 5280 89
= 7 1735
imp 5282 89
all 5283
imp 5284 89
+ 3751 1
= 5286 1735
imp 5287 89
imp 5285 5288
imp 5289 89
imp 3252 718
imp 5291 89
imp 5290 5292
imp 5281 5293
all 5294
all 5295
= 696 1768
imp 5297 89
all 5298
imp 5299 89
* 1735 127
+ 5301 17
= 5302 1768
imp 5303 89
imp 5300 5304
imp 5305 89
= 7 1768
imp 5307 89
all 5308
imp 5309 89
+ 5054 1
= 5311 1768
imp 5312 89
imp 5310 5313
imp 5314 89
imp 5315 720
imp 5306 5316
all 5317
all 5318
all 5319
= 702 2340
imp 5321 89
imp 700 5322
imp 5323 89
= 711 2340
imp 5325 89
imp 710 5326
imp 5327 89
imp 5328 720
imp 5324 5329
all 5330
all 5331
all 5332
all 5333
spec 727 547 3158
spec 5334 142 5335
spec 5320 5 5336
spec 5296 127 5337
spec 5271 1 5338
spec 5248 17 5339
mp 5226 5340 3158
mp 5215 5341 3158
mp 5213 3158 3158
intro 5343
intro 5344
mp 5217 5342 5345
intro 5346
dne 5347
intro 5348
mp 700 3158 3158
mp 5206 5350 3158
intro 5351
mp 5215 5349 5352
mp 5213 3158 5353
intro 5354
gen 5355
mp 5208 3158 5356
intro 5357
dne 5358
intro 5359
mp 5209 3158 3158
intro 5361
intro 5362
mp 5211 3158 5363
intro 5364
dne 5365
mp 5209 5360 5366
intro 5367
mp 764 3158 3158
intro 5369
intro 5370
mp 5211 3158 5371
intro 5372
dne 5373
mp 764 5368 5374
intro 5375
imp 754 3195
imp 760 5212
imp 5378 89
imp 5377 5379
mp 5378 3158 3158
intro 5381
intro 5382
mp 5380 3158 5383
intro 5384
dne 5385
= 0 127
imp 5387 89
= 2 142
imp 5389 89
all 5390
imp 5391 89
imp 4529 256
imp 112 5393
spec 225 0 3158
spec 5394 127 5395
spec 112 127 3158
mp 5392 5396 5397
subst 206 0 127 3158 5170
mp 754 3158 5399
intro 5400
mp 5388 5398 5401
mp 760 5386 5402
mp 5212 5376 5403
intro 5404
mp 4894 3158 3158
mp 2927 5406 3158
intro 5407
mp 5205 5405 5408
mp 37 3158 5409
intro 5410
gen 5411
mp 2929 3158 5412
intro 5413
dne 5414
intro 5415
mp 2930 3158 3158
intro 5417
intro 5418
mp 2932 3158 5419
intro 5420
dne 5421
mp 2930 5416 5422
intro 5423
mp 1785 3158 3158
intro 5425
intro 5426
mp 2932 3158 5427
intro 5428
dne 5429
mp 1785 5424 5430
intro 5431
mp 2934 3158 3158
intro 5433
intro 5434
mp 2936 3158 5435
intro 5436
dne 5437
= 0 17
imp 5439 89
spec 5394 17 5395
mp 4760 5441 4764
subst 206 0 17 3158 5170
mp 447 3158 5443
intro 5444
mp 5440 5442 5445
mp 453 5438 5446
mp 2933 5432 5447
mp 119 3158 5448
intro 5449
mp 449 3158 3158
intro 5451
intro 5452
mp 464 3158 5453
intro 5454
dne 5455
mp 447 5456 3158
subst 310 1 127 5457 4554
mp 2925 3158 3158
intro 5459
intro 5460
mp 2936 3158 5461
intro 5462
dne 5463
mp 447 5464 3158
subst 717 127 1 5458 5465
mp 119 3158 5466
intro 5467
mp 813 5450 5468
intro 5469
dne 5470
intro 5471
intro 5472
gen 5473
gen 5474
gen 5475
gen 5476
mp 2943 5203 5477
intro 5478
imp 2870 89
+ 142 3751
+ 17 3753
= 5481 5482
imp 5483 89
all 5484
imp 5485 89
imp 5486 89
all 5487
imp 5488 89
imp 4988 717
imp 2333 5490
imp 5489 5491
+ 127 5054
+ 17 5056
= 5493 5494
imp 5495 89
all 5496
imp 5497 89
imp 5498 89
all 5499
imp 5500 89
imp 5041 119
imp 1955 5502
imp 5501 5503
all 5504
spec 2841 142 3158
spec 5505 5 5506
spec 5492 1 5507
= 2903 4658
imp 5509 89
all 5510
imp 5511 89
imp 5512 89
all 5513
imp 5514 89
+ 547 2904
= 4657 5516
imp 5517 89
all 5518
imp 5519 89
imp 5520 89
all 5521
imp 5522 89
+ 827 3753
= 5481 5524
imp 5525 89
all 5526
imp 5527 89
imp 5528 89
all 5529
imp 5530 89
= 3990 5482
imp 5532 89
all 5533
imp 5534 89
imp 5535 89
all 5536
imp 5537 89
imp 5538 5489
imp 5531 5539
+ 127 5056
= 5055 5541
imp 5542 89
all 5543
imp 5544 89
imp 5545 89
all 5546
imp 5547 89
= 5055 5494
imp 5549 89
all 5550
imp 5551 89
imp 5552 89
all 5553
imp 5554 89
imp 5501 5555
imp 5548 5556
all 5557
* 1768 5
+ 142 5559
* 1768 1
+ 127 5561
= 5560 5562
imp 5563 89
all 5564
imp 5565 89
imp 5566 89
all 5567
imp 5568 89
+ 127 5559
+ 17 5561
= 5570 5571
imp 5572 89
all 5573
imp 5574 89
imp 5575 89
all 5576
imp 5577 89
= 5560 5571
imp 5579 89
all 5580
imp 5581 89
imp 5582 89
all 5583
imp 5584 89
imp 5578 5585
imp 5569 5586
all 5587
all 5588
spec 579 142 3158
spec 5589 5 5590
spec 5558 127 5591
spec 5540 1 5592
imp 4965 4216
= 4989 547
imp 5595 89
all 5596
imp 5597 89
imp 5598 89
imp 4988 5599
imp 5600 89
imp 4971 5601
imp 5602 89
imp 5594 5603
imp 5604 89
+ 17 3751
= 5606 5524
imp 5607 89
all 5608
imp 5609 89
imp 5610 89
all 5611
imp 5612 89
imp 5605 5613
spec 4723 142 4724
spec 5614 5 5615
mp 2888 5616 3158
mp 5523 5593 5617
+ 547 3751
= 5619 5482
imp 5620 89
all 5621
imp 5622 89
imp 5623 89
all 5624
imp 5625 89
imp 5626 5538
imp 3998 5627
+ 1590 5054
= 5629 5541
imp 5630 89
all 5631
imp 5632 89
imp 5633 89
all 5634
imp 5635 89
= 5629 5494
imp 5637 89
all 5638
imp 5639 89
imp 5640 89
all 5641
imp 5642 89
imp 5501 5643
imp 5636 5644
all 5645
spec 5589 127 5590
spec 5646 17 5647
spec 5628 1 5648
mp 2912 5649 3158
+ 17 2902
= 5651 2905
imp 5652 89
all 5653
imp 5654 89
imp 5655 89
all 5656
imp 5657 89
+ 127 3751
= 5659 5482
imp 5660 89
all 5661
imp 5662 89
imp 5663 89
all 5664
imp 5665 89
+ 127 3753
= 5606 5667
imp 5668 89
all 5669
imp 5670 89
imp 5671 89
all 5672
imp 5673 89
imp 5666 5674
+ 17 5054
= 5676 5541
imp 5677 89
all 5678
imp 5679 89
imp 5680 89
all 5681
imp 5682 89
imp 5501 5683
all 5684
spec 603 142 3158
spec 5685 1 5686
spec 5675 17 5687
imp 4965 448
= 4989 142
imp 5690 89
all 5691
imp 5692 89
imp 5693 89
imp 4988 5694
imp 5695 89
imp 4971 5696
imp 5697 89
imp 5689 5698
imp 5699 89
= 5606 3991
imp 5701 89
all 5702
imp 5703 89
imp 5704 89
all 5705
imp 5706 89
imp 5700 5707
spec 4238 142 4239
spec 5708 1 5709
mp 2901 5710 3158
mp 5658 5688 5711
mp 4672 5650 5712
mp 5515 5618 5713
mp 4665 5508 5714
mp 2885 3158 3158
intro 5716
intro 5717
mp 2887 3158 5718
intro 5719
dne 5720
= 0 142
imp 5722 89
= 2 547
imp 5724 89
all 5725
imp 5726 89
spec 5394 142 5395
spec 112 142 3158
mp 5727 5728 5729
subst 206 0 142 3158 5170
mp 2870 3158 5731
intro 5732
mp 5723 5730 5733
mp 2876 5721 5734
mp 1583 3158 3158
intro 5736
intro 5737
mp 2883 5735 5738
intro 5739
dne 5740
mp 1583 5715 5741
mp 2898 3158 3158
intro 5743
intro 5744
mp 2900 3158 5745
intro 5746
dne 5747
mp 2876 5748 5734
mp 710 3158 3158
intro 5750
intro 5751
mp 2896 5749 5752
intro 5753
dne 5754
mp 710 5742 5755
mp 119 3158 5756
intro 5757
mp 2889 3158 3158
intro 5759
intro 5760
mp 2900 3158 5761
intro 5762
dne 5763
mp 2870 5764 3158
subst 310 1 17 5765 4554
+ 547 2853
+ 142 48
= 5767 5768
imp 5769 89
all 5770
imp 5771 89
imp 5772 89
all 5773
imp 5774 89
imp 5775 5213
imp 5213 5775
imp 5777 89
imp 5776 5778
+ 827 2853
= 5780 2855
imp 5781 89
all 5782
imp 5783 89
imp 5784 89
all 5785
imp 5786 89
imp 5787 5243
imp 5243 5787
imp 5789 89
imp 5788 5790
imp 5791 89
spec 2868 127 3158
spec 5792 17 5793
mp 5776 3158 3158
intro 5795
intro 5796
mp 5779 5794 5797
intro 5798
dne 5799
+ 827 69
+ 547 70
= 5801 5802
imp 5803 89
all 5804
imp 5805 89
imp 5806 89
all 5807
imp 5808 89
subst 5809 142 0 3158 3158
mp 5775 5800 5810
subst 5243 17 1 5766 5811
mp 2872 3158 3158
intro 5813
intro 5814
mp 2887 3158 5815
intro 5816
dne 5817
mp 2870 5818 3158
subst 717 127 1 5812 5819
mp 119 3158 5820
intro 5821
mp 5480 5758 5822
intro 5823
dne 5824
intro 5825
mp 2913 3158 5826
= 4657 2905
imp 5828 89
all 5829
imp 5830 89
imp 5831 89
all 5832
imp 5833 89
= 2903 4649
imp 5835 89
all 5836
imp 5837 89
imp 5838 89
all 5839
imp 5840 89
= 3990 5002
imp 5842 89
all 5843
imp 5844 89
imp 5845 89
all 5846
imp 5847 89
imp 5489 5538
imp 5848 5849
spec 5646 5 5647
spec 5850 17 5851
= 5606 5002
imp 5853 89
all 5854
imp 5855 89
imp 5856 89
all 5857
imp 5858 89
imp 5489 5859
spec 5685 5 5686
spec 5860 127 5861
mp 5523 5862 5617
mp 5841 5852 5863
refl 5
law 5865
subst 472 5 1 3158 5866
subst 5707 1 5 5867 5711
mp 5834 5864 5868
intro 5869
mp 2914 5827 5870
intro 5871
intro 5872
intro 5873
gen 5874
gen 5875
gen 5876
gen 5877
gen 5878
mp 2924 5479 5879
intro 5880
* 0 17
+ 142 5882
= 5883 1
= 2854 1
+ 17 0
add0 17
law 5887
= 2854 128
spec 49 1 3158
refl 2855
law 5891
subst 5889 48 0 5890 5892
subst 5885 5886 17 5888 5893
subst 5884 2855 17 5894 3158
= 1 5883
+ 127 0
add0 127
law 5898
= 5883 143
spec 49 5 3158
refl 2854
law 5902
subst 5900 2853 0 5901 5903
subst 5884 5897 127 5899 5904
subst 5896 2854 127 5905 5903
subst 5243 2854 17 5895 5906
mp 5213 3158 5907
intro 5908
gen 5909
mp 2858 3158 5910
intro 5911
dne 5912
mp 37 3158 5913
intro 5914
gen 5915
mp 2861 3158 5916
intro 5917
dne 5918
intro 5919
mp 2863 3158 5920
+ 142 2853
= 5922 2855
imp 5923 89
all 5924
imp 5925 89
imp 5926 89
all 5927
imp 5928 89
+ 17 2853
= 5930 2855
imp 5931 89
all 5932
imp 5933 89
imp 5934 89
all 5935
imp 5936 89
spec 2851 0 3158
spec 5937 5 5938
subst 5929 5 1 3158 5939
intro 5940
mp 2864 5921 5941
intro 5942
gen 5943
gen 5944
mp 2869 5881 5945
intro 5946
+ 5 5178
+ 5 70
= 5948 5949
imp 5950 89
all 5951
imp 5952 89
spec 2848 0 3158
+ 1 5174
= 5955 5955
spec 5951 0 3158
refl 5955
law 5958
mp 5956 5957 5959
intro 5960
mp 5953 5954 5961
intro 5962
gen 5963
gen 5964
mp 2852 5947 5965
intro 5966
imp 1411 717
imp 136 5968
spec 229 5 3158
spec 5969 1 5970
+ 5 142
= 696 5972
imp 5973 89
all 5974
imp 5975 89
imp 5976 136
imp 574 5977
+ 5 547
= 184 5979
imp 5980 89
all 5981
imp 5982 89
imp 5983 123
imp 4665 5984
all 5985
spec 2835 17 3158
spec 5986 5 5987
spec 5978 1 5988
mp 591 5989 3158
= 128 2827
imp 5991 89
all 5992
imp 5993 89
= 696 5
imp 5995 89
all 5996
imp 5997 89
imp 1681 5998
imp 4894 5999
= 675 17
imp 6001 89
all 6002
imp 6003 89
imp 123 4748
imp 6004 6005
all 6006
spec 140 6 3158
spec 6007 17 6008
spec 6000 42 6009
mp 1785 6010 3158
spec 5992 1 3158
= 128 3866
spec 15 17 3158
spec 6013 1 6014
mp 3230 6012 6015
intro 6016
mp 5994 6011 6017
mp 2831 5990 6018
mp 123 5971 6019
= 7 2782
imp 6021 89
all 6022
imp 6023 89
= 184 5972
imp 6025 89
all 6026
imp 6027 89
imp 6028 123
imp 567 6029
spec 5986 1 5987
spec 6030 5 6031
+ 142 550
= 4813 6033
imp 6034 89
all 6035
imp 6036 89
imp 6037 89
all 6038
imp 6039 89
imp 574 6040
= 5651 4649
imp 6042 89
all 6043
imp 6044 89
imp 6045 89
all 6046
imp 6047 89
imp 4665 6048
all 6049
spec 603 17 3158
spec 6050 5 6051
spec 6041 1 6052
mp 591 6053 3158
mp 600 6032 6054
= 128 2782
imp 6056 89
all 6057
imp 6058 89
imp 1681 201
imp 764 6060
+ 5 17
imp 123 5998
imp 4615 6063
all 6064
spec 140 208 3158
spec 6065 17 6066
spec 6061 6062 6067
mp 432 6068 3158
= 18 6062
spec 6057 5 3158
spec 6013 5 6014
mp 6070 6071 6072
intro 6073
mp 6059 6069 6074
mp 6024 6055 6075
mp 219 6020 6076
intro 6077
intro 6078
intro 6079
gen 6080
gen 6081
gen 6082
mp 2842 5967 6083
intro 6084
= 184 17
imp 6086 89
all 6087
imp 6088 89
spec 196 5 3158
+ 2827 1
= 6091 17
imp 6092 89
all 6093
imp 6094 89
= 696 2780
imp 6096 89
all 6097
imp 6098 89
+ 2780 1
= 6100 5
imp 6101 89
all 6102
imp 6103 89
imp 6104 5998
imp 6099 6105
spec 6007 42 6008
spec 6106 5 6107
mp 2831 6108 3158
imp 201 6104
imp 567 6110
+ 17 547
+ 6112 1
= 6113 5
imp 6114 89
all 6115
imp 6116 89
imp 201 6117
imp 4665 6118
all 6119
spec 2825 17 3158
spec 6120 1 6121
spec 6111 5 6122
mp 600 6123 6054
imp 1415 432
spec 358 5 3158
spec 6125 1 6126
mp 215 6127 3158
mp 299 6124 6128
mp 6095 6109 6129
mp 6089 6090 6130
intro 6131
dne 6132
intro 6133
intro 6134
gen 6135
gen 6136
gen 6137
mp 2836 6085 6138
intro 6139
= 25 183
imp 6141 89
all 6142
imp 6143 89
= 128 410
imp 6145 89
all 6146
imp 6147 89
imp 5998 136
imp 6148 6149
= 143 17
imp 6151 89
all 6152
imp 6153 89
imp 123 1681
imp 6154 6155
all 6156
spec 140 5 3158
spec 6157 6 6158
spec 6150 1 6159
spec 117 5 3158
mp 6144 6160 6161
mp 201 6162 3158
= 3813 17
imp 6164 89
all 6165
imp 6166 89
= 174 17
imp 6168 89
all 6169
imp 6170 89
= 3813 150
imp 6172 89
all 6173
imp 6174 89
+ 142 547
+ 6176 1
= 6177 148
imp 6178 89
all 6179
imp 6180 89
= 149 5
imp 6182 89
all 6183
imp 6184 89
= 6177 5
imp 6186 89
all 6187
imp 6188 89
imp 6185 6189
imp 6181 6190
+ 547 827
+ 6192 1
= 6193 17
imp 6194 89
all 6195
imp 6196 89
= 6193 5
imp 6198 89
all 6199
imp 6200 89
imp 123 6201
imp 6197 6202
all 6203
spec 140 2782 3158
spec 6204 25 6205
spec 6191 5 6206
= 128 127
imp 6208 89
all 6209
imp 6210 89
= 143 142
imp 6212 89
all 6213
imp 6214 89
= 3896 5
imp 6216 89
all 6217
imp 6218 89
= 6177 3816
imp 6220 89
all 6221
imp 6222 89
imp 6219 6223
imp 6215 6224
= 3896 547
imp 6226 89
all 6227
imp 6228 89
+ 3498 1
= 6230 1555
imp 6231 89
all 6232
imp 6233 89
imp 123 6234
imp 6229 6235
all 6236
+ 827 1
= 6238 127
imp 6239 89
all 6240
imp 6241 89
+ 827 17
+ 6243 1
= 6244 150
imp 6245 89
all 6246
imp 6247 89
imp 123 6248
imp 6242 6249
all 6250
all 6251
spec 159 17 3158
spec 6252 17 6253
spec 6237 127 6254
spec 6225 1 6255
spec 107 17 3158
mp 6211 6256 6257
= 550 5
imp 6259 89
all 6260
imp 6261 89
imp 207 6219
imp 6262 6263
spec 270 127 3158
spec 6264 1 6265
+ 148 550
= 549 6267
imp 6268 89
all 6269
imp 6270 89
imp 6271 89
all 6272
imp 6273 89
imp 6274 5091
imp 5091 6274
imp 6276 89
imp 6275 6277
+ 3498 2904
= 2903 6279
imp 6280 89
all 6281
imp 6282 89
imp 6283 89
all 6284
imp 6285 89
imp 6286 6262
imp 6262 6286
imp 6288 89
imp 6287 6289
imp 6290 89
+ 2739 3753
= 5659 6292
imp 6293 89
all 6294
imp 6295 89
imp 6296 89
all 6297
imp 6298 89
= 2904 5
imp 6300 89
all 6301
imp 6302 89
imp 6299 6303
imp 6303 6299
imp 6305 89
imp 6304 6306
imp 6307 89
all 6308
spec 2815 127 3158
spec 6309 17 6310
spec 6291 1 6311
mp 6275 3158 3158
intro 6313
intro 6314
mp 6278 6312 6315
intro 6316
dne 6317
= 1 150
refl 25
law 6320
subst 6319 25 5 3158 6321
subst 5515 5 25 6322 3158
mp 6274 6318 6323
mp 5091 6266 6324
mp 207 6325 3158
mp 1681 6258 6326
mp 6175 6207 6327
= 150 1
imp 6329 6185
spec 125 25 3158
spec 6330 5 6331
mp 120 6332 3158
mp 6171 6328 6333
intro 6334
= 127 1
imp 6336 89
imp 4748 6337
spec 204 17 3158
spec 6338 5 6339
mp 4615 6340 3158
= 5897 1
= 5897 128
subst 310 1 0 3158 4554
refl 5886
law 6345
subst 6343 0 1 6344 6346
subst 6342 25 5 3158 6347
= 1 5897
subst 6349 5886 17 5888 6346
subst 6336 5886 5 6348 6350
mp 37 6341 6351
intro 6352
mp 207 6335 6353
mp 6167 3158 6354
intro 6355
gen 6356
mp 122 6163 6357
intro 6358
dne 6359
intro 6360
intro 6361
gen 6362
gen 6363
gen 6364
mp 2826 6140 6365
intro 6366
imp 5098 5091
spec 545 17 3158
spec 6368 1 6369
+ 2739 581
+ 5897 583
= 6371 6372
imp 6373 89
all 6374
imp 6375 89
imp 6376 89
all 6377
imp 6378 89
+ 2782 548
+ 5886 550
= 6380 6381
imp 6382 89
all 6383
imp 6384 89
imp 6385 89
all 6386
imp 6387 89
= 559 4908
imp 6389 89
all 6390
imp 6391 89
imp 6392 89
all 6393
imp 6394 89
imp 6388 6395
+ 2780 2902
+ 2782 2904
= 6397 6398
imp 6399 89
all 6400
imp 6401 89
imp 6402 89
all 6403
imp 6404 89
imp 6405 4656
all 6406
+ 2780 3751
+ 2782 3753
= 6408 6409
imp 6410 89
all 6411
imp 6412 89
imp 6413 89
all 6414
imp 6415 89
= 5481 5667
imp 6417 89
all 6418
imp 6419 89
imp 6420 89
all 6421
imp 6422 89
imp 6416 6423
all 6424
all 6425
spec 2794 17 3158
spec 6426 1 6427
spec 6407 0 6428
spec 6396 5 6429
+ 3539 548
= 6431 560
imp 6432 89
all 6433
imp 6434 89
imp 6435 89
all 6436
imp 6437 89
+ 5 0
= 1 5886
add0 5
law 6441
refl 6439
law 6443
subst 6440 6439 5 6442 6444
refl 8
law 6446
spec 6041 8 6052
mp 2808 6448 3158
subst 6040 8 8 6447 6449
subst 6438 5 6439 6445 6450
mp 6379 6430 6451
mp 4801 6370 6452
intro 6453
mp 2809 3158 6454
= 6371 593
imp 6456 89
all 6457
imp 6458 89
imp 6459 89
all 6460
imp 6461 89
+ 3539 550
= 4813 6463
imp 6464 89
all 6465
imp 6466 89
imp 6467 89
all 6468
imp 6469 89
imp 6438 6470
spec 6050 8 6051
spec 6471 5 6472
+ 142 0
+ 6474 550
= 4813 6475
imp 6476 89
all 6477
imp 6478 89
imp 6479 89
all 6480
imp 6481 89
imp 6395 6388
imp 4656 6405
all 6484
imp 6423 6416
all 6486
all 6487
spec 2799 17 3158
spec 6488 1 6489
spec 6485 0 6490
spec 6483 5 6491
spec 5099 1 5100
mp 280 6493 3158
mp 4801 6492 6494
subst 6482 8 8 6447 6495
subst 6438 6439 5 6442 6496
mp 6462 6473 6497
intro 6498
mp 2810 6455 6499
intro 6500
gen 6501
gen 6502
gen 6503
mp 2816 6367 6504
intro 6505
+ 3930 2902
+ 3785 2904
= 6507 6508
imp 6509 89
all 6510
imp 6511 89
imp 6512 89
all 6513
imp 6514 89
+ 142 827
+ 6516 3751
+ 6176 3753
= 6517 6518
imp 6519 89
all 6520
imp 6521 89
imp 6522 89
all 6523
imp 6524 89
= 3953 6508
imp 6526 89
all 6527
imp 6528 89
spec 6523 5 3158
spec 6527 1 3158
= 3953 1
= 1 3825
= 3825 1
subst 6534 3784 3780 3824 3833
subst 6533 2783 3780 6535 3832
subst 4027 3780 2783 6536 4032
subst 4038 549 551 3158 4040
subst 4024 4006 2783 6537 6538
= 1 4023
subst 6540 4005 3884 4042 4040
subst 6532 3929 3884 3952 3957
subst 6532 3884 4005 6541 6542
subst 6532 4005 2783 6539 6543
mp 2784 6531 6544
intro 6545
mp 6529 6530 6546
intro 6547
mp 6525 3158 6548
intro 6549
gen 6550
mp 554 3158 6551
intro 6552
dne 6553
mp 6515 3158 6554
intro 6555
gen 6556
mp 557 3158 6557
intro 6558
dne 6559
intro 6560
gen 6561
gen 6562
gen 6563
gen 6564
mp 2800 6506 6565
intro 6566
subst 6534 3780 4006 4033 6535
subst 6532 2783 4006 6568 3158
= 1 3953
subst 6570 2781 3884 6542 3956
subst 4024 3884 2781 6571 4042
subst 4024 2781 4006 6569 6572
mp 4007 4022 6573
mp 552 4004 6574
intro 6575
mp 4002 4003 6576
intro 6577
mp 3998 3158 6578
intro 6579
gen 6580
mp 2786 3158 6581
intro 6582
dne 6583
mp 2912 3158 6584
intro 6585
gen 6586
mp 2789 3158 6587
intro 6588
dne 6589
intro 6590
gen 6591
gen 6592
gen 6593
gen 6594
mp 2795 6567 6595
intro 6596
spec 2570 1 3158
= 2184 1
subst 472 5 2769 3158 5866
* 4442 1
* 4442 5
= 6602 1
+ 55 55
+ 1330 1330
= 6605 1
+ 1 55
+ 5 1330
= 6608 8
spec 56 1 3158
refl 6607
law 6611
subst 6609 55 1 6610 6612
+ 1 1330
= 6605 6614
refl 6604
law 6616
subst 6615 55 1 6610 6617
subst 6606 6607 2769 6613 6618
= 6601 6604
+ 51 5
* 6621 1
+ 55 59
= 6622 6623
all 6624
spec 80 51 3158
spec 6625 51 6626
spec 6620 1 6627
subst 6603 6604 2769 6619 6628
= 2184 64
refl 325
law 6631
subst 6630 286 4442 4455 6632
subst 6599 6601 2769 6629 6633
subst 6599 2769 5 6600 6634
mp 326 6598 6635
intro 6636
mp 2572 3158 6637
intro 6638
gen 6639
mp 2772 3158 6640
intro 6641
dne 6642
intro 6643
mp 2774 3158 6644
spec 3031 1 3158
= 1 2184
subst 6647 325 5 3158 6632
subst 717 325 2769 6634 6648
mp 2770 6646 6649
intro 6650
mp 3033 3158 6651
intro 6652
gen 6653
mp 328 3158 6654
intro 6655
dne 6656
intro 6657
mp 2775 6645 6658
intro 6659
gen 6660
mp 2779 6597 6661
intro 6662
imp 3119 89
all 6664
imp 6665 89
spec 229 1 3158
spec 228 51 6667
spec 323 1 3158
spec 322 51 6669
mp 2761 3158 3158
intro 6671
intro 6672
mp 2763 3158 6673
intro 6674
dne 6675
spec 408 51 3158
mp 2752 6676 6677
mp 2541 3158 3158
intro 6679
intro 6680
mp 2759 6678 6681
intro 6682
dne 6683
mp 2541 6670 6684
mp 6666 6668 6685
spec 5394 1 5395
spec 112 1 3158
mp 112 6687 6688
subst 206 0 1 3158 5170
mp 206 3158 6690
intro 6691
mp 4529 6689 6692
mp 256 6686 6693
intro 6694
intro 6695
gen 6696
gen 6697
mp 2768 6663 6698
intro 6699
= 3539 1
= 2782 25
refl 6062
law 6703
subst 6702 17 1 3158 6704
= 3539 3866
refl 2739
law 6707
subst 6706 127 5 3158 6708
subst 6701 6062 8 6705 6709
intro 6710
intro 6711
gen 6712
gen 6713
gen 6714
gen 6715
mp 2746 6700 6716
intro 6717
mp 1761 3158 3158
mp 2445 3158 3158
mp 2537 3158 3158
mp 341 3158 3158
mp 2552 3158 3158
mp 2587 3158 3158
mp 2612 3158 3158
mp 2633 3158 3158
mp 2702 3158 3158
mp 2708 3158 3158
mp 1224 6728 3158
intro 6729
mp 2711 6727 6730
intro 6731
mp 2714 6726 6732
intro 6733
mp 2717 6725 6734
intro 6735
mp 2720 6724 6736
intro 6737
mp 2723 6723 6738
intro 6739
mp 2726 6722 6740
intro 6741
mp 2729 6721 6742
intro 6743
mp 2732 6720 6744
intro 6745
mp 2735 6719 6746
intro 6747
mp 2738 6718 6748
intro 6749
= 127 208
imp 6751 89
all 6752
spec 213 17 3158
spec 4530 17 4531
mp 453 6755 3158
refl 17
law 6757
subst 448 17 0 3158 6758
mp 5439 6756 6759
intro 6760
mp 813 6754 6761
* 127 208
= 6763 235
imp 6764 5213
* 142 208
= 6766 236
imp 6767 3252
all 6768
spec 244 17 3158
spec 6769 5 6770
spec 6765 1 6771
= 272 70
* 127 142
= 6774 1
* 5 127
= 701 1
* 1 142
= 583 6778
spec 66 127 3158
spec 6779 5 6780
subst 6777 163 6776 6781 3158
= 1 701
spec 6779 17 6780
refl 646
law 6785
subst 6783 646 851 6784 6786
subst 6775 646 6776 6782 6787
subst 6773 127 208 3158 6788
mp 237 6772 6789
mp 37 3158 6790
intro 6791
gen 6792
mp 6753 6762 6793
intro 6794
dne 6795
intro 6796
intro 6797
gen 6798
gen 6799
gen 6800
mp 2708 6750 6801
intro 6802
* 6 1590
s 6804
= 5227 6805
imp 6806 89
all 6807
imp 6808 89
* 1 6805
+ 6810 547
= 1735 6811
imp 6812 89
all 6813
imp 6814 89
imp 6815 89
imp 6809 6816
imp 6817 89
imp 6818 89
imp 432 6819
imp 6820 89
imp 6821 89
all 6822
imp 6823 89
imp 5091 6824
imp 1777 6825
all 6826
imp 1464 6827
all 6828
* 674 1590
s 6830
= 7 6831
imp 6832 89
all 6833
imp 6834 89
* 1 6831
+ 6836 5
= 1735 6837
imp 6838 89
all 6839
imp 6840 89
imp 6841 89
imp 6835 6842
imp 6843 89
* 6 827
s 6845
= 675 6846
imp 6847 89
all 6848
imp 6849 89
* 1 6846
+ 6851 142
= 1590 6852
imp 6853 89
all 6854
imp 6855 89
imp 6856 89
imp 6850 6857
imp 6858 89
imp 6859 89
imp 710 6860
imp 6861 89
imp 6862 89
all 6863
imp 6864 89
imp 280 6865
imp 6844 6866
spec 6828 17 3158
mp 6211 6868 6257
spec 6867 1 6869
mp 2500 6870 3158
mp 267 6871 3158
intro 6872
* 1367 1735
s 6874
= 7 6875
imp 6876 89
all 6877
imp 6878 89
* 1 6875
+ 6880 5
= 1768 6881
imp 6882 89
all 6883
imp 6884 89
imp 6885 89
imp 6879 6886
imp 6887 89
imp 414 6819
imp 6889 89
imp 6890 89
all 6891
imp 6892 89
imp 5091 6893
imp 6888 6894
all 6895
imp 345 6896
imp 6828 6897
all 6898
* 51 1590
s 6900
= 7 6901
imp 6902 89
all 6903
imp 6904 89
* 1 6901
+ 6906 5
= 1735 6907
imp 6908 89
all 6909
imp 6910 89
imp 6911 89
imp 6905 6912
imp 6913 89
= 7 0
imp 6915 89
all 6916
imp 6917 89
imp 6918 6860
imp 6919 89
imp 6920 89
all 6921
imp 6922 89
imp 280 6923
imp 6914 6924
all 6925
imp 4760 6926
ind 6828
= 272 51
imp 6929 89
all 6930
imp 6931 89
spec 1239 17 3158
mp 989 6933 3158
= 287 6901
imp 6935 89
all 6936
imp 6937 89
+ 6906 51
= 1735 6939
imp 6940 89
all 6941
imp 6942 89
imp 6943 89
imp 6938 6944
imp 6945 89
* 51 1735
s 6947
= 184 6948
imp 6949 89
all 6950
imp 6951 89
* 1 6948
+ 6953 17
= 1768 6954
imp 6955 89
all 6956
imp 6957 89
imp 6958 89
imp 6952 6959
imp 6960 89
= 7 6948
imp 6962 89
all 6963
imp 6964 89
+ 6953 5
= 1768 6966
imp 6967 89
all 6968
imp 6969 89
imp 6970 89
imp 6965 6971
imp 6972 89
imp 6973 119
imp 6961 6974
* 51 1768
s 6976
= 184 6977
imp 6978 89
all 6979
imp 6980 89
* 1 6977
+ 6982 17
= 2340 6983
imp 6984 89
all 6985
imp 6986 89
imp 6987 89
imp 6981 6988
imp 6989 89
= 7 6977
imp 6991 89
all 6992
imp 6993 89
+ 6982 5
= 2340 6995
imp 6996 89
all 6997
imp 6998 89
imp 6999 89
imp 6994 7000
imp 7001 89
imp 7002 119
imp 6990 7003
all 7004
* 410 2340
s 7006
= 184 7007
imp 7008 89
all 7009
imp 7010 89
* 1 7007
+ 7012 17
= 2381 7013
imp 7014 89
all 7015
imp 7016 89
imp 7017 89
imp 7011 7018
imp 7019 89
= 7 7007
imp 7021 89
all 7022
imp 7023 89
+ 7012 5
= 2381 7025
imp 7026 89
all 7027
imp 7028 89
imp 7029 89
imp 7024 7030
imp 7031 89
imp 7032 119
imp 7020 7033
all 7034
all 7035
= 2388 1542
imp 7037 89
all 7038
imp 7039 89
imp 7040 89
imp 1540 7041
imp 7042 89
= 2388 1663
imp 7044 89
all 7045
imp 7046 89
imp 7047 89
imp 1662 7048
imp 7049 89
imp 7050 119
imp 7043 7051
all 7052
all 7053
all 7054
spec 1676 1590 3158
spec 7055 827 7056
spec 7036 0 7057
spec 7005 1 7058
spec 6975 51 7059
mp 6914 7060 3158
mp 6946 7061 3158
subst 5091 1 51 7062 3158
mp 6932 6934 7063
intro 7064
dne 7065
intro 7066
intro 7067
gen 7068
intro 7069
mp 6927 6928 7070
= 7 2335
imp 7072 89
all 7073
imp 7074 89
+ 2341 5
= 2340 7076
imp 7077 89
all 7078
imp 7079 89
imp 7080 89
imp 7075 7081
imp 7082 89
imp 7083 89
all 7084
* 183 2340
s 7086
= 7 7087
imp 7088 89
all 7089
imp 7090 89
* 1 7087
+ 7092 5
= 2381 7093
imp 7094 89
all 7095
imp 7096 89
imp 7097 89
imp 7091 7098
imp 7099 89
imp 7100 89
all 7101
imp 7102 89
= 2388 1356
imp 7104 89
all 7105
imp 7106 89
imp 7107 89
imp 1354 7108
imp 7109 89
imp 7110 89
all 7111
imp 7112 89
all 7113
spec 1444 1735 3158
spec 7114 1590 7115
spec 7103 5 7116
= 7 674
imp 7118 89
all 7119
imp 7120 89
* 6 1735
s 7122
= 5249 7123
imp 7124 89
all 7125
imp 7126 89
* 1 7123
+ 7128 827
= 1768 7129
imp 7130 89
all 7131
imp 7132 89
imp 7133 89
imp 7127 7134
imp 7135 89
imp 7136 89
imp 7121 7137
imp 7138 89
imp 7139 89
all 7140
imp 7141 89
* 674 1735
s 7143
= 7 7144
imp 7145 89
all 7146
imp 7147 89
* 1 7144
+ 7149 5
= 1768 7150
imp 7151 89
all 7152
imp 7153 89
imp 7154 89
imp 7148 7155
imp 7156 89
imp 7157 89
all 7158
* 183 1768
s 7160
= 7 7161
imp 7162 89
all 7163
imp 7164 89
* 1 7161
+ 7166 5
= 2340 7167
imp 7168 89
all 7169
imp 7170 89
imp 7171 89
imp 7165 7172
imp 7173 89
imp 7174 89
all 7175
imp 7176 89
= 2381 1356
imp 7178 89
all 7179
imp 7180 89
imp 7181 89
imp 1354 7182
imp 7183 89
imp 7184 89
all 7185
imp 7186 89
all 7187
spec 1444 1590 3158
spec 7188 827 7189
spec 7177 17 7190
= 7 676
imp 7192 89
all 7193
imp 7194 89
s 1590
+ 7196 1
* 6 1768
s 7198
= 7197 7199
imp 7200 89
all 7201
imp 7202 89
* 1 7199
+ 7204 1590
= 2340 7205
imp 7206 89
all 7207
imp 7208 89
imp 7209 89
imp 7203 7210
imp 7211 89
imp 7212 89
imp 7195 7213
imp 7214 89
imp 7215 89
all 7216
imp 7217 89
imp 6303 89
imp 710 7213
imp 7220 89
imp 7221 89
all 7222
= 2904 17
imp 7224 89
all 7225
imp 7226 89
* 674 2340
s 7228
= 184 7229
imp 7230 89
all 7231
imp 7232 89
* 1 7229
+ 7234 17
= 2381 7235
imp 7236 89
all 7237
imp 7238 89
imp 7239 89
imp 7233 7240
imp 7241 89
* 676 2381
s 7243
= 7 7244
imp 7245 89
all 7246
imp 7247 89
* 1 7244
+ 7249 5
= 2388 7250
imp 7251 89
all 7252
imp 7253 89
imp 7254 89
imp 7248 7255
imp 7256 89
= 3753 5
imp 7258 89
all 7259
imp 7260 89
s 1735
+ 7262 1
* 6 2340
s 7264
= 7263 7265
imp 7266 89
all 7267
imp 7268 89
* 1 7265
+ 7270 1735
= 2381 7271
imp 7272 89
all 7273
imp 7274 89
imp 7275 89
imp 7269 7276
imp 7277 89
imp 7278 89
imp 4988 7279
imp 7280 89
imp 7281 89
all 7282
imp 7283 89
imp 7261 7284
imp 7257 7285
= 143 1590
imp 7287 89
all 7288
imp 7289 89
= 675 1590
imp 7291 89
all 7292
imp 7293 89
= 143 674
imp 7295 89
all 7296
imp 7297 89
= 3896 676
imp 7299 89
all 7300
imp 7301 89
= 5227 5
imp 7303 89
all 7304
imp 7305 89
imp 7306 6219
imp 7302 7307
= 6238 17
imp 7309 89
all 7310
imp 7311 89
= 6238 5
imp 7313 89
all 7314
imp 7315 89
imp 123 7316
imp 7312 7317
all 7318
spec 140 127 3158
spec 7319 410 7320
spec 7308 827 7321
spec 117 127 3158
mp 7298 7322 7323
mp 7294 7324 3158
mp 7290 3158 7325
spec 7286 5 7326
mp 7242 7327 3158
= 2904 2501
imp 7329 89
all 7330
imp 7331 89
imp 7219 7227
imp 7332 7333
imp 7333 7332
imp 7335 89
imp 7334 7336
= 287 827
imp 7338 89
all 7339
imp 7340 89
= 59 1590
imp 7342 89
all 7343
imp 7344 89
= 1 827
imp 309 7346
imp 7345 7347
all 7348
imp 7349 89
imp 7341 7350
imp 7351 89
= 287 1590
imp 7353 89
all 7354
imp 7355 89
= 59 1735
imp 7357 89
all 7358
imp 7359 89
= 1 1590
imp 309 7361
imp 7360 7362
all 7363
imp 7364 89
imp 7356 7365
imp 7366 89
= 3753 69
imp 7368 89
all 7369
imp 7370 89
= 3753 17
imp 7372 89
all 7373
imp 7374 89
imp 7375 89
imp 7376 7261
imp 7371 7377
imp 7377 7371
imp 7379 89
imp 7378 7380
imp 7381 89
imp 7367 7382
= 287 1735
imp 7384 89
all 7385
imp 7386 89
= 59 1768
imp 7388 89
all 7389
imp 7390 89
= 1 1735
imp 309 7392
imp 7391 7393
all 7394
imp 7395 89
imp 7387 7396
imp 7397 89
= 5056 69
imp 7399 89
all 7400
imp 7401 89
= 5056 17
imp 7403 89
all 7404
imp 7405 89
imp 7406 89
= 5056 5
imp 7408 89
all 7409
imp 7410 89
imp 7407 7411
imp 7402 7412
imp 7412 7402
imp 7414 89
imp 7413 7415
imp 7416 89
imp 7398 7417
all 7418
spec 2642 547 3158
spec 7419 1 7420
spec 7383 5 7421
mp 7352 7422 3158
mp 7334 3158 3158
intro 7424
intro 7425
mp 7337 7423 7426
intro 7427
dne 7428
= 1 2501
* 1845 2340
s 7431
= 696 7432
imp 7433 89
all 7434
imp 7435 89
* 1 7432
+ 7437 127
= 2381 7438
imp 7439 89
all 7440
imp 7441 89
imp 7442 89
imp 7436 7443
imp 7444 89
= 2503 7432
imp 7446 89
all 7447
imp 7448 89
+ 7437 2501
= 2381 7450
imp 7451 89
all 7452
imp 7453 89
imp 7454 89
imp 7449 7455
imp 7456 89
s 851
+ 7458 1
= 7459 2383
imp 7460 89
all 7461
imp 7462 89
+ 2389 851
= 2388 7464
imp 7465 89
all 7466
imp 7467 89
imp 7468 89
imp 7463 7469
imp 7470 89
= 7 2383
imp 7472 89
all 7473
imp 7474 89
+ 2389 5
= 2388 7476
imp 7477 89
all 7478
imp 7479 89
imp 7480 89
imp 7475 7481
imp 7482 89
= 2501 1
imp 7483 7484
imp 7471 7485
s 1834
* 7487 2388
s 7488
= 184 7489
imp 7490 89
all 7491
imp 7492 89
v n13
* 1 7489
+ 7495 17
= 7494 7496
imp 7497 89
all 7498
imp 7499 89
imp 7500 89
imp 7493 7501
imp 7502 89
= 7 7489
imp 7504 89
all 7505
imp 7506 89
+ 7495 5
= 7494 7508
imp 7509 89
all 7510
imp 7511 89
imp 7512 89
imp 7507 7513
imp 7514 89
imp 7515 119
imp 7503 7516
all 7517
* 410 7494
s 7519
= 184 7520
imp 7521 89
all 7522
imp 7523 89
v n14
* 1 7520
+ 7526 17
= 7525 7527
imp 7528 89
all 7529
imp 7530 89
imp 7531 89
imp 7524 7532
imp 7533 89
= 7 7520
imp 7535 89
all 7536
imp 7537 89
+ 7526 5
= 7525 7539
imp 7540 89
all 7541
imp 7542 89
imp 7543 89
imp 7538 7544
imp 7545 89
imp 7546 119
imp 7534 7547
all 7548
all 7549
v n15
= 7551 1542
imp 7552 89
all 7553
imp 7554 89
imp 7555 89
imp 1540 7556
imp 7557 89
= 7551 1663
imp 7559 89
all 7560
imp 7561 89
imp 7562 89
imp 1662 7563
imp 7564 89
imp 7565 119
imp 7558 7566
all 7567
all 7568
all 7569
spec 1676 2340 3158
spec 7570 1768 7571
spec 7550 410 7572
spec 7518 64 7573
spec 7486 17 7574
= 5227 1735
imp 7576 89
all 7577
imp 7578 89
= 696 7244
imp 7580 89
all 7581
imp 7582 89
+ 7249 127
= 2388 7584
imp 7585 89
all 7586
imp 7587 89
imp 7588 89
imp 7583 7589
imp 7590 89
* 676 1768
s 7592
= 7 7593
imp 7594 89
all 7595
imp 7596 89
* 1 7593
+ 7598 5
= 2340 7599
imp 7600 89
all 7601
imp 7602 89
imp 7603 89
imp 7597 7604
imp 7605 89
s 6776
+ 7607 1
= 7608 2383
imp 7609 89
all 7610
imp 7611 89
+ 2389 6776
= 2388 7613
imp 7614 89
all 7615
imp 7616 89
imp 7617 89
imp 7612 7618
imp 7619 89
imp 7606 7620
imp 7591 7621
imp 7579 7622
= 5249 1768
imp 7624 89
all 7625
imp 7626 89
* 1834 2388
s 7628
= 184 7629
imp 7630 89
all 7631
imp 7632 89
* 1 7629
+ 7634 17
= 7494 7635
imp 7636 89
all 7637
imp 7638 89
imp 7639 89
imp 7633 7640
imp 7641 89
* 1834 2340
s 7643
= 7 7644
imp 7645 89
all 7646
imp 7647 89
* 1 7644
+ 7649 5
= 2381 7650
imp 7651 89
all 7652
imp 7653 89
imp 7654 89
imp 7648 7655
imp 7656 89
= 2503 7489
imp 7658 89
all 7659
imp 7660 89
+ 7495 2501
= 7494 7662
imp 7663 89
all 7664
imp 7665 89
imp 7666 89
imp 7661 7667
imp 7668 89
imp 7657 7669
imp 7642 7670
imp 7627 7671
all 7672
= 696 2340
imp 7674 89
all 7675
imp 7676 89
* 410 2381
s 7678
= 7 7679
imp 7680 89
all 7681
imp 7682 89
* 1 7679
+ 7684 5
= 2388 7685
imp 7686 89
all 7687
imp 7688 89
imp 7689 89
imp 7683 7690
imp 7691 89
* 1106 7494
s 7693
= 2503 7694
imp 7695 89
all 7696
imp 7697 89
* 1 7694
+ 7699 2501
= 7525 7700
imp 7701 89
all 7702
imp 7703 89
imp 7704 89
imp 7698 7705
imp 7706 89
imp 7692 7707
imp 7534 7708
imp 7677 7709
all 7710
all 7711
spec 7712 127 3158
spec 7673 5 7713
spec 7623 1 7714
mp 7294 7715 3158
mp 7242 7716 3158
mp 7157 7717 3158
mp 7457 7575 7718
mp 7445 7719 3158
refl 64
law 7721
subst 7430 64 17 7720 7722
subst 7261 17 64 7723 3158
mp 7332 7429 7724
mp 7219 7725 3158
mp 7227 7328 7726
= 7 1834
imp 7728 89
all 7729
imp 7730 89
imp 7731 7279
imp 7732 89
imp 7733 89
all 7734
imp 7735 89
spec 7734 1 3158
imp 7316 201
imp 1728 7738
spec 6065 142 6066
spec 7739 674 7740
mp 710 7741 3158
spec 117 142 3158
mp 7302 7742 7743
mp 7195 3158 7744
mp 7212 7745 3158
intro 7746
mp 7215 7737 7747
intro 7748
intro 7749
mp 7212 3158 3158
intro 7751
intro 7752
mp 7220 3158 7753
intro 7754
dne 7755
mp 7212 7750 7756
intro 7757
mp 7220 3158 5752
intro 7759
dne 7760
mp 710 7758 7761
intro 7762
mp 7221 7763 3158
mp 7736 3158 7764
intro 7765
gen 7766
mp 7223 7727 7767
intro 7768
dne 7769
mp 7218 3158 7770
intro 7771
= 675 674
imp 7773 89
all 7774
imp 7775 89
= 5249 7144
imp 7777 89
all 7778
imp 7779 89
+ 7149 827
= 1768 7781
imp 7782 89
all 7783
imp 7784 89
imp 7785 89
imp 7780 7786
imp 7787 89
imp 7788 89
imp 7776 7789
imp 7790 89
spec 7216 127 3158
spec 107 410 3158
mp 7776 3158 7793
imp 6303 5265
imp 5265 6303
imp 7796 89
imp 7795 7797
= 827 1
imp 7261 7799
imp 7799 7261
imp 7801 89
imp 7800 7802
imp 7803 89
imp 316 7804
imp 7367 7805
spec 978 547 3158
spec 7806 1 7807
mp 7352 7808 3158
imp 7606 316
imp 7579 7810
= 184 1768
imp 7812 89
all 7813
imp 7814 89
imp 7100 316
imp 7815 7816
all 7817
spec 7818 127 3158
spec 7811 1 7819
mp 7294 7820 3158
mp 7157 7821 3158
mp 316 7809 7822
mp 7795 3158 3158
intro 7824
intro 7825
mp 7798 7823 7826
intro 7827
dne 7828
mp 6303 7829 3158
refl 547
law 7831
subst 7346 547 1 7830 7832
subst 7606 1 547 7833 3158
mp 7788 7794 7834
intro 7835
mp 7791 7792 7836
intro 7837
mp 7218 3158 7838
intro 7839
mp 7219 7772 7840
intro 7841
dne 7842
mp 7218 3158 7843
intro 7844
gen 7845
mp 7159 7191 7846
intro 7847
dne 7848
mp 7142 3158 7849
intro 7850
gen 7851
mp 7085 7117 7852
intro 7853
dne 7854
intro 7855
intro 7856
gen 7857
intro 7858
intro 7859
gen 7860
mp 6899 7071 7861
mp 6829 6873 7862
intro 7863
intro 7864
intro 7865
intro 7866
intro 7867
intro 7868
gen 7869
gen 7870
gen 7871
gen 7872
gen 7873
gen 7874
gen 7875
mp 2702 6803 7876
intro 7877
imp 893 280
imp 280 893
imp 7880 89
imp 7879 7881
imp 621 308
imp 295 7883
all 7884
= 59 161
imp 7886 89
all 7887
imp 7888 89
imp 7889 295
imp 295 7889
imp 7891 89
imp 7890 7892
imp 7893 89
imp 7885 7894
all 7895
spec 931 5 3158
spec 7896 1 7897
spec 929 17 7898
imp 309 4216
imp 621 7900
= 287 142
imp 7902 89
all 7903
imp 7904 89
all 7901
imp 7906 89
imp 7905 7907
mp 7906 3158 3158
intro 7909
intro 7910
mp 7908 3158 7911
intro 7912
dne 7913
spec 7901 1 7914
mp 498 7915 3158
mp 309 7916 3158
subst 498 1 127 7917 3158
mp 608 3158 7918
intro 7919
dne 7920
intro 7921
intro 7922
gen 7923
mp 1305 7899 7924
mp 7879 3158 3158
intro 7926
intro 7927
mp 7882 7925 7928
intro 7929
dne 7930
mp 893 7931 3158
intro 7932
intro 7933
mp 2635 3158 7934
= 1 69
* 1 17
= 70 7937
spec 66 5 3158
spec 7938 1 7939
refl 59
law 7941
subst 7936 59 64 7940 7942
= 583 17
imp 7944 89
all 7945
imp 7946 89
= 583 69
imp 7948 89
all 7949
imp 7950 89
imp 7947 7951
= 550 17
imp 7953 89
all 7954
imp 7955 89
= 550 69
imp 7957 89
all 7958
imp 7959 89
imp 7956 7960
all 7961
spec 896 17 3158
spec 7962 1 7963
spec 7952 5 7964
mp 991 3158 3158
mp 280 7965 7966
subst 5091 64 59 7943 7967
mp 893 3158 7968
intro 7969
= 583 163
imp 7971 89
all 7972
imp 7973 89
imp 608 7974
spec 7962 5 7963
spec 7975 1 7976
mp 276 7977 3158
mp 893 3158 7978
intro 7979
mp 991 7970 7980
intro 7981
dne 7982
intro 7983
mp 2636 7935 7984
intro 7985
intro 7986
gen 7987
gen 7988
gen 7989
mp 2643 7878 7990
intro 7991
spec 2623 1 3158
mp 2620 3158 3158
intro 7994
intro 7995
mp 2622 7993 7996
intro 7997
dne 7998
mp 291 3158 3158
imp 498 89
imp 432 8001
imp 291 8002
spec 8003 1 3158
mp 291 8004 3158
mp 299 8005 3158
imp 280 267
imp 2961 8007
spec 284 1 3158
spec 283 5 8009
spec 8008 17 8010
mp 295 8011 3158
mp 2961 8012 3158
mp 303 8006 8013
intro 8014
intro 8015
intro 8016
gen 8017
mp 2615 8000 8018
intro 8019
mp 2618 7999 8020
intro 8021
mp 307 3158 3158
intro 8023
intro 8024
mp 2626 3158 8025
intro 8026
dne 8027
mp 307 8022 8028
intro 8029
mp 295 3158 3158
intro 8031
intro 8032
mp 2626 3158 8033
intro 8034
dne 8035
mp 295 8030 8036
intro 8037
mp 2627 3158 3158
intro 8039
intro 8040
mp 2629 3158 8041
intro 8042
dne 8043
mp 2627 8038 8044
intro 8045
intro 8000
intro 8047
mp 2629 3158 8048
intro 8049
dne 8050
mp 291 8046 8051
intro 8052
mp 2630 8053 3158
intro 8054
gen 8055
gen 8056
mp 2633 7992 8057
intro 8058
mp 315 3158 8048
intro 8060
dne 8061
mp 291 3158 8062
spec 1135 1 3158
spec 1134 5 8064
mp 295 8065 3158
mp 291 8066 3158
mp 299 8067 3158
mp 962 8068 3158
intro 8069
intro 8070
intro 8071
gen 8072
mp 2615 8063 8073
intro 8074
intro 8075
mp 2619 3158 8076
spec 1058 1 3158
mp 291 8078 3158
mp 1030 8079 3158
spec 2599 1 3158
mp 291 8081 3158
mp 299 8082 3158
mp 295 8083 3158
intro 8084
mp 1049 3158 4771
intro 8086
dne 8087
mp 299 8085 8088
intro 8089
mp 1049 3158 8048
intro 8091
dne 8092
mp 291 8090 8093
intro 8094
mp 1050 3158 3158
intro 8096
intro 8097
mp 1052 3158 8098
intro 8099
dne 8100
mp 1050 8095 8101
intro 8102
mp 1052 3158 8033
intro 8104
dne 8105
mp 295 8103 8106
intro 8107
mp 1053 8108 3158
mp 89 3158 8109
intro 8110
gen 8111
mp 1055 8080 8112
intro 8113
dne 8114
intro 8115
dne 8116
intro 8117
mp 2615 3158 3158
intro 8119
intro 8120
mp 2617 3158 8121
intro 8122
dne 8123
mp 2615 8118 8124
intro 8125
mp 2617 3158 8048
intro 8127
dne 8128
mp 291 8126 8129
intro 8130
mp 2618 8131 3158
intro 8132
mp 2620 8077 8133
intro 8134
gen 8135
mp 2624 8059 8136
intro 8137
mp 956 3158 3158
spec 92 5 3158
mp 2597 3158 8140
spec 1134 17 8064
mp 303 8142 3158
mp 291 8143 3158
mp 432 8144 3158
all 8003
= 696 1167
imp 8147 89
all 8148
imp 8149 89
= 675 992
imp 8151 89
all 8152
imp 8153 89
imp 621 89
imp 299 8155
imp 291 8156
all 8157
imp 7908 89
imp 8158 8159
imp 8154 8160
imp 291 8161
imp 7905 8162
spec 2592 17 3158
spec 8163 5 8164
mp 983 8165 3158
mp 956 8166 3158
mp 8150 8167 3158
mp 8146 8168 3158
mp 989 8145 8169
intro 8170
intro 8171
intro 8172
gen 8173
mp 2600 8141 8174
intro 8175
mp 2603 8139 8176
intro 8177
intro 8178
intro 8179
intro 8180
intro 8181
gen 8182
gen 8183
mp 2612 8138 8184
intro 8185
spec 403 1 3158
imp 291 256
imp 2752 8188
spec 4753 286 4754
spec 8189 1 8190
spec 117 51 3158
mp 2752 8191 8192
mp 291 8193 3158
mp 256 8187 8194
imp 219 8001
imp 291 8196
all 8197
= 675 1076
imp 8199 89
all 8200
imp 8201 89
imp 219 8155
imp 291 8203
all 8204
imp 8205 8159
imp 8202 8206
imp 7905 8207
spec 1208 17 3158
spec 8208 1 8209
mp 983 8210 3158
subst 8154 5 208 3158 3158
mp 1180 8211 8212
imp 345 8155
imp 291 8214
spec 8215 1 3158
mp 291 8216 3158
subst 448 17 6 3158 6758
spec 190 1 3158
spec 189 5 8219
mp 219 8220 3158
subst 201 6 17 8218 8221
mp 432 8217 8222
intro 8223
intro 8224
gen 8225
mp 8198 8213 8226
mp 989 3158 8227
intro 8228
gen 8229
mp 211 8195 8230
intro 8231
dne 8232
intro 8233
intro 8234
intro 8235
intro 8236
gen 8237
gen 8238
mp 2593 8186 8239
intro 8240
imp 2558 89
= 1 2562
imp 8243 89
imp 267 329
imp 2572 8245
all 8246
spec 284 286 3158
spec 8247 1 8248
spec 8246 17 8249
* 286 6
= 8251 1
spec 327 6 3158
* 286 183
= 8254 1
s 2562
+ 2574 1
= 8257 5
imp 8258 89
all 8259
imp 8260 89
= 8 2574
imp 8262 89
all 8263
imp 8264 89
spec 228 8256 6667
spec 322 8256 6669
mp 2579 8267 3158
mp 8265 8266 8268
= 2562 1
imp 8270 89
+ 2554 1
= 8272 5
imp 8273 89
all 8274
imp 8275 89
* 286 127
+ 8277 51
+ 8278 1
= 8279 5
imp 8280 89
all 8281
imp 8282 89
= 2554 1
imp 8284 89
s 8278
+ 8286 1
= 8287 5
imp 8288 89
all 8289
imp 8290 89
imp 8285 8291
imp 8283 8292
spec 225 2562 3158
spec 8293 1 8294
spec 362 1 3158
spec 361 2562 8296
mp 8242 8297 3158
mp 8276 8295 8298
= 1 2554
refl 2562
law 8301
subst 8300 2562 1 3158 8302
mp 8243 3158 8303
intro 8304
mp 8271 8299 8305
mp 8261 8269 8306
subst 310 1 8256 8307 4554
+ 51 3658
+ 51 8309
= 1 2574
= 2574 1
+ 8309 51
+ 51 3471
+ 8314 51
= 8315 1
+ 3658 51
+ 51 8317
+ 3471 51
+ 51 8319
= 8320 252
= 8319 1
+ 5 6621
+ 17 252
+ 51 25
= 8324 8325
+ 127 8
+ 5 128
= 8327 8328
all 8329
spec 34 5 3158
spec 8330 51 8331
spec 8326 5 8332
+ 5 3076
+ 17 3104
= 8335 25
spec 3230 51 3231
refl 8334
law 8338
subst 8336 3076 6621 8337 8339
+ 3471 1
+ 17 25
= 8341 8342
= 174 8327
all 8344
spec 23 5 3158
spec 8345 5 8346
spec 8343 51 8347
subst 8322 8334 8323 8340 8348
subst 8322 8323 8309 8333 8349
refl 8318
law 8351
subst 8321 8317 8309 8350 8352
+ 8314 1
+ 51 8341
= 8354 8355
+ 6621 1
+ 51 8
= 8357 8358
all 8359
spec 23 51 3158
spec 8360 3658 8361
spec 8356 51 8362
subst 8316 8318 8310 8353 8363
s 8309
= 1 8315
+ 8309 0
s 8367
+ 8314 0
s 8369
= 8370 208
add0 8309
law 8372
refl 8368
law 8374
subst 8371 8367 8309 8373 8375
addS 8309 0
law 8377
subst 8316 8368 8365 8376 8378
refl 8313
law 8380
subst 8366 8313 8365 8379 8381
= 2574 208
+ 1 51
= 2554 8384
= 2553 1
* 4442 17
= 8387 1
* 51 17
+ 8389 8389
= 8390 1
+ 17 8389
= 8392 25
spec 56 5 3158
refl 6608
law 8395
subst 8393 1330 5 8394 8396
+ 1 8389
= 8390 8398
refl 6605
law 8400
subst 8399 1330 5 8394 8401
subst 8391 6608 3658 8397 8402
spec 6620 5 6627
subst 8388 6605 3658 8403 8404
= 2553 7937
refl 2184
law 8407
subst 8406 286 4442 4455 8408
subst 8386 6602 3658 8405 8409
subst 8385 2184 3658 8410 8302
subst 8284 8317 8309 8350 8411
refl 8256
law 8413
subst 8383 2562 8309 8412 8414
subst 8312 8365 8313 8382 8415
subst 8312 8313 8310 8364 8416
subst 8311 8256 8310 8417 8414
* 4442 6621
+ 51 17
* 4442 8420
= 8421 1
+ 6621 6621
+ 8420 8420
= 8424 1
+ 51 8323
+ 17 8420
+ 51 8427
= 8428 252
refl 8426
law 8430
subst 8429 8323 8309 8333 8431
+ 8420 1
= 8433 8325
spec 8360 5 8361
spec 8434 6621 8435
subst 8425 8426 8310 8432 8436
* 51 6621
+ 8438 8438
* 51 8420
+ 8440 8440
= 8441 1
+ 6621 8438
+ 8420 8440
= 8444 8433
= 8440 1
+ 1066 1330
+ 1066 8389
= 8448 1
+ 51 1330
+ 51 8389
= 8451 252
refl 8450
law 8453
subst 8452 1330 5 8394 8454
= 8448 8398
spec 56 51 3158
refl 8447
law 8458
subst 8456 1066 51 8457 8459
subst 8449 8450 6621 8455 8460
* 51 252
+ 1066 55
= 8462 8463
* 51 8
+ 1330 55
= 8465 8466
all 8467
spec 74 51 3158
spec 8468 51 8469
spec 8464 5 8470
subst 8446 8447 6621 8461 8471
refl 8443
law 8473
subst 8445 8438 6621 8472 8474
+ 1 8440
= 8441 8476
refl 8439
law 8478
subst 8477 8438 6621 8472 8479
subst 8442 8443 8423 8475 8480
spec 6620 6621 6627
subst 8422 8439 8423 8481 8482
subst 8422 8423 8310 8437 8483
* 4442 6
* 4442 183
= 8486 6601
= 183 1
= 3104 1
s 6439
s 5886
= 8491 208
refl 8490
law 8493
subst 8492 6439 5 6442 8494
addS 5 0
law 8496
subst 8489 8490 6 8495 8497
refl 3076
law 8499
subst 3105 3076 6 8498 8500
subst 8488 3076 6621 8337 8501
refl 8485
law 8503
subst 8487 6 6621 8502 8504
* 1 183
= 8254 8506
refl 8251
law 8508
subst 8507 286 4442 4455 8509
subst 8255 8485 8419 8505 8510
subst 8255 8419 8310 8484 8511
subst 8255 8310 8256 8418 8512
subst 8255 8256 1 8308 8513
mp 8252 8253 8514
intro 8515
mp 329 8250 8516
mp 303 8517 3158
mp 4486 3158 8518
intro 8519
mp 304 3158 8520
intro 8521
subst 310 1 2562 3158 4554
subst 8001 2562 1 8523 3158
mp 304 3158 8524
intro 8525
mp 8244 8522 8526
intro 8527
dne 8528
mp 304 3158 8529
intro 8530
= 7 8278
imp 8532 89
all 8533
imp 8534 89
imp 8535 8001
imp 291 8536
spec 8537 1 3158
mp 291 8538 3158
mp 2558 8539 3158
mp 304 3158 8540
intro 8541
mp 8242 8531 8542
intro 8543
dne 8544
intro 8545
intro 8546
gen 8547
intro 8548
intro 8549
intro 8550
gen 8551
gen 8552
mp 2587 8241 8553
intro 8554
spec 107 286 3158
mp 1213 3158 8556
mp 329 3158 3158
spec 196 1 3158
imp 291 201
imp 3091 8560
spec 6065 286 6066
spec 8561 1 8562
mp 2541 8563 3158
mp 291 8564 3158
mp 195 8559 8565
intro 8566
dne 8567
intro 8568
intro 8569
gen 8570
mp 2544 8558 8571
intro 8572
mp 2547 8557 8573
intro 8574
intro 8575
gen 8576
mp 2552 8555 8577
intro 8578
= 8 286
imp 8580 89
all 8581
imp 8582 89
spec 228 286 6667
spec 322 286 6669
mp 335 8585 3158
mp 8583 8584 8586
mp 291 8587 3158
subst 310 1 286 8588 4554
subst 304 286 1 8589 3158
intro 8590
intro 8591
gen 8592
intro 8593
gen 8594
mp 341 8579 8595
intro 8596
imp 1744 303
imp 764 8598
all 8599
all 8600
imp 1744 8601
all 8602
imp 1411 8603
all 8604
imp 1599 303
imp 1583 8606
all 8607
all 8608
imp 2500 8609
= 25 17
imp 8611 89
all 8612
imp 8613 89
spec 8604 5 3158
spec 107 5 3158
mp 8614 8615 8616
spec 8610 1 8617
mp 2473 8618 3158
intro 8619
* 1367 1590
s 8621
= 7 8622
imp 8623 89
all 8624
imp 8625 89
* 1 8622
+ 8627 5
= 1735 8628
imp 8629 89
all 8630
imp 8631 89
imp 8632 89
imp 8626 8633
imp 8634 89
= 184 674
imp 8636 89
all 8637
imp 8638 89
imp 8639 8598
all 8640
all 8641
imp 8635 8642
all 8643
imp 432 8644
imp 8604 8645
all 8646
= 2 17
imp 8648 89
all 8649
imp 8650 89
= 7 2286
imp 8652 89
all 8653
imp 8654 89
+ 2291 5
= 1590 8656
imp 8657 89
all 8658
imp 8659 89
imp 8660 89
imp 8655 8661
imp 8662 89
imp 1348 8606
all 8664
all 8665
imp 8663 8666
all 8667
imp 8651 8668
ind 8604
= 696 0
imp 8671 89
all 8672
imp 8673 89
imp 112 5998
imp 8674 8675
spec 6007 0 6008
spec 8676 5 8677
mp 1348 8678 3158
spec 112 5 3158
mp 8651 8679 8680
mp 6089 6090 8681
intro 8682
dne 8683
intro 8684
intro 8685
gen 8686
gen 8687
intro 8688
gen 8689
intro 8690
mp 8669 8670 8691
* 676 2340
s 8693
= 7 8694
imp 8695 89
all 8696
imp 8697 89
* 1 8694
+ 8699 5
= 2381 8700
imp 8701 89
all 8702
imp 8703 89
imp 8704 89
imp 8698 8705
imp 8706 89
imp 8707 89
all 8708
* 183 2381
s 8710
= 7 8711
imp 8712 89
all 8713
imp 8714 89
* 1 8711
+ 8716 5
= 2388 8717
imp 8718 89
all 8719
imp 8720 89
imp 8721 89
imp 8715 8722
imp 8723 89
imp 8724 89
all 8725
imp 8726 89
= 7494 1356
imp 8728 89
all 8729
imp 8730 89
imp 8731 89
imp 1354 8732
imp 8733 89
imp 8734 89
all 8735
imp 8736 89
all 8737
spec 1444 1768 3158
spec 8738 1735 8739
spec 8727 127 8740
* 1834 1768
s 8742
= 7 8743
imp 8744 89
all 8745
imp 8746 89
* 1 8743
+ 8748 5
= 2340 8749
imp 8750 89
all 8751
imp 8752 89
imp 8753 89
imp 8747 8754
imp 8755 89
imp 8756 89
all 8757
spec 7103 142 7116
= 127 547
imp 8760 89
* 7487 2381
s 8762
= 5227 8763
imp 8764 89
all 8765
imp 8766 89
* 1 8763
+ 8768 547
= 2388 8769
imp 8770 89
all 8771
imp 8772 89
imp 8773 89
imp 8767 8774
imp 8775 89
= 2503 8763
imp 8777 89
all 8778
imp 8779 89
+ 8768 2501
= 2388 8781
imp 8782 89
all 8783
imp 8784 89
imp 8785 89
imp 8780 8786
imp 8787 89
s 7196
* 8789 2388
s 8790
= 7459 8791
imp 8792 89
all 8793
imp 8794 89
* 1 8791
+ 8796 851
= 7494 8797
imp 8798 89
all 8799
imp 8800 89
imp 8801 89
imp 8795 8802
imp 8803 89
= 7 8791
imp 8805 89
all 8806
imp 8807 89
+ 8796 5
= 7494 8809
imp 8810 89
all 8811
imp 8812 89
imp 8813 89
imp 8808 8814
imp 8815 89
imp 8816 7484
imp 8804 8817
s 7262
* 8819 7494
s 8820
= 184 8821
imp 8822 89
all 8823
imp 8824 89
* 1 8821
+ 8826 17
= 7525 8827
imp 8828 89
all 8829
imp 8830 89
imp 8831 89
imp 8825 8832
imp 8833 89
= 7 8821
imp 8835 89
all 8836
imp 8837 89
+ 8826 5
= 7525 8839
imp 8840 89
all 8841
imp 8842 89
imp 8843 89
imp 8838 8844
imp 8845 89
imp 8846 119
imp 8834 8847
all 8848
* 410 7525
s 8850
= 184 8851
imp 8852 89
all 8853
imp 8854 89
* 1 8851
+ 8856 17
= 7551 8857
imp 8858 89
all 8859
imp 8860 89
imp 8861 89
imp 8855 8862
imp 8863 89
= 7 8851
imp 8865 89
all 8866
imp 8867 89
+ 8856 5
= 7551 8869
imp 8870 89
all 8871
imp 8872 89
imp 8873 89
imp 8868 8874
imp 8875 89
imp 8876 119
imp 8864 8877
all 8878
all 8879
v n16
= 8881 1542
imp 8882 89
all 8883
imp 8884 89
imp 8885 89
imp 1540 8886
imp 8887 89
= 8881 1663
imp 8889 89
all 8890
imp 8891 89
imp 8892 89
imp 1662 8893
imp 8894 89
imp 8895 119
imp 8888 8896
all 8897
all 8898
all 8899
spec 1676 2381 3158
spec 8900 2340 8901
spec 8880 676 8902
spec 8849 64 8903
spec 8818 142 8904
* 1834 2381
s 8906
= 184 8907
imp 8908 89
all 8909
imp 8910 89
* 1 8907
+ 8912 17
= 2388 8913
imp 8914 89
all 8915
imp 8916 89
imp 8917 89
imp 8911 8918
imp 8919 89
= 5249 1735
imp 8921 89
all 8922
imp 8923 89
= 7197 1768
imp 8925 89
all 8926
imp 8927 89
* 7196 2388
s 8929
= 696 8930
imp 8931 89
all 8932
imp 8933 89
* 1 8930
+ 8935 127
= 7494 8936
imp 8937 89
all 8938
imp 8939 89
imp 8940 89
imp 8934 8941
imp 8942 89
* 7196 2340
s 8944
= 7 8945
imp 8946 89
all 8947
imp 8948 89
* 1 8945
+ 8950 5
= 2381 8951
imp 8952 89
all 8953
imp 8954 89
imp 8955 89
imp 8949 8956
imp 8957 89
= 7608 8791
imp 8959 89
all 8960
imp 8961 89
+ 8796 6776
= 7494 8963
imp 8964 89
all 8965
imp 8966 89
imp 8967 89
imp 8962 8968
imp 8969 89
imp 8958 8970
imp 8943 8971
imp 8928 8972
= 7263 2340
imp 8974 89
all 8975
imp 8976 89
* 7262 7494
s 8978
= 184 8979
imp 8980 89
all 8981
imp 8982 89
* 1 8979
+ 8984 17
= 7525 8985
imp 8986 89
all 8987
imp 8988 89
imp 8989 89
imp 8983 8990
imp 8991 89
* 7262 2381
s 8993
= 7 8994
imp 8995 89
all 8996
imp 8997 89
* 1 8994
+ 8999 5
= 2388 9000
imp 9001 89
all 9002
imp 9003 89
imp 9004 89
imp 8998 9005
imp 9006 89
= 2503 8821
imp 9008 89
all 9009
imp 9010 89
+ 8826 2501
= 7525 9012
imp 9013 89
all 9014
imp 9015 89
imp 9016 89
imp 9011 9017
imp 9018 89
imp 9007 9019
imp 8992 9020
imp 8977 9021
all 9022
= 696 2381
imp 9024 89
all 9025
imp 9026 89
* 410 2388
s 9028
= 7 9029
imp 9030 89
all 9031
imp 9032 89
* 1 9029
+ 9034 5
= 7494 9035
imp 9036 89
all 9037
imp 9038 89
imp 9039 89
imp 9033 9040
imp 9041 89
* 1106 7525
s 9043
= 2503 9044
imp 9045 89
all 9046
imp 9047 89
* 1 9044
+ 9049 2501
= 7551 9050
imp 9051 89
all 9052
imp 9053 89
imp 9054 89
imp 9048 9055
imp 9056 89
imp 9042 9057
imp 8864 9058
imp 9027 9059
all 9060
all 9061
spec 9062 547 3158
spec 9023 5 9063
spec 8973 1 9064
mp 8924 9065 3158
mp 8920 9066 3158
mp 8756 9067 3158
mp 8788 8905 9068
mp 8776 9069 3158
* 674 1768
s 9071
= 696 9072
imp 9073 89
all 9074
imp 9075 89
* 1 9072
+ 9077 127
= 2340 9078
imp 9079 89
all 9080
imp 9081 89
imp 9082 89
imp 9076 9083
imp 9084 89
= 675 827
imp 9086 89
all 9087
imp 9088 89
= 5227 1590
imp 9090 89
all 9091
imp 9092 89
imp 8707 303
imp 9093 9094
imp 8724 498
imp 2124 9096
all 9097
= 7 8930
imp 9099 89
all 9100
imp 9101 89
+ 8935 5
= 7494 9103
imp 9104 89
all 9105
imp 9106 89
imp 9107 89
imp 9102 9108
imp 9109 89
* 183 2388
s 9111
= 7 9112
imp 9113 89
all 9114
imp 9115 89
* 1 9112
+ 9117 5
= 7494 9118
imp 9119 89
all 9120
imp 9121 89
imp 9122 89
imp 9116 9123
imp 9124 89
imp 9125 303
imp 7815 9126
all 9127
all 9128
imp 9110 9129
= 6238 1735
imp 9131 89
all 9132
imp 9133 89
= 6238 1834
imp 9135 89
all 9136
imp 9137 89
+ 1590 1
= 9139 7196
imp 9140 89
all 9141
imp 9142 89
= 7197 5
imp 9144 89
all 9145
imp 9146 89
= 9139 5
imp 9148 89
all 9149
imp 9150 89
imp 9147 9151
imp 9143 9152
+ 1735 1
= 9154 17
imp 9155 89
all 9156
imp 9157 89
= 9154 5
imp 9159 89
all 9160
imp 9161 89
imp 123 9162
imp 9158 9163
all 9164
spec 140 547 3158
spec 9165 676 9166
spec 9153 1590 9167
spec 117 547 3158
mp 9138 9168 9169
mp 8924 9170 3158
mp 9134 3158 9171
spec 9130 5 9172
mp 8920 9173 3158
spec 9098 127 9174
spec 9095 17 9175
= 143 827
imp 9177 89
all 9178
imp 9179 89
imp 5244 7306
imp 6219 9181
spec 225 127 3158
spec 9182 547 9183
= 675 1834
imp 9185 89
all 9186
imp 9187 89
= 5227 6
imp 9189 89
all 9190
imp 9191 89
imp 9192 6219
spec 323 127 3158
spec 9193 547 9194
mp 9188 9195 3158
mp 9180 9184 9196
mp 8761 9197 3158
mp 9089 9176 9198
mp 9085 9199 3158
mp 276 7977 9200
subst 5091 59 64 7940 9201
subst 5091 64 142 9070 9202
mp 822 3158 9203
intro 9204
= 696 8743
imp 9206 89
all 9207
imp 9208 89
+ 8748 127
= 2340 9210
imp 9211 89
all 9212
imp 9213 89
imp 9214 89
imp 9209 9215
imp 9216 89
= 675 8945
imp 9218 89
all 9219
imp 9220 89
+ 8950 142
= 2381 9222
imp 9223 89
all 9224
imp 9225 89
imp 9226 89
imp 9221 9227
imp 9228 89
imp 8958 6336
imp 9229 9230
= 184 8994
imp 9232 89
all 9233
imp 9234 89
+ 8999 17
= 2388 9236
imp 9237 89
all 9238
imp 9239 89
imp 9240 89
imp 9235 9241
imp 9242 89
imp 9007 119
imp 9243 9244
all 9245
= 184 9029
imp 9247 89
all 9248
imp 9249 89
+ 9034 17
= 7494 9251
imp 9252 89
all 9253
imp 9254 89
imp 9255 89
imp 9250 9256
imp 9257 89
imp 9042 119
imp 9258 9259
all 9260
all 9261
= 7525 1542
imp 9263 89
all 9264
imp 9265 89
imp 9266 89
imp 1540 9267
imp 9268 89
= 7525 1663
imp 9270 89
all 9271
imp 9272 89
imp 9273 89
imp 1662 9274
imp 9275 89
imp 9276 119
imp 9269 9277
all 9278
all 9279
all 9280
spec 1676 1768 3158
spec 9281 1735 9282
spec 9262 547 9283
spec 9246 17 9284
spec 9231 1 9285
= 675 7265
imp 9287 89
all 9288
imp 9289 89
+ 7270 142
= 2381 9291
imp 9292 89
all 9293
imp 9294 89
imp 9295 89
imp 9290 9296
imp 9297 89
subst 9298 127 547 3158 3158
mp 9217 9286 9299
mp 8756 9300 3158
subst 448 17 1 9301 6758
= 64 64
= 59 2501
imp 9304 89
spec 9305 5 3158
mp 9303 9306 7722
intro 9307
subst 267 64 142 9070 9308
subst 831 1 17 9302 9309
mp 822 3158 9310
intro 9311
mp 8761 9205 9312
intro 9313
dne 9314
mp 822 3158 9315
intro 9316
gen 9317
mp 8758 8759 9318
intro 9319
dne 9320
mp 4496 3158 9321
intro 9322
gen 9323
mp 8709 8741 9324
intro 9325
dne 9326
intro 9327
intro 9328
gen 9329
gen 9330
intro 9331
gen 9332
intro 9333
intro 9334
gen 9335
mp 8647 8692 9336
mp 8605 8620 9337
intro 9338
intro 9339
intro 9340
gen 9341
gen 9342
gen 9343
gen 9344
gen 9345
gen 9346
mp 2537 8597 9347
intro 9348
imp 2364 119
imp 2349 9350
all 9351
all 9352
imp 1464 9353
all 9354
= 696 6831
imp 9356 89
all 9357
imp 9358 89
+ 6836 127
= 1735 9360
imp 9361 89
all 9362
imp 9363 89
imp 9364 89
imp 9359 9365
imp 9366 89
* 674 547
s 9368
= 7 9369
imp 9370 89
all 9371
imp 9372 89
* 1 9369
+ 9374 5
= 827 9375
imp 9376 89
all 9377
imp 9378 89
imp 9379 89
imp 9373 9380
imp 9381 89
imp 9382 717
imp 9367 9383
* 676 1735
s 9385
= 184 9386
imp 9387 89
all 9388
imp 9389 89
* 1 9386
+ 9391 17
= 1768 9392
imp 9393 89
all 9394
imp 9395 89
imp 9396 89
imp 9390 9397
imp 9398 89
* 676 827
s 9400
= 7 9401
imp 9402 89
all 9403
imp 9404 89
* 1 9401
+ 9406 5
= 1590 9407
imp 9408 89
all 9409
imp 9410 89
imp 9411 89
imp 9405 9412
imp 9413 89
imp 9414 119
imp 9399 9415
all 9416
spec 9354 17 3158
mp 6211 9418 6257
spec 9417 5 9419
spec 9384 1 9420
mp 2329 9421 3158
mp 1670 9422 3158
intro 9423
= 184 2645
imp 9425 89
all 9426
imp 9427 89
+ 2650 17
= 2340 9429
imp 9430 89
all 9431
imp 9432 89
imp 9433 89
imp 9428 9434
imp 9435 89
* 1106 1590
s 9437
= 7 9438
imp 9439 89
all 9440
imp 9441 89
* 1 9438
+ 9443 5
= 1735 9444
imp 9445 89
all 9446
imp 9447 89
imp 9448 89
imp 9442 9449
imp 9450 89
imp 9451 119
imp 9436 9452
all 9453
all 9454
imp 345 9455
imp 9354 9456
all 9457
imp 8663 119
imp 6961 9459
all 9460
all 9461
imp 4760 9462
ind 9354
= 184 6901
imp 9465 89
all 9466
imp 9467 89
+ 6906 17
= 1735 9469
imp 9470 89
all 9471
imp 9472 89
imp 9473 89
imp 9468 9474
imp 9475 89
imp 6914 119
imp 9476 9477
all 6975
imp 7083 119
imp 2349 9480
all 9481
all 9482
= 2381 1542
imp 9484 89
all 9485
imp 9486 89
imp 9487 89
imp 1540 9488
imp 9489 89
= 2381 1663
imp 9491 89
all 9492
imp 9493 89
imp 9494 89
imp 1662 9495
imp 9496 89
imp 9497 119
imp 9490 9498
all 9499
all 9500
all 9501
spec 1676 827 3158
spec 9502 547 9503
spec 9483 0 9504
spec 9479 1 9505
spec 9478 51 9506
mp 8663 9507 3158
mp 2299 9508 3158
subst 310 1 51 9509 4554
= 287 6948
imp 9511 89
all 9512
imp 9513 89
+ 6953 51
= 1768 9515
imp 9516 89
all 9517
imp 9518 89
imp 9519 89
imp 9514 9520
imp 9521 89
= 696 6977
imp 9523 89
all 9524
imp 9525 89
+ 6982 127
= 2340 9527
imp 9528 89
all 9529
imp 9530 89
imp 9531 89
imp 9526 9532
imp 9533 89
imp 7002 717
imp 9534 9535
* 51 2340
s 9537
= 184 9538
imp 9539 89
all 9540
imp 9541 89
* 1 9538
+ 9543 17
= 2381 9544
imp 9545 89
all 9546
imp 9547 89
imp 9548 89
imp 9542 9549
imp 9550 89
= 7 9538
imp 9552 89
all 9553
imp 9554 89
+ 9543 5
= 2381 9556
imp 9557 89
all 9558
imp 9559 89
imp 9560 89
imp 9555 9561
imp 9562 89
imp 9563 119
imp 9551 9564
all 9565
= 184 7679
imp 9567 89
all 9568
imp 9569 89
+ 7684 17
= 2388 9571
imp 9572 89
all 9573
imp 9574 89
imp 9575 89
imp 9570 9576
imp 9577 89
imp 7692 119
imp 9578 9579
all 9580
all 9581
= 7494 1542
imp 9583 89
all 9584
imp 9585 89
imp 9586 89
imp 1540 9587
imp 9588 89
= 7494 1663
imp 9590 89
all 9591
imp 9592 89
imp 9593 89
imp 1662 9594
imp 9595 89
imp 9596 119
imp 9589 9597
all 9598
all 9599
all 9600
spec 1676 1735 3158
spec 9601 1590 9602
spec 9582 0 9603
spec 9566 5 9604
spec 9536 51 9605
mp 6961 9606 3158
mp 9522 9607 3158
subst 717 51 1 9510 9608
intro 9609
intro 9610
gen 9611
gen 9612
intro 9613
mp 9463 9464 9614
= 7 7229
imp 9616 89
all 9617
imp 9618 89
+ 7234 5
= 2381 9620
imp 9621 89
all 9622
imp 9623 89
imp 9624 89
imp 9619 9625
imp 9626 89
imp 9627 89
all 9628
spec 8727 17 8740
imp 7606 89
all 9631
spec 7103 127 7116
* 8789 7494
s 9634
= 2379 9635
imp 9636 89
all 9637
imp 9638 89
* 1 9635
+ 9640 846
= 7525 9641
imp 9642 89
all 9643
imp 9644 89
imp 9645 89
imp 9639 9646
imp 9647 89
* 8789 2381
s 9649
= 7 9650
imp 9651 89
all 9652
imp 9653 89
* 1 9650
+ 9655 5
= 2388 9656
imp 9657 89
all 9658
imp 9659 89
imp 9660 89
imp 9654 9661
imp 9662 89
imp 9663 89
imp 9648 9664
imp 9665 89
imp 9666 89
imp 267 9667
imp 9668 89
imp 9669 89
imp 2377 9670
imp 9671 89
imp 9672 89
all 9673
imp 9674 89
imp 9675 89
all 9676
= 184 7244
imp 9678 89
all 9679
imp 9680 89
+ 7249 17
= 2388 9682
imp 9683 89
all 9684
imp 9685 89
imp 9686 89
imp 9681 9687
imp 9688 89
= 696 7629
imp 9690 89
all 9691
imp 9692 89
+ 7634 127
= 7494 9694
imp 9695 89
all 9696
imp 9697 89
imp 9698 89
imp 9693 9699
imp 9700 89
s 841
+ 9702 1
* 8819 7525
s 9704
= 9703 9705
imp 9706 89
all 9707
imp 9708 89
* 1 9705
+ 9710 841
= 7551 9711
imp 9712 89
all 9713
imp 9714 89
imp 9715 89
imp 9709 9716
imp 9717 89
* 8819 2388
s 9719
= 7 9720
imp 9721 89
all 9722
imp 9723 89
* 1 9720
+ 9725 5
= 7494 9726
imp 9727 89
all 9728
imp 9729 89
imp 9730 89
imp 9724 9731
imp 9732 89
imp 9733 89
imp 9718 9734
imp 9735 89
imp 9736 89
imp 267 9737
imp 9738 89
imp 9739 89
imp 2377 9740
imp 9741 89
imp 9742 89
all 9743
imp 9744 89
imp 9745 89
all 9746
imp 9747 89
imp 7657 9748
imp 9701 9749
imp 7627 9750
= 7197 2340
imp 9752 89
all 9753
imp 9754 89
* 7196 7494
s 9756
= 184 9757
imp 9758 89
all 9759
imp 9760 89
* 1 9757
+ 9762 17
= 7525 9763
imp 9764 89
all 9765
imp 9766 89
imp 9767 89
imp 9761 9768
imp 9769 89
* 7196 2381
s 9771
= 7 9772
imp 9773 89
all 9774
imp 9775 89
* 1 9772
+ 9777 5
= 2388 9778
imp 9779 89
all 9780
imp 9781 89
imp 9782 89
imp 9776 9783
imp 9784 89
s 1768
s 9786
* 9787 7551
s 9788
= 2379 9789
imp 9790 89
all 9791
imp 9792 89
* 1 9789
+ 9794 846
= 8881 9795
imp 9796 89
all 9797
imp 9798 89
imp 9799 89
imp 9793 9800
imp 9801 89
* 9787 7494
s 9803
= 7 9804
imp 9805 89
all 9806
imp 9807 89
* 1 9804
+ 9809 5
= 7525 9810
imp 9811 89
all 9812
imp 9813 89
imp 9814 89
imp 9808 9815
imp 9816 89
imp 9817 89
imp 9802 9818
imp 9819 89
imp 9820 89
imp 267 9821
imp 9822 89
imp 9823 89
imp 2377 9824
imp 9825 89
imp 9826 89
all 9827
imp 9828 89
imp 9829 89
all 9830
imp 9831 89
imp 9785 9832
imp 9770 9833
imp 9755 9834
all 9835
* 2380 8881
s 9837
= 2379 9838
imp 9839 89
all 9840
imp 9841 89
v n17
* 1 9838
+ 9844 846
= 9843 9845
imp 9846 89
all 9847
imp 9848 89
imp 9849 89
imp 9842 9850
imp 9851 89
* 2380 7525
s 9853
= 7 9854
imp 9855 89
all 9856
imp 9857 89
* 1 9854
+ 9859 5
= 7551 9860
imp 9861 89
all 9862
imp 9863 89
imp 9864 89
imp 9858 9865
imp 9866 89
imp 9867 89
imp 9852 9868
imp 9869 89
imp 9870 89
imp 267 9871
imp 9872 89
imp 9873 89
imp 2377 9874
imp 9875 89
imp 9876 89
all 9877
imp 9878 89
imp 9879 89
all 9880
imp 9881 89
imp 9042 9882
imp 8864 9883
imp 9027 9884
all 9885
all 9886
spec 9887 142 3158
spec 9836 5 9888
spec 9751 1 9889
mp 7579 9890 3158
mp 9689 9891 3158
mp 7606 9892 3158
= 142 127
= 547 142
= 846 1
= 851 1
= 5227 9650
imp 9898 89
all 9899
imp 9900 89
+ 9655 547
= 2388 9902
imp 9903 89
all 9904
imp 9905 89
imp 9906 89
imp 9901 9907
imp 9908 89
= 184 9720
imp 9910 89
all 9911
imp 9912 89
+ 9725 17
= 7494 9914
imp 9915 89
all 9916
imp 9917 89
imp 9918 89
imp 9913 9919
imp 9920 89
imp 9733 119
imp 9921 9922
= 184 9804
imp 9924 89
all 9925
imp 9926 89
+ 9809 17
= 7525 9928
imp 9929 89
all 9930
imp 9931 89
imp 9932 89
imp 9927 9933
imp 9934 89
imp 9817 119
imp 9935 9936
all 9937
spec 8880 1834 8902
spec 9938 1 9939
spec 9923 142 9940
mp 9663 9941 3158
mp 9909 9942 3158
= 711 17
imp 9944 89
imp 710 9945
imp 9946 89
imp 9947 89
all 9948
imp 9949 89
imp 760 9950
imp 9951 89
imp 4861 9952
imp 9953 89
imp 9954 277
imp 7947 9955
all 9956
spec 1287 5 3158
spec 9957 1 9958
spec 1285 17 9959
mp 267 9960 3158
mp 2377 9961 3158
subst 9897 1 142 9943 9962
= 70 851
= 696 9772
imp 9965 89
all 9966
imp 9967 89
+ 9777 127
= 2388 9969
imp 9970 89
all 9971
imp 9972 89
imp 9973 89
imp 9968 9974
imp 9975 89
= 675 9757
imp 9977 89
all 9978
imp 9979 89
+ 9762 142
= 7525 9981
imp 9982 89
all 9983
imp 9984 89
imp 9985 89
imp 9980 9986
imp 9987 89
* 7262 7525
s 9989
= 5227 9990
imp 9991 89
all 9992
imp 9993 89
* 1 9990
+ 9995 547
= 7551 9996
imp 9997 89
all 9998
imp 9999 89
imp 10000 89
imp 9994 10001
imp 10002 89
* 7262 2388
s 10004
= 7 10005
imp 10006 89
all 10007
imp 10008 89
* 1 10005
+ 10010 5
= 7494 10011
imp 10012 89
all 10013
imp 10014 89
imp 10015 89
imp 10009 10016
imp 10017 89
imp 10018 5243
imp 10003 10019
* 9786 7551
s 10021
= 184 10022
imp 10023 89
all 10024
imp 10025 89
* 1 10022
+ 10027 17
= 8881 10028
imp 10029 89
all 10030
imp 10031 89
imp 10032 89
imp 10026 10033
imp 10034 89
* 9786 7494
s 10036
= 7 10037
imp 10038 89
all 10039
imp 10040 89
* 1 10037
+ 10042 5
= 7525 10043
imp 10044 89
all 10045
imp 10046 89
imp 10047 89
imp 10041 10048
imp 10049 89
imp 10050 119
imp 10035 10051
all 10052
= 9139 2340
imp 10054 89
all 10055
imp 10056 89
= 9154 7262
imp 10058 89
all 10059
imp 10060 89
= 7263 5
imp 10062 89
all 10063
imp 10064 89
imp 10065 9162
imp 10061 10066
+ 1768 1
= 10068 17
imp 10069 89
all 10070
imp 10071 89
= 10068 5
imp 10073 89
all 10074
imp 10075 89
imp 123 10076
imp 10072 10077
all 10078
spec 140 827 3158
spec 10079 1834 10080
spec 10067 1768 10081
spec 117 827 3158
mp 9143 10082 10083
mp 9755 10084 3158
mp 10057 3158 10085
spec 10053 127 10086
spec 10020 17 10087
mp 9988 10088 3158
mp 9976 10089 3158
refl 127
law 10091
subst 4216 127 17 10090 10092
refl 2501
law 10094
subst 9964 17 127 10093 10095
subst 9896 2501 142 9963 10096
= 5249 9635
imp 10098 89
all 10099
imp 10100 89
+ 9640 827
= 7525 10102
imp 10103 89
all 10104
imp 10105 89
imp 10106 89
imp 10101 10107
imp 10108 89
= 7197 9705
imp 10110 89
all 10111
imp 10112 89
+ 9710 1590
= 7551 10114
imp 10115 89
all 10116
imp 10117 89
imp 10118 89
imp 10113 10119
imp 10120 89
= 7 9705
imp 10122 89
all 10123
imp 10124 89
+ 9710 5
= 7551 10126
imp 10127 89
all 10128
imp 10129 89
imp 10130 89
imp 10125 10131
imp 10132 89
imp 10133 7799
imp 10121 10134
= 184 9789
imp 10136 89
all 10137
imp 10138 89
+ 9794 17
= 8881 10140
imp 10141 89
all 10142
imp 10143 89
imp 10144 89
imp 10139 10145
imp 10146 89
= 7 9789
imp 10148 89
all 10149
imp 10150 89
+ 9794 5
= 8881 10152
imp 10153 89
all 10154
imp 10155 89
imp 10156 89
imp 10151 10157
imp 10158 89
imp 10159 119
imp 10147 10160
all 10161
* 410 8881
s 10163
= 184 10164
imp 10165 89
all 10166
imp 10167 89
* 1 10164
+ 10169 17
= 9843 10170
imp 10171 89
all 10172
imp 10173 89
imp 10174 89
imp 10168 10175
imp 10176 89
= 7 10164
imp 10178 89
all 10179
imp 10180 89
+ 10169 5
= 9843 10182
imp 10183 89
all 10184
imp 10185 89
imp 10186 89
imp 10181 10187
imp 10188 89
imp 10189 119
imp 10177 10190
all 10191
all 10192
v n18
= 10194 1542
imp 10195 89
all 10196
imp 10197 89
imp 10198 89
imp 1540 10199
imp 10200 89
= 10194 1663
imp 10202 89
all 10203
imp 10204 89
imp 10205 89
imp 1662 10206
imp 10207 89
imp 10208 119
imp 10201 10209
all 10210
all 10211
all 10212
spec 1676 7494 3158
spec 10213 2388 10214
spec 10193 1834 10215
spec 10162 547 10216
spec 10135 6776 10217
mp 10109 10218 3158
mp 9648 10219 3158
subst 7799 6776 142 10097 10220
intro 10221
mp 9663 3158 3158
intro 10223
intro 10224
mp 9665 3158 10225
intro 10226
dne 10227
mp 9663 10222 10228
intro 10229
mp 9648 3158 3158
intro 10231
intro 10232
mp 9665 3158 10233
intro 10234
dne 10235
mp 9648 10230 10236
intro 10237
mp 9666 3158 3158
intro 10239
intro 10240
mp 9668 3158 10241
intro 10242
dne 10243
mp 9666 10238 10244
intro 10245
mp 267 3158 3158
intro 10247
intro 10248
mp 9668 3158 10249
intro 10250
dne 10251
mp 267 10246 10252
intro 10253
mp 9669 3158 3158
intro 10255
intro 10256
mp 9671 3158 10257
intro 10258
dne 10259
mp 9669 10254 10260
intro 10261
mp 2377 3158 3158
intro 10263
intro 10264
mp 9671 3158 10265
intro 10266
dne 10267
mp 2377 10262 10268
intro 10269
mp 9672 10270 3158
mp 9895 3158 10271
intro 10272
gen 10273
mp 9674 3158 10274
intro 10275
dne 10276
mp 9894 3158 10277
intro 10278
gen 10279
mp 9677 9893 10280
intro 10281
dne 10282
mp 5213 3158 10283
intro 10284
gen 10285
mp 9632 9633 10286
intro 10287
dne 10288
mp 37 3158 10289
intro 10290
gen 10291
mp 9629 9630 10292
intro 10293
dne 10294
intro 10295
intro 10296
gen 10297
gen 10298
intro 10299
intro 10300
gen 10301
mp 9458 9615 10302
mp 9355 9424 10303
intro 10304
intro 10305
intro 10306
intro 10307
intro 10308
gen 10309
gen 10310
gen 10311
gen 10312
gen 10313
gen 10314
gen 10315
mp 2445 9349 10316
intro 10317
mp 321 3158 3158
mp 356 3158 3158
mp 387 3158 3158
mp 1010 3158 3158
mp 1029 3158 3158
mp 1253 3158 3158
mp 1288 3158 3158
mp 1224 3158 3158
mp 979 10326 3158
intro 10327
mp 2245 10325 10328
intro 10329
mp 2248 10324 10330
intro 10331
mp 2251 10323 10332
intro 10333
mp 2254 10322 10334
intro 10335
mp 2257 10321 10336
intro 10337
mp 2260 10320 10338
intro 10339
mp 2263 6722 10340
intro 10341
mp 2266 10319 10342
intro 10343
mp 2269 3158 10344
mp 1295 3158 3158
mp 1329 3158 3158
mp 2229 3158 3158
mp 2242 3158 3158
mp 1881 10349 3158
intro 10350
mp 2272 10348 10351
intro 10352
mp 2275 10347 10353
intro 10354
mp 2278 10346 10355
intro 10356
mp 2281 10345 10357
intro 10358
mp 2284 10318 10359
intro 10360
spec 1244 1 3158
mp 1230 3158 3158
intro 10363
intro 10364
mp 1243 10362 10365
intro 10366
dne 10367
= 51 1
imp 10369 89
imp 291 10370
spec 204 51 3158
spec 10371 1 10372
mp 291 10373 3158
subst 310 1 51 3158 4554
mp 10369 10374 10375
intro 10376
mp 309 10368 10377
imp 1411 89
imp 997 10379
imp 10380 89
imp 10381 89
imp 316 10382
imp 10383 89
imp 10384 89
all 10385
imp 10386 89
spec 10385 1 3158
mp 316 3158 3158
* 1167 1
= 10390 142
imp 10391 89
all 10392
imp 10393 89
* 127 127
* 10395 1
= 10396 142
imp 10397 89
all 10398
imp 10399 89
= 10390 10395
imp 10401 89
all 10402
imp 10403 89
* 142 142
= 10396 10405
imp 10406 89
all 10407
imp 10408 89
* 10405 1
= 10410 5
imp 10411 89
all 10412
imp 10413 89
= 10396 5
imp 10415 89
all 10416
imp 10417 89
imp 10414 10418
imp 10409 10419
= 10410 17
imp 10421 89
all 10422
imp 10423 89
imp 267 10414
imp 10424 10425
all 10426
spec 284 992 3158
spec 10427 1167 10428
spec 10420 127 10429
* 1 1
* 992 10431
= 10432 1167
spec 10402 10431 3158
* 1167 992
= 10435 10431
subst 7936 59 17 3158 7942
subst 448 17 59 10437 6758
= 10435 1
* 1 992
* 1 10440
* 59 59
* 69 69
= 1 10443
= 10443 1
* 64 64
* 2501 2501
= 10447 1
* 5 64
* 1 10449
* 17 2501
* 5 10451
= 10452 59
= 10451 1
* 64 5
* 2501 1
* 5 70
= 10456 10457
spec 86 1 3158
spec 85 5 10459
spec 10458 5 10460
* 59 5
* 69 17
= 10463 7937
refl 10462
law 10465
subst 10464 59 64 7940 10466
= 1 10463
* 163 1
* 127 59
= 10469 10470
all 10471
spec 86 5 3158
spec 10472 1 10473
spec 84 5 10474
subst 10468 10462 10449 10475 10466
subst 10454 10462 10455 10467 10476
subst 10454 10455 10440 10461 10477
refl 10450
law 10479
subst 10453 10449 10440 10478 10480
spec 10458 64 10460
subst 10448 10450 10441 10481 10482
* 64 59
* 2501 69
= 10485 10456
refl 10484
law 10487
subst 10486 59 64 7940 10488
* 1 69
= 10443 10490
refl 10442
law 10492
subst 10491 59 64 7940 10493
subst 10445 10484 10446 10489 10494
subst 10445 10446 10441 10483 10495
subst 10444 10442 10441 10496 10493
* 1 64
* 5 10498
* 5 2501
* 17 10500
= 10501 1
* 59 64
* 69 2501
* 1 2501
= 10504 10505
refl 10503
law 10507
subst 10506 59 64 7940 10508
= 1 10504
spec 84 64 10474
subst 10510 10503 10499 10511 10508
subst 10502 10503 10446 10509 10512
subst 10502 10446 10450 10482 10513
subst 10502 10450 10441 10481 10514
* 5 10431
* 5 10516
* 17 992
* 17 10518
= 10519 70
= 10518 1
* 1 59
* 5 69
= 10523 59
refl 10522
law 10525
subst 10524 59 64 7940 10526
* 64 1
spec 10458 1 10460
* 59 1
* 69 5
= 10531 64
refl 10530
law 10533
subst 10532 59 64 7940 10534
= 1 10531
spec 84 1 10474
subst 10536 10530 10516 10537 10534
subst 10521 10530 10528 10535 10538
subst 10521 10528 10522 10529 10539
subst 10521 10522 10498 10527 10540
refl 10517
law 10542
subst 10520 10516 10498 10541 10543
* 17 70
= 10390 10545
spec 10472 5 10473
spec 10546 10431 10547
subst 10439 10517 10499 10544 10548
subst 10439 10499 10441 10515 10549
subst 10439 10441 10442 10497 10550
subst 10436 59 17 10438 10551
mp 10433 10434 10552
intro 10553
mp 10404 10430 10554
mp 10400 10555 3158
mp 10394 3158 10556
intro 10557
gen 10558
mp 294 3158 10559
intro 10560
dne 10561
mp 1021 3158 10562
spec 270 1 3158
spec 269 5 10564
mp 295 10565 3158
= 0 5
spec 4530 5 4531
spec 8189 5 8190
mp 2752 10569 8192
mp 956 10570 3158
mp 477 10568 10571
subst 472 5 0 3158 5866
mp 10567 10572 10573
intro 10574
mp 1013 10566 10575
mp 219 10563 10576
intro 10577
mp 2232 10389 10578
intro 10579
mp 2235 10388 10580
intro 10581
intro 10582
mp 1225 3158 8033
intro 10584
dne 10585
mp 295 10583 10586
intro 10587
intro 10389
intro 10589
mp 1225 3158 10590
intro 10591
dne 10592
mp 316 10588 10593
intro 10594
mp 1226 10595 3158
mp 10387 3158 10596
intro 10597
gen 10598
mp 1228 10378 10599
intro 10600
dne 10601
intro 10602
intro 10603
gen 10604
gen 10605
mp 2242 10361 10606
intro 10607
imp 2180 1818
all 10609
all 10610
= 5227 2185
imp 10612 89
all 10613
imp 10614 89
+ 2190 547
= 17 10616
imp 10617 89
all 10618
imp 10619 89
imp 10620 89
imp 10615 10621
imp 10622 89
imp 10623 89
imp 10611 10624
imp 10625 89
imp 10626 89
imp 1344 10627
imp 10628 89
imp 10629 89
all 10630
imp 10631 89
imp 10632 89
all 10633
imp 10634 89
imp 10611 2199
imp 10636 89
imp 10637 89
imp 1344 10638
imp 10639 89
imp 10640 89
all 10641
imp 10642 89
imp 10643 89
all 10644
imp 10645 89
imp 2180 1971
all 10647
all 10648
= 675 2185
imp 10650 89
all 10651
imp 10652 89
+ 2190 142
= 17 10654
imp 10655 89
all 10656
imp 10657 89
imp 10658 89
imp 10653 10659
imp 10660 89
imp 10661 89
imp 10649 10662
imp 10663 89
imp 10664 89
imp 1344 10665
imp 10666 89
imp 10667 89
all 10668
imp 10669 89
imp 10670 89
all 10671
imp 10672 89
imp 10649 2199
imp 10674 89
imp 10675 89
imp 1344 10676
imp 10677 89
imp 10678 89
all 10679
imp 10680 89
imp 10681 89
all 10682
imp 10683 89
imp 10684 119
imp 10673 10685
imp 2180 2059
all 10687
all 10688
imp 10689 10662
imp 10690 89
imp 10691 89
imp 1344 10692
imp 10693 89
imp 10694 89
all 10695
imp 10696 89
imp 10697 89
all 10698
imp 10699 89
imp 10689 2199
imp 10701 89
imp 10702 89
imp 1344 10703
imp 10704 89
imp 10705 89
all 10706
imp 10707 89
imp 10708 89
all 10709
imp 10710 89
imp 10711 119
imp 10700 10712
all 10713
* 5 2340
s 10715
+ 10716 1
= 10717 1369
imp 10718 89
all 10719
imp 10720 89
+ 1374 10715
= 142 10722
imp 10723 89
all 10724
imp 10725 89
imp 10726 89
imp 10721 10727
imp 10728 89
imp 1363 10729
imp 1955 10730
all 10731
all 10732
imp 10733 2026
imp 10734 89
imp 10735 89
imp 1344 10736
imp 10737 89
imp 10738 89
all 10739
imp 10740 89
imp 10741 89
all 10742
imp 10743 89
imp 10733 1990
imp 10745 89
imp 10746 89
imp 1344 10747
imp 10748 89
imp 10749 89
all 10750
imp 10751 89
imp 10752 89
all 10753
imp 10754 89
imp 10755 119
imp 10744 10756
all 10757
all 10758
spec 2042 17 3158
spec 10759 51 10760
spec 10714 1 10761
spec 10686 17 10762
imp 1583 1971
all 10764
all 10765
* 410 5
s 10767
= 675 10768
imp 10769 89
all 10770
imp 10771 89
* 1 10768
+ 10773 142
= 17 10774
imp 10775 89
all 10776
imp 10777 89
imp 10778 89
imp 10772 10779
imp 10780 89
imp 10781 89
imp 10766 10782
imp 10783 89
imp 10784 89
imp 1344 10785
imp 10786 89
imp 10787 89
all 10788
imp 10789 89
imp 10790 89
all 10791
imp 10792 89
subst 10793 5 51 3158 3158
mp 10646 10763 10794
spec 2210 17 3158
mp 10635 10795 10796
subst 1293 1 17 10797 3158
mp 2216 3158 10798
mp 1125 10799 3158
intro 10800
intro 10801
imp 1292 89
imp 10803 89
all 10804
spec 1252 1 3158
spec 1251 17 10806
mp 2213 10807 3158
imp 3091 1818
all 10809
all 10810
* 547 547
s 10812
+ 10813 1
* 331 5
s 10815
= 10814 10816
imp 10817 89
all 10818
imp 10819 89
* 1 10816
+ 10821 10812
= 17 10822
imp 10823 89
all 10824
imp 10825 89
imp 10826 89
imp 10820 10827
imp 10828 89
imp 10829 89
imp 10811 10830
imp 10831 89
imp 10832 89
imp 1344 10833
imp 10834 89
imp 10835 89
all 10836
imp 10837 89
imp 10838 89
all 10839
imp 10840 89
imp 3091 1971
all 10842
all 10843
* 827 827
s 10845
+ 10846 1
= 10847 10816
imp 10848 89
all 10849
imp 10850 89
+ 10821 10845
= 17 10852
imp 10853 89
all 10854
imp 10855 89
imp 10856 89
imp 10851 10857
imp 10858 89
imp 10859 89
imp 10844 10860
imp 10861 89
imp 10862 89
imp 1344 10863
imp 10864 89
imp 10865 89
all 10866
imp 10867 89
imp 10868 89
all 10869
imp 10870 89
imp 2001 10414
imp 10871 10872
imp 983 10873
imp 3091 2059
all 10875
all 10876
= 675 10816
imp 10878 89
all 10879
imp 10880 89
+ 10821 142
= 17 10882
imp 10883 89
all 10884
imp 10885 89
imp 10886 89
imp 10881 10887
imp 10888 89
imp 10889 89
imp 10877 10890
imp 10891 89
imp 10892 89
imp 1344 10893
imp 10894 89
imp 10895 89
all 10896
imp 10897 89
imp 10898 89
all 10899
imp 10900 89
= 696 2129
imp 10902 89
all 10903
imp 10904 89
+ 2134 127
= 17 10906
imp 10907 89
all 10908
imp 10909 89
imp 10910 89
imp 10905 10911
imp 10912 89
imp 10913 89
imp 2127 10914
imp 10915 89
imp 10916 89
imp 1344 10917
imp 10918 89
imp 10919 89
all 10920
imp 10921 89
imp 10922 89
all 10923
imp 10924 89
imp 10925 267
imp 10901 10926
imp 7905 10927
all 10928
imp 3091 10730
all 10930
all 10931
imp 10932 10890
imp 10933 89
imp 10934 89
imp 1344 10935
imp 10936 89
imp 10937 89
all 10938
imp 10939 89
imp 10940 89
all 10941
imp 10942 89
imp 10755 267
imp 10943 10944
imp 983 10945
all 10946
all 10947
* 5 2381
s 10949
+ 10950 1
= 10951 1369
imp 10952 89
all 10953
imp 10954 89
+ 1374 10949
= 142 10956
imp 10957 89
all 10958
imp 10959 89
imp 10960 89
imp 10955 10961
imp 10962 89
imp 1363 10963
imp 2124 10964
all 10965
all 10966
imp 10967 2143
imp 10968 89
imp 10969 89
imp 1344 10970
imp 10971 89
imp 10972 89
all 10973
imp 10974 89
imp 10975 89
all 10976
imp 10977 89
imp 1955 10964
all 10979
all 10980
imp 10981 1990
imp 10982 89
imp 10983 89
imp 1344 10984
imp 10985 89
imp 10986 89
all 10987
imp 10988 89
imp 10989 89
all 10990
imp 10991 89
imp 10992 267
imp 10978 10993
imp 147 10994
all 10995
all 10996
all 10997
spec 2175 17 3158
spec 10998 286 10999
spec 10948 5 11000
spec 10929 1167 11001
spec 10874 1 11002
= 17 208
imp 11004 89
all 11005
spec 213 5 3158
mp 1013 11007 3158
subst 448 17 208 3158 6758
= 287 6
imp 11010 89
all 11011
imp 11012 89
imp 256 11013
spec 190 51 3158
spec 11014 1 11015
= 208 51
refl 51
law 11018
subst 11017 0 1 6344 11019
subst 6336 208 51 11020 3158
mp 2212 3158 11021
intro 11022
mp 206 11023 6690
intro 11024
mp 4529 6689 11025
mp 256 11016 11026
subst 291 208 17 11009 11027
mp 983 3158 11028
intro 11029
gen 11030
mp 11006 11008 11031
intro 11032
dne 11033
mp 956 11003 11034
* 127 827
s 11036
+ 11037 1
= 11038 10816
imp 11039 89
all 11040
imp 11041 89
+ 10821 11036
= 17 11043
imp 11044 89
all 11045
imp 11046 89
imp 11047 89
imp 11042 11048
imp 11049 89
imp 11050 89
imp 10844 11051
imp 11052 89
imp 11053 89
imp 1344 11054
imp 11055 89
imp 11056 89
all 11057
imp 11058 89
imp 11059 89
all 11060
imp 11061 89
imp 10684 11062
imp 1838 2059
all 11064
all 11065
s 3907
+ 11067 1
= 11068 1847
imp 11069 89
all 11070
imp 11071 89
+ 1852 3907
= 17 11073
imp 11074 89
all 11075
imp 11076 89
imp 11077 89
imp 11072 11078
imp 11079 89
imp 11080 89
imp 11066 11081
imp 11082 89
imp 11083 89
imp 1344 11084
imp 11085 89
imp 11086 89
all 11087
imp 11088 89
imp 11089 89
all 11090
imp 11091 89
imp 2073 11092
all 11093
spec 1875 17 3158
spec 11094 51 11095
spec 11063 17 11096
mp 10635 11097 10796
mp 10841 11035 11098
mp 1833 11099 3158
mp 10418 10808 11100
spec 1023 1 3158
mp 316 11102 3158
mp 1001 11103 3158
intro 11104
mp 1001 3158 3158
intro 11106
intro 11107
mp 1292 3158 11108
intro 11109
dne 11110
mp 1001 11105 11111
intro 11112
mp 1292 3158 10590
intro 11114
dne 11115
mp 316 11113 11116
intro 11117
mp 10803 11118 3158
mp 89 3158 11119
intro 11120
gen 11121
mp 10805 11101 11122
intro 11123
dne 11124
intro 11125
dne 11126
mp 1125 10802 11127
intro 11128
mp 2219 3158 11129
subst 310 1 17 10797 4554
subst 1293 17 1 11131 3158
intro 11132
mp 1125 3158 3158
intro 11134
intro 11135
mp 2217 3158 11136
intro 11137
dne 11138
mp 1125 11133 11139
intro 11140
mp 2216 3158 3158
intro 11142
intro 11143
mp 2217 3158 11144
intro 11145
dne 11146
mp 2216 11141 11147
intro 11148
mp 2218 11149 3158
intro 11150
mp 2220 11130 11151
intro 11152
intro 11153
intro 11154
intro 11155
gen 11156
gen 11157
gen 11158
mp 2229 10608 11159
intro 11160
imp 2180 1897
all 11162
all 11163
imp 11164 2199
imp 11165 89
imp 11166 89
imp 1344 11167
imp 11168 89
imp 11169 89
all 11170
imp 11171 89
imp 11172 89
all 11173
imp 11174 89
s 6774
+ 11176 1
= 11177 2185
imp 11178 89
all 11179
imp 11180 89
+ 2190 6774
= 17 11182
imp 11183 89
all 11184
imp 11185 89
imp 11186 89
imp 11181 11187
imp 11188 89
imp 11189 89
imp 11164 11190
imp 11191 89
imp 11192 89
imp 1344 11193
imp 11194 89
imp 11195 89
all 11196
imp 11197 89
imp 11198 89
all 11199
imp 11200 89
imp 1924 11201
spec 1875 1 3158
spec 1874 0 11203
spec 11202 51 11204
spec 1398 1 3158
mp 1398 11205 11206
subst 11175 55 1 6610 11207
gen 11208
mp 2211 11161 11209
intro 11210
imp 1728 10964
all 11212
all 11213
imp 11214 1822
imp 11215 89
imp 11216 89
imp 1344 11217
imp 11218 89
imp 11219 89
all 11220
imp 11221 89
imp 11222 89
all 11223
imp 11224 89
imp 11225 89
all 11226
* 5 2388
s 11228
+ 11229 1
= 11230 1369
imp 11231 89
all 11232
imp 11233 89
+ 1374 11228
= 142 11235
imp 11236 89
all 11237
imp 11238 89
imp 11239 89
imp 11234 11240
imp 11241 89
imp 1363 11242
imp 1728 11243
all 11244
all 11245
imp 11246 1822
imp 11247 89
imp 11248 89
imp 1344 11249
imp 11250 89
imp 11251 89
all 11252
imp 11253 89
imp 11254 89
all 11255
imp 11256 89
imp 11257 89
all 11258
imp 11259 89
spec 1880 547 3158
spec 11260 1 11261
imp 7815 10964
all 11263
all 11264
* 7196 5
s 11266
= 5227 11267
imp 11268 89
all 11269
imp 11270 89
* 1 11267
+ 11272 547
= 17 11273
imp 11274 89
all 11275
imp 11276 89
imp 11277 89
imp 11271 11278
imp 11279 89
imp 11280 89
imp 11265 11281
imp 11282 89
imp 11283 89
imp 1344 11284
imp 11285 89
imp 11286 89
all 11287
imp 11288 89
imp 11289 89
all 11290
imp 11291 89
s 5254
+ 11293 1
= 11294 11267
imp 11295 89
all 11296
imp 11297 89
+ 11272 5254
= 17 11299
imp 11300 89
all 11301
imp 11302 89
imp 11303 89
imp 11298 11304
imp 11305 89
imp 11306 89
imp 11265 11307
imp 11308 89
imp 11309 89
imp 1344 11310
imp 11311 89
imp 11312 89
all 11313
imp 11314 89
imp 11315 89
all 11316
imp 11317 89
= 184 2340
imp 11319 89
all 11320
imp 11321 89
imp 11322 11243
all 11323
all 11324
s 5276
+ 11326 1
* 7262 5
s 11328
= 11327 11329
imp 11330 89
all 11331
imp 11332 89
* 1 11329
+ 11334 5276
= 17 11335
imp 11336 89
all 11337
imp 11338 89
imp 11339 89
imp 11333 11340
imp 11341 89
imp 11342 89
imp 11325 11343
imp 11344 89
imp 11345 89
imp 1344 11346
imp 11347 89
imp 11348 89
all 11349
imp 11350 89
imp 11351 89
all 11352
imp 11353 89
= 696 11329
imp 11355 89
all 11356
imp 11357 89
+ 11334 127
= 17 11359
imp 11360 89
all 11361
imp 11362 89
imp 11363 89
imp 11358 11364
imp 11365 89
imp 11366 89
imp 11325 11367
imp 11368 89
imp 11369 89
imp 1344 11370
imp 11371 89
imp 11372 89
all 11373
imp 11374 89
imp 11375 89
all 11376
imp 11377 89
= 581 1
imp 11378 11379
imp 11354 11380
= 184 2381
imp 11382 89
all 11383
imp 11384 89
* 5 7494
s 11386
+ 11387 1
= 11388 1369
imp 11389 89
all 11390
imp 11391 89
+ 1374 11386
= 142 11393
imp 11394 89
all 11395
imp 11396 89
imp 11397 89
imp 11392 11398
imp 11399 89
imp 1363 11400
imp 11385 11401
all 11402
all 11403
* 9786 5
s 11405
= 675 11406
imp 11407 89
all 11408
imp 11409 89
* 1 11406
+ 11411 142
= 17 11412
imp 11413 89
all 11414
imp 11415 89
imp 11416 89
imp 11410 11417
imp 11418 89
imp 11419 89
imp 11404 11420
imp 11421 89
imp 11422 89
imp 1344 11423
imp 11424 89
imp 11425 89
all 11426
imp 11427 89
imp 11428 89
all 11429
imp 11430 89
= 696 11406
imp 11432 89
all 11433
imp 11434 89
+ 11411 127
= 17 11436
imp 11437 89
all 11438
imp 11439 89
imp 11440 89
imp 11435 11441
imp 11442 89
imp 11443 89
imp 11404 11444
imp 11445 89
imp 11446 89
imp 1344 11447
imp 11448 89
imp 11449 89
all 11450
imp 11451 89
imp 11452 89
all 11453
imp 11454 89
imp 11455 119
imp 11431 11456
all 11457
* 5 7525
s 11459
+ 11460 1
= 11461 1369
imp 11462 89
all 11463
imp 11464 89
+ 1374 11459
= 142 11466
imp 11467 89
all 11468
imp 11469 89
imp 11470 89
imp 11465 11471
imp 11472 89
imp 1363 11473
imp 1955 11474
all 11475
all 11476
imp 11477 2026
imp 11478 89
imp 11479 89
imp 1344 11480
imp 11481 89
imp 11482 89
all 11483
imp 11484 89
imp 11485 89
all 11486
imp 11487 89
imp 11477 1990
imp 11489 89
imp 11490 89
imp 1344 11491
imp 11492 89
imp 11493 89
all 11494
imp 11495 89
imp 11496 89
all 11497
imp 11498 89
imp 11499 119
imp 11488 11500
all 11501
all 11502
spec 2042 827 3158
spec 11503 142 11504
spec 11458 272 11505
spec 11381 17 11506
imp 1583 11243
all 11508
all 11509
= 11327 10768
imp 11511 89
all 11512
imp 11513 89
+ 10773 5276
= 17 11515
imp 11516 89
all 11517
imp 11518 89
imp 11519 89
imp 11514 11520
imp 11521 89
imp 11522 89
imp 11510 11523
imp 11524 89
imp 11525 89
imp 1344 11526
imp 11527 89
imp 11528 89
all 11529
imp 11530 89
imp 11531 89
all 11532
imp 11533 89
imp 1955 11243
all 11535
all 11536
imp 11537 1990
imp 11538 89
imp 11539 89
imp 1344 11540
imp 11541 89
imp 11542 89
all 11543
imp 11544 89
imp 11545 89
all 11546
imp 11547 89
+ 2381 1590
= 184 11549
imp 11550 89
all 11551
imp 11552 89
imp 11553 11243
all 11554
all 11555
s 4013
+ 11557 1
+ 1768 547
s 11559
* 11560 5
s 11561
= 11558 11562
imp 11563 89
all 11564
imp 11565 89
* 1 11562
+ 11567 4013
= 17 11568
imp 11569 89
all 11570
imp 11571 89
imp 11572 89
imp 11566 11573
imp 11574 89
imp 11575 89
imp 11556 11576
imp 11577 89
imp 11578 89
imp 1344 11579
imp 11580 89
imp 11581 89
all 11582
imp 11583 89
imp 11584 89
all 11585
imp 11586 89
imp 11548 11587
imp 1728 11401
all 11589
all 11590
imp 11591 1822
imp 11592 89
imp 11593 89
imp 1344 11594
imp 11595 89
imp 11596 89
all 11597
imp 11598 89
imp 11599 89
all 11600
imp 11601 89
+ 2388 827
= 184 11603
imp 11604 89
all 11605
imp 11606 89
imp 11607 11401
all 11608
all 11609
s 5301
+ 11611 1
+ 2340 142
s 11613
* 11614 5
s 11615
= 11612 11616
imp 11617 89
all 11618
imp 11619 89
* 1 11616
+ 11621 5301
= 17 11622
imp 11623 89
all 11624
imp 11625 89
imp 11626 89
imp 11620 11627
imp 11628 89
imp 11629 89
imp 11610 11630
imp 11631 89
imp 11632 89
imp 1344 11633
imp 11634 89
imp 11635 89
all 11636
imp 11637 89
imp 11638 89
all 11639
imp 11640 89
imp 11602 11641
all 11642
imp 11322 10964
all 11644
all 11645
= 5249 11329
imp 11647 89
all 11648
imp 11649 89
+ 11334 827
= 17 11651
imp 11652 89
all 11653
imp 11654 89
imp 11655 89
imp 11650 11656
imp 11657 89
imp 11658 89
imp 11646 11659
imp 11660 89
imp 11661 89
imp 1344 11662
imp 11663 89
imp 11664 89
all 11665
imp 11666 89
imp 11667 89
all 11668
imp 11669 89
imp 11385 11243
all 11671
all 11672
imp 11673 11444
imp 11674 89
imp 11675 89
imp 1344 11676
imp 11677 89
imp 11678 89
all 11679
imp 11680 89
imp 11681 89
all 11682
imp 11683 89
imp 1728 11474
all 11685
all 11686
imp 11687 1822
imp 11688 89
imp 11689 89
imp 1344 11690
imp 11691 89
imp 11692 89
all 11693
imp 11694 89
imp 11695 89
all 11696
imp 11697 89
+ 7494 827
= 184 11699
imp 11700 89
all 11701
imp 11702 89
imp 11703 11474
all 11704
all 11705
+ 2381 142
s 11707
* 11708 5
s 11709
= 2084 11710
imp 11711 89
all 11712
imp 11713 89
* 1 11710
+ 11715 2082
= 17 11716
imp 11717 89
all 11718
imp 11719 89
imp 11720 89
imp 11714 11721
imp 11722 89
imp 11723 89
imp 11706 11724
imp 11725 89
imp 11726 89
imp 1344 11727
imp 11728 89
imp 11729 89
all 11730
imp 11731 89
imp 11732 89
all 11733
imp 11734 89
imp 11698 11735
all 11736
all 11737
imp 11684 11738
* 5 7551
s 11740
+ 11741 1
= 11742 1369
imp 11743 89
all 11744
imp 11745 89
+ 1374 11740
= 142 11747
imp 11748 89
all 11749
imp 11750 89
imp 11751 89
imp 11746 11752
imp 11753 89
imp 1363 11754
imp 1728 11755
all 11756
all 11757
imp 11758 1822
imp 11759 89
imp 11760 89
imp 1344 11761
imp 11762 89
imp 11763 89
all 11764
imp 11765 89
imp 11766 89
all 11767
imp 11768 89
imp 2078 11755
all 11770
all 11771
imp 11772 2102
imp 11773 89
imp 11774 89
imp 1344 11775
imp 11776 89
imp 11777 89
all 11778
imp 11779 89
imp 11780 89
all 11781
imp 11782 89
imp 11769 11783
all 11784
all 11785
imp 11602 11786
all 11787
spec 2119 827 3158
spec 11788 547 11789
spec 11739 127 11790
mp 11670 11791 3158
spec 11643 5 11792
spec 11588 1 11793
mp 11225 11794 3158
subst 11534 1555 142 3158 11795
mp 11318 11507 11796
mp 11292 11797 3158
= 272 272
= 583 581
imp 11800 89
spec 11801 1 3158
refl 272
law 11803
mp 11799 11802 11804
intro 11805
subst 6262 272 17 11798 11806
mp 608 3158 11807
intro 11808
gen 11809
mp 11227 11262 11810
intro 11811
dne 11812
mp 276 3158 11813
intro 11814
gen 11815
mp 146 3158 11816
intro 11817
dne 11818
intro 11819
intro 11820
intro 11821
gen 11822
gen 11823
gen 11824
gen 11825
gen 11826
mp 2176 11211 11827
intro 11828
imp 11066 1940
imp 11830 89
imp 11831 89
imp 1344 11832
imp 11833 89
imp 11834 89
all 11835
imp 11836 89
imp 11837 89
all 11838
imp 11839 89
+ 1735 1834
= 184 11841
imp 11842 89
all 11843
imp 11844 89
imp 11845 2059
all 11846
all 11847
+ 827 674
s 11849
* 11850 5
s 11851
= 2084 11852
imp 11853 89
all 11854
imp 11855 89
* 1 11852
+ 11857 2082
= 17 11858
imp 11859 89
all 11860
imp 11861 89
imp 11862 89
imp 11856 11863
imp 11864 89
imp 11865 89
imp 11848 11866
imp 11867 89
imp 11868 89
imp 1344 11869
imp 11870 89
imp 11871 89
all 11872
imp 11873 89
imp 11874 89
all 11875
imp 11876 89
imp 11840 11877
all 11878
imp 2115 11879
all 11880
imp 1348 1971
all 11882
all 11883
imp 11884 1913
imp 11885 89
imp 11886 89
imp 1344 11887
imp 11888 89
imp 11889 89
all 11890
imp 11891 89
imp 11892 89
all 11893
imp 11894 89
+ 1590 0
= 184 11896
imp 11897 89
all 11898
imp 11899 89
imp 11900 1971
all 11901
all 11902
s 701
+ 11904 1
+ 547 0
s 11906
* 11907 5
s 11908
= 11905 11909
imp 11910 89
all 11911
imp 11912 89
* 1 11909
+ 11914 701
= 17 11915
imp 11916 89
all 11917
imp 11918 89
imp 11919 89
imp 11913 11920
imp 11921 89
imp 11922 89
imp 11903 11923
imp 11924 89
imp 11925 89
imp 1344 11926
imp 11927 89
imp 11928 89
all 11929
imp 11930 89
imp 11931 89
all 11932
imp 11933 89
imp 11895 11934
all 11935
ind 2115
+ 1735 0
= 184 11938
imp 11939 89
all 11940
imp 11941 89
imp 11942 2059
all 11943
all 11944
+ 827 0
s 11946
* 11947 5
s 11948
= 696 11949
imp 11950 89
all 11951
imp 11952 89
* 1 11949
+ 11954 127
= 17 11955
imp 11956 89
all 11957
imp 11958 89
imp 11959 89
imp 11953 11960
imp 11961 89
imp 11962 89
imp 11945 11963
imp 11964 89
imp 11965 89
imp 1344 11966
imp 11967 89
imp 11968 89
all 11969
imp 11970 89
imp 11971 89
all 11972
imp 11973 89
imp 1348 2059
all 11975
all 11976
imp 11977 1913
imp 11978 89
imp 11979 89
imp 1344 11980
imp 11981 89
imp 11982 89
all 11983
imp 11984 89
imp 11985 89
all 11986
imp 11987 89
imp 11988 308
spec 1926 127 3158
spec 11989 1 11990
mp 11895 11991 3158
subst 310 1 51 11992 4554
spec 53 5 3158
subst 2594 51 1 11993 11994
subst 7936 59 5 11995 7942
imp 1583 2059
all 11997
all 11998
= 5227 10768
imp 12000 89
all 12001
imp 12002 89
+ 10773 547
= 17 12004
imp 12005 89
all 12006
imp 12007 89
imp 12008 89
imp 12003 12009
imp 12010 89
imp 12011 89
imp 11999 12012
imp 12013 89
imp 12014 89
imp 1344 12015
imp 12016 89
imp 12017 89
all 12018
imp 12019 89
imp 12020 89
all 12021
imp 12022 89
subst 12023 17 5886 6350 3158
subst 11974 5 59 11996 12024
intro 12025
gen 12026
mp 11936 11937 12027
= 5 3779
imp 12029 89
imp 10755 12030
imp 12031 89
imp 12032 89
all 12033
= 184 7196
imp 12035 89
all 12036
imp 12037 89
imp 12038 10730
all 12039
all 12040
* 2380 5
s 12042
= 696 12043
imp 12044 89
all 12045
imp 12046 89
* 1 12043
+ 12048 127
= 17 12049
imp 12050 89
all 12051
imp 12052 89
imp 12053 89
imp 12047 12054
imp 12055 89
imp 12056 89
imp 12041 12057
imp 12058 89
imp 12059 89
imp 1344 12060
imp 12061 89
imp 12062 89
all 12063
imp 12064 89
imp 12065 89
all 12066
imp 12067 89
imp 10967 10914
imp 12069 89
imp 12070 89
imp 1344 12071
imp 12072 89
imp 12073 89
all 12074
imp 12075 89
imp 12076 89
all 12077
imp 12078 89
= 5 3827
imp 12080 89
imp 12079 12081
imp 12082 89
imp 12083 89
all 12084
imp 12085 89
imp 12068 12086
imp 1838 10964
all 12088
all 12089
imp 12090 1940
imp 12091 89
imp 12092 89
imp 1344 12093
imp 12094 89
imp 12095 89
all 12096
imp 12097 89
imp 12098 89
all 12099
imp 12100 89
* 1 1590
= 5 12102
imp 12103 89
imp 11548 12104
imp 12105 89
imp 12106 89
all 12107
imp 12108 89
imp 12101 12109
all 12110
spec 2012 142 3158
spec 12111 5 12112
spec 12087 1 12113
mp 11840 12114 3158
+ 1768 7196
= 184 12116
imp 12117 89
all 12118
imp 12119 89
imp 12120 10730
all 12121
all 12122
* 827 142
s 12124
+ 12125 1
+ 1590 676
s 12127
* 12128 5
s 12129
= 12126 12130
imp 12131 89
all 12132
imp 12133 89
* 1 12130
+ 12135 12124
= 17 12136
imp 12137 89
all 12138
imp 12139 89
imp 12140 89
imp 12134 12141
imp 12142 89
imp 12143 89
imp 12123 12144
imp 12145 89
imp 12146 89
imp 1344 12147
imp 12148 89
imp 12149 89
all 12150
imp 12151 89
imp 12152 89
all 12153
imp 12154 89
+ 2340 7262
= 184 12156
imp 12157 89
all 12158
imp 12159 89
imp 12160 10964
all 12161
all 12162
s 11841
* 12164 5
s 12165
= 696 12166
imp 12167 89
all 12168
imp 12169 89
* 1 12166
+ 12171 127
= 17 12172
imp 12173 89
all 12174
imp 12175 89
imp 12176 89
imp 12170 12177
imp 12178 89
imp 12179 89
imp 12163 12180
imp 12181 89
imp 12182 89
imp 1344 12183
imp 12184 89
imp 12185 89
all 12186
imp 12187 89
imp 12188 89
all 12189
imp 12190 89
* 272 547
* 581 827
= 12193 1
* 127 3779
* 142 1882
= 12196 583
subst 472 5 3779 3158 5866
refl 12195
law 12199
subst 12197 3779 5 12198 12200
* 1 1842
= 1 12196
= 12196 1
* 2002 547
* 5 142
* 12206 1
* 5 583
= 12207 12208
spec 85 127 10459
spec 12209 547 12210
= 12193 3827
spec 6779 1 6780
refl 12192
law 12214
subst 12212 272 2002 12213 12215
= 1 12193
* 581 1
* 142 59
= 12218 12219
* 548 1
* 547 59
= 12221 12222
all 12223
spec 86 127 3158
spec 12224 1 12225
spec 12220 547 12226
subst 12217 12192 12195 12227 12215
subst 12204 12192 12205 12216 12228
subst 12204 12205 12202 12211 12229
subst 12203 12195 12202 12230 12200
subst 12194 12205 12202 12211 12216
subst 12194 12202 12195 12231 12232
subst 12194 12195 163 12201 12233
imp 1583 10964
all 12235
all 12236
* 5276 1768
s 12238
+ 12239 1
= 12240 10768
imp 12241 89
all 12242
imp 12243 89
+ 10773 12238
= 17 12245
imp 12246 89
all 12247
imp 12248 89
imp 12249 89
imp 12244 12250
imp 12251 89
imp 12252 89
imp 12237 12253
imp 12254 89
imp 12255 89
imp 1344 12256
imp 12257 89
imp 12258 89
all 12259
imp 12260 89
imp 12261 89
all 12262
imp 12263 89
s 148
+ 142 183
s 3741
= 12267 1
+ 51 2780
+ 547 410
= 1 12270
= 12270 1
+ 142 8420
+ 51 127
+ 547 12274
= 12275 1
+ 51 148
+ 51 3741
= 12278 252
refl 12277
law 12280
subst 12279 148 2780 3900 12281
+ 547 252
+ 51 3896
= 12283 12284
+ 827 8
+ 5 6238
= 12286 12287
all 12288
spec 34 142 3158
spec 12289 51 12290
spec 12285 17 12291
subst 12276 12277 12269 12282 12292
= 12270 3896
= 410 1
spec 6013 51 6014
= 3107 1
s 5897
= 12298 208
refl 8491
law 12300
subst 12299 5886 17 5888 12301
addS 17 0
law 12303
subst 12297 8491 183 12302 12304
refl 3104
law 12306
subst 3179 3104 183 12305 12307
subst 12295 3104 8420 12296 12308
refl 12266
law 12310
subst 12294 183 8420 12309 12311
subst 12272 12273 12269 12293 12312
subst 12271 12266 12269 12313 12311
+ 2780 51
+ 3930 51
= 12316 1
+ 51 142
+ 17 12318
+ 127 252
+ 51 128
= 12320 12321
spec 3797 51 3798
spec 12322 142 12323
+ 17 3181
+ 127 3210
= 12326 128
spec 3898 51 3899
refl 12325
law 12329
subst 12327 3181 12318 12328 12330
spec 3948 51 3949
subst 12317 12325 12319 12331 12332
subst 12317 12319 12269 12324 12333
s 2780
= 1 12316
+ 2780 0
s 12337
+ 3930 0
s 12339
= 12340 208
add0 2780
law 12342
refl 12338
law 12344
subst 12341 12337 2780 12343 12345
addS 2780 0
law 12347
subst 12317 12338 12335 12346 12348
refl 12315
law 12350
subst 12336 12315 12335 12349 12351
= 12267 208
refl 12265
law 12354
subst 12353 148 2780 3900 12355
subst 12268 12335 12315 12352 12356
subst 12268 12315 12269 12334 12357
subst 12268 12269 12266 12314 12358
+ 1768 1590
= 184 12360
imp 12361 89
all 12362
imp 12363 89
imp 12364 10730
all 12365
all 12366
+ 1590 547
s 12368
* 12369 5
s 12370
= 11294 12371
imp 12372 89
all 12373
imp 12374 89
* 1 12371
+ 12376 5254
= 17 12377
imp 12378 89
all 12379
imp 12380 89
imp 12381 89
imp 12375 12382
imp 12383 89
imp 12384 89
imp 12367 12385
imp 12386 89
imp 12387 89
imp 1344 12388
imp 12389 89
imp 12390 89
all 12391
imp 12392 89
imp 12393 89
all 12394
imp 12395 89
+ 2340 1735
= 184 12397
imp 12398 89
all 12399
imp 12400 89
imp 12401 10964
all 12402
all 12403
s 2074
* 12405 5
s 12406
= 696 12407
imp 12408 89
all 12409
imp 12410 89
* 1 12407
+ 12412 127
= 17 12413
imp 12414 89
all 12415
imp 12416 89
imp 12417 89
imp 12411 12418
imp 12419 89
imp 12420 89
imp 12404 12421
imp 12422 89
imp 12423 89
imp 1344 12424
imp 12425 89
imp 12426 89
all 12427
imp 12428 89
imp 12429 89
all 12430
imp 12431 89
s 12397
= 184 12433
imp 12434 89
all 12435
imp 12436 89
imp 12437 10964
all 12438
all 12439
* 127 1768
s 12441
+ 12442 1
s 12405
* 12444 5
s 12445
= 12443 12446
imp 12447 89
all 12448
imp 12449 89
* 1 12446
+ 12451 12441
= 17 12452
imp 12453 89
all 12454
imp 12455 89
imp 12456 89
imp 12450 12457
imp 12458 89
imp 12459 89
imp 12440 12460
imp 12461 89
imp 12462 89
imp 1344 12463
imp 12464 89
imp 12465 89
all 12466
imp 12467 89
imp 12468 89
all 12469
imp 12470 89
imp 12432 12471
imp 1838 11243
all 12473
all 12474
* 127 2340
s 12476
+ 12477 1
= 12478 1847
imp 12479 89
all 12480
imp 12481 89
+ 1852 12476
= 17 12483
imp 12484 89
all 12485
imp 12486 89
imp 12487 89
imp 12482 12488
imp 12489 89
imp 12490 89
imp 12475 12491
imp 12492 89
imp 12493 89
imp 1344 12494
imp 12495 89
imp 12496 89
all 12497
imp 12498 89
imp 12499 89
all 12500
imp 12501 89
imp 11257 12502
all 12503
spec 1875 547 3158
spec 12504 148 12505
spec 12472 272 12506
= 11558 12407
imp 12508 89
all 12509
imp 12510 89
+ 12412 4013
= 17 12512
imp 12513 89
all 12514
imp 12515 89
imp 12516 89
imp 12511 12517
imp 12518 89
imp 12519 89
imp 12404 12520
imp 12521 89
imp 12522 89
imp 1344 12523
imp 12524 89
imp 12525 89
all 12526
imp 12527 89
imp 12528 89
all 12529
imp 12530 89
imp 12079 12531
spec 12532 1 3158
mp 10755 12533 3158
mp 12396 12507 12534
subst 12264 12265 12266 12359 12535
subst 12191 12192 163 12234 12536
intro 12537
mp 12029 3158 3158
intro 12539
intro 12540
mp 12031 3158 12541
intro 12542
dne 12543
mp 12029 12538 12544
intro 12545
mp 10755 3158 3158
intro 12547
intro 12548
mp 12031 3158 12549
intro 12550
dne 12551
mp 10755 12546 12552
intro 12553
mp 12032 12554 3158
mp 12155 3158 12555
intro 12556
gen 12557
mp 12034 12115 12558
intro 12559
dne 12560
intro 12561
gen 12562
intro 12563
gen 12564
mp 11881 12028 12565
intro 12566
gen 12567
gen 12568
gen 12569
mp 2120 11829 12570
intro 12571
imp 12038 1971
all 12573
all 12574
= 675 12043
imp 12576 89
all 12577
imp 12578 89
+ 12048 142
= 17 12580
imp 12581 89
all 12582
imp 12583 89
imp 12584 89
imp 12579 12585
imp 12586 89
imp 12587 89
imp 12575 12588
imp 12589 89
imp 12590 89
imp 1344 12591
imp 12592 89
imp 12593 89
all 12594
imp 12595 89
imp 12596 89
all 12597
imp 12598 89
imp 12575 12057
imp 12600 89
imp 12601 89
imp 1344 12602
imp 12603 89
imp 12604 89
all 12605
imp 12606 89
imp 12607 89
all 12608
imp 12609 89
imp 12610 119
imp 12599 12611
all 12612
all 12613
imp 2041 12614
all 12615
imp 1348 1818
all 12617
all 12618
= 675 1331
imp 12620 89
all 12621
imp 12622 89
+ 1336 142
= 17 12624
imp 12625 89
all 12626
imp 12627 89
imp 12628 89
imp 12623 12629
imp 12630 89
imp 12631 89
imp 12619 12632
imp 12633 89
imp 12634 89
imp 1344 12635
imp 12636 89
imp 12637 89
all 12638
imp 12639 89
imp 12640 89
all 12641
imp 12642 89
imp 12619 1913
imp 12644 89
imp 12645 89
imp 1344 12646
imp 12647 89
imp 12648 89
all 12649
imp 12650 89
imp 12651 89
all 12652
imp 12653 89
imp 12654 119
imp 12643 12655
all 12656
all 12657
ind 2041
imp 11895 308
spec 1926 17 3158
spec 12660 1 12661
mp 12654 12662 3158
subst 310 1 51 12663 4554
spec 12660 5 12661
mp 12643 12665 3158
subst 717 51 1 12664 12666
intro 12667
intro 12668
gen 12669
gen 12670
mp 12658 12659 12671
= 17 6778
imp 12673 89
imp 10925 12674
imp 12675 89
imp 12676 89
all 12677
= 184 7262
imp 12679 89
all 12680
imp 12681 89
imp 12682 2059
all 12683
all 12684
* 7487 5
s 12686
= 696 12687
imp 12688 89
all 12689
imp 12690 89
* 1 12687
+ 12692 127
= 17 12693
imp 12694 89
all 12695
imp 12696 89
imp 12697 89
imp 12691 12698
imp 12699 89
imp 12700 89
imp 12685 12701
imp 12702 89
imp 12703 89
imp 1344 12704
imp 12705 89
imp 12706 89
all 12707
imp 12708 89
imp 12709 89
all 12710
imp 12711 89
imp 7815 10730
all 12713
all 12714
= 696 11267
imp 12716 89
all 12717
imp 12718 89
+ 11272 127
= 17 12720
imp 12721 89
all 12722
imp 12723 89
imp 12724 89
imp 12719 12725
imp 12726 89
imp 12727 89
imp 12715 12728
imp 12729 89
imp 12730 89
imp 1344 12731
imp 12732 89
imp 12733 89
all 12734
imp 12735 89
imp 12736 89
all 12737
imp 12738 89
imp 12739 12030
imp 12740 89
imp 12741 89
all 12742
imp 12743 89
imp 12712 12744
imp 1838 10730
all 12746
all 12747
imp 12748 1940
imp 12749 89
imp 12750 89
imp 1344 12751
imp 12752 89
imp 12753 89
all 12754
imp 12755 89
imp 12756 89
all 12757
imp 12758 89
imp 10992 12081
imp 12760 89
imp 12761 89
all 12762
imp 12763 89
imp 12759 12764
all 12765
spec 2012 127 3158
spec 12766 17 12767
spec 12745 5 12768
mp 12599 12769 3158
= 17 3779
imp 12771 89
imp 12739 12772
imp 12773 89
imp 12774 89
all 12775
= 675 12687
imp 12777 89
all 12778
imp 12779 89
+ 12692 142
= 17 12781
imp 12782 89
all 12783
imp 12784 89
imp 12785 89
imp 12780 12786
imp 12787 89
imp 12788 89
imp 12685 12789
imp 12790 89
imp 12791 89
imp 1344 12792
imp 12793 89
imp 12794 89
all 12795
imp 12796 89
imp 12797 89
all 12798
imp 12799 89
= 184 9786
imp 12801 89
all 12802
imp 12803 89
imp 12804 10730
all 12805
all 12806
* 8789 5
s 12808
= 696 12809
imp 12810 89
all 12811
imp 12812 89
* 1 12809
+ 12814 127
= 17 12815
imp 12816 89
all 12817
imp 12818 89
imp 12819 89
imp 12813 12820
imp 12821 89
imp 12822 89
imp 12807 12823
imp 12824 89
imp 12825 89
imp 1344 12826
imp 12827 89
imp 12828 89
all 12829
imp 12830 89
imp 12831 89
all 12832
imp 12833 89
imp 11646 11367
imp 12835 89
imp 12836 89
imp 1344 12837
imp 12838 89
imp 12839 89
all 12840
imp 12841 89
imp 12842 89
all 12843
imp 12844 89
imp 12845 12081
imp 12846 89
imp 12847 89
all 12848
imp 12849 89
imp 12834 12850
spec 12111 127 12112
spec 12851 5 12852
mp 12800 12853 3158
= 3888 1
mp 12771 3158 3158
intro 12856
intro 12857
mp 12773 3158 12858
intro 12859
dne 12860
subst 448 17 3779 12861 6758
= 3888 3827
= 675 11267
imp 12864 89
all 12865
imp 12866 89
+ 11272 142
= 17 12868
imp 12869 89
all 12870
imp 12871 89
imp 12872 89
imp 12867 12873
imp 12874 89
imp 12875 89
imp 12715 12876
imp 12877 89
imp 12878 89
imp 1344 12879
imp 12880 89
imp 12881 89
all 12882
imp 12883 89
imp 12884 89
all 12885
imp 12886 89
= 5227 11329
imp 12888 89
all 12889
imp 12890 89
+ 11334 547
= 17 12892
imp 12893 89
all 12894
imp 12895 89
imp 12896 89
imp 12891 12897
imp 12898 89
imp 12899 89
imp 11646 12900
imp 12901 89
imp 12902 89
imp 1344 12903
imp 12904 89
imp 12905 89
all 12906
imp 12907 89
imp 12908 89
all 12909
imp 12910 89
imp 12845 717
imp 12911 12912
imp 11673 11420
imp 12914 89
imp 12915 89
imp 1344 12916
imp 12917 89
imp 12918 89
all 12919
imp 12920 89
imp 12921 89
all 12922
imp 12923 89
imp 11684 119
imp 12924 12925
all 12926
spec 12927 5 3158
spec 12913 1 12928
= 127 1364
imp 12930 89
imp 12887 12931
mp 12887 3158 3158
intro 12933
intro 12934
mp 12932 3158 12935
intro 12936
dne 12937
mp 12887 12929 12938
mp 12739 3158 3158
intro 12940
intro 12941
mp 12773 3158 12942
intro 12943
dne 12944
mp 12739 12939 12945
refl 1364
law 12947
subst 12863 5 1 12946 12948
subst 12855 3779 17 12862 12949
mp 12930 3158 3158
intro 12951
intro 12952
mp 12932 3158 12953
intro 12954
dne 12955
subst 5243 1364 17 12950 12956
mp 5213 3158 12957
intro 12958
gen 12959
mp 12776 12854 12960
intro 12961
dne 12962
mp 37 3158 12963
intro 12964
gen 12965
mp 12678 12770 12966
intro 12967
dne 12968
intro 12969
intro 12970
gen 12971
gen 12972
intro 12973
gen 12974
mp 12616 12672 12975
gen 12976
mp 2043 12572 12977
intro 12978
imp 12678 89
= 127 3779
imp 12981 89
imp 12739 12982
imp 12983 89
imp 12984 89
all 12985
imp 12986 89
* 676 17
s 12988
= 7 12989
imp 12990 89
all 12991
imp 12992 89
* 1 12989
+ 12994 5
= 127 12995
imp 12996 89
all 12997
imp 12998 89
imp 12999 89
imp 12993 13000
imp 13001 89
imp 13002 89
all 13003
= 547 1356
imp 13005 89
all 13006
imp 13007 89
imp 13008 89
imp 1354 13009
imp 13010 89
imp 13011 89
all 13012
imp 13013 89
all 13014
spec 1444 5 3158
spec 13015 1 13016
spec 1442 127 13017
= 142 3827
imp 13019 89
imp 12845 13020
imp 13021 89
imp 13022 89
all 13023
imp 13024 89
spec 13023 1 3158
= 142 1337
imp 13027 89
all 13028
imp 13029 89
imp 13030 89
imp 1335 13031
imp 13032 89
= 827 1356
imp 13034 89
all 13035
imp 13036 89
imp 13037 89
imp 1354 13038
imp 13039 89
= 827 2051
imp 13041 89
all 13042
imp 13043 89
imp 13044 89
imp 2050 13045
imp 13046 89
imp 13040 13047
imp 2124 13048
all 13049
all 13050
= 184 2129
imp 13052 89
all 13053
imp 13054 89
+ 2134 17
= 142 13056
imp 13057 89
all 13058
imp 13059 89
imp 13060 89
imp 13055 13061
imp 13062 89
imp 13063 89
imp 13051 13064
imp 13065 89
imp 13066 89
imp 13033 13067
imp 13068 89
imp 13069 89
all 13070
imp 13071 89
spec 12737 17 3158
s 8389
= 287 13074
imp 13075 89
all 13076
imp 13077 89
* 1 13074
+ 13079 51
= 127 13080
imp 13081 89
all 13082
imp 13083 89
imp 13084 89
imp 13078 13085
imp 13086 89
* 1367 142
s 13088
= 1958 13089
imp 13090 89
all 13091
imp 13092 89
* 1 13089
+ 13094 1956
= 547 13095
imp 13096 89
all 13097
imp 13098 89
imp 13099 89
imp 13093 13100
imp 13101 89
imp 1792 13102
imp 1955 13103
all 13104
all 13105
imp 13106 13003
imp 13107 89
imp 13108 89
imp 13087 13109
imp 13110 89
spec 13070 5 3158
mp 13087 3158 3158
= 696 7262
imp 13114 89
all 13115
imp 13116 89
= 7 1472
imp 13118 89
all 13119
imp 13120 89
* 1 1472
+ 13122 5
= 827 13123
imp 13124 89
all 13125
imp 13126 89
imp 13127 89
imp 13121 13128
imp 13129 89
* 1106 547
s 13131
= 2046 13132
imp 13133 89
all 13134
imp 13135 89
* 1 13132
+ 13137 2044
= 827 13138
imp 13139 89
all 13140
imp 13141 89
imp 13142 89
imp 13136 13143
imp 13144 89
imp 13130 13145
imp 13117 13146
* 1367 827
s 13148
= 10717 13149
imp 13150 89
all 13151
imp 13152 89
* 1 13149
+ 13154 10715
= 1590 13155
imp 13156 89
all 13157
imp 13158 89
imp 13159 89
imp 13153 13160
imp 13161 89
imp 1599 13162
imp 12804 13163
all 13164
spec 13165 5 3158
spec 13147 1 13166
imp 9162 5998
imp 5275 13168
spec 6007 827 6008
spec 13169 1834 13170
mp 1955 13171 3158
mp 9143 13172 10083
mp 12038 13167 13173
mp 1792 13174 3158
intro 13175
intro 13176
gen 13177
gen 13178
mp 13106 3158 13179
mp 13002 13180 3158
intro 13181
mp 13108 13113 13182
intro 13183
mp 13111 13112 13184
intro 13185
mp 13072 13073 13186
intro 13187
mp 12739 3158 13188
* 2380 17
s 13190
= 1884 13191
imp 13192 89
all 13193
imp 13194 89
* 1 13191
+ 13196 1882
= 127 13197
imp 13198 89
all 13199
imp 13200 89
imp 13201 89
imp 13195 13202
imp 13203 89
= 675 13191
imp 13205 89
all 13206
imp 13207 89
+ 13196 142
= 127 13209
imp 13210 89
all 13211
imp 13212 89
imp 13213 89
imp 13208 13214
imp 13215 89
* 7487 127
s 13217
= 5227 13218
imp 13219 89
all 13220
imp 13221 89
* 1 13218
+ 13223 547
= 142 13224
imp 13225 89
all 13226
imp 13227 89
imp 13228 89
imp 13222 13229
imp 13230 89
= 7 13218
imp 13232 89
all 13233
imp 13234 89
+ 13223 5
= 142 13236
imp 13237 89
all 13238
imp 13239 89
imp 13240 89
imp 13235 13241
imp 13242 89
imp 13243 5243
imp 13231 13244
* 8789 142
s 13246
= 184 13247
imp 13248 89
all 13249
imp 13250 89
* 1 13247
+ 13252 17
= 547 13253
imp 13254 89
all 13255
imp 13256 89
imp 13257 89
imp 13251 13258
imp 13259 89
= 7 13247
imp 13261 89
all 13262
imp 13263 89
+ 13252 5
= 547 13265
imp 13266 89
all 13267
imp 13268 89
imp 13269 89
imp 13264 13270
imp 13271 89
imp 13272 119
imp 13260 13273
all 13274
= 184 1472
imp 13276 89
all 13277
imp 13278 89
+ 13122 17
= 827 13280
imp 13281 89
all 13282
imp 13283 89
imp 13284 89
imp 13279 13285
imp 13286 89
imp 13130 119
imp 13287 13288
all 13289
all 13290
= 1590 1542
imp 13292 89
all 13293
imp 13294 89
imp 13295 89
imp 1540 13296
imp 13297 89
= 1590 1663
imp 13299 89
all 13300
imp 13301 89
imp 13302 89
imp 1662 13303
imp 13304 89
imp 13305 119
imp 13298 13306
all 13307
all 13308
all 13309
spec 1676 17 3158
spec 13310 5 13311
spec 13291 674 13312
spec 13275 127 13313
spec 13245 3779 13314
mp 13216 13315 3158
= 5227 676
imp 13317 89
all 13318
imp 13319 89
= 5249 1834
imp 13321 89
all 13322
imp 13323 89
* 1834 127
s 13325
= 7 13326
imp 13327 89
all 13328
imp 13329 89
* 1 13326
+ 13331 5
= 142 13332
imp 13333 89
all 13334
imp 13335 89
imp 13336 89
imp 13330 13337
imp 13338 89
= 1805 13218
imp 13340 89
all 13341
imp 13342 89
+ 13223 1803
= 142 13344
imp 13345 89
all 13346
imp 13347 89
imp 13348 89
imp 13343 13349
imp 13350 89
imp 13339 13351
imp 13324 13352
imp 12038 13103
all 13354
spec 13355 142 3158
spec 13353 1 13356
spec 107 674 3158
mp 13320 13357 13358
mp 13002 13359 3158
mp 13204 13316 13360
mp 12981 13189 13361
intro 13362
mp 12984 13026 13363
intro 13364
mp 13025 3158 13365
intro 13366
gen 13367
mp 13004 13018 13368
intro 13369
dne 13370
intro 13371
mp 1939 3158 3158
intro 13373
intro 13374
mp 1941 3158 13375
intro 13376
dne 13377
mp 1939 13372 13378
intro 13379
mp 1841 3158 3158
intro 13381
intro 13382
mp 1941 3158 13383
intro 13384
dne 13385
mp 1841 13380 13386
intro 13387
mp 1942 3158 3158
intro 13389
intro 13390
mp 1944 3158 13391
intro 13392
dne 13393
mp 1942 13388 13394
intro 13395
mp 1344 3158 3158
intro 13397
intro 13398
mp 1944 3158 13399
intro 13400
dne 13401
mp 1344 13396 13402
intro 13403
mp 1945 13404 3158
mp 12987 3158 13405
intro 13406
gen 13407
mp 1947 3158 13408
intro 13409
dne 13410
mp 12980 3158 13411
intro 13412
gen 13413
mp 1950 3158 13414
intro 13415
dne 13416
intro 13417
gen 13418
gen 13419
gen 13420
mp 2013 12979 13421
intro 13422
= 675 13074
imp 13424 89
all 13425
imp 13426 89
+ 13079 142
= 127 13428
imp 13429 89
all 13430
imp 13431 89
imp 13432 89
imp 13427 13433
imp 13434 89
= 7 13074
imp 13436 89
all 13437
imp 13438 89
+ 13079 5
= 127 13440
imp 13441 89
all 13442
imp 13443 89
imp 13444 89
imp 13439 13445
imp 13446 89
imp 13447 6336
imp 13435 13448
* 51 127
s 13450
= 184 13451
imp 13452 89
all 13453
imp 13454 89
* 1 13451
+ 13456 17
= 142 13457
imp 13458 89
all 13459
imp 13460 89
imp 13461 89
imp 13455 13462
imp 13463 89
= 7 13451
imp 13465 89
all 13466
imp 13467 89
+ 13456 5
= 142 13469
imp 13470 89
all 13471
imp 13472 89
imp 13473 89
imp 13468 13474
imp 13475 89
imp 13476 119
imp 13464 13477
all 13478
= 827 1542
imp 13480 89
all 13481
imp 13482 89
imp 13483 89
imp 1540 13484
imp 13485 89
= 827 1663
imp 13487 89
all 13488
imp 13489 89
imp 13490 89
imp 1662 13491
imp 13492 89
imp 13493 119
imp 13486 13494
all 13495
all 13496
all 13497
spec 1676 5 3158
spec 13498 1 13499
spec 1674 0 13500
spec 13479 17 13501
spec 13449 51 13502
mp 1912 13503 3158
mp 1344 13504 3158
intro 13505
mp 1912 3158 3158
intro 13507
intro 13508
mp 1914 3158 13509
intro 13510
dne 13511
mp 1912 13506 13512
intro 13513
mp 1900 3158 3158
intro 13515
intro 13516
mp 1914 3158 13517
intro 13518
dne 13519
mp 1900 13514 13520
intro 13521
mp 1915 3158 3158
intro 13523
intro 13524
mp 1917 3158 13525
intro 13526
dne 13527
mp 1915 13522 13528
intro 13529
mp 1917 3158 13399
intro 13531
dne 13532
mp 1344 13530 13533
intro 13534
mp 1918 13535 3158
mp 2212 3158 13536
intro 13537
gen 13538
mp 1920 3158 13539
intro 13540
dne 13541
mp 1125 3158 13542
intro 13543
gen 13544
mp 1923 3158 13545
intro 13546
dne 13547
intro 13548
gen 13549
gen 13550
mp 1927 13423 13551
intro 13552
imp 1951 89
all 13554
imp 13555 89
imp 1879 13556
all 13557
imp 1924 89
all 13559
imp 13560 89
ind 1879
spec 13559 51 3158
mp 1398 13563 11206
intro 13564
mp 13561 13562 13565
imp 12610 89
all 13567
imp 13568 89
spec 13567 7937 3158
= 11038 12043
imp 13571 89
all 13572
imp 13573 89
+ 12048 11036
= 17 13575
imp 13576 89
all 13577
imp 13578 89
imp 13579 89
imp 13574 13580
imp 13581 89
imp 13582 89
imp 12575 13583
imp 13584 89
imp 13585 89
imp 1344 13586
imp 13587 89
imp 13588 89
all 13589
imp 13590 89
imp 13591 89
all 13592
imp 13593 89
imp 2001 13594
spec 11094 5 11095
spec 13595 1 13596
mp 1833 13597 3158
mp 1872 13570 13598
intro 13599
mp 13569 3158 13600
intro 13601
gen 13602
mp 1878 3158 13603
intro 13604
dne 13605
intro 13606
gen 13607
mp 13558 13566 13608
gen 13609
mp 1881 13553 13610
intro 13611
* 142 827
s 13613
+ 13614 1
= 13615 12043
imp 13616 89
all 13617
imp 13618 89
+ 12048 13613
= 17 13620
imp 13621 89
all 13622
imp 13623 89
imp 13624 89
imp 13619 13625
imp 13626 89
imp 13627 89
imp 12575 13628
imp 13629 89
imp 13630 89
imp 1344 13631
imp 13632 89
imp 13633 89
all 13634
imp 13635 89
imp 13636 89
all 13637
imp 13638 89
* 547 1590
s 13640
+ 13641 1
= 13642 12687
imp 13643 89
all 13644
imp 13645 89
+ 12692 13640
= 17 13647
imp 13648 89
all 13649
imp 13650 89
imp 13651 89
imp 13646 13652
imp 13653 89
imp 13654 89
imp 12685 13655
imp 13656 89
imp 13657 89
imp 1344 13658
imp 13659 89
imp 13660 89
all 13661
imp 13662 89
imp 13663 89
all 13664
imp 13665 89
imp 2473 1363
imp 12682 13667
all 13668
all 13669
imp 13670 89
imp 13654 13671
imp 13672 89
imp 13673 89
all 13674
imp 13675 89
imp 13676 89
all 13677
imp 1599 1363
imp 12804 13679
all 13680
all 13681
imp 13682 89
imp 12822 13683
imp 13684 89
imp 13685 89
all 13686
imp 13687 89
imp 13688 89
all 13689
imp 13690 89
= 1768 1737
imp 13692 89
all 13693
imp 13694 89
imp 13695 89
imp 1734 13696
imp 13697 89
imp 13698 1363
imp 1728 13699
all 13700
all 13701
imp 13702 89
imp 1724 13703
imp 13704 89
imp 13705 89
all 13706
imp 13707 89
imp 13708 89
all 13709
imp 13710 89
all 13711
all 13712
spec 1760 5 3158
spec 13713 1 13714
spec 1758 410 13715
spec 13691 846 13716
* 827 1735
s 13718
+ 13719 1
= 13720 12809
imp 13721 89
all 13722
imp 13723 89
+ 12814 13718
= 17 13725
imp 13726 89
all 13727
imp 13728 89
imp 13729 89
imp 13724 13730
imp 13731 89
imp 13732 89
imp 12807 13733
imp 13734 89
imp 13735 89
imp 1344 13736
imp 13737 89
imp 13738 89
all 13739
imp 13740 89
imp 13741 89
all 13742
imp 13743 89
s 2340
= 184 13745
imp 13746 89
all 13747
imp 13748 89
imp 13749 10964
all 13750
all 13751
* 1590 1768
s 13753
+ 13754 1
* 8819 5
s 13756
= 13755 13757
imp 13758 89
all 13759
imp 13760 89
* 1 13757
+ 13762 13753
= 17 13763
imp 13764 89
all 13765
imp 13766 89
imp 13767 89
imp 13761 13768
imp 13769 89
imp 13770 89
imp 13752 13771
imp 13772 89
imp 13773 89
imp 1344 13774
imp 13775 89
imp 13776 89
all 13777
imp 13778 89
imp 13779 89
all 13780
imp 13781 89
= 127 1337
imp 13783 89
all 13784
imp 13785 89
imp 13786 89
imp 1335 13787
imp 13788 89
= 547 10722
imp 13790 89
all 13791
imp 13792 89
imp 13793 89
imp 10721 13794
imp 13795 89
imp 13011 13796
imp 12804 13797
all 13798
all 13799
= 127 13725
imp 13801 89
all 13802
imp 13803 89
imp 13804 89
imp 13724 13805
imp 13806 89
imp 13807 89
imp 13800 13808
imp 13809 89
imp 13810 89
imp 13789 13811
imp 13812 89
imp 13813 89
all 13814
imp 13815 89
spec 13780 5 3158
spec 13814 1 3158
= 287 13451
imp 13819 89
all 13820
imp 13821 89
+ 13456 51
= 142 13823
imp 13824 89
all 13825
imp 13826 89
imp 13827 89
imp 13822 13828
imp 13829 89
= 252 1834
imp 13831 89
all 13832
imp 13833 89
= 252 7196
imp 13835 89
all 13836
imp 13837 89
= 7 2301
imp 13839 89
all 13840
imp 13841 89
+ 2306 5
= 547 13843
imp 13844 89
all 13845
imp 13846 89
imp 13847 89
imp 13842 13848
imp 13849 89
imp 13850 13447
imp 13838 13851
spec 13669 0 3158
spec 13852 51 13853
spec 408 547 3158
mp 13834 13854 13855
mp 13830 13856 3158
mp 1344 3158 13857
= 5 1590
imp 13859 89
* 1367 547
s 13861
= 2046 13862
imp 13863 89
all 13864
imp 13865 89
* 1 13862
+ 13867 2044
= 827 13868
imp 13869 89
all 13870
imp 13871 89
imp 13872 89
imp 13866 13873
imp 13874 89
+ 1367 1
= 13876 7262
imp 13877 89
all 13878
imp 13879 89
= 1107 9786
imp 13881 89
all 13882
imp 13883 89
* 1106 827
s 13885
= 7 13886
imp 13887 89
all 13888
imp 13889 89
* 1 13886
+ 13891 5
= 1590 13892
imp 13893 89
all 13894
imp 13895 89
imp 13896 89
imp 13890 13897
imp 13898 89
* 1106 142
s 13900
= 7 13901
imp 13902 89
all 13903
imp 13904 89
* 1 13901
+ 13906 5
= 547 13907
imp 13908 89
all 13909
imp 13910 89
imp 13911 89
imp 13905 13912
imp 13913 89
imp 13899 13914
imp 13884 13915
* 1 1735
imp 1744 2473
imp 13749 13918
all 13919
spec 13920 6 3158
spec 13916 13917 13921
= 1107 6
imp 13923 89
all 13924
imp 13925 89
imp 5998 13926
spec 190 6 3158
spec 13927 1590 13928
mp 2124 13929 3158
mp 13880 13922 13930
= 10717 13886
imp 13932 89
all 13933
imp 13934 89
+ 13891 10715
= 1590 13936
imp 13937 89
all 13938
imp 13939 89
imp 13940 89
imp 13935 13941
imp 13942 89
imp 2500 13943
imp 5300 13944
= 10951 8622
imp 13946 89
all 13947
imp 13948 89
+ 8627 10949
= 1735 13950
imp 13951 89
all 13952
imp 13953 89
imp 13954 89
imp 13949 13955
imp 13956 89
imp 1744 13957
imp 11322 13958
all 13959
spec 13960 5 3158
spec 13945 1 13961
mp 2124 13962 3158
all 13920
s 2381
= 184 13965
imp 13966 89
all 13967
imp 13968 89
imp 13969 1778
all 13970
all 13971
= 696 9786
imp 13973 89
all 13974
imp 13975 89
imp 1670 2500
imp 13976 13977
imp 13972 13978
s 2388
= 184 13980
imp 13981 89
all 13982
imp 13983 89
imp 7174 1744
imp 13984 13985
all 13986
all 13987
imp 2473 1744
imp 13749 13989
imp 13988 13990
all 13991
imp 7100 1777
imp 1583 13993
all 13994
all 13995
imp 1599 1777
imp 1785 13997
imp 13996 13998
all 13999
all 14000
= 2340 1592
imp 14002 89
all 14003
imp 14004 89
imp 14005 89
imp 1589 14006
imp 14007 89
imp 8724 14008
imp 1583 14009
all 14010
all 14011
= 1735 1689
imp 14013 89
all 14014
imp 14015 89
imp 14016 89
imp 1687 14017
imp 14018 89
imp 14019 7174
imp 1785 14020
imp 14012 14021
all 14022
all 14023
all 14024
imp 9125 1599
imp 1583 14026
all 14027
all 14028
imp 1792 7100
imp 1785 14030
imp 14029 14031
all 14032
all 14033
all 14034
all 14035
= 7525 1770
imp 14037 89
all 14038
imp 14039 89
imp 14040 89
imp 1767 14041
imp 14042 89
imp 14043 1599
imp 1583 14044
all 14045
all 14046
= 2388 1592
imp 14048 89
all 14049
imp 14050 89
imp 14051 89
imp 1589 14052
imp 14053 89
imp 1792 14054
imp 1785 14055
imp 14047 14056
all 14057
all 14058
all 14059
all 14060
all 14061
spec 1801 547 3158
spec 14062 142 14063
spec 14036 127 14064
spec 14025 17 14065
spec 14001 7196 14066
spec 13992 5 14067
spec 13979 1 14068
mp 13964 14069 3158
mp 12682 14070 3158
mp 1363 14071 3158
mp 2473 13963 14072
mp 13875 13931 14073
intro 14074
= 25 1735
imp 14076 89
all 14077
imp 14078 89
imp 718 5998
imp 136 14080
spec 225 5 3158
spec 14081 1590 14082
= 696 6
imp 14084 89
all 14085
imp 14086 89
imp 14087 136
spec 323 5 3158
spec 14088 1590 14089
mp 12682 14090 3158
mp 14079 14083 14091
mp 13860 14092 3158
mp 2124 14075 14093
mp 2058 3158 14094
intro 14095
* 17 2340
s 14097
+ 14098 1
s 6
* 14100 142
s 14101
= 14099 14102
imp 14103 89
all 14104
imp 14105 89
* 1 14102
+ 14107 14097
= 547 14108
imp 14109 89
all 14110
imp 14111 89
imp 14112 89
imp 14106 14113
imp 14114 89
subst 472 5 1590 3158 5866
* 9787 142
s 14117
= 10717 14118
imp 14119 89
all 14120
imp 14121 89
* 1 14118
+ 14123 10715
= 547 14124
imp 14125 89
all 14126
imp 14127 89
imp 14128 89
imp 14122 14129
imp 14130 89
* 7262 127
s 14132
= 7 14133
imp 14134 89
all 14135
imp 14136 89
* 1 14133
+ 14138 5
= 142 14139
imp 14140 89
all 14141
imp 14142 89
imp 14143 89
imp 14137 14144
imp 14145 89
= 7197 14133
imp 14147 89
all 14148
imp 14149 89
+ 14138 1590
= 142 14151
imp 14152 89
all 14153
imp 14154 89
imp 14155 89
imp 14150 14156
imp 14157 89
* 9786 142
s 14159
= 7263 14160
imp 14161 89
all 14162
imp 14163 89
* 1 14160
+ 14165 1735
= 547 14166
imp 14167 89
all 14168
imp 14169 89
imp 14170 89
imp 14164 14171
imp 14172 89
= 7 14160
imp 14174 89
all 14175
imp 14176 89
+ 14165 5
= 547 14178
imp 14179 89
all 14180
imp 14181 89
imp 14182 89
imp 14177 14183
imp 14184 89
= 1590 1
imp 14185 14186
imp 14173 14187
* 13745 547
s 14189
= 184 14190
imp 14191 89
all 14192
imp 14193 89
* 1 14190
+ 14195 17
= 827 14196
imp 14197 89
all 14198
imp 14199 89
imp 14200 89
imp 14194 14201
imp 14202 89
= 7 14190
imp 14204 89
all 14205
imp 14206 89
+ 14195 5
= 827 14208
imp 14209 89
all 14210
imp 14211 89
imp 14212 89
imp 14207 14213
imp 14214 89
imp 14215 119
imp 14203 14216
all 14217
imp 2500 119
imp 2329 14219
all 14220
all 14221
= 1735 1542
imp 14223 89
all 14224
imp 14225 89
imp 14226 89
imp 1540 14227
imp 14228 89
= 1735 1663
imp 14230 89
all 14231
imp 14232 89
imp 14233 89
imp 1662 14234
imp 14235 89
imp 14236 119
imp 14229 14237
all 14238
all 14239
all 14240
spec 1676 127 3158
spec 14241 17 14242
spec 14222 1590 14243
spec 14218 827 14244
spec 14188 1 14245
* 7262 547
s 14247
= 7197 14248
imp 14249 89
all 14250
imp 14251 89
* 1 14248
+ 14253 1590
= 827 14254
imp 14255 89
all 14256
imp 14257 89
imp 14258 89
imp 14252 14259
imp 14260 89
= 7263 7262
imp 14262 89
all 14263
imp 14264 89
+ 9786 1
= 14266 9786
imp 14267 89
all 14268
imp 14269 89
* 9786 827
s 14271
= 7 14272
imp 14273 89
all 14274
imp 14275 89
* 1 14272
+ 14277 5
= 1590 14278
imp 14279 89
all 14280
imp 14281 89
imp 14282 89
imp 14276 14283
imp 14284 89
imp 14285 14185
imp 14270 14286
spec 13920 1590 3158
spec 14287 827 14288
spec 107 7196 3158
mp 14265 14289 14290
mp 14261 14291 3158
mp 14158 14246 14292
= 184 1505
imp 14294 89
all 14295
imp 14296 89
* 1 1505
+ 14298 17
= 547 14299
imp 14300 89
all 14301
imp 14302 89
imp 14303 89
imp 14297 14304
imp 14305 89
subst 14306 5 1590 3158 3158
mp 14146 14293 14307
subst 14131 827 1 14308 3158
subst 14115 1590 5 14116 14309
mp 2058 3158 14310
intro 14311
mp 13860 14096 14312
intro 14313
dne 14314
intro 14315
intro 14316
gen 14317
gen 14318
mp 12685 3158 14319
mp 13654 14320 3158
intro 14321
mp 13657 13858 14322
intro 14323
mp 13660 13818 14324
intro 14325
mp 13816 13817 14326
intro 14327
intro 14328
mp 13670 3158 3158
intro 14330
intro 14331
mp 13672 3158 14332
intro 14333
dne 14334
mp 13670 14329 14335
intro 14336
mp 13654 3158 3158
intro 14338
intro 14339
mp 13672 3158 14340
intro 14341
dne 14342
mp 13654 14337 14343
intro 14344
mp 13673 14345 3158
mp 13782 3158 14346
intro 14347
gen 14348
mp 13675 3158 14349
intro 14350
dne 14351
mp 13744 3158 14352
intro 14353
gen 14354
mp 13678 13717 14355
intro 14356
dne 14357
intro 14358
mp 1724 3158 3158
intro 14360
intro 14361
mp 1823 3158 14362
intro 14363
dne 14364
mp 1724 14359 14365
intro 14366
mp 1821 3158 3158
intro 14368
intro 14369
mp 1823 3158 14370
intro 14371
dne 14372
mp 1821 14367 14373
intro 14374
mp 1824 3158 3158
intro 14376
intro 14377
mp 1826 3158 14378
intro 14379
dne 14380
mp 1824 14375 14381
intro 14382
mp 1826 3158 13399
intro 14384
dne 14385
mp 1344 14383 14386
intro 14387
mp 1827 14388 3158
mp 13666 3158 14389
intro 14390
gen 14391
mp 1829 3158 14392
intro 14393
dne 14394
mp 13639 3158 14395
intro 14396
gen 14397
mp 1832 3158 14398
intro 14399
dne 14400
intro 14401
gen 14402
gen 14403
gen 14404
mp 1876 13612 14405
intro 14406
imp 2364 89
all 14408
imp 1777 89
all 14410
imp 14411 89
= 2340 1356
imp 14413 89
all 14414
imp 14415 89
imp 14416 89
imp 1354 14417
imp 14418 89
imp 14419 89
all 14420
imp 14421 89
all 14422
spec 1444 827 3158
spec 14423 547 14424
spec 14412 5 14425
= 184 2351
imp 14427 89
all 14428
imp 14429 89
+ 2356 17
= 1735 14431
imp 14432 89
all 14433
imp 14434 89
imp 14435 89
imp 14430 14436
imp 14437 89
* 674 827
s 14439
= 184 14440
imp 14441 89
all 14442
imp 14443 89
* 1 14440
+ 14445 17
= 1590 14446
imp 14447 89
all 14448
imp 14449 89
imp 14450 89
imp 14444 14451
imp 14452 89
= 7 14440
imp 14454 89
all 14455
imp 14456 89
+ 14445 5
= 1590 14458
imp 14459 89
all 14460
imp 14461 89
imp 14462 89
imp 14457 14463
imp 14464 89
imp 14465 119
imp 14453 14466
* 676 1590
s 14468
= 184 14469
imp 14470 89
all 14471
imp 14472 89
* 1 14469
+ 14474 17
= 1735 14475
imp 14476 89
all 14477
imp 14478 89
imp 14479 89
imp 14473 14480
imp 14481 89
= 7 14469
imp 14483 89
all 14484
imp 14485 89
+ 14474 5
= 1735 14487
imp 14488 89
all 14489
imp 14490 89
imp 14491 89
imp 14486 14492
imp 14493 89
imp 14494 119
imp 14482 14495
all 14496
= 7 2475
imp 14498 89
all 14499
imp 14500 89
+ 2480 5
= 1768 14502
imp 14503 89
all 14504
imp 14505 89
imp 14506 89
imp 14501 14507
imp 14508 89
imp 14509 119
imp 2488 14510
all 14511
all 14512
= 2340 1542
imp 14514 89
all 14515
imp 14516 89
imp 14517 89
imp 1540 14518
imp 14519 89
= 2340 1663
imp 14521 89
all 14522
imp 14523 89
imp 14524 89
imp 1662 14525
imp 14526 89
imp 14527 119
imp 14520 14528
all 14529
all 14530
all 14531
spec 1676 547 3158
spec 14532 142 14533
spec 14513 17 14534
spec 14497 1 14535
spec 14467 5 14536
imp 7157 14465
imp 5221 14538
imp 1728 13985
all 14540
spec 14541 17 3158
spec 14539 1 14542
mp 4894 14543 3158
mp 2364 14544 3158
mp 13130 14537 14545
mp 13287 14546 3158
subst 7157 1 5 14547 3158
mp 14438 3158 14548
intro 14549
gen 14550
mp 14409 14426 14551
intro 14552
dne 14553
intro 14554
intro 14555
intro 14556
gen 14557
gen 14558
gen 14559
gen 14560
gen 14561
gen 14562
gen 14563
mp 1802 14407 14564
intro 14565
imp 1464 295
imp 256 14567
all 14568
= 6230 5
imp 14570 89
all 14571
imp 14572 89
imp 14573 89
imp 14569 14574
imp 14575 89
imp 14576 89
imp 256 14577
imp 14578 89
imp 14579 89
all 14580
+ 827 127
+ 14582 1
= 14583 5
imp 14584 89
all 14585
imp 14586 89
imp 14587 89
imp 1414 14588
imp 14589 89
imp 14590 89
imp 256 14591
imp 14592 89
imp 14593 89
all 14594
imp 14595 89
spec 1424 128 3158
spec 14596 5 14597
imp 1777 1363
imp 1955 14599
all 14600
all 14601
imp 14602 89
imp 2025 14603
imp 14604 89
imp 14605 89
all 14606
imp 14607 89
imp 14608 89
all 14609
imp 14610 89
imp 1744 1696
imp 1728 14612
all 14613
all 14614
imp 14615 89
all 14616
= 8 547
imp 14618 89
all 14619
imp 14620 89
imp 14621 295
imp 256 14622
all 14623
imp 1777 1696
imp 1955 14625
all 14626
all 14627
imp 14628 89
all 14629
imp 14630 89
imp 7316 14631
imp 14624 14632
imp 256 14633
imp 7174 1696
imp 1583 14635
all 14636
all 14637
imp 14638 89
all 14639
imp 14640 89
imp 9151 14641
imp 1414 14642
imp 256 14643
all 14644
= 2381 1592
imp 14646 89
all 14647
imp 14648 89
imp 14649 89
imp 1589 14650
imp 14651 89
imp 14652 1696
imp 1583 14653
all 14654
all 14655
imp 14656 89
all 14657
imp 14658 89
imp 9162 14659
imp 1414 14660
imp 256 14661
all 14662
all 14663
spec 1709 142 3158
spec 14664 127 14665
spec 14645 17 14666
spec 14634 1 14667
mp 256 14668 3158
mp 14569 14669 3158
= 3896 3498
imp 14671 89
all 14672
imp 14673 89
= 6238 14582
imp 14675 89
all 14676
imp 14677 89
imp 14587 7316
imp 14678 14679
= 9139 17
imp 14681 89
all 14682
imp 14683 89
imp 123 9151
imp 14684 14685
all 14686
spec 140 142 3158
spec 14687 3816 14688
spec 14680 1 14689
= 3816 3816
spec 14672 5 3158
refl 3816
law 14693
mp 14691 14692 14694
intro 14695
mp 14674 14690 14696
mp 14573 14697 3158
mp 6219 14670 14698
= 5227 2129
imp 14700 89
all 14701
imp 14702 89
+ 2134 547
= 17 14704
imp 14705 89
all 14706
imp 14707 89
imp 14708 89
imp 14703 14709
imp 14710 89
imp 7174 1363
imp 2124 14712
all 14713
all 14714
imp 14715 89
imp 14711 14716
imp 14717 89
imp 14718 89
all 14719
imp 14720 89
imp 14721 89
all 14722
imp 14723 89
* 676 127
s 14725
= 675 14726
imp 14727 89
all 14728
imp 14729 89
* 1 14726
+ 14731 142
= 5 14732
imp 14733 89
all 14734
imp 14735 89
imp 14736 89
imp 14730 14737
imp 14738 89
= 142 2466
imp 14740 89
all 14741
imp 14742 89
imp 14743 89
imp 2464 14744
imp 14745 89
= 127 2466
imp 14747 89
all 14748
imp 14749 89
imp 14750 89
imp 2464 14751
imp 14752 89
imp 14746 14753
imp 1955 14754
all 14755
all 14756
imp 14757 89
imp 14739 14758
imp 14759 89
imp 14760 89
all 14761
imp 14621 303
imp 256 14763
all 14764
= 8 827
imp 14766 89
all 14767
imp 14768 89
imp 14769 498
imp 256 14770
all 14771
* 1834 142
s 14773
= 184 14774
imp 14775 89
all 14776
imp 14777 89
* 1 14774
+ 14779 17
= 5 14780
imp 14781 89
all 14782
imp 14783 89
imp 14784 89
imp 14778 14785
imp 14786 89
= 547 1592
imp 14788 89
all 14789
imp 14790 89
imp 14791 89
imp 1589 14792
imp 14793 89
imp 14794 1606
imp 2124 14795
all 14796
all 14797
imp 14798 89
imp 14787 14799
imp 14800 89
imp 14801 89
all 14802
imp 14803 89
imp 1411 14804
imp 14772 14805
imp 453 14806
imp 1411 621
imp 256 14808
all 14809
= 5 13280
imp 14811 89
all 14812
imp 14813 89
imp 14814 89
imp 13279 14815
imp 14816 89
= 827 1737
imp 14818 89
all 14819
imp 14820 89
imp 14821 89
imp 1734 14822
imp 14823 89
= 127 1737
imp 14825 89
all 14826
imp 14827 89
imp 14828 89
imp 1734 14829
imp 14830 89
imp 14824 14831
imp 1583 14832
all 14833
all 14834
imp 14835 89
imp 14817 14836
imp 14837 89
imp 14838 89
all 14839
imp 14840 89
imp 1464 14841
imp 14810 14842
imp 760 14843
all 14844
spec 1622 1 3158
spec 1621 5 14846
spec 14845 127 14847
spec 14807 17 14848
mp 477 14849 3158
mp 14765 14850 3158
= 14583 17
imp 14852 89
all 14853
imp 14854 89
= 128 14582
imp 14856 89
all 14857
imp 14858 89
+ 1590 142
= 143 14860
imp 14861 89
all 14862
imp 14863 89
+ 14860 1
= 14865 5
imp 14866 89
all 14867
imp 14868 89
imp 14869 1681
imp 14864 14870
= 3896 17
imp 14872 89
all 14873
imp 14874 89
imp 123 6219
imp 14875 14876
all 14877
spec 140 17 3158
spec 14878 3498 14879
spec 14871 5 14880
= 6112 3498
spec 14857 547 3158
spec 6013 547 6014
mp 14882 14883 14884
intro 14885
mp 14859 14881 14886
mp 14855 14887 3158
mp 132 14851 14888
= 5249 11267
imp 14890 89
all 14891
imp 14892 89
+ 11272 827
= 17 14894
imp 14895 89
all 14896
imp 14897 89
imp 14898 89
imp 14893 14899
imp 14900 89
imp 7100 1363
imp 7815 14902
all 14903
all 14904
imp 14905 89
imp 14901 14906
imp 14907 89
imp 14908 89
all 14909
imp 14910 89
imp 14911 89
all 14912
imp 14913 89
spec 14912 1 3158
imp 1777 14753
imp 1955 14916
all 14917
all 14918
imp 14919 89
imp 14739 14920
imp 14921 89
spec 14719 17 3158
mp 14739 3158 3158
= 547 2493
imp 14925 89
all 14926
imp 14927 89
imp 14928 89
imp 2492 14929
imp 14930 89
= 142 2493
imp 14932 89
all 14933
imp 14934 89
imp 14935 89
imp 2492 14936
imp 14937 89
imp 14931 14938
imp 5275 14939
= 547 1737
imp 14941 89
all 14942
imp 14943 89
imp 14944 89
imp 1734 14945
imp 14946 89
imp 14824 14947
imp 7815 14948
all 14949
spec 14950 5 3158
spec 14940 1 14951
mp 1955 14952 3158
imp 7083 14931
imp 5275 14954
imp 7100 14824
imp 7815 14956
all 14957
spec 14958 5 3158
spec 14955 1 14959
mp 1955 14960 3158
mp 1777 14961 3158
mp 14746 14953 14962
intro 14963
intro 14964
gen 14965
gen 14966
mp 14919 14924 14967
intro 14968
mp 14922 14923 14969
intro 14970
mp 14721 14915 14971
intro 14972
intro 14973
mp 14757 3158 3158
intro 14975
intro 14976
mp 14759 3158 14977
intro 14978
dne 14979
mp 14757 14974 14980
intro 14981
intro 14924
intro 14983
mp 14759 3158 14984
intro 14985
dne 14986
mp 14739 14982 14987
intro 14988
mp 14760 14989 3158
mp 14914 3158 14990
intro 14991
gen 14992
mp 14762 14889 14993
intro 14994
dne 14995
mp 14724 3158 14996
intro 14997
gen 14998
mp 14617 14699 14999
intro 15000
dne 15001
intro 15002
mp 14573 3158 3158
intro 15004
intro 15005
mp 14575 3158 15006
intro 15007
dne 15008
mp 14573 15003 15009
intro 15010
mp 14569 3158 3158
intro 15012
intro 15013
mp 14575 3158 15014
intro 15015
dne 15016
mp 14569 15011 15017
intro 15018
mp 14576 3158 3158
intro 15020
intro 15021
mp 14578 3158 15022
intro 15023
dne 15024
mp 14576 15019 15025
intro 15026
mp 256 3158 3158
intro 15028
intro 15029
mp 14578 3158 15030
intro 15031
dne 15032
mp 256 15027 15033
intro 15034
mp 14579 15035 3158
mp 14611 3158 15036
intro 15037
gen 15038
mp 14581 14598 15039
intro 15040
dne 15041
gen 15042
gen 15043
gen 15044
gen 15045
mp 1761 14566 15046
intro 15047
imp 1744 14753
imp 764 15049
all 15050
all 15051
imp 15052 89
all 15053
imp 15054 89
imp 1411 15055
all 15056
spec 15056 5 3158
mp 8614 15058 8616
intro 15059
imp 8639 15049
all 15061
all 15062
imp 15063 89
all 15064
imp 15065 89
imp 432 15066
imp 15056 15067
all 15068
imp 1348 1697
all 15070
all 15071
imp 15072 89
all 15073
imp 15074 89
imp 8651 15075
ind 15056
= 0 1356
imp 15078 89
all 15079
imp 15080 89
imp 15081 89
imp 1354 15082
imp 15083 89
imp 2473 15084
imp 1348 15085
all 15086
all 15087
spec 15073 0 3158
mp 15088 15089 8688
intro 15090
intro 15091
mp 15076 15077 15092
mp 1411 3158 3158
= 184 676
imp 15095 89
all 15096
imp 15097 89
imp 1777 1606
imp 15098 15099
all 15100
all 15101
imp 15102 89
all 15103
imp 15104 89
imp 2500 89
all 15106
imp 1744 89
all 15108
imp 15109 89
= 1768 1356
imp 15111 89
all 15112
imp 15113 89
imp 15114 89
imp 1354 15115
imp 15116 89
imp 15117 89
all 15118
imp 15119 89
all 15120
spec 1444 547 3158
spec 15121 142 15122
spec 15110 5 15123
imp 7174 14831
imp 1838 15125
all 15126
all 15127
imp 15128 89
all 15129
imp 15130 89
= 184 9369
imp 15132 89
all 15133
imp 15134 89
+ 9374 17
= 5 15136
imp 15137 89
all 15138
imp 15139 89
imp 15140 89
imp 15135 15141
imp 15142 89
imp 14947 14831
imp 1728 15144
all 15145
all 15146
imp 15147 89
imp 15143 15148
imp 15149 89
imp 15150 89
all 15151
imp 14621 831
imp 256 15153
all 15154
= 184 9401
imp 15156 89
all 15157
imp 15158 89
+ 9406 17
= 5 15160
imp 15161 89
all 15162
imp 15163 89
imp 15164 89
imp 15159 15165
imp 15166 89
= 827 1770
imp 15168 89
all 15169
imp 15170 89
imp 15171 89
imp 1767 15172
imp 15173 89
= 127 1770
imp 15175 89
all 15176
imp 15177 89
imp 15178 89
imp 1767 15179
imp 15180 89
imp 15174 15181
imp 1955 15182
all 15183
all 15184
imp 15185 89
imp 15167 15186
imp 15187 89
imp 15188 89
all 15189
imp 15190 89
imp 14621 15191
imp 15155 15192
imp 2876 15193
imp 1411 7345
imp 256 15195
all 15196
= 5 14431
imp 15198 89
all 15199
imp 15200 89
imp 15201 89
imp 14430 15202
imp 15203 89
= 1590 7167
imp 15205 89
all 15206
imp 15207 89
imp 15208 89
imp 7165 15209
imp 15210 89
= 127 7167
imp 15212 89
all 15213
imp 15214 89
imp 15215 89
imp 7165 15216
imp 15217 89
imp 15211 15218
imp 1583 15219
all 15220
all 15221
imp 15222 89
imp 15204 15223
imp 15224 89
imp 15225 89
all 15226
imp 15227 89
imp 14769 15228
imp 15197 15229
imp 4971 15230
all 15231
= 1735 1592
imp 15233 89
all 15234
imp 15235 89
imp 15236 89
imp 1589 15237
imp 15238 89
imp 15239 1606
imp 1583 15240
all 15241
all 15242
imp 15243 89
imp 1579 15244
imp 15245 89
imp 15246 89
all 15247
imp 15248 89
imp 1411 15249
imp 1572 15250
imp 453 15251
all 15252
all 15253
spec 1622 5 3158
spec 15254 127 15255
spec 15232 17 15256
spec 15194 1 15257
mp 760 15258 3158
= 8 1590
imp 15260 89
all 15261
imp 15262 89
imp 15263 831
imp 256 15264
spec 15265 1 3158
mp 256 15266 3158
= 25 547
imp 15268 89
all 15269
imp 15270 89
imp 6219 123
imp 15271 15272
spec 140 1 3158
spec 139 127 15274
spec 15273 547 15275
mp 1464 15276 3158
mp 9180 15277 3158
mp 14769 15267 15278
intro 15279
intro 15280
gen 15281
mp 1467 15259 15282
= 9139 142
imp 15284 89
all 15285
imp 15286 89
imp 9162 123
imp 14079 15288
spec 139 827 15274
spec 15289 127 15290
= 8 1735
imp 15292 89
all 15293
imp 15294 89
imp 6844 15295
= 8 1768
imp 15297 89
all 15298
imp 15299 89
imp 1777 15300
all 15301
= 8 2340
imp 15303 89
all 15304
imp 15305 89
imp 14419 15306
all 15307
all 15308
spec 1627 827 3158
spec 15309 547 15310
spec 15302 17 15311
spec 15296 1 15312
mp 2500 15313 3158
mp 15263 15291 15314
mp 15287 15315 3158
mp 1464 15283 15316
imp 7100 15181
imp 12038 15318
all 15319
all 15320
imp 15321 89
all 15322
imp 15323 89
spec 15322 1 3158
imp 4923 89
= 696 1590
imp 15327 89
all 15328
imp 15329 89
= 827 14502
imp 15331 89
all 15332
imp 15333 89
imp 15334 89
imp 14501 15335
imp 15336 89
= 142 14502
imp 15338 89
all 15339
imp 15340 89
imp 15341 89
imp 14501 15342
imp 15343 89
imp 15337 15344
imp 15330 15345
= 547 7167
imp 15347 89
all 15348
imp 15349 89
imp 15350 89
imp 7165 15351
imp 15352 89
imp 15211 15353
imp 2124 15354
all 15355
spec 15356 5 3158
spec 15346 1 15357
mp 1728 15358 3158
imp 7032 15337
imp 15330 15360
imp 8724 15211
imp 2124 15362
all 15363
spec 15364 5 3158
spec 15361 1 15365
mp 1728 15366 3158
mp 7174 15367 3158
mp 14947 15359 15368
intro 15369
= 25 827
imp 15371 89
all 15372
imp 15373 89
spec 14081 547 14082
spec 14088 547 14089
mp 1838 15376 3158
mp 15374 15375 15377
mp 15326 15378 3158
mp 1728 15370 15379
mp 14831 3158 15380
intro 15381
= 184 7123
imp 15383 89
all 15384
imp 15385 89
+ 7128 17
= 142 15387
imp 15388 89
all 15389
imp 15390 89
imp 15391 89
imp 15386 15392
imp 15393 89
subst 472 5 547 3158 5866
* 7196 1735
s 15396
= 7 15397
imp 15398 89
all 15399
imp 15400 89
* 1 15397
+ 15402 5
= 142 15403
imp 15404 89
all 15405
imp 15406 89
imp 15407 89
imp 15401 15408
imp 15409 89
= 675 8743
imp 15411 89
all 15412
imp 15413 89
+ 8748 142
= 2340 15415
imp 15416 89
all 15417
imp 15418 89
imp 15419 89
imp 15414 15420
imp 15421 89
= 5227 8945
imp 15423 89
all 15424
imp 15425 89
+ 8950 547
= 2381 15427
imp 15428 89
all 15429
imp 15430 89
imp 15431 89
imp 15426 15432
imp 15433 89
imp 8958 5243
imp 15434 15435
spec 9246 127 9284
spec 15436 1 15437
mp 15422 15438 3158
mp 8756 15439 3158
subst 15410 127 1 15440 3158
intro 15441
= 184 7265
imp 15443 89
all 15444
imp 15445 89
+ 7270 17
= 2381 15447
imp 15448 89
all 15449
imp 15450 89
imp 15451 89
imp 15446 15452
imp 15453 89
subst 7346 547 5 15395 7832
subst 15454 5 547 15455 3158
mp 8756 15442 15456
subst 15394 547 5 15395 15457
mp 14831 3158 15458
intro 15459
mp 15326 15382 15460
intro 15461
dne 15462
intro 15463
intro 15464
gen 15465
gen 15466
mp 15128 15325 15467
intro 15468
intro 15469
mp 15147 3158 3158
intro 15471
intro 15472
mp 15149 3158 15473
intro 15474
dne 15475
mp 15147 15470 15476
intro 15477
mp 15143 3158 3158
intro 15479
intro 15480
mp 15149 3158 15481
intro 15482
dne 15483
mp 15143 15478 15484
intro 15485
mp 15150 15486 3158
mp 15324 3158 15487
intro 15488
gen 15489
mp 15152 15317 15490
intro 15491
dne 15492
mp 15131 3158 15493
intro 15494
gen 15495
mp 15107 15124 15496
intro 15497
dne 15498
mp 15105 3158 15499
intro 15500
gen 15501
mp 15054 15094 15502
intro 15503
dne 15504
intro 15505
imp 201 123
imp 6144 15507
spec 139 208 15274
spec 15508 17 15509
spec 117 1 3158
mp 117 15510 15511
mp 432 15512 3158
mp 1411 15506 15513
intro 15514
intro 15515
gen 15516
mp 15069 15093 15517
mp 15057 15060 15518
intro 15519
intro 15520
intro 15521
gen 15522
gen 15523
gen 15524
gen 15525
mp 1710 15048 15526
intro 15527
+ 1550 5
= 15529 547
imp 15530 89
all 15531
imp 15532 89
imp 15533 89
imp 1662 15534
imp 15535 89
+ 1550 17
= 15537 547
imp 15538 89
all 15539
imp 15540 89
imp 15541 89
imp 1540 15542
imp 15543 89
= 696 9369
imp 15545 89
all 15546
imp 15547 89
* 9369 1
+ 15549 127
= 15550 827
imp 15551 89
all 15552
imp 15553 89
imp 15554 89
imp 15548 15555
imp 15556 89
+ 15549 5
= 15558 827
imp 15559 89
all 15560
imp 15561 89
imp 15562 89
imp 9373 15563
imp 15564 89
imp 15565 717
imp 15557 15566
* 9401 1
+ 15568 17
= 15569 1590
imp 15570 89
all 15571
imp 15572 89
imp 15573 89
imp 15159 15574
imp 15575 89
+ 15568 5
= 15577 1590
imp 15578 89
all 15579
imp 15580 89
imp 15581 89
imp 9405 15582
imp 15583 89
imp 15584 119
imp 15576 15585
all 15586
= 1633 1735
imp 15588 89
all 15589
imp 15590 89
imp 15591 89
imp 1632 15592
imp 15593 89
= 416 1735
imp 15595 89
all 15596
imp 15597 89
imp 15598 89
imp 414 15599
imp 15600 89
imp 15601 119
imp 15594 15602
all 15603
all 15604
spec 1652 142 3158
spec 15605 1349 15606
spec 15587 5 15607
spec 15567 1 15608
imp 9382 15565
* 1585 1
+ 15611 5
= 15612 1590
imp 15613 89
all 15614
imp 15615 89
imp 15616 89
imp 1589 15617
imp 15618 89
imp 1599 15619
all 15620
= 1735 1356
imp 15622 89
all 15623
imp 15624 89
imp 15625 89
imp 1354 15626
imp 15627 89
= 1427 1735
imp 15629 89
all 15630
imp 15631 89
imp 15632 89
imp 1354 15633
imp 15634 89
imp 15628 15635
all 15636
all 15637
spec 1657 142 3158
spec 15638 127 15639
spec 15621 17 15640
spec 15610 5 15641
mp 1549 15642 3158
mp 15544 15609 15643
spec 15610 1 15641
mp 1670 15645 3158
mp 15536 15644 15646
intro 15647
intro 15648
gen 15649
gen 15650
gen 15651
gen 15652
gen 15653
mp 1677 15528 15654
intro 15655
mp 1354 3158 3158
intro 15657
intro 15658
mp 1362 3158 15659
intro 15660
dne 15661
mp 1354 3158 15662
mp 1360 3158 3158
intro 15664
intro 15665
mp 1362 3158 15666
intro 15667
dne 15668
spec 15539 1 3158
* 1508 5
+ 15671 17
= 15672 1
refl 142
law 15674
subst 4701 142 1356 3158 15675
= 15672 42
= 1550 1541
spec 66 1350 3158
spec 15678 1 15679
refl 1427
law 15681
subst 15677 1426 1355 15680 15682
subst 15673 1356 142 15676 15683
mp 1428 15670 15684
intro 15685
mp 15541 3158 15686
intro 15687
gen 15688
mp 1359 15669 15689
intro 15690
dne 15691
mp 1431 15663 15692
intro 15693
intro 15694
gen 15695
gen 15696
gen 15697
gen 15698
mp 1658 15656 15699
intro 15700
imp 686 89
all 15702
+ 681 17
= 682 15704
= 3806 3866
imp 15706 9894
= 3897 13
= 547 5
imp 15708 15709
all 15710
spec 46 127 3158
spec 15711 17 15712
spec 15707 681 15713
+ 12988 142
= 15715 1
* 676 1
+ 15717 127
+ 12988 127
= 15718 15719
= 696 676
imp 15721 89
all 15722
imp 15723 89
+ 1975 127
= 15725 827
+ 15717 142
= 15727 827
imp 15728 219
imp 15726 15729
imp 9188 15730
= 5227 7196
imp 15732 89
all 15733
imp 15734 89
+ 2128 142
= 15736 1590
* 1834 1
+ 15738 547
= 15739 1590
imp 15740 219
imp 15737 15741
imp 15735 15742
all 15743
= 5249 7262
imp 15745 89
all 15746
imp 15747 89
+ 11266 547
= 15749 1735
* 7196 1
+ 15751 17
= 15752 1735
imp 15753 219
imp 15750 15754
imp 15748 15755
all 15756
all 15757
= 675 9786
imp 15759 89
all 15760
imp 15761 89
+ 11328 127
= 15763 1768
* 7262 1
+ 15765 17
= 15766 1768
imp 15767 219
imp 15764 15768
imp 15762 15769
all 15770
all 15771
all 15772
= 682 2340
= 685 2340
imp 15775 219
imp 15774 15776
imp 680 15777
all 15778
all 15779
all 15780
all 15781
spec 694 547 3158
spec 15782 142 15783
spec 15773 17 15784
spec 15758 127 15785
spec 15744 1 15786
spec 15731 5 15787
mp 15724 15788 3158
mp 686 15789 3158
mp 683 15790 3158
mp 123 5971 15791
= 5227 1834
imp 15793 89
all 15794
imp 15795 89
= 15715 827
= 15718 827
imp 15798 1411
imp 15797 15799
imp 15796 15800
= 5249 7196
imp 15802 89
all 15803
imp 15804 89
+ 2128 547
= 15806 1590
+ 15738 142
= 15808 1590
imp 15809 219
imp 15807 15810
imp 15805 15811
all 15812
= 7197 7262
imp 15814 89
all 15815
imp 15816 89
+ 11266 827
= 15818 1735
imp 15819 15754
imp 15817 15820
all 15821
all 15822
spec 15773 127 15784
spec 15823 17 15824
spec 15813 5 15825
spec 15801 1 15826
mp 680 15827 3158
mp 683 15828 3158
mp 686 15829 3158
mp 219 15792 15830
subst 472 5 1 15831 5866
subst 310 1 5 15832 4554
refl 15704
law 15834
subst 15720 5 1 15833 15835
= 1 15725
refl 685
law 15838
subst 15837 685 547 3158 15839
subst 7799 685 15704 15836 15840
subst 15716 547 15704 15841 3158
mp 15705 15714 15842
mp 5213 3158 15843
intro 15844
gen 15845
mp 15703 3158 15846
intro 15847
dne 15848
mp 37 3158 15849
intro 15850
gen 15851
mp 1636 3158 15852
intro 15853
dne 15854
intro 15855
mp 1644 3158 3158
intro 15857
intro 15858
mp 1646 3158 15859
intro 15860
dne 15861
mp 1644 15856 15862
intro 15863
mp 414 3158 3158
intro 15865
intro 15866
mp 1646 3158 15867
intro 15868
dne 15869
mp 414 15864 15870
intro 15871
mp 1647 15872 3158
intro 15873
mp 1637 3158 3158
intro 15875
intro 15876
mp 1639 3158 15877
intro 15878
dne 15879
mp 1637 15874 15880
intro 15881
mp 1632 3158 3158
intro 15883
intro 15884
mp 1639 3158 15885
intro 15886
dne 15887
mp 1632 15882 15888
intro 15889
mp 1640 15890 3158
intro 15891
intro 15892
gen 15893
gen 15894
gen 15895
gen 15896
mp 1653 15701 15897
intro 15898
+ 5 1355
= 15900 142
spec 15269 1355 3158
* 5 1508
+ 17 15903
= 15904 1
spec 3230 1355 3231
subst 15905 1356 142 15676 15906
mp 15901 15902 15907
intro 15908
mp 15271 3158 15909
intro 15910
gen 15911
mp 1359 15669 15912
intro 15913
dne 15914
intro 15915
gen 15916
gen 15917
gen 15918
gen 15919
mp 1628 15899 15920
intro 15921
* 2670 1
* 9369 17
s 15924
= 15923 15925
imp 15926 89
all 15927
imp 15928 89
imp 345 15929
all 15930
imp 15931 89
all 15932
imp 219 621
imp 256 15934
all 15935
* 6846 1
* 2316 17
s 15938
= 15937 15939
imp 15940 89
all 15941
imp 15942 89
imp 432 15943
all 15944
imp 15945 89
all 15946
imp 15947 89
imp 15936 15948
imp 760 15949
spec 1522 17 3158
spec 15950 5 15951
mp 453 15952 3158
mp 1572 15953 3158
+ 9374 127
= 5 15955
imp 15956 89
all 15957
imp 15958 89
imp 15959 89
imp 15548 15960
imp 15961 89
imp 1744 14831
imp 1728 15963
all 15964
all 15965
imp 15966 89
imp 15962 15967
imp 15968 89
imp 15969 89
all 15970
imp 15971 89
s 15671
* 1507 547
+ 15974 17
* 15973 15975
+ 547 15976
= 15977 1542
imp 15978 89
all 15979
imp 15980 89
imp 15981 89
imp 1540 15982
imp 15983 89
* 9401 127
s 15985
* 9400 1590
+ 15987 142
* 15986 15988
+ 1590 15989
= 15990 1592
imp 15991 89
all 15992
imp 15993 89
imp 15994 89
imp 1589 15995
imp 15996 89
imp 1599 15997
imp 1583 15998
all 15999
all 16000
imp 16001 89
imp 15984 16002
imp 16003 89
s 1426
* 1349 142
+ 16006 5
* 16005 16007
+ 142 16008
spec 15970 16009 3158
= 25 1507
imp 16011 89
all 16012
imp 16013 89
imp 136 14087
spec 190 5 3158
spec 16015 1349 16016
= 143 1507
imp 16018 89
all 16019
imp 16020 89
= 25 142
imp 16022 89
all 16023
imp 16024 89
= 128 547
imp 16026 89
all 16027
imp 16028 89
imp 6219 136
imp 16029 16030
spec 6157 127 6158
spec 16031 1349 16032
mp 16025 16033 3158
+ 2300 1
= 16035 1507
imp 16036 89
all 16037
imp 16038 89
= 143 2300
imp 16040 89
all 16041
imp 16042 89
= 3896 2446
imp 16044 89
all 16045
imp 16046 89
+ 2446 1
= 16048 5
imp 16049 89
all 16050
imp 16051 89
imp 16052 6219
imp 16047 16053
spec 7319 13450 7320
spec 16054 1349 16055
= 127 13450
imp 5243 6219
spec 125 127 3158
spec 16058 13450 16059
= 1 2300
spec 56 127 3158
refl 13450
law 16063
subst 16061 13450 127 16062 16064
mp 16057 16060 16065
mp 16043 16056 16066
= 16048 681
imp 16068 89
all 16069
imp 16070 89
imp 6219 16071
imp 4744 16072
= 252 676
imp 16074 89
all 16075
imp 16076 89
+ 8389 1
= 16078 1975
imp 16079 89
all 16080
imp 16081 89
imp 123 16082
imp 16077 16083
all 16084
= 16078 163
imp 16086 89
all 16087
imp 16088 89
imp 123 16089
imp 453 16090
all 16091
all 16092
spec 172 51 3158
spec 16093 183 16094
spec 16085 127 16095
spec 16073 127 16096
spec 408 17 3158
mp 4740 16097 16098
spec 107 127 3158
mp 6215 16099 16100
mp 16039 16067 16101
mp 16021 16034 16102
mp 16014 16017 16103
mp 1540 3158 16104
* 1 16007
+ 16106 142
* 16107 1350
+ 16108 5
= 16009 16109
spec 15979 16107 3158
s 1550
* 16112 15975
+ 547 16113
* 1 15975
+ 16115 547
* 16116 1508
+ 16117 17
= 16114 16118
s 15549
* 9368 827
+ 16121 5
* 16120 16122
+ 827 16123
* 1 16122
+ 16125 827
* 16126 9369
+ 16127 5
= 16124 16128
all 16129
s 15568
* 9400 17
+ 16132 5
* 16131 16133
+ 17 16134
* 1 16133
+ 16136 17
* 16137 9401
+ 16138 5
= 16135 16139
all 16140
all 16141
spec 1535 1349 3158
spec 16142 142 16143
spec 16130 5 16144
spec 16119 1 16145
mp 16110 16111 16146
intro 16147
mp 15981 16105 16148
intro 16149
mp 15984 3158 16150
= 15611 15989
imp 16152 89
all 16153
imp 16154 89
* 2351 1
= 16156 5
imp 16157 89
all 16158
imp 16159 89
+ 1735 5
= 16161 14431
imp 16162 89
all 16163
imp 16164 89
imp 16165 89
imp 14430 16166
imp 16167 89
imp 16160 16168
imp 14438 16169
+ 16121 127
* 15925 16171
= 184 7144
imp 16173 89
all 16174
imp 16175 89
+ 7149 17
= 1768 16177
imp 16178 89
all 16179
imp 16180 89
imp 16181 89
imp 16176 16182
imp 16183 89
* 7144 1
= 16185 5
imp 16186 89
all 16187
imp 16188 89
+ 1768 5
= 16190 16177
imp 16191 89
all 16192
imp 16193 89
imp 16194 89
imp 16176 16195
imp 16196 89
imp 16189 16197
imp 16184 16198
all 16199
* 2335 1
= 16201 5
imp 16202 89
all 16203
imp 16204 89
+ 2340 5
= 16206 2342
imp 16207 89
all 16208
imp 16209 89
imp 16210 89
imp 2339 16211
imp 16212 89
imp 16205 16213
imp 2349 16214
all 16215
all 16216
+ 2381 5
= 16218 1542
imp 16219 89
all 16220
imp 16221 89
imp 16222 89
imp 1540 16223
imp 16224 89
imp 1554 16225
imp 9490 16226
all 16227
all 16228
all 16229
spec 1568 827 3158
spec 16230 547 16231
spec 16217 5 16232
spec 16200 1 16233
spec 16170 16172 16234
mp 1599 16235 3158
= 15611 15986
imp 16237 89
all 16238
imp 16239 89
* 1834 1590
s 16241
* 16242 142
s 16243
= 16156 16244
imp 16245 89
all 16246
imp 16247 89
* 16244 5
= 16156 16249
imp 16250 89
all 16251
imp 16252 89
imp 16248 16253
= 16185 17
imp 16255 89
all 16256
imp 16257 89
= 16185 69
imp 16259 89
all 16260
imp 16261 89
imp 16258 16262
all 16263
spec 896 2670 3158
spec 16264 15925 16265
spec 16254 16171 16266
* 6805 1
= 16268 16244
imp 16269 89
all 16270
imp 16271 89
imp 4988 16272
spec 16273 5 3158
mp 1583 16274 3158
mp 16240 16267 16275
mp 16155 16236 16276
intro 16277
intro 16278
gen 16279
gen 16280
mp 16001 16151 16281
intro 16282
mp 16004 16010 16283
intro 16284
mp 15972 3158 16285
intro 16286
gen 16287
mp 15933 15954 16288
intro 16289
dne 16290
intro 16291
intro 16292
intro 16293
gen 16294
gen 16295
gen 16296
gen 16297
mp 1623 15922 16298
intro 16299
mp 1540 3158 3158
intro 16301
intro 16302
mp 1548 3158 16303
intro 16304
dne 16305
mp 1540 3158 16306
mp 1546 3158 3158
intro 16308
intro 16309
mp 1548 3158 16310
intro 16311
dne 16312
= 6243 15955
imp 16314 89
all 16315
imp 16316 89
= 15549 17
imp 16318 89
all 16319
+ 1590 127
+ 9406 142
= 16321 16322
imp 16323 89
all 16324
imp 16325 89
* 8 9369
+ 16327 127
= 6243 16328
spec 16324 8 3158
* 18 9401
+ 16331 142
= 3866 16332
* 5 9369
+ 16334 127
refl 827
law 16336
subst 7361 827 16335 3158 16337
* 17 9401
+ 16339 142
+ 16340 1
= 16341 16332
* 9401 5
= 1 16343
refl 15549
law 16345
subst 16344 15549 17 3158 16346
subst 448 17 15549 16347 6758
+ 16340 16343
= 16349 1
* 142 547
* 1 16351
* 5 16351
+ 1364 127
+ 16353 16354
+ 5 16355
+ 3779 16356
+ 16352 16357
+ 1 16358
= 1 16332
= 16332 1
+ 16353 1364
+ 5 16362
+ 3779 16363
+ 16352 16364
+ 1 16365
+ 16366 127
* 547 827
* 5 16368
* 17 16368
+ 16370 3888
+ 17 16371
+ 1882 16372
+ 16369 16373
+ 5 16374
+ 16375 142
= 16376 1
+ 16365 127
+ 1 16378
+ 16374 142
+ 5 16380
= 16381 8
= 16380 1
+ 16364 127
+ 16352 16384
+ 16373 142
+ 16369 16386
+ 16369 1
= 16387 16388
= 16386 1
+ 16363 127
+ 3779 16391
+ 16372 142
+ 1882 16393
= 16394 3790
= 16393 1
+ 16362 127
+ 5 16397
+ 16371 142
+ 17 16399
= 16400 25
+ 16371 1
+ 16370 3894
= 16402 16403
* 827 1590
* 127 16405
+ 16406 5
+ 16407 1
+ 16406 8
= 16408 16409
all 16410
spec 23 16353 3158
spec 16411 1364 16412
spec 16404 127 16413
refl 16398
law 16415
subst 16401 16397 16355 16414 16416
+ 16372 1
+ 17 16402
= 16418 16419
spec 8345 16362 8346
spec 16420 127 16421
subst 16396 16398 16356 16417 16422
refl 16392
law 16424
subst 16395 16391 16356 16423 16425
+ 16373 1
+ 1882 16418
= 16427 16428
spec 3861 16363 3862
spec 16429 127 16430
subst 16390 16392 16357 16426 16431
refl 16385
law 16433
subst 16389 16384 16357 16432 16434
+ 16374 1
+ 16369 16427
= 16436 16437
* 17 16405
+ 16439 5
+ 16440 1
+ 16439 8
= 16441 16442
all 16443
spec 23 16352 3158
spec 16444 16364 16445
spec 16438 127 16446
subst 16383 16385 16358 16435 16447
refl 16379
law 16449
subst 16382 16378 16358 16448 16450
+ 16375 1
+ 5 16436
= 16452 16453
spec 23 1 3158
spec 22 16365 16455
spec 16454 127 16456
subst 16377 16379 16359 16451 16457
= 16332 3806
= 16331 1
+ 16351 547
+ 51 16461
* 13 16462
+ 16368 827
+ 51 16464
* 6062 16465
= 16466 1
+ 16352 3779
+ 1 16468
+ 16469 16363
+ 16369 1882
+ 5 16471
+ 16472 16372
= 16473 1
+ 16468 16363
+ 1 16475
+ 16471 16372
+ 5 16477
= 16478 8
+ 16471 1
+ 16369 3790
= 16480 16481
spec 16444 3779 16445
spec 16482 16363 16483
refl 16476
law 16485
subst 16479 16475 16365 16484 16486
+ 16472 1
+ 5 16480
= 16488 16489
spec 22 16468 16455
spec 16490 16363 16491
subst 16474 16476 16366 16487 16492
* 1 16462
* 5 16462
+ 16494 16495
* 5 16465
* 17 16465
+ 16497 16498
= 16499 1
+ 16469 16495
+ 16472 16498
= 16502 16488
= 16498 1
* 5 51
* 5 16461
+ 16505 16506
* 17 51
* 17 16464
+ 16508 16509
= 16510 1
+ 5 16506
+ 17 16509
= 16513 25
+ 16368 1
* 17 16515
+ 16370 70
= 16516 16517
* 127 8
+ 163 272
= 16519 16520
all 16521
spec 74 5 3158
spec 16522 16351 16523
spec 16518 547 16524
refl 16512
law 16526
subst 16514 16506 16362 16525 16527
+ 1 16509
= 16510 16529
refl 16507
law 16531
subst 16530 16505 5 11994 16532
subst 16511 16512 16363 16528 16533
* 17 252
+ 16508 70
= 16535 16536
spec 16522 51 16523
spec 16537 16461 16538
subst 16504 16507 16363 16534 16539
refl 16501
law 16541
subst 16503 16495 16363 16540 16542
+ 1 16498
= 16499 16544
= 16497 1
* 1 16461
+ 52 16547
* 5 16464
+ 16505 16549
= 16550 1
+ 1 16547
+ 5 16549
= 16553 8
* 5 16515
+ 16369 59
= 16555 16556
spec 74 1 3158
spec 73 16351 16558
spec 16557 547 16559
refl 16552
law 16561
subst 16554 16547 16468 16560 16562
+ 1 16549
= 16550 16564
spec 53 1 3158
refl 16548
law 16567
subst 16565 52 1 16566 16568
subst 16551 16552 16469 16563 16569
* 5 252
+ 16505 59
= 16571 16572
spec 73 51 16558
spec 16573 16461 16574
subst 16546 16548 16469 16570 16575
refl 16496
law 16577
subst 16545 16494 16469 16576 16578
subst 16500 16501 16470 16543 16579
* 6062 1
+ 59 70
= 16581 16582
spec 80 1 3158
spec 79 5 16584
spec 16583 16462 16585
subst 16467 16496 16470 16580 16586
subst 16467 16470 16366 16493 16587
* 13 9369
* 6062 9401
= 16590 16581
= 9401 1
+ 16461 51
+ 16464 51
= 16594 1
+ 51 547
+ 16351 16596
+ 16368 252
+ 51 16515
= 16598 16599
+ 16405 8
+ 16405 1
+ 5 16602
= 16601 16603
all 16604
spec 34 16351 3158
spec 16605 51 16606
spec 16600 547 16607
+ 16351 3210
+ 827 51
+ 16368 16610
= 16611 16515
+ 1 827
= 6238 16613
spec 15 547 3158
spec 16614 51 16615
refl 16609
law 16617
subst 16612 3210 16596 16616 16618
+ 16464 1
+ 16368 6238
= 16620 16621
+ 16405 5
+ 16623 1
= 16624 16601
all 16625
spec 23 16351 3158
spec 16626 547 16627
spec 16622 51 16628
subst 16595 16609 16597 16619 16629
subst 16595 16597 16462 16608 16630
s 16461
= 1 16594
+ 16461 0
s 16634
+ 16464 0
s 16636
= 16637 208
add0 16461
law 16639
refl 16635
law 16641
subst 16638 16634 16461 16640 16642
addS 16461 0
law 16644
subst 16595 16635 16632 16643 16645
refl 16593
law 16647
subst 16633 16593 16632 16646 16648
= 9401 208
= 9400 1
* 12318 547
* 16596 827
= 16653 1
+ 547 16351
spec 16614 16351 16615
+ 2446 16351
+ 2285 16368
+ 1 16368
= 16658 16659
spec 56 547 3158
refl 16657
law 16662
subst 16660 2446 547 16661 16663
* 16596 1
+ 55 550
= 16665 16666
spec 6625 142 6626
spec 16667 547 16668
subst 16654 16657 16655 16664 16669
subst 16654 16655 16461 16656 16670
= 9400 3827
= 676 1
= 1 3210
= 3210 1
s 6474
= 11907 208
add0 142
law 16678
refl 16676
law 16680
subst 16677 6474 142 16679 16681
addS 142 0
law 16683
subst 16675 16676 674 16682 16684
refl 3181
law 16686
subst 16674 3181 674 16685 16687
subst 16673 3181 12318 12328 16688
refl 9368
law 16690
subst 16672 674 12318 16689 16691
subst 16651 16652 16461 16671 16692
refl 9369
law 16694
subst 16650 9368 16461 16693 16695
subst 16592 16632 16593 16649 16696
subst 16592 16593 16462 16631 16697
refl 16589
law 16699
subst 16591 9369 16462 16698 16700
= 16331 9406
refl 16327
law 16703
subst 16702 8 13 3232 16704
subst 16460 16589 16463 16701 16705
subst 16460 16463 16366 16588 16706
refl 16328
law 16708
subst 16459 16327 16366 16707 16709
subst 16361 16367 16359 16458 16710
subst 16360 16328 16359 16711 16709
+ 16356 16469
+ 3888 142
+ 16370 16714
+ 17 16715
+ 16716 16472
= 16717 1
+ 3779 16355
+ 16352 16719
+ 1 16720
+ 5 16721
+ 1882 16715
+ 16369 16723
+ 5 16724
+ 17 16725
= 16726 1
+ 5 16720
+ 1 16728
+ 17 16724
+ 5 16730
= 16731 8
= 16730 1
+ 5 16719
+ 16352 16734
+ 17 16723
+ 16369 16736
= 16737 16388
+ 17 3790
+ 1882 25
= 16739 16740
spec 8330 3779 8331
spec 16741 16355 16742
refl 16735
law 16744
subst 16738 16734 16357 16743 16745
+ 17 16388
+ 16369 25
= 16747 16748
spec 8330 16352 8331
spec 16749 16719 16750
subst 16733 16735 16358 16746 16751
refl 16729
law 16753
subst 16732 16728 16358 16752 16754
spec 8330 1 8331
spec 32 16720 16756
subst 16727 16729 16359 16755 16757
+ 16355 16469
+ 5 16759
+ 16715 16472
+ 17 16761
= 16762 25
= 16761 1
+ 3779 16354
+ 16352 16765
+ 1 16766
+ 16353 16767
+ 1882 16714
+ 16369 16769
+ 5 16770
+ 16370 16771
= 16772 1
+ 16353 16766
+ 1 16774
+ 16370 16770
+ 5 16776
= 16777 8
= 16776 1
+ 16353 16765
+ 16352 16780
+ 16370 16769
+ 16369 16782
= 16783 16388
+ 16370 3790
+ 16370 1
+ 1882 16786
= 16785 16787
+ 16406 1
+ 5 16789
= 16409 16790
all 16791
spec 34 16353 3158
spec 16792 3779 16793
spec 16788 16354 16794
refl 16781
law 16796
subst 16784 16780 16719 16795 16797
+ 16370 16388
+ 16369 16786
= 16799 16800
spec 16792 16352 16793
spec 16801 16765 16802
subst 16779 16781 16720 16798 16803
refl 16775
law 16805
subst 16778 16774 16720 16804 16806
+ 16370 8
+ 5 16786
= 16808 16809
spec 16792 1 16793
spec 16810 16766 16811
subst 16773 16775 16721 16807 16812
+ 16354 16469
+ 16353 16814
+ 16714 16472
+ 16370 16816
= 16817 16786
= 16816 1
+ 16352 3788
+ 1 16820
+ 1364 16821
+ 16369 3844
+ 5 16823
+ 3888 16824
= 16825 1
+ 1364 16820
+ 1 16827
+ 3888 16823
+ 5 16829
= 16830 8
= 16829 1
+ 1364 3788
+ 16352 16833
+ 3888 3844
+ 16369 16835
= 16836 16388
+ 3888 3790
+ 1882 3894
= 16838 16839
+ 3907 1
+ 5 16841
= 3910 16842
all 16843
spec 34 1364 3158
spec 16844 3779 16845
spec 16840 127 16846
refl 16834
law 16848
subst 16837 16833 16765 16847 16849
+ 3888 16388
+ 16369 3894
= 16851 16852
spec 16844 16352 16845
spec 16853 3788 16854
subst 16832 16834 16766 16850 16855
refl 16828
law 16857
subst 16831 16827 16766 16856 16858
+ 3888 8
+ 5 3894
= 16860 16861
spec 16844 1 16845
spec 16862 16820 16863
subst 16826 16828 16767 16859 16864
+ 127 16469
+ 1364 16866
+ 142 16472
+ 3888 16868
= 16869 3894
= 16868 1
+ 127 16468
+ 1 16872
+ 142 16471
+ 5 16874
= 16875 8
= 16874 1
+ 16352 3801
+ 16369 3803
= 16879 16388
refl 16878
law 16881
subst 16880 3801 3788 3809 16882
+ 142 16388
+ 16369 143
= 16884 16885
+ 547 8
+ 5 3896
= 16887 16888
all 16889
spec 34 127 3158
spec 16890 16352 16891
spec 16886 3779 16892
subst 16877 16878 16820 16883 16893
refl 16873
law 16895
subst 16876 16872 16820 16894 16896
spec 16890 1 16891
spec 3796 16468 16898
subst 16871 16873 16821 16897 16899
refl 16867
law 16901
subst 16870 16866 16821 16900 16902
+ 16714 1
+ 3888 143
= 16904 16905
spec 3912 127 3913
spec 16906 16469 16907
subst 16819 16867 16822 16903 16908
subst 16819 16822 16767 16865 16909
refl 16815
law 16911
subst 16818 16814 16767 16910 16912
+ 16715 1
+ 16370 16904
= 16914 16915
spec 16411 16354 16412
spec 16916 16469 16917
subst 16764 16815 16768 16913 16918
subst 16764 16768 16721 16813 16919
refl 16760
law 16921
subst 16763 16759 16721 16920 16922
+ 16716 1
+ 17 16914
= 16924 16925
spec 8345 16355 8346
spec 16926 16469 16927
subst 16718 16760 16722 16923 16928
subst 16718 16722 16359 16758 16929
+ 16356 15549
+ 16716 16343
= 16932 16924
= 16343 1
* 16462 1
* 16465 5
= 16936 1
* 16461 1
+ 55 16938
* 16464 5
+ 1330 16940
= 16941 1
+ 1 16938
+ 5 16940
= 16944 8
= 16940 1
* 16351 1
+ 16947 550
* 16368 5
+ 16949 2902
= 16950 1
+ 16352 550
+ 16369 2902
= 16953 16388
refl 16952
law 16955
subst 16954 550 3779 3830 16956
= 16950 3834
= 16949 1
* 142 3779
* 547 1882
= 16961 1
* 6778 547
* 1364 1
* 5 550
= 16964 16965
spec 85 142 10459
spec 16966 547 16967
* 583 547
* 548 827
= 16970 3827
= 550 3779
spec 66 142 3158
spec 16972 1 16973
refl 16969
law 16975
subst 16971 583 6778 16974 16976
= 1 16970
* 2902 1
* 827 59
= 16979 16980
all 16981
spec 86 142 3158
spec 16982 1 16983
spec 12223 547 16984
subst 16978 16969 16960 16985 16976
subst 16962 16969 16963 16977 16986
subst 16962 16963 16352 16968 16987
* 142 550
* 547 2902
= 16990 550
refl 16989
law 16992
subst 16991 550 3779 3830 16993
* 16368 1
* 547 2904
= 16995 16996
spec 16982 547 16983
spec 16997 1 16998
subst 16959 16989 16960 16994 16999
subst 16959 16960 16352 16988 17000
refl 16948
law 17002
subst 16958 16947 16352 17001 17003
subst 16951 16952 16468 16957 17004
* 16464 1
+ 16995 2904
= 17006 17007
* 16623 1
* 16405 1
+ 17010 59
= 17009 17011
all 17012
spec 80 16351 3158
spec 17013 547 17014
spec 17008 1 17015
subst 16946 16948 16468 17005 17016
refl 16943
law 17018
subst 16945 16938 16468 17017 17019
+ 1 16940
= 16941 17021
refl 16939
law 17023
subst 17022 55 1 6610 17024
subst 16942 16943 16469 17020 17025
* 16465 1
+ 55 17006
= 17027 17028
spec 6625 16461 6626
spec 17029 1 17030
subst 16937 16939 16469 17026 17031
= 16343 64
subst 17033 9369 16462 16698 16346
subst 16934 16935 16469 17032 17034
refl 16931
law 17036
subst 16933 15549 16469 17035 17037
+ 1 16343
= 16349 17039
= 16340 1
= 16340 3806
= 16339 1
= 16339 70
refl 16334
law 17045
subst 17044 9369 16462 16698 17046
subst 17043 16495 16363 16540 17047
refl 16335
law 17049
subst 17042 16334 16363 17048 17050
subst 17041 16391 16356 16423 17051
+ 16335 15549
refl 17053
law 17054
subst 17040 16335 16356 17052 17055
subst 16350 16931 16713 17038 17056
subst 16350 16713 16359 16930 17057
subst 16350 16359 16328 16712 17058
subst 16342 15549 17 16348 17059
subst 16333 16335 827 16338 17060
mp 16329 16330 17061
intro 17062
mp 16326 3158 17063
intro 17064
gen 17065
mp 16320 3158 17066
intro 17067
dne 17068
mp 16317 3158 17069
intro 17070
gen 17071
mp 1545 16313 17072
intro 17073
dne 17074
mp 1559 16307 17075
intro 17076
intro 17077
intro 17078
gen 17079
gen 17080
gen 17081
gen 17082
gen 17083
mp 1569 16300 17084
intro 17085
* 1711 702
+ 127 17087
= 17088 1
* 1 6776
* 1 851
* 17 10395
* 1 17092
+ 17 851
+ 5 17094
+ 17093 17095
+ 17091 17096
+ 17090 17097
+ 64 17098
* 5 702
+ 17100 127
* 17101 674
+ 17102 17
= 1 17103
= 17103 1
+ 17093 17094
+ 17091 17106
+ 17090 17107
+ 64 17108
+ 17109 5
* 5 846
* 5 6774
* 127 10405
* 5 17113
+ 127 6774
+ 17114 17115
+ 17112 17116
+ 17111 17117
+ 2501 17118
+ 17119 17
= 17120 1
+ 17108 5
+ 64 17122
+ 17118 17
+ 2501 17124
+ 2501 1
= 17125 17126
= 17124 1
+ 17107 5
+ 17090 17129
+ 17117 17
+ 17111 17131
+ 17111 1
= 17132 17133
= 17131 1
+ 17106 5
+ 17091 17136
+ 17116 17
+ 17112 17138
+ 17112 1
= 17139 17140
= 17138 1
+ 17094 5
+ 17093 17143
+ 17115 17
+ 17114 17145
+ 17114 1
= 17146 17147
= 17145 1
+ 5 851
+ 17 17150
+ 127 25
+ 17 128
= 17152 17153
spec 3797 5 3798
spec 17154 851 17155
+ 851 5
+ 17 17157
+ 6774 17
+ 127 17159
= 17160 128
+ 6774 1
+ 1 6774
= 17162 17163
spec 15 851 3158
spec 17164 5 17165
refl 17158
law 17167
subst 17161 17157 17150 17166 17168
+ 17115 1
+ 127 17162
= 17170 17171
spec 3819 851 3820
spec 17172 5 17173
subst 17149 17158 17151 17169 17174
subst 17149 17151 17095 17156 17175
refl 17144
law 17177
subst 17148 17143 17095 17176 17178
+ 17116 1
+ 17114 17170
= 17180 17181
* 142 10812
* 17 17183
+ 17184 5
+ 17185 1
+ 17184 8
= 17186 17187
all 17188
spec 23 17093 3158
spec 17189 17094 17190
spec 17182 5 17191
subst 17142 17144 17096 17179 17192
refl 17137
law 17194
subst 17141 17136 17096 17193 17195
+ 17117 1
+ 17112 17180
= 17197 17198
* 17 16351
+ 17200 5
+ 17201 1
+ 17200 8
= 17202 17203
all 17204
spec 23 17091 3158
spec 17205 17106 17206
spec 17199 5 17207
subst 17135 17137 17097 17196 17208
refl 17130
law 17210
subst 17134 17129 17097 17209 17211
+ 17118 1
+ 17111 17197
= 17213 17214
* 17 1842
+ 17216 5
+ 17217 1
+ 17216 8
= 17218 17219
all 17220
spec 23 17090 3158
spec 17221 17107 17222
spec 17215 5 17223
subst 17128 17130 17098 17212 17224
refl 17123
law 17226
subst 17127 17122 17098 17225 17227
+ 17119 1
+ 2501 17213
= 17229 17230
+ 17157 1
+ 851 8
= 17232 17233
all 17234
spec 23 64 3158
spec 17235 17108 17236
spec 17231 5 17237
subst 17121 17123 17099 17228 17238
= 17103 42
= 17102 1
+ 17091 17
+ 64 17242
* 17243 12274
+ 17112 127
+ 2501 17245
* 17246 12318
= 17247 1
+ 64 17090
+ 17249 17107
+ 2501 17111
+ 17251 1
+ 2501 17133
= 17252 17253
spec 17235 17090 17236
spec 17254 17107 17255
* 64 12274
* 17242 12274
+ 17257 17258
* 2501 12318
* 17245 12318
+ 17260 17261
= 17262 1
+ 17249 17258
+ 17251 17261
= 17265 17252
= 17261 1
+ 17091 17093
+ 17268 17094
+ 17112 17114
+ 17270 1
+ 17112 17147
= 17271 17272
spec 17205 17093 17206
spec 17273 17094 17274
* 17091 12274
* 17 12274
+ 17276 17277
* 17112 12318
* 127 12318
+ 17279 17280
= 17281 1
+ 17268 17277
+ 17270 17280
= 17284 17271
= 17280 1
+ 16508 851
* 127 51
+ 17288 6774
= 17289 17163
spec 53 17 3158
refl 17287
law 17292
subst 17290 16508 17 17291 17293
* 127 252
+ 17288 272
= 17295 17296
* 142 8
+ 581 583
= 17298 17299
all 17300
spec 74 17 3158
spec 17301 51 17302
spec 17297 127 17303
subst 17286 17287 17094 17294 17304
refl 17283
law 17306
subst 17285 17277 17094 17305 17307
+ 1 17280
= 17281 17309
= 17279 1
* 17091 51
* 17091 127
+ 17312 17313
* 17112 51
* 17112 142
+ 17315 17316
= 17317 1
+ 17091 17313
+ 17112 17316
= 17320 17140
= 17316 1
* 851 127
* 1 17323
* 6774 142
* 5 17325
= 17326 59
* 6774 1
* 127 583
= 17328 17329
all 12220
spec 86 17 3158
spec 17331 127 17332
spec 17330 127 17333
refl 17324
law 17335
subst 17327 17323 17092 17334 17336
* 17112 1
* 5 17328
= 17338 17339
spec 85 851 10459
spec 17340 127 17341
subst 17322 17324 17093 17337 17342
refl 17319
law 17344
subst 17321 17313 17093 17343 17345
+ 1 17316
= 17317 17347
spec 53 17091 3158
refl 17314
law 17350
subst 17348 17312 17091 17349 17351
subst 17318 17319 17268 17346 17352
* 17112 252
+ 17315 17338
= 17354 17355
* 17200 8
* 17200 5
* 17200 1
+ 17358 17359
= 17357 17360
all 17361
spec 74 17091 3158
spec 17362 51 17363
spec 17356 127 17364
subst 17311 17314 17268 17353 17365
refl 17278
law 17367
subst 17310 17276 17268 17366 17368
subst 17282 17283 17269 17308 17369
* 17245 1
+ 17338 272
= 17371 17372
* 17201 1
+ 17359 59
= 17374 17375
all 17376
spec 80 17091 3158
spec 17377 17 17378
spec 17373 12274 17379
subst 17267 17278 17269 17370 17380
subst 17267 17269 17107 17275 17381
refl 17264
law 17383
subst 17266 17258 17107 17382 17384
+ 1 17261
= 17262 17386
= 17260 1
* 64 51
* 64 127
+ 17389 17390
* 2501 51
* 2501 142
+ 17392 17393
= 17394 1
+ 64 17390
+ 2501 17393
= 17397 17126
spec 10458 127 10460
refl 17396
law 17400
subst 17398 17390 17090 17399 17401
+ 1 17393
= 17394 17403
spec 53 64 3158
refl 17391
law 17406
subst 17404 17389 64 17405 17407
subst 17395 17396 17249 17402 17408
* 2501 252
+ 17392 10456
= 17410 17411
* 851 8
* 851 5
* 851 1
+ 17414 17415
= 17413 17416
all 17417
spec 74 64 3158
spec 17418 51 17419
spec 17412 127 17420
subst 17388 17391 17249 17409 17421
refl 17259
law 17423
subst 17387 17257 17249 17422 17424
subst 17263 17264 17250 17385 17425
* 17246 1
+ 10456 17371
= 17427 17428
* 17157 1
+ 17415 59
= 17430 17431
all 17432
spec 80 64 3158
spec 17433 17242 17434
spec 17429 12274 17435
subst 17248 17259 17250 17426 17436
subst 17248 17250 17109 17256 17437
* 17243 410
* 17246 674
= 17440 17427
= 674 1
spec 3807 51 3808
= 3181 1
= 16676 208
refl 12298
law 17446
subst 17445 5897 127 5899 17447
addS 127 0
law 17449
subst 17444 12298 410 17448 17450
refl 3107
law 17452
subst 3208 3107 410 17451 17453
subst 17442 3107 12274 17443 17454
refl 17439
law 17456
subst 17441 410 12274 17455 17457
* 1 674
= 17102 17459
= 17101 1
+ 64 17091
+ 17462 17
+ 2501 17112
+ 17464 1
+ 2501 17140
= 17465 17466
spec 17235 17091 17236
spec 17467 17 17468
= 17101 3866
= 17100 1
* 1 17150
* 5 25
+ 2501 59
= 17473 17474
spec 73 5 16558
spec 17475 851 17476
= 17100 59
= 702 1
= 702 42
refl 1525
law 17481
subst 17480 646 851 6784 17482
subst 17479 17157 17150 17166 17483
refl 1528
law 17485
subst 17478 1525 17150 17484 17486
subst 17471 17472 17462 17477 17487
refl 1529
law 17489
subst 17470 1528 17462 17488 17490
subst 17461 17463 17243 17469 17491
refl 1530
law 17493
subst 17460 1529 17243 17492 17494
subst 17241 17439 17244 17458 17495
subst 17241 17244 17109 17438 17496
refl 1531
law 17498
subst 17240 1530 17109 17497 17499
subst 17105 17110 17099 17239 17500
subst 17104 1531 17099 17501 17499
+ 17093 17150
+ 17091 17503
+ 17090 17504
+ 64 17505
+ 17 17506
+ 17 6774
+ 17114 17508
+ 17112 17509
+ 17111 17510
+ 2501 17511
+ 127 17512
= 17513 1
+ 17 17505
+ 64 17515
+ 127 17511
+ 2501 17517
= 17518 17126
= 17517 1
+ 17 17504
+ 17090 17521
+ 127 17510
+ 17111 17523
= 17524 17133
= 17523 1
+ 17 17503
+ 17091 17527
+ 127 17509
+ 17112 17529
= 17530 17140
= 17529 1
+ 17093 17151
+ 127 17508
+ 17114 17534
= 17535 17147
refl 17533
law 17537
subst 17536 17151 17095 17156 17538
+ 127 17147
+ 17114 128
= 17540 17541
spec 3797 17093 3798
spec 17542 17150 17543
subst 17532 17533 17096 17539 17544
refl 17528
law 17546
subst 17531 17527 17096 17545 17547
+ 127 17140
+ 17112 128
= 17549 17550
spec 3797 17091 3798
spec 17551 17503 17552
subst 17526 17528 17097 17548 17553
refl 17522
law 17555
subst 17525 17521 17097 17554 17556
+ 127 17133
+ 17111 128
= 17558 17559
spec 3797 17090 3798
spec 17560 17504 17561
subst 17520 17522 17098 17557 17562
refl 17516
law 17564
subst 17519 17515 17098 17563 17565
+ 127 17126
+ 2501 128
= 17567 17568
spec 3797 64 3798
spec 17569 17505 17570
subst 17514 17516 17099 17566 17571
= 17088 128
= 17087 1
+ 1 2002
+ 51 17575
* 17576 17150
+ 5 12206
+ 51 17578
* 17579 17508
= 17580 1
+ 17090 17268
+ 64 17582
+ 17150 17583
+ 17111 17270
+ 2501 17585
+ 17508 17586
= 17587 1
+ 17093 851
+ 17091 17589
+ 17090 17590
+ 64 17591
+ 5 17592
+ 17114 6774
+ 17112 17594
+ 17111 17595
+ 2501 17596
+ 17 17597
= 17598 1
+ 5 17591
+ 64 17600
+ 17 17596
+ 2501 17602
= 17603 17126
= 17602 1
+ 5 17590
+ 17090 17606
+ 17 17595
+ 17111 17608
= 17609 17133
= 17608 1
+ 5 17589
+ 17091 17612
+ 17 17594
+ 17112 17614
= 17615 17140
+ 17 17147
+ 17114 25
= 17617 17618
spec 8330 17093 8331
spec 17619 851 17620
refl 17613
law 17622
subst 17616 17612 17503 17621 17623
+ 17 17140
+ 17112 25
= 17625 17626
spec 8330 17091 8331
spec 17627 17589 17628
subst 17611 17613 17504 17624 17629
refl 17607
law 17631
subst 17610 17606 17504 17630 17632
+ 17 17133
+ 17111 25
= 17634 17635
spec 8330 17090 8331
spec 17636 17590 17637
subst 17605 17607 17505 17633 17638
refl 17601
law 17640
subst 17604 17600 17505 17639 17641
+ 17 17126
+ 2501 25
= 17643 17644
spec 8330 64 8331
spec 17645 17591 17646
subst 17599 17601 17506 17642 17647
+ 851 17583
+ 5 17649
+ 6774 17586
+ 17 17651
= 17652 25
= 17651 1
+ 851 17582
+ 64 17655
+ 6774 17585
+ 2501 17657
= 17658 17126
= 17657 1
+ 851 17268
+ 17090 17661
+ 6774 17270
+ 17111 17663
= 17664 17133
= 17663 1
+ 851 17093
+ 17091 17667
+ 6774 17114
+ 17112 17669
= 17670 17140
spec 17164 17093 17165
refl 17668
law 17673
subst 17671 17667 17589 17672 17674
+ 6774 17140
+ 17112 17162
= 17676 17677
+ 16351 8
+ 16351 1
+ 5 17680
= 17679 17681
all 17682
spec 34 851 3158
spec 17683 17091 17684
spec 17678 17093 17685
subst 17666 17668 17590 17675 17686
refl 17662
law 17688
subst 17665 17661 17590 17687 17689
+ 6774 17133
+ 17111 17162
= 17691 17692
spec 17683 17090 17684
spec 17693 17268 17694
subst 17660 17662 17591 17690 17695
refl 17656
law 17697
subst 17659 17655 17591 17696 17698
+ 6774 17126
+ 2501 17162
= 17700 17701
spec 17683 64 17684
spec 17702 17582 17703
subst 17654 17656 17592 17699 17704
refl 17650
law 17706
subst 17653 17649 17592 17705 17707
+ 17508 1
+ 17 17162
= 17709 17710
spec 8345 851 8346
spec 17711 17583 17712
subst 17588 17650 17593 17708 17713
subst 17588 17593 17506 17648 17714
* 51 17150
* 17575 17150
+ 17716 17717
* 51 17508
* 17578 17508
+ 17719 17720
= 17721 1
+ 17150 17717
+ 17508 17720
= 17724 17709
= 17720 1
+ 17090 17093
+ 17462 17727
+ 17111 17114
+ 17464 17729
= 17730 1
+ 17091 17727
+ 64 17732
+ 17112 17729
+ 2501 17734
= 17735 17126
+ 17112 17133
+ 17111 17140
= 17737 17738
+ 17200 1
+ 5 17740
= 17203 17741
all 17742
spec 34 17091 3158
spec 17743 17090 17744
spec 17739 17093 17745
refl 17733
law 17747
subst 17736 17732 17582 17746 17748
spec 17467 17727 17468
subst 17731 17733 17583 17749 17750
* 2002 17150
+ 17472 17752
* 5 17508
* 12206 17508
+ 17754 17755
= 17756 1
+ 17462 17752
+ 17464 17755
= 17759 17465
= 17755 1
* 2002 5
* 2002 851
+ 17762 17763
* 12206 17
* 12206 6774
+ 17765 17766
= 17767 1
+ 17090 17763
+ 17111 17766
= 17770 17133
= 17766 1
* 127 851
* 1 17773
* 142 6774
* 5 17775
= 17776 59
= 17775 1
* 646 127
* 701 142
= 17780 6778
refl 17779
law 17782
subst 17781 646 851 6784 17783
= 1 17780
* 701 1
* 142 272
= 17786 17787
spec 12224 17 12225
spec 17788 127 17789
subst 17785 17779 17773 17790 17783
subst 17778 17779 17323 17784 17791
subst 17778 17323 17092 17334 17792
refl 17774
law 17794
subst 17777 17773 17092 17793 17795
spec 12209 851 12210
subst 17772 17774 17093 17796 17797
refl 17769
law 17799
subst 17771 17763 17093 17798 17800
+ 1 17766
= 17767 17802
= 17765 1
* 1 163
* 5 161
= 17806 59
refl 17805
law 17808
subst 17807 163 6776 6781 17809
spec 12209 5 12210
subst 17804 17805 17090 17810 17811
refl 17764
law 17813
subst 17803 17762 17090 17812 17814
subst 17768 17769 17727 17801 17815
* 12206 25
+ 17765 12207
= 17817 17818
* 841 8
* 841 5
* 841 1
+ 17821 17822
= 17820 17823
all 17824
spec 74 2002 3158
spec 17825 5 17826
spec 17819 851 17827
subst 17761 17764 17727 17816 17828
refl 17758
law 17830
subst 17760 17752 17727 17829 17831
+ 1 17755
= 17756 17833
refl 17753
law 17835
subst 17834 17472 17462 17477 17836
subst 17757 17758 17728 17832 17837
* 17578 1
+ 59 12207
= 17839 17840
spec 79 2002 16584
spec 17841 17150 17842
subst 17726 17753 17728 17838 17843
subst 17726 17728 17583 17751 17844
refl 17723
law 17846
subst 17725 17717 17583 17845 17847
+ 1 17720
= 17721 17849
= 17719 1
* 51 851
+ 1330 17852
* 51 6774
+ 8389 17854
= 17855 1
+ 5 17852
+ 17 17854
= 17858 25
spec 56 851 3158
refl 17857
law 17861
subst 17859 17852 851 17860 17862
+ 1 17854
= 17855 17864
refl 17853
law 17866
subst 17865 1330 5 8394 17867
subst 17856 17857 17150 17863 17868
* 51 25
+ 8389 55
= 17870 17871
spec 8468 5 8469
spec 17872 851 17873
subst 17851 17853 17150 17869 17874
refl 17718
law 17876
subst 17850 17716 17150 17875 17877
subst 17722 17723 17584 17848 17878
* 17579 1
+ 55 17839
= 17880 17881
spec 6625 17575 6626
spec 17882 17150 17883
subst 17581 17718 17584 17879 17884
subst 17581 17584 17506 17715 17885
* 17576 1525
* 17579 702
= 17888 17880
refl 17887
law 17890
subst 17889 1525 17150 17484 17891
* 1 702
= 17087 17893
= 1711 1
+ 17575 51
+ 17578 51
= 17897 1
+ 51 2002
+ 1 17899
+ 5 252
= 17901 8358
spec 34 1 3158
spec 33 51 17903
spec 17902 2002 17904
+ 2002 51
+ 1 17906
+ 12206 51
+ 5 17908
= 17909 8
+ 12206 1
+ 1 12206
= 17911 17912
spec 15 2002 3158
spec 17913 51 17914
refl 17907
law 17916
subst 17910 17906 17899 17915 17917
+ 17578 1
+ 5 17911
= 17919 17920
spec 22 2002 16455
spec 17921 51 17922
subst 17898 17907 17900 17918 17923
subst 17898 17900 17576 17905 17924
s 17575
= 1 17897
+ 17575 0
s 17928
+ 17578 0
s 17930
= 17931 208
add0 17575
law 17933
refl 17929
law 17935
subst 17932 17928 17575 17934 17936
addS 17575 0
law 17938
subst 17898 17929 17926 17937 17939
refl 17896
law 17941
subst 17927 17896 17926 17940 17942
= 1711 208
= 681 1
* 12274 1
* 12318 5
= 17947 1
+ 55 272
+ 1330 581
= 17950 1
+ 1 272
+ 5 581
= 17953 8
refl 17952
law 17955
subst 17954 272 2002 12213 17956
+ 1 581
= 17950 17958
refl 17949
law 17960
subst 17959 55 1 6610 17961
subst 17951 17952 17575 17957 17962
* 12318 1
+ 55 583
= 17964 17965
spec 6625 127 6626
spec 17966 1 17967
subst 17948 17949 17575 17963 17968
= 681 64
refl 415
law 17971
subst 17970 410 12274 17455 17972
subst 17945 17946 17575 17969 17973
refl 1524
law 17975
subst 17944 415 17575 17974 17976
subst 17895 17926 17896 17943 17977
subst 17895 17896 17576 17925 17978
refl 1526
law 17980
subst 17894 1524 17576 17979 17981
subst 17574 17887 17577 17892 17982
subst 17574 17577 17506 17886 17983
refl 1527
law 17985
subst 17573 1526 17506 17984 17986
subst 17089 17507 17099 17572 17987
subst 17089 17099 1531 17502 17988
gen 17989
gen 17990
gen 17991
gen 17992
mp 1536 17086 17993
intro 17994
imp 432 15929
all 17996
imp 17997 89
all 17998
imp 17999 89
imp 219 18000
all 18001
spec 18001 1 3158
spec 107 1 3158
mp 107 18003 18004
intro 18005
imp 414 15929
all 18007
imp 18008 89
all 18009
imp 18010 89
imp 299 18011
imp 18001 18012
all 18013
imp 6918 1514
all 18015
imp 18016 89
all 18017
imp 18018 89
imp 112 18019
ind 18001
* 6 127
s 18022
* 18023 1
* 1350 0
s 18025
= 18024 18026
imp 18027 89
all 18028
imp 18029 89
imp 6918 18030
all 18031
spec 18017 0 3158
imp 112 201
imp 1348 18034
spec 6065 0 6066
spec 18035 1 18036
mp 6918 18037 3158
mp 112 18038 6688
mp 195 8559 18039
intro 18040
dne 18041
intro 18042
gen 18043
mp 18032 18033 18044
intro 18045
intro 18046
mp 18020 18021 18047
spec 15508 5 15509
mp 117 18049 15511
mp 299 18050 3158
mp 219 3158 18051
* 9401 17
s 18053
= 15937 18054
imp 18055 89
all 18056
imp 18057 89
imp 7121 18058
all 18059
imp 18060 89
all 18061
imp 18062 89
* 1472 5
= 18064 16120
imp 18065 89
all 18066
imp 18067 89
imp 18068 89
all 18069
* 1585 5
= 18071 16131
imp 18072 89
all 18073
imp 18074 89
imp 18075 89
all 18076
imp 18077 89
imp 345 18078
imp 6215 18079
imp 15155 18080
imp 2876 18081
imp 14769 7345
imp 256 18083
all 18084
* 1730 5
s 16156
= 18086 18087
imp 18088 89
all 18089
imp 18090 89
imp 18091 89
all 18092
imp 18093 89
imp 299 18094
imp 15271 18095
imp 18085 18096
imp 4971 18097
all 18098
imp 1464 7360
imp 256 18100
all 18101
* 1763 5
* 2475 1
s 18104
= 18103 18105
imp 18106 89
all 18107
imp 18108 89
imp 18109 89
all 18110
imp 18111 89
imp 299 18112
imp 794 18113
imp 18102 18114
imp 5024 18115
all 18116
all 18117
spec 1488 127 3158
spec 18118 17 18119
spec 18099 17 18120
spec 18082 5 18121
mp 760 18122 3158
mp 1467 18123 3158
mp 6211 18124 6257
mp 1785 18125 3158
* 16242 17
s 18127
= 16268 18128
imp 18129 89
all 18130
imp 18131 89
imp 7195 18132
all 18133
imp 18134 89
all 18135
imp 18136 89
* 7123 1
* 15397 17
s 18139
= 18138 18140
imp 18141 89
all 18142
imp 18143 89
imp 7731 18144
all 18145
imp 18146 89
all 18147
imp 18148 89
* 142 18128
+ 18150 17
* 16242 18151
s 18152
= 16268 18153
imp 18154 89
all 18155
imp 18156 89
imp 7195 18157
all 18158
* 17 16120
+ 18160 1
spec 18147 18161 3158
* 1763 1
= 18163 5
imp 18164 89
all 18165
imp 18166 89
s 16343
* 15986 18168
* 127 18168
+ 18170 5
* 9401 18171
s 18172
= 1 18153
* 16242 1
s 18175
* 142 18176
+ 18177 1
* 16242 18178
s 18179
* 16244 18176
= 18180 18181
* 15397 1
s 18183
* 5 18184
+ 18185 1
* 15397 18186
s 18187
* 15397 5
s 18189
* 18190 18184
= 18188 18191
all 18192
spec 1499 9401 3158
spec 18193 127 18194
spec 18182 5 18195
refl 18173
law 18197
subst 18174 18173 18169 18196 18198
imp 4216 89
* 16244 18128
= 16268 18201
imp 18202 89
all 18203
imp 18204 89
* 15397 547
s 18206
= 18163 18207
imp 18208 89
all 18209
imp 18210 89
* 18207 5
= 18163 18212
imp 18213 89
all 18214
imp 18215 89
imp 18211 18216
= 16201 17
imp 18218 89
all 18219
imp 18220 89
= 16201 69
imp 18222 89
all 18223
imp 18224 89
imp 18221 18225
all 18226
* 208 827
s 18228
spec 896 18229 3158
spec 18227 15986 18230
spec 18217 18168 18231
= 18138 18207
imp 18233 89
all 18234
imp 18235 89
imp 4988 18236
spec 18237 1 3158
spec 225 1 3158
spec 224 142 18239
spec 322 142 6669
mp 7195 18241 3158
mp 14621 18240 18242
mp 18200 18243 3158
mp 710 18238 18244
mp 16272 18232 18245
mp 18205 3158 18246
intro 18247
* 15397 127
s 18249
* 18207 18250
= 18138 18251
imp 18252 89
all 18253
imp 18254 89
subst 310 1 142 3158 4554
* 1834 1735
s 18257
* 18258 1
= 18259 5
imp 18260 89
all 18261
imp 18262 89
* 18168 15986
= 1 18201
* 16244 1
* 1 16244
= 18266 18267
spec 66 15986 3158
spec 18268 18168 18269
refl 18169
law 18271
subst 18265 18169 18264 18270 18272
* 14469 1
= 18274 18128
imp 18275 89
all 18276
imp 18277 89
= 18259 18250
imp 18279 89
all 18280
imp 18281 89
* 18250 5
= 18259 18283
imp 18284 89
all 18285
imp 18286 89
imp 18282 18287
* 7196 1768
s 18289
* 18290 1
= 18291 17
imp 18292 89
all 18293
imp 18294 89
= 18291 69
imp 18296 89
all 18297
imp 18298 89
imp 18295 18299
all 18300
spec 896 14440 3158
spec 18301 18168 18302
spec 18288 15986 18303
* 14440 17
= 18305 18168
spec 18276 17 3158
mp 18306 18307 3158
intro 18308
mp 18278 18304 18309
subst 18263 18264 18169 18273 18310
subst 18255 142 1 18256 18311
mp 18205 3158 18312
intro 18313
mp 18200 18248 18314
intro 18315
dne 18316
subst 18167 18169 18173 18199 18317
intro 18318
gen 18319
mp 18159 18162 18320
intro 18321
mp 18149 3158 18322
intro 18323
gen 18324
mp 18067 3158 18325
intro 18326
dne 18327
mp 18137 3158 18328
intro 18329
gen 18330
mp 18070 18126 18331
intro 18332
dne 18333
mp 18063 3158 18334
intro 18335
gen 18336
mp 17999 18052 18337
intro 18338
dne 18339
intro 18340
intro 18341
gen 18342
mp 18014 18048 18343
mp 18002 18006 18344
intro 18345
intro 18346
gen 18347
gen 18348
mp 1523 17995 18349
intro 18350
s 163
* 17 18352
+ 18353 5
* 127 18354
s 18355
= 18356 1
* 5 1167
* 1 18358
+ 7937 2501
+ 18359 18360
+ 51 18361
s 646
* 18363 18352
= 1 18364
= 18364 1
+ 51 2501
+ 51 7937
* 18367 18368
+ 51 851
+ 51 6776
* 18370 18371
= 18372 1
+ 18359 2501
+ 18368 18374
* 5 17092
+ 18376 851
+ 18371 18377
= 18378 1
+ 7937 18374
+ 51 18380
+ 6776 18377
+ 51 18382
= 18383 252
+ 18376 1
+ 6776 18385
+ 6776 1
+ 18376 18387
= 18386 18388
+ 846 8
+ 846 1
+ 5 18391
= 18390 18392
all 18393
spec 34 7937 3158
spec 18394 18359 18395
spec 18389 2501 18396
refl 18381
law 18398
subst 18384 18380 18361 18397 18399
+ 18371 1
+ 51 18387
= 18401 18402
spec 8360 7937 8361
spec 18403 18374 18404
subst 18379 18381 18362 18400 18405
* 51 18368
* 2501 18368
+ 18407 18408
* 51 18371
* 851 18371
+ 18410 18411
= 18412 1
+ 18368 18408
+ 18371 18411
= 18415 18401
= 18411 1
+ 2501 18359
+ 1 851
= 2366 18419
spec 15 2501 3158
spec 18420 18359 18421
* 2501 7937
+ 17392 18423
* 851 51
* 851 6776
+ 18425 18426
= 18427 1
+ 2501 18423
+ 851 18426
= 18430 2366
= 18426 1
* 1 1167
* 5 18433
* 5 10395
* 17 18435
= 18436 1
* 64 1167
spec 10458 1167 10460
* 59 1167
* 69 10395
* 1 10395
= 18441 18442
refl 18440
law 18444
subst 18443 59 64 7940 18445
= 1 18441
spec 84 1167 10474
subst 18447 18440 18434 18448 18445
subst 18437 18440 18438 18446 18449
subst 18437 18438 18359 18439 18450
* 17 7937
* 5 18452
* 127 6776
* 17 18454
= 18455 70
= 18454 1
* 7937 17
* 6776 1
* 5 272
= 18459 18460
spec 85 17 10459
spec 18461 17 18462
* 70 17
* 163 127
= 18465 2002
= 272 2002
spec 66 17 3158
spec 18467 1 18468
refl 18464
law 18470
subst 18466 70 7937 18469 18471
= 1 18465
spec 17331 1 17332
spec 10471 17 18474
subst 18473 18464 18452 18475 18471
subst 18457 18464 18458 18472 18476
subst 18457 18458 18433 18463 18477
refl 18453
law 18479
subst 18456 18452 18433 18478 18480
* 17 272
= 17415 18482
spec 10472 17 10473
spec 18483 7937 18484
subst 18432 18453 18434 18481 18485
subst 18432 18434 18359 18451 18486
refl 18429
law 18488
subst 18431 18423 18359 18487 18489
+ 1 18426
= 18427 18491
spec 53 2501 3158
refl 18424
law 18494
subst 18492 17392 2501 18493 18495
subst 18428 18429 18418 18490 18496
* 851 252
+ 18425 17415
= 18498 18499
* 6774 8
* 6774 5
+ 18502 17328
= 18501 18503
all 18504
spec 74 2501 3158
spec 18505 51 18506
spec 18500 7937 18507
subst 18417 18424 18418 18497 18508
subst 18417 18418 18374 18422 18509
refl 18414
law 18511
subst 18416 18408 18374 18510 18512
+ 1 18411
= 18412 18514
= 18410 1
* 51 7937
+ 1066 18517
* 51 6776
+ 1066 18519
= 18520 1
+ 51 18517
+ 51 18519
= 18523 252
spec 56 7937 3158
refl 18522
law 18526
subst 18524 18517 7937 18525 18527
+ 1 18519
= 18520 18529
refl 18518
law 18531
subst 18530 1066 51 8457 18532
subst 18521 18522 18368 18528 18533
spec 8464 7937 8470
subst 18516 18518 18368 18534 18535
refl 18409
law 18537
subst 18515 18407 18368 18536 18538
subst 18413 18414 18375 18513 18539
* 18370 1
+ 55 17415
= 18541 18542
spec 6625 2501 6626
spec 18543 18368 18544
subst 18373 18409 18375 18540 18545
subst 18373 18375 18362 18406 18546
* 18367 1490
* 18370 18352
= 18549 18541
= 18352 1
+ 7937 51
+ 1 6776
= 18387 18553
spec 15 7937 3158
spec 18554 51 18555
s 7937
+ 6776 51
= 1 18558
= 18558 1
+ 7937 0
s 18561
+ 6776 0
s 18563
= 18564 208
add0 7937
law 18566
refl 18562
law 18568
subst 18565 18561 7937 18567 18569
addS 7937 0
law 18571
subst 18560 18562 18557 18570 18572
refl 18552
law 18574
subst 18559 18552 18557 18573 18575
= 18352 208
refl 1490
law 18578
subst 18577 70 7937 18469 18579
subst 18551 18557 18552 18576 18580
subst 18551 18552 18368 18556 18581
refl 18548
law 18583
subst 18550 1490 18368 18582 18584
* 1 18352
= 18364 18586
= 18363 1
+ 2501 51
spec 18420 51 18421
+ 851 51
= 1 18591
= 18591 1
+ 2501 0
s 18594
+ 851 0
s 18596
= 18597 208
add0 2501
law 18599
refl 18595
law 18601
subst 18598 18594 2501 18600 18602
addS 2501 0
law 18604
subst 18593 18595 2502 18603 18605
refl 18589
law 18607
subst 18592 18589 2502 18606 18608
= 18363 208
spec 18467 5 18468
refl 1495
law 18612
subst 18610 69 2501 18611 18613
subst 18588 2502 18589 18609 18614
subst 18588 18589 18367 18590 18615
refl 1496
law 18617
subst 18587 1495 18367 18616 18618
subst 18366 18548 18369 18585 18619
subst 18366 18369 18362 18547 18620
subst 18365 1496 18362 18621 18618
+ 18361 51
+ 6776 851
+ 18376 18624
+ 18625 51
= 18626 1
+ 51 18360
+ 18359 18628
+ 18376 252
+ 51 18385
= 18630 18631
* 17 17113
+ 18633 8
+ 18633 1
+ 5 18635
= 18634 18636
all 18637
spec 34 18359 3158
spec 18638 51 18639
spec 18632 18360 18640
+ 18360 51
+ 18359 18642
+ 18624 51
+ 18376 18644
= 18645 18385
= 18644 1
+ 7937 18367
+ 6776 252
= 18649 18402
spec 18394 51 18395
spec 18650 2501 18651
+ 7937 18589
+ 6776 18591
= 18654 18387
refl 18653
law 18656
subst 18655 18589 18367 18590 18657
+ 18624 1
+ 6776 2366
= 18659 18660
+ 846 5
+ 18662 1
= 18663 18390
all 18664
spec 23 7937 3158
spec 18665 2501 18666
spec 18661 51 18667
subst 18647 18653 18648 18658 18668
subst 18647 18648 18628 18652 18669
refl 18643
law 18671
subst 18646 18642 18628 18670 18672
+ 18625 1
+ 18376 18659
= 18674 18675
+ 18633 5
+ 18677 1
= 18678 18634
all 18679
spec 23 18359 3158
spec 18680 18360 18681
spec 18676 51 18682
subst 18627 18643 18629 18673 18683
subst 18627 18629 18362 18641 18684
s 18361
= 1 18626
+ 18361 0
s 18688
+ 18625 0
s 18690
= 18691 208
add0 18361
law 18693
refl 18689
law 18695
subst 18692 18688 18361 18694 18696
addS 18361 0
law 18698
subst 18627 18689 18686 18697 18699
refl 18623
law 18701
subst 18687 18623 18686 18700 18702
= 18356 208
= 18355 1
+ 10505 5
+ 1 18706
* 17 18707
* 5 851
+ 18709 17
+ 5 18710
* 127 18711
= 18712 1
* 17 18706
+ 70 18714
* 127 18710
+ 163 18716
= 18717 1
+ 7937 18714
+ 6776 18716
= 18720 18387
= 18716 1
* 17 10505
+ 18723 69
* 127 18709
+ 18725 646
= 18726 1
+ 18359 69
+ 18376 646
= 18729 18385
refl 18728
law 18731
subst 18730 69 2501 18611 18732
+ 1 646
= 18726 18734
= 18725 1
* 1 10451
* 5 17773
= 18738 59
= 17773 1
* 2501 17
spec 18483 17 18484
= 17779 2002
refl 10463
law 18744
subst 18743 69 2501 18611 18745
= 1 17779
* 127 70
= 804 18748
spec 17331 5 17332
spec 18749 17 18750
subst 18747 10463 10451 18751 18745
subst 18740 10463 18741 18746 18752
subst 18740 18741 18358 18742 18753
refl 18737
law 18755
subst 18739 10451 18358 18754 18756
* 7937 2501
spec 18461 2501 18462
* 70 2501
* 163 851
= 18761 17091
refl 18760
law 18763
subst 18762 70 7937 18469 18764
= 1 18761
spec 10471 2501 18474
subst 18766 18760 18723 18767 18764
subst 18736 18760 18758 18765 18768
subst 18736 18758 18737 18759 18769
subst 18736 18737 18359 18757 18770
refl 18724
law 18772
subst 18735 18723 18359 18771 18773
subst 18727 18728 18374 18733 18774
+ 18709 1
* 127 18776
+ 18725 272
= 18777 18778
spec 17301 10505 17302
spec 18779 5 18780
subst 18722 18724 18374 18775 18781
refl 18719
law 18783
subst 18721 18714 18374 18782 18784
+ 1 18716
= 18717 18786
refl 18715
law 18788
subst 18787 70 7937 18469 18789
subst 18718 18719 18380 18785 18790
spec 17301 1 17302
spec 16521 18706 18792
subst 18713 18715 18380 18791 18793
subst 18713 18380 18361 18397 18794
= 18355 272
= 18354 1
+ 18706 1
+ 18710 5
= 18799 1
+ 10505 13
+ 18709 8
+ 5 18776
= 18802 18803
* 17 6774
+ 18805 8
+ 18805 1
+ 5 18807
= 18806 18808
all 18809
spec 34 10505 3158
spec 18810 1 18811
spec 18804 5 18812
+ 10505 8
+ 18709 18
= 18815 18776
refl 18814
law 18817
subst 18816 8 13 3232 18818
+ 18710 1
+ 18709 25
= 18820 18821
+ 18805 5
+ 18823 1
= 18824 18806
all 18825
spec 23 10505 3158
spec 18826 5 18827
spec 18822 1 18828
subst 18800 18814 18801 18819 18829
subst 18800 18801 18707 18813 18830
= 18354 13
= 18353 1
* 5 18368
* 17 18371
= 18835 1
+ 5 10505
spec 3230 10505 3231
* 5 7937
+ 16505 18839
* 17 6776
+ 16508 18841
= 18842 1
+ 5 18839
+ 17 18841
= 18845 25
= 18841 1
* 64 17
spec 10458 17 10460
* 59 17
* 69 127
= 18851 2002
refl 18850
law 18853
subst 18852 59 64 7940 18854
= 1 18851
spec 84 17 10474
subst 18856 18850 18839 18857 18854
subst 18847 18850 18848 18855 18858
subst 18847 18848 10505 18849 18859
refl 18844
law 18861
subst 18846 18839 10505 18860 18862
+ 1 18841
= 18842 18864
refl 18840
law 18866
subst 18865 16505 5 11994 18867
subst 18843 18844 18837 18863 18868
spec 16537 7937 16538
subst 18836 18840 18837 18869 18870
subst 18836 18837 18706 18838 18871
= 18353 70
refl 1491
law 18874
subst 18873 1490 18368 18582 18875
subst 18833 18834 18706 18872 18876
refl 1492
law 18878
subst 18832 1491 18706 18877 18879
subst 18797 18798 18707 18831 18880
refl 1493
law 18882
subst 18796 1492 18707 18881 18883
subst 18705 18708 18361 18795 18884
refl 1494
law 18886
subst 18704 1493 18361 18885 18887
subst 18357 18686 18623 18703 18888
subst 18357 18623 18362 18685 18889
subst 18357 18362 1496 18622 18890
gen 18891
gen 18892
gen 18893
mp 1500 18351 18894
intro 18895
* 2316 5
* 14440 1
s 18898
= 18897 18899
imp 18900 89
all 18901
imp 18902 89
imp 18903 89
all 18904
imp 18905 89
= 58 547
imp 18907 89
all 18908
spec 15154 208 3158
spec 408 1 3158
mp 408 18910 18911
= 128 142
imp 18913 89
all 18914
imp 18915 89
spec 6061 127 6067
+ 208 5
= 18918 17
spec 430 5 3158
+ 6 17
= 18921 1
+ 51 13
+ 183 5
= 1 18924
= 18924 1
+ 8420 5
= 18927 1
+ 51 18
= 18929 252
refl 8358
law 18931
subst 18930 8 13 3232 18932
spec 8434 1 8435
subst 18928 8358 18923 18933 18934
= 18924 13
refl 7
law 18937
subst 18936 6 6621 8502 18938
subst 18926 8357 18923 18935 18939
subst 18925 7 18923 18940 18938
+ 252 5
spec 8360 1 8361
spec 8359 5 18943
= 18921 42
= 6 1
spec 15 1 3158
spec 14 51 18947
= 1 3076
= 3076 1
s 4462
= 8490 208
add0 1
law 18953
refl 18951
law 18955
subst 18952 4462 1 18954 18956
addS 1 0
law 18958
subst 18950 18951 208 18957 18959
refl 8384
law 18961
subst 18949 8384 208 18960 18962
subst 18946 8384 252 18948 18963
refl 18918
law 18965
subst 18945 208 252 18964 18966
subst 18922 18942 18923 18944 18967
subst 18922 18923 7 18941 18968
subst 18922 7 17 3158 18969
mp 18919 18920 18970
intro 18971
mp 432 18917 18972
mp 18916 18973 3158
mp 345 18912 18974
* 6831 5
s 18274
= 18976 18977
imp 18978 89
all 18979
imp 18980 89
imp 18981 89
all 18982
imp 18983 89
* 2316 1
* 2315 2315
* 2315 18986
s 18987
= 18985 18988
imp 18989 89
all 18990
= 252 2315
imp 18992 89
all 18993
imp 18994 89
spec 1452 1468 3158
= 252 681
imp 18997 89
all 18998
imp 18999 89
imp 256 19000
imp 4744 19001
spec 1406 183 3158
spec 19002 547 19003
mp 4740 19004 16098
mp 4971 19005 3158
mp 18995 18996 19006
* 9386 5
s 18259
= 19008 19009
imp 19010 89
all 19011
imp 19012 89
imp 19013 89
all 19014
imp 19015 89
* 674 17
* 674 6830
* 19017 19018
+ 19019 5
* 6831 19020
= 19021 18977
imp 19022 89
all 19023
imp 19024 89
* 410 2315
* 10767 19026
+ 19027 1
spec 19014 19028 3158
* 2316 19028
* 14440 19027
s 19031
= 19030 19032
spec 19023 19027 3158
= 19021 1
* 2316 19027
+ 19036 18985
* 6831 19019
+ 19038 18976
= 19039 1
+ 19036 18988
* 6830 6830
* 6830 19042
s 19043
+ 19038 19044
= 19045 1
* 1584 19027
s 19047
+ 19036 19048
* 2350 19019
s 19050
+ 19038 19051
= 19052 1
+ 2316 1584
* 19054 19027
s 19055
+ 6831 2350
* 19057 19019
s 19058
* 1 19019
s 19060
= 19059 19061
= 1 14469
= 14469 1
+ 410 183
* 19065 827
s 19066
+ 674 410
* 19068 1590
s 19069
= 19070 1
+ 2315 1584
s 19072
= 1 19057
+ 6831 1
+ 6830 1
s 19076
= 19075 19077
spec 11 2315 3158
spec 19078 1584 19079
refl 19054
law 19081
subst 19074 19054 19073 19080 19082
= 19070 208
* 19068 1
+ 684 415
= 19085 19086
+ 676 5
* 19088 1
+ 15717 59
= 19089 19090
all 19091
spec 80 410 3158
spec 19092 183 19093
spec 19087 827 19094
refl 19067
law 19096
subst 19084 19066 19072 19095 19097
subst 19071 19073 19054 19083 19098
s 12102
= 14469 19100
+ 410 17
s 19102
= 1 19068
addS 410 17
law 19105
refl 19065
law 19107
subst 19104 19065 19103 19106 19108
= 676 208
+ 674 127
= 1 19111
refl 19102
law 19113
subst 19112 19102 142 3158 19114
refl 674
law 19116
subst 19110 142 19102 19115 19117
subst 16673 19103 19065 19109 19118
refl 14440
law 19120
subst 19101 674 19065 19119 19121
subst 19064 19067 19054 19099 19122
subst 19063 14440 19054 19123 19121
refl 19056
law 19125
subst 19062 19054 14440 19124 19126
+ 19036 19047
s 19128
+ 19038 19050
s 19130
= 19131 208
= 1 19058
* 19057 1
* 6831 1
* 2350 1
+ 19135 19136
= 19134 19137
+ 9386 5
* 19139 1
* 9386 1
+ 19141 59
= 19140 19142
all 19143
spec 80 2316 3158
spec 19144 1584 19145
spec 19138 19027 19146
refl 19055
law 19148
subst 19133 19055 19128 19147 19149
refl 19129
law 19151
subst 19132 19128 19055 19150 19152
addS 19036 19047
law 19154
subst 19053 19129 19056 19153 19155
subst 19053 19056 19032 19127 19156
+ 19038 208
= 19045 19158
= 1 19050
= 19050 1
* 183 10767
* 827 19026
* 19162 19163
* 1590 19018
* 1 19165
= 19166 19043
* 410 19017
= 1 19168
= 19168 1
* 183 5
* 410 19171
* 410 17
* 674 19173
= 19174 684
refl 19172
law 19176
subst 19175 19171 827 3158 19177
+ 18709 6776
+ 2501 19179
+ 5 19180
= 1 19174
= 19174 1
+ 5 2501
* 12274 19184
* 12318 17094
= 19186 1
+ 19184 19179
+ 17094 1
+ 17 2366
= 19189 19190
spec 8345 2501 8346
spec 19191 19179 19192
* 51 19184
* 127 19184
+ 19194 19195
* 51 17094
* 142 17094
+ 19197 19198
= 19199 1
+ 19184 19195
+ 17094 19198
= 19202 19189
= 19198 1
+ 6776 18709
+ 1 846
= 18391 19206
spec 15 6776 3158
spec 19207 18709 19208
* 127 2501
+ 163 19210
* 142 851
+ 161 19212
= 19213 1
+ 6776 19210
+ 846 19212
= 19216 18391
= 19212 1
* 5 646
* 17 701
= 19220 70
refl 19219
law 19222
subst 19221 646 851 6784 19223
* 6776 17
* 846 1
* 17 583
= 19226 19227
spec 10472 127 10473
spec 19228 17 19229
* 163 17
* 161 127
= 19232 2002
refl 19231
law 19234
subst 19233 163 6776 6781 19235
= 1 19232
* 161 1
* 142 70
= 19238 19239
spec 12224 5 12225
spec 19240 17 19241
subst 19237 19231 19210 19242 19235
subst 19218 19231 19225 19236 19243
subst 19218 19225 19219 19230 19244
subst 19218 19219 18709 19224 19245
refl 19215
law 19247
subst 19217 19210 18709 19246 19248
+ 1 19212
= 19213 19250
refl 19211
law 19252
subst 19251 163 6776 6781 19253
subst 19214 19215 19205 19249 19254
* 142 25
+ 161 583
= 19256 19257
* 547 8
+ 548 550
= 19259 19260
all 19261
spec 74 127 3158
spec 19262 5 19263
spec 19258 2501 19264
subst 19204 19211 19205 19255 19265
subst 19204 19205 19179 19209 19266
refl 19201
law 19268
subst 19203 19195 19179 19267 19269
+ 1 19198
= 19199 19271
= 19197 1
* 51 2501
+ 1330 19274
+ 8389 17852
= 19276 1
+ 5 19274
+ 17 17852
= 19279 25
spec 56 2501 3158
refl 19278
law 19282
subst 19280 19274 2501 19281 19283
+ 1 17852
= 19276 19285
refl 19275
law 19287
subst 19286 1330 5 8394 19288
subst 19277 19278 19184 19284 19289
spec 17872 2501 17873
subst 19273 19275 19184 19290 19291
refl 19196
law 19293
subst 19272 19194 19184 19292 19294
subst 19200 19201 19188 19270 19295
spec 17966 19184 17967
subst 19187 19196 19188 19296 19297
subst 19187 19188 19181 19193 19298
* 12274 19171
* 12318 19173
= 19301 17964
= 19173 1
* 8420 5
* 12274 17
= 19305 1
+ 1330 69
+ 8389 646
= 19308 1
+ 5 69
+ 17 646
= 19311 25
refl 19310
law 19313
subst 19312 69 2501 18611 19314
= 19308 18734
refl 19307
law 19317
subst 19316 1330 5 8394 19318
subst 19309 19310 19184 19315 19319
= 17946 17949
spec 6625 17 6626
spec 19321 5 19322
subst 19306 19307 19184 19320 19323
= 19173 7937
refl 19171
law 19326
subst 19325 183 8420 12309 19327
subst 19303 19304 19184 19324 19328
refl 19300
law 19330
subst 19302 19171 19184 19329 19331
* 1 19173
= 19174 19333
subst 19334 410 12274 17455 19177
subst 19183 19300 19185 19332 19335
subst 19183 19185 19181 19299 19336
subst 19182 19172 19181 19337 19177
+ 5 6776
* 8420 19339
+ 17 846
* 12274 19341
= 19342 1
+ 2501 18709
+ 19339 19344
+ 851 18805
+ 19341 19346
= 19347 1
+ 6776 19344
+ 5 19349
+ 846 19346
+ 17 19351
= 19352 25
= 19351 1
+ 2501 19205
+ 846 18805
+ 851 19356
= 19357 2366
refl 19355
law 19359
subst 19358 19205 19179 19209 19360
+ 846 2366
+ 851 18391
= 19362 19363
+ 1842 8
+ 1842 1
+ 5 19366
= 19365 19367
all 19368
spec 34 6776 3158
spec 19369 2501 19370
spec 19364 18709 19371
subst 19354 19355 19180 19361 19372
refl 19350
law 19374
subst 19353 19349 19180 19373 19375
+ 19341 1
+ 17 18391
= 19377 19378
spec 8345 6776 8346
spec 19379 19344 19380
subst 19348 19350 19181 19376 19381
* 51 19339
* 17 19339
+ 19383 19384
* 51 19341
* 127 19341
+ 19386 19387
= 19388 1
+ 19339 19384
+ 19341 19387
= 19391 19377
= 19387 1
+ 69 18841
* 127 846
+ 646 19395
= 19396 1
+ 2501 18841
+ 851 19395
= 19399 2366
= 19395 1
* 2501 127
spec 18483 127 18484
* 646 142
= 19404 6778
refl 18851
law 19406
subst 19405 69 2501 18611 19407
= 1 19404
spec 18749 127 18750
subst 19409 18851 18841 19410 19407
subst 19401 18851 19402 19408 19411
subst 19401 19402 18709 19403 19412
refl 19398
law 19414
subst 19400 18841 18709 19413 19415
+ 1 19395
= 19396 19417
refl 19394
law 19419
subst 19418 69 2501 18611 19420
subst 19397 19398 19344 19416 19421
* 127 25
+ 646 272
= 19423 19424
spec 17301 5 17302
spec 19425 6776 19426
subst 19393 19394 19344 19422 19427
refl 19390
law 19429
subst 19392 19384 19344 19428 19430
+ 1 19387
= 19388 19432
= 19386 1
+ 1330 18519
* 51 846
+ 8389 19436
= 19437 1
+ 5 18519
+ 17 19436
= 19440 25
spec 56 6776 3158
refl 19439
law 19443
subst 19441 18519 6776 19442 19444
+ 1 19436
= 19437 19446
refl 19435
law 19448
subst 19447 1330 5 8394 19449
subst 19438 19439 19339 19445 19450
spec 17872 6776 17873
subst 19434 19435 19339 19451 19452
refl 19385
law 19454
subst 19433 19383 19339 19453 19455
subst 19389 19390 19345 19431 19456
spec 19321 19339 19322
subst 19343 19385 19345 19457 19458
subst 19343 19345 19181 19382 19459
* 8420 10767
* 12274 19017
= 19462 17946
= 19017 1
* 12274 5
* 12318 17
= 19466 1
+ 1330 163
+ 8389 161
= 19469 1
+ 5 163
+ 17 161
= 19472 25
refl 19471
law 19474
subst 19473 163 6776 6781 19475
+ 1 161
= 19469 19477
refl 19468
law 19479
subst 19478 1330 5 8394 19480
subst 19470 19471 19339 19476 19481
spec 17966 5 17967
subst 19467 19468 19339 19482 19483
= 19017 7937
refl 10767
law 19486
subst 19485 410 12274 17455 19487
subst 19464 19465 19339 19484 19488
refl 19461
law 19490
subst 19463 10767 19339 19489 19491
* 1 19017
= 19168 19493
refl 19162
law 19495
subst 19494 183 8420 12309 19496
subst 19170 19461 19340 19492 19497
subst 19170 19340 19181 19460 19498
subst 19170 19181 19172 19338 19499
subst 19170 19172 2315 19178 19500
subst 19169 19162 2315 19501 19496
* 6830 1
= 19503 19043
= 1 19165
= 19165 1
* 827 410
* 19507 2315
* 1590 674
* 19509 6830
* 1 6830
= 19510 19511
= 3753 12102
spec 66 827 3158
spec 19513 410 19514
refl 19508
law 19516
subst 19512 19507 2315 19515 19517
= 1 19510
* 19509 1
* 1590 684
= 19520 19521
* 5054 1
* 1735 59
= 19523 19524
all 19525
spec 86 827 3158
spec 19526 410 19527
spec 19522 2315 19528
subst 19519 19508 19163 19529 19517
subst 19506 19508 18986 19518 19530
refl 19163
law 19532
subst 19505 19163 18986 19531 19533
refl 18987
law 19535
subst 19504 18986 19163 19534 19536
subst 19167 2315 19162 19502 19537
* 19017 1
* 2350 19539
* 19168 3753
= 19540 19541
* 7143 59
* 681 5056
= 19543 19544
all 19545
* 12988 59
* 1975 70
= 19547 19548
all 19549
all 19550
spec 1459 183 3158
spec 19551 827 19552
spec 19546 10767 19553
spec 19542 19026 19554
subst 19161 19164 18987 19538 19555
refl 19047
law 19557
subst 19160 19047 18987 19556 19558
refl 19041
law 19560
subst 19159 18987 19047 19559 19561
subst 19046 19049 19032 19157 19562
+ 19038 1
= 19039 19564
refl 19037
law 19566
subst 19565 18985 18988 3158 19567
subst 19040 19041 19032 19563 19568
+ 19019 1
* 6831 19570
+ 19038 19135
= 19571 19572
* 9386 8
+ 19008 19141
= 19574 19575
all 19576
spec 74 2316 3158
spec 19577 19027 19578
spec 19573 1 19579
subst 19035 19037 19032 19569 19580
mp 19033 19034 19581
intro 19582
mp 19025 19029 19583
intro 19584
mp 19016 3158 19585
intro 19586
gen 19587
mp 18991 19007 19588
intro 19589
dne 19590
mp 18984 3158 19591
intro 19592
gen 19593
mp 18909 18975 19594
intro 19595
dne 19596
mp 18906 3158 19597
intro 19598
gen 19599
mp 298 3158 19600
intro 19601
dne 19602
intro 19603
intro 19604
intro 19605
intro 19606
gen 19607
gen 19608
gen 19609
gen 19610
mp 1489 18896 19611
intro 19612
* 701 69
= 19614 1
* 127 83
* 127 69
* 142 19617
= 19618 1
* 127 10457
* 161 163
= 1 19621
spec 19240 70 19241
refl 1455
law 19624
subst 19622 1455 19620 19623 19625
= 19618 583
= 19617 1
* 17 163
= 1 19629
= 19629 1
= 19629 70
refl 10457
law 19633
subst 19632 70 7937 18469 19634
subst 19631 18839 10505 18860 19635
subst 19630 10457 10505 19636 19634
* 17 64
= 19210 1
= 19219 59
refl 10490
law 19641
subst 19640 69 2501 18611 19642
* 7937 5
spec 18461 5 18462
* 70 5
= 19231 7937
refl 19646
law 19648
subst 19647 70 7937 18469 19649
= 1 19231
spec 10471 5 18474
subst 19651 19646 19638 19652 19649
subst 19639 19646 19644 19650 19653
subst 19639 19644 10490 19645 19654
subst 19639 10490 10505 19643 19655
= 19617 272
refl 83
law 19658
subst 19657 59 64 7940 19659
subst 19628 19638 10505 19656 19660
subst 19628 10505 10457 19637 19661
refl 19616
law 19663
subst 19627 83 10457 19662 19664
subst 19619 19620 1455 19626 19665
spec 17788 59 17789
subst 19615 19616 1455 19666 19667
gen 19668
gen 19669
gen 19670
gen 19671
mp 1460 19613 19672
intro 19673
mp 256 8187 3158
* 183 1
* 17 1167
s 19677
= 19676 19678
imp 19679 89
all 19680
imp 19681 89
s 59
* 6 19683
= 19684 1447
spec 19680 19683 3158
s 64
* 208 19687
* 1 10431
s 19689
= 19688 19690
subst 472 5 208 3158 5866
* 6 5
s 19693
* 14100 19694
= 19695 1
+ 10431 19689
+ 10431 19697
+ 10431 19698
+ 1 19699
+ 1 19700
+ 1 19701
+ 51 19702
+ 51 19703
* 208 208
* 208 19705
s 19706
* 6 1076
s 19708
= 1 19709
= 19709 1
+ 19703 51
+ 992 1446
+ 992 19713
+ 992 19714
+ 5 19715
+ 5 19716
+ 5 19717
+ 51 19718
+ 19719 51
= 19720 1
+ 19702 51
+ 51 19722
+ 19718 51
+ 51 19724
= 19725 252
= 19724 1
+ 51 19701
+ 1 19728
spec 17902 19701 17904
+ 19701 51
+ 1 19731
+ 19717 51
+ 5 19733
= 19734 8
= 19733 1
+ 51 19700
+ 1 19737
spec 17902 19700 17904
+ 19700 51
+ 1 19740
+ 19716 51
+ 5 19742
= 19743 8
= 19742 1
+ 51 19699
+ 1 19746
spec 17902 19699 17904
+ 19699 51
+ 1 19749
+ 19715 51
+ 5 19751
= 19752 8
= 19751 1
+ 51 19698
+ 10431 19755
+ 992 252
+ 51 1082
= 19757 19758
+ 1167 8
+ 5 1168
= 19760 19761
all 19762
spec 34 10431 3158
spec 19763 51 19764
spec 19759 19698 19765
+ 19698 51
+ 10431 19767
+ 19714 51
+ 992 19769
= 19770 1082
= 19769 1
+ 51 19697
+ 10431 19773
spec 19759 19697 19765
+ 19697 51
+ 10431 19776
+ 19713 51
+ 992 19778
= 19779 1082
= 19778 1
+ 51 19689
+ 10431 19782
spec 19759 19689 19765
+ 19689 51
+ 10431 19785
+ 1446 51
+ 992 19787
= 19788 1082
+ 1446 1
+ 1 1446
= 19790 19791
spec 15 19689 3158
spec 19792 51 19793
refl 19786
law 19795
subst 19789 19785 19782 19794 19796
+ 19713 1
+ 992 19790
= 19798 19799
+ 1167 5
+ 19801 1
= 19802 19760
all 19803
spec 23 10431 3158
spec 19804 19689 19805
spec 19800 51 19806
subst 19781 19786 19783 19797 19807
subst 19781 19783 19773 19784 19808
refl 19777
law 19810
subst 19780 19776 19773 19809 19811
+ 19714 1
+ 992 19798
= 19813 19814
spec 19804 19697 19805
spec 19815 51 19816
subst 19772 19777 19774 19812 19817
subst 19772 19774 19755 19775 19818
refl 19768
law 19820
subst 19771 19767 19755 19819 19821
+ 19715 1
+ 992 19813
= 19823 19824
spec 19804 19698 19805
spec 19825 51 19826
subst 19754 19768 19756 19822 19827
subst 19754 19756 19746 19766 19828
refl 19750
law 19830
subst 19753 19749 19746 19829 19831
+ 19716 1
+ 5 19823
= 19833 19834
spec 22 19699 16455
spec 19835 51 19836
subst 19745 19750 19747 19832 19837
subst 19745 19747 19737 19748 19838
refl 19741
law 19840
subst 19744 19740 19737 19839 19841
+ 19717 1
+ 5 19833
= 19843 19844
spec 22 19700 16455
spec 19845 51 19846
subst 19736 19741 19738 19842 19847
subst 19736 19738 19728 19739 19848
refl 19732
law 19850
subst 19735 19731 19728 19849 19851
+ 19718 1
+ 5 19843
= 19853 19854
spec 22 19701 16455
spec 19855 51 19856
subst 19727 19732 19729 19852 19857
subst 19727 19729 19703 19730 19858
refl 19723
law 19860
subst 19726 19722 19703 19859 19861
+ 19719 1
+ 51 19853
= 19863 19864
spec 8360 19702 8361
spec 19865 51 19866
subst 19721 19723 19704 19862 19867
s 19703
= 1 19720
+ 19703 0
s 19871
+ 19719 0
s 19873
= 19874 208
add0 19703
law 19876
refl 19872
law 19878
subst 19875 19871 19703 19877 19879
addS 19703 0
law 19881
subst 19721 19872 19869 19880 19882
refl 19712
law 19884
subst 19870 19712 19869 19883 19885
= 19709 208
= 19708 1
+ 1 10431
+ 1 19889
+ 51 19890
* 252 19891
+ 5 992
+ 5 19893
+ 51 19894
* 6621 19895
= 19896 1
+ 1 19698
+ 19891 19898
+ 5 19714
+ 19895 19900
= 19901 1
+ 19890 19898
+ 51 19903
+ 19894 19900
+ 51 19905
= 19906 252
= 19905 1
+ 19889 19898
+ 1 19909
+ 19893 19900
+ 5 19911
= 19912 8
= 19911 1
+ 10431 19898
+ 1 19915
+ 992 19900
+ 5 19917
= 19918 8
+ 992 8
+ 5 1082
= 19920 19921
spec 19763 1 19764
spec 19922 19698 19923
refl 19916
law 19925
subst 19919 19915 19700 19924 19926
+ 19893 1
= 19928 19921
spec 22 10431 16455
spec 19929 19898 19930
subst 19914 19916 19701 19927 19931
refl 19910
law 19933
subst 19913 19909 19701 19932 19934
+ 19894 1
+ 5 19928
= 19936 19937
spec 22 19889 16455
spec 19938 19898 19939
subst 19908 19910 19702 19935 19940
refl 19904
law 19942
subst 19907 19903 19702 19941 19943
+ 19895 1
+ 51 19936
= 19945 19946
spec 8360 19890 8361
spec 19947 19898 19948
subst 19902 19904 19703 19944 19949
* 51 19891
* 1 19891
+ 19951 19952
* 51 19895
* 5 19895
+ 19954 19955
= 19956 1
+ 19891 19952
+ 19895 19955
= 19959 19945
= 19955 1
* 1 19890
+ 52 19962
* 5 19894
+ 16505 19964
= 19965 1
+ 1 19962
+ 5 19964
= 19968 8
= 19964 1
* 1 19889
+ 10431 19971
* 5 19893
+ 992 19973
= 19974 1082
* 5 8
+ 992 59
= 19976 19977
spec 73 1 16558
spec 19978 10431 19979
refl 19972
law 19981
subst 19975 19971 19697 19980 19982
spec 19978 19889 19979
subst 19970 19972 19698 19983 19984
refl 19967
law 19986
subst 19969 19962 19698 19985 19987
+ 1 19964
= 19965 19989
refl 19963
law 19991
subst 19990 52 1 16566 19992
subst 19966 19967 19898 19988 19993
spec 16573 19890 16574
subst 19961 19963 19898 19994 19995
refl 19958
law 19997
subst 19960 19952 19898 19996 19998
+ 1 19955
= 19956 20000
= 19954 1
* 51 19890
+ 1066 20003
* 51 19894
+ 1066 20005
= 20006 1
+ 51 20003
+ 51 20005
= 20009 252
= 20005 1
* 51 19889
+ 55 20012
* 51 19893
+ 1330 20014
= 20015 1
+ 1 20012
+ 5 20014
= 20018 8
= 20014 1
* 51 10431
+ 55 20021
* 51 992
+ 1330 20023
= 20024 1
+ 1 20021
+ 5 20023
= 20027 8
spec 56 10431 3158
refl 20026
law 20030
subst 20028 20021 10431 20029 20031
+ 1 20023
= 20024 20033
refl 20022
law 20035
subst 20034 55 1 6610 20036
subst 20025 20026 19889 20032 20037
spec 8468 1 8469
spec 8467 10431 20039
subst 20020 20022 19889 20038 20040
refl 20017
law 20042
subst 20019 20012 19889 20041 20043
+ 1 20014
= 20015 20045
refl 20013
law 20047
subst 20046 55 1 6610 20048
subst 20016 20017 19890 20044 20049
spec 8467 19889 20039
subst 20011 20013 19890 20050 20051
refl 20008
law 20053
subst 20010 20003 19890 20052 20054
+ 1 20005
= 20006 20056
refl 20004
law 20058
subst 20057 1066 51 8457 20059
subst 20007 20008 19891 20055 20060
spec 8464 19890 8470
subst 20002 20004 19891 20061 20062
refl 19953
law 20064
subst 20001 19951 19891 20063 20065
subst 19957 19958 19899 19999 20066
spec 6625 1 6626
spec 6624 19891 20068
subst 19897 19953 19899 20067 20069
subst 19897 19899 19703 19950 20070
* 252 19705
* 6621 1076
= 20073 6622
= 1076 1
* 252 252
* 6621 6621
= 20077 1
+ 252 19889
spec 8359 19889 18943
* 1 252
+ 8462 20081
* 5 6621
+ 8438 20083
= 20084 1
+ 252 20081
+ 6621 20083
= 20087 8357
= 20083 1
+ 52 10431
+ 16505 992
+ 1 992
= 20091 20092
refl 20090
law 20094
subst 20093 52 1 16566 20095
spec 16573 1 16574
subst 20089 20090 19889 20096 20097
refl 20086
law 20099
subst 20088 20081 19889 20098 20100
+ 1 20083
= 20084 20102
= 8438 1
= 8447 1
+ 51 55
= 8450 252
refl 20106
law 20108
subst 20107 55 1 6610 20109
= 8447 6614
refl 8463
law 20112
subst 20111 1066 51 8457 20113
subst 20105 20106 252 20110 20114
spec 8464 1 8470
subst 20104 8463 252 20115 20116
refl 20082
law 20118
subst 20103 8462 252 20117 20119
subst 20085 20086 20079 20101 20120
spec 6624 252 20068
subst 20078 20082 20079 20121 20122
subst 20078 20079 19891 20080 20123
* 252 208
* 6621 6
= 20126 6622
refl 20125
law 20128
subst 20127 208 252 18964 20129
* 1 6
= 1076 20131
refl 19705
law 20133
subst 20132 208 252 18964 20134
subst 20075 20125 20076 20130 20135
subst 20075 20076 19891 20124 20136
refl 20072
law 20138
subst 20074 19705 19891 20137 20139
* 1 1076
= 19708 20141
refl 19706
law 20143
subst 20142 208 252 18964 20144
subst 19888 20072 19892 20140 20145
subst 19888 19892 19703 20071 20146
refl 19707
law 20148
subst 19887 19706 19703 20147 20149
subst 19711 19869 19712 19886 20150
subst 19711 19712 19704 19868 20151
subst 19710 19707 19704 20152 20149
+ 51 252
+ 51 19889
* 20154 20155
+ 51 6621
+ 51 19893
* 20157 20158
= 20159 1
+ 1 19898
+ 51 20161
+ 20155 20162
+ 5 19900
+ 51 20164
+ 20158 20165
= 20166 1
+ 19889 20162
+ 51 20168
+ 19893 20165
+ 51 20170
= 20171 252
= 20170 1
+ 10431 20162
+ 1 20174
+ 992 20165
+ 5 20176
= 20177 8
= 20176 1
+ 10431 20161
+ 51 20180
+ 992 20164
+ 51 20182
= 20183 252
= 20182 1
spec 19922 19898 19923
subst 20185 19916 19701 19927 20186
refl 20181
law 20188
subst 20184 20180 19701 20187 20189
spec 19759 20161 19765
subst 20179 20181 19728 20190 20191
refl 20175
law 20193
subst 20178 20174 19728 20192 20194
spec 19929 20162 19930
subst 20173 20175 19729 20195 20196
subst 20173 19729 19703 19730 20197
refl 20169
law 20199
subst 20172 20168 19703 20198 20200
+ 20158 1
+ 51 19928
= 20202 20203
spec 8360 19889 8361
spec 20204 20162 20205
subst 20167 20169 19704 20201 20206
* 51 20155
* 252 20155
+ 20208 20209
* 51 20158
* 6621 20158
+ 20211 20212
= 20213 1
+ 20155 20209
+ 20158 20212
= 20216 20202
= 20212 1
+ 1 19697
+ 20155 20219
+ 5 19713
+ 20158 20221
= 20222 1
+ 19889 20219
+ 51 20224
+ 19893 20221
+ 51 20226
= 20227 252
= 20226 1
+ 10431 20219
+ 1 20230
+ 992 20221
+ 5 20232
= 20233 8
spec 19922 19697 19923
refl 20231
law 20236
subst 20234 20230 19898 20235 20237
spec 19929 20219 19930
subst 20229 20231 20161 20238 20239
refl 20225
law 20241
subst 20228 20224 20161 20240 20242
spec 20204 20219 20205
subst 20223 20225 20162 20243 20244
* 1 20155
+ 20208 20246
* 5 20158
+ 20211 20248
= 20249 1
+ 20155 20246
+ 20158 20248
= 20252 20202
= 20248 1
+ 52 19971
+ 16505 19973
= 20256 1
+ 1 19971
+ 5 19973
= 20259 8
refl 20258
law 20261
subst 20260 19971 19697 19980 20262
+ 1 19973
= 20256 20264
refl 20255
law 20266
subst 20265 52 1 16566 20267
subst 20257 20258 20219 20263 20268
spec 16573 19889 16574
subst 20254 20255 20219 20269 20270
refl 20251
law 20272
subst 20253 20246 20219 20271 20273
+ 1 20248
= 20249 20275
= 20211 1
+ 1066 20012
+ 1066 20014
= 20279 1
+ 51 20012
+ 51 20014
= 20282 252
refl 20281
law 20284
subst 20283 20012 19889 20041 20285
= 20279 20045
refl 20278
law 20288
subst 20287 1066 51 8457 20289
subst 20280 20281 20155 20286 20290
spec 8464 19889 8470
subst 20277 20278 20155 20291 20292
refl 20247
law 20294
subst 20276 20208 20155 20293 20295
subst 20250 20251 20220 20274 20296
spec 6624 20155 20068
subst 20218 20247 20220 20297 20298
subst 20218 20220 20162 20245 20299
refl 20215
law 20301
subst 20217 20209 20162 20300 20302
+ 1 20212
= 20213 20304
refl 20210
law 20306
subst 20305 20208 20155 20293 20307
subst 20214 20215 20163 20303 20308
* 20157 1
+ 55 6622
= 20310 20311
spec 6625 252 6626
spec 20312 20155 20313
subst 20160 20210 20163 20309 20314
subst 20160 20163 19704 20207 20315
* 208 1
s 20317
* 20154 20318
* 20157 19694
= 20320 20310
= 19694 1
+ 19889 51
+ 19893 51
= 20324 1
+ 51 10431
+ 1 20326
spec 17902 10431 17904
+ 10431 51
+ 1 20329
+ 992 51
+ 5 20331
= 20332 8
= 1082 20092
spec 15 10431 3158
spec 20334 51 20335
refl 20330
law 20337
subst 20333 20329 20326 20336 20338
spec 19929 51 19930
subst 20325 20330 20327 20339 20340
subst 20325 20327 20155 20328 20341
s 19889
= 1 20324
+ 19889 0
s 20345
+ 19893 0
s 20347
= 20348 208
add0 19889
law 20350
refl 20346
law 20352
subst 20349 20345 19889 20351 20353
addS 19889 0
law 20355
subst 20325 20346 20343 20354 20356
refl 20323
law 20358
subst 20344 20323 20343 20357 20359
= 19694 208
= 19693 1
* 252 1
* 6621 5
= 20364 1
+ 55 10431
+ 1330 992
= 20367 20092
refl 20366
law 20369
subst 20368 55 1 6610 20370
spec 6624 1 20068
subst 20365 20366 19889 20371 20372
= 19693 64
refl 20317
law 20375
subst 20374 208 252 18964 20376
subst 20362 20363 19889 20373 20377
refl 20318
law 20379
subst 20361 20317 19889 20378 20380
subst 20322 20343 20323 20360 20381
subst 20322 20323 20155 20342 20382
refl 20319
law 20384
subst 20321 20318 20155 20383 20385
* 1 19694
= 19695 20387
s 208
= 14100 1
+ 252 51
+ 6621 51
= 20392 1
+ 51 8384
+ 51 3076
= 20395 252
refl 20394
law 20397
subst 20396 8384 252 18948 20398
spec 8359 51 18943
subst 20393 20394 20154 20399 20400
s 252
= 1 20392
+ 252 0
s 20404
+ 6621 0
s 20406
= 20407 208
add0 252
law 20409
refl 20405
law 20411
subst 20408 20404 252 20410 20412
addS 252 0
law 20414
subst 20393 20405 20402 20413 20415
refl 20391
law 20417
subst 20403 20391 20402 20416 20418
= 14100 208
refl 20389
law 20421
subst 20420 208 252 18964 20422
subst 20390 20402 20391 20419 20423
subst 20390 20391 20154 20401 20424
* 20389 20318
refl 20426
law 20427
subst 20388 20389 20154 20425 20428
subst 19696 20319 20156 20386 20429
subst 19696 20156 19704 20316 20430
subst 19696 19704 19707 20153 20431
subst 19691 208 5 19692 20432
mp 19685 19686 20433
intro 20434
mp 19682 3158 20435
intro 20436
gen 20437
mp 211 19675 20438
intro 20439
dne 20440
intro 20441
gen 20442
mp 1453 19674 20443
intro 20444
imp 1434 89
all 20446
= 15529 17
imp 20448 89
all 20449
imp 20450 89
imp 20451 89
imp 1662 20452
imp 20453 89
imp 20454 89
all 20455
imp 20456 89
* 208 5
spec 427 20458 3158
spec 20457 17 20459
imp 1670 89
all 20461
imp 20462 89
spec 20461 1 3158
imp 15536 1670
* 1469 1
+ 20466 5
= 20467 827
imp 20468 89
all 20469
imp 20470 89
imp 20471 89
imp 2464 20472
imp 20473 89
imp 20474 2473
all 20475
= 1427 1590
imp 20477 89
all 20478
imp 20479 89
imp 20480 89
imp 1354 20481
imp 20482 89
= 1590 1356
imp 20484 89
all 20485
imp 20486 89
imp 20487 89
imp 1354 20488
imp 20489 89
imp 20483 20490
all 20491
all 20492
spec 1438 127 3158
spec 20493 17 20494
spec 20476 5 20495
spec 20465 1 20496
mp 1434 20497 3158
mp 1363 20464 20498
intro 20499
mp 20463 3158 20500
intro 20501
gen 20502
mp 20447 20460 20503
intro 20504
dne 20505
gen 20506
gen 20507
gen 20508
mp 1445 20445 20509
intro 20510
mp 1433 3158 15659
intro 20512
dne 20513
mp 1354 3158 20514
mp 1431 3158 3158
intro 20516
intro 20517
mp 1433 3158 20518
intro 20519
dne 20520
spec 1544 1 3158
= 1 15672
subst 20523 1427 142 3158 15682
subst 5265 1427 1356 15683 20524
mp 1357 20522 20525
intro 20526
mp 1546 3158 20527
intro 20528
gen 20529
mp 1430 20521 20530
intro 20531
dne 20532
mp 1360 20515 20533
intro 20534
intro 20535
gen 20536
gen 20537
gen 20538
gen 20539
mp 1439 20511 20540
intro 20541
= 8 410
imp 20543 89
all 20544
imp 20545 89
imp 20546 295
imp 256 20547
all 20548
imp 20549 1415
imp 20550 89
imp 20551 89
imp 256 20552
imp 20553 89
imp 20554 89
all 20555
imp 20556 89
imp 1423 20557
all 20558
imp 390 295
imp 256 20560
all 20561
imp 20562 215
imp 20563 89
imp 20564 89
imp 256 20565
imp 20566 89
imp 20567 89
all 20568
imp 20569 89
ind 1423
= 59 183
imp 20572 89
all 20573
imp 20574 89
imp 390 20575
imp 256 20576
all 20577
imp 117 89
imp 20578 20579
imp 20580 89
imp 20581 89
imp 408 20582
imp 20583 89
spec 20568 208 3158
mp 408 3158 18911
= 252 0
imp 20587 89
all 20588
imp 20589 89
spec 196 0 3158
spec 4753 1 4754
spec 4752 0 20592
mp 256 20593 3158
mp 390 20594 3158
mp 20590 20591 20595
intro 20596
dne 20597
intro 20598
intro 20599
gen 20600
mp 20578 3158 20601
mp 117 20602 15511
intro 20603
mp 20581 20586 20604
intro 20605
mp 20584 20585 20606
intro 20607
mp 20570 20571 20608
= 8 674
imp 20610 89
all 20611
imp 20612 89
imp 20613 295
imp 256 20614
all 20615
imp 1681 89
imp 20616 20617
imp 20618 89
imp 20619 89
imp 256 20620
imp 20621 89
imp 20622 89
all 20623
imp 20624 89
* 5 183
= 252 20626
imp 20627 89
all 20628
imp 20629 89
* 17 410
= 59 20631
imp 20632 89
all 20633
imp 20634 89
imp 20546 20635
imp 256 20636
all 20637
= 128 20626
imp 20639 89
all 20640
imp 20641 89
imp 20642 89
imp 20638 20643
imp 20644 89
imp 20645 89
imp 20630 20646
imp 20647 89
spec 20623 20131 3158
= 252 183
imp 20650 89
all 20651
imp 20652 89
spec 1406 1 3158
spec 1405 6 20654
mp 256 20655 3158
spec 408 5 3158
mp 20653 20656 20657
mp 20630 3158 20658
= 1 183
imp 20660 89
= 70 163
imp 20662 89
all 20663
imp 20664 89
imp 2961 20665
spec 896 1 3158
spec 895 5 20667
spec 20666 183 20668
imp 1464 303
imp 256 20670
spec 20671 1 3158
mp 256 20672 3158
spec 322 17 6669
spec 224 183 18239
mp 20546 20675 3158
mp 20661 20676 3158
mp 414 20674 20677
mp 1411 20673 20678
mp 295 20669 20679
mp 20635 3158 20680
intro 20681
= 64 20626
spec 20633 5 3158
= 7937 20631
subst 310 1 183 3158 4554
* 1 410
= 415 20687
spec 66 183 3158
spec 20688 5 20689
subst 20685 183 1 20686 20690
mp 20683 20684 20691
intro 20692
mp 20635 3158 20693
intro 20694
mp 20661 20682 20695
intro 20696
dne 20697
intro 20698
intro 20699
gen 20700
mp 20638 3158 20701
= 8 20626
imp 20703 89
all 20704
imp 20705 89
spec 14878 1 14879
spec 6156 20131 20707
mp 136 20708 3158
spec 262 1 3158
spec 261 6 20710
mp 20653 20711 20657
mp 20706 20709 20712
mp 20642 20702 20713
intro 20714
mp 20645 20659 20715
intro 20716
mp 20648 20649 20717
intro 20718
intro 20719
mp 136 3158 3158
intro 20721
intro 20722
mp 1416 3158 20723
intro 20724
dne 20725
mp 136 20720 20726
intro 20727
mp 1414 3158 3158
intro 20729
intro 20730
mp 1416 3158 20731
intro 20732
dne 20733
mp 1414 20728 20734
intro 20735
mp 1417 3158 3158
intro 20737
intro 20738
mp 1419 3158 20739
intro 20740
dne 20741
mp 1417 20736 20742
intro 20743
mp 1419 3158 15030
intro 20745
dne 20746
mp 256 20744 20747
intro 20748
mp 1420 20749 3158
mp 20625 3158 20750
intro 20751
gen 20752
mp 1422 3158 20753
intro 20754
dne 20755
intro 20756
gen 20757
mp 20559 20609 20758
gen 20759
mp 1425 20542 20760
intro 20761
+ 1066 1
= 20763 69
imp 20764 89
all 20765
imp 20766 89
= 20763 5
imp 20768 89
all 20769
imp 20770 89
imp 20771 256
imp 1070 20772
spec 4753 1066 4754
spec 20773 59 20774
= 51 1066
imp 10369 256
spec 125 51 3158
spec 20777 1066 20778
= 1 1066
refl 1066
law 20781
subst 20780 1066 51 8457 20782
mp 20776 20779 20783
mp 1070 20775 20784
= 20763 163
imp 20786 89
all 20787
imp 20788 89
imp 256 20789
imp 453 20790
= 16078 581
imp 20792 89
all 20793
imp 20794 89
imp 123 20795
imp 760 20796
all 20797
spec 16093 5 16094
spec 20798 51 20799
spec 20791 1 20800
mp 477 20801 3158
mp 256 20802 3158
mp 20767 20785 20803
intro 20804
intro 20805
gen 20806
gen 20807
mp 1407 20762 20808
intro 20809
= 51 1337
imp 20811 89
all 20812
imp 20813 89
imp 20814 89
imp 1335 20815
imp 20816 89
= 51 1356
imp 20818 89
all 20819
imp 20820 89
imp 20821 89
imp 1354 20822
imp 20823 89
s 12206
+ 20825 1
= 20826 1369
imp 20827 89
all 20828
imp 20829 89
+ 1374 12206
= 51 20831
imp 20832 89
all 20833
imp 20834 89
imp 20835 89
imp 20830 20836
imp 20837 89
imp 20824 20838
imp 1348 20839
all 20840
all 20841
imp 20817 89
imp 20842 20843
imp 20844 89
imp 20845 89
imp 20817 20846
imp 20847 89
imp 20848 89
all 20849
imp 20850 89
spec 1396 51 3158
s 1066
= 287 20853
imp 20854 89
all 20855
imp 20856 89
* 1 20853
+ 20858 51
= 51 20859
imp 20860 89
all 20861
imp 20862 89
imp 20863 89
imp 20857 20864
imp 20865 89
* 183 51
s 20867
= 7 20868
imp 20869 89
all 20870
imp 20871 89
* 1 20868
+ 20873 5
= 51 20874
imp 20875 89
all 20876
imp 20877 89
imp 20878 89
imp 20872 20879
imp 20880 89
* 1367 51
s 20882
= 7608 20883
imp 20884 89
all 20885
imp 20886 89
* 1 20883
+ 20888 6776
= 51 20889
imp 20890 89
all 20891
imp 20892 89
imp 20893 89
imp 20887 20894
imp 20895 89
imp 20881 20896
imp 1348 20897
all 20898
all 20899
imp 20866 89
imp 20900 20901
imp 20902 89
imp 20903 89
imp 20866 20904
imp 20905 89
spec 20849 51 3158
= 4438 20853
spec 20855 0 3158
= 1 20853
= 20853 1
= 20853 208
refl 20853
law 20913
subst 20912 1066 51 8457 20914
subst 20911 286 4442 4455 20915
subst 20910 20853 4442 20916 20914
subst 4441 4442 20853 20917 4467
mp 20908 20909 20918
intro 20919
mp 20857 3158 20920
* 0 20853
+ 20922 51
= 51 20923
spec 20861 0 3158
= 1 20923
= 20923 1
= 20923 8384
= 20922 1
* 0 4442
spec 49 4442 3158
= 20922 48
refl 20922
law 20933
subst 20932 20853 4442 20916 20934
subst 20929 20930 0 20931 20935
refl 20923
law 20937
subst 20928 20922 0 20936 20938
subst 20927 3327 51 3328 20939
subst 20926 20923 51 20940 20938
mp 20924 20925 20941
intro 20942
mp 20863 20921 20943
intro 20944
mp 20866 3158 20945
mp 20900 3158 8688
mp 20866 20947 20945
intro 20948
mp 20903 20946 20949
intro 20950
mp 20906 20907 20951
intro 20952
mp 20851 20852 20953
intro 20954
gen 20955
mp 1399 20810 20956
intro 20957
mp 309 10368 3158
= 993 701
imp 20960 89
all 20961
imp 20962 89
* 547 142
= 993 20964
imp 20965 89
all 20966
imp 20967 89
imp 20968 89
imp 316 20969
spec 20970 1 3158
mp 316 20971 3158
spec 8008 127 8010
mp 295 20973 3158
mp 4496 20974 3158
= 10390 20964
imp 20976 89
all 20977
imp 20978 89
imp 5091 280
imp 826 20980
imp 267 5091
imp 7947 20982
all 20983
spec 284 5 3158
spec 20984 17 20985
spec 20981 127 20986
mp 2961 20987 3158
mp 826 20988 3158
* 827 547
= 10396 20990
imp 20991 89
all 20992
imp 20993 89
* 1167 59
= 20995 20964
spec 20992 59 3158
* 10395 69
= 20998 3779
= 1 646
refl 69
law 21001
subst 21000 69 547 3158 21002
subst 7346 547 69 21003 7832
= 20998 804
= 1 163
refl 70
law 21007
subst 21006 70 142 3158 21008
subst 4701 142 70 21009 15675
= 20998 1
* 69 70
* 646 163
= 1 21013
= 21013 1
* 2501 70
* 851 163
= 21017 17415
refl 21016
law 21019
subst 21018 70 7937 18469 21020
= 21013 17805
refl 21012
law 21023
subst 21022 69 2501 18611 21024
subst 21015 21016 18423 21021 21025
subst 21015 18423 18359 18487 21026
subst 21014 21012 18359 21027 21024
* 1167 64
* 10395 2501
= 21030 1
* 17 19638
* 127 19210
= 21033 272
refl 21032
law 21035
subst 21034 19638 10505 19656 21036
* 127 272
= 10396 21038
spec 17331 17 17332
spec 21039 64 21040
subst 21031 21032 18723 21037 21041
subst 21031 18723 18359 18771 21042
= 20998 10396
refl 20995
law 21045
subst 21044 59 64 7940 21046
subst 21011 21029 18359 21043 21047
subst 21011 18359 21012 21028 21048
subst 21005 70 142 21010 21049
subst 20999 69 547 21004 21050
mp 20996 20997 21051
intro 21052
mp 20994 3158 21053
intro 21054
gen 21055
mp 4495 20989 21056
intro 21057
dne 21058
mp 20979 3158 21059
intro 21060
gen 21061
mp 497 20975 21062
intro 21063
dne 21064
mp 20963 20972 21065
intro 21066
mp 295 21067 10586
intro 21068
mp 316 21069 10593
intro 21070
mp 1226 21071 3158
mp 89 3158 21072
intro 21073
gen 21074
mp 1228 20959 21075
intro 21076
dne 21077
intro 21078
dne 21079
intro 21080
intro 21081
gen 21082
mp 869 3158 21083
imp 20963 89
imp 316 21085
spec 21086 1 3158
mp 316 21087 3158
= 272 646
imp 21089 89
all 21090
imp 21091 89
= 10390 5
imp 21093 89
all 21094
imp 21095 89
imp 5091 21096
imp 10394 21097
= 10396 17
imp 21099 89
all 21100
imp 21101 89
imp 267 10418
imp 21102 21103
all 21104
spec 284 10431 3158
spec 21105 17 21106
spec 21098 69 21107
mp 1021 21108 3158
= 69 69
spec 21090 5 3158
mp 21110 21111 21002
intro 21112
mp 21092 21109 21113
mp 1313 21088 21114
intro 21115
intro 21116
gen 21117
mp 1024 3158 21118
= 70 646
imp 21120 89
all 21121
imp 21122 89
= 10390 127
imp 21124 89
all 21125
imp 21126 89
imp 280 21096
imp 21127 21128
spec 21105 5 21106
spec 21129 69 21130
mp 1001 21131 3158
= 2501 69
spec 21121 17 3158
subst 21000 69 2501 18611 21002
mp 21133 21134 21135
intro 21136
mp 21123 21132 21137
mp 1313 21088 21138
intro 21139
intro 21140
gen 21141
mp 1293 21119 21142
intro 21143
mp 1319 21084 21144
intro 21145
intro 21146
mp 1323 3158 21147
imp 4496 89
= 70 581
imp 21150 89
all 21151
imp 21152 89
imp 21153 89
imp 963 21154
imp 21149 21155
imp 962 21156
spec 1302 1 3158
spec 1301 17 21158
spec 21157 5 21159
mp 316 21160 3158
mp 304 21161 3158
mp 336 21162 3158
= 59 992
imp 21164 89
all 21165
imp 21166 89
= 70 1167
imp 21168 89
all 21169
imp 21170 89
imp 21096 267
imp 21171 21172
spec 283 10431 8009
spec 21173 69 21174
= 10431 10431
spec 21165 1 3158
refl 10431
law 21178
mp 21176 21177 21179
intro 21180
mp 21167 21175 21181
mp 1313 21182 3158
mp 904 21163 21183
mp 89 3158 21184
intro 21185
= 993 851
imp 21187 89
all 21188
imp 21189 89
imp 21190 1001
imp 1001 21190
imp 21192 89
imp 21191 21193
= 59 1167
imp 21195 89
all 21196
imp 21197 89
imp 21198 921
all 21199
= 59 6774
imp 21201 89
all 21202
imp 21203 89
imp 21204 303
imp 303 21204
imp 21206 89
imp 21205 21207
imp 21208 89
imp 7885 21209
imp 7889 498
imp 498 7889
imp 21212 89
imp 21211 21213
imp 21214 89
imp 900 21215
all 21216
spec 912 5 3158
spec 21217 17 21218
spec 21210 10431 21219
imp 923 89
imp 923 21221
imp 21222 89
imp 21200 21223
imp 21223 21200
imp 21225 89
imp 21224 21226
= 59 10395
imp 21228 89
all 21229
imp 21230 89
imp 21231 867
all 21232
imp 869 942
imp 21234 89
imp 21233 21235
imp 21235 21233
imp 21237 89
imp 21236 21238
imp 21239 89
spec 951 1 3158
spec 950 1 21241
spec 21240 17 21242
mp 21225 3158 3158
intro 21244
intro 21245
mp 21227 21243 21246
intro 21247
dne 21248
imp 923 304
imp 304 923
imp 21251 89
imp 21250 21252
spec 970 1 3158
spec 969 17 21254
mp 316 21255 3158
mp 21251 3158 3158
intro 21257
intro 21258
mp 21253 21256 21259
intro 21260
dne 21261
mp 291 10373 8062
mp 10369 21263 10375
intro 21264
imp 621 921
all 21266
imp 21267 1304
imp 831 898
all 21269
imp 621 867
imp 21270 21271
all 21272
spec 1308 17 3158
spec 21273 5 21274
spec 21268 1 21275
mp 1305 21276 3158
mp 303 21277 3158
mp 295 21278 3158
mp 308 21265 21279
intro 21280
mp 304 21262 21281
mp 923 3158 21282
mp 923 21283 21282
intro 21284
mp 21223 21249 21285
mp 21200 21220 21286
mp 21191 3158 3158
intro 21288
intro 21289
mp 21194 21287 21290
intro 21291
dne 21292
subst 21096 69 2501 18611 3158
mp 21190 21293 21294
mp 1001 11103 21295
mp 89 3158 21296
intro 21297
mp 336 21186 21298
intro 21299
dne 21300
mp 89 3158 21301
intro 21302
spec 2215 1 3158
mp 316 21304 3158
imp 1313 1021
imp 1021 1313
imp 21307 89
imp 21306 21308
imp 21198 898
all 21310
imp 939 498
imp 498 939
imp 21313 89
imp 21312 21314
imp 21315 89
imp 923 21316
= 59 5232
imp 21318 89
all 21319
imp 21320 89
imp 21321 621
imp 621 21321
imp 21323 89
imp 21322 21324
imp 21325 89
imp 900 21326
all 21327
spec 912 17 3158
spec 21328 5 21329
spec 21317 10431 21330
imp 900 89
imp 900 21332
imp 21333 89
imp 21311 21334
imp 21334 21311
imp 21336 89
imp 21335 21337
spec 21240 5 21242
mp 21336 3158 3158
intro 21340
intro 21341
mp 21338 21339 21342
intro 21343
dne 21344
imp 900 336
imp 336 900
imp 21347 89
imp 21346 21348
spec 969 5 21254
mp 316 21350 3158
mp 21347 3158 3158
intro 21352
intro 21353
mp 21349 21351 21354
intro 21355
dne 21356
mp 336 21357 21281
mp 900 3158 21358
mp 900 21359 21358
intro 21360
mp 21334 21345 21361
mp 21311 21331 21362
mp 21306 3158 3158
intro 21364
intro 21365
mp 21309 21363 21366
intro 21367
dne 21368
mp 1313 21369 3158
mp 1021 21305 21370
mp 89 3158 21371
intro 21372
mp 304 21303 21373
intro 21374
dne 21375
intro 21376
intro 21377
gen 21378
intro 21379
mp 1293 3158 3158
intro 21381
intro 21382
mp 1318 3158 21383
intro 21384
dne 21385
mp 1293 21380 21386
intro 21387
mp 1024 3158 3158
intro 21389
intro 21390
mp 1318 3158 21391
intro 21392
dne 21393
mp 1024 21388 21394
intro 21395
mp 1319 3158 3158
intro 21397
intro 21398
mp 1321 3158 21399
intro 21400
dne 21401
mp 1319 21396 21402
intro 21403
mp 869 3158 3158
intro 21405
intro 21406
mp 1321 3158 21407
intro 21408
dne 21409
mp 869 21404 21410
intro 21411
mp 1322 21412 3158
intro 21413
mp 1324 21148 21414
intro 21415
gen 21416
gen 21417
mp 1329 20958 21418
intro 21419
spec 1304 1 3158
mp 303 21421 3158
mp 295 21422 3158
intro 21423
intro 21424
intro 21425
gen 21426
gen 21427
gen 21428
mp 1309 21420 21429
intro 21430
mp 280 3158 7932
intro 21432
intro 21433
intro 21434
intro 21435
gen 21436
gen 21437
gen 21438
mp 1303 21431 21439
intro 21440
= 1168 17
imp 21442 89
all 21443
imp 21444 89
= 184 1167
imp 21446 89
all 21447
imp 21448 89
= 696 10395
imp 21450 89
all 21451
imp 21452 89
+ 10395 1
= 21454 5
imp 21455 89
all 21456
imp 21457 89
imp 21458 5998
imp 21453 21459
spec 6007 992 6008
spec 21460 5 21461
= 7 10395
imp 21463 89
all 21464
imp 21465 89
+ 13451 1
= 21467 163
imp 21468 89
all 21469
imp 21470 89
imp 136 21471
imp 453 21472
imp 983 21473
+ 13074 1
= 21475 581
imp 21476 89
all 21477
imp 21478 89
imp 123 21479
imp 477 21480
imp 7905 21481
all 21482
= 21475 163
imp 21484 89
all 21485
imp 21486 89
imp 123 21487
imp 477 21488
imp 983 21489
all 21490
all 21491
spec 1152 51 3158
spec 21492 5 21493
spec 21483 5 21494
spec 21474 5 21495
spec 1011 5 3158
mp 962 21497 3158
mp 956 21496 21498
spec 1289 5 3158
mp 962 21500 3158
mp 477 21499 21501
mp 8614 21502 8616
subst 21466 1330 5 8394 21503
mp 21449 21462 21504
= 10390 17
imp 21506 89
all 21507
imp 21508 89
imp 207 21458
imp 10418 21510
spec 270 992 3158
spec 21511 5 21512
imp 295 310
imp 310 295
imp 21515 89
imp 21514 21516
spec 978 1 3158
spec 977 5 21518
mp 316 21519 3158
mp 962 21520 3158
mp 21514 3158 3158
intro 21522
intro 21523
mp 21517 21521 21524
intro 21525
dne 21526
spec 21173 5 21174
mp 21167 21528 21181
mp 1001 21529 3158
mp 295 21527 21530
subst 1021 1 5 21531 3158
mp 21509 21513 21532
intro 8139
intro 21534
mp 961 3158 21535
intro 21536
dne 21537
mp 956 10570 21538
mp 477 10568 21539
mp 10567 21540 10573
intro 21541
mp 1013 21533 21542
mp 21445 21505 21543
mp 6089 6090 21544
intro 21545
intro 21546
gen 21547
intro 21548
gen 21549
mp 1295 21441 21550
intro 21551
mp 291 8193 8062
intro 21553
gen 21554
mp 1290 21552 21555
intro 21556
= 163 17
imp 754 89
= 161 1
= 161 583
= 711 127
imp 21562 89
imp 710 21563
imp 21564 89
imp 21565 89
all 21566
imp 21567 89
imp 760 21568
imp 21569 89
imp 4861 21570
imp 21571 89
= 162 127
imp 21573 89
imp 710 21574
imp 21575 89
imp 21576 89
all 21577
imp 21578 89
imp 760 21579
imp 21580 89
imp 5147 21581
imp 21582 89
imp 2870 447
+ 2082 1
= 21585 142
imp 21586 89
imp 4988 21587
imp 21588 89
imp 21589 89
all 21590
imp 21591 89
imp 2876 21592
imp 21593 89
imp 21584 21594
imp 21595 89
= 5238 142
imp 21597 89
imp 4988 21598
imp 21599 89
imp 21600 89
all 21601
imp 21602 89
imp 2876 21603
imp 21604 89
imp 4936 21605
imp 21606 89
imp 21607 717
imp 21596 21608
imp 4965 471
+ 3762 1
= 21611 547
imp 21612 89
imp 5041 21613
imp 21614 89
imp 21615 89
all 21616
imp 21617 89
imp 4971 21618
imp 21619 89
imp 21610 21620
imp 21621 89
imp 4965 206
= 5260 547
imp 21624 89
imp 5041 21625
imp 21626 89
imp 21627 89
all 21628
imp 21629 89
imp 4971 21630
imp 21631 89
imp 21623 21632
imp 21633 89
imp 21634 119
imp 21622 21635
all 21636
= 647 827
imp 21638 89
imp 345 21639
imp 21640 89
imp 21641 89
all 21642
imp 21643 89
imp 453 21644
imp 21645 89
imp 645 21646
imp 21647 89
= 1255 827
imp 21649 89
imp 345 21650
imp 21651 89
imp 21652 89
all 21653
imp 21654 89
imp 453 21655
imp 21656 89
imp 1254 21657
imp 21658 89
imp 21659 119
imp 21648 21660
all 21661
all 21662
spec 1271 17 3158
spec 21663 127 21664
spec 21637 5 21665
spec 21609 1 21666
mp 21583 21667 3158
+ 272 0
= 21669 17
imp 21670 89
imp 760 21671
imp 21672 89
imp 2870 471
+ 5232 1
= 21675 142
imp 21676 89
imp 4988 21677
imp 21678 89
imp 21679 89
all 21680
imp 21681 89
imp 2876 21682
imp 21683 89
imp 21674 21684
imp 21685 89
imp 21565 21686
imp 21600 21622
all 21688
= 433 547
imp 21690 89
imp 432 21691
imp 21692 89
imp 21693 21648
all 21694
all 21695
spec 662 17 3158
spec 21696 127 21697
spec 21689 1 21698
spec 21687 0 21699
mp 760 3158 5402
+ 581 0
= 21702 1
= 1 581
subst 21704 272 2002 12213 11804
+ 2002 0
add0 2002
law 21707
= 21702 4462
refl 21669
law 21710
subst 21709 272 2002 12213 21711
subst 21703 21706 2002 21708 21712
subst 21703 2002 272 21705 21713
subst 21703 272 17 3158 21714
mp 21670 21701 21715
intro 21716
mp 21673 21700 21717
mp 21572 21668 21718
refl 163
law 21720
subst 21561 5 1 21719 21721
subst 21560 272 17 3158 21722
mp 21558 3158 21723
intro 21724
= 5882 1
= 2853 1
= 2853 64
subst 4216 127 0 3158 10092
refl 48
law 21730
subst 21728 0 127 21729 21731
subst 21727 272 17 3158 21732
= 1 2853
subst 21734 48 0 5890 21731
subst 21726 0 48 21735 5901
subst 21726 48 17 21733 21736
= 161 7937
subst 21738 127 0 3158 21721
subst 21560 2853 17 21737 21739
mp 21558 3158 21740
intro 21741
mp 21559 21725 21742
intro 21743
dne 21744
mp 21558 3158 21745
intro 21746
gen 21747
mp 275 3158 21748
intro 21749
dne 21750
intro 21751
intro 21752
gen 21753
gen 21754
gen 21755
mp 1288 21557 21756
intro 21757
mp 655 3158 3158
intro 21759
intro 21760
mp 657 3158 21761
intro 21762
dne 21763
mp 453 21764 5446
= 162 547
imp 21766 89
imp 710 21767
imp 21768 89
imp 21769 89
all 21770
imp 21771 89
imp 760 21772
imp 21773 89
imp 5147 21774
mp 21773 3158 3158
intro 21776
intro 21777
mp 21775 3158 21778
intro 21779
dne 21780
mp 760 21781 5402
imp 5213 202
+ 701 5
= 21784 547
imp 21785 89
imp 1583 21786
imp 21787 89
+ 20964 17
= 21789 827
imp 21790 89
imp 2333 21791
imp 21792 89
= 21585 827
imp 21794 89
imp 4988 21795
imp 21796 89
imp 9894 718
imp 21798 89
imp 21797 21799
imp 21793 21800
+ 20990 127
= 21802 1590
imp 21803 89
imp 7294 21804
imp 21805 89
imp 15709 6337
imp 21807 89
imp 5264 21808
imp 21806 21809
all 21810
* 1590 827
+ 21812 17
= 21813 1735
imp 21814 89
imp 5275 21815
imp 21816 89
= 827 5
imp 21818 718
imp 21819 89
imp 5290 21820
imp 21817 21821
all 21822
all 21823
spec 5320 127 5336
spec 21824 5 21825
spec 21811 17 21826
spec 21801 1 21827
mp 21788 21828 3158
mp 21769 21829 3158
mp 21783 21830 5345
intro 21831
dne 21832
intro 21833
mp 21766 3158 3158
intro 21835
intro 21836
mp 21768 3158 21837
intro 21838
dne 21839
mp 21766 21834 21840
intro 21841
mp 21768 3158 5752
intro 21843
dne 21844
mp 710 21842 21845
intro 21846
mp 21769 21847 3158
mp 5213 3158 21848
intro 21849
gen 21850
mp 21771 21782 21851
intro 21852
dne 21853
intro 21854
mp 648 3158 3158
intro 21856
intro 21857
mp 650 3158 21858
intro 21859
dne 21860
mp 648 21855 21861
intro 21862
mp 345 3158 3158
intro 21864
intro 21865
mp 650 3158 21866
intro 21867
dne 21868
mp 345 21863 21869
intro 21870
mp 651 21871 3158
mp 37 3158 21872
intro 21873
gen 21874
mp 653 21765 21875
intro 21876
dne 21877
mp 119 3158 21878
intro 21879
mp 1254 3158 3158
intro 21881
intro 21882
mp 1265 3158 21883
intro 21884
dne 21885
mp 447 21886 3158
subst 310 1 0 21887 4554
mp 645 3158 3158
intro 21889
intro 21890
mp 657 3158 21891
intro 21892
dne 21893
mp 447 21894 3158
subst 717 0 1 21888 21895
mp 119 3158 21896
intro 21897
mp 813 21880 21898
intro 21899
dne 21900
intro 21901
intro 21902
gen 21903
gen 21904
gen 21905
gen 21906
mp 1272 21758 21907
intro 21908
imp 2215 89
imp 21910 89
all 21911
imp 21912 89
= 993 547
imp 21914 89
all 21915
imp 21916 89
imp 21917 89
imp 316 21918
imp 21919 89
imp 21920 89
all 21921
imp 21922 89
imp 10394 89
imp 962 21924
imp 21925 89
spec 21921 5 3158
mp 962 3158 3158
mp 10394 21928 10556
intro 21929
mp 21926 21927 21930
intro 21931
mp 21923 3158 21932
intro 21933
gen 21934
mp 294 3158 21935
intro 21936
dne 21937
intro 21938
mp 295 21939 10586
intro 21940
mp 316 21941 10593
intro 21942
mp 1226 21943 3158
mp 21913 3158 21944
intro 21945
gen 21946
mp 1228 20959 21947
intro 21948
dne 21949
intro 21950
intro 21951
gen 21952
gen 21953
mp 1253 21909 21954
intro 21955
spec 1230 1 3158
mp 309 21957 3158
intro 21958
mp 1230 3158 21959
all 1225
imp 316 304
spec 21962 1 3158
mp 316 21963 3158
mp 295 21964 3158
intro 21965
mp 295 21966 10586
intro 21967
mp 316 21968 10593
intro 21969
mp 1226 21970 3158
mp 89 3158 21971
intro 21972
gen 21973
mp 1228 3158 21974
intro 21975
dne 21976
intro 21977
spec 1239 1 3158
mp 316 21979 3158
subst 267 5 51 3158 3158
mp 877 21980 21981
intro 21982
intro 21983
gen 21984
mp 21961 21978 21985
intro 21986
intro 21987
mp 1241 21960 21988
intro 21989
gen 21990
mp 1245 21956 21991
intro 21992
spec 1236 1 3158
mp 877 21994 3158
mp 308 21265 21995
intro 21996
intro 21997
gen 21998
mp 1240 21993 21999
intro 22000
spec 1234 1 3158
spec 1233 51 22002
mp 877 22003 3158
spec 97 1 3158
mp 97 22004 22005
intro 22006
gen 22007
mp 1237 22001 22008
intro 22009
imp 207 136
imp 280 22011
spec 270 5 3158
spec 22012 1 22013
mp 267 22014 3158
mp 207 22015 3158
mp 123 5971 22016
mp 1013 10566 3158
mp 219 22017 22018
mp 119 3158 22019
intro 22020
subst 119 0 5 10573 3158
intro 22022
= 48 17
imp 22024 89
all 22025
imp 22026 89
spec 250 5 3158
subst 303 1 0 3158 3158
mp 22027 22028 22029
mp 471 22023 22030
subst 310 1 5 22031 4554
mp 119 3158 22032
intro 22033
mp 207 22021 22034
intro 22035
dne 22036
mp 119 3158 22037
intro 22038
subst 717 0 1 6344 3158
intro 22040
spec 250 1 3158
subst 295 5 0 3158 3158
mp 249 22042 22043
mp 206 22041 22044
mp 119 3158 22045
intro 22046
mp 1013 22039 22047
intro 22048
dne 22049
intro 22050
intro 22051
gen 22052
gen 22053
mp 1235 22010 22054
intro 22055
imp 299 1230
all 22057
all 22058
= 7 6
imp 22060 89
all 22061
imp 22062 89
= 7 183
imp 22064 89
all 22065
imp 22066 89
imp 22067 1230
spec 22058 208 3158
spec 22068 1 22069
spec 107 208 3158
mp 22063 22070 22071
gen 22072
intro 22073
all 22068
imp 22058 22075
all 22076
imp 6918 1230
all 22078
ind 22058
mp 22079 22080 18044
imp 10370 291
imp 256 22082
spec 225 51 3158
spec 22083 1 22084
mp 256 22085 6693
subst 308 51 1 3158 11019
mp 308 3158 22087
intro 22088
mp 10370 22086 22089
mp 291 8078 22090
mp 1030 22091 3158
imp 21962 89
imp 22093 89
all 22094
imp 22095 89
imp 432 1230
spec 22097 1 3158
mp 299 22098 3158
mp 309 22099 10377
imp 316 8001
imp 22101 89
imp 22102 89
all 22103
imp 22104 89
spec 22103 1 3158
mp 303 10389 8013
intro 22107
mp 22093 22106 22108
intro 22109
intro 22110
mp 295 22111 10586
intro 22112
mp 316 22113 10593
intro 22114
mp 1226 22115 3158
mp 22105 3158 22116
intro 22117
gen 22118
mp 1228 22100 22119
intro 22120
dne 22121
intro 22122
mp 299 22123 8088
intro 22124
mp 291 22125 8093
intro 22126
mp 1050 22127 8101
intro 22128
mp 295 22129 8106
intro 22130
mp 1053 22131 3158
mp 22096 3158 22132
intro 22133
gen 22134
mp 1055 22092 22135
intro 22136
dne 22137
mp 1229 3158 22138
intro 22139
imp 92 89
imp 316 22141
imp 22142 89
spec 1227 1 3158
spec 92 1 3158
mp 92 10389 22145
intro 22146
mp 22143 22144 22147
intro 22148
mp 1229 3158 22149
intro 22150
mp 1030 22140 22151
intro 22152
dne 22153
mp 1229 3158 22154
intro 22155
imp 1224 330
imp 22157 89
spec 1227 286 3158
spec 102 286 3158
subst 329 0 1 6344 22160
mp 329 10326 22161
intro 22162
mp 22158 22159 22163
intro 22164
mp 1229 3158 22165
intro 22166
mp 207 22156 22167
intro 22168
dne 22169
intro 22170
intro 22171
imp 345 1230
spec 22173 1 3158
imp 136 201
imp 1785 22175
spec 6065 5 6066
spec 22176 17 22177
mp 299 22178 3158
spec 14088 17 14089
mp 1632 22180 3158
mp 794 22179 22181
mp 432 22174 22182
intro 22183
gen 22184
mp 22058 22172 22185
intro 22186
gen 22187
intro 22188
gen 22189
mp 22077 22081 22190
mp 22059 22074 22191
mp 1231 22056 22192
intro 22193
imp 1217 89
imp 6666 22195
imp 291 22196
all 22197
* 286 286
= 364 22199
imp 22200 89
all 22201
imp 22202 89
= 364 1076
imp 22204 89
all 22205
imp 22206 89
imp 219 22195
imp 291 22208
all 22209
imp 22210 1224
imp 22207 22211
imp 1213 22212
spec 1208 286 3158
spec 22213 51 22214
mp 1213 22215 4470
+ 331 51
= 22217 22199
spec 22201 51 3158
= 22217 1
+ 51 4442
+ 51 22221
= 1 22199
= 22199 1
* 4442 4442
= 22225 1
+ 4442 4442
+ 4442 1
= 22228 20154
spec 8360 51 8361
spec 22229 4442 22230
* 51 4442
+ 22232 22232
= 22233 1
+ 4442 22232
= 22235 22228
= 22232 1
+ 1066 1066
= 22238 1
+ 51 1066
= 22240 252
refl 22240
law 22242
subst 22241 1066 51 8457 22243
+ 1 1066
= 22238 22245
refl 22238
law 22247
subst 22246 1066 51 8457 22248
subst 22239 22240 4442 22244 22249
spec 8464 51 8470
subst 22237 22238 4442 22250 22251
refl 22235
law 22253
subst 22236 22232 4442 22252 22254
+ 1 22232
= 22233 22256
refl 22233
law 22258
subst 22257 22232 4442 22252 22259
subst 22234 22235 22227 22255 22260
spec 6620 4442 6627
subst 22226 22233 22227 22261 22262
subst 22226 22227 22222 22231 22263
* 4442 286
= 22265 6601
refl 22265
law 22267
subst 22266 286 4442 4455 22268
* 1 286
= 22199 22270
refl 22199
law 22272
subst 22271 286 4442 4455 22273
subst 22224 22265 22225 22269 22274
subst 22224 22225 22222 22264 22275
subst 22223 22199 22222 22276 22273
+ 22221 51
= 22278 1
+ 4442 51
+ 51 22280
= 22281 252
spec 22229 51 22230
refl 22281
law 22284
subst 22282 22280 22221 22283 22285
+ 22221 1
+ 51 22228
= 22287 22288
spec 8360 4442 8361
spec 22289 51 22290
subst 22279 22281 22222 22286 22291
= 22217 8384
= 331 1
s 4442
= 1 22280
= 22280 1
s 4459
= 22298 208
refl 22298
law 22300
subst 22299 4459 4442 4461 22301
addS 4442 0
law 22303
subst 22297 22298 22295 22302 22304
refl 22280
law 22306
subst 22296 22280 22295 22305 22307
= 331 208
refl 331
law 22310
subst 22309 286 4442 4455 22311
subst 22294 22295 22280 22308 22312
subst 22294 22280 22221 22283 22313
refl 22217
law 22315
subst 22293 331 22221 22314 22316
subst 22220 22278 22222 22292 22317
subst 22220 22222 22199 22277 22318
mp 22218 22219 22319
intro 22320
mp 22203 22216 22321
= 287 51
imp 22323 89
all 22324
imp 22325 89
spec 196 51 3158
imp 123 291
imp 956 22328
all 22329
spec 140 286 3158
spec 22330 1 22331
spec 22329 51 22332
mp 291 22333 3158
mp 6666 22334 3158
mp 22326 22327 22335
intro 22336
intro 22337
intro 22338
gen 22339
mp 22198 22322 22340
mp 1224 22194 22341
intro 22342
= 1082 142
imp 22344 89
all 22345
imp 22346 89
imp 8202 89
imp 22347 22348
imp 22349 89
imp 22350 123
all 22351
imp 22352 304
imp 291 22353
all 22354
imp 22355 89
imp 956 22356
imp 22357 89
imp 962 22358
imp 22358 962
imp 22360 89
imp 22359 22361
spec 1200 5 3158
mp 22360 3158 3158
intro 22364
intro 22365
mp 22362 22363 22366
intro 22367
dne 22368
imp 1411 8001
imp 291 22370
spec 22371 1 3158
mp 291 22372 3158
imp 5998 89
imp 22374 1411
spec 362 5 3158
spec 22375 1 22376
imp 22350 89
all 22378
spec 1123 17 3158
= 675 142
imp 22381 89
all 22382
imp 22383 89
spec 196 127 3158
* 410 410
+ 22386 1
= 22387 142
imp 22388 89
all 22389
imp 22390 89
= 675 22386
imp 22392 89
all 22393
imp 22394 89
* 674 674
= 5227 22396
imp 22397 89
all 22398
imp 22399 89
+ 22396 1
= 22401 5
imp 22402 89
all 22403
imp 22404 89
imp 22405 7306
imp 22400 22406
= 5249 17
imp 22408 89
all 22409
imp 22410 89
= 5249 5
imp 22412 89
all 22413
imp 22414 89
imp 123 22415
imp 22411 22416
all 22417
* 183 183
spec 140 410 3158
spec 22418 22419 22420
spec 22407 127 22421
mp 22395 22422 3158
= 22387 992
imp 22424 89
all 22425
imp 22426 89
= 22401 1167
imp 22428 89
all 22429
imp 22430 89
= 1168 5
imp 22432 89
all 22433
imp 22434 89
imp 22435 22405
imp 22431 22436
* 676 676
+ 22438 1
= 22439 17
imp 22440 89
all 22441
imp 22442 89
= 22439 5
imp 22444 89
all 22445
imp 22446 89
imp 123 22447
imp 22443 22448
all 22449
spec 140 22419 3158
spec 22450 10431 22451
spec 22437 127 22452
= 22401 69
imp 22454 89
all 22455
imp 22456 89
imp 4748 22457
imp 6004 22458
= 5227 127
imp 22460 89
all 22461
imp 22462 89
+ 12988 1
= 22464 163
imp 22465 89
all 22466
imp 22467 89
imp 123 22468
imp 22463 22469
all 22470
= 5249 127
imp 22472 89
all 22473
imp 22474 89
* 1834 17
+ 22476 1
= 22477 163
imp 22478 89
all 22479
imp 22480 89
imp 123 22481
imp 22475 22482
all 22483
all 22484
spec 172 183 3158
spec 22485 1 22486
spec 22471 183 22487
spec 22459 1 22488
imp 136 4748
imp 1140 22490
= 5227 17
imp 22492 89
all 22493
imp 22494 89
imp 123 7306
imp 22495 22496
all 22497
spec 140 183 3158
spec 22498 5 22499
spec 22491 1 22500
mp 4615 22501 3158
= 1082 547
imp 22503 89
all 22504
imp 22505 89
= 5227 1076
imp 22507 89
all 22508
imp 22509 89
imp 22510 89
imp 22506 22511
imp 22512 89
imp 22513 136
spec 22514 1 3158
mp 22350 22515 3158
mp 123 22502 22516
mp 5998 22489 22517
mp 5998 22518 22517
mp 22427 22453 22519
mp 22347 3158 3158
intro 22521
intro 22522
mp 22349 3158 22523
intro 22524
dne 22525
mp 22347 22520 22526
mp 22391 22423 22527
mp 22384 22385 22528
mp 89 3158 22529
intro 22530
gen 22531
mp 22379 22380 22532
intro 22533
dne 22534
intro 22535
mp 360 22377 22536
mp 219 22373 22537
mp 303 22538 3158
intro 22539
intro 22540
intro 22541
gen 22542
mp 22355 8139 22543
intro 22544
mp 22358 22369 22545
intro 22546
intro 22547
intro 22548
gen 22549
gen 22550
mp 1209 22343 22551
intro 22552
imp 1183 89
all 22554
spec 1123 5 3158
imp 5998 1030
imp 983 22557
imp 280 22558
spec 1135 5 3158
spec 22559 17 22560
mp 2961 22561 3158
mp 956 22562 3158
= 696 183
imp 22564 89
all 22565
imp 22566 89
imp 201 5998
imp 22567 22568
spec 6007 208 6008
spec 22569 17 22570
spec 16015 1 16016
imp 22350 136
spec 22573 1 3158
mp 1183 22574 3158
mp 123 22572 22575
mp 188 22571 22576
imp 22350 345
spec 1165 17 3158
mp 983 3158 3158
intro 22580
intro 22581
mp 988 3158 22582
intro 22583
dne 22584
mp 983 22579 22585
spec 22578 1 22586
mp 1183 22587 3158
mp 432 22577 22588
mp 1785 22563 22589
mp 989 22590 3158
mp 89 3158 22591
intro 22592
gen 22593
mp 22555 22556 22594
intro 22595
dne 22596
intro 22597
intro 22598
intro 22599
gen 22600
mp 1192 8063 22601
intro 22602
intro 22603
mp 1196 3158 22604
imp 22513 123
all 22606
imp 22607 8001
imp 291 22608
spec 22609 1 3158
spec 1046 1 3158
spec 1045 17 22611
= 64 17
spec 301 5 3158
subst 7484 59 17 3158 7943
mp 22613 22614 22615
intro 22616
mp 303 22612 22617
spec 8189 17 8190
mp 2752 22619 8192
mp 983 22620 3158
mp 453 6755 22621
mp 5439 22622 6759
intro 22623
mp 813 22618 22624
mp 206 22625 6690
intro 22626
mp 4529 6689 22627
mp 256 22085 22628
imp 5998 718
spec 204 5 3158
spec 22630 17 22631
mp 1785 22632 3158
subst 2594 51 1 10375 11994
subst 7936 59 5 22634 7942
subst 717 59 17 3158 22635
mp 755 22633 22636
intro 22637
mp 308 22638 22087
intro 22639
mp 10370 22629 22640
mp 291 22610 22641
= 1168 142
imp 22643 89
all 22644
imp 22645 89
= 21454 547
imp 22647 89
all 22648
imp 22649 89
imp 22650 22514
= 1168 827
imp 22652 89
all 22653
imp 22654 89
= 1082 827
imp 22656 89
all 22657
imp 22658 89
= 5249 1076
imp 22660 89
all 22661
imp 22662 89
imp 22663 89
imp 22659 22664
imp 22665 89
imp 22666 123
imp 22655 22667
all 22668
spec 1187 127 3158
spec 22669 5 22670
spec 22651 1 22671
all 649
imp 22673 89
= 1168 646
imp 22675 89
all 22676
imp 22677 89
= 21454 701
imp 22679 89
all 22680
imp 22681 89
+ 701 1
= 22683 5
imp 22684 89
all 22685
imp 22686 89
imp 22687 21458
imp 22682 22688
+ 10405 1
= 22690 17
imp 22691 89
all 22692
imp 22693 89
= 22690 5
imp 22695 89
all 22696
imp 22697 89
imp 123 22698
imp 22694 22699
all 22700
spec 140 992 3158
spec 22701 69 22702
spec 22689 127 22703
= 21454 581
imp 22705 89
all 22706
imp 22707 89
imp 136 22708
imp 18916 22709
= 143 547
imp 22711 89
all 22712
imp 22713 89
= 162 548
imp 22715 89
all 22716
imp 22717 89
imp 123 22718
imp 22714 22719
all 22720
= 3896 127
imp 22722 89
all 22723
imp 22724 89
= 21675 163
imp 22726 89
all 22727
imp 22728 89
imp 123 22729
imp 22725 22730
all 22731
all 22732
spec 172 5 3158
spec 22733 17 22734
spec 22721 5 22735
spec 22710 5 22736
imp 132 89
imp 20617 1464
spec 221 17 3158
spec 22739 5 22740
mp 22738 22741 3158
mp 794 22737 22742
mp 8614 22743 8616
mp 22678 22704 22744
= 646 1
imp 22746 22687
spec 125 69 3158
spec 22747 127 22748
mp 990 22749 3158
mp 22674 22745 22750
mp 22646 22672 22751
mp 22350 22752 3158
intro 22753
gen 22754
mp 22352 22642 22755
mp 303 22756 22617
mp 89 3158 22757
intro 22758
all 22573
spec 22609 5 3158
mp 956 22761 3158
= 21454 142
imp 22763 89
all 22764
imp 22765 89
= 22690 547
imp 22767 89
all 22768
imp 22769 89
imp 22513 1681
imp 22770 22771
spec 22669 17 22670
spec 22772 1 22773
= 21454 646
imp 22775 89
all 22776
imp 22777 89
= 22690 701
imp 22779 89
all 22780
imp 22781 89
imp 22687 22698
imp 22782 22783
+ 10812 1
= 22785 17
imp 22786 89
all 22787
imp 22788 89
= 22785 5
imp 22790 89
all 22791
imp 22792 89
imp 123 22793
imp 22789 22794
all 22795
spec 140 1167 3158
spec 22796 69 22797
spec 22784 127 22798
= 22690 581
imp 22800 89
all 22801
imp 22802 89
imp 1681 22803
imp 6215 22804
= 21675 548
imp 22806 89
all 22807
imp 22808 89
imp 123 22809
imp 6229 22810
all 22811
= 21611 163
imp 22813 89
all 22814
imp 22815 89
imp 123 22816
imp 6242 22817
all 22818
all 22819
spec 172 17 3158
spec 22820 17 22821
spec 22812 17 22822
spec 22805 5 22823
mp 6211 22824 6257
mp 132 22825 3158
mp 22778 22799 22826
mp 22674 22827 22750
mp 22766 22774 22828
mp 22350 22829 3158
intro 22830
gen 22831
mp 22760 22762 22832
mp 2961 22833 3158
mp 89 3158 22834
intro 22835
mp 215 22759 22836
intro 22837
dne 22838
mp 89 3158 22839
intro 22840
gen 22841
mp 294 3158 22842
intro 22843
dne 22844
intro 22845
mp 299 22846 8088
intro 22847
mp 291 22848 8093
intro 22849
mp 1050 22850 8101
intro 22851
mp 295 22852 8106
intro 22853
mp 1053 22854 3158
mp 89 3158 22855
intro 22856
gen 22857
mp 1055 8080 22858
intro 22859
dne 22860
intro 22861
dne 22862
intro 22863
mp 1192 3158 3158
intro 22865
intro 22866
mp 1194 3158 22867
intro 22868
dne 22869
mp 1192 22864 22870
intro 22871
mp 1194 3158 8048
intro 22873
dne 22874
mp 291 22872 22875
intro 22876
mp 1195 22877 3158
intro 22878
mp 1197 22605 22879
intro 22880
gen 22881
mp 1201 22553 22882
intro 22883
spec 361 5 8296
= 696 127
imp 22886 89
all 22887
imp 22888 89
spec 196 17 3158
+ 1076 1
= 22891 127
imp 22892 89
all 22893
imp 22894 89
= 675 22419
imp 22896 89
all 22897
imp 22898 89
+ 22419 1
= 22900 5
imp 22901 89
all 22902
imp 22903 89
imp 22904 4748
imp 22899 22905
spec 22498 19705 22499
spec 22906 17 22907
mp 1180 3158 3158
intro 22909
intro 22910
mp 1182 3158 22911
intro 22912
dne 22913
mp 1180 22908 22914
= 22891 1167
imp 22916 89
all 22917
imp 22918 89
= 22900 10395
imp 22920 89
all 22921
imp 22922 89
imp 21458 22904
imp 22923 22924
= 22387 17
imp 22926 89
all 22927
imp 22928 89
= 22387 5
imp 22930 89
all 22931
imp 22932 89
imp 123 22933
imp 22929 22934
all 22935
spec 140 19705 3158
spec 22936 992 22937
spec 22925 17 22938
= 22900 163
imp 22940 89
all 22941
imp 22942 89
imp 201 22943
imp 1785 22944
+ 19173 1
= 22946 581
imp 22947 89
all 22948
imp 22949 89
imp 123 22950
imp 4894 22951
all 22952
+ 19017 1
= 22954 163
imp 22955 89
all 22956
imp 22957 89
imp 123 22958
imp 1140 22959
all 22960
all 22961
spec 172 208 3158
spec 22962 5 22963
spec 22953 208 22964
spec 22945 5 22965
mp 299 22966 3158
mp 299 22967 3158
mp 22919 22939 22968
mp 1172 22969 3158
mp 22895 22915 22970
mp 22889 22890 22971
intro 22972
mp 1048 22885 22973
intro 22974
intro 22975
gen 22976
gen 22977
gen 22978
mp 1188 22884 22979
intro 22980
imp 1183 432
imp 983 22982
spec 1162 5 3158
spec 22983 1 22984
mp 956 22985 3158
mp 1101 22986 3158
intro 22987
gen 22988
intro 22989
gen 22990
mp 1166 22981 22991
intro 22992
spec 1158 5 3158
mp 956 22994 3158
mp 21449 21462 22995
= 1168 992
imp 22997 89
all 22998
imp 22999 89
= 21454 1167
imp 23001 89
all 23002
imp 23003 89
imp 22435 21458
imp 23004 23005
spec 22701 10431 22702
spec 23006 5 23007
= 21454 69
imp 23009 89
all 23010
imp 23011 89
imp 136 23012
imp 132 23013
spec 22733 1 22734
spec 170 5 23015
spec 23014 1 23016
mp 123 23017 3158
mp 123 23018 3158
mp 23000 23008 23019
mp 1094 3158 3158
intro 23021
intro 23022
mp 1100 3158 23023
intro 23024
dne 23025
mp 1094 23020 23026
mp 21445 22996 23027
mp 6089 6090 23028
intro 23029
mp 215 6127 23030
intro 23031
intro 23032
gen 23033
gen 23034
mp 1163 22993 23035
intro 23036
+ 1331 1
= 23038 992
imp 23039 89
all 23040
imp 23041 89
= 7 1331
imp 23043 89
all 23044
imp 23045 89
= 184 13074
imp 23047 89
all 23048
imp 23049 89
= 21475 5
imp 23051 89
all 23052
imp 23053 89
imp 23054 201
imp 23050 23055
s 55
spec 6065 23057 6066
spec 23056 10431 23058
= 208 23057
imp 18946 201
spec 125 208 3158
spec 23061 23057 23062
= 1 1331
= 1331 1
= 1331 208
refl 23057
law 23067
subst 23066 55 1 6610 23068
subst 23065 208 8384 18963 23069
subst 23065 8384 252 18948 23070
subst 23064 23057 252 23071 23068
subst 18946 252 23057 23072 18964
mp 23060 23063 23073
mp 23046 23059 23074
= 21475 1167
imp 23076 89
all 23077
imp 23078 89
imp 22435 23054
imp 23079 23080
= 21467 17
imp 23082 89
all 23083
imp 23084 89
= 21467 5
imp 23086 89
all 23087
imp 23088 89
imp 123 23089
imp 23085 23090
all 23091
spec 140 23057 3158
spec 23092 10431 23093
spec 23081 10431 23094
= 21475 69
imp 23096 89
all 23097
imp 23098 89
imp 123 23099
imp 477 23100
imp 956 23101
spec 21492 1 21493
spec 21491 1 23103
spec 23102 1 23104
mp 291 23105 3158
mp 256 23106 8194
mp 107 23107 18004
mp 23042 23095 23108
= 992 1
imp 23110 22435
spec 125 10431 3158
spec 23111 10431 23112
mp 21176 23113 21179
mp 1086 23109 23114
mp 23042 23075 23115
intro 23116
gen 23117
mp 1159 23037 23118
intro 23119
= 1142 19017
imp 23121 89
all 23122
imp 23123 89
= 2084 14725
imp 23125 89
all 23126
imp 23127 89
+ 14725 1
= 23129 5
imp 23130 89
all 23131
imp 23132 89
= 2084 5
imp 23134 89
all 23135
imp 23136 89
imp 23133 23137
imp 23128 23138
= 12126 17
imp 23140 89
all 23141
imp 23142 89
= 12126 5
imp 23144 89
all 23145
imp 23146 89
imp 123 23147
imp 23143 23148
all 23149
spec 140 18352 3158
spec 23150 10767 23151
spec 23139 70 23152
+ 161 51
+ 23154 1
= 23155 19017
imp 23156 89
all 23157
imp 23158 89
= 1142 23154
imp 23160 89
all 23161
imp 23162 89
+ 2082 51
= 2084 23164
imp 23165 89
all 23166
imp 23167 89
+ 23164 1
= 23169 5
imp 23170 89
all 23171
imp 23172 89
imp 23173 23137
imp 23168 23174
+ 163 51
spec 23150 23176 23151
spec 23175 10767 23177
= 18352 23176
= 1141 1
imp 23180 23137
spec 125 18352 3158
spec 23181 23176 23182
= 1 23154
= 23154 1
spec 19207 51 19208
= 23154 8384
refl 23176
law 23188
subst 23187 163 6776 6781 23189
subst 23185 18558 18371 23186 23190
subst 23184 23176 18371 23191 23189
+ 846 51
= 1 23193
= 23193 1
+ 846 0
s 23196
= 23197 208
add0 6776
law 23199
refl 18564
law 23201
subst 23198 18563 6776 23200 23202
addS 6776 0
law 23204
subst 23195 18564 7607 23203 23205
refl 18558
law 23207
subst 23194 18558 7607 23206 23208
= 1141 208
refl 18352
law 23211
subst 23210 163 6776 6781 23212
subst 23180 7607 18558 23209 23213
subst 23180 18558 18371 23186 23214
subst 23180 18371 23176 23192 23215
mp 23179 23183 23216
mp 23163 23178 23217
+ 161 17
+ 23219 1
= 23220 19017
imp 23221 89
all 23222
imp 23223 89
= 23155 23219
imp 23225 89
all 23226
imp 23227 89
+ 2082 127
= 23169 23229
imp 23230 89
all 23231
imp 23232 89
+ 23229 1
= 23234 5
imp 23235 89
all 23236
imp 23237 89
imp 23238 23173
imp 23233 23239
+ 12124 51
+ 23241 1
= 23242 17
imp 23243 89
all 23244
imp 23245 89
= 23242 5
imp 23247 89
all 23248
imp 23249 89
imp 123 23250
imp 23246 23251
all 23252
+ 163 5
spec 140 23176 3158
spec 23253 23254 23255
spec 23240 10767 23256
= 162 161
imp 23258 89
all 23259
imp 23260 89
= 21585 2082
imp 23262 89
all 23263
imp 23264 89
+ 2082 5
= 23169 23266
imp 23267 89
all 23268
imp 23269 89
imp 256 23270
imp 23265 23271
+ 12124 1
= 23273 12124
imp 23274 89
all 23275
imp 23276 89
+ 12124 17
+ 23278 1
+ 12124 5
= 23279 23280
imp 23281 89
all 23282
imp 23283 89
imp 123 23284
imp 23277 23285
all 23286
* 1590 547
+ 23288 1
= 23289 127
imp 23290 89
all 23291
imp 23292 89
+ 23288 17
+ 23294 1
= 23295 150
imp 23296 89
all 23297
imp 23298 89
imp 123 23299
imp 23293 23300
all 23301
all 23302
spec 159 163 3158
spec 23303 163 23304
spec 23287 51 23305
spec 23272 5 23306
spec 107 163 3158
mp 23261 23307 23308
mp 477 23309 3158
mp 23228 23257 23310
= 23254 10767
= 23219 1
imp 23313 23238
spec 125 23254 3158
spec 23314 10767 23315
= 1 19017
subst 23317 10767 19339 19489 19487
+ 6776 5
spec 19207 5 19208
= 23219 42
refl 23254
law 23322
subst 23321 163 6776 6781 23323
subst 23313 23319 19339 23320 23324
subst 23313 19339 10767 23318 23325
mp 23312 23316 23326
mp 23224 23311 23327
mp 23159 23218 23328
mp 23124 23153 23329
= 5227 142
imp 23331 89
all 23332
imp 23333 89
= 23129 581
imp 23335 89
all 23336
imp 23337 89
imp 136 23338
imp 23334 23339
= 5249 547
imp 23341 89
all 23342
imp 23343 89
= 22477 548
imp 23345 89
all 23346
imp 23347 89
imp 123 23348
imp 23344 23349
all 23350
= 7197 127
imp 23352 89
all 23353
imp 23354 89
* 7196 17
+ 23356 1
= 23357 163
imp 23358 89
all 23359
imp 23360 89
imp 123 23361
imp 23355 23362
all 23363
all 23364
spec 172 410 3158
spec 23365 17 23366
spec 23351 5 23367
spec 23340 1 23368
mp 1140 23369 3158
mp 123 23370 3158
mp 22958 23330 23371
intro 23372
intro 23373
intro 23374
gen 23375
gen 23376
gen 23377
gen 23378
mp 1153 23120 23379
intro 23380
imp 718 1030
imp 2213 23382
imp 280 23383
spec 1130 5 3158
spec 23384 1 23385
mp 267 23386 3158
= 51 5
spec 10371 5 10372
mp 956 23389 3158
subst 472 5 51 3158 5866
mp 23388 23390 23391
intro 23392
mp 1126 23387 23393
spec 22630 1 22631
mp 201 23395 3158
mp 202 23394 23396
intro 23397
intro 23398
intro 23399
gen 23400
gen 23401
mp 1136 23381 23402
intro 23403
mp 313 3158 3158
intro 23405
intro 23406
mp 315 3158 23407
intro 23408
dne 23409
spec 312 5 23410
mp 267 23411 3158
mp 1126 23412 3158
mp 119 3158 23413
intro 23414
intro 23415
intro 23416
intro 23417
gen 23418
gen 23419
mp 1131 23404 23420
intro 23421
= 1082 183
imp 23423 89
all 23424
imp 23425 89
= 13876 1076
imp 23427 89
all 23428
imp 23429 89
imp 23430 89
imp 23426 23431
imp 23432 89
imp 23433 89
all 23434
imp 23435 89
imp 1123 23436
all 23437
= 1082 0
imp 23439 89
all 23440
imp 23441 89
= 252 1076
imp 23443 89
all 23444
imp 23445 89
imp 23446 89
imp 23442 23447
imp 23448 89
imp 23449 89
all 23450
imp 23451 89
ind 1123
spec 23450 0 3158
mp 1073 23454 3158
intro 23455
mp 23452 23453 23456
= 1082 674
imp 23458 89
all 23459
imp 23460 89
+ 1845 1
= 23462 1076
imp 23463 89
all 23464
imp 23465 89
imp 23466 89
imp 23461 23467
imp 23468 89
imp 23469 89
all 23470
imp 23471 89
imp 1183 23472
spec 1119 5 3158
spec 23473 1 23474
mp 1101 23475 3158
mp 1117 3158 23476
intro 23477
gen 23478
mp 1122 3158 23479
intro 23480
dne 23481
intro 23482
gen 23483
mp 23438 23457 23484
mp 1124 23422 23485
intro 23486
= 22891 183
imp 23488 89
all 23489
imp 23490 89
* 14100 14100
= 13876 23492
imp 23493 89
all 23494
imp 23495 89
imp 23496 89
imp 23491 23497
imp 23498 89
spec 1115 208 3158
* 1367 1367
= 7 23501
imp 23502 89
all 23503
imp 23504 89
imp 23505 89
imp 22904 23506
imp 23507 89
= 8 22419
imp 23509 89
all 23510
imp 23511 89
imp 23512 20075
imp 22904 23513
spec 229 19705 3158
spec 23514 6 23515
= 1107 5
imp 23517 89
all 23518
imp 23519 89
imp 23520 89
imp 23521 20546
spec 362 6 3158
spec 23522 19705 23523
mp 23431 23524 3158
mp 23491 23516 23525
mp 1098 3158 3158
intro 23527
intro 23528
mp 1100 3158 23529
intro 23530
dne 23531
mp 1098 23526 23532
spec 1089 208 3158
subst 23508 19705 6 23533 23534
mp 23499 23500 23535
intro 23536
mp 1117 3158 23537
intro 23538
spec 1115 1 3158
imp 136 22435
imp 1172 23541
= 21454 17
imp 23543 89
all 23544
imp 23545 89
imp 123 21458
imp 23546 23547
all 23548
spec 140 10431 3158
spec 23549 5 23550
spec 23542 6 23551
mp 1094 23552 23026
mp 6144 23553 6161
mp 23426 3158 23554
mp 23430 23555 3158
intro 23556
mp 23433 23540 23557
intro 23558
mp 1117 3158 23559
intro 23560
mp 23431 23539 23561
intro 23562
dne 23563
intro 23564
gen 23565
gen 23566
mp 1120 23487 23567
intro 23568
spec 107 10431 3158
mp 1086 3158 23570
spec 1080 1 3158
mp 1080 23571 23572
intro 23573
gen 23574
mp 1090 23569 23575
intro 23576
s 10431
+ 23578 2769
= 23579 19705
spec 1078 2769 3158
+ 1074 3658
= 23582 1
= 1 1076
subst 23584 19705 19891 20137 20134
+ 20326 2769
+ 51 992
+ 23587 3658
= 23588 1
+ 10431 2769
+ 51 23590
+ 992 3658
+ 51 23592
= 23593 252
= 23592 1
+ 10431 1
+ 1 23596
+ 992 5
+ 5 23598
= 23599 8
spec 20334 1 20335
refl 23597
law 23602
subst 23600 23596 19889 23601 23603
spec 19922 1 19923
subst 23595 23597 19890 23604 23605
refl 23591
law 23607
subst 23594 23590 19890 23606 23608
+ 23587 1
= 23610 19758
spec 8360 10431 8361
spec 23611 2769 23612
subst 23589 23591 19891 23609 23613
+ 1 3658
= 23582 23615
= 1074 1
= 1 20331
= 20331 1
+ 10431 0
s 23620
+ 992 0
s 23622
= 23623 208
add0 10431
law 23625
refl 23621
law 23627
subst 23624 23620 10431 23626 23628
addS 10431 0
law 23630
subst 23619 23621 23578 23629 23631
refl 20329
law 23633
subst 23618 20329 23578 23632 23634
subst 23617 20329 20326 20336 23635
refl 23579
law 23637
subst 23616 23578 20326 23636 23638
subst 23583 23586 19891 23614 23639
subst 23583 19891 19705 23585 23640
mp 23580 23581 23641
intro 23642
gen 23643
mp 1081 23577 23644
intro 23645
+ 1060 0
= 23647 0
spec 1063 0 3158
= 23647 1
= 23647 4462
mul0 0
law 23652
refl 23647
law 23654
subst 23651 1060 0 23653 23655
subst 23650 5181 0 5183 23656
mp 23648 23649 23657
intro 23658
mp 1065 3158 23659
= 3246 1066
spec 1068 0 3158
= 3246 1
subst 23663 51 1066 20783 3248
mp 23661 23662 23664
intro 23665
mp 1070 23660 23666
intro 23667
mp 1073 23646 23668
intro 23669
spec 1042 1 3158
mp 291 23671 3158
mp 1030 23672 3158
imp 432 89
imp 291 23674
imp 23675 89
imp 23676 89
imp 303 23677
imp 23678 89
imp 23679 89
all 23680
imp 23681 89
spec 23680 1 3158
spec 1045 5 22611
mp 295 23684 3158
mp 1013 23685 10575
mp 206 23686 6690
intro 23687
mp 4529 6689 23688
mp 256 22085 23689
mp 10370 23690 22089
mp 291 3158 23691
spec 224 5 18239
mp 219 23693 10576
mp 1031 23694 3158
mp 299 23692 23695
intro 23696
mp 1050 8031 23697
intro 23698
mp 1053 23683 23699
intro 23700
intro 23701
mp 1031 3158 3158
intro 23703
intro 23704
mp 1033 3158 23705
intro 23706
dne 23707
mp 1031 23702 23708
intro 23709
mp 309 3158 3158
intro 23711
intro 23712
mp 1033 3158 23713
intro 23714
dne 23715
mp 309 23710 23716
intro 23717
mp 1034 3158 3158
intro 23719
intro 23720
mp 1036 3158 23721
intro 23722
dne 23723
mp 1034 23718 23724
intro 23725
mp 1036 3158 8033
intro 23727
dne 23728
mp 295 23726 23729
intro 23730
mp 1037 23731 3158
mp 23682 3158 23732
intro 23733
gen 23734
mp 1039 23673 23735
intro 23736
dne 23737
intro 23738
intro 23739
gen 23740
mp 1059 23670 23741
intro 23742
mp 206 3158 22044
intro 23744
intro 23745
intro 23746
gen 23747
gen 23748
mp 1047 23743 23749
intro 23750
imp 472 89
imp 23752 89
imp 309 23753
imp 23754 89
imp 23755 89
imp 303 23756
imp 23757 89
imp 23758 89
all 23759
imp 23760 89
spec 23759 1 3158
mp 1031 23711 3158
intro 23763
mp 1034 8031 23764
intro 23765
mp 1037 23762 23766
intro 23767
mp 23761 3158 23768
intro 23769
dne 23770
intro 23771
intro 23772
gen 23773
mp 313 8000 23774
intro 23775
mp 316 3158 23776
intro 23777
dne 23778
intro 23779
intro 23780
gen 23781
mp 1043 23751 23782
intro 23783
= 675 10395
imp 23785 89
all 23786
imp 23787 89
imp 21458 4748
imp 23788 23789
spec 22498 992 22499
spec 23790 17 23791
mp 8150 23792 3158
spec 23006 17 23007
spec 1011 1 3158
mp 316 23795 3158
mp 291 8004 23796
mp 299 23797 3158
spec 21173 17 21174
mp 21167 23799 21181
mp 1021 23800 3158
mp 303 23798 23801
intro 23802
mp 1048 22885 23803
mp 123 23017 23804
mp 123 23805 23804
mp 23000 23794 23806
imp 207 22435
imp 21096 23808
spec 270 10431 3158
spec 23809 17 23810
mp 1021 23811 3158
mp 813 23812 3158
mp 1176 23807 23813
mp 1172 23793 23814
mp 22889 22890 23815
intro 23816
intro 23817
gen 23818
intro 23819
intro 23820
intro 23821
gen 23822
gen 23823
mp 1029 23784 23824
intro 23825
intro 8062
gen 23827
mp 1012 23826 23828
intro 23829
imp 303 472
imp 472 303
imp 23832 89
imp 23831 23833
spec 977 17 21518
mp 316 23835 3158
mp 989 23836 3158
mp 23831 3158 3158
intro 23838
intro 23839
mp 23834 23837 23840
intro 23841
dne 23842
mp 303 23843 3158
mp 472 3158 23844
intro 23845
mp 304 21262 23846
mp 923 3158 23847
mp 923 23848 23847
intro 23849
mp 21223 21249 23850
mp 21200 21220 23851
mp 21194 23852 21290
intro 23853
dne 23854
subst 21000 69 127 3158 21002
subst 5243 69 2501 18611 23856
subst 21096 127 2501 23857 3158
mp 21190 23855 23858
mp 1001 3158 23859
intro 23860
subst 21917 1 17 3158 3158
spec 606 1 3158
= 142 208
imp 23864 89
all 23865
spec 213 127 3158
spec 4530 127 4531
spec 8189 127 8190
mp 2752 23869 8192
mp 7905 3158 3158
intro 23871
intro 23872
mp 7908 3158 23873
intro 23874
dne 23875
mp 7905 23870 23876
mp 760 23868 23877
mp 5387 23878 21729
intro 23879
mp 21559 23867 23880
= 581 127
* 581 208
= 23883 6763
* 5232 208
= 23885 6766
= 5232 142
imp 23886 23887
* 5254 208
= 23889 236
= 5254 5
imp 23890 23891
all 23892
spec 244 581 3158
spec 23893 127 23894
spec 23888 1 23895
* 5232 1
= 23897 583
* 5232 547
= 23899 1
* 10405 5
* 10812 17
= 23902 1
spec 16972 127 16973
= 1 20964
refl 701
law 23906
subst 23905 701 547 3158 23907
subst 7799 701 6774 23904 23908
subst 23903 547 6774 23909 3158
* 5 10405
= 1 23902
* 142 12206
* 547 841
= 23914 1
* 12206 142
* 17 550
= 17822 23917
spec 10472 142 10473
spec 23918 142 23919
* 581 142
= 23899 3779
spec 16972 5 16973
refl 23921
law 23924
subst 23922 581 12206 23923 23925
= 1 23899
* 547 70
= 23897 23928
spec 16982 5 16983
spec 23929 142 23930
subst 23927 23921 23913 23931 23925
subst 23915 23921 23916 23926 23932
subst 23915 23916 23911 23920 23933
* 142 581
* 547 5232
= 23936 550
refl 23935
law 23938
subst 23937 581 12206 23923 23939
* 10812 1
* 547 550
= 23941 23942
spec 16982 142 16983
spec 23943 5 23944
subst 23903 23935 23913 23940 23945
subst 23903 23913 23911 23934 23946
refl 23901
law 23948
subst 23912 23901 23911 23947 23949
subst 23900 23916 23911 23920 23926
subst 23900 23911 23901 23950 23951
subst 23900 23901 6774 23910 23952
subst 23898 142 208 3158 23953
mp 23884 23896 23954
mp 23882 3158 23955
intro 23956
gen 23957
mp 23866 23881 23958
intro 23959
dne 23960
mp 273 23863 23961
intro 23962
mp 608 3158 23963
mp 89 3158 23964
intro 23965
gen 23966
mp 10399 23862 23967
intro 23968
dne 23969
intro 23970
dne 23971
mp 1001 3158 23972
intro 23973
mp 23752 23861 23974
intro 23975
dne 23976
intro 23977
intro 23978
intro 23979
intro 23980
intro 23981
gen 23982
gen 23983
gen 23984
gen 23985
mp 1010 23830 23986
intro 23987
mp 956 23389 21538
mp 23388 23989 23391
intro 23990
mp 1126 23412 23991
intro 23992
mp 972 3158 23993
subst 280 5 1 3158 8140
intro 23995
mp 864 23994 23996
intro 23997
intro 23998
intro 23999
gen 24000
gen 24001
mp 979 23988 24002
intro 24003
spec 868 5 3158
mp 2597 24005 8140
mp 267 24006 3158
mp 1125 23991 24007
intro 24008
intro 24009
mp 964 3158 24010
mp 986 3158 3158
intro 24012
intro 24013
mp 988 3158 24014
intro 24015
dne 24016
spec 985 1 24017
mp 303 24018 3158
mp 309 24019 3158
subst 303 1 17 24020 3158
mp 276 3158 24021
intro 24022
dne 24023
intro 24024
intro 24025
gen 24026
intro 24027
mp 965 24011 24028
intro 24029
intro 24030
gen 24031
gen 24032
mp 971 24004 24033
intro 24034
= 583 701
imp 24036 89
all 24037
imp 24038 89
= 59 20964
imp 24040 89
all 24041
imp 24042 89
imp 24043 867
all 24044
all 21271
imp 24045 24046
imp 24039 24047
imp 831 867
all 24049
imp 869 24050
imp 7956 24051
all 24052
spec 919 17 3158
spec 24053 69 24054
spec 24048 1 24055
mp 21092 24056 21113
mp 941 24057 3158
mp 915 3158 24058
= 272 701
imp 24060 89
all 24061
imp 24062 89
imp 24045 915
imp 24063 24064
imp 869 24046
imp 7947 24066
all 24067
spec 919 5 3158
spec 24068 69 24069
spec 24065 1 24070
mp 21123 24071 21137
mp 941 24072 3158
mp 869 24059 24073
intro 24074
intro 24075
mp 945 3158 24076
imp 939 303
imp 303 939
imp 24079 89
imp 24078 24080
imp 831 308
imp 295 24082
all 24083
imp 24043 498
imp 498 24043
imp 24086 89
imp 24085 24087
imp 24088 89
imp 24084 24089
imp 7345 308
imp 295 24091
all 24092
= 59 3762
imp 24094 89
all 24095
imp 24096 89
imp 24097 295
imp 295 24097
imp 24099 89
imp 24098 24100
imp 24101 89
imp 24093 24102
all 24103
spec 931 127 3158
spec 24104 17 24105
spec 24090 1 24106
imp 303 7883
all 24108
imp 915 869
imp 2961 24110
spec 919 1 3158
spec 918 5 24112
spec 24111 127 24113
mp 295 24114 3158
imp 621 898
all 24116
imp 24050 24084
spec 934 127 3158
spec 24118 5 24119
mp 24117 24120 3158
mp 24109 24115 24121
mp 7885 24107 24122
mp 24078 3158 3158
intro 24124
intro 24125
mp 24081 24123 24126
intro 24127
dne 24128
mp 939 24129 3158
mp 303 21421 24130
mp 295 24131 3158
intro 24132
intro 24133
gen 24134
intro 24135
mp 943 3158 21407
intro 24137
dne 24138
mp 869 24136 24139
intro 24140
mp 915 3158 3158
intro 24142
intro 24143
mp 943 3158 24144
intro 24145
dne 24146
mp 915 24141 24147
intro 24148
mp 944 24149 3158
intro 24150
mp 946 24077 24151
intro 24152
gen 24153
gen 24154
gen 24155
mp 952 24035 24156
intro 24157
gen 21425
intro 24159
gen 24160
gen 24161
mp 935 24158 24162
intro 24163
imp 855 295
imp 295 855
imp 24166 89
imp 24165 24167
spec 21210 1 21219
mp 923 24169 3158
mp 24165 3158 3158
intro 24171
intro 24172
mp 24168 24170 24173
intro 24174
dne 24175
subst 267 69 2501 18611 3158
mp 855 24176 24177
intro 24178
mp 924 3158 24179
spec 20666 17 20668
mp 295 24181 3158
subst 267 2501 69 21135 24182
intro 24183
mp 925 24180 24184
intro 24185
intro 24186
gen 24187
gen 24188
gen 24189
mp 932 24164 24190
intro 24191
= 70 547
imp 24193 89
all 24194
imp 24195 89
imp 6262 267
imp 24196 24197
spec 283 127 8009
spec 24198 17 24199
mp 498 24200 3158
mp 608 24201 3158
mp 303 21421 24202
mp 295 24203 3158
intro 24204
intro 24205
gen 24206
intro 24207
intro 24208
gen 24209
gen 24210
gen 24211
mp 920 24192 24212
intro 24213
= 59 163
imp 24215 89
all 24216
imp 24217 89
imp 303 877
imp 295 24219
all 24220
imp 24221 89
imp 873 24222
imp 24223 89
imp 24224 89
imp 97 24225
imp 24226 89
= 55 127
imp 24228 89
all 24229
imp 24230 89
imp 498 877
imp 303 24232
all 24233
imp 24234 89
imp 24231 24235
imp 24236 89
imp 24237 89
imp 873 24238
imp 24239 89
* 142 51
= 59 24241
imp 24242 89
all 24243
imp 24244 89
imp 939 24245
imp 7889 24246
imp 24240 24247
= 55 142
imp 24249 89
all 24250
imp 24251 89
imp 621 877
imp 498 24253
all 24254
imp 24255 89
imp 24252 24256
imp 24257 89
imp 24258 89
imp 24231 24259
imp 24260 89
= 59 16508
imp 24262 89
all 24263
imp 24264 89
imp 850 24265
imp 855 24266
imp 24261 24267
all 24268
imp 831 498
imp 621 24270
all 24271
imp 24272 89
imp 822 24273
imp 24274 89
imp 24275 89
imp 826 24276
imp 24277 89
imp 845 855
imp 850 24279
imp 24278 24280
all 24281
all 24282
spec 862 1 3158
spec 861 5 24284
spec 24283 51 24285
spec 24269 17 24286
spec 24248 1 24287
spec 888 1 3158
spec 887 5 24289
mp 900 24290 3158
mp 24227 24288 24291
= 7937 70
spec 24216 17 3158
subst 21006 70 7937 18469 21008
mp 24293 24294 24295
intro 24296
mp 24218 24292 24297
mp 904 24298 3158
subst 267 16508 17 17291 24299
intro 24300
mp 905 3158 24301
imp 4496 21153
spec 895 17 20667
spec 24303 5 24304
mp 303 24305 3158
intro 24306
mp 906 24302 24307
intro 24308
intro 24309
gen 24310
gen 24311
gen 24312
mp 913 24214 24313
intro 24314
= 583 646
imp 24316 89
all 24317
imp 24318 89
* 127 64
= 24320 69
spec 24317 64 3158
* 142 2501
= 24323 1
* 272 5
* 581 17
= 24326 7937
refl 24325
law 24328
subst 24327 272 17 3158 24329
= 1 24326
spec 12220 5 12226
subst 24331 24325 24320 24332 24329
subst 24324 24325 69 24330 24333
mp 24321 24322 24334
intro 24335
mp 24319 3158 24336
intro 24337
gen 24338
mp 275 3158 24339
intro 24340
dne 24341
intro 24342
gen 24343
gen 24344
gen 24345
mp 897 24315 24346
intro 24347
spec 97 5 3158
mp 873 3158 24349
mp 97 3158 22005
spec 865 1 3158
spec 864 51 24352
mp 308 24353 21423
intro 24354
intro 24355
gen 24356
mp 880 24351 24357
intro 24358
mp 883 24350 24359
intro 24360
intro 24361
gen 24362
gen 24363
mp 889 24348 24364
intro 24365
gen 23996
gen 24367
mp 866 24366 24368
intro 24369
= 59 11036
imp 24371 89
all 24372
imp 24373 89
= 59 1842
imp 24375 89
all 24376
imp 24377 89
* 142 1590
= 59 24379
imp 24380 89
all 24381
imp 24382 89
= 59 13613
imp 24384 89
all 24385
imp 24386 89
imp 24387 295
imp 24383 24388
all 24389
imp 24390 89
imp 24378 24391
imp 24392 89
imp 24393 89
imp 24374 24394
imp 24395 89
imp 24396 89
all 24397
* 547 1735
= 59 24399
imp 24400 89
all 24401
imp 24402 89
imp 24403 499
all 24404
imp 24405 89
imp 295 24406
imp 24407 89
imp 24408 89
imp 24383 24409
imp 24410 89
imp 24411 89
all 24412
imp 24413 89
spec 802 12206 3158
spec 24414 6776 24415
= 70 6774
imp 24417 89
all 24418
imp 24419 89
= 272 1842
imp 24421 89
all 24422
imp 24423 89
= 272 11036
imp 24425 89
all 24426
imp 24427 89
mp 24393 3158 3158
intro 24429
intro 24430
mp 24395 3158 24431
intro 24432
dne 24433
mp 24390 3158 3158
intro 24435
intro 24436
mp 24392 24434 24437
intro 24438
dne 24439
spec 24389 17 24440
= 841 841
spec 24426 547 3158
refl 841
law 24444
mp 24442 24443 24445
intro 24446
mp 24428 24441 24447
= 846 846
spec 24422 142 3158
refl 846
law 24451
mp 24449 24450 24452
intro 24453
mp 24424 24448 24454
= 272 16351
imp 24456 89
all 24457
imp 24458 89
= 70 16351
imp 24460 89
all 24461
imp 24462 89
imp 280 5091
imp 608 24464
imp 267 6262
imp 7956 24466
all 24467
spec 284 17 3158
spec 24468 5 24469
spec 24465 6774 24470
= 272 13613
imp 24472 89
all 24473
imp 24474 89
= 272 24379
imp 24476 89
all 24477
imp 24478 89
= 59 13640
imp 24480 89
all 24481
imp 24482 89
imp 24483 303
imp 24403 24484
= 70 13613
imp 24486 89
all 24487
imp 24488 89
all 24485
imp 24490 89
imp 24489 24491
= 70 24379
imp 24493 89
all 24494
imp 24495 89
imp 24492 89
imp 24497 89
imp 24496 24498
mp 24497 3158 3158
intro 24500
intro 24501
mp 24499 3158 24502
intro 24503
dne 24504
mp 24490 3158 3158
intro 24506
intro 24507
mp 24492 24505 24508
intro 24509
dne 24510
spec 24485 17 24511
mp 24479 24512 3158
mp 24475 24513 3158
mp 276 24471 24514
= 59 16368
imp 24516 89
all 24517
imp 24518 89
= 23897 548
imp 24520 89
all 24521
imp 24522 89
imp 267 24523
* 3762 1
= 24525 2902
imp 24526 89
all 24527
imp 24528 89
imp 267 24529
all 24530
spec 811 127 3158
spec 24531 1 24532
spec 24524 142 24533
imp 7345 831
imp 7360 24535
= 550 827
imp 24537 89
all 24538
imp 24539 89
all 24536
imp 24541 89
imp 24540 24542
= 550 1590
imp 24544 89
all 24545
imp 24546 89
imp 24543 89
imp 24548 89
imp 24547 24549
mp 24548 3158 3158
intro 24551
intro 24552
mp 24550 3158 24553
intro 24554
dne 24555
mp 24541 3158 3158
intro 24557
intro 24558
mp 24543 24556 24559
intro 24560
dne 24561
spec 24536 1 24562
= 12218 24379
imp 24564 89
all 24565
imp 24566 89
imp 24523 267
imp 5480 24568
imp 4965 89
imp 24529 267
imp 24570 24571
all 24572
spec 817 127 3158
spec 24573 1 24574
spec 24569 827 24575
mp 21559 24576 3158
subst 21704 272 5 3158 11804
mp 24496 3158 3158
intro 24579
intro 24580
mp 24499 3158 24581
intro 24582
dne 24583
subst 24403 5 272 24578 24584
mp 24567 24577 24585
mp 7345 24563 24586
= 12218 13613
imp 24588 89
all 24589
imp 24590 89
spec 24569 547 24575
mp 21559 24592 3158
mp 24489 3158 3158
intro 24594
intro 24595
mp 24492 24505 24596
intro 24597
dne 24598
subst 24483 5 272 24578 24599
mp 24591 24593 24600
mp 831 24587 24601
mp 621 24534 24602
subst 24519 272 5 3158 24603
mp 24463 24515 24604
mp 24459 3158 24605
intro 24606
gen 24607
mp 279 24455 24608
intro 24609
dne 24610
mp 24420 3158 24611
intro 24612
gen 24613
mp 24398 24416 24614
intro 24615
dne 24616
mp 855 3158 24617
intro 24618
= 1 851
= 2002 0
spec 49 17 3158
subst 24621 0 5 10573 24622
subst 24620 2501 0 24623 10095
spec 102 1 3158
subst 267 0 2501 24624 24625
mp 855 3158 24626
intro 24627
mp 1013 24619 24628
intro 24629
dne 24630
intro 24631
intro 24632
intro 24633
gen 24634
gen 24635
gen 24636
gen 24637
gen 24638
mp 863 24370 24639
intro 24640
spec 274 1 3158
mp 21559 23867 3158
* 163 208
= 24644 235
* 161 208
= 24646 6763
= 161 127
imp 24647 24648
* 2082 208
= 24650 236
= 2082 5
imp 24651 24652
all 24653
spec 244 163 3158
spec 24654 17 24655
spec 24649 1 24656
= 19238 272
* 161 547
= 24659 1
* 701 5
* 20964 17
= 24662 1
spec 16972 17 16973
subst 24663 161 846 24664 3158
= 1 24662
* 16351 17
= 24667 1
* 127 12206
* 142 841
= 24670 1
* 6776 142
spec 19228 142 19229
* 163 142
= 24659 3779
refl 24674
law 24676
subst 24675 163 6776 6781 24677
= 1 24659
spec 19240 142 19241
subst 24679 24674 24669 24680 24677
subst 24671 24674 24672 24678 24681
subst 24671 24672 17112 24673 24682
* 127 581
* 142 5232
= 24685 583
refl 24684
law 24687
subst 24686 581 12206 23923 24688
= 16947 16989
spec 12224 142 12225
spec 24690 5 24691
subst 24668 24684 24669 24689 24692
subst 24668 24669 17112 24683 24693
= 24662 7937
refl 24661
law 24696
subst 24695 701 6774 23904 24697
subst 24663 18502 17112 24694 24698
subst 24666 24661 17112 24699 24697
subst 24660 24672 17112 24673 24678
subst 24660 17112 24661 24700 24701
subst 24660 24661 846 24665 24702
subst 24658 142 208 3158 24703
mp 24645 24657 24704
mp 21558 3158 24705
intro 24706
gen 24707
mp 23866 24643 24708
intro 24709
dne 24710
mp 264 24642 24711
intro 24712
mp 276 3158 24713
intro 24714
gen 24715
mp 807 3158 24716
intro 24717
dne 24718
intro 24719
intro 24720
gen 24721
gen 24722
gen 24723
mp 818 24641 24724
intro 24725
= 17786 161
imp 24727 89
all 24728
imp 24729 89
spec 24728 1 3158
= 24661 1
* 142 163
= 24733 583
refl 18748
law 24735
subst 24734 70 5 3158 24736
= 1 24733
= 24733 1
* 127 7937
* 142 6776
= 24741 1
* 1 646
* 5 701
= 24744 59
refl 24743
law 24746
subst 24745 646 851 6784 24747
* 2002 17
spec 12209 17 12210
* 272 17
* 581 127
= 24752 2002
refl 24751
law 24754
subst 24753 272 2002 12213 24755
= 1 24752
spec 12220 17 12226
subst 24757 24751 24740 24758 24755
subst 24742 24751 24749 24756 24759
subst 24742 24749 24743 24750 24760
subst 24742 24743 17091 24748 24761
subst 24734 70 7937 18469 24736
subst 24739 24740 17091 24762 24763
subst 24738 18748 17091 24764 24736
= 18502 1
* 17 2002
= 24669 1
* 7937 127
spec 18461 127 18462
* 70 127
= 24674 6778
refl 24771
law 24773
subst 24772 70 7937 18469 24774
= 1 24674
spec 10471 127 18474
subst 24776 24771 24767 24777 24774
subst 24768 24771 24769 24775 24778
subst 24768 24769 17091 24770 24779
= 24684 272
refl 18482
law 24782
subst 24781 272 2002 12213 24783
spec 17330 1 17333
subst 24766 18482 24767 24784 24785
subst 24766 24767 17091 24780 24786
= 24661 64
refl 804
law 24789
subst 24788 646 851 6784 24790
subst 24732 17415 17091 24787 24791
subst 24732 17091 18748 24765 24792
subst 24732 18748 163 24737 24793
mp 805 24731 24794
intro 24795
mp 24730 3158 24796
intro 24797
gen 24798
mp 266 3158 24799
intro 24800
dne 24801
intro 24802
gen 24803
gen 24804
gen 24805
mp 812 24726 24806
intro 24807
imp 621 499
all 24809
imp 24810 89
imp 295 24811
imp 24812 89
imp 24813 89
imp 498 24814
imp 24815 89
imp 24816 89
all 24817
imp 24818 89
imp 6211 24819
imp 16025 797
all 24821
spec 800 5 3158
spec 24822 5 24823
spec 24820 1 24824
mp 8614 24825 8616
gen 24826
gen 24827
mp 803 24808 24828
intro 24829
= 25 410
imp 24831 89
all 24832
imp 24833 89
imp 24834 797
all 24835
all 24836
imp 800 24837
all 24838
= 25 0
imp 24840 89
all 24841
imp 24842 89
imp 24843 797
all 24844
all 24845
ind 800
imp 303 393
all 24848
imp 24849 89
imp 92 24850
imp 24851 89
imp 24852 89
imp 295 24853
imp 24854 89
spec 795 1 3158
imp 303 303
imp 295 24857
all 24858
imp 24859 89
imp 2597 24860
imp 24861 89
imp 24862 89
imp 267 24863
imp 24864 89
spec 391 5 3158
mp 24843 24866 3158
subst 472 5 0 24867 5866
spec 401 1 3158
subst 24865 0 5 24868 24869
mp 24855 24856 24870
intro 24871
intro 24872
gen 24873
gen 24874
mp 24846 24847 24875
imp 447 310
= 454 17
imp 24878 89
all 24879
imp 24880 89
imp 24881 89
imp 432 24882
imp 24883 89
imp 453 24884
imp 24885 89
imp 24877 24886
imp 24887 89
imp 24888 89
all 24889
spec 492 5 4262
imp 784 89
all 24892
imp 24893 89
imp 638 89
all 24895
imp 15271 797
imp 15374 797
all 24898
spec 24899 1 3158
spec 24897 17 24900
spec 322 127 6669
= 128 674
imp 24903 89
all 24904
imp 24905 89
spec 6061 410 6067
mp 24885 3158 3158
intro 24908
intro 24909
mp 24887 3158 24910
intro 24911
dne 24912
mp 453 24913 5446
mp 432 3158 3158
intro 24915
intro 24916
mp 24883 24914 24917
intro 24918
dne 24919
mp 432 24907 24920
mp 24906 24921 3158
mp 7121 24902 24922
mp 1464 24901 24923
imp 831 622
all 24925
imp 24926 89
imp 498 24927
imp 24928 89
imp 24929 89
imp 621 24930
imp 24931 89
imp 24932 89
all 24933
imp 24934 89
spec 24933 1 3158
= 17 127
imp 2870 24937
+ 550 127
= 24939 142
imp 24940 89
all 24941
imp 24942 89
imp 24943 89
imp 700 24944
imp 24945 89
imp 2876 24946
imp 24947 89
imp 24938 24948
imp 24949 89
imp 831 295
imp 498 24951
all 24952
imp 24953 89
imp 621 24954
imp 24955 89
imp 24956 89
imp 303 24957
imp 24958 89
imp 24959 24932
imp 24950 24960
imp 4965 3195
= 4972 547
imp 24963 89
all 24964
imp 24965 89
imp 24966 89
imp 1728 24967
imp 24968 89
imp 4971 24969
imp 24970 89
imp 24962 24971
imp 24972 89
imp 7345 295
imp 303 24974
all 24975
imp 24976 89
imp 831 24977
imp 24978 89
imp 24979 89
imp 295 24980
imp 24981 89
imp 7345 24951
all 24983
imp 24984 89
imp 621 24985
imp 24986 89
imp 24987 89
imp 831 24988
imp 24989 89
imp 24982 24990
imp 24973 24991
all 24992
imp 5019 755
= 5025 127
imp 24995 89
all 24996
imp 24997 89
imp 24998 89
imp 1955 24999
imp 25000 89
imp 5024 25001
imp 25002 89
imp 24994 25003
imp 25004 89
imp 7360 295
imp 303 25006
all 25007
imp 25008 89
imp 7345 25009
imp 25010 89
imp 25011 89
imp 295 25012
imp 25013 89
imp 7360 508
all 25015
imp 25016 89
imp 303 25017
imp 25018 89
imp 25019 89
imp 7345 25020
imp 25021 89
imp 25014 25022
imp 25005 25023
all 25024
all 25025
spec 789 127 3158
spec 25026 17 25027
spec 24993 5 25028
spec 24961 1 25029
mp 776 25030 3158
mp 638 25031 3158
mp 784 24936 25032
intro 25033
mp 24935 3158 25034
intro 25035
gen 25036
mp 24896 24924 25037
intro 25038
dne 25039
mp 24894 3158 25040
intro 25041
gen 25042
mp 24890 24891 25043
intro 25044
dne 25045
mp 797 3158 25046
intro 25047
subst 24865 0 5 10573 24869
mp 24855 24856 25049
intro 25050
mp 797 3158 25051
intro 25052
mp 1013 25048 25053
intro 25054
dne 25055
intro 25056
gen 25057
gen 25058
intro 25059
gen 25060
mp 24839 24876 25061
mp 801 24830 25062
intro 25063
imp 621 24951
all 25065
imp 25066 89
imp 621 25067
imp 25068 89
imp 25069 89
imp 498 25070
imp 25071 89
imp 25072 24932
imp 831 499
all 25074
imp 25075 89
imp 295 25076
imp 25077 89
imp 25078 89
imp 621 25079
imp 25080 89
imp 303 24951
all 25082
imp 25083 89
imp 621 25084
imp 25085 89
imp 25086 89
imp 295 25087
imp 25088 89
imp 25081 25089
all 25090
spec 519 17 3158
spec 25091 127 25092
spec 25073 1 25093
= 559 6033
imp 25095 89
all 25096
imp 25097 89
imp 25098 89
all 25099
imp 25100 89
= 3776 5516
imp 25102 89
all 25103
imp 25104 89
imp 25105 89
all 25106
imp 25107 89
imp 24959 25072
imp 25108 25109
= 5619 5667
imp 25111 89
all 25112
imp 25113 89
imp 25114 89
all 25115
imp 25116 89
imp 621 24974
all 25118
imp 25119 89
imp 831 25120
imp 25121 89
imp 25122 89
imp 498 25123
imp 25124 89
imp 25125 24982
imp 25117 25126
all 25127
+ 142 5054
= 25129 5541
imp 25130 89
all 25131
imp 25132 89
imp 25133 89
all 25134
imp 25135 89
imp 498 25006
all 25137
imp 25138 89
imp 7345 25139
imp 25140 89
imp 25141 89
imp 303 25142
imp 25143 89
imp 25144 25014
imp 25136 25145
all 25146
all 25147
spec 643 127 3158
spec 25148 5 25149
spec 25128 17 25150
spec 25110 1 25151
imp 2870 448
= 2890 142
imp 25154 89
all 25155
imp 25156 89
imp 25157 89
imp 710 25158
imp 25159 89
imp 2876 25160
imp 25161 89
imp 25153 25162
imp 25163 89
= 5651 5516
imp 25165 89
all 25166
imp 25167 89
imp 25168 89
all 25169
imp 25170 89
imp 25164 25171
spec 4238 127 4239
spec 25172 5 25173
mp 776 25174 3158
mp 25101 25152 25175
mp 638 25176 3158
mp 630 25094 25177
intro 25178
intro 25179
gen 25180
gen 25181
gen 25182
gen 25183
mp 790 25064 25184
intro 25185
imp 1266 89
all 25187
imp 21693 89
all 25189
imp 25190 89
imp 477 25191
imp 25192 89
imp 664 25193
imp 25194 89
imp 25195 89
all 25196
imp 25197 89
spec 672 17 3158
spec 25198 5 25199
= 582 4826
imp 25201 89
all 25202
imp 25203 89
imp 25204 89
all 25205
imp 25206 89
spec 25205 1 3158
+ 127 5178
= 5949 25209
spec 744 0 3158
= 535 1
+ 163 17
= 25213 1
* 127 0
+ 142 25215
= 1 25216
= 25216 1
= 25216 143
mul0 17
law 25220
refl 25209
law 25222
subst 25219 5178 0 25221 25223
subst 25218 5897 127 5899 25224
subst 25217 25209 127 25225 25223
imp 21775 89
imp 754 4216
= 4862 547
imp 25229 89
all 25230
imp 25231 89
imp 25232 89
imp 345 25233
imp 25234 89
imp 760 25235
imp 25236 89
imp 25228 25237
imp 25238 89
imp 25239 1256
imp 25227 25240
= 21675 827
imp 25242 89
imp 4988 25243
imp 25244 89
imp 25245 89
all 25246
imp 25247 89
imp 2876 25248
imp 25249 89
imp 21674 25250
imp 25251 89
imp 2870 4701
= 2890 827
imp 25254 89
all 25255
imp 25256 89
imp 25257 89
imp 710 25258
imp 25259 89
imp 2876 25260
imp 25261 89
imp 25253 25262
imp 25263 89
imp 25264 712
imp 25252 25265
all 25266
= 647 1590
imp 25268 89
imp 345 25269
imp 25270 89
imp 25271 89
all 25272
imp 25273 89
imp 453 25274
imp 25275 89
imp 645 25276
imp 25277 89
imp 447 7346
= 454 1590
imp 25280 89
all 25281
imp 25282 89
imp 25283 89
imp 432 25284
imp 25285 89
imp 453 25286
imp 25287 89
imp 25279 25288
imp 25289 89
= 433 827
imp 25290 25291
imp 25278 25292
all 25293
all 25294
spec 740 127 3158
spec 25295 17 25296
spec 25267 1 25297
spec 25241 5 25298
mp 1266 25299 3158
mp 2937 25300 3158
subst 25214 127 25209 25226 25301
+ 7937 5
= 1 25213
= 25213 42
refl 478
law 25306
subst 25305 70 7937 18469 25307
subst 25304 478 25303 25308 25307
+ 5 7937
spec 3230 7937 3231
= 535 25
refl 5949
law 25313
subst 25312 70 7937 18469 25314
subst 25212 25310 25303 25311 25315
subst 25212 25303 478 25309 25316
subst 25212 478 25209 25302 25317
mp 25210 25211 25318
intro 25319
mp 746 25208 25320
intro 25321
mp 25207 3158 25322
intro 25323
gen 25324
mp 25188 25200 25325
intro 25326
dne 25327
intro 25328
gen 25329
gen 25330
gen 25331
mp 753 25186 25332
intro 25333
imp 754 447
= 22683 547
imp 25336 89
imp 710 25337
imp 25338 89
imp 25339 89
all 25340
imp 25341 89
imp 760 25342
imp 25343 89
imp 25335 25344
imp 25345 89
imp 25239 651
imp 25346 25347
imp 760 25348
imp 25264 715
imp 25252 25350
imp 2876 25351
all 25352
imp 25291 89
imp 432 25354
imp 25355 89
imp 25290 25356
imp 25278 25357
imp 453 25358
all 25359
all 25360
spec 734 127 3158
spec 25361 17 25362
spec 25353 5 25363
spec 25349 1 25364
mp 453 25365 5446
mp 658 25366 3158
mp 465 25367 3158
mp 434 3158 3158
intro 25369
intro 25370
mp 436 25368 25371
intro 25372
dne 25373
mp 434 3158 25374
intro 25375
= 1525 1
spec 3 1 3158
= 1525 13
= 646 7937
subst 25380 17 0 3158 21002
subst 22746 2853 0 5901 25381
refl 433
law 25383
subst 25379 69 0 25382 25384
subst 25377 2 1 25378 25385
subst 25377 1 127 5457 25386
mp 434 3158 25387
intro 25388
mp 813 25376 25389
intro 25390
dne 25391
intro 25392
intro 25393
gen 25394
gen 25395
gen 25396
gen 25397
mp 741 25334 25398
intro 25399
mp 453 21764 3158
= 1525 142
imp 25402 89
imp 764 25403
imp 25404 89
+ 20964 1
= 25406 827
imp 25407 89
imp 4988 25408
imp 25409 89
imp 755 89
imp 6336 25411
imp 5242 5292
imp 21793 25413
spec 21811 1 21826
spec 25414 17 25415
mp 21788 25416 3158
mp 5215 25417 3158
mp 755 3158 3158
intro 25419
intro 25420
mp 25412 25418 25421
intro 25422
dne 25423
subst 25410 5 17 25424 3158
intro 25425
mp 5215 25426 5352
mp 706 3158 25427
intro 25428
gen 25429
mp 5208 3158 25430
intro 25431
dne 25432
intro 25433
mp 5209 25434 5366
intro 25435
mp 764 25436 5374
intro 25437
mp 760 5386 3158
mp 5212 25438 25439
intro 25440
mp 648 25441 21861
intro 25442
mp 345 25443 21869
intro 25444
mp 651 25445 3158
mp 25405 3158 25446
intro 25447
gen 25448
mp 653 25401 25449
intro 25450
dne 25451
intro 25452
intro 25453
intro 25454
gen 25455
gen 25456
gen 25457
gen 25458
mp 735 25400 25459
intro 25460
= 547 208
imp 25462 89
all 25463
spec 403 142 3158
spec 4750 142 4755
mp 4740 25466 4765
intro 5350
intro 25468
mp 705 3158 25469
intro 25470
dne 25471
mp 700 25467 25472
mp 2876 25465 25473
= 142 17
imp 716 89
imp 25475 25476
imp 25477 89
= 675 6
imp 25479 89
all 25480
imp 25481 89
* 208 142
+ 25483 127
= 25484 827
imp 25485 89
imp 25482 25486
imp 25487 89
* 208 17
+ 25489 5
= 25490 827
imp 25491 89
imp 188 25492
imp 25493 89
imp 14769 5265
imp 7316 25495
spec 229 142 3158
spec 25496 17 25497
+ 18022 17
= 25499 1590
+ 58 142
= 25501 1590
imp 25502 1464
imp 25500 25503
imp 22567 25504
= 675 410
imp 25506 89
all 25507
imp 25508 89
+ 19171 127
= 25510 1735
+ 19676 547
= 25512 1735
imp 25513 219
imp 25511 25514
imp 25509 25515
all 25516
= 5227 674
imp 25518 89
all 25519
imp 25520 89
+ 10767 142
= 25522 1768
= 1633 1768
imp 25524 219
imp 25523 25525
imp 25521 25526
all 25527
all 25528
= 682 2381
= 685 2381
imp 25531 219
imp 25530 25532
imp 680 25533
all 25534
all 25535
all 25536
all 25537
spec 694 827 3158
spec 25538 1 25539
spec 15781 5 25540
spec 25529 127 25541
spec 25517 17 25542
spec 25505 142 25543
mp 188 25544 3158
mp 25491 25545 3158
mp 25485 25546 3158
mp 22725 25498 25547
= 5227 183
imp 25549 89
all 25550
imp 25551 89
+ 2669 142
= 25553 1590
+ 58 17
= 25555 1590
imp 25556 14769
imp 25554 25557
imp 25552 25558
= 5249 410
imp 25560 89
all 25561
imp 25562 89
+ 19171 547
= 25564 1735
+ 19676 127
= 25566 1735
imp 25567 219
imp 25565 25568
imp 25563 25569
all 25570
= 7197 674
imp 25572 89
all 25573
imp 25574 89
+ 10767 827
= 25576 1768
imp 25577 25525
imp 25575 25578
all 25579
all 25580
spec 15781 127 25540
spec 25581 5 25582
spec 25571 142 25583
spec 25559 17 25584
mp 25482 25585 3158
mp 25485 25586 3158
mp 25491 25587 3158
mp 16029 25548 25588
mp 25475 3158 25589
+ 25483 5
= 25484 25591
= 3806 42
imp 25593 25475
spec 15711 5 15712
spec 25594 25483 25595
= 25553 1
= 25499 25555
subst 4701 142 17 25589 15675
refl 25490
law 25600
subst 25598 17 142 25599 25601
= 1 25499
subst 25603 25490 827 3158 25601
subst 14186 25490 25591 25602 25604
subst 25597 827 25591 25605 3158
mp 25592 25596 25606
mp 716 25590 25607
intro 25608
intro 25609
mp 25491 3158 3158
intro 25611
intro 25612
mp 25493 3158 25613
intro 25614
dne 25615
mp 25491 25610 25616
intro 25617
mp 188 3158 3158
intro 25619
intro 25620
mp 25493 3158 25621
intro 25622
dne 25623
mp 188 25618 25624
intro 25625
+ 2002 17
= 25627 1590
imp 25628 89
imp 5998 25629
imp 25630 89
subst 25631 547 208 3158 3158
mp 25494 25626 25632
intro 25633
mp 25485 3158 3158
intro 25635
intro 25636
mp 25487 3158 25637
intro 25638
dne 25639
mp 25485 25634 25640
intro 25641
mp 25482 3158 3158
intro 25643
intro 25644
mp 25487 3158 25645
intro 25646
dne 25647
mp 25482 25642 25648
intro 25649
+ 3779 142
= 25651 1590
imp 25652 89
imp 7306 25653
imp 25654 89
subst 25655 547 208 3158 3158
mp 25488 25650 25656
mp 25478 3158 25657
intro 25658
gen 25659
mp 25464 25474 25660
intro 25661
dne 25662
intro 25663
intro 25664
gen 25665
gen 25666
gen 25667
gen 25668
gen 25669
gen 25670
mp 728 25461 25671
intro 25672
s 15715
+ 25674 1
= 25675 15715
imp 25676 89
all 25677
imp 25678 89
spec 196 682 3158
+ 15725 1
= 25681 15715
imp 25682 89
all 25683
imp 25684 89
= 25675 15725
imp 25686 89
all 25687
imp 25688 89
+ 13325 547
s 25690
+ 25691 1
+ 22476 142
= 25692 25693
imp 25694 89
all 25695
imp 25696 89
+ 25693 1
= 25698 5
imp 25699 89
all 25700
imp 25701 89
= 25692 5
imp 25703 89
all 25704
imp 25705 89
imp 25702 25706
imp 25697 25707
* 7196 142
+ 25709 827
s 25710
+ 25711 1
= 25712 17
imp 25713 89
all 25714
imp 25715 89
= 25712 5
imp 25717 89
all 25718
imp 25719 89
imp 123 25720
imp 25716 25721
all 25722
s 682
spec 140 25724 3158
spec 25723 685 25725
spec 25708 682 25726
+ 12988 676
+ 25728 1
= 25729 15725
imp 25730 89
all 25731
imp 25732 89
= 25675 25728
imp 25734 89
all 25735
imp 25736 89
+ 13325 1834
= 25692 25738
imp 25739 89
all 25740
imp 25741 89
+ 25738 1
= 25743 5
imp 25744 89
all 25745
imp 25746 89
imp 25747 25706
imp 25742 25748
+ 681 674
spec 25723 25750 25725
spec 25749 685 25751
+ 12988 674
+ 25753 1
= 25754 25728
imp 25755 89
all 25756
imp 25757 89
= 25675 25753
imp 25759 89
all 25760
imp 25761 89
+ 13325 676
= 25692 25763
imp 25764 89
all 25765
imp 25766 89
+ 25763 1
= 25768 5
imp 25769 89
all 25770
imp 25771 89
imp 25772 25706
imp 25767 25773
+ 681 410
spec 25723 25775 25725
spec 25774 25750 25776
= 25724 25775
= 25674 1
imp 25779 25706
spec 125 25724 3158
spec 25780 25775 25781
= 1 25753
addS 681 127
law 25784
refl 25775
law 25786
subst 25783 25775 25724 25785 25787
mp 25778 25782 25788
mp 25762 25777 25789
= 22464 12988
imp 25791 89
all 25792
imp 25793 89
+ 13325 1
= 25795 13325
imp 25796 89
all 25797
imp 25798 89
+ 13325 5
= 25768 25800
imp 25801 89
all 25802
imp 25803 89
imp 7306 25804
imp 25799 25805
+ 25709 1
= 25807 25709
imp 25808 89
all 25809
imp 25810 89
+ 25709 17
+ 25812 1
+ 25709 5
= 25813 25814
imp 25815 89
all 25816
imp 25817 89
imp 123 25818
imp 25811 25819
all 25820
+ 14247 1
= 25822 127
imp 25823 89
all 25824
imp 25825 89
+ 14247 17
+ 25827 1
= 25828 150
imp 25829 89
all 25830
imp 25831 89
imp 123 25832
imp 25826 25833
all 25834
all 25835
spec 159 681 3158
spec 25836 681 25837
spec 25821 410 25838
spec 25806 674 25839
spec 107 681 3158
mp 25794 25840 25841
mp 680 25842 3158
mp 25758 25790 25843
mp 25737 25752 25844
+ 1975 1
= 25846 15725
imp 25847 89
all 25848
imp 25849 89
= 25729 1975
imp 25851 89
all 25852
imp 25853 89
= 25743 22476
imp 25855 89
all 25856
imp 25857 89
= 22477 5
imp 25859 89
all 25860
imp 25861 89
imp 25862 25747
imp 25858 25863
+ 25709 7196
+ 25865 1
= 25866 17
imp 25867 89
all 25868
imp 25869 89
= 25866 5
imp 25871 89
all 25872
imp 25873 89
imp 123 25874
imp 25870 25875
all 25876
spec 140 25750 3158
spec 25877 684 25878
spec 25864 685 25879
* 676 183
+ 25881 1
= 25882 1975
imp 25883 89
all 25884
imp 25885 89
= 25729 25881
imp 25887 89
all 25888
imp 25889 89
* 1834 410
= 25743 25891
imp 25892 89
all 25893
imp 25894 89
+ 25891 1
= 25896 5
imp 25897 89
all 25898
imp 25899 89
imp 25900 25747
imp 25895 25901
* 674 6
spec 25877 25903 25878
spec 25902 684 25904
= 25750 25903
= 25728 1
imp 25907 25747
spec 125 25750 3158
spec 25908 25903 25909
= 1 25881
mulS 674 5
law 25912
refl 25903
law 25914
subst 25911 25903 25750 25913 25915
mp 25906 25910 25916
mp 25890 25905 25917
= 25896 2128
imp 25919 89
all 25920
imp 25921 89
imp 5998 25922
imp 13324 25923
= 7197 7196
imp 25925 89
all 25926
imp 25927 89
= 23357 11266
imp 25929 89
all 25930
imp 25931 89
imp 123 25932
imp 25928 25933
all 25934
= 7263 127
imp 25936 89
all 25937
imp 25938 89
* 7262 17
+ 25940 1
= 25941 163
imp 25942 89
all 25943
imp 25944 89
imp 123 25945
imp 25939 25946
all 25947
all 25948
spec 172 674 3158
spec 25949 674 25950
spec 25935 6 25951
spec 25924 1 25952
mp 13320 25953 13358
mp 201 25954 3158
mp 25886 25918 25955
mp 25854 25880 25956
= 685 685
spec 25848 17 3158
mp 25958 25959 15839
intro 25960
mp 25850 25957 25961
mp 25733 25845 25962
mp 25689 25727 25963
= 685 682
= 15725 1
imp 25966 25702
spec 125 685 3158
spec 25967 682 25968
= 1 15715
refl 682
law 25971
subst 25970 682 547 3158 25972
subst 25966 547 682 25973 3158
mp 25965 25969 25974
mp 25685 25964 25975
mp 25679 25680 25976
intro 25977
spec 358 1 3158
spec 357 5 25979
mp 2230 25980 3158
mp 201 25978 25981
intro 25982
dne 25983
intro 25984
intro 25985
intro 25986
gen 25987
gen 25988
gen 25989
gen 25990
gen 25991
gen 25992
mp 695 25673 25993
intro 25994
= 433 142
imp 25996 89
imp 432 25997
imp 25998 89
imp 25999 89
all 26000
imp 26001 89
imp 26002 89
all 26003
imp 26004 89
imp 256 26005
spec 445 5 3158
spec 26006 1 26007
mp 256 26008 6693
imp 25188 89
imp 715 89
all 26011
imp 26012 89
imp 760 26013
imp 26014 89
imp 4861 26015
imp 26016 89
imp 26017 89
all 26018
imp 26019 89
spec 26018 5 3158
imp 651 25346
imp 715 25252
all 26023
imp 25356 25278
all 26025
all 26026
spec 662 127 3158
spec 26027 17 26028
spec 26024 5 26029
spec 26022 1 26030
mp 437 26031 3158
mp 658 26021 26032
intro 26033
mp 26020 3158 26034
intro 26035
gen 26036
mp 439 3158 26037
intro 26038
dne 26039
mp 26010 3158 26040
intro 26041
gen 26042
mp 442 26009 26043
intro 26044
dne 26045
mp 671 3158 26046
intro 26047
imp 206 5120
+ 5174 1
= 26050 17
imp 26051 89
imp 299 26052
imp 26053 89
imp 26054 89
all 26055
imp 26056 89
imp 256 26057
imp 26058 89
imp 26049 26059
imp 26060 89
spec 669 0 3158
mp 26049 3158 5171
spec 4530 1 4531
mp 256 26064 3158
mp 4528 26065 6344
intro 26066
dne 26067
intro 26068
mp 26058 26063 26069
intro 26070
mp 26061 26062 26071
intro 26072
mp 671 3158 26073
intro 26074
mp 207 26048 26075
intro 26076
dne 26077
gen 26078
gen 26079
mp 673 25995 26080
intro 26081
imp 201 256
imp 20653 26083
spec 4753 208 4754
spec 26084 17 26085
spec 4761 1 4762
mp 112 26087 6688
mp 408 26086 26088
mp 436 3158 24917
intro 26090
dne 26091
mp 432 26089 26092
mp 453 6755 26093
mp 5439 26094 6759
intro 26095
dne 26096
intro 26097
mp 645 3158 26098
spec 652 1 3158
mp 437 26100 3158
intro 26101
intro 26102
mp 655 26099 26103
intro 26104
intro 26105
gen 26106
gen 26107
gen 26108
gen 26109
mp 663 26082 26110
intro 26111
spec 545 1 3158
spec 544 5 26113
= 2971 4572
imp 26115 89
all 26116
imp 26117 89
imp 26118 89
all 26119
imp 26120 89
+ 142 70
= 4571 26122
imp 26123 89
all 26124
imp 26125 89
imp 26126 89
all 26127
imp 26128 89
= 4786 4294
imp 26130 89
all 26131
imp 26132 89
imp 26133 89
all 26134
imp 26135 89
= 4623 2843
imp 26137 89
all 26138
imp 26139 89
imp 26140 89
all 26141
imp 26142 89
= 4786 2843
imp 26144 89
all 26145
imp 26146 89
imp 26147 89
all 26148
imp 26149 89
imp 26143 26150
imp 26136 26151
= 4805 593
imp 26153 89
all 26154
imp 26155 89
imp 26156 89
all 26157
imp 26158 89
imp 591 4812
imp 26159 26160
all 26161
spec 579 1 3158
spec 578 5 26163
spec 26162 17 26164
spec 26152 0 26165
imp 26143 4301
spec 603 1 3158
spec 602 17 26168
spec 26167 5 26169
imp 5515 26143
imp 24196 26171
= 272 827
imp 26173 89
all 26174
imp 26175 89
imp 5666 591
imp 26176 26177
all 26178
spec 613 1 3158
spec 612 127 26180
spec 26179 17 26181
spec 26172 5 26182
mp 627 3158 3158
intro 26184
intro 26185
mp 629 3158 26186
intro 26187
dne 26188
mp 498 3158 3158
intro 26190
intro 26191
mp 626 26189 26192
intro 26193
dne 26194
mp 498 26183 26195
mp 558 26196 3158
mp 2979 26170 26197
mp 26129 26166 26198
spec 616 1 3158
spec 615 17 26200
mp 303 3158 3158
intro 26202
intro 26203
mp 629 3158 26204
intro 26205
dne 26206
mp 303 26201 26207
mp 26121 26199 26208
mp 4579 26114 26209
mp 295 3158 26210
mp 498 3158 26195
imp 831 303
imp 621 26213
all 26214
imp 26215 89
imp 24196 26216
imp 26217 89
imp 26218 89
imp 4496 26219
mp 26218 3158 3158
intro 26221
intro 26222
mp 26220 3158 26223
intro 26224
dne 26225
mp 26215 3158 3158
intro 26227
intro 26228
mp 26217 26226 26229
intro 26230
dne 26231
spec 26214 1 26232
+ 547 69
= 26234 4572
imp 26235 89
all 26236
imp 26237 89
imp 26238 89
all 26239
imp 26240 89
spec 544 127 26113
= 26234 26122
imp 26243 89
all 26244
imp 26245 89
imp 26246 89
all 26247
imp 26248 89
+ 827 163
= 26250 4294
imp 26251 89
all 26252
imp 26253 89
imp 26254 89
all 26255
imp 26256 89
= 26250 2843
imp 26258 89
all 26259
imp 26260 89
imp 26261 89
all 26262
imp 26263 89
imp 26143 26264
imp 26257 26265
+ 1590 581
= 26267 593
imp 26268 89
all 26269
imp 26270 89
imp 26271 89
all 26272
imp 26273 89
= 26267 584
imp 26275 89
all 26276
imp 26277 89
imp 26278 89
all 26279
imp 26280 89
imp 591 26281
imp 26274 26282
all 26283
spec 578 127 26163
spec 26284 17 26285
spec 26266 0 26286
= 2971 5802
imp 26288 89
all 26289
imp 26290 89
imp 26291 89
all 26292
imp 26293 89
spec 26167 127 26169
= 70 827
imp 26296 89
all 26297
imp 26298 89
imp 5626 26143
imp 26299 26300
= 272 1590
imp 26302 89
all 26303
imp 26304 89
imp 5501 591
imp 26305 26306
all 26307
spec 612 142 26180
spec 26308 17 26309
spec 26301 127 26310
mp 621 26311 3158
imp 5538 5613
spec 5685 127 5686
spec 26313 17 26314
mp 2912 26315 3158
mp 25108 26312 26316
mp 26294 26295 26317
mp 26249 26287 26318
mp 303 26201 3158
mp 26121 26319 26320
mp 26241 26242 26321
mp 498 26233 26322
mp 621 26323 3158
intro 26324
intro 26325
gen 26326
mp 632 26212 26327
intro 26328
mp 635 26211 26329
intro 26330
intro 26331
intro 26332
gen 26333
gen 26334
gen 26335
gen 26336
mp 644 26112 26337
intro 26338
= 582 4794
imp 26340 89
all 26341
imp 26342 89
imp 26343 89
all 26344
imp 26345 89
+ 17 25215
= 26347 536
imp 26348 89
all 26349
imp 26350 89
spec 26344 0 3158
= 5948 4572
spec 26349 1 3158
= 26347 1
= 163 1
+ 0 163
= 1 26357
= 26357 1
+ 0 7937
spec 3 7937 3158
= 26357 2
refl 4572
law 26363
subst 26362 70 7937 18469 26364
subst 26359 26360 7937 26361 26365
subst 26358 4572 7937 26366 26364
subst 26356 7937 4572 26367 18469
subst 21006 70 5 3158 21008
subst 717 70 4572 26368 26369
= 26347 25
refl 5948
law 26372
subst 26371 5178 0 25221 26373
subst 26355 6439 5 6442 26374
subst 26355 5 4572 26370 26375
mp 26353 26354 26376
intro 26377
mp 26351 26352 26378
intro 26379
mp 26346 3158 26380
intro 26381
gen 26382
mp 266 3158 26383
intro 26384
dne 26385
intro 26386
gen 26387
gen 26388
mp 617 26339 26389
intro 26390
= 5619 5002
imp 26392 89
all 26393
imp 26394 89
imp 26395 89
all 26396
imp 26397 89
+ 827 5054
+ 547 5056
= 26399 26400
imp 26401 89
all 26402
imp 26403 89
imp 26404 89
all 26405
imp 26406 89
* 1590 646
+ 547 26408
= 26409 5002
imp 26410 89
all 26411
imp 26412 89
spec 26405 69 3158
* 827 69
+ 142 26415
* 827 70
+ 127 26417
= 26416 26418
spec 26411 70 3158
= 26409 1
* 3762 5
+ 142 26422
* 4013 17
+ 547 26424
= 26425 1
+ 127 24525
* 4013 5
+ 142 26428
= 26429 1
* 1 3888
+ 26431 127
* 1590 163
+ 142 26433
= 1 26434
= 26434 1
+ 127 26431
spec 3807 26431 3808
= 26434 143
= 26433 1
* 827 7937
* 1590 6776
= 26442 1
* 1 3762
* 5 4013
= 26445 59
spec 19513 17 19514
refl 26444
law 26448
subst 26446 3762 3888 26447 26449
* 3827 17
* 1803 1
* 5 3753
= 26452 26453
spec 85 827 10459
spec 26454 17 26455
* 2904 17
* 3751 127
= 26458 2002
spec 19513 1 19514
refl 26457
law 26461
subst 26459 2904 3827 26460 26462
= 1 26458
* 3751 1
* 1590 59
= 26465 26466
spec 19526 1 19527
spec 26467 17 26468
subst 26464 26457 26441 26469 26462
subst 26443 26457 26451 26463 26470
subst 26443 26451 26444 26456 26471
subst 26443 26444 26431 26450 26472
= 26433 3753
refl 26417
law 26475
subst 26474 70 7937 18469 26476
subst 26440 26441 26431 26473 26477
refl 26418
law 26479
subst 26439 26417 26431 26478 26480
subst 26436 26437 26432 26438 26481
subst 26435 26418 26432 26482 26480
= 26429 143
= 26428 1
* 3888 1
* 3907 5
= 26487 1
* 17 3827
* 127 1803
= 26490 1
* 7937 827
spec 18461 827 18462
* 70 827
* 163 1590
= 26495 12102
refl 26494
law 26497
subst 26496 70 7937 18469 26498
= 1 26495
spec 10471 827 18474
subst 26500 26494 26489 26501 26498
subst 26491 26494 26492 26499 26502
subst 26491 26492 26431 26493 26503
* 17 2904
* 127 3751
= 26506 272
refl 26505
law 26508
subst 26507 2904 3827 26460 26509
* 3907 1
* 127 3753
= 26511 26512
spec 17331 827 17332
spec 26513 1 26514
subst 26488 26505 26489 26510 26515
subst 26488 26489 26431 26504 26516
= 26428 64
refl 24525
law 26519
subst 26518 3762 3888 26447 26520
subst 26485 26486 26431 26517 26521
refl 26427
law 26523
subst 26484 24525 26431 26522 26524
subst 26430 26437 26432 26438 26525
subst 26430 26432 26418 26483 26526
+ 142 64
= 3776 26528
= 1 4013
refl 3762
law 26531
subst 26530 3762 547 3158 26532
subst 26529 547 3762 26533 3871
subst 3868 26427 26418 26527 26534
subst 3917 551 26418 26535 3158
+ 547 7937
= 26425 26537
refl 26423
law 26539
subst 26538 3762 547 3158 26540
subst 26426 549 26418 26536 26541
* 5 3888
+ 26543 142
= 1 26425
+ 142 26543
spec 3898 26543 3899
= 26425 3896
= 26424 1
* 3888 5
* 3907 17
= 26551 1
* 17 1882
* 127 3856
= 26554 1
* 2501 827
spec 18483 827 18484
* 69 827
* 646 1590
= 26559 12102
refl 26558
law 26561
subst 26560 69 2501 18611 26562
= 1 26559
spec 18749 827 18750
subst 26564 26558 26553 26565 26562
subst 26555 26558 26556 26563 26566
subst 26555 26556 26543 26557 26567
* 17 2902
* 1590 17
* 127 26570
= 26571 272
spec 19513 5 19514
refl 26569
law 26574
subst 26572 2902 1882 26573 26575
spec 26513 5 26514
subst 26552 26569 26553 26576 26577
subst 26552 26553 26543 26568 26578
= 26424 7937
refl 26422
law 26581
subst 26580 3762 3888 26447 26582
subst 26549 26550 26543 26579 26583
subst 26548 26422 26543 26584 26540
subst 26426 26546 26544 26547 26585
subst 26545 26423 26544 26586 26540
= 26409 3896
= 26408 1
* 827 2501
* 1590 851
= 26591 1
* 5 3762
* 17 4013
= 26594 70
refl 26593
law 26596
subst 26595 3762 3888 26447 26597
* 1882 17
* 3856 1
* 17 3753
= 26600 26601
spec 10472 827 10473
spec 26602 17 26603
* 2902 17
* 26570 127
= 26606 2002
refl 26605
law 26608
subst 26607 2902 1882 26573 26609
= 1 26606
* 26570 1
* 1590 70
= 26612 26613
spec 19526 5 19527
spec 26614 17 26615
subst 26611 26605 26590 26616 26609
subst 26592 26605 26599 26610 26617
subst 26592 26599 26593 26604 26618
subst 26592 26593 26543 26598 26619
= 26408 3753
refl 26415
law 26622
subst 26621 69 2501 18611 26623
subst 26589 26590 26543 26620 26624
refl 26416
law 26626
subst 26588 26415 26543 26625 26627
subst 26421 26546 26544 26547 26628
subst 26421 26544 26423 26587 26629
subst 26421 26423 26418 26542 26630
mp 26419 26420 26631
intro 26632
mp 26413 26414 26633
intro 26634
mp 26407 3158 26635
intro 26636
gen 26637
mp 554 3158 26638
intro 26639
dne 26640
mp 26398 3158 26641
intro 26642
gen 26643
mp 557 3158 26644
intro 26645
dne 26646
mp 4656 3158 26647
intro 26648
gen 26649
mp 607 3158 26650
intro 26651
dne 26652
intro 26653
intro 26654
gen 26655
gen 26656
gen 26657
gen 26658
mp 614 26391 26659
intro 26660
spec 25106 1 3158
= 584 582
spec 25096 5 3158
+ 142 5232
= 1 26665
refl 582
law 26667
subst 26666 582 584 3158 26668
mp 26663 26664 26669
intro 26670
mp 25098 26662 26671
intro 26672
mp 25108 3158 26673
intro 26674
gen 26675
mp 587 3158 26676
intro 26677
dne 26678
mp 25101 3158 26679
intro 26680
gen 26681
mp 590 3158 26682
intro 26683
dne 26684
intro 26685
gen 26686
gen 26687
gen 26688
mp 604 26661 26689
intro 26690
= 5629 26400
imp 26692 89
all 26693
imp 26694 89
imp 26695 89
all 26696
imp 26697 89
+ 1735 5559
+ 827 5561
= 26699 26700
imp 26701 89
all 26702
imp 26703 89
imp 26704 89
all 26705
imp 26706 89
* 1735 148
+ 1590 26708
= 26709 26400
imp 26710 89
all 26711
imp 26712 89
spec 26705 150 3158
* 1590 150
+ 827 26715
* 1590 25
+ 142 26717
= 26716 26718
spec 26711 25 3158
= 26709 1
+ 4014 3751
* 1735 142
+ 1590 26723
* 1735 17
+ 26724 26725
= 26726 1
+ 547 26570
+ 26728 3751
+ 827 5301
+ 26730 26725
= 26731 1
+ 5619 26570
+ 827 26725
+ 26734 5301
= 26735 1
+ 5002 26570
+ 5055 5301
= 26738 1
+ 3856 142
+ 12102 26740
* 1735 150
+ 547 26742
= 1 26743
= 26743 1
+ 12102 3856
+ 142 26746
* 127 1735
+ 1956 26748
+ 547 26749
= 26750 1
+ 142 3856
+ 12102 26752
+ 547 26748
+ 1956 26754
+ 1956 1
= 26755 26756
spec 3898 3856 3899
refl 26753
law 26759
subst 26757 26752 26740 26758 26760
+ 547 26756
+ 1956 3896
= 26762 26763
spec 12289 12102 12290
spec 26764 3856 26765
subst 26751 26753 26741 26761 26766
= 26743 3896
= 26742 1
* 1590 42
* 1735 2827
= 26771 1
+ 3753 26570
+ 5054 5301
= 26774 1
+ 12102 26570
+ 1956 5301
= 26777 26756
= 5056 13917
spec 66 1590 3158
spec 26779 17 26780
refl 26776
law 26782
subst 26778 26570 3856 26781 26783
+ 1 5301
= 26774 26785
spec 26779 1 26780
refl 26773
law 26788
subst 26786 3753 12102 26787 26789
subst 26775 26776 26746 26784 26790
* 1735 8
+ 5054 5056
= 26792 26793
* 1768 8
+ 5559 5561
= 26795 26796
all 26797
spec 74 1590 3158
spec 26798 1 26799
spec 26794 17 26800
subst 26772 26773 26746 26791 26801
= 26742 5056
refl 26717
law 26804
subst 26803 25 42 6015 26805
subst 26769 26770 26746 26802 26806
refl 26718
law 26808
subst 26768 26717 26746 26807 26809
subst 26745 26747 26741 26767 26810
subst 26744 26718 26741 26811 26809
+ 12102 142
+ 26813 3856
+ 1956 547
+ 26815 26748
= 26816 1
+ 26815 1
= 26818 26763
* 17 1768
+ 26820 5
+ 26821 1
+ 26820 8
= 26822 26823
all 26824
spec 23 12102 3158
spec 26825 142 26826
spec 26819 3856 26827
subst 26817 26753 26741 26761 26828
+ 26813 26570
+ 26815 5301
= 26831 26818
refl 26830
law 26833
subst 26832 26570 3856 26781 26834
= 26738 26785
= 5055 1
+ 142 12102
spec 3898 12102 3899
= 5055 3896
refl 5002
law 26841
subst 26840 3753 12102 26787 26842
subst 26837 26838 26813 26839 26843
refl 26737
law 26845
subst 26836 5002 26813 26844 26846
subst 26739 26830 26814 26835 26847
subst 26739 26814 26741 26829 26848
subst 26739 26741 26718 26812 26849
= 26735 26785
refl 26733
law 26852
subst 26851 5619 5002 3158 26853
subst 26736 26737 26718 26850 26854
+ 3856 547
+ 1803 26856
= 1 26735
+ 1803 547
+ 26859 3856
* 17 1735
+ 26861 827
+ 26862 26748
= 26863 1
+ 547 3856
+ 1803 26865
+ 827 26748
+ 26861 26867
+ 26861 1
= 26868 26869
spec 16614 3856 16615
refl 26866
law 26872
subst 26870 26865 26856 26871 26873
+ 26862 1
+ 26861 6238
= 26875 26876
+ 12441 5
+ 26878 1
+ 12441 8
= 26879 26880
all 26881
spec 23 1803 3158
spec 26882 547 26883
spec 26877 3856 26884
subst 26864 26866 26857 26874 26885
+ 26859 26570
+ 26862 5301
= 26888 26875
refl 26887
law 26890
subst 26889 26570 3856 26781 26891
= 26734 1
+ 547 1803
spec 16614 1803 16615
= 26734 6238
spec 26779 5 26780
refl 5619
law 26898
subst 26896 3751 1803 26897 26899
subst 26893 26894 26859 26895 26900
subst 26851 5619 26859 26901 26853
subst 26736 26887 26860 26892 26902
subst 26736 26860 26857 26886 26903
subst 26858 26733 26857 26904 26853
+ 26856 1803
+ 26748 827
+ 26907 26861
= 26908 1
+ 3856 26859
+ 26748 26869
+ 26748 1
+ 26861 26912
= 26911 26913
* 142 1768
+ 26915 8
+ 26915 1
+ 5 26917
= 26916 26918
all 26919
spec 34 3856 3158
spec 26920 1803 26921
spec 26914 547 26922
+ 3856 26894
+ 827 26861
+ 26748 26925
= 26926 26912
refl 26924
law 26928
subst 26927 26894 26859 26895 26929
+ 26907 1
+ 26748 6238
= 26931 26932
+ 26915 5
+ 26934 1
= 26935 26916
all 26936
spec 23 3856 3158
spec 26937 547 26938
spec 26933 1803 26939
subst 26909 26924 26910 26930 26940
subst 26909 26910 26857 26923 26941
+ 26856 3751
+ 26907 26725
= 26944 26931
refl 26943
law 26946
subst 26945 3751 1803 26897 26947
+ 1 26725
= 26731 26949
= 26730 1
= 26730 6238
refl 26728
law 26953
subst 26952 26570 3856 26781 26954
subst 26951 26865 26856 26871 26955
refl 26729
law 26957
subst 26950 26728 26856 26956 26958
subst 26732 26943 26906 26948 26959
subst 26732 26906 26857 26942 26960
subst 26732 26857 26733 26905 26961
subst 26732 26733 26718 26855 26962
= 26726 26949
refl 26722
law 26965
subst 26964 4014 26728 3158 26966
subst 26727 26729 26718 26963 26967
+ 3907 827
+ 1803 26969
= 1 26726
+ 26969 1803
* 142 1735
+ 26973 1590
+ 26974 26861
= 26975 1
+ 1803 827
+ 3907 26977
+ 26973 26869
+ 26973 1
+ 26861 26980
= 26979 26981
* 547 1768
+ 26983 8
+ 26983 1
+ 5 26985
= 26984 26986
all 26987
spec 34 3907 3158
spec 26988 1803 26989
spec 26982 827 26990
+ 827 1803
+ 3907 26992
+ 1590 26861
+ 26973 26994
= 26995 26980
+ 1 1590
= 9139 26997
spec 15 827 3158
spec 26998 1803 26999
refl 26993
law 27001
subst 26996 26992 26977 27000 27002
+ 26974 1
+ 26973 9139
= 27004 27005
+ 26983 5
+ 27007 1
= 27008 26984
all 27009
spec 23 3907 3158
spec 27010 827 27011
spec 27006 1803 27012
subst 26976 26993 26978 27003 27013
subst 26976 26978 26970 26991 27014
+ 26969 3751
+ 26974 26725
= 27017 27004
refl 27016
law 27019
subst 27018 3751 1803 26897 27020
= 26724 1
+ 827 3907
spec 26998 3907 26999
= 26724 9139
spec 26779 127 26780
refl 4014
law 27027
subst 27025 4013 3907 27026 27028
subst 27022 27023 26969 27024 27029
subst 26964 4014 26969 27030 26966
subst 26727 27016 26972 27021 27031
subst 26727 26972 26970 27015 27032
subst 26971 26722 26970 27033 26966
+ 1803 3907
+ 827 27035
+ 26861 26973
+ 1590 27037
= 27038 1
+ 1803 27023
+ 1590 26973
+ 26861 27041
= 27042 26869
refl 27040
law 27044
subst 27043 27023 26969 27024 27045
+ 1590 26869
+ 26861 9139
= 27047 27048
+ 1735 8
+ 5 9154
= 27050 27051
all 27052
spec 34 827 3158
spec 27053 1803 27054
spec 27049 3907 27055
subst 27039 27040 26970 27046 27056
= 26709 9139
= 26708 1
* 1590 2827
* 1735 2780
= 27061 1
+ 3751 4013
+ 26725 26723
= 27064 1
+ 1803 4013
+ 26861 26723
= 27067 26869
refl 27066
law 27069
subst 27068 4013 3907 27026 27070
+ 1 26723
= 27064 27072
refl 27063
law 27074
subst 27073 3751 1803 26897 27075
subst 27065 27066 27035 27071 27076
* 1735 25
+ 26725 5056
= 27078 27079
spec 26798 5 26799
spec 27080 127 27081
subst 27062 27063 27035 27077 27082
= 26708 5056
spec 3807 5 3808
refl 26715
law 27086
subst 27084 150 2827 27085 27087
subst 27059 27060 27035 27083 27088
refl 26716
law 27090
subst 27058 26715 27035 27089 27091
subst 26721 27036 26970 27057 27092
subst 26721 26970 26722 27034 27093
subst 26721 26722 26718 26968 27094
mp 26719 26720 27095
intro 27096
mp 26713 26714 27097
intro 27098
mp 26707 3158 27099
intro 27100
gen 27101
mp 26394 3158 27102
intro 27103
dne 27104
mp 26698 3158 27105
intro 27106
gen 27107
mp 26397 3158 27108
intro 27109
dne 27110
mp 5848 3158 27111
intro 27112
gen 27113
mp 554 3158 27114
intro 27115
dne 27116
mp 5841 3158 27117
intro 27118
gen 27119
mp 557 3158 27120
intro 27121
dne 27122
intro 27123
intro 27124
gen 27125
gen 27126
gen 27127
gen 27128
mp 580 26691 27129
intro 27130
+ 127 161
= 583 27132
imp 27133 89
all 27134
imp 27135 89
= 583 161
imp 27137 89
all 27138
imp 27139 89
= 550 3816
imp 27141 89
all 27142
imp 27143 89
= 550 142
imp 27145 89
all 27146
imp 27147 89
imp 27144 27148
imp 6262 27149
= 2904 18
imp 27151 89
all 27152
imp 27153 89
imp 27154 7227
imp 6303 27155
all 27156
spec 533 127 3158
spec 27157 17 27158
spec 27150 163 27159
= 163 163
spec 27138 5 3158
mp 27161 27162 21721
intro 27163
mp 27140 27160 27164
= 272 535
spec 27134 1 3158
= 1 27132
refl 535
law 27169
subst 27168 535 536 3158 27170
+ 0 581
= 1 27172
= 27172 1
+ 0 2002
spec 3 2002 3158
= 27172 2
refl 536
law 27178
subst 27177 272 2002 12213 27179
subst 27174 27175 2002 27176 27180
subst 27173 536 2002 27181 27179
subst 11379 2002 536 27182 12213
subst 11379 536 535 27171 27183
mp 27166 27167 27184
intro 27185
mp 27136 27165 27186
mp 608 3158 27187
intro 27188
gen 27189
mp 539 3158 27190
intro 27191
dne 27192
mp 276 3158 27193
intro 27194
gen 27195
mp 542 3158 27196
intro 27197
dne 27198
intro 27199
gen 27200
gen 27201
mp 546 27131 27202
intro 27203
= 272 6062
imp 27205 89
all 27206
imp 27207 89
= 583 18
imp 27209 89
all 27210
imp 27211 89
imp 27212 5091
imp 7947 27213
= 550 18
imp 27215 89
all 27216
imp 27217 89
imp 27218 6262
imp 7956 27219
all 27220
spec 528 17 3158
spec 27221 1 27222
spec 27214 5 27223
mp 280 27224 3158
subst 5091 8 13 3232 3158
mp 27208 27225 27226
intro 27227
intro 27228
gen 27229
gen 27230
gen 27231
mp 534 27204 27232
intro 27233
= 583 2739
imp 27235 89
all 27236
= 550 127
imp 27238 89
all 27239
imp 27240 89
+ 3539 1
= 27242 142
imp 27243 89
all 27244
imp 27245 89
spec 102 142 3158
subst 6303 0 17 6759 27247
intro 27248
= 128 0
imp 27250 89
all 27251
imp 27252 89
spec 391 17 3158
+ 0 142
= 3813 27255
imp 27256 89
all 27257
imp 27258 89
+ 0 5
= 3817 27260
imp 27261 89
all 27262
imp 27263 89
= 143 0
imp 27265 89
all 27266
imp 27267 89
imp 27264 27268
+ 1555 1
= 27270 18
imp 27271 89
all 27272
imp 27273 89
imp 27274 14875
all 27275
spec 181 17 3158
spec 27276 0 27277
spec 27269 127 27278
= 27242 27255
imp 27280 89
all 27281
imp 27282 89
= 3813 3539
imp 27284 89
all 27285
imp 27286 89
= 6177 3564
imp 27288 89
all 27289
imp 27290 89
+ 3564 1
= 27292 5
imp 27293 89
all 27294
imp 27295 89
imp 27296 6189
imp 27291 27297
+ 0 127
spec 6204 2739 6205
spec 27298 27299 27300
= 2782 2739
= 3785 1
imp 27303 6189
spec 125 2782 3158
spec 27304 2739 27305
= 1 3539
subst 27307 2739 2782 3836 6708
mp 27302 27306 27308
mp 27287 27301 27309
= 143 27255
imp 27311 89
all 27312
imp 27313 89
= 27292 547
imp 27315 89
all 27316
imp 27317 89
imp 6219 27296
imp 27318 27319
+ 827 547
+ 27321 1
= 27322 17
imp 27323 89
all 27324
imp 27325 89
= 27322 5
imp 27327 89
all 27328
imp 27329 89
imp 123 27330
imp 27326 27331
all 27332
spec 140 2739 3158
spec 27333 127 27334
spec 27320 27299 27335
mp 27246 27336 3158
= 127 27299
spec 16058 27299 16059
= 1 27255
spec 3 127 3158
refl 27299
law 27342
subst 27340 27299 127 27341 27343
mp 27338 27339 27344
mp 27314 27337 27345
mp 27283 27310 27346
mp 27259 27279 27347
mp 27253 27254 27348
mp 447 27249 27349
intro 27350
all 21598
imp 27352 89
= 27242 548
imp 27354 89
all 27355
imp 27356 89
= 27292 3762
imp 27358 89
all 27359
imp 27360 89
= 21611 5
imp 27362 89
all 27363
imp 27364 89
imp 27365 27296
imp 27361 27366
spec 27333 583 27334
spec 27367 127 27368
= 2739 583
imp 6701 27296
spec 125 2739 3158
spec 27371 583 27372
= 1 548
refl 583
law 27375
subst 27374 583 2739 3158 27376
mp 27370 27373 27377
mp 27357 27369 27378
all 21677
imp 27380 89
= 5238 5232
imp 27382 89
all 27383
imp 27384 89
= 21611 5254
imp 27386 89
all 27387
imp 27388 89
+ 5254 1
= 27390 5
imp 27391 89
all 27392
imp 27393 89
imp 27394 27365
imp 27389 27395
+ 4013 1
= 27397 17
imp 27398 89
all 27399
imp 27400 89
= 27397 5
imp 27402 89
all 27403
imp 27404 89
imp 123 27405
imp 27401 27406
all 27407
spec 140 583 3158
spec 27408 581 27409
spec 27396 127 27410
= 6238 827
imp 27412 89
all 27413
imp 27414 89
= 21611 2902
imp 27416 89
all 27417
imp 27418 89
imp 123 27419
imp 27415 27420
= 9139 1590
imp 27422 89
all 27423
imp 27424 89
+ 26570 1
= 27426 3751
imp 27427 89
all 27428
imp 27429 89
imp 123 27430
imp 27425 27431
all 27432
= 9154 127
imp 27434 89
all 27435
imp 27436 89
+ 26725 1
= 27438 163
imp 27439 89
all 27440
imp 27441 89
imp 123 27442
imp 27437 27443
all 27444
all 27445
spec 172 142 3158
spec 27446 142 27447
spec 27433 1 27448
spec 27421 5 27449
spec 107 142 3158
mp 6229 27450 27451
imp 1415 1411
spec 221 5 3158
spec 27453 1 27454
mp 215 27455 3158
mp 219 27452 27456
mp 27385 27411 27457
= 5232 1
imp 27459 27394
spec 125 581 3158
spec 27460 127 27461
mp 23882 27462 3158
mp 27381 27458 27463
mp 27353 27379 27464
mp 27246 27351 27465
mp 27241 3158 27466
intro 27467
= 2904 142
imp 27469 89
all 27470
imp 27471 89
spec 27470 1 3158
= 6033 3539
= 3834 3806
= 2902 142
imp 27475 27476
+ 1 26570
= 27478 13
= 26570 5
imp 27479 27480
all 27481
spec 46 550 3158
spec 27482 127 27483
spec 27477 142 27484
= 2903 1
+ 5232 550
+ 5254 2902
= 27488 1
* 547 25
* 827 150
= 27491 1
= 27491 2904
refl 27490
law 27494
subst 27493 25 5 3158 27495
subst 27492 548 3539 3158 27496
= 1 27491
* 827 128
+ 5254 2904
= 27499 27500
* 1590 8
+ 3751 3753
= 27502 27503
all 27504
spec 74 547 3158
spec 27505 17 27506
spec 27501 1 27507
subst 27498 27490 27487 27508 27495
subst 27489 27490 3539 27497 27509
= 2903 3834
= 1 5254
refl 5232
law 27513
subst 27512 5232 142 3158 27514
refl 6033
law 27516
subst 27511 142 5232 27515 27517
subst 27486 27487 3539 27510 27518
mp 27474 27485 27519
mp 27238 27473 27520
intro 27521
mp 27472 3158 27522
intro 27523
gen 27524
mp 122 3158 27525
intro 27526
dne 27527
mp 27241 3158 27528
intro 27529
mp 215 27468 27530
intro 27531
dne 27532
mp 27241 3158 27533
intro 27534
gen 27535
mp 27237 3158 27536
intro 27537
dne 27538
mp 7947 3158 27539
intro 27540
gen 27541
mp 275 3158 27542
intro 27543
dne 27544
intro 27545
intro 27546
gen 27547
gen 27548
gen 27549
mp 529 27234 27550
intro 27551
mp 504 3158 3158
intro 27553
intro 27554
mp 506 3158 27555
intro 27556
dne 27557
mp 503 27558 8033
intro 27559
dne 27560
mp 295 3158 27561
mp 506 3158 26204
intro 27563
dne 27564
mp 303 3158 27565
imp 498 303
imp 621 27567
all 27568
imp 27569 89
imp 2961 27570
imp 27571 89
imp 27572 89
imp 4496 27573
mp 27572 3158 3158
intro 27575
intro 27576
mp 27574 3158 27577
intro 27578
dne 27579
mp 27569 3158 3158
intro 27581
intro 27582
mp 27571 27580 27583
intro 27584
dne 27585
spec 27568 1 27586
mp 498 27587 3158
mp 303 27588 3158
intro 27589
intro 27590
gen 27591
mp 510 27566 27592
intro 27593
mp 513 27562 27594
intro 27595
intro 27596
gen 27597
gen 27598
gen 27599
mp 520 27552 27600
intro 27601
imp 465 89
all 27603
imp 27604 89
imp 25239 89
all 27606
imp 27607 89
spec 27606 1 3158
imp 651 25239
imp 715 25264
all 27611
imp 25356 25290
all 27613
all 27614
spec 469 127 3158
spec 27615 17 27616
spec 27612 5 27617
spec 27610 1 27618
mp 437 27619 3158
mp 465 27609 27620
intro 27621
mp 27608 3158 27622
intro 27623
gen 27624
mp 439 3158 27625
intro 27626
dne 27627
mp 27605 3158 27628
intro 27629
gen 27630
mp 442 26009 27631
intro 27632
dne 27633
mp 492 3158 27634
intro 27635
= 5 5
imp 206 27637
+ 59 17
= 27639 17
imp 27640 89
all 27641
imp 27642 89
imp 27643 89
imp 201 27644
imp 27645 89
imp 256 27646
imp 27647 89
imp 27638 27648
imp 27649 89
spec 490 5 3158
intro 5866
mp 27638 3158 27652
mp 27647 27653 26069
intro 27654
mp 27650 27651 27655
intro 27656
mp 492 3158 27657
intro 27658
mp 207 27636 27659
intro 27660
dne 27661
gen 27662
gen 27663
mp 494 27602 27664
intro 27665
mp 449 3158 26098
mp 432 3158 26092
spec 456 5 3158
mp 436 3158 25371
intro 27670
dne 27671
mp 434 27669 27672
intro 27673
mp 458 27668 27674
intro 27675
intro 27676
mp 462 27667 27677
intro 27678
intro 27679
gen 27680
gen 27681
gen 27682
gen 27683
mp 470 27666 27684
intro 27685
imp 1262 89
all 27687
imp 27688 89
imp 25191 89
all 27690
imp 27691 89
+ 19676 5
= 27693 142
imp 27694 89
all 27695
imp 27696 89
imp 27697 89
imp 22067 27698
imp 27699 89
imp 27700 89
all 27701
spec 427 1 3158
spec 426 17 27703
+ 10767 1
= 27705 547
imp 27706 89
imp 7121 27707
imp 27708 89
imp 27709 89
all 27710
imp 27711 89
imp 27712 89
all 27713
imp 27714 89
+ 681 1
= 27716 827
imp 27717 89
imp 7195 27718
imp 27719 89
imp 27720 89
all 27721
imp 27722 89
imp 27723 89
all 27724
imp 27725 89
spec 27724 1 3158
imp 1632 27695
imp 27728 89
spec 27710 5 3158
mp 27694 15883 3158
intro 27731
mp 27729 27730 27732
intro 27733
mp 27712 27727 27734
intro 27735
mp 27726 3158 27736
intro 27737
gen 27738
mp 27696 3158 27739
intro 27740
dne 27741
intro 27742
mp 27697 3158 3158
intro 27744
intro 27745
mp 27699 3158 27746
intro 27747
dne 27748
mp 27697 27743 27749
intro 27750
mp 22067 3158 3158
intro 27752
intro 27753
mp 27699 3158 27754
intro 27755
dne 27756
mp 22067 27751 27757
intro 27758
mp 27700 27759 3158
mp 27715 3158 27760
intro 27761
gen 27762
mp 27702 27704 27763
intro 27764
dne 27765
subst 27692 208 5 19692 27766
mp 27689 3158 27767
intro 27768
gen 27769
mp 211 19675 27770
intro 27771
dne 27772
intro 27773
gen 27774
gen 27775
mp 446 27686 27776
intro 27777
= 416 183
imp 27779 89
all 27780
imp 27781 89
imp 27782 89
imp 414 27783
imp 27784 89
imp 27785 89
all 27786
imp 27787 89
imp 426 27788
all 27789
= 27693 0
imp 27791 89
all 27792
imp 27793 89
imp 27794 89
imp 22067 27795
imp 27796 89
imp 27797 89
all 27798
imp 27799 89
ind 426
+ 58 0
= 27802 0
imp 27803 89
all 27804
imp 27805 89
imp 27806 89
imp 408 27807
imp 27808 89
spec 27798 0 3158
* 208 0
+ 27811 0
= 27812 0
spec 27804 0 3158
* 6 0
+ 27815 0
= 27816 1
mul0 208
law 27818
add0 27811
law 27820
subst 27817 27811 0 27819 27821
mp 27813 27814 27822
intro 27823
mp 27806 20586 27824
intro 27825
mp 27809 27810 27826
intro 27827
mp 27800 27801 27828
+ 684 5
= 27830 410
imp 27831 89
all 27832
imp 27833 89
imp 27834 89
imp 7121 27835
imp 27836 89
imp 27837 89
all 27838
imp 27839 89
mp 420 3158 3158
intro 27841
intro 27842
mp 422 3158 27843
intro 27844
dne 27845
+ 15717 5
= 27847 674
imp 27848 89
all 27849
imp 27850 89
imp 27851 89
imp 7195 27852
imp 27853 89
imp 27854 89
all 27855
imp 27856 89
= 6 410
imp 27858 89
= 13876 674
imp 27860 89
all 27861
imp 27862 89
+ 684 183
= 27864 410
imp 27865 89
all 27866
imp 27867 89
imp 27868 89
imp 27863 27869
imp 27870 89
spec 27855 6 3158
imp 8488 89
imp 27873 23520
imp 5998 27874
spec 225 6 3158
spec 27875 410 27876
mp 8639 27877 3158
mp 27859 27878 3158
mp 27863 3158 27879
+ 415 6
= 27881 183
spec 27866 1 3158
+ 681 183
= 27884 1
s 416
s 15704
= 27887 208
refl 27886
law 27889
subst 27888 416 17 3158 27890
addS 415 5
law 27892
subst 27885 27886 183 27891 27893
mp 27882 27883 27894
intro 27895
mp 27868 27880 27896
intro 27897
mp 27871 27872 27898
intro 27899
mp 27857 3158 27900
intro 27901
+ 684 0
= 27903 410
imp 27904 89
all 27905
imp 27906 89
imp 27907 89
imp 4744 27908
imp 27909 89
spec 27855 0 3158
spec 408 127 3158
mp 4744 3158 27912
* 410 208
+ 27914 0
= 27915 183
spec 27905 208 3158
+ 25903 0
= 27918 1
+ 415 410
= 25750 1
+ 64 1
+ 64 183
= 27922 27923
= 1 674
refl 6
law 27926
subst 20660 6 410 3158 27927
refl 410
law 27929
subst 27925 410 6 27928 27930
+ 58 6
refl 27932
law 27933
subst 27924 6 410 27931 27934
subst 27921 27881 183 27894 27935
mulS 410 1
law 27937
add0 27914
law 27939
subst 27919 27914 27920 27938 27940
subst 27919 27920 183 27936 27941
mp 27916 27917 27942
intro 27943
mp 27907 27913 27944
intro 27945
mp 27910 27911 27946
intro 27947
mp 27857 3158 27948
intro 27949
mp 27859 27902 27950
intro 27951
dne 27952
mp 27857 3158 27953
intro 27954
gen 27955
mp 419 27846 27956
intro 27957
dne 27958
intro 27959
mp 422 3158 15867
intro 27961
dne 27962
mp 414 27960 27963
mp 27840 3158 27964
intro 27965
gen 27966
mp 425 3158 27967
intro 27968
dne 27969
intro 27970
gen 27971
mp 27790 27829 27972
gen 27973
mp 428 27778 27974
intro 27975
gen 26088
mp 409 27976 27977
intro 27978
spec 213 1 3158
mp 207 27980 26067
intro 27981
gen 27982
mp 404 27979 27983
intro 27984
mp 102 3158 24625
mp 92 3158 22145
intro 3158
intro 27988
gen 27989
mp 395 27987 27990
intro 27991
mp 398 27986 27992
intro 27993
gen 27994
mp 402 27985 27995
intro 27996
spec 228 0 6667
mp 390 27998 3158
mp 112 27999 6688
intro 28000
gen 28001
mp 392 27997 28002
intro 28003
= 364 17
imp 28005 89
all 28006
imp 28007 89
spec 8003 286 3158
mp 1213 28009 8556
mp 28008 28010 3158
= 17 369
imp 28012 89
all 28013
* 286 208
= 28015 5
spec 2570 208 3158
spec 5969 183 5970
= 184 1106
imp 28019 89
all 28020
imp 28021 89
spec 14088 183 14089
+ 127 286
= 28024 1
+ 51 8420
= 1 1106
= 1106 1
+ 8420 51
+ 12274 51
= 28030 1
+ 51 3104
+ 51 3107
= 28033 252
refl 28032
law 28035
subst 28034 3104 8420 12296 28036
+ 12274 1
= 28038 12321
spec 8360 17 8361
spec 28039 51 28040
subst 28031 28032 28026 28037 28041
s 8420
= 1 28030
+ 8420 0
s 28045
+ 12274 0
s 28047
= 28048 208
add0 8420
law 28050
refl 28046
law 28052
subst 28049 28045 8420 28051 28053
addS 8420 0
law 28055
subst 28031 28046 28043 28054 28056
refl 28029
law 28058
subst 28044 28029 28043 28057 28059
= 1106 208
refl 1367
law 28062
subst 28061 183 8420 12309 28063
subst 28028 28043 28029 28060 28064
subst 28028 28029 28026 28042 28065
subst 28027 1367 28026 28066 28063
+ 17 4442
+ 127 4442
= 28069 1
spec 12322 51 12323
subst 28070 28032 28026 28037 28071
= 28024 128
refl 374
law 28074
subst 28073 286 4442 4455 28075
subst 28025 28068 28026 28072 28076
subst 28025 28026 1367 28067 28077
subst 5998 374 1367 28078 3158
mp 28022 28023 28079
mp 24834 28018 28080
imp 37 89
imp 6337 4748
imp 1681 28083
spec 225 17 3158
spec 28084 5 28085
imp 1785 89
spec 22375 17 22376
mp 28087 28088 3158
mp 132 28086 28089
subst 448 17 5 3158 6758
mp 755 3158 28091
intro 28092
mp 28082 28090 28093
mp 4615 28081 28094
subst 472 5 183 28095 5866
= 1 410
refl 183
law 28098
subst 28097 183 8420 12309 28099
subst 12297 8420 183 28100 12296
subst 12297 183 5 28096 28101
= 8251 8384
subst 448 17 369 3158 6758
+ 51 2769
+ 51 28105
+ 369 51
+ 2562 51
= 1 28108
= 28108 1
+ 28105 51
= 8313 1
+ 2769 51
+ 51 28113
= 8318 252
= 8317 1
+ 1 252
spec 17902 1 17904
+ 1 8384
= 8334 8
refl 28119
law 28121
subst 28120 8384 252 18948 28122
+ 3658 1
+ 5 8
= 28124 28125
spec 22 1 16455
spec 28126 51 28127
subst 28116 28119 28117 28123 28128
subst 28116 28117 28105 28118 28129
refl 28114
law 28131
subst 28115 28113 28105 28130 28132
+ 8309 1
+ 51 28124
= 28134 28135
spec 8360 2769 8361
spec 28136 51 28137
subst 28112 28114 28106 28133 28138
= 28108 8384
= 2562 8384
refl 369
law 28142
subst 28141 325 2769 6634 28143
subst 8270 28113 28105 28130 28144
refl 28107
law 28146
subst 28140 369 28105 28145 28147
subst 28110 28111 28106 28139 28148
subst 28109 28107 28106 28149 28147
* 4442 252
= 8419 1
+ 252 252
= 8423 1
+ 51 28117
= 8426 252
refl 28155
law 28157
subst 28156 28117 28105 28118 28158
spec 8359 252 18943
subst 28154 28155 28106 28159 28160
+ 8462 8462
= 8439 1
+ 252 8462
= 8443 8357
refl 28164
law 28166
subst 28165 8462 252 20117 28167
+ 1 8438
= 8439 28169
refl 28162
law 28171
subst 28170 8462 252 20117 28172
subst 28163 28164 28153 28168 28173
spec 6620 252 6627
subst 28152 28162 28153 28174 28175
subst 28152 28153 28106 28161 28176
* 4442 208
= 8485 6601
refl 28178
law 28180
subst 28179 208 252 18964 28181
= 8251 20131
refl 28015
law 28184
subst 28183 286 4442 4455 28185
subst 8252 28178 28151 28182 28186
subst 8252 28151 28106 28177 28187
subst 8252 28106 28107 28150 28188
subst 28103 369 17 28104 28189
subst 8252 3104 5 28102 28190
mp 28016 28017 28191
intro 28192
mp 2572 3158 28193
intro 28194
gen 28195
mp 28014 3158 28196
intro 28197
dne 28198
mp 329 8250 28199
mp 303 28200 3158
mp 4486 28011 28201
mp 89 3158 28202
intro 28203
subst 498 1 5 3158 3158
mp 2961 3158 28205
mp 89 3158 28206
intro 28207
mp 1031 28204 28208
intro 28209
dne 28210
mp 89 3158 28211
intro 28212
mp 303 8006 3158
mp 89 3158 28214
intro 28215
mp 1048 28213 28216
intro 28217
dne 28218
intro 28219
intro 28220
intro 28221
gen 28222
intro 28223
intro 28224
intro 28225
intro 28226
gen 28227
gen 28228
mp 387 28004 28229
intro 28230
mp 201 3158 25981
intro 28232
dne 28233
intro 28234
gen 28235
gen 28236
mp 363 28231 28237
intro 28238
mp 219 23693 27456
imp 717 136
spec 125 5 3158
spec 28241 1 28242
subst 310 1 5 3158 4554
mp 119 28243 28244
mp 123 3158 28245
intro 28246
mp 1031 28240 28247
intro 28248
gen 28249
gen 28250
mp 359 28239 28251
intro 28252
imp 710 8001
imp 291 28254
spec 28255 1 3158
mp 291 28256 3158
mp 345 28257 3158
mp 303 28258 8013
intro 28259
intro 28260
intro 28261
gen 28262
intro 28263
intro 28264
gen 28265
gen 28266
gen 28267
mp 356 28253 28268
intro 28269
subst 303 1 286 8588 3158
mp 2572 3158 28271
intro 28272
intro 28273
intro 28274
gen 28275
intro 28276
gen 28277
mp 341 28270 28278
intro 28279
+ 3104 1
= 28281 3076
imp 28282 89
all 28283
imp 28284 89
= 3817 18
imp 28286 89
all 28287
imp 28288 89
imp 28289 6154
all 28290
spec 181 5 3158
spec 28291 1 28292
spec 179 51 28293
= 184 3076
imp 28295 89
all 28296
imp 28297 89
= 28281 183
imp 28299 89
all 28300
imp 28301 89
+ 3107 1
= 28303 410
imp 28304 89
all 28305
imp 28306 89
= 28303 5
imp 28308 89
all 28309
imp 28310 89
imp 5998 28311
imp 28307 28312
+ 3181 1
= 28314 17
imp 28315 89
all 28316
imp 28317 89
= 28314 5
imp 28319 89
all 28320
imp 28321 89
imp 123 28322
imp 28318 28323
all 28324
spec 140 3076 3158
spec 28325 6 28326
spec 28313 8384 28327
= 3076 6
imp 8489 28311
spec 125 3076 3158
spec 28330 6 28331
subst 20660 6 6621 8502 27927
subst 8489 6621 6 28333 8337
mp 28329 28332 28334
mp 28302 28328 28335
= 7 3076
imp 28337 89
all 28338
imp 28339 89
spec 22569 8384 22570
mp 188 28341 3158
= 208 8384
spec 23061 8384 23062
subst 18949 8384 252 18948 18962
subst 18946 252 8384 28345 18964
mp 28343 28344 28346
mp 28340 28342 28347
mp 28298 28336 28348
mp 28285 28294 28349
intro 28350
gen 28351
gen 28352
mp 324 28280 28353
intro 28354
mp 471 10575 22030
intro 28356
mp 206 28357 6690
intro 28358
mp 4529 6689 28359
mp 256 22085 28360
mp 10370 28361 22089
mp 291 8004 28362
mp 299 28363 23695
mp 303 28364 8013
intro 28365
dne 28366
intro 28367
intro 28368
gen 28369
mp 313 8000 28370
intro 28371
intro 28372
intro 28373
intro 28374
gen 28375
gen 28376
mp 321 28355 28377
intro 28378
= 12219 17
spec 27239 59 3158
* 547 69
= 28382 1
* 5232 5
= 28384 1
= 28384 64
refl 12218
law 28387
subst 28386 581 127 3158 28388
subst 28385 272 17 3158 28389
= 1 28384
spec 23929 1 23930
subst 28391 12218 12219 28392 28388
subst 28383 12218 17 28390 28393
mp 28380 28381 28394
intro 28395
mp 27241 3158 28396
intro 28397
gen 28398
mp 275 3158 28399
intro 28400
dne 28401
mp 7947 3158 28402
intro 28403
gen 28404
mp 275 3158 28405
intro 28406
dne 28407
intro 28408
intro 28409
gen 28410
gen 28411
gen 28412
mp 285 28379 28413
intro 28414
all 1274
imp 28416 89
= 128 163
imp 28418 89
all 28419
imp 28420 89
= 143 161
imp 28422 89
all 28423
imp 28424 89
= 162 5
imp 28426 89
all 28427
imp 28428 89
imp 28429 1681
imp 28425 28430
spec 14878 70 14879
spec 28431 5 28432
= 143 581
imp 28434 89
all 28435
imp 28436 89
imp 256 28437
spec 262 17 3158
spec 28438 1 28439
mp 256 28440 6693
mp 28421 28433 28441
imp 26356 28429
spec 125 70 3158
spec 28443 5 28444
mp 264 28445 3158
mp 28417 28442 28446
intro 28447
= 163 272
subst 28449 1 0 3158 21008
subst 26356 5178 0 25221 28450
subst 717 70 0 28451 26369
mp 471 3158 28452
intro 28453
mp 207 28448 28454
mp 132 3158 28455
intro 28456
gen 28457
mp 266 3158 28458
intro 28459
dne 28460
intro 28461
intro 28462
gen 28463
gen 28464
mp 271 28415 28465
intro 28466
+ 16508 1
= 28468 69
imp 28469 89
all 28470
imp 28471 89
= 25 16508
imp 28473 89
all 28474
imp 28475 89
= 128 17288
imp 28477 89
all 28478
imp 28479 89
+ 17288 1
= 28481 5
imp 28482 89
all 28483
imp 28484 89
imp 28485 136
imp 28480 28486
spec 6157 16505 6158
spec 28487 59 28488
= 5 16505
spec 28241 16505 28242
= 1 16508
refl 16505
law 28493
subst 28492 16505 5 11994 28494
mp 28490 28491 28495
mp 28476 28489 28496
= 28481 163
imp 28498 89
all 28499
imp 28500 89
imp 256 28501
imp 6211 28502
= 162 581
imp 28504 89
all 28505
imp 28506 89
imp 123 28507
imp 6215 28508
all 28509
spec 22733 5 22734
spec 28510 51 28511
spec 28503 1 28512
mp 8614 28513 8616
mp 256 28514 3158
mp 28472 28497 28515
intro 28516
gen 28517
gen 28518
mp 263 28467 28519
intro 28520
subst 21734 48 5 3158 21731
subst 717 48 0 5890 28522
mp 471 3158 28523
intro 28524
gen 28525
mp 248 3158 28526
intro 28527
dne 28528
intro 28529
gen 28530
mp 251 28521 28531
intro 28532
= 236 235
= 235 6763
imp 28535 24937
imp 18916 28536
= 6763 236
imp 28538 716
imp 6154 28539
all 28540
spec 241 5 3158
spec 28541 17 28542
spec 28537 1 28543
mp 794 28544 22742
* 127 6
= 1 28546
refl 235
law 28548
subst 28547 235 236 3158 28549
mp 28534 28545 28550
subst 472 5 17 28551 5866
mp 37 3158 28552
intro 28553
imp 147 6765
imp 14875 6768
all 28556
spec 241 17 3158
spec 28557 5 28558
spec 28555 1 28559
mp 132 28560 3158
mp 237 28561 3158
mp 37 3158 28562
intro 28563
mp 22738 28554 28564
intro 28565
dne 28566
intro 28567
gen 28568
gen 28569
gen 28570
mp 245 28533 28571
intro 28572
= 20131 0
= 142 143
= 1 6474
refl 5897
law 28577
subst 28576 5897 127 5899 28578
subst 28575 0 1 6344 28579
subst 5243 128 17 3158 28580
intro 28581
= 27922 0
= 17126 0
imp 28584 206
spec 233 64 3158
spec 28585 1 28586
+ 2501 5
= 28588 1
= 1 20626
mulS 1 5
law 28591
refl 20131
law 28593
subst 28590 20131 27922 28592 28594
subst 28589 20131 0 3158 28595
mp 28583 28587 28596
mp 206 28582 28597
intro 28598
+ 28546 20131
+ 28546 0
= 28600 28601
+ 1 20626
= 28603 4462
= 20626 0
imp 28604 28605
+ 1 20631
= 28607 13
= 20631 5
imp 28608 28609
all 28610
spec 46 20131 3158
spec 28611 0 28612
spec 28606 28546 28613
* 142 183
+ 28615 20626
= 28616 1
* 128 6
* 3816 183
= 28619 1
* 17 6
* 127 183
= 28622 1
+ 28615 0
= 1 28624
add0 28546
law 28626
refl 28601
law 28628
subst 28625 28601 28546 28627 28629
= 1 28615
refl 28546
law 28632
subst 28631 28546 28621 3158 28633
subst 28623 28546 28601 28630 28634
= 28619 8506
refl 28618
law 28637
subst 28636 128 17 3158 28638
subst 28620 28621 28601 28635 28639
+ 6776 127
+ 64 28641
+ 1 28642
= 1 28619
* 3866 6621
* 5972 8420
= 28646 1
+ 1 64
+ 28648 28641
+ 19184 1
+ 5 17126
= 28650 28651
spec 22 64 16455
spec 28652 28641 28653
* 1 6621
* 127 6621
+ 28655 28656
* 5 8420
* 142 8420
+ 28658 28659
= 28660 1
+ 28648 28656
+ 19184 28659
= 28663 28650
= 28659 1
+ 127 6776
spec 3807 6776 3808
+ 17288 163
+ 24241 161
= 28669 1
+ 127 163
+ 142 161
= 28672 143
refl 28671
law 28674
subst 28673 163 6776 6781 28675
= 28669 19477
spec 53 127 3158
refl 28668
law 28679
subst 28677 17288 127 28678 28680
subst 28670 28671 28666 28676 28681
* 142 252
+ 24241 583
= 28683 28684
spec 19262 51 19263
spec 28685 5 28686
subst 28665 28668 28666 28682 28687
subst 28665 28666 28641 28667 28688
refl 28662
law 28690
subst 28664 28656 28641 28689 28691
+ 1 28659
= 28660 28693
= 28658 1
+ 52 64
+ 16505 2501
+ 1 2501
= 28697 28698
refl 28696
law 28700
subst 28699 52 1 16566 28701
spec 16573 5 16574
subst 28695 28696 28648 28702 28703
refl 28657
law 28705
subst 28694 28655 28648 28704 28706
subst 28661 28662 28649 28692 28707
* 5972 1
+ 59 583
= 28709 28710
spec 79 127 16584
spec 28711 6621 28712
subst 28647 28657 28649 28708 28713
subst 28647 28649 28643 28654 28714
* 3866 6
* 5972 183
= 28717 28709
refl 28716
law 28719
subst 28718 6 6621 8502 28720
spec 3807 1 3808
subst 28636 128 3866 28722 28638
subst 28620 28716 28645 28721 28723
subst 28620 28645 28643 28715 28724
subst 28644 28618 28643 28725 28638
+ 28641 28648
+ 846 142
+ 28728 19184
= 28729 1
+ 64 127
+ 1 28731
+ 6776 28732
+ 2501 142
+ 5 28734
+ 846 28735
= 28736 1
+ 6776 28731
+ 1 28738
+ 846 28734
+ 5 28740
= 28741 8
+ 846 17126
+ 2501 18391
= 28743 28744
spec 19369 64 19370
spec 28745 127 28746
refl 28739
law 28748
subst 28742 28738 28642 28747 28749
spec 19369 1 19370
spec 18393 28731 28751
subst 28737 28739 28643 28750 28752
+ 127 28648
+ 6776 28754
+ 142 19184
+ 846 28756
= 28757 18391
= 28756 1
+ 127 64
+ 1 28760
+ 142 2501
+ 5 28762
= 28763 8
spec 3807 64 3808
refl 28761
law 28766
subst 28764 28760 28731 28765 28767
spec 3796 64 16898
subst 28759 28761 28732 28768 28769
refl 28755
law 28771
subst 28758 28754 28732 28770 28772
+ 28728 1
+ 846 143
= 28774 28775
+ 1842 5
+ 28777 1
= 28778 19365
all 28779
spec 23 6776 3158
spec 28780 127 28781
spec 28776 28648 28782
subst 28730 28755 28733 28773 28783
subst 28730 28733 28643 28753 28784
+ 28641 20131
+ 28728 20626
= 28787 28774
= 20626 1
= 20626 59
subst 28790 6 6621 8502 28594
subst 28789 28655 28648 28704 28791
refl 28786
law 28793
subst 28788 20131 28648 28792 28794
= 28616 28603
= 28615 1
= 28615 583
subst 28798 6 6621 8502 28633
subst 28797 28656 28641 28689 28799
refl 28600
law 28801
subst 28796 28546 28641 28800 28802
subst 28617 28786 28727 28795 28803
subst 28617 28727 28643 28785 28804
subst 28617 28643 28618 28726 28805
subst 28617 28618 28601 28640 28806
mp 28602 28614 28807
mp 28574 28599 28808
mp 5213 3158 28809
intro 28810
gen 28811
mp 131 3158 28812
intro 28813
dne 28814
intro 28815
intro 28816
gen 28817
gen 28818
gen 28819
mp 242 28573 28820
intro 28821
+ 5 208
= 28823 0
= 208 0
imp 28824 28825
imp 232 28826
all 28827
= 4462 0
imp 28829 5120
ind 232
mp 28830 28831 5171
= 9 0
nz 8
law 28834
s 18
= 28836 1
+ 17 6
= 1 28838
addS 5 1
law 28840
refl 28823
law 28842
subst 28839 28823 9 28841 28843
subst 28837 28823 0 3158 28844
mp 28833 28835 28845
intro 28846
dne 28847
intro 28848
intro 28849
gen 28850
mp 28828 28832 28851
gen 28852
mp 234 28822 28853
intro 28854
spec 6007 1 6008
spec 6064 5 28856
spec 14081 1 14082
mp 123 28858 3158
mp 202 28859 3158
mp 201 28857 28860
mp 219 28861 3158
mp 6089 6090 28862
intro 28863
dne 28864
intro 28865
intro 28866
gen 28867
gen 28868
mp 230 28855 28869
intro 28870
mp 207 27980 3158
spec 1138 1 3158
+ 674 5
= 28874 1
= 1 148
refl 150
law 28877
subst 28876 150 17 3158 28878
subst 448 17 150 28879 6758
= 28874 143
+ 51 3866
+ 127 208
+ 142 6
= 1 28884
= 28884 1
+ 142 6621
= 28887 1
+ 51 3816
= 28889 252
refl 12321
law 28891
subst 28890 128 3866 28722 28892
+ 142 252
+ 51 143
= 28894 28895
spec 16890 51 16891
spec 28896 1 28897
subst 28888 12321 28882 28893 28898
= 28884 143
refl 28883
law 28901
subst 28900 208 252 18964 28902
subst 28886 12320 28882 28899 28903
subst 28885 28883 28882 28904 28902
+ 12318 5
= 28906 1
+ 12318 1
= 28908 28895
spec 8360 127 8361
spec 28909 1 28910
subst 28907 12321 28882 28893 28911
= 28874 13
refl 696
law 28914
subst 28913 410 12274 17455 28915
subst 28875 28038 28882 28912 28916
subst 28875 28882 28883 28905 28917
subst 28881 208 5 19692 28918
subst 28875 150 17 28880 28919
mp 4612 28873 28920
intro 28921
mp 1140 3158 28922
intro 28923
gen 28924
mp 211 28872 28925
intro 28926
dne 28927
mp 4615 3158 28928
intro 28929
= 127 128
subst 28931 0 1 6344 6350
subst 6336 25 5 3158 28932
mp 37 3158 28933
intro 28934
dne 28935
mp 4615 3158 28936
intro 28937
mp 207 28930 28938
intro 28939
dne 28940
mp 4615 3158 28941
intro 28942
gen 28943
mp 122 3158 28944
intro 28945
dne 28946
intro 28947
intro 28948
gen 28949
gen 28950
mp 226 28871 28951
intro 28952
= 8 183
imp 28954 89
all 28955
imp 28956 89
imp 360 28957
all 28958
imp 221 28959
all 28960
imp 112 89
imp 28962 390
all 28963
ind 221
mp 112 3158 6688
intro 28966
dne 28967
intro 28968
gen 28969
mp 28964 28965 28970
spec 189 17 8219
spec 22739 1 3158
imp 1681 25482
spec 190 17 3158
spec 28974 1 28975
mp 136 28976 3158
subst 4748 208 5 19692 28977
mp 4615 3158 28978
intro 28979
mp 1415 28973 28980
mp 1411 28972 28981
subst 20613 208 5 19692 28982
mp 24834 3158 28983
intro 28984
gen 28985
mp 211 28872 28986
intro 28987
dne 28988
mp 28957 3158 28989
intro 28990
spec 112 6 3158
subst 20546 0 1 6344 28992
mp 28957 3158 28993
intro 28994
mp 207 28991 28995
intro 28996
dne 28997
intro 28998
gen 28999
intro 29000
gen 29001
mp 28961 28971 29002
mp 222 28953 29003
intro 29004
imp 28825 89
= 6 208
imp 29007 89
all 29008
imp 29009 89
imp 29006 29010
imp 213 29011
all 29012
imp 5120 89
= 0 208
imp 29015 89
all 29016
imp 29017 89
imp 29014 29018
ind 213
mp 5120 3158 5170
intro 29021
dne 29022
intro 29023
mp 29019 29020 29024
= 208 208
spec 29008 1 3158
refl 208
law 29028
mp 29026 29027 29029
intro 29030
intro 29031
intro 29032
gen 29033
mp 29013 29025 29034
mp 214 29005 29035
intro 29036
mp 201 28857 3158
spec 125 1 3158
spec 124 5 29039
mp 310 29040 5867
mp 219 29038 29041
mp 6089 6090 29042
intro 29043
intro 29044
gen 29045
gen 29046
mp 205 29037 29047
intro 29048
nz 1
law 29050
= 28823 6439
+ 1 6
= 29053 4462
= 6 0
imp 29054 29055
+ 1 183
= 29057 13
= 183 5
imp 29058 29059
all 29060
spec 46 208 3158
spec 29061 0 29062
spec 29056 5 29063
= 28838 1
subst 18926 5 6439 6445 3158
+ 17 6621
= 29067 1
spec 8326 1 8332
subst 29068 8358 18923 18933 29069
= 28838 25
subst 29071 208 252 18964 28843
subst 29065 17901 18923 29070 29072
subst 29065 18923 7 18941 29073
subst 29065 7 6439 29066 29074
mp 29052 29064 29075
mp 28825 29051 29076
mp 89 3158 29077
intro 29078
gen 29079
mp 194 3158 29080
intro 29081
dne 29082
intro 29083
gen 29084
mp 197 29049 29085
intro 29086
spec 22565 1 3158
+ 410 5
= 29089 208
subst 472 5 25 6322 5866
= 29089 1
+ 51 42
s 25
s 150
= 1 29095
= 29095 1
+ 42 51
+ 2827 51
= 29099 1
+ 1 8420
spec 17902 17 17904
+ 1 3104
+ 5 3107
= 29104 8
refl 29103
law 29106
subst 29105 3104 8420 12296 29107
= 6091 8328
spec 22 17 16455
spec 29109 51 29110
subst 29100 29103 29101 29108 29111
subst 29100 29101 29093 29102 29112
s 42
= 1 29099
+ 42 0
s 29116
+ 2827 0
s 29118
= 29119 208
add0 42
law 29121
refl 29117
law 29123
subst 29120 29116 42 29122 29124
addS 42 0
law 29126
subst 29100 29117 29114 29125 29127
refl 29098
law 29129
subst 29115 29098 29114 29128 29130
= 29095 208
refl 29094
law 29133
subst 29132 25 42 6015 29134
subst 29097 29114 29098 29131 29135
subst 29097 29098 29093 29113 29136
subst 29096 29094 29093 29137 29134
+ 12274 5
= 29139 1
+ 51 150
= 29141 252
refl 8325
law 29143
subst 29142 25 42 6015 29144
spec 28039 1 28040
subst 29140 8325 29093 29145 29146
= 29089 13
refl 184
law 29149
subst 29148 183 8420 12309 29150
subst 29092 8433 29093 29147 29151
subst 29092 29093 29094 29138 29152
subst 29090 25 5 29091 29153
mp 185 29088 29154
intro 29155
mp 22567 3158 29156
intro 29157
gen 29158
mp 122 3158 29159
intro 29160
dne 29161
intro 29162
gen 29163
gen 29164
mp 191 29087 29165
intro 29166
spec 145 1 3158
+ 128 5
= 29169 18
= 3817 128
= 3816 127
imp 29171 29172
= 6230 8
= 3498 5
imp 29174 29175
all 29176
spec 40 128 3158
spec 29177 17 29178
spec 29173 5 29179
+ 3816 17
= 29181 1
+ 1 2827
+ 148 5
= 1 29184
= 29184 1
+ 2780 5
= 29187 1
+ 5 3866
spec 32 127 16756
+ 17 3816
= 29191 25
refl 8328
law 29193
subst 29192 128 3866 28722 29194
+ 17 143
= 6100 29196
spec 8345 127 8346
spec 29197 1 29198
subst 29188 8328 29189 29195 29199
subst 29188 29189 29183 29190 29200
= 29184 13
refl 174
law 29203
subst 29202 150 2827 27085 29204
subst 29186 6091 29183 29201 29205
subst 29185 174 29183 29206 29204
+ 3866 5
+ 5972 17
= 29209 1
+ 1 150
+ 5 148
= 29212 8
refl 29211
law 29214
subst 29213 150 2827 27085 29215
+ 5972 1
= 29217 3795
spec 22 127 16455
spec 29218 5 29219
subst 29210 29211 29183 29216 29220
= 29181 42
refl 29169
law 29223
subst 29222 128 3866 28722 29224
subst 29182 29208 29183 29221 29225
subst 29182 29183 174 29207 29226
subst 29182 174 18 3158 29227
mp 29170 29180 29228
mp 129 29168 29229
intro 29230
mp 147 3158 29231
intro 29232
gen 29233
mp 177 3158 29234
intro 29235
dne 29236
intro 29237
gen 29238
gen 29239
gen 29240
mp 182 29167 29241
intro 29242
= 21585 161
imp 29244 89
all 29245
imp 29246 89
= 23273 2082
imp 29248 89
all 29249
imp 29250 89
+ 6776 583
+ 2082 29252
= 29253 161
spec 29249 29252 3158
+ 846 64
+ 12124 29256
= 29257 2002
= 1 6243
refl 1555
law 29260
subst 29259 1555 142 3158 29261
subst 4701 142 1555 29262 15675
* 6243 5
+ 846 29264
+ 12124 29265
* 6243 1
= 29266 29267
= 1 3816
refl 128
law 29270
subst 29269 128 17 3158 29271
subst 448 17 128 29272 6758
= 29266 1
+ 6776 1842
+ 3779 29275
+ 64 29276
* 1555 128
* 6243 3816
= 1 29279
= 29279 1
* 5979 3866
+ 17 827
* 29283 5972
= 29284 1
+ 64 6776
+ 3779 1842
+ 29286 29287
+ 2501 846
+ 1882 13613
+ 29289 29290
= 29291 1
+ 6776 29287
+ 64 29293
+ 846 29290
+ 2501 29295
= 29296 17126
+ 846 3790
+ 1882 18391
= 29298 29299
spec 19369 3779 19370
spec 29300 1842 29301
refl 29294
law 29303
subst 29297 29293 29276 29302 29304
+ 29289 1
= 29306 28744
spec 17235 6776 17236
spec 29307 29287 29308
subst 29292 29294 29277 29305 29309
* 5 3866
* 547 3866
+ 29311 29312
* 17 5972
* 827 5972
+ 29314 29315
= 29316 1
+ 29286 29312
+ 29289 29315
= 29319 29306
= 29315 1
+ 550 2082
+ 2902 12124
= 29323 1
+ 3779 2082
+ 1882 12124
= 29326 3790
spec 3828 127 3829
refl 29325
law 29329
subst 29327 2082 1842 29328 29330
+ 1 12124
= 29323 29332
refl 29322
law 29334
subst 29333 550 3779 3830 29335
subst 29324 29325 29287 29331 29336
* 827 8
+ 2902 2904
= 29338 29339
spec 27505 1 27506
spec 29340 127 29341
subst 29321 29322 29287 29337 29342
refl 29318
law 29344
subst 29320 29312 29287 29343 29345
+ 1 29315
= 29316 29347
= 29314 1
+ 59 6776
+ 69 846
= 29351 19206
refl 29350
law 29353
subst 29352 59 64 7940 29354
spec 16522 1 16523
spec 72 127 29356
subst 29349 29350 29286 29355 29357
refl 29313
law 29359
subst 29348 29311 29286 29358 29360
subst 29317 29318 29288 29346 29361
* 29283 1
+ 70 2904
= 29363 29364
* 150 1
+ 272 59
= 29366 29367
all 29368
spec 80 5 3158
spec 29369 547 29370
spec 29365 3866 29371
subst 29285 29313 29288 29362 29372
subst 29285 29288 29277 29310 29373
* 5979 128
* 29283 3816
= 29376 29363
refl 29375
law 29378
subst 29377 128 3866 28722 29379
* 1 3816
= 29279 29381
spec 16614 5 16615
refl 29278
law 29384
subst 29382 1555 5979 29383 29385
subst 29281 29375 29282 29380 29386
subst 29281 29282 29277 29374 29387
subst 29280 29278 29277 29388 29385
+ 3779 6776
+ 64 29390
+ 1842 29391
+ 1882 846
+ 2501 29393
+ 13613 29394
= 29395 1
+ 1842 29390
+ 64 29397
+ 13613 29393
+ 2501 29399
= 29400 17126
= 29399 1
+ 1842 6776
+ 3779 29403
+ 13613 846
+ 1882 29405
= 29406 3790
+ 13613 1
+ 1 13613
= 29408 29409
spec 15 1842 3158
spec 29410 6776 29411
refl 29404
law 29413
subst 29407 29403 29275 29412 29414
+ 13613 3790
+ 1882 29408
= 29416 29417
+ 13640 8
+ 13640 1
+ 5 29420
= 29419 29421
all 29422
spec 34 1842 3158
spec 29423 3779 29424
spec 29418 6776 29425
subst 29402 29404 29276 29415 29426
refl 29398
law 29428
subst 29401 29397 29276 29427 29429
+ 13613 17126
+ 2501 29408
= 29431 29432
spec 29423 64 29424
spec 29433 29390 29434
subst 29396 29398 29277 29430 29435
* 1555 1
+ 6776 29437
+ 1842 29438
+ 13613 29265
= 29440 29408
= 29265 1
+ 64 3779
+ 6776 29443
+ 2501 1882
+ 846 29445
= 29446 1
+ 6776 3779
+ 64 29448
+ 846 1882
+ 2501 29450
= 29451 17126
spec 19207 3779 19208
refl 29449
law 29454
subst 29452 29448 29390 29453 29455
spec 28745 3779 28746
subst 29447 29449 29391 29456 29457
= 29265 18391
= 29264 1
* 5979 1
* 29283 5
= 29462 1
+ 59 550
+ 69 2902
= 29465 1
+ 64 550
+ 2501 2902
= 29468 17126
refl 29467
law 29470
subst 29469 550 3779 3830 29471
= 29465 3834
refl 29464
law 29474
subst 29473 59 64 7940 29475
subst 29466 29467 29443 29472 29476
spec 29365 1 29371
subst 29463 29464 29443 29477 29478
= 29264 64
refl 29437
law 29481
subst 29480 1555 5979 29383 29482
subst 29460 29461 29443 29479 29483
refl 29438
law 29485
subst 29459 29437 29443 29484 29486
subst 29442 29444 29391 29458 29487
refl 29439
law 29489
subst 29441 29438 29391 29488 29490
+ 1 29265
= 29266 29492
+ 2082 29438
refl 29494
law 29495
subst 29493 2082 1842 29328 29496
subst 29274 29439 29392 29491 29497
subst 29274 29392 29277 29436 29498
subst 29274 29277 29278 29389 29499
subst 29268 128 17 29273 29500
subst 29258 1555 142 29263 29501
mp 29254 29255 29502
intro 29503
mp 29251 3158 29504
intro 29505
gen 29506
mp 131 3158 29507
intro 29508
dne 29509
mp 29247 3158 29510
intro 29511
gen 29512
mp 146 3158 29513
intro 29514
dne 29515
intro 29516
intro 29517
gen 29518
gen 29519
gen 29520
gen 29521
mp 173 29243 29522
intro 29523
+ 3741 1
= 29525 148
imp 29526 89
all 29527
imp 29528 89
+ 2085 1
= 29530 3741
imp 29531 89
all 29532
imp 29533 89
+ 3741 8
= 29535 148
spec 29532 8 3158
+ 2085 18
= 29538 3866
= 29538 6244
= 29538 1
+ 5 3930
+ 1 29542
+ 1555 128
+ 6243 3816
= 1 29545
= 29545 1
+ 5979 3866
+ 29283 5972
= 29549 1
+ 1 3930
+ 5 29551
spec 32 3930 16756
+ 547 3866
+ 5 29554
+ 827 5972
+ 17 29556
= 29557 25
= 29556 1
+ 1 3741
+ 5 2085
= 29561 8
spec 16614 127 16615
refl 29560
law 29564
subst 29562 3741 3930 29563 29565
+ 1590 8
+ 5 9139
= 29567 29568
all 29569
spec 34 547 3158
spec 29570 1 29571
spec 12288 127 29572
subst 29559 29560 29551 29566 29573
refl 29555
law 29575
subst 29558 29554 29551 29574 29576
+ 29283 1
+ 17 6238
= 29578 29579
spec 8345 547 8346
spec 29580 3866 29581
subst 29550 29555 29552 29577 29582
subst 29550 29552 29543 29553 29583
+ 5979 128
+ 29283 3816
= 29586 29578
refl 29585
law 29588
subst 29587 128 3866 28722 29589
+ 1 3816
= 29545 29591
refl 29544
law 29593
subst 29592 1555 5979 29383 29594
subst 29547 29585 29548 29590 29595
subst 29547 29548 29543 29584 29596
subst 29546 29544 29543 29597 29594
+ 3930 13
+ 6516 6062
= 29600 1
+ 1 5979
+ 127 29602
+ 5 29283
+ 142 29604
= 29605 1
+ 127 5979
+ 1 29607
+ 142 29283
+ 5 29609
= 29610 8
+ 142 25
= 29612 29196
spec 16890 5 16891
spec 29613 547 29614
refl 29608
law 29616
subst 29611 29607 29542 29615 29617
spec 3796 5979 16898
subst 29606 29608 29543 29618 29619
+ 547 13
+ 127 29621
+ 827 6062
+ 142 29623
= 29624 143
= 29623 1
+ 1 1555
+ 5 6243
= 29628 8
refl 29627
law 29630
subst 29629 1555 5979 29383 29631
spec 12288 5 29572
subst 29626 29627 29602 29632 29633
refl 29622
law 29635
subst 29625 29621 29602 29634 29636
+ 6516 1
+ 142 6238
= 29638 29639
= 27270 16887
all 29641
spec 23 127 3158
spec 29642 547 29643
spec 29640 13 29644
subst 29601 29622 29603 29637 29645
subst 29601 29603 29543 29620 29646
+ 3930 8
+ 6516 18
= 29649 29638
refl 29648
law 29651
subst 29650 8 13 3232 29652
+ 1 18
= 29538 29654
refl 29535
law 29656
subst 29655 3741 3930 29563 29657
subst 29541 29648 29599 29653 29658
subst 29541 29599 29543 29647 29659
subst 29541 29543 29544 29598 29660
subst 29540 128 17 29273 29661
subst 29539 1555 142 29263 29662
mp 29536 29537 29663
intro 29664
mp 29534 3158 29665
intro 29666
gen 29667
mp 131 3158 29668
intro 29669
dne 29670
mp 29529 3158 29671
intro 29672
gen 29673
mp 146 3158 29674
intro 29675
dne 29676
intro 29677
intro 29678
gen 29679
gen 29680
gen 29681
gen 29682
mp 160 29524 29683
intro 29684
= 3794 17
spec 22723 8 3158
+ 547 18
= 29688 1
= 29688 13
= 1 3498
subst 29691 3816 127 3158 14694
subst 4216 127 3816 29692 10092
+ 1 5972
+ 3498 5
= 1 29695
= 29695 1
+ 6112 5
= 29698 1
+ 5 3806
spec 32 142 16756
+ 17 1555
= 29702 25
spec 3898 1 3899
refl 3795
law 29705
subst 29703 143 3806 29704 29706
+ 17 3896
= 6113 29708
spec 8345 142 8346
spec 29709 1 29710
subst 29699 3795 29700 29707 29711
subst 29699 29700 29694 29701 29712
= 29695 13
spec 3898 5 3899
refl 3817
law 29716
subst 29714 3816 5972 29715 29717
subst 29697 29217 29694 29713 29718
subst 29696 3817 29694 29719 29717
+ 142 13
+ 547 6062
= 29722 1
+ 5 3498
= 29724 8
refl 29591
law 29726
subst 29725 3816 5972 29715 29727
spec 12289 1 12290
spec 16889 5 29729
subst 29723 29591 29694 29728 29730
= 29688 3896
refl 3794
law 29733
subst 29732 8 13 3232 29734
subst 29689 29721 29694 29731 29735
subst 29689 29694 3817 29720 29736
subst 29690 3816 127 29693 29737
subst 29689 128 17 29273 29738
mp 29686 29687 29739
intro 29740
mp 22725 3158 29741
intro 29742
gen 29743
mp 131 3158 29744
intro 29745
dne 29746
mp 6154 3158 29747
intro 29748
gen 29749
mp 131 3158 29750
intro 29751
dne 29752
intro 29753
intro 29754
gen 29755
gen 29756
gen 29757
mp 141 29685 29758
intro 29759
= 6439 1
spec 121 0 3158
= 5886 1
subst 29763 5 1 3158 6442
mp 29761 29762 29764
intro 29765
intro 29766
gen 29767
gen 29768
mp 126 29760 29769
intro 29770
= 8384 208
spec 115 51 3158
= 1 6
subst 29774 208 252 18964 29029
subst 18950 252 208 29775 18948
mp 29772 29773 29776
intro 29777
gen 29778
mp 118 29771 29779
intro 29780
spec 110 1 3158
mp 3 29782 25378
intro 29783
gen 29784
mp 113 29781 29785
intro 29786
= 4462 1
spec 105 0 3158
mp 29788 29789 18954
intro 29790
gen 29791
mp 108 29787 29792
intro 29793
* 1 0
= 29795 0
spec 100 0 3158
mul0 1
law 29798
mp 29796 29797 29799
intro 29800
gen 29801
mp 103 29794 29802
intro 29803
spec 95 1 3158
mp 56 29805 6610
intro 29806
gen 29807
mp 98 29804 29808
intro 29809
spec 90 51 3158
mp 53 29811 16566
intro 29812
gen 29813
mp 93 29810 29814
intro 29815
* 69 208
* 17 236
= 29817 29818
imp 84 29819
all 29820
* 59 0
* 5 29795
= 29822 29823
ind 84
* 69 0
= 29826 1
= 5178 70
= 1 5174
refl 29795
law 29830
subst 29829 29795 0 29799 29831
refl 5174
law 29833
subst 29828 0 29795 29832 29834
= 1 5178
subst 29836 5174 0 5186 29834
subst 4528 5174 29823 29835 29837
mul0 59
law 29839
subst 29827 0 29823 29838 29840
mp 29824 29825 29841
* 646 6
= 29843 1
+ 82 69
* 646 5
+ 29846 646
= 29847 1
+ 83 69
+ 19617 646
= 29850 1
+ 59 5
* 17 29852
+ 69 17
* 127 29854
= 29855 272
= 1 28621
mulS 5 1
law 29858
refl 236
law 29860
subst 29857 236 29852 29859 29861
refl 29853
law 29863
subst 29856 29852 236 29862 29864
= 1 29855
* 127 433
+ 19617 272
= 29867 29868
spec 17301 59 17302
spec 29869 5 29870
subst 29866 29853 29849 29871 29864
subst 29851 29853 29818 29865 29872
= 29847 18734
refl 29845
law 29875
subst 29874 82 83 3158 29876
subst 29848 29849 29818 29873 29877
mulS 69 1
law 29879
subst 29844 29845 29818 29878 29880
intro 29881
gen 29882
mp 29821 29842 29883
gen 29884
gen 29885
mp 87 29816 29886
intro 29887
* 2739 5
= 29889 1
* 1 18
* 5 2739
= 29892 1
+ 7937 64
+ 6776 2501
= 29895 1
+ 70 64
+ 163 2501
= 29898 1255
spec 66 1 3158
spec 65 5 29900
refl 29897
law 29902
subst 29899 64 59 29901 29903
= 29895 28698
spec 65 17 29900
refl 29894
law 29907
subst 29905 7937 70 29906 29908
subst 29896 29897 77 29904 29909
* 5 128
+ 6776 59
= 29911 29912
spec 73 17 16558
spec 29913 5 29914
subst 29893 29894 77 29910 29915
* 2739 1
* 1 2739
= 29917 29918
spec 66 18 3158
spec 29919 1 29920
subst 29890 29891 77 29916 29921
gen 29922
gen 29923
gen 29924
mp 81 29888 29925
intro 29926
* 17 28823
+ 69 235
= 29928 29929
imp 72 29930
all 29931
* 5 4462
+ 59 5174
= 29933 29934
ind 72
* 17 6439
= 29937 1
= 69 1
+ 59 0
+ 69 0
= 29941 433
refl 29940
law 29943
subst 29942 0 5174 29837 29944
= 1 29941
add0 59
law 29947
subst 29946 29940 59 29948 29944
subst 29939 29940 29934 29945 29949
= 29937 70
refl 29933
law 29952
subst 29951 4462 1 18954 29953
subst 29938 59 29934 29950 29954
mp 29935 29936 29955
* 127 28838
= 29957 1
* 17 9
* 127 28836
= 29960 1
+ 68 17
* 127 18
+ 29963 127
= 29964 1
+ 71 17
+ 646 163
+ 29967 127
= 29968 1
+ 70 17
+ 69 29970
+ 163 127
+ 646 29972
= 29973 647
mulS 17 1
law 29975
subst 28547 235 29970 29976 28549
refl 29971
law 29978
subst 29974 29970 235 29977 29979
+ 29967 1
+ 646 1255
= 29981 29982
+ 21784 1
+ 701 8
= 29984 29985
all 29986
spec 23 69 3158
spec 29987 70 29988
spec 29983 17 29989
subst 29969 29971 29929 29980 29990
= 29964 3866
refl 29962
law 29993
subst 29992 68 71 3158 29994
subst 29965 29966 29929 29991 29995
mulS 17 8
law 29997
subst 29961 29962 29929 29996 29998
= 29957 272
refl 29928
law 30001
subst 30000 28823 9 28841 30002
subst 29958 29959 29929 29999 30003
intro 30004
gen 30005
mp 29932 29956 30006
gen 30007
gen 30008
mp 75 29927 30009
intro 30010
= 236 20458
imp 65 30012
all 30013
= 29795 48
ind 65
= 5174 1
subst 30017 0 48 21735 29799
mp 30015 30016 30018
= 28621 1
= 29854 1
+ 64 5
* 6 17
= 1 30023
spec 62 1 3158
spec 61 5 30025
refl 20458
law 30027
subst 30024 20458 30022 30026 30028
= 29854 42
refl 29852
law 30031
subst 30030 59 64 3158 30032
subst 30021 30022 20458 30029 30033
subst 30020 29852 20458 30034 29859
intro 30035
gen 30036
mp 30014 30019 30037
gen 30038
mp 67 30011 30039
intro 30040
* 6 208
+ 236 208
= 30042 30043
imp 61 30044
all 30045
+ 29795 0
= 27811 30047
ind 61
= 27815 1
= 1 5175
add0 29795
law 30052
refl 30047
law 30054
subst 30051 30047 29795 30053 30055
subst 4528 29795 30047 30056 29832
subst 30050 0 30047 30057 27819
mp 30048 30049 30058
* 183 6
= 30060 1
+ 19171 183
= 30062 1
+ 60 6
+ 69 5
+ 30065 183
= 30066 1
+ 60 5
s 30068
+ 30065 17
s 30070
= 30071 1
+ 29852 1
s 30073
+ 29854 5
s 30075
= 30076 1
+ 29852 208
+ 29854 6
= 30079 29053
refl 30078
law 30081
subst 30080 29852 236 29862 30082
= 1 30079
addS 29852 1
law 30085
subst 30084 30078 30074 30086 30082
subst 30077 30078 30043 30083 30087
= 30071 208
+ 30065 1
+ 433 5
= 30090 30091
+ 1525 1
+ 647 5
= 30093 30094
all 30095
spec 29 59 3158
spec 30096 1 30097
spec 30092 5 30098
refl 30069
law 30100
subst 30089 30068 30073 30099 30101
subst 30072 30074 30043 30088 30102
addS 60 5
law 30104
subst 30067 30069 30043 30103 30105
= 30062 29057
subst 30107 58 60 3158 27934
subst 30063 30064 30043 30106 30108
mulS 6 1
law 30110
subst 30061 27932 30043 30109 30111
intro 30112
gen 30113
mp 30046 30059 30114
gen 30115
mp 63 30041 30116
intro 30117
* 51 208
= 30119 208
imp 56 30120
all 30121
* 51 0
= 30123 0
ind 56
mul0 51
law 30126
mp 30124 30125 30127
* 51 6
= 30129 1
+ 55 51
+ 1330 51
= 30132 1
+ 55 0
s 30134
+ 1330 0
s 30136
= 30137 1
subst 23066 55 1 3158 23068
= 30137 208
add0 55
law 30141
refl 30135
law 30143
subst 30140 30134 55 30142 30144
subst 30138 23057 208 30139 30145
addS 55 0
law 30147
subst 30133 30135 208 30146 30148
mulS 51 1
law 30150
subst 30130 30131 208 30149 30151
intro 30152
gen 30153
mp 30122 30128 30154
mp 57 30118 30155
intro 30156
= 16505 1
+ 29795 1
+ 5174 5
= 30160 1
= 30160 13
refl 30159
law 30163
subst 30162 29795 0 29799 30164
subst 30161 2 1 25378 30165
mulS 1 0
law 30167
subst 30158 30159 1 30166 30168
gen 30169
mp 54 30157 30170
intro 30171
* 0 208
= 30173 0
imp 49 30174
all 30175
= 1060 0
ind 49
mp 30177 30178 23653
* 0 6
= 30180 1
+ 48 0
+ 2853 0
= 30183 1
add0 48
law 30185
subst 30184 48 0 3158 30186
mulS 0 1
law 30188
subst 30181 30182 0 30187 30189
intro 30190
gen 30191
mp 30176 30179 30192
mp 50 30172 30193
intro 30194
= 128 25
imp 30196 5213
= 143 8
imp 30198 3252
all 30199
spec 40 17 3158
spec 30200 5 30201
spec 30197 1 30202
= 2827 1
spec 14 5 18947
subst 30204 13 8 30205 3158
subst 6329 42 8 30206 6015
mp 36 30203 30207
intro 30208
gen 30209
gen 30210
gen 30211
mp 47 30195 30212
intro 30213
+ 17 208
= 30215 28823
imp 30216 37
imp 38 30217
all 30218
= 6439 4462
imp 30220 119
ind 38
subst 29763 4462 1 18954 3158
subst 717 6439 1 30223 6445
intro 30224
mp 30221 30222 30225
= 29094 9
inj 25 8
law 30228
+ 127 6
= 30230 1
subst 30231 28823 9 28841 3158
= 1 30230
addS 17 1
law 30234
refl 30215
law 30236
subst 30233 30215 29094 30235 30237
subst 29097 30215 9 30232 30238
mp 30227 30229 30239
mp 36 3158 30240
intro 30241
intro 30242
gen 30243
mp 30219 30226 30244
gen 30245
gen 30246
mp 41 30214 30247
intro 30248
+ 127 18
= 30250 1
+ 2739 5
= 30252 1
+ 6062 1
= 2817 17153
spec 8345 17 8346
spec 30255 1 30256
= 30252 13
refl 19
law 30259
subst 30258 18 6062 6072 30260
subst 30253 30254 31 30257 30261
= 1 30252
+ 2739 1
= 30264 17152
spec 3819 5 3820
spec 30265 1 30266
subst 30263 19 20 30267 30260
subst 30251 19 31 30262 30268
gen 30269
gen 30270
gen 30271
mp 35 30249 30272
intro 30273
+ 17 13
+ 150 17
= 1 30276
spec 3819 1 3820
spec 8344 5 30278
refl 26
law 30280
subst 30277 26 30275 30279 30281
= 30250 128
refl 20
law 30284
subst 30283 8 13 3232 30285
subst 30251 30275 26 30282 30286
subst 30253 20 26 30287 30267
gen 30288
gen 30289
gen 30290
mp 30 30274 30291
intro 30292
+ 18 208
+ 17 28823
= 30294 30295
imp 21 30296
all 30297
+ 8 0
+ 5 4462
= 30299 30300
ind 21
+ 18 0
= 30303 1
= 18 25
= 1 6439
refl 4462
law 30307
subst 30306 4462 1 18954 30308
subst 30305 1 4462 30309 6447
add0 8
law 30311
subst 30304 8 30300 30310 30312
mp 30301 30302 30313
+ 2739 6
= 30315 1
s 19
s 30252
= 30318 1
s 20
s 30250
= 30321 1
+ 17 9
+ 127 28836
= 30324 128
refl 30323
law 30326
subst 30325 9 28823 28844 30327
= 1 30324
addS 17 8
law 30330
subst 30329 30323 30320 30331 30327
subst 30322 30323 30295 30328 30332
= 30318 208
refl 30317
law 30335
subst 30334 19 20 3158 30336
subst 30319 30320 30295 30333 30337
addS 18 1
law 30339
subst 30316 30317 30295 30338 30340
intro 30341
gen 30342
mp 30298 30314 30343
gen 30344
gen 30345
mp 24 30293 30346
intro 30347
= 28823 18918
imp 14 30349
all 30350
= 4462 2
ind 14
= 1 27260
refl 2
law 30355
subst 30354 2 1 25378 30356
subst 29761 1 2 30357 18954
mp 30352 30353 30358
s 13
= 1 18921
spec 11 1 3158
spec 10 5 30362
subst 30361 18918 30360 30363 18966
= 28836 208
refl 9
law 30366
subst 30365 8 13 3158 30367
subst 28837 30360 18918 30364 30368
subst 29065 9 18918 30369 28841
intro 30370
gen 30371
mp 30351 30359 30372
gen 30373
mp 16 30348 30374
intro 30375
+ 6 208
s 28823
= 30377 30378
imp 10 30379
all 30380
+ 208 0
= 30382 18951
ind 10
+ 6 0
= 30385 1
subst 29007 1 4462 30309 29029
add0 208
law 30388
subst 30386 208 18951 30387 30389
mp 30383 30384 30390
+ 183 6
= 30392 1
s 7
s 18924
= 30395 1
s 9
s 28836
= 30398 208
refl 30397
law 30400
subst 30399 9 28823 28844 30401
= 30395 208
refl 30394
law 30404
subst 30403 7 9 3158 30405
subst 30396 30397 30378 30402 30406
addS 6 1
law 30408
subst 30393 30394 30378 30407 30409
intro 30410
gen 30411
mp 30381 30391 30412
gen 30413
mp 12 30376 30414
intro 30415
+ 0 208
= 30417 208
imp 3 30418
all 30419
= 5181 0
ind 3
mp 30421 30422 5183
+ 0 6
= 30424 1
s 2
s 27260
= 30427 208
refl 30426
law 30429
subst 30428 2 1 3158 30430
addS 0 1
law 30432
subst 30425 30426 208 30431 30433
intro 30434
gen 30435
mp 30420 30423 30436
mp 4 30416 30437"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 10
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 7
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 8
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 14
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 11
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 10
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 7
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 7
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 2
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 5
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 2
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 2
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 1
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 4
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 7
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 7
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 6
theorem result19 : part19.passed := by decide +kernel
noncomputable def part20 := take Peanis.Theory.pa part19.rest 6
theorem result20 : part20.passed := by decide +kernel
noncomputable def part21 := take Peanis.Theory.pa part20.rest 9
theorem result21 : part21.passed := by decide +kernel
noncomputable def part22 := take Peanis.Theory.pa part21.rest 10
theorem result22 : part22.passed := by decide +kernel
noncomputable def part23 := take Peanis.Theory.pa part22.rest 6
theorem result23 : part23.passed := by decide +kernel
noncomputable def part24 := take Peanis.Theory.pa part23.rest 4
theorem result24 : part24.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part24.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 10 result3
    (link Peanis.Theory.pa target part3.rest 7 result4
    (link Peanis.Theory.pa target part4.rest 8 result5
    (link Peanis.Theory.pa target part5.rest 14 result6
    (link Peanis.Theory.pa target part6.rest 11 result7
    (link Peanis.Theory.pa target part7.rest 10 result8
    (link Peanis.Theory.pa target part8.rest 7 result9
    (link Peanis.Theory.pa target part9.rest 7 result10
    (link Peanis.Theory.pa target part10.rest 2 result11
    (link Peanis.Theory.pa target part11.rest 5 result12
    (link Peanis.Theory.pa target part12.rest 2 result13
    (link Peanis.Theory.pa target part13.rest 2 result14
    (link Peanis.Theory.pa target part14.rest 1 result15
    (link Peanis.Theory.pa target part15.rest 4 result16
    (link Peanis.Theory.pa target part16.rest 7 result17
    (link Peanis.Theory.pa target part17.rest 7 result18
    (link Peanis.Theory.pa target part18.rest 6 result19
    (link Peanis.Theory.pa target part19.rest 6 result20
    (link Peanis.Theory.pa target part20.rest 9 result21
    (link Peanis.Theory.pa target part21.rest 10 result22
    (link Peanis.Theory.pa target part22.rest 6 result23
    (link Peanis.Theory.pa target part23.rest 4 result24 bodyOk)))))))))))))))))))))))))
theorem exportedNegative :
    (((((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False)))))) → ((((∀ n0 : Nat, ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → False)))) → (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False) → (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (n1 + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1)))) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3)))) → False)) → False) → (((n1 * n2) = n0) → ((((∀ n4 : Nat, (((n1 * n4) = n2) → False)) → False) → False) → (((∀ n4 : Nat, ((((n3 * n3) * n4) = n0) → False)) → False) → ((∀ n4 : Nat, ((((n3 * n3) * n4) = n2) → False)) → False)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (n1 * n1)) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, ((((n2 * n2) * n3) = n0) → False)) → False) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((n1 = (Nat.succ 0)) → False) → (((∀ n2 : Nat, ((((n1 * n1) * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, ((((n2 * n2) * n3) = n0) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → (((((n0 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → ((((n0 * n2) + n3) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((n0 * n2) = n1)))))) → (((((((∀ n0 : Nat, ((((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n0 : Nat, (((∀ n1 : Nat, (((n0 * n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ (Nat.succ 0)))))) → False)) → False) → ((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → (((((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → (n0 = n1)) → (((n0 = n1) → ((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False)) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → (((∀ n2 : Nat, ((((n1 * n1) * n2) = n0) → False)) → False) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, ((((n2 * n2) * n3) = (n0 * n1)) → False)) → False) → False))) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0))))) → ((((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, ((((n2 * n2) * n3) = n0) → False)) → False) → False))) → ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, ((((n2 * n2) * n3) = n1) → False)) → False) → False))) → False)) → False) → False)) → False)) → (((((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0))))) → ((((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, ((((n2 * n2) * n3) = n0) → False)) → False) → False))) → ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, ((((n2 * n2) * n3) = n1) → False)) → False) → False))) → False)) → False) → False)) → False) → (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, ((((n2 * n2) * n3) = (n0 * n1)) → False)) → False) → False)))) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = (Nat.succ 0)) → False) → (((n1 = 0) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3)))) → False)) → False) → (((∀ n4 : Nat, ((((n3 * n3) * n4) = n2) → False)) → False) → False))) → (((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3)))) → False)) → False) → (((∀ n4 : Nat, ((((n3 * n3) * n4) = n0) → False)) → False) → False))) → ((n1 = (Nat.succ 0)) → False)) → False)) → (((((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3)))) → False)) → False) → (((∀ n4 : Nat, ((((n3 * n3) * n4) = n0) → False)) → False) → False))) → ((n1 = (Nat.succ 0)) → False)) → False) → (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3)))) → False)) → False) → (((∀ n4 : Nat, ((((n3 * n3) * n4) = n2) → False)) → False) → False)))) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((n1 * n1) * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((((∀ n3 : Nat, ((((n2 * n2) * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 + n3) = n1) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((n10 = 0) → (n9 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n10) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n10) → False)) → False) → ((((n10 * n9) + n12) = n11) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n12 : Nat, (((n10 * n12) = n11) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ (n10 * n8)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n10 * n8))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (n5 = n6))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + (n8 * n7))) → False)) → False) → False)) → False))))))) → (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n6) * n3))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False)))))))))))))) → ((((∀ n0 : Nat, ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) * n2) = n0) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) = n0) → False)) → False) → False) → (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (n1 * n1)) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((((∀ n2 : Nat, (((n0 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n5) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5)))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((n5 * n7) = n6) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n8)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n9 * n8))) → False)) → False) → False)) → False))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = n8) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n8) → False)) → False) → (((n9 = (Nat.succ 0)) → False) → (n9 = n8)))) → False)) → False))))) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n7) * n3))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → (((n0 * n1) = (n0 * n2)) → (n1 = n2)))))) → (((((∀ n0 : Nat, ((((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n0 : Nat, (((∀ n1 : Nat, (((n0 * n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = (n0 + (Nat.succ 0)))) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) * n3) + n1) = (n0 + (Nat.succ 0))) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = n0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) * n3) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((n1 + n2) = (Nat.succ 0))))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))))))))) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → False) → (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0))))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → ((∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → False)))) → (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → False))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n2) = n1)) → ((∃ n2 : Nat, (n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))) → ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → (((∃ n2 : Nat, ((n1 * n2) = n0)) → False) → (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (n1 + (Nat.succ (Nat.succ 0))))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n1)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1))))) → (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n3)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3))))) → (((n1 * n2) = n0) → (((∃ n4 : Nat, ((n1 * n4) = n2)) → False) → ((∃ n4 : Nat, (((n3 * n3) * n4) = n0)) → (∃ n4 : Nat, (((n3 * n3) * n4) = n2))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → ((∃ n2 : Nat, (((Nat.succ n0) + n2) = (n1 * n1))) → ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, (((n2 * n2) * n3) = n0)) → False)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((n1 = (Nat.succ 0)) → False) → ((∃ n2 : Nat, (((n1 * n1) * n2) = n0)) → (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) ∧ (∃ n3 : Nat, (((n2 * n2) * n3) = n0)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n0 * n3) = n1)) → ((((n0 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) ∧ (((n0 * n2) + n3) = n1))))) → ((n0 * n2) = n1)))))) ∧ (((∃ n0 : Nat, (((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ (Nat.succ 0)))) ∧ (∀ n0 : Nat, ((∃ n1 : Nat, ((n0 * n1) = (Nat.succ (Nat.succ 0)))) → (((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ (Nat.succ 0))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) → (((∃ n2 : Nat, ((n0 * n2) = n1)) → (n0 = n1)) ∧ ((n0 = n1) → (∃ n2 : Nat, ((n0 * n2) = n1))))))))))))))))) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) → ((∃ n2 : Nat, (((n1 * n1) * n2) = n0)) → False))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, (((n2 * n2) * n3) = (n0 * n1))) → False))) → ((∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0))))) ∧ ((∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, (((n2 * n2) * n3) = n0)) → False))) ∧ (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, (((n2 * n2) * n3) = n1)) → False)))))) ∧ (((∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0))))) ∧ ((∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, (((n2 * n2) * n3) = n0)) → False))) ∧ (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, (((n2 * n2) * n3) = n1)) → False))))) → (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, (((n2 * n2) * n3) = (n0 * n1))) → False))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = (Nat.succ 0)) → False) → (((n1 = 0) → False) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) → (((∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n3)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3))))) → ((∃ n4 : Nat, (((n3 * n3) * n4) = n2)) → False))) → ((∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n3)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3))))) → ((∃ n4 : Nat, (((n3 * n3) * n4) = n0)) → False))) ∧ (n1 = (Nat.succ 0)))) ∧ (((∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n3)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3))))) → ((∃ n4 : Nat, (((n3 * n3) * n4) = n0)) → False))) ∧ (n1 = (Nat.succ 0))) → (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n3)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3))))) → ((∃ n4 : Nat, (((n3 * n3) * n4) = n2)) → False))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((n1 * n1) * n2) = n0)) → (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) ∧ ((∃ n3 : Nat, (((n2 * n2) * n3) = n0)) ∧ (∃ n3 : Nat, ((n2 + n3) = n1))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))))))))))) ∧ (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → (∃ n10 : Nat, (∃ n11 : Nat, ((((n10 = 0) → (n9 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n10)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n10)) ∧ (((n10 * n9) + n12) = n11))))) ∧ ((∃ n12 : Nat, ((n10 * n12) = n11)) ∧ (((∃ n12 : Nat, (((Nat.succ (n10 * n8)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n10 * n8))))) ∧ ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n11))))))))))))))) → (n5 = n6))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + (n8 * n7))))))))))) → (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n6) * n3))) + n7)))) → (∃ n8 : Nat, ((n7 * n8) = n5))))))))))))))) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → False) → (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0))))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0)))) ∧ ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → (((∃ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) * n2) = n0)) → False) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) * n2) = n0)) → False) → (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n0) + n2) = (n1 * n1))) → ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ ((∃ n2 : Nat, ((n0 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n5)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n5)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5))))) → (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → ((∃ n7 : Nat, ((n5 * n7) = n6)) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n8)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n9 * n8))))))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = n8)) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n8)) → (((n9 = (Nat.succ 0)) → False) → (n9 = n8))))))))) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n4)) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n7) * n3))) + n5))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (((n0 * n1) = (n0 * n2)) → (n1 = n2)))))) ∧ ((∃ n0 : Nat, (((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ (Nat.succ 0)))) ∧ (∀ n0 : Nat, ((∃ n1 : Nat, ((n0 * n1) = (Nat.succ (Nat.succ 0)))) → (((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ (Nat.succ 0))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = (n0 + (Nat.succ 0)))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n3 : Nat, ((((Nat.succ (Nat.succ 0)) * n3) + n1) = (n0 + (Nat.succ 0))))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n3 : Nat, ((((Nat.succ (Nat.succ 0)) * n3) + n2) = n0))))) → ((n1 + n2) = (Nat.succ 0))))))))) :=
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
