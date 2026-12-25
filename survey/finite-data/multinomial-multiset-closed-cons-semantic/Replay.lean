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
+ 84 2
* 83 6
s 86
= 85 87
imp 88 10
all 89
imp 90 10
* 2 87
+ 92 83
= 14 93
imp 94 10
all 95
imp 96 10
imp 97 10
imp 91 98
imp 99 10
* 24 6
s 101
+ 102 2
s 24
* 104 0
s 105
= 103 106
imp 107 10
all 108
imp 109 10
* 2 106
+ 111 101
= 4 112
imp 113 10
all 114
imp 115 10
imp 116 10
imp 110 117
imp 118 10
imp 64 119
imp 30 120
all 121
all 122
imp 23 10
imp 123 124
imp 125 10
imp 126 10
imp 100 127
imp 128 10
imp 129 10
all 130
imp 131 10
imp 132 10
all 133
imp 134 10
imp 135 10
all 136
imp 137 10
all 138
+ 83 2
v n10
* 83 141
s 142
= 140 143
imp 144 10
all 145
imp 146 10
v n11
* 2 143
+ 149 82
= 148 150
imp 151 10
all 152
imp 153 10
imp 154 10
imp 147 155
imp 156 10
* 83 40
s 158
= 85 159
imp 160 10
all 161
imp 162 10
v n9
* 2 159
+ 165 83
= 164 166
imp 167 10
all 168
imp 169 10
imp 170 10
imp 163 171
imp 172 10
* 83 26
s 174
= 85 175
imp 176 10
all 177
imp 178 10
* 2 175
+ 180 83
= 33 181
imp 182 10
all 183
imp 184 10
imp 185 10
imp 179 186
imp 187 10
+ 5 2
v n5
s 190
* 191 141
s 192
= 189 193
imp 194 10
all 195
imp 196 10
* 2 193
+ 198 4
= 148 199
imp 200 10
all 201
imp 202 10
imp 203 10
imp 197 204
imp 205 10
* 191 40
s 207
= 3 208
imp 209 10
all 210
imp 211 10
* 2 208
+ 213 0
= 164 214
imp 215 10
all 216
imp 217 10
imp 218 10
imp 212 219
imp 220 10
* 191 26
s 222
= 25 223
imp 224 10
all 225
imp 226 10
* 2 223
+ 228 14
= 33 229
imp 230 10
all 231
imp 232 10
imp 233 10
imp 227 234
imp 235 10
= 25 40
imp 237 10
all 238
imp 239 10
imp 240 120
all 241
all 242
s 26
* 244 6
s 245
= 3 246
imp 247 10
all 248
imp 249 10
* 2 246
+ 251 0
= 14 252
imp 253 10
all 254
imp 255 10
imp 256 10
imp 250 257
imp 258 10
imp 259 10
imp 243 260
imp 261 10
imp 262 10
imp 100 263
imp 264 10
imp 265 10
all 266
imp 267 10
imp 268 10
all 269
imp 270 10
s 33
+ 272 2
v n12
= 273 274
imp 275 10
all 276
imp 277 10
+ 244 2
v n19
* 272 280
s 281
= 279 282
imp 283 10
all 284
imp 285 10
v n20
* 2 282
+ 288 26
= 287 289
imp 290 10
all 291
imp 292 10
imp 293 10
imp 286 294
imp 295 10
+ 191 2
v n17
* 272 298
s 299
= 297 300
imp 301 10
all 302
imp 303 10
v n18
* 2 300
+ 306 190
= 305 307
imp 308 10
all 309
imp 310 10
imp 311 10
imp 304 312
imp 313 10
v n15
* 272 315
s 316
= 189 317
imp 318 10
all 319
imp 320 10
v n16
* 2 317
+ 323 4
= 322 324
imp 325 10
all 326
imp 327 10
imp 328 10
imp 321 329
imp 330 10
v n13
* 272 332
s 333
= 3 334
imp 335 10
all 336
imp 337 10
v n14
* 2 334
+ 340 0
= 339 341
imp 342 10
all 343
imp 344 10
imp 345 10
imp 338 346
imp 347 10
= 25 141
imp 349 10
all 350
imp 351 10
imp 352 120
all 353
all 354
s 40
* 356 6
s 357
= 189 358
imp 359 10
all 360
imp 361 10
* 2 358
+ 363 4
= 14 364
imp 365 10
all 366
imp 367 10
imp 368 10
imp 362 369
imp 370 10
imp 371 10
imp 355 372
imp 373 10
imp 374 10
imp 100 375
imp 376 10
imp 377 10
all 378
imp 379 10
imp 380 10
all 381
imp 382 10
+ 190 26
s 384
+ 385 2
= 386 26
imp 387 10
all 388
imp 389 10
= 2 82
imp 390 391
+ 26 2
= 393 384
imp 394 10
all 395
imp 396 10
+ 164 0
+ 40 164
= 398 399
+ 332 339
= 25 401
imp 402 10
all 403
imp 404 10
imp 405 120
all 406
all 407
+ 148 274
s 409
* 410 6
s 411
= 297 412
imp 413 10
all 414
imp 415 10
* 2 412
+ 417 190
= 14 418
imp 419 10
all 420
imp 421 10
imp 422 10
imp 416 423
imp 424 10
imp 425 10
imp 408 426
imp 427 10
imp 428 10
imp 100 429
imp 430 10
imp 431 10
all 432
imp 433 10
imp 434 10
all 435
imp 436 10
= 25 339
imp 438 10
all 439
imp 440 10
imp 441 120
all 442
all 443
s 274
* 445 6
s 446
= 189 447
imp 448 10
all 449
imp 450 10
* 2 447
+ 452 4
= 14 453
imp 454 10
all 455
imp 456 10
imp 457 10
imp 451 458
imp 459 10
imp 460 10
imp 444 461
imp 462 10
imp 463 10
imp 100 464
imp 465 10
imp 466 10
all 467
imp 468 10
imp 469 10
all 470
imp 471 10
* 6 2
* 473 4
= 474 14
imp 475 10
imp 271 476
imp 477 10
imp 478 10
imp 472 479
imp 480 10
imp 481 10
imp 437 482
imp 483 10
imp 484 10
imp 400 485
imp 486 10
imp 487 10
all 488
imp 489 10
imp 490 10
all 491
imp 492 10
imp 493 10
all 494
imp 495 10
imp 496 10
all 497
imp 498 10
imp 397 499
imp 500 10
imp 392 501
imp 502 10
s 272
* 504 298
s 505
= 386 506
imp 507 10
all 508
imp 509 10
* 2 506
+ 511 384
= 305 512
imp 513 10
all 514
imp 515 10
imp 516 10
imp 510 517
imp 518 10
* 14 4
s 520
+ 521 2
* 504 315
s 523
= 522 524
imp 525 10
all 526
imp 527 10
* 2 524
+ 529 520
= 322 530
imp 531 10
all 532
imp 533 10
imp 534 10
imp 528 535
imp 536 10
* 6 0
s 538
+ 539 2
* 504 332
s 541
= 540 542
imp 543 10
all 544
imp 545 10
* 2 542
+ 547 538
= 339 548
imp 549 10
all 550
imp 551 10
imp 552 10
imp 546 553
imp 554 10
imp 555 10
imp 537 556
imp 557 10
imp 558 10
imp 519 559
imp 560 10
imp 503 561
imp 383 562
imp 348 563
imp 331 564
imp 314 565
imp 296 566
imp 278 567
all 568
all 569
all 570
all 571
all 572
all 573
all 574
* 14 6
= 576 2
imp 575 577
imp 271 578
imp 236 579
imp 221 580
imp 206 581
imp 188 582
imp 173 583
imp 157 584
all 585
all 586
all 587
all 588
all 589
all 590
all 591
all 592
all 593
all 594
all 595
all 596
all 597
= 3 14
imp 599 10
all 600
imp 601 10
imp 602 391
+ 14 2
= 604 0
imp 605 10
all 606
imp 607 10
+ 190 0
= 609 26
= 25 148
imp 611 10
all 612
imp 613 10
imp 614 120
all 615
all 616
s 164
* 618 6
s 619
= 297 620
imp 621 10
all 622
imp 623 10
* 2 620
+ 625 190
= 14 626
imp 627 10
all 628
imp 629 10
imp 630 10
imp 624 631
imp 632 10
imp 633 10
imp 617 634
imp 635 10
imp 636 10
imp 100 637
imp 638 10
imp 639 10
all 640
imp 641 10
imp 642 10
all 643
imp 644 10
imp 383 479
imp 646 10
imp 647 10
imp 645 648
imp 649 10
imp 650 10
imp 610 651
imp 652 10
imp 653 10
all 654
imp 655 10
imp 656 10
all 657
imp 658 10
imp 659 10
all 660
imp 661 10
imp 662 10
all 663
imp 664 10
imp 608 665
imp 666 10
imp 603 667
imp 668 10
imp 669 10
all 670
imp 671 10
all 672
all 673
+ 26 190
s 675
+ 676 2
= 677 190
imp 678 10
all 679
imp 680 10
= 0 82
imp 681 682
+ 190 2
= 684 675
imp 685 10
all 686
imp 687 10
+ 40 0
+ 164 40
= 689 690
+ 339 332
= 25 692
imp 693 10
all 694
imp 695 10
imp 696 120
all 697
all 698
+ 274 148
s 700
* 701 6
s 702
= 297 703
imp 704 10
all 705
imp 706 10
* 2 703
+ 708 190
= 14 709
imp 710 10
all 711
imp 712 10
imp 713 10
imp 707 714
imp 715 10
imp 716 10
imp 699 717
imp 718 10
imp 719 10
imp 100 720
imp 721 10
imp 722 10
all 723
imp 724 10
imp 725 10
all 726
imp 727 10
= 25 332
imp 729 10
all 730
imp 731 10
imp 732 120
all 733
all 734
s 148
* 736 6
s 737
= 189 738
imp 739 10
all 740
imp 741 10
* 2 738
+ 743 4
= 14 744
imp 745 10
all 746
imp 747 10
imp 748 10
imp 742 749
imp 750 10
imp 751 10
imp 735 752
imp 753 10
imp 754 10
imp 100 755
imp 756 10
imp 757 10
all 758
imp 759 10
imp 760 10
all 761
imp 762 10
* 473 33
= 764 14
imp 765 10
imp 271 766
imp 767 10
imp 768 10
imp 763 769
imp 770 10
imp 771 10
imp 728 772
imp 773 10
imp 774 10
imp 691 775
imp 776 10
imp 777 10
all 778
imp 779 10
imp 780 10
all 781
imp 782 10
imp 783 10
all 784
imp 785 10
imp 786 10
all 787
imp 788 10
imp 688 789
imp 790 10
imp 683 791
imp 792 10
= 297 358
imp 794 10
all 795
imp 796 10
+ 363 190
= 14 798
imp 799 10
all 800
imp 801 10
imp 802 10
imp 797 803
imp 804 10
imp 805 10
imp 355 806
imp 807 10
imp 808 10
imp 100 809
imp 810 10
imp 811 10
all 812
imp 813 10
imp 814 10
all 815
imp 816 10
= 25 164
imp 818 10
all 819
imp 820 10
imp 821 120
all 822
all 823
* 272 6
s 825
= 189 826
imp 827 10
all 828
imp 829 10
* 2 826
+ 831 4
= 14 832
imp 833 10
all 834
imp 835 10
imp 836 10
imp 830 837
imp 838 10
imp 839 10
imp 824 840
imp 841 10
imp 842 10
imp 100 843
imp 844 10
imp 845 10
all 846
imp 847 10
imp 848 10
all 849
imp 850 10
+ 141 164
= 25 852
imp 853 10
all 854
imp 855 10
imp 856 120
all 857
all 858
+ 40 33
s 860
* 861 6
s 862
= 3 863
imp 864 10
all 865
imp 866 10
* 2 863
+ 868 0
= 14 869
imp 870 10
all 871
imp 872 10
imp 873 10
imp 867 874
imp 875 10
imp 876 10
imp 859 877
imp 878 10
imp 879 10
imp 100 880
imp 881 10
imp 882 10
all 883
imp 884 10
imp 885 10
all 886
imp 887 10
* 0 14
* 889 6
= 890 2
imp 888 891
imp 851 892
imp 817 893
imp 793 894
all 895
all 896
all 897
all 898
all 899
all 900
+ 6 2
= 902 14
imp 903 10
all 904
imp 905 10
+ 356 2
= 907 33
imp 908 10
all 909
imp 910 10
= 190 82
imp 911 912
+ 33 2
= 914 40
imp 915 10
all 916
imp 917 10
+ 141 0
= 919 148
= 25 322
imp 921 10
all 922
imp 923 10
imp 924 120
all 925
all 926
s 339
* 928 6
s 929
= 297 930
imp 931 10
all 932
imp 933 10
* 2 930
+ 935 190
= 14 936
imp 937 10
all 938
imp 939 10
imp 940 10
imp 934 941
imp 942 10
imp 943 10
imp 927 944
imp 945 10
imp 946 10
imp 100 947
imp 948 10
imp 949 10
all 950
imp 951 10
imp 952 10
all 953
imp 954 10
= 25 315
imp 956 10
all 957
imp 958 10
imp 959 120
all 960
all 961
s 332
* 963 6
s 964
= 189 965
imp 966 10
all 967
imp 968 10
* 2 965
+ 970 4
= 14 971
imp 972 10
all 973
imp 974 10
imp 975 10
imp 969 976
imp 977 10
imp 978 10
imp 962 979
imp 980 10
imp 981 10
imp 100 982
imp 983 10
imp 984 10
all 985
imp 986 10
imp 987 10
all 988
imp 989 10
* 473 164
= 991 14
imp 992 10
imp 271 993
imp 994 10
imp 995 10
imp 990 996
imp 997 10
imp 998 10
imp 955 999
imp 1000 10
imp 1001 10
imp 920 1002
imp 1003 10
imp 1004 10
all 1005
imp 1006 10
imp 1007 10
all 1008
imp 1009 10
imp 1010 10
all 1011
imp 1012 10
imp 1013 10
all 1014
imp 1015 10
imp 918 1016
imp 1017 10
imp 913 1018
imp 1019 10
= 25 274
imp 1021 10
all 1022
imp 1023 10
imp 1024 120
all 1025
all 1026
s 141
* 1028 6
s 1029
= 273 1030
imp 1031 10
all 1032
imp 1033 10
* 2 1030
+ 1035 33
= 14 1036
imp 1037 10
all 1038
imp 1039 10
imp 1040 10
imp 1034 1041
imp 1042 10
imp 1043 10
imp 1027 1044
imp 1045 10
imp 1046 10
imp 100 1047
imp 1048 10
imp 1049 10
all 1050
imp 1051 10
imp 1052 10
all 1053
imp 1054 10
= 279 620
imp 1056 10
all 1057
imp 1058 10
+ 625 26
= 14 1060
imp 1061 10
all 1062
imp 1063 10
imp 1064 10
imp 1059 1065
imp 1066 10
imp 1067 10
imp 617 1068
imp 1069 10
imp 1070 10
imp 100 1071
imp 1072 10
imp 1073 10
all 1074
imp 1075 10
imp 1076 10
all 1077
imp 1078 10
+ 26 14
= 1080 33
imp 918 1081
+ 40 2
= 1083 33
imp 1084 10
all 1085
imp 1086 10
= 14 82
imp 1087 1088
imp 1089 10
imp 1082 1090
imp 1091 10
= 25 33
imp 1093 10
all 1094
imp 1095 10
imp 1096 120
all 1097
all 1098
* 191 6
s 1100
= 189 1101
imp 1102 10
all 1103
imp 1104 10
* 2 1101
+ 1106 4
= 14 1107
imp 1108 10
all 1109
imp 1110 10
imp 1111 10
imp 1105 1112
imp 1113 10
imp 1114 10
imp 1099 1115
imp 1116 10
imp 1117 10
imp 100 1118
imp 1119 10
imp 1120 10
all 1121
imp 1122 10
imp 1123 10
all 1124
imp 1125 10
* 0 6
= 1127 82
imp 1128 391
* 4 14
= 140 1130
imp 1131 10
all 1132
imp 1133 10
* 190 0
= 32 1135
imp 1136 10
all 1137
imp 1138 10
* 1130 6
+ 1140 2
= 1141 190
imp 1142 10
imp 1139 1143
imp 1144 10
imp 1145 10
all 1146
imp 1147 10
imp 1134 1148
imp 1149 10
imp 1129 1150
imp 1151 10
= 190 2
imp 1152 1153
imp 1126 1154
imp 1092 1155
imp 1079 1156
imp 1055 1157
imp 1020 1158
all 1159
all 1160
all 1161
all 1162
all 1163
all 1164
imp 906 1165
all 1166
all 1167
* 83 305
s 1169
= 140 1170
imp 1171 10
all 1172
imp 1173 10
* 2 1170
+ 1175 82
= 280 1176
imp 1177 10
all 1178
imp 1179 10
imp 1180 10
imp 1174 1181
imp 1182 10
* 83 322
s 1184
= 85 1185
imp 1186 10
all 1187
imp 1188 10
* 2 1185
+ 1190 83
= 298 1191
imp 1192 10
all 1193
imp 1194 10
imp 1195 10
imp 1189 1196
imp 1197 10
* 83 339
s 1199
= 85 1200
imp 1201 10
all 1202
imp 1203 10
* 2 1200
+ 1205 83
= 315 1206
imp 1207 10
all 1208
imp 1209 10
imp 1210 10
imp 1204 1211
imp 1212 10
s 287
= 273 1214
imp 1215 10
all 1216
imp 1217 10
v n27
* 272 1219
s 1220
= 279 1221
imp 1222 10
all 1223
imp 1224 10
v n28
* 2 1221
+ 1227 26
= 1226 1228
imp 1229 10
all 1230
imp 1231 10
imp 1232 10
imp 1225 1233
imp 1234 10
v n25
* 272 1236
s 1237
= 297 1238
imp 1239 10
all 1240
imp 1241 10
v n26
* 2 1238
+ 1244 190
= 1243 1245
imp 1246 10
all 1247
imp 1248 10
imp 1249 10
imp 1242 1250
imp 1251 10
v n23
* 272 1253
s 1254
= 189 1255
imp 1256 10
all 1257
imp 1258 10
v n24
* 2 1255
+ 1261 4
= 1260 1262
imp 1263 10
all 1264
imp 1265 10
imp 1266 10
imp 1259 1267
imp 1268 10
v n21
* 272 1270
s 1271
= 3 1272
imp 1273 10
all 1274
imp 1275 10
v n22
* 2 1272
+ 1278 0
= 1277 1279
imp 1280 10
all 1281
imp 1282 10
imp 1283 10
imp 1276 1284
imp 1285 10
* 504 1236
s 1287
= 386 1288
imp 1289 10
all 1290
imp 1291 10
* 2 1288
+ 1293 384
= 1243 1294
imp 1295 10
all 1296
imp 1297 10
imp 1298 10
imp 1292 1299
imp 1300 10
* 504 1253
s 1302
= 522 1303
imp 1304 10
all 1305
imp 1306 10
* 2 1303
+ 1308 520
= 1260 1309
imp 1310 10
all 1311
imp 1312 10
imp 1313 10
imp 1307 1314
imp 1315 10
* 504 1270
s 1317
= 540 1318
imp 1319 10
all 1320
imp 1321 10
* 2 1318
+ 1323 538
= 1277 1324
imp 1325 10
all 1326
imp 1327 10
imp 1328 10
imp 1322 1329
imp 1330 10
imp 1331 10
imp 1316 1332
imp 1333 10
imp 1334 10
imp 1301 1335
imp 1336 10
imp 503 1337
imp 383 1338
imp 1286 1339
imp 1269 1340
imp 1252 1341
imp 1235 1342
imp 1218 1343
all 1344
all 1345
all 1346
all 1347
all 1348
all 1349
all 1350
+ 445 2
* 963 287
s 1353
= 1352 1354
imp 1355 10
all 1356
imp 1357 10
* 2 1354
+ 1359 274
= 1270 1360
imp 1361 10
all 1362
imp 1363 10
imp 1364 10
imp 1358 1365
imp 1366 10
+ 736 2
* 963 305
s 1369
= 1368 1370
imp 1371 10
all 1372
imp 1373 10
* 2 1370
+ 1375 148
= 280 1376
imp 1377 10
all 1378
imp 1379 10
imp 1380 10
imp 1374 1381
imp 1382 10
+ 1028 2
* 963 322
s 1385
= 1384 1386
imp 1387 10
all 1388
imp 1389 10
* 2 1386
+ 1391 141
= 298 1392
imp 1393 10
all 1394
imp 1395 10
imp 1396 10
imp 1390 1397
imp 1398 10
+ 618 2
* 963 339
s 1401
= 1400 1402
imp 1403 10
all 1404
imp 1405 10
* 2 1402
+ 1407 164
= 315 1408
imp 1409 10
all 1410
imp 1411 10
imp 1412 10
imp 1406 1413
imp 1414 10
s 963
* 1416 305
s 1417
= 907 1418
imp 1419 10
all 1420
imp 1421 10
* 2 1418
+ 1423 40
= 280 1424
imp 1425 10
all 1426
imp 1427 10
imp 1428 10
imp 1422 1429
imp 1430 10
* 1416 322
s 1432
= 273 1433
imp 1434 10
all 1435
imp 1436 10
* 2 1433
+ 1438 33
= 298 1439
imp 1440 10
all 1441
imp 1442 10
imp 1443 10
imp 1437 1444
imp 1445 10
* 1416 339
s 1447
= 279 1448
imp 1449 10
all 1450
imp 1451 10
* 2 1448
+ 1453 26
= 315 1454
imp 1455 10
all 1456
imp 1457 10
imp 1458 10
imp 1452 1459
imp 1460 10
= 273 965
imp 1462 10
all 1463
imp 1464 10
+ 970 33
= 14 1466
imp 1467 10
all 1468
imp 1469 10
imp 1470 10
imp 1465 1471
imp 1472 10
imp 1473 10
imp 962 1474
imp 1475 10
imp 1476 10
imp 100 1477
imp 1478 10
imp 1479 10
all 1480
imp 1481 10
imp 1482 10
all 1483
imp 1484 10
= 279 1030
imp 1486 10
all 1487
imp 1488 10
+ 1035 26
= 14 1490
imp 1491 10
all 1492
imp 1493 10
imp 1494 10
imp 1489 1495
imp 1496 10
imp 1497 10
imp 1027 1498
imp 1499 10
imp 1500 10
imp 100 1501
imp 1502 10
imp 1503 10
all 1504
imp 1505 10
imp 1506 10
all 1507
imp 1508 10
= 164 82
imp 1510 1088
= 140 141
imp 1512 10
all 1513
imp 1514 10
= 32 148
imp 1516 10
all 1517
imp 1518 10
* 141 0
+ 1520 2
= 1521 190
imp 1522 10
imp 1519 1523
imp 1524 10
imp 1525 10
all 1526
imp 1527 10
imp 1515 1528
imp 1529 10
imp 1511 1530
imp 1531 10
= 26 82
= 6 82
imp 1533 1534
= 140 33
imp 1536 10
all 1537
imp 1538 10
= 32 40
imp 1540 10
all 1541
imp 1542 10
* 33 14
+ 1544 2
= 1545 4
imp 1546 10
imp 1543 1547
imp 1548 10
imp 1549 10
all 1550
imp 1551 10
imp 1539 1552
imp 1553 10
imp 1535 1554
imp 1555 10
+ 410 2
= 1557 274
imp 1558 10
all 1559
imp 1560 10
imp 1561 391
+ 274 2
= 1563 409
imp 1564 10
all 1565
imp 1566 10
+ 315 0
+ 339 315
= 1568 1569
+ 280 287
= 25 1571
imp 1572 10
all 1573
imp 1574 10
imp 1575 120
all 1576
all 1577
+ 298 305
s 1579
* 1580 6
s 1581
= 297 1582
imp 1583 10
all 1584
imp 1585 10
* 2 1582
+ 1587 190
= 14 1588
imp 1589 10
all 1590
imp 1591 10
imp 1592 10
imp 1586 1593
imp 1594 10
imp 1595 10
imp 1578 1596
imp 1597 10
imp 1598 10
imp 100 1599
imp 1600 10
imp 1601 10
all 1602
imp 1603 10
imp 1604 10
all 1605
imp 1606 10
= 25 287
imp 1608 10
all 1609
imp 1610 10
imp 1611 120
all 1612
all 1613
s 305
* 1615 6
s 1616
= 189 1617
imp 1618 10
all 1619
imp 1620 10
* 2 1617
+ 1622 4
= 14 1623
imp 1624 10
all 1625
imp 1626 10
imp 1627 10
imp 1621 1628
imp 1629 10
imp 1630 10
imp 1614 1631
imp 1632 10
imp 1633 10
imp 100 1634
imp 1635 10
imp 1636 10
all 1637
imp 1638 10
imp 1639 10
all 1640
imp 1641 10
imp 1642 479
imp 1643 10
imp 1644 10
imp 1607 1645
imp 1646 10
imp 1647 10
imp 1570 1648
imp 1649 10
imp 1650 10
all 1651
imp 1652 10
imp 1653 10
all 1654
imp 1655 10
imp 1656 10
all 1657
imp 1658 10
imp 1659 10
all 1660
imp 1661 10
imp 1567 1662
imp 1663 10
imp 1562 1664
imp 1665 10
* 2 14
= 6 1667
imp 1666 1668
imp 1556 1669
imp 1532 1670
imp 1509 1671
imp 1485 1672
imp 1461 1673
imp 1446 1674
imp 1431 1675
imp 1415 1676
imp 1399 1677
imp 1383 1678
imp 1367 1679
imp 1351 1680
imp 1213 1681
imp 1198 1682
imp 1183 1683
all 1684
all 1685
all 1686
all 1687
all 1688
all 1689
all 1690
all 1691
all 1692
all 1693
all 1694
all 1695
all 1696
all 1697
all 1698
all 1699
all 1700
all 1701
all 1702
all 1703
all 1704
imp 1705 10
imp 1168 1706
imp 1707 10
imp 1708 10
imp 901 1709
imp 1710 10
imp 1711 10
imp 674 1712
imp 1713 10
imp 1714 10
imp 598 1715
imp 1716 10
imp 1717 10
imp 139 1718
imp 1719 10
imp 1720 10
imp 81 1721
imp 1722 10"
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
= 8 0
imp 216 191
all 217
all 218
* 17 193
* 5 193
= 220 221
imp 222 37
imp 117 223
all 224
all 225
all 226
all 223
all 228
all 229
+ 51 1
= 231 6
imp 232 89
all 233
imp 234 89
all 235
= 231 17
imp 237 89
all 238
imp 239 89
= 231 5
imp 241 89
all 242
imp 243 89
= 231 69
imp 245 89
all 246
imp 247 89
imp 244 248
imp 240 249
all 250
all 251
* 112 1
= 253 17
imp 254 89
all 255
imp 256 89
= 253 69
imp 258 89
all 259
imp 260 89
imp 257 261
all 262
all 263
all 264
imp 173 108
all 266
all 267
= 25 69
imp 269 89
all 270
imp 271 89
imp 244 272
all 273
all 274
= 8 112
imp 276 89
all 277
imp 278 89
= 59 17
imp 280 89
all 281
imp 282 89
imp 279 283
imp 244 284
all 285
imp 121 89
imp 286 287
imp 288 89
imp 289 89
imp 244 290
imp 291 89
imp 292 89
all 293
imp 294 89
all 295
all 296
s 112
= 7 298
imp 299 89
all 300
imp 301 89
* 298 1
+ 303 5
= 304 17
imp 305 89
all 306
imp 307 89
imp 308 89
imp 302 309
imp 310 89
imp 311 89
all 312
imp 313 89
all 314
all 315
* 168 112
s 317
= 7 318
imp 319 89
all 320
imp 321 89
* 318 1
+ 323 5
= 324 127
imp 325 89
all 326
imp 327 89
imp 328 89
imp 322 329
imp 330 89
* 1 318
+ 332 5
= 127 333
imp 334 89
all 335
imp 336 89
imp 337 89
imp 322 338
imp 339 89
imp 331 340
all 341
all 342
all 343
all 344
imp 340 89
all 346
imp 347 89
all 348
all 349
all 350
imp 244 197
all 352
* 5 5
* 5 354
s 355
= 58 356
imp 357 89
all 358
imp 359 89
imp 244 360
all 361
* 112 17
* 363 59
* 148 70
= 364 365
all 366
all 367
all 368
all 369
= 231 127
imp 371 89
all 372
imp 373 89
= 8 127
imp 375 89
all 376
imp 377 89
v n5
= 59 379
imp 380 89
all 381
imp 382 89
imp 378 383
imp 244 384
all 385
= 25 112
imp 387 89
all 388
imp 389 89
= 7 17
imp 391 89
all 392
imp 393 89
* 168 379
s 395
* 396 5
* 298 379
s 398
* 399 1
s 400
= 397 401
imp 402 89
all 403
imp 404 89
imp 405 89
all 406
imp 407 89
imp 394 408
imp 390 409
imp 386 410
imp 374 411
all 412
all 413
all 414
all 415
s 70
* 5 417
+ 418 1
* 17 419
s 420
s 69
* 422 417
= 421 423
all 424
all 425
all 426
= 59 112
imp 428 89
all 429
imp 430 89
imp 204 431
imp 244 432
all 433
= 7 112
imp 435 89
all 436
imp 437 89
* 6 127
s 439
* 440 1
* 298 127
s 442
* 443 17
s 444
= 441 445
imp 446 89
all 447
imp 448 89
imp 438 449
all 450
imp 451 89
all 452
imp 453 89
imp 434 454
imp 240 455
all 456
all 457
s 303
+ 363 5
* 459 460
+ 17 461
* 1 460
+ 463 17
* 464 298
+ 465 5
= 462 466
all 467
all 468
all 469
all 470
= 169 443
imp 472 89
all 473
imp 474 89
* 1 443
+ 476 17
= 379 477
imp 478 89
all 479
imp 480 89
imp 481 89
imp 475 482
imp 483 89
* 443 1
= 485 5
imp 486 89
all 487
imp 488 89
+ 379 5
= 490 477
imp 491 89
all 492
imp 493 89
imp 494 89
imp 475 495
imp 496 89
imp 489 497
imp 484 498
all 499
all 500
all 501
all 502
all 503
= 231 112
imp 505 89
all 506
imp 507 89
= 59 127
imp 509 89
all 510
imp 511 89
imp 279 512
imp 244 513
all 514
= 5 477
imp 516 89
all 517
imp 518 89
imp 519 89
imp 475 520
imp 521 89
= 169 379
imp 523 89
all 524
imp 525 89
v n6
* 168 527
s 528
= 7 529
imp 530 89
all 531
imp 532 89
v n7
* 1 529
+ 535 5
= 534 536
imp 537 89
all 538
imp 539 89
imp 540 89
imp 533 541
imp 542 89
= 112 536
imp 544 89
all 545
imp 546 89
imp 547 89
imp 533 548
imp 549 89
imp 543 550
imp 526 551
all 552
all 553
imp 554 89
imp 522 555
imp 556 89
imp 557 89
all 558
imp 559 89
imp 279 560
imp 515 561
imp 508 562
all 563
all 564
all 565
all 566
imp 340 378
all 568
all 569
all 570
all 571
imp 200 394
all 573
all 574
s 127
+ 576 1
s 379
= 577 578
imp 579 89
all 580
imp 581 89
* 576 5
+ 583 112
= 584 379
* 576 1
+ 586 17
= 587 379
imp 588 204
imp 585 589
imp 582 590
all 591
all 592
all 593
all 594
all 595
all 596
= 169 298
imp 598 89
all 599
imp 600 89
+ 303 17
= 602 127
imp 603 89
all 604
imp 605 89
imp 606 89
imp 601 607
imp 608 89
= 304 127
imp 610 89
all 611
imp 612 89
imp 613 89
imp 302 614
imp 615 89
imp 616 104
imp 609 617
all 618
all 619
all 620
all 621
imp 340 331
all 623
all 624
all 625
all 626
= 7 443
imp 628 89
all 629
imp 630 89
+ 476 5
= 379 632
imp 633 89
all 634
imp 635 89
imp 636 89
imp 631 637
imp 638 89
imp 639 104
imp 484 640
all 641
all 642
all 643
all 644
all 645
= 128 5
imp 647 89
all 648
imp 649 89
* 168 127
s 651
= 7 652
imp 653 89
all 654
imp 655 89
* 1 652
+ 657 5
= 112 658
imp 659 89
all 660
imp 661 89
imp 662 89
imp 656 663
imp 664 89
imp 543 665
imp 526 666
all 667
all 668
imp 669 89
all 670
imp 671 89
imp 650 672
imp 286 673
imp 244 674
all 675
all 676
all 677
all 678
+ 298 1
s 583
= 680 681
imp 682 89
all 683
imp 684 89
* 1 681
+ 686 112
= 17 687
imp 688 89
all 689
imp 690 89
imp 691 89
imp 685 692
imp 693 89
= 169 527
imp 695 89
all 696
imp 697 89
* 168 534
s 699
= 7 700
imp 701 89
all 702
imp 703 89
v n8
* 1 700
+ 706 5
= 705 707
imp 708 89
all 709
imp 710 89
imp 711 89
imp 704 712
imp 713 89
imp 714 340
imp 698 715
all 716
all 717
imp 718 89
imp 694 719
imp 720 89
imp 721 89
all 722
imp 723 89
imp 724 89
all 725
imp 726 89
all 727
all 728
all 729
all 730
s 51
+ 732 1
* 51 5
s 734
= 733 735
imp 736 89
all 737
imp 738 89
* 1 735
+ 740 51
= 17 741
imp 742 89
all 743
imp 744 89
imp 745 89
imp 739 746
imp 747 89
= 169 0
imp 749 89
all 750
imp 751 89
* 168 5
s 753
+ 754 1
s 168
* 756 112
s 757
= 755 758
imp 759 89
all 760
imp 761 89
* 1 758
+ 763 753
= 127 764
imp 765 89
all 766
imp 767 89
imp 768 89
imp 762 769
imp 770 89
imp 340 771
imp 752 772
all 773
all 774
imp 748 89
imp 775 776
imp 777 89
imp 778 89
imp 748 779
imp 780 89
imp 781 89
all 782
imp 783 89
imp 784 89
all 785
imp 786 89
* 168 705
s 788
= 7 789
imp 790 89
all 791
imp 792 89
v n9
* 1 789
+ 795 5
= 794 796
imp 797 89
all 798
imp 799 89
imp 800 89
imp 793 801
imp 802 89
imp 803 543
imp 526 804
all 805
all 806
= 169 112
imp 808 89
all 809
imp 810 89
= 379 658
imp 812 89
all 813
imp 814 89
imp 815 89
imp 656 816
imp 817 89
imp 818 543
imp 811 819
imp 807 820
all 821
all 822
all 823
all 824
all 825
all 826
all 827
imp 698 772
all 829
all 830
imp 694 89
imp 831 832
imp 833 89
imp 834 89
imp 748 835
imp 836 89
imp 837 89
all 838
imp 839 89
imp 840 89
all 841
imp 842 89
s 527
= 169 844
imp 845 89
all 846
imp 847 89
imp 848 772
all 849
all 850
* 576 112
s 852
+ 853 1
s 576
* 855 5
s 856
= 854 857
imp 858 89
all 859
imp 860 89
* 1 857
+ 862 852
= 17 863
imp 864 89
all 865
imp 866 89
imp 867 89
imp 861 868
imp 869 89
imp 870 89
imp 851 871
imp 872 89
imp 873 89
imp 748 874
imp 875 89
imp 876 89
all 877
imp 878 89
imp 879 89
all 880
imp 881 89
imp 843 882
all 883
all 884
imp 843 89
all 886
imp 887 89
all 888
= 680 735
imp 890 89
all 891
imp 892 89
+ 740 112
= 17 894
imp 895 89
all 896
imp 897 89
imp 898 89
imp 893 899
imp 900 89
imp 901 89
imp 775 902
imp 903 89
imp 904 89
imp 748 905
imp 906 89
imp 907 89
all 908
imp 909 89
imp 910 89
all 911
imp 912 89
= 1 51
imp 913 914
all 915
= 0 0
imp 186 917
+ 127 112
= 919 379
v n10
= 169 921
imp 922 89
all 923
imp 924 89
imp 925 772
all 926
all 927
+ 578 1
s 705
* 930 5
s 931
= 929 932
imp 933 89
all 934
imp 935 89
* 1 932
+ 937 379
= 17 938
imp 939 89
all 940
imp 941 89
imp 942 89
imp 936 943
imp 944 89
imp 945 89
imp 928 946
imp 947 89
imp 948 89
imp 748 949
imp 950 89
imp 951 89
all 952
imp 953 89
imp 954 89
all 955
imp 956 89
= 169 794
imp 958 89
all 959
imp 960 89
imp 961 772
all 962
all 963
s 534
* 965 5
s 966
= 577 967
imp 968 89
all 969
imp 970 89
* 1 967
+ 972 127
= 17 973
imp 974 89
all 975
imp 976 89
imp 977 89
imp 971 978
imp 979 89
imp 980 89
imp 964 981
imp 982 89
imp 983 89
imp 748 984
imp 985 89
imp 986 89
all 987
imp 988 89
imp 989 89
all 990
imp 991 89
= 169 705
imp 993 89
all 994
imp 995 89
imp 996 772
all 997
all 998
* 844 5
s 1000
= 680 1001
imp 1002 89
all 1003
imp 1004 89
* 1 1001
+ 1006 112
= 17 1007
imp 1008 89
all 1009
imp 1010 89
imp 1011 89
imp 1005 1012
imp 1013 89
imp 1014 89
imp 999 1015
imp 1016 89
imp 1017 89
imp 748 1018
imp 1019 89
imp 1020 89
all 1021
imp 1022 89
imp 1023 89
all 1024
imp 1025 89
* 59 0
= 1027 17
imp 1028 89
imp 1026 1029
imp 1030 89
imp 1031 89
imp 992 1032
imp 1033 89
imp 1034 89
imp 957 1035
imp 1036 89
imp 1037 89
imp 920 1038
imp 1039 89
imp 1040 89
all 1041
imp 1042 89
imp 1043 89
all 1044
imp 1045 89
imp 1046 89
all 1047
imp 1048 89
imp 1049 89
all 1050
imp 1051 89
imp 204 1052
imp 1053 89
imp 918 1054
imp 1055 89
imp 186 1056
all 1057
all 1058
+ 379 112
= 1060 527
v n11
= 169 1062
imp 1063 89
all 1064
imp 1065 89
imp 1066 772
all 1067
all 1068
s 794
* 1070 5
s 1071
= 929 1072
imp 1073 89
all 1074
imp 1075 89
* 1 1072
+ 1077 379
= 17 1078
imp 1079 89
all 1080
imp 1081 89
imp 1082 89
imp 1076 1083
imp 1084 89
imp 1085 89
imp 1069 1086
imp 1087 89
imp 1088 89
imp 748 1089
imp 1090 89
imp 1091 89
all 1092
imp 1093 89
imp 1094 89
all 1095
imp 1096 89
= 577 932
imp 1098 89
all 1099
imp 1100 89
+ 937 127
= 17 1102
imp 1103 89
all 1104
imp 1105 89
imp 1106 89
imp 1101 1107
imp 1108 89
imp 1109 89
imp 928 1110
imp 1111 89
imp 1112 89
imp 748 1113
imp 1114 89
imp 1115 89
all 1116
imp 1117 89
imp 1118 89
all 1119
imp 1120 89
* 59 127
= 1122 17
+ 965 1
= 1124 527
imp 1125 89
all 1126
imp 1127 89
= 127 0
imp 1128 1129
+ 527 1
= 1131 534
imp 1132 89
all 1133
imp 1134 89
+ 794 112
= 1136 921
v n15
= 169 1138
imp 1139 89
all 1140
imp 1141 89
imp 1142 772
all 1143
all 1144
v n13
s 1146
* 1147 5
s 1148
= 929 1149
imp 1150 89
all 1151
imp 1152 89
* 1 1149
+ 1154 379
= 17 1155
imp 1156 89
all 1157
imp 1158 89
imp 1159 89
imp 1153 1160
imp 1161 89
imp 1162 89
imp 1145 1163
imp 1164 89
imp 1165 89
imp 748 1166
imp 1167 89
imp 1168 89
all 1169
imp 1170 89
imp 1171 89
all 1172
imp 1173 89
v n14
= 169 1175
imp 1176 89
all 1177
imp 1178 89
imp 1179 772
all 1180
all 1181
v n12
s 1183
* 1184 5
s 1185
= 577 1186
imp 1187 89
all 1188
imp 1189 89
* 1 1186
+ 1191 127
= 17 1192
imp 1193 89
all 1194
imp 1195 89
imp 1196 89
imp 1190 1197
imp 1198 89
imp 1199 89
imp 1182 1200
imp 1201 89
imp 1202 89
imp 748 1203
imp 1204 89
imp 1205 89
all 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
* 59 705
= 1212 17
imp 1213 89
imp 1026 1214
imp 1215 89
imp 1216 89
imp 1211 1217
imp 1218 89
imp 1219 89
imp 1174 1220
imp 1221 89
imp 1222 89
imp 1137 1223
imp 1224 89
imp 1225 89
all 1226
imp 1227 89
imp 1228 89
all 1229
imp 1230 89
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
all 1235
imp 1236 89
imp 1135 1237
imp 1238 89
imp 1130 1239
imp 1240 89
imp 1123 1241
imp 1026 1242
imp 1121 1243
imp 1097 1244
imp 1061 1245
all 1246
all 1247
all 1248
all 1249
all 1250
all 1251
all 1252
= 7 0
imp 1254 89
all 1255
imp 1256 89
= 51 0
imp 1257 1258
+ 0 112
= 1260 127
= 929 967
imp 1262 89
all 1263
imp 1264 89
+ 972 379
= 17 1266
imp 1267 89
all 1268
imp 1269 89
imp 1270 89
imp 1265 1271
imp 1272 89
imp 1273 89
imp 964 1274
imp 1275 89
imp 1276 89
imp 748 1277
imp 1278 89
imp 1279 89
all 1280
imp 1281 89
imp 1282 89
all 1283
imp 1284 89
= 577 735
imp 1286 89
all 1287
imp 1288 89
+ 740 127
= 17 1290
imp 1291 89
all 1292
imp 1293 89
imp 1294 89
imp 1289 1295
imp 1296 89
imp 1297 89
imp 775 1298
imp 1299 89
imp 1300 89
imp 748 1301
imp 1302 89
imp 1303 89
all 1304
imp 1305 89
imp 1306 89
all 1307
imp 1308 89
* 59 51
= 1310 17
imp 1311 89
imp 1026 1312
imp 1313 89
imp 1314 89
imp 1309 1315
imp 1316 89
imp 1317 89
imp 1285 1318
imp 1319 89
imp 1320 89
imp 1261 1321
imp 1322 89
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
all 1327
imp 1328 89
imp 1329 89
all 1330
imp 1331 89
imp 1332 89
all 1333
imp 1334 89
imp 97 1335
imp 1336 89
imp 1259 1337
imp 1338 89
all 1339
imp 186 89
imp 1341 204
all 1342
all 1343
= 680 857
imp 1345 89
all 1346
imp 1347 89
+ 862 112
= 17 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
imp 1348 1354
imp 1355 89
imp 1356 89
imp 851 1357
imp 1358 89
imp 1359 89
imp 748 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
= 169 534
imp 1369 89
all 1370
imp 1371 89
imp 1372 772
all 1373
all 1374
* 578 5
s 1376
= 680 1377
imp 1378 89
all 1379
imp 1380 89
* 1 1377
+ 1382 112
= 17 1383
imp 1384 89
all 1385
imp 1386 89
imp 1387 89
imp 1381 1388
imp 1389 89
imp 1390 89
imp 1375 1391
imp 1392 89
imp 1393 89
imp 748 1394
imp 1395 89
imp 1396 89
all 1397
imp 1398 89
imp 1399 89
all 1400
imp 1401 89
* 168 1
= 5 1403
imp 1404 89
imp 1402 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
imp 1368 1410
all 1411
all 1412
= 577 1377
imp 1414 89
all 1415
imp 1416 89
+ 1382 127
= 17 1418
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
imp 1417 1423
imp 1424 89
imp 1425 89
imp 1375 1426
imp 1427 89
imp 1428 89
imp 748 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
imp 1402 104
imp 1437 1438
all 1439
all 1440
all 1441
imp 1026 1123
imp 1121 1443
imp 1097 1444
imp 1061 1445
imp 1241 1446
all 1447
all 1448
all 1449
all 1450
all 1451
all 1452
all 1453
+ 298 17
= 1455 127
= 929 127
imp 1457 89
all 1458
imp 1459 89
= 5 0
imp 1460 1461
= 128 379
imp 1463 89
all 1464
imp 1465 89
+ 534 112
= 1467 705
= 169 1146
imp 1469 89
all 1470
imp 1471 89
imp 1472 772
all 1473
all 1474
s 1062
* 1476 5
s 1477
= 929 1478
imp 1479 89
all 1480
imp 1481 89
* 1 1478
+ 1483 379
= 17 1484
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
imp 1482 1489
imp 1490 89
imp 1491 89
imp 1475 1492
imp 1493 89
imp 1494 89
imp 748 1495
imp 1496 89
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
= 169 1183
imp 1504 89
all 1505
imp 1506 89
imp 1507 772
all 1508
all 1509
s 921
* 1511 5
s 1512
= 577 1513
imp 1514 89
all 1515
imp 1516 89
* 1 1513
+ 1518 127
= 17 1519
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
imp 1517 1524
imp 1525 89
imp 1526 89
imp 1510 1527
imp 1528 89
imp 1529 89
imp 748 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
* 59 379
= 1539 17
imp 1540 89
imp 1026 1541
imp 1542 89
imp 1543 89
imp 1538 1544
imp 1545 89
imp 1546 89
imp 1503 1547
imp 1548 89
imp 1549 89
imp 1468 1550
imp 1551 89
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
all 1556
imp 1557 89
imp 1558 89
all 1559
imp 1560 89
imp 1561 89
all 1562
imp 1563 89
imp 1466 1564
imp 1565 89
imp 1462 1566
imp 1567 89
= 929 576
imp 1569 89
all 1570
imp 1571 89
imp 1572 191
= 577 379
imp 1574 89
all 1575
imp 1576 89
+ 965 112
= 1578 705
= 169 1184
imp 1580 89
all 1581
imp 1582 89
imp 1583 772
all 1584
all 1585
s 1511
* 1587 5
s 1588
= 577 1589
imp 1590 89
all 1591
imp 1592 89
* 1 1589
+ 1594 127
= 17 1595
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
imp 1593 1600
imp 1601 89
imp 1602 89
imp 1586 1603
imp 1604 89
imp 1605 89
imp 748 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
all 1612
imp 1613 89
imp 1123 89
imp 1026 1615
imp 1616 89
imp 1617 89
imp 1614 1618
imp 1619 89
imp 1620 89
imp 1503 1621
imp 1622 89
imp 1623 89
imp 1579 1624
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
imp 1577 1638
imp 1639 89
imp 1573 1640
imp 1641 89
s 578
+ 1643 1
= 1644 576
imp 1645 89
all 1646
imp 1647 89
imp 1648 216
= 1578 930
= 169 1147
imp 1651 89
all 1652
imp 1653 89
imp 1654 772
all 1655
all 1656
s 1476
* 1658 5
s 1659
= 929 1660
imp 1661 89
all 1662
imp 1663 89
* 1 1660
+ 1665 379
= 17 1666
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
imp 1664 1671
imp 1672 89
imp 1673 89
imp 1657 1674
imp 1675 89
imp 1676 89
imp 748 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
+ 379 127
* 59 1686
= 1687 17
imp 1688 89
imp 1026 1689
imp 1690 89
imp 1691 89
imp 1614 1692
imp 1693 89
imp 1694 89
imp 1685 1695
imp 1696 89
imp 1697 89
imp 1650 1698
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
all 1707
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
imp 582 1712
imp 1713 89
imp 1649 1714
imp 1715 89
imp 1642 1716
imp 1568 1717
imp 1456 1718
all 1719
all 1720
all 1721
all 1722
all 1723
imp 843 244
all 1725
all 1726
= 680 17
imp 1728 89
all 1729
imp 1730 89
imp 1731 191
imp 1121 1618
imp 1733 89
imp 1734 89
imp 1097 1735
imp 1736 89
imp 1737 89
imp 1061 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
all 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
all 1750
imp 1751 89
imp 390 1752
imp 1753 89
imp 1732 1754
imp 1755 89
imp 1756 191
imp 1731 1757
all 1758
all 1759
all 1760
= 577 112
imp 1762 89
all 1763
imp 1764 89
imp 1765 1461
= 113 127
imp 1767 89
all 1768
imp 1769 89
+ 527 112
= 1771 534
= 929 1513
imp 1773 89
all 1774
imp 1775 89
+ 1518 379
= 17 1777
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
imp 1776 1782
imp 1783 89
imp 1784 89
imp 1510 1785
imp 1786 89
imp 1787 89
imp 748 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
= 577 1072
imp 1797 89
all 1798
imp 1799 89
+ 1077 127
= 17 1801
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
imp 1800 1806
imp 1807 89
imp 1808 89
imp 1069 1809
imp 1810 89
imp 1811 89
imp 748 1812
imp 1813 89
imp 1814 89
all 1815
imp 1816 89
imp 1817 89
all 1818
imp 1819 89
imp 1820 1544
imp 1821 89
imp 1822 89
imp 1796 1823
imp 1824 89
imp 1825 89
imp 1772 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
all 1835
imp 1836 89
imp 1837 89
all 1838
imp 1839 89
imp 1770 1840
imp 1841 89
imp 1766 1842
imp 1843 89
imp 1765 191
imp 1820 1618
imp 1846 89
imp 1847 89
imp 1796 1848
imp 1849 89
imp 1850 89
imp 1772 1851
imp 1852 89
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
imp 1862 89
all 1863
imp 1864 89
imp 1770 1865
imp 1866 89
imp 1845 1867
imp 1868 89
imp 1869 104
imp 1844 1870
all 1871
all 1872
all 1873
all 1874
imp 180 1258
= 919 127
imp 992 1315
imp 1878 89
imp 1879 89
imp 1285 1880
imp 1881 89
imp 1882 89
imp 1877 1883
imp 1884 89
imp 1885 89
all 1886
imp 1887 89
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
imp 92 1897
imp 1898 89
imp 1876 1899
imp 1900 89
all 1901
= 577 298
imp 1903 89
all 1904
imp 1905 89
imp 1906 191
= 680 127
imp 1908 89
all 1909
imp 1910 89
+ 844 112
= 1912 534
= 169 1476
imp 1914 89
all 1915
imp 1916 89
imp 1917 772
all 1918
all 1919
s 1070
* 1921 5
s 1922
= 577 1923
imp 1924 89
all 1925
imp 1926 89
* 1 1923
+ 1928 127
= 17 1929
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
imp 1927 1934
imp 1935 89
imp 1936 89
imp 1920 1937
imp 1938 89
imp 1939 89
imp 748 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
imp 1948 1618
imp 1949 89
imp 1950 89
imp 1796 1951
imp 1952 89
imp 1953 89
imp 1913 1954
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
imp 1911 1968
imp 1969 89
imp 1907 1970
imp 1971 89
+ 855 1
= 1973 298
imp 1974 89
all 1975
imp 1976 89
imp 1977 216
= 680 576
imp 1979 89
all 1980
imp 1981 89
= 1912 965
= 929 1589
imp 1984 89
all 1985
imp 1986 89
+ 1594 379
= 17 1988
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
imp 1987 1993
imp 1994 89
imp 1995 89
imp 1586 1996
imp 1997 89
imp 1998 89
imp 748 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
imp 1948 1692
imp 2008 89
imp 2009 89
imp 2007 2010
imp 2011 89
imp 2012 89
imp 1983 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
imp 2021 89
all 2022
imp 2023 89
imp 2024 89
all 2025
imp 2026 89
imp 1982 2027
imp 2028 89
imp 1978 2029
imp 2030 89
imp 1972 2031
imp 1844 2032
all 2033
all 2034
all 2035
all 2036
imp 1756 89
all 2038
imp 2039 89
all 2040
all 2041
+ 527 379
s 2043
+ 2044 1
= 2045 379
imp 2046 89
all 2047
imp 2048 89
= 112 0
imp 2049 2050
+ 379 1
= 2052 2043
imp 2053 89
all 2054
imp 2055 89
+ 705 112
+ 794 705
= 2057 2058
+ 1175 1146
= 169 2060
imp 2061 89
all 2062
imp 2063 89
imp 2064 772
all 2065
all 2066
+ 1183 1062
s 2068
* 2069 5
s 2070
= 929 2071
imp 2072 89
all 2073
imp 2074 89
* 1 2071
+ 2076 379
= 17 2077
imp 2078 89
all 2079
imp 2080 89
imp 2081 89
imp 2075 2082
imp 2083 89
imp 2084 89
imp 2067 2085
imp 2086 89
imp 2087 89
imp 748 2088
imp 2089 89
imp 2090 89
all 2091
imp 2092 89
imp 2093 89
all 2094
imp 2095 89
= 577 1478
imp 2097 89
all 2098
imp 2099 89
+ 1483 127
= 17 2101
imp 2102 89
all 2103
imp 2104 89
imp 2105 89
imp 2100 2106
imp 2107 89
imp 2108 89
imp 1475 2109
imp 2110 89
imp 2111 89
imp 748 2112
imp 2113 89
imp 2114 89
all 2115
imp 2116 89
imp 2117 89
all 2118
imp 2119 89
* 59 534
= 2121 17
imp 2122 89
imp 1026 2123
imp 2124 89
imp 2125 89
imp 2120 2126
imp 2127 89
imp 2128 89
imp 2096 2129
imp 2130 89
imp 2131 89
imp 2059 2132
imp 2133 89
imp 2134 89
all 2135
imp 2136 89
imp 2137 89
all 2138
imp 2139 89
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
all 2144
imp 2145 89
imp 2056 2146
imp 2147 89
imp 2051 2148
imp 2149 89
+ 921 794
= 169 2151
imp 2152 89
all 2153
imp 2154 89
imp 2155 772
all 2156
all 2157
+ 705 534
s 2159
* 2160 5
s 2161
= 680 2162
imp 2163 89
all 2164
imp 2165 89
* 1 2162
+ 2167 112
= 17 2168
imp 2169 89
all 2170
imp 2171 89
imp 2172 89
imp 2166 2173
imp 2174 89
imp 2175 89
imp 2158 2176
imp 2177 89
imp 2178 89
imp 748 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
imp 2184 89
all 2185
imp 2186 89
* 363 5
= 2188 1
imp 2187 2189
imp 992 2190
imp 957 2191
imp 2150 2192
all 2193
all 2194
all 2195
all 2196
all 2197
all 2198
* 51 921
s 2200
= 231 2201
imp 2202 89
all 2203
imp 2204 89
* 1 2201
+ 2206 0
= 1062 2207
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
imp 2205 2212
imp 2213 89
* 51 705
s 2215
= 733 2216
imp 2217 89
all 2218
imp 2219 89
* 1 2216
+ 2221 51
= 794 2222
imp 2223 89
all 2224
imp 2225 89
imp 2226 89
imp 2220 2227
imp 2228 89
* 51 527
s 2230
= 733 2231
imp 2232 89
all 2233
imp 2234 89
* 1 2231
+ 2236 51
= 534 2237
imp 2238 89
all 2239
imp 2240 89
imp 2241 89
imp 2235 2242
imp 2243 89
* 578 921
s 2245
= 577 2246
imp 2247 89
all 2248
imp 2249 89
* 1 2246
+ 2251 127
= 1062 2252
imp 2253 89
all 2254
imp 2255 89
imp 2256 89
imp 2250 2257
imp 2258 89
* 578 705
s 2260
= 680 2261
imp 2262 89
all 2263
imp 2264 89
* 1 2261
+ 2266 112
= 794 2267
imp 2268 89
all 2269
imp 2270 89
imp 2271 89
imp 2265 2272
imp 2273 89
* 578 527
s 2275
= 169 2276
imp 2277 89
all 2278
imp 2279 89
* 1 2276
+ 2281 17
= 534 2282
imp 2283 89
all 2284
imp 2285 89
imp 2286 89
imp 2280 2287
imp 2288 89
= 1124 1183
imp 2290 89
all 2291
imp 2292 89
+ 844 1
v n19
* 965 2295
s 2296
= 2294 2297
imp 2298 89
all 2299
imp 2300 89
v n20
* 1 2297
+ 2303 527
= 2302 2304
imp 2305 89
all 2306
imp 2307 89
imp 2308 89
imp 2301 2309
imp 2310 89
v n17
* 965 2312
s 2313
= 929 2314
imp 2315 89
all 2316
imp 2317 89
v n18
* 1 2314
+ 2320 379
= 2319 2321
imp 2322 89
all 2323
imp 2324 89
imp 2325 89
imp 2318 2326
imp 2327 89
* 965 1138
s 2329
= 577 2330
imp 2331 89
all 2332
imp 2333 89
v n16
* 1 2330
+ 2336 127
= 2335 2337
imp 2338 89
all 2339
imp 2340 89
imp 2341 89
imp 2334 2342
imp 2343 89
* 965 1146
s 2345
= 680 2346
imp 2347 89
all 2348
imp 2349 89
* 1 2346
+ 2351 112
= 1175 2352
imp 2353 89
all 2354
imp 2355 89
imp 2356 89
imp 2350 2357
imp 2358 89
+ 379 527
s 2360
+ 2361 1
= 2362 527
imp 2363 89
all 2364
imp 2365 89
imp 2366 191
= 1131 2360
imp 2368 89
all 2369
imp 2370 89
+ 705 794
= 1136 2372
+ 1146 1175
= 169 2374
imp 2375 89
all 2376
imp 2377 89
imp 2378 772
all 2379
all 2380
+ 1062 1183
s 2382
* 2383 5
s 2384
= 929 2385
imp 2386 89
all 2387
imp 2388 89
* 1 2385
+ 2390 379
= 17 2391
imp 2392 89
all 2393
imp 2394 89
imp 2395 89
imp 2389 2396
imp 2397 89
imp 2398 89
imp 2381 2399
imp 2400 89
imp 2401 89
imp 748 2402
imp 2403 89
imp 2404 89
all 2405
imp 2406 89
imp 2407 89
all 2408
imp 2409 89
imp 1211 1618
imp 2411 89
imp 2412 89
imp 2410 2413
imp 2414 89
imp 2415 89
imp 2373 2416
imp 2417 89
imp 2418 89
all 2419
imp 2420 89
imp 2421 89
all 2422
imp 2423 89
imp 2424 89
all 2425
imp 2426 89
imp 2427 89
all 2428
imp 2429 89
imp 2371 2430
imp 2431 89
imp 2367 2432
imp 2433 89
s 965
* 2435 2312
s 2436
= 2362 2437
imp 2438 89
all 2439
imp 2440 89
* 1 2437
+ 2442 2360
= 2319 2443
imp 2444 89
all 2445
imp 2446 89
imp 2447 89
imp 2441 2448
imp 2449 89
* 17 127
s 2451
+ 2452 1
* 2435 1138
s 2454
= 2453 2455
imp 2456 89
all 2457
imp 2458 89
* 1 2455
+ 2460 2451
= 2335 2461
imp 2462 89
all 2463
imp 2464 89
imp 2465 89
imp 2459 2466
imp 2467 89
* 5 112
s 2469
+ 2470 1
* 2435 1146
s 2472
= 2471 2473
imp 2474 89
all 2475
imp 2476 89
* 1 2473
+ 2478 2469
= 1175 2479
imp 2480 89
all 2481
imp 2482 89
imp 2483 89
imp 2477 2484
imp 2485 89
imp 2486 89
imp 2468 2487
imp 2488 89
imp 2489 89
imp 2450 2490
imp 2491 89
imp 2434 2492
imp 1121 2493
imp 2359 2494
imp 2344 2495
imp 2328 2496
imp 2311 2497
imp 2293 2498
all 2499
all 2500
all 2501
all 2502
all 2503
all 2504
all 2505
= 69 1
imp 2506 2507
imp 1026 2508
imp 2289 2509
imp 2274 2510
imp 2259 2511
imp 2244 2512
imp 2229 2513
imp 2214 2514
all 2515
all 2516
all 2517
all 2518
all 2519
all 2520
all 2521
all 2522
all 2523
all 2524
all 2525
all 2526
all 2527
= 680 379
imp 2529 89
all 2530
imp 2531 89
* 127 112
+ 2533 17
= 2534 379
imp 2535 89
imp 2532 2536
imp 2537 89
= 7 379
imp 2539 89
all 2540
imp 2541 89
* 127 5
+ 2543 1
= 2544 379
imp 2545 89
imp 2542 2546
imp 2547 89
= 112 5
= 17 1
imp 2550 89
imp 2549 2551
imp 2552 89
imp 2548 2553
imp 2538 2554
all 2555
all 2556
all 2557
all 2558
all 2559
all 2560
= 17 0
imp 2562 1461
= 7 127
imp 2564 89
all 2565
imp 2566 89
+ 363 1
= 2568 127
imp 2569 89
imp 2567 2570
imp 2571 89
imp 2572 89
all 2573
imp 2574 89
imp 508 2575
imp 2576 89
imp 2563 2577
imp 2578 89
imp 2562 191
+ 148 1
= 2581 127
imp 2582 89
imp 2567 2583
imp 2584 89
imp 2585 89
all 2586
imp 2587 89
imp 508 2588
imp 2589 89
imp 2580 2590
imp 2591 89
imp 2592 104
imp 2579 2593
all 2594
all 2595
all 2596
all 2597
+ 69 1
= 2599 112
imp 2600 89
imp 438 2601
imp 2602 89
imp 2603 2579
all 2604
all 2605
all 2606
all 2607
= 231 2533
imp 2609 89
all 2610
imp 2611 89
= 2188 127
= 363 0
imp 2614 191
* 379 127
= 7 2616
imp 2617 89
all 2618
imp 2619 89
* 2533 5
+ 2621 1
= 2622 379
imp 2623 89
imp 2620 2624
imp 2625 89
imp 2626 89
all 2627
imp 2628 89
imp 2612 2629
imp 2630 89
imp 2615 2631
imp 2632 89
imp 2633 104
imp 2613 2634
imp 2612 2635
all 2636
all 2637
all 2638
all 2639
all 2640
+ 930 1
= 2642 534
imp 2643 89
all 2644
imp 2645 89
= 379 0
imp 2646 2647
+ 534 1
= 2649 705
imp 2650 89
all 2651
imp 2652 89
+ 921 112
= 2654 1062
= 169 2335
imp 2656 89
all 2657
imp 2658 89
imp 2659 772
all 2660
all 2661
s 1175
* 2663 5
s 2664
= 929 2665
imp 2666 89
all 2667
imp 2668 89
* 1 2665
+ 2670 379
= 17 2671
imp 2672 89
all 2673
imp 2674 89
imp 2675 89
imp 2669 2676
imp 2677 89
imp 2678 89
imp 2662 2679
imp 2680 89
imp 2681 89
imp 748 2682
imp 2683 89
imp 2684 89
all 2685
imp 2686 89
imp 2687 89
all 2688
imp 2689 89
= 577 1149
imp 2691 89
all 2692
imp 2693 89
+ 1154 127
= 17 2695
imp 2696 89
all 2697
imp 2698 89
imp 2699 89
imp 2694 2700
imp 2701 89
imp 2702 89
imp 1145 2703
imp 2704 89
imp 2705 89
imp 748 2706
imp 2707 89
imp 2708 89
all 2709
imp 2710 89
imp 2711 89
all 2712
imp 2713 89
* 59 794
= 2715 17
imp 2716 89
imp 1026 2717
imp 2718 89
imp 2719 89
imp 2714 2720
imp 2721 89
imp 2722 89
imp 2690 2723
imp 2724 89
imp 2725 89
imp 2655 2726
imp 2727 89
imp 2728 89
all 2729
imp 2730 89
imp 2731 89
all 2732
imp 2733 89
imp 2734 89
all 2735
imp 2736 89
imp 2737 89
all 2738
imp 2739 89
imp 2653 2740
imp 2741 89
imp 2648 2742
imp 2743 89
= 1124 1513
imp 2745 89
all 2746
imp 2747 89
+ 1518 534
= 17 2749
imp 2750 89
all 2751
imp 2752 89
imp 2753 89
imp 2748 2754
imp 2755 89
imp 2756 89
imp 1510 2757
imp 2758 89
imp 2759 89
imp 748 2760
imp 2761 89
imp 2762 89
all 2763
imp 2764 89
imp 2765 89
all 2766
imp 2767 89
= 2294 1072
imp 2769 89
all 2770
imp 2771 89
+ 1077 527
= 17 2773
imp 2774 89
all 2775
imp 2776 89
imp 2777 89
imp 2772 2778
imp 2779 89
imp 2780 89
imp 1069 2781
imp 2782 89
imp 2783 89
imp 748 2784
imp 2785 89
imp 2786 89
all 2787
imp 2788 89
imp 2789 89
all 2790
imp 2791 89
+ 527 17
= 2793 534
imp 2653 2794
+ 705 1
= 2796 534
imp 2797 89
all 2798
imp 2799 89
imp 2800 2562
imp 2801 89
imp 2795 2802
imp 2803 89
= 148 0
imp 2805 191
= 231 146
imp 2807 89
all 2808
imp 2809 89
* 379 112
= 7 2811
imp 2812 89
all 2813
imp 2814 89
* 146 5
+ 2816 1
= 2817 379
imp 2818 89
imp 2815 2819
imp 2820 89
imp 2821 89
all 2822
imp 2823 89
imp 2810 2824
imp 2825 89
imp 2806 2826
imp 2827 89
= 379 1
imp 2828 2829
imp 1437 2830
imp 2804 2831
imp 2792 2832
imp 2768 2833
imp 2744 2834
all 2835
all 2836
all 2837
all 2838
all 2839
all 2840
imp 204 2841
all 2842
all 2843
* 51 2319
s 2845
= 231 2846
imp 2847 89
all 2848
imp 2849 89
* 1 2846
+ 2851 0
= 2295 2852
imp 2853 89
all 2854
imp 2855 89
imp 2856 89
imp 2850 2857
imp 2858 89
* 51 2335
s 2860
= 733 2861
imp 2862 89
all 2863
imp 2864 89
* 1 2861
+ 2866 51
= 2312 2867
imp 2868 89
all 2869
imp 2870 89
imp 2871 89
imp 2865 2872
imp 2873 89
* 51 1175
s 2875
= 733 2876
imp 2877 89
all 2878
imp 2879 89
* 1 2876
+ 2881 51
= 1138 2882
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
imp 2880 2887
imp 2888 89
s 2302
= 1124 2890
imp 2891 89
all 2892
imp 2893 89
v n27
* 965 2895
s 2896
= 2294 2897
imp 2898 89
all 2899
imp 2900 89
v n28
* 1 2897
+ 2903 527
= 2902 2904
imp 2905 89
all 2906
imp 2907 89
imp 2908 89
imp 2901 2909
imp 2910 89
v n25
* 965 2912
s 2913
= 929 2914
imp 2915 89
all 2916
imp 2917 89
v n26
* 1 2914
+ 2920 379
= 2919 2921
imp 2922 89
all 2923
imp 2924 89
imp 2925 89
imp 2918 2926
imp 2927 89
v n23
* 965 2929
s 2930
= 577 2931
imp 2932 89
all 2933
imp 2934 89
v n24
* 1 2931
+ 2937 127
= 2936 2938
imp 2939 89
all 2940
imp 2941 89
imp 2942 89
imp 2935 2943
imp 2944 89
v n21
* 965 2946
s 2947
= 680 2948
imp 2949 89
all 2950
imp 2951 89
v n22
* 1 2948
+ 2954 112
= 2953 2955
imp 2956 89
all 2957
imp 2958 89
imp 2959 89
imp 2952 2960
imp 2961 89
* 2435 2912
s 2963
= 2362 2964
imp 2965 89
all 2966
imp 2967 89
* 1 2964
+ 2969 2360
= 2919 2970
imp 2971 89
all 2972
imp 2973 89
imp 2974 89
imp 2968 2975
imp 2976 89
* 2435 2929
s 2978
= 2453 2979
imp 2980 89
all 2981
imp 2982 89
* 1 2979
+ 2984 2451
= 2936 2985
imp 2986 89
all 2987
imp 2988 89
imp 2989 89
imp 2983 2990
imp 2991 89
* 2435 2946
s 2993
= 2471 2994
imp 2995 89
all 2996
imp 2997 89
* 1 2994
+ 2999 2469
= 2953 3000
imp 3001 89
all 3002
imp 3003 89
imp 3004 89
imp 2998 3005
imp 3006 89
imp 3007 89
imp 2992 3008
imp 3009 89
imp 3010 89
imp 2977 3011
imp 3012 89
imp 2434 3013
imp 1121 3014
imp 2962 3015
imp 2945 3016
imp 2928 3017
imp 2911 3018
imp 2894 3019
all 3020
all 3021
all 3022
all 3023
all 3024
all 3025
all 3026
+ 1184 1
* 1147 2302
s 3029
= 3028 3030
imp 3031 89
all 3032
imp 3033 89
* 1 3030
+ 3035 1183
= 2946 3036
imp 3037 89
all 3038
imp 3039 89
imp 3040 89
imp 3034 3041
imp 3042 89
+ 1476 1
* 1147 2319
s 3045
= 3044 3046
imp 3047 89
all 3048
imp 3049 89
* 1 3046
+ 3051 1062
= 2295 3052
imp 3053 89
all 3054
imp 3055 89
imp 3056 89
imp 3050 3057
imp 3058 89
+ 1511 1
* 1147 2335
s 3061
= 3060 3062
imp 3063 89
all 3064
imp 3065 89
* 1 3062
+ 3067 921
= 2312 3068
imp 3069 89
all 3070
imp 3071 89
imp 3072 89
imp 3066 3073
imp 3074 89
+ 1070 1
* 1147 1175
s 3077
= 3076 3078
imp 3079 89
all 3080
imp 3081 89
* 1 3078
+ 3083 794
= 1138 3084
imp 3085 89
all 3086
imp 3087 89
imp 3088 89
imp 3082 3089
imp 3090 89
s 1147
* 3092 2319
s 3093
= 2642 3094
imp 3095 89
all 3096
imp 3097 89
* 1 3094
+ 3099 705
= 2295 3100
imp 3101 89
all 3102
imp 3103 89
imp 3104 89
imp 3098 3105
imp 3106 89
* 3092 2335
s 3108
= 1124 3109
imp 3110 89
all 3111
imp 3112 89
* 1 3109
+ 3114 534
= 2312 3115
imp 3116 89
all 3117
imp 3118 89
imp 3119 89
imp 3113 3120
imp 3121 89
* 3092 1175
s 3123
= 2294 3124
imp 3125 89
all 3126
imp 3127 89
* 1 3124
+ 3129 527
= 1138 3130
imp 3131 89
all 3132
imp 3133 89
imp 3134 89
imp 3128 3135
imp 3136 89
= 1124 1149
imp 3138 89
all 3139
imp 3140 89
+ 1154 534
= 17 3142
imp 3143 89
all 3144
imp 3145 89
imp 3146 89
imp 3141 3147
imp 3148 89
imp 3149 89
imp 1145 3150
imp 3151 89
imp 3152 89
imp 748 3153
imp 3154 89
imp 3155 89
all 3156
imp 3157 89
imp 3158 89
all 3159
imp 3160 89
= 2294 1513
imp 3162 89
all 3163
imp 3164 89
+ 1518 527
= 17 3166
imp 3167 89
all 3168
imp 3169 89
imp 3170 89
imp 3165 3171
imp 3172 89
imp 3173 89
imp 1510 3174
imp 3175 89
imp 3176 89
imp 748 3177
imp 3178 89
imp 3179 89
all 3180
imp 3181 89
imp 3182 89
all 3183
imp 3184 89
= 794 0
imp 3186 2562
= 231 921
imp 3188 89
all 3189
imp 3190 89
= 7 1062
imp 3192 89
all 3193
imp 3194 89
* 921 112
+ 3196 1
= 3197 379
imp 3198 89
imp 3195 3199
imp 3200 89
imp 3201 89
all 3202
imp 3203 89
imp 3191 3204
imp 3205 89
imp 3187 3206
imp 3207 89
= 527 0
imp 3209 1461
= 231 534
imp 3211 89
all 3212
imp 3213 89
= 7 705
imp 3215 89
all 3216
imp 3217 89
* 534 17
+ 3219 1
= 3220 127
imp 3221 89
imp 3218 3222
imp 3223 89
imp 3224 89
all 3225
imp 3226 89
imp 3214 3227
imp 3228 89
imp 3210 3229
imp 3230 89
+ 2383 1
= 3232 1183
imp 3233 89
all 3234
imp 3235 89
imp 3236 191
+ 1183 1
= 3238 2382
imp 3239 89
all 3240
imp 3241 89
+ 1138 112
+ 1175 1138
= 3243 3244
+ 2295 2302
= 169 3246
imp 3247 89
all 3248
imp 3249 89
imp 3250 772
all 3251
all 3252
+ 2312 2319
s 3254
* 3255 5
s 3256
= 929 3257
imp 3258 89
all 3259
imp 3260 89
* 1 3257
+ 3262 379
= 17 3263
imp 3264 89
all 3265
imp 3266 89
imp 3267 89
imp 3261 3268
imp 3269 89
imp 3270 89
imp 3253 3271
imp 3272 89
imp 3273 89
imp 748 3274
imp 3275 89
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
all 3280
imp 3281 89
= 169 2302
imp 3283 89
all 3284
imp 3285 89
imp 3286 772
all 3287
all 3288
s 2319
* 3290 5
s 3291
= 577 3292
imp 3293 89
all 3294
imp 3295 89
* 1 3292
+ 3297 127
= 17 3298
imp 3299 89
all 3300
imp 3301 89
imp 3302 89
imp 3296 3303
imp 3304 89
imp 3305 89
imp 3289 3306
imp 3307 89
imp 3308 89
imp 748 3309
imp 3310 89
imp 3311 89
all 3312
imp 3313 89
imp 3314 89
all 3315
imp 3316 89
imp 3317 1618
imp 3318 89
imp 3319 89
imp 3282 3320
imp 3321 89
imp 3322 89
imp 3245 3323
imp 3324 89
imp 3325 89
all 3326
imp 3327 89
imp 3328 89
all 3329
imp 3330 89
imp 3331 89
all 3332
imp 3333 89
imp 3334 89
all 3335
imp 3336 89
imp 3242 3337
imp 3338 89
imp 3237 3339
imp 3340 89
* 1 17
= 5 3342
imp 3341 3343
imp 3231 3344
imp 3208 3345
imp 3185 3346
imp 3161 3347
imp 3137 3348
imp 3122 3349
imp 3107 3350
imp 3091 3351
imp 3075 3352
imp 3059 3353
imp 3043 3354
imp 3027 3355
imp 2889 3356
imp 2874 3357
imp 2859 3358
all 3359
all 3360
all 3361
all 3362
all 3363
all 3364
all 3365
all 3366
all 3367
all 3368
all 3369
all 3370
all 3371
all 3372
all 3373
all 3374
all 3375
all 3376
all 3377
all 3378
all 3379
imp 3380 89
imp 2844 3381
imp 3382 89
imp 3383 89
imp 2199 3384
imp 3385 89
imp 3386 89
imp 2042 3387
imp 3388 89
imp 3389 89
imp 2528 3390
imp 3391 89
imp 3392 89
imp 889 3393
imp 3394 89
hyp
mp 731 3396 3396
mp 889 3396 3396
mp 2528 3396 3396
mp 2042 3396 3396
mp 2199 3396 3396
mp 2844 3396 3396
mp 3380 3402 3396
intro 3403
mp 3383 3401 3404
intro 3405
mp 3386 3400 3406
intro 3407
mp 3389 3399 3408
intro 3409
mp 3392 3398 3410
intro 3411
mp 3395 3397 3412
intro 3413
intro 3414
= 169 2312
imp 3416 89
all 3417
imp 3418 89
imp 3419 772
all 3420
all 3421
s 1138
* 3423 5
s 3424
= 680 3425
imp 3426 89
all 3427
imp 3428 89
* 1 3425
+ 3430 112
= 17 3431
imp 3432 89
all 3433
imp 3434 89
imp 3435 89
imp 3429 3436
imp 3437 89
imp 3438 89
imp 3422 3439
imp 3440 89
imp 3441 89
imp 748 3442
imp 3443 89
imp 3444 89
all 3445
imp 3446 89
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
all 3451
spec 888 1062 3396
= 17 2469
= 112 1
= 534 1
* 5 794
= 70 2451
= 1 921
= 921 0
imp 3460 2050
= 231 1062
imp 3462 89
all 3463
imp 3464 89
= 7 1183
imp 3466 89
all 3467
imp 3468 89
* 1062 127
+ 3470 1
= 3471 527
imp 3472 89
imp 3469 3473
imp 3474 89
imp 3475 89
all 3476
imp 3477 89
imp 3465 3478
imp 3479 89
imp 3461 3480
imp 3481 89
imp 3460 3186
* 1062 921
+ 3484 1
= 3485 527
imp 3486 89
imp 3469 3487
imp 3488 89
imp 3489 89
all 3490
imp 3491 89
imp 3465 3492
imp 3493 89
imp 3483 3494
imp 3495 89
= 1062 0
imp 3497 3460
= 231 1183
imp 3499 89
all 3500
imp 3501 89
= 7 1146
imp 3503 89
all 3504
imp 3505 89
* 1183 1062
+ 3507 1
= 3508 534
imp 3509 89
imp 3506 3510
imp 3511 89
imp 3512 89
all 3513
imp 3514 89
imp 3502 3515
imp 3516 89
imp 3498 3517
imp 3518 89
imp 3497 191
* 1183 5
+ 3521 1
= 3522 534
imp 3523 89
imp 3506 3524
imp 3525 89
imp 3526 89
all 3527
imp 3528 89
imp 3502 3529
imp 3530 89
imp 3520 3531
imp 3532 89
= 921 1
imp 3533 3534
imp 3519 3535
= 1183 0
imp 3537 1461
= 231 1146
imp 3539 89
all 3540
imp 3541 89
= 7 1175
imp 3543 89
all 3544
imp 3545 89
* 1146 17
+ 3547 1
= 3548 705
imp 3549 89
imp 3546 3550
imp 3551 89
imp 3552 89
all 3553
imp 3554 89
imp 3542 3555
imp 3556 89
imp 3538 3557
imp 3558 89
imp 3537 191
* 1146 5
+ 3561 1
= 3562 705
imp 3563 89
imp 3546 3564
imp 3565 89
imp 3566 89
all 3567
imp 3568 89
imp 3542 3569
imp 3570 89
imp 3560 3571
imp 3572 89
imp 3573 104
imp 3559 3574
all 3575
= 2568 794
imp 3577 89
imp 2567 3578
imp 3579 89
imp 3580 89
all 3581
imp 3582 89
imp 508 3583
imp 3584 89
imp 2563 3585
imp 3586 89
= 2581 794
imp 3588 89
imp 2567 3589
imp 3590 89
imp 3591 89
all 3592
imp 3593 89
imp 508 3594
imp 3595 89
imp 2580 3596
imp 3597 89
imp 3598 104
imp 3587 3599
all 3600
all 3601
spec 2597 379 3396
spec 3602 921 3603
spec 3576 794 3604
spec 3536 112 3605
* 921 794
+ 3607 0
= 3608 379
imp 3609 89
imp 3465 3610
imp 3611 89
imp 3489 3519
imp 3526 3559
all 3614
= 2599 705
imp 3616 89
imp 438 3617
imp 3618 89
imp 3619 3587
all 3620
all 3621
spec 2607 379 3396
spec 3622 921 3623
spec 3615 794 3624
spec 3613 0 3625
= 0 921
imp 3627 89
= 2 1062
imp 3629 89
all 3630
imp 3631 89
= 0 1
imp 3633 89
imp 3634 244
imp 97 3635
spec 210 0 3396
spec 3636 921 3637
spec 97 921 3396
mp 3632 3638 3639
= 0 379
= 231 527
imp 3642 89
all 3643
imp 3644 89
imp 244 3634
spec 189 0 3396
spec 3646 379 3647
= 2642 2665
imp 3649 89
all 3650
imp 3651 89
+ 2670 705
= 17 3653
imp 3654 89
all 3655
imp 3656 89
imp 3657 89
imp 3652 3658
imp 3659 89
imp 3660 89
imp 2662 3661
imp 3662 89
imp 3663 89
imp 748 3664
imp 3665 89
imp 3666 89
all 3667
imp 3668 89
imp 3669 89
all 3670
imp 3671 89
imp 3450 244
spec 1726 1062 3396
spec 3673 379 3674
mp 3672 3675 3396
mp 3645 3648 3676
= 1124 2946
imp 3678 89
all 3679
imp 3680 89
* 965 2902
s 3682
= 2294 3683
imp 3684 89
all 3685
imp 3686 89
v n29
* 1 3683
+ 3689 527
= 3688 3690
imp 3691 89
all 3692
imp 3693 89
imp 3694 89
imp 3687 3695
imp 3696 89
* 965 2919
s 3698
= 929 3699
imp 3700 89
all 3701
imp 3702 89
* 1 3699
+ 3704 379
= 2895 3705
imp 3706 89
all 3707
imp 3708 89
imp 3709 89
imp 3703 3710
imp 3711 89
* 965 2936
s 3713
= 577 3714
imp 3715 89
all 3716
imp 3717 89
* 1 3714
+ 3719 127
= 2912 3720
imp 3721 89
all 3722
imp 3723 89
imp 3724 89
imp 3718 3725
imp 3726 89
* 965 2953
s 3728
= 680 3729
imp 3730 89
all 3731
imp 3732 89
* 1 3729
+ 3734 112
= 2929 3735
imp 3736 89
all 3737
imp 3738 89
imp 3739 89
imp 3733 3740
imp 3741 89
* 2435 2919
s 3743
= 2362 3744
imp 3745 89
all 3746
imp 3747 89
* 1 3744
+ 3749 2360
= 2895 3750
imp 3751 89
all 3752
imp 3753 89
imp 3754 89
imp 3748 3755
imp 3756 89
* 2435 2936
s 3758
= 2453 3759
imp 3760 89
all 3761
imp 3762 89
* 1 3759
+ 3764 2451
= 2912 3765
imp 3766 89
all 3767
imp 3768 89
imp 3769 89
imp 3763 3770
imp 3771 89
* 2435 2953
s 3773
= 2471 3774
imp 3775 89
all 3776
imp 3777 89
* 1 3774
+ 3779 2469
= 2929 3780
imp 3781 89
all 3782
imp 3783 89
imp 3784 89
imp 3778 3785
imp 3786 89
imp 3787 89
imp 3772 3788
imp 3789 89
imp 3790 89
imp 3757 3791
imp 3792 89
imp 2434 3793
imp 1121 3794
imp 3742 3795
imp 3727 3796
imp 3712 3797
imp 3697 3798
imp 3681 3799
all 3800
all 3801
all 3802
all 3803
all 3804
all 3805
all 3806
* 2663 1138
s 3808
= 3060 3809
imp 3810 89
all 3811
imp 3812 89
* 1 3809
+ 3814 921
= 2335 3815
imp 3816 89
all 3817
imp 3818 89
imp 3819 89
imp 3813 3820
imp 3821 89
* 2663 2312
s 3823
= 3044 3824
imp 3825 89
all 3826
imp 3827 89
* 1 3824
+ 3829 1062
= 2319 3830
imp 3831 89
all 3832
imp 3833 89
imp 3834 89
imp 3828 3835
imp 3836 89
* 2663 2295
s 3838
= 3028 3839
imp 3840 89
all 3841
imp 3842 89
* 1 3839
+ 3844 1183
= 2302 3845
imp 3846 89
all 3847
imp 3848 89
imp 3849 89
imp 3843 3850
imp 3851 89
* 51 1138
s 3853
= 733 3854
imp 3855 89
all 3856
imp 3857 89
* 1 3854
+ 3859 51
= 2335 3860
imp 3861 89
all 3862
imp 3863 89
imp 3864 89
imp 3858 3865
imp 3866 89
* 51 2312
s 3868
= 733 3869
imp 3870 89
all 3871
imp 3872 89
* 1 3869
+ 3874 51
= 2319 3875
imp 3876 89
all 3877
imp 3878 89
imp 3879 89
imp 3873 3880
imp 3881 89
* 51 2295
s 3883
= 231 3884
imp 3885 89
all 3886
imp 3887 89
* 1 3884
+ 3889 0
= 2302 3890
imp 3891 89
all 3892
imp 3893 89
imp 3894 89
imp 3888 3895
imp 3896 89
* 51 2302
s 3898
= 231 3899
imp 3900 89
all 3901
imp 3902 89
* 1 3899
+ 3904 0
= 2946 3905
imp 3906 89
all 3907
imp 3908 89
imp 3909 89
imp 3903 3910
imp 3911 89
= 733 2846
imp 3913 89
all 3914
imp 3915 89
+ 2851 51
= 2295 3917
imp 3918 89
all 3919
imp 3920 89
imp 3921 89
imp 3916 3922
imp 3923 89
+ 1147 1
* 3423 2302
s 3926
= 3925 3927
imp 3928 89
all 3929
imp 3930 89
* 1 3927
+ 3932 1146
= 2946 3933
imp 3934 89
all 3935
imp 3936 89
imp 3937 89
imp 3931 3938
imp 3939 89
* 3423 2319
s 3941
= 3028 3942
imp 3943 89
all 3944
imp 3945 89
* 1 3942
+ 3947 1183
= 2295 3948
imp 3949 89
all 3950
imp 3951 89
imp 3952 89
imp 3946 3953
imp 3954 89
* 3423 2335
s 3956
= 3044 3957
imp 3958 89
all 3959
imp 3960 89
* 1 3957
+ 3962 1062
= 2312 3963
imp 3964 89
all 3965
imp 3966 89
imp 3967 89
imp 3961 3968
imp 3969 89
= 1124 2953
imp 3971 89
all 3972
imp 3973 89
* 965 3688
s 3975
= 2294 3976
imp 3977 89
all 3978
imp 3979 89
v n30
* 1 3976
+ 3982 527
= 3981 3983
imp 3984 89
all 3985
imp 3986 89
imp 3987 89
imp 3980 3988
imp 3989 89
= 929 2897
imp 3991 89
all 3992
imp 3993 89
+ 2903 379
= 2902 3995
imp 3996 89
all 3997
imp 3998 89
imp 3999 89
imp 3994 4000
imp 4001 89
= 577 2914
imp 4003 89
all 4004
imp 4005 89
+ 2920 127
= 2919 4007
imp 4008 89
all 4009
imp 4010 89
imp 4011 89
imp 4006 4012
imp 4013 89
= 680 2931
imp 4015 89
all 4016
imp 4017 89
+ 2937 112
= 2936 4019
imp 4020 89
all 4021
imp 4022 89
imp 4023 89
imp 4018 4024
imp 4025 89
* 2435 2895
s 4027
= 2362 4028
imp 4029 89
all 4030
imp 4031 89
* 1 4028
+ 4033 2360
= 2902 4034
imp 4035 89
all 4036
imp 4037 89
imp 4038 89
imp 4032 4039
imp 4040 89
= 2453 2964
imp 4042 89
all 4043
imp 4044 89
+ 2969 2451
= 2919 4046
imp 4047 89
all 4048
imp 4049 89
imp 4050 89
imp 4045 4051
imp 4052 89
= 2471 2979
imp 4054 89
all 4055
imp 4056 89
+ 2984 2469
= 2936 4058
imp 4059 89
all 4060
imp 4061 89
imp 4062 89
imp 4057 4063
imp 4064 89
imp 4065 89
imp 4053 4066
imp 4067 89
imp 4068 89
imp 4041 4069
imp 4070 89
imp 2434 4071
imp 1121 4072
imp 4026 4073
imp 4014 4074
imp 4002 4075
imp 3990 4076
imp 3974 4077
all 4078
all 4079
all 4080
all 4081
all 4082
all 4083
all 4084
= 3484 1
imp 4085 4086
imp 3450 4087
imp 3970 4088
imp 3955 4089
imp 3940 4090
imp 2874 4091
imp 3924 4092
imp 3912 4093
* 51 2946
s 4095
= 231 4096
imp 4097 89
all 4098
imp 4099 89
* 1 4096
+ 4101 0
= 2953 4102
imp 4103 89
all 4104
imp 4105 89
imp 4106 89
imp 4100 4107
imp 4108 89
= 733 3884
imp 4110 89
all 4111
imp 4112 89
+ 3889 51
= 2302 4114
imp 4115 89
all 4116
imp 4117 89
imp 4118 89
imp 4113 4119
imp 4120 89
+ 2663 1
s 2335
* 4123 2946
s 4124
= 4122 4125
imp 4126 89
all 4127
imp 4128 89
* 1 4125
+ 4130 1175
= 2953 4131
imp 4132 89
all 4133
imp 4134 89
imp 4135 89
imp 4129 4136
imp 4137 89
* 4123 2295
s 4139
= 3925 4140
imp 4141 89
all 4142
imp 4143 89
* 1 4140
+ 4145 1146
= 2302 4146
imp 4147 89
all 4148
imp 4149 89
imp 4150 89
imp 4144 4151
imp 4152 89
* 4123 2312
s 4154
= 169 4155
imp 4156 89
all 4157
imp 4158 89
* 1 4155
+ 4160 17
= 2319 4161
imp 4162 89
all 4163
imp 4164 89
imp 4165 89
imp 4159 4166
imp 4167 89
= 169 2319
imp 4169 89
all 4170
imp 4171 89
imp 4172 772
all 4173
all 4174
* 4123 5
s 4176
= 680 4177
imp 4178 89
all 4179
imp 4180 89
* 1 4177
+ 4182 112
= 17 4183
imp 4184 89
all 4185
imp 4186 89
imp 4187 89
imp 4181 4188
imp 4189 89
imp 4190 89
imp 4175 4191
imp 4192 89
imp 4193 89
imp 748 4194
imp 4195 89
imp 4196 89
all 4197
imp 4198 89
imp 4199 89
all 4200
imp 4201 89
= 1124 2929
imp 4203 89
all 4204
imp 4205 89
* 965 3981
s 4207
= 2294 4208
imp 4209 89
all 4210
imp 4211 89
v n31
* 1 4208
+ 4214 527
= 4213 4215
imp 4216 89
all 4217
imp 4218 89
imp 4219 89
imp 4212 4220
imp 4221 89
= 929 3683
imp 4223 89
all 4224
imp 4225 89
+ 3689 379
= 3688 4227
imp 4228 89
all 4229
imp 4230 89
imp 4231 89
imp 4226 4232
imp 4233 89
= 577 3699
imp 4235 89
all 4236
imp 4237 89
+ 3704 127
= 2895 4239
imp 4240 89
all 4241
imp 4242 89
imp 4243 89
imp 4238 4244
imp 4245 89
= 680 3714
imp 4247 89
all 4248
imp 4249 89
+ 3719 112
= 2912 4251
imp 4252 89
all 4253
imp 4254 89
imp 4255 89
imp 4250 4256
imp 4257 89
* 2435 2902
s 4259
= 2362 4260
imp 4261 89
all 4262
imp 4263 89
* 1 4260
+ 4265 2360
= 3688 4266
imp 4267 89
all 4268
imp 4269 89
imp 4270 89
imp 4264 4271
imp 4272 89
= 2453 3744
imp 4274 89
all 4275
imp 4276 89
+ 3749 2451
= 2895 4278
imp 4279 89
all 4280
imp 4281 89
imp 4282 89
imp 4277 4283
imp 4284 89
= 2471 3759
imp 4286 89
all 4287
imp 4288 89
+ 3764 2469
= 2912 4290
imp 4291 89
all 4292
imp 4293 89
imp 4294 89
imp 4289 4295
imp 4296 89
imp 4297 89
imp 4285 4298
imp 4299 89
imp 4300 89
imp 4273 4301
imp 4302 89
imp 2434 4303
imp 1121 4304
imp 4258 4305
imp 4246 4306
imp 4234 4307
imp 4222 4308
imp 4206 4309
all 4310
all 4311
all 4312
all 4313
all 4314
all 4315
all 4316
= 3521 1
imp 4317 4318
imp 4202 4319
imp 4168 4320
imp 4153 4321
imp 4138 4322
imp 3882 4323
imp 4121 4324
imp 4109 4325
all 4326
* 51 2953
s 4328
= 231 4329
imp 4330 89
all 4331
imp 4332 89
* 1 4329
+ 4334 0
= 2929 4335
imp 4336 89
all 4337
imp 4338 89
imp 4339 89
imp 4333 4340
imp 4341 89
= 733 3899
imp 4343 89
all 4344
imp 4345 89
+ 3904 51
= 2946 4347
imp 4348 89
all 4349
imp 4350 89
imp 4351 89
imp 4346 4352
imp 4353 89
+ 3423 1
s 2312
* 4356 2953
s 4357
= 4355 4358
imp 4359 89
all 4360
imp 4361 89
* 1 4358
+ 4363 1138
= 2929 4364
imp 4365 89
all 4366
imp 4367 89
imp 4368 89
imp 4362 4369
imp 4370 89
* 4356 2302
s 4372
= 680 4373
imp 4374 89
all 4375
imp 4376 89
* 1 4373
+ 4378 112
= 2946 4379
imp 4380 89
all 4381
imp 4382 89
imp 4383 89
imp 4377 4384
imp 4385 89
* 4356 2319
s 4387
= 169 4388
imp 4389 89
all 4390
imp 4391 89
* 1 4388
+ 4393 17
= 2295 4394
imp 4395 89
all 4396
imp 4397 89
imp 4398 89
imp 4392 4399
imp 4400 89
= 169 2295
imp 4402 89
all 4403
imp 4404 89
imp 4405 772
all 4406
all 4407
* 4356 5
s 4409
= 680 4410
imp 4411 89
all 4412
imp 4413 89
* 1 4410
+ 4415 112
= 17 4416
imp 4417 89
all 4418
imp 4419 89
imp 4420 89
imp 4414 4421
imp 4422 89
imp 4423 89
imp 4408 4424
imp 4425 89
imp 4426 89
imp 748 4427
imp 4428 89
imp 4429 89
all 4430
imp 4431 89
imp 4432 89
all 4433
imp 4434 89
= 1124 2936
imp 4436 89
all 4437
imp 4438 89
* 965 4213
s 4440
= 2294 4441
imp 4442 89
all 4443
imp 4444 89
v n32
* 1 4441
+ 4447 527
= 4446 4448
imp 4449 89
all 4450
imp 4451 89
imp 4452 89
imp 4445 4453
imp 4454 89
= 929 3976
imp 4456 89
all 4457
imp 4458 89
+ 3982 379
= 3981 4460
imp 4461 89
all 4462
imp 4463 89
imp 4464 89
imp 4459 4465
imp 4466 89
= 577 2897
imp 4468 89
all 4469
imp 4470 89
+ 2903 127
= 2902 4472
imp 4473 89
all 4474
imp 4475 89
imp 4476 89
imp 4471 4477
imp 4478 89
= 680 2914
imp 4480 89
all 4481
imp 4482 89
+ 2920 112
= 2919 4484
imp 4485 89
all 4486
imp 4487 89
imp 4488 89
imp 4483 4489
imp 4490 89
* 2435 3688
s 4492
= 2362 4493
imp 4494 89
all 4495
imp 4496 89
* 1 4493
+ 4498 2360
= 3981 4499
imp 4500 89
all 4501
imp 4502 89
imp 4503 89
imp 4497 4504
imp 4505 89
= 2453 4028
imp 4507 89
all 4508
imp 4509 89
+ 4033 2451
= 2902 4511
imp 4512 89
all 4513
imp 4514 89
imp 4515 89
imp 4510 4516
imp 4517 89
= 2471 2964
imp 4519 89
all 4520
imp 4521 89
+ 2969 2469
= 2919 4523
imp 4524 89
all 4525
imp 4526 89
imp 4527 89
imp 4522 4528
imp 4529 89
imp 4530 89
imp 4518 4531
imp 4532 89
imp 4533 89
imp 4506 4534
imp 4535 89
imp 2434 4536
imp 1121 4537
imp 4491 4538
imp 4479 4539
imp 4467 4540
imp 4455 4541
imp 4439 4542
all 4543
all 4544
all 4545
all 4546
all 4547
all 4548
all 4549
imp 4550 2507
imp 4435 4551
imp 4401 4552
imp 4386 4553
imp 4371 4554
imp 3924 4555
imp 4354 4556
imp 4342 4557
all 4558
all 4559
* 51 2929
s 4561
= 231 4562
imp 4563 89
all 4564
imp 4565 89
* 1 4562
+ 4567 0
= 2936 4568
imp 4569 89
all 4570
imp 4571 89
imp 4572 89
imp 4566 4573
imp 4574 89
= 733 4096
imp 4576 89
all 4577
imp 4578 89
+ 4101 51
= 2953 4580
imp 4581 89
all 4582
imp 4583 89
imp 4584 89
imp 4579 4585
imp 4586 89
* 3290 2929
s 4588
= 577 4589
imp 4590 89
all 4591
imp 4592 89
* 1 4589
+ 4594 127
= 2936 4595
imp 4596 89
all 4597
imp 4598 89
imp 4599 89
imp 4593 4600
imp 4601 89
* 3290 2946
s 4603
= 680 4604
imp 4605 89
all 4606
imp 4607 89
* 1 4604
+ 4609 112
= 2953 4610
imp 4611 89
all 4612
imp 4613 89
imp 4614 89
imp 4608 4615
imp 4616 89
* 3290 2295
s 4618
= 169 4619
imp 4620 89
all 4621
imp 4622 89
* 1 4619
+ 4624 17
= 2302 4625
imp 4626 89
all 4627
imp 4628 89
imp 4629 89
imp 4623 4630
imp 4631 89
= 1124 2912
imp 4633 89
all 4634
imp 4635 89
* 965 4446
s 4637
= 2294 4638
imp 4639 89
all 4640
imp 4641 89
v n33
* 1 4638
+ 4644 527
= 4643 4645
imp 4646 89
all 4647
imp 4648 89
imp 4649 89
imp 4642 4650
imp 4651 89
= 929 4208
imp 4653 89
all 4654
imp 4655 89
+ 4214 379
= 4213 4657
imp 4658 89
all 4659
imp 4660 89
imp 4661 89
imp 4656 4662
imp 4663 89
= 577 3683
imp 4665 89
all 4666
imp 4667 89
+ 3689 127
= 3688 4669
imp 4670 89
all 4671
imp 4672 89
imp 4673 89
imp 4668 4674
imp 4675 89
= 680 3699
imp 4677 89
all 4678
imp 4679 89
+ 3704 112
= 2895 4681
imp 4682 89
all 4683
imp 4684 89
imp 4685 89
imp 4680 4686
imp 4687 89
* 2435 3981
s 4689
= 2362 4690
imp 4691 89
all 4692
imp 4693 89
* 1 4690
+ 4695 2360
= 4213 4696
imp 4697 89
all 4698
imp 4699 89
imp 4700 89
imp 4694 4701
imp 4702 89
= 2453 4260
imp 4704 89
all 4705
imp 4706 89
+ 4265 2451
= 3688 4708
imp 4709 89
all 4710
imp 4711 89
imp 4712 89
imp 4707 4713
imp 4714 89
= 2471 3744
imp 4716 89
all 4717
imp 4718 89
+ 3749 2469
= 2895 4720
imp 4721 89
all 4722
imp 4723 89
imp 4724 89
imp 4719 4725
imp 4726 89
imp 4727 89
imp 4715 4728
imp 4729 89
imp 4730 89
imp 4703 4731
imp 4732 89
imp 2434 4733
imp 1121 4734
imp 4688 4735
imp 4676 4736
imp 4664 4737
imp 4652 4738
imp 4636 4739
all 4740
all 4741
all 4742
all 4743
all 4744
all 4745
all 4746
imp 4747 2507
imp 1026 4748
imp 4632 4749
imp 4617 4750
imp 4602 4751
imp 4121 4752
imp 4587 4753
imp 4575 4754
all 4755
all 4756
all 4757
* 51 2936
s 4759
= 231 4760
imp 4761 89
all 4762
imp 4763 89
* 1 4760
+ 4765 0
= 2912 4766
imp 4767 89
all 4768
imp 4769 89
imp 4770 89
imp 4764 4771
imp 4772 89
= 733 4329
imp 4774 89
all 4775
imp 4776 89
+ 4334 51
= 2929 4778
imp 4779 89
all 4780
imp 4781 89
imp 4782 89
imp 4777 4783
imp 4784 89
* 578 2936
s 4786
= 577 4787
imp 4788 89
all 4789
imp 4790 89
* 1 4787
+ 4792 127
= 2912 4793
imp 4794 89
all 4795
imp 4796 89
imp 4797 89
imp 4791 4798
imp 4799 89
* 578 2953
s 4801
= 680 4802
imp 4803 89
all 4804
imp 4805 89
* 1 4802
+ 4807 112
= 2929 4808
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
imp 4806 4813
imp 4814 89
* 578 2302
s 4816
= 169 4817
imp 4818 89
all 4819
imp 4820 89
* 1 4817
+ 4822 17
= 2946 4823
imp 4824 89
all 4825
imp 4826 89
imp 4827 89
imp 4821 4828
imp 4829 89
* 965 4643
s 4831
= 2294 4832
imp 4833 89
all 4834
imp 4835 89
v n34
* 1 4832
+ 4838 527
= 4837 4839
imp 4840 89
all 4841
imp 4842 89
imp 4843 89
imp 4836 4844
imp 4845 89
= 929 4441
imp 4847 89
all 4848
imp 4849 89
+ 4447 379
= 4446 4851
imp 4852 89
all 4853
imp 4854 89
imp 4855 89
imp 4850 4856
imp 4857 89
= 577 3976
imp 4859 89
all 4860
imp 4861 89
+ 3982 127
= 3981 4863
imp 4864 89
all 4865
imp 4866 89
imp 4867 89
imp 4862 4868
imp 4869 89
= 680 2897
imp 4871 89
all 4872
imp 4873 89
+ 2903 112
= 2902 4875
imp 4876 89
all 4877
imp 4878 89
imp 4879 89
imp 4874 4880
imp 4881 89
* 2435 4213
s 4883
= 2362 4884
imp 4885 89
all 4886
imp 4887 89
* 1 4884
+ 4889 2360
= 4446 4890
imp 4891 89
all 4892
imp 4893 89
imp 4894 89
imp 4888 4895
imp 4896 89
= 2453 4493
imp 4898 89
all 4899
imp 4900 89
+ 4498 2451
= 3981 4902
imp 4903 89
all 4904
imp 4905 89
imp 4906 89
imp 4901 4907
imp 4908 89
= 2471 4028
imp 4910 89
all 4911
imp 4912 89
+ 4033 2469
= 2902 4914
imp 4915 89
all 4916
imp 4917 89
imp 4918 89
imp 4913 4919
imp 4920 89
imp 4921 89
imp 4909 4922
imp 4923 89
imp 4924 89
imp 4897 4925
imp 4926 89
imp 2434 4927
imp 1121 4928
imp 4882 4929
imp 4870 4930
imp 4858 4931
imp 4846 4932
imp 2293 4933
all 4934
all 4935
all 4936
all 4937
all 4938
all 4939
all 4940
imp 4941 2507
imp 1026 4942
imp 4830 4943
imp 4815 4944
imp 4800 4945
imp 4354 4946
imp 4785 4947
imp 4773 4948
all 4949
all 4950
all 4951
all 4952
* 51 2912
s 4954
= 231 4955
imp 4956 89
all 4957
imp 4958 89
* 1 4955
+ 4960 0
= 2919 4961
imp 4962 89
all 4963
imp 4964 89
imp 4965 89
imp 4959 4966
imp 4967 89
= 733 4562
imp 4969 89
all 4970
imp 4971 89
+ 4567 51
= 2936 4973
imp 4974 89
all 4975
imp 4976 89
imp 4977 89
imp 4972 4978
imp 4979 89
= 2953 2237
imp 4981 89
all 4982
imp 4983 89
imp 4984 89
imp 2235 4985
imp 4986 89
* 578 2912
s 4988
= 577 4989
imp 4990 89
all 4991
imp 4992 89
* 1 4989
+ 4994 127
= 2919 4995
imp 4996 89
all 4997
imp 4998 89
imp 4999 89
imp 4993 5000
imp 5001 89
* 578 2929
s 5003
= 680 5004
imp 5005 89
all 5006
imp 5007 89
* 1 5004
+ 5009 112
= 2936 5010
imp 5011 89
all 5012
imp 5013 89
imp 5014 89
imp 5008 5015
imp 5016 89
= 2953 2282
imp 5018 89
all 5019
imp 5020 89
imp 5021 89
imp 2280 5022
imp 5023 89
* 965 4837
s 5025
= 2294 5026
imp 5027 89
all 5028
imp 5029 89
v n35
* 1 5026
+ 5032 527
= 5031 5033
imp 5034 89
all 5035
imp 5036 89
imp 5037 89
imp 5030 5038
imp 5039 89
= 929 4638
imp 5041 89
all 5042
imp 5043 89
+ 4644 379
= 4643 5045
imp 5046 89
all 5047
imp 5048 89
imp 5049 89
imp 5044 5050
imp 5051 89
= 577 4208
imp 5053 89
all 5054
imp 5055 89
+ 4214 127
= 4213 5057
imp 5058 89
all 5059
imp 5060 89
imp 5061 89
imp 5056 5062
imp 5063 89
= 3688 2352
imp 5065 89
all 5066
imp 5067 89
imp 5068 89
imp 2350 5069
imp 5070 89
* 2435 4446
s 5072
= 2362 5073
imp 5074 89
all 5075
imp 5076 89
* 1 5073
+ 5078 2360
= 4643 5079
imp 5080 89
all 5081
imp 5082 89
imp 5083 89
imp 5077 5084
imp 5085 89
= 2453 4690
imp 5087 89
all 5088
imp 5089 89
+ 4695 2451
= 4213 5091
imp 5092 89
all 5093
imp 5094 89
imp 5095 89
imp 5090 5096
imp 5097 89
= 3688 2479
imp 5099 89
all 5100
imp 5101 89
imp 5102 89
imp 2477 5103
imp 5104 89
imp 5105 89
imp 5098 5106
imp 5107 89
imp 5108 89
imp 5086 5109
imp 5110 89
imp 2434 5111
imp 1121 5112
imp 5071 5113
imp 5064 5114
imp 5052 5115
imp 5040 5116
imp 2293 5117
all 5118
all 5119
all 5120
all 5121
all 5122
all 5123
all 5124
imp 5125 2507
imp 1026 5126
imp 5024 5127
imp 5017 5128
imp 5002 5129
imp 4987 5130
imp 4980 5131
imp 4968 5132
all 5133
all 5134
all 5135
all 5136
all 5137
* 51 2919
s 5139
= 231 5140
imp 5141 89
all 5142
imp 5143 89
* 1 5140
+ 5145 0
= 2895 5146
imp 5147 89
all 5148
imp 5149 89
imp 5150 89
imp 5144 5151
imp 5152 89
= 733 4760
imp 5154 89
all 5155
imp 5156 89
+ 4765 51
= 2912 5158
imp 5159 89
all 5160
imp 5161 89
imp 5162 89
imp 5157 5163
imp 5164 89
* 578 2919
s 5166
= 577 5167
imp 5168 89
all 5169
imp 5170 89
* 1 5167
+ 5172 127
= 2895 5173
imp 5174 89
all 5175
imp 5176 89
imp 5177 89
imp 5171 5178
imp 5179 89
= 680 4787
imp 5181 89
all 5182
imp 5183 89
+ 4792 112
= 2912 5185
imp 5186 89
all 5187
imp 5188 89
imp 5189 89
imp 5184 5190
imp 5191 89
* 965 5031
s 5193
= 2294 5194
imp 5195 89
all 5196
imp 5197 89
v n36
* 1 5194
+ 5200 527
= 5199 5201
imp 5202 89
all 5203
imp 5204 89
imp 5205 89
imp 5198 5206
imp 5207 89
= 929 4832
imp 5209 89
all 5210
imp 5211 89
+ 4838 379
= 4837 5213
imp 5214 89
all 5215
imp 5216 89
imp 5217 89
imp 5212 5218
imp 5219 89
= 577 4441
imp 5221 89
all 5222
imp 5223 89
+ 4447 127
= 4446 5225
imp 5226 89
all 5227
imp 5228 89
imp 5229 89
imp 5224 5230
imp 5231 89
* 2435 4643
s 5233
= 2362 5234
imp 5235 89
all 5236
imp 5237 89
* 1 5234
+ 5239 2360
= 4837 5240
imp 5241 89
all 5242
imp 5243 89
imp 5244 89
imp 5238 5245
imp 5246 89
= 2453 4884
imp 5248 89
all 5249
imp 5250 89
+ 4889 2451
= 4446 5252
imp 5253 89
all 5254
imp 5255 89
imp 5256 89
imp 5251 5257
imp 5258 89
imp 5259 2487
imp 5260 89
imp 5261 89
imp 5247 5262
imp 5263 89
imp 2434 5264
imp 1121 5265
imp 2359 5266
imp 5232 5267
imp 5220 5268
imp 5208 5269
imp 2293 5270
all 5271
all 5272
all 5273
all 5274
all 5275
all 5276
all 5277
imp 5278 2507
imp 1026 5279
imp 2289 5280
imp 5192 5281
imp 5180 5282
imp 2244 5283
imp 5165 5284
imp 5153 5285
all 5286
all 5287
all 5288
all 5289
all 5290
all 5291
* 51 2895
s 5293
= 231 5294
imp 5295 89
all 5296
imp 5297 89
* 1 5294
+ 5299 0
= 2902 5300
imp 5301 89
all 5302
imp 5303 89
imp 5304 89
imp 5298 5305
imp 5306 89
= 2919 2222
imp 5308 89
all 5309
imp 5310 89
imp 5311 89
imp 2220 5312
imp 5313 89
* 578 2895
s 5315
= 577 5316
imp 5317 89
all 5318
imp 5319 89
* 1 5316
+ 5321 127
= 2902 5322
imp 5323 89
all 5324
imp 5325 89
imp 5326 89
imp 5320 5327
imp 5328 89
= 2919 2267
imp 5330 89
all 5331
imp 5332 89
imp 5333 89
imp 2265 5334
imp 5335 89
* 965 5199
s 5337
= 2294 5338
imp 5339 89
all 5340
imp 5341 89
v n37
* 1 5338
+ 5344 527
= 5343 5345
imp 5346 89
all 5347
imp 5348 89
imp 5349 89
imp 5342 5350
imp 5351 89
= 929 5026
imp 5353 89
all 5354
imp 5355 89
+ 5032 379
= 5031 5357
imp 5358 89
all 5359
imp 5360 89
imp 5361 89
imp 5356 5362
imp 5363 89
= 4643 2337
imp 5365 89
all 5366
imp 5367 89
imp 5368 89
imp 2334 5369
imp 5370 89
* 2435 4837
s 5372
= 2362 5373
imp 5374 89
all 5375
imp 5376 89
* 1 5373
+ 5378 2360
= 5031 5379
imp 5380 89
all 5381
imp 5382 89
imp 5383 89
imp 5377 5384
imp 5385 89
= 4643 2461
imp 5387 89
all 5388
imp 5389 89
imp 5390 89
imp 2459 5391
imp 5392 89
imp 5393 2487
imp 5394 89
imp 5395 89
imp 5386 5396
imp 5397 89
imp 2434 5398
imp 1121 5399
imp 2359 5400
imp 5371 5401
imp 5364 5402
imp 5352 5403
imp 2293 5404
all 5405
all 5406
all 5407
all 5408
all 5409
all 5410
all 5411
imp 5412 2507
imp 1026 5413
imp 2289 5414
imp 5336 5415
imp 5329 5416
imp 2244 5417
imp 5314 5418
imp 5307 5419
all 5420
all 5421
all 5422
all 5423
all 5424
all 5425
all 5426
* 51 2902
s 5428
= 231 5429
imp 5430 89
all 5431
imp 5432 89
* 1 5429
+ 5434 0
= 3688 5435
imp 5436 89
all 5437
imp 5438 89
imp 5439 89
imp 5433 5440
imp 5441 89
* 578 2902
s 5443
= 577 5444
imp 5445 89
all 5446
imp 5447 89
* 1 5444
+ 5449 127
= 3688 5450
imp 5451 89
all 5452
imp 5453 89
imp 5454 89
imp 5448 5455
imp 5456 89
* 965 5343
s 5458
= 2294 5459
imp 5460 89
all 5461
imp 5462 89
v n38
* 1 5459
+ 5465 527
= 5464 5466
imp 5467 89
all 5468
imp 5469 89
imp 5470 89
imp 5463 5471
imp 5472 89
= 929 5194
imp 5474 89
all 5475
imp 5476 89
+ 5200 379
= 5199 5478
imp 5479 89
all 5480
imp 5481 89
imp 5482 89
imp 5477 5483
imp 5484 89
* 2435 5031
s 5486
= 2362 5487
imp 5488 89
all 5489
imp 5490 89
* 1 5487
+ 5492 2360
= 5199 5493
imp 5494 89
all 5495
imp 5496 89
imp 5497 89
imp 5491 5498
imp 5499 89
imp 5500 2490
imp 5501 89
imp 2434 5502
imp 1121 5503
imp 2359 5504
imp 2344 5505
imp 5485 5506
imp 5473 5507
imp 2293 5508
all 5509
all 5510
all 5511
all 5512
all 5513
all 5514
all 5515
imp 5516 2507
imp 1026 5517
imp 2289 5518
imp 2274 5519
imp 5457 5520
imp 2244 5521
imp 2229 5522
imp 5442 5523
all 5524
all 5525
all 5526
all 5527
all 5528
all 5529
all 5530
all 5531
= 3981 2207
imp 5533 89
all 5534
imp 5535 89
imp 5536 89
imp 2205 5537
imp 5538 89
= 3981 2252
imp 5540 89
all 5541
imp 5542 89
imp 5543 89
imp 2250 5544
imp 5545 89
* 965 5464
s 5547
= 2294 5548
imp 5549 89
all 5550
imp 5551 89
v n39
* 1 5548
+ 5554 527
= 5553 5555
imp 5556 89
all 5557
imp 5558 89
imp 5559 89
imp 5552 5560
imp 5561 89
= 5343 2321
imp 5563 89
all 5564
imp 5565 89
imp 5566 89
imp 2318 5567
imp 5568 89
= 5343 2443
imp 5570 89
all 5571
imp 5572 89
imp 5573 89
imp 2441 5574
imp 5575 89
imp 5576 2490
imp 5577 89
imp 2434 5578
imp 1121 5579
imp 2359 5580
imp 2344 5581
imp 5569 5582
imp 5562 5583
imp 2293 5584
all 5585
all 5586
all 5587
all 5588
all 5589
all 5590
all 5591
imp 5592 2507
imp 1026 5593
imp 2289 5594
imp 2274 5595
imp 5546 5596
imp 2244 5597
imp 2229 5598
imp 5539 5599
all 5600
all 5601
all 5602
all 5603
all 5604
all 5605
all 5606
all 5607
all 5608
* 965 5553
s 5610
= 2294 5611
imp 5612 89
all 5613
imp 5614 89
v n40
* 1 5611
+ 5617 527
= 5616 5618
imp 5619 89
all 5620
imp 5621 89
imp 5622 89
imp 5615 5623
imp 5624 89
imp 5625 2497
imp 2293 5626
all 5627
all 5628
all 5629
all 5630
all 5631
all 5632
all 5633
imp 5634 2507
imp 1026 5635
imp 2289 5636
imp 2274 5637
imp 2259 5638
imp 2244 5639
imp 2229 5640
imp 2214 5641
all 5642
all 5643
all 5644
all 5645
all 5646
all 5647
all 5648
all 5649
all 5650
all 5651
v n41
= 5653 2304
imp 5654 89
all 5655
imp 5656 89
imp 5657 89
imp 2301 5658
imp 5659 89
imp 5660 2497
imp 2293 5661
all 5662
all 5663
all 5664
all 5665
all 5666
all 5667
all 5668
imp 5669 2507
imp 1026 5670
imp 2289 5671
imp 2274 5672
imp 2259 5673
imp 2244 5674
imp 2229 5675
imp 2214 5676
all 5677
all 5678
all 5679
all 5680
all 5681
all 5682
all 5683
all 5684
all 5685
all 5686
all 5687
spec 2527 2946 3396
spec 5688 2302 5689
spec 5652 2295 5690
spec 5609 2319 5691
spec 5532 2312 5692
spec 5427 2335 5693
spec 5292 1138 5694
spec 5138 1175 5695
spec 4953 1146 5696
spec 4758 1062 5697
spec 4560 921 5698
spec 4327 794 5699
spec 4094 379 5700
mp 3897 5701 3396
mp 3882 5702 3396
mp 3867 5703 3396
mp 3852 5704 3396
mp 3837 5705 3396
mp 3822 5706 3396
mp 3672 5707 3396
s 2946
= 1124 5709
imp 5710 89
all 5711
imp 5712 89
s 2953
= 2642 5714
imp 5715 89
all 5716
imp 5717 89
* 930 3688
s 5719
= 1124 5720
imp 5721 89
all 5722
imp 5723 89
* 1 5720
+ 5725 534
= 3981 5726
imp 5727 89
all 5728
imp 5729 89
imp 5730 89
imp 5724 5731
imp 5732 89
* 930 2895
s 5734
= 2294 5735
imp 5736 89
all 5737
imp 5738 89
* 1 5735
+ 5740 527
= 2902 5741
imp 5742 89
all 5743
imp 5744 89
imp 5745 89
imp 5739 5746
imp 5747 89
* 930 2912
s 5749
= 929 5750
imp 5751 89
all 5752
imp 5753 89
* 1 5750
+ 5755 379
= 2919 5756
imp 5757 89
all 5758
imp 5759 89
imp 5760 89
imp 5754 5761
imp 5762 89
* 930 2929
s 5764
= 577 5765
imp 5766 89
all 5767
imp 5768 89
* 1 5765
+ 5770 127
= 2936 5771
imp 5772 89
all 5773
imp 5774 89
imp 5775 89
imp 5769 5776
imp 5777 89
+ 527 534
s 5779
+ 5780 1
= 5781 534
imp 5782 89
all 5783
imp 5784 89
imp 5785 191
= 2649 5779
imp 5787 89
all 5788
imp 5789 89
+ 794 921
= 2654 5791
= 169 3244
imp 5793 89
all 5794
imp 5795 89
imp 5796 772
all 5797
all 5798
+ 1183 1146
s 5800
* 5801 5
s 5802
= 929 5803
imp 5804 89
all 5805
imp 5806 89
* 1 5803
+ 5808 379
= 17 5809
imp 5810 89
all 5811
imp 5812 89
imp 5813 89
imp 5807 5814
imp 5815 89
imp 5816 89
imp 5799 5817
imp 5818 89
imp 5819 89
imp 748 5820
imp 5821 89
imp 5822 89
all 5823
imp 5824 89
imp 5825 89
all 5826
imp 5827 89
imp 2714 1618
imp 5829 89
imp 5830 89
imp 5828 5831
imp 5832 89
imp 5833 89
imp 5792 5834
imp 5835 89
imp 5836 89
all 5837
imp 5838 89
imp 5839 89
all 5840
imp 5841 89
imp 5842 89
all 5843
imp 5844 89
imp 5845 89
all 5846
imp 5847 89
imp 5790 5848
imp 5849 89
imp 5786 5850
imp 5851 89
s 930
* 5853 2895
s 5854
= 5781 5855
imp 5856 89
all 5857
imp 5858 89
* 1 5855
+ 5860 5779
= 2902 5861
imp 5862 89
all 5863
imp 5864 89
imp 5865 89
imp 5859 5866
imp 5867 89
* 112 379
s 5869
+ 5870 1
* 5853 2912
s 5872
= 5871 5873
imp 5874 89
all 5875
imp 5876 89
* 1 5873
+ 5878 5869
= 2919 5879
imp 5880 89
all 5881
imp 5882 89
imp 5883 89
imp 5877 5884
imp 5885 89
* 5 127
s 5887
+ 5888 1
* 5853 2929
s 5890
= 5889 5891
imp 5892 89
all 5893
imp 5894 89
* 1 5891
+ 5896 5887
= 2936 5897
imp 5898 89
all 5899
imp 5900 89
imp 5901 89
imp 5895 5902
imp 5903 89
imp 5904 89
imp 5886 5905
imp 5906 89
imp 5907 89
imp 5868 5908
imp 5909 89
imp 5852 5910
imp 1097 5911
imp 5778 5912
imp 5763 5913
imp 5748 5914
imp 5733 5915
imp 5718 5916
s 2929
= 3076 5918
imp 5919 89
all 5920
imp 5921 89
* 1070 3981
s 5923
= 2642 5924
imp 5925 89
all 5926
imp 5927 89
* 1 5924
+ 5929 705
= 4213 5930
imp 5931 89
all 5932
imp 5933 89
imp 5934 89
imp 5928 5935
imp 5936 89
* 1070 2902
s 5938
= 1124 5939
imp 5940 89
all 5941
imp 5942 89
* 1 5939
+ 5944 534
= 3688 5945
imp 5946 89
all 5947
imp 5948 89
imp 5949 89
imp 5943 5950
imp 5951 89
* 1070 2919
s 5953
= 2294 5954
imp 5955 89
all 5956
imp 5957 89
* 1 5954
+ 5959 527
= 2895 5960
imp 5961 89
all 5962
imp 5963 89
imp 5964 89
imp 5958 5965
imp 5966 89
* 1070 2936
s 5968
= 929 5969
imp 5970 89
all 5971
imp 5972 89
* 1 5969
+ 5974 379
= 2912 5975
imp 5976 89
all 5977
imp 5978 89
imp 5979 89
imp 5973 5980
imp 5981 89
+ 534 705
s 5983
+ 5984 1
= 5985 705
imp 5986 89
all 5987
imp 5988 89
imp 5989 191
= 2796 5983
imp 5991 89
all 5992
imp 5993 89
+ 1062 112
+ 921 1062
= 5995 5996
+ 1138 2335
= 169 5998
imp 5999 89
all 6000
imp 6001 89
imp 6002 772
all 6003
all 6004
s 2374
* 6006 5
s 6007
= 929 6008
imp 6009 89
all 6010
imp 6011 89
* 1 6008
+ 6013 379
= 17 6014
imp 6015 89
all 6016
imp 6017 89
imp 6018 89
imp 6012 6019
imp 6020 89
imp 6021 89
imp 6005 6022
imp 6023 89
imp 6024 89
imp 748 6025
imp 6026 89
imp 6027 89
all 6028
imp 6029 89
imp 6030 89
all 6031
imp 6032 89
= 577 2665
imp 6034 89
all 6035
imp 6036 89
+ 2670 127
= 17 6038
imp 6039 89
all 6040
imp 6041 89
imp 6042 89
imp 6037 6043
imp 6044 89
imp 6045 89
imp 2662 6046
imp 6047 89
imp 6048 89
imp 748 6049
imp 6050 89
imp 6051 89
all 6052
imp 6053 89
imp 6054 89
all 6055
imp 6056 89
imp 6057 1618
imp 6058 89
imp 6059 89
imp 6033 6060
imp 6061 89
imp 6062 89
imp 5997 6063
imp 6064 89
imp 6065 89
all 6066
imp 6067 89
imp 6068 89
all 6069
imp 6070 89
imp 6071 89
all 6072
imp 6073 89
imp 6074 89
all 6075
imp 6076 89
imp 5994 6077
imp 6078 89
imp 5990 6079
imp 6080 89
* 1921 2902
s 6082
= 5985 6083
imp 6084 89
all 6085
imp 6086 89
* 1 6083
+ 6088 5983
= 3688 6089
imp 6090 89
all 6091
imp 6092 89
imp 6093 89
imp 6087 6094
imp 6095 89
* 17 527
s 6097
+ 6098 1
* 1921 2919
s 6100
= 6099 6101
imp 6102 89
all 6103
imp 6104 89
* 1 6101
+ 6106 6097
= 2895 6107
imp 6108 89
all 6109
imp 6110 89
imp 6111 89
imp 6105 6112
imp 6113 89
* 5 379
s 6115
+ 6116 1
* 1921 2936
s 6118
= 6117 6119
imp 6120 89
all 6121
imp 6122 89
* 1 6119
+ 6124 6115
= 2912 6125
imp 6126 89
all 6127
imp 6128 89
imp 6129 89
imp 6123 6130
imp 6131 89
imp 6132 89
imp 6114 6133
imp 6134 89
imp 6135 89
imp 6096 6136
imp 6137 89
imp 6081 6138
imp 1538 6139
imp 5982 6140
imp 5967 6141
imp 5952 6142
imp 5937 6143
imp 5922 6144
all 6145
s 2936
= 3060 6147
imp 6148 89
all 6149
imp 6150 89
* 1511 4213
s 6152
= 3076 6153
imp 6154 89
all 6155
imp 6156 89
* 1 6153
+ 6158 794
= 4446 6159
imp 6160 89
all 6161
imp 6162 89
imp 6163 89
imp 6157 6164
imp 6165 89
* 1511 3688
s 6167
= 2642 6168
imp 6169 89
all 6170
imp 6171 89
* 1 6168
+ 6173 705
= 3981 6174
imp 6175 89
all 6176
imp 6177 89
imp 6178 89
imp 6172 6179
imp 6180 89
* 1511 2895
s 6182
= 1124 6183
imp 6184 89
all 6185
imp 6186 89
* 1 6183
+ 6188 534
= 2902 6189
imp 6190 89
all 6191
imp 6192 89
imp 6193 89
imp 6187 6194
imp 6195 89
* 1511 2912
s 6197
= 680 6198
imp 6199 89
all 6200
imp 6201 89
* 1 6198
+ 6203 112
= 2919 6204
imp 6205 89
all 6206
imp 6207 89
imp 6208 89
imp 6202 6209
imp 6210 89
s 2372
+ 6212 1
= 6213 794
imp 6214 89
all 6215
imp 6216 89
imp 6217 191
+ 794 1
= 6219 2372
imp 6220 89
all 6221
imp 6222 89
+ 1183 112
= 6224 2382
+ 2335 2312
= 169 6226
imp 6227 89
all 6228
imp 6229 89
imp 6230 772
all 6231
all 6232
s 3244
* 6234 5
s 6235
= 929 6236
imp 6237 89
all 6238
imp 6239 89
* 1 6236
+ 6241 379
= 17 6242
imp 6243 89
all 6244
imp 6245 89
imp 6246 89
imp 6240 6247
imp 6248 89
imp 6249 89
imp 6233 6250
imp 6251 89
imp 6252 89
imp 748 6253
imp 6254 89
imp 6255 89
all 6256
imp 6257 89
imp 6258 89
all 6259
imp 6260 89
= 577 3425
imp 6262 89
all 6263
imp 6264 89
+ 3430 127
= 17 6266
imp 6267 89
all 6268
imp 6269 89
imp 6270 89
imp 6265 6271
imp 6272 89
imp 6273 89
imp 3422 6274
imp 6275 89
imp 6276 89
imp 748 6277
imp 6278 89
imp 6279 89
all 6280
imp 6281 89
imp 6282 89
all 6283
imp 6284 89
imp 6285 1618
imp 6286 89
imp 6287 89
imp 6261 6288
imp 6289 89
imp 6290 89
imp 6225 6291
imp 6292 89
imp 6293 89
all 6294
imp 6295 89
imp 6296 89
all 6297
imp 6298 89
imp 6299 89
all 6300
imp 6301 89
imp 6302 89
all 6303
imp 6304 89
imp 6223 6305
imp 6306 89
imp 6218 6307
imp 6308 89
* 1587 3688
s 6310
= 6213 6311
imp 6312 89
all 6313
imp 6314 89
* 1 6311
+ 6316 2372
= 3981 6317
imp 6318 89
all 6319
imp 6320 89
imp 6321 89
imp 6315 6322
imp 6323 89
* 17 534
s 6325
+ 6326 1
* 1587 2895
s 6328
= 6327 6329
imp 6330 89
all 6331
imp 6332 89
* 1 6329
+ 6334 6325
= 2902 6335
imp 6336 89
all 6337
imp 6338 89
imp 6339 89
imp 6333 6340
imp 6341 89
* 1587 2912
s 6343
= 2471 6344
imp 6345 89
all 6346
imp 6347 89
* 1 6344
+ 6349 2469
= 2919 6350
imp 6351 89
all 6352
imp 6353 89
imp 6354 89
imp 6348 6355
imp 6356 89
imp 6357 89
imp 6342 6358
imp 6359 89
imp 6360 89
imp 6324 6361
imp 6362 89
imp 6309 6363
imp 2120 6364
imp 6211 6365
imp 6196 6366
imp 6181 6367
imp 6166 6368
imp 6151 6369
all 6370
all 6371
s 2912
= 3044 6373
imp 6374 89
all 6375
imp 6376 89
* 1476 4446
s 6378
= 3060 6379
imp 6380 89
all 6381
imp 6382 89
* 1 6379
+ 6384 921
= 4643 6385
imp 6386 89
all 6387
imp 6388 89
imp 6389 89
imp 6383 6390
imp 6391 89
* 1476 3981
s 6393
= 3076 6394
imp 6395 89
all 6396
imp 6397 89
* 1 6394
+ 6399 794
= 4213 6400
imp 6401 89
all 6402
imp 6403 89
imp 6404 89
imp 6398 6405
imp 6406 89
* 1476 2902
s 6408
= 577 6409
imp 6410 89
all 6411
imp 6412 89
* 1 6409
+ 6414 127
= 3688 6415
imp 6416 89
all 6417
imp 6418 89
imp 6419 89
imp 6413 6420
imp 6421 89
* 1476 2919
s 6423
= 680 6424
imp 6425 89
all 6426
imp 6427 89
* 1 6424
+ 6429 112
= 2895 6430
imp 6431 89
all 6432
imp 6433 89
imp 6434 89
imp 6428 6435
imp 6436 89
s 5791
+ 6438 1
= 6439 921
imp 6440 89
all 6441
imp 6442 89
imp 6443 191
+ 921 1
= 6445 5791
imp 6446 89
all 6447
imp 6448 89
+ 1146 112
= 6450 5800
= 169 3254
imp 6452 89
all 6453
imp 6454 89
imp 6455 772
all 6456
all 6457
s 5998
* 6459 5
s 6460
= 929 6461
imp 6462 89
all 6463
imp 6464 89
* 1 6461
+ 6466 379
= 17 6467
imp 6468 89
all 6469
imp 6470 89
imp 6471 89
imp 6465 6472
imp 6473 89
imp 6474 89
imp 6458 6475
imp 6476 89
imp 6477 89
imp 748 6478
imp 6479 89
imp 6480 89
all 6481
imp 6482 89
imp 6483 89
all 6484
imp 6485 89
= 577 4177
imp 6487 89
all 6488
imp 6489 89
+ 4182 127
= 17 6491
imp 6492 89
all 6493
imp 6494 89
imp 6495 89
imp 6490 6496
imp 6497 89
imp 6498 89
imp 4175 6499
imp 6500 89
imp 6501 89
imp 748 6502
imp 6503 89
imp 6504 89
all 6505
imp 6506 89
imp 6507 89
all 6508
imp 6509 89
imp 6510 1618
imp 6511 89
imp 6512 89
imp 6486 6513
imp 6514 89
imp 6515 89
imp 6451 6516
imp 6517 89
imp 6518 89
all 6519
imp 6520 89
imp 6521 89
all 6522
imp 6523 89
imp 6524 89
all 6525
imp 6526 89
imp 6527 89
all 6528
imp 6529 89
imp 6449 6530
imp 6531 89
imp 6444 6532
imp 6533 89
* 1658 3981
s 6535
= 6439 6536
imp 6537 89
all 6538
imp 6539 89
* 1 6536
+ 6541 5791
= 4213 6542
imp 6543 89
all 6544
imp 6545 89
imp 6546 89
imp 6540 6547
imp 6548 89
* 1658 2902
s 6550
= 2453 6551
imp 6552 89
all 6553
imp 6554 89
* 1 6551
+ 6556 2451
= 3688 6557
imp 6558 89
all 6559
imp 6560 89
imp 6561 89
imp 6555 6562
imp 6563 89
* 1658 2919
s 6565
= 2471 6566
imp 6567 89
all 6568
imp 6569 89
* 1 6566
+ 6571 2469
= 2895 6572
imp 6573 89
all 6574
imp 6575 89
imp 6576 89
imp 6570 6577
imp 6578 89
imp 6579 89
imp 6564 6580
imp 6581 89
imp 6582 89
imp 6549 6583
imp 6584 89
imp 6534 6585
imp 1211 6586
imp 6437 6587
imp 6422 6588
imp 6407 6589
imp 6392 6590
imp 6377 6591
all 6592
all 6593
all 6594
s 2919
= 3028 6596
imp 6597 89
all 6598
imp 6599 89
* 1184 4643
s 6601
= 3044 6602
imp 6603 89
all 6604
imp 6605 89
* 1 6602
+ 6607 1062
= 4837 6608
imp 6609 89
all 6610
imp 6611 89
imp 6612 89
imp 6606 6613
imp 6614 89
* 1184 4213
s 6616
= 929 6617
imp 6618 89
all 6619
imp 6620 89
* 1 6617
+ 6622 379
= 4446 6623
imp 6624 89
all 6625
imp 6626 89
imp 6627 89
imp 6621 6628
imp 6629 89
* 1184 3688
s 6631
= 577 6632
imp 6633 89
all 6634
imp 6635 89
* 1 6632
+ 6637 127
= 3981 6638
imp 6639 89
all 6640
imp 6641 89
imp 6642 89
imp 6636 6643
imp 6644 89
* 1184 2895
s 6646
= 680 6647
imp 6648 89
all 6649
imp 6650 89
* 1 6647
+ 6652 112
= 2902 6653
imp 6654 89
all 6655
imp 6656 89
imp 6657 89
imp 6651 6658
imp 6659 89
+ 379 1062
s 6661
+ 6662 1
= 6663 1062
imp 6664 89
all 6665
imp 6666 89
imp 6667 191
+ 1062 1
= 6669 6661
imp 6670 89
all 6671
imp 6672 89
+ 1175 112
+ 705 1175
= 6674 6675
+ 1146 2295
= 169 6677
imp 6678 89
all 6679
imp 6680 89
imp 6681 772
all 6682
all 6683
+ 1062 2312
s 6685
* 6686 5
s 6687
= 929 6688
imp 6689 89
all 6690
imp 6691 89
* 1 6688
+ 6693 379
= 17 6694
imp 6695 89
all 6696
imp 6697 89
imp 6698 89
imp 6692 6699
imp 6700 89
imp 6701 89
imp 6684 6702
imp 6703 89
imp 6704 89
imp 748 6705
imp 6706 89
imp 6707 89
all 6708
imp 6709 89
imp 6710 89
all 6711
imp 6712 89
= 577 4410
imp 6714 89
all 6715
imp 6716 89
+ 4415 127
= 17 6718
imp 6719 89
all 6720
imp 6721 89
imp 6722 89
imp 6717 6723
imp 6724 89
imp 6725 89
imp 4408 6726
imp 6727 89
imp 6728 89
imp 748 6729
imp 6730 89
imp 6731 89
all 6732
imp 6733 89
imp 6734 89
all 6735
imp 6736 89
imp 6737 1618
imp 6738 89
imp 6739 89
imp 6713 6740
imp 6741 89
imp 6742 89
imp 6676 6743
imp 6744 89
imp 6745 89
all 6746
imp 6747 89
imp 6748 89
all 6749
imp 6750 89
imp 6751 89
all 6752
imp 6753 89
imp 6754 89
all 6755
imp 6756 89
imp 6673 6757
imp 6758 89
imp 6668 6759
imp 6760 89
s 1184
* 6762 4213
s 6763
= 6663 6764
imp 6765 89
all 6766
imp 6767 89
* 1 6764
+ 6769 6661
= 4446 6770
imp 6771 89
all 6772
imp 6773 89
imp 6774 89
imp 6768 6775
imp 6776 89
* 6762 3688
s 6778
= 2453 6779
imp 6780 89
all 6781
imp 6782 89
* 1 6779
+ 6784 2451
= 3981 6785
imp 6786 89
all 6787
imp 6788 89
imp 6789 89
imp 6783 6790
imp 6791 89
* 6762 2895
s 6793
= 2471 6794
imp 6795 89
all 6796
imp 6797 89
* 1 6794
+ 6799 2469
= 2902 6800
imp 6801 89
all 6802
imp 6803 89
imp 6804 89
imp 6798 6805
imp 6806 89
imp 6807 89
imp 6792 6808
imp 6809 89
imp 6810 89
imp 6777 6811
imp 6812 89
imp 6761 6813
imp 2714 6814
imp 6660 6815
imp 6645 6816
imp 6630 6817
imp 6615 6818
imp 6600 6819
all 6820
all 6821
all 6822
all 6823
s 2895
= 3925 6825
imp 6826 89
all 6827
imp 6828 89
* 1147 4837
s 6830
= 2294 6831
imp 6832 89
all 6833
imp 6834 89
* 1 6831
+ 6836 527
= 5031 6837
imp 6838 89
all 6839
imp 6840 89
imp 6841 89
imp 6835 6842
imp 6843 89
* 1147 4446
s 6845
= 929 6846
imp 6847 89
all 6848
imp 6849 89
* 1 6846
+ 6851 379
= 4643 6852
imp 6853 89
all 6854
imp 6855 89
imp 6856 89
imp 6850 6857
imp 6858 89
* 1147 3981
s 6860
= 577 6861
imp 6862 89
all 6863
imp 6864 89
* 1 6861
+ 6866 127
= 4213 6867
imp 6868 89
all 6869
imp 6870 89
imp 6871 89
imp 6865 6872
imp 6873 89
* 1147 2902
s 6875
= 680 6876
imp 6877 89
all 6878
imp 6879 89
* 1 6876
+ 6881 112
= 3688 6882
imp 6883 89
all 6884
imp 6885 89
imp 6886 89
imp 6880 6887
imp 6888 89
* 3092 4446
s 6890
= 2362 6891
imp 6892 89
all 6893
imp 6894 89
* 1 6891
+ 6896 2360
= 4643 6897
imp 6898 89
all 6899
imp 6900 89
imp 6901 89
imp 6895 6902
imp 6903 89
* 3092 3981
s 6905
= 2453 6906
imp 6907 89
all 6908
imp 6909 89
* 1 6906
+ 6911 2451
= 4213 6912
imp 6913 89
all 6914
imp 6915 89
imp 6916 89
imp 6910 6917
imp 6918 89
* 3092 2902
s 6920
= 2471 6921
imp 6922 89
all 6923
imp 6924 89
* 1 6921
+ 6926 2469
= 3688 6927
imp 6928 89
all 6929
imp 6930 89
imp 6931 89
imp 6925 6932
imp 6933 89
imp 6934 89
imp 6919 6935
imp 6936 89
imp 6937 89
imp 6904 6938
imp 6939 89
imp 2434 6940
imp 1121 6941
imp 6889 6942
imp 6874 6943
imp 6859 6944
imp 6844 6945
imp 6829 6946
all 6947
all 6948
all 6949
all 6950
all 6951
s 2902
= 1124 6953
imp 6954 89
all 6955
imp 6956 89
= 680 3976
imp 6958 89
all 6959
imp 6960 89
+ 3982 112
= 3981 6962
imp 6963 89
all 6964
imp 6965 89
imp 6966 89
imp 6961 6967
imp 6968 89
= 2471 4493
imp 6970 89
all 6971
imp 6972 89
+ 4498 2469
= 3981 6974
imp 6975 89
all 6976
imp 6977 89
imp 6978 89
imp 6973 6979
imp 6980 89
imp 6981 89
imp 5259 6982
imp 6983 89
imp 6984 89
imp 5247 6985
imp 6986 89
imp 2434 6987
imp 1121 6988
imp 6969 6989
imp 5232 6990
imp 5220 6991
imp 5208 6992
imp 6957 6993
all 6994
all 6995
all 6996
all 6997
all 6998
all 6999
spec 7000 527 3396
spec 6952 379 7001
spec 6824 127 7002
spec 6595 112 7003
spec 6372 17 7004
spec 6146 5 7005
spec 5917 1 7006
+ 2946 1
= 7008 5709
imp 7009 89
all 7010
imp 7011 89
= 2642 2953
imp 7013 89
all 7014
imp 7015 89
+ 2953 1
= 7017 5
imp 7018 89
all 7019
imp 7020 89
= 2642 5
imp 7022 89
all 7023
imp 7024 89
imp 7021 7025
imp 7016 7026
= 3076 17
imp 7028 89
all 7029
imp 7030 89
= 3076 5
imp 7032 89
all 7033
imp 7034 89
imp 108 7035
imp 7031 7036
all 7037
spec 125 844 3396
spec 7038 2302 7039
spec 7027 2890 7040
mp 3681 7041 3396
spec 102 2302 3396
mp 7012 7042 7043
mp 5713 7007 7044
mp 3697 7045 3396
mp 3712 7046 3396
mp 3727 7047 3396
mp 3742 7048 3396
mp 1121 7049 3396
mp 2434 7050 3396
intro 7051
intro 7052
intro 7053
intro 7054
intro 7055
intro 7056
intro 7057
gen 7058
gen 7059
gen 7060
gen 7061
gen 7062
gen 7063
gen 7064
mp 3807 5708 7065
= 1 3484
* 1 921
= 7068 0
= 1 1062
refl 921
law 7071
subst 7070 921 0 3396 7072
spec 49 794 3396
subst 7069 0 921 7073 7074
refl 3607
law 7076
subst 7067 3607 0 7075 7077
subst 3633 3607 379 7066 7078
mp 3641 3677 7079
intro 7080
refl 0
law 7082
subst 191 0 921 3396 7083
mp 3460 7081 7084
intro 7085
mp 3628 3640 7086
mp 3465 3396 7087
+ 3484 0
= 7089 1
* 794 921
* 1062 1
* 1 1062
= 7092 7093
spec 66 921 3396
spec 7094 794 7095
subst 7067 3607 7091 7096 7077
+ 7091 0
add0 7091
law 7099
+ 1 0
= 7089 7101
refl 3608
law 7103
subst 7102 3607 7091 7096 7104
subst 7090 7098 7091 7100 7105
subst 7090 7091 3607 7097 7106
subst 7090 3607 379 7066 7107
mp 3609 7088 7108
intro 7109
mp 3612 3626 7110
mp 3496 3606 7111
mp 3482 7112 3396
refl 794
law 7114
subst 3459 794 112 7113 7115
refl 2469
law 7117
subst 3458 112 794 7116 7118
* 17 921
s 7120
+ 7121 1
s 2663
* 7123 1138
s 7124
= 7122 7125
imp 7126 89
all 7127
imp 7128 89
* 1 7125
+ 7130 7120
= 2335 7131
imp 7132 89
all 7133
imp 7134 89
imp 7135 89
imp 7129 7136
imp 7137 89
= 1124 7125
imp 7139 89
all 7140
imp 7141 89
+ 7130 534
= 2335 7143
imp 7144 89
all 7145
imp 7146 89
imp 7147 89
imp 7142 7148
imp 7149 89
s 3423
* 7151 2335
s 7152
= 2642 7153
imp 7154 89
all 7155
imp 7156 89
* 1 7153
+ 7158 705
= 2312 7159
imp 7160 89
all 7161
imp 7162 89
imp 7163 89
imp 7157 7164
imp 7165 89
= 7 7153
imp 7167 89
all 7168
imp 7169 89
+ 7158 5
= 2312 7171
imp 7172 89
all 7173
imp 7174 89
imp 7175 89
imp 7170 7176
imp 7177 89
imp 7178 3456
imp 7166 7179
s 4123
* 7181 2312
s 7182
= 169 7183
imp 7184 89
all 7185
imp 7186 89
* 1 7183
+ 7188 17
= 2319 7189
imp 7190 89
all 7191
imp 7192 89
imp 7193 89
imp 7187 7194
imp 7195 89
= 7 7183
imp 7197 89
all 7198
imp 7199 89
+ 7188 5
= 2319 7201
imp 7202 89
all 7203
imp 7204 89
imp 7205 89
imp 7200 7206
imp 7207 89
imp 7208 104
imp 7196 7209
all 7210
* 298 2319
s 7212
= 169 7213
imp 7214 89
all 7215
imp 7216 89
* 1 7213
+ 7218 17
= 2295 7219
imp 7220 89
all 7221
imp 7222 89
imp 7223 89
imp 7217 7224
imp 7225 89
= 7 7213
imp 7227 89
all 7228
imp 7229 89
+ 7218 5
= 2295 7231
imp 7232 89
all 7233
imp 7234 89
imp 7235 89
imp 7230 7236
imp 7237 89
imp 7238 104
imp 7226 7239
all 7240
all 7241
= 2302 477
imp 7243 89
all 7244
imp 7245 89
imp 7246 89
imp 475 7247
imp 7248 89
= 2302 632
imp 7250 89
all 7251
imp 7252 89
imp 7253 89
imp 631 7254
imp 7255 89
imp 7256 104
imp 7249 7257
all 7258
all 7259
all 7260
spec 645 1138 3396
spec 7261 1175 7262
spec 7242 1147 7263
spec 7211 527 7264
spec 7180 3457 7265
mp 7150 7266 3396
* 5 1062
s 7268
+ 7269 1
* 7123 2312
s 7271
= 7270 7272
imp 7273 89
all 7274
imp 7275 89
* 1 7272
+ 7277 7268
= 2319 7278
imp 7279 89
all 7280
imp 7281 89
imp 7282 89
imp 7276 7283
imp 7284 89
imp 7138 89
imp 7285 7286
+ 5801 1
* 7123 2295
s 7289
= 7288 7290
imp 7291 89
all 7292
imp 7293 89
* 1 7290
+ 7295 5800
= 2302 7296
imp 7297 89
all 7298
imp 7299 89
imp 7300 89
imp 7294 7301
imp 7302 89
imp 7287 89
imp 7304 89
imp 7303 7305
= 7288 1146
imp 7307 89
all 7308
imp 7309 89
imp 7310 1461
+ 1146 1
= 7312 5800
imp 7313 89
all 7314
imp 7315 89
+ 2335 112
= 7317 5998
+ 2302 2946
= 169 7319
imp 7320 89
all 7321
imp 7322 89
imp 7323 772
all 7324
all 7325
+ 2319 2295
s 7327
* 7328 5
s 7329
= 929 7330
imp 7331 89
all 7332
imp 7333 89
* 1 7330
+ 7335 379
= 17 7336
imp 7337 89
all 7338
imp 7339 89
imp 7340 89
imp 7334 7341
imp 7342 89
imp 7343 89
imp 7326 7344
imp 7345 89
imp 7346 89
imp 748 7347
imp 7348 89
imp 7349 89
all 7350
imp 7351 89
imp 7352 89
all 7353
imp 7354 89
= 169 2946
imp 7356 89
all 7357
imp 7358 89
imp 7359 772
all 7360
all 7361
s 2295
* 7363 5
s 7364
= 577 7365
imp 7366 89
all 7367
imp 7368 89
* 1 7365
+ 7370 127
= 17 7371
imp 7372 89
all 7373
imp 7374 89
imp 7375 89
imp 7369 7376
imp 7377 89
imp 7378 89
imp 7362 7379
imp 7380 89
imp 7381 89
imp 748 7382
imp 7383 89
imp 7384 89
all 7385
imp 7386 89
imp 7387 89
all 7388
imp 7389 89
imp 7390 1544
imp 7391 89
imp 7392 89
imp 7355 7393
imp 7394 89
imp 7395 89
imp 7318 7396
imp 7397 89
imp 7398 89
all 7399
imp 7400 89
imp 7401 89
all 7402
imp 7403 89
imp 7404 89
all 7405
imp 7406 89
imp 7407 89
all 7408
imp 7409 89
imp 7316 7410
imp 7411 89
imp 7311 7412
imp 7413 89
* 2663 2946
s 7415
= 3925 7416
imp 7417 89
all 7418
imp 7419 89
* 1 7416
+ 7421 1146
= 2953 7422
imp 7423 89
all 7424
imp 7425 89
imp 7426 89
imp 7420 7427
imp 7428 89
= 4122 2663
imp 7430 89
all 7431
imp 7432 89
= 4355 3423
imp 7434 89
all 7435
imp 7436 89
* 3423 2953
s 7438
= 4122 7439
imp 7440 89
all 7441
imp 7442 89
* 1 7439
+ 7444 1175
= 2929 7445
imp 7446 89
all 7447
imp 7448 89
imp 7449 89
imp 7443 7450
imp 7451 89
+ 6006 1
= 7453 1175
imp 7454 89
all 7455
imp 7456 89
imp 7457 191
+ 1175 1
= 7459 2374
imp 7460 89
all 7461
imp 7462 89
+ 2312 112
= 7464 6226
+ 2946 2953
= 169 7466
imp 7467 89
all 7468
imp 7469 89
imp 7470 772
all 7471
all 7472
s 3246
* 7474 5
s 7475
= 929 7476
imp 7477 89
all 7478
imp 7479 89
* 1 7476
+ 7481 379
= 17 7482
imp 7483 89
all 7484
imp 7485 89
imp 7486 89
imp 7480 7487
imp 7488 89
imp 7489 89
imp 7473 7490
imp 7491 89
imp 7492 89
imp 748 7493
imp 7494 89
imp 7495 89
all 7496
imp 7497 89
imp 7498 89
all 7499
imp 7500 89
= 169 2953
imp 7502 89
all 7503
imp 7504 89
imp 7505 772
all 7506
all 7507
* 2890 5
s 7509
= 577 7510
imp 7511 89
all 7512
imp 7513 89
* 1 7510
+ 7515 127
= 17 7516
imp 7517 89
all 7518
imp 7519 89
imp 7520 89
imp 7514 7521
imp 7522 89
imp 7523 89
imp 7508 7524
imp 7525 89
imp 7526 89
imp 748 7527
imp 7528 89
imp 7529 89
all 7530
imp 7531 89
imp 7532 89
all 7533
imp 7534 89
imp 7535 1618
imp 7536 89
imp 7537 89
imp 7501 7538
imp 7539 89
imp 7540 89
imp 7465 7541
imp 7542 89
imp 7543 89
all 7544
imp 7545 89
imp 7546 89
all 7547
imp 7548 89
imp 7549 89
all 7550
imp 7551 89
imp 7552 89
all 7553
imp 7554 89
imp 7463 7555
imp 7556 89
imp 7458 7557
imp 7558 89
* 7151 2302
s 7560
= 7453 7561
imp 7562 89
all 7563
imp 7564 89
* 1 7561
+ 7566 2374
= 2946 7567
imp 7568 89
all 7569
imp 7570 89
imp 7571 89
imp 7565 7572
imp 7573 89
* 17 1183
s 7575
+ 7576 1
* 7151 2319
s 7578
= 7577 7579
imp 7580 89
all 7581
imp 7582 89
* 1 7579
+ 7584 7575
= 2295 7585
imp 7586 89
all 7587
imp 7588 89
imp 7589 89
imp 7583 7590
imp 7591 89
= 7270 7153
imp 7593 89
all 7594
imp 7595 89
+ 7158 7268
= 2312 7597
imp 7598 89
all 7599
imp 7600 89
imp 7601 89
imp 7596 7602
imp 7603 89
imp 7604 89
imp 7592 7605
imp 7606 89
imp 7607 89
imp 7574 7608
imp 7609 89
imp 7559 7610
imp 6510 7611
imp 3970 7612
imp 3955 7613
imp 3940 7614
imp 7452 7615
imp 7437 7616
+ 4123 1
= 7618 4123
imp 7619 89
all 7620
imp 7621 89
* 4123 2929
s 7623
= 4355 7624
imp 7625 89
all 7626
imp 7627 89
* 1 7624
+ 7629 1138
= 2936 7630
imp 7631 89
all 7632
imp 7633 89
imp 7634 89
imp 7628 7635
imp 7636 89
= 3028 4155
imp 7638 89
all 7639
imp 7640 89
+ 4160 1183
= 2319 7642
imp 7643 89
all 7644
imp 7645 89
imp 7646 89
imp 7641 7647
imp 7648 89
+ 6234 1
= 7650 1138
imp 7651 89
all 7652
imp 7653 89
imp 7654 191
+ 1138 1
= 7656 3244
imp 7657 89
all 7658
imp 7659 89
+ 2319 112
= 7661 3254
+ 2953 2929
= 169 7663
imp 7664 89
all 7665
imp 7666 89
imp 7667 772
all 7668
all 7669
s 7319
* 7671 5
s 7672
= 929 7673
imp 7674 89
all 7675
imp 7676 89
* 1 7673
+ 7678 379
= 17 7679
imp 7680 89
all 7681
imp 7682 89
imp 7683 89
imp 7677 7684
imp 7685 89
imp 7686 89
imp 7670 7687
imp 7688 89
imp 7689 89
imp 748 7690
imp 7691 89
imp 7692 89
all 7693
imp 7694 89
imp 7695 89
all 7696
imp 7697 89
= 169 2929
imp 7699 89
all 7700
imp 7701 89
imp 7702 772
all 7703
all 7704
* 5709 5
s 7706
= 577 7707
imp 7708 89
all 7709
imp 7710 89
* 1 7707
+ 7712 127
= 17 7713
imp 7714 89
all 7715
imp 7716 89
imp 7717 89
imp 7711 7718
imp 7719 89
imp 7720 89
imp 7705 7721
imp 7722 89
imp 7723 89
imp 748 7724
imp 7725 89
imp 7726 89
all 7727
imp 7728 89
imp 7729 89
all 7730
imp 7731 89
imp 7732 1618
imp 7733 89
imp 7734 89
imp 7698 7735
imp 7736 89
imp 7737 89
imp 7662 7738
imp 7739 89
imp 7740 89
all 7741
imp 7742 89
imp 7743 89
all 7744
imp 7745 89
imp 7746 89
all 7747
imp 7748 89
imp 7749 89
all 7750
imp 7751 89
imp 7660 7752
imp 7753 89
imp 7655 7754
imp 7755 89
* 7181 2946
s 7757
= 7650 7758
imp 7759 89
all 7760
imp 7761 89
* 1 7758
+ 7763 3244
= 2953 7764
imp 7765 89
all 7766
imp 7767 89
imp 7768 89
imp 7762 7769
imp 7770 89
* 17 1146
s 7772
+ 7773 1
* 7181 2295
s 7775
= 7774 7776
imp 7777 89
all 7778
imp 7779 89
* 1 7776
+ 7781 7772
= 2302 7782
imp 7783 89
all 7784
imp 7785 89
imp 7786 89
imp 7780 7787
imp 7788 89
* 5 1183
s 7790
+ 7791 1
= 7792 7183
imp 7793 89
all 7794
imp 7795 89
+ 7188 7790
= 2319 7797
imp 7798 89
all 7799
imp 7800 89
imp 7801 89
imp 7796 7802
imp 7803 89
imp 7804 89
imp 7789 7805
imp 7806 89
imp 7807 89
imp 7771 7808
imp 7809 89
imp 7756 7810
imp 6737 7811
imp 7649 7812
imp 4153 7813
imp 4138 7814
imp 7637 7815
imp 7622 7816
all 7817
+ 4356 1
= 7819 4356
imp 7820 89
all 7821
imp 7822 89
* 4356 2936
s 7824
= 7618 7825
imp 7826 89
all 7827
imp 7828 89
* 1 7825
+ 7830 2335
= 2912 7831
imp 7832 89
all 7833
imp 7834 89
imp 7835 89
imp 7829 7836
imp 7837 89
= 4122 4373
imp 7839 89
all 7840
imp 7841 89
+ 4378 1175
= 2946 7843
imp 7844 89
all 7845
imp 7846 89
imp 7847 89
imp 7842 7848
imp 7849 89
= 680 4388
imp 7851 89
all 7852
imp 7853 89
+ 4393 112
= 2295 7855
imp 7856 89
all 7857
imp 7858 89
imp 7859 89
imp 7854 7860
imp 7861 89
+ 6459 1
= 7863 2335
imp 7864 89
all 7865
imp 7866 89
imp 7867 191
+ 2335 1
= 7869 5998
imp 7870 89
all 7871
imp 7872 89
+ 2295 112
= 7874 7327
+ 2929 2936
= 169 7876
imp 7877 89
all 7878
imp 7879 89
imp 7880 772
all 7881
all 7882
s 7466
* 7884 5
s 7885
= 929 7886
imp 7887 89
all 7888
imp 7889 89
* 1 7886
+ 7891 379
= 17 7892
imp 7893 89
all 7894
imp 7895 89
imp 7896 89
imp 7890 7897
imp 7898 89
imp 7899 89
imp 7883 7900
imp 7901 89
imp 7902 89
imp 748 7903
imp 7904 89
imp 7905 89
all 7906
imp 7907 89
imp 7908 89
all 7909
imp 7910 89
= 169 2936
imp 7912 89
all 7913
imp 7914 89
imp 7915 772
all 7916
all 7917
* 5714 5
s 7919
= 577 7920
imp 7921 89
all 7922
imp 7923 89
* 1 7920
+ 7925 127
= 17 7926
imp 7927 89
all 7928
imp 7929 89
imp 7930 89
imp 7924 7931
imp 7932 89
imp 7933 89
imp 7918 7934
imp 7935 89
imp 7936 89
imp 748 7937
imp 7938 89
imp 7939 89
all 7940
imp 7941 89
imp 7942 89
all 7943
imp 7944 89
imp 7945 1618
imp 7946 89
imp 7947 89
imp 7911 7948
imp 7949 89
imp 7950 89
imp 7875 7951
imp 7952 89
imp 7953 89
all 7954
imp 7955 89
imp 7956 89
all 7957
imp 7958 89
imp 7959 89
all 7960
imp 7961 89
imp 7962 89
all 7963
imp 7964 89
imp 7873 7965
imp 7966 89
imp 7868 7967
imp 7968 89
s 4356
* 7970 2953
s 7971
= 7863 7972
imp 7973 89
all 7974
imp 7975 89
* 1 7972
+ 7977 5998
= 2929 7978
imp 7979 89
all 7980
imp 7981 89
imp 7982 89
imp 7976 7983
imp 7984 89
* 17 1175
s 7986
+ 7987 1
* 7970 2302
s 7989
= 7988 7990
imp 7991 89
all 7992
imp 7993 89
* 1 7990
+ 7995 7986
= 2946 7996
imp 7997 89
all 7998
imp 7999 89
imp 8000 89
imp 7994 8001
imp 8002 89
* 7970 2319
s 8004
= 2471 8005
imp 8006 89
all 8007
imp 8008 89
* 1 8005
+ 8010 2469
= 2295 8011
imp 8012 89
all 8013
imp 8014 89
imp 8015 89
imp 8009 8016
imp 8017 89
imp 8018 89
imp 8003 8019
imp 8020 89
imp 8021 89
imp 7985 8022
imp 8023 89
imp 7969 8024
imp 3317 8025
imp 7862 8026
imp 7850 8027
imp 4371 8028
imp 7838 8029
imp 7823 8030
all 8031
all 8032
+ 3290 1
= 8034 3290
imp 8035 89
all 8036
imp 8037 89
* 3290 2912
s 8039
= 7819 8040
imp 8041 89
all 8042
imp 8043 89
* 1 8040
+ 8045 2312
= 2919 8046
imp 8047 89
all 8048
imp 8049 89
imp 8050 89
imp 8044 8051
imp 8052 89
= 7618 4589
imp 8054 89
all 8055
imp 8056 89
+ 4594 2335
= 2936 8058
imp 8059 89
all 8060
imp 8061 89
imp 8062 89
imp 8057 8063
imp 8064 89
= 577 4604
imp 8066 89
all 8067
imp 8068 89
+ 4609 127
= 2953 8070
imp 8071 89
all 8072
imp 8073 89
imp 8074 89
imp 8069 8075
imp 8076 89
= 680 4619
imp 8078 89
all 8079
imp 8080 89
+ 4624 112
= 2302 8082
imp 8083 89
all 8084
imp 8085 89
imp 8086 89
imp 8081 8087
imp 8088 89
s 6226
+ 8090 1
= 8091 2312
imp 8092 89
all 8093
imp 8094 89
imp 8095 191
+ 2312 1
= 8097 6226
imp 8098 89
all 8099
imp 8100 89
+ 2302 112
= 8102 3246
+ 2936 2912
= 169 8104
imp 8105 89
all 8106
imp 8107 89
imp 8108 772
all 8109
all 8110
s 7663
* 8112 5
s 8113
= 929 8114
imp 8115 89
all 8116
imp 8117 89
* 1 8114
+ 8119 379
= 17 8120
imp 8121 89
all 8122
imp 8123 89
imp 8124 89
imp 8118 8125
imp 8126 89
imp 8127 89
imp 8111 8128
imp 8129 89
imp 8130 89
imp 748 8131
imp 8132 89
imp 8133 89
all 8134
imp 8135 89
imp 8136 89
all 8137
imp 8138 89
= 169 2912
imp 8140 89
all 8141
imp 8142 89
imp 8143 772
all 8144
all 8145
* 5918 5
s 8147
= 577 8148
imp 8149 89
all 8150
imp 8151 89
* 1 8148
+ 8153 127
= 17 8154
imp 8155 89
all 8156
imp 8157 89
imp 8158 89
imp 8152 8159
imp 8160 89
imp 8161 89
imp 8146 8162
imp 8163 89
imp 8164 89
imp 748 8165
imp 8166 89
imp 8167 89
all 8168
imp 8169 89
imp 8170 89
all 8171
imp 8172 89
imp 8173 1618
imp 8174 89
imp 8175 89
imp 8139 8176
imp 8177 89
imp 8178 89
imp 8103 8179
imp 8180 89
imp 8181 89
all 8182
imp 8183 89
imp 8184 89
all 8185
imp 8186 89
imp 8187 89
all 8188
imp 8189 89
imp 8190 89
all 8191
imp 8192 89
imp 8101 8193
imp 8194 89
imp 8096 8195
imp 8196 89
s 3290
* 8198 2929
s 8199
= 8091 8200
imp 8201 89
all 8202
imp 8203 89
* 1 8200
+ 8205 6226
= 2936 8206
imp 8207 89
all 8208
imp 8209 89
imp 8210 89
imp 8204 8211
imp 8212 89
* 8198 2946
s 8214
= 2453 8215
imp 8216 89
all 8217
imp 8218 89
* 1 8215
+ 8220 2451
= 2953 8221
imp 8222 89
all 8223
imp 8224 89
imp 8225 89
imp 8219 8226
imp 8227 89
* 8198 2295
s 8229
= 2471 8230
imp 8231 89
all 8232
imp 8233 89
* 1 8230
+ 8235 2469
= 2302 8236
imp 8237 89
all 8238
imp 8239 89
imp 8240 89
imp 8234 8241
imp 8242 89
imp 8243 89
imp 8228 8244
imp 8245 89
imp 8246 89
imp 8213 8247
imp 8248 89
imp 8197 8249
imp 7390 8250
imp 8089 8251
imp 8077 8252
imp 8065 8253
imp 8053 8254
imp 8038 8255
all 8256
all 8257
all 8258
+ 7363 1
= 8260 7363
imp 8261 89
all 8262
imp 8263 89
* 7363 2919
s 8265
= 8034 8266
imp 8267 89
all 8268
imp 8269 89
* 1 8266
+ 8271 2319
= 2895 8272
imp 8273 89
all 8274
imp 8275 89
imp 8276 89
imp 8270 8277
imp 8278 89
* 7363 2936
s 8280
= 929 8281
imp 8282 89
all 8283
imp 8284 89
* 1 8281
+ 8286 379
= 2912 8287
imp 8288 89
all 8289
imp 8290 89
imp 8291 89
imp 8285 8292
imp 8293 89
* 7363 2953
s 8295
= 577 8296
imp 8297 89
all 8298
imp 8299 89
* 1 8296
+ 8301 127
= 2929 8302
imp 8303 89
all 8304
imp 8305 89
imp 8306 89
imp 8300 8307
imp 8308 89
* 7363 2302
s 8310
= 680 8311
imp 8312 89
all 8313
imp 8314 89
* 1 8311
+ 8316 112
= 2946 8317
imp 8318 89
all 8319
imp 8320 89
imp 8321 89
imp 8315 8322
imp 8323 89
+ 379 2319
s 8325
+ 8326 1
= 8327 2319
imp 8328 89
all 8329
imp 8330 89
imp 8331 191
+ 2319 1
= 8333 8325
imp 8334 89
all 8335
imp 8336 89
+ 2946 112
+ 705 2946
= 8338 8339
+ 1146 2919
= 169 8341
imp 8342 89
all 8343
imp 8344 89
imp 8345 772
all 8346
all 8347
+ 1062 2936
s 8349
* 8350 5
s 8351
= 929 8352
imp 8353 89
all 8354
imp 8355 89
* 1 8352
+ 8357 379
= 17 8358
imp 8359 89
all 8360
imp 8361 89
imp 8362 89
imp 8356 8363
imp 8364 89
imp 8365 89
imp 8348 8366
imp 8367 89
imp 8368 89
imp 748 8369
imp 8370 89
imp 8371 89
all 8372
imp 8373 89
imp 8374 89
all 8375
imp 8376 89
= 169 2919
imp 8378 89
all 8379
imp 8380 89
imp 8381 772
all 8382
all 8383
* 6147 5
s 8385
= 577 8386
imp 8387 89
all 8388
imp 8389 89
* 1 8386
+ 8391 127
= 17 8392
imp 8393 89
all 8394
imp 8395 89
imp 8396 89
imp 8390 8397
imp 8398 89
imp 8399 89
imp 8384 8400
imp 8401 89
imp 8402 89
imp 748 8403
imp 8404 89
imp 8405 89
all 8406
imp 8407 89
imp 8408 89
all 8409
imp 8410 89
imp 8411 1618
imp 8412 89
imp 8413 89
imp 8377 8414
imp 8415 89
imp 8416 89
imp 8340 8417
imp 8418 89
imp 8419 89
all 8420
imp 8421 89
imp 8422 89
all 8423
imp 8424 89
imp 8425 89
all 8426
imp 8427 89
imp 8428 89
all 8429
imp 8430 89
imp 8337 8431
imp 8432 89
imp 8332 8433
imp 8434 89
s 7363
* 8436 2936
s 8437
= 8327 8438
imp 8439 89
all 8440
imp 8441 89
* 1 8438
+ 8443 8325
= 2912 8444
imp 8445 89
all 8446
imp 8447 89
imp 8448 89
imp 8442 8449
imp 8450 89
* 8436 2953
s 8452
= 2453 8453
imp 8454 89
all 8455
imp 8456 89
* 1 8453
+ 8458 2451
= 2929 8459
imp 8460 89
all 8461
imp 8462 89
imp 8463 89
imp 8457 8464
imp 8465 89
* 8436 2302
s 8467
= 2471 8468
imp 8469 89
all 8470
imp 8471 89
* 1 8468
+ 8473 2469
= 2946 8474
imp 8475 89
all 8476
imp 8477 89
imp 8478 89
imp 8472 8479
imp 8480 89
imp 8481 89
imp 8466 8482
imp 8483 89
imp 8484 89
imp 8451 8485
imp 8486 89
imp 8435 8487
imp 7535 8488
imp 8324 8489
imp 8309 8490
imp 8294 8491
imp 8279 8492
imp 8264 8493
all 8494
all 8495
all 8496
all 8497
+ 2890 1
= 8499 2890
imp 8500 89
all 8501
imp 8502 89
* 2890 2895
s 8504
= 2294 8505
imp 8506 89
all 8507
imp 8508 89
* 1 8505
+ 8510 527
= 2902 8511
imp 8512 89
all 8513
imp 8514 89
imp 8515 89
imp 8509 8516
imp 8517 89
* 2890 2912
s 8519
= 929 8520
imp 8521 89
all 8522
imp 8523 89
* 1 8520
+ 8525 379
= 2919 8526
imp 8527 89
all 8528
imp 8529 89
imp 8530 89
imp 8524 8531
imp 8532 89
* 2890 2929
s 8534
= 577 8535
imp 8536 89
all 8537
imp 8538 89
* 1 8535
+ 8540 127
= 2936 8541
imp 8542 89
all 8543
imp 8544 89
imp 8545 89
imp 8539 8546
imp 8547 89
* 2890 2946
s 8549
= 680 8550
imp 8551 89
all 8552
imp 8553 89
* 1 8550
+ 8555 112
= 2953 8556
imp 8557 89
all 8558
imp 8559 89
imp 8560 89
imp 8554 8561
imp 8562 89
s 2890
* 8564 2912
s 8565
= 2362 8566
imp 8567 89
all 8568
imp 8569 89
* 1 8566
+ 8571 2360
= 2919 8572
imp 8573 89
all 8574
imp 8575 89
imp 8576 89
imp 8570 8577
imp 8578 89
* 8564 2929
s 8580
= 2453 8581
imp 8582 89
all 8583
imp 8584 89
* 1 8581
+ 8586 2451
= 2936 8587
imp 8588 89
all 8589
imp 8590 89
imp 8591 89
imp 8585 8592
imp 8593 89
* 8564 2946
s 8595
= 2471 8596
imp 8597 89
all 8598
imp 8599 89
* 1 8596
+ 8601 2469
= 2953 8602
imp 8603 89
all 8604
imp 8605 89
imp 8606 89
imp 8600 8607
imp 8608 89
imp 8609 89
imp 8594 8610
imp 8611 89
imp 8612 89
imp 8579 8613
imp 8614 89
imp 2434 8615
imp 1121 8616
imp 8563 8617
imp 8548 8618
imp 8533 8619
imp 8518 8620
imp 8503 8621
all 8622
all 8623
all 8624
all 8625
all 8626
imp 5713 3799
all 8628
all 8629
all 8630
all 8631
all 8632
all 8633
spec 8634 1146 3396
spec 8627 1183 8635
spec 8498 1062 8636
spec 8259 921 8637
spec 8033 794 8638
spec 7818 1 8639
spec 7617 5 8640
spec 92 1147 3396
mp 7433 8641 8642
mp 7429 8643 3396
mp 3852 8644 3396
mp 3837 8645 3396
mp 3822 8646 3396
mp 3450 8647 3396
mp 7414 8648 3396
mp 7304 3396 3396
intro 8650
intro 8651
mp 7306 8649 8652
intro 8653
dne 8654
mp 7138 3396 3396
intro 8656
intro 8657
mp 7287 8655 8658
intro 8659
dne 8660
mp 7138 7267 8661
subst 3456 3457 2469 7119 8662
= 1 534
= 534 0
imp 8665 2562
= 231 705
imp 8667 89
all 8668
imp 8669 89
= 7 794
imp 8671 89
all 8672
imp 8673 89
* 705 112
+ 8675 1
= 8676 379
imp 8677 89
imp 8674 8678
imp 8679 89
imp 8680 89
all 8681
imp 8682 89
imp 8670 8683
imp 8684 89
imp 8666 8685
imp 8686 89
imp 8665 3209
* 705 534
+ 8689 1
= 8690 379
imp 8691 89
imp 8674 8692
imp 8693 89
imp 8694 89
all 8695
imp 8696 89
imp 8670 8697
imp 8698 89
imp 8688 8699
imp 8700 89
= 705 0
imp 8702 8665
= 231 794
imp 8704 89
all 8705
imp 8706 89
= 7 921
imp 8708 89
all 8709
imp 8710 89
* 794 705
+ 8712 1
= 8713 527
imp 8714 89
imp 8711 8715
imp 8716 89
imp 8717 89
all 8718
imp 8719 89
imp 8707 8720
imp 8721 89
imp 8703 8722
imp 8723 89
imp 8702 191
* 794 5
+ 8726 1
= 8727 527
imp 8728 89
imp 8711 8729
imp 8730 89
imp 8731 89
all 8732
imp 8733 89
imp 8707 8734
imp 8735 89
imp 8725 8736
imp 8737 89
imp 8738 3456
imp 8724 8739
imp 3186 1461
* 921 17
+ 8742 1
= 8743 534
imp 8744 89
imp 3195 8745
imp 8746 89
imp 8747 89
all 8748
imp 8749 89
imp 3191 8750
imp 8751 89
imp 8741 8752
imp 8753 89
imp 3186 191
* 921 5
+ 8756 1
= 8757 534
imp 8758 89
imp 3195 8759
imp 8760 89
imp 8761 89
all 8762
imp 8763 89
imp 3191 8764
imp 8765 89
imp 8755 8766
imp 8767 89
imp 8768 104
imp 8754 8769
all 8770
= 2568 705
imp 8772 89
imp 2567 8773
imp 8774 89
imp 8775 89
all 8776
imp 8777 89
imp 508 8778
imp 8779 89
imp 2563 8780
imp 8781 89
= 2581 705
imp 8783 89
imp 2567 8784
imp 8785 89
imp 8786 89
all 8787
imp 8788 89
imp 508 8789
imp 8790 89
imp 2580 8791
imp 8792 89
imp 8793 104
imp 8782 8794
all 8795
all 8796
spec 2597 127 3396
spec 8797 534 8798
spec 8771 527 8799
spec 8740 17 8800
* 534 527
+ 8802 0
= 8803 127
imp 8804 89
imp 8670 8805
imp 8806 89
imp 8694 8724
imp 8731 8754
all 8809
= 2599 534
imp 8811 89
imp 438 8812
imp 8813 89
imp 8814 8782
all 8815
all 8816
spec 2607 127 3396
spec 8817 534 8818
spec 8810 527 8819
spec 8808 0 8820
= 0 534
imp 8822 89
= 2 705
imp 8824 89
all 8825
imp 8826 89
spec 3636 534 3637
spec 97 534 3396
mp 8827 8828 8829
= 0 127
= 231 379
imp 8832 89
all 8833
imp 8834 89
spec 3646 127 3647
= 1124 1478
imp 8837 89
all 8838
imp 8839 89
+ 1483 534
= 17 8841
imp 8842 89
all 8843
imp 8844 89
imp 8845 89
imp 8840 8846
imp 8847 89
imp 8848 89
imp 1475 8849
imp 8850 89
imp 8851 89
imp 748 8852
imp 8853 89
imp 8854 89
all 8855
imp 8856 89
imp 8857 89
all 8858
imp 8859 89
= 680 1186
imp 8861 89
all 8862
imp 8863 89
+ 1191 112
= 17 8865
imp 8866 89
all 8867
imp 8868 89
imp 8869 89
imp 8864 8870
imp 8871 89
imp 8872 89
imp 1182 8873
imp 8874 89
imp 8875 89
imp 748 8876
imp 8877 89
imp 8878 89
all 8879
imp 8880 89
imp 8881 89
all 8882
imp 8883 89
imp 8884 244
spec 1726 705 3396
spec 8885 127 8886
mp 8860 8887 3396
mp 8835 8836 8888
all 8634
= 2642 7272
imp 8891 89
all 8892
imp 8893 89
+ 7277 705
= 2319 8895
imp 8896 89
all 8897
imp 8898 89
imp 8899 89
imp 8894 8900
imp 8901 89
= 3076 7290
imp 8903 89
all 8904
imp 8905 89
+ 7295 794
= 2302 8907
imp 8908 89
all 8909
imp 8910 89
imp 8911 89
imp 8906 8912
imp 8913 89
= 3060 7561
imp 8915 89
all 8916
imp 8917 89
+ 7566 921
= 2946 8919
imp 8920 89
all 8921
imp 8922 89
imp 8923 89
imp 8918 8924
imp 8925 89
= 3076 7579
imp 8927 89
all 8928
imp 8929 89
+ 7584 794
= 2295 8931
imp 8932 89
all 8933
imp 8934 89
imp 8935 89
imp 8930 8936
imp 8937 89
= 1124 5714
imp 8939 89
all 8940
imp 8941 89
imp 8942 4077
all 8943
all 8944
all 8945
all 8946
all 8947
all 8948
all 8949
= 8689 1
imp 8950 8951
imp 8884 8952
imp 7166 8953
imp 8938 8954
imp 8926 8955
imp 2874 8956
imp 3924 8957
imp 3912 8958
= 3044 7758
imp 8960 89
all 8961
imp 8962 89
+ 7763 1062
= 2953 8964
imp 8965 89
all 8966
imp 8967 89
imp 8968 89
imp 8963 8969
imp 8970 89
= 3060 7776
imp 8972 89
all 8973
imp 8974 89
+ 7781 921
= 2302 8976
imp 8977 89
all 8978
imp 8979 89
imp 8980 89
imp 8975 8981
imp 8982 89
= 680 1149
imp 8984 89
all 8985
imp 8986 89
+ 1154 112
= 17 8988
imp 8989 89
all 8990
imp 8991 89
imp 8992 89
imp 8987 8993
imp 8994 89
imp 8995 89
imp 1145 8996
imp 8997 89
imp 8998 89
imp 748 8999
imp 9000 89
imp 9001 89
all 9002
imp 9003 89
imp 9004 89
all 9005
imp 9006 89
= 1124 5918
imp 9008 89
all 9009
imp 9010 89
imp 9011 4309
all 9012
all 9013
all 9014
all 9015
all 9016
all 9017
all 9018
= 8726 1
imp 9019 9020
imp 9007 9021
imp 7196 9022
imp 8983 9023
imp 8971 9024
imp 3882 9025
imp 4121 9026
imp 4109 9027
all 9028
= 3028 7972
imp 9030 89
all 9031
imp 9032 89
+ 7977 1183
= 2929 9034
imp 9035 89
all 9036
imp 9037 89
imp 9038 89
imp 9033 9039
imp 9040 89
= 680 7990
imp 9042 89
all 9043
imp 9044 89
+ 7995 112
= 2946 9046
imp 9047 89
all 9048
imp 9049 89
imp 9050 89
imp 9045 9051
imp 9052 89
= 169 8005
imp 9054 89
all 9055
imp 9056 89
+ 8010 17
= 2295 9058
imp 9059 89
all 9060
imp 9061 89
imp 9062 89
imp 9057 9063
imp 9064 89
= 680 2665
imp 9066 89
all 9067
imp 9068 89
+ 2670 112
= 17 9070
imp 9071 89
all 9072
imp 9073 89
imp 9074 89
imp 9069 9075
imp 9076 89
imp 9077 89
imp 2662 9078
imp 9079 89
imp 9080 89
imp 748 9081
imp 9082 89
imp 9083 89
all 9084
imp 9085 89
imp 9086 89
all 9087
imp 9088 89
= 1124 6147
imp 9090 89
all 9091
imp 9092 89
imp 9093 4542
all 9094
all 9095
all 9096
all 9097
all 9098
all 9099
all 9100
imp 9101 2507
imp 9089 9102
imp 9065 9103
imp 9053 9104
imp 9041 9105
imp 3924 9106
imp 4354 9107
imp 4342 9108
all 9109
all 9110
= 577 8200
imp 9112 89
all 9113
imp 9114 89
+ 8205 127
= 2936 9116
imp 9117 89
all 9118
imp 9119 89
imp 9120 89
imp 9115 9121
imp 9122 89
= 680 8215
imp 9124 89
all 9125
imp 9126 89
+ 8220 112
= 2953 9128
imp 9129 89
all 9130
imp 9131 89
imp 9132 89
imp 9127 9133
imp 9134 89
= 169 8230
imp 9136 89
all 9137
imp 9138 89
+ 8235 17
= 2302 9140
imp 9141 89
all 9142
imp 9143 89
imp 9144 89
imp 9139 9145
imp 9146 89
= 1124 6373
imp 9148 89
all 9149
imp 9150 89
imp 9151 4739
all 9152
all 9153
all 9154
all 9155
all 9156
all 9157
all 9158
imp 9159 2507
imp 1026 9160
imp 9147 9161
imp 9135 9162
imp 9123 9163
imp 4121 9164
imp 4587 9165
imp 4575 9166
all 9167
all 9168
all 9169
spec 4953 1147 5696
spec 9170 705 9171
spec 9111 534 9172
spec 9029 527 9173
spec 8959 127 9174
mp 3897 9175 3396
mp 3882 9176 3396
mp 3867 9177 3396
mp 8914 9178 3396
mp 8902 9179 3396
mp 7150 9180 3396
mp 8860 9181 3396
mp 8890 9182 3396
= 1 8689
* 1 534
= 9185 0
= 1 705
refl 534
law 9188
subst 9187 534 0 3396 9189
spec 49 527 3396
subst 9186 0 534 9190 9191
refl 8802
law 9193
subst 9184 8802 0 9192 9194
subst 3633 8802 127 9183 9195
mp 8831 8889 9196
intro 9197
subst 191 0 534 3396 7083
mp 8665 9198 9199
intro 9200
mp 8823 8830 9201
mp 8670 3396 9202
+ 8689 0
= 9204 1
* 527 534
* 705 1
* 1 705
= 9207 9208
spec 66 534 3396
spec 9209 527 9210
subst 9184 8802 9206 9211 9194
+ 9206 0
add0 9206
law 9214
= 9204 7101
refl 8803
law 9217
subst 9216 8802 9206 9211 9218
subst 9205 9213 9206 9215 9219
subst 9205 9206 8802 9212 9220
subst 9205 8802 127 9183 9221
mp 8804 9203 9222
intro 9223
mp 8807 8821 9224
mp 8701 8801 9225
mp 8687 9226 3396
refl 527
law 9228
subst 8664 527 17 9227 9229
subst 3455 527 2469 8663 9230
mp 3454 3396 9231
intro 9232
gen 9233
mp 3452 3453 9234
intro 9235
dne 9236
intro 9237
intro 9238
intro 9239
intro 9240
intro 9241
intro 9242
intro 9243
intro 9244
intro 9245
intro 9246
intro 9247
intro 9248
intro 9249
intro 9250
intro 9251
intro 9252
gen 9253
gen 9254
gen 9255
gen 9256
gen 9257
gen 9258
gen 9259
gen 9260
gen 9261
gen 9262
gen 9263
gen 9264
gen 9265
gen 9266
gen 9267
gen 9268
gen 9269
gen 9270
gen 9271
gen 9272
gen 9273
mp 3380 3415 9274
intro 9275
* 148 379
= 9277 127
= 231 2811
imp 9279 89
all 9280
imp 9281 89
* 146 527
= 9283 379
= 146 0
imp 9285 191
* 527 127
= 7 9287
imp 9288 89
all 9289
imp 9290 89
* 2811 5
+ 9292 1
= 9293 527
imp 9294 89
imp 9291 9295
imp 9296 89
imp 9297 89
all 9298
imp 9299 89
imp 9282 9300
imp 9301 89
imp 9286 9302
imp 9303 89
= 527 1
imp 9304 9305
imp 9284 9306
imp 9282 9307
= 231 9287
imp 9309 89
all 9310
imp 9311 89
= 9292 527
= 2811 0
imp 9314 191
* 534 379
= 7 9316
imp 9317 89
all 9318
imp 9319 89
* 9287 5
+ 9321 1
= 9322 534
imp 9323 89
imp 9320 9324
imp 9325 89
imp 9326 89
all 9327
imp 9328 89
imp 9312 9329
imp 9330 89
imp 9315 9331
imp 9332 89
imp 9333 104
imp 9313 9334
imp 9312 9335
all 9336
* 534 112
= 231 9338
imp 9339 89
all 9340
imp 9341 89
* 527 17
* 9343 5
= 9344 534
= 9343 0
imp 9346 191
* 705 127
= 7 9348
imp 9349 89
all 9350
imp 9351 89
* 9338 5
+ 9353 1
= 9354 705
imp 9355 89
imp 9352 9356
imp 9357 89
imp 9358 89
all 9359
imp 9360 89
imp 9342 9361
imp 9362 89
imp 9347 9363
imp 9364 89
imp 9365 104
imp 9345 9366
imp 9342 9367
all 9368
all 9369
= 2188 705
= 2622 794
imp 9372 89
imp 2620 9373
imp 9374 89
imp 9375 89
all 9376
imp 9377 89
imp 2612 9378
imp 9379 89
imp 2615 9380
imp 9381 89
imp 9382 104
imp 9371 9383
imp 2612 9384
all 9385
all 9386
all 9387
spec 2640 127 3396
spec 9388 112 9389
spec 9370 5 9390
spec 9337 379 9391
spec 9308 1 9392
* 379 5
= 231 9394
imp 9395 89
all 9396
imp 9397 89
imp 244 9398
imp 8835 9399
spec 251 112 3396
spec 9400 5 9401
= 680 1513
imp 9403 89
all 9404
imp 9405 89
+ 1518 112
= 17 9407
imp 9408 89
all 9409
imp 9410 89
imp 9411 89
imp 9406 9412
imp 9413 89
imp 9414 89
imp 1510 9415
imp 9416 89
imp 9417 89
imp 748 9418
imp 9419 89
imp 9420 89
all 9421
imp 9422 89
imp 9423 89
all 9424
imp 9425 89
imp 9426 244
spec 1726 527 3396
spec 9427 112 9428
mp 2792 9429 3396
mp 374 9402 9430
imp 1026 244
spec 1726 17 3396
spec 9432 5 9433
mp 1437 9434 3396
mp 240 9431 9435
mp 2810 9393 9436
= 3076 705
imp 9438 89
all 9439
imp 9440 89
imp 9441 3209
= 2796 794
imp 9443 89
all 9444
imp 9445 89
= 5995 1183
= 929 3425
imp 9448 89
all 9449
imp 9450 89
+ 3430 379
= 17 9452
imp 9453 89
all 9454
imp 9455 89
imp 9456 89
imp 9451 9457
imp 9458 89
imp 9459 89
imp 3422 9460
imp 9461 89
imp 9462 89
imp 748 9463
imp 9464 89
imp 9465 89
all 9466
imp 9467 89
imp 9468 89
all 9469
imp 9470 89
* 59 921
= 9472 17
imp 9473 89
imp 1026 9474
imp 9475 89
imp 9476 89
imp 6057 9477
imp 9478 89
imp 9479 89
imp 9471 9480
imp 9481 89
imp 9482 89
imp 9447 9483
imp 9484 89
imp 9485 89
all 9486
imp 9487 89
imp 9488 89
all 9489
imp 9490 89
imp 9491 89
all 9492
imp 9493 89
imp 9494 89
all 9495
imp 9496 89
imp 9446 9497
imp 9498 89
imp 9442 9499
imp 9500 89
= 2642 1478
imp 9502 89
all 9503
imp 9504 89
+ 1483 705
= 17 9506
imp 9507 89
all 9508
imp 9509 89
imp 9510 89
imp 9505 9511
imp 9512 89
imp 9513 89
imp 1475 9514
imp 9515 89
imp 9516 89
imp 748 9517
imp 9518 89
imp 9519 89
all 9520
imp 9521 89
imp 9522 89
all 9523
imp 9524 89
* 127 1
* 9526 527
= 9527 379
imp 1026 9528
imp 2768 9529
imp 9525 9530
imp 1468 9531
imp 9501 9532
= 3060 794
imp 9534 89
all 9535
imp 9536 89
imp 9537 8665
= 6219 921
imp 9539 89
all 9540
imp 9541 89
= 6224 1146
= 929 4177
imp 9544 89
all 9545
imp 9546 89
+ 4182 379
= 17 9548
imp 9549 89
all 9550
imp 9551 89
imp 9552 89
imp 9547 9553
imp 9554 89
imp 9555 89
imp 4175 9556
imp 9557 89
imp 9558 89
imp 748 9559
imp 9560 89
imp 9561 89
all 9562
imp 9563 89
imp 9564 89
all 9565
imp 9566 89
* 59 1062
= 9568 17
imp 9569 89
imp 1026 9570
imp 9571 89
imp 9572 89
imp 6285 9573
imp 9574 89
imp 9575 89
imp 9567 9576
imp 9577 89
imp 9578 89
imp 9543 9579
imp 9580 89
imp 9581 89
all 9582
imp 9583 89
imp 9584 89
all 9585
imp 9586 89
imp 9587 89
all 9588
imp 9589 89
imp 9590 89
all 9591
imp 9592 89
imp 9542 9593
imp 9594 89
imp 9538 9595
imp 9596 89
+ 705 127
= 9598 794
= 3076 1186
imp 9600 89
all 9601
imp 9602 89
+ 1191 794
= 17 9604
imp 9605 89
all 9606
imp 9607 89
imp 9608 89
imp 9603 9609
imp 9610 89
imp 9611 89
imp 1182 9612
imp 9613 89
imp 9614 89
imp 748 9615
imp 9616 89
imp 9617 89
all 9618
imp 9619 89
imp 9620 89
all 9621
imp 9622 89
= 680 967
imp 9624 89
all 9625
imp 9626 89
+ 972 112
= 17 9628
imp 9629 89
all 9630
imp 9631 89
imp 9632 89
imp 9627 9633
imp 9634 89
imp 9635 89
imp 964 9636
imp 9637 89
imp 9638 89
imp 748 9639
imp 9640 89
imp 9641 89
all 9642
imp 9643 89
imp 9644 89
all 9645
imp 9646 89
= 2121 527
imp 9647 9648
imp 2120 9649
imp 9623 9650
imp 9599 9651
imp 9597 9652
all 9653
= 3044 921
imp 9655 89
all 9656
imp 9657 89
imp 9658 8702
= 6445 1062
imp 9660 89
all 9661
imp 9662 89
= 6450 1175
= 929 4410
imp 9665 89
all 9666
imp 9667 89
+ 4415 379
= 17 9669
imp 9670 89
all 9671
imp 9672 89
imp 9673 89
imp 9668 9674
imp 9675 89
imp 9676 89
imp 4408 9677
imp 9678 89
imp 9679 89
imp 748 9680
imp 9681 89
imp 9682 89
all 9683
imp 9684 89
imp 9685 89
all 9686
imp 9687 89
* 59 1183
= 9689 17
imp 9690 89
imp 1026 9691
imp 9692 89
imp 9693 89
imp 6510 9694
imp 9695 89
imp 9696 89
imp 9688 9697
imp 9698 89
imp 9699 89
imp 9664 9700
imp 9701 89
imp 9702 89
all 9703
imp 9704 89
imp 9705 89
all 9706
imp 9707 89
imp 9708 89
all 9709
imp 9710 89
imp 9711 89
all 9712
imp 9713 89
imp 9663 9714
imp 9715 89
imp 9659 9716
imp 9717 89
+ 794 379
= 9719 921
= 680 932
imp 9721 89
all 9722
imp 9723 89
+ 937 112
= 17 9725
imp 9726 89
all 9727
imp 9728 89
imp 9729 89
imp 9724 9730
imp 9731 89
imp 9732 89
imp 928 9733
imp 9734 89
imp 9735 89
imp 748 9736
imp 9737 89
imp 9738 89
all 9739
imp 9740 89
imp 9741 89
all 9742
imp 9743 89
imp 9744 1213
imp 1211 9745
imp 1174 9746
imp 9720 9747
imp 9718 9748
all 9749
all 9750
= 3028 1062
imp 9752 89
all 9753
imp 9754 89
imp 9755 3186
= 6669 1183
imp 9757 89
all 9758
imp 9759 89
= 6674 1138
= 929 3292
imp 9762 89
all 9763
imp 9764 89
+ 3297 379
= 17 9766
imp 9767 89
all 9768
imp 9769 89
imp 9770 89
imp 9765 9771
imp 9772 89
imp 9773 89
imp 3289 9774
imp 9775 89
imp 9776 89
imp 748 9777
imp 9778 89
imp 9779 89
all 9780
imp 9781 89
imp 9782 89
all 9783
imp 9784 89
* 59 1146
= 9786 17
imp 9787 89
imp 1026 9788
imp 9789 89
imp 9790 89
imp 6737 9791
imp 9792 89
imp 9793 89
imp 9785 9794
imp 9795 89
imp 9796 89
imp 9761 9797
imp 9798 89
imp 9799 89
all 9800
imp 9801 89
imp 9802 89
all 9803
imp 9804 89
imp 9805 89
all 9806
imp 9807 89
imp 9808 89
all 9809
imp 9810 89
imp 9760 9811
imp 9812 89
imp 9756 9813
imp 9814 89
imp 1026 2716
imp 2714 9816
imp 2690 9817
imp 2655 9818
imp 9815 9819
all 9820
all 9821
all 9822
= 3925 1183
imp 9824 89
all 9825
imp 9826 89
imp 9827 1129
= 3238 1146
imp 9829 89
all 9830
imp 9831 89
= 3243 2335
= 929 7365
imp 9834 89
all 9835
imp 9836 89
+ 7370 379
= 17 9838
imp 9839 89
all 9840
imp 9841 89
imp 9842 89
imp 9837 9843
imp 9844 89
imp 9845 89
imp 7362 9846
imp 9847 89
imp 9848 89
imp 748 9849
imp 9850 89
imp 9851 89
all 9852
imp 9853 89
imp 9854 89
all 9855
imp 9856 89
imp 3317 1217
imp 9858 89
imp 9859 89
imp 9857 9860
imp 9861 89
imp 9862 89
imp 9833 9863
imp 9864 89
imp 9865 89
all 9866
imp 9867 89
imp 9868 89
all 9869
imp 9870 89
imp 9871 89
all 9872
imp 9873 89
imp 9874 89
all 9875
imp 9876 89
imp 9832 9877
imp 9878 89
imp 9828 9879
imp 9880 89
imp 6057 1443
imp 9471 9882
imp 9447 9883
imp 9881 9884
all 9885
all 9886
all 9887
all 9888
= 4122 527
imp 9890 89
all 9891
imp 9892 89
imp 9893 1129
= 1131 1175
imp 9895 89
all 9896
imp 9897 89
= 1136 2312
= 929 7510
imp 9900 89
all 9901
imp 9902 89
+ 7515 379
= 17 9904
imp 9905 89
all 9906
imp 9907 89
imp 9908 89
imp 9903 9909
imp 9910 89
imp 9911 89
imp 7508 9912
imp 9913 89
imp 9914 89
imp 748 9915
imp 9916 89
imp 9917 89
all 9918
imp 9919 89
imp 9920 89
all 9921
imp 9922 89
imp 9923 1220
imp 9924 89
imp 9925 89
imp 9899 9926
imp 9927 89
imp 9928 89
all 9929
imp 9930 89
imp 9931 89
all 9932
imp 9933 89
imp 9934 89
all 9935
imp 9936 89
imp 9937 89
all 9938
imp 9939 89
imp 9898 9940
imp 9941 89
imp 9894 9942
imp 9943 89
= 1060 1146
imp 9567 1444
imp 9945 9946
imp 9944 9947
all 9948
all 9949
all 9950
all 9951
all 9952
spec 1453 534 3396
spec 9953 527 9954
spec 9889 379 9955
spec 9823 17 9956
spec 9751 127 9957
spec 9654 112 9958
spec 9533 5 9959
mp 2744 9960 3396
mp 2795 3396 3396
intro 9962
intro 9963
mp 2803 3396 9964
intro 9965
dne 9966
mp 2653 9967 3396
mp 2794 9961 9968
mp 2768 9969 3396
mp 2792 9970 3396
mp 1437 9971 3396
mp 9278 9437 9972
mp 2828 9973 3396
intro 9974
intro 9975
intro 9976
intro 9977
intro 9978
intro 9979
gen 9980
gen 9981
gen 9982
gen 9983
gen 9984
gen 9985
intro 9986
gen 9987
gen 9988
mp 2844 9276 9989
intro 9990
imp 2614 1461
* 2533 17
+ 9993 1
= 9994 379
imp 9995 89
imp 2620 9996
imp 9997 89
imp 9998 89
all 9999
imp 10000 89
imp 2612 10001
imp 10002 89
imp 9992 10003
imp 10004 89
= 2533 0
imp 10006 2562
= 231 2616
imp 10008 89
all 10009
imp 10010 89
* 527 379
= 7 10012
imp 10013 89
all 10014
imp 10015 89
* 2616 112
+ 10017 1
= 10018 527
imp 10019 89
imp 10016 10020
imp 10021 89
imp 10022 89
all 10023
imp 10024 89
imp 10011 10025
imp 10026 89
imp 10007 10027
imp 10028 89
imp 10006 191
* 2616 5
+ 10031 1
= 10032 527
imp 10033 89
imp 10016 10034
imp 10035 89
imp 10036 89
all 10037
imp 10038 89
imp 10011 10039
imp 10040 89
imp 10030 10041
imp 10042 89
imp 10043 2550
imp 10029 10044
= 2616 0
imp 10046 1461
= 231 10012
imp 10048 89
all 10049
imp 10050 89
= 7 8802
imp 10052 89
all 10053
imp 10054 89
* 10012 17
+ 10056 1
= 10057 534
imp 10058 89
imp 10055 10059
imp 10060 89
imp 10061 89
all 10062
imp 10063 89
imp 10051 10064
imp 10065 89
imp 10047 10066
imp 10067 89
imp 10046 191
* 10012 5
+ 10070 1
= 10071 534
imp 10072 89
imp 10055 10073
imp 10074 89
imp 10075 89
all 10076
imp 10077 89
imp 10051 10078
imp 10079 89
imp 10069 10080
imp 10081 89
imp 10082 104
imp 10068 10083
all 10084
spec 8797 363 8798
spec 10085 5 10086
spec 10045 1 10087
+ 2188 0
= 10089 127
imp 10090 89
imp 2612 10091
imp 10092 89
imp 9998 10029
imp 10036 10068
all 10095
spec 8817 363 8818
spec 10096 5 10097
spec 10094 0 10098
mp 2612 3396 3396
+ 9993 0
= 10101 1
* 17 112
* 5 10103
= 1 9993
= 9993 1
* 10103 5
* 112 127
* 10108 17
= 10109 1
* 17 2469
* 112 2451
= 10112 1
* 5 17
* 10114 112
* 10103 1
* 17 253
= 10116 10117
* 148 1
* 112 59
= 10119 10120
all 10121
spec 86 5 3396
spec 10122 17 10123
spec 10118 112 10124
* 69 112
* 363 127
* 1 127
= 10127 10128
* 1 112
= 253 10130
spec 66 17 3396
spec 10131 5 10132
refl 10126
law 10134
subst 10129 69 10114 10133 10135
= 1 10127
* 363 1
* 112 70
= 10138 10139
* 2543 1
* 127 59
= 10141 10142
all 10143
spec 86 17 3396
spec 10144 5 10145
spec 10140 112 10146
subst 10137 10126 10111 10147 10135
subst 10113 10126 10115 10136 10148
subst 10113 10115 10104 10125 10149
* 17 148
* 112 146
= 10152 253
= 9526 10128
spec 66 112 3396
spec 10154 5 10155
refl 10151
law 10157
subst 10153 148 2469 10156 10158
* 10108 1
* 112 9526
= 10160 10161
spec 10144 112 10145
spec 10162 5 10163
subst 10110 10151 10111 10159 10164
subst 10110 10111 10104 10150 10165
= 9993 3342
spec 10154 17 10155
refl 2188
law 10169
subst 10167 363 10103 10168 10170
subst 10106 10107 10104 10166 10171
subst 10105 2188 10104 10172 10170
+ 10104 0
add0 10104
law 10175
= 10101 7101
refl 10089
law 10178
subst 10177 2188 10104 10172 10179
subst 10102 10174 10104 10176 10180
subst 10102 10104 2188 10173 10181
subst 10102 2188 127 3396 10182
mp 10090 10100 10183
intro 10184
mp 10093 10099 10185
mp 10005 10088 10186
mp 2633 10187 3396
intro 10188
intro 10189
intro 10190
gen 10191
gen 10192
gen 10193
gen 10194
gen 10195
mp 2641 9991 10196
intro 10197
= 0 17
spec 3646 17 3647
= 231 168
imp 10201 89
all 10202
imp 10203 89
imp 186 244
imp 10204 10205
imp 108 244
imp 240 10207
all 10208
spec 125 51 3396
spec 10209 193 10210
spec 10206 17 10211
imp 97 235
spec 175 0 3396
spec 10213 1 10214
spec 97 1 3396
mp 97 10215 10216
mp 235 10212 10217
mp 438 3396 3396
intro 10219
intro 10220
mp 2602 3396 10221
intro 10222
dne 10223
mp 438 10218 10224
mp 508 10200 10225
= 1 112
refl 17
law 10228
subst 10227 17 0 3396 10229
mp 10199 10226 10230
intro 10231
dne 10232
intro 10233
mp 2563 3396 10234
spec 2573 1 3396
mp 2603 10236 3396
intro 10237
intro 10238
mp 2576 10235 10239
intro 10240
intro 10241
gen 10242
gen 10243
gen 10244
gen 10245
mp 2608 10198 10246
intro 10247
imp 2562 89
mp 2576 3396 3396
intro 10250
intro 10251
mp 2578 3396 10252
intro 10253
dne 10254
imp 10199 89
= 2 112
imp 10257 89
all 10258
imp 10259 89
spec 3636 17 3637
spec 97 17 3396
mp 10260 10261 10262
subst 191 0 17 3396 7083
mp 2562 3396 10264
intro 10265
mp 10256 10263 10266
mp 508 10255 10267
= 147 379
imp 10269 89
imp 2542 10270
imp 10271 89
imp 10272 89
all 10273
imp 2050 1461
imp 10274 89
imp 374 10276
imp 10277 89
imp 10275 10278
mp 10277 3396 3396
intro 10280
intro 10281
mp 10279 3396 10282
intro 10283
dne 10284
= 0 112
imp 10286 89
= 2 127
imp 10288 89
all 10289
imp 10290 89
spec 3636 112 3637
spec 97 112 3396
mp 10291 10292 10293
subst 191 0 112 3396 7083
mp 2050 3396 10295
intro 10296
mp 10287 10294 10297
mp 374 10285 10298
= 112 17
imp 10300 187
+ 2533 5
= 10302 379
imp 10303 89
imp 526 10304
imp 10305 89
= 680 527
imp 10307 89
all 10308
imp 10309 89
+ 2616 17
= 10311 527
imp 10312 89
imp 10310 10313
imp 10314 89
= 7 527
imp 10316 89
all 10317
imp 10318 89
+ 2811 1
= 10320 527
imp 10321 89
imp 10319 10322
imp 10323 89
= 127 112
imp 10325 2551
imp 10326 89
imp 10324 10327
imp 10315 10328
= 577 534
imp 10330 89
all 10331
imp 10332 89
+ 10012 112
= 10334 534
imp 10335 89
imp 10333 10336
imp 10337 89
= 7 534
imp 10339 89
all 10340
imp 10341 89
* 527 5
+ 10343 1
= 10344 534
imp 10345 89
imp 10342 10346
imp 10347 89
= 379 5
imp 3455 89
imp 10349 10350
imp 10351 89
imp 10348 10352
imp 10338 10353
all 10354
= 680 705
imp 10356 89
all 10357
imp 10358 89
+ 8802 17
= 10360 705
imp 10361 89
imp 10359 10362
imp 10363 89
* 534 5
+ 10365 1
= 10366 705
imp 10367 89
imp 3218 10368
imp 10369 89
= 527 5
imp 10371 2551
imp 10372 89
imp 10370 10373
imp 10364 10374
all 10375
all 10376
= 680 794
imp 10378 89
all 10379
imp 10380 89
+ 8675 17
= 10382 794
imp 10383 89
imp 10381 10384
imp 10385 89
* 705 5
+ 10387 1
= 10388 794
imp 10389 89
imp 8674 10390
imp 10391 89
imp 10392 2553
imp 10386 10393
all 10394
all 10395
all 10396
= 2534 921
imp 10398 89
imp 2532 10399
imp 10400 89
= 2544 921
imp 10402 89
imp 2542 10403
imp 10404 89
imp 10405 2553
imp 10401 10406
all 10407
all 10408
all 10409
all 10410
spec 2560 379 3396
spec 10411 127 10412
spec 10397 112 10413
spec 10377 5 10414
spec 10355 17 10415
spec 10329 1 10416
mp 10306 10417 3396
mp 10272 10418 3396
mp 10300 3396 3396
intro 10420
intro 10421
mp 10301 10419 10422
intro 10423
dne 10424
intro 10425
mp 10269 3396 3396
intro 10427
intro 10428
mp 10271 3396 10429
intro 10430
dne 10431
mp 10269 10426 10432
intro 10433
mp 2542 3396 3396
intro 10435
intro 10436
mp 10271 3396 10437
intro 10438
dne 10439
mp 2542 10434 10440
intro 10441
mp 10272 10442 3396
mp 10300 3396 10443
intro 10444
gen 10445
mp 10274 10299 10446
intro 10447
dne 10448
intro 10449
mp 2569 3396 3396
intro 10451
intro 10452
mp 2571 3396 10453
intro 10454
dne 10455
mp 2569 10450 10456
intro 10457
mp 2567 3396 3396
intro 10459
intro 10460
mp 2571 3396 10461
intro 10462
dne 10463
mp 2567 10458 10464
intro 10465
mp 2572 10466 3396
mp 37 3396 10467
intro 10468
gen 10469
mp 2574 10268 10470
intro 10471
dne 10472
mp 104 3396 10473
intro 10474
= 1 5
mp 2580 3396 3396
intro 10477
intro 10478
mp 2591 3396 10479
intro 10480
dne 10481
mp 2562 10482 3396
refl 1
law 10484
subst 10476 1 0 10483 10485
mp 2563 3396 3396
intro 10487
intro 10488
mp 2578 3396 10489
intro 10490
dne 10491
mp 2562 10492 3396
subst 2550 0 1 10486 10493
mp 104 3396 10494
intro 10495
mp 10249 10475 10496
intro 10497
dne 10498
intro 10499
intro 10500
gen 10501
gen 10502
gen 10503
gen 10504
mp 2598 10248 10505
intro 10506
= 379 193
imp 10508 89
all 10509
spec 352 127 3396
= 231 298
imp 10512 89
all 10513
imp 10514 89
= 231 576
imp 10516 89
all 10517
imp 10518 89
= 577 5
imp 10520 89
all 10521
imp 10522 89
imp 10523 244
imp 10519 10524
spec 10209 168 10210
spec 10525 127 10526
spec 10213 17 10214
mp 10260 10528 10262
mp 10515 10527 10529
mp 2532 3396 3396
intro 10531
intro 10532
mp 2537 3396 10533
intro 10534
dne 10535
mp 2532 10530 10536
mp 8835 10511 10537
= 127 17
imp 2549 89
imp 10539 10540
imp 10541 89
= 577 6
imp 10543 89
all 10544
imp 10545 89
* 193 127
+ 10547 112
= 10548 527
imp 10549 89
imp 10546 10550
imp 10551 89
* 193 17
+ 10553 5
= 10554 527
imp 10555 89
imp 173 10556
imp 10557 89
= 113 379
imp 10559 89
all 10560
imp 10561 89
= 2052 112
imp 10563 89
all 10564
imp 10565 89
= 1131 5
imp 10567 89
all 10568
imp 10569 89
= 8 527
imp 10571 89
all 10572
imp 10573 89
imp 10574 2829
imp 10570 10575
spec 214 127 3396
spec 10576 17 10577
= 680 168
imp 10579 89
all 10580
imp 10581 89
* 6 112
+ 10583 17
= 10584 534
+ 58 127
= 10586 534
imp 10587 378
imp 10585 10588
imp 10582 10589
+ 753 112
= 10591 705
+ 1403 379
= 10593 705
imp 10594 204
imp 10592 10595
imp 1906 10596
all 10597
* 298 5
+ 10599 127
= 10600 794
= 602 794
imp 10602 204
imp 10601 10603
imp 1572 10604
all 10605
all 10606
= 584 921
= 587 921
imp 10609 204
imp 10608 10610
imp 582 10611
all 10612
all 10613
all 10614
= 584 1062
= 587 1062
imp 10617 204
imp 10616 10618
imp 582 10619
all 10620
all 10621
all 10622
all 10623
spec 596 527 3396
spec 10624 1 10625
spec 10615 5 10626
spec 10607 112 10627
spec 10598 17 10628
spec 10590 127 10629
mp 173 10630 3396
mp 10555 10631 3396
mp 10549 10632 3396
mp 10566 10578 10633
= 929 168
imp 10635 89
all 10636
imp 10637 89
* 6 379
+ 10639 127
= 10640 534
+ 58 17
= 10642 534
imp 10643 10574
imp 10641 10644
imp 10638 10645
= 2294 298
imp 10647 89
all 10648
imp 10649 89
+ 753 379
= 10651 705
+ 1403 112
= 10653 705
imp 10654 204
imp 10652 10655
imp 10650 10656
all 10657
= 1124 576
imp 10659 89
all 10660
imp 10661 89
+ 10599 527
= 10663 794
imp 10664 10603
imp 10662 10665
all 10666
all 10667
spec 10615 112 10626
spec 10668 5 10669
spec 10658 127 10670
spec 10646 17 10671
mp 10546 10672 3396
mp 10549 10673 3396
mp 10555 10674 3396
mp 10562 10634 10675
mp 10539 3396 10676
+ 10547 5
= 10548 10678
+ 1 127
= 10680 42
imp 10681 10539
+ 1 379
= 10683 13
imp 10684 10349
all 10685
spec 46 112 3396
spec 10686 5 10687
spec 10682 10547 10688
= 10640 1
= 10584 10642
= 1 379
refl 127
law 10693
subst 10692 127 17 10676 10694
refl 10554
law 10696
subst 10691 17 127 10695 10697
= 1 10584
subst 10699 10554 527 3396 10697
subst 3456 10554 10678 10698 10700
subst 10690 527 10678 10701 3396
mp 10679 10689 10702
mp 2549 10677 10703
intro 10704
intro 10705
mp 10555 3396 3396
intro 10707
intro 10708
mp 10557 3396 10709
intro 10710
dne 10711
mp 10555 10706 10712
intro 10713
mp 173 3396 3396
intro 10715
intro 10716
mp 10557 3396 10717
intro 10718
dne 10719
mp 173 10714 10720
intro 10721
= 680 5
imp 10723 89
all 10724
imp 10725 89
+ 10130 17
= 10727 534
imp 10728 89
imp 10726 10729
imp 10730 89
subst 10731 379 193 3396 3396
mp 10558 10722 10732
intro 10733
mp 10549 3396 3396
intro 10735
intro 10736
mp 10551 3396 10737
intro 10738
dne 10739
mp 10549 10734 10740
intro 10741
mp 10546 3396 3396
intro 10743
intro 10744
mp 10551 3396 10745
intro 10746
dne 10747
mp 10546 10742 10748
intro 10749
= 929 5
imp 10751 89
all 10752
imp 10753 89
* 1 379
+ 10755 127
= 10756 534
imp 10757 89
imp 10754 10758
imp 10759 89
subst 10760 379 193 3396 3396
mp 10552 10750 10761
mp 10542 3396 10762
intro 10763
gen 10764
mp 10510 10538 10765
intro 10766
dne 10767
intro 10768
intro 10769
gen 10770
gen 10771
gen 10772
gen 10773
gen 10774
gen 10775
mp 2561 10507 10776
intro 10777
* 578 1138
s 10779
= 577 10780
imp 10781 89
all 10782
imp 10783 89
* 1 10780
+ 10785 127
= 2335 10786
imp 10787 89
all 10788
imp 10789 89
imp 10790 89
imp 10784 10791
imp 10792 89
* 578 1146
s 10794
= 680 10795
imp 10796 89
all 10797
imp 10798 89
* 1 10795
+ 10800 112
= 1175 10801
imp 10802 89
all 10803
imp 10804 89
imp 10805 89
imp 10799 10806
imp 10807 89
* 578 1062
s 10809
= 169 10810
imp 10811 89
all 10812
imp 10813 89
* 1 10810
+ 10815 17
= 1183 10816
imp 10817 89
all 10818
imp 10819 89
imp 10820 89
imp 10814 10821
imp 10822 89
imp 1026 2507
imp 10823 10824
imp 10808 10825
imp 10793 10826
all 10827
all 10828
all 10829
all 10830
imp 10574 10831
all 10832
* 844 1062
s 10834
= 929 10835
imp 10836 89
all 10837
imp 10838 89
* 1 10835
+ 10840 379
= 1183 10841
imp 10842 89
all 10843
imp 10844 89
imp 10845 89
imp 10839 10846
imp 10847 89
* 844 794
s 10849
= 577 10850
imp 10851 89
all 10852
imp 10853 89
* 1 10850
+ 10855 127
= 921 10856
imp 10857 89
all 10858
imp 10859 89
imp 10860 89
imp 10854 10861
imp 10862 89
* 844 534
s 10864
= 680 10865
imp 10866 89
all 10867
imp 10868 89
* 1 10865
+ 10870 112
= 705 10871
imp 10872 89
all 10873
imp 10874 89
imp 10875 89
imp 10869 10876
imp 10877 89
= 363 1
imp 9647 10879
imp 10878 10880
imp 10863 10881
imp 10848 10882
* 965 1183
s 10884
= 2294 10885
imp 10886 89
all 10887
imp 10888 89
* 1 10885
+ 10890 527
= 1146 10891
imp 10892 89
all 10893
imp 10894 89
imp 10895 89
imp 10889 10896
imp 10897 89
* 965 921
s 10899
= 929 10900
imp 10901 89
all 10902
imp 10903 89
* 1 10900
+ 10905 379
= 1062 10906
imp 10907 89
all 10908
imp 10909 89
imp 10910 89
imp 10904 10911
imp 10912 89
* 965 705
s 10914
= 169 10915
imp 10916 89
all 10917
imp 10918 89
* 1 10915
+ 10920 17
= 794 10921
imp 10922 89
all 10923
imp 10924 89
imp 10925 89
imp 10919 10926
imp 10927 89
= 2543 1
imp 9744 10929
imp 10928 10930
imp 10913 10931
imp 10898 10932
all 10933
* 930 1146
s 10935
= 1124 10936
imp 10937 89
all 10938
imp 10939 89
* 1 10936
+ 10941 534
= 1175 10942
imp 10943 89
all 10944
imp 10945 89
imp 10946 89
imp 10940 10947
imp 10948 89
* 930 1062
s 10950
= 680 10951
imp 10952 89
all 10953
imp 10954 89
* 1 10951
+ 10956 112
= 1183 10957
imp 10958 89
all 10959
imp 10960 89
imp 10961 89
imp 10955 10962
imp 10963 89
* 930 794
s 10965
= 169 10966
imp 10967 89
all 10968
imp 10969 89
* 1 10966
+ 10971 17
= 921 10972
imp 10973 89
all 10974
imp 10975 89
imp 10976 89
imp 10970 10977
imp 10978 89
= 680 1072
imp 10980 89
all 10981
imp 10982 89
+ 1077 112
= 17 10984
imp 10985 89
all 10986
imp 10987 89
imp 10988 89
imp 10983 10989
imp 10990 89
imp 10991 89
imp 1069 10992
imp 10993 89
imp 10994 89
imp 748 10995
imp 10996 89
imp 10997 89
all 10998
imp 10999 89
imp 11000 89
all 11001
imp 11002 89
imp 11003 2507
imp 10979 11004
imp 10964 11005
imp 10949 11006
all 11007
all 11008
* 1070 1175
s 11010
= 577 11011
imp 11012 89
all 11013
imp 11014 89
* 1 11011
+ 11016 127
= 1138 11017
imp 11018 89
all 11019
imp 11020 89
imp 11021 89
imp 11015 11022
imp 11023 89
* 1070 1183
s 11025
= 680 11026
imp 11027 89
all 11028
imp 11029 89
* 1 11026
+ 11031 112
= 1146 11032
imp 11033 89
all 11034
imp 11035 89
imp 11036 89
imp 11030 11037
imp 11038 89
* 1070 921
s 11040
= 169 11041
imp 11042 89
all 11043
imp 11044 89
* 1 11041
+ 11046 17
= 1062 11047
imp 11048 89
all 11049
imp 11050 89
imp 11051 89
imp 11045 11052
imp 11053 89
imp 11054 10824
imp 11039 11055
imp 11024 11056
all 11057
all 11058
all 11059
= 2052 379
imp 11061 89
all 11062
imp 11063 89
spec 10832 127 3396
spec 92 127 3396
mp 11064 11065 11066
spec 11060 112 11067
spec 11009 17 11068
spec 10934 5 11069
spec 10883 1 11070
mp 2259 11071 3396
mp 2274 11072 3396
mp 2289 11073 3396
mp 1026 11074 3396
intro 11075
* 1643 1138
s 11077
= 577 11078
imp 11079 89
all 11080
imp 11081 89
* 1 11078
+ 11083 127
= 2335 11084
imp 11085 89
all 11086
imp 11087 89
imp 11088 89
imp 11082 11089
imp 11090 89
* 1643 1146
s 11092
= 680 11093
imp 11094 89
all 11095
imp 11096 89
* 1 11093
+ 11098 112
= 1175 11099
imp 11100 89
all 11101
imp 11102 89
imp 11103 89
imp 11097 11104
imp 11105 89
* 1643 1062
s 11107
= 169 11108
imp 11109 89
all 11110
imp 11111 89
* 1 11108
+ 11113 17
= 1183 11114
imp 11115 89
all 11116
imp 11117 89
imp 11118 89
imp 11112 11119
imp 11120 89
imp 11121 10824
imp 11106 11122
imp 11091 11123
all 11124
all 11125
all 11126
all 11127
imp 10319 11128
imp 10832 11129
all 11130
= 2 379
imp 11132 89
all 11133
imp 11134 89
= 577 2876
imp 11136 89
all 11137
imp 11138 89
+ 2881 127
= 1138 11140
imp 11141 89
all 11142
imp 11143 89
imp 11144 89
imp 11139 11145
imp 11146 89
* 51 1183
s 11148
= 680 11149
imp 11150 89
all 11151
imp 11152 89
* 1 11149
+ 11154 112
= 1146 11155
imp 11156 89
all 11157
imp 11158 89
imp 11159 89
imp 11153 11160
imp 11161 89
= 169 2201
imp 11163 89
all 11164
imp 11165 89
+ 2206 17
= 1062 11167
imp 11168 89
all 11169
imp 11170 89
imp 11171 89
imp 11166 11172
imp 11173 89
imp 11174 10824
imp 11162 11175
imp 11147 11176
all 11177
all 11178
all 11179
all 11180
imp 11135 11181
ind 10832
* 51 51
= 11184 1
spec 915 1 3396
imp 526 772
all 11187
all 11188
s 10599
= 577 11190
imp 11191 89
all 11192
imp 11193 89
* 1 11190
+ 11195 127
= 17 11196
imp 11197 89
all 11198
imp 11199 89
imp 11200 89
imp 11194 11201
imp 11202 89
imp 11203 89
imp 11189 11204
imp 11205 89
imp 11206 89
imp 748 11207
imp 11208 89
imp 11209 89
all 11210
imp 11211 89
imp 11212 89
all 11213
imp 11214 89
= 231 2876
imp 11216 89
all 11217
imp 11218 89
+ 2881 0
= 1138 11220
imp 11221 89
all 11222
imp 11223 89
imp 11224 89
imp 11219 11225
imp 11226 89
= 929 3854
imp 11228 89
all 11229
imp 11230 89
+ 3859 379
= 2335 11232
imp 11233 89
all 11234
imp 11235 89
imp 11236 89
imp 11231 11237
imp 11238 89
= 7 3854
imp 11240 89
all 11241
imp 11242 89
+ 3859 5
= 2335 11244
imp 11245 89
all 11246
imp 11247 89
imp 11248 89
imp 11243 11249
imp 11250 89
= 127 1
imp 11251 11252
imp 11239 11253
= 169 2861
imp 11255 89
all 11256
imp 11257 89
+ 2866 17
= 2312 11259
imp 11260 89
all 11261
imp 11262 89
imp 11263 89
imp 11258 11264
imp 11265 89
= 7 2861
imp 11267 89
all 11268
imp 11269 89
+ 2866 5
= 2312 11271
imp 11272 89
all 11273
imp 11274 89
imp 11275 89
imp 11270 11276
imp 11277 89
imp 11278 104
imp 11266 11279
all 11280
* 298 2312
s 11282
= 169 11283
imp 11284 89
all 11285
imp 11286 89
* 1 11283
+ 11288 17
= 2319 11289
imp 11290 89
all 11291
imp 11292 89
imp 11293 89
imp 11287 11294
imp 11295 89
= 7 11283
imp 11297 89
all 11298
imp 11299 89
+ 11288 5
= 2319 11301
imp 11302 89
all 11303
imp 11304 89
imp 11305 89
imp 11300 11306
imp 11307 89
imp 11308 104
imp 11296 11309
all 11310
all 11311
= 2295 477
imp 11313 89
all 11314
imp 11315 89
imp 11316 89
imp 475 11317
imp 11318 89
= 2295 632
imp 11320 89
all 11321
imp 11322 89
imp 11323 89
imp 631 11324
imp 11325 89
imp 11326 104
imp 11319 11327
all 11328
all 11329
all 11330
spec 645 1175 3396
spec 11331 1146 11332
spec 11312 0 11333
spec 11281 112 11334
spec 11254 0 11335
mp 11147 11336 3396
mp 11227 11337 3396
subst 11215 112 0 11338 3396
mp 913 11186 11339
subst 10476 1 51 11340 10485
spec 56 51 3396
subst 11185 51 1 11341 11342
= 3342 11184
= 733 11149
imp 11345 89
all 11346
imp 11347 89
+ 11154 51
= 1146 11349
imp 11350 89
all 11351
imp 11352 89
imp 11353 89
imp 11348 11354
imp 11355 89
* 51 1146
s 11357
= 577 11358
imp 11359 89
all 11360
imp 11361 89
* 1 11358
+ 11363 127
= 1175 11364
imp 11365 89
all 11366
imp 11367 89
imp 11368 89
imp 11362 11369
imp 11370 89
= 7 11358
imp 11372 89
all 11373
imp 11374 89
+ 11363 5
= 1175 11376
imp 11377 89
all 11378
imp 11379 89
imp 11380 89
imp 11375 11381
imp 11382 89
imp 11383 3455
imp 11371 11384
= 169 2876
imp 11386 89
all 11387
imp 11388 89
+ 2881 17
= 1138 11390
imp 11391 89
all 11392
imp 11393 89
imp 11394 89
imp 11389 11395
imp 11396 89
= 7 2876
imp 11398 89
all 11399
imp 11400 89
+ 2881 5
= 1138 11402
imp 11403 89
all 11404
imp 11405 89
imp 11406 89
imp 11401 11407
imp 11408 89
imp 11409 104
imp 11397 11410
all 11411
* 298 1138
s 11413
= 169 11414
imp 11415 89
all 11416
imp 11417 89
* 1 11414
+ 11419 17
= 2335 11420
imp 11421 89
all 11422
imp 11423 89
imp 11424 89
imp 11418 11425
imp 11426 89
= 7 11414
imp 11428 89
all 11429
imp 11430 89
+ 11419 5
= 2335 11432
imp 11433 89
all 11434
imp 11435 89
imp 11436 89
imp 11431 11437
imp 11438 89
imp 11439 104
imp 11427 11440
all 11441
all 11442
= 2312 477
imp 11444 89
all 11445
imp 11446 89
imp 11447 89
imp 475 11448
imp 11449 89
= 2312 632
imp 11451 89
all 11452
imp 11453 89
imp 11454 89
imp 631 11455
imp 11456 89
imp 11457 104
imp 11450 11458
all 11459
all 11460
all 11461
spec 645 1183 3396
spec 11462 1062 11463
spec 11443 0 11464
spec 11412 17 11465
spec 11385 51 11466
mp 11162 11467 3396
mp 11356 11468 3396
subst 10227 17 51 11469 10229
= 55 11184
= 1 17
= 733 2201
imp 11473 89
all 11474
imp 11475 89
+ 2206 51
= 1062 11477
imp 11478 89
all 11479
imp 11480 89
imp 11481 89
imp 11476 11482
imp 11483 89
* 51 1062
s 11485
= 680 11486
imp 11487 89
all 11488
imp 11489 89
* 1 11486
+ 11491 112
= 1183 11492
imp 11493 89
all 11494
imp 11495 89
imp 11496 89
imp 11490 11497
imp 11498 89
= 7 11486
imp 11500 89
all 11501
imp 11502 89
+ 11491 5
= 1183 11504
imp 11505 89
all 11506
imp 11507 89
imp 11508 89
imp 11503 11509
imp 11510 89
imp 11511 2550
imp 11499 11512
= 169 11149
imp 11514 89
all 11515
imp 11516 89
+ 11154 17
= 1146 11518
imp 11519 89
all 11520
imp 11521 89
imp 11522 89
imp 11517 11523
imp 11524 89
= 7 11149
imp 11526 89
all 11527
imp 11528 89
+ 11154 5
= 1146 11530
imp 11531 89
all 11532
imp 11533 89
imp 11534 89
imp 11529 11535
imp 11536 89
imp 11537 104
imp 11525 11538
all 11539
* 298 1146
s 11541
= 169 11542
imp 11543 89
all 11544
imp 11545 89
* 1 11542
+ 11547 17
= 1175 11548
imp 11549 89
all 11550
imp 11551 89
imp 11552 89
imp 11546 11553
imp 11554 89
= 7 11542
imp 11556 89
all 11557
imp 11558 89
+ 11547 5
= 1175 11560
imp 11561 89
all 11562
imp 11563 89
imp 11564 89
imp 11559 11565
imp 11566 89
imp 11567 104
imp 11555 11568
all 11569
all 11570
= 1138 477
imp 11572 89
all 11573
imp 11574 89
imp 11575 89
imp 475 11576
imp 11577 89
= 1138 632
imp 11579 89
all 11580
imp 11581 89
imp 11582 89
imp 631 11583
imp 11584 89
imp 11585 104
imp 11578 11586
all 11587
all 11588
all 11589
spec 645 921 3396
spec 11590 794 11591
spec 11571 0 11592
spec 11540 5 11593
spec 11513 51 11594
mp 11174 11595 3396
mp 11484 11596 3396
refl 5
law 11598
subst 11472 5 51 11597 11599
refl 11184
law 11601
subst 11471 51 5 11600 11602
subst 11344 51 17 11470 11603
subst 10879 11184 1 11343 11604
intro 11605
intro 11606
intro 11607
intro 11608
gen 11609
gen 11610
gen 11611
gen 11612
intro 11613
mp 11182 11183 11614
* 844 2319
s 11616
= 7 11617
imp 11618 89
all 11619
imp 11620 89
* 1 11617
+ 11622 5
= 2295 11623
imp 11624 89
all 11625
imp 11626 89
imp 11627 89
imp 11621 11628
imp 11629 89
imp 11630 89
all 11631
* 168 2295
s 11633
= 7 11634
imp 11635 89
all 11636
imp 11637 89
* 1 11634
+ 11639 5
= 2302 11640
imp 11641 89
all 11642
imp 11643 89
imp 11644 89
imp 11638 11645
imp 11646 89
imp 11647 89
all 11648
imp 11649 89
= 2946 333
imp 11651 89
all 11652
imp 11653 89
imp 11654 89
imp 322 11655
imp 11656 89
imp 11657 89
all 11658
imp 11659 89
all 11660
spec 350 2312 3396
spec 11661 2335 11662
spec 11650 127 11663
= 363 5
= 7 2314
imp 11666 89
all 11667
imp 11668 89
+ 2320 5
= 2319 11670
imp 11671 89
all 11672
imp 11673 89
imp 11674 89
imp 11669 11675
imp 11676 89
imp 11677 89
all 11678
* 168 2319
s 11680
= 7 11681
imp 11682 89
all 11683
imp 11684 89
* 1 11681
+ 11686 5
= 2295 11687
imp 11688 89
all 11689
imp 11690 89
imp 11691 89
imp 11685 11692
imp 11693 89
imp 11694 89
all 11695
imp 11696 89
= 2302 333
imp 11698 89
all 11699
imp 11700 89
imp 11701 89
imp 322 11702
imp 11703 89
imp 11704 89
all 11705
imp 11706 89
all 11707
spec 350 2335 3396
spec 11708 1138 11709
spec 11697 379 11710
= 2533 17
* 930 2335
s 11713
= 7 11714
imp 11715 89
all 11716
imp 11717 89
* 1 11714
+ 11719 5
= 2312 11720
imp 11721 89
all 11722
imp 11723 89
imp 11724 89
imp 11718 11725
imp 11726 89
imp 11727 89
all 11728
* 168 2312
s 11730
= 7 11731
imp 11732 89
all 11733
imp 11734 89
* 1 11731
+ 11736 5
= 2319 11737
imp 11738 89
all 11739
imp 11740 89
imp 11741 89
imp 11735 11742
imp 11743 89
imp 11744 89
all 11745
imp 11746 89
= 2295 333
imp 11748 89
all 11749
imp 11750 89
imp 11751 89
imp 322 11752
imp 11753 89
imp 11754 89
all 11755
imp 11756 89
all 11757
spec 350 1138 3396
spec 11758 1175 11759
spec 11747 527 11760
= 2616 112
* 1070 1138
s 11763
= 7 11764
imp 11765 89
all 11766
imp 11767 89
* 1 11764
+ 11769 5
= 2335 11770
imp 11771 89
all 11772
imp 11773 89
imp 11774 89
imp 11768 11775
imp 11776 89
imp 11777 89
all 11778
* 168 2335
s 11780
= 7 11781
imp 11782 89
all 11783
imp 11784 89
* 1 11781
+ 11786 5
= 2312 11787
imp 11788 89
all 11789
imp 11790 89
imp 11791 89
imp 11785 11792
imp 11793 89
imp 11794 89
all 11795
imp 11796 89
= 2319 333
imp 11798 89
all 11799
imp 11800 89
imp 11801 89
imp 322 11802
imp 11803 89
imp 11804 89
all 11805
imp 11806 89
all 11807
spec 350 1175 3396
spec 11808 1146 11809
spec 11797 534 11810
= 10012 127
imp 9647 89
all 11813
spec 888 112 3396
= 8802 379
= 8689 527
imp 5852 89
all 11818
= 5985 17
imp 11820 89
all 11821
imp 11822 89
imp 11823 191
= 25 5983
imp 11825 89
all 11826
imp 11827 89
= 1060 5996
imp 6033 1735
imp 11830 89
imp 11831 89
imp 11829 11832
imp 11833 89
imp 11834 89
all 11835
imp 11836 89
imp 11837 89
all 11838
imp 11839 89
imp 11840 89
all 11841
imp 11842 89
imp 11843 89
all 11844
imp 11845 89
imp 11828 11846
imp 11847 89
imp 11824 11848
imp 11849 89
imp 11850 89
all 11851
imp 11852 89
+ 127 379
spec 2041 11854 3396
spec 11853 379 11855
= 8712 534
= 3607 1
* 2451 10130
* 5869 5887
= 11860 1
* 1 2533
* 11862 17
* 5 2616
* 11864 112
= 11865 1
* 64 17
= 169 5996
imp 11868 89
all 11869
imp 11870 89
imp 11871 772
all 11872
all 11873
* 6212 5
s 11875
= 3060 11876
imp 11877 89
all 11878
imp 11879 89
* 1 11876
+ 11881 921
= 17 11882
imp 11883 89
all 11884
imp 11885 89
imp 11886 89
imp 11880 11887
imp 11888 89
imp 11889 89
imp 11874 11890
imp 11891 89
imp 11892 89
imp 748 11893
imp 11894 89
imp 11895 89
all 11896
imp 11897 89
imp 11898 89
all 11899
imp 11900 89
imp 5989 1461
imp 6057 1544
imp 11903 89
imp 11904 89
imp 6033 11905
imp 11906 89
imp 11907 89
imp 5997 11908
imp 11909 89
imp 11910 89
all 11911
imp 11912 89
imp 11913 89
all 11914
imp 11915 89
imp 11916 89
all 11917
imp 11918 89
imp 11919 89
all 11920
imp 11921 89
imp 5994 11922
imp 11923 89
imp 11902 11924
imp 11925 89
= 169 2382
imp 11927 89
all 11928
imp 11929 89
imp 11930 772
all 11931
all 11932
* 6438 5
s 11934
= 680 11935
imp 11936 89
all 11937
imp 11938 89
* 1 11935
+ 11940 112
= 17 11941
imp 11942 89
all 11943
imp 11944 89
imp 11945 89
imp 11939 11946
imp 11947 89
imp 11948 89
imp 11933 11949
imp 11950 89
imp 11951 89
imp 748 11952
imp 11953 89
imp 11954 89
all 11955
imp 11956 89
imp 11957 89
all 11958
imp 11959 89
= 10115 1
imp 11960 11961
imp 3185 11962
imp 1097 11963
imp 11926 11964
imp 6217 2562
* 59 527
= 11967 17
imp 11968 89
imp 1026 11969
imp 11970 89
imp 11971 89
imp 6285 11972
imp 11973 89
imp 11974 89
imp 6261 11975
imp 11976 89
imp 11977 89
imp 6225 11978
imp 11979 89
imp 11980 89
all 11981
imp 11982 89
imp 11983 89
all 11984
imp 11985 89
imp 11986 89
all 11987
imp 11988 89
imp 11989 89
all 11990
imp 11991 89
imp 6223 11992
imp 11993 89
imp 11966 11994
imp 11995 89
= 169 5800
imp 11997 89
all 11998
imp 11999 89
imp 12000 772
all 12001
all 12002
s 5996
* 12004 5
s 12005
= 680 12006
imp 12007 89
all 12008
imp 12009 89
* 1 12006
+ 12011 112
= 17 12012
imp 12013 89
all 12014
imp 12015 89
imp 12016 89
imp 12010 12017
imp 12018 89
imp 12019 89
imp 12003 12020
imp 12021 89
imp 12022 89
imp 748 12023
imp 12024 89
imp 12025 89
all 12026
imp 12027 89
imp 12028 89
all 12029
imp 12030 89
= 10107 1
imp 12031 12032
imp 2120 12033
imp 3185 12034
imp 11996 12035
all 12036
imp 6443 2050
imp 6510 2126
imp 12039 89
imp 12040 89
imp 6486 12041
imp 12042 89
imp 12043 89
imp 6451 12044
imp 12045 89
imp 12046 89
all 12047
imp 12048 89
imp 12049 89
all 12050
imp 12051 89
imp 12052 89
all 12053
imp 12054 89
imp 12055 89
all 12056
imp 12057 89
imp 6449 12058
imp 12059 89
imp 12038 12060
imp 12061 89
= 680 2385
imp 12063 89
all 12064
imp 12065 89
+ 2390 112
= 17 12067
imp 12068 89
all 12069
imp 12070 89
imp 12071 89
imp 12066 12072
imp 12073 89
imp 12074 89
imp 2381 12075
imp 12076 89
imp 12077 89
imp 748 12078
imp 12079 89
imp 12080 89
all 12081
imp 12082 89
imp 12083 89
all 12084
imp 12085 89
imp 12086 2189
imp 1211 12087
imp 1503 12088
imp 12062 12089
all 12090
all 12091
+ 12004 1
= 12093 1062
imp 12094 89
all 12095
imp 12096 89
imp 12097 2050
= 6669 5996
imp 12099 89
all 12100
imp 12101 89
= 6674 2374
= 169 7327
imp 12104 89
all 12105
imp 12106 89
imp 12107 772
all 12108
all 12109
* 8090 5
s 12111
= 929 12112
imp 12113 89
all 12114
imp 12115 89
* 1 12112
+ 12117 379
= 17 12118
imp 12119 89
all 12120
imp 12121 89
imp 12122 89
imp 12116 12123
imp 12124 89
imp 12125 89
imp 12110 12126
imp 12127 89
imp 12128 89
imp 748 12129
imp 12130 89
imp 12131 89
all 12132
imp 12133 89
imp 12134 89
all 12135
imp 12136 89
imp 6737 2126
imp 12138 89
imp 12139 89
imp 12137 12140
imp 12141 89
imp 12142 89
imp 12103 12143
imp 12144 89
imp 12145 89
all 12146
imp 12147 89
imp 12148 89
all 12149
imp 12150 89
imp 12151 89
all 12152
imp 12153 89
imp 12154 89
all 12155
imp 12156 89
imp 12102 12157
imp 12158 89
imp 12098 12159
imp 12160 89
= 929 1186
imp 12162 89
all 12163
imp 12164 89
+ 1191 379
= 17 12166
imp 12167 89
all 12168
imp 12169 89
imp 12170 89
imp 12165 12171
imp 12172 89
imp 12173 89
imp 1182 12174
imp 12175 89
imp 12176 89
imp 748 12177
imp 12178 89
imp 12179 89
all 12180
imp 12181 89
imp 12182 89
all 12183
imp 12184 89
= 680 5803
imp 12186 89
all 12187
imp 12188 89
+ 5808 112
= 17 12190
imp 12191 89
all 12192
imp 12193 89
imp 12194 89
imp 12189 12195
imp 12196 89
imp 12197 89
imp 5799 12198
imp 12199 89
imp 12200 89
imp 748 12201
imp 12202 89
imp 12203 89
all 12204
imp 12205 89
imp 12206 89
all 12207
imp 12208 89
imp 12209 2189
imp 2714 12210
imp 12185 12211
imp 12161 12212
all 12213
all 12214
all 12215
+ 1062 379
s 12217
+ 12218 1
= 12219 379
imp 12220 89
all 12221
imp 12222 89
imp 12223 2050
= 2052 12217
imp 12225 89
all 12226
imp 12227 89
+ 1175 705
= 2057 12229
+ 2295 1146
= 169 12231
imp 12232 89
all 12233
imp 12234 89
imp 12235 772
all 12236
all 12237
+ 2312 1062
s 12239
* 12240 5
s 12241
= 929 12242
imp 12243 89
all 12244
imp 12245 89
* 1 12242
+ 12247 379
= 17 12248
imp 12249 89
all 12250
imp 12251 89
imp 12252 89
imp 12246 12253
imp 12254 89
imp 12255 89
imp 12238 12256
imp 12257 89
imp 12258 89
imp 748 12259
imp 12260 89
imp 12261 89
all 12262
imp 12263 89
imp 12264 89
all 12265
imp 12266 89
imp 12267 2129
imp 12268 89
imp 12269 89
imp 12230 12270
imp 12271 89
imp 12272 89
all 12273
imp 12274 89
imp 12275 89
all 12276
imp 12277 89
imp 12278 89
all 12279
imp 12280 89
imp 12281 89
all 12282
imp 12283 89
imp 12228 12284
imp 12285 89
imp 12224 12286
imp 12287 89
+ 1138 794
= 169 12289
imp 12290 89
all 12291
imp 12292 89
imp 12293 772
all 12294
all 12295
+ 1146 534
s 12297
* 12298 5
s 12299
= 680 12300
imp 12301 89
all 12302
imp 12303 89
* 1 12300
+ 12305 112
= 17 12306
imp 12307 89
all 12308
imp 12309 89
imp 12310 89
imp 12304 12311
imp 12312 89
imp 12313 89
imp 12296 12314
imp 12315 89
imp 12316 89
imp 748 12317
imp 12318 89
imp 12319 89
all 12320
imp 12321 89
imp 12322 89
all 12323
imp 12324 89
imp 12325 2189
imp 992 12326
imp 1174 12327
imp 12288 12328
all 12329
all 12330
all 12331
all 12332
spec 2198 379 3396
spec 12333 527 12334
spec 12216 1 12335
spec 12092 5 12336
spec 12037 17 12337
spec 11965 534 12338
mp 5852 12339 3396
mp 1121 12340 3396
mp 1097 12341 3396
= 3044 11190
imp 12343 89
all 12344
imp 12345 89
+ 11195 1062
= 17 12347
imp 12348 89
all 12349
imp 12350 89
imp 12351 89
imp 12346 12352
imp 12353 89
imp 12354 89
imp 11189 12355
imp 12356 89
imp 12357 89
imp 748 12358
imp 12359 89
imp 12360 89
all 12361
imp 12362 89
imp 12363 89
all 12364
imp 12365 89
* 6762 2953
s 12367
= 5781 12368
imp 12369 89
all 12370
imp 12371 89
* 1 12368
+ 12373 5779
= 2929 12374
imp 12375 89
all 12376
imp 12377 89
imp 12378 89
imp 12372 12379
imp 12380 89
= 3044 12368
imp 12382 89
all 12383
imp 12384 89
+ 12373 1062
= 2929 12386
imp 12387 89
all 12388
imp 12389 89
imp 12390 89
imp 12385 12391
imp 12392 89
* 3092 2929
s 12394
= 3028 12395
imp 12396 89
all 12397
imp 12398 89
* 1 12395
+ 12400 1183
= 2936 12401
imp 12402 89
all 12403
imp 12404 89
imp 12405 89
imp 12399 12406
imp 12407 89
= 7 12395
imp 12409 89
all 12410
imp 12411 89
+ 12400 5
= 2936 12413
imp 12414 89
all 12415
imp 12416 89
imp 12417 89
imp 12412 12418
imp 12419 89
= 1062 1
imp 12420 12421
imp 12408 12422
* 7123 2936
s 12424
= 169 12425
imp 12426 89
all 12427
imp 12428 89
* 1 12425
+ 12430 17
= 2912 12431
imp 12432 89
all 12433
imp 12434 89
imp 12435 89
imp 12429 12436
imp 12437 89
= 7 12425
imp 12439 89
all 12440
imp 12441 89
+ 12430 5
= 2912 12443
imp 12444 89
all 12445
imp 12446 89
imp 12447 89
imp 12442 12448
imp 12449 89
imp 12450 104
imp 12438 12451
all 12452
* 298 2912
s 12454
= 169 12455
imp 12456 89
all 12457
imp 12458 89
* 1 12455
+ 12460 17
= 2919 12461
imp 12462 89
all 12463
imp 12464 89
imp 12465 89
imp 12459 12466
imp 12467 89
= 7 12455
imp 12469 89
all 12470
imp 12471 89
+ 12460 5
= 2919 12473
imp 12474 89
all 12475
imp 12476 89
imp 12477 89
imp 12472 12478
imp 12479 89
imp 12480 104
imp 12468 12481
all 12482
all 12483
= 2895 477
imp 12485 89
all 12486
imp 12487 89
imp 12488 89
imp 475 12489
imp 12490 89
= 2895 632
imp 12492 89
all 12493
imp 12494 89
imp 12495 89
imp 631 12496
imp 12497 89
imp 12498 104
imp 12491 12499
all 12500
all 12501
all 12502
spec 645 2953 3396
spec 12503 2946 12504
spec 12484 1476 12505
spec 12453 921 12506
spec 12423 2360 12507
mp 12393 12508 3396
* 6762 2302
s 12510
= 5871 12511
imp 12512 89
all 12513
imp 12514 89
* 1 12511
+ 12516 5869
= 2946 12517
imp 12518 89
all 12519
imp 12520 89
imp 12521 89
imp 12515 12522
imp 12523 89
* 6762 2319
s 12525
= 5889 12526
imp 12527 89
all 12528
imp 12529 89
* 1 12526
+ 12531 5887
= 2295 12532
imp 12533 89
all 12534
imp 12535 89
imp 12536 89
imp 12530 12537
imp 12538 89
imp 12539 89
imp 12524 12540
imp 12541 89
imp 12542 89
imp 12381 12543
* 1184 2319
s 12545
= 577 12546
imp 12547 89
all 12548
imp 12549 89
* 1 12546
+ 12551 127
= 2295 12552
imp 12553 89
all 12554
imp 12555 89
imp 12556 89
imp 12550 12557
imp 12558 89
* 1184 2302
s 12560
= 929 12561
imp 12562 89
all 12563
imp 12564 89
* 1 12561
+ 12566 379
= 2946 12567
imp 12568 89
all 12569
imp 12570 89
imp 12571 89
imp 12565 12572
imp 12573 89
* 1184 2953
s 12575
= 2294 12576
imp 12577 89
all 12578
imp 12579 89
* 1 12576
+ 12581 527
= 2929 12582
imp 12583 89
all 12584
imp 12585 89
imp 12586 89
imp 12580 12587
imp 12588 89
* 1184 2936
s 12590
= 1124 12591
imp 12592 89
all 12593
imp 12594 89
* 1 12591
+ 12596 534
= 2912 12597
imp 12598 89
all 12599
imp 12600 89
imp 12601 89
imp 12595 12602
imp 12603 89
= 3028 2312
imp 12605 89
all 12606
imp 12607 89
= 3925 2319
imp 12609 89
all 12610
imp 12611 89
* 1147 2912
s 12613
= 2642 12614
imp 12615 89
all 12616
imp 12617 89
* 1 12614
+ 12619 705
= 2919 12620
imp 12621 89
all 12622
imp 12623 89
imp 12624 89
imp 12618 12625
imp 12626 89
* 1147 2929
s 12628
= 1124 12629
imp 12630 89
all 12631
imp 12632 89
* 1 12629
+ 12634 534
= 2936 12635
imp 12636 89
all 12637
imp 12638 89
imp 12639 89
imp 12633 12640
imp 12641 89
* 1147 2946
s 12643
= 2294 12644
imp 12645 89
all 12646
imp 12647 89
* 1 12644
+ 12649 527
= 2953 12650
imp 12651 89
all 12652
imp 12653 89
imp 12654 89
imp 12648 12655
imp 12656 89
* 1147 2295
s 12658
= 929 12659
imp 12660 89
all 12661
imp 12662 89
* 1 12659
+ 12664 379
= 2302 12665
imp 12666 89
all 12667
imp 12668 89
imp 12669 89
imp 12663 12670
imp 12671 89
= 5985 12395
imp 12673 89
all 12674
imp 12675 89
+ 12400 5983
= 2936 12677
imp 12678 89
all 12679
imp 12680 89
imp 12681 89
imp 12676 12682
imp 12683 89
* 127 527
s 12685
+ 12686 1
* 3092 2946
s 12688
= 12687 12689
imp 12690 89
all 12691
imp 12692 89
* 1 12689
+ 12694 12685
= 2953 12695
imp 12696 89
all 12697
imp 12698 89
imp 12699 89
imp 12693 12700
imp 12701 89
* 3092 2295
s 12703
= 6117 12704
imp 12705 89
all 12706
imp 12707 89
* 1 12704
+ 12709 6115
= 2302 12710
imp 12711 89
all 12712
imp 12713 89
imp 12714 89
imp 12708 12715
imp 12716 89
imp 12717 89
imp 12702 12718
imp 12719 89
imp 12720 89
imp 12684 12721
imp 12722 89
imp 6081 12723
imp 3185 12724
imp 12672 12725
imp 12657 12726
imp 12642 12727
imp 12627 12728
imp 12612 12729
= 4122 2295
imp 12731 89
all 12732
imp 12733 89
* 2663 2919
s 12735
= 3076 12736
imp 12737 89
all 12738
imp 12739 89
* 1 12736
+ 12741 794
= 2895 12742
imp 12743 89
all 12744
imp 12745 89
imp 12746 89
imp 12740 12747
imp 12748 89
* 2663 2936
s 12750
= 2642 12751
imp 12752 89
all 12753
imp 12754 89
* 1 12751
+ 12756 705
= 2912 12757
imp 12758 89
all 12759
imp 12760 89
imp 12761 89
imp 12755 12762
imp 12763 89
* 2663 2953
s 12765
= 1124 12766
imp 12767 89
all 12768
imp 12769 89
* 1 12766
+ 12771 534
= 2929 12772
imp 12773 89
all 12774
imp 12775 89
imp 12776 89
imp 12770 12777
imp 12778 89
* 2663 2302
s 12780
= 2294 12781
imp 12782 89
all 12783
imp 12784 89
* 1 12781
+ 12786 527
= 2946 12787
imp 12788 89
all 12789
imp 12790 89
imp 12791 89
imp 12785 12792
imp 12793 89
= 6213 12425
imp 12795 89
all 12796
imp 12797 89
+ 12430 2372
= 2912 12799
imp 12800 89
all 12801
imp 12802 89
imp 12803 89
imp 12798 12804
imp 12805 89
* 7123 2953
s 12807
= 6327 12808
imp 12809 89
all 12810
imp 12811 89
* 1 12808
+ 12813 6325
= 2929 12814
imp 12815 89
all 12816
imp 12817 89
imp 12818 89
imp 12812 12819
imp 12820 89
* 5 527
s 12822
+ 12823 1
* 7123 2302
s 12825
= 12824 12826
imp 12827 89
all 12828
imp 12829 89
* 1 12826
+ 12831 12822
= 2946 12832
imp 12833 89
all 12834
imp 12835 89
imp 12836 89
imp 12830 12837
imp 12838 89
imp 12839 89
imp 12821 12840
imp 12841 89
imp 12842 89
imp 12806 12843
imp 12844 89
imp 6309 12845
imp 2120 12846
imp 12794 12847
imp 12779 12848
imp 12764 12849
imp 12749 12850
imp 12734 12851
all 12852
= 4355 2302
imp 12854 89
all 12855
imp 12856 89
* 3423 2895
s 12858
= 3060 12859
imp 12860 89
all 12861
imp 12862 89
* 1 12859
+ 12864 921
= 2902 12865
imp 12866 89
all 12867
imp 12868 89
imp 12869 89
imp 12863 12870
imp 12871 89
* 3423 2912
s 12873
= 3076 12874
imp 12875 89
all 12876
imp 12877 89
* 1 12874
+ 12879 794
= 2919 12880
imp 12881 89
all 12882
imp 12883 89
imp 12884 89
imp 12878 12885
imp 12886 89
* 3423 2929
s 12888
= 2642 12889
imp 12890 89
all 12891
imp 12892 89
* 1 12889
+ 12894 705
= 2936 12895
imp 12896 89
all 12897
imp 12898 89
imp 12899 89
imp 12893 12900
imp 12901 89
* 3423 2946
s 12903
= 680 12904
imp 12905 89
all 12906
imp 12907 89
* 1 12904
+ 12909 112
= 2953 12910
imp 12911 89
all 12912
imp 12913 89
imp 12914 89
imp 12908 12915
imp 12916 89
* 7151 2912
s 12918
= 6439 12919
imp 12920 89
all 12921
imp 12922 89
* 1 12919
+ 12924 5791
= 2919 12925
imp 12926 89
all 12927
imp 12928 89
imp 12929 89
imp 12923 12930
imp 12931 89
* 17 705
s 12933
+ 12934 1
* 7151 2929
s 12936
= 12935 12937
imp 12938 89
all 12939
imp 12940 89
* 1 12937
+ 12942 12933
= 2936 12943
imp 12944 89
all 12945
imp 12946 89
imp 12947 89
imp 12941 12948
imp 12949 89
* 7151 2946
s 12951
= 2471 12952
imp 12953 89
all 12954
imp 12955 89
* 1 12952
+ 12957 2469
= 2953 12958
imp 12959 89
all 12960
imp 12961 89
imp 12962 89
imp 12956 12963
imp 12964 89
imp 12965 89
imp 12950 12966
imp 12967 89
imp 12968 89
imp 12932 12969
imp 12970 89
imp 6534 12971
imp 1211 12972
imp 12917 12973
imp 12902 12974
imp 12887 12975
imp 12872 12976
imp 12857 12977
all 12978
all 12979
= 7618 2946
imp 12981 89
all 12982
imp 12983 89
* 4123 2902
s 12985
= 3044 12986
imp 12987 89
all 12988
imp 12989 89
* 1 12986
+ 12991 1062
= 3688 12992
imp 12993 89
all 12994
imp 12995 89
imp 12996 89
imp 12990 12997
imp 12998 89
* 4123 2919
s 13000
= 3060 13001
imp 13002 89
all 13003
imp 13004 89
* 1 13001
+ 13006 921
= 2895 13007
imp 13008 89
all 13009
imp 13010 89
imp 13011 89
imp 13005 13012
imp 13013 89
* 4123 2936
s 13015
= 577 13016
imp 13017 89
all 13018
imp 13019 89
* 1 13016
+ 13021 127
= 2912 13022
imp 13023 89
all 13024
imp 13025 89
imp 13026 89
imp 13020 13027
imp 13028 89
* 4123 2953
s 13030
= 680 13031
imp 13032 89
all 13033
imp 13034 89
* 1 13031
+ 13036 112
= 2929 13037
imp 13038 89
all 13039
imp 13040 89
imp 13041 89
imp 13035 13042
imp 13043 89
imp 12097 191
imp 12137 6740
imp 13046 89
imp 13047 89
imp 12103 13048
imp 13049 89
imp 13050 89
all 13051
imp 13052 89
imp 13053 89
all 13054
imp 13055 89
imp 13056 89
all 13057
imp 13058 89
imp 13059 89
all 13060
imp 13061 89
imp 12102 13062
imp 13063 89
imp 13045 13064
imp 13065 89
* 7181 2919
s 13067
= 12093 13068
imp 13069 89
all 13070
imp 13071 89
* 1 13068
+ 13073 5996
= 2895 13074
imp 13075 89
all 13076
imp 13077 89
imp 13078 89
imp 13072 13079
imp 13080 89
* 7181 2936
s 13082
= 2453 13083
imp 13084 89
all 13085
imp 13086 89
* 1 13083
+ 13088 2451
= 2912 13089
imp 13090 89
all 13091
imp 13092 89
imp 13093 89
imp 13087 13094
imp 13095 89
* 7181 2953
s 13097
= 2471 13098
imp 13099 89
all 13100
imp 13101 89
* 1 13098
+ 13103 2469
= 2929 13104
imp 13105 89
all 13106
imp 13107 89
imp 13108 89
imp 13102 13109
imp 13110 89
imp 13111 89
imp 13096 13112
imp 13113 89
imp 13114 89
imp 13081 13115
imp 13116 89
imp 13066 13117
imp 2714 13118
imp 13044 13119
imp 13029 13120
imp 13014 13121
imp 12999 13122
imp 12984 13123
all 13124
all 13125
all 13126
= 7819 2953
imp 13128 89
all 13129
imp 13130 89
* 4356 3688
s 13132
= 3028 13133
imp 13134 89
all 13135
imp 13136 89
* 1 13133
+ 13138 1183
= 3981 13139
imp 13140 89
all 13141
imp 13142 89
imp 13143 89
imp 13137 13144
imp 13145 89
* 4356 2895
s 13147
= 929 13148
imp 13149 89
all 13150
imp 13151 89
* 1 13148
+ 13153 379
= 2902 13154
imp 13155 89
all 13156
imp 13157 89
imp 13158 89
imp 13152 13159
imp 13160 89
* 4356 2912
s 13162
= 577 13163
imp 13164 89
all 13165
imp 13166 89
* 1 13163
+ 13168 127
= 2919 13169
imp 13170 89
all 13171
imp 13172 89
imp 13173 89
imp 13167 13174
imp 13175 89
* 4356 2929
s 13177
= 680 13178
imp 13179 89
all 13180
imp 13181 89
* 1 13178
+ 13183 112
= 2936 13184
imp 13185 89
all 13186
imp 13187 89
imp 13188 89
imp 13182 13189
imp 13190 89
+ 379 1183
s 13192
+ 13193 1
= 13194 1183
imp 13195 89
all 13196
imp 13197 89
imp 13198 191
= 3238 13192
imp 13200 89
all 13201
imp 13202 89
+ 705 1138
= 3243 13204
+ 1146 2302
= 169 13206
imp 13207 89
all 13208
imp 13209 89
imp 13210 772
all 13211
all 13212
+ 1062 2319
s 13214
* 13215 5
s 13216
= 929 13217
imp 13218 89
all 13219
imp 13220 89
* 1 13217
+ 13222 379
= 17 13223
imp 13224 89
all 13225
imp 13226 89
imp 13227 89
imp 13221 13228
imp 13229 89
imp 13230 89
imp 13213 13231
imp 13232 89
imp 13233 89
imp 748 13234
imp 13235 89
imp 13236 89
all 13237
imp 13238 89
imp 13239 89
all 13240
imp 13241 89
imp 13242 3320
imp 13243 89
imp 13244 89
imp 13205 13245
imp 13246 89
imp 13247 89
all 13248
imp 13249 89
imp 13250 89
all 13251
imp 13252 89
imp 13253 89
all 13254
imp 13255 89
imp 13256 89
all 13257
imp 13258 89
imp 13203 13259
imp 13260 89
imp 13199 13261
imp 13262 89
* 7970 2895
s 13264
= 13194 13265
imp 13266 89
all 13267
imp 13268 89
* 1 13265
+ 13270 13192
= 2902 13271
imp 13272 89
all 13273
imp 13274 89
imp 13275 89
imp 13269 13276
imp 13277 89
* 7970 2912
s 13279
= 2453 13280
imp 13281 89
all 13282
imp 13283 89
* 1 13280
+ 13285 2451
= 2919 13286
imp 13287 89
all 13288
imp 13289 89
imp 13290 89
imp 13284 13291
imp 13292 89
* 7970 2929
s 13294
= 2471 13295
imp 13296 89
all 13297
imp 13298 89
* 1 13295
+ 13300 2469
= 2936 13301
imp 13302 89
all 13303
imp 13304 89
imp 13305 89
imp 13299 13306
imp 13307 89
imp 13308 89
imp 13293 13309
imp 13310 89
imp 13311 89
imp 13278 13312
imp 13313 89
imp 13263 13314
imp 6057 13315
imp 13191 13316
imp 13176 13317
imp 13161 13318
imp 13146 13319
imp 13131 13320
all 13321
all 13322
all 13323
all 13324
= 8034 2929
imp 13326 89
all 13327
imp 13328 89
* 3290 3981
s 13330
= 2294 13331
imp 13332 89
all 13333
imp 13334 89
* 1 13331
+ 13336 527
= 4213 13337
imp 13338 89
all 13339
imp 13340 89
imp 13341 89
imp 13335 13342
imp 13343 89
* 3290 2902
s 13345
= 929 13346
imp 13347 89
all 13348
imp 13349 89
* 1 13346
+ 13351 379
= 3688 13352
imp 13353 89
all 13354
imp 13355 89
imp 13356 89
imp 13350 13357
imp 13358 89
* 3290 2919
s 13360
= 577 13361
imp 13362 89
all 13363
imp 13364 89
* 1 13361
+ 13366 127
= 2895 13367
imp 13368 89
all 13369
imp 13370 89
imp 13371 89
imp 13365 13372
imp 13373 89
* 3290 2936
s 13375
= 680 13376
imp 13377 89
all 13378
imp 13379 89
* 1 13376
+ 13381 112
= 2912 13382
imp 13383 89
all 13384
imp 13385 89
imp 13386 89
imp 13380 13387
imp 13388 89
* 8198 2902
s 13390
= 2362 13391
imp 13392 89
all 13393
imp 13394 89
* 1 13391
+ 13396 2360
= 3688 13397
imp 13398 89
all 13399
imp 13400 89
imp 13401 89
imp 13395 13402
imp 13403 89
* 8198 2919
s 13405
= 2453 13406
imp 13407 89
all 13408
imp 13409 89
* 1 13406
+ 13411 2451
= 2895 13412
imp 13413 89
all 13414
imp 13415 89
imp 13416 89
imp 13410 13417
imp 13418 89
* 8198 2936
s 13420
= 2471 13421
imp 13422 89
all 13423
imp 13424 89
* 1 13421
+ 13426 2469
= 2912 13427
imp 13428 89
all 13429
imp 13430 89
imp 13431 89
imp 13425 13432
imp 13433 89
imp 13434 89
imp 13419 13435
imp 13436 89
imp 13437 89
imp 13404 13438
imp 13439 89
imp 2434 13440
imp 1121 13441
imp 13389 13442
imp 13374 13443
imp 13359 13444
imp 13344 13445
imp 13329 13446
all 13447
all 13448
all 13449
all 13450
all 13451
spec 4549 1062 3396
spec 13452 527 13453
spec 13325 379 13454
spec 13127 127 13455
spec 12980 112 13456
spec 12853 17 13457
spec 12730 1 13458
mp 12608 13459 3396
mp 12604 13460 3396
mp 12589 13461 3396
mp 12574 13462 3396
mp 12559 13463 3396
mp 1097 13464 3396
mp 5852 13465 3396
mp 12381 3396 3396
intro 13467
intro 13468
mp 12544 13466 13469
intro 13470
dne 13471
mp 12381 12509 13472
subst 12366 921 2360 13473 3396
mp 11901 12342 13474
* 59 112
= 13476 10115
= 1 2616
= 2616 1
imp 11003 13479
imp 12672 13480
imp 12657 13481
imp 12642 13482
= 169 12781
imp 13484 89
all 13485
imp 13486 89
+ 12786 17
= 2946 13488
imp 13489 89
all 13490
imp 13491 89
imp 13492 89
imp 13487 13493
imp 13494 89
= 10343 1
imp 9426 13496
imp 13495 13497
imp 12779 13498
imp 12764 13499
all 13500
= 680 12889
imp 13502 89
all 13503
imp 13504 89
+ 12894 112
= 2936 13506
imp 13507 89
all 13508
imp 13509 89
imp 13510 89
imp 13505 13511
imp 13512 89
= 169 12904
imp 13514 89
all 13515
imp 13516 89
+ 12909 17
= 2953 13518
imp 13519 89
all 13520
imp 13521 89
imp 13522 89
imp 13517 13523
imp 13524 89
= 680 1478
imp 13526 89
all 13527
imp 13528 89
+ 1483 112
= 17 13530
imp 13531 89
all 13532
imp 13533 89
imp 13534 89
imp 13529 13535
imp 13536 89
imp 13537 89
imp 1475 13538
imp 13539 89
imp 13540 89
imp 748 13541
imp 13542 89
imp 13543 89
all 13544
imp 13545 89
imp 13546 89
all 13547
imp 13548 89
imp 13549 2507
imp 13525 13550
imp 13513 13551
imp 12887 13552
all 13553
all 13554
= 577 13001
imp 13556 89
all 13557
imp 13558 89
+ 13006 127
= 2895 13560
imp 13561 89
all 13562
imp 13563 89
imp 13564 89
imp 13559 13565
imp 13566 89
= 680 13016
imp 13568 89
all 13569
imp 13570 89
+ 13021 112
= 2912 13572
imp 13573 89
all 13574
imp 13575 89
imp 13576 89
imp 13571 13577
imp 13578 89
= 169 13031
imp 13580 89
all 13581
imp 13582 89
+ 13036 17
= 2929 13584
imp 13585 89
all 13586
imp 13587 89
imp 13588 89
imp 13583 13589
imp 13590 89
imp 13591 10824
imp 13579 13592
imp 13567 13593
all 13594
all 13595
all 13596
= 3238 2312
imp 13598 89
all 13599
imp 13600 89
= 3238 1184
imp 13602 89
all 13603
imp 13604 89
= 7312 1147
imp 13606 89
all 13607
imp 13608 89
= 3925 5
imp 13610 89
all 13611
imp 13612 89
= 7312 5
imp 13614 89
all 13615
imp 13616 89
imp 13613 13617
imp 13609 13618
= 7459 17
imp 13620 89
all 13621
imp 13622 89
= 7459 5
imp 13624 89
all 13625
imp 13626 89
imp 108 13627
imp 13623 13628
all 13629
spec 125 1062 3396
spec 13630 1476 13631
spec 13619 2335 13632
spec 102 1062 3396
mp 13605 13633 13634
mp 12608 13635 3396
mp 13601 3396 13636
spec 13597 379 13637
spec 13555 127 13638
spec 13501 112 13639
spec 13483 5 13640
mp 12589 13641 3396
mp 12574 13642 3396
mp 12559 13643 3396
mp 1121 13644 3396
refl 2533
law 13646
subst 13478 2533 5 13645 13647
refl 11867
law 13649
subst 13477 5 2533 13648 13650
subst 11866 11867 534 13475 13651
* 17 10108
* 1 13653
= 1 11865
* 1 10108
* 13656 17
* 127 379
* 5 13658
* 13659 112
= 13660 1
* 1 10109
* 13658 112
* 5 13663
= 13664 59
= 13663 1
* 127 5869
= 13667 1
* 10103 127
spec 10162 127 10163
* 2533 379
= 13671 10755
refl 10127
law 13673
subst 13672 363 10103 10168 13674
= 1 13671
* 2533 1
* 127 253
= 13677 13678
* 9394 1
* 379 59
= 13680 13681
all 13682
spec 86 112 3396
spec 13683 17 13684
spec 13679 127 13685
subst 13676 10127 10112 13686 13674
subst 13668 10127 13669 13675 13687
subst 13668 13669 13653 13670 13688
* 127 2811
= 13690 9526
* 379 1
= 13692 10755
spec 66 127 3396
spec 13693 17 13694
refl 10152
law 13696
subst 13691 146 2451 13695 13697
* 13658 1
* 127 13692
= 13699 13700
spec 13683 127 13684
spec 13701 17 13702
subst 13666 10152 10112 13698 13703
subst 13666 10112 13653 13689 13704
refl 13662
law 13706
subst 13665 10109 13653 13705 13707
* 13659 1
* 5 13699
= 13709 13710
spec 86 1 3396
spec 85 10108 13712
spec 13711 17 13713
subst 13661 13662 13654 13708 13714
= 11865 10130
= 11864 59
spec 13693 112 13694
refl 11862
law 13719
subst 13717 2533 10108 13718 13720
refl 11863
law 13722
subst 13716 11862 13656 13721 13723
subst 11866 13657 13654 13715 13724
subst 13655 11863 13654 13725 13723
* 17 13656
* 112 13659
= 13728 1
* 3342 10108
* 2469 1
* 5 253
= 13731 13732
spec 85 17 13712
spec 13733 10108 13734
* 70 10108
* 148 13658
* 1 13658
= 13737 13738
spec 10131 1 10132
refl 13736
law 13741
subst 13739 70 3342 13740 13742
= 1 13737
spec 10144 1 10145
spec 10121 10108 13745
subst 13744 13736 13727 13746 13742
subst 13729 13736 13730 13743 13747
subst 13729 13730 13654 13735 13748
* 127 10130
* 17 13750
* 379 5887
* 112 13752
= 13753 253
= 13752 1
* 10128 112
* 6115 1
* 5 13692
= 13757 13758
spec 85 127 13712
spec 13759 112 13760
* 9526 112
* 9394 127
= 13763 10128
spec 13693 1 13694
refl 13762
law 13766
subst 13764 9526 10128 13765 13767
= 1 13763
* 10343 1
* 527 59
= 13770 13771
all 13772
spec 86 127 3396
spec 13773 1 13774
spec 13682 112 13775
subst 13769 13762 13750 13776 13767
subst 13755 13762 13756 13768 13777
subst 13755 13756 11862 13761 13778
subst 13755 11862 13656 13721 13779
refl 13751
law 13781
subst 13754 13750 13656 13780 13782
* 5869 1
* 112 13692
= 13784 13785
spec 10144 127 10145
spec 13786 10130 13787
subst 11861 13751 13727 13783 13788
subst 11861 13727 13654 13749 13789
subst 11861 13654 11863 13726 13790
subst 11861 11863 534 13652 13791
* 1 794
= 13793 11860
= 3060 12511
imp 13795 89
all 13796
imp 13797 89
+ 12516 921
= 2946 13799
imp 13800 89
all 13801
imp 13802 89
imp 13803 89
imp 13798 13804
imp 13805 89
= 3044 12689
imp 13807 89
all 13808
imp 13809 89
+ 12694 1062
= 2953 13811
imp 13812 89
all 13813
imp 13814 89
imp 13815 89
imp 13810 13816
imp 13817 89
= 7 12689
imp 13819 89
all 13820
imp 13821 89
+ 12694 5
= 2953 13823
imp 13824 89
all 13825
imp 13826 89
imp 13827 89
imp 13822 13828
imp 13829 89
imp 13830 3534
imp 13818 13831
= 169 12808
imp 13833 89
all 13834
imp 13835 89
+ 12813 17
= 2929 13837
imp 13838 89
all 13839
imp 13840 89
imp 13841 89
imp 13836 13842
imp 13843 89
= 7 12808
imp 13845 89
all 13846
imp 13847 89
+ 12813 5
= 2929 13849
imp 13850 89
all 13851
imp 13852 89
imp 13853 89
imp 13848 13854
imp 13855 89
imp 13856 104
imp 13844 13857
all 13858
* 298 2929
s 13860
= 169 13861
imp 13862 89
all 13863
imp 13864 89
* 1 13861
+ 13866 17
= 2936 13867
imp 13868 89
all 13869
imp 13870 89
imp 13871 89
imp 13865 13872
imp 13873 89
= 7 13861
imp 13875 89
all 13876
imp 13877 89
+ 13866 5
= 2936 13879
imp 13880 89
all 13881
imp 13882 89
imp 13883 89
imp 13878 13884
imp 13885 89
imp 13886 104
imp 13874 13887
all 13888
all 13889
= 2912 477
imp 13891 89
all 13892
imp 13893 89
imp 13894 89
imp 475 13895
imp 13896 89
= 2912 632
imp 13898 89
all 13899
imp 13900 89
imp 13901 89
imp 631 13902
imp 13903 89
imp 13904 104
imp 13897 13905
all 13906
all 13907
all 13908
spec 645 2302 3396
spec 13909 2295 13910
spec 13890 1476 13911
spec 13859 794 13912
spec 13832 2451 13913
mp 13806 13914 3396
mp 12542 3396 3396
intro 13916
intro 13917
mp 12544 13466 13918
intro 13919
dne 13920
mp 12524 3396 3396
intro 13922
intro 13923
mp 12541 13921 13924
intro 13925
dne 13926
mp 12524 13915 13927
subst 3459 794 2451 13928 7115
= 13784 11860
= 1 794
= 3076 12526
imp 13932 89
all 13933
imp 13934 89
+ 12531 794
= 2295 13936
imp 13937 89
all 13938
imp 13939 89
imp 13940 89
imp 13935 13941
imp 13942 89
= 3060 12704
imp 13944 89
all 13945
imp 13946 89
+ 12709 921
= 2302 13948
imp 13949 89
all 13950
imp 13951 89
imp 13952 89
imp 13947 13953
imp 13954 89
= 7 12704
imp 13956 89
all 13957
imp 13958 89
+ 12709 5
= 2302 13960
imp 13961 89
all 13962
imp 13963 89
imp 13964 89
imp 13959 13965
imp 13966 89
= 794 1
imp 13967 13968
imp 13955 13969
= 169 12826
imp 13971 89
all 13972
imp 13973 89
+ 12831 17
= 2946 13975
imp 13976 89
all 13977
imp 13978 89
imp 13979 89
imp 13974 13980
imp 13981 89
= 7 12826
imp 13983 89
all 13984
imp 13985 89
+ 12831 5
= 2946 13987
imp 13988 89
all 13989
imp 13990 89
imp 13991 89
imp 13986 13992
imp 13993 89
imp 13994 104
imp 13982 13995
all 13996
* 298 2946
s 13998
= 169 13999
imp 14000 89
all 14001
imp 14002 89
* 1 13999
+ 14004 17
= 2953 14005
imp 14006 89
all 14007
imp 14008 89
imp 14009 89
imp 14003 14010
imp 14011 89
= 7 13999
imp 14013 89
all 14014
imp 14015 89
+ 14004 5
= 2953 14017
imp 14018 89
all 14019
imp 14020 89
imp 14021 89
imp 14016 14022
imp 14023 89
imp 14024 104
imp 14012 14025
all 14026
all 14027
= 2929 477
imp 14029 89
all 14030
imp 14031 89
imp 14032 89
imp 475 14033
imp 14034 89
= 2929 632
imp 14036 89
all 14037
imp 14038 89
imp 14039 89
imp 631 14040
imp 14041 89
imp 14042 104
imp 14035 14043
all 14044
all 14045
all 14046
spec 645 2319 3396
spec 14047 2312 14048
spec 14028 1476 14049
spec 13997 705 14050
spec 13970 10130 14051
mp 13943 14052 3396
mp 12539 3396 3396
intro 14054
intro 14055
mp 12541 13921 14056
intro 14057
dne 14058
mp 12539 14053 14059
refl 705
law 14061
subst 13931 705 10130 14060 14062
refl 11859
law 14064
subst 13930 10130 705 14063 14065
subst 13794 2451 794 13929 14066
subst 11858 11859 534 13792 14067
mp 11857 3396 14068
intro 14069
gen 14070
mp 11819 11856 14071
intro 14072
dne 14073
mp 11817 3396 14074
intro 14075
gen 14076
mp 11814 11815 14077
intro 14078
dne 14079
mp 11816 3396 14080
intro 14081
gen 14082
mp 11814 11815 14083
intro 14084
dne 14085
mp 11812 3396 14086
intro 14087
gen 14088
mp 11779 11811 14089
intro 14090
dne 14091
mp 11762 3396 14092
intro 14093
gen 14094
mp 11729 11761 14095
intro 14096
dne 14097
mp 11712 3396 14098
intro 14099
gen 14100
mp 11679 11711 14101
intro 14102
dne 14103
mp 11665 3396 14104
intro 14105
gen 14106
mp 11632 11664 14107
intro 14108
dne 14109
intro 14110
intro 14111
intro 14112
intro 14113
gen 14114
gen 14115
gen 14116
gen 14117
intro 14118
intro 14119
gen 14120
mp 11131 11615 14121
mp 10833 11076 14122
intro 14123
intro 14124
intro 14125
intro 14126
intro 14127
intro 14128
intro 14129
intro 14130
gen 14131
gen 14132
gen 14133
gen 14134
gen 14135
gen 14136
gen 14137
gen 14138
gen 14139
gen 14140
gen 14141
gen 14142
gen 14143
mp 2528 10778 14144
intro 14145
= 10127 1
= 11854 1686
+ 534 527
s 14149
+ 14150 1
= 14151 527
imp 14152 89
all 14153
imp 14154 89
imp 14155 1129
= 1131 14149
imp 14157 89
all 14158
imp 14159 89
= 1136 2151
+ 1138 1175
= 169 14162
imp 14163 89
all 14164
imp 14165 89
imp 14166 772
all 14167
all 14168
+ 1146 1183
s 14170
* 14171 5
s 14172
= 929 14173
imp 14174 89
all 14175
imp 14176 89
* 1 14173
+ 14178 379
= 17 14179
imp 14180 89
all 14181
imp 14182 89
imp 14183 89
imp 14177 14184
imp 14185 89
imp 14186 89
imp 14169 14187
imp 14188 89
imp 14189 89
imp 748 14190
imp 14191 89
imp 14192 89
all 14193
imp 14194 89
imp 14195 89
all 14196
imp 14197 89
imp 14198 1220
imp 14199 89
imp 14200 89
imp 14161 14201
imp 14202 89
imp 14203 89
all 14204
imp 14205 89
imp 14206 89
all 14207
imp 14208 89
imp 14209 89
all 14210
imp 14211 89
imp 14212 89
all 14213
imp 14214 89
imp 14160 14215
imp 14216 89
imp 14156 14217
imp 14218 89
= 2360 2043
+ 1062 921
= 169 14221
imp 14222 89
all 14223
imp 14224 89
imp 14225 772
all 14226
all 14227
s 2058
* 14229 5
s 14230
= 577 14231
imp 14232 89
all 14233
imp 14234 89
* 1 14231
+ 14236 127
= 17 14237
imp 14238 89
all 14239
imp 14240 89
imp 14241 89
imp 14235 14242
imp 14243 89
imp 14244 89
imp 14228 14245
imp 14246 89
imp 14247 89
imp 748 14248
imp 14249 89
imp 14250 89
all 14251
imp 14252 89
imp 14253 89
all 14254
imp 14255 89
* 70 127
= 14257 5
imp 11003 14258
imp 957 14259
imp 14256 14260
imp 14220 14261
imp 14219 14262
+ 2160 1
= 14264 534
imp 14265 89
all 14266
imp 14267 89
imp 14268 2647
= 2649 2159
imp 14270 89
all 14271
imp 14272 89
= 2654 14221
+ 2335 1138
= 169 14275
imp 14276 89
all 14277
imp 14278 89
imp 14279 772
all 14280
all 14281
s 2060
* 14283 5
s 14284
= 929 14285
imp 14286 89
all 14287
imp 14288 89
* 1 14285
+ 14290 379
= 17 14291
imp 14292 89
all 14293
imp 14294 89
imp 14295 89
imp 14289 14296
imp 14297 89
imp 14298 89
imp 14282 14299
imp 14300 89
imp 14301 89
imp 748 14302
imp 14303 89
imp 14304 89
all 14305
imp 14306 89
imp 14307 89
all 14308
imp 14309 89
imp 14310 2723
imp 14311 89
imp 14312 89
imp 14274 14313
imp 14314 89
imp 14315 89
all 14316
imp 14317 89
imp 14318 89
all 14319
imp 14320 89
imp 14321 89
all 14322
imp 14323 89
imp 14324 89
all 14325
imp 14326 89
imp 14273 14327
imp 14328 89
imp 14269 14329
imp 14330 89
= 5779 14149
= 169 2068
imp 14333 89
all 14334
imp 14335 89
imp 14336 772
all 14337
all 14338
s 2151
* 14340 5
s 14341
= 929 14342
imp 14343 89
all 14344
imp 14345 89
* 1 14342
+ 14347 379
= 17 14348
imp 14349 89
all 14350
imp 14351 89
imp 14352 89
imp 14346 14353
imp 14354 89
imp 14355 89
imp 14339 14356
imp 14357 89
imp 14358 89
imp 748 14359
imp 14360 89
imp 14361 89
all 14362
imp 14363 89
imp 14364 89
all 14365
imp 14366 89
imp 9426 1540
imp 1820 14368
imp 14367 14369
imp 14332 14370
imp 14331 14371
all 14372
+ 14229 1
= 14374 705
imp 14375 89
all 14376
imp 14377 89
imp 14378 3209
= 2796 2058
imp 14380 89
all 14381
imp 14382 89
= 5995 2068
+ 2312 2335
= 169 14385
imp 14386 89
all 14387
imp 14388 89
imp 14389 772
all 14390
all 14391
s 14162
* 14393 5
s 14394
= 929 14395
imp 14396 89
all 14397
imp 14398 89
* 1 14395
+ 14400 379
= 17 14401
imp 14402 89
all 14403
imp 14404 89
imp 14405 89
imp 14399 14406
imp 14407 89
imp 14408 89
imp 14392 14409
imp 14410 89
imp 14411 89
imp 748 14412
imp 14413 89
imp 14414 89
all 14415
imp 14416 89
imp 14417 89
all 14418
imp 14419 89
imp 14420 9480
imp 14421 89
imp 14422 89
imp 14384 14423
imp 14424 89
imp 14425 89
all 14426
imp 14427 89
imp 14428 89
all 14429
imp 14430 89
imp 14431 89
all 14432
imp 14433 89
imp 14434 89
all 14435
imp 14436 89
imp 14383 14437
imp 14438 89
imp 14379 14439
imp 14440 89
= 5983 2159
= 169 14170
imp 14443 89
all 14444
imp 14445 89
imp 14446 772
all 14447
all 14448
s 14221
* 14450 5
s 14451
= 929 14452
imp 14453 89
all 14454
imp 14455 89
* 1 14452
+ 14457 379
= 17 14458
imp 14459 89
all 14460
imp 14461 89
imp 14462 89
imp 14456 14463
imp 14464 89
imp 14465 89
imp 14449 14466
imp 14467 89
imp 14468 89
imp 748 14469
imp 14470 89
imp 14471 89
all 14472
imp 14473 89
imp 14474 89
all 14475
imp 14476 89
imp 13549 11968
imp 1538 14478
imp 14477 14479
imp 14442 14480
imp 14441 14481
all 14482
all 14483
+ 14340 1
= 14485 794
imp 14486 89
all 14487
imp 14488 89
imp 14489 8665
= 6219 2151
imp 14491 89
all 14492
imp 14493 89
= 6224 14170
+ 2319 2312
= 169 14496
imp 14497 89
all 14498
imp 14499 89
imp 14500 772
all 14501
all 14502
s 14275
* 14504 5
s 14505
= 929 14506
imp 14507 89
all 14508
imp 14509 89
* 1 14506
+ 14511 379
= 17 14512
imp 14513 89
all 14514
imp 14515 89
imp 14516 89
imp 14510 14517
imp 14518 89
imp 14519 89
imp 14503 14520
imp 14521 89
imp 14522 89
imp 748 14523
imp 14524 89
imp 14525 89
all 14526
imp 14527 89
imp 14528 89
all 14529
imp 14530 89
imp 14531 9576
imp 14532 89
imp 14533 89
imp 14495 14534
imp 14535 89
imp 14536 89
all 14537
imp 14538 89
imp 14539 89
all 14540
imp 14541 89
imp 14542 89
all 14543
imp 14544 89
imp 14545 89
all 14546
imp 14547 89
imp 14494 14548
imp 14549 89
imp 14490 14550
imp 14551 89
imp 1026 2122
imp 2120 14553
imp 2096 14554
imp 2059 14555
imp 14552 14556
all 14557
all 14558
all 14559
+ 14450 1
= 14561 921
imp 14562 89
all 14563
imp 14564 89
imp 14565 1129
= 6445 14221
imp 14567 89
all 14568
imp 14569 89
= 6450 2060
+ 2295 2319
= 169 14572
imp 14573 89
all 14574
imp 14575 89
imp 14576 772
all 14577
all 14578
s 14385
* 14580 5
s 14581
= 929 14582
imp 14583 89
all 14584
imp 14585 89
* 1 14582
+ 14587 379
= 17 14588
imp 14589 89
all 14590
imp 14591 89
imp 14592 89
imp 14586 14593
imp 14594 89
imp 14595 89
imp 14579 14596
imp 14597 89
imp 14598 89
imp 748 14599
imp 14600 89
imp 14601 89
all 14602
imp 14603 89
imp 14604 89
all 14605
imp 14606 89
imp 6510 1217
imp 14608 89
imp 14609 89
imp 14607 14610
imp 14611 89
imp 14612 89
imp 14571 14613
imp 14614 89
imp 14615 89
all 14616
imp 14617 89
imp 14618 89
all 14619
imp 14620 89
imp 14621 89
all 14622
imp 14623 89
imp 14624 89
all 14625
imp 14626 89
imp 14570 14627
imp 14628 89
imp 14566 14629
imp 14630 89
imp 1211 1443
imp 14198 14632
imp 14161 14633
imp 14631 14634
all 14635
all 14636
all 14637
all 14638
+ 2069 1
= 14640 527
imp 14641 89
all 14642
imp 14643 89
imp 14644 1129
= 1131 2068
imp 14646 89
all 14647
imp 14648 89
= 1136 14162
+ 2302 2295
= 169 14651
imp 14652 89
all 14653
imp 14654 89
imp 14655 772
all 14656
all 14657
s 14496
* 14659 5
s 14660
= 929 14661
imp 14662 89
all 14663
imp 14664 89
* 1 14661
+ 14666 379
= 17 14667
imp 14668 89
all 14669
imp 14670 89
imp 14671 89
imp 14665 14672
imp 14673 89
imp 14674 89
imp 14658 14675
imp 14676 89
imp 14677 89
imp 748 14678
imp 14679 89
imp 14680 89
all 14681
imp 14682 89
imp 14683 89
all 14684
imp 14685 89
imp 14686 1220
imp 14687 89
imp 14688 89
imp 14650 14689
imp 14690 89
imp 14691 89
all 14692
imp 14693 89
imp 14694 89
all 14695
imp 14696 89
imp 14697 89
all 14698
imp 14699 89
imp 14700 89
all 14701
imp 14702 89
imp 14649 14703
imp 14704 89
imp 14645 14705
imp 14706 89
= 1060 14221
imp 14310 1444
imp 14708 14709
imp 14707 14710
all 14711
all 14712
all 14713
all 14714
all 14715
spec 1453 1686 3396
spec 14716 127 14717
spec 14639 112 14718
spec 14560 379 14719
spec 14484 1 14720
spec 14373 5 14721
spec 14263 17 14722
mp 2150 14723 3396
= 1 2043
+ 1 527
= 1131 14726
spec 15 379 3396
spec 14727 127 14728
refl 1686
law 14730
subst 14725 1686 11854 14729 14731
mp 14148 14724 14732
mp 2187 14733 3396
mp 992 14734 3396
mp 957 14735 3396
= 1 13669
refl 10115
law 14738
subst 14737 10115 10104 10125 14739
subst 14147 10115 10104 10125 10136
subst 14147 10104 10115 14740 14741
subst 14147 10115 1 14736 14742
subst 10137 10126 10104 14741 10135
subst 10106 10104 10126 14744 10172
subst 10106 10126 1 14743 14745
intro 14746
intro 14747
intro 14748
intro 14749
gen 14750
gen 14751
gen 14752
gen 14753
gen 14754
gen 14755
mp 2199 14146 14756
intro 14757
s 298
+ 14759 1
= 14760 17
imp 14761 89
all 14762
imp 14763 89
imp 14764 191
= 25 298
imp 14766 89
all 14767
imp 14768 89
= 1060 844
= 929 1923
imp 14771 89
all 14772
imp 14773 89
+ 1928 379
= 17 14775
imp 14776 89
all 14777
imp 14778 89
imp 14779 89
imp 14774 14780
imp 14781 89
imp 14782 89
imp 1920 14783
imp 14784 89
imp 14785 89
imp 748 14786
imp 14787 89
imp 14788 89
all 14789
imp 14790 89
imp 14791 89
all 14792
imp 14793 89
imp 14794 1735
imp 14795 89
imp 14796 89
imp 14770 14797
imp 14798 89
imp 14799 89
all 14800
imp 14801 89
imp 14802 89
all 14803
imp 14804 89
imp 14805 89
all 14806
imp 14807 89
imp 14808 89
all 14809
imp 14810 89
imp 14769 14811
imp 14812 89
imp 14765 14813
imp 14814 89
imp 14815 89
all 14816
imp 14817 89
all 14818
imp 2041 14819
all 14820
imp 240 191
= 25 0
imp 14823 89
all 14824
imp 14825 89
= 1060 0
= 929 735
imp 14828 89
all 14829
imp 14830 89
+ 740 379
= 17 14832
imp 14833 89
all 14834
imp 14835 89
imp 14836 89
imp 14831 14837
imp 14838 89
imp 14839 89
imp 775 14840
imp 14841 89
imp 14842 89
imp 748 14843
imp 14844 89
imp 14845 89
all 14846
imp 14847 89
imp 14848 89
all 14849
imp 14850 89
imp 14851 1735
imp 14852 89
imp 14853 89
imp 14827 14854
imp 14855 89
imp 14856 89
all 14857
imp 14858 89
imp 14859 89
all 14860
imp 14861 89
imp 14862 89
all 14863
imp 14864 89
imp 14865 89
all 14866
imp 14867 89
imp 14826 14868
imp 14869 89
imp 14822 14870
imp 14871 89
imp 14872 89
all 14873
imp 14874 89
all 14875
ind 2041
imp 244 917
imp 216 89
all 14879
imp 14880 89
= 919 0
imp 14851 1035
imp 14883 89
imp 14884 89
imp 14882 14885
imp 14886 89
imp 14887 89
all 14888
imp 14889 89
imp 14890 89
all 14891
imp 14892 89
imp 14893 89
all 14894
imp 14895 89
imp 14896 89
all 14897
imp 14898 89
imp 14881 14899
imp 14900 89
imp 14878 14901
imp 14902 89
spec 14873 0 3396
imp 244 14903
spec 1058 0 3396
spec 14905 1 14906
spec 3636 1 3637
mp 97 14908 10216
subst 191 0 1 3396 7083
mp 191 3396 14910
intro 14911
mp 3634 14909 14912
mp 244 14907 14913
mp 14903 14904 14914
intro 14915
mp 14875 3396 14916
intro 14917
imp 244 1258
imp 14851 1880
imp 14920 89
imp 14921 89
imp 14882 14922
imp 14923 89
imp 14924 89
all 14925
imp 14926 89
imp 14927 89
all 14928
imp 14929 89
imp 14930 89
all 14931
imp 14932 89
imp 14933 89
all 14934
imp 14935 89
imp 14881 14936
imp 14937 89
imp 14919 14938
imp 14939 89
spec 14873 51 3396
subst 10476 1 0 3396 10485
spec 1339 0 3396
subst 14940 0 1 14942 14943
mp 14940 14941 14944
intro 14945
mp 14875 3396 14946
intro 14947
mp 192 14918 14948
intro 14949
dne 14950
gen 14951
mp 14876 14877 14952
spec 198 1 3396
mp 192 14954 3396
= 1973 112
imp 14956 89
all 14957
imp 14958 89
imp 14959 191
= 113 576
imp 14961 89
all 14962
imp 14963 89
= 1771 965
imp 2007 1848
imp 14966 89
imp 14967 89
imp 14965 14968
imp 14969 89
imp 14970 89
all 14971
imp 14972 89
imp 14973 89
all 14974
imp 14975 89
imp 14976 89
all 14977
imp 14978 89
imp 14979 89
all 14980
imp 14981 89
imp 14964 14982
imp 14983 89
imp 14960 14984
imp 14985 89
imp 14986 89
all 14987
imp 14988 89
= 577 17
imp 14990 89
all 14991
imp 14992 89
imp 14993 191
= 25 127
imp 14995 89
all 14996
imp 14997 89
= 1060 534
imp 1796 1735
imp 15000 89
imp 15001 89
imp 14999 15002
imp 15003 89
imp 15004 89
all 15005
imp 15006 89
imp 15007 89
all 15008
imp 15009 89
imp 15010 89
all 15011
imp 15012 89
imp 15013 89
all 15014
imp 15015 89
imp 14998 15016
imp 15017 89
imp 14994 15018
imp 15019 89
imp 15020 89
all 15021
= 929 17
imp 15023 89
all 15024
imp 15025 89
imp 15026 191
= 25 379
imp 15028 89
all 15029
imp 15030 89
= 1060 705
imp 1503 1735
imp 15033 89
imp 15034 89
imp 15032 15035
imp 15036 89
imp 15037 89
all 15038
imp 15039 89
imp 15040 89
all 15041
imp 15042 89
imp 15043 89
all 15044
imp 15045 89
imp 15046 89
all 15047
imp 15048 89
imp 15031 15049
imp 15050 89
imp 15027 15051
imp 15052 89
imp 15053 89
all 15054
imp 15055 89
spec 15056 1 3396
= 1644 127
imp 15058 89
all 15059
imp 15060 89
imp 15061 191
= 128 578
imp 15063 89
all 15064
imp 15065 89
= 1467 930
imp 1538 1618
imp 15068 89
imp 15069 89
imp 1685 15070
imp 15071 89
imp 15072 89
imp 15067 15073
imp 15074 89
imp 15075 89
all 15076
imp 15077 89
imp 15078 89
all 15079
imp 15080 89
imp 15081 89
all 15082
imp 15083 89
imp 15084 89
all 15085
imp 15086 89
imp 15066 15087
imp 15088 89
imp 15062 15089
imp 15090 89
imp 15091 89
all 15092
imp 15093 89
= 929 298
imp 15095 89
all 15096
imp 15097 89
imp 15098 191
= 1912 705
imp 1503 1951
imp 15101 89
imp 15102 89
imp 15100 15103
imp 15104 89
imp 15105 89
all 15106
imp 15107 89
imp 15108 89
all 15109
imp 15110 89
imp 15111 89
all 15112
imp 15113 89
imp 15114 89
all 15115
imp 15116 89
imp 2532 15117
imp 15118 89
imp 15099 15119
imp 15120 89
imp 15121 89
all 15122
= 2294 17
imp 15124 89
all 15125
imp 15126 89
imp 15127 191
= 25 527
imp 15129 89
all 15130
imp 15131 89
= 1060 794
imp 12185 1735
imp 15134 89
imp 15135 89
imp 15133 15136
imp 15137 89
imp 15138 89
all 15139
imp 15140 89
imp 15141 89
all 15142
imp 15143 89
imp 15144 89
all 15145
imp 15146 89
imp 15147 89
all 15148
imp 15149 89
imp 15132 15150
imp 15151 89
imp 15128 15152
imp 15153 89
imp 15154 89
all 15155
imp 15156 89
spec 15157 6 3396
s 844
+ 15159 1
= 15160 379
imp 15161 89
all 15162
imp 15163 89
imp 15164 191
= 2052 844
imp 15166 89
all 15167
imp 15168 89
= 2057 1070
= 169 2663
imp 15171 89
all 15172
imp 15173 89
imp 15174 772
all 15175
all 15176
* 6762 5
s 15178
= 929 15179
imp 15180 89
all 15181
imp 15182 89
* 1 15179
+ 15184 379
= 17 15185
imp 15186 89
all 15187
imp 15188 89
imp 15189 89
imp 15183 15190
imp 15191 89
imp 15192 89
imp 15177 15193
imp 15194 89
imp 15195 89
imp 748 15196
imp 15197 89
imp 15198 89
all 15199
imp 15200 89
imp 15201 89
all 15202
imp 15203 89
imp 2120 1618
imp 15205 89
imp 15206 89
imp 15204 15207
imp 15208 89
imp 15209 89
imp 15170 15210
imp 15211 89
imp 15212 89
all 15213
imp 15214 89
imp 15215 89
all 15216
imp 15217 89
imp 15218 89
all 15219
imp 15220 89
imp 15221 89
all 15222
imp 15223 89
imp 15169 15224
imp 15225 89
imp 15165 15226
imp 15227 89
imp 15228 89
all 15229
imp 15230 89
imp 15061 216
imp 1538 1692
imp 15233 89
imp 15234 89
imp 1685 15235
imp 15236 89
imp 15237 89
imp 15067 15238
imp 15239 89
imp 15240 89
all 15241
imp 15242 89
imp 15243 89
all 15244
imp 15245 89
imp 15246 89
all 15247
imp 15248 89
imp 15249 89
all 15250
imp 15251 89
imp 15066 15252
imp 15253 89
imp 15232 15254
imp 15255 89
spec 15229 8 3396
= 15160 5
imp 15258 89
all 15259
imp 15260 89
= 18 0
imp 15261 15262
= 8 844
imp 15264 89
all 15265
imp 15266 89
= 919 1070
* 59 2043
= 15269 17
imp 15270 89
imp 1026 15271
imp 15272 89
imp 15273 89
imp 992 15274
imp 15275 89
imp 15276 89
imp 15204 15277
imp 15278 89
imp 15279 89
imp 15268 15280
imp 15281 89
imp 15282 89
all 15283
imp 15284 89
imp 15285 89
all 15286
imp 15287 89
imp 15288 89
all 15289
imp 15290 89
imp 15291 89
all 15292
imp 15293 89
imp 15267 15294
imp 15295 89
imp 15263 15296
imp 15297 89
= 1 127
refl 112
law 15300
subst 15299 112 168 3396 15301
= 929 112
imp 15303 89
all 15304
imp 15305 89
imp 15306 1461
= 1771 705
imp 1503 1823
imp 15309 89
imp 15310 89
imp 15308 15311
imp 15312 89
imp 15313 89
all 15314
imp 15315 89
imp 15316 89
all 15317
imp 15318 89
imp 15319 89
all 15320
imp 15321 89
imp 15322 89
all 15323
imp 15324 89
imp 10562 15325
imp 15326 89
imp 15307 15327
imp 15328 89
= 2294 127
imp 15330 89
all 15331
imp 15332 89
imp 15333 2562
= 128 527
imp 15335 89
all 15336
imp 15337 89
= 1467 794
imp 1538 11972
imp 15340 89
imp 15341 89
imp 12185 15342
imp 15343 89
imp 15344 89
imp 15339 15345
imp 15346 89
imp 15347 89
all 15348
imp 15349 89
imp 15350 89
all 15351
imp 15352 89
imp 15353 89
all 15354
imp 15355 89
imp 15356 89
all 15357
imp 15358 89
imp 15338 15359
imp 15360 89
imp 15334 15361
imp 15362 89
= 2294 576
imp 15364 89
all 15365
imp 15366 89
imp 15367 191
= 577 527
imp 15369 89
all 15370
imp 15371 89
= 1578 794
imp 12185 1621
imp 15374 89
imp 15375 89
imp 15373 15376
imp 15377 89
imp 15378 89
all 15379
imp 15380 89
imp 15381 89
all 15382
imp 15383 89
imp 15384 89
all 15385
imp 15386 89
imp 15387 89
all 15388
imp 15389 89
imp 15372 15390
imp 15391 89
imp 15368 15392
imp 15393 89
= 15160 576
imp 15395 89
all 15396
imp 15397 89
imp 15398 14823
= 577 844
imp 15400 89
all 15401
imp 15402 89
= 1578 1070
+ 527 127
* 59 15405
= 15406 17
imp 15407 89
imp 1026 15408
imp 15409 89
imp 15410 89
imp 1614 15411
imp 15412 89
imp 15413 89
imp 15204 15414
imp 15415 89
imp 15416 89
imp 15404 15417
imp 15418 89
imp 15419 89
all 15420
imp 15421 89
imp 15422 89
all 15423
imp 15424 89
imp 15425 89
all 15426
imp 15427 89
imp 15428 89
all 15429
imp 15430 89
imp 15403 15431
imp 15432 89
imp 15399 15433
imp 15434 89
imp 15394 15435
imp 15363 15436
= 1124 379
imp 15438 89
all 15439
imp 15440 89
imp 15441 1461
= 2052 534
imp 15443 89
all 15444
imp 15445 89
= 2057 921
imp 2120 1544
imp 15448 89
imp 15449 89
imp 1174 15450
imp 15451 89
imp 15452 89
imp 15447 15453
imp 15454 89
imp 15455 89
all 15456
imp 15457 89
imp 15458 89
all 15459
imp 15460 89
imp 15461 89
all 15462
imp 15463 89
imp 15464 89
all 15465
imp 15466 89
imp 15446 15467
imp 15468 89
imp 15442 15469
imp 15470 89
= 1124 578
imp 15472 89
all 15473
imp 15474 89
imp 15475 191
= 929 534
imp 15477 89
all 15478
imp 15479 89
+ 930 112
= 15481 921
= 577 1660
imp 15483 89
all 15484
imp 15485 89
+ 1665 127
= 17 15487
imp 15488 89
all 15489
imp 15490 89
imp 15491 89
imp 15486 15492
imp 15493 89
imp 15494 89
imp 1657 15495
imp 15496 89
imp 15497 89
imp 748 15498
imp 15499 89
imp 15500 89
all 15501
imp 15502 89
imp 15503 89
all 15504
imp 15505 89
imp 15506 1618
imp 15507 89
imp 15508 89
imp 1174 15509
imp 15510 89
imp 15511 89
imp 15482 15512
imp 15513 89
imp 15514 89
all 15515
imp 15516 89
imp 15517 89
all 15518
imp 15519 89
imp 15520 89
all 15521
imp 15522 89
imp 15523 89
all 15524
imp 15525 89
imp 15480 15526
imp 15527 89
imp 15476 15528
imp 15529 89
+ 2435 1
= 15531 578
imp 15532 89
all 15533
imp 15534 89
imp 15535 216
= 929 965
imp 15537 89
all 15538
imp 15539 89
= 15481 1511
= 169 3423
imp 15542 89
all 15543
imp 15544 89
imp 15545 772
all 15546
all 15547
* 3092 5
s 15549
= 929 15550
imp 15551 89
all 15552
imp 15553 89
* 1 15550
+ 15555 379
= 17 15556
imp 15557 89
all 15558
imp 15559 89
imp 15560 89
imp 15554 15561
imp 15562 89
imp 15563 89
imp 15548 15564
imp 15565 89
imp 15566 89
imp 748 15567
imp 15568 89
imp 15569 89
all 15570
imp 15571 89
imp 15572 89
all 15573
imp 15574 89
imp 15506 1692
imp 15576 89
imp 15577 89
imp 15575 15578
imp 15579 89
imp 15580 89
imp 15541 15581
imp 15582 89
imp 15583 89
all 15584
imp 15585 89
imp 15586 89
all 15587
imp 15588 89
imp 15589 89
all 15590
imp 15591 89
imp 15592 89
all 15593
imp 15594 89
imp 15540 15595
imp 15596 89
imp 15536 15597
imp 15598 89
imp 15530 15599
imp 15471 15600
all 15601
= 2642 112
imp 15603 89
all 15604
imp 15605 89
imp 15606 1461
= 113 705
imp 15608 89
all 15609
imp 15610 89
= 1771 1062
imp 2690 1823
imp 15613 89
imp 15614 89
imp 15612 15615
imp 15616 89
imp 15617 89
all 15618
imp 15619 89
imp 15620 89
all 15621
imp 15622 89
imp 15623 89
all 15624
imp 15625 89
imp 15626 89
all 15627
imp 15628 89
imp 15611 15629
imp 15630 89
imp 15607 15631
imp 15632 89
= 2642 298
imp 15634 89
all 15635
imp 15636 89
imp 15637 191
= 1912 1062
imp 2690 1951
imp 15640 89
imp 15641 89
imp 15639 15642
imp 15643 89
imp 15644 89
all 15645
imp 15646 89
imp 15647 89
all 15648
imp 15649 89
imp 15650 89
all 15651
imp 15652 89
imp 15653 89
all 15654
imp 15655 89
imp 10359 15656
imp 15657 89
imp 15638 15658
imp 15659 89
+ 5853 1
= 15661 298
imp 15662 89
all 15663
imp 15664 89
imp 15665 216
= 680 930
imp 15667 89
all 15668
imp 15669 89
= 1912 1476
= 169 4123
imp 15672 89
all 15673
imp 15674 89
imp 15675 772
all 15676
all 15677
* 7123 5
s 15679
= 929 15680
imp 15681 89
all 15682
imp 15683 89
* 1 15680
+ 15685 379
= 17 15686
imp 15687 89
all 15688
imp 15689 89
imp 15690 89
imp 15684 15691
imp 15692 89
imp 15693 89
imp 15678 15694
imp 15695 89
imp 15696 89
imp 748 15697
imp 15698 89
imp 15699 89
all 15700
imp 15701 89
imp 15702 89
all 15703
imp 15704 89
imp 15705 2010
imp 15706 89
imp 15707 89
imp 15671 15708
imp 15709 89
imp 15710 89
all 15711
imp 15712 89
imp 15713 89
all 15714
imp 15715 89
imp 15716 89
all 15717
imp 15718 89
imp 15719 89
all 15720
imp 15721 89
imp 15670 15722
imp 15723 89
imp 15666 15724
imp 15725 89
imp 15660 15726
imp 15633 15727
all 15728
all 15729
spec 2036 127 3396
spec 15730 17 15731
spec 15602 5 15732
spec 15437 1 15733
mp 15329 15734 3396
mp 15121 15735 3396
subst 15298 168 112 15302 15736
mp 15256 15257 15737
intro 15738
mp 15231 3396 15739
intro 15740
gen 15741
mp 15123 15158 15742
intro 15743
dne 15744
mp 15094 3396 15745
intro 15746
gen 15747
mp 15022 15057 15748
intro 15749
dne 15750
mp 14989 3396 15751
intro 15752
gen 15753
mp 196 14955 15754
intro 15755
dne 15756
mp 14818 3396 15757
intro 15758
+ 756 1
= 15760 5
imp 15761 89
all 15762
imp 15763 89
imp 15764 1258
= 8 168
imp 15766 89
all 15767
imp 15768 89
= 919 578
= 169 1511
imp 15771 89
all 15772
imp 15773 89
imp 15774 772
all 15775
all 15776
* 5853 5
s 15778
= 929 15779
imp 15780 89
all 15781
imp 15782 89
* 1 15779
+ 15784 379
= 17 15785
imp 15786 89
all 15787
imp 15788 89
imp 15789 89
imp 15783 15790
imp 15791 89
imp 15792 89
imp 15777 15793
imp 15794 89
imp 15795 89
imp 748 15796
imp 15797 89
imp 15798 89
all 15799
imp 15800 89
imp 15801 89
all 15802
imp 15803 89
imp 15804 1880
imp 15805 89
imp 15806 89
imp 15770 15807
imp 15808 89
imp 15809 89
all 15810
imp 15811 89
imp 15812 89
all 15813
imp 15814 89
imp 15815 89
all 15816
imp 15817 89
imp 15818 89
all 15819
imp 15820 89
imp 15769 15821
imp 15822 89
imp 15765 15823
imp 15824 89
spec 14816 51 3396
= 14760 5
imp 15827 89
all 15828
imp 15829 89
imp 15830 1258
= 8 298
imp 15832 89
all 15833
imp 15834 89
= 919 844
imp 14794 1880
imp 15837 89
imp 15838 89
imp 15836 15839
imp 15840 89
imp 15841 89
all 15842
imp 15843 89
imp 15844 89
all 15845
imp 15846 89
imp 15847 89
all 15848
imp 15849 89
imp 15850 89
all 15851
imp 15852 89
imp 15835 15853
imp 15854 89
imp 15831 15855
imp 15856 89
spec 1339 6 3396
subst 15857 0 1 14942 15858
mp 15825 15826 15859
intro 15860
mp 14818 3396 15861
intro 15862
mp 192 15759 15863
intro 15864
dne 15865
gen 15866
intro 15867
gen 15868
mp 14821 14953 15869
mp 2042 14758 15870
intro 15871
imp 1765 89
imp 10300 89
= 17 112
imp 15875 89
imp 10350 10523
imp 650 15877
spec 210 17 3396
spec 15878 112 15879
imp 10754 89
= 8 379
imp 15882 89
all 15883
imp 15884 89
imp 15881 15885
spec 1343 112 3396
spec 15886 17 15887
mp 15873 15888 3396
mp 1770 15880 15889
subst 10227 17 112 3396 10229
mp 10300 3396 15891
intro 15892
mp 15876 15890 15893
imp 1648 15262
imp 1614 15274
imp 15896 89
imp 15897 89
imp 1685 15898
imp 15899 89
imp 15900 89
imp 1650 15901
imp 15902 89
imp 15903 89
all 15904
imp 15905 89
imp 15906 89
all 15907
imp 15908 89
imp 15909 89
all 15910
imp 15911 89
imp 15912 89
all 15913
imp 15914 89
imp 582 15915
imp 15916 89
imp 15895 15917
imp 15918 89
imp 1572 1461
imp 1614 1544
imp 15921 89
imp 15922 89
imp 1503 15923
imp 15924 89
imp 15925 89
imp 1579 15926
imp 15927 89
imp 15928 89
all 15929
imp 15930 89
imp 15931 89
all 15932
imp 15933 89
imp 15934 89
all 15935
imp 15936 89
imp 15937 89
all 15938
imp 15939 89
imp 1577 15940
imp 15941 89
imp 15920 15942
imp 15943 89
imp 1460 2562
imp 1503 15342
imp 15946 89
imp 15947 89
imp 1468 15948
imp 15949 89
imp 15950 89
all 15951
imp 15952 89
imp 15953 89
all 15954
imp 15955 89
imp 15956 89
all 15957
imp 15958 89
imp 15959 89
all 15960
imp 15961 89
imp 1466 15962
imp 15963 89
imp 15945 15964
imp 15965 89
+ 576 5
= 15967 379
= 2294 379
imp 15969 89
all 15970
imp 15971 89
imp 15972 2050
= 2052 527
imp 15974 89
all 15975
imp 15976 89
= 2057 794
imp 12185 2129
imp 15979 89
imp 15980 89
imp 15978 15981
imp 15982 89
imp 15983 89
all 15984
imp 15985 89
imp 15986 89
all 15987
imp 15988 89
imp 15989 89
all 15990
imp 15991 89
imp 15992 89
all 15993
imp 15994 89
imp 15977 15995
imp 15996 89
imp 15973 15997
imp 15998 89
= 2294 578
imp 16000 89
all 16001
imp 16002 89
imp 16003 191
= 929 527
imp 16005 89
all 16006
imp 16007 89
= 15481 794
imp 12185 15509
imp 16010 89
imp 16011 89
imp 16009 16012
imp 16013 89
imp 16014 89
all 16015
imp 16016 89
imp 16017 89
all 16018
imp 16019 89
imp 16020 89
all 16021
imp 16022 89
imp 16023 89
all 16024
imp 16025 89
imp 16008 16026
imp 16027 89
imp 16004 16028
imp 16029 89
= 15160 578
imp 16031 89
all 16032
imp 16033 89
= 113 0
imp 16034 16035
= 929 844
imp 16037 89
all 16038
imp 16039 89
= 15481 1070
+ 534 127
* 59 16042
= 16043 17
imp 16044 89
imp 1026 16045
imp 16046 89
imp 16047 89
imp 15506 16048
imp 16049 89
imp 16050 89
imp 15204 16051
imp 16052 89
imp 16053 89
imp 16041 16054
imp 16055 89
imp 16056 89
all 16057
imp 16058 89
imp 16059 89
all 16060
imp 16061 89
imp 16062 89
all 16063
imp 16064 89
imp 16065 89
all 16066
imp 16067 89
imp 16040 16068
imp 16069 89
imp 16036 16070
imp 16071 89
imp 16030 16072
imp 15999 16073
imp 15968 16074
+ 578 17
= 16076 527
imp 1128 1461
imp 1211 1544
imp 16079 89
imp 16080 89
imp 1174 16081
imp 16082 89
imp 16083 89
imp 1137 16084
imp 16085 89
imp 16086 89
all 16087
imp 16088 89
imp 16089 89
all 16090
imp 16091 89
imp 16092 89
all 16093
imp 16094 89
imp 16095 89
all 16096
imp 16097 89
imp 1135 16098
imp 16099 89
imp 16078 16100
imp 16101 89
= 1124 844
imp 16103 89
all 16104
imp 16105 89
imp 16106 191
= 2294 534
imp 16108 89
all 16109
imp 16110 89
+ 1070 112
= 16112 921
= 577 15179
imp 16114 89
all 16115
imp 16116 89
+ 15184 127
= 17 16118
imp 16119 89
all 16120
imp 16121 89
imp 16122 89
imp 16117 16123
imp 16124 89
imp 16125 89
imp 15177 16126
imp 16127 89
imp 16128 89
imp 748 16129
imp 16130 89
imp 16131 89
all 16132
imp 16133 89
imp 16134 89
all 16135
imp 16136 89
imp 16137 1618
imp 16138 89
imp 16139 89
imp 1174 16140
imp 16141 89
imp 16142 89
imp 16113 16143
imp 16144 89
imp 16145 89
all 16146
imp 16147 89
imp 16148 89
all 16149
imp 16150 89
imp 16151 89
all 16152
imp 16153 89
imp 16154 89
all 16155
imp 16156 89
imp 16111 16157
imp 16158 89
imp 16107 16159
imp 16160 89
= 15531 844
imp 16162 89
all 16163
imp 16164 89
imp 16165 216
= 2294 965
imp 16167 89
all 16168
imp 16169 89
= 16112 1511
imp 16137 1692
imp 16172 89
imp 16173 89
imp 15575 16174
imp 16175 89
imp 16176 89
imp 16171 16177
imp 16178 89
imp 16179 89
all 16180
imp 16181 89
imp 16182 89
all 16183
imp 16184 89
imp 16185 89
all 16186
imp 16187 89
imp 16188 89
all 16189
imp 16190 89
imp 16170 16191
imp 16192 89
imp 16166 16193
imp 16194 89
imp 16161 16195
imp 16102 16196
imp 16077 16197
all 16198
+ 844 17
= 16200 534
imp 2646 1461
imp 2714 1544
imp 16203 89
imp 16204 89
imp 2690 16205
imp 16206 89
imp 16207 89
imp 2655 16208
imp 16209 89
imp 16210 89
all 16211
imp 16212 89
imp 16213 89
all 16214
imp 16215 89
imp 16216 89
all 16217
imp 16218 89
imp 16219 89
all 16220
imp 16221 89
imp 2653 16222
imp 16223 89
imp 16202 16224
imp 16225 89
= 2642 965
imp 16227 89
all 16228
imp 16229 89
imp 16230 191
= 1124 705
imp 16232 89
all 16233
imp 16234 89
+ 1511 112
= 16236 1062
= 577 15550
imp 16238 89
all 16239
imp 16240 89
+ 15555 127
= 17 16242
imp 16243 89
all 16244
imp 16245 89
imp 16246 89
imp 16241 16247
imp 16248 89
imp 16249 89
imp 15548 16250
imp 16251 89
imp 16252 89
imp 748 16253
imp 16254 89
imp 16255 89
all 16256
imp 16257 89
imp 16258 89
all 16259
imp 16260 89
imp 16261 1618
imp 16262 89
imp 16263 89
imp 2690 16264
imp 16265 89
imp 16266 89
imp 16237 16267
imp 16268 89
imp 16269 89
all 16270
imp 16271 89
imp 16272 89
all 16273
imp 16274 89
imp 16275 89
all 16276
imp 16277 89
imp 16278 89
all 16279
imp 16280 89
imp 16235 16281
imp 16282 89
imp 16231 16283
imp 16284 89
= 15661 965
imp 16286 89
all 16287
imp 16288 89
imp 16289 216
= 1124 930
imp 16291 89
all 16292
imp 16293 89
= 16236 1476
imp 16261 1692
imp 16296 89
imp 16297 89
imp 15705 16298
imp 16299 89
imp 16300 89
imp 16295 16301
imp 16302 89
imp 16303 89
all 16304
imp 16305 89
imp 16306 89
all 16307
imp 16308 89
imp 16309 89
all 16310
imp 16311 89
imp 16312 89
all 16313
imp 16314 89
imp 16294 16315
imp 16316 89
imp 16290 16317
imp 16318 89
imp 16285 16319
imp 16226 16320
imp 16201 16321
all 16322
all 16323
= 1455 705
= 3076 127
imp 16326 89
all 16327
imp 16328 89
imp 16329 1461
= 128 794
imp 16331 89
all 16332
imp 16333 89
= 1467 1183
imp 9471 1547
imp 16336 89
imp 16337 89
imp 16335 16338
imp 16339 89
imp 16340 89
all 16341
imp 16342 89
imp 16343 89
all 16344
imp 16345 89
imp 16346 89
all 16347
imp 16348 89
imp 16349 89
all 16350
imp 16351 89
imp 16334 16352
imp 16353 89
imp 16330 16354
imp 16355 89
= 3076 576
imp 16357 89
all 16358
imp 16359 89
imp 16360 191
= 577 794
imp 16362 89
all 16363
imp 16364 89
= 1578 1183
imp 9471 1621
imp 16367 89
imp 16368 89
imp 16366 16369
imp 16370 89
imp 16371 89
all 16372
imp 16373 89
imp 16374 89
all 16375
imp 16376 89
imp 16377 89
all 16378
imp 16379 89
imp 16380 89
all 16381
imp 16382 89
imp 16365 16383
imp 16384 89
imp 16361 16385
imp 16386 89
+ 1921 1
= 16388 576
imp 16389 89
all 16390
imp 16391 89
imp 16392 216
= 577 1070
imp 16394 89
all 16395
imp 16396 89
= 1578 1184
= 169 4356
imp 16399 89
all 16400
imp 16401 89
imp 16402 772
all 16403
all 16404
* 7151 5
s 16406
= 929 16407
imp 16408 89
all 16409
imp 16410 89
* 1 16407
+ 16412 379
= 17 16413
imp 16414 89
all 16415
imp 16416 89
imp 16417 89
imp 16411 16418
imp 16419 89
imp 16420 89
imp 16405 16421
imp 16422 89
imp 16423 89
imp 748 16424
imp 16425 89
imp 16426 89
all 16427
imp 16428 89
imp 16429 89
all 16430
imp 16431 89
imp 16432 1695
imp 16433 89
imp 16434 89
imp 16398 16435
imp 16436 89
imp 16437 89
all 16438
imp 16439 89
imp 16440 89
all 16441
imp 16442 89
imp 16443 89
all 16444
imp 16445 89
imp 16446 89
all 16447
imp 16448 89
imp 16397 16449
imp 16450 89
imp 16393 16451
imp 16452 89
imp 16387 16453
imp 16356 16454
imp 16325 16455
all 16456
all 16457
all 16458
spec 1723 127 3396
spec 16459 112 16460
spec 16324 1 16461
spec 16199 17 16462
spec 16075 5 16463
mp 1908 16464 3396
mp 15966 16465 3396
mp 15944 16466 3396
mp 15919 3396 16467
intro 16468
gen 16469
mp 1910 15894 16470
intro 16471
dne 16472
mp 2031 3396 16473
intro 16474
imp 1648 191
imp 1685 1621
imp 16477 89
imp 16478 89
imp 1650 16479
imp 16480 89
imp 16481 89
all 16482
imp 16483 89
imp 16484 89
all 16485
imp 16486 89
imp 16487 89
all 16488
imp 16489 89
imp 16490 89
all 16491
imp 16492 89
imp 582 16493
imp 16494 89
imp 16476 16495
imp 16496 89
= 1 18
= 13 51
= 680 112
imp 16500 89
all 16501
imp 16502 89
imp 16503 1258
= 113 112
imp 16505 89
all 16506
imp 16507 89
= 1771 527
imp 1820 1315
imp 16510 89
imp 16511 89
imp 1097 16512
imp 16513 89
imp 16514 89
imp 16509 16515
imp 16516 89
imp 16517 89
all 16518
imp 16519 89
imp 16520 89
all 16521
imp 16522 89
imp 16523 89
all 16524
imp 16525 89
imp 16526 89
all 16527
imp 16528 89
imp 16508 16529
imp 16530 89
imp 16504 16531
imp 16532 89
imp 16503 1461
imp 1097 1823
imp 16535 89
imp 16536 89
imp 16509 16537
imp 16538 89
imp 16539 89
all 16540
imp 16541 89
imp 16542 89
all 16543
imp 16544 89
imp 16545 89
all 16546
imp 16547 89
imp 16548 89
all 16549
imp 16550 89
imp 16508 16551
imp 16552 89
imp 16534 16553
imp 16554 89
= 577 127
imp 16556 89
all 16557
imp 16558 89
imp 16559 2562
= 128 127
imp 16561 89
all 16562
imp 16563 89
= 1467 534
imp 1796 15342
imp 16566 89
imp 16567 89
imp 16565 16568
imp 16569 89
imp 16570 89
all 16571
imp 16572 89
imp 16573 89
all 16574
imp 16575 89
imp 16576 89
all 16577
imp 16578 89
imp 16579 89
all 16580
imp 16581 89
imp 16564 16582
imp 16583 89
imp 16560 16584
imp 16585 89
imp 16559 191
imp 1796 15070
imp 16588 89
imp 16589 89
imp 16565 16590
imp 16591 89
imp 16592 89
all 16593
imp 16594 89
imp 16595 89
all 16596
imp 16597 89
imp 16598 89
all 16599
imp 16600 89
imp 16601 89
all 16602
imp 16603 89
imp 16564 16604
imp 16605 89
imp 16587 16606
imp 16607 89
imp 16608 2550
imp 16586 16609
= 929 379
imp 16611 89
all 16612
imp 16613 89
imp 16614 1461
= 2057 705
imp 1503 15450
imp 16617 89
imp 16618 89
imp 16616 16619
imp 16620 89
imp 16621 89
all 16622
imp 16623 89
imp 16624 89
all 16625
imp 16626 89
imp 16627 89
all 16628
imp 16629 89
imp 16630 89
all 16631
imp 16632 89
imp 11064 16633
imp 16634 89
imp 16615 16635
imp 16636 89
imp 16614 191
imp 1503 15207
imp 16639 89
imp 16640 89
imp 16616 16641
imp 16642 89
imp 16643 89
all 16644
imp 16645 89
imp 16646 89
all 16647
imp 16648 89
imp 16649 89
all 16650
imp 16651 89
imp 16652 89
all 16653
imp 16654 89
imp 11064 16655
imp 16656 89
imp 16638 16657
imp 16658 89
imp 16659 104
imp 16637 16660
all 16661
= 2294 112
imp 16663 89
all 16664
imp 16665 89
imp 16666 1461
= 113 527
imp 16668 89
all 16669
imp 16670 89
= 1771 794
imp 12185 1823
imp 16673 89
imp 16674 89
imp 16672 16675
imp 16676 89
imp 16677 89
all 16678
imp 16679 89
imp 16680 89
all 16681
imp 16682 89
imp 16683 89
all 16684
imp 16685 89
imp 16686 89
all 16687
imp 16688 89
imp 16671 16689
imp 16690 89
imp 16667 16691
imp 16692 89
imp 16666 191
imp 12185 1848
imp 16695 89
imp 16696 89
imp 16672 16697
imp 16698 89
imp 16699 89
all 16700
imp 16701 89
imp 16702 89
all 16703
imp 16704 89
imp 16705 89
all 16706
imp 16707 89
imp 16708 89
all 16709
imp 16710 89
imp 16671 16711
imp 16712 89
imp 16694 16713
imp 16714 89
imp 16715 104
imp 16693 16716
all 16717
all 16718
spec 1874 17 3396
spec 16719 17 16720
spec 16662 5 16721
spec 16610 51 16722
imp 2567 2562
= 1467 127
imp 1285 15342
imp 16726 89
imp 16727 89
imp 16725 16728
imp 16729 89
imp 16730 89
all 16731
imp 16732 89
imp 16733 89
all 16734
imp 16735 89
imp 16736 89
all 16737
imp 16738 89
imp 16739 89
all 16740
imp 16741 89
imp 650 16742
imp 16743 89
imp 16724 16744
imp 16745 89
subst 16746 112 17 3396 3396
mp 16555 16723 16747
spec 1901 17 3396
mp 16533 16748 16749
subst 11472 5 51 16750 11599
= 231 51
imp 1642 191
imp 1572 16753
imp 15154 191
imp 15127 16755
all 16756
spec 1760 112 3396
spec 16757 168 16758
spec 16754 1 16759
= 7 576
imp 16761 89
all 16762
imp 16763 89
subst 15299 112 17 3396 15301
spec 92 168 3396
subst 16764 17 112 16765 16766
mp 1906 16760 16767
mp 1972 16768 3396
subst 10476 1 0 16769 10485
add0 51
law 16771
subst 16752 0 1 16770 16772
subst 16499 51 5 16751 16773
refl 8
law 16775
subst 16498 8 51 16774 16776
imp 16764 1258
= 1578 127
imp 1614 1315
imp 16780 89
imp 16781 89
imp 1285 16782
imp 16783 89
imp 16784 89
imp 16779 16785
imp 16786 89
imp 16787 89
all 16788
imp 16789 89
imp 16790 89
all 16791
imp 16792 89
imp 16793 89
all 16794
imp 16795 89
imp 16796 89
all 16797
imp 16798 89
imp 10523 16799
imp 16800 89
imp 16778 16801
imp 16802 89
= 298 193
refl 168
law 16805
subst 16804 17 112 16765 16806
spec 1901 168 3396
subst 16803 168 298 16807 16808
subst 16497 51 8 16777 16809
mp 2031 3396 16810
intro 16811
mp 15874 16475 16812
intro 16813
dne 16814
mp 2031 3396 16815
intro 16816
= 13 0
imp 1460 191
imp 1503 15070
imp 16820 89
imp 16821 89
imp 1468 16822
imp 16823 89
imp 16824 89
all 16825
imp 16826 89
imp 16827 89
all 16828
imp 16829 89
imp 16830 89
all 16831
imp 16832 89
imp 16833 89
all 16834
imp 16835 89
imp 1466 16836
imp 16837 89
imp 16819 16838
imp 16839 89
imp 16840 191
imp 1460 16841
spec 16757 17 16758
spec 16842 5 16843
mp 1765 16844 3396
mp 1844 16845 3396
subst 11472 5 0 16846 11599
= 2 0
= 113 298
imp 16849 89
all 16850
imp 16851 89
imp 650 10754
imp 1460 16853
= 2294 5
imp 16855 89
all 16856
imp 16857 89
imp 108 16858
imp 15127 16859
all 16860
spec 125 298 3396
spec 16861 17 16862
spec 16854 168 16863
mp 1765 16864 3396
spec 102 17 3396
mp 16852 16865 16866
mp 1906 16760 16867
mp 1972 16868 3396
subst 10476 1 0 16869 10485
add0 0
law 16871
subst 16848 0 1 16870 16872
subst 16818 0 5 16847 16873
subst 16498 8 0 16874 16776
= 1644 5
imp 16876 89
all 16877
imp 16878 89
imp 16879 917
= 8 578
imp 16881 89
all 16882
imp 16883 89
= 919 930
imp 1685 1035
imp 16886 89
imp 16887 89
imp 16885 16888
imp 16889 89
imp 16890 89
all 16891
imp 16892 89
imp 16893 89
all 16894
imp 16895 89
imp 16896 89
all 16897
imp 16898 89
imp 16899 89
all 16900
imp 16901 89
imp 16884 16902
imp 16903 89
imp 16880 16904
imp 16905 89
imp 16879 16906
spec 1058 298 3396
spec 16907 168 16908
= 1644 6
imp 16910 89
all 16911
imp 16912 89
imp 10754 16913
spec 175 298 3396
spec 16914 17 16915
mp 1765 16916 3396
mp 1977 16909 16917
subst 16497 0 8 16875 16918
mp 2031 3396 16919
intro 16920
mp 15873 16817 16921
intro 16922
dne 16923
intro 16924
intro 16925
gen 16926
gen 16927
gen 16928
gen 16929
mp 2037 15872 16930
intro 16931
spec 888 1 3396
= 169 17
imp 16934 89
all 16935
imp 16936 89
imp 16937 1258
= 25 17
imp 16939 89
all 16940
imp 16941 89
= 1060 379
imp 1121 1315
imp 16944 89
imp 16945 89
imp 957 16946
imp 16947 89
imp 16948 89
imp 16943 16949
imp 16950 89
imp 16951 89
all 16952
imp 16953 89
imp 16954 89
all 16955
imp 16956 89
imp 16957 89
all 16958
imp 16959 89
imp 16960 89
all 16961
imp 16962 89
imp 16942 16963
imp 16964 89
imp 16938 16965
imp 16966 89
* 52 51
= 16968 1
+ 5 0
= 16970 5
+ 17 0
= 16972 17
= 1310 5
imp 16974 16533
imp 913 16975
imp 1437 16976
imp 1437 16977
imp 16973 16978
+ 112 0
= 16980 112
= 929 1001
imp 16982 89
all 16983
imp 16984 89
+ 1006 379
= 17 16986
imp 16987 89
all 16988
imp 16989 89
imp 16990 89
imp 16985 16991
imp 16992 89
imp 16993 89
imp 999 16994
imp 16995 89
imp 16996 89
imp 748 16997
imp 16998 89
imp 16999 89
all 17000
imp 17001 89
imp 17002 89
all 17003
imp 17004 89
= 577 1001
imp 17006 89
all 17007
imp 17008 89
+ 1006 127
= 17 17010
imp 17011 89
all 17012
imp 17013 89
imp 17014 89
imp 17009 17015
imp 17016 89
imp 17017 89
imp 999 17018
imp 17019 89
imp 17020 89
imp 748 17021
imp 17022 89
imp 17023 89
all 17024
imp 17025 89
imp 17026 89
all 17027
imp 17028 89
imp 16559 1258
imp 1538 1315
imp 17031 89
imp 17032 89
imp 1796 17033
imp 17034 89
imp 17035 89
imp 16565 17036
imp 17037 89
imp 17038 89
all 17039
imp 17040 89
imp 17041 89
all 17042
imp 17043 89
imp 17044 89
all 17045
imp 17046 89
imp 17047 89
all 17048
imp 17049 89
imp 16564 17050
imp 17051 89
imp 17030 17052
imp 17053 89
imp 1311 17054
imp 913 17055
imp 17029 17056
imp 17005 17057
imp 16981 17058
all 17059
+ 127 0
= 17061 127
imp 16614 1258
imp 2120 1315
imp 17064 89
imp 17065 89
imp 1503 17066
imp 17067 89
imp 17068 89
imp 16616 17069
imp 17070 89
imp 17071 89
all 17072
imp 17073 89
imp 17074 89
all 17075
imp 17076 89
imp 17077 89
all 17078
imp 17079 89
imp 17080 89
all 17081
imp 17082 89
imp 11064 17083
imp 17084 89
imp 17063 17085
imp 17086 89
imp 1311 17087
imp 913 17088
imp 992 17089
imp 1285 17090
imp 17062 17091
all 17092
all 17093
= 2294 527
imp 17095 89
all 17096
imp 17097 89
imp 17098 1258
= 1131 527
imp 17100 89
all 17101
imp 17102 89
= 1136 794
imp 1211 1315
imp 17105 89
imp 17106 89
imp 12185 17107
imp 17108 89
imp 17109 89
imp 17104 17110
imp 17111 89
imp 17112 89
all 17113
imp 17114 89
imp 17115 89
all 17116
imp 17117 89
imp 17118 89
all 17119
imp 17120 89
imp 17121 89
all 17122
imp 17123 89
imp 17103 17124
imp 17125 89
imp 17099 17126
imp 17127 89
imp 1311 17128
imp 1026 17129
imp 1121 17130
imp 957 17131
imp 16943 17132
all 17133
all 17134
all 17135
= 1124 534
imp 17137 89
all 17138
imp 17139 89
imp 17140 1129
= 2649 534
imp 17142 89
all 17143
imp 17144 89
= 2654 921
imp 2714 1217
imp 17147 89
imp 17148 89
imp 1174 17149
imp 17150 89
imp 17151 89
imp 17146 17152
imp 17153 89
imp 17154 89
all 17155
imp 17156 89
imp 17157 89
all 17158
imp 17159 89
imp 17160 89
all 17161
imp 17162 89
imp 17163 89
all 17164
imp 17165 89
imp 17145 17166
imp 17167 89
imp 17141 17168
imp 17169 89
imp 1123 17170
imp 1026 17171
imp 1820 17172
imp 1097 17173
imp 16509 17174
all 17175
all 17176
all 17177
all 17178
= 2642 527
imp 17180 89
all 17181
imp 17182 89
imp 17183 1129
= 1131 705
imp 17185 89
all 17186
imp 17187 89
= 1136 1062
imp 2690 1220
imp 17190 89
imp 17191 89
imp 17189 17192
imp 17193 89
imp 17194 89
all 17195
imp 17196 89
imp 17197 89
all 17198
imp 17199 89
imp 17200 89
all 17201
imp 17202 89
imp 17203 89
all 17204
imp 17205 89
imp 17188 17206
imp 17207 89
imp 17184 17208
imp 17209 89
imp 1123 17210
imp 1026 17211
imp 1121 17212
imp 1796 17213
imp 14999 17214
all 17215
all 17216
all 17217
all 17218
all 17219
spec 1252 5 3396
spec 17220 5 17221
spec 17179 51 17222
spec 17136 0 17223
spec 17094 1 17224
spec 17060 1 17225
spec 16979 51 17226
add0 5
law 17228
mp 16971 17227 17229
mp 843 17230 3396
mp 843 17231 3396
mp 787 17232 3396
* 5 51
* 17234 51
= 17235 1
spec 53 1 3396
= 17235 52
refl 16968
law 17239
subst 17238 52 1 17237 17240
subst 17236 52 1 17237 17241
mp 16969 17233 17242
mp 16967 3396 17243
intro 17244
gen 17245
mp 887 16933 17246
intro 17247
dne 17248
gen 17249
mp 1902 16932 17250
intro 17251
imp 9744 89
all 17253
spec 888 127 3396
imp 1026 89
all 17256
spec 888 17 3396
= 379 127
= 69 193
imp 17260 89
all 17261
= 59 0
imp 17263 89
spec 198 59 3396
= 0 59
spec 3646 59 3647
= 231 148
imp 17268 89
all 17269
imp 17270 89
imp 244 17271
imp 508 17272
spec 251 5 3396
spec 17273 1 17274
spec 9427 5 9428
mp 1820 17276 3396
mp 240 17275 17277
imp 9647 244
spec 1726 112 3396
spec 17279 1 17280
mp 1026 17281 3396
mp 244 17278 17282
mp 248 17267 17283
= 1 69
refl 59
law 17286
subst 17285 59 0 3396 17287
mp 17266 17284 17288
intro 17289
mp 17264 17265 17290
= 527 379
* 527 193
* 379 193
= 17293 17294
* 534 193
= 17296 17293
= 534 527
imp 17297 17298
* 705 193
= 17300 221
= 705 5
imp 17301 17302
all 17303
spec 229 527 3396
spec 17304 379 17305
spec 17299 1 17306
* 534 1
* 527 1
= 17308 17309
* 534 363
= 17311 1
* 69 527
* 379 69
* 363 534
= 17315 1
* 69 379
* 363 527
= 17318 1
* 17 379
* 5 17320
* 527 363
= 1 17322
= 17322 1
* 379 10114
* 527 10103
= 17326 1
* 379 17
* 5 17328
* 527 112
* 17 17330
= 17331 70
* 1 527
= 17309 17333
spec 66 379 3396
spec 17334 17 17335
refl 17329
law 17337
subst 17332 17328 17320 17336 17338
* 6115 17
* 6097 1
* 17 17309
= 17341 17342
spec 10122 379 10123
spec 17343 17 17344
* 9394 17
* 9343 112
= 17347 10130
spec 17334 5 17335
refl 17346
law 17350
subst 17348 9394 6115 17349 17351
= 1 17347
* 9343 1
* 527 70
= 17354 17355
* 10365 1
* 534 59
= 17357 17358
all 17359
spec 86 379 3396
spec 17360 5 17361
spec 17356 17 17362
subst 17353 17346 17325 17363 17351
subst 17327 17346 17340 17352 17364
subst 17327 17340 17329 17345 17365
subst 17327 17329 17321 17339 17366
= 17322 17309
refl 17314
law 17369
subst 17368 69 10114 10133 17370
subst 17324 17325 17321 17367 17371
subst 17323 17314 17321 17372 17370
* 10114 379
spec 10118 379 10124
= 17318 17333
refl 17317
law 17377
subst 17376 69 10114 10133 17378
subst 17319 17374 17321 17375 17379
subst 17319 17321 17314 17373 17380
= 1 17318
= 2294 1478
imp 17383 89
all 17384
imp 17385 89
+ 1483 527
= 17 17387
imp 17388 89
all 17389
imp 17390 89
imp 17391 89
imp 17386 17392
imp 17393 89
imp 17394 89
imp 1475 17395
imp 17396 89
imp 17397 89
imp 748 17398
imp 17399 89
imp 17400 89
all 17401
imp 17402 89
imp 17403 89
all 17404
imp 17405 89
= 16042 705
imp 9441 2647
imp 6057 2720
imp 17409 89
imp 17410 89
imp 9471 17411
imp 17412 89
imp 17413 89
imp 9447 17414
imp 17415 89
imp 17416 89
all 17417
imp 17418 89
imp 17419 89
all 17420
imp 17421 89
imp 17422 89
all 17423
imp 17424 89
imp 17425 89
all 17426
imp 17427 89
imp 9446 17428
imp 17429 89
imp 17408 17430
imp 17431 89
imp 9537 3209
imp 6285 9477
imp 17434 89
imp 17435 89
imp 9567 17436
imp 17437 89
imp 17438 89
imp 9543 17439
imp 17440 89
imp 17441 89
all 17442
imp 17443 89
imp 17444 89
all 17445
imp 17446 89
imp 17447 89
all 17448
imp 17449 89
imp 17450 89
all 17451
imp 17452 89
imp 9542 17453
imp 17454 89
imp 17433 17455
imp 17456 89
+ 705 379
= 17458 794
= 1124 1186
imp 17460 89
all 17461
imp 17462 89
+ 1191 534
= 17 17464
imp 17465 89
all 17466
imp 17467 89
imp 17468 89
imp 17463 17469
imp 17470 89
imp 17471 89
imp 1182 17472
imp 17473 89
imp 17474 89
imp 748 17475
imp 17476 89
imp 17477 89
all 17478
imp 17479 89
imp 17480 89
all 17481
imp 17482 89
* 253 527
= 17484 127
imp 9744 17485
imp 17406 17486
imp 17483 17487
imp 17459 17488
imp 17457 17489
imp 9658 8665
imp 6510 9573
imp 17492 89
imp 17493 89
imp 9688 17494
imp 17495 89
imp 17496 89
imp 9664 17497
imp 17498 89
imp 17499 89
all 17500
imp 17501 89
imp 17502 89
all 17503
imp 17504 89
imp 17505 89
all 17506
imp 17507 89
imp 17508 89
all 17509
imp 17510 89
imp 9663 17511
imp 17512 89
imp 17491 17513
imp 17514 89
+ 794 527
= 17516 921
= 2642 1149
imp 17518 89
all 17519
imp 17520 89
+ 1154 705
= 17 17522
imp 17523 89
all 17524
imp 17525 89
imp 17526 89
imp 17521 17527
imp 17528 89
imp 17529 89
imp 1145 17530
imp 17531 89
imp 17532 89
imp 748 17533
imp 17534 89
imp 17535 89
all 17536
imp 17537 89
imp 17538 89
all 17539
imp 17540 89
= 2121 379
imp 11003 17542
imp 1211 17543
imp 17541 17544
imp 17517 17545
imp 17515 17546
all 17547
imp 9755 8702
imp 6737 9694
imp 17550 89
imp 17551 89
imp 9785 17552
imp 17553 89
imp 17554 89
imp 9761 17555
imp 17556 89
imp 17557 89
all 17558
imp 17559 89
imp 17560 89
all 17561
imp 17562 89
imp 17563 89
all 17564
imp 17565 89
imp 17566 89
all 17567
imp 17568 89
imp 9760 17569
imp 17570 89
imp 17549 17571
imp 17572 89
+ 921 534
= 17574 1062
imp 9426 1213
imp 2714 17576
imp 2690 17577
imp 17575 17578
imp 17573 17579
all 17580
all 17581
imp 9827 3186
imp 3317 9791
imp 17584 89
imp 17585 89
imp 9857 17586
imp 17587 89
imp 17588 89
imp 9833 17589
imp 17590 89
imp 17591 89
all 17592
imp 17593 89
imp 17594 89
all 17595
imp 17596 89
imp 17597 89
all 17598
imp 17599 89
imp 17600 89
all 17601
imp 17602 89
imp 9832 17603
imp 17604 89
imp 17583 17605
imp 17606 89
imp 6057 9816
imp 9471 17608
imp 9447 17609
imp 17607 17610
all 17611
all 17612
all 17613
= 4122 1146
imp 17615 89
all 17616
imp 17617 89
imp 17618 1129
= 7312 1175
imp 17620 89
all 17621
imp 17622 89
= 7317 2312
imp 7390 1217
imp 17625 89
imp 17626 89
imp 9923 17627
imp 17628 89
imp 17629 89
imp 17624 17630
imp 17631 89
imp 17632 89
all 17633
imp 17634 89
imp 17635 89
all 17636
imp 17637 89
imp 17638 89
all 17639
imp 17640 89
imp 17641 89
all 17642
imp 17643 89
imp 17623 17644
imp 17645 89
imp 17619 17646
imp 17647 89
imp 6285 1443
imp 9567 17649
imp 9543 17650
imp 17648 17651
all 17652
all 17653
all 17654
all 17655
= 4355 527
imp 17657 89
all 17658
imp 17659 89
imp 17660 1129
= 1131 1138
imp 17662 89
all 17663
imp 17664 89
= 1136 2319
= 929 7707
imp 17667 89
all 17668
imp 17669 89
+ 7712 379
= 17 17671
imp 17672 89
all 17673
imp 17674 89
imp 17675 89
imp 17670 17676
imp 17677 89
imp 17678 89
imp 7705 17679
imp 17680 89
imp 17681 89
imp 748 17682
imp 17683 89
imp 17684 89
all 17685
imp 17686 89
imp 17687 89
all 17688
imp 17689 89
imp 17690 1220
imp 17691 89
imp 17692 89
imp 17666 17693
imp 17694 89
imp 17695 89
all 17696
imp 17697 89
imp 17698 89
all 17699
imp 17700 89
imp 17701 89
all 17702
imp 17703 89
imp 17704 89
all 17705
imp 17706 89
imp 17665 17707
imp 17708 89
imp 17661 17709
imp 17710 89
= 1060 1175
imp 9688 1444
imp 17712 17713
imp 17711 17714
all 17715
all 17716
all 17717
all 17718
all 17719
spec 1453 705 3396
spec 17720 534 17721
spec 17656 379 17722
spec 17614 127 17723
spec 17582 112 17724
spec 17548 17 17725
spec 17490 5 17726
mp 17432 17727 3396
mp 17407 17728 3396
mp 17406 17729 3396
mp 1796 17730 3396
mp 992 17731 3396
subst 17382 17317 112 17732 17378
subst 11252 17317 17314 17381 17733
* 253 534
= 17735 127
imp 9744 17736
imp 17406 17737
imp 17483 17738
imp 17459 17739
imp 9597 17740
= 1212 379
imp 11003 17742
imp 1211 17743
imp 17541 17744
imp 17517 17745
imp 9718 17746
all 17747
imp 9426 2716
imp 2714 17749
imp 2690 17750
imp 17575 17751
imp 9815 17752
all 17753
all 17754
imp 9827 3460
* 59 1175
= 17757 17
imp 17758 89
imp 1026 17759
imp 17760 89
imp 17761 89
imp 3317 17762
imp 17763 89
imp 17764 89
imp 9857 17765
imp 17766 89
imp 17767 89
imp 9833 17768
imp 17769 89
imp 17770 89
all 17771
imp 17772 89
imp 17773 89
all 17774
imp 17775 89
imp 17776 89
all 17777
imp 17778 89
imp 17779 89
all 17780
imp 17781 89
imp 9832 17782
imp 17783 89
imp 17756 17784
imp 17785 89
imp 1026 9473
imp 6057 17787
imp 9471 17788
imp 9447 17789
imp 17786 17790
all 17791
all 17792
all 17793
spec 17656 527 17722
spec 17794 127 17795
spec 17755 112 17796
spec 17748 17 17797
spec 17741 5 17798
mp 9501 17799 3396
mp 17407 17800 3396
mp 17406 17801 3396
mp 1796 17802 3396
mp 992 17803 3396
subst 17316 112 17314 17734 17804
* 5 6097
= 1 17315
* 10114 527
spec 10118 527 10124
= 17315 9185
refl 17313
law 17811
subst 17810 69 10114 10133 17812
subst 17316 17808 17806 17809 17813
subst 17807 17313 17806 17814 17812
* 527 10114
* 534 10103
= 17817 1
* 5 9343
* 17 9338
= 17820 70
= 17308 9185
spec 66 527 3396
spec 17822 17 17823
refl 17819
law 17825
subst 17821 9343 6097 17824 17826
* 12822 17
* 6325 1
* 17 17308
= 17829 17830
spec 10122 527 10123
spec 17831 17 17832
* 10343 17
* 3219 112
= 17835 10130
spec 17822 5 17823
refl 17834
law 17838
subst 17836 10343 12822 17837 17839
= 1 17835
* 3219 1
* 534 70
= 17842 17843
* 10387 1
* 705 59
= 17845 17846
all 17847
spec 86 527 3396
spec 17848 5 17849
spec 17844 17 17850
subst 17841 17834 17816 17851 17839
subst 17818 17834 17828 17840 17852
subst 17818 17828 17819 17833 17853
subst 17818 17819 17806 17827 17854
= 17311 17308
* 527 69
refl 17857
law 17858
subst 17856 69 10114 10133 17859
subst 17312 17816 17806 17855 17860
subst 17312 17806 17313 17815 17861
subst 17312 17313 17314 17805 17862
subst 17310 69 193 3396 17863
mp 17295 17307 17864
mp 17292 3396 17865
intro 17866
gen 17867
mp 17262 17291 17868
intro 17869
dne 17870
mp 17259 3396 17871
intro 17872
gen 17873
mp 17257 17258 17874
intro 17875
dne 17876
mp 10325 3396 17877
intro 17878
gen 17879
mp 17254 17255 17880
intro 17881
dne 17882
mp 10300 3396 17883
intro 17884
gen 17885
mp 17254 17255 17886
intro 17887
dne 17888
mp 37 3396 17889
intro 17890
gen 17891
mp 1769 15889 17892
intro 17893
dne 17894
mp 104 3396 17895
intro 17896
spec 16842 1 16843
mp 1765 17898 3396
mp 1869 17899 3396
subst 10476 1 0 17900 10485
subst 2550 0 1 17901 16846
mp 104 3396 17902
intro 17903
mp 15873 17897 17904
intro 17905
dne 17906
intro 17907
intro 17908
gen 17909
gen 17910
gen 17911
gen 17912
mp 1875 17252 17913
intro 17914
mp 1732 3396 3396
intro 17916
intro 17917
mp 1755 3396 17918
intro 17919
dne 17920
mp 1731 17921 3396
intro 17922
intro 17923
gen 17924
gen 17925
gen 17926
mp 1761 17915 17927
intro 17928
imp 1368 244
all 17930
imp 1726 17931
all 17932
imp 913 244
all 17934
ind 1726
mp 913 11186 3396
subst 10476 1 51 17937 10485
spec 235 0 3396
subst 244 51 1 17938 17939
intro 17940
gen 17941
mp 17935 17936 17942
= 169 965
imp 17944 89
all 17945
imp 17946 89
imp 17947 772
all 17948
all 17949
* 1643 5
s 17951
= 680 17952
imp 17953 89
all 17954
imp 17955 89
* 1 17952
+ 17957 112
= 17 17958
imp 17959 89
all 17960
imp 17961 89
imp 17962 89
imp 17956 17963
imp 17964 89
imp 17965 89
imp 17950 17966
imp 17967 89
imp 17968 89
imp 748 17969
imp 17970 89
imp 17971 89
all 17972
imp 17973 89
imp 17974 89
all 17975
imp 17976 89
= 5 303
imp 17978 89
imp 1026 17979
imp 17980 89
imp 17981 89
all 17982
imp 17983 89
imp 17977 17984
spec 1412 5 3396
spec 17985 1 17986
mp 1368 17987 3396
subst 11472 5 1403 3396 11599
= 231 583
imp 17990 89
all 17991
imp 17992 89
imp 244 17993
imp 10519 17994
spec 251 168 3396
spec 17995 1 17996
spec 235 17 3396
mp 10515 17997 17998
spec 9432 1 3396
mp 1402 18000 3396
mp 244 17999 18001
subst 244 1403 5 17989 18002
intro 18003
mp 1404 3396 3396
intro 18005
intro 18006
mp 1406 3396 18007
intro 18008
dne 18009
mp 1404 18004 18010
intro 18011
mp 1402 3396 3396
intro 18013
intro 18014
mp 1406 3396 18015
intro 18016
dne 18017
mp 1402 18012 18018
intro 18019
mp 1407 18020 3396
mp 240 3396 18021
intro 18022
gen 18023
mp 1409 17988 18024
intro 18025
dne 18026
intro 18027
gen 18028
intro 18029
gen 18030
mp 17933 17943 18031
mp 1727 17929 18032
intro 18033
imp 16034 15262
imp 15506 15274
imp 18036 89
imp 18037 89
imp 15204 18038
imp 18039 89
imp 18040 89
imp 16041 18041
imp 18042 89
imp 18043 89
all 18044
imp 18045 89
imp 18046 89
all 18047
imp 18048 89
imp 18049 89
all 18050
imp 18051 89
imp 18052 89
all 18053
imp 18054 89
imp 16040 18055
imp 18056 89
imp 18035 18057
imp 18058 89
+ 112 17
= 18060 0
imp 16165 18061
* 59 14149
= 18063 17
imp 18064 89
imp 1026 18065
imp 18066 89
imp 18067 89
imp 16137 18068
imp 18069 89
imp 18070 89
imp 15575 18071
imp 18072 89
imp 18073 89
imp 16171 18074
imp 18075 89
imp 18076 89
all 18077
imp 18078 89
imp 18079 89
all 18080
imp 18081 89
imp 18082 89
all 18083
imp 18084 89
imp 18085 89
all 18086
imp 18087 89
imp 16170 18088
imp 18089 89
imp 18062 18090
imp 18091 89
imp 16289 14882
* 59 2159
= 18094 17
imp 18095 89
imp 1026 18096
imp 18097 89
imp 18098 89
imp 16261 18099
imp 18100 89
imp 18101 89
imp 15705 18102
imp 18103 89
imp 18104 89
imp 16295 18105
imp 18106 89
imp 18107 89
all 18108
imp 18109 89
imp 18110 89
all 18111
imp 18112 89
imp 18113 89
all 18114
imp 18115 89
imp 18116 89
all 18117
imp 18118 89
imp 16294 18119
imp 18120 89
imp 18093 18121
imp 18122 89
* 578 1
* 1000 18124
* 18125 919
* 965 17
= 18126 18127
* 930 112
s 18129
+ 18130 1
= 18131 15779
imp 18132 89
all 18133
imp 18134 89
+ 15784 18129
= 17 18136
imp 18137 89
all 18138
imp 18139 89
imp 18140 89
imp 18135 18141
imp 18142 89
imp 18143 89
imp 15777 18144
imp 18145 89
imp 18146 89
imp 748 18147
imp 18148 89
imp 18149 89
all 18150
imp 18151 89
imp 18152 89
all 18153
imp 18154 89
* 1070 127
s 18156
+ 18157 1
= 18158 1923
imp 18159 89
all 18160
imp 18161 89
+ 1928 18156
= 17 18163
imp 18164 89
all 18165
imp 18166 89
imp 18167 89
imp 18162 18168
imp 18169 89
imp 18170 89
imp 1920 18171
imp 18172 89
imp 18173 89
imp 748 18174
imp 18175 89
imp 18176 89
all 18177
imp 18178 89
imp 18179 89
all 18180
imp 18181 89
* 1511 379
s 18183
+ 18184 1
= 18185 1589
imp 18186 89
all 18187
imp 18188 89
+ 1594 18183
= 17 18190
imp 18191 89
all 18192
imp 18193 89
imp 18194 89
imp 18189 18195
imp 18196 89
imp 18197 89
imp 1586 18198
imp 18199 89
imp 18200 89
imp 748 18201
imp 18202 89
imp 18203 89
all 18204
imp 18205 89
imp 18206 89
all 18207
imp 18208 89
+ 844 578
= 18210 965
+ 965 844
= 18212 930
* 1476 527
s 18214
+ 18215 1
= 18216 1660
imp 18217 89
all 18218
imp 18219 89
+ 1665 18214
= 17 18221
imp 18222 89
all 18223
imp 18224 89
imp 18225 89
imp 18220 18226
imp 18227 89
imp 18228 89
imp 1657 18229
imp 18230 89
imp 18231 89
imp 748 18232
imp 18233 89
imp 18234 89
all 18235
imp 18236 89
imp 18237 89
all 18238
imp 18239 89
= 680 1923
imp 18241 89
all 18242
imp 18243 89
+ 1928 112
= 17 18245
imp 18246 89
all 18247
imp 18248 89
imp 18249 89
imp 18244 18250
imp 18251 89
imp 18252 89
imp 1920 18253
imp 18254 89
imp 18255 89
imp 748 18256
imp 18257 89
imp 18258 89
all 18259
imp 18260 89
imp 18261 89
all 18262
imp 18263 89
* 18127 1
* 18265 1686
= 18266 18129
= 16388 930
imp 18268 89
all 18269
imp 18270 89
= 1686 0
imp 18271 18272
= 2642 1070
imp 18274 89
all 18275
imp 18276 89
+ 1476 112
= 18278 1184
= 577 15680
imp 18280 89
all 18281
imp 18282 89
+ 15685 127
= 17 18284
imp 18285 89
all 18286
imp 18287 89
imp 18288 89
imp 18283 18289
imp 18290 89
imp 18291 89
imp 15678 18292
imp 18293 89
imp 18294 89
imp 748 18295
imp 18296 89
imp 18297 89
all 18298
imp 18299 89
imp 18300 89
all 18301
imp 18302 89
* 59 2058
= 18304 17
imp 18305 89
imp 1026 18306
imp 18307 89
imp 18308 89
imp 18303 18309
imp 18310 89
imp 18311 89
imp 16432 18312
imp 18313 89
imp 18314 89
imp 18279 18315
imp 18316 89
imp 18317 89
all 18318
imp 18319 89
imp 18320 89
all 18321
imp 18322 89
imp 18323 89
all 18324
imp 18325 89
imp 18326 89
all 18327
imp 18328 89
imp 18277 18329
imp 18330 89
imp 18273 18331
imp 18332 89
imp 18267 18333
imp 18264 18334
imp 18209 18335
imp 18240 18336
imp 18213 18337
+ 930 965
= 18339 1070
* 1184 534
s 18341
+ 18342 1
= 18343 15179
imp 18344 89
all 18345
imp 18346 89
+ 15184 18341
= 17 18348
imp 18349 89
all 18350
imp 18351 89
imp 18352 89
imp 18347 18353
imp 18354 89
imp 18355 89
imp 15177 18356
imp 18357 89
imp 18358 89
imp 748 18359
imp 18360 89
imp 18361 89
all 18362
imp 18363 89
imp 18364 89
all 18365
imp 18366 89
= 680 1589
imp 18368 89
all 18369
imp 18370 89
+ 1594 112
= 17 18372
imp 18373 89
all 18374
imp 18375 89
imp 18376 89
imp 18371 18377
imp 18378 89
imp 18379 89
imp 1586 18380
imp 18381 89
imp 18382 89
imp 748 18383
imp 18384 89
imp 18385 89
all 18386
imp 18387 89
imp 18388 89
all 18389
imp 18390 89
= 15269 18156
+ 1587 1
= 18393 1070
imp 18394 89
all 18395
imp 18396 89
= 2043 0
imp 18397 18398
= 3076 1511
imp 18400 89
all 18401
imp 18402 89
+ 1184 112
= 18404 1147
= 169 3290
imp 18406 89
all 18407
imp 18408 89
imp 18409 772
all 18410
all 18411
* 7181 5
s 18413
= 929 18414
imp 18415 89
all 18416
imp 18417 89
* 1 18414
+ 18419 379
= 17 18420
imp 18421 89
all 18422
imp 18423 89
imp 18424 89
imp 18418 18425
imp 18426 89
imp 18427 89
imp 18412 18428
imp 18429 89
imp 18430 89
imp 748 18431
imp 18432 89
imp 18433 89
all 18434
imp 18435 89
imp 18436 89
all 18437
imp 18438 89
= 577 16407
imp 18440 89
all 18441
imp 18442 89
+ 16412 127
= 17 18444
imp 18445 89
all 18446
imp 18447 89
imp 18448 89
imp 18443 18449
imp 18450 89
imp 18451 89
imp 16405 18452
imp 18453 89
imp 18454 89
imp 748 18455
imp 18456 89
imp 18457 89
all 18458
imp 18459 89
imp 18460 89
all 18461
imp 18462 89
* 59 2151
= 18464 17
imp 18465 89
imp 1026 18466
imp 18467 89
imp 18468 89
imp 18463 18469
imp 18470 89
imp 18471 89
imp 18439 18472
imp 18473 89
imp 18474 89
imp 18405 18475
imp 18476 89
imp 18477 89
all 18478
imp 18479 89
imp 18480 89
all 18481
imp 18482 89
imp 18483 89
all 18484
imp 18485 89
imp 18486 89
all 18487
imp 18488 89
imp 18403 18489
imp 18490 89
imp 18399 18491
imp 18492 89
imp 18392 18493
imp 18391 18494
imp 15506 18495
imp 18367 18496
imp 18340 18497
all 18498
+ 1070 930
= 18500 1511
= 680 1660
imp 18502 89
all 18503
imp 18504 89
+ 1665 112
= 17 18506
imp 18507 89
all 18508
imp 18509 89
imp 18510 89
imp 18505 18511
imp 18512 89
imp 18513 89
imp 1657 18514
imp 18515 89
imp 18516 89
imp 748 18517
imp 18518 89
imp 18519 89
all 18520
imp 18521 89
imp 18522 89
all 18523
imp 18524 89
+ 1658 1
= 18526 1511
imp 18527 89
all 18528
imp 18529 89
= 14149 0
imp 18530 18531
= 3060 1476
imp 18533 89
all 18534
imp 18535 89
+ 1147 112
= 18537 2663
= 169 7363
imp 18539 89
all 18540
imp 18541 89
imp 18542 772
all 18543
all 18544
* 7970 5
s 18546
= 929 18547
imp 18548 89
all 18549
imp 18550 89
* 1 18547
+ 18552 379
= 17 18553
imp 18554 89
all 18555
imp 18556 89
imp 18557 89
imp 18551 18558
imp 18559 89
imp 18560 89
imp 18545 18561
imp 18562 89
imp 18563 89
imp 748 18564
imp 18565 89
imp 18566 89
all 18567
imp 18568 89
imp 18569 89
all 18570
imp 18571 89
= 577 18414
imp 18573 89
all 18574
imp 18575 89
+ 18419 127
= 17 18577
imp 18578 89
all 18579
imp 18580 89
imp 18581 89
imp 18576 18582
imp 18583 89
imp 18584 89
imp 18412 18585
imp 18586 89
imp 18587 89
imp 748 18588
imp 18589 89
imp 18590 89
all 18591
imp 18592 89
imp 18593 89
all 18594
imp 18595 89
* 59 14221
= 18597 17
imp 18598 89
imp 1026 18599
imp 18600 89
imp 18601 89
imp 18596 18602
imp 18603 89
imp 18604 89
imp 18572 18605
imp 18606 89
imp 18607 89
imp 18538 18608
imp 18609 89
imp 18610 89
all 18611
imp 18612 89
imp 18613 89
all 18614
imp 18615 89
imp 18616 89
all 18617
imp 18618 89
imp 18619 89
all 18620
imp 18621 89
imp 18536 18622
imp 18623 89
imp 18532 18624
imp 18625 89
imp 18064 18626
imp 18525 18627
imp 16137 18628
imp 15575 18629
imp 18501 18630
all 18631
all 18632
+ 6762 1
= 18634 1476
imp 18635 89
all 18636
imp 18637 89
= 2159 0
imp 18638 18639
= 3044 1184
imp 18641 89
all 18642
imp 18643 89
+ 2663 112
= 18645 3423
= 169 2890
imp 18647 89
all 18648
imp 18649 89
imp 18650 772
all 18651
all 18652
* 8198 5
s 18654
= 929 18655
imp 18656 89
all 18657
imp 18658 89
* 1 18655
+ 18660 379
= 17 18661
imp 18662 89
all 18663
imp 18664 89
imp 18665 89
imp 18659 18666
imp 18667 89
imp 18668 89
imp 18653 18669
imp 18670 89
imp 18671 89
imp 748 18672
imp 18673 89
imp 18674 89
all 18675
imp 18676 89
imp 18677 89
all 18678
imp 18679 89
= 577 18547
imp 18681 89
all 18682
imp 18683 89
+ 18552 127
= 17 18685
imp 18686 89
all 18687
imp 18688 89
imp 18689 89
imp 18684 18690
imp 18691 89
imp 18692 89
imp 18545 18693
imp 18694 89
imp 18695 89
imp 748 18696
imp 18697 89
imp 18698 89
all 18699
imp 18700 89
imp 18701 89
all 18702
imp 18703 89
* 59 2068
= 18705 17
imp 18706 89
imp 1026 18707
imp 18708 89
imp 18709 89
imp 18704 18710
imp 18711 89
imp 18712 89
imp 18680 18713
imp 18714 89
imp 18715 89
imp 18646 18716
imp 18717 89
imp 18718 89
all 18719
imp 18720 89
imp 18721 89
all 18722
imp 18723 89
imp 18724 89
all 18725
imp 18726 89
imp 18727 89
all 18728
imp 18729 89
imp 18644 18730
imp 18731 89
imp 18640 18732
imp 18733 89
imp 18095 18734
imp 1026 18735
imp 16261 18736
imp 15705 18737
imp 16295 18738
all 18739
all 18740
all 18741
+ 3092 1
= 18743 1184
imp 18744 89
all 18745
imp 18746 89
imp 18747 1129
= 3028 1147
imp 18749 89
all 18750
imp 18751 89
+ 3423 112
= 18753 4123
= 169 5709
imp 18755 89
all 18756
imp 18757 89
imp 18758 772
all 18759
all 18760
* 8436 5
s 18762
= 929 18763
imp 18764 89
all 18765
imp 18766 89
* 1 18763
+ 18768 379
= 17 18769
imp 18770 89
all 18771
imp 18772 89
imp 18773 89
imp 18767 18774
imp 18775 89
imp 18776 89
imp 18761 18777
imp 18778 89
imp 18779 89
imp 748 18780
imp 18781 89
imp 18782 89
all 18783
imp 18784 89
imp 18785 89
all 18786
imp 18787 89
= 577 18655
imp 18789 89
all 18790
imp 18791 89
+ 18660 127
= 17 18793
imp 18794 89
all 18795
imp 18796 89
imp 18797 89
imp 18792 18798
imp 18799 89
imp 18800 89
imp 18653 18801
imp 18802 89
imp 18803 89
imp 748 18804
imp 18805 89
imp 18806 89
all 18807
imp 18808 89
imp 18809 89
all 18810
imp 18811 89
imp 18812 1217
imp 18813 89
imp 18814 89
imp 18788 18815
imp 18816 89
imp 18817 89
imp 18754 18818
imp 18819 89
imp 18820 89
all 18821
imp 18822 89
imp 18823 89
all 18824
imp 18825 89
imp 18826 89
all 18827
imp 18828 89
imp 18829 89
all 18830
imp 18831 89
imp 18752 18832
imp 18833 89
imp 18748 18834
imp 18835 89
imp 1123 18836
imp 1026 18837
imp 18303 18838
imp 16432 18839
imp 18279 18840
all 18841
all 18842
all 18843
all 18844
= 1060 1147
+ 7123 1
= 18847 527
imp 18848 89
all 18849
imp 18850 89
imp 18851 1129
= 1131 2663
imp 18853 89
all 18854
imp 18855 89
= 1136 4356
= 169 5714
imp 18858 89
all 18859
imp 18860 89
imp 18861 772
all 18862
all 18863
* 8564 5
s 18865
= 929 18866
imp 18867 89
all 18868
imp 18869 89
* 1 18866
+ 18871 379
= 17 18872
imp 18873 89
all 18874
imp 18875 89
imp 18876 89
imp 18870 18877
imp 18878 89
imp 18879 89
imp 18864 18880
imp 18881 89
imp 18882 89
imp 748 18883
imp 18884 89
imp 18885 89
all 18886
imp 18887 89
imp 18888 89
all 18889
imp 18890 89
imp 18891 1220
imp 18892 89
imp 18893 89
imp 18857 18894
imp 18895 89
imp 18896 89
all 18897
imp 18898 89
imp 18899 89
all 18900
imp 18901 89
imp 18902 89
all 18903
imp 18904 89
imp 18905 89
all 18906
imp 18907 89
imp 18856 18908
imp 18909 89
imp 18852 18910
imp 18911 89
imp 1123 18912
imp 1026 18913
imp 1121 18914
imp 18439 18915
imp 18846 18916
all 18917
all 18918
all 18919
all 18920
all 18921
spec 1252 965 3396
spec 18922 844 18923
spec 18845 919 18924
spec 18742 578 18925
spec 18633 18127 18926
spec 18499 1000 18927
spec 18338 18124 18928
= 18212 1
+ 844 379
s 18931
+ 965 527
s 18933
= 18934 193
refl 18932
law 18936
subst 18935 18931 534 3396 18937
+ 51 2360
+ 51 18939
= 1 18934
= 18934 1
+ 18939 51
+ 51 5779
+ 18944 51
= 18945 1
+ 2360 51
+ 51 18947
+ 5779 51
+ 51 18949
= 18950 231
= 18949 1
+ 51 527
+ 379 18953
+ 527 231
+ 51 1131
= 18955 18956
+ 534 8
+ 5 2649
= 18958 18959
all 18960
spec 34 379 3396
spec 18961 51 18962
spec 18957 527 18963
+ 527 51
+ 379 18965
+ 534 51
+ 527 18967
= 18968 1131
+ 1 534
= 2649 18970
spec 15 527 3396
spec 18971 51 18972
refl 18966
law 18974
subst 18969 18965 18953 18973 18975
+ 5779 1
+ 527 2649
= 18977 18978
+ 534 5
+ 18980 1
= 18981 18958
all 18982
spec 23 379 3396
spec 18983 527 18984
spec 18979 51 18985
subst 18952 18966 18954 18976 18986
subst 18952 18954 18939 18964 18987
refl 18948
law 18989
subst 18951 18947 18939 18988 18990
+ 18944 1
+ 51 18977
= 18992 18993
+ 51 5
+ 18995 1
+ 51 8
= 18996 18997
all 18998
spec 23 51 3396
spec 18999 2360 19000
spec 18994 51 19001
subst 18946 18948 18940 18991 19002
s 18939
= 1 18945
+ 18939 0
s 19006
+ 18944 0
s 19008
= 19009 193
add0 18939
law 19011
refl 19007
law 19013
subst 19010 19006 18939 19012 19014
addS 18939 0
law 19016
subst 18946 19007 19004 19015 19017
refl 18943
law 19019
subst 19005 18943 19004 19018 19020
= 18933 1
+ 18953 379
+ 51 534
+ 19024 527
= 19025 1
+ 51 2043
+ 51 14149
= 19028 231
spec 18971 379 18972
refl 19027
law 19031
subst 19029 2043 2360 19030 19032
+ 19024 1
+ 51 2649
= 19034 19035
spec 18999 527 19000
spec 19036 379 19037
subst 19026 19027 18939 19033 19038
= 18933 14726
= 965 1
= 1 18967
= 18967 1
+ 527 0
s 19044
+ 534 0
s 19046
= 19047 193
add0 527
law 19049
refl 19045
law 19051
subst 19048 19044 527 19050 19052
addS 527 0
law 19054
subst 19043 19045 844 19053 19055
refl 18965
law 19057
subst 19042 18965 844 19056 19058
subst 19041 18965 18953 18973 19059
refl 18931
law 19061
subst 19040 844 18953 19060 19062
subst 19022 19023 18939 19039 19063
subst 18935 18931 18939 19064 18937
subst 18942 19004 18943 19021 19065
subst 18942 18943 18940 19003 19066
subst 18941 18932 18940 19067 18937
+ 51 379
+ 18953 19069
+ 19024 18953
= 19071 1
+ 527 19069
+ 51 19073
+ 534 18953
+ 51 19075
= 19076 231
= 19075 1
+ 534 231
= 19079 19035
+ 705 8
+ 5 2796
= 19081 19082
all 19083
spec 34 527 3396
spec 19084 51 19085
spec 19080 379 19086
subst 19078 19027 18939 19033 19087
refl 19074
law 19089
subst 19077 19073 18939 19088 19090
spec 19036 19069 19037
subst 19072 19074 18940 19091 19092
+ 18953 578
+ 19024 844
= 19095 19034
= 844 1
+ 379 51
spec 14727 51 14728
= 1 18965
= 18965 1
+ 379 0
s 19102
= 19045 193
add0 379
law 19105
refl 19103
law 19107
subst 19104 19102 379 19106 19108
addS 379 0
law 19110
subst 19101 19103 578 19109 19111
refl 19098
law 19113
subst 19100 19098 578 19112 19114
subst 19097 19098 19069 19099 19115
refl 19094
law 19117
subst 19096 578 19069 19116 19118
+ 1 844
= 18212 19120
refl 18210
law 19122
subst 19121 844 18953 19060 19123
subst 18930 19094 19070 19119 19124
subst 18930 19070 18940 19093 19125
subst 18930 18940 18932 19068 19126
subst 18930 18932 965 18938 19127
mp 18211 18929 19128
* 1476 112
s 19130
+ 19131 1
= 19132 1660
imp 19133 89
all 19134
imp 19135 89
+ 1665 19130
= 17 19137
imp 19138 89
all 19139
imp 19140 89
imp 19141 89
imp 19136 19142
imp 19143 89
imp 19144 89
imp 1657 19145
imp 19146 89
imp 19147 89
imp 748 19148
imp 19149 89
imp 19150 89
all 19151
imp 19152 89
imp 19153 89
all 19154
imp 19155 89
imp 13549 19156
spec 884 534 3396
spec 19157 17 19158
mp 1796 19159 3396
mp 18209 19129 19160
* 1511 112
s 19162
+ 19163 1
= 19164 1589
imp 19165 89
all 19166
imp 19167 89
+ 1594 19162
= 17 19169
imp 19170 89
all 19171
imp 19172 89
imp 19173 89
imp 19168 19174
imp 19175 89
imp 19176 89
imp 1586 19177
imp 19178 89
imp 19179 89
imp 748 19180
imp 19181 89
imp 19182 89
all 19183
imp 19184 89
imp 19185 89
all 19186
imp 19187 89
imp 9426 19188
spec 884 527 3396
spec 19189 5 19190
mp 1820 19191 3396
mp 18182 19161 19192
* 1070 112
s 19194
+ 19195 1
= 19196 1923
imp 19197 89
all 19198
imp 19199 89
+ 1928 19194
= 17 19201
imp 19202 89
all 19203
imp 19204 89
imp 19205 89
imp 19200 19206
imp 19207 89
imp 19208 89
imp 1920 19209
imp 19210 89
imp 19211 89
imp 748 19212
imp 19213 89
imp 19214 89
all 19215
imp 19216 89
imp 19217 89
all 19218
imp 19219 89
imp 11003 19220
spec 884 379 3396
spec 19221 1 19222
mp 9744 19223 3396
mp 18155 19193 19224
* 18127 1000
* 19226 1686
= 19227 1
* 5 18124
* 19229 127
* 844 19230
* 1000 1
* 19232 112
* 578 19233
+ 19231 19234
* 17 1000
* 19236 379
* 965 19237
* 18127 5
* 19239 127
* 844 19240
+ 19238 19241
= 19242 1
* 844 17
* 578 17
+ 19244 19245
* 965 112
* 844 112
+ 19247 19248
* 193 112
= 19249 19250
= 1 18933
subst 19252 18931 534 3396 19062
subst 9187 534 18931 19253 9189
= 19249 1
+ 17320 6097
+ 17 19256
+ 17 19257
* 18932 17
* 18934 112
= 1 19260
= 19260 1
* 18940 17
+ 51 18944
* 19264 112
= 19265 1
* 51 17
* 18939 17
+ 19267 19268
* 51 112
* 18944 112
+ 19270 19271
= 19272 1
+ 17 19268
+ 112 19271
= 19275 113
= 19271 1
* 2360 17
+ 19267 19278
* 5779 112
+ 19270 19280
= 19281 1
+ 17 19278
+ 112 19280
= 19284 113
= 19280 1
+ 17328 9343
+ 17330 9338
= 19288 1
+ 17320 9343
* 112 527
+ 19291 9338
+ 19291 1
= 19292 19293
refl 19290
law 19295
subst 19294 9343 6097 17824 19296
+ 1 9338
= 19288 19298
refl 19287
law 19300
subst 19299 17328 17320 17336 19301
subst 19289 19290 19256 19297 19302
* 5779 1
+ 17309 17308
= 19304 19305
* 18980 1
+ 17308 59
= 19307 19308
all 19309
spec 80 379 3396
spec 19310 527 19311
spec 19306 17 19312
subst 19286 19287 19256 19303 19313
refl 19283
law 19315
subst 19285 19278 19256 19314 19316
+ 1 19280
= 19281 19318
spec 56 17 3396
refl 19279
law 19321
subst 19319 19267 17 19320 19322
subst 19282 19283 19257 19317 19323
* 18944 1
+ 55 19304
= 19325 19326
* 18995 1
+ 55 59
= 19328 19329
all 19330
spec 80 51 3396
spec 19331 2360 19332
spec 19327 17 19333
subst 19277 19279 19257 19324 19334
refl 19274
law 19336
subst 19276 19268 19257 19335 19337
+ 1 19271
= 19272 19339
refl 19269
law 19341
subst 19340 19267 17 19320 19342
subst 19273 19274 19258 19338 19343
* 19264 1
+ 55 19325
= 19345 19346
spec 19331 18939 19332
spec 19347 17 19348
subst 19266 19269 19258 19344 19349
= 19260 10130
refl 19259
law 19352
subst 19351 18932 18940 19067 19353
subst 19262 19263 19258 19350 19354
subst 19261 19259 19258 19355 19353
+ 17 6097
+ 17 17320
+ 19357 19358
* 112 534
+ 112 19360
+ 112 19291
+ 19361 19362
= 19363 1
+ 6097 19358
+ 17 19365
+ 19360 19362
+ 112 19367
= 19368 113
= 19367 1
+ 6097 17320
+ 17 19371
+ 19360 19291
+ 112 19373
= 19374 113
+ 19360 1
+ 1 19360
= 19376 19377
spec 15 6097 3396
spec 19378 17320 19379
refl 19372
law 19381
subst 19375 19371 19256 19380 19382
+ 19360 113
+ 112 19376
= 19384 19385
* 127 705
+ 19387 8
+ 19387 1
+ 5 19389
= 19388 19390
all 19391
spec 34 6097 3396
spec 19392 17 19393
spec 19386 17320 19394
subst 19370 19372 19257 19383 19395
refl 19366
law 19397
subst 19369 19365 19257 19396 19398
+ 19361 1
= 19400 19385
+ 127 5
+ 19402 1
+ 127 8
= 19403 19404
all 19405
spec 23 17 3396
spec 19406 6097 19407
spec 19401 19358 19408
subst 19364 19366 19258 19399 19409
+ 19357 19245
+ 19361 19248
= 19412 19400
= 19248 1
* 19069 17
* 18953 112
= 19416 1
+ 19267 17328
+ 19270 17330
= 19419 1
+ 17 17328
+ 112 17330
= 19422 113
refl 19421
law 19424
subst 19423 17328 17320 17336 19425
+ 1 17330
= 19419 19427
refl 19418
law 19429
subst 19428 19267 17 19320 19430
subst 19420 19421 19358 19426 19431
* 18953 1
+ 55 17309
= 19433 19434
spec 19331 379 19332
spec 19435 17 19436
subst 19417 19418 19358 19432 19437
= 19248 10130
refl 19245
law 19440
subst 19439 578 19069 19116 19441
subst 19414 19415 19358 19438 19442
refl 19411
law 19444
subst 19413 19245 19358 19443 19445
+ 1 19248
= 19249 19447
= 19247 1
* 18953 17
* 19024 112
= 19451 1
+ 19267 9343
+ 19270 9338
= 19454 1
+ 17 9343
+ 112 9338
= 19457 113
refl 19456
law 19459
subst 19458 9343 6097 17824 19460
= 19454 19298
refl 19453
law 19463
subst 19462 19267 17 19320 19464
subst 19455 19456 19357 19461 19465
* 19024 1
+ 55 17308
= 19467 19468
spec 19331 527 19332
spec 19469 17 19470
subst 19452 19453 19357 19466 19471
= 19247 10130
refl 19244
law 19474
subst 19473 844 18953 19060 19475
subst 19449 19450 19357 19472 19476
refl 19246
law 19478
subst 19448 19244 19357 19477 19479
subst 19255 19411 19359 19446 19480
subst 19255 19359 19258 19410 19481
subst 19255 19258 19259 19356 19482
subst 19251 18931 534 19254 19483
* 965 1
+ 19485 19241
= 19486 19249
= 1 19237
+ 527 578
= 19489 534
imp 2646 1129
imp 2690 17149
imp 19492 89
imp 19493 89
imp 2655 19494
imp 19495 89
imp 19496 89
all 19497
imp 19498 89
imp 19499 89
all 19500
imp 19501 89
imp 19502 89
all 19503
imp 19504 89
imp 19505 89
all 19506
imp 19507 89
imp 2653 19508
imp 19509 89
imp 19491 19510
imp 19511 89
+ 534 844
= 19513 705
* 70 379
= 19515 112
imp 18264 19516
imp 1796 19517
imp 17406 19518
imp 19514 19519
imp 17432 19520
+ 705 965
= 19522 794
= 11967 127
imp 18391 19524
imp 2120 19525
imp 17483 19526
imp 19523 19527
imp 17457 19528
all 19529
+ 794 930
= 19531 921
imp 18525 2122
imp 1211 19533
imp 1174 19534
imp 19532 19535
imp 17515 19536
all 19537
all 19538
imp 1026 1213
imp 2714 19540
imp 2690 19541
imp 2655 19542
imp 17573 19543
all 19544
all 19545
all 19546
spec 9889 127 9955
spec 19547 578 19548
spec 19539 17 19549
spec 19530 5 19550
spec 19521 18124 19551
mp 19512 19552 3396
= 19513 1
subst 19252 18931 18939 19064 19062
= 19513 2649
refl 19489
law 19557
subst 19556 578 19069 19116 19558
subst 19554 19073 18939 19088 19559
subst 19554 18939 18931 19555 19560
subst 19554 18931 534 3396 19561
mp 19490 19553 19562
mp 1796 19563 3396
mp 1820 19564 3396
mp 18155 19565 19224
refl 19230
law 19567
subst 19488 19230 17 19566 19568
* 844 1
+ 19247 19570
= 19571 19249
= 1 19240
= 18931 534
imp 16230 2050
imp 16261 2126
imp 19576 89
imp 19577 89
imp 2690 19578
imp 19579 89
imp 19580 89
imp 16237 19581
imp 19582 89
imp 19583 89
all 19584
imp 19585 89
imp 19586 89
all 19587
imp 19588 89
imp 19589 89
all 19590
imp 19591 89
imp 19592 89
all 19593
imp 19594 89
imp 16235 19595
imp 19596 89
imp 19575 19597
imp 19598 89
= 3076 930
imp 19600 89
all 19601
imp 19602 89
imp 19603 1129
= 2642 794
imp 19605 89
all 19606
imp 19607 89
= 18278 1183
imp 18303 1217
imp 19610 89
imp 19611 89
imp 9471 19612
imp 19613 89
imp 19614 89
imp 19609 19615
imp 19616 89
imp 19617 89
all 19618
imp 19619 89
imp 19620 89
all 19621
imp 19622 89
imp 19623 89
all 19624
imp 19625 89
imp 19626 89
all 19627
imp 19628 89
imp 19608 19629
imp 19630 89
imp 19604 19631
imp 19632 89
= 18933 705
* 18265 127
= 19635 112
imp 11003 19636
imp 18209 19637
imp 17406 19638
imp 19634 19639
imp 19633 19640
= 3060 1070
imp 19642 89
all 19643
imp 19644 89
imp 19645 2647
= 3076 921
imp 19647 89
all 19648
imp 19649 89
= 18404 1146
imp 18463 2720
imp 19652 89
imp 19653 89
imp 9567 19654
imp 19655 89
imp 19656 89
imp 19651 19657
imp 19658 89
imp 19659 89
all 19660
imp 19661 89
imp 19662 89
all 19663
imp 19664 89
imp 19665 89
all 19666
imp 19667 89
imp 19668 89
all 19669
imp 19670 89
imp 19650 19671
imp 19672 89
imp 19646 19673
imp 19674 89
+ 930 534
= 19676 794
= 1539 127
imp 9426 19678
imp 15506 19679
imp 17483 19680
imp 19677 19681
imp 19675 19682
all 19683
= 3044 1511
imp 19685 89
all 19686
imp 19687 89
imp 19688 3209
= 3060 1062
imp 19690 89
all 19691
imp 19692 89
= 18537 1175
imp 18596 9477
imp 19695 89
imp 19696 89
imp 9688 19697
imp 19698 89
imp 19699 89
imp 19694 19700
imp 19701 89
imp 19702 89
all 19703
imp 19704 89
imp 19705 89
all 19706
imp 19707 89
imp 19708 89
all 19709
imp 19710 89
imp 19711 89
all 19712
imp 19713 89
imp 19693 19714
imp 19715 89
imp 19689 19716
imp 19717 89
+ 1070 705
= 19719 921
imp 16137 14478
imp 1174 19721
imp 19720 19722
imp 19718 19723
all 19724
all 19725
= 3028 1476
imp 19727 89
all 19728
imp 19729 89
imp 19730 8665
= 3044 1183
imp 19732 89
all 19733
imp 19734 89
= 18645 1138
imp 18704 9573
imp 19737 89
imp 19738 89
imp 9785 19739
imp 19740 89
imp 19741 89
imp 19736 19742
imp 19743 89
imp 19744 89
all 19745
imp 19746 89
imp 19747 89
all 19748
imp 19749 89
imp 19750 89
all 19751
imp 19752 89
imp 19753 89
all 19754
imp 19755 89
imp 19735 19756
imp 19757 89
imp 19731 19758
imp 19759 89
imp 16261 14553
imp 2690 19761
imp 16237 19762
imp 19760 19763
all 19764
all 19765
all 19766
= 3925 1184
imp 19768 89
all 19769
imp 19770 89
imp 19771 1129
= 3028 1146
imp 19773 89
all 19774
imp 19775 89
= 18753 2335
imp 9857 18815
imp 19778 89
imp 19779 89
imp 19777 19780
imp 19781 89
imp 19782 89
all 19783
imp 19784 89
imp 19785 89
all 19786
imp 19787 89
imp 19788 89
all 19789
imp 19790 89
imp 19791 89
all 19792
imp 19793 89
imp 19776 19794
imp 19795 89
imp 19772 19796
imp 19797 89
imp 18303 1443
imp 9471 19799
imp 19609 19800
imp 19798 19801
all 19802
all 19803
all 19804
all 19805
spec 9953 844 9954
spec 19806 112 19807
spec 19767 379 19808
spec 19726 17 19809
spec 19684 1000 19810
spec 19641 1 19811
mp 19599 19812 3396
mp 19574 19813 3396
mp 1796 19814 3396
mp 18182 19815 19192
mp 9744 19816 3396
refl 19233
law 19818
subst 19573 19233 17 19817 19819
subst 19572 17 19233 19820 19479
subst 19487 17 19230 19569 19821
subst 19243 19246 18127 19484 19822
* 1 2469
* 5 5869
* 1 19825
* 379 527
* 112 19827
* 5 19828
* 1 19829
* 5 19291
* 1 19831
* 1 5887
* 1 13659
* 127 19827
* 5 19835
* 1 19836
* 5 12685
* 1 19838
+ 19837 19839
+ 19834 19840
+ 19833 19841
+ 19832 19842
+ 19830 19843
+ 19826 19844
+ 19824 19845
= 1 19242
+ 19830 19832
+ 19826 19848
+ 19824 19849
+ 19842 19850
* 17 19827
* 5 19852
* 379 9206
* 17 19854
* 5 19855
* 379 534
* 17 19857
* 5 19858
+ 19856 19859
+ 19853 19860
+ 17321 19861
* 5 2451
* 17 12685
* 5 19864
* 127 9206
* 17 19866
* 5 19867
* 127 534
* 17 19869
* 5 19870
+ 19868 19871
+ 19865 19872
+ 19863 19873
+ 19862 19874
= 19875 1
+ 19832 19841
+ 19830 19877
+ 19826 19878
+ 19824 19879
+ 19833 19880
+ 19871 19861
+ 19868 19882
+ 19865 19883
+ 19863 19884
+ 17321 19885
= 19886 1
+ 19833 19879
+ 19824 19888
+ 17321 19884
+ 19863 19890
+ 19863 1
= 19891 19892
= 19890 1
+ 19833 19878
+ 19826 19895
+ 17321 19883
+ 19865 19897
+ 19865 1
= 19898 19899
= 19897 1
+ 19833 19877
+ 19830 19902
+ 17321 19882
+ 19868 19904
+ 19868 1
= 19905 19906
+ 19871 1
+ 17321 19908
+ 17321 1
+ 19871 19910
= 19909 19911
* 17 19291
+ 19913 8
+ 19913 1
+ 5 19915
= 19914 19916
all 19917
spec 34 19833 3396
spec 19918 19832 19919
spec 19912 19841 19920
refl 19903
law 19922
subst 19907 19902 19843 19921 19923
+ 17321 19906
+ 19868 19910
= 19925 19926
spec 19918 19830 19919
spec 19927 19877 19928
subst 19901 19903 19844 19924 19929
refl 19896
law 19931
subst 19900 19895 19844 19930 19932
+ 17321 19899
+ 19865 19910
= 19934 19935
spec 19918 19826 19919
spec 19936 19878 19937
subst 19894 19896 19845 19933 19938
refl 19889
law 19940
subst 19893 19888 19845 19939 19941
+ 17321 19892
+ 19863 19910
= 19943 19944
spec 19918 19824 19919
spec 19945 19879 19946
subst 19887 19889 19846 19942 19947
+ 19841 19850
+ 19833 19949
+ 19861 19874
+ 17321 19951
= 19952 19910
= 19951 1
+ 19832 19840
+ 19830 19955
+ 19826 19956
+ 19824 19957
+ 19834 19958
+ 19871 19860
+ 19868 19960
+ 19865 19961
+ 19863 19962
+ 19853 19963
= 19964 1
+ 19834 19957
+ 19824 19966
+ 19853 19962
+ 19863 19968
= 19969 19892
= 19968 1
+ 19834 19956
+ 19826 19972
+ 19853 19961
+ 19865 19974
= 19975 19899
= 19974 1
+ 19834 19955
+ 19830 19978
+ 19853 19960
+ 19868 19980
= 19981 19906
+ 19853 19908
+ 19853 1
+ 19871 19984
= 19983 19985
* 112 9206
* 17 19987
+ 19988 8
+ 19988 1
+ 5 19990
= 19989 19991
all 19992
spec 34 19834 3396
spec 19993 19832 19994
spec 19986 19840 19995
refl 19979
law 19997
subst 19982 19978 19877 19996 19998
+ 19853 19906
+ 19868 19984
= 20000 20001
spec 19993 19830 19994
spec 20002 19955 20003
subst 19977 19979 19878 19999 20004
refl 19973
law 20006
subst 19976 19972 19878 20005 20007
+ 19853 19899
+ 19865 19984
= 20009 20010
spec 19993 19826 19994
spec 20011 19956 20012
subst 19971 19973 19879 20008 20013
refl 19967
law 20015
subst 19970 19966 19879 20014 20016
+ 19853 19892
+ 19863 19984
= 20018 20019
spec 19993 19824 19994
spec 20020 19957 20021
subst 19965 19967 19880 20017 20022
+ 19840 19850
+ 19834 20024
+ 19860 19874
+ 19853 20026
= 20027 19984
= 20026 1
+ 19832 19839
+ 19830 20030
+ 19826 20031
+ 19824 20032
+ 19837 20033
+ 19871 19859
+ 19868 20035
+ 19865 20036
+ 19863 20037
+ 19856 20038
= 20039 1
+ 19837 20032
+ 19824 20041
+ 19856 20037
+ 19863 20043
= 20044 19892
= 20043 1
+ 19837 20031
+ 19826 20047
+ 19856 20036
+ 19865 20049
= 20050 19899
= 20049 1
+ 19837 20030
+ 19830 20053
+ 19856 20035
+ 19868 20055
= 20056 19906
+ 19856 19908
+ 19856 1
+ 19871 20059
= 20058 20060
* 534 705
* 527 20062
* 112 20063
* 17 20064
+ 20065 8
+ 20065 1
+ 5 20067
= 20066 20068
all 20069
spec 34 19837 3396
spec 20070 19832 20071
spec 20061 19839 20072
refl 20054
law 20074
subst 20057 20053 19955 20073 20075
+ 19856 19906
+ 19868 20059
= 20077 20078
spec 20070 19830 20071
spec 20079 20030 20080
subst 20052 20054 19956 20076 20081
refl 20048
law 20083
subst 20051 20047 19956 20082 20084
+ 19856 19899
+ 19865 20059
= 20086 20087
spec 20070 19826 20071
spec 20088 20031 20089
subst 20046 20048 19957 20085 20090
refl 20042
law 20092
subst 20045 20041 19957 20091 20093
+ 19856 19892
+ 19863 20059
= 20095 20096
spec 20070 19824 20071
spec 20097 20032 20098
subst 20040 20042 19958 20094 20099
+ 19839 19850
+ 19837 20101
+ 19859 19874
+ 19856 20103
= 20104 20059
= 20103 1
+ 19839 19849
+ 19824 20107
+ 19859 19873
+ 19863 20109
= 20110 19892
= 20109 1
+ 19839 19848
+ 19826 20113
+ 19859 19872
+ 19865 20115
= 20116 19899
= 20115 1
+ 19839 19832
+ 19830 20119
+ 19859 19871
+ 19868 20121
= 20122 19906
+ 19859 1
+ 1 19859
= 20124 20125
spec 15 19839 3396
spec 20126 19832 20127
refl 20120
law 20129
subst 20123 20119 20030 20128 20130
+ 19859 19906
+ 19868 20124
= 20132 20133
* 527 705
* 112 20135
* 17 20136
+ 20137 8
+ 20137 1
+ 5 20139
= 20138 20140
all 20141
spec 34 19839 3396
spec 20142 19830 20143
spec 20134 19832 20144
subst 20118 20120 20031 20131 20145
refl 20114
law 20147
subst 20117 20113 20031 20146 20148
+ 19859 19899
+ 19865 20124
= 20150 20151
spec 20142 19826 20143
spec 20152 19848 20153
subst 20112 20114 20032 20149 20154
refl 20108
law 20156
subst 20111 20107 20032 20155 20157
+ 19859 19892
+ 19863 20124
= 20159 20160
spec 20142 19824 20143
spec 20161 19849 20162
subst 20106 20108 20033 20158 20163
refl 20102
law 20165
subst 20105 20101 20033 20164 20166
+ 19860 1
+ 19856 20124
= 20168 20169
+ 20065 5
+ 20171 1
= 20172 20066
all 20173
spec 23 19837 3396
spec 20174 19839 20175
spec 20170 19850 20176
subst 20029 20102 20034 20167 20177
subst 20029 20034 19958 20100 20178
refl 20025
law 20180
subst 20028 20024 19958 20179 20181
+ 19861 1
+ 19853 20168
= 20183 20184
+ 19988 5
+ 20186 1
= 20187 19989
all 20188
spec 23 19834 3396
spec 20189 19840 20190
spec 20185 19850 20191
subst 19954 20025 19959 20182 20192
subst 19954 19959 19880 20023 20193
refl 19950
law 20195
subst 19953 19949 19880 20194 20196
+ 19862 1
+ 17321 20183
= 20198 20199
+ 19913 5
+ 20201 1
= 20202 19914
all 20203
spec 23 19833 3396
spec 20204 19841 20205
spec 20200 19850 20206
subst 19876 19950 19881 20197 20207
subst 19876 19881 19846 19948 20208
+ 19842 19234
+ 19862 19241
= 20211 20198
= 19241 1
+ 19824 19832
* 19069 20214
+ 19863 19871
* 18953 20216
= 20217 1
+ 19826 19830
+ 20214 20219
+ 19865 19868
+ 20216 20221
= 20222 1
+ 19832 20219
+ 19824 20224
+ 19871 20221
+ 19863 20226
= 20227 19892
= 20226 1
+ 19832 19830
+ 19826 20230
+ 19871 19868
+ 19865 20232
= 20233 19899
+ 1 19871
= 19908 20235
spec 15 19832 3396
spec 20236 19830 20237
refl 20231
law 20239
subst 20234 20230 19848 20238 20240
+ 19871 19899
+ 19865 19908
= 20242 20243
* 379 705
* 112 20245
* 17 20246
+ 20247 8
+ 20247 1
+ 5 20249
= 20248 20250
all 20251
spec 34 19832 3396
spec 20252 19826 20253
spec 20244 19830 20254
subst 20229 20231 19849 20241 20255
refl 20225
law 20257
subst 20228 20224 19849 20256 20258
+ 20216 1
+ 19863 19908
= 20260 20261
* 17 5869
+ 20263 5
+ 20264 1
+ 20263 8
= 20265 20266
all 20267
spec 23 19824 3396
spec 20268 19832 20269
spec 20262 20219 20270
subst 20223 20225 19850 20259 20271
* 51 20214
* 379 20214
+ 20273 20274
* 51 20216
* 527 20216
+ 20276 20277
= 20278 1
+ 20214 20274
+ 20216 20277
= 20281 20260
= 20277 1
* 379 19824
* 379 19832
+ 20284 20285
* 527 19863
* 527 19871
+ 20287 20288
= 20289 1
+ 19826 20285
+ 19865 20288
= 20292 19899
= 20288 1
* 379 19831
* 1 20295
* 527 19870
* 5 20297
= 20298 59
= 20297 1
* 379 19291
* 5 20301
* 527 19869
* 17 20303
= 20304 70
= 20303 1
* 5869 527
* 12685 1
* 127 17309
= 20308 20309
spec 13683 379 13684
spec 20310 527 20311
* 2811 527
* 9287 534
= 20314 9185
spec 17334 112 17335
refl 20313
law 20317
subst 20315 2811 5869 20316 20318
= 1 20314
* 9287 1
* 527 9526
= 20321 20322
spec 17360 112 17361
spec 20323 527 20324
subst 20320 20313 20301 20325 20318
subst 20306 20313 20307 20319 20326
subst 20306 20307 19828 20312 20327
refl 20302
law 20329
subst 20305 20301 19828 20328 20330
* 6115 19291
spec 17343 19291 17344
* 9394 19291
* 9343 19869
* 1 19869
= 20335 20336
refl 20334
law 20338
subst 20337 9394 6115 17349 20339
= 1 20335
spec 17356 19291 17362
subst 20341 20334 20295 20342 20339
subst 20300 20334 20332 20340 20343
subst 20300 20332 20302 20333 20344
subst 20300 20302 19829 20331 20345
refl 20296
law 20347
subst 20299 20295 19829 20346 20348
* 10755 19831
* 12822 1
* 5 17309
= 20351 20352
spec 85 379 13712
spec 20353 19831 20354
* 13692 19831
* 10343 19870
* 1 19870
= 20357 20358
spec 17334 1 17335
refl 20356
law 20361
subst 20359 13692 10755 20360 20362
= 1 20357
spec 17360 1 17361
spec 13772 19831 20365
subst 20364 20356 20285 20366 20362
subst 20294 20356 20350 20363 20367
subst 20294 20350 20296 20355 20368
subst 20294 20296 19830 20349 20369
refl 20291
law 20371
subst 20293 20285 19830 20370 20372
+ 1 20288
= 20289 20374
= 20287 1
* 379 2469
* 1 20377
* 527 2451
* 5 20379
= 20380 59
= 20379 1
* 5 2811
* 17 9287
= 20384 70
refl 20383
law 20386
subst 20385 2811 5869 20316 20387
* 6115 112
spec 17343 112 17344
* 9394 112
* 9343 127
= 20392 10128
refl 20391
law 20394
subst 20393 9394 6115 17349 20395
= 1 20392
spec 17356 112 17362
subst 20397 20391 20377 20398 20395
subst 20382 20391 20389 20396 20399
subst 20382 20389 20383 20390 20400
subst 20382 20383 19825 20388 20401
refl 20378
law 20403
subst 20381 20377 19825 20402 20404
* 10755 2469
spec 20353 2469 20354
* 13692 2469
* 10343 2451
* 1 2451
= 20409 20410
refl 20408
law 20412
subst 20411 13692 10755 20360 20413
= 1 20409
spec 13772 2469 20365
subst 20415 20408 20284 20416 20413
subst 20376 20408 20406 20414 20417
subst 20376 20406 20378 20407 20418
subst 20376 20378 19826 20405 20419
refl 20286
law 20421
subst 20375 20284 19826 20420 20422
subst 20290 20291 20219 20373 20423
* 527 19892
+ 20287 17309
= 20425 20426
* 534 8
+ 10365 17308
= 20428 20429
all 20430
spec 74 379 3396
spec 20431 19824 20432
spec 20427 19832 20433
subst 20283 20286 20219 20424 20434
refl 20280
law 20436
subst 20282 20274 20219 20435 20437
+ 1 20277
= 20278 20439
= 20276 1
* 51 19824
* 51 19832
+ 20442 20443
* 51 19863
* 51 19871
+ 20445 20446
= 20447 1
+ 19824 20443
+ 19863 20446
= 20450 19892
spec 56 19832 3396
refl 20449
law 20453
subst 20451 20443 19832 20452 20454
+ 1 20446
= 20447 20456
spec 56 19824 3396
refl 20444
law 20459
subst 20457 20442 19824 20458 20460
subst 20448 20449 20214 20455 20461
* 51 19892
+ 20445 55
= 20463 20464
* 51 8
+ 734 55
= 20466 20467
all 20468
spec 74 51 3396
spec 20469 19824 20470
spec 20465 19832 20471
subst 20441 20444 20214 20462 20472
refl 20275
law 20474
subst 20440 20273 20214 20473 20475
subst 20279 20280 20220 20438 20476
spec 19435 20214 19436
subst 20218 20275 20220 20477 20478
subst 20218 20220 19850 20272 20479
* 19069 19233
* 18953 19240
= 20482 19433
= 19240 1
* 1 12822
+ 64 20485
* 20486 112
* 5 6325
+ 10114 20488
* 20489 127
= 20490 1
* 64 112
* 20485 112
+ 20492 20493
* 10114 127
* 20488 127
+ 20495 20496
= 20497 1
+ 19824 20493
+ 19863 20496
= 20500 19892
= 20496 1
* 12822 112
* 1 20503
* 6325 127
* 5 20505
= 20506 59
= 20505 1
* 5 17330
* 534 127
* 17 20510
= 20511 70
spec 17822 112 17823
refl 20509
law 20514
subst 20512 17330 19291 20513 20515
spec 17831 112 17832
subst 20508 20509 19831 20516 20517
refl 20504
law 20519
subst 20507 20503 19831 20518 20520
* 20488 1
* 5 17829
= 20522 20523
spec 85 12822 13712
spec 20524 112 20525
subst 20502 20504 19832 20521 20526
refl 20499
law 20528
subst 20501 20493 19832 20527 20529
+ 1 20496
= 20497 20531
* 10114 1
* 5 70
= 20533 20534
spec 85 5 13712
spec 20535 112 20536
refl 20494
law 20538
subst 20532 20492 19824 20537 20539
subst 20498 20499 20214 20530 20540
* 20489 1
+ 20533 20522
= 20542 20543
+ 10103 5
* 20545 1
+ 10116 59
= 20546 20547
all 20548
spec 80 64 3396
spec 20549 20485 20550
spec 20544 112 20551
subst 20491 20494 20214 20541 20552
= 19240 10128
= 19239 1
+ 5 12822
* 20556 1
+ 17 6325
* 20558 5
= 20559 1
+ 59 20351
* 6325 5
+ 69 20562
= 20563 1
+ 64 20351
+ 10114 20562
+ 10114 1
= 20566 20567
= 20562 1
* 5 17333
* 5 534
* 17 20571
= 20572 1
* 64 527
spec 20535 527 20536
* 69 534
= 20576 9185
= 70 3342
spec 66 5 3396
spec 20578 1 20579
refl 11967
law 20581
subst 20577 59 64 20580 20582
= 1 20576
spec 10122 1 10123
spec 84 527 20585
subst 20584 11967 20570 20586 20582
subst 20573 11967 20574 20583 20587
subst 20573 20574 20485 20575 20588
* 17 10365
= 20590 70
spec 17822 1 17823
refl 20352
law 20593
subst 20591 17309 17333 20592 20594
spec 17831 1 17832
subst 20569 20352 20570 20595 20596
subst 20569 20570 20485 20589 20597
refl 20565
law 20599
subst 20568 20351 20485 20598 20600
+ 1 20562
= 20563 20602
refl 20561
law 20604
subst 20603 59 64 20580 20605
subst 20564 20565 20486 20601 20606
* 20558 1
+ 70 17829
= 20608 20609
* 135 1
+ 253 59
= 20611 20612
all 20613
spec 80 5 3396
spec 20614 12822 20615
spec 20610 1 20616
subst 20560 20561 20486 20607 20617
= 19239 64
= 18127 1
* 18953 5
* 19024 17
= 20622 1
+ 734 10343
+ 19267 3219
= 20625 1
+ 5 10343
+ 17 3219
= 20628 25
refl 20627
law 20630
subst 20629 10343 12822 17837 20631
+ 1 3219
= 20625 20633
spec 56 5 3396
refl 20624
law 20636
subst 20634 734 5 20635 20637
subst 20626 20627 20556 20632 20638
spec 19469 5 19470
subst 20623 20624 20556 20639 20640
= 18127 3342
refl 1000
law 20643
subst 20642 844 18953 19060 20644
subst 20620 20621 20556 20641 20645
refl 19232
law 20647
subst 20619 1000 20556 20646 20648
subst 20555 20557 20486 20618 20649
subst 20554 19232 20486 20650 19819
subst 20484 20487 20214 20553 20651
refl 20481
law 20653
subst 20483 19233 20214 20652 20654
* 1 19240
= 19241 20656
refl 19234
law 20658
subst 20657 578 19069 19116 20659
subst 20213 20481 20215 20655 20660
subst 20213 20215 19850 20480 20661
refl 20210
law 20663
subst 20212 19234 19850 20662 20664
+ 1 19241
= 19242 20666
= 19238 1
+ 19833 19834
* 18953 20669
+ 17321 19853
* 19024 20671
= 20672 1
+ 20669 19840
+ 20671 1
+ 17321 19984
= 20675 20676
spec 20204 19834 20205
spec 20677 19840 20678
* 51 20669
* 527 20669
+ 20680 20681
* 51 20671
* 534 20671
+ 20683 20684
= 20685 1
+ 20669 20681
+ 20671 20684
= 20688 20675
= 20684 1
+ 19839 19837
spec 20126 19837 20127
* 527 19833
* 527 19834
+ 20693 20694
* 534 17321
* 534 19853
+ 20696 20697
= 20698 1
+ 19839 20694
+ 19859 20697
= 20701 20124
= 20697 1
* 527 13659
* 1 20704
* 534 19852
* 5 20706
= 20707 59
= 20706 1
* 527 13658
* 5 20710
* 534 19827
* 17 20712
= 20713 70
= 20712 1
* 127 10012
* 379 8802
= 20717 13692
spec 17822 379 17823
refl 20716
law 20720
subst 20718 10012 19827 20719 20721
* 12685 379
* 19857 1
* 379 17308
= 20724 20725
spec 13773 527 13774
spec 20726 379 20727
* 9287 379
* 9316 527
= 20730 17333
spec 17822 127 17823
refl 20729
law 20733
subst 20731 9287 12685 20732 20734
= 1 20730
* 9316 1
* 534 13692
= 20737 20738
spec 17848 127 17849
spec 20739 379 20740
subst 20736 20729 20710 20741 20734
subst 20715 20729 20723 20735 20742
subst 20715 20723 20716 20728 20743
subst 20715 20716 19835 20722 20744
refl 20711
law 20746
subst 20714 20710 19835 20745 20747
* 12822 13658
spec 17831 13658 17832
* 10343 13658
* 3219 19827
* 1 19827
= 20752 20753
refl 20751
law 20755
subst 20754 10343 12822 17837 20756
= 1 20752
spec 17844 13658 17850
subst 20758 20751 20704 20759 20756
subst 20709 20751 20749 20757 20760
subst 20709 20749 20711 20750 20761
subst 20709 20711 19836 20748 20762
refl 20705
law 20764
subst 20708 20704 19836 20763 20765
* 17333 13659
* 20571 1
* 5 17308
= 20768 20769
spec 85 527 13712
spec 20770 13659 20771
* 17309 13659
* 10365 19852
* 1 19852
= 20774 20775
refl 20773
law 20777
subst 20776 17309 17333 20592 20778
= 1 20774
spec 17848 1 17849
spec 17359 13659 20781
subst 20780 20773 20694 20782 20778
subst 20703 20773 20767 20779 20783
subst 20703 20767 20705 20772 20784
subst 20703 20705 19837 20766 20785
refl 20700
law 20787
subst 20702 20694 19837 20786 20788
+ 1 20697
= 20698 20790
= 20696 1
* 527 5887
* 1 20793
* 534 17320
* 5 20795
= 20796 59
= 20795 1
* 5 9287
* 17 9316
= 20800 70
refl 20799
law 20802
subst 20801 9287 12685 20732 20803
* 12822 127
spec 17831 127 17832
* 10343 127
* 3219 379
= 20808 10755
refl 20807
law 20810
subst 20809 10343 12822 17837 20811
= 1 20808
spec 17844 127 17850
subst 20813 20807 20793 20814 20811
subst 20798 20807 20805 20812 20815
subst 20798 20805 20799 20806 20816
subst 20798 20799 19838 20804 20817
refl 20794
law 20819
subst 20797 20793 19838 20818 20820
* 17333 5887
spec 20770 5887 20771
* 17309 5887
* 10365 17320
* 1 17320
= 20825 20826
refl 20824
law 20828
subst 20827 17309 17333 20592 20829
= 1 20825
spec 17359 5887 20781
subst 20831 20824 20693 20832 20829
subst 20792 20824 20822 20830 20833
subst 20792 20822 20794 20823 20834
subst 20792 20794 19839 20821 20835
refl 20695
law 20837
subst 20791 20693 19839 20836 20838
subst 20699 20700 20691 20789 20839
* 534 19910
+ 20696 17308
= 20841 20842
* 705 8
+ 10387 9207
= 20844 20845
all 20846
spec 74 527 3396
spec 20847 19833 20848
spec 20843 19834 20849
subst 20690 20695 20691 20840 20850
subst 20690 20691 19840 20692 20851
refl 20687
law 20853
subst 20689 20681 19840 20852 20854
+ 1 20684
= 20685 20856
= 20683 1
* 51 19833
* 51 19834
+ 20859 20860
* 51 17321
* 51 19853
+ 20862 20863
= 20864 1
+ 19833 20860
+ 17321 20863
= 20867 19910
spec 56 19834 3396
refl 20866
law 20870
subst 20868 20860 19834 20869 20871
+ 1 20863
= 20864 20873
spec 56 19833 3396
refl 20861
law 20876
subst 20874 20859 19833 20875 20877
subst 20865 20866 20669 20872 20878
* 51 19910
+ 20862 55
= 20880 20881
spec 20469 19833 20470
spec 20882 19834 20883
subst 20858 20861 20669 20879 20884
refl 20682
law 20886
subst 20857 20680 20669 20885 20887
subst 20686 20687 20674 20855 20888
spec 19469 20669 19470
subst 20673 20682 20674 20889 20890
subst 20673 20674 19842 20679 20891
* 18953 19230
* 19024 19237
= 20894 19467
= 19237 1
* 1 6115
+ 64 20897
* 20898 127
+ 10114 17806
* 20900 379
= 20901 1
* 64 127
* 20897 127
+ 20903 20904
* 17806 379
+ 17374 20906
= 20907 1
+ 19833 20904
+ 17321 20906
= 20910 19910
= 20906 1
* 6115 127
* 1 20913
* 6097 379
* 5 20915
= 20916 59
= 20915 1
* 17 10012
= 20919 70
spec 17334 127 17335
refl 11864
law 20922
subst 20920 2616 13658 20921 20923
spec 17343 127 17344
subst 20918 11864 13659 20924 20925
refl 20914
law 20927
subst 20917 20913 13659 20926 20928
* 17806 1
* 5 17341
= 20930 20931
spec 85 6115 13712
spec 20932 127 20933
subst 20912 20914 19834 20929 20934
refl 20909
law 20936
subst 20911 20904 19834 20935 20937
+ 1 20906
= 20907 20939
spec 20535 127 20536
refl 20905
law 20942
subst 20940 20903 19833 20941 20943
subst 20908 20909 20669 20938 20944
* 20900 1
+ 20533 20930
= 20946 20947
spec 20549 20897 20550
spec 20948 127 20949
subst 20902 20905 20669 20945 20950
= 19237 10755
= 19236 1
+ 1 10755
* 5 20954
* 17 20556
= 20956 1
* 5 10755
+ 59 20958
* 17 12822
+ 69 20960
= 20961 1
+ 64 20958
+ 10114 20960
= 20964 20567
= 20960 1
* 64 379
spec 20535 379 20536
= 17313 17333
refl 1539
law 20970
subst 20969 59 64 20580 20971
= 1 17313
spec 84 379 20585
subst 20973 1539 20958 20974 20971
subst 20966 1539 20967 20972 20975
subst 20966 20967 20897 20968 20976
refl 20963
law 20978
subst 20965 20958 20897 20977 20979
+ 1 20960
= 20961 20981
refl 20959
law 20983
subst 20982 59 64 20580 20984
subst 20962 20963 20898 20980 20985
* 112 8
+ 148 253
= 20987 20988
all 20989
spec 74 5 3396
spec 20990 1 20991
spec 72 10755 20992
subst 20957 20959 20898 20986 20993
= 19236 70
= 1000 1
* 19069 1
= 20621 1
+ 55 13692
= 20624 1
+ 1 13692
= 20627 8
refl 21001
law 21003
subst 21002 13692 10755 20360 21004
+ 1 10343
= 20624 21006
spec 56 1 3396
refl 20999
law 21009
subst 21007 55 1 21008 21010
subst 21000 21001 20954 21005 21011
spec 19435 1 19436
subst 20998 20999 20954 21012 21013
= 1000 64
refl 18124
law 21016
subst 21015 578 19069 19116 21017
subst 20996 20997 20954 21014 21018
refl 19229
law 21020
subst 20995 18124 20954 21019 21021
subst 20953 20955 20898 20994 21022
subst 20952 19229 20898 21023 19568
subst 20896 20899 20669 20951 21024
refl 20893
law 21026
subst 20895 19230 20669 21025 21027
* 1 19237
= 19238 21029
refl 19231
law 21031
subst 21030 844 18953 19060 21032
subst 20668 20893 20670 21028 21033
subst 20668 20670 19842 20892 21034
refl 19235
law 21036
subst 20667 19231 19842 21035 21037
subst 19243 20210 19851 20665 21038
subst 19243 19851 19846 20209 21039
subst 19847 19235 19846 21040 21037
* 5 19827
* 1 21042
+ 21043 20485
+ 20897 21044
+ 64 21045
+ 112 127
* 21046 21047
* 17 9206
* 5 21049
+ 21050 20488
+ 17806 21051
+ 10114 21052
* 21053 11854
= 21054 1
+ 19824 19833
+ 21056 19879
+ 19863 17321
+ 21058 19884
= 21059 1
+ 21058 1
= 21061 19944
spec 20268 19833 20269
spec 21062 19879 21063
subst 21060 19889 19846 19942 21064
* 64 21047
* 21045 21047
+ 21066 21067
* 10114 11854
* 21052 11854
+ 21069 21070
= 21071 1
+ 21056 21067
+ 21058 21070
= 21074 21061
= 21070 1
+ 19826 19834
+ 21077 19956
+ 19865 19853
+ 21079 19961
= 21080 1
+ 21079 1
= 21082 20010
* 112 19857
* 17 21084
+ 21085 5
+ 21086 1
+ 21085 8
= 21087 21088
all 21089
spec 23 19826 3396
spec 21090 19834 21091
spec 21083 19956 21092
subst 21081 19973 19879 20008 21093
* 20897 21047
* 21044 21047
+ 21095 21096
* 17806 11854
* 21051 11854
+ 21098 21099
= 21100 1
+ 21077 21096
+ 21079 21099
= 21103 21082
= 21099 1
+ 19830 19837
+ 21106 20030
+ 19868 19856
+ 21108 20035
= 21109 1
+ 21108 1
= 21111 20078
* 379 20062
* 112 21113
* 17 21114
+ 21115 5
+ 21116 1
+ 21115 8
= 21117 21118
all 21119
spec 23 19830 3396
spec 21120 19837 21121
spec 21112 20030 21122
subst 21110 20054 19956 20076 21123
* 21043 21047
* 20485 21047
+ 21125 21126
* 21050 11854
* 20488 11854
+ 21128 21129
= 21130 1
+ 21106 21126
+ 21108 21129
= 21133 21111
= 21129 1
* 20485 127
+ 20493 21136
* 20488 379
+ 20496 21138
= 21139 1
+ 19832 21136
+ 19871 21138
= 21142 19908
= 21138 1
* 1 20805
* 6325 379
* 5 21146
= 21147 59
= 21146 1
subst 21149 20799 19838 20804 20806
refl 21145
law 21151
subst 21148 20805 19838 21150 21152
spec 20524 127 20525
subst 21144 21145 19839 21153 21154
refl 21141
law 21156
subst 21143 21136 19839 21155 21157
+ 1 21138
= 21139 21159
refl 21137
law 21161
subst 21160 20493 19832 20527 21162
subst 21140 21141 20030 21158 21163
* 20488 128
+ 20496 20522
= 21165 21166
* 112 705
* 17 21168
* 21169 8
* 21169 5
* 21169 1
+ 21171 21172
= 21170 21173
all 21174
spec 74 20485 3396
spec 21175 112 21176
spec 21167 127 21177
subst 21135 21137 20030 21164 21178
refl 21132
law 21180
subst 21134 21126 20030 21179 21181
+ 1 21129
= 21130 21183
= 21128 1
* 21043 112
* 21043 127
+ 21186 21187
* 21050 127
* 21050 379
+ 21189 21190
= 21191 1
+ 19830 21187
+ 19868 21190
= 21194 19906
= 21190 1
* 21042 127
* 1 21197
* 21049 379
* 5 21199
= 21200 59
= 21199 1
* 19827 127
* 5 21203
* 9206 379
* 17 21205
= 21206 70
= 21205 1
* 379 12685
* 527 19857
= 21210 1
* 13658 527
* 19827 1
* 379 17309
= 21213 21214
spec 13773 379 13774
spec 21215 527 21216
* 2616 527
* 10012 534
= 21219 9185
refl 21218
law 21221
subst 21220 2616 13658 20921 21222
= 1 21219
* 10012 1
* 527 13692
= 21225 21226
spec 17360 127 17361
spec 21227 527 21228
subst 21224 21218 21209 21229 21222
subst 21211 21218 21212 21223 21230
subst 21211 21212 19835 21217 21231
* 379 9287
* 527 9316
= 21234 17309
refl 21233
law 21236
subst 21235 9287 12685 20732 21237
* 9206 1
* 527 17308
= 21239 21240
spec 17360 527 17361
spec 21241 127 21242
subst 21208 21233 21209 21238 21243
subst 21208 21209 19835 21232 21244
refl 21204
law 21246
subst 21207 21203 19835 21245 21247
* 21049 1
* 17 21239
= 21249 21250
spec 10122 19827 10123
spec 21251 127 21252
subst 21202 21204 19836 21248 21253
refl 21198
law 21255
subst 21201 21197 19836 21254 21256
* 21050 1
* 5 21249
= 21258 21259
spec 85 21042 13712
spec 21260 127 21261
subst 21196 21198 19837 21257 21262
refl 21193
law 21264
subst 21195 21187 19837 21263 21265
+ 1 21190
= 21191 21267
= 21189 1
* 21042 112
* 1 21270
* 21049 127
* 5 21272
= 21273 59
= 21272 1
* 19827 112
* 5 21276
* 9206 127
* 17 21278
= 21279 70
= 21278 1
* 379 17330
* 527 20510
= 21283 17309
refl 21282
law 21285
subst 21284 17330 19291 20513 21286
spec 21241 112 21242
subst 21281 21282 20301 21287 21288
subst 21281 20301 19828 20328 21289
refl 21277
law 21291
subst 21280 21276 19828 21290 21292
spec 21251 112 21252
subst 21275 21277 19829 21293 21294
refl 21271
law 21296
subst 21274 21270 19829 21295 21297
spec 21260 112 21261
subst 21269 21271 19830 21298 21299
refl 21188
law 21301
subst 21268 21186 19830 21300 21302
subst 21192 21193 21106 21266 21303
* 21050 128
+ 21189 21258
= 21305 21306
* 112 20062
* 17 21308
* 21309 8
* 21309 5
* 21309 1
+ 21311 21312
= 21310 21313
all 21314
spec 74 21043 3396
spec 21315 112 21316
spec 21307 127 21317
subst 21185 21188 21106 21304 21318
refl 21127
law 21320
subst 21184 21125 21106 21319 21321
subst 21131 21132 21107 21182 21322
* 21051 1
+ 21258 20522
= 21324 21325
+ 21309 5
* 21327 1
+ 21312 59
= 21328 21329
all 21330
spec 80 21043 3396
spec 21331 20485 21332
spec 21326 21047 21333
subst 21105 21127 21107 21323 21334
subst 21105 21107 19956 21124 21335
refl 21102
law 21337
subst 21104 21096 19956 21336 21338
+ 1 21099
= 21100 21340
= 21098 1
* 20897 112
+ 21343 20904
* 17806 127
+ 21345 20906
= 21346 1
+ 19826 20904
+ 19865 20906
= 21349 19899
refl 21348
law 21351
subst 21350 20904 19834 20935 21352
= 21346 20939
= 21345 1
* 1 20389
* 6097 127
* 5 21357
= 21358 59
= 21357 1
subst 21360 20383 19825 20388 20390
refl 21356
law 21362
subst 21359 20389 19825 21361 21363
spec 20932 112 20933
subst 21355 21356 19826 21364 21365
refl 21344
law 21367
subst 21354 21343 19826 21366 21368
subst 21347 21348 21077 21353 21369
* 17806 128
+ 21345 20930
= 21371 21372
* 17 19360
* 21374 8
* 21374 5
* 21374 1
+ 21376 21377
= 21375 21378
all 21379
spec 74 20897 3396
spec 21380 112 21381
spec 21373 127 21382
subst 21342 21344 21077 21370 21383
refl 21097
law 21385
subst 21341 21095 21077 21384 21386
subst 21101 21102 21078 21339 21387
* 21052 1
+ 20930 21324
= 21389 21390
+ 21374 5
* 21392 1
+ 21377 59
= 21393 21394
all 21395
spec 80 20897 3396
spec 21396 21044 21397
spec 21391 21047 21398
subst 21076 21097 21078 21388 21399
subst 21076 21078 19879 21094 21400
refl 21073
law 21402
subst 21075 21067 19879 21401 21403
+ 1 21070
= 21071 21405
= 21069 1
+ 20492 20903
+ 20495 17374
= 21409 1
+ 19824 20903
+ 19863 17374
= 21412 19892
refl 21411
law 21414
subst 21413 20903 19833 20941 21415
+ 1 17374
= 21409 21417
refl 21408
law 21419
subst 21418 20492 19824 20537 21420
subst 21410 21411 21056 21416 21421
* 10114 128
+ 20495 20533
= 21423 21424
* 10103 8
+ 10107 10116
= 21426 21427
all 21428
spec 74 64 3396
spec 21429 112 21430
spec 21425 127 21431
subst 21407 21408 21056 21422 21432
refl 21068
law 21434
subst 21406 21066 21056 21433 21435
subst 21072 21073 21057 21404 21436
* 21053 1
+ 20533 21389
= 21438 21439
spec 20549 21045 20550
spec 21440 21047 21441
subst 21055 21068 21057 21437 21442
subst 21055 21057 19846 21065 21443
* 21046 919
* 21053 1686
= 21446 21438
= 2052 10683
spec 15 127 3396
spec 21448 112 21449
refl 21445
law 21451
subst 21447 919 21047 21450 21452
* 1 1686
= 19227 21454
= 19226 1
* 20556 20954
* 20558 20556
= 21458 1
+ 20898 21044
+ 20900 1
+ 17806 1
+ 10114 21462
= 21461 21463
+ 20545 1
+ 10103 8
= 21465 21466
all 21467
spec 23 64 3396
spec 21468 20897 21469
spec 21464 21044 21470
* 12822 20954
+ 20955 21472
* 6325 20556
+ 20956 21474
= 21475 1
+ 20898 21472
+ 20900 21474
= 21478 21461
= 21474 1
+ 20485 21043
+ 20488 1
+ 1 20488
= 21482 21483
spec 15 20485 3396
spec 21484 21043 21485
* 12822 10755
+ 20351 21487
* 6325 12822
+ 20562 21489
= 21490 1
+ 20485 21487
+ 20488 21489
= 21493 21482
= 21489 1
* 5 20753
* 5 9206
* 17 21497
= 21498 1
* 64 19827
spec 20535 19827 20536
* 59 19827
* 69 9206
* 1 9206
= 21503 21504
refl 21502
law 21506
subst 21505 59 64 20580 21507
= 1 21503
spec 84 19827 20585
subst 21509 21502 21496 21510 21507
subst 21499 21502 21500 21508 21511
subst 21499 21500 21043 21501 21512
* 527 10755
* 5 21514
* 534 12822
* 17 21516
= 21517 70
= 21516 1
* 1 10012
* 5 8802
= 21521 59
refl 21520
law 21523
subst 21522 10012 19827 20719 21524
* 17333 379
spec 20770 379 20771
* 17309 379
* 10365 527
= 21529 17333
refl 21528
law 21531
subst 21530 17309 17333 20592 21532
= 1 21529
spec 17359 379 20781
subst 21534 21528 21514 21535 21532
subst 21519 21528 21526 21533 21536
subst 21519 21526 21520 21527 21537
subst 21519 21520 20753 21525 21538
refl 21515
law 21540
subst 21518 21514 20753 21539 21541
spec 17831 10755 17832
subst 21495 21515 21496 21542 21543
subst 21495 21496 21043 21513 21544
refl 21492
law 21546
subst 21494 21487 21043 21545 21547
+ 1 21489
= 21490 21549
refl 21488
law 21551
subst 21550 20351 20485 20598 21552
subst 21491 21492 21481 21548 21553
* 6325 8
+ 20562 17829
= 21555 21556
* 21168 8
* 21168 5
* 21168 1
+ 21559 21560
= 21558 21561
all 21562
spec 74 12822 3396
spec 21563 1 21564
spec 21557 10755 21565
subst 21480 21488 21481 21554 21566
subst 21480 21481 21044 21486 21567
refl 21477
law 21569
subst 21479 21472 21044 21568 21570
+ 1 21474
= 21475 21572
refl 21473
law 21574
subst 21573 20955 20898 20994 21575
subst 21476 21477 21460 21571 21576
spec 20610 20954 20616
subst 21459 21473 21460 21577 21578
subst 21459 21460 21046 21471 21579
* 20556 18124
* 20558 1000
= 21582 20608
refl 21581
law 21584
subst 21583 18124 20954 21019 21585
* 1 1000
= 19226 21587
refl 18125
law 21589
subst 21588 1000 20556 20646 21590
subst 21456 21581 21457 21586 21591
subst 21456 21457 21046 21580 21592
refl 18126
law 21594
subst 21455 18125 21046 21593 21595
subst 19228 21445 21048 21453 21596
subst 19228 21048 19846 21444 21597
subst 19228 19846 19235 21041 21598
subst 19228 19235 18127 19823 21599
mp 18128 19225 21600
mp 18123 3396 21601
intro 21602
gen 21603
mp 17254 17255 21604
intro 21605
dne 21606
mp 18092 3396 21607
intro 21608
gen 21609
mp 17254 17255 21610
intro 21611
dne 21612
mp 18059 3396 21613
intro 21614
gen 21615
mp 17254 17255 21616
intro 21617
dne 21618
intro 21619
intro 21620
intro 21621
gen 21622
gen 21623
gen 21624
gen 21625
gen 21626
mp 1724 18034 21627
intro 21628
mp 1238 3396 3396
intro 21630
intro 21631
mp 1240 3396 21632
intro 21633
dne 21634
spec 1133 112 3396
mp 1061 21636 3396
intro 21637
mp 1135 21635 21638
= 17317 112
= 17318 127
* 2533 534
= 21642 379
* 2616 705
= 21644 527
* 10012 794
= 21646 1
= 3076 1149
imp 21648 89
all 21649
imp 21650 89
+ 1154 794
= 17 21652
imp 21653 89
all 21654
imp 21655 89
imp 21656 89
imp 21651 21657
imp 21658 89
imp 21659 89
imp 1145 21660
imp 21661 89
imp 21662 89
imp 748 21663
imp 21664 89
imp 21665 89
all 21666
imp 21667 89
imp 21668 89
all 21669
imp 21670 89
= 3060 2665
imp 21672 89
all 21673
imp 21674 89
+ 2670 921
= 17 21676
imp 21677 89
all 21678
imp 21679 89
imp 21680 89
imp 21675 21681
imp 21682 89
imp 21683 89
imp 2662 21684
imp 21685 89
imp 21686 89
imp 748 21687
imp 21688 89
imp 21689 89
all 21690
imp 21691 89
imp 21692 89
all 21693
imp 21694 89
imp 9089 3456
imp 21695 21696
imp 3450 104
imp 6285 21698
all 21699
spec 1441 921 3396
spec 21700 527 21701
spec 21697 17 21702
mp 21671 21703 3396
mp 1174 21704 3396
subst 8664 527 17 21705 9229
* 10755 794
= 21707 112
= 1 527
= 2642 1186
imp 21710 89
all 21711
imp 21712 89
+ 1191 705
= 17 21714
imp 21715 89
all 21716
imp 21717 89
imp 21718 89
imp 21713 21719
imp 21720 89
imp 21721 89
imp 1182 21722
imp 21723 89
imp 21724 89
imp 748 21725
imp 21726 89
imp 21727 89
all 21728
imp 21729 89
imp 21730 89
all 21731
imp 21732 89
imp 9007 9305
imp 21671 21734
imp 9089 104
imp 6057 21736
all 21737
spec 1441 794 3396
spec 21738 379 21739
spec 21735 5 21740
mp 21733 21741 3396
mp 1211 21742 3396
refl 379
law 21744
subst 21709 379 5 21743 21745
* 70 794
= 21747 112
imp 13549 2829
imp 9525 21749
imp 8884 104
imp 1211 21751
all 21752
spec 1441 534 3396
spec 21753 127 21754
spec 21750 1 21755
mp 2768 21756 3396
+ 794 534
= 1136 21758
+ 1 705
= 10680 21760
= 127 705
imp 21761 21762
spec 10686 534 10687
spec 21763 794 21764
+ 921 127
= 21766 1
+ 921 705
= 1 21768
refl 21758
law 21770
subst 21769 21758 921 3396 21771
subst 21767 921 21758 21772 3396
mp 21759 21765 21773
subst 11215 112 534 21774 3396
mp 9426 21757 21775
subst 10692 127 1 21776 10694
subst 21748 1 127 21777 3396
subst 21708 5 379 21746 21778
subst 21647 17 527 21706 21779
intro 21780
mp 1213 3396 3396
intro 21782
intro 21783
mp 1215 3396 21784
intro 21785
dne 21786
mp 1213 21781 21787
intro 21788
mp 1026 3396 3396
intro 21790
intro 21791
mp 1215 3396 21792
intro 21793
dne 21794
mp 1026 21789 21795
intro 21796
mp 1216 3396 3396
intro 21798
intro 21799
mp 1218 3396 21800
intro 21801
dne 21802
mp 1216 21797 21803
intro 21804
mp 1211 3396 3396
intro 21806
intro 21807
mp 1218 3396 21808
intro 21809
dne 21810
mp 1211 21805 21811
intro 21812
mp 1219 3396 3396
intro 21814
intro 21815
mp 1221 3396 21816
intro 21817
dne 21818
mp 1219 21813 21819
intro 21820
mp 1174 3396 3396
intro 21822
intro 21823
mp 1221 3396 21824
intro 21825
dne 21826
mp 1174 21821 21827
intro 21828
mp 1222 3396 3396
intro 21830
intro 21831
mp 1224 3396 21832
intro 21833
dne 21834
mp 1222 21829 21835
intro 21836
mp 1137 3396 3396
intro 21838
intro 21839
mp 1224 3396 21840
intro 21841
dne 21842
mp 1137 21837 21843
intro 21844
mp 1225 21845 3396
mp 21645 3396 21846
intro 21847
gen 21848
mp 1227 3396 21849
intro 21850
dne 21851
mp 21643 3396 21852
intro 21853
gen 21854
mp 1230 3396 21855
intro 21856
dne 21857
mp 21641 3396 21858
intro 21859
gen 21860
mp 1233 3396 21861
intro 21862
dne 21863
mp 21640 3396 21864
intro 21865
gen 21866
mp 1236 21639 21867
intro 21868
dne 21869
intro 21870
intro 21871
intro 21872
intro 21873
intro 21874
gen 21875
gen 21876
gen 21877
gen 21878
gen 21879
gen 21880
gen 21881
mp 1454 21629 21882
intro 21883
= 577 17952
imp 21885 89
all 21886
imp 21887 89
+ 17957 127
= 17 21889
imp 21890 89
all 21891
imp 21892 89
imp 21893 89
imp 21888 21894
imp 21895 89
imp 21896 89
imp 17950 21897
imp 21898 89
imp 21899 89
imp 748 21900
imp 21901 89
imp 21902 89
all 21903
imp 21904 89
imp 21905 89
all 21906
imp 21907 89
imp 17977 104
imp 21908 21909
all 21910
all 21911
imp 1441 21912
all 21913
imp 913 104
imp 1309 21915
all 21916
all 21917
ind 1441
spec 915 5 3396
mp 1309 21920 3396
subst 2550 51 1 17938 21921
intro 21922
intro 21923
gen 21924
gen 21925
mp 21918 21919 21926
= 17 303
imp 21928 89
imp 1026 21929
imp 21930 89
imp 21931 89
all 21932
= 169 930
imp 21934 89
all 21935
imp 21936 89
imp 21937 772
all 21938
all 21939
* 15159 5
s 21941
= 680 21942
imp 21943 89
all 21944
imp 21945 89
* 1 21942
+ 21947 112
= 17 21948
imp 21949 89
all 21950
imp 21951 89
imp 21952 89
imp 21946 21953
imp 21954 89
imp 21955 89
imp 21940 21956
imp 21957 89
imp 21958 89
imp 748 21959
imp 21960 89
imp 21961 89
all 21962
imp 21963 89
imp 21964 89
all 21965
imp 21966 89
= 5 586
imp 21968 89
imp 9647 21969
imp 21970 89
imp 21971 89
all 21972
imp 21973 89
imp 21967 21974
spec 1412 17 3396
spec 21975 5 21976
mp 21908 21977 3396
= 17 586
imp 21979 89
imp 9647 21980
imp 21981 89
imp 21982 89
all 21983
= 577 21942
imp 21985 89
all 21986
imp 21987 89
+ 21947 127
= 17 21989
imp 21990 89
all 21991
imp 21992 89
imp 21993 89
imp 21988 21994
imp 21995 89
imp 21996 89
imp 21940 21997
imp 21998 89
imp 21999 89
imp 748 22000
imp 22001 89
imp 22002 89
all 22003
imp 22004 89
imp 22005 89
all 22006
imp 22007 89
= 169 1070
imp 22009 89
all 22010
imp 22011 89
imp 22012 772
all 22013
all 22014
* 2435 5
s 22016
= 680 22017
imp 22018 89
all 22019
imp 22020 89
* 1 22017
+ 22022 112
= 17 22023
imp 22024 89
all 22025
imp 22026 89
imp 22027 89
imp 22021 22028
imp 22029 89
imp 22030 89
imp 22015 22031
imp 22032 89
imp 22033 89
imp 748 22034
imp 22035 89
imp 22036 89
all 22037
imp 22038 89
imp 22039 89
all 22040
imp 22041 89
= 5 18124
imp 22043 89
imp 9744 22044
imp 22045 89
imp 22046 89
all 22047
imp 22048 89
imp 22042 22049
spec 1412 112 3396
spec 22050 5 22051
mp 22008 22052 3396
= 19245 1
mp 21979 3396 3396
intro 22055
intro 22056
mp 21981 3396 22057
intro 22058
dne 22059
subst 10227 17 586 22060 10229
= 19245 18124
imp 9744 2550
imp 957 22063
imp 11003 104
imp 1820 22065
all 22066
spec 22067 5 3396
spec 22064 1 22068
= 112 583
imp 22070 89
imp 992 22071
mp 992 3396 3396
intro 22073
intro 22074
mp 22072 3396 22075
intro 22076
dne 22077
mp 992 22069 22078
mp 9647 3396 3396
intro 22080
intro 22081
mp 21981 3396 22082
intro 22083
dne 22084
mp 9647 22079 22085
refl 583
law 22087
subst 22062 5 1 22086 22088
subst 22054 586 17 22061 22089
mp 22070 3396 3396
intro 22091
intro 22092
mp 22072 3396 22093
intro 22094
dne 22095
subst 11252 583 17 22090 22096
mp 10300 3396 22097
intro 22098
gen 22099
mp 21984 22053 22100
intro 22101
dne 22102
mp 37 3396 22103
intro 22104
gen 22105
mp 21933 21978 22106
intro 22107
dne 22108
intro 22109
intro 22110
gen 22111
gen 22112
intro 22113
gen 22114
mp 21914 21927 22115
mp 1442 21884 22116
intro 22117
imp 21933 89
= 112 586
imp 22120 89
imp 9647 22121
imp 22122 89
imp 22123 89
all 22124
imp 22125 89
s 19245
= 7 22127
imp 22128 89
all 22129
imp 22130 89
* 1 22127
+ 22132 5
= 112 22133
imp 22134 89
all 22135
imp 22136 89
imp 22137 89
imp 22131 22138
imp 22139 89
imp 22140 89
all 22141
= 379 333
imp 22143 89
all 22144
imp 22145 89
imp 22146 89
imp 322 22147
imp 22148 89
imp 22149 89
all 22150
imp 22151 89
all 22152
spec 350 5 3396
spec 22153 1 22154
spec 348 112 22155
= 127 18124
imp 22157 89
imp 9744 22158
imp 22159 89
imp 22160 89
all 22161
imp 22162 89
spec 22161 1 3396
= 127 741
imp 22165 89
all 22166
imp 22167 89
imp 22168 89
imp 739 22169
imp 22170 89
= 527 333
imp 22172 89
all 22173
imp 22174 89
imp 22175 89
imp 322 22176
imp 22177 89
= 527 764
imp 22179 89
all 22180
imp 22181 89
imp 22182 89
imp 762 22183
imp 22184 89
imp 22178 22185
imp 996 22186
all 22187
all 22188
= 169 1001
imp 22190 89
all 22191
imp 22192 89
+ 1006 17
= 127 22194
imp 22195 89
all 22196
imp 22197 89
imp 22198 89
imp 22193 22199
imp 22200 89
imp 22201 89
imp 22189 22202
imp 22203 89
imp 22204 89
imp 22171 22205
imp 22206 89
imp 22207 89
all 22208
imp 22209 89
spec 9645 17 3396
s 19267
= 733 22212
imp 22213 89
all 22214
imp 22215 89
* 1 22212
+ 22217 51
= 112 22218
imp 22219 89
all 22220
imp 22221 89
imp 22222 89
imp 22216 22223
imp 22224 89
* 756 127
s 22226
= 755 22227
imp 22228 89
all 22229
imp 22230 89
* 1 22227
+ 22232 753
= 379 22233
imp 22234 89
all 22235
imp 22236 89
imp 22237 89
imp 22231 22238
imp 22239 89
imp 818 22240
imp 1372 22241
all 22242
all 22243
imp 22244 22141
imp 22245 89
imp 22246 89
imp 22225 22247
imp 22248 89
spec 22208 5 3396
mp 22225 3396 3396
= 7 399
imp 22252 89
all 22253
imp 22254 89
* 1 399
+ 22256 5
= 527 22257
imp 22258 89
all 22259
imp 22260 89
imp 22261 89
imp 22255 22262
imp 22263 89
+ 11190 1
* 14759 379
s 22266
= 22265 22267
imp 22268 89
all 22269
imp 22270 89
* 1 22267
+ 22272 10599
= 527 22273
imp 22274 89
all 22275
imp 22276 89
imp 22277 89
imp 22271 22278
imp 22279 89
imp 22264 22280
imp 15670 22281
* 756 527
s 22283
= 755 22284
imp 22285 89
all 22286
imp 22287 89
* 1 22284
+ 22289 753
= 534 22290
imp 22291 89
all 22292
imp 22293 89
imp 22294 89
imp 22288 22295
imp 22296 89
imp 543 22297
imp 22012 22298
all 22299
spec 22300 5 3396
spec 22282 1 22301
= 2649 965
imp 22303 89
all 22304
imp 22305 89
= 2796 5
imp 22307 89
all 22308
imp 22309 89
imp 22310 10726
imp 10359 22311
imp 108 10523
imp 14993 22313
all 22314
spec 125 6 3396
spec 22315 527 22316
spec 22312 844 22317
mp 1372 22318 3396
spec 102 527 3396
mp 22306 22319 22320
mp 17947 22302 22321
mp 818 22322 3396
intro 22323
intro 22324
gen 22325
gen 22326
mp 22244 3396 22327
mp 22140 22328 3396
intro 22329
mp 22246 22251 22330
intro 22331
mp 22249 22250 22332
intro 22333
mp 22210 22211 22334
intro 22335
mp 9647 3396 22336
+ 1377 1
* 1643 17
s 22339
= 22338 22340
imp 22341 89
all 22342
imp 22343 89
* 1 22340
+ 22345 1376
= 112 22346
imp 22347 89
all 22348
imp 22349 89
imp 22350 89
imp 22344 22351
imp 22352 89
= 577 22340
imp 22354 89
all 22355
imp 22356 89
+ 22345 127
= 112 22358
imp 22359 89
all 22360
imp 22361 89
imp 22362 89
imp 22357 22363
imp 22364 89
* 15159 112
s 22366
= 929 22367
imp 22368 89
all 22369
imp 22370 89
* 1 22367
+ 22372 379
= 127 22373
imp 22374 89
all 22375
imp 22376 89
imp 22377 89
imp 22371 22378
imp 22379 89
= 7 22367
imp 22381 89
all 22382
imp 22383 89
+ 22372 5
= 127 22385
imp 22386 89
all 22387
imp 22388 89
imp 22389 89
imp 22384 22390
imp 22391 89
imp 22392 11252
imp 22380 22393
* 2435 127
s 22395
= 169 22396
imp 22397 89
all 22398
imp 22399 89
* 1 22396
+ 22401 17
= 379 22402
imp 22403 89
all 22404
imp 22405 89
imp 22406 89
imp 22400 22407
imp 22408 89
= 7 22396
imp 22410 89
all 22411
imp 22412 89
+ 22401 5
= 379 22414
imp 22415 89
all 22416
imp 22417 89
imp 22418 89
imp 22413 22419
imp 22420 89
imp 22421 104
imp 22409 22422
all 22423
= 169 399
imp 22425 89
all 22426
imp 22427 89
+ 22256 17
= 527 22429
imp 22430 89
all 22431
imp 22432 89
imp 22433 89
imp 22428 22434
imp 22435 89
imp 22264 104
imp 22436 22437
all 22438
all 22439
= 534 477
imp 22441 89
all 22442
imp 22443 89
imp 22444 89
imp 475 22445
imp 22446 89
= 534 632
imp 22448 89
all 22449
imp 22450 89
imp 22451 89
imp 631 22452
imp 22453 89
imp 22454 104
imp 22447 22455
all 22456
all 22457
all 22458
spec 645 17 3396
spec 22459 5 22460
spec 22440 576 22461
spec 22424 112 22462
spec 22394 586 22463
mp 22365 22464 3396
= 929 578
imp 22466 89
all 22467
imp 22468 89
= 2294 844
imp 22470 89
all 22471
imp 22472 89
s 19248
= 7 22474
imp 22475 89
all 22476
imp 22477 89
* 1 22474
+ 22479 5
= 127 22480
imp 22481 89
all 22482
imp 22483 89
imp 22484 89
imp 22478 22485
imp 22486 89
+ 1001 1
= 22488 22367
imp 22489 89
all 22490
imp 22491 89
+ 22372 1000
= 127 22493
imp 22494 89
all 22495
imp 22496 89
imp 22497 89
imp 22492 22498
imp 22499 89
imp 22487 22500
imp 22473 22501
imp 17947 22241
all 22503
spec 22504 127 3396
spec 22502 1 22505
spec 92 576 3396
mp 22469 22506 22507
mp 22140 22508 3396
mp 22353 22465 22509
mp 22120 22337 22510
intro 22511
mp 22123 22164 22512
intro 22513
mp 22163 3396 22514
intro 22515
gen 22516
mp 22142 22156 22517
intro 22518
dne 22519
intro 22520
mp 1356 3396 3396
intro 22522
intro 22523
mp 1358 3396 22524
intro 22525
dne 22526
mp 1356 22521 22527
intro 22528
mp 851 3396 3396
intro 22530
intro 22531
mp 1358 3396 22532
intro 22533
dne 22534
mp 851 22529 22535
intro 22536
mp 1359 3396 3396
intro 22538
intro 22539
mp 1361 3396 22540
intro 22541
dne 22542
mp 1359 22537 22543
intro 22544
mp 748 3396 3396
intro 22546
intro 22547
mp 1361 3396 22548
intro 22549
dne 22550
mp 748 22545 22551
intro 22552
mp 1362 22553 3396
mp 22126 3396 22554
intro 22555
gen 22556
mp 1364 3396 22557
intro 22558
dne 22559
mp 22119 3396 22560
intro 22561
gen 22562
mp 1367 3396 22563
intro 22564
dne 22565
intro 22566
gen 22567
gen 22568
mp 1413 22118 22569
intro 22570
imp 204 89
spec 574 1 3396
spec 573 5 22573
mp 22572 22574 3396
mp 186 3396 22575
intro 22576
dne 22577
intro 22578
gen 22579
gen 22580
mp 1344 22571 22581
intro 22582
imp 752 1258
= 2 17
imp 22585 89
all 22586
imp 22587 89
= 1260 379
imp 957 1318
imp 22590 89
imp 22591 89
imp 22589 22592
imp 22593 89
imp 22594 89
all 22595
imp 22596 89
imp 22597 89
all 22598
imp 22599 89
imp 22600 89
all 22601
imp 22602 89
imp 22603 89
all 22604
imp 22605 89
imp 22588 22606
imp 22607 89
imp 22584 22608
imp 22609 89
* 55 51
= 22611 1
+ 0 5
= 22613 5
+ 0 17
= 22615 17
= 22611 5
= 680 0
imp 22618 89
all 22619
imp 22620 89
imp 22621 1258
= 1260 527
imp 1097 1318
imp 22624 89
imp 22625 89
imp 22623 22626
imp 22627 89
imp 22628 89
all 22629
imp 22630 89
imp 22631 89
all 22632
imp 22633 89
imp 22634 89
all 22635
imp 22636 89
imp 22637 89
all 22638
imp 22639 89
imp 10260 22640
imp 22641 89
imp 22622 22642
imp 22643 89
imp 22617 22644
imp 1402 22645
imp 787 22646
imp 1437 22647
imp 22616 22648
= 1260 112
= 577 0
imp 22651 89
all 22652
imp 22653 89
imp 22654 1258
= 1260 534
imp 1796 1318
imp 22657 89
imp 22658 89
imp 22656 22659
imp 22660 89
imp 22661 89
all 22662
imp 22663 89
imp 22664 89
all 22665
imp 22666 89
imp 22667 89
all 22668
imp 22669 89
imp 22670 89
all 22671
imp 22672 89
imp 10291 22673
imp 22674 89
imp 22655 22675
imp 22676 89
imp 1311 22677
imp 1026 22678
imp 1309 22679
imp 17005 22680
imp 22650 22681
all 22682
+ 0 127
= 22684 127
= 929 0
imp 22686 89
all 22687
imp 22688 89
imp 22689 1258
= 1260 705
imp 1503 1318
imp 22692 89
imp 22693 89
imp 22691 22694
imp 22695 89
imp 22696 89
all 22697
imp 22698 89
imp 22699 89
all 22700
imp 22701 89
imp 22702 89
all 22703
imp 22704 89
imp 22705 89
all 22706
imp 22707 89
imp 11135 22708
imp 22709 89
imp 22690 22710
imp 22711 89
imp 1311 22712
imp 9647 22713
imp 1309 22714
imp 1285 22715
imp 22685 22716
all 22717
all 22718
= 2294 0
imp 22720 89
all 22721
imp 22722 89
imp 22723 1258
= 2 527
imp 22725 89
all 22726
imp 22727 89
= 1260 794
imp 12185 1318
imp 22730 89
imp 22731 89
imp 22729 22732
imp 22733 89
imp 22734 89
all 22735
imp 22736 89
imp 22737 89
all 22738
imp 22739 89
imp 22740 89
all 22741
imp 22742 89
imp 22743 89
all 22744
imp 22745 89
imp 22728 22746
imp 22747 89
imp 22724 22748
imp 22749 89
imp 1311 22750
imp 1026 22751
imp 1309 22752
imp 957 22753
imp 22589 22754
all 22755
all 22756
all 22757
= 1124 0
imp 22759 89
all 22760
imp 22761 89
imp 22762 1129
= 2 534
imp 22764 89
all 22765
imp 22766 89
= 1260 921
imp 1309 1217
imp 22769 89
imp 22770 89
imp 1174 22771
imp 22772 89
imp 22773 89
imp 22768 22774
imp 22775 89
imp 22776 89
all 22777
imp 22778 89
imp 22779 89
all 22780
imp 22781 89
imp 22782 89
all 22783
imp 22784 89
imp 22785 89
all 22786
imp 22787 89
imp 22767 22788
imp 22789 89
imp 22763 22790
imp 22791 89
imp 1123 22792
imp 1026 22793
imp 1309 22794
imp 1097 22795
imp 22623 22796
all 22797
all 22798
all 22799
all 22800
spec 17220 0 17221
spec 22801 51 22802
spec 22758 5 22803
spec 22719 1 22804
spec 22683 51 22805
spec 22649 1 22806
spec 3 5 3396
mp 22614 22807 22808
mp 843 22809 3396
mp 787 22810 3396
mp 843 22811 3396
* 734 51
= 22813 1
= 22813 52
refl 22611
law 22816
subst 22815 55 1 21008 22817
subst 22814 52 1 17237 22818
mp 22612 22812 22819
mp 22610 3396 22820
intro 22821
gen 22822
mp 887 16933 22823
intro 22824
dne 22825
gen 22826
mp 1340 22583 22827
intro 22828
spec 181 527 3396
= 2649 5
imp 22831 89
all 22832
imp 22833 89
imp 22834 7025
imp 2646 22835
spec 7038 379 7039
spec 22836 527 22837
mp 1128 22838 3396
mp 1135 22839 21638
mp 17140 22830 22840
intro 22841
dne 22842
intro 22843
mp 1130 3396 22844
+ 705 527
= 22846 794
imp 11003 2123
imp 22848 89
imp 22849 89
imp 2120 22850
imp 22851 89
imp 22852 89
imp 12185 22853
imp 22854 89
imp 22855 89
imp 22847 22856
imp 22857 89
imp 22858 89
all 22859
imp 22860 89
imp 22861 89
all 22862
imp 22863 89
imp 22864 89
all 22865
imp 22866 89
spec 1235 112 3396
+ 534 379
= 22869 705
imp 19524 89
imp 9744 22871
imp 22872 89
imp 22873 89
imp 1538 22874
imp 22875 89
imp 22876 89
imp 8860 22877
imp 22878 89
imp 22879 89
imp 22870 22880
imp 22881 89
imp 22882 89
all 22883
imp 22884 89
imp 22885 89
all 22886
imp 22887 89
spec 22865 17 3396
= 15405 534
imp 19516 89
imp 9647 22891
imp 22892 89
imp 22893 89
imp 1097 22894
imp 22895 89
imp 22896 89
imp 3185 22897
imp 22898 89
imp 22899 89
imp 22890 22900
imp 22901 89
imp 22902 89
all 22903
imp 22904 89
spec 22886 5 3396
spec 22903 1 3396
mp 1061 3396 3396
mp 1097 3396 3396
mp 1121 3396 3396
mp 1123 21790 3396
intro 22911
mp 1617 22910 22912
intro 22913
mp 1734 22909 22914
intro 22915
mp 1737 22908 22916
intro 22917
mp 1740 22907 22918
intro 22919
mp 22905 22906 22920
intro 22921
mp 22888 22889 22922
intro 22923
mp 22867 22868 22924
intro 22925
intro 22926
mp 1238 22845 22927
intro 22928
intro 22929
intro 22930
intro 22931
intro 22932
intro 22933
gen 22934
gen 22935
gen 22936
gen 22937
gen 22938
gen 22939
gen 22940
mp 1253 22829 22941
intro 22942
intro 7083
mp 918 3396 22944
spec 181 5 3396
imp 108 10726
imp 1731 22947
spec 22315 1 22316
spec 22948 5 22949
mp 186 22950 3396
mp 204 22951 3396
mp 16937 22946 22952
intro 22953
dne 22954
intro 22955
mp 1053 22945 22956
intro 22957
intro 22958
gen 22959
gen 22960
mp 1059 22943 22961
intro 22962
= 5 51
= 17 51
= 577 22212
imp 22966 89
all 22967
imp 22968 89
+ 22217 127
= 112 22970
imp 22971 89
all 22972
imp 22973 89
imp 22974 89
imp 22969 22975
imp 22976 89
= 7 22212
imp 22978 89
all 22979
imp 22980 89
+ 22217 5
= 112 22982
imp 22983 89
all 22984
imp 22985 89
imp 22986 89
imp 22981 22987
imp 22988 89
imp 22989 3455
imp 22977 22990
s 19270
= 169 22992
imp 22993 89
all 22994
imp 22995 89
* 1 22992
+ 22997 17
= 127 22998
imp 22999 89
all 23000
imp 23001 89
imp 23002 89
imp 22996 23003
imp 23004 89
= 7 22992
imp 23006 89
all 23007
imp 23008 89
+ 22997 5
= 127 23010
imp 23011 89
all 23012
imp 23013 89
imp 23014 89
imp 23009 23015
imp 23016 89
imp 23017 104
imp 23005 23018
all 23019
= 527 477
imp 23021 89
all 23022
imp 23023 89
imp 23024 89
imp 475 23025
imp 23026 89
= 527 632
imp 23028 89
all 23029
imp 23030 89
imp 23031 89
imp 631 23032
imp 23033 89
imp 23034 104
imp 23027 23035
all 23036
all 23037
all 23038
spec 645 5 3396
spec 23039 1 23040
spec 643 0 23041
spec 23020 17 23042
spec 22991 51 23043
mp 901 23044 3396
mp 748 23045 3396
intro 23046
mp 901 3396 3396
intro 23048
intro 23049
mp 903 3396 23050
intro 23051
dne 23052
mp 901 23047 23053
intro 23054
mp 775 3396 3396
intro 23056
intro 23057
mp 903 3396 23058
intro 23059
dne 23060
mp 775 23055 23061
intro 23062
mp 904 3396 3396
intro 23064
intro 23065
mp 906 3396 23066
intro 23067
dne 23068
mp 904 23063 23069
intro 23070
mp 906 3396 22548
intro 23072
dne 23073
mp 748 23071 23074
intro 23075
mp 907 23076 3396
mp 22965 3396 23077
intro 23078
gen 23079
mp 909 3396 23080
intro 23081
dne 23082
mp 22964 3396 23083
intro 23084
gen 23085
mp 912 3396 23086
intro 23087
dne 23088
intro 23089
gen 23090
mp 916 22963 23091
intro 23092
imp 1368 89
all 23094
imp 23095 89
imp 888 23096
all 23097
imp 913 89
all 23099
imp 23100 89
ind 888
spec 23099 51 3396
mp 787 23103 3396
intro 23104
mp 23101 23102 23105
imp 17977 89
all 23107
imp 23108 89
spec 23107 58 3396
* 578 112
s 23111
+ 23112 1
= 23113 17952
imp 23114 89
all 23115
imp 23116 89
+ 17957 23111
= 17 23118
imp 23119 89
all 23120
imp 23121 89
imp 23122 89
imp 23117 23123
imp 23124 89
imp 23125 89
imp 17950 23126
imp 23127 89
imp 23128 89
imp 748 23129
imp 23130 89
imp 23131 89
all 23132
imp 23133 89
imp 23134 89
all 23135
imp 23136 89
imp 1402 23137
spec 884 5 3396
spec 23138 1 23139
mp 843 23140 3396
mp 882 23110 23141
intro 23142
mp 23109 3396 23143
intro 23144
gen 23145
mp 887 3396 23146
intro 23147
dne 23148
intro 23149
gen 23150
mp 23098 23106 23151
mp 889 23093 23152
intro 23153
* 578 127
s 23155
+ 23156 1
= 23157 17952
imp 23158 89
all 23159
imp 23160 89
+ 17957 23155
= 17 23162
imp 23163 89
all 23164
imp 23165 89
imp 23166 89
imp 23161 23167
imp 23168 89
imp 23169 89
imp 17950 23170
imp 23171 89
imp 23172 89
imp 748 23173
imp 23174 89
imp 23175 89
all 23176
imp 23177 89
imp 23178 89
all 23179
imp 23180 89
* 844 379
s 23182
+ 23183 1
= 23184 21942
imp 23185 89
all 23186
imp 23187 89
+ 21947 23182
= 17 23189
imp 23190 89
all 23191
imp 23192 89
imp 23193 89
imp 23188 23194
imp 23195 89
imp 23196 89
imp 21940 23197
imp 23198 89
imp 23199 89
imp 748 23200
imp 23201 89
imp 23202 89
all 23203
imp 23204 89
imp 23205 89
all 23206
imp 23207 89
= 7 396
imp 23209 89
all 23210
imp 23211 89
* 1 396
+ 23213 5
= 527 23214
imp 23215 89
all 23216
imp 23217 89
imp 23218 89
imp 23212 23219
imp 23220 89
imp 23221 340
imp 21937 23222
all 23223
all 23224
imp 23225 89
imp 23196 23226
imp 23227 89
imp 23228 89
all 23229
imp 23230 89
imp 23231 89
all 23232
imp 543 340
imp 22012 23234
all 23235
all 23236
imp 23237 89
imp 22030 23238
imp 23239 89
imp 23240 89
all 23241
imp 23242 89
imp 23243 89
all 23244
imp 23245 89
* 298 17
= 794 707
imp 23248 89
all 23249
imp 23250 89
imp 23251 89
imp 704 23252
imp 23253 89
imp 23254 340
imp 698 23255
all 23256
all 23257
imp 23258 89
imp 694 23259
imp 23260 89
imp 23261 89
all 23262
imp 23263 89
imp 23264 89
all 23265
imp 23266 89
all 23267
all 23268
spec 730 5 3396
spec 23269 1 23270
spec 728 298 23271
spec 23246 23247 23272
* 965 527
s 23274
+ 23275 1
= 23276 22017
imp 23277 89
all 23278
imp 23279 89
+ 22022 23274
= 17 23281
imp 23282 89
all 23283
imp 23284 89
imp 23285 89
imp 23280 23286
imp 23287 89
imp 23288 89
imp 22015 23289
imp 23290 89
imp 23291 89
imp 748 23292
imp 23293 89
imp 23294 89
all 23295
imp 23296 89
imp 23297 89
all 23298
imp 23299 89
* 930 534
s 23301
+ 23302 1
= 23303 15779
imp 23304 89
all 23305
imp 23306 89
+ 15784 23301
= 17 23308
imp 23309 89
all 23310
imp 23311 89
imp 23312 89
imp 23307 23313
imp 23314 89
imp 23315 89
imp 15777 23316
imp 23317 89
imp 23318 89
imp 748 23319
imp 23320 89
imp 23321 89
all 23322
imp 23323 89
imp 23324 89
all 23325
imp 23326 89
= 112 741
imp 23328 89
all 23329
imp 23330 89
imp 23331 89
imp 739 23332
imp 23333 89
= 379 764
imp 23335 89
all 23336
imp 23337 89
imp 23338 89
imp 762 23339
imp 23340 89
imp 22149 23341
imp 22012 23342
all 23343
all 23344
= 112 23281
imp 23346 89
all 23347
imp 23348 89
imp 23349 89
imp 23280 23350
imp 23351 89
imp 23352 89
imp 23345 23353
imp 23354 89
imp 23355 89
imp 23334 23356
imp 23357 89
imp 23358 89
all 23359
imp 23360 89
spec 23325 5 3396
spec 23359 1 3396
= 733 22992
imp 23364 89
all 23365
imp 23366 89
+ 22997 51
= 127 23368
imp 23369 89
all 23370
imp 23371 89
imp 23372 89
imp 23367 23373
imp 23374 89
= 231 844
imp 23376 89
all 23377
imp 23378 89
= 231 965
imp 23380 89
all 23381
imp 23382 89
* 51 127
s 23384
= 7 23385
imp 23386 89
all 23387
imp 23388 89
* 1 23385
+ 23390 5
= 379 23391
imp 23392 89
all 23393
imp 23394 89
imp 23395 89
imp 23389 23396
imp 23397 89
imp 23398 22989
imp 23383 23399
spec 23224 0 3396
spec 23400 51 23401
spec 235 379 3396
mp 23379 23402 23403
mp 23375 23404 3396
mp 748 3396 23405
= 5 534
imp 23407 89
* 756 379
s 23409
= 755 23410
imp 23411 89
all 23412
imp 23413 89
* 1 23410
+ 23415 753
= 527 23416
imp 23417 89
all 23418
imp 23419 89
imp 23420 89
imp 23414 23421
imp 23422 89
= 15760 930
imp 23424 89
all 23425
imp 23426 89
= 14760 1070
imp 23428 89
all 23429
imp 23430 89
* 14759 527
s 23432
= 7 23433
imp 23434 89
all 23435
imp 23436 89
* 1 23433
+ 23438 5
= 534 23439
imp 23440 89
all 23441
imp 23442 89
imp 23443 89
imp 23437 23444
imp 23445 89
* 14759 127
s 23447
= 7 23448
imp 23449 89
all 23450
imp 23451 89
* 1 23448
+ 23453 5
= 379 23454
imp 23455 89
all 23456
imp 23457 89
imp 23458 89
imp 23452 23459
imp 23460 89
imp 23446 23461
imp 23431 23462
imp 714 23221
imp 15774 23464
all 23465
spec 23466 6 3396
spec 23463 58 23467
= 14760 6
imp 23469 89
all 23470
imp 23471 89
imp 10726 23472
spec 175 6 3396
spec 23473 534 23474
mp 996 23475 3396
mp 23427 23468 23476
* 298 527
s 23478
= 7 23479
imp 23480 89
all 23481
imp 23482 89
* 1 23479
+ 23484 5
= 534 23485
imp 23486 89
all 23487
imp 23488 89
imp 23489 89
imp 23483 23490
imp 23491 89
= 22265 23433
imp 23493 89
all 23494
imp 23495 89
+ 23438 10599
= 534 23497
imp 23498 89
all 23499
imp 23500 89
imp 23501 89
imp 23496 23502
imp 23503 89
imp 23492 23504
imp 10381 23505
* 756 534
s 23507
= 755 23508
imp 23509 89
all 23510
imp 23511 89
* 1 23508
+ 23513 753
= 705 23514
imp 23515 89
all 23516
imp 23517 89
imp 23518 89
imp 23512 23519
imp 23520 89
imp 714 23521
imp 925 23522
all 23523
spec 23524 5 3396
spec 23506 1 23525
mp 996 23526 3396
all 23466
imp 1917 804
all 23529
all 23530
= 680 1070
imp 23532 89
all 23533
imp 23534 89
imp 639 23492
imp 23535 23536
imp 23531 23537
* 168 794
s 23539
= 7 23540
imp 23541 89
all 23542
imp 23543 89
* 1 23540
+ 23545 5
= 921 23546
imp 23547 89
all 23548
imp 23549 89
imp 23550 89
imp 23544 23551
imp 23552 89
imp 23553 714
imp 1583 23554
all 23555
all 23556
imp 23221 714
imp 15774 23558
imp 23557 23559
all 23560
* 168 921
s 23562
= 7 23563
imp 23564 89
all 23565
imp 23566 89
* 1 23563
+ 23568 5
= 1062 23569
imp 23570 89
all 23571
imp 23572 89
imp 23573 89
imp 23567 23574
imp 23575 89
imp 23576 803
imp 526 23577
all 23578
all 23579
imp 543 803
imp 811 23581
imp 23580 23582
all 23583
all 23584
* 168 1062
s 23586
= 7 23587
imp 23588 89
all 23589
imp 23590 89
* 1 23587
+ 23592 5
= 1183 23593
imp 23594 89
all 23595
imp 23596 89
imp 23597 89
imp 23591 23598
imp 23599 89
= 921 536
imp 23601 89
all 23602
imp 23603 89
imp 23604 89
imp 533 23605
imp 23606 89
imp 23600 23607
imp 526 23608
all 23609
all 23610
= 705 658
imp 23612 89
all 23613
imp 23614 89
imp 23615 89
imp 656 23616
imp 23617 89
imp 23618 23553
imp 811 23619
imp 23611 23620
all 23621
all 23622
all 23623
* 168 1183
s 23625
= 7 23626
imp 23627 89
all 23628
imp 23629 89
* 1 23626
+ 23631 5
= 1146 23632
imp 23633 89
all 23634
imp 23635 89
imp 23636 89
imp 23630 23637
imp 23638 89
imp 23639 543
imp 526 23640
all 23641
all 23642
imp 818 23576
imp 811 23644
imp 23643 23645
all 23646
all 23647
all 23648
all 23649
= 1175 796
imp 23651 89
all 23652
imp 23653 89
imp 23654 89
imp 793 23655
imp 23656 89
imp 23657 543
imp 526 23658
all 23659
all 23660
= 1183 536
imp 23662 89
all 23663
imp 23664 89
imp 23665 89
imp 533 23666
imp 23667 89
imp 818 23668
imp 811 23669
imp 23661 23670
all 23671
all 23672
all 23673
all 23674
all 23675
spec 827 379 3396
spec 23676 127 23677
spec 23650 112 23678
spec 23624 17 23679
spec 23585 965 23680
spec 23561 5 23681
spec 23538 1 23682
mp 23528 23683 3396
mp 21937 23684 3396
mp 340 23685 3396
mp 23221 23527 23686
mp 23423 23477 23687
intro 23688
= 25 705
imp 23690 89
all 23691
imp 23692 89
imp 2551 10726
imp 121 23694
spec 210 5 3396
spec 23695 534 23696
= 680 6
imp 23698 89
all 23699
imp 23700 89
imp 23701 121
spec 267 5 3396
spec 23702 534 23703
mp 21937 23704 3396
mp 23693 23697 23705
mp 23408 23706 3396
mp 996 23689 23707
mp 771 3396 23708
intro 23709
* 6 17
s 23711
+ 23712 1
s 6
* 23714 127
s 23715
= 23713 23716
imp 23717 89
all 23718
imp 23719 89
* 1 23716
+ 23721 23711
= 379 23722
imp 23723 89
all 23724
imp 23725 89
imp 23726 89
imp 23720 23727
imp 23728 89
subst 11472 5 534 3396 11599
+ 1072 1
* 1921 127
s 23732
= 23731 23733
imp 23734 89
all 23735
imp 23736 89
* 1 23733
+ 23738 1071
= 379 23739
imp 23740 89
all 23741
imp 23742 89
imp 23743 89
imp 23737 23744
imp 23745 89
= 7 18130
imp 23747 89
all 23748
imp 23749 89
* 1 18130
+ 23751 5
= 127 23752
imp 23753 89
all 23754
imp 23755 89
imp 23756 89
imp 23750 23757
imp 23758 89
= 1124 18130
imp 23760 89
all 23761
imp 23762 89
+ 23751 534
= 127 23764
imp 23765 89
all 23766
imp 23767 89
imp 23768 89
imp 23763 23769
imp 23770 89
= 2642 18157
imp 23772 89
all 23773
imp 23774 89
* 1 18157
+ 23776 705
= 379 23777
imp 23778 89
all 23779
imp 23780 89
imp 23781 89
imp 23775 23782
imp 23783 89
= 7 18157
imp 23785 89
all 23786
imp 23787 89
+ 23776 5
= 379 23789
imp 23790 89
all 23791
imp 23792 89
imp 23793 89
imp 23788 23794
imp 23795 89
imp 23796 3456
imp 23784 23797
= 169 18184
imp 23799 89
all 23800
imp 23801 89
* 1 18184
+ 23803 17
= 527 23804
imp 23805 89
all 23806
imp 23807 89
imp 23808 89
imp 23802 23809
imp 23810 89
= 7 18184
imp 23812 89
all 23813
imp 23814 89
+ 23803 5
= 527 23816
imp 23817 89
all 23818
imp 23819 89
imp 23820 89
imp 23815 23821
imp 23822 89
imp 23823 104
imp 23811 23824
all 23825
= 169 23479
imp 23827 89
all 23828
imp 23829 89
+ 23484 17
= 534 23831
imp 23832 89
all 23833
imp 23834 89
imp 23835 89
imp 23830 23836
imp 23837 89
imp 23492 104
imp 23838 23839
all 23840
all 23841
= 705 477
imp 23843 89
all 23844
imp 23845 89
imp 23846 89
imp 475 23847
imp 23848 89
= 705 632
imp 23850 89
all 23851
imp 23852 89
imp 23853 89
imp 631 23854
imp 23855 89
imp 23856 104
imp 23849 23857
all 23858
all 23859
all 23860
spec 645 112 3396
spec 23861 17 23862
spec 23842 534 23863
spec 23826 527 23864
spec 23798 1 23865
* 930 379
s 23867
= 1124 23868
imp 23869 89
all 23870
imp 23871 89
* 1 23868
+ 23873 534
= 527 23874
imp 23875 89
all 23876
imp 23877 89
imp 23878 89
imp 23872 23879
imp 23880 89
= 2642 930
imp 23882 89
all 23883
imp 23884 89
= 3076 1070
imp 23886 89
all 23887
imp 23888 89
* 1070 527
s 23890
= 7 23891
imp 23892 89
all 23893
imp 23894 89
* 1 23891
+ 23896 5
= 534 23897
imp 23898 89
all 23899
imp 23900 89
imp 23901 89
imp 23895 23902
imp 23903 89
imp 23904 23796
imp 23889 23905
spec 23466 534 3396
spec 23906 527 23907
spec 92 965 3396
mp 23885 23908 23909
mp 23881 23910 3396
mp 23771 23866 23911
= 169 440
imp 23913 89
all 23914
imp 23915 89
* 1 440
+ 23917 17
= 379 23918
imp 23919 89
all 23920
imp 23921 89
imp 23922 89
imp 23916 23923
imp 23924 89
subst 23925 5 534 3396 3396
mp 23759 23912 23926
subst 23746 527 1 23927 3396
subst 23729 534 5 23730 23928
mp 771 3396 23929
intro 23930
mp 23408 23710 23931
intro 23932
dne 23933
intro 23934
intro 23935
gen 23936
gen 23937
mp 21940 3396 23938
mp 23196 23939 3396
intro 23940
mp 23199 23406 23941
intro 23942
mp 23202 23363 23943
intro 23944
mp 23361 23362 23945
intro 23946
intro 23947
mp 23225 3396 3396
intro 23949
intro 23950
mp 23227 3396 23951
intro 23952
dne 23953
mp 23225 23948 23954
intro 23955
mp 23196 3396 3396
intro 23957
intro 23958
mp 23227 3396 23959
intro 23960
dne 23961
mp 23196 23956 23962
intro 23963
mp 23228 23964 3396
mp 23327 3396 23965
intro 23966
gen 23967
mp 23230 3396 23968
intro 23969
dne 23970
mp 23300 3396 23971
intro 23972
gen 23973
mp 23233 23273 23974
intro 23975
dne 23976
intro 23977
mp 694 3396 3396
intro 23979
intro 23980
mp 833 3396 23981
intro 23982
dne 23983
mp 694 23978 23984
intro 23985
mp 831 3396 3396
intro 23987
intro 23988
mp 833 3396 23989
intro 23990
dne 23991
mp 831 23986 23992
intro 23993
mp 834 3396 3396
intro 23995
intro 23996
mp 836 3396 23997
intro 23998
dne 23999
mp 834 23994 24000
intro 24001
mp 836 3396 22548
intro 24003
dne 24004
mp 748 24002 24005
intro 24006
mp 837 24007 3396
mp 23208 3396 24008
intro 24009
gen 24010
mp 839 3396 24011
intro 24012
dne 24013
mp 23181 3396 24014
intro 24015
gen 24016
mp 842 3396 24017
intro 24018
dne 24019
intro 24020
gen 24021
gen 24022
mp 885 23154 24023
intro 24024
* 298 534
s 24026
= 7 24027
imp 24028 89
all 24029
imp 24030 89
* 1 24027
+ 24032 5
= 705 24033
imp 24034 89
all 24035
imp 24036 89
imp 24037 89
imp 24031 24038
imp 24039 89
imp 24040 89
all 24041
imp 803 89
all 24043
imp 24044 89
= 921 333
imp 24046 89
all 24047
imp 24048 89
imp 24049 89
imp 322 24050
imp 24051 89
imp 24052 89
all 24053
imp 24054 89
all 24055
spec 350 527 3396
spec 24056 379 24057
spec 24045 5 24058
= 169 24027
imp 24060 89
all 24061
imp 24062 89
+ 24032 17
= 705 24064
imp 24065 89
all 24066
imp 24067 89
imp 24068 89
imp 24063 24069
imp 24070 89
* 576 705
s 24072
= 7 24073
imp 24074 89
all 24075
imp 24076 89
* 1 24073
+ 24078 5
= 794 24079
imp 24080 89
all 24081
imp 24082 89
imp 24083 89
imp 24077 24084
imp 24085 89
* 576 527
s 24087
= 169 24088
imp 24089 89
all 24090
imp 24091 89
* 1 24088
+ 24093 17
= 534 24094
imp 24095 89
all 24096
imp 24097 89
imp 24098 89
imp 24092 24099
imp 24100 89
= 7 24088
imp 24102 89
all 24103
imp 24104 89
+ 24093 5
= 534 24106
imp 24107 89
all 24108
imp 24109 89
imp 24110 89
imp 24105 24111
imp 24112 89
imp 24113 104
imp 24101 24114
* 578 534
s 24116
= 169 24117
imp 24118 89
all 24119
imp 24120 89
* 1 24117
+ 24122 17
= 705 24123
imp 24124 89
all 24125
imp 24126 89
imp 24127 89
imp 24121 24128
imp 24129 89
= 7 24117
imp 24131 89
all 24132
imp 24133 89
+ 24122 5
= 705 24135
imp 24136 89
all 24137
imp 24138 89
imp 24139 89
imp 24134 24140
imp 24141 89
imp 24142 104
imp 24130 24143
all 24144
* 298 705
s 24146
= 169 24147
imp 24148 89
all 24149
imp 24150 89
* 1 24147
+ 24152 17
= 794 24153
imp 24154 89
all 24155
imp 24156 89
imp 24157 89
imp 24151 24158
imp 24159 89
= 7 24147
imp 24161 89
all 24162
imp 24163 89
+ 24152 5
= 794 24165
imp 24166 89
all 24167
imp 24168 89
imp 24169 89
imp 24164 24170
imp 24171 89
imp 24172 104
imp 24160 24173
all 24174
all 24175
= 921 477
imp 24177 89
all 24178
imp 24179 89
imp 24180 89
imp 475 24181
imp 24182 89
= 921 632
imp 24184 89
all 24185
imp 24186 89
imp 24187 89
imp 631 24188
imp 24189 89
imp 24190 104
imp 24183 24191
all 24192
all 24193
all 24194
spec 645 379 3396
spec 24195 127 24196
spec 24176 17 24197
spec 24145 1 24198
spec 24115 5 24199
imp 24086 24113
imp 1577 24201
imp 698 23554
all 24203
spec 24204 17 3396
spec 24202 1 24205
mp 1911 24206 3396
mp 24040 24207 3396
mp 22264 24200 24208
mp 22436 24209 3396
subst 24086 1 5 24210 3396
mp 24071 3396 24211
intro 24212
gen 24213
mp 24042 24059 24214
intro 24215
dne 24216
intro 24217
intro 24218
intro 24219
gen 24220
gen 24221
gen 24222
gen 24223
gen 24224
gen 24225
gen 24226
mp 828 24025 24227
intro 24228
= 51 741
imp 24230 89
all 24231
imp 24232 89
imp 24233 89
imp 739 24234
imp 24235 89
= 51 333
imp 24237 89
all 24238
imp 24239 89
imp 24240 89
imp 322 24241
imp 24242 89
= 51 764
imp 24244 89
all 24245
imp 24246 89
imp 24247 89
imp 762 24248
imp 24249 89
imp 24243 24250
imp 752 24251
all 24252
all 24253
imp 24236 89
imp 24254 24255
imp 24256 89
imp 24257 89
imp 24236 24258
imp 24259 89
imp 24260 89
all 24261
imp 24262 89
spec 785 51 3396
s 11184
= 733 24265
imp 24266 89
all 24267
imp 24268 89
* 1 24265
+ 24270 51
= 51 24271
imp 24272 89
all 24273
imp 24274 89
imp 24275 89
imp 24269 24276
imp 24277 89
* 168 51
s 24279
= 7 24280
imp 24281 89
all 24282
imp 24283 89
* 1 24280
+ 24285 5
= 51 24286
imp 24287 89
all 24288
imp 24289 89
imp 24290 89
imp 24284 24291
imp 24292 89
* 756 51
s 24294
= 755 24295
imp 24296 89
all 24297
imp 24298 89
* 1 24295
+ 24300 753
= 51 24301
imp 24302 89
all 24303
imp 24304 89
imp 24305 89
imp 24299 24306
imp 24307 89
imp 24293 24308
imp 752 24309
all 24310
all 24311
imp 24278 89
imp 24312 24313
imp 24314 89
imp 24315 89
imp 24278 24316
imp 24317 89
spec 24261 51 3396
+ 732 0
= 24320 24265
spec 24267 0 3396
= 24320 1
+ 51 51
= 1 24265
= 24265 1
= 1 24324
= 24324 1
+ 51 0
s 24329
= 24330 193
refl 24330
law 24332
subst 24331 24329 51 16772 24333
addS 51 0
law 24335
subst 24328 24330 732 24334 24336
refl 24324
law 24338
subst 24327 24324 732 24337 24339
= 24265 193
refl 24265
law 24342
subst 24341 11184 51 11342 24343
subst 24326 732 24324 24340 24344
subst 24325 24265 24324 24345 24343
+ 24324 0
add0 24324
law 24348
= 24320 7101
refl 24320
law 24351
subst 24350 732 24324 24340 24352
subst 24323 24347 24324 24349 24353
subst 24323 24324 24265 24346 24354
mp 24321 24322 24355
intro 24356
mp 24269 3396 24357
* 0 24265
+ 24359 51
= 51 24360
spec 24273 0 3396
= 1 24360
= 24360 1
+ 0 51
spec 3 51 3396
+ 1 51
= 24360 24367
= 24359 1
* 0 24324
spec 49 24324 3396
= 24359 48
refl 24359
law 24373
subst 24372 24265 24324 24345 24374
subst 24369 24370 0 24371 24375
refl 24360
law 24377
subst 24368 24359 0 24376 24378
subst 24364 24365 51 24366 24379
subst 24363 24360 51 24380 24378
mp 24361 24362 24381
intro 24382
mp 24275 24358 24383
intro 24384
mp 24278 3396 24385
imp 97 10726
imp 22621 24387
spec 22315 0 22316
spec 24388 5 24389
mp 752 24390 3396
spec 97 5 3396
mp 22588 24391 24392
mp 16937 22946 24393
intro 24394
dne 24395
intro 24396
intro 24397
gen 24398
gen 24399
mp 24312 3396 24400
mp 24278 24401 24385
intro 24402
mp 24315 24386 24403
intro 24404
mp 24318 24319 24405
intro 24406
mp 24263 24264 24407
intro 24408
mp 787 24229 24409
intro 24410
imp 378 283
imp 244 24412
all 24413
+ 379 17
+ 24415 1
= 24416 5
imp 24417 89
all 24418
imp 24419 89
imp 24420 89
imp 24414 24421
imp 24422 89
imp 24423 89
imp 244 24424
imp 24425 89
imp 24426 89
all 24427
+ 1771 1
= 24429 5
imp 24430 89
all 24431
imp 24432 89
imp 24433 89
imp 286 24434
imp 24435 89
imp 24436 89
imp 244 24437
imp 24438 89
imp 24439 89
all 24440
imp 24441 89
spec 296 113 3396
spec 24442 5 24443
imp 803 340
imp 1372 24445
all 24446
all 24447
imp 24448 89
imp 1425 24449
imp 24450 89
imp 24451 89
all 24452
imp 24453 89
imp 24454 89
all 24455
imp 24456 89
imp 714 665
imp 698 24458
all 24459
all 24460
imp 24461 89
all 24462
= 2052 5
imp 24464 89
all 24465
imp 24466 89
imp 15885 283
imp 244 24468
all 24469
imp 803 665
imp 1372 24471
all 24472
all 24473
imp 24474 89
all 24475
imp 24476 89
imp 10570 24477
imp 24470 24478
imp 244 24479
imp 23553 665
imp 526 24481
all 24482
all 24483
imp 24484 89
all 24485
imp 24486 89
imp 22834 24487
imp 286 24488
imp 244 24489
all 24490
= 1062 536
imp 24492 89
all 24493
imp 24494 89
imp 24495 89
imp 533 24496
imp 24497 89
imp 24498 665
imp 526 24499
all 24500
all 24501
imp 24502 89
all 24503
imp 24504 89
imp 22310 24505
imp 286 24506
imp 244 24507
all 24508
all 24509
spec 678 127 3396
spec 24510 112 24511
spec 24491 17 24512
spec 24480 1 24513
mp 244 24514 3396
mp 24414 24515 3396
= 2052 24415
imp 24517 89
all 24518
imp 24519 89
= 1131 1771
imp 24521 89
all 24522
imp 24523 89
imp 24433 10570
imp 24524 24525
= 2649 17
imp 24527 89
all 24528
imp 24529 89
imp 108 22834
imp 24530 24531
all 24532
spec 125 127 3396
spec 24533 19402 24534
spec 24526 1 24535
= 19402 19402
spec 24518 5 3396
refl 19402
law 24539
mp 24537 24538 24540
intro 24541
mp 24520 24536 24542
mp 24420 24543 3396
mp 24467 24516 24544
imp 23553 340
imp 996 24546
all 24547
all 24548
imp 24549 89
imp 16993 24550
imp 24551 89
imp 24552 89
all 24553
imp 24554 89
imp 24555 89
all 24556
imp 24557 89
= 577 23112
imp 24559 89
all 24560
imp 24561 89
* 1 23112
+ 24563 127
= 5 24564
imp 24565 89
all 24566
imp 24567 89
imp 24568 89
imp 24562 24569
imp 24570 89
= 127 23214
imp 24572 89
all 24573
imp 24574 89
imp 24575 89
imp 23212 24576
imp 24577 89
= 112 23214
imp 24579 89
all 24580
imp 24581 89
imp 24582 89
imp 23212 24583
imp 24584 89
imp 24578 24585
imp 1372 24586
all 24587
all 24588
imp 24589 89
imp 24571 24590
imp 24591 89
imp 24592 89
all 24593
imp 15885 431
imp 244 24595
all 24596
imp 10574 512
imp 244 24598
all 24599
* 844 127
s 24601
= 169 24602
imp 24603 89
all 24604
imp 24605 89
* 1 24602
+ 24607 17
= 5 24608
imp 24609 89
all 24610
imp 24611 89
imp 24612 89
imp 24606 24613
imp 24614 89
= 379 536
imp 24616 89
all 24617
imp 24618 89
imp 24619 89
imp 533 24620
imp 24621 89
imp 24622 550
imp 996 24623
all 24624
all 24625
imp 24626 89
imp 24615 24627
imp 24628 89
imp 24629 89
all 24630
imp 24631 89
imp 279 24632
imp 24600 24633
imp 508 24634
imp 279 383
imp 244 24636
all 24637
= 5 22429
imp 24639 89
all 24640
imp 24641 89
imp 24642 89
imp 22428 24643
imp 24644 89
= 527 707
imp 24646 89
all 24647
imp 24648 89
imp 24649 89
imp 704 24650
imp 24651 89
= 112 707
imp 24653 89
all 24654
imp 24655 89
imp 24656 89
imp 704 24657
imp 24658 89
imp 24652 24659
imp 526 24660
all 24661
all 24662
imp 24663 89
imp 24645 24664
imp 24665 89
imp 24666 89
all 24667
imp 24668 89
imp 378 24669
imp 24638 24670
imp 374 24671
all 24672
spec 566 1 3396
spec 565 5 24674
spec 24673 112 24675
spec 24635 17 24676
mp 240 24677 3396
mp 24597 24678 3396
= 24429 17
imp 24680 89
all 24681
imp 24682 89
= 113 1771
imp 24684 89
all 24685
imp 24686 89
= 128 16042
imp 24688 89
all 24689
imp 24690 89
+ 16042 1
= 24692 5
imp 24693 89
all 24694
imp 24695 89
imp 24696 650
imp 24691 24697
= 2052 17
imp 24699 89
all 24700
imp 24701 89
imp 108 24467
imp 24702 24703
all 24704
spec 125 17 3396
spec 24705 24415 24706
spec 24698 5 24707
+ 17 379
= 24709 24415
spec 24685 379 3396
+ 1 112
= 113 24712
spec 15 17 3396
spec 24713 379 24714
mp 24710 24711 24715
intro 24716
mp 24687 24708 24717
mp 24683 24718 3396
mp 117 24679 24719
= 2294 967
imp 24721 89
all 24722
imp 24723 89
+ 972 527
= 17 24725
imp 24726 89
all 24727
imp 24728 89
imp 24729 89
imp 24724 24730
imp 24731 89
imp 23576 340
imp 961 24733
all 24734
all 24735
imp 24736 89
imp 24732 24737
imp 24738 89
imp 24739 89
all 24740
imp 24741 89
imp 24742 89
all 24743
imp 24744 89
spec 24743 1 3396
imp 803 24585
imp 1372 24747
all 24748
all 24749
imp 24750 89
imp 24571 24751
imp 24752 89
spec 24553 17 3396
mp 24571 3396 3396
= 379 23485
imp 24756 89
all 24757
imp 24758 89
imp 24759 89
imp 23483 24760
imp 24761 89
= 127 23485
imp 24763 89
all 24764
imp 24765 89
imp 24766 89
imp 23483 24767
imp 24768 89
imp 24762 24769
imp 10359 24770
= 379 707
imp 24772 89
all 24773
imp 24774 89
imp 24775 89
imp 704 24776
imp 24777 89
imp 24652 24778
imp 961 24779
all 24780
spec 24781 5 3396
spec 24771 1 24782
mp 1372 24783 3396
* 298 794
s 24785
= 7 24786
imp 24787 89
all 24788
imp 24789 89
* 1 24786
+ 24791 5
= 921 24792
imp 24793 89
all 24794
imp 24795 89
imp 24796 89
imp 24790 24797
imp 24798 89
imp 24799 24762
imp 10359 24800
imp 23576 24652
imp 961 24802
all 24803
spec 24804 5 3396
spec 24801 1 24805
mp 1372 24806 3396
mp 803 24807 3396
mp 24578 24784 24808
intro 24809
intro 24810
gen 24811
gen 24812
mp 24750 24755 24813
intro 24814
mp 24753 24754 24815
intro 24816
mp 24555 24746 24817
intro 24818
intro 24819
mp 24589 3396 3396
intro 24821
intro 24822
mp 24591 3396 24823
intro 24824
dne 24825
mp 24589 24820 24826
intro 24827
intro 24755
intro 24829
mp 24591 3396 24830
intro 24831
dne 24832
mp 24571 24828 24833
intro 24834
mp 24592 24835 3396
mp 24745 3396 24836
intro 24837
gen 24838
mp 24594 24720 24839
intro 24840
dne 24841
mp 24558 3396 24842
intro 24843
gen 24844
mp 24463 24545 24845
intro 24846
dne 24847
intro 24848
mp 24420 3396 3396
intro 24850
intro 24851
mp 24422 3396 24852
intro 24853
dne 24854
mp 24420 24849 24855
intro 24856
mp 24414 3396 3396
intro 24858
intro 24859
mp 24422 3396 24860
intro 24861
dne 24862
mp 24414 24857 24863
intro 24864
mp 24423 3396 3396
intro 24866
intro 24867
mp 24425 3396 24868
intro 24869
dne 24870
mp 24423 24865 24871
intro 24872
mp 244 3396 3396
intro 24874
intro 24875
mp 24425 3396 24876
intro 24877
dne 24878
mp 244 24873 24879
intro 24880
mp 24426 24881 3396
mp 24457 3396 24882
intro 24883
gen 24884
mp 24428 24444 24885
intro 24886
dne 24887
gen 24888
gen 24889
gen 24890
gen 24891
mp 731 24411 24892
intro 24893
= 169 127
imp 24895 89
all 24896
imp 24897 89
imp 714 24585
imp 24898 24899
all 24900
all 24901
imp 24902 89
all 24903
imp 24904 89
imp 279 24905
all 24906
spec 24906 5 3396
spec 92 5 3396
mp 16942 24908 24909
intro 24910
= 169 576
imp 24912 89
all 24913
imp 24914 89
imp 24915 24899
all 24916
all 24917
imp 24918 89
all 24919
imp 24920 89
imp 438 24921
imp 24906 24922
all 24923
imp 752 666
all 24925
all 24926
imp 24927 89
all 24928
imp 24929 89
imp 22588 24930
ind 24906
= 0 333
imp 24933 89
all 24934
imp 24935 89
imp 24936 89
imp 322 24937
imp 24938 89
imp 23221 24939
imp 752 24940
all 24941
all 24942
spec 24928 0 3396
mp 24943 24944 24400
intro 24945
intro 24946
mp 24931 24932 24947
mp 279 3396 3396
= 169 578
imp 24950 89
all 24951
imp 24952 89
imp 803 550
imp 24953 24954
all 24955
all 24956
imp 24957 89
all 24958
imp 24959 89
imp 23492 89
all 24961
imp 714 89
all 24963
imp 24964 89
= 794 333
imp 24966 89
all 24967
imp 24968 89
imp 24969 89
imp 322 24970
imp 24971 89
imp 24972 89
all 24973
imp 24974 89
all 24975
spec 350 379 3396
spec 24976 127 24977
spec 24965 5 24978
imp 23553 24659
imp 848 24980
all 24981
all 24982
imp 24983 89
all 24984
imp 24985 89
* 576 379
s 24987
= 169 24988
imp 24989 89
all 24990
imp 24991 89
* 1 24988
+ 24993 17
= 5 24994
imp 24995 89
all 24996
imp 24997 89
imp 24998 89
imp 24992 24999
imp 25000 89
imp 24778 24659
imp 698 25002
all 25003
all 25004
imp 25005 89
imp 25001 25006
imp 25007 89
imp 25008 89
all 25009
= 59 527
imp 25011 89
all 25012
imp 25013 89
imp 15885 25014
imp 244 25015
all 25016
= 5 2282
imp 25018 89
all 25019
imp 25020 89
imp 25021 89
imp 2280 25022
imp 25023 89
= 527 796
imp 25025 89
all 25026
imp 25027 89
imp 25028 89
imp 793 25029
imp 25030 89
= 112 796
imp 25032 89
all 25033
imp 25034 89
imp 25035 89
imp 793 25036
imp 25037 89
imp 25031 25038
imp 1372 25039
all 25040
all 25041
imp 25042 89
imp 25024 25043
imp 25044 89
imp 25045 89
all 25046
imp 25047 89
imp 15885 25048
imp 25017 25049
imp 8835 25050
= 59 534
imp 25052 89
all 25053
imp 25054 89
imp 279 25055
imp 244 25056
all 25057
= 5 24064
imp 25059 89
all 25060
imp 25061 89
imp 25062 89
imp 24063 25063
imp 25064 89
= 534 23546
imp 25066 89
all 25067
imp 25068 89
imp 25069 89
imp 23544 25070
imp 25071 89
= 112 23546
imp 25073 89
all 25074
imp 25075 89
imp 25076 89
imp 23544 25077
imp 25078 89
imp 25072 25079
imp 526 25080
all 25081
all 25082
imp 25083 89
imp 25065 25084
imp 25085 89
imp 25086 89
all 25087
imp 25088 89
imp 10574 25089
imp 25058 25090
imp 3645 25091
all 25092
= 705 536
imp 25094 89
all 25095
imp 25096 89
imp 25097 89
imp 533 25098
imp 25099 89
imp 25100 550
imp 526 25101
all 25102
all 25103
imp 25104 89
imp 522 25105
imp 25106 89
imp 25107 89
all 25108
imp 25109 89
imp 279 25110
imp 515 25111
imp 508 25112
all 25113
all 25114
spec 566 5 3396
spec 25115 112 25116
spec 25093 17 25117
spec 25051 1 25118
mp 374 25119 3396
= 8 534
imp 25121 89
all 25122
imp 25123 89
imp 25124 25014
imp 244 25125
spec 25126 1 3396
mp 244 25127 3396
imp 24467 108
imp 15031 25129
spec 125 1 3396
spec 124 112 25131
spec 25130 379 25132
mp 378 25133 3396
mp 15338 25134 3396
mp 10574 25128 25135
intro 25136
intro 25137
gen 25138
mp 386 25120 25139
= 2649 127
imp 25141 89
all 25142
imp 25143 89
imp 22310 108
imp 23693 25145
spec 124 527 25131
spec 25146 112 25147
* 576 534
s 25149
= 7 25150
imp 25151 89
all 25152
imp 25153 89
* 1 25150
+ 25155 5
= 705 25156
imp 25157 89
all 25158
imp 25159 89
imp 25160 89
imp 25154 25161
imp 25162 89
= 8 705
imp 25164 89
all 25165
imp 25166 89
imp 25163 25167
= 8 794
imp 25169 89
all 25170
imp 25171 89
imp 803 25172
all 25173
= 8 921
imp 25175 89
all 25176
imp 25177 89
imp 24052 25178
all 25179
all 25180
spec 571 527 3396
spec 25181 379 25182
spec 25174 17 25183
spec 25168 1 25184
mp 23492 25185 3396
mp 25124 25148 25186
mp 25144 25187 3396
mp 378 25140 25188
imp 23576 25038
imp 17947 25190
all 25191
all 25192
imp 25193 89
all 25194
imp 25195 89
spec 25194 1 3396
= 5 379
imp 25198 89
= 680 534
imp 25200 89
all 25201
imp 25202 89
= 527 24165
imp 25204 89
all 25205
imp 25206 89
imp 25207 89
imp 24164 25208
imp 25209 89
= 127 24165
imp 25211 89
all 25212
imp 25213 89
imp 25214 89
imp 24164 25215
imp 25216 89
imp 25210 25217
imp 25203 25218
= 379 23546
imp 25220 89
all 25221
imp 25222 89
imp 25223 89
imp 23544 25224
imp 25225 89
imp 25072 25226
imp 996 25227
all 25228
spec 25229 5 3396
spec 25219 1 25230
mp 698 25231 3396
* 298 921
s 25233
= 7 25234
imp 25235 89
all 25236
imp 25237 89
* 1 25234
+ 25239 5
= 1062 25240
imp 25241 89
all 25242
imp 25243 89
imp 25244 89
imp 25238 25245
imp 25246 89
imp 25247 25210
imp 25203 25248
imp 23600 25072
imp 996 25250
all 25251
spec 25252 5 3396
spec 25249 1 25253
mp 698 25254 3396
mp 23553 25255 3396
mp 24778 25232 25256
intro 25257
spec 23695 379 23696
spec 23702 379 23703
mp 848 25260 3396
mp 15132 25259 25261
mp 25199 25262 3396
mp 698 25258 25263
mp 24659 3396 25264
intro 25265
* 6 705
s 25267
= 169 25268
imp 25269 89
all 25270
imp 25271 89
* 1 25268
+ 25273 17
= 127 25274
imp 25275 89
all 25276
imp 25277 89
imp 25278 89
imp 25272 25279
imp 25280 89
subst 11472 5 379 3396 11599
= 7 10850
imp 25283 89
all 25284
imp 25285 89
+ 10855 5
= 921 25287
imp 25288 89
all 25289
imp 25290 89
imp 25291 89
imp 25286 25292
imp 25293 89
= 7 10915
imp 25295 89
all 25296
imp 25297 89
+ 10920 5
= 127 25299
imp 25300 89
all 25301
imp 25302 89
imp 25303 89
imp 25298 25304
imp 25305 89
= 7 10900
imp 25307 89
all 25308
imp 25309 89
+ 10905 5
= 1062 25311
imp 25312 89
all 25313
imp 25314 89
imp 25315 89
imp 25310 25316
imp 25317 89
imp 25318 11252
imp 10913 25319
= 169 10951
imp 25321 89
all 25322
imp 25323 89
+ 10956 17
= 1183 25325
imp 25326 89
all 25327
imp 25328 89
imp 25329 89
imp 25324 25330
imp 25331 89
= 7 10951
imp 25333 89
all 25334
imp 25335 89
+ 10956 5
= 1183 25337
imp 25338 89
all 25339
imp 25340 89
imp 25341 89
imp 25336 25342
imp 25343 89
imp 25344 104
imp 25332 25345
all 25346
* 298 1183
s 25348
= 169 25349
imp 25350 89
all 25351
imp 25352 89
* 1 25349
+ 25354 17
= 1146 25355
imp 25356 89
all 25357
imp 25358 89
imp 25359 89
imp 25353 25360
imp 25361 89
= 7 25349
imp 25363 89
all 25364
imp 25365 89
+ 25354 5
= 1146 25367
imp 25368 89
all 25369
imp 25370 89
imp 25371 89
imp 25366 25372
imp 25373 89
imp 25374 104
imp 25362 25375
all 25376
all 25377
= 1175 477
imp 25379 89
all 25380
imp 25381 89
imp 25382 89
imp 475 25383
imp 25384 89
= 1175 632
imp 25386 89
all 25387
imp 25388 89
imp 25389 89
imp 631 25390
imp 25391 89
imp 25392 104
imp 25385 25393
all 25394
all 25395
all 25396
spec 645 794 3396
spec 25397 705 25398
spec 25378 379 25399
spec 25347 112 25400
spec 25320 1 25401
mp 10863 25402 3396
mp 25294 25403 3396
subst 25306 112 1 25404 3396
intro 25405
* 6 921
s 25407
= 169 25408
imp 25409 89
all 25410
imp 25411 89
* 1 25408
+ 25413 17
= 1062 25414
imp 25415 89
all 25416
imp 25417 89
imp 25418 89
imp 25412 25419
imp 25420 89
subst 21709 379 5 25282 21745
subst 25421 5 379 25422 3396
mp 25294 25406 25423
subst 25281 379 5 25282 25424
mp 24659 3396 25425
intro 25426
mp 25199 25266 25427
intro 25428
dne 25429
intro 25430
intro 25431
gen 25432
gen 25433
mp 24983 25197 25434
intro 25435
intro 25436
mp 25005 3396 3396
intro 25438
intro 25439
mp 25007 3396 25440
intro 25441
dne 25442
mp 25005 25437 25443
intro 25444
mp 25001 3396 3396
intro 25446
intro 25447
mp 25007 3396 25448
intro 25449
dne 25450
mp 25001 25445 25451
intro 25452
mp 25008 25453 3396
mp 25196 3396 25454
intro 25455
gen 25456
mp 25010 25189 25457
intro 25458
dne 25459
mp 24986 3396 25460
intro 25461
gen 25462
mp 24962 24979 25463
intro 25464
dne 25465
mp 24960 3396 25466
intro 25467
gen 25468
mp 24904 24949 25469
intro 25470
dne 25471
intro 25472
= 25 168
imp 25474 89
all 25475
imp 25476 89
imp 186 108
imp 25477 25478
spec 124 193 25131
spec 25479 17 25480
spec 102 1 3396
mp 102 25481 25482
mp 438 25483 3396
mp 279 25473 25484
intro 25485
intro 25486
gen 25487
mp 24924 24948 25488
mp 24907 24911 25489
intro 25490
intro 25491
intro 25492
gen 25493
gen 25494
gen 25495
gen 25496
mp 679 24894 25497
intro 25498
+ 485 5
= 25500 379
imp 25501 89
all 25502
imp 25503 89
imp 25504 89
imp 631 25505
imp 25506 89
+ 485 17
= 25508 379
imp 25509 89
all 25510
imp 25511 89
imp 25512 89
imp 475 25513
imp 25514 89
= 680 24988
imp 25516 89
all 25517
imp 25518 89
* 24988 1
+ 25520 112
= 25521 527
imp 25522 89
all 25523
imp 25524 89
imp 25525 89
imp 25519 25526
imp 25527 89
= 7 24988
imp 25529 89
all 25530
imp 25531 89
+ 25520 5
= 25533 527
imp 25534 89
all 25535
imp 25536 89
imp 25537 89
imp 25532 25538
imp 25539 89
imp 25540 2550
imp 25528 25541
* 2276 1
+ 25543 17
= 25544 534
imp 25545 89
all 25546
imp 25547 89
imp 25548 89
imp 2280 25549
imp 25550 89
= 7 2276
imp 25552 89
all 25553
imp 25554 89
+ 25543 5
= 25556 534
imp 25557 89
all 25558
imp 25559 89
imp 25560 89
imp 25555 25561
imp 25562 89
imp 25563 104
imp 25551 25564
all 25565
= 602 705
imp 25567 89
all 25568
imp 25569 89
imp 25570 89
imp 601 25571
imp 25572 89
= 304 705
imp 25574 89
all 25575
imp 25576 89
imp 25577 89
imp 302 25578
imp 25579 89
imp 25580 104
imp 25573 25581
all 25582
all 25583
spec 621 127 3396
spec 25584 317 25585
spec 25566 5 25586
spec 25542 1 25587
+ 24993 5
= 527 25589
imp 25590 89
all 25591
imp 25592 89
imp 25593 89
imp 25532 25594
imp 25595 89
imp 25596 25540
* 529 1
+ 25598 5
= 25599 534
imp 25600 89
all 25601
imp 25602 89
imp 25603 89
imp 533 25604
imp 25605 89
imp 543 25606
all 25607
= 705 333
imp 25609 89
all 25610
imp 25611 89
imp 25612 89
imp 322 25613
imp 25614 89
= 324 705
imp 25616 89
all 25617
imp 25618 89
imp 25619 89
imp 322 25620
imp 25621 89
imp 25615 25622
all 25623
all 25624
spec 626 127 3396
spec 25625 112 25626
spec 25608 17 25627
spec 25597 5 25628
mp 484 25629 3396
mp 25515 25588 25630
spec 25597 1 25628
mp 639 25632 3396
mp 25507 25631 25633
intro 25634
intro 25635
gen 25636
gen 25637
gen 25638
gen 25639
gen 25640
mp 646 25499 25641
intro 25642
mp 322 3396 3396
intro 25644
intro 25645
mp 339 3396 25646
intro 25647
dne 25648
mp 322 3396 25649
mp 337 3396 3396
intro 25651
intro 25652
mp 339 3396 25653
intro 25654
dne 25655
spec 25510 1 3396
* 443 5
+ 25658 17
= 25659 1
subst 10692 127 333 3396 10694
= 25659 42
= 485 476
spec 66 318 3396
spec 25663 1 25664
refl 324
law 25666
subst 25662 323 332 25665 25667
subst 25660 333 127 25661 25668
mp 325 25657 25669
intro 25670
mp 25512 3396 25671
intro 25672
gen 25673
mp 336 25656 25674
intro 25675
dne 25676
mp 328 25650 25677
intro 25678
intro 25679
gen 25680
gen 25681
gen 25682
gen 25683
mp 627 25643 25684
intro 25685
imp 588 89
all 25687
+ 583 17
= 584 25689
= 10680 24712
imp 25691 10325
spec 10686 17 10687
spec 25692 583 25693
+ 19245 127
= 25695 1
+ 18124 112
+ 19245 112
= 25697 25698
imp 279 2550
imp 121 25700
spec 214 5 3396
spec 25701 1 25702
= 680 578
imp 25704 89
all 25705
imp 25706 89
+ 1376 112
= 25708 527
+ 18124 127
= 25710 527
imp 25711 204
imp 25709 25712
imp 15403 25713
+ 1000 127
= 25715 534
+ 19570 379
= 25717 534
imp 25718 204
imp 25716 25719
imp 15540 25720
all 25721
= 2294 930
imp 25723 89
all 25724
imp 25725 89
+ 966 379
= 25727 705
+ 19485 17
= 25729 705
imp 25730 204
imp 25728 25731
imp 25726 25732
all 25733
all 25734
+ 931 112
= 25736 794
* 930 1
+ 25738 17
= 25739 794
imp 25740 204
imp 25737 25741
imp 16397 25742
all 25743
all 25744
all 25745
all 10615
spec 596 379 3396
spec 25747 127 25748
spec 25746 17 25749
spec 25735 112 25750
spec 25722 1 25751
spec 25714 5 25752
mp 25707 25753 3396
mp 588 25754 3396
mp 585 25755 3396
mp 108 25703 25756
= 25695 527
= 25697 527
imp 25759 279
imp 25758 25760
imp 16040 25761
+ 1000 379
= 25763 534
+ 19570 127
= 25765 534
imp 25766 204
imp 25764 25767
imp 16170 25768
all 25769
+ 966 527
= 25771 705
imp 25772 25731
imp 16294 25773
all 25774
all 25775
spec 25746 112 25749
spec 25776 17 25777
spec 25770 5 25778
spec 25762 1 25779
mp 582 25780 3396
mp 585 25781 3396
mp 588 25782 3396
mp 204 25757 25783
subst 11472 5 1 25784 11599
subst 10476 1 5 25785 10485
refl 25689
law 25787
subst 25699 5 1 25786 25788
= 1 25708
refl 587
law 25791
subst 25790 587 379 3396 25792
subst 9305 587 25689 25789 25793
subst 25696 379 25689 25794 3396
mp 25690 25694 25795
mp 10300 3396 25796
intro 25797
gen 25798
mp 25688 3396 25799
intro 25800
dne 25801
mp 37 3396 25802
intro 25803
gen 25804
mp 605 3396 25805
intro 25806
dne 25807
intro 25808
mp 613 3396 3396
intro 25810
intro 25811
mp 615 3396 25812
intro 25813
dne 25814
mp 613 25809 25815
intro 25816
mp 302 3396 3396
intro 25818
intro 25819
mp 615 3396 25820
intro 25821
dne 25822
mp 302 25817 25823
intro 25824
mp 616 25825 3396
intro 25826
mp 606 3396 3396
intro 25828
intro 25829
mp 608 3396 25830
intro 25831
dne 25832
mp 606 25827 25833
intro 25834
mp 601 3396 3396
intro 25836
intro 25837
mp 608 3396 25838
intro 25839
dne 25840
mp 601 25835 25841
intro 25842
mp 609 25843 3396
intro 25844
intro 25845
gen 25846
gen 25847
gen 25848
gen 25849
mp 622 25686 25850
intro 25851
s 25695
+ 25853 1
= 25854 25695
imp 25855 89
all 25856
imp 25857 89
spec 181 584 3396
+ 25708 1
= 25860 25695
imp 25861 89
all 25862
imp 25863 89
= 25854 25708
imp 25865 89
all 25866
imp 25867 89
+ 19248 379
s 25869
+ 25870 1
+ 19244 127
= 25871 25872
imp 25873 89
all 25874
imp 25875 89
+ 25872 1
= 25877 5
imp 25878 89
all 25879
imp 25880 89
= 25871 5
imp 25882 89
all 25883
imp 25884 89
imp 25881 25885
imp 25876 25886
* 965 127
+ 25888 527
s 25889
+ 25890 1
= 25891 17
imp 25892 89
all 25893
imp 25894 89
= 25891 5
imp 25896 89
all 25897
imp 25898 89
imp 108 25899
imp 25895 25900
all 25901
s 584
spec 125 25903 3396
spec 25902 587 25904
spec 25887 584 25905
+ 19245 578
+ 25907 1
= 25908 25708
imp 25909 89
all 25910
imp 25911 89
= 25854 25907
imp 25913 89
all 25914
imp 25915 89
+ 19248 844
= 25871 25917
imp 25918 89
all 25919
imp 25920 89
+ 25917 1
= 25922 5
imp 25923 89
all 25924
imp 25925 89
imp 25926 25885
imp 25921 25927
+ 583 576
spec 25902 25929 25904
spec 25928 587 25930
+ 19245 576
+ 25932 1
= 25933 25907
imp 25934 89
all 25935
imp 25936 89
= 25854 25932
imp 25938 89
all 25939
imp 25940 89
+ 19248 578
= 25871 25942
imp 25943 89
all 25944
imp 25945 89
+ 25942 1
= 25947 5
imp 25948 89
all 25949
imp 25950 89
imp 25951 25885
imp 25946 25952
+ 583 298
spec 25902 25954 25904
spec 25953 25929 25955
= 25903 25954
= 25853 1
imp 25958 25885
spec 110 25903 3396
spec 25959 25954 25960
= 1 25932
addS 583 112
law 25963
refl 25954
law 25965
subst 25962 25954 25903 25964 25966
mp 25957 25961 25967
mp 25941 25956 25968
+ 19245 1
= 25970 19245
imp 25971 89
all 25972
imp 25973 89
+ 19248 1
= 25975 19248
imp 25976 89
all 25977
imp 25978 89
+ 19248 5
= 25947 25980
imp 25981 89
all 25982
imp 25983 89
imp 10754 25984
imp 25979 25985
+ 25888 1
= 25987 25888
imp 25988 89
all 25989
imp 25990 89
+ 25888 17
+ 25992 1
+ 25888 5
= 25993 25994
imp 25995 89
all 25996
imp 25997 89
imp 108 25998
imp 25991 25999
all 26000
+ 23867 1
= 26002 112
imp 26003 89
all 26004
imp 26005 89
+ 23867 17
+ 26007 1
= 26008 135
imp 26009 89
all 26010
imp 26011 89
imp 108 26012
imp 26006 26013
all 26014
all 26015
spec 144 583 3396
spec 26016 583 26017
spec 26001 298 26018
spec 25986 576 26019
spec 92 583 3396
mp 25974 26020 26021
mp 582 26022 3396
mp 25937 25969 26023
mp 25916 25931 26024
+ 1376 1
= 26026 25708
imp 26027 89
all 26028
imp 26029 89
= 25908 1376
imp 26031 89
all 26032
imp 26033 89
= 25922 19244
imp 26035 89
all 26036
imp 26037 89
+ 19244 1
= 26039 5
imp 26040 89
all 26041
imp 26042 89
imp 26043 25926
imp 26038 26044
+ 25888 965
+ 26046 1
= 26047 17
imp 26048 89
all 26049
imp 26050 89
= 26047 5
imp 26052 89
all 26053
imp 26054 89
imp 108 26055
imp 26051 26056
all 26057
spec 125 25929 3396
spec 26058 586 26059
spec 26045 587 26060
* 578 168
+ 26062 1
= 26063 1376
imp 26064 89
all 26065
imp 26066 89
= 25908 26062
imp 26068 89
all 26069
imp 26070 89
* 844 298
= 25922 26072
imp 26073 89
all 26074
imp 26075 89
+ 26072 1
= 26077 5
imp 26078 89
all 26079
imp 26080 89
imp 26081 25926
imp 26076 26082
* 576 6
spec 26058 26084 26059
spec 26083 586 26085
= 25929 26084
= 25907 1
imp 26088 25926
spec 110 25929 3396
spec 26089 26084 26090
= 1 26062
mulS 576 5
law 26093
refl 26084
law 26095
subst 26092 26084 25929 26094 26096
mp 26087 26091 26097
mp 26071 26086 26098
= 26077 1000
imp 26100 89
all 26101
imp 26102 89
imp 10726 26103
imp 22473 26104
= 1124 965
imp 26106 89
all 26107
imp 26108 89
+ 18127 1
= 26110 966
imp 26111 89
all 26112
imp 26113 89
imp 108 26114
imp 26109 26115
all 26116
* 930 17
+ 26118 1
= 26119 148
imp 26120 89
all 26121
imp 26122 89
imp 108 26123
imp 15606 26124
all 26125
all 26126
spec 157 576 3396
spec 26127 576 26128
spec 26117 6 26129
spec 26105 1 26130
mp 22469 26131 22507
mp 186 26132 3396
mp 26067 26099 26133
mp 26034 26061 26134
= 587 587
spec 26028 17 3396
mp 26136 26137 25792
intro 26138
mp 26030 26135 26139
mp 25912 26025 26140
mp 25868 25906 26141
= 587 584
= 25708 1
imp 26144 25881
spec 110 587 3396
spec 26145 584 26146
= 1 25695
refl 584
law 26149
subst 26148 584 379 3396 26150
subst 26144 379 584 26151 3396
mp 26143 26147 26152
mp 25864 26142 26153
mp 25858 25859 26154
intro 26155
mp 186 26156 22575
intro 26157
dne 26158
intro 26159
intro 26160
intro 26161
gen 26162
gen 26163
gen 26164
gen 26165
gen 26166
gen 26167
mp 597 25852 26168
intro 26169
imp 10476 89
spec 210 1 3396
spec 209 5 26172
imp 287 279
spec 206 5 3396
spec 26174 1 26175
mp 200 26176 3396
mp 204 26173 26177
imp 2550 121
spec 110 5 3396
spec 26179 1 26180
subst 10476 1 5 3396 10485
mp 104 26181 26182
mp 108 3396 26183
intro 26184
mp 26171 26178 26185
intro 26186
gen 26187
gen 26188
mp 575 26170 26189
intro 26190
+ 5 332
= 26192 127
spec 15029 332 3396
* 5 443
+ 17 26195
= 26196 1
= 25 42
spec 15 5 3396
spec 26198 332 26199
subst 26197 333 127 25661 26200
mp 26193 26194 26201
intro 26202
mp 15031 3396 26203
intro 26204
gen 26205
mp 336 25656 26206
intro 26207
dne 26208
intro 26209
gen 26210
gen 26211
gen 26212
gen 26213
mp 572 26191 26214
intro 26215
s 10639
* 26217 1
* 24988 17
s 26219
= 26218 26220
imp 26221 89
all 26222
imp 26223 89
imp 2567 26224
all 26225
imp 26226 89
all 26227
imp 204 383
imp 244 26229
all 26230
* 6 527
s 26232
* 26233 1
* 23479 17
s 26235
= 26234 26236
imp 26237 89
all 26238
imp 26239 89
imp 438 26240
all 26241
imp 26242 89
all 26243
imp 26244 89
imp 26231 26245
imp 374 26246
spec 457 17 3396
spec 26247 5 26248
mp 508 26249 3396
mp 515 26250 3396
+ 24993 112
= 5 26252
imp 26253 89
all 26254
imp 26255 89
imp 26256 89
imp 25519 26257
imp 26258 89
imp 714 24659
imp 698 26260
all 26261
all 26262
imp 26263 89
imp 26259 26264
imp 26265 89
imp 26266 89
all 26267
imp 26268 89
s 25658
* 442 379
+ 26271 17
* 26270 26272
+ 379 26273
= 26274 477
imp 26275 89
all 26276
imp 26277 89
imp 26278 89
imp 475 26279
imp 26280 89
* 2276 112
s 26282
* 2275 534
+ 26284 127
* 26283 26285
+ 534 26286
= 26287 536
imp 26288 89
all 26289
imp 26290 89
imp 26291 89
imp 533 26292
imp 26293 89
imp 543 26294
imp 526 26295
all 26296
all 26297
imp 26298 89
imp 26281 26299
imp 26300 89
s 323
* 317 127
+ 26303 5
* 26302 26304
+ 127 26305
spec 26267 26306 3396
= 25 442
imp 26308 89
all 26309
imp 26310 89
imp 121 23701
spec 175 5 3396
spec 26312 317 26313
= 128 442
imp 26315 89
all 26316
imp 26317 89
imp 24467 121
imp 10562 26319
= 128 17
imp 26321 89
all 26322
imp 26323 89
imp 108 650
imp 26324 26325
all 26326
spec 125 5 3396
spec 26327 112 26328
spec 26320 317 26329
mp 14998 26330 3396
+ 23384 1
= 26332 442
imp 26333 89
all 26334
imp 26335 89
= 128 23384
imp 26337 89
all 26338
imp 26339 89
* 51 379
= 2052 26341
imp 26342 89
all 26343
imp 26344 89
+ 26341 1
= 26346 5
imp 26347 89
all 26348
imp 26349 89
imp 26350 24467
imp 26345 26351
= 1131 17
imp 26353 89
all 26354
imp 26355 89
imp 108 10570
imp 26356 26357
all 26358
spec 125 112 3396
spec 26359 19270 26360
spec 26352 317 26361
= 112 19270
imp 11252 24467
spec 110 112 3396
spec 26364 19270 26365
= 1 23384
spec 56 112 3396
refl 19270
law 26369
subst 26367 19270 112 26368 26370
mp 26363 26366 26371
mp 26340 26362 26372
= 26346 583
imp 26374 89
all 26375
imp 26376 89
imp 24467 26377
imp 10519 26378
= 231 578
imp 26380 89
all 26381
imp 26382 89
+ 19267 1
= 26384 1376
imp 26385 89
all 26386
imp 26387 89
imp 108 26388
imp 26383 26389
all 26390
= 26384 148
imp 26392 89
all 26393
imp 26394 89
imp 108 26395
imp 508 26396
all 26397
all 26398
spec 157 51 3396
spec 26399 168 26400
spec 26391 112 26401
spec 26379 112 26402
mp 10515 26403 17998
spec 92 112 3396
mp 16564 26404 26405
mp 26336 26373 26406
mp 26318 26331 26407
mp 26311 26314 26408
mp 475 3396 26409
* 1 26304
+ 26411 127
* 26412 318
+ 26413 5
= 26306 26414
spec 26276 26412 3396
s 485
* 26417 26272
+ 379 26418
* 1 26272
+ 26420 379
* 26421 443
+ 26422 17
= 26419 26423
s 25520
* 24987 527
+ 26426 5
* 26425 26427
+ 527 26428
* 1 26427
+ 26430 527
* 26431 24988
+ 26432 5
= 26429 26433
all 26434
s 25543
* 2275 17
+ 26437 5
* 26436 26438
+ 17 26439
* 1 26438
+ 26441 17
* 26442 2276
+ 26443 5
= 26440 26444
all 26445
all 26446
spec 470 317 3396
spec 26447 127 26448
spec 26435 5 26449
spec 26424 1 26450
mp 26415 26416 26451
intro 26452
mp 26278 26410 26453
intro 26454
mp 26281 3396 26455
= 25598 26286
imp 26457 89
all 26458
imp 26459 89
* 24027 1
= 26461 5
imp 26462 89
all 26463
imp 26464 89
+ 705 5
= 26466 24064
imp 26467 89
all 26468
imp 26469 89
imp 26470 89
imp 24063 26471
imp 26472 89
imp 26465 26473
imp 24071 26474
+ 26426 112
* 26220 26476
= 169 24073
imp 26478 89
all 26479
imp 26480 89
+ 24078 17
= 794 26482
imp 26483 89
all 26484
imp 26485 89
imp 26486 89
imp 26481 26487
imp 26488 89
* 24073 1
= 26490 5
imp 26491 89
all 26492
imp 26493 89
+ 794 5
= 26495 26482
imp 26496 89
all 26497
imp 26498 89
imp 26499 89
imp 26481 26500
imp 26501 89
imp 26494 26502
imp 26489 26503
all 26504
= 169 24786
imp 26506 89
all 26507
imp 26508 89
+ 24791 17
= 921 26510
imp 26511 89
all 26512
imp 26513 89
imp 26514 89
imp 26509 26515
imp 26516 89
* 24786 1
= 26518 5
imp 26519 89
all 26520
imp 26521 89
+ 921 5
= 26523 26510
imp 26524 89
all 26525
imp 26526 89
imp 26527 89
imp 26509 26528
imp 26529 89
imp 26522 26530
imp 26517 26531
all 26532
all 26533
= 1062 477
imp 26535 89
all 26536
imp 26537 89
imp 26538 89
imp 475 26539
imp 26540 89
+ 1062 5
= 26542 477
imp 26543 89
all 26544
imp 26545 89
imp 26546 89
imp 475 26547
imp 26548 89
imp 489 26549
imp 26541 26550
all 26551
all 26552
all 26553
spec 503 527 3396
spec 26554 379 26555
spec 26534 5 26556
spec 26505 1 26557
spec 26475 26477 26558
mp 543 26559 3396
= 25598 26283
imp 26561 89
all 26562
imp 26563 89
* 10865 127
s 26565
= 26461 26566
imp 26567 89
all 26568
imp 26569 89
* 26566 5
= 26461 26571
imp 26572 89
all 26573
imp 26574 89
imp 26570 26575
= 26490 17
imp 26577 89
all 26578
imp 26579 89
= 26490 69
imp 26581 89
all 26582
imp 26583 89
imp 26580 26584
all 26585
spec 264 26217 3396
spec 26586 26220 26587
spec 26576 26476 26588
* 6 534
s 26590
* 26591 1
= 26592 26566
imp 26593 89
all 26594
imp 26595 89
imp 10319 26596
spec 26597 5 3396
mp 526 26598 3396
mp 26564 26589 26599
mp 26460 26560 26600
intro 26601
intro 26602
gen 26603
gen 26604
mp 26298 26456 26605
intro 26606
mp 26301 26307 26607
intro 26608
mp 26269 3396 26609
intro 26610
gen 26611
mp 26228 26251 26612
intro 26613
dne 26614
intro 26615
intro 26616
intro 26617
gen 26618
gen 26619
gen 26620
gen 26621
mp 567 26216 26622
intro 26623
mp 475 3396 3396
intro 26625
intro 26626
mp 483 3396 26627
intro 26628
dne 26629
mp 475 3396 26630
mp 481 3396 3396
intro 26632
intro 26633
mp 483 3396 26634
intro 26635
dne 26636
= 2793 26252
imp 26638 89
all 26639
imp 26640 89
= 25520 17
imp 26642 89
all 26643
+ 2281 127
= 1467 26645
imp 26646 89
all 26647
imp 26648 89
* 8 24988
+ 26650 112
= 2793 26651
spec 26647 8 3396
* 18 2276
+ 26654 127
= 24712 26655
* 5 24988
+ 26657 112
subst 8664 527 26658 3396 9229
* 17 2276
+ 26660 127
+ 26661 1
= 26662 26655
* 2276 5
= 1 26664
refl 25520
law 26666
subst 26665 25520 17 3396 26667
subst 10227 17 25520 26668 10229
+ 26661 26664
= 26670 1
+ 6115 112
+ 13659 26672
+ 5 26673
+ 10755 26674
+ 13738 26675
+ 1 26676
= 1 26655
= 26655 1
+ 13659 6115
+ 5 26680
+ 10755 26681
+ 13738 26682
+ 1 26683
+ 26684 112
+ 19852 6097
+ 17 26686
+ 12822 26687
+ 21042 26688
+ 5 26689
+ 26690 127
= 26691 1
+ 26683 112
+ 1 26693
+ 26689 127
+ 5 26695
= 26696 8
= 26695 1
+ 26682 112
+ 13738 26699
+ 26688 127
+ 21042 26701
+ 21042 1
= 26702 26703
= 26701 1
+ 26681 112
+ 10755 26706
+ 26687 127
+ 12822 26708
+ 12822 1
= 26709 26710
= 26708 1
+ 26680 112
+ 5 26713
+ 26686 127
+ 17 26715
= 26716 25
+ 26686 1
+ 6097 1
+ 19852 26719
= 26718 26720
+ 19987 5
+ 26722 1
+ 19987 8
= 26723 26724
all 26725
spec 23 13659 3396
spec 26726 6115 26727
spec 26721 112 26728
refl 26714
law 26730
subst 26717 26713 26673 26729 26731
+ 26687 1
+ 17 26718
= 26733 26734
+ 112 8
= 159 26736
all 26737
spec 23 5 3396
spec 26738 26680 26739
spec 26735 112 26740
subst 26712 26714 26674 26732 26741
refl 26707
law 26743
subst 26711 26706 26674 26742 26744
+ 26688 1
+ 12822 26733
= 26746 26747
+ 6325 5
+ 26749 1
+ 6325 8
= 26750 26751
all 26752
spec 23 10755 3396
spec 26753 26681 26754
spec 26748 112 26755
subst 26705 26707 26675 26745 26756
refl 26700
law 26758
subst 26704 26699 26675 26757 26759
+ 26689 1
+ 21042 26746
= 26761 26762
+ 21049 5
+ 26764 1
+ 21049 8
= 26765 26766
all 26767
spec 23 13738 3396
spec 26768 26682 26769
spec 26763 112 26770
subst 26698 26700 26676 26760 26771
refl 26694
law 26773
subst 26697 26693 26676 26772 26774
+ 26690 1
+ 5 26761
= 26776 26777
spec 23 1 3396
spec 22 26683 26779
spec 26778 112 26780
subst 26692 26694 26677 26775 26781
= 26655 10680
= 26654 1
+ 13658 379
+ 51 26785
* 13 26786
+ 5 17
+ 19827 527
+ 51 26789
* 26788 26790
= 26791 1
+ 13738 10755
+ 1 26793
+ 26794 26681
+ 21042 12822
+ 5 26796
+ 26797 26687
= 26798 1
+ 26793 26681
+ 1 26800
+ 26796 26687
+ 5 26802
= 26803 8
+ 26796 1
+ 21042 26710
= 26805 26806
spec 26768 10755 26769
spec 26807 26681 26808
refl 26801
law 26810
subst 26804 26800 26683 26809 26811
+ 26797 1
+ 5 26805
= 26813 26814
spec 22 26793 26779
spec 26815 26681 26816
subst 26799 26801 26684 26812 26817
* 1 26786
* 5 26786
+ 26819 26820
* 5 26790
* 17 26790
+ 26822 26823
= 26824 1
+ 26794 26820
+ 26797 26823
= 26827 26813
= 26823 1
* 5 26785
+ 17234 26830
* 17 51
* 17 26789
+ 26832 26833
= 26834 1
+ 5 26830
+ 17 26833
= 26837 25
+ 19827 1
* 17 26839
+ 19852 70
= 26840 26841
spec 20990 13658 20991
spec 26842 379 26843
refl 26836
law 26845
subst 26838 26830 26680 26844 26846
+ 1 26833
= 26834 26848
spec 53 5 3396
refl 26831
law 26851
subst 26849 17234 5 26850 26852
subst 26835 26836 26681 26847 26853
* 17 231
+ 26832 70
= 26855 26856
spec 20990 51 20991
spec 26857 26785 26858
subst 26829 26831 26681 26854 26859
refl 26826
law 26861
subst 26828 26820 26681 26860 26862
+ 1 26823
= 26824 26864
= 26822 1
* 1 26785
+ 52 26867
* 5 26789
+ 17234 26869
= 26870 1
+ 1 26867
+ 5 26869
= 26873 8
* 5 26839
+ 21042 59
= 26875 26876
spec 74 1 3396
spec 73 13658 26878
spec 26877 379 26879
refl 26872
law 26881
subst 26874 26867 26793 26880 26882
+ 1 26869
= 26870 26884
refl 26868
law 26886
subst 26885 52 1 17237 26887
subst 26871 26872 26794 26883 26888
* 5 231
+ 17234 59
= 26890 26891
spec 73 51 26878
spec 26892 26785 26893
subst 26866 26868 26794 26889 26894
refl 26821
law 26896
subst 26865 26819 26794 26895 26897
subst 26825 26826 26795 26863 26898
* 26788 1
+ 59 70
= 26900 26901
spec 80 1 3396
spec 79 5 26903
spec 26902 26786 26904
subst 26792 26821 26795 26899 26905
subst 26792 26795 26684 26818 26906
* 13 24988
* 26788 2276
= 26909 26900
= 2276 1
+ 26785 51
+ 26789 51
= 26913 1
+ 13658 19069
+ 19827 231
+ 51 26839
= 26916 26917
+ 9206 8
+ 9206 1
+ 5 26920
= 26919 26921
all 26922
spec 34 13658 3396
spec 26923 51 26924
spec 26918 379 26925
+ 13658 19098
+ 19827 18965
= 26928 26839
refl 26927
law 26930
subst 26929 19098 19069 19099 26931
+ 26789 1
+ 19827 1131
= 26933 26934
+ 9206 5
+ 26936 1
= 26937 26919
all 26938
spec 23 13658 3396
spec 26939 379 26940
spec 26935 51 26941
subst 26914 26927 26915 26932 26942
subst 26914 26915 26786 26926 26943
s 26785
= 1 26913
+ 26785 0
s 26947
+ 26789 0
s 26949
= 26950 193
add0 26785
law 26952
refl 26948
law 26954
subst 26951 26947 26785 26953 26955
addS 26785 0
law 26957
subst 26914 26948 26945 26956 26958
refl 26912
law 26960
subst 26946 26912 26945 26959 26961
= 2276 193
= 2275 1
+ 51 127
* 26965 379
* 19069 527
= 26967 1
+ 379 13658
spec 14727 13658 14728
+ 26341 13658
+ 2230 19827
+ 1 19827
= 26972 26973
spec 56 379 3396
refl 26971
law 26976
subst 26974 26341 379 26975 26977
= 20997 20999
spec 19331 127 19332
spec 26979 379 26980
subst 26968 26971 26969 26978 26981
subst 26968 26969 26785 26970 26982
= 2275 17333
= 578 1
+ 127 51
spec 21448 51 21449
= 1 19098
= 19098 1
s 17061
= 19103 193
add0 127
law 26992
refl 26990
law 26994
subst 26991 17061 127 26993 26995
addS 127 0
law 26997
subst 26989 26990 576 26996 26998
refl 26986
law 27000
subst 26988 26986 576 26999 27001
subst 26985 26986 26965 26987 27002
refl 24987
law 27004
subst 26984 576 26965 27003 27005
subst 26964 26966 26785 26983 27006
refl 24988
law 27008
subst 26963 24987 26785 27007 27009
subst 26911 26945 26912 26962 27010
subst 26911 26912 26786 26944 27011
refl 26908
law 27013
subst 26910 24988 26786 27012 27014
= 26654 2281
spec 26198 1 26199
refl 26650
law 27018
subst 27016 8 13 27017 27019
subst 26784 26908 26787 27015 27020
subst 26784 26787 26684 26907 27021
refl 26651
law 27023
subst 26783 26650 26684 27022 27024
subst 26679 26685 26677 26782 27025
subst 26678 26651 26677 27026 27024
+ 26674 26794
+ 6097 127
+ 19852 27029
+ 17 27030
+ 27031 26797
= 27032 1
+ 10755 26673
+ 13738 27034
+ 1 27035
+ 5 27036
+ 12822 27030
+ 21042 27038
+ 5 27039
+ 17 27040
= 27041 1
+ 5 27035
+ 1 27043
+ 17 27039
+ 5 27045
= 27046 8
= 27045 1
+ 5 27034
+ 13738 27049
+ 17 27038
+ 21042 27051
= 27052 26703
+ 17 26710
+ 12822 25
= 27054 27055
+ 5 113
= 26736 27057
all 27058
spec 34 5 3396
spec 27059 10755 27060
spec 27056 26673 27061
refl 27050
law 27063
subst 27053 27049 26675 27062 27064
+ 17 26703
+ 21042 25
= 27066 27067
spec 27059 13738 27060
spec 27068 27034 27069
subst 27048 27050 26676 27065 27070
refl 27044
law 27072
subst 27047 27043 26676 27071 27073
spec 27059 1 27060
spec 32 27035 27075
subst 27042 27044 26677 27074 27076
+ 26673 26794
+ 5 27078
+ 27030 26797
+ 17 27080
= 27081 25
= 27080 1
+ 10755 26672
+ 13738 27084
+ 1 27085
+ 13659 27086
+ 12822 27029
+ 21042 27088
+ 5 27089
+ 19852 27090
= 27091 1
+ 13659 27085
+ 1 27093
+ 19852 27089
+ 5 27095
= 27096 8
= 27095 1
+ 13659 27084
+ 13738 27099
+ 19852 27088
+ 21042 27101
= 27102 26703
+ 19852 26710
+ 19852 1
+ 12822 27105
= 27104 27106
+ 19987 1
+ 5 27108
= 26724 27109
all 27110
spec 34 13659 3396
spec 27111 10755 27112
spec 27107 26672 27113
refl 27100
law 27115
subst 27103 27099 27034 27114 27116
+ 19852 26703
+ 21042 27105
= 27118 27119
spec 27111 13738 27112
spec 27120 27084 27121
subst 27098 27100 27035 27117 27122
refl 27094
law 27124
subst 27097 27093 27035 27123 27125
+ 19852 8
+ 5 27105
= 27127 27128
spec 27111 1 27112
spec 27129 27085 27130
subst 27092 27094 27036 27126 27131
+ 26672 26794
+ 13659 27133
+ 27029 26797
+ 19852 27135
= 27136 27105
= 27135 1
+ 10755 112
+ 13738 27139
+ 1 27140
+ 6115 27141
+ 12822 127
+ 21042 27143
+ 5 27144
+ 6097 27145
= 27146 1
+ 6115 27140
+ 1 27148
+ 6097 27144
+ 5 27150
= 27151 8
= 27150 1
+ 6115 27139
+ 13738 27154
+ 6097 27143
+ 21042 27156
= 27157 26703
+ 6097 26710
+ 12822 26719
= 27159 27160
+ 19360 8
+ 5 19376
= 27162 27163
all 27164
spec 34 6115 3396
spec 27165 10755 27166
spec 27161 112 27167
refl 27155
law 27169
subst 27158 27154 27084 27168 27170
+ 6097 26703
+ 21042 26719
= 27172 27173
spec 27165 13738 27166
spec 27174 27139 27175
subst 27153 27155 27085 27171 27176
refl 27149
law 27178
subst 27152 27148 27085 27177 27179
+ 6097 8
+ 5 26719
= 27181 27182
spec 27165 1 27166
spec 27183 27140 27184
subst 27147 27149 27086 27180 27185
+ 112 26794
+ 6115 27187
+ 127 26797
+ 6097 27189
= 27190 26719
= 27189 1
+ 112 26793
+ 1 27193
+ 127 26796
+ 5 27195
= 27196 8
= 27195 1
+ 112 10755
+ 13738 27199
+ 127 12822
+ 21042 27201
= 27202 26703
= 128 10680
spec 15 112 3396
spec 27204 10755 27205
refl 27200
law 27207
subst 27203 27199 27139 27206 27208
+ 127 26703
+ 21042 128
= 27210 27211
+ 379 8
+ 5 2052
= 27213 27214
all 27215
spec 34 112 3396
spec 27216 13738 27217
spec 27212 10755 27218
subst 27198 27200 27140 27209 27219
refl 27194
law 27221
subst 27197 27193 27140 27220 27222
+ 5 128
= 19404 27224
spec 27216 1 27217
spec 27225 26793 27226
subst 27192 27194 27141 27223 27227
refl 27188
law 27229
subst 27191 27187 27141 27228 27230
+ 27029 1
+ 6097 128
= 27232 27233
+ 19360 5
+ 27235 1
= 27236 27162
all 27237
spec 23 6115 3396
spec 27238 112 27239
spec 27234 26794 27240
subst 27138 27188 27142 27231 27241
subst 27138 27142 27086 27186 27242
refl 27134
law 27244
subst 27137 27133 27086 27243 27245
+ 27030 1
+ 19852 27232
= 27247 27248
spec 26726 26672 26727
spec 27249 26794 27250
subst 27083 27134 27087 27246 27251
subst 27083 27087 27036 27132 27252
refl 27079
law 27254
subst 27082 27078 27036 27253 27255
+ 27031 1
+ 17 27247
= 27257 27258
spec 26738 26673 26739
spec 27259 26794 27260
subst 27033 27079 27037 27256 27261
subst 27033 27037 26677 27077 27262
+ 26674 25520
+ 27031 26664
= 27265 27257
= 26664 1
* 26786 1
* 26790 5
= 27269 1
* 26785 1
+ 55 27271
* 26789 5
+ 734 27273
= 27274 1
+ 1 27271
+ 5 27273
= 27277 8
= 27273 1
+ 13699 13692
* 19827 5
+ 27281 10343
= 27282 1
+ 13738 13692
+ 21042 10343
= 27285 26703
refl 27284
law 27287
subst 27286 13692 10755 20360 27288
= 27282 21006
= 27281 1
* 127 10755
* 379 12822
= 27293 1
* 10128 379
spec 13759 379 13760
* 9526 379
* 9394 527
= 27298 17333
refl 27297
law 27300
subst 27299 9526 10128 13765 27301
= 1 27298
spec 13682 379 13775
subst 27303 27297 27292 27304 27301
subst 27294 27297 27295 27302 27305
subst 27294 27295 13738 27296 27306
* 379 10343
= 27308 13692
refl 13700
law 27310
subst 27309 13692 10755 20360 27311
spec 21215 1 21216
subst 27291 13700 27292 27312 27313
subst 27291 27292 13738 27307 27314
refl 27280
law 27316
subst 27290 13699 13738 27315 27317
subst 27283 27284 26793 27289 27318
* 26789 1
+ 21213 17309
= 27320 27321
* 26936 1
+ 21239 59
= 27323 27324
all 27325
spec 80 13658 3396
spec 27326 379 27327
spec 27322 1 27328
subst 27279 27280 26793 27319 27329
refl 27276
law 27331
subst 27278 27271 26793 27330 27332
+ 1 27273
= 27274 27334
refl 27272
law 27336
subst 27335 55 1 21008 27337
subst 27275 27276 26794 27333 27338
* 26790 1
+ 55 27320
= 27340 27341
spec 19331 26785 19332
spec 27342 1 27343
subst 27270 27272 26794 27339 27344
= 26664 64
subst 27346 24988 26786 27012 26667
subst 27267 27268 26794 27345 27347
refl 27264
law 27349
subst 27266 25520 26794 27348 27350
+ 1 26664
= 26670 27352
= 26661 1
= 26661 10680
= 26660 1
= 26660 70
refl 26657
law 27358
subst 27357 24988 26786 27012 27359
subst 27356 26820 26681 26860 27360
refl 26658
law 27362
subst 27355 26657 26681 27361 27363
subst 27354 26706 26674 26742 27364
+ 26658 25520
refl 27366
law 27367
subst 27353 26658 26674 27365 27368
subst 26671 27264 27028 27351 27369
subst 26671 27028 26677 27263 27370
subst 26671 26677 26651 27027 27371
subst 26663 25520 17 26669 27372
subst 26656 26658 527 26659 27373
mp 26652 26653 27374
intro 27375
mp 26649 3396 27376
intro 27377
gen 27378
mp 26644 3396 27379
intro 27380
dne 27381
mp 26641 3396 27382
intro 27383
gen 27384
mp 480 26637 27385
intro 27386
dne 27387
mp 494 26631 27388
intro 27389
intro 27390
intro 27391
gen 27392
gen 27393
gen 27394
gen 27395
gen 27396
mp 504 26624 27397
intro 27398
* 681 2534
+ 112 27400
= 27401 1
* 1 10103
* 112 112
* 17 27404
* 1 27405
+ 17 10103
+ 5 27407
+ 27406 27408
+ 27403 27409
+ 19824 27410
+ 64 27411
* 5 2534
+ 27413 112
* 27414 576
+ 27415 17
= 1 27416
= 27416 1
+ 27406 27407
+ 27403 27419
+ 19824 27420
+ 64 27421
+ 27422 5
* 5 10108
* 127 127
* 112 27425
* 5 27426
+ 112 10108
+ 27427 27428
+ 27424 27429
+ 19863 27430
+ 10114 27431
+ 27432 17
= 27433 1
+ 27421 5
+ 64 27435
+ 27431 17
+ 10114 27437
= 27438 20567
= 27437 1
+ 27420 5
+ 19824 27441
+ 27430 17
+ 19863 27443
= 27444 19892
= 27443 1
+ 27419 5
+ 27403 27447
+ 27429 17
+ 27424 27449
+ 27424 1
= 27450 27451
= 27449 1
+ 27407 5
+ 27406 27454
+ 27428 17
+ 27427 27456
+ 27427 1
= 27457 27458
= 27456 1
+ 5 10103
+ 17 27461
+ 112 25
+ 17 113
= 27463 27464
all 27225
spec 34 17 3396
spec 27466 5 27467
spec 27465 10103 27468
+ 17 20545
+ 10108 17
+ 112 27471
= 27472 113
+ 10108 1
+ 1 10108
= 27474 27475
spec 15 10103 3396
spec 27476 5 27477
refl 27470
law 27479
subst 27473 20545 27461 27478 27480
+ 27428 1
+ 112 27474
= 27482 27483
spec 19406 10103 19407
spec 27484 5 27485
subst 27460 27470 27462 27481 27486
subst 27460 27462 27408 27469 27487
refl 27455
law 27489
subst 27459 27454 27408 27488 27490
+ 27429 1
+ 27427 27482
= 27492 27493
* 379 379
* 127 27495
* 17 27496
+ 27497 5
+ 27498 1
+ 27497 8
= 27499 27500
all 27501
spec 23 27406 3396
spec 27502 27407 27503
spec 27494 5 27504
subst 27453 27455 27409 27491 27505
refl 27448
law 27507
subst 27452 27447 27409 27506 27508
+ 27430 1
+ 27424 27492
= 27510 27511
* 17 13658
+ 27513 5
+ 27514 1
+ 27513 8
= 27515 27516
all 27517
spec 23 27403 3396
spec 27518 27419 27519
spec 27512 5 27520
subst 27446 27448 27410 27509 27521
refl 27442
law 27523
subst 27445 27441 27410 27522 27524
+ 27431 1
+ 19863 27510
= 27526 27527
spec 20268 27420 20269
spec 27528 5 27529
subst 27440 27442 27411 27525 27530
refl 27436
law 27532
subst 27439 27435 27411 27531 27533
+ 27432 1
+ 10114 27526
= 27535 27536
spec 21468 27421 21469
spec 27537 5 27538
subst 27434 27436 27412 27534 27539
= 27416 42
= 27415 1
+ 27403 17
+ 64 27543
+ 51 112
* 27544 27545
+ 27424 112
+ 10114 27547
* 27548 26965
= 27549 1
+ 64 19824
+ 27551 27420
+ 10114 19863
+ 27553 1
+ 10114 19892
= 27554 27555
spec 21468 19824 21469
spec 27556 27420 27557
* 64 27545
* 27543 27545
+ 27559 27560
* 10114 26965
* 27547 26965
+ 27562 27563
= 27564 1
+ 27551 27560
+ 27553 27563
= 27567 27554
= 27563 1
+ 27403 27406
+ 27570 27407
+ 27424 27427
+ 27572 1
+ 27424 27458
= 27573 27574
spec 27518 27406 27519
spec 27575 27407 27576
* 27403 27545
* 17 27545
+ 27578 27579
* 27424 26965
* 112 26965
+ 27581 27582
= 27583 1
+ 27570 27579
+ 27572 27582
= 27586 27573
= 27582 1
+ 26832 10103
* 112 51
+ 27590 10108
= 27591 27475
spec 53 17 3396
refl 27589
law 27594
subst 27592 26832 17 27593 27595
* 112 231
+ 27590 253
= 27597 27598
* 127 8
+ 2543 9526
= 27600 27601
all 27602
spec 74 17 3396
spec 27603 51 27604
spec 27599 112 27605
subst 27588 27589 27407 27596 27606
refl 27585
law 27608
subst 27587 27579 27407 27607 27609
+ 1 27582
= 27583 27611
= 27581 1
* 27403 51
* 27403 112
+ 27614 27615
* 27424 51
* 27424 127
+ 27617 27618
= 27619 1
+ 27403 27615
+ 27424 27618
= 27622 27451
= 27618 1
* 10103 112
* 1 27625
* 10108 127
* 5 27627
= 27628 59
spec 10162 112 10163
refl 27626
law 27631
subst 27629 27625 27405 27630 27632
* 27424 1
* 5 10160
= 27634 27635
spec 85 10103 13712
spec 27636 112 27637
subst 27624 27626 27406 27633 27638
refl 27621
law 27640
subst 27623 27615 27406 27639 27641
+ 1 27618
= 27619 27643
spec 53 27403 3396
refl 27616
law 27646
subst 27644 27614 27403 27645 27647
subst 27620 27621 27570 27642 27648
* 27424 231
+ 27617 27634
= 27650 27651
* 27513 8
* 27513 5
* 27513 1
+ 27654 27655
= 27653 27656
all 27657
spec 74 27403 3396
spec 27658 51 27659
spec 27652 112 27660
subst 27613 27616 27570 27649 27661
refl 27580
law 27663
subst 27612 27578 27570 27662 27664
subst 27584 27585 27571 27610 27665
* 27547 1
+ 27634 253
= 27667 27668
* 27514 1
+ 27655 59
= 27670 27671
all 27672
spec 80 27403 3396
spec 27673 17 27674
spec 27669 27545 27675
subst 27569 27580 27571 27666 27676
subst 27569 27571 27420 27577 27677
refl 27566
law 27679
subst 27568 27560 27420 27678 27680
+ 1 27563
= 27564 27682
= 27562 1
* 64 51
+ 27685 20492
* 10114 51
+ 27687 20495
= 27688 1
+ 64 20492
+ 10114 20495
= 27691 20567
refl 27690
law 27693
subst 27692 20492 19824 20537 27694
+ 1 20495
= 27688 27696
spec 53 64 3396
refl 27686
law 27699
subst 27697 27685 64 27698 27700
subst 27689 27690 27551 27695 27701
* 10114 231
+ 27687 20533
= 27703 27704
spec 21429 51 21430
spec 27705 112 27706
subst 27684 27686 27551 27702 27707
refl 27561
law 27709
subst 27683 27559 27551 27708 27710
subst 27565 27566 27552 27681 27711
* 27548 1
+ 20533 27667
= 27713 27714
spec 20549 27543 20550
spec 27715 27545 27716
subst 27550 27561 27552 27712 27717
subst 27550 27552 27422 27558 27718
* 27544 298
* 27548 576
= 27721 27713
= 576 1
+ 112 51
spec 27204 51 27205
= 1 26986
= 26986 1
s 16980
= 26990 193
add0 112
law 27730
refl 27728
law 27732
subst 27729 16980 112 27731 27733
addS 112 0
law 27735
subst 27727 27728 298 27734 27736
refl 27724
law 27738
subst 27726 27724 298 27737 27739
subst 27723 27724 27545 27725 27740
refl 27720
law 27742
subst 27722 298 27545 27741 27743
* 1 576
= 27415 27745
= 27414 1
+ 64 27403
+ 27748 17
+ 10114 27424
+ 27750 1
+ 10114 27451
= 27751 27752
spec 21468 27403 21469
spec 27753 17 27754
= 27414 24712
= 27413 1
* 1 27461
* 5 25
+ 10114 59
= 27759 27760
spec 73 5 26878
spec 27761 10103 27762
= 27413 59
= 2534 1
= 2534 42
refl 460
law 27767
subst 27766 363 10103 10168 27768
subst 27765 20545 27461 27478 27769
refl 463
law 27771
subst 27764 460 27461 27770 27772
subst 27757 27758 27748 27763 27773
refl 464
law 27775
subst 27756 463 27748 27774 27776
subst 27747 27749 27544 27755 27777
refl 465
law 27779
subst 27746 464 27544 27778 27780
subst 27542 27720 27546 27744 27781
subst 27542 27546 27422 27719 27782
refl 466
law 27784
subst 27541 465 27422 27783 27785
subst 27418 27423 27412 27540 27786
subst 27417 466 27412 27787 27785
+ 27406 27461
+ 27403 27789
+ 19824 27790
+ 64 27791
+ 17 27792
+ 17 10108
+ 27427 27794
+ 27424 27795
+ 19863 27796
+ 10114 27797
+ 112 27798
= 27799 1
+ 17 27791
+ 64 27801
+ 112 27797
+ 10114 27803
= 27804 20567
= 27803 1
+ 17 27790
+ 19824 27807
+ 112 27796
+ 19863 27809
= 27810 19892
= 27809 1
+ 17 27789
+ 27403 27813
+ 112 27795
+ 27424 27815
= 27816 27451
= 27815 1
+ 27406 27462
+ 112 27794
+ 27427 27820
= 27821 27458
refl 27819
law 27823
subst 27822 27462 27408 27469 27824
+ 112 27458
+ 27427 113
= 27826 27827
spec 27466 27406 27467
spec 27828 27461 27829
subst 27818 27819 27409 27825 27830
refl 27814
law 27832
subst 27817 27813 27409 27831 27833
+ 112 27451
+ 27424 113
= 27835 27836
spec 27466 27403 27467
spec 27837 27789 27838
subst 27812 27814 27410 27834 27839
refl 27808
law 27841
subst 27811 27807 27410 27840 27842
+ 112 19892
+ 19863 113
= 27844 27845
spec 27466 19824 27467
spec 27846 27790 27847
subst 27806 27808 27411 27843 27848
refl 27802
law 27850
subst 27805 27801 27411 27849 27851
+ 112 20567
+ 10114 113
= 27853 27854
spec 27466 64 27467
spec 27855 27791 27856
subst 27800 27802 27412 27852 27857
= 27401 113
= 27400 1
+ 1 10130
+ 51 27861
* 27862 27461
+ 5 5887
+ 51 27864
* 27865 27794
= 27866 1
+ 19824 27570
+ 64 27868
+ 27461 27869
+ 19863 27572
+ 10114 27871
+ 27794 27872
= 27873 1
+ 27406 10103
+ 27403 27875
+ 19824 27876
+ 64 27877
+ 5 27878
+ 27427 10108
+ 27424 27880
+ 19863 27881
+ 10114 27882
+ 17 27883
= 27884 1
+ 5 27877
+ 64 27886
+ 17 27882
+ 10114 27888
= 27889 20567
= 27888 1
+ 5 27876
+ 19824 27892
+ 17 27881
+ 19863 27894
= 27895 19892
= 27894 1
+ 5 27875
+ 27403 27898
+ 17 27880
+ 27424 27900
= 27901 27451
+ 17 27458
+ 27427 25
= 27903 27904
spec 27059 27406 27060
spec 27905 10103 27906
refl 27899
law 27908
subst 27902 27898 27789 27907 27909
+ 17 27451
+ 27424 25
= 27911 27912
spec 27059 27403 27060
spec 27913 27875 27914
subst 27897 27899 27790 27910 27915
refl 27893
law 27917
subst 27896 27892 27790 27916 27918
+ 17 19892
+ 19863 25
= 27920 27921
spec 27059 19824 27060
spec 27922 27876 27923
subst 27891 27893 27791 27919 27924
refl 27887
law 27926
subst 27890 27886 27791 27925 27927
+ 17 20567
+ 10114 25
= 27929 27930
spec 27059 64 27060
spec 27931 27877 27932
subst 27885 27887 27792 27928 27933
+ 10103 27869
+ 5 27935
+ 10108 27872
+ 17 27937
= 27938 25
= 27937 1
+ 10103 27868
+ 64 27941
+ 10108 27871
+ 10114 27943
= 27944 20567
= 27943 1
+ 10103 27570
+ 19824 27947
+ 10108 27572
+ 19863 27949
= 27950 19892
= 27949 1
+ 10103 27406
+ 27403 27953
+ 10108 27427
+ 27424 27955
= 27956 27451
spec 27476 27406 27477
refl 27954
law 27959
subst 27957 27953 27875 27958 27960
+ 10108 27451
+ 27424 27474
= 27962 27963
+ 13658 8
+ 13658 1
+ 5 27966
= 27965 27967
all 27968
spec 34 10103 3396
spec 27969 27403 27970
spec 27964 27406 27971
subst 27952 27954 27876 27961 27972
refl 27948
law 27974
subst 27951 27947 27876 27973 27975
+ 10108 19892
+ 19863 27474
= 27977 27978
spec 27969 19824 27970
spec 27979 27570 27980
subst 27946 27948 27877 27976 27981
refl 27942
law 27983
subst 27945 27941 27877 27982 27984
+ 10108 20567
+ 10114 27474
= 27986 27987
spec 27969 64 27970
spec 27988 27868 27989
subst 27940 27942 27878 27985 27990
refl 27936
law 27992
subst 27939 27935 27878 27991 27993
+ 27794 1
+ 17 27474
= 27995 27996
spec 26738 10103 26739
spec 27997 27869 27998
subst 27874 27936 27879 27994 27999
subst 27874 27879 27792 27934 28000
* 51 27461
* 27861 27461
+ 28002 28003
* 51 27794
* 27864 27794
+ 28005 28006
= 28007 1
+ 27461 28003
+ 27794 28006
= 28010 27995
= 28006 1
+ 19824 27406
+ 27748 28013
+ 19863 27427
+ 27750 28015
= 28016 1
+ 27403 28013
+ 64 28018
+ 27424 28015
+ 10114 28020
= 28021 20567
+ 27424 19892
+ 19863 27451
= 28023 28024
+ 27513 1
+ 5 28026
= 27516 28027
all 28028
spec 34 27403 3396
spec 28029 19824 28030
spec 28025 27406 28031
refl 28019
law 28033
subst 28022 28018 27868 28032 28034
spec 27753 28013 27754
subst 28017 28019 27869 28035 28036
* 10130 27461
+ 27758 28038
* 5 27794
* 5887 27794
+ 28040 28041
= 28042 1
+ 27748 28038
+ 27750 28041
= 28045 27751
= 28041 1
* 10130 5
* 10130 10103
+ 28048 28049
* 5887 17
* 5887 10108
+ 28051 28052
= 28053 1
+ 19824 28049
+ 19863 28052
= 28056 19892
= 28052 1
* 112 10103
* 1 28059
* 127 10108
* 5 28061
= 28062 59
= 28061 1
* 363 112
* 2533 127
= 28066 10128
refl 28065
law 28068
subst 28067 363 10103 10168 28069
= 1 28066
spec 13679 112 13685
subst 28071 28065 28059 28072 28069
subst 28064 28065 27625 28070 28073
subst 28064 27625 27405 27630 28074
refl 28060
law 28076
subst 28063 28059 27405 28075 28077
* 5887 1
* 5 9526
= 28079 28080
spec 85 112 13712
spec 28081 10103 28082
subst 28058 28060 27406 28078 28083
refl 28055
law 28085
subst 28057 28049 27406 28084 28086
+ 1 28052
= 28053 28088
= 28051 1
* 1 148
* 5 146
= 28092 59
refl 28091
law 28094
subst 28093 148 2469 10156 28095
spec 28081 5 28082
subst 28090 28091 19824 28096 28097
refl 28050
law 28099
subst 28089 28048 19824 28098 28100
subst 28054 28055 28013 28087 28101
* 5887 25
+ 28051 28079
= 28103 28104
* 17320 8
* 17320 5
* 17320 1
+ 28107 28108
= 28106 28109
all 28110
spec 74 10130 3396
spec 28111 5 28112
spec 28105 10103 28113
subst 28047 28050 28013 28102 28114
refl 28044
law 28116
subst 28046 28038 28013 28115 28117
+ 1 28041
= 28042 28119
refl 28039
law 28121
subst 28120 27758 27748 27763 28122
subst 28043 28044 28014 28118 28123
* 27864 1
+ 59 28079
= 28125 28126
spec 79 10130 26903
spec 28127 27461 28128
subst 28012 28039 28014 28124 28129
subst 28012 28014 27869 28037 28130
refl 28009
law 28132
subst 28011 28003 27869 28131 28133
+ 1 28006
= 28007 28135
= 28005 1
* 51 10103
+ 734 28138
* 51 10108
+ 19267 28140
= 28141 1
+ 5 28138
+ 17 28140
= 28144 25
spec 56 10103 3396
refl 28143
law 28147
subst 28145 28138 10103 28146 28148
+ 1 28140
= 28141 28150
refl 28139
law 28152
subst 28151 734 5 20635 28153
subst 28142 28143 27461 28149 28154
* 51 25
+ 19267 55
= 28156 28157
spec 20469 5 20470
spec 28158 10103 28159
subst 28137 28139 27461 28155 28160
refl 28004
law 28162
subst 28136 28002 27461 28161 28163
subst 28008 28009 27870 28134 28164
* 27865 1
+ 55 28125
= 28166 28167
spec 19331 27861 19332
spec 28168 27461 28169
subst 27867 28004 27870 28165 28170
subst 27867 27870 27792 28001 28171
* 27862 460
* 27865 2534
= 28174 28166
refl 28173
law 28176
subst 28175 460 27461 27770 28177
* 1 2534
= 27400 28179
= 681 1
+ 27861 51
+ 27864 51
= 28183 1
+ 51 10130
+ 1 28185
+ 5 231
= 28187 18997
spec 34 1 3396
spec 33 51 28189
spec 28188 10130 28190
+ 10130 51
+ 1 28192
+ 5887 51
+ 5 28194
= 28195 8
+ 5887 1
+ 1 5887
= 28197 28198
spec 15 10130 3396
spec 28199 51 28200
refl 28193
law 28202
subst 28196 28192 28185 28201 28203
+ 27864 1
+ 5 28197
= 28205 28206
spec 22 10130 26779
spec 28207 51 28208
subst 28184 28193 28186 28204 28209
subst 28184 28186 27862 28191 28210
s 27861
= 1 28183
+ 27861 0
s 28214
+ 27864 0
s 28216
= 28217 193
add0 27861
law 28219
refl 28215
law 28221
subst 28218 28214 27861 28220 28222
addS 27861 0
law 28224
subst 28184 28215 28212 28223 28225
refl 28182
law 28227
subst 28213 28182 28212 28226 28228
= 681 193
= 583 1
* 27545 1
* 26965 5
= 28233 1
+ 55 253
+ 734 2543
= 28236 1
+ 1 253
+ 5 2543
= 28239 8
spec 10154 1 10155
refl 28238
law 28242
subst 28240 253 10130 28241 28243
+ 1 2543
= 28236 28245
refl 28235
law 28247
subst 28246 55 1 21008 28248
subst 28237 28238 27861 28244 28249
* 26965 1
+ 55 9526
= 28251 28252
spec 19331 112 19332
spec 28253 1 28254
subst 28234 28235 27861 28250 28255
= 583 64
refl 303
law 28258
subst 28257 298 27545 27741 28259
subst 28231 28232 27861 28256 28260
refl 459
law 28262
subst 28230 303 27861 28261 28263
subst 28181 28212 28182 28229 28264
subst 28181 28182 27862 28211 28265
refl 461
law 28267
subst 28180 459 27862 28266 28268
subst 27860 28173 27863 28178 28269
subst 27860 27863 27792 28172 28270
refl 462
law 28272
subst 27859 461 27792 28271 28273
subst 27402 27793 27412 27858 28274
subst 27402 27412 466 27788 28275
gen 28276
gen 28277
gen 28278
gen 28279
mp 471 27399 28280
intro 28281
imp 438 26224
all 28283
imp 28284 89
all 28285
imp 28286 89
imp 204 28287
all 28288
spec 28288 1 3396
spec 92 1 3396
mp 92 28290 28291
intro 28292
imp 302 26224
all 28294
imp 28295 89
all 28296
imp 28297 89
imp 394 28298
imp 28288 28299
all 28300
imp 1257 449
all 28302
imp 28303 89
all 28304
imp 28305 89
imp 97 28306
ind 28288
s 10583
* 28309 1
* 318 0
s 28311
= 28310 28312
imp 28313 89
all 28314
imp 28315 89
imp 1257 28316
all 28317
spec 28304 0 3396
spec 181 1 3396
imp 97 186
imp 752 28321
all 22948
spec 125 193 3396
spec 28323 0 28324
spec 28322 1 28325
mp 1257 28326 3396
mp 97 28327 10216
mp 180 28320 28328
intro 28329
dne 28330
intro 28331
gen 28332
mp 28318 28319 28333
intro 28334
intro 28335
mp 28307 28308 28336
spec 25479 5 25480
mp 102 28338 25482
mp 394 28339 3396
mp 204 3396 28340
* 2276 17
s 28342
= 26234 28343
imp 28344 89
all 28345
imp 28346 89
imp 16764 28347
all 28348
imp 28349 89
all 28350
imp 28351 89
* 399 5
= 28353 26425
imp 28354 89
all 28355
imp 28356 89
imp 28357 89
all 28358
* 529 5
= 28360 26436
imp 28361 89
all 28362
imp 28363 89
imp 28364 89
all 28365
imp 28366 89
imp 2567 28367
imp 16564 28368
imp 25017 28369
imp 8835 28370
imp 10574 25055
imp 244 28372
all 28373
* 700 5
s 26461
= 28375 28376
imp 28377 89
all 28378
imp 28379 89
imp 28380 89
all 28381
imp 28382 89
imp 394 28383
imp 15031 28384
imp 28374 28385
imp 3645 28386
all 28387
= 59 705
imp 28389 89
all 28390
imp 28391 89
imp 378 28392
imp 244 28393
all 28394
* 789 5
* 24147 1
s 28397
= 28396 28398
imp 28399 89
all 28400
imp 28401 89
imp 28402 89
all 28403
imp 28404 89
imp 394 28405
imp 390 28406
imp 28395 28407
imp 3214 28408
all 28409
all 28410
spec 415 112 3396
spec 28411 17 28412
spec 28388 17 28413
spec 28371 5 28414
mp 374 28415 3396
mp 386 28416 3396
spec 92 17 3396
mp 16508 28417 28418
mp 811 28419 3396
= 7 578
imp 28421 89
all 28422
imp 28423 89
* 10865 17
s 28425
= 26592 28426
imp 28427 89
all 28428
imp 28429 89
imp 28424 28430
all 28431
imp 28432 89
all 28433
imp 28434 89
= 7 844
imp 28436 89
all 28437
imp 28438 89
* 25268 1
* 10915 17
s 28441
= 28440 28442
imp 28443 89
all 28444
imp 28445 89
imp 28439 28446
all 28447
imp 28448 89
all 28449
imp 28450 89
* 127 28426
+ 28452 17
* 10865 28453
s 28454
= 26592 28455
imp 28456 89
all 28457
imp 28458 89
imp 28424 28459
all 28460
* 17 26425
+ 28462 1
spec 28449 28463 3396
* 789 1
= 28465 5
imp 28466 89
all 28467
imp 28468 89
s 26664
* 26283 28470
* 112 28470
+ 28472 5
* 2276 28473
s 28474
= 1 28455
* 10865 1
s 28477
* 127 28478
+ 28479 1
* 10865 28480
s 28481
* 26566 28478
= 28482 28483
* 10915 1
s 28485
* 5 28486
+ 28487 1
* 10915 28488
s 28489
* 10915 5
s 28491
* 28492 28486
= 28490 28493
all 28494
spec 426 2276 3396
spec 28495 112 28496
spec 28484 5 28497
refl 28475
law 28499
subst 28476 28475 28471 28498 28500
imp 15299 89
* 26566 28426
= 26592 28503
imp 28504 89
all 28505
imp 28506 89
* 10915 379
s 28508
= 28465 28509
imp 28510 89
all 28511
imp 28512 89
* 28509 5
= 28465 28514
imp 28515 89
all 28516
imp 28517 89
imp 28513 28518
= 26518 17
imp 28520 89
all 28521
imp 28522 89
= 26518 69
imp 28524 89
all 28525
imp 28526 89
imp 28523 28527
all 28528
* 193 527
s 28530
spec 264 28531 3396
spec 28529 26283 28532
spec 28519 28470 28533
= 28440 28509
imp 28535 89
all 28536
imp 28537 89
imp 10319 28538
spec 28539 1 3396
spec 209 127 26172
spec 267 1 3396
spec 266 127 28542
mp 28424 28543 3396
mp 15885 28541 28544
mp 28502 28545 3396
mp 2542 28540 28546
mp 26596 28534 28547
mp 28507 3396 28548
intro 28549
* 10915 112
s 28551
* 28509 28552
= 28440 28553
imp 28554 89
all 28555
imp 28556 89
subst 10476 1 127 3396 10485
* 844 705
s 28559
* 28560 1
= 28561 5
imp 28562 89
all 28563
imp 28564 89
* 28470 26283
= 1 28503
* 26566 1
* 1 26566
= 28568 28569
spec 66 26283 3396
spec 28570 28470 28571
refl 28471
law 28573
subst 28567 28471 28566 28572 28574
* 24117 1
= 28576 28426
imp 28577 89
all 28578
imp 28579 89
= 28561 28552
imp 28581 89
all 28582
imp 28583 89
* 28552 5
= 28561 28585
imp 28586 89
all 28587
imp 28588 89
imp 28584 28589
* 965 794
s 28591
* 28592 1
= 28593 17
imp 28594 89
all 28595
imp 28596 89
= 28593 69
imp 28598 89
all 28599
imp 28600 89
imp 28597 28601
all 28602
spec 264 24088 3396
spec 28603 28470 28604
spec 28590 26283 28605
* 24088 17
= 28607 28470
spec 28578 17 3396
mp 28608 28609 3396
intro 28610
mp 28580 28606 28611
subst 28565 28566 28471 28575 28612
subst 28557 127 1 28558 28613
mp 28507 3396 28614
intro 28615
mp 28502 28550 28616
intro 28617
dne 28618
subst 28469 28471 28475 28501 28619
intro 28620
gen 28621
mp 28461 28464 28622
intro 28623
mp 28451 3396 28624
intro 28625
gen 28626
mp 28356 3396 28627
intro 28628
dne 28629
mp 28435 3396 28630
intro 28631
gen 28632
mp 28359 28420 28633
intro 28634
dne 28635
mp 28352 3396 28636
intro 28637
gen 28638
mp 28286 28341 28639
intro 28640
dne 28641
intro 28642
intro 28643
gen 28644
mp 28301 28337 28645
mp 28289 28293 28646
intro 28647
intro 28648
gen 28649
gen 28650
mp 458 28282 28651
intro 28652
s 148
* 17 28654
+ 28655 5
* 112 28656
s 28657
= 28658 1
* 17 17
* 5 28660
* 1 28661
+ 3342 10114
+ 28662 28663
+ 51 28664
s 363
* 28666 28654
= 1 28667
= 28667 1
+ 51 10114
+ 51 3342
* 28670 28671
+ 51 10103
+ 51 2469
* 28673 28674
= 28675 1
+ 28662 10114
+ 28671 28677
* 5 27405
+ 28679 10103
+ 28674 28680
= 28681 1
+ 3342 28677
+ 51 28683
+ 2469 28680
+ 51 28685
= 28686 231
+ 28679 1
+ 2469 28688
+ 2469 1
+ 28679 28690
= 28689 28691
+ 2451 8
+ 2451 1
+ 5 28694
= 28693 28695
all 28696
spec 34 3342 3396
spec 28697 28662 28698
spec 28692 10114 28699
refl 28684
law 28701
subst 28687 28683 28664 28700 28702
+ 28674 1
+ 51 28690
= 28704 28705
spec 18999 3342 19000
spec 28706 28677 28707
subst 28682 28684 28665 28703 28708
* 51 28671
* 10114 28671
+ 28710 28711
* 51 28674
* 10103 28674
+ 28713 28714
= 28715 1
+ 28671 28711
+ 28674 28714
= 28718 28704
= 28714 1
+ 10114 28662
+ 10103 1
+ 1 10103
= 28722 28723
spec 15 10114 3396
spec 28724 28662 28725
* 10114 3342
+ 27687 28727
* 10103 51
* 10103 2469
+ 28729 28730
= 28731 1
+ 10114 28727
+ 10103 28730
= 28734 28722
= 28730 1
* 1 28660
* 5 28737
* 5 27404
* 17 28739
= 28740 1
* 64 28660
spec 20535 28660 20536
* 59 28660
* 69 27404
* 1 27404
= 28745 28746
refl 28744
law 28748
subst 28747 59 64 20580 28749
= 1 28745
spec 84 28660 20585
subst 28751 28744 28738 28752 28749
subst 28741 28744 28742 28750 28753
subst 28741 28742 28662 28743 28754
* 17 3342
* 5 28756
* 112 2469
* 17 28758
= 28759 70
= 28758 1
* 3342 17
spec 13733 17 13734
* 70 17
* 148 112
= 28765 10130
refl 28764
law 28767
subst 28766 70 3342 13740 28768
= 1 28765
spec 10121 17 13745
subst 28770 28764 28756 28771 28768
subst 28761 28764 28762 28769 28772
subst 28761 28762 28737 28763 28773
refl 28757
law 28775
subst 28760 28756 28737 28774 28776
spec 10118 3342 10124
subst 28736 28757 28738 28777 28778
subst 28736 28738 28662 28755 28779
refl 28733
law 28781
subst 28735 28727 28662 28780 28782
+ 1 28730
= 28731 28784
spec 53 10114 3396
refl 28728
law 28787
subst 28785 27687 10114 28786 28788
subst 28732 28733 28721 28783 28789
* 10103 231
+ 28729 10116
= 28791 28792
* 10108 8
* 10108 5
+ 28795 10160
= 28794 28796
all 28797
spec 74 10114 3396
spec 28798 51 28799
spec 28793 3342 28800
subst 28720 28728 28721 28790 28801
subst 28720 28721 28677 28726 28802
refl 28717
law 28804
subst 28719 28711 28677 28803 28805
+ 1 28714
= 28715 28807
= 28713 1
* 51 3342
+ 11184 28810
* 51 2469
+ 11184 28812
= 28813 1
+ 51 28810
+ 51 28812
= 28816 231
spec 56 3342 3396
refl 28815
law 28819
subst 28817 28810 3342 28818 28820
+ 1 28812
= 28813 28822
refl 28811
law 28824
subst 28823 11184 51 11342 28825
subst 28814 28815 28671 28821 28826
* 51 231
+ 11184 55
= 28828 28829
spec 20469 51 20470
spec 28830 3342 28831
subst 28809 28811 28671 28827 28832
refl 28712
law 28834
subst 28808 28710 28671 28833 28835
subst 28716 28717 28678 28806 28836
* 28673 1
+ 55 10116
= 28838 28839
spec 19331 10114 19332
spec 28840 28671 28841
subst 28676 28712 28678 28837 28842
subst 28676 28678 28665 28709 28843
* 28670 417
* 28673 28654
= 28846 28838
= 28654 1
+ 3342 51
+ 1 2469
= 28690 28850
spec 15 3342 3396
spec 28851 51 28852
s 3342
+ 2469 51
= 1 28855
= 28855 1
+ 3342 0
s 28858
+ 2469 0
s 28860
= 28861 193
add0 3342
law 28863
refl 28859
law 28865
subst 28862 28858 3342 28864 28866
addS 3342 0
law 28868
subst 28857 28859 28854 28867 28869
refl 28849
law 28871
subst 28856 28849 28854 28870 28872
= 28654 193
refl 417
law 28875
subst 28874 70 3342 13740 28876
subst 28848 28854 28849 28873 28877
subst 28848 28849 28671 28853 28878
refl 28845
law 28880
subst 28847 417 28671 28879 28881
* 1 28654
= 28667 28883
= 28666 1
+ 10114 51
spec 28724 51 28725
s 10114
+ 10103 51
= 1 28889
= 28889 1
+ 10114 0
s 28892
+ 10103 0
s 28894
= 28895 193
add0 10114
law 28897
refl 28893
law 28899
subst 28896 28892 10114 28898 28900
addS 10114 0
law 28902
subst 28891 28893 28888 28901 28903
refl 28886
law 28905
subst 28890 28886 28888 28904 28906
= 28666 193
refl 422
law 28909
subst 28908 69 10114 10133 28910
subst 28885 28888 28886 28907 28911
subst 28885 28886 28670 28887 28912
refl 423
law 28914
subst 28884 422 28670 28913 28915
subst 28669 28845 28672 28882 28916
subst 28669 28672 28665 28844 28917
subst 28668 423 28665 28918 28915
+ 28664 51
+ 2469 10103
+ 28679 28921
+ 28922 51
= 28923 1
+ 51 28663
+ 28662 28925
+ 28679 231
+ 51 28688
= 28927 28928
* 17 27426
+ 28930 8
+ 28930 1
+ 5 28932
= 28931 28933
all 28934
spec 34 28662 3396
spec 28935 51 28936
spec 28929 28663 28937
+ 28663 51
+ 28662 28939
+ 28921 51
+ 28679 28941
= 28942 28688
= 28941 1
+ 3342 28670
+ 2469 231
= 28946 28705
spec 28697 51 28698
spec 28947 10114 28948
+ 3342 28886
+ 2469 28889
= 28951 28690
refl 28950
law 28953
subst 28952 28886 28670 28887 28954
+ 28921 1
+ 2469 28722
= 28956 28957
+ 2451 5
+ 28959 1
= 28960 28693
all 28961
spec 23 3342 3396
spec 28962 10114 28963
spec 28958 51 28964
subst 28944 28950 28945 28955 28965
subst 28944 28945 28925 28949 28966
refl 28940
law 28968
subst 28943 28939 28925 28967 28969
+ 28922 1
+ 28679 28956
= 28971 28972
+ 28930 5
+ 28974 1
= 28975 28931
all 28976
spec 23 28662 3396
spec 28977 28663 28978
spec 28973 51 28979
subst 28924 28940 28926 28970 28980
subst 28924 28926 28665 28938 28981
s 28664
= 1 28923
+ 28664 0
s 28985
+ 28922 0
s 28987
= 28988 193
add0 28664
law 28990
refl 28986
law 28992
subst 28989 28985 28664 28991 28993
addS 28664 0
law 28995
subst 28924 28986 28983 28994 28996
refl 28920
law 28998
subst 28984 28920 28983 28997 28999
= 28658 193
= 28657 1
* 1 10114
+ 29003 5
+ 1 29004
* 17 29005
+ 10104 17
+ 5 29007
* 112 29008
= 29009 1
* 17 29004
+ 70 29011
* 112 29007
+ 148 29013
= 29014 1
+ 3342 29011
+ 2469 29013
= 29017 28690
= 29013 1
* 17 29003
+ 29020 69
* 112 10104
+ 29022 363
= 29023 1
+ 28662 69
+ 28679 363
= 29026 28688
refl 29025
law 29028
subst 29027 69 10114 10133 29029
+ 1 363
= 29023 29031
= 29022 1
* 17 10114
* 1 29034
* 5 28059
= 29036 59
= 28059 1
* 10114 17
spec 10118 17 10124
* 69 17
= 28065 10130
refl 29041
law 29043
subst 29042 69 10114 10133 29044
= 1 28065
spec 10140 17 10146
subst 29046 29041 29034 29047 29044
subst 29038 29041 29039 29045 29048
subst 29038 29039 28661 29040 29049
refl 29035
law 29051
subst 29037 29034 28661 29050 29052
* 3342 10114
spec 13733 10114 13734
* 70 10114
* 148 10103
= 29057 27403
refl 29056
law 29059
subst 29058 70 3342 13740 29060
= 1 29057
spec 10121 10114 13745
subst 29062 29056 29020 29063 29060
subst 29033 29056 29054 29061 29064
subst 29033 29054 29035 29055 29065
subst 29033 29035 28662 29053 29066
refl 29021
law 29068
subst 29032 29020 28662 29067 29069
subst 29024 29025 28677 29030 29070
+ 10104 1
* 112 29072
+ 29022 253
= 29073 29074
spec 27603 29003 27604
spec 29075 5 29076
subst 29019 29021 28677 29071 29077
refl 29016
law 29079
subst 29018 29011 28677 29078 29080
+ 1 29013
= 29014 29082
refl 29012
law 29084
subst 29083 70 3342 13740 29085
subst 29015 29016 28683 29081 29086
spec 27603 1 27604
spec 20989 29004 29088
subst 29010 29012 28683 29087 29089
subst 29010 28683 28664 28700 29090
= 28657 253
= 28656 1
+ 29004 1
+ 29007 5
= 29095 1
+ 29003 13
+ 10104 8
+ 5 29072
= 29098 29099
+ 13653 8
+ 13653 1
+ 5 29102
= 29101 29103
all 29104
spec 34 29003 3396
spec 29105 1 29106
spec 29100 5 29107
+ 29003 8
+ 10104 18
= 29110 29072
refl 29109
law 29112
subst 29111 8 13 27017 29113
+ 29007 1
+ 10104 25
= 29115 29116
+ 13653 5
+ 29118 1
= 29119 29101
all 29120
spec 23 29003 3396
spec 29121 5 29122
spec 29117 1 29123
subst 29096 29109 29097 29114 29124
subst 29096 29097 29005 29108 29125
= 28656 13
= 28655 1
* 5 28671
* 17 28674
= 29130 1
+ 5 29003
spec 26198 29003 26199
* 5 3342
+ 17234 29134
+ 26832 10111
= 29136 1
+ 5 29134
+ 17 10111
= 29139 25
= 10111 1
spec 20535 17 20536
* 59 17
= 10126 10130
refl 29143
law 29145
subst 29144 59 64 20580 29146
= 1 10126
spec 84 17 20585
subst 29148 29143 29134 29149 29146
subst 29141 29143 11867 29147 29150
subst 29141 11867 29003 29142 29151
refl 29138
law 29153
subst 29140 29134 29003 29152 29154
+ 1 10111
= 29136 29156
refl 29135
law 29158
subst 29157 17234 5 26850 29159
subst 29137 29138 29132 29155 29160
spec 26857 3342 26858
subst 29131 29135 29132 29161 29162
subst 29131 29132 29004 29133 29163
= 28655 70
refl 418
law 29166
subst 29165 417 28671 28879 29167
subst 29128 29129 29004 29164 29168
refl 419
law 29170
subst 29127 418 29004 29169 29171
subst 29093 29094 29005 29126 29172
refl 420
law 29174
subst 29092 419 29005 29173 29175
subst 29002 29006 28664 29091 29176
refl 421
law 29178
subst 29001 420 28664 29177 29179
subst 28659 28983 28920 29000 29180
subst 28659 28920 28665 28982 29181
subst 28659 28665 423 28919 29182
gen 29183
gen 29184
gen 29185
mp 427 28653 29186
intro 29187
* 23479 5
* 24088 1
s 29190
= 29189 29191
imp 29192 89
all 29193
imp 29194 89
imp 29195 89
all 29196
imp 29197 89
= 58 379
imp 29199 89
all 29200
spec 25016 193 3396
spec 235 1 3396
mp 235 29202 29203
imp 650 186
imp 24898 29205
spec 28323 17 28324
spec 29206 112 29207
+ 193 5
= 29209 17
spec 436 5 3396
+ 6 17
= 29212 1
+ 51 13
+ 168 5
= 1 29215
= 29215 1
+ 51 17
+ 29218 5
= 29219 1
+ 51 18
= 29221 231
refl 18997
law 29223
subst 29222 8 13 27017 29224
+ 29218 1
+ 51 25
= 29226 29227
spec 18999 5 19000
spec 29228 1 29229
subst 29220 18997 29214 29225 29230
= 29215 13
= 168 1
+ 5 51
spec 26198 51 26199
+ 17 51
= 1 29236
= 29236 1
s 16970
s 16972
= 29240 193
refl 29239
law 29242
subst 29241 16970 5 17229 29243
addS 5 0
law 29245
subst 29238 29239 6 29244 29246
refl 29234
law 29248
subst 29237 29234 6 29247 29249
subst 29233 29234 18995 29235 29250
refl 7
law 29252
subst 29232 6 18995 29251 29253
subst 29217 18996 29214 29231 29254
subst 29216 7 29214 29255 29253
+ 231 5
spec 18999 1 19000
spec 18998 5 29258
= 29212 42
= 6 1
spec 15 1 3396
spec 14 51 29262
= 1 29234
= 29234 1
s 7101
= 29239 193
add0 1
law 29268
refl 29266
law 29270
subst 29267 7101 1 29269 29271
addS 1 0
law 29273
subst 29265 29266 193 29272 29274
refl 24367
law 29276
subst 29264 24367 193 29275 29277
subst 29261 24367 231 29263 29278
refl 29209
law 29280
subst 29260 193 231 29279 29281
subst 29213 29257 29214 29259 29282
subst 29213 29214 7 29256 29283
subst 29213 7 17 3396 29284
mp 29210 29211 29285
intro 29286
mp 438 29208 29287
mp 1770 29288 3396
mp 2567 29204 29289
* 25150 5
s 28576
= 29291 29292
imp 29293 89
all 29294
imp 29295 89
imp 29296 89
all 29297
imp 29298 89
* 23479 1
* 23478 23478
* 23478 29301
s 29302
= 29300 29303
imp 29304 89
all 29305
= 231 23478
imp 29307 89
all 29308
imp 29309 89
spec 361 395 3396
spec 17995 379 17996
mp 10515 29312 17998
mp 3645 29313 3396
mp 29310 29311 29314
* 2261 5
s 28561
= 29316 29317
imp 29318 89
all 29319
imp 29320 89
imp 29321 89
all 29322
imp 29323 89
* 576 17
* 576 25149
* 29325 29326
+ 29327 5
* 25150 29328
= 29329 29292
imp 29330 89
all 29331
imp 29332 89
* 298 23478
* 10599 29334
+ 29335 1
spec 29322 29336 3396
* 23479 29336
* 24088 29335
s 29339
= 29338 29340
spec 29331 29335 3396
= 29329 1
* 23479 29335
+ 29344 29300
* 25150 29327
+ 29346 29291
= 29347 1
+ 29344 29303
* 25149 25149
* 25149 29350
s 29351
+ 29346 29352
= 29353 1
* 528 29335
s 29355
+ 29344 29356
* 24026 29327
s 29358
+ 29346 29359
= 29360 1
+ 23479 528
* 29362 29335
s 29363
+ 25150 24026
* 29365 29327
s 29366
* 1 29327
s 29368
= 29367 29369
= 1 24117
= 24117 1
+ 298 168
* 29373 527
s 29374
+ 576 298
* 29376 534
s 29377
= 29378 1
+ 23478 528
s 29380
= 1 29365
+ 25150 1
+ 25149 1
s 29384
= 29383 29385
spec 11 23478 3396
spec 29386 528 29387
refl 29362
law 29389
subst 29382 29362 29381 29388 29390
= 29378 193
* 29376 1
+ 586 303
= 29393 29394
+ 578 5
* 29396 1
+ 18124 59
= 29397 29398
all 29399
spec 80 298 3396
spec 29400 168 29401
spec 29395 527 29402
refl 29375
law 29404
subst 29392 29374 29380 29403 29405
subst 29379 29381 29362 29391 29406
s 9185
= 24117 29408
s 1455
= 1 29376
addS 298 17
law 29412
refl 29373
law 29414
subst 29411 29373 29410 29413 29415
= 578 193
+ 576 112
= 1 29418
refl 1455
law 29420
subst 29419 1455 127 3396 29421
refl 576
law 29423
subst 29417 127 1455 29422 29424
subst 26985 29410 29373 29416 29425
refl 24088
law 29427
subst 29409 576 29373 29426 29428
subst 29372 29375 29362 29407 29429
subst 29371 24088 29362 29430 29428
refl 29364
law 29432
subst 29370 29362 24088 29431 29433
+ 29344 29355
s 29435
+ 29346 29358
s 29437
= 29438 193
= 1 29366
* 29365 1
* 25150 1
* 24026 1
+ 29442 29443
= 29441 29444
+ 2261 5
* 29446 1
* 2261 1
+ 29448 59
= 29447 29449
all 29450
spec 80 23479 3396
spec 29451 528 29452
spec 29445 29335 29453
refl 29363
law 29455
subst 29440 29363 29435 29454 29456
refl 29436
law 29458
subst 29439 29435 29363 29457 29459
addS 29344 29355
law 29461
subst 29361 29436 29364 29460 29462
subst 29361 29364 29340 29434 29463
+ 29346 193
= 29353 29465
= 1 29358
= 29358 1
* 168 10599
* 527 29334
* 29469 29470
* 534 29326
* 1 29472
= 29473 29351
* 298 29325
= 1 29475
= 29475 1
* 298 753
* 576 23247
= 29479 586
refl 29478
law 29481
subst 29480 753 527 3396 29482
+ 10104 2469
+ 10114 29484
+ 5 29485
= 1 29479
= 29479 1
+ 5 10114
* 27545 29489
* 26965 27407
= 29491 1
+ 29489 29484
+ 27407 1
+ 17 28722
= 29494 29495
spec 26738 10114 26739
spec 29496 29484 29497
* 51 29489
* 112 29489
+ 29499 29500
* 51 27407
* 127 27407
+ 29502 29503
= 29504 1
+ 29489 29500
+ 27407 29503
= 29507 29494
= 29503 1
+ 2469 10104
+ 1 2451
= 28694 29511
spec 15 2469 3396
spec 29512 10104 29513
* 112 10114
+ 148 29515
* 127 10103
+ 146 29517
= 29518 1
+ 2469 29515
+ 2451 29517
= 29521 28694
= 29517 1
* 5 363
* 17 2533
= 29525 70
refl 29524
law 29527
subst 29526 363 10103 10168 29528
* 2469 17
* 2451 1
* 17 9526
= 29531 29532
spec 10122 112 10123
spec 29533 17 29534
* 148 17
* 146 112
= 29537 10130
refl 29536
law 29539
subst 29538 148 2469 10156 29540
= 1 29537
* 146 1
* 127 70
= 29543 29544
spec 13683 5 13684
spec 29545 17 29546
subst 29542 29536 29515 29547 29540
subst 29523 29536 29530 29541 29548
subst 29523 29530 29524 29535 29549
subst 29523 29524 10104 29529 29550
refl 29520
law 29552
subst 29522 29515 10104 29551 29553
+ 1 29517
= 29518 29555
refl 29516
law 29557
subst 29556 148 2469 10156 29558
subst 29519 29520 29510 29554 29559
* 127 25
+ 146 9526
= 29561 29562
* 379 8
+ 9394 13692
= 29564 29565
all 29566
spec 74 112 3396
spec 29567 5 29568
spec 29563 10114 29569
subst 29509 29516 29510 29560 29570
subst 29509 29510 29484 29514 29571
refl 29506
law 29573
subst 29508 29500 29484 29572 29574
+ 1 29503
= 29504 29576
= 29502 1
* 51 10114
+ 734 29579
+ 19267 28138
= 29581 1
+ 5 29579
+ 17 28138
= 29584 25
spec 56 10114 3396
refl 29583
law 29587
subst 29585 29579 10114 29586 29588
+ 1 28138
= 29581 29590
refl 29580
law 29592
subst 29591 734 5 20635 29593
subst 29582 29583 29489 29589 29594
spec 28158 10114 28159
subst 29578 29580 29489 29595 29596
refl 29501
law 29598
subst 29577 29499 29489 29597 29599
subst 29505 29506 29493 29575 29600
spec 28253 29489 28254
subst 29492 29501 29493 29601 29602
subst 29492 29493 29486 29498 29603
* 27545 753
* 26965 23247
= 29606 28251
= 23247 1
* 29218 5
* 27545 17
= 29610 1
+ 734 69
+ 19267 363
= 29613 1
+ 5 69
+ 17 363
= 29616 25
refl 29615
law 29618
subst 29617 69 10114 10133 29619
= 29613 29031
refl 29612
law 29622
subst 29621 734 5 20635 29623
subst 29614 29615 29489 29620 29624
= 28232 28235
spec 19331 17 19332
spec 29626 5 29627
subst 29611 29612 29489 29625 29628
= 23247 3342
= 298 1
spec 24713 51 24714
= 1 27724
= 27724 1
= 27728 193
add0 17
law 29636
refl 29240
law 29638
subst 29635 16972 17 29637 29639
addS 17 0
law 29641
subst 29634 29240 168 29640 29642
refl 29236
law 29644
subst 29633 29236 168 29643 29645
subst 29631 29236 29218 29632 29646
refl 753
law 29648
subst 29630 168 29218 29647 29649
subst 29608 29609 29489 29629 29650
refl 29605
law 29652
subst 29607 753 29489 29651 29653
* 1 23247
= 29479 29655
subst 29656 298 27545 27741 29482
subst 29488 29605 29490 29654 29657
subst 29488 29490 29486 29604 29658
subst 29487 29478 29486 29659 29482
+ 5 2469
* 29218 29661
+ 17 2451
* 27545 29663
= 29664 1
+ 10114 10104
+ 29661 29666
+ 10103 13653
+ 29663 29668
= 29669 1
+ 2469 29666
+ 5 29671
+ 2451 29668
+ 17 29673
= 29674 25
= 29673 1
+ 10114 29510
+ 2451 13653
+ 10103 29678
= 29679 28722
refl 29677
law 29681
subst 29680 29510 29484 29514 29682
+ 2451 28722
+ 10103 28694
= 29684 29685
+ 5869 8
+ 5869 1
+ 5 29688
= 29687 29689
all 29690
spec 34 2469 3396
spec 29691 10114 29692
spec 29686 10104 29693
subst 29676 29677 29485 29683 29694
refl 29672
law 29696
subst 29675 29671 29485 29695 29697
+ 29663 1
+ 17 28694
= 29699 29700
spec 26738 2469 26739
spec 29701 29666 29702
subst 29670 29672 29486 29698 29703
* 51 29661
* 17 29661
+ 29705 29706
* 51 29663
* 112 29663
+ 29708 29709
= 29710 1
+ 29661 29706
+ 29663 29709
= 29713 29699
= 29709 1
+ 69 10111
+ 363 10112
= 29717 1
+ 10114 10111
+ 10103 10112
= 29720 28722
refl 29719
law 29722
subst 29721 10111 10104 10150 29723
+ 1 10112
= 29717 29725
refl 29716
law 29727
subst 29726 69 10114 10133 29728
subst 29718 29719 29666 29724 29729
* 112 25
+ 363 253
= 29731 29732
spec 27603 5 27604
spec 29733 2469 29734
subst 29715 29716 29666 29730 29735
refl 29712
law 29737
subst 29714 29706 29666 29736 29738
+ 1 29709
= 29710 29740
= 29708 1
+ 734 28812
* 51 2451
+ 19267 29744
= 29745 1
+ 5 28812
+ 17 29744
= 29748 25
spec 56 2469 3396
refl 29747
law 29751
subst 29749 28812 2469 29750 29752
+ 1 29744
= 29745 29754
refl 29743
law 29756
subst 29755 734 5 20635 29757
subst 29746 29747 29661 29753 29758
spec 28158 2469 28159
subst 29742 29743 29661 29759 29760
refl 29707
law 29762
subst 29741 29705 29661 29761 29763
subst 29711 29712 29667 29739 29764
spec 29626 29661 29627
subst 29665 29707 29667 29765 29766
subst 29665 29667 29486 29704 29767
* 29218 10599
* 27545 29325
= 29770 28232
= 29325 1
* 27545 5
* 26965 17
= 29774 1
+ 734 148
+ 19267 146
= 29777 1
+ 5 148
+ 17 146
= 29780 25
refl 29779
law 29782
subst 29781 148 2469 10156 29783
+ 1 146
= 29777 29785
refl 29776
law 29787
subst 29786 734 5 20635 29788
subst 29778 29779 29661 29784 29789
spec 28253 5 28254
subst 29775 29776 29661 29790 29791
= 29325 3342
refl 10599
law 29794
subst 29793 298 27545 27741 29795
subst 29772 29773 29661 29792 29796
refl 29769
law 29798
subst 29771 10599 29661 29797 29799
* 1 29325
= 29475 29801
refl 29469
law 29803
subst 29802 168 29218 29647 29804
subst 29477 29769 29662 29800 29805
subst 29477 29662 29486 29768 29806
subst 29477 29486 29478 29660 29807
subst 29477 29478 23478 29483 29808
subst 29476 29469 23478 29809 29804
* 25149 1
= 29811 29351
= 1 29472
= 29472 1
* 527 298
* 29815 23478
* 534 576
* 29817 25149
* 1 25149
= 29818 29819
spec 17822 298 17823
refl 29816
law 29822
subst 29820 29815 23478 29821 29823
= 1 29818
* 29817 1
* 534 586
= 29826 29827
spec 17848 298 17849
spec 29828 23478 29829
subst 29825 29816 29470 29830 29823
subst 29814 29816 29301 29824 29831
refl 29470
law 29833
subst 29813 29470 29301 29832 29834
refl 29302
law 29836
subst 29812 29301 29470 29835 29837
subst 29474 23478 29469 29810 29838
* 29325 1
* 24026 29840
* 29475 17308
= 29841 29842
* 24072 59
* 583 9207
= 29844 29845
all 29846
* 19245 59
* 1376 70
= 29848 29849
all 29850
all 29851
spec 369 168 3396
spec 29852 527 29853
spec 29847 10599 29854
spec 29843 29334 29855
subst 29468 29471 29302 29839 29856
refl 29355
law 29858
subst 29467 29355 29302 29857 29859
refl 29349
law 29861
subst 29466 29302 29355 29860 29862
subst 29354 29357 29340 29464 29863
+ 29346 1
= 29347 29865
refl 29345
law 29867
subst 29866 29300 29303 3396 29868
subst 29348 29349 29340 29864 29869
+ 29327 1
* 25150 29871
+ 29346 29442
= 29872 29873
* 2261 8
+ 29316 29448
= 29875 29876
all 29877
spec 74 23479 3396
spec 29878 29335 29879
spec 29874 1 29880
subst 29343 29345 29340 29870 29881
mp 29341 29342 29882
intro 29883
mp 29333 29337 29884
intro 29885
mp 29324 3396 29886
intro 29887
gen 29888
mp 29306 29315 29889
intro 29890
dne 29891
mp 29299 3396 29892
intro 29893
gen 29894
mp 29201 29290 29895
intro 29896
dne 29897
mp 29198 3396 29898
intro 29899
gen 29900
mp 393 3396 29901
intro 29902
dne 29903
intro 29904
intro 29905
intro 29906
intro 29907
gen 29908
gen 29909
gen 29910
gen 29911
mp 416 29188 29912
intro 29913
* 2533 69
= 29915 1
* 112 83
* 112 69
* 127 29918
= 29919 1
* 112 20534
* 146 148
= 1 29922
spec 29545 70 29546
refl 365
law 29925
subst 29923 365 29921 29924 29926
= 29919 9526
= 29918 1
= 1 10151
= 10151 1
= 10151 70
refl 20534
law 29933
subst 29932 70 3342 13740 29934
subst 29931 29134 29003 29152 29935
subst 29930 20534 29003 29936 29934
* 17 64
= 29515 1
* 1 69
= 29524 59
refl 29940
law 29942
subst 29941 69 10114 10133 29943
* 3342 5
spec 13733 5 13734
* 70 5
= 29536 3342
refl 29947
law 29949
subst 29948 70 3342 13740 29950
= 1 29536
spec 10121 5 13745
subst 29952 29947 29938 29953 29950
subst 29939 29947 29945 29951 29954
subst 29939 29945 29940 29946 29955
subst 29939 29940 29003 29944 29956
= 29918 253
refl 83
law 29959
subst 29958 59 64 20580 29960
subst 29929 29938 29003 29957 29961
subst 29929 29003 20534 29937 29962
refl 29917
law 29964
subst 29928 83 20534 29963 29965
subst 29920 29921 365 29927 29966
spec 13679 59 13685
subst 29916 29917 365 29967 29968
gen 29969
gen 29970
gen 29971
gen 29972
mp 370 29914 29973
intro 29974
spec 352 1 3396
mp 244 29976 3396
* 17 28660
s 29978
= 1403 29979
imp 29980 89
all 29981
imp 29982 89
s 59
* 6 29984
= 29985 356
spec 29981 29984 3396
s 64
* 193 29988
* 1 1
* 1 29990
s 29991
= 29989 29992
subst 11472 5 193 3396 11599
* 6 5
s 29995
* 23714 29996
= 29997 1
+ 29990 29991
+ 29990 29999
+ 29990 30000
+ 1 30001
+ 1 30002
+ 1 30003
+ 51 30004
+ 51 30005
* 193 193
* 193 30007
s 30008
* 6 6
* 6 30010
s 30011
= 1 30012
= 30012 1
+ 30005 51
+ 354 355
+ 354 30016
+ 354 30017
+ 5 30018
+ 5 30019
+ 5 30020
+ 51 30021
+ 30022 51
= 30023 1
+ 30004 51
+ 51 30025
+ 30021 51
+ 51 30027
= 30028 231
= 30027 1
+ 51 30003
+ 1 30031
spec 28188 30003 28190
+ 30003 51
+ 1 30034
+ 30020 51
+ 5 30036
= 30037 8
= 30036 1
+ 51 30002
+ 1 30040
spec 28188 30002 28190
+ 30002 51
+ 1 30043
+ 30019 51
+ 5 30045
= 30046 8
= 30045 1
+ 51 30001
+ 1 30049
spec 28188 30001 28190
+ 30001 51
+ 1 30052
+ 30018 51
+ 5 30054
= 30055 8
= 30054 1
+ 51 30000
+ 29990 30058
+ 354 231
+ 354 1
+ 51 30061
= 30060 30062
+ 28660 8
+ 28660 1
+ 5 30065
= 30064 30066
all 30067
spec 34 29990 3396
spec 30068 51 30069
spec 30063 30000 30070
+ 30000 51
+ 29990 30072
+ 30017 51
+ 354 30074
= 30075 30061
= 30074 1
+ 51 29999
+ 29990 30078
spec 30063 29999 30070
+ 29999 51
+ 29990 30081
+ 30016 51
+ 354 30083
= 30084 30061
= 30083 1
+ 51 29991
+ 29990 30087
spec 30063 29991 30070
+ 29991 51
+ 29990 30090
+ 355 51
+ 354 30092
= 30093 30061
+ 355 1
+ 1 355
= 30095 30096
spec 15 29991 3396
spec 30097 51 30098
refl 30091
law 30100
subst 30094 30090 30087 30099 30101
+ 30016 1
+ 354 30095
= 30103 30104
+ 28660 5
+ 30106 1
= 30107 30064
all 30108
spec 23 29990 3396
spec 30109 29991 30110
spec 30105 51 30111
subst 30086 30091 30088 30102 30112
subst 30086 30088 30078 30089 30113
refl 30082
law 30115
subst 30085 30081 30078 30114 30116
+ 30017 1
+ 354 30103
= 30118 30119
spec 30109 29999 30110
spec 30120 51 30121
subst 30077 30082 30079 30117 30122
subst 30077 30079 30058 30080 30123
refl 30073
law 30125
subst 30076 30072 30058 30124 30126
+ 30018 1
+ 354 30118
= 30128 30129
spec 30109 30000 30110
spec 30130 51 30131
subst 30057 30073 30059 30127 30132
subst 30057 30059 30049 30071 30133
refl 30053
law 30135
subst 30056 30052 30049 30134 30136
+ 30019 1
+ 5 30128
= 30138 30139
spec 22 30001 26779
spec 30140 51 30141
subst 30048 30053 30050 30137 30142
subst 30048 30050 30040 30051 30143
refl 30044
law 30145
subst 30047 30043 30040 30144 30146
+ 30020 1
+ 5 30138
= 30148 30149
spec 22 30002 26779
spec 30150 51 30151
subst 30039 30044 30041 30147 30152
subst 30039 30041 30031 30042 30153
refl 30035
law 30155
subst 30038 30034 30031 30154 30156
+ 30021 1
+ 5 30148
= 30158 30159
spec 22 30003 26779
spec 30160 51 30161
subst 30030 30035 30032 30157 30162
subst 30030 30032 30005 30033 30163
refl 30026
law 30165
subst 30029 30025 30005 30164 30166
+ 30022 1
+ 51 30158
= 30168 30169
spec 18999 30004 19000
spec 30170 51 30171
subst 30024 30026 30006 30167 30172
s 30005
= 1 30023
+ 30005 0
s 30176
+ 30022 0
s 30178
= 30179 193
add0 30005
law 30181
refl 30177
law 30183
subst 30180 30176 30005 30182 30184
addS 30005 0
law 30186
subst 30024 30177 30174 30185 30187
refl 30015
law 30189
subst 30175 30015 30174 30188 30190
= 30012 193
= 30011 1
+ 1 29990
+ 1 30194
+ 51 30195
* 231 30196
+ 5 354
+ 5 30198
+ 51 30199
* 18995 30200
= 30201 1
+ 1 30000
+ 30196 30203
+ 5 30017
+ 30200 30205
= 30206 1
+ 30195 30203
+ 51 30208
+ 30199 30205
+ 51 30210
= 30211 231
= 30210 1
+ 30194 30203
+ 1 30214
+ 30198 30205
+ 5 30216
= 30217 8
= 30216 1
+ 29990 30203
+ 1 30220
+ 354 30205
+ 5 30222
= 30223 8
+ 354 8
+ 5 30061
= 30225 30226
spec 30068 1 30069
spec 30227 30000 30228
refl 30221
law 30230
subst 30224 30220 30002 30229 30231
+ 30198 1
= 30233 30226
spec 22 29990 26779
spec 30234 30203 30235
subst 30219 30221 30003 30232 30236
refl 30215
law 30238
subst 30218 30214 30003 30237 30239
+ 30199 1
+ 5 30233
= 30241 30242
spec 22 30194 26779
spec 30243 30203 30244
subst 30213 30215 30004 30240 30245
refl 30209
law 30247
subst 30212 30208 30004 30246 30248
+ 30200 1
+ 51 30241
= 30250 30251
spec 18999 30195 19000
spec 30252 30203 30253
subst 30207 30209 30005 30249 30254
* 51 30196
* 1 30196
+ 30256 30257
* 51 30200
* 5 30200
+ 30259 30260
= 30261 1
+ 30196 30257
+ 30200 30260
= 30264 30250
= 30260 1
* 1 30195
+ 52 30267
* 5 30199
+ 17234 30269
= 30270 1
+ 1 30267
+ 5 30269
= 30273 8
= 30269 1
* 1 30194
+ 29990 30276
* 5 30198
+ 354 30278
= 30279 30061
* 5 8
+ 354 59
= 30281 30282
spec 73 1 26878
spec 30283 29990 30284
refl 30277
law 30286
subst 30280 30276 29999 30285 30287
spec 30283 30194 30284
subst 30275 30277 30000 30288 30289
refl 30272
law 30291
subst 30274 30267 30000 30290 30292
+ 1 30269
= 30270 30294
refl 30268
law 30296
subst 30295 52 1 17237 30297
subst 30271 30272 30203 30293 30298
spec 26892 30195 26893
subst 30266 30268 30203 30299 30300
refl 30263
law 30302
subst 30265 30257 30203 30301 30303
+ 1 30260
= 30261 30305
= 30259 1
* 51 30195
+ 11184 30308
* 51 30199
+ 11184 30310
= 30311 1
+ 51 30308
+ 51 30310
= 30314 231
= 30310 1
* 51 30194
+ 55 30317
* 51 30198
+ 734 30319
= 30320 1
+ 1 30317
+ 5 30319
= 30323 8
= 30319 1
* 51 29990
+ 55 30326
* 51 354
+ 734 30328
= 30329 1
+ 1 30326
+ 5 30328
= 30332 8
spec 56 29990 3396
refl 30331
law 30335
subst 30333 30326 29990 30334 30336
+ 1 30328
= 30329 30338
refl 30327
law 30340
subst 30339 55 1 21008 30341
subst 30330 30331 30194 30337 30342
spec 20469 1 20470
spec 20468 29990 30344
subst 30325 30327 30194 30343 30345
refl 30322
law 30347
subst 30324 30317 30194 30346 30348
+ 1 30319
= 30320 30350
refl 30318
law 30352
subst 30351 55 1 21008 30353
subst 30321 30322 30195 30349 30354
spec 20468 30194 30344
subst 30316 30318 30195 30355 30356
refl 30313
law 30358
subst 30315 30308 30195 30357 30359
+ 1 30310
= 30311 30361
refl 30309
law 30363
subst 30362 11184 51 11342 30364
subst 30312 30313 30196 30360 30365
spec 28830 30195 28831
subst 30307 30309 30196 30366 30367
refl 30258
law 30369
subst 30306 30256 30196 30368 30370
subst 30262 30263 30204 30304 30371
spec 19331 1 19332
spec 19330 30196 30373
subst 30202 30258 30204 30372 30374
subst 30202 30204 30005 30255 30375
* 231 30007
* 18995 30010
= 30378 19328
= 30010 1
* 231 231
* 18995 18995
= 30382 1
+ 231 30194
spec 18998 30194 29258
* 1 231
+ 28828 30386
* 51 18995
* 5 18995
+ 30388 30389
= 30390 1
+ 231 30386
+ 18995 30389
= 30393 18996
= 30389 1
+ 52 29990
+ 17234 354
+ 1 354
= 30397 30398
refl 30396
law 30400
subst 30399 52 1 17237 30401
spec 26892 1 26893
subst 30395 30396 30194 30402 30403
refl 30392
law 30405
subst 30394 30386 30194 30404 30406
+ 1 30389
= 30390 30408
= 30388 1
+ 11184 734
= 30411 1
+ 51 55
+ 51 734
= 30414 231
refl 30413
law 30416
subst 30415 55 1 21008 30417
+ 1 734
= 30411 30419
refl 28829
law 30421
subst 30420 11184 51 11342 30422
subst 30412 30413 231 30418 30423
spec 28830 1 28831
subst 30410 28829 231 30424 30425
refl 30387
law 30427
subst 30409 28828 231 30426 30428
subst 30391 30392 30384 30407 30429
spec 19330 231 30373
subst 30383 30387 30384 30430 30431
subst 30383 30384 30196 30385 30432
* 231 193
* 18995 6
= 30435 19328
refl 30434
law 30437
subst 30436 193 231 29279 30438
* 1 6
= 30010 30440
refl 30007
law 30442
subst 30441 193 231 29279 30443
subst 30380 30434 30381 30439 30444
subst 30380 30381 30196 30433 30445
refl 30377
law 30447
subst 30379 30007 30196 30446 30448
* 1 30010
= 30011 30450
refl 30008
law 30452
subst 30451 193 231 29279 30453
subst 30193 30377 30197 30449 30454
subst 30193 30197 30005 30376 30455
refl 30009
law 30457
subst 30192 30008 30005 30456 30458
subst 30014 30174 30015 30191 30459
subst 30014 30015 30006 30173 30460
subst 30013 30009 30006 30461 30458
+ 51 231
+ 51 30194
* 30463 30464
+ 51 18995
+ 51 30198
* 30466 30467
= 30468 1
+ 1 30203
+ 51 30470
+ 30464 30471
+ 5 30205
+ 51 30473
+ 30467 30474
= 30475 1
+ 30194 30471
+ 51 30477
+ 30198 30474
+ 51 30479
= 30480 231
= 30479 1
+ 29990 30471
+ 1 30483
+ 354 30474
+ 5 30485
= 30486 8
= 30485 1
+ 29990 30470
+ 51 30489
+ 354 30473
+ 51 30491
= 30492 231
= 30491 1
spec 30227 30203 30228
subst 30494 30221 30003 30232 30495
refl 30490
law 30497
subst 30493 30489 30003 30496 30498
spec 30063 30470 30070
subst 30488 30490 30031 30499 30500
refl 30484
law 30502
subst 30487 30483 30031 30501 30503
spec 30234 30471 30235
subst 30482 30484 30032 30504 30505
subst 30482 30032 30005 30033 30506
refl 30478
law 30508
subst 30481 30477 30005 30507 30509
+ 30467 1
+ 51 30233
= 30511 30512
spec 18999 30194 19000
spec 30513 30471 30514
subst 30476 30478 30006 30510 30515
* 51 30464
* 231 30464
+ 30517 30518
* 51 30467
* 18995 30467
+ 30520 30521
= 30522 1
+ 30464 30518
+ 30467 30521
= 30525 30511
= 30521 1
+ 1 29999
+ 30464 30528
+ 5 30016
+ 30467 30530
= 30531 1
+ 30194 30528
+ 51 30533
+ 30198 30530
+ 51 30535
= 30536 231
= 30535 1
+ 29990 30528
+ 1 30539
+ 354 30530
+ 5 30541
= 30542 8
spec 30227 29999 30228
refl 30540
law 30545
subst 30543 30539 30203 30544 30546
spec 30234 30528 30235
subst 30538 30540 30470 30547 30548
refl 30534
law 30550
subst 30537 30533 30470 30549 30551
spec 30513 30528 30514
subst 30532 30534 30471 30552 30553
* 1 30464
+ 30517 30555
* 5 30467
+ 30520 30557
= 30558 1
+ 30464 30555
+ 30467 30557
= 30561 30511
= 30557 1
+ 52 30276
+ 17234 30278
= 30565 1
+ 1 30276
+ 5 30278
= 30568 8
refl 30567
law 30570
subst 30569 30276 29999 30285 30571
+ 1 30278
= 30565 30573
refl 30564
law 30575
subst 30574 52 1 17237 30576
subst 30566 30567 30528 30572 30577
spec 26892 30194 26893
subst 30563 30564 30528 30578 30579
refl 30560
law 30581
subst 30562 30555 30528 30580 30582
+ 1 30557
= 30558 30584
= 30520 1
+ 11184 30317
+ 11184 30319
= 30588 1
+ 51 30317
+ 51 30319
= 30591 231
refl 30590
law 30593
subst 30592 30317 30194 30346 30594
= 30588 30350
refl 30587
law 30597
subst 30596 11184 51 11342 30598
subst 30589 30590 30464 30595 30599
spec 28830 30194 28831
subst 30586 30587 30464 30600 30601
refl 30556
law 30603
subst 30585 30517 30464 30602 30604
subst 30559 30560 30529 30583 30605
spec 19330 30464 30373
subst 30527 30556 30529 30606 30607
subst 30527 30529 30471 30554 30608
refl 30524
law 30610
subst 30526 30518 30471 30609 30611
+ 1 30521
= 30522 30613
refl 30519
law 30615
subst 30614 30517 30464 30602 30616
subst 30523 30524 30472 30612 30617
* 30466 1
+ 55 19328
= 30619 30620
spec 19331 231 19332
spec 30621 30464 30622
subst 30469 30519 30472 30618 30623
subst 30469 30472 30006 30516 30624
* 193 1
s 30626
* 30463 30627
* 30466 29996
= 30629 30619
= 29996 1
+ 30194 51
+ 30198 51
= 30633 1
+ 51 29990
+ 1 30635
spec 28188 29990 28190
+ 29990 51
+ 1 30638
+ 354 51
+ 5 30640
= 30641 8
= 30061 30398
spec 15 29990 3396
spec 30643 51 30644
refl 30639
law 30646
subst 30642 30638 30635 30645 30647
spec 30234 51 30235
subst 30634 30639 30636 30648 30649
subst 30634 30636 30464 30637 30650
s 30194
= 1 30633
+ 30194 0
s 30654
+ 30198 0
s 30656
= 30657 193
add0 30194
law 30659
refl 30655
law 30661
subst 30658 30654 30194 30660 30662
addS 30194 0
law 30664
subst 30634 30655 30652 30663 30665
refl 30632
law 30667
subst 30653 30632 30652 30666 30668
= 29996 193
= 29995 1
* 231 1
* 18995 5
= 30673 1
+ 55 29990
+ 734 354
= 30676 30398
refl 30675
law 30678
subst 30677 55 1 21008 30679
spec 19330 1 30373
subst 30674 30675 30194 30680 30681
= 29995 64
refl 30626
law 30684
subst 30683 193 231 29279 30685
subst 30671 30672 30194 30682 30686
refl 30627
law 30688
subst 30670 30626 30194 30687 30689
subst 30631 30652 30632 30669 30690
subst 30631 30632 30464 30651 30691
refl 30628
law 30693
subst 30630 30627 30464 30692 30694
* 1 29996
= 29997 30696
s 193
= 23714 1
+ 231 51
+ 18995 51
= 30701 1
+ 51 24367
+ 51 29234
= 30704 231
refl 30703
law 30706
subst 30705 24367 231 29263 30707
spec 18998 51 29258
subst 30702 30703 30463 30708 30709
s 231
= 1 30701
+ 231 0
s 30713
+ 18995 0
s 30715
= 30716 193
add0 231
law 30718
refl 30714
law 30720
subst 30717 30713 231 30719 30721
addS 231 0
law 30723
subst 30702 30714 30711 30722 30724
refl 30700
law 30726
subst 30712 30700 30711 30725 30727
= 23714 193
refl 30698
law 30730
subst 30729 193 231 29279 30731
subst 30699 30711 30700 30728 30732
subst 30699 30700 30463 30710 30733
* 30698 30627
refl 30735
law 30736
subst 30697 30698 30463 30734 30737
subst 29998 30628 30465 30695 30738
subst 29998 30465 30006 30625 30739
subst 29998 30006 30009 30462 30740
subst 29993 193 5 29994 30741
mp 29986 29987 30742
intro 30743
mp 29983 3396 30744
intro 30745
gen 30746
mp 196 29977 30747
intro 30748
dne 30749
intro 30750
gen 30751
mp 362 29975 30752
intro 30753
spec 3646 1 3647
mp 244 30755 3396
mp 3633 30756 14942
intro 30757
mp 192 14954 30758
intro 30759
gen 30760
mp 353 30754 30761
intro 30762
imp 331 89
all 30764
= 25500 17
imp 30766 89
all 30767
imp 30768 89
imp 30769 89
imp 631 30770
imp 30771 89
imp 30772 89
all 30773
imp 30774 89
* 193 5
spec 315 30776 3396
spec 30775 17 30777
imp 639 89
all 30779
imp 30780 89
spec 30779 1 3396
imp 25507 639
* 396 1
+ 30784 5
= 30785 527
imp 30786 89
all 30787
imp 30788 89
imp 30789 89
imp 23212 30790
imp 30791 89
imp 30792 23221
all 30793
= 324 534
imp 30795 89
all 30796
imp 30797 89
imp 30798 89
imp 322 30799
imp 30800 89
= 534 333
imp 30802 89
all 30803
imp 30804 89
imp 30805 89
imp 322 30806
imp 30807 89
imp 30801 30808
all 30809
all 30810
spec 344 112 3396
spec 30811 17 30812
spec 30794 5 30813
spec 30783 1 30814
mp 331 30815 3396
mp 340 30782 30816
intro 30817
mp 30781 3396 30818
intro 30819
gen 30820
mp 30765 30778 30821
intro 30822
dne 30823
gen 30824
gen 30825
gen 30826
mp 351 30763 30827
intro 30828
mp 330 3396 25646
intro 30830
dne 30831
mp 322 3396 30832
mp 328 3396 3396
intro 30834
intro 30835
mp 330 3396 30836
intro 30837
dne 30838
spec 479 1 3396
= 1 25659
subst 30841 324 127 3396 25667
subst 2829 324 333 25668 30842
mp 334 30840 30843
intro 30844
mp 481 3396 30845
intro 30846
gen 30847
mp 327 30839 30848
intro 30849
dne 30850
mp 337 30833 30851
intro 30852
intro 30853
gen 30854
gen 30855
gen 30856
gen 30857
mp 345 30829 30858
intro 30859
= 304 168
imp 30861 89
all 30862
imp 30863 89
imp 30864 89
imp 302 30865
imp 30866 89
imp 30867 89
all 30868
imp 30869 89
imp 314 30870
all 30871
= 7 168
imp 30873 89
all 30874
imp 30875 89
+ 1403 5
= 30877 0
imp 30878 89
all 30879
imp 30880 89
imp 30881 89
imp 30876 30882
imp 30883 89
imp 30884 89
all 30885
imp 30886 89
ind 314
+ 58 0
= 30889 0
imp 30890 89
all 30891
imp 30892 89
imp 30893 89
imp 235 30894
imp 30895 89
spec 30885 0 3396
mp 235 3396 29203
* 193 0
+ 30899 0
= 30900 0
spec 30891 0 3396
* 6 0
+ 30903 0
= 30904 1
mul0 193
law 30906
add0 30899
law 30908
subst 30905 30899 0 30907 30909
mp 30901 30902 30910
intro 30911
mp 30893 30898 30912
intro 30913
mp 30896 30897 30914
intro 30915
mp 30887 30888 30916
+ 586 5
= 30918 298
imp 30919 89
all 30920
imp 30921 89
imp 30922 89
imp 16764 30923
imp 30924 89
imp 30925 89
all 30926
imp 30927 89
mp 308 3396 3396
intro 30929
intro 30930
mp 310 3396 30931
intro 30932
dne 30933
+ 18124 5
= 30935 576
imp 30936 89
all 30937
imp 30938 89
imp 30939 89
imp 28424 30940
imp 30941 89
imp 30942 89
all 30943
imp 30944 89
= 6 298
imp 30946 89
= 15760 576
imp 30948 89
all 30949
imp 30950 89
+ 586 168
= 30952 298
imp 30953 89
all 30954
imp 30955 89
imp 30956 89
imp 30951 30957
imp 30958 89
spec 30943 6 3396
imp 29233 89
imp 30961 15830
imp 10726 30962
spec 210 6 3396
spec 30963 298 30964
mp 24915 30965 3396
mp 30947 30966 3396
mp 30951 3396 30967
+ 303 6
= 30969 168
spec 30954 1 3396
+ 583 168
= 30972 1
s 304
s 25689
= 30975 193
refl 30974
law 30977
subst 30976 304 17 3396 30978
addS 303 5
law 30980
subst 30973 30974 168 30979 30981
mp 30970 30971 30982
intro 30983
mp 30956 30968 30984
intro 30985
mp 30959 30960 30986
intro 30987
mp 30945 3396 30988
intro 30989
+ 586 0
= 30991 298
imp 30992 89
all 30993
imp 30994 89
imp 30995 89
imp 10519 30996
imp 30997 89
spec 30943 0 3396
spec 235 112 3396
mp 10519 3396 31000
* 298 193
+ 31002 0
= 31003 168
spec 30993 193 3396
+ 26084 0
= 31006 1
+ 303 298
= 25929 1
+ 64 1
+ 64 168
= 31010 31011
= 1 576
= 1 168
refl 6
law 31015
subst 31014 6 298 3396 31016
refl 298
law 31018
subst 31013 298 6 31017 31019
+ 58 6
refl 31021
law 31022
subst 31012 6 298 31020 31023
subst 31009 30969 168 30982 31024
mulS 298 1
law 31026
add0 31002
law 31028
subst 31007 31002 31008 31027 31029
subst 31007 31008 168 31025 31030
mp 31004 31005 31031
intro 31032
mp 30995 31001 31033
intro 31034
mp 30998 30999 31035
intro 31036
mp 30945 3396 31037
intro 31038
mp 30947 30990 31039
intro 31040
dne 31041
mp 30945 3396 31042
intro 31043
gen 31044
mp 307 30934 31045
intro 31046
dne 31047
intro 31048
mp 310 3396 25820
intro 31050
dne 31051
mp 302 31049 31052
mp 30928 3396 31053
intro 31054
gen 31055
mp 313 3396 31056
intro 31057
dne 31058
intro 31059
gen 31060
mp 30872 30917 31061
gen 31062
mp 316 30860 31063
intro 31064
imp 15835 283
imp 244 31066
all 31067
imp 31068 287
imp 31069 89
imp 31070 89
imp 244 31071
imp 31072 89
imp 31073 89
all 31074
imp 31075 89
imp 295 31076
all 31077
imp 14881 283
imp 244 31079
all 31080
imp 31081 200
imp 31082 89
imp 31083 89
imp 244 31084
imp 31085 89
imp 31086 89
all 31087
imp 31088 89
ind 295
= 59 168
imp 31091 89
all 31092
imp 31093 89
imp 14881 31094
imp 244 31095
all 31096
imp 102 89
imp 31097 31098
imp 31099 89
imp 31100 89
imp 235 31101
imp 31102 89
spec 31087 193 3396
= 231 0
imp 31105 89
all 31106
imp 31107 89
spec 181 0 3396
spec 10209 1 10210
spec 10208 0 31110
mp 244 31111 3396
mp 14881 31112 3396
mp 31108 31109 31113
intro 31114
dne 31115
intro 31116
intro 31117
gen 31118
mp 31097 3396 31119
mp 102 31120 25482
intro 31121
mp 31100 30898 31122
intro 31123
mp 31103 31104 31124
intro 31125
mp 31089 31090 31126
= 8 576
imp 31128 89
all 31129
imp 31130 89
imp 31131 283
imp 244 31132
all 31133
imp 650 89
imp 31134 31135
imp 31136 89
imp 31137 89
imp 244 31138
imp 31139 89
imp 31140 89
all 31141
imp 31142 89
* 5 168
= 231 31144
imp 31145 89
all 31146
imp 31147 89
* 17 298
= 59 31149
imp 31150 89
all 31151
imp 31152 89
imp 15835 31153
imp 244 31154
all 31155
= 113 31144
imp 31157 89
all 31158
imp 31159 89
imp 31160 89
imp 31156 31161
imp 31162 89
imp 31163 89
imp 31148 31164
imp 31165 89
spec 31141 30440 3396
spec 251 1 3396
spec 250 6 31168
mp 244 31169 3396
spec 235 5 3396
mp 10204 31170 31171
mp 31148 3396 31172
imp 31014 89
= 70 112
imp 31175 89
all 31176
imp 31177 89
= 70 148
imp 31179 89
all 31180
imp 31181 89
imp 31178 31182
spec 264 1 3396
spec 263 5 31184
spec 31183 168 31185
imp 378 431
imp 244 31187
spec 31188 1 3396
mp 244 31189 3396
spec 266 17 28542
spec 209 168 26172
mp 15835 31192 3396
mp 31174 31193 3396
mp 302 31191 31194
mp 279 31190 31195
mp 283 31186 31196
mp 31153 3396 31197
intro 31198
= 64 31144
spec 31151 5 3396
= 3342 31149
subst 10476 1 168 3396 10485
* 1 298
= 303 31204
spec 66 168 3396
spec 31205 5 31206
subst 31202 168 1 31203 31207
mp 31200 31201 31208
intro 31209
mp 31153 3396 31210
intro 31211
mp 31174 31199 31212
intro 31213
dne 31214
intro 31215
intro 31216
gen 31217
mp 31156 3396 31218
= 8 31144
imp 31220 89
all 31221
imp 31222 89
spec 24705 1 24706
spec 26326 30440 31224
mp 121 31225 3396
spec 274 1 3396
spec 273 6 31227
mp 10204 31228 31171
mp 31223 31226 31229
mp 31160 31219 31230
intro 31231
mp 31163 31173 31232
intro 31233
mp 31166 31167 31234
intro 31235
intro 31236
mp 121 3396 3396
intro 31238
intro 31239
mp 288 3396 31240
intro 31241
dne 31242
mp 121 31237 31243
intro 31244
mp 286 3396 3396
intro 31246
intro 31247
mp 288 3396 31248
intro 31249
dne 31250
mp 286 31245 31251
intro 31252
mp 289 3396 3396
intro 31254
intro 31255
mp 291 3396 31256
intro 31257
dne 31258
mp 289 31253 31259
intro 31260
mp 291 3396 24876
intro 31262
dne 31263
mp 244 31261 31264
intro 31265
mp 292 31266 3396
mp 31143 3396 31267
intro 31268
gen 31269
mp 294 3396 31270
intro 31271
dne 31272
intro 31273
gen 31274
mp 31078 31127 31275
gen 31276
mp 297 31065 31277
intro 31278
+ 26832 1
= 31280 69
imp 31281 89
all 31282
imp 31283 89
= 25 26832
imp 31285 89
all 31286
imp 31287 89
= 113 27590
imp 31289 89
all 31290
imp 31291 89
+ 27590 1
= 31293 5
imp 31294 89
all 31295
imp 31296 89
imp 31297 121
imp 31292 31298
spec 26327 17234 26328
spec 31299 59 31300
= 5 17234
spec 26179 17234 26180
= 1 26832
refl 17234
law 31305
subst 31304 17234 5 26850 31306
mp 31302 31303 31307
mp 31288 31301 31308
= 31293 148
imp 31310 89
all 31311
imp 31312 89
imp 244 31313
imp 16508 31314
= 147 2543
imp 31316 89
all 31317
imp 31318 89
imp 108 31319
imp 16564 31320
all 31321
+ 17328 1
= 31323 148
imp 31324 89
all 31325
imp 31326 89
imp 108 31327
imp 10566 31328
all 31329
all 31330
spec 157 5 3396
spec 31331 5 31332
spec 31322 51 31333
spec 31315 1 31334
mp 16942 31335 24909
mp 244 31336 3396
mp 31284 31309 31337
intro 31338
gen 31339
gen 31340
mp 275 31279 31341
intro 31342
+ 29236 1
= 31344 29234
imp 31345 89
all 31346
imp 31347 89
= 19403 18
imp 31349 89
all 31350
imp 31351 89
imp 31352 26324
all 31353
spec 166 5 3396
spec 31354 1 31355
spec 164 51 31356
= 169 29234
imp 31358 89
all 31359
imp 31360 89
= 31344 168
imp 31362 89
all 31363
imp 31364 89
+ 27724 1
= 31366 298
imp 31367 89
all 31368
imp 31369 89
= 31366 5
imp 31371 89
all 31372
imp 31373 89
imp 10726 31374
imp 31370 31375
+ 26986 1
= 31377 17
imp 31378 89
all 31379
imp 31380 89
= 31377 5
imp 31382 89
all 31383
imp 31384 89
imp 108 31385
imp 31381 31386
all 31387
spec 125 29234 3396
spec 31388 6 31389
spec 31376 24367 31390
= 29234 6
imp 29238 31374
spec 110 29234 3396
spec 31393 6 31394
subst 31014 6 18995 29251 31016
subst 29238 18995 6 31396 29235
mp 31392 31395 31397
mp 31365 31391 31398
= 7 29234
imp 31400 89
all 31401
imp 31402 89
imp 186 10726
imp 10582 31404
spec 22315 193 22316
spec 31405 24367 31406
mp 173 31407 3396
= 193 24367
imp 29261 186
spec 110 193 3396
spec 31410 24367 31411
subst 29264 24367 231 29263 29277
subst 29261 231 24367 31413 29279
mp 31409 31412 31414
mp 31403 31408 31415
mp 31361 31399 31416
mp 31348 31357 31417
intro 31418
gen 31419
gen 31420
mp 268 31343 31421
intro 31422
= 9526 363
imp 31424 89
all 31425
imp 31426 89
* 112 64
= 31428 69
spec 31425 64 3396
* 127 10114
= 31431 1
* 253 5
* 2543 17
= 31434 3342
refl 31433
law 31436
subst 31435 253 17 3396 31437
= 1 31434
spec 13683 1 13684
spec 10143 5 31440
subst 31439 31433 31428 31441 31437
subst 31432 31433 69 31438 31442
mp 31429 31430 31443
intro 31444
mp 31427 3396 31445
intro 31446
gen 31447
mp 256 3396 31448
intro 31449
dne 31450
intro 31451
gen 31452
gen 31453
gen 31454
mp 265 31423 31455
intro 31456
+ 11184 1
= 31458 69
imp 31459 89
all 31460
imp 31461 89
= 231 11184
imp 31463 89
all 31464
imp 31465 89
= 31458 5
imp 31467 89
all 31468
imp 31469 89
imp 31470 244
imp 31466 31471
spec 10209 11184 10210
spec 31472 59 31473
= 51 11184
= 51 1
imp 31476 244
spec 110 51 3396
spec 31477 11184 31478
= 1 11184
subst 31480 11184 51 11342 11602
mp 31475 31479 31481
mp 31466 31474 31482
= 31458 148
imp 31484 89
all 31485
imp 31486 89
imp 244 31487
imp 508 31488
= 26384 2543
imp 31490 89
all 31491
imp 31492 89
imp 108 31493
imp 374 31494
all 31495
spec 26399 5 26400
spec 31496 51 31497
spec 31489 1 31498
mp 240 31499 3396
mp 244 31500 3396
mp 31462 31483 31501
intro 31502
intro 31503
gen 31504
gen 31505
mp 252 31457 31506
intro 31507
gen 10217
mp 236 31508 31509
intro 31510
imp 117 89
= 221 220
* 112 193
= 220 31514
imp 31515 15875
imp 1770 31516
= 31514 221
imp 31518 2549
imp 26324 31519
all 31520
spec 226 5 3396
spec 31521 17 31522
spec 31517 1 31523
imp 31135 378
spec 206 17 3396
spec 31525 5 31526
mp 31512 31527 3396
mp 390 31524 31528
* 112 6
= 1 31530
refl 220
law 31532
subst 31531 220 221 3396 31533
mp 31513 31529 31534
subst 11472 5 17 31535 11599
mp 37 3396 31536
intro 31537
= 31514 220
imp 31539 10300
imp 132 31540
* 127 193
= 31542 221
= 127 5
imp 31543 31544
imp 24702 31545
all 31546
spec 226 17 3396
spec 31547 5 31548
spec 31541 1 31549
mp 117 31550 3396
mp 222 31551 3396
mp 37 3396 31552
intro 31553
mp 31512 31538 31554
intro 31555
dne 31556
intro 31557
gen 31558
gen 31559
gen 31560
mp 230 31511 31561
intro 31562
= 30440 0
= 127 128
= 1 17061
refl 16980
law 31567
subst 31566 16980 112 27731 31568
subst 31565 0 1 14942 31569
subst 11252 113 17 3396 31570
intro 31571
= 31010 0
= 20567 0
imp 31574 191
spec 218 64 3396
spec 31575 1 31576
+ 10114 5
= 31578 1
= 1 31144
mulS 1 5
law 31581
refl 30440
law 31583
subst 31580 30440 31010 31582 31584
subst 31579 30440 0 3396 31585
mp 31573 31577 31586
mp 191 31572 31587
intro 31588
+ 31530 30440
+ 31530 0
= 31590 31591
+ 1 31144
= 31593 7101
= 31144 0
imp 31594 31595
+ 1 31149
= 31597 13
= 31149 5
imp 31598 31599
all 31600
spec 46 30440 3396
spec 31601 0 31602
spec 31596 31530 31603
* 127 168
+ 31605 31144
= 31606 1
* 113 6
* 19402 168
= 31609 1
* 17 6
* 112 168
= 31612 1
+ 31605 0
= 1 31614
add0 31530
law 31616
refl 31591
law 31618
subst 31615 31591 31530 31617 31619
= 1 31605
refl 31530
law 31622
subst 31621 31530 31611 3396 31623
subst 31613 31530 31591 31620 31624
* 1 168
= 31609 31626
refl 31608
law 31628
subst 31627 113 17 3396 31629
subst 31610 31611 31591 31625 31630
+ 2469 112
+ 64 31632
+ 1 31633
= 1 31609
* 24712 18995
+ 5 127
* 31637 29218
= 31638 1
+ 1 64
+ 31640 31632
+ 29489 1
+ 5 20567
= 31642 31643
spec 22 64 26779
spec 31644 31632 31645
* 1 18995
* 112 18995
+ 31647 31648
* 5 29218
* 127 29218
+ 31650 31651
= 31652 1
+ 31640 31648
+ 29489 31651
= 31655 31642
= 31651 1
+ 112 2469
spec 27204 2469 27205
+ 27590 148
* 127 51
+ 31661 146
= 31662 1
+ 112 148
+ 127 146
= 31665 128
refl 31664
law 31667
subst 31666 148 2469 10156 31668
= 31662 29785
spec 53 112 3396
refl 31660
law 31672
subst 31670 27590 112 31671 31673
subst 31663 31664 31658 31669 31674
* 127 231
+ 31661 9526
= 31676 31677
spec 29567 51 29568
spec 31678 5 31679
subst 31657 31660 31658 31675 31680
subst 31657 31658 31632 31659 31681
refl 31654
law 31683
subst 31656 31648 31632 31682 31684
+ 1 31651
= 31652 31686
= 31650 1
+ 52 64
+ 17234 10114
+ 1 10114
= 31690 31691
refl 31689
law 31693
subst 31692 52 1 17237 31694
spec 26892 5 26893
subst 31688 31689 31640 31695 31696
refl 31649
law 31698
subst 31687 31647 31640 31697 31699
subst 31653 31654 31641 31685 31700
* 31637 1
+ 59 9526
= 31702 31703
spec 79 112 26903
spec 31704 18995 31705
subst 31639 31649 31641 31701 31706
subst 31639 31641 31634 31646 31707
* 24712 6
* 31637 168
= 31710 31702
refl 31709
law 31712
subst 31711 6 18995 29251 31713
spec 27204 1 27205
subst 31627 113 24712 31715 31629
subst 31610 31709 31636 31714 31716
subst 31610 31636 31634 31708 31717
subst 31635 31608 31634 31718 31629
+ 31632 31640
+ 2451 127
+ 31721 29489
= 31722 1
+ 64 112
+ 1 31724
+ 2469 31725
+ 10114 127
+ 5 31727
+ 2451 31728
= 31729 1
+ 2469 31724
+ 1 31731
+ 2451 31727
+ 5 31733
= 31734 8
+ 2451 20567
+ 10114 28694
= 31736 31737
spec 29691 64 29692
spec 31738 112 31739
refl 31732
law 31741
subst 31735 31731 31633 31740 31742
spec 29691 1 29692
spec 28696 31724 31744
subst 31730 31732 31634 31743 31745
+ 112 31640
+ 2469 31747
+ 127 29489
+ 2451 31749
= 31750 28694
= 31749 1
+ 112 64
+ 1 31753
+ 127 10114
+ 5 31755
= 31756 8
spec 27204 64 27205
refl 31754
law 31759
subst 31757 31753 31724 31758 31760
spec 27225 64 27226
subst 31752 31754 31725 31761 31762
refl 31748
law 31764
subst 31751 31747 31725 31763 31765
+ 31721 1
+ 2451 128
= 31767 31768
+ 5869 5
+ 31770 1
= 31771 29687
all 31772
spec 23 2469 3396
spec 31773 112 31774
spec 31769 31640 31775
subst 31723 31748 31726 31766 31776
subst 31723 31726 31634 31746 31777
+ 31632 30440
+ 31721 31144
= 31780 31767
= 31144 1
= 31144 59
subst 31783 6 18995 29251 31584
subst 31782 31647 31640 31697 31784
refl 31779
law 31786
subst 31781 30440 31640 31785 31787
= 31606 31593
= 31605 1
= 31605 9526
subst 31791 6 18995 29251 31623
subst 31790 31648 31632 31682 31792
refl 31590
law 31794
subst 31789 31530 31632 31793 31795
subst 31607 31779 31720 31788 31796
subst 31607 31720 31634 31778 31797
subst 31607 31634 31608 31719 31798
subst 31607 31608 31591 31631 31799
mp 31592 31604 31800
mp 31564 31589 31801
mp 10300 3396 31802
intro 31803
gen 31804
mp 116 3396 31805
intro 31806
dne 31807
intro 31808
intro 31809
gen 31810
gen 31811
gen 31812
mp 227 31563 31813
intro 31814
+ 5 193
= 31816 0
= 193 0
imp 31817 31818
imp 217 31819
all 31820
= 7101 0
imp 31822 917
ind 217
mp 31823 31824 22944
= 9 0
nz 8
law 31827
s 18
= 31829 1
+ 17 6
= 1 31831
addS 5 1
law 31833
refl 31816
law 31835
subst 31832 31816 9 31834 31836
subst 31830 31816 0 3396 31837
mp 31826 31828 31838
intro 31839
dne 31840
intro 31841
intro 31842
gen 31843
mp 31821 31825 31844
gen 31845
mp 219 31815 31846
intro 31847
spec 23695 1 23696
mp 108 31849 3396
mp 187 31850 3396
mp 186 22950 31851
mp 204 31852 3396
mp 16937 22946 31853
intro 31854
dne 31855
intro 31856
intro 31857
gen 31858
gen 31859
mp 215 31848 31860
intro 31861
spec 1763 1 3396
= 15967 1
= 1 133
refl 135
law 31866
subst 31865 135 17 3396 31867
subst 10227 17 135 31868 10229
= 15967 128
+ 51 24712
+ 112 193
+ 127 6
= 1 31873
= 31873 1
+ 112 231
+ 127 18995
= 31877 1
+ 51 113
+ 51 19402
= 31880 231
refl 31879
law 31882
subst 31881 113 24712 31715 31883
+ 127 231
+ 51 128
= 31885 31886
spec 27216 51 27217
spec 31887 1 31888
subst 31878 31879 31871 31884 31889
= 31873 128
refl 31872
law 31892
subst 31891 193 231 29279 31893
subst 31875 31876 31871 31890 31894
subst 31874 31872 31871 31895 31893
+ 27545 1
+ 26965 5
= 31898 1
+ 26965 1
= 31900 31886
spec 18999 112 19000
spec 31901 1 31902
subst 31899 31879 31871 31884 31903
= 15967 13
refl 680
law 31906
subst 31905 298 27545 27741 31907
subst 31864 31897 31871 31904 31908
subst 31864 31871 31872 31896 31909
subst 31870 193 5 29994 31910
subst 31864 135 17 31869 31911
mp 1728 31863 31912
intro 31913
mp 1765 3396 31914
intro 31915
gen 31916
mp 196 14955 31917
intro 31918
dne 31919
mp 1731 3396 31920
intro 31921
= 112 113
= 1 16980
refl 16972
law 31925
subst 31924 16972 17 29637 31926
subst 31923 0 1 14942 31927
subst 3455 25 5 3396 31928
mp 37 3396 31929
intro 31930
dne 31931
mp 1731 3396 31932
intro 31933
mp 192 31922 31934
intro 31935
dne 31936
mp 1731 3396 31937
intro 31938
gen 31939
mp 107 3396 31940
intro 31941
dne 31942
intro 31943
intro 31944
gen 31945
gen 31946
mp 211 31862 31947
intro 31948
imp 1341 15769
all 31950
imp 206 31951
all 31952
imp 97 89
imp 31954 14881
all 31955
ind 206
mp 97 3396 10216
intro 31958
dne 31959
intro 31960
gen 31961
mp 31956 31957 31962
spec 175 1 3396
spec 174 17 31964
spec 31525 1 3396
imp 650 10546
spec 175 17 3396
spec 31967 1 31968
mp 121 31969 3396
subst 10523 193 5 29994 31970
mp 1731 3396 31971
intro 31972
mp 287 31966 31973
mp 279 31965 31974
subst 31131 193 5 29994 31975
mp 14769 3396 31976
intro 31977
gen 31978
mp 196 14955 31979
intro 31980
dne 31981
mp 15769 3396 31982
intro 31983
spec 97 6 3396
subst 15835 0 1 14942 31985
mp 15769 3396 31986
intro 31987
mp 192 31984 31988
intro 31989
dne 31990
intro 31991
gen 31992
intro 31993
gen 31994
mp 31953 31963 31995
mp 207 31949 31996
intro 31997
imp 31818 89
= 6 193
imp 32000 89
all 32001
imp 32002 89
imp 31999 32003
imp 198 32004
all 32005
imp 917 89
= 0 193
imp 32008 89
all 32009
imp 32010 89
imp 32007 32011
ind 198
mp 917 3396 7083
intro 32014
dne 32015
intro 32016
mp 32012 32013 32017
= 193 193
spec 32001 1 3396
refl 193
law 32021
mp 32019 32020 32022
intro 32023
intro 32024
intro 32025
gen 32026
mp 32006 32018 32027
mp 199 31998 32028
intro 32029
spec 110 1 3396
spec 109 5 32031
subst 11472 5 1 3396 11599
mp 10476 32032 32033
mp 204 22951 32034
mp 16937 22946 32035
intro 32036
intro 32037
gen 32038
gen 32039
mp 190 32030 32040
intro 32041
nz 1
law 32043
= 31816 16970
+ 1 6
= 32046 7101
= 6 0
imp 32047 32048
+ 1 168
= 32050 13
= 168 5
imp 32051 32052
all 32053
spec 46 193 3396
spec 32054 0 32055
spec 32049 5 32056
= 31831 1
= 1 16972
refl 16970
law 32060
subst 32059 16970 5 17229 32061
subst 29217 5 16970 32062 3396
+ 17 18995
= 32064 1
+ 17 231
= 32066 29227
spec 27059 51 27060
spec 32067 1 32068
subst 32065 18997 29214 29225 32069
= 31831 25
subst 32071 193 231 29279 31836
subst 32058 28187 29214 32070 32072
subst 32058 29214 7 29256 32073
subst 32058 7 16970 32063 32074
mp 32045 32057 32075
mp 31818 32044 32076
mp 89 3396 32077
intro 32078
gen 32079
mp 179 3396 32080
intro 32081
dne 32082
intro 32083
gen 32084
mp 182 32042 32085
intro 32086
spec 10580 1 3396
+ 298 5
= 32089 193
= 1 135
refl 25
law 32092
subst 32091 25 5 3396 32093
subst 11472 5 25 32094 11599
= 32089 1
+ 51 42
s 25
s 135
= 1 32099
= 32099 1
+ 42 51
+ 5 112
+ 32103 51
= 32104 1
+ 1 29218
spec 28188 17 28190
+ 1 29236
+ 5 27724
= 32109 8
refl 32108
law 32111
subst 32110 29236 29218 29632 32112
+ 32103 1
= 32114 27057
spec 22 17 26779
spec 32115 51 32116
subst 32105 32108 32106 32113 32117
subst 32105 32106 32097 32107 32118
s 42
= 1 32104
+ 42 0
s 32122
+ 32103 0
s 32124
= 32125 193
add0 42
law 32127
refl 32123
law 32129
subst 32126 32122 42 32128 32130
addS 42 0
law 32132
subst 32105 32123 32120 32131 32133
refl 32102
law 32135
subst 32121 32102 32120 32134 32136
= 32099 193
spec 24713 1 24714
refl 32098
law 32140
subst 32138 25 42 32139 32141
subst 32101 32120 32102 32137 32142
subst 32101 32102 32097 32119 32143
subst 32100 32098 32097 32144 32141
+ 27545 5
= 32146 1
+ 51 135
= 32148 231
refl 29227
law 32150
subst 32149 25 42 32139 32151
= 31897 31879
spec 18999 17 19000
spec 32153 1 32154
subst 32147 29227 32097 32152 32155
= 32089 13
refl 169
law 32158
subst 32157 168 29218 29647 32159
subst 32096 29226 32097 32156 32160
subst 32096 32097 32098 32145 32161
subst 32090 25 5 32095 32162
mp 170 32088 32163
intro 32164
mp 10582 3396 32165
intro 32166
gen 32167
mp 107 3396 32168
intro 32169
dne 32170
intro 32171
gen 32172
gen 32173
mp 176 32087 32174
intro 32175
spec 130 1 3396
+ 113 5
= 32178 18
= 19403 113
= 19402 112
imp 32180 32181
= 24416 8
= 24415 5
imp 32183 32184
all 32185
spec 40 113 3396
spec 32186 17 32187
spec 32182 5 32188
+ 19402 17
= 32190 1
+ 1 32103
+ 133 5
= 1 32193
= 32193 1
+ 17 127
+ 32196 5
= 32197 1
+ 5 24712
spec 32 112 27075
+ 17 19402
= 32201 25
refl 27057
law 32203
subst 32202 113 24712 31715 32204
+ 32196 1
+ 17 128
= 32206 32207
spec 26738 112 26739
spec 32208 1 32209
subst 32198 27057 32199 32205 32210
subst 32198 32199 32192 32200 32211
= 32193 13
spec 27204 5 27205
refl 159
law 32215
subst 32213 135 32103 32214 32216
subst 32195 32114 32192 32212 32217
subst 32194 159 32192 32218 32216
+ 24712 5
+ 31637 17
= 32221 1
+ 1 135
+ 5 133
= 32224 8
refl 32223
law 32226
subst 32225 135 32103 32214 32227
+ 31637 1
= 32229 27224
spec 22 112 26779
spec 32230 5 32231
subst 32222 32223 32192 32228 32232
= 32190 42
refl 32178
law 32235
subst 32234 113 24712 31715 32236
subst 32191 32220 32192 32233 32237
subst 32191 32192 159 32219 32238
subst 32191 159 18 3396 32239
mp 32179 32189 32240
mp 114 32177 32241
intro 32242
mp 132 3396 32243
intro 32244
gen 32245
mp 162 3396 32246
intro 32247
dne 32248
intro 32249
gen 32250
gen 32251
gen 32252
mp 167 32176 32253
intro 32254
= 10320 146
imp 32256 89
all 32257
imp 32258 89
+ 9287 1
= 32260 2811
imp 32261 89
all 32262
imp 32263 89
+ 2469 9526
+ 2811 32265
= 32266 146
spec 32262 32265 3396
+ 2451 64
+ 9287 32269
= 32270 10130
= 1 2793
refl 490
law 32273
subst 32272 490 127 3396 32274
subst 10692 127 490 32275 10694
* 2793 5
+ 2451 32277
+ 9287 32278
* 2793 1
= 32279 32280
= 1 19402
refl 113
law 32283
subst 32282 113 17 3396 32284
subst 10227 17 113 32285 10229
= 32279 1
+ 2469 5869
+ 10755 32288
+ 64 32289
* 490 113
* 2793 19402
= 1 32292
= 32292 1
+ 5 379
* 32295 24712
+ 17 527
* 32297 31637
= 32298 1
+ 64 2469
+ 10755 5869
+ 32300 32301
+ 10114 2451
+ 12822 12685
+ 32303 32304
= 32305 1
+ 2469 32301
+ 64 32307
+ 2451 32304
+ 10114 32309
= 32310 20567
+ 2451 26710
+ 12822 28694
= 32312 32313
spec 29691 10755 29692
spec 32314 5869 32315
refl 32308
law 32317
subst 32311 32307 32289 32316 32318
+ 32303 1
= 32320 31737
spec 21468 2469 21469
spec 32321 32301 32322
subst 32306 32308 32290 32319 32323
* 5 24712
* 379 24712
+ 32325 32326
* 17 31637
* 527 31637
+ 32328 32329
= 32330 1
+ 32300 32326
+ 32303 32329
= 32333 32320
= 32329 1
+ 13692 2811
+ 10343 9287
= 32337 1
+ 10755 2811
+ 12822 9287
= 32340 26710
refl 32339
law 32342
subst 32341 2811 5869 20316 32343
+ 1 9287
= 32337 32345
refl 32336
law 32347
subst 32346 13692 10755 20360 32348
subst 32338 32339 32301 32344 32349
* 527 8
+ 10343 17309
= 32351 32352
spec 20431 1 20432
spec 32353 112 32354
subst 32335 32336 32301 32350 32355
refl 32332
law 32357
subst 32334 32326 32301 32356 32358
+ 1 32329
= 32330 32360
= 32328 1
+ 59 2469
+ 69 2451
= 32364 29511
refl 32363
law 32366
subst 32365 59 64 20580 32367
spec 72 112 20992
subst 32362 32363 32300 32368 32369
refl 32327
law 32371
subst 32361 32325 32300 32370 32372
subst 32331 32332 32302 32359 32373
* 32297 1
+ 70 17309
= 32375 32376
spec 20614 379 20615
spec 32377 24712 32378
subst 32299 32327 32302 32374 32379
subst 32299 32302 32290 32324 32380
* 32295 113
* 32297 19402
= 32383 32375
refl 32382
law 32385
subst 32384 113 24712 31715 32386
* 1 19402
= 32292 32388
spec 14727 5 14728
refl 32291
law 32391
subst 32389 490 32295 32390 32392
subst 32294 32382 32296 32387 32393
subst 32294 32296 32290 32381 32394
subst 32293 32291 32290 32395 32392
+ 10755 2469
+ 64 32397
+ 5869 32398
+ 12822 2451
+ 10114 32400
+ 12685 32401
= 32402 1
+ 5869 32397
+ 64 32404
+ 12685 32400
+ 10114 32406
= 32407 20567
= 32406 1
+ 5869 2469
+ 10755 32410
+ 12685 2451
+ 12822 32412
= 32413 26710
+ 12685 1
+ 1 12685
= 32415 32416
spec 15 5869 3396
spec 32417 2469 32418
refl 32411
law 32420
subst 32414 32410 32288 32419 32421
+ 12685 26710
+ 12822 32415
= 32423 32424
+ 19857 8
+ 19857 1
+ 5 32427
= 32426 32428
all 32429
spec 34 5869 3396
spec 32430 10755 32431
spec 32425 2469 32432
subst 32409 32411 32289 32422 32433
refl 32405
law 32435
subst 32408 32404 32289 32434 32436
+ 12685 20567
+ 10114 32415
= 32438 32439
spec 32430 64 32431
spec 32440 32397 32441
subst 32403 32405 32290 32437 32442
* 490 1
+ 2469 32444
+ 5869 32445
+ 12685 32278
= 32447 32415
= 32278 1
+ 64 10755
+ 2469 32450
+ 10114 12822
+ 2451 32452
= 32453 1
+ 2469 10755
+ 64 32455
+ 2451 12822
+ 10114 32457
= 32458 20567
spec 29512 10755 29513
refl 32456
law 32461
subst 32459 32455 32397 32460 32462
spec 31738 10755 31739
subst 32454 32456 32398 32463 32464
= 32278 28694
= 32277 1
* 32295 1
* 32297 5
= 32469 1
+ 59 13692
+ 69 10343
= 32472 1
+ 64 13692
+ 10114 10343
= 32475 20567
refl 32474
law 32477
subst 32476 13692 10755 20360 32478
= 32472 21006
refl 32471
law 32481
subst 32480 59 64 20580 32482
subst 32473 32474 32450 32479 32483
spec 32377 1 32378
subst 32470 32471 32450 32484 32485
= 32277 64
refl 32444
law 32488
subst 32487 490 32295 32390 32489
subst 32467 32468 32450 32486 32490
refl 32445
law 32492
subst 32466 32444 32450 32491 32493
subst 32449 32451 32398 32465 32494
refl 32446
law 32496
subst 32448 32445 32398 32495 32497
+ 1 32278
= 32279 32499
+ 2811 32445
refl 32501
law 32502
subst 32500 2811 5869 20316 32503
subst 32287 32446 32399 32498 32504
subst 32287 32399 32290 32443 32505
subst 32287 32290 32291 32396 32506
subst 32281 113 17 32286 32507
subst 32271 490 127 32276 32508
mp 32267 32268 32509
intro 32510
mp 32264 3396 32511
intro 32512
gen 32513
mp 116 3396 32514
intro 32515
dne 32516
mp 32259 3396 32517
intro 32518
gen 32519
mp 131 3396 32520
intro 32521
dne 32522
intro 32523
intro 32524
gen 32525
gen 32526
gen 32527
gen 32528
mp 158 32255 32529
intro 32530
+ 1060 1
= 32532 133
imp 32533 89
all 32534
imp 32535 89
+ 15405 1
= 32537 1060
imp 32538 89
all 32539
imp 32540 89
+ 1060 8
= 32542 133
spec 32539 8 3396
+ 15405 18
= 32545 24712
+ 2793 1
= 32545 32547
= 32545 1
+ 112 379
+ 5 32550
+ 1 32551
+ 490 113
+ 2793 19402
= 1 32554
= 32554 1
+ 32295 24712
+ 32297 31637
= 32558 1
+ 1 32550
+ 5 32560
spec 32 32550 27075
+ 379 24712
+ 5 32563
+ 527 31637
+ 17 32565
= 32566 25
= 32565 1
+ 1 1060
+ 5 15405
= 32570 8
spec 14727 112 14728
refl 32569
law 32573
subst 32571 1060 32550 32572 32574
+ 527 8
+ 5 1131
= 32576 32577
spec 18961 1 18962
spec 32578 112 32579
subst 32568 32569 32560 32575 32580
refl 32564
law 32582
subst 32567 32563 32560 32581 32583
+ 32297 1
+ 17 1131
= 32585 32586
spec 26738 379 26739
spec 32587 24712 32588
subst 32559 32564 32561 32584 32589
subst 32559 32561 32552 32562 32590
+ 32295 113
+ 32297 19402
= 32593 32585
refl 32592
law 32595
subst 32594 113 24712 31715 32596
+ 1 19402
= 32554 32598
refl 32553
law 32600
subst 32599 490 32295 32390 32601
subst 32556 32592 32557 32597 32602
subst 32556 32557 32552 32591 32603
subst 32555 32553 32552 32604 32601
+ 32550 13
+ 127 527
+ 32607 26788
= 32608 1
+ 1 32295
+ 112 32610
+ 5 32297
+ 127 32612
= 32613 1
+ 112 32295
+ 1 32615
+ 127 32297
+ 5 32617
= 32618 8
+ 127 25
= 32620 32207
spec 27216 5 27217
spec 32621 379 32622
refl 32616
law 32624
subst 32619 32615 32551 32623 32625
spec 27225 32295 27226
subst 32614 32616 32552 32626 32627
+ 379 13
+ 112 32629
+ 527 26788
+ 127 32631
= 32632 128
= 32631 1
+ 1 490
+ 5 2793
= 32636 8
refl 32635
law 32638
subst 32637 490 32295 32390 32639
spec 32578 5 32579
subst 32634 32635 32610 32640 32641
refl 32630
law 32643
subst 32633 32629 32610 32642 32644
+ 32607 1
+ 127 1131
= 32646 32647
+ 490 1
= 32649 27213
all 32650
spec 23 112 3396
spec 32651 379 32652
spec 32648 13 32653
subst 32609 32630 32611 32645 32654
subst 32609 32611 32552 32628 32655
+ 32550 8
+ 32607 18
= 32658 32646
refl 32657
law 32660
subst 32659 8 13 27017 32661
+ 1 18
= 32545 32663
refl 32542
law 32665
subst 32664 1060 32550 32572 32666
subst 32549 32657 32606 32662 32667
subst 32549 32606 32552 32656 32668
subst 32549 32552 32553 32605 32669
subst 32548 113 17 32286 32670
subst 32546 490 127 32276 32671
mp 32543 32544 32672
intro 32673
mp 32541 3396 32674
intro 32675
gen 32676
mp 116 3396 32677
intro 32678
dne 32679
mp 32536 3396 32680
intro 32681
gen 32682
mp 131 3396 32683
intro 32684
dne 32685
intro 32686
intro 32687
gen 32688
gen 32689
gen 32690
gen 32691
mp 145 32531 32692
intro 32693
= 19404 17
spec 10564 8 3396
+ 379 18
= 32697 1
= 32697 13
= 1 24415
subst 32700 19402 112 3396 24540
subst 15299 112 19402 32701 15301
+ 1 31637
+ 24415 5
= 1 32704
= 32704 1
+ 24709 5
= 32707 1
+ 5 10680
spec 32 127 27075
+ 17 490
= 32711 25
spec 21448 1 21449
refl 27224
law 32714
subst 32712 128 10680 32713 32715
+ 24709 1
+ 17 2052
= 32717 32718
spec 26738 127 26739
spec 32719 1 32720
subst 32708 27224 32709 32716 32721
subst 32708 32709 32703 32710 32722
= 32704 13
spec 21448 5 21449
refl 19403
law 32726
subst 32724 19402 31637 32725 32727
subst 32706 32229 32703 32723 32728
subst 32705 19403 32703 32729 32727
+ 127 13
+ 379 26788
= 32732 1
+ 5 24415
= 32734 8
refl 32598
law 32736
subst 32735 19402 31637 32725 32737
all 32578
spec 34 127 3396
spec 32739 1 32740
spec 27215 5 32741
subst 32733 32598 32703 32738 32742
= 32697 2052
refl 19404
law 32745
subst 32744 8 13 27017 32746
subst 32698 32731 32703 32743 32747
subst 32698 32703 19403 32730 32748
subst 32699 19402 112 32702 32749
subst 32698 113 17 32286 32750
mp 32695 32696 32751
intro 32752
mp 10566 3396 32753
intro 32754
gen 32755
mp 116 3396 32756
intro 32757
dne 32758
mp 26324 3396 32759
intro 32760
gen 32761
mp 116 3396 32762
intro 32763
dne 32764
intro 32765
intro 32766
gen 32767
gen 32768
gen 32769
mp 126 32694 32770
intro 32771
= 16970 1
spec 106 0 3396
= 16972 1
subst 32775 5 1 3396 17229
mp 32773 32774 32776
intro 32777
intro 32778
gen 32779
gen 32780
mp 111 32772 32781
intro 32782
= 24367 193
spec 100 51 3396
= 1 6
subst 32786 193 231 29279 32022
subst 29265 231 193 32787 29263
mp 32784 32785 32788
intro 32789
gen 32790
mp 103 32783 32791
intro 32792
spec 95 1 3396
spec 3 1 3396
mp 3 32794 32795
intro 32796
gen 32797
mp 98 32793 32798
intro 32799
= 7101 1
spec 90 0 3396
mp 32801 32802 29269
intro 32803
gen 32804
mp 93 32800 32805
intro 32806
* 69 193
* 17 221
= 32808 32809
imp 84 32810
all 32811
* 1 0
* 5 32813
= 1027 32814
ind 84
* 69 0
= 32817 1
* 5 0
* 17 0
= 32820 70
= 1 32819
mul0 1
law 32823
refl 32813
law 32825
subst 32822 32813 0 32824 32826
refl 32819
law 32828
subst 32821 0 32813 32827 32829
= 1 32820
mul0 5
law 32832
subst 32831 32819 0 32833 32829
subst 3633 32819 32814 32830 32834
mul0 59
law 32836
subst 32818 0 32814 32835 32837
mp 32815 32816 32838
* 363 6
= 32840 1
+ 82 69
+ 2188 363
= 32843 1
+ 83 69
+ 29918 363
= 32846 1
+ 59 5
* 17 32848
+ 69 17
* 112 32850
= 32851 253
= 1 31611
mulS 5 1
law 32854
refl 221
law 32856
subst 32853 221 32848 32855 32857
refl 32849
law 32859
subst 32852 32848 221 32858 32860
= 1 32851
* 112 2599
+ 29918 253
= 32863 32864
spec 27603 59 27604
spec 32865 5 32866
subst 32862 32849 32845 32867 32860
subst 32847 32849 32809 32861 32868
= 32843 29031
refl 32842
law 32871
subst 32870 82 83 3396 32872
subst 32844 32845 32809 32869 32873
mulS 69 1
law 32875
subst 32841 32842 32809 32874 32876
intro 32877
gen 32878
mp 32812 32839 32879
gen 32880
gen 32881
mp 87 32807 32882
intro 32883
* 18060 5
= 32885 1
* 1 18
* 5 18060
= 32888 1
+ 3342 64
+ 2469 10114
= 32891 1
+ 70 64
+ 148 10114
= 32894 2581
spec 66 1 3396
spec 65 5 32896
refl 32893
law 32898
subst 32895 64 59 32897 32899
= 32891 31691
spec 65 17 32896
refl 32890
law 32903
subst 32901 3342 70 32902 32904
subst 32892 32893 77 32900 32905
* 5 113
+ 2469 59
= 32907 32908
spec 73 17 26878
spec 32909 5 32910
subst 32889 32890 77 32906 32911
* 18060 1
* 1 18060
= 32913 32914
spec 66 18 3396
spec 32915 1 32916
subst 32886 32887 77 32912 32917
gen 32918
gen 32919
gen 32920
mp 81 32884 32921
intro 32922
* 17 31816
+ 69 220
= 32924 32925
imp 72 32926
all 32927
* 5 7101
+ 59 32819
= 32929 32930
ind 72
* 17 16970
= 32933 1
+ 59 0
+ 69 0
= 32936 2599
refl 32935
law 32938
subst 32937 0 32819 32834 32939
= 1 32936
add0 59
law 32942
subst 32941 32935 59 32943 32939
subst 2507 32935 32930 32940 32944
= 32933 70
refl 32929
law 32947
subst 32946 7101 1 29269 32948
subst 32934 59 32930 32945 32949
mp 32931 32932 32950
* 112 31831
= 32952 1
* 17 9
* 112 31829
= 32955 1
+ 68 17
* 112 18
+ 32958 112
= 32959 1
+ 71 17
+ 363 148
+ 32962 112
= 32963 1
+ 70 17
+ 69 32965
+ 148 112
+ 363 32967
= 32968 2568
mulS 17 1
law 32970
subst 31531 220 32965 32971 31533
refl 32966
law 32973
subst 32969 32965 220 32972 32974
+ 32962 1
+ 363 2581
= 32976 32977
+ 10302 1
+ 2533 8
= 32979 32980
all 32981
spec 23 69 3396
spec 32982 70 32983
spec 32978 17 32984
subst 32964 32966 32925 32975 32985
= 32959 24712
refl 32957
law 32988
subst 32987 68 71 3396 32989
subst 32960 32961 32925 32986 32990
mulS 17 8
law 32992
subst 32956 32957 32925 32991 32993
= 32952 253
refl 32924
law 32996
subst 32995 31816 9 31834 32997
subst 32953 32954 32925 32994 32998
intro 32999
gen 33000
mp 32928 32951 33001
gen 33002
gen 33003
mp 75 32923 33004
intro 33005
= 221 30776
imp 65 33007
all 33008
= 32813 48
ind 65
= 32819 1
* 0 5
= 1 33013
spec 49 1 3396
refl 48
law 33016
subst 33014 48 0 33015 33017
subst 33012 0 48 33018 32824
mp 33010 33011 33019
= 31611 1
= 32850 1
+ 64 5
= 1 23711
spec 62 1 3396
spec 61 5 33025
refl 30776
law 33027
subst 33024 30776 33023 33026 33028
= 32850 42
refl 32848
law 33031
subst 33030 59 64 3396 33032
subst 33022 33023 30776 33029 33033
subst 33021 32848 30776 33034 32855
intro 33035
gen 33036
mp 33009 33020 33037
gen 33038
mp 67 33006 33039
intro 33040
* 6 193
+ 221 193
= 33042 33043
imp 61 33044
all 33045
+ 32813 0
= 30899 33047
ind 61
= 30903 1
+ 32819 0
= 1 33051
add0 32813
law 33053
refl 33047
law 33055
subst 33052 33047 32813 33054 33056
subst 3633 32813 33047 33057 32827
subst 33050 0 33047 33058 30907
mp 33048 33049 33059
* 168 6
= 33061 1
+ 753 168
= 33063 1
+ 60 6
+ 69 5
+ 33066 168
= 33067 1
+ 60 5
s 33069
+ 33066 17
s 33071
= 33072 1
+ 32848 1
s 33074
+ 32850 5
s 33076
= 33077 1
+ 32848 193
+ 32850 6
= 33080 32046
refl 33079
law 33082
subst 33081 32848 221 32858 33083
= 1 33080
addS 32848 1
law 33086
subst 33085 33079 33075 33087 33083
subst 33078 33079 33043 33084 33088
= 33072 193
+ 33066 1
+ 2599 5
= 33091 33092
+ 460 1
+ 2568 5
= 33094 33095
all 33096
spec 29 59 3396
spec 33097 1 33098
spec 33093 5 33099
refl 33070
law 33101
subst 33090 33069 33074 33100 33102
subst 33073 33075 33043 33089 33103
addS 60 5
law 33105
subst 33068 33070 33043 33104 33106
= 33063 32050
subst 33108 58 60 3396 31023
subst 33064 33065 33043 33107 33109
mulS 6 1
law 33111
subst 33062 31021 33043 33110 33112
intro 33113
gen 33114
mp 33046 33060 33115
gen 33116
mp 63 33041 33117
intro 33118
* 51 193
= 33120 193
imp 56 33121
all 33122
* 51 0
= 33124 0
ind 56
mul0 51
law 33127
mp 33125 33126 33128
* 51 6
= 33130 1
+ 55 51
+ 734 51
= 33133 1
+ 55 0
s 33135
+ 734 0
s 33137
= 33138 1
s 55
= 735 193
refl 33140
law 33142
subst 33141 55 1 3396 33143
= 33138 193
add0 55
law 33146
refl 33136
law 33148
subst 33145 33135 55 33147 33149
subst 33139 33140 193 33144 33150
addS 55 0
law 33152
subst 33134 33136 193 33151 33153
mulS 51 1
law 33155
subst 33131 33132 193 33154 33156
intro 33157
gen 33158
mp 33123 33129 33159
mp 57 33119 33160
intro 33161
= 17234 1
+ 32813 1
+ 32819 5
= 33165 1
= 33165 13
refl 33164
law 33168
subst 33167 32813 0 32824 33169
subst 33166 2 1 32795 33170
mulS 1 0
law 33172
subst 33163 33164 1 33171 33173
gen 33174
mp 54 33162 33175
intro 33176
* 0 193
= 33178 0
imp 49 33179
all 33180
* 0 0
= 33182 0
ind 49
mul0 0
law 33185
mp 33183 33184 33186
* 0 6
= 33188 1
+ 48 0
+ 33013 0
= 33191 1
add0 48
law 33193
subst 33192 48 0 3396 33194
mulS 0 1
law 33196
subst 33189 33190 0 33195 33197
intro 33198
gen 33199
mp 33181 33187 33200
mp 50 33177 33201
intro 33202
= 113 25
imp 33204 10300
= 128 8
imp 33206 31544
all 33207
spec 40 17 3396
spec 33208 5 33209
spec 33205 1 33210
= 135 1
= 32103 1
spec 14 5 29262
subst 33213 13 8 33214 3396
subst 33212 42 8 33215 32139
mp 36 33211 33216
intro 33217
gen 33218
gen 33219
gen 33220
mp 47 33203 33221
intro 33222
+ 17 193
= 33224 31816
imp 33225 37
imp 38 33226
all 33227
= 16970 7101
imp 33229 104
ind 38
subst 32775 7101 1 29269 3396
subst 2550 16970 1 33232 32062
intro 33233
mp 33230 33231 33234
= 32098 9
inj 25 8
law 33237
+ 112 6
= 33239 1
subst 33240 31816 9 31834 3396
= 1 33239
addS 17 1
law 33243
refl 33224
law 33245
subst 33242 33224 32098 33244 33246
subst 32101 33224 9 33241 33247
mp 33236 33238 33248
mp 36 3396 33249
intro 33250
intro 33251
gen 33252
mp 33228 33235 33253
gen 33254
gen 33255
mp 41 33223 33256
intro 33257
+ 112 18
= 33259 1
+ 18060 5
= 33261 1
+ 26788 1
+ 17 112
+ 33264 1
= 33265 27464
spec 26738 17 26739
spec 33266 1 33267
= 33261 13
spec 24713 5 24714
refl 19
law 33271
subst 33269 18 26788 33270 33272
subst 33262 33263 31 33268 33273
= 1 33261
+ 18060 1
= 33276 27463
spec 19406 5 19407
spec 33277 1 33278
subst 33275 19 20 33279 33272
subst 33260 19 31 33274 33280
gen 33281
gen 33282
gen 33283
mp 35 33258 33284
intro 33285
+ 17 13
+ 135 17
= 1 33288
spec 19406 1 19407
spec 26737 5 33290
refl 26
law 33292
subst 33289 26 33287 33291 33293
= 33259 113
refl 20
law 33296
subst 33295 8 13 27017 33297
subst 33260 33287 26 33294 33298
subst 33262 20 26 33299 33279
gen 33300
gen 33301
gen 33302
mp 30 33286 33303
intro 33304
+ 18 193
+ 17 31816
= 33306 33307
imp 21 33308
all 33309
+ 8 0
+ 5 7101
= 33311 33312
ind 21
+ 18 0
= 33315 1
= 18 25
= 1 16970
refl 7101
law 33319
subst 33318 7101 1 29269 33320
subst 33317 1 7101 33321 16776
add0 8
law 33323
subst 33316 8 33312 33322 33324
mp 33313 33314 33325
+ 18060 6
= 33327 1
s 19
s 33261
= 33330 1
s 20
s 33259
= 33333 1
+ 17 9
+ 112 31829
= 33336 113
refl 33335
law 33338
subst 33337 9 31816 31837 33339
= 1 33336
addS 17 8
law 33342
subst 33341 33335 33332 33343 33339
subst 33334 33335 33307 33340 33344
= 33330 193
refl 33329
law 33347
subst 33346 19 20 3396 33348
subst 33331 33332 33307 33345 33349
addS 18 1
law 33351
subst 33328 33329 33307 33350 33352
intro 33353
gen 33354
mp 33310 33326 33355
gen 33356
gen 33357
mp 24 33305 33358
intro 33359
= 31816 29209
imp 14 33361
all 33362
= 7101 2
ind 14
= 1 22613
refl 2
law 33367
subst 33366 2 1 32795 33368
subst 32773 1 2 33369 29269
mp 33364 33365 33370
s 13
= 1 29212
spec 11 1 3396
spec 10 5 33374
subst 33373 29209 33372 33375 29281
= 31829 193
refl 9
law 33378
subst 33377 8 13 3396 33379
subst 31830 33372 29209 33376 33380
subst 32058 9 29209 33381 31834
intro 33382
gen 33383
mp 33363 33371 33384
gen 33385
mp 16 33360 33386
intro 33387
+ 6 193
s 31816
= 33389 33390
imp 10 33391
all 33392
+ 193 0
= 33394 29266
ind 10
+ 6 0
= 33397 1
subst 32000 1 7101 33321 32022
add0 193
law 33400
subst 33398 193 29266 33399 33401
mp 33395 33396 33402
+ 168 6
= 33404 1
s 7
s 29215
= 33407 1
s 9
s 31829
= 33410 193
refl 33409
law 33412
subst 33411 9 31816 31837 33413
= 33407 193
refl 33406
law 33416
subst 33415 7 9 3396 33417
subst 33408 33409 33390 33414 33418
addS 6 1
law 33420
subst 33405 33406 33390 33419 33421
intro 33422
gen 33423
mp 33393 33403 33424
gen 33425
mp 12 33388 33426
intro 33427
+ 0 193
= 33429 193
imp 3 33430
all 33431
+ 0 0
= 33433 0
ind 3
mp 33434 33435 16872
+ 0 6
= 33437 1
s 2
s 22613
= 33440 193
refl 33439
law 33442
subst 33441 2 1 3396 33443
addS 0 1
law 33445
subst 33438 33439 193 33444 33446
intro 33447
gen 33448
mp 33432 33436 33449
mp 4 33428 33450"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 7
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 7
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 9
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 7
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 2
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 4
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 1
theorem result14 : part14.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part14.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 7 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 7 result7
    (link Peanis.Theory.pa target part7.rest 9 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 7 result11
    (link Peanis.Theory.pa target part11.rest 2 result12
    (link Peanis.Theory.pa target part12.rest 4 result13
    (link Peanis.Theory.pa target part13.rest 1 result14 bodyOk)))))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n13 : Nat, ((n2 = ((n13 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n13 : Nat, ((n2 = ((n13 * (Nat.succ ((Nat.succ n8) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ n8) * n5))) + n10)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ n8) * n7))) + n11)) → False)) → False) → False)) → False) → (((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n9) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n13) + n20) = n8) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n14) + n20) = (Nat.succ ((Nat.succ n13) * n1))) → False)) → False) → (((∀ n20 : Nat, ((n0 = ((n20 * (Nat.succ ((Nat.succ n13) * n1))) + n14)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ n13) * n3))) → False)) → False) → (((∀ n20 : Nat, ((n2 = ((n20 * (Nat.succ ((Nat.succ n13) * n3))) + n15)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n13) * n5))) → False)) → False) → (((∀ n20 : Nat, ((n4 = ((n20 * (Nat.succ ((Nat.succ n13) * n5))) + n16)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n13) * n7))) → False)) → False) → (((∀ n20 : Nat, ((n6 = ((n20 * (Nat.succ ((Nat.succ n13) * n7))) + n17)) → False)) → False) → False)) → False) → (((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n22) + n24) = n14) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, ((((Nat.succ ((Nat.succ n22) * n23)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + ((Nat.succ n22) * n23))) → False)) → False) → False)) → False))))) → (((((∀ n22 : Nat, ((((Nat.succ n18) + n22) = (Nat.succ ((Nat.succ n14) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ n14) * n21))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n20 : Nat, ((((Nat.succ (n15 + n14)) + n20) = n14) → False)) → False) → (n19 = 0)) → ((((∀ n20 : Nat, (((n14 + n20) = (n15 + n14)) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((((n14 + n20) = (n15 + n14)) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = (n15 + n14)) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n21) + n26) = (Nat.succ ((Nat.succ (n15 + n14)) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ (n15 + n14)) * n25))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n14) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n22) + n26) = (Nat.succ ((Nat.succ n14) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n14) * n25))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n20) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n20) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n20) * n25))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n22 * n23) * n19) = n21) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n20 : Nat, ((((Nat.succ (n15 + n14)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n3))) → False)) → False) → (((∀ n20 : Nat, ((n2 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n3))) + (n15 + n14))) → False)) → False) → False)) → False) → (((((((∀ n20 : Nat, ((((Nat.succ (n18 * n16)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n5))) → False)) → False) → (((∀ n20 : Nat, ((n4 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n5))) + (n18 * n16))) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ (n19 * n17)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n7))) → False)) → False) → (((∀ n20 : Nat, ((n6 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n7))) + (n19 * n17))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))))))) → ((n10 * n11) = n12)))))))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((n1 + n3) = n0) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n1) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n5 * n6) * n2) = n4) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((∀ n6 : Nat, ((((Nat.succ (n0 + n1)) + n6) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n6 : Nat, (((n1 + n6) = (n0 + n1)) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n1 + n6) = (n0 + n1)) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (n0 + n1)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (n0 + n1)) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ (n0 + n1)) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n1) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n2) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (n0 + n1)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (n0 + n1)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (n0 + n1)) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n2 * n3) * n4) = n5))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((((((∀ n8 : Nat, ((((Nat.succ n0) + n8) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n8 : Nat, (((n1 + n8) = n0) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((n1 + n8) = n0) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n0) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n0) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n1) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n1) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n1) * n13))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n8) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n10 * n11) * n2) = n9) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n3) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n4) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n8 : Nat, (((n1 + n8) = n0) → False)) → False) → ((n1 + n5) = n0)) → ((((∀ n8 : Nat, (((n0 + n8) = n1) → False)) → False) → (n5 = 0)) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n5) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n5) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((n4 * n6) = 0) → (n7 = 0)) → ((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (n4 * n6)) → False)) → False) → ((∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (n4 * n6)) → False)) → False) → (((((n4 * n6) * n7) + n8) = n3) → False)) → False) → False)) → False)) → False)) → False) → (n2 = n7)))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (((((∀ n21 : Nat, ((((Nat.succ 0) + n21) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n21 : Nat, ((n2 = ((n21 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n21 : Nat, ((n4 = ((n21 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n21 : Nat, ((n6 = ((n21 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((∀ n21 : Nat, (∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n21) + n28) = (Nat.succ n8)) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n22) + n28) = (Nat.succ ((Nat.succ n21) * n1))) → False)) → False) → (((∀ n28 : Nat, ((n0 = ((n28 * (Nat.succ ((Nat.succ n21) * n1))) + n22)) → False)) → False) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n23) + n28) = (Nat.succ ((Nat.succ n21) * n3))) → False)) → False) → (((∀ n28 : Nat, ((n2 = ((n28 * (Nat.succ ((Nat.succ n21) * n3))) + n23)) → False)) → False) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n24) + n28) = (Nat.succ ((Nat.succ n21) * n5))) → False)) → False) → (((∀ n28 : Nat, ((n4 = ((n28 * (Nat.succ ((Nat.succ n21) * n5))) + n24)) → False)) → False) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n25) + n28) = (Nat.succ ((Nat.succ n21) * n7))) → False)) → False) → (((∀ n28 : Nat, ((n6 = ((n28 * (Nat.succ ((Nat.succ n21) * n7))) + n25)) → False)) → False) → False)) → False) → (((∀ n28 : Nat, (((∀ n29 : Nat, (((((((∀ n30 : Nat, ((((Nat.succ (Nat.succ 0)) + n30) = (Nat.succ ((Nat.succ 0) * n29))) → False)) → False) → (((∀ n30 : Nat, ((n28 = ((n30 * (Nat.succ ((Nat.succ 0) * n29))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, (∀ n31 : Nat, (((∀ n32 : Nat, ((((Nat.succ n30) + n32) = n22) → False)) → False) → (((((∀ n32 : Nat, ((((Nat.succ n31) + n32) = (Nat.succ ((Nat.succ n30) * n29))) → False)) → False) → (((∀ n32 : Nat, ((n28 = ((n32 * (Nat.succ ((Nat.succ n30) * n29))) + n31)) → False)) → False) → False)) → False) → ((((∀ n32 : Nat, ((((Nat.succ ((Nat.succ n30) * n31)) + n32) = (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) → False)) → False) → (((∀ n32 : Nat, ((n28 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) + ((Nat.succ n30) * n31))) → False)) → False) → False)) → False))))) → (((((∀ n30 : Nat, ((((Nat.succ n26) + n30) = (Nat.succ ((Nat.succ n22) * n29))) → False)) → False) → (((∀ n30 : Nat, ((n28 = ((n30 * (Nat.succ ((Nat.succ n22) * n29))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n28 : Nat, ((((Nat.succ (n23 + n22)) + n28) = n22) → False)) → False) → (n27 = 0)) → ((((∀ n28 : Nat, (((n22 + n28) = (n23 + n22)) → False)) → False) → ((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((((n22 + n28) = (n23 + n22)) → (((((∀ n32 : Nat, (((∀ n33 : Nat, (((((((∀ n34 : Nat, ((((Nat.succ (Nat.succ 0)) + n34) = (Nat.succ ((Nat.succ 0) * n33))) → False)) → False) → (((∀ n34 : Nat, ((n32 = ((n34 * (Nat.succ ((Nat.succ 0) * n33))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n34 : Nat, (∀ n35 : Nat, (((∀ n36 : Nat, ((((Nat.succ n34) + n36) = (n23 + n22)) → False)) → False) → (((((∀ n36 : Nat, ((((Nat.succ n35) + n36) = (Nat.succ ((Nat.succ n34) * n33))) → False)) → False) → (((∀ n36 : Nat, ((n32 = ((n36 * (Nat.succ ((Nat.succ n34) * n33))) + n35)) → False)) → False) → False)) → False) → ((((∀ n36 : Nat, ((((Nat.succ ((Nat.succ n34) * n35)) + n36) = (Nat.succ ((Nat.succ (Nat.succ n34)) * n33))) → False)) → False) → (((∀ n36 : Nat, ((n32 = ((n36 * (Nat.succ ((Nat.succ (Nat.succ n34)) * n33))) + ((Nat.succ n34) * n35))) → False)) → False) → False)) → False))))) → (((((∀ n34 : Nat, ((((Nat.succ n29) + n34) = (Nat.succ ((Nat.succ (n23 + n22)) * n33))) → False)) → False) → (((∀ n34 : Nat, ((n32 = ((n34 * (Nat.succ ((Nat.succ (n23 + n22)) * n33))) + n29)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n32 : Nat, (((∀ n33 : Nat, (((((((∀ n34 : Nat, ((((Nat.succ (Nat.succ 0)) + n34) = (Nat.succ ((Nat.succ 0) * n33))) → False)) → False) → (((∀ n34 : Nat, ((n32 = ((n34 * (Nat.succ ((Nat.succ 0) * n33))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n34 : Nat, (∀ n35 : Nat, (((∀ n36 : Nat, ((((Nat.succ n34) + n36) = n22) → False)) → False) → (((((∀ n36 : Nat, ((((Nat.succ n35) + n36) = (Nat.succ ((Nat.succ n34) * n33))) → False)) → False) → (((∀ n36 : Nat, ((n32 = ((n36 * (Nat.succ ((Nat.succ n34) * n33))) + n35)) → False)) → False) → False)) → False) → ((((∀ n36 : Nat, ((((Nat.succ ((Nat.succ n34) * n35)) + n36) = (Nat.succ ((Nat.succ (Nat.succ n34)) * n33))) → False)) → False) → (((∀ n36 : Nat, ((n32 = ((n36 * (Nat.succ ((Nat.succ (Nat.succ n34)) * n33))) + ((Nat.succ n34) * n35))) → False)) → False) → False)) → False))))) → (((((∀ n34 : Nat, ((((Nat.succ n30) + n34) = (Nat.succ ((Nat.succ n22) * n33))) → False)) → False) → (((∀ n34 : Nat, ((n32 = ((n34 * (Nat.succ ((Nat.succ n22) * n33))) + n30)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n32 : Nat, (((∀ n33 : Nat, (((((((∀ n34 : Nat, ((((Nat.succ (Nat.succ 0)) + n34) = (Nat.succ ((Nat.succ 0) * n33))) → False)) → False) → (((∀ n34 : Nat, ((n32 = ((n34 * (Nat.succ ((Nat.succ 0) * n33))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n34 : Nat, (∀ n35 : Nat, (((∀ n36 : Nat, ((((Nat.succ n34) + n36) = n28) → False)) → False) → (((((∀ n36 : Nat, ((((Nat.succ n35) + n36) = (Nat.succ ((Nat.succ n34) * n33))) → False)) → False) → (((∀ n36 : Nat, ((n32 = ((n36 * (Nat.succ ((Nat.succ n34) * n33))) + n35)) → False)) → False) → False)) → False) → ((((∀ n36 : Nat, ((((Nat.succ ((Nat.succ n34) * n35)) + n36) = (Nat.succ ((Nat.succ (Nat.succ n34)) * n33))) → False)) → False) → (((∀ n36 : Nat, ((n32 = ((n36 * (Nat.succ ((Nat.succ (Nat.succ n34)) * n33))) + ((Nat.succ n34) * n35))) → False)) → False) → False)) → False))))) → (((((∀ n34 : Nat, ((((Nat.succ n31) + n34) = (Nat.succ ((Nat.succ n28) * n33))) → False)) → False) → (((∀ n34 : Nat, ((n32 = ((n34 * (Nat.succ ((Nat.succ n28) * n33))) + n31)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n30 * n31) * n27) = n29) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n28 : Nat, ((((Nat.succ (n23 + n22)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n3))) → False)) → False) → (((∀ n28 : Nat, ((n2 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n3))) + (n23 + n22))) → False)) → False) → False)) → False) → (((((((∀ n28 : Nat, ((((Nat.succ (n26 * n24)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n5))) → False)) → False) → (((∀ n28 : Nat, ((n4 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n5))) + (n26 * n24))) → False)) → False) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ (n27 * n25)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n7))) → False)) → False) → (((∀ n28 : Nat, ((n6 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n7))) + (n27 * n25))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))))))) → (((((∀ n21 : Nat, ((((Nat.succ n9) + n21) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n21 : Nat, ((n0 = ((n21 * (Nat.succ ((Nat.succ n8) * n1))) + n9)) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n10) + n21) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n21 : Nat, ((n2 = ((n21 * (Nat.succ ((Nat.succ n8) * n3))) + n10)) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n11) + n21) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n21 : Nat, ((n4 = ((n21 * (Nat.succ ((Nat.succ n8) * n5))) + n11)) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n12) + n21) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n21 : Nat, ((n6 = ((n21 * (Nat.succ ((Nat.succ n8) * n7))) + n12)) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n13) + n21) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) → False)) → False) → (((∀ n21 : Nat, ((n2 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + n13)) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n14) + n21) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) → False)) → False) → (((∀ n21 : Nat, ((n4 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n14)) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n15) + n21) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n21 : Nat, ((n6 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n15)) → False)) → False) → False)) → False) → (((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n10) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n16) + n23) = (Nat.succ ((Nat.succ n10) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n10) * n22))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n13) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n17) + n23) = (Nat.succ ((Nat.succ n13) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n13) * n22))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n11 = 0) → (n18 = 0)) → ((((∀ n21 : Nat, ((((Nat.succ 0) + n21) = n11) → False)) → False) → ((∀ n21 : Nat, (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = n11) → False)) → False) → ((((n11 * n18) + n21) = n16) → False)) → False) → False)) → False)) → False)) → False) → (((((n14 = 0) → (n19 = 0)) → ((((∀ n21 : Nat, ((((Nat.succ 0) + n21) = n14) → False)) → False) → ((∀ n21 : Nat, (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = n14) → False)) → False) → ((((n14 * n19) + n21) = n17) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n21 : Nat, ((((Nat.succ (n10 + n9)) + n21) = n9) → False)) → False) → (n20 = 0)) → ((((∀ n21 : Nat, (((n9 + n21) = (n10 + n9)) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((((n9 + n21) = (n10 + n9)) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = (n10 + n9)) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n22) + n27) = (Nat.succ ((Nat.succ (n10 + n9)) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ (n10 + n9)) * n26))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n9) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n23) + n27) = (Nat.succ ((Nat.succ n9) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n9) * n26))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n21) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n24) + n27) = (Nat.succ ((Nat.succ n21) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n21) * n26))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n23 * n24) * n20) = n22) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (n19 = (n20 * n18))))))))))))))))))))))))))))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ 0) + n13) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n13 : Nat, (n2 = ((n13 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) → (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) → (((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n13 : Nat, (n2 = ((n13 * (Nat.succ ((Nat.succ n8) * n3))) + n9)))) → (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ n8) * n5))) + n10)))) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ n8) * n7))) + n11)))) → ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n9)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)))))))) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n13) + n20) = n8)) → (((∃ n20 : Nat, (((Nat.succ n14) + n20) = (Nat.succ ((Nat.succ n13) * n1)))) ∧ (∃ n20 : Nat, (n0 = ((n20 * (Nat.succ ((Nat.succ n13) * n1))) + n14)))) → (((∃ n20 : Nat, (((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ n13) * n3)))) ∧ (∃ n20 : Nat, (n2 = ((n20 * (Nat.succ ((Nat.succ n13) * n3))) + n15)))) → (((∃ n20 : Nat, (((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n13) * n5)))) ∧ (∃ n20 : Nat, (n4 = ((n20 * (Nat.succ ((Nat.succ n13) * n5))) + n16)))) → (((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n13) * n7)))) ∧ (∃ n20 : Nat, (n6 = ((n20 * (Nat.succ ((Nat.succ n13) * n7))) + n17)))) → ((∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))))) ∧ ((∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n22) + n24) = n14)) → (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)))) → ((∃ n24 : Nat, (((Nat.succ ((Nat.succ n22) * n23)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + ((Nat.succ n22) * n23))))))))) ∧ ((∃ n22 : Nat, (((Nat.succ n18) + n22) = (Nat.succ ((Nat.succ n14) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ n14) * n21))) + n18)))))))) → ((((∃ n20 : Nat, (((Nat.succ (n15 + n14)) + n20) = n14)) → (n19 = 0)) ∧ ((∃ n20 : Nat, ((n14 + n20) = (n15 + n14))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (((n14 + n20) = (n15 + n14)) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = (n15 + n14))) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n21) + n26) = (Nat.succ ((Nat.succ (n15 + n14)) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ (n15 + n14)) * n25))) + n21)))))))) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n14)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n22) + n26) = (Nat.succ ((Nat.succ n14) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n14) * n25))) + n22)))))))) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n20)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n20) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n20) * n25))) + n23)))))))) ∧ (((n22 * n23) * n19) = n21))))))))))) → (((∃ n20 : Nat, (((Nat.succ (n15 + n14)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n3)))) ∧ (∃ n20 : Nat, (n2 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n3))) + (n15 + n14))))) ∧ (((∃ n20 : Nat, (((Nat.succ (n18 * n16)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n5)))) ∧ (∃ n20 : Nat, (n4 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n5))) + (n18 * n16))))) ∧ ((∃ n20 : Nat, (((Nat.succ (n19 * n17)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n7)))) ∧ (∃ n20 : Nat, (n6 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n7))) + (n19 * n17))))))))))))))))))))) → ((n10 * n11) = n12)))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (n2 = 0)) ∧ ((∃ n3 : Nat, ((n1 + n3) = n0)) → (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n1 + n3) = n0) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n1)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)))))))) ∧ (((n5 * n6) * n2) = n4)))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((∃ n6 : Nat, (((Nat.succ (n0 + n1)) + n6) = n1)) → (n2 = 0)) ∧ ((∃ n6 : Nat, ((n1 + n6) = (n0 + n1))) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((n1 + n6) = (n0 + n1)) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = (n0 + n1))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (n0 + n1)) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ (n0 + n1)) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n1)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n2) = n7))))))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n3)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (n0 + n1))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (n0 + n1)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (n0 + n1)) * n7))) + n5)))))))) → (((n2 * n3) * n4) = n5))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 + n2) = n0)) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((((∃ n8 : Nat, (((Nat.succ n0) + n8) = n1)) → (n2 = 0)) ∧ ((∃ n8 : Nat, ((n1 + n8) = n0)) → (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((n1 + n8) = n0) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n0)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n0) * n13))) + n9)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n1)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n1) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n1) * n13))) + n10)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n8)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)))))))) ∧ (((n10 * n11) * n2) = n9))))))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n3) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n3)))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n4) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n4)))))))) → ((((∃ n8 : Nat, ((n1 + n8) = n0)) → ((n1 + n5) = n0)) ∧ ((∃ n8 : Nat, ((n0 + n8) = n1)) → (n5 = 0))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n5)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n5) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n6)))))))) → (((((n4 * n6) = 0) → (n7 = 0)) ∧ ((∃ n8 : Nat, (((Nat.succ 0) + n8) = (n4 * n6))) → (∃ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (n4 * n6))) ∧ ((((n4 * n6) * n7) + n8) = n3))))) → (n2 = n7)))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ 0) + n21) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n21 : Nat, (n2 = ((n21 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n21 : Nat, (n4 = ((n21 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) → (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n21 : Nat, (n6 = ((n21 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) → ((∀ n21 : Nat, (∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n21) + n28) = (Nat.succ n8))) → (((∃ n28 : Nat, (((Nat.succ n22) + n28) = (Nat.succ ((Nat.succ n21) * n1)))) ∧ (∃ n28 : Nat, (n0 = ((n28 * (Nat.succ ((Nat.succ n21) * n1))) + n22)))) → (((∃ n28 : Nat, (((Nat.succ n23) + n28) = (Nat.succ ((Nat.succ n21) * n3)))) ∧ (∃ n28 : Nat, (n2 = ((n28 * (Nat.succ ((Nat.succ n21) * n3))) + n23)))) → (((∃ n28 : Nat, (((Nat.succ n24) + n28) = (Nat.succ ((Nat.succ n21) * n5)))) ∧ (∃ n28 : Nat, (n4 = ((n28 * (Nat.succ ((Nat.succ n21) * n5))) + n24)))) → (((∃ n28 : Nat, (((Nat.succ n25) + n28) = (Nat.succ ((Nat.succ n21) * n7)))) ∧ (∃ n28 : Nat, (n6 = ((n28 * (Nat.succ ((Nat.succ n21) * n7))) + n25)))) → ((∃ n28 : Nat, (∃ n29 : Nat, (((∃ n30 : Nat, (((Nat.succ (Nat.succ 0)) + n30) = (Nat.succ ((Nat.succ 0) * n29)))) ∧ (∃ n30 : Nat, (n28 = ((n30 * (Nat.succ ((Nat.succ 0) * n29))) + (Nat.succ 0))))) ∧ ((∀ n30 : Nat, (∀ n31 : Nat, ((∃ n32 : Nat, (((Nat.succ n30) + n32) = n22)) → (((∃ n32 : Nat, (((Nat.succ n31) + n32) = (Nat.succ ((Nat.succ n30) * n29)))) ∧ (∃ n32 : Nat, (n28 = ((n32 * (Nat.succ ((Nat.succ n30) * n29))) + n31)))) → ((∃ n32 : Nat, (((Nat.succ ((Nat.succ n30) * n31)) + n32) = (Nat.succ ((Nat.succ (Nat.succ n30)) * n29)))) ∧ (∃ n32 : Nat, (n28 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) + ((Nat.succ n30) * n31))))))))) ∧ ((∃ n30 : Nat, (((Nat.succ n26) + n30) = (Nat.succ ((Nat.succ n22) * n29)))) ∧ (∃ n30 : Nat, (n28 = ((n30 * (Nat.succ ((Nat.succ n22) * n29))) + n26)))))))) → ((((∃ n28 : Nat, (((Nat.succ (n23 + n22)) + n28) = n22)) → (n27 = 0)) ∧ ((∃ n28 : Nat, ((n22 + n28) = (n23 + n22))) → (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (((n22 + n28) = (n23 + n22)) ∧ ((∃ n32 : Nat, (∃ n33 : Nat, (((∃ n34 : Nat, (((Nat.succ (Nat.succ 0)) + n34) = (Nat.succ ((Nat.succ 0) * n33)))) ∧ (∃ n34 : Nat, (n32 = ((n34 * (Nat.succ ((Nat.succ 0) * n33))) + (Nat.succ 0))))) ∧ ((∀ n34 : Nat, (∀ n35 : Nat, ((∃ n36 : Nat, (((Nat.succ n34) + n36) = (n23 + n22))) → (((∃ n36 : Nat, (((Nat.succ n35) + n36) = (Nat.succ ((Nat.succ n34) * n33)))) ∧ (∃ n36 : Nat, (n32 = ((n36 * (Nat.succ ((Nat.succ n34) * n33))) + n35)))) → ((∃ n36 : Nat, (((Nat.succ ((Nat.succ n34) * n35)) + n36) = (Nat.succ ((Nat.succ (Nat.succ n34)) * n33)))) ∧ (∃ n36 : Nat, (n32 = ((n36 * (Nat.succ ((Nat.succ (Nat.succ n34)) * n33))) + ((Nat.succ n34) * n35))))))))) ∧ ((∃ n34 : Nat, (((Nat.succ n29) + n34) = (Nat.succ ((Nat.succ (n23 + n22)) * n33)))) ∧ (∃ n34 : Nat, (n32 = ((n34 * (Nat.succ ((Nat.succ (n23 + n22)) * n33))) + n29)))))))) ∧ ((∃ n32 : Nat, (∃ n33 : Nat, (((∃ n34 : Nat, (((Nat.succ (Nat.succ 0)) + n34) = (Nat.succ ((Nat.succ 0) * n33)))) ∧ (∃ n34 : Nat, (n32 = ((n34 * (Nat.succ ((Nat.succ 0) * n33))) + (Nat.succ 0))))) ∧ ((∀ n34 : Nat, (∀ n35 : Nat, ((∃ n36 : Nat, (((Nat.succ n34) + n36) = n22)) → (((∃ n36 : Nat, (((Nat.succ n35) + n36) = (Nat.succ ((Nat.succ n34) * n33)))) ∧ (∃ n36 : Nat, (n32 = ((n36 * (Nat.succ ((Nat.succ n34) * n33))) + n35)))) → ((∃ n36 : Nat, (((Nat.succ ((Nat.succ n34) * n35)) + n36) = (Nat.succ ((Nat.succ (Nat.succ n34)) * n33)))) ∧ (∃ n36 : Nat, (n32 = ((n36 * (Nat.succ ((Nat.succ (Nat.succ n34)) * n33))) + ((Nat.succ n34) * n35))))))))) ∧ ((∃ n34 : Nat, (((Nat.succ n30) + n34) = (Nat.succ ((Nat.succ n22) * n33)))) ∧ (∃ n34 : Nat, (n32 = ((n34 * (Nat.succ ((Nat.succ n22) * n33))) + n30)))))))) ∧ ((∃ n32 : Nat, (∃ n33 : Nat, (((∃ n34 : Nat, (((Nat.succ (Nat.succ 0)) + n34) = (Nat.succ ((Nat.succ 0) * n33)))) ∧ (∃ n34 : Nat, (n32 = ((n34 * (Nat.succ ((Nat.succ 0) * n33))) + (Nat.succ 0))))) ∧ ((∀ n34 : Nat, (∀ n35 : Nat, ((∃ n36 : Nat, (((Nat.succ n34) + n36) = n28)) → (((∃ n36 : Nat, (((Nat.succ n35) + n36) = (Nat.succ ((Nat.succ n34) * n33)))) ∧ (∃ n36 : Nat, (n32 = ((n36 * (Nat.succ ((Nat.succ n34) * n33))) + n35)))) → ((∃ n36 : Nat, (((Nat.succ ((Nat.succ n34) * n35)) + n36) = (Nat.succ ((Nat.succ (Nat.succ n34)) * n33)))) ∧ (∃ n36 : Nat, (n32 = ((n36 * (Nat.succ ((Nat.succ (Nat.succ n34)) * n33))) + ((Nat.succ n34) * n35))))))))) ∧ ((∃ n34 : Nat, (((Nat.succ n31) + n34) = (Nat.succ ((Nat.succ n28) * n33)))) ∧ (∃ n34 : Nat, (n32 = ((n34 * (Nat.succ ((Nat.succ n28) * n33))) + n31)))))))) ∧ (((n30 * n31) * n27) = n29))))))))))) → (((∃ n28 : Nat, (((Nat.succ (n23 + n22)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n3)))) ∧ (∃ n28 : Nat, (n2 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n3))) + (n23 + n22))))) ∧ (((∃ n28 : Nat, (((Nat.succ (n26 * n24)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n5)))) ∧ (∃ n28 : Nat, (n4 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n5))) + (n26 * n24))))) ∧ ((∃ n28 : Nat, (((Nat.succ (n27 * n25)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n7)))) ∧ (∃ n28 : Nat, (n6 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n7))) + (n27 * n25))))))))))))))))))))) → (((∃ n21 : Nat, (((Nat.succ n9) + n21) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n21 : Nat, (n0 = ((n21 * (Nat.succ ((Nat.succ n8) * n1))) + n9)))) → (((∃ n21 : Nat, (((Nat.succ n10) + n21) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n21 : Nat, (n2 = ((n21 * (Nat.succ ((Nat.succ n8) * n3))) + n10)))) → (((∃ n21 : Nat, (((Nat.succ n11) + n21) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n21 : Nat, (n4 = ((n21 * (Nat.succ ((Nat.succ n8) * n5))) + n11)))) → (((∃ n21 : Nat, (((Nat.succ n12) + n21) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n21 : Nat, (n6 = ((n21 * (Nat.succ ((Nat.succ n8) * n7))) + n12)))) → (((∃ n21 : Nat, (((Nat.succ n13) + n21) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3)))) ∧ (∃ n21 : Nat, (n2 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + n13)))) → (((∃ n21 : Nat, (((Nat.succ n14) + n21) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5)))) ∧ (∃ n21 : Nat, (n4 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n14)))) → (((∃ n21 : Nat, (((Nat.succ n15) + n21) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n21 : Nat, (n6 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n15)))) → ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n10)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n16) + n23) = (Nat.succ ((Nat.succ n10) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n10) * n22))) + n16)))))))) → ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n13)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n17) + n23) = (Nat.succ ((Nat.succ n13) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n13) * n22))) + n17)))))))) → ((((n11 = 0) → (n18 = 0)) ∧ ((∃ n21 : Nat, (((Nat.succ 0) + n21) = n11)) → (∃ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n21) + n22) = n11)) ∧ (((n11 * n18) + n21) = n16))))) → ((((n14 = 0) → (n19 = 0)) ∧ ((∃ n21 : Nat, (((Nat.succ 0) + n21) = n14)) → (∃ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n21) + n22) = n14)) ∧ (((n14 * n19) + n21) = n17))))) → ((((∃ n21 : Nat, (((Nat.succ (n10 + n9)) + n21) = n9)) → (n20 = 0)) ∧ ((∃ n21 : Nat, ((n9 + n21) = (n10 + n9))) → (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (((n9 + n21) = (n10 + n9)) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = (n10 + n9))) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n22) + n27) = (Nat.succ ((Nat.succ (n10 + n9)) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ (n10 + n9)) * n26))) + n22)))))))) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n9)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n23) + n27) = (Nat.succ ((Nat.succ n9) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n9) * n26))) + n23)))))))) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n21)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n24) + n27) = (Nat.succ ((Nat.succ n21) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n21) * n26))) + n24)))))))) ∧ (((n23 * n24) * n20) = n22))))))))))) → (n19 = (n20 * n18))))))))))))))))))))))))))))))))))))))))))))) :=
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
