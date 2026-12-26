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
v n0
+ 1 2
v n2
v n1
+ 4 5
s 6
= 3 7
bot
imp 8 9
all 10
imp 11 9
all 12
all 13
= 3 5
imp 15 9
all 16
imp 17 9
+ 5 2
s 1
s 20
* 21 0
= 19 22
imp 23 9
all 24
imp 25 9
imp 26 9
imp 18 27
all 28
* 21 4
s 30
+ 31 2
= 32 5
imp 33 9
all 34
imp 35 9
* 21 5
s 37
+ 38 2
= 39 4
imp 40 9
all 41
imp 42 9
imp 43 9
imp 36 44
all 45
all 46
+ 4 2
= 48 5
imp 49 9
all 50
imp 51 9
v n3
+ 53 4
+ 54 2
= 55 1
imp 56 9
all 57
imp 58 9
+ 20 2
+ 53 5
= 60 61
imp 62 9
all 63
imp 64 9
+ 53 2
= 66 37
imp 67 9
all 68
imp 69 9
imp 65 70
imp 59 71
imp 52 72
all 73
all 74
all 75
= 66 30
imp 77 9
all 78
imp 79 9
imp 80 70
imp 52 81
all 82
all 83
all 84
+ 61 2
= 86 1
imp 87 9
all 88
imp 89 9
imp 90 59
imp 52 91
all 92
all 93
all 94
* 21 53
= 19 96
imp 97 9
all 98
imp 99 9
= 48 96
imp 101 9
all 102
imp 103 9
imp 100 104
imp 52 105
all 106
all 107
all 108
+ 5 0
+ 110 2
= 111 1
imp 112 9
all 113
imp 114 9
= 19 1
imp 116 9
all 117
imp 118 9
imp 115 119
all 120
imp 26 119
all 122
imp 119 115
all 124
+ 2 5
= 19 126
all 127
all 128
v n4
s 54
= 130 131
= 53 5
= 4 2
s 19
= 130 135
imp 134 136
imp 133 137
imp 132 138
all 139
all 140
all 141
all 142
all 143
+ 7 2
s 145
+ 6 2
+ 147 20
= 146 148
all 149
all 150
all 151
+ 4 135
s 153
= 154 148
all 155
all 156
all 157
= 4 135
+ 130 5
s 160
+ 2 53
s 162
+ 161 163
s 164
+ 130 4
+ 166 53
+ 167 20
= 165 168
imp 159 169
all 170
all 171
all 172
all 173
all 174
imp 175 9
imp 158 176
imp 177 9
imp 178 9
imp 152 179
imp 180 9
imp 181 9
imp 144 182
imp 183 9
imp 184 9
imp 129 185
imp 186 9
imp 187 9
imp 125 188
imp 189 9
imp 190 9
imp 123 191
imp 192 9
imp 193 9
imp 121 194
imp 195 9
imp 196 9
imp 109 197
imp 198 9
imp 199 9
imp 95 200
imp 201 9
imp 202 9
imp 85 203
imp 204 9
imp 205 9
imp 76 206
imp 207 9
imp 208 9
imp 47 209
imp 210 9
imp 211 9
imp 29 212
imp 213 9
imp 214 9
imp 14 215
imp 216 9
= 145 1
imp 218 9
all 219
imp 220 9
= 5 0
imp 221 222
all 223
all 224
= 2 0
imp 221 226
all 227
all 228
= 3 4
imp 230 9
all 231
imp 232 9
= 60 6
imp 234 9
all 235
imp 236 9
imp 18 237
imp 233 238
all 239
all 240
= 60 7
imp 242 9
all 243
imp 244 9
imp 18 245
imp 233 246
all 247
all 248
s 5
= 32 250
imp 251 9
all 252
imp 253 9
imp 254 9
imp 119 255
imp 233 256
all 257
all 258
imp 259 9
imp 249 260
imp 261 9
imp 262 9
imp 241 263
imp 264 9
imp 265 9
imp 229 266
imp 267 9
imp 268 9
imp 225 269
imp 270 9
imp 271 9
imp 217 272
imp 273 9"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n0
z
+ 0 1
= 2 0
all 3
+ 1 0
= 5 0
all 6
v n1
s 8
+ 9 0
+ 8 0
s 11
= 10 12
all 13
all 14
+ 0 8
= 11 16
all 17
all 18
v n2
+ 20 8
+ 21 0
+ 20 11
= 22 23
all 24
all 25
all 26
+ 20 0
+ 28 8
= 22 29
all 30
all 31
all 32
+ 8 28
= 23 34
all 35
all 36
all 37
= 28 11
= 20 8
imp 39 40
all 41
all 42
all 43
+ 0 20
= 45 16
imp 46 40
all 47
all 48
all 49
* 0 1
= 51 1
all 52
* 1 0
= 54 1
all 55
s 1
* 0 57
= 58 0
all 59
* 57 0
= 61 0
all 62
* 9 0
* 8 0
+ 65 0
= 64 66
all 67
all 68
* 0 8
= 65 70
all 71
all 72
* 20 11
* 20 8
* 20 0
+ 75 76
= 74 77
all 78
all 79
all 80
* 21 0
+ 76 65
= 82 83
all 84
all 85
all 86
* 75 0
* 20 65
= 88 89
all 90
all 91
all 92
= 11 8
bot
imp 94 95
all 96
imp 97 95
all 98
= 5 8
imp 100 95
all 101
imp 102 95
all 103
= 8 0
= 28 8
imp 106 95
all 107
imp 108 95
imp 105 109
all 110
all 111
v n3
+ 113 0
= 114 20
imp 115 95
all 116
imp 117 95
= 114 8
imp 119 95
all 120
imp 121 95
imp 109 122
imp 118 123
all 124
all 125
all 126
v n4
+ 128 0
= 129 113
imp 130 95
all 131
imp 132 95
+ 128 20
+ 134 0
+ 113 8
= 135 136
imp 137 95
all 138
imp 139 95
imp 109 140
imp 133 141
all 142
all 143
all 144
all 145
* 128 20
+ 147 0
* 113 8
= 148 149
imp 150 95
all 151
imp 152 95
imp 109 153
imp 133 154
all 155
all 156
all 157
all 158
s 20
+ 160 0
= 161 9
imp 162 95
all 163
imp 164 95
imp 109 165
all 166
all 167
= 10 8
imp 169 95
all 170
imp 171 95
imp 172 95
all 173
= 0 1
imp 175 95
s 0
= 8 177
imp 178 95
all 179
imp 180 95
imp 176 181
all 182
imp 109 95
= 11 20
imp 185 95
all 186
imp 187 95
imp 184 188
all 189
all 190
imp 105 95
= 161 8
imp 193 95
all 194
imp 195 95
imp 192 196
imp 109 197
all 198
all 199
imp 188 105
imp 109 201
all 202
all 203
= 10 20
imp 205 95
all 206
imp 207 95
imp 184 208
all 209
all 210
= 113 8
= 20 0
+ 113 20
= 214 11
imp 213 215
imp 212 216
all 217
all 218
all 219
all 220
+ 57 0
= 177 222
all 223
* 1 20
+ 225 0
= 8 226
imp 105 227
all 228
all 229
all 230
v n6
v n5
+ 232 233
= 234 20
+ 128 113
= 236 8
* 232 0
+ 238 128
* 233 0
+ 240 113
+ 239 241
+ 76 8
= 242 243
imp 237 244
imp 235 245
all 246
all 247
all 248
all 249
all 250
all 251
all 252
* 113 20
= 254 65
imp 213 255
imp 212 256
all 257
all 258
all 259
all 260
* 233 128
= 262 20
* 233 113
= 264 8
* 128 0
+ 266 113
* 233 267
= 268 243
imp 265 269
imp 263 270
all 271
all 272
all 273
all 274
all 275
all 276
imp 196 95
imp 278 188
all 279
all 280
s 21
+ 282 0
= 283 57
imp 284 95
all 285
imp 286 95
= 8 1
imp 287 288
all 289
all 290
imp 287 175
all 292
all 293
= 222 20
imp 295 95
all 296
imp 297 95
= 222 8
imp 299 95
all 300
imp 301 95
s 57
+ 303 0
= 304 21
imp 305 95
all 306
imp 307 95
imp 302 308
imp 298 309
all 310
all 311
= 304 282
imp 313 95
all 314
imp 315 95
imp 302 316
imp 298 317
all 318
all 319
= 11 57
imp 321 95
all 322
imp 323 95
s 303
* 325 20
s 326
+ 327 0
= 328 9
imp 329 95
all 330
imp 331 95
imp 332 95
imp 324 333
imp 298 334
all 335
all 336
imp 337 95
imp 320 338
imp 339 95
imp 340 95
imp 312 341
imp 342 95
imp 343 95
imp 294 344
imp 345 95
imp 346 95
imp 291 347
imp 348 95
= 222 282
imp 350 95
all 351
imp 352 95
all 353
all 354
* 325 1
= 11 356
imp 357 95
all 358
imp 359 95
imp 360 95
imp 302 361
all 362
= 328 8
imp 364 95
all 365
imp 366 95
* 325 8
s 368
+ 369 0
= 370 20
imp 371 95
all 372
imp 373 95
imp 374 95
imp 367 375
all 376
all 377
+ 214 0
= 379 57
imp 380 95
all 381
imp 382 95
= 304 136
imp 384 95
all 385
imp 386 95
= 114 368
imp 388 95
all 389
imp 390 95
imp 387 391
imp 383 392
imp 109 393
all 394
all 395
all 396
= 114 326
imp 398 95
all 399
imp 400 95
imp 401 391
imp 109 402
all 403
all 404
all 405
+ 136 0
= 407 57
imp 408 95
all 409
imp 410 95
imp 411 383
imp 109 412
all 413
all 414
all 415
* 325 113
= 11 417
imp 418 95
all 419
imp 420 95
= 28 417
imp 422 95
all 423
imp 424 95
imp 421 425
imp 109 426
all 427
all 428
all 429
+ 8 1
+ 431 0
= 432 57
imp 433 95
all 434
imp 435 95
imp 436 324
all 437
imp 360 324
all 439
imp 324 436
all 441
s 214
= 128 443
= 128 12
imp 213 445
imp 212 446
imp 444 447
all 448
all 449
all 450
all 451
all 452
s 283
+ 22 303
= 454 455
all 456
all 457
all 458
+ 20 12
s 460
= 461 455
all 462
all 463
all 464
= 20 12
+ 128 8
s 467
+ 0 113
s 469
+ 468 470
s 471
+ 134 113
+ 473 303
= 472 474
imp 466 475
all 476
all 477
all 478
all 479
all 480
imp 481 95
imp 465 482
imp 483 95
imp 484 95
imp 459 485
imp 486 95
imp 487 95
imp 453 488
imp 489 95
imp 490 95
imp 19 491
imp 492 95
imp 493 95
imp 442 494
imp 495 95
imp 496 95
imp 440 497
imp 498 95
imp 499 95
imp 438 500
imp 501 95
imp 502 95
imp 430 503
imp 504 95
imp 505 95
imp 416 506
imp 507 95
imp 508 95
imp 406 509
imp 510 95
imp 511 95
imp 397 512
imp 513 95
imp 514 95
imp 378 515
imp 516 95
imp 517 95
imp 363 518
imp 519 95
imp 520 95
imp 355 521
imp 522 95
hyp
= 283 1
imp 525 95
all 526
imp 527 95
imp 528 95
+ 443 0
= 530 8
imp 531 95
all 532
imp 533 95
imp 534 95
= 10 443
imp 536 95
all 537
imp 538 95
imp 535 539
spec 210 12 524
spec 540 1 541
= 222 1
imp 543 95
all 544
imp 545 95
spec 173 1 524
= 222 443
imp 548 95
all 549
imp 550 95
imp 534 302
imp 551 552
imp 109 302
imp 298 554
all 555
spec 126 57 524
spec 556 12 557
spec 553 1 558
+ 57 16
= 560 12
spec 351 16 524
+ 8 20
+ 57 563
= 564 0
* 57 8
+ 566 57
+ 61 567
= 0 282
= 282 0
+ 57 11
+ 57 21
= 572 0
* 1 8
+ 574 57
+ 54 575
+ 566 1
+ 61 577
+ 576 578
+ 575 577
= 580 567
+ 1 57
= 582 57
+ 225 57
* 57 20
+ 585 1
+ 584 586
+ 585 57
= 587 588
+ 54 584
+ 61 586
+ 590 591
+ 61 588
= 592 593
imp 589 594
imp 583 595
* 1 113
+ 597 57
* 57 113
+ 599 1
+ 598 600
= 601 8
+ 54 598
+ 61 600
+ 603 604
+ 61 8
= 605 606
imp 602 607
imp 583 608
all 609
= 582 20
* 1 128
+ 612 57
* 57 128
+ 614 1
+ 613 615
= 616 8
+ 54 613
+ 61 615
+ 618 619
= 620 243
imp 617 621
imp 611 622
all 623
all 624
* 1 233
+ 626 57
+ 627 113
= 628 8
+ 54 627
+ 61 113
+ 630 631
= 632 243
imp 629 633
imp 611 634
all 635
all 636
all 637
+ 54 128
+ 639 631
= 640 243
imp 237 641
imp 611 642
all 643
all 644
all 645
all 646
+ 1 233
= 648 20
+ 639 241
= 650 243
imp 237 651
imp 649 652
all 653
all 654
all 655
all 656
all 657
spec 252 1 524
spec 658 57 659
spec 647 575 660
spec 638 577 661
spec 625 57 662
spec 610 567 663
spec 596 0 664
spec 6 57 524
mp 583 665 666
+ 57 1
= 668 57
+ 54 57
+ 61 1
+ 670 671
+ 61 57
= 672 673
imp 669 674
imp 583 675
= 668 8
= 672 606
imp 677 678
imp 583 679
all 680
= 672 243
imp 677 682
imp 611 683
all 684
all 685
+ 57 113
= 687 8
+ 670 631
= 689 243
imp 688 690
imp 611 691
all 692
all 693
all 694
spec 647 57 660
spec 695 1 696
spec 686 57 697
spec 681 57 698
spec 676 8 699
mp 583 700 666
spec 3 57 524
mp 669 701 702
mp 581 667 703
= 11 578
= 57 576
+ 574 584
= 57 707
= 21 0
+ 707 0
= 572 710
imp 709 711
imp 708 712
= 57 8
= 214 0
+ 57 214
= 716 11
imp 715 717
imp 714 718
all 719
+ 57 20
= 721 11
imp 213 722
imp 714 723
all 724
all 725
spec 220 57 524
spec 726 11 727
spec 720 576 728
spec 713 578 729
= 57 575
= 57 0
+ 574 0
= 57 733
imp 732 734
spec 230 0 524
spec 229 57 736
spec 735 575 737
= 57 57
= 57 226
imp 732 740
+ 597 0
= 8 742
imp 105 743
all 744
spec 230 8 524
spec 745 57 746
spec 741 57 747
refl 57
law 749
mp 739 748 750
mp 731 738 751
mp 706 730 752
+ 54 577
+ 574 1
+ 61 755
+ 754 756
+ 577 755
= 758 577
+ 225 1
+ 586 760
= 761 586
+ 54 586
+ 61 760
+ 763 764
= 765 591
imp 762 766
imp 583 767
+ 597 1
+ 600 769
= 770 8
+ 54 600
+ 61 769
+ 772 773
= 774 606
imp 771 775
imp 583 776
all 777
+ 612 1
+ 615 779
= 780 8
+ 54 615
+ 61 779
+ 782 783
= 784 243
imp 781 785
imp 611 786
all 787
all 788
* 57 233
+ 790 1
+ 791 113
= 792 8
+ 54 791
+ 794 631
= 795 243
imp 793 796
imp 611 797
all 798
all 799
all 800
spec 647 577 660
spec 801 755 802
spec 789 57 803
spec 778 577 804
spec 768 0 805
mp 583 806 666
+ 1 1
= 808 1
+ 54 1
+ 671 810
= 811 671
imp 809 812
imp 669 813
= 808 8
= 811 606
imp 815 816
imp 669 817
all 818
= 668 20
= 811 243
imp 815 821
imp 820 822
all 823
all 824
+ 1 113
= 826 8
+ 54 113
+ 671 828
= 829 243
imp 827 830
imp 820 831
all 832
all 833
all 834
+ 61 128
+ 836 828
= 837 243
imp 237 838
imp 820 839
all 840
all 841
all 842
all 843
+ 57 233
= 845 20
+ 836 241
= 847 243
imp 237 848
imp 846 849
all 850
all 851
all 852
all 853
all 854
spec 252 57 524
spec 855 1 856
spec 844 1 857
spec 835 1 858
spec 825 57 859
spec 819 1 860
spec 814 8 861
mp 669 862 702
spec 3 1 524
mp 809 863 864
mp 759 807 865
= 0 756
= 8 754
+ 574 586
= 20 869
+ 869 0
= 21 871
imp 105 872
imp 870 873
= 128 8
= 134 11
imp 213 876
imp 875 877
all 878
all 879
spec 220 8 524
spec 880 0 881
spec 218 754 882
spec 874 756 883
= 0 869
= 869 0
+ 1 8
spec 6 8 524
+ 1 577
+ 1 586
= 890 5
= 586 0
add0 8
law 893
= 586 2
spec 62 8 524
refl 577
law 897
subst 895 566 8 896 898
subst 892 431 8 894 899
refl 889
law 901
subst 891 577 8 900 902
+ 0 586
= 869 904
spec 55 0 524
refl 754
law 907
subst 905 54 1 906 908
subst 886 889 887 903 909
subst 886 887 8 888 910
subst 885 754 8 911 908
mp 868 884 912
+ 566 760
= 0 914
= 914 0
add0 0
law 917
+ 0 755
+ 8 760
= 920 11
= 760 0
add0 1
law 923
= 760 2
spec 55 8 524
refl 755
law 927
subst 925 574 1 926 928
subst 922 808 1 924 929
refl 919
law 931
subst 921 755 1 930 932
+ 0 760
= 914 934
spec 62 0 524
refl 756
law 937
subst 935 61 0 936 938
subst 916 919 2 933 939
subst 916 2 0 918 940
subst 915 756 0 941 938
mp 867 913 942
subst 709 757 578 866 943
mp 705 753 944
subst 573 579 568 704 945
spec 223 11 524
subst 570 571 568 946 947
refl 12
law 949
subst 569 12 568 948 950
= 16 578
= 563 0
= 564 710
imp 953 954
imp 708 955
+ 20 113
= 957 0
+ 57 957
= 959 11
imp 958 960
imp 714 961
all 962
spec 726 16 727
spec 963 576 964
spec 956 578 965
= 668 0
+ 54 755
+ 576 968
+ 575 755
= 970 575
+ 584 760
= 972 584
+ 54 760
+ 590 974
= 975 590
imp 973 976
imp 809 977
+ 598 769
= 979 8
+ 54 769
+ 603 981
+ 54 8
= 982 983
imp 980 984
imp 809 985
all 986
= 808 20
+ 613 779
= 989 8
+ 54 779
+ 618 991
= 992 243
imp 990 993
imp 988 994
all 995
all 996
+ 630 828
= 998 243
imp 629 999
imp 988 1000
all 1001
all 1002
all 1003
+ 639 828
= 1005 243
imp 237 1006
imp 988 1007
all 1008
all 1009
all 1010
all 1011
spec 658 1 659
spec 1012 575 1013
spec 1004 755 1014
spec 997 1 1015
spec 987 575 1016
spec 978 0 1017
mp 809 1018 864
+ 670 810
= 1020 670
imp 669 1021
imp 809 1022
= 1020 983
imp 677 1024
imp 809 1025
all 1026
= 1020 243
imp 677 1028
imp 988 1029
all 1030
all 1031
+ 670 828
= 1033 243
imp 688 1034
imp 988 1035
all 1036
all 1037
all 1038
spec 1012 57 1013
spec 1039 1 1040
spec 1032 1 1041
spec 1027 57 1042
spec 1023 8 1043
mp 809 1044 864
mp 669 1045 702
mp 971 1019 1046
= 1 968
= 1 0
= 668 710
imp 1049 1050
imp 708 1051
= 668 11
imp 1049 1053
imp 714 1054
all 1055
spec 726 1 727
spec 1056 576 1057
spec 1052 968 1058
mp 706 1059 752
= 1 755
= 1 733
imp 1049 1062
spec 229 1 736
spec 1063 755 1064
= 1 1
= 1 226
imp 1049 1067
spec 745 1 746
spec 1068 1 1069
refl 1
law 1071
mp 1066 1070 1072
mp 1061 1065 1073
mp 1048 1060 1074
subst 967 969 576 1047 1075
spec 223 1 524
subst 732 668 576 1076 1077
mp 706 966 1078
+ 756 754
+ 755 577
= 1081 577
+ 760 586
= 1083 586
+ 764 763
= 1085 591
imp 1084 1086
imp 669 1087
+ 769 600
= 1089 8
+ 773 772
= 1091 606
imp 1090 1092
imp 669 1093
all 1094
+ 779 615
= 1096 8
+ 783 782
= 1098 243
imp 1097 1099
imp 820 1100
all 1101
all 1102
+ 626 1
+ 1104 113
= 1105 8
+ 61 1104
+ 1107 828
= 1108 243
imp 1106 1109
imp 820 1110
all 1111
all 1112
all 1113
spec 844 755 857
spec 1114 577 1115
spec 1103 57 1116
spec 1095 577 1117
spec 1088 0 1118
mp 669 1119 702
+ 810 671
= 1121 671
imp 809 1122
imp 583 1123
= 1121 606
imp 815 1125
imp 583 1126
all 1127
= 1121 243
imp 815 1129
imp 611 1130
all 1131
all 1132
+ 810 631
= 1134 243
imp 827 1135
imp 611 1136
all 1137
all 1138
all 1139
spec 647 1 660
spec 1140 1 1141
spec 1133 57 1142
spec 1128 1 1143
spec 1124 8 1144
mp 583 1145 666
mp 809 1146 864
mp 1082 1120 1147
= 8 914
+ 914 0
= 563 1150
imp 213 1151
imp 1149 1152
= 113 0
= 957 11
imp 1154 1155
imp 40 1156
all 1157
spec 220 0 524
spec 219 8 1159
spec 1158 756 1160
spec 1153 754 1161
mp 867 1162 942
mp 868 1163 912
subst 953 1080 578 1148 1164
mp 952 1079 1165
subst 565 579 568 704 1166
subst 565 568 12 951 1167
mp 561 562 1168
intro 1169
mp 353 559 1170
mp 528 1171 524
mp 546 547 1172
intro 1173
mp 529 542 1174
gen 1175
gen 1176
mp 355 524 1177
+ 8 356
s 1179
+ 1180 0
= 1181 1179
imp 1182 95
all 1183
imp 1184 95
+ 0 356
spec 173 1186 524
+ 57 8
+ 1188 0
= 1189 1179
imp 1190 95
all 1191
imp 1192 95
= 1181 1188
imp 1194 95
all 1195
imp 1196 95
+ 20 356
s 1198
+ 1199 0
= 1200 721
imp 1201 95
all 1202
imp 1203 95
+ 721 0
= 1205 8
imp 1206 95
all 1207
imp 1208 95
= 1200 8
imp 1210 95
all 1211
imp 1212 95
imp 1209 1213
imp 1204 1214
+ 113 356
s 1216
+ 1217 0
= 1218 20
imp 1219 95
all 1220
imp 1221 95
= 1218 8
imp 1223 95
all 1224
imp 1225 95
imp 109 1226
imp 1222 1227
all 1228
s 1186
spec 126 1230 524
spec 1229 222 1231
spec 1215 1186 1232
+ 1230 1
= 1234 222
spec 1195 1 524
+ 1180 1
= 1237 0
= 0 1188
= 1188 0
spec 676 0 699
mp 583 1241 666
mp 669 1242 702
= 0 671
= 57 670
+ 575 0
= 1188 1246
imp 105 1247
imp 731 1248
spec 726 0 727
spec 725 670 1250
spec 1249 671 1251
spec 735 57 737
mp 739 1253 750
mp 1245 1252 1254
= 0 577
= 577 0
= 577 2
refl 671
law 1259
subst 1258 61 0 936 1260
subst 1257 2 0 918 1261
subst 1256 671 0 1262 1260
mp 1244 1255 1263
subst 1240 672 673 1243 1264
refl 222
law 1266
subst 1239 222 673 1265 1267
+ 673 810
= 1269 673
imp 669 1270
imp 669 1271
= 1269 606
imp 677 1273
imp 669 1274
all 1275
= 1269 243
imp 677 1277
imp 820 1278
all 1279
all 1280
+ 673 828
= 1282 243
imp 688 1283
imp 820 1284
all 1285
all 1286
all 1287
spec 844 57 857
spec 1288 1 1289
spec 1281 57 1290
spec 1276 57 1291
spec 1272 0 1292
mp 669 1293 702
mp 669 1294 702
= 1 810
= 1230 673
= 1180 567
+ 567 0
= 1237 1299
imp 1049 1300
imp 1298 1301
= 1199 8
+ 1199 1
= 1304 11
imp 1049 1305
imp 1303 1306
all 1307
= 1217 8
+ 1217 20
= 1310 11
imp 213 1311
imp 1309 1312
all 1313
all 1314
spec 220 1230 524
spec 1315 1 1316
spec 1308 673 1317
spec 1302 810 1318
= 1180 0
+ 57 1186
+ 57 1179
= 1322 0
= 1186 671
= 1179 0
= 1322 1246
imp 1325 1326
imp 731 1327
= 1198 0
+ 57 1198
= 1330 11
imp 1329 1331
imp 714 1332
all 1333
spec 726 1186 727
spec 1334 670 1335
spec 1328 671 1336
mp 1245 1337 1254
spec 814 0 861
mp 669 1339 702
mp 809 1340 864
= 356 810
= 8 577
= 356 0
+ 577 0
= 1179 1345
imp 1344 1346
imp 1343 1347
= 1198 11
imp 1344 1349
imp 40 1350
all 1351
spec 219 356 1159
spec 1352 671 1353
spec 1348 810 1354
mp 1244 1355 1263
* 325 810
= 356 1
= 1357 810
imp 1358 1359
imp 1358 1360
= 356 8
= 1357 983
imp 1362 1363
imp 1358 1364
all 1365
= 356 20
= 1357 243
imp 1362 1368
imp 1367 1369
all 1370
all 1371
= 417 8
* 325 828
= 1374 243
imp 1373 1375
imp 1367 1376
all 1377
all 1378
all 1379
* 325 128
= 1381 20
* 325 267
= 1383 243
imp 1373 1384
imp 1382 1385
all 1386
all 1387
all 1388
all 1389
spec 276 325 524
spec 1390 1 1391
spec 1380 1 1392
spec 1372 1 1393
spec 1366 1 1394
spec 1361 0 1395
spec 52 325 524
mp 1358 1396 1397
mp 1358 1398 1397
= 325 325
* 325 0
= 356 1401
imp 1049 1402
imp 1400 1403
= 325 8
= 356 65
imp 1049 1406
imp 1405 1407
all 1408
= 326 65
imp 213 1410
imp 1405 1411
all 1412
all 1413
spec 260 325 524
spec 1414 1 1415
spec 1409 325 1416
spec 1404 810 1417
refl 325
law 1419
mp 1400 1418 1420
spec 1063 1 1064
mp 1066 1422 1072
mp 1296 1421 1423
subst 1344 1357 810 1399 1424
mp 1342 1356 1425
subst 1325 811 671 1341 1426
mp 1324 1338 1427
subst 1323 672 673 1243 1428
spec 223 1186 524
subst 1320 1321 673 1429 1430
mp 1297 1319 1431
mp 1296 1432 1423
subst 1238 1269 673 1295 1433
subst 1238 673 222 1268 1434
mp 1235 1236 1435
intro 1436
mp 1197 1233 1437
= 1205 21
imp 1439 95
all 1440
imp 1441 95
imp 109 1442
imp 298 1443
= 222 113
imp 1445 95
all 1446
imp 1447 95
= 1205 136
imp 1449 95
all 1450
imp 1451 95
imp 109 1452
imp 1448 1453
all 1454
all 1455
spec 145 57 524
spec 1456 0 1457
spec 1455 0 1458
spec 1444 356 1459
mp 302 1460 524
mp 360 1461 524
mp 1193 1438 1462
mp 1185 1187 1463
intro 1464
intro 1465
gen 1466
mp 363 524 1467
* 8 325
+ 1469 20
s 1470
+ 1471 0
= 1472 1470
imp 1473 95
all 1474
imp 1475 95
* 0 325
+ 1477 8
spec 173 1478 524
* 327 325
+ 1480 369
+ 1481 0
= 1482 1470
imp 1483 95
all 1484
imp 1485 95
= 1472 1481
imp 1487 95
all 1488
imp 1489 95
* 20 325
+ 1491 113
s 1492
+ 1493 0
s 417
* 1495 325
+ 1496 327
= 1494 1497
imp 1498 95
all 1499
imp 1500 95
+ 1497 0
= 1502 8
imp 1503 95
all 1504
imp 1505 95
= 1494 8
imp 1507 95
all 1508
imp 1509 95
imp 1506 1510
imp 1501 1511
* 113 325
+ 1513 128
s 1514
+ 1515 0
= 1516 20
imp 1517 95
all 1518
imp 1519 95
= 1516 8
imp 1521 95
all 1522
imp 1523 95
imp 109 1524
imp 1520 1525
all 1526
* 369 325
s 1401
+ 1528 1529
s 1478
spec 126 1531 524
spec 1527 1530 1532
spec 1512 1478 1533
s 325
s 1535
s 1536
s 1537
s 1538
* 1539 8
+ 325 1540
+ 1531 1541
= 1542 1530
spec 1488 1541 524
* 1539 20
+ 325 1545
+ 1471 1546
= 1547 0
s 1539
* 1549 8
+ 1550 1535
+ 1401 1551
= 0 1481
= 1481 0
+ 1550 325
+ 54 1555
+ 1401 575
+ 1556 1557
+ 1555 575
= 1559 1551
+ 1 325
= 1561 325
* 1549 20
+ 1563 325
+ 1564 584
+ 1563 1535
= 1565 1566
+ 54 1564
+ 1401 584
+ 1568 1569
+ 1401 1566
= 1570 1571
imp 1567 1572
imp 1562 1573
* 1549 113
+ 1575 325
+ 1576 598
= 1577 8
+ 54 1576
+ 1401 598
+ 1579 1580
+ 1401 8
= 1581 1582
imp 1578 1583
imp 1562 1584
all 1585
= 1561 20
* 1549 128
+ 1588 325
+ 1589 613
= 1590 8
+ 54 1589
+ 1401 613
+ 1592 1593
= 1594 243
imp 1591 1595
imp 1587 1596
all 1597
all 1598
* 1549 233
+ 1600 325
+ 1601 113
= 1602 8
+ 54 1601
+ 1401 113
+ 1604 1605
= 1606 243
imp 1603 1607
imp 1587 1608
all 1609
all 1610
all 1611
+ 639 1605
= 1613 243
imp 237 1614
imp 1587 1615
all 1616
all 1617
all 1618
all 1619
spec 658 325 659
spec 1620 1555 1621
spec 1612 575 1622
spec 1599 325 1623
spec 1586 1551 1624
spec 1574 0 1625
spec 6 325 524
mp 1562 1626 1627
+ 325 57
= 1629 1535
+ 1549 1
= 1631 1549
* 1549 0
+ 1633 325
+ 1634 670
+ 1633 1535
= 1635 1636
imp 1630 1637
imp 1632 1638
= 1629 8
+ 1633 8
= 1635 1641
imp 1640 1642
imp 1632 1643
all 1644
= 1631 20
= 1635 243
imp 1640 1647
imp 1646 1648
all 1649
all 1650
+ 325 113
= 1652 8
+ 1634 828
= 1654 243
imp 1653 1655
imp 1646 1656
all 1657
all 1658
all 1659
+ 1633 128
+ 1661 828
= 1662 243
imp 237 1663
imp 1646 1664
all 1665
all 1666
all 1667
all 1668
+ 1549 233
= 1670 20
+ 1661 241
= 1672 243
imp 237 1673
imp 1671 1674
all 1675
all 1676
all 1677
all 1678
all 1679
spec 252 1549 524
spec 1680 1 1681
spec 1669 325 1682
spec 1660 57 1683
spec 1651 1549 1684
spec 1645 1535 1685
spec 1639 8 1686
spec 3 1549 524
mp 1632 1687 1688
= 1629 0
+ 325 1
s 1691
= 1692 177
spec 3 325 524
refl 1692
law 1695
subst 1693 1691 325 1694 1696
addS 325 1
law 1698
subst 1690 1692 1535 1697 1699
mp 1630 1689 1700
mp 1560 1628 1701
= 1529 1557
= 1528 1556
+ 574 1564
= 1480 1705
= 369 0
+ 1705 0
= 1481 1708
imp 1707 1709
imp 1706 1710
= 1496 8
= 327 0
= 1497 11
imp 1713 1714
imp 1712 1715
all 1716
s 1381
* 1718 325
= 1719 8
+ 1719 20
= 1721 11
imp 213 1722
imp 1720 1723
all 1724
all 1725
spec 220 1528 524
spec 1726 1529 1727
spec 1717 1556 1728
spec 1711 1557 1729
= 1480 0
* 325 369
* 325 327
= 1733 0
+ 368 57
+ 54 1735
* 325 1736
* 325 1735
= 1738 1555
+ 326 57
* 325 1740
= 1741 1564
+ 54 1740
* 325 1743
= 1744 1568
imp 1742 1745
imp 1358 1746
+ 417 57
* 325 1748
= 1749 8
+ 54 1748
* 325 1751
= 1752 983
imp 1750 1753
imp 1358 1754
all 1755
+ 1381 57
* 325 1757
= 1758 8
+ 54 1757
* 325 1760
= 1761 243
imp 1759 1762
imp 1367 1763
all 1764
all 1765
spec 1380 1735 1392
spec 1766 1 1767
spec 1756 1555 1768
spec 1747 0 1769
mp 1358 1770 1397
* 325 57
= 1772 325
* 325 325
= 1774 1549
+ 1401 57
* 325 1776
= 1777 1634
imp 1773 1778
imp 1775 1779
= 1772 8
= 1777 1641
imp 1781 1782
imp 1775 1783
all 1784
= 1774 20
= 1777 243
imp 1781 1787
imp 1786 1788
all 1789
all 1790
* 325 1605
= 1792 243
imp 1373 1793
imp 1786 1794
all 1795
all 1796
all 1797
spec 1390 325 1391
spec 1798 57 1799
spec 1791 1549 1800
spec 1785 325 1801
spec 1780 8 1802
= 1774 0
* 325 303
+ 1805 325
= 1806 0
+ 1537 325
= 1808 0
+ 1537 303
s 1810
= 1811 177
= 1810 0
+ 1537 57
s 1814
= 1815 177
= 1814 0
+ 1537 1
s 1818
= 1819 177
spec 3 1537 524
refl 1819
law 1822
subst 1820 1818 1537 1821 1823
addS 1537 1
law 1825
subst 1817 1819 1538 1824 1826
refl 1815
law 1828
subst 1816 1814 1538 1827 1829
addS 1537 57
law 1831
subst 1813 1815 1539 1830 1832
refl 1811
law 1834
subst 1812 1810 1539 1833 1835
addS 1537 303
law 1837
subst 1809 1811 1549 1836 1838
= 1805 1537
= 325 0
+ 1537 0
= 1806 1842
imp 1841 1843
imp 1840 1844
= 1805 8
= 1806 11
imp 1841 1847
imp 1846 1848
all 1849
+ 1805 20
= 1851 11
imp 213 1852
imp 1846 1853
all 1854
all 1855
spec 220 1805 524
spec 1856 325 1857
spec 1850 1537 1858
spec 1845 325 1859
= 1805 0
+ 1772 325
= 1862 0
+ 325 325
= 1864 0
+ 325 303
s 1866
= 1867 177
= 1866 0
s 1629
= 1870 177
refl 1870
law 1872
subst 1871 1629 1535 1700 1873
addS 325 57
law 1875
subst 1869 1870 1536 1874 1876
refl 1867
law 1878
subst 1868 1866 1536 1877 1879
addS 325 303
law 1881
subst 1865 1867 1537 1880 1882
+ 325 0
= 1862 1884
imp 1841 1885
imp 1773 1886
= 1862 11
imp 1841 1888
imp 1781 1889
all 1890
+ 1772 20
= 1892 11
imp 213 1893
imp 1781 1894
all 1895
all 1896
spec 220 1772 524
spec 1897 325 1898
spec 1891 325 1899
spec 1887 325 1900
spec 59 325 524
mp 1773 1901 1902
mp 1400 1903 1420
subst 1863 1864 1537 1883 1904
mulS 325 57
law 1906
subst 1861 1862 1537 1905 1907
mp 1840 1860 1908
mp 1400 1909 1420
subst 1807 1808 1549 1839 1910
mulS 325 303
law 1912
subst 1804 1806 1549 1911 1913
mp 1775 1803 1914
mp 1773 1915 1902
mp 1739 1771 1916
= 369 1736
= 1733 1401
imp 1713 1919
imp 1400 1920
= 1495 0
* 325 1495
= 1923 65
imp 1922 1924
imp 1405 1925
all 1926
spec 1414 369 1415
spec 1927 325 1928
spec 1921 1736 1929
mp 1400 1930 1420
+ 57 368
+ 57 326
= 1933 0
+ 368 1
+ 54 1935
+ 576 1936
+ 575 1935
= 1938 1735
+ 326 1
+ 584 1940
= 1941 1740
+ 54 1940
+ 590 1943
= 1944 1743
imp 1942 1945
imp 809 1946
+ 417 1
+ 598 1948
= 1949 8
+ 54 1948
+ 603 1951
= 1952 983
imp 1950 1953
imp 809 1954
all 1955
+ 1381 1
+ 613 1957
= 1958 8
+ 54 1957
+ 618 1960
= 1961 243
imp 1959 1962
imp 988 1963
all 1964
all 1965
spec 1004 1935 1014
spec 1966 1 1967
spec 1956 1735 1968
spec 1947 0 1969
mp 809 1970 864
+ 1401 1
+ 670 1972
= 1973 1776
imp 669 1974
imp 1562 1975
= 1973 1582
imp 677 1977
imp 1562 1978
all 1979
= 1973 243
imp 677 1981
imp 1587 1982
all 1983
all 1984
+ 670 1605
= 1986 243
imp 688 1987
imp 1587 1988
all 1989
all 1990
all 1991
spec 1620 57 1621
spec 1992 1 1993
spec 1985 325 1994
spec 1980 57 1995
spec 1976 8 1996
mp 1562 1997 1627
mp 669 1998 702
mp 1939 1971 1999
= 368 1936
= 326 0
= 1933 710
imp 2002 2003
imp 708 2004
= 417 0
+ 57 417
= 2007 11
imp 2006 2008
imp 714 2009
all 2010
spec 726 368 727
spec 2011 576 2012
spec 2005 1936 2013
mp 706 2014 752
* 325 754
* 325 577
= 2017 1935
* 325 586
= 2019 1940
* 325 763
= 2021 1943
imp 2020 2022
imp 1358 2023
* 325 600
= 2025 8
* 325 772
= 2027 983
imp 2026 2028
imp 1358 2029
all 2030
* 325 615
= 2032 8
* 325 782
= 2034 243
imp 2033 2035
imp 1367 2036
all 2037
all 2038
spec 1380 577 1392
spec 2039 1 2040
spec 2031 1935 2041
spec 2024 0 2042
mp 1358 2043 1397
* 325 671
= 2045 1972
imp 1358 2046
imp 1773 2047
= 2045 1582
imp 1362 2049
imp 1773 2050
all 2051
= 1772 20
= 2045 243
imp 1362 2054
imp 2053 2055
all 2056
all 2057
* 325 631
= 2059 243
imp 1373 2060
imp 2053 2061
all 2062
all 2063
all 2064
spec 1390 57 1391
spec 2065 1 2066
spec 2058 325 2067
spec 2052 1 2068
spec 2048 8 2069
mp 1773 2070 1902
mp 1358 2071 1397
mp 2018 2044 2072
= 326 1401
imp 213 2074
imp 1400 2075
= 417 65
imp 1154 2077
imp 1405 2078
all 2079
spec 1414 8 1415
spec 2080 325 2081
spec 2076 754 2082
mp 1400 2083 1420
mp 868 2084 912
subst 2002 2016 1936 2073 2085
mp 2001 2015 2086
subst 1934 1937 1736 2000 2087
spec 223 368 524
subst 1713 1932 1736 2088 2089
mp 1918 1931 2090
subst 1734 1737 1556 1917 2091
* 327 0
* 0 327
= 2093 2094
spec 72 369 524
spec 2095 325 2096
subst 1731 1732 1556 2092 2097
mp 1704 1730 2098
+ 57 1401
= 1932 0
+ 1401 755
+ 576 2102
+ 1401 760
+ 590 2104
= 2105 1569
imp 973 2106
imp 1562 2107
+ 1401 769
+ 603 2109
= 2110 1582
imp 980 2111
imp 1562 2112
all 2113
+ 1401 779
+ 618 2115
= 2116 243
imp 990 2117
imp 1587 2118
all 2119
all 2120
+ 630 1605
= 2122 243
imp 629 2123
imp 1587 2124
all 2125
all 2126
all 2127
spec 1620 575 1621
spec 2128 755 2129
spec 2121 325 2130
spec 2114 575 2131
spec 2108 0 2132
mp 1562 2133 1627
mp 971 2134 1046
= 1401 2102
= 368 0
= 1932 710
imp 2137 2138
imp 708 2139
= 1933 11
imp 2002 2141
imp 714 2142
all 2143
spec 726 1401 727
spec 2144 576 2145
spec 2140 2102 2146
mp 706 2147 752
* 325 756
* 325 755
= 2150 755
* 325 760
= 2152 760
* 325 764
= 2154 2104
imp 2153 2155
imp 1773 2156
* 325 769
= 2158 8
* 325 773
= 2160 1582
imp 2159 2161
imp 1773 2162
all 2163
* 325 779
= 2165 8
* 325 783
= 2167 243
imp 2166 2168
imp 2053 2169
all 2170
all 2171
spec 2065 755 2066
spec 2172 325 2173
spec 2164 755 2174
spec 2157 0 2175
mp 1773 2176 1902
spec 1361 8 1395
mp 1358 2178 1397
mp 1358 2179 1397
mp 2151 2177 2180
= 368 1401
imp 105 2182
imp 1400 2183
spec 1414 0 1415
spec 1413 325 2185
spec 2184 756 2186
mp 1400 2187 1420
mp 867 2188 942
subst 2137 2149 2102 2181 2189
mp 2136 2148 2190
subst 2101 2103 1557 2135 2191
spec 223 1401 524
subst 1707 2100 1557 2192 2193
mp 1703 2099 2194
subst 1554 1558 1552 1702 2195
refl 1530
law 2197
subst 1553 1530 1552 2196 2198
+ 1401 567
+ 1540 325
+ 54 2201
+ 2200 2202
+ 567 2201
= 2204 1551
= 1691 325
+ 1545 325
+ 588 2207
= 2208 1566
+ 1401 588
+ 54 2207
+ 2210 2211
= 2212 1571
imp 2209 2213
imp 2206 2214
+ 599 57
* 1539 113
+ 2217 325
+ 2216 2218
= 2219 8
+ 1401 2216
+ 54 2218
+ 2221 2222
= 2223 1582
imp 2220 2224
imp 2206 2225
all 2226
= 1691 20
+ 614 57
* 1539 128
+ 2230 325
+ 2229 2231
= 2232 8
+ 1401 2229
+ 54 2231
+ 2234 2235
= 2236 243
imp 2233 2237
imp 2228 2238
all 2239
all 2240
+ 790 57
+ 2242 113
= 2243 8
+ 1401 2242
+ 2245 828
= 2246 243
imp 2244 2247
imp 2228 2248
all 2249
all 2250
all 2251
+ 1401 128
+ 2253 828
= 2254 243
imp 237 2255
imp 2228 2256
all 2257
all 2258
all 2259
all 2260
+ 325 233
= 2262 20
+ 2253 241
= 2264 243
imp 237 2265
imp 2263 2266
all 2267
all 2268
all 2269
all 2270
all 2271
spec 252 325 524
spec 2272 1 2273
spec 2261 567 2274
spec 2252 2201 2275
spec 2241 325 2276
spec 2227 1551 2277
spec 2215 0 2278
mp 2206 2279 1694
+ 57 325
= 2281 1535
+ 57 1539
= 2283 1549
* 1539 0
+ 2285 325
+ 673 2286
= 2287 1636
imp 2282 2288
imp 2284 2289
= 2281 8
= 2287 1641
imp 2291 2292
imp 2284 2293
all 2294
= 2283 20
= 2287 243
imp 2291 2297
imp 2296 2298
all 2299
all 2300
+ 2285 113
+ 673 2302
= 2303 243
imp 688 2304
imp 2296 2305
all 2306
all 2307
all 2308
+ 836 2302
= 2310 243
imp 237 2311
imp 2296 2312
all 2313
all 2314
all 2315
all 2316
spec 855 1539 856
spec 2317 57 2318
spec 2309 325 2319
spec 2301 1549 2320
spec 2295 1535 2321
spec 2290 8 2322
= 2283 0
+ 1539 57
= 2325 0
+ 1539 1
s 2327
= 2328 177
spec 3 1539 524
refl 2328
law 2331
subst 2329 2327 1539 2330 2332
addS 1539 1
law 2334
subst 2326 2328 1549 2333 2335
+ 0 57
= 222 2337
spec 18 57 524
spec 2338 1539 2339
subst 2324 2325 1549 2336 2340
mp 2284 2323 2341
= 2281 0
spec 2338 325 2339
subst 2343 1629 1535 1700 2344
mp 2282 2342 2345
mp 2205 2280 2346
= 1541 2202
= 1531 2200
+ 368 588
= 1471 2350
= 1546 0
+ 2350 0
= 1547 2353
imp 2352 2354
imp 2351 2355
= 1493 8
+ 325 2217
= 2358 0
+ 1493 2358
= 2360 11
imp 2359 2361
imp 2357 2362
all 2363
= 1515 8
+ 1515 20
= 2366 11
imp 213 2367
imp 2365 2368
all 2369
all 2370
spec 220 1531 524
spec 2371 1541 2372
spec 2364 2200 2373
spec 2356 2202 2374
= 1471 0
+ 57 1478
+ 57 1470
= 2378 0
+ 1401 577
+ 576 2380
+ 1401 586
+ 590 2382
= 2383 2210
imp 589 2384
imp 1562 2385
+ 1401 600
+ 603 2387
= 2388 1582
imp 602 2389
imp 1562 2390
all 2391
+ 1401 615
+ 618 2393
= 2394 243
imp 617 2395
imp 1587 2396
all 2397
all 2398
spec 2128 577 2129
spec 2399 325 2400
spec 2392 567 2401
spec 2386 0 2402
mp 1562 2403 1627
mp 581 2404 703
= 1478 2380
= 1470 0
= 2378 710
imp 2407 2408
imp 708 2409
= 1492 0
+ 57 1492
= 2412 11
imp 2411 2413
imp 714 2414
all 2415
spec 726 1478 727
spec 2416 576 2417
spec 2410 2380 2418
mp 706 2419 752
+ 2102 754
+ 2104 763
= 2422 2382
imp 1084 2423
imp 2206 2424
+ 2109 772
= 2426 1582
imp 1090 2427
imp 2206 2428
all 2429
+ 2115 782
= 2431 243
imp 1097 2432
imp 2228 2433
all 2434
all 2435
+ 1401 1104
+ 2437 828
= 2438 243
imp 1106 2439
imp 2228 2440
all 2441
all 2442
all 2443
spec 2261 755 2274
spec 2444 577 2445
spec 2436 325 2446
spec 2430 577 2447
spec 2425 0 2448
mp 2206 2449 1694
mp 1082 2450 1147
= 1477 2102
+ 368 760
= 1469 2453
+ 2453 0
= 1470 2455
imp 213 2456
imp 2454 2457
= 1491 8
= 1492 11
imp 1154 2460
imp 2459 2461
all 2462
= 1513 8
+ 1513 20
= 2465 11
imp 213 2466
imp 2464 2467
all 2468
all 2469
spec 220 1477 524
spec 2470 8 2471
spec 2463 2102 2472
spec 2458 754 2473
= 1469 0
spec 72 0 524
spec 71 325 2476
subst 2475 1401 2102 2190 2477
mp 2452 2474 2478
mp 868 2479 912
subst 2407 2421 2380 2451 2480
mp 2406 2420 2481
subst 2379 2381 2200 2405 2482
spec 223 1478 524
subst 2376 2377 2200 2483 2484
mp 2349 2375 2485
+ 574 325
+ 54 2487
+ 1540 1
+ 54 2489
+ 2488 2490
+ 2487 2489
= 2492 2201
+ 225 325
+ 1545 1
+ 2494 2495
= 2496 2207
+ 54 2494
+ 54 2495
+ 2498 2499
= 2500 2211
imp 2497 2501
imp 809 2502
+ 597 325
+ 2217 1
+ 2504 2505
= 2506 8
+ 54 2504
+ 54 2505
+ 2508 2509
= 2510 983
imp 2507 2511
imp 809 2512
all 2513
+ 612 325
+ 2230 1
+ 2515 2516
= 2517 8
+ 54 2515
+ 54 2516
+ 2519 2520
= 2521 243
imp 2518 2522
imp 988 2523
all 2524
all 2525
+ 626 325
+ 2527 113
= 2528 8
+ 54 2527
+ 2530 828
= 2531 243
imp 2529 2532
imp 988 2533
all 2534
all 2535
all 2536
spec 1012 2487 1013
spec 2537 2489 2538
spec 2526 1 2539
spec 2514 2201 2540
spec 2503 0 2541
mp 809 2542 864
+ 1 1539
= 2544 1539
+ 54 325
+ 2285 1
+ 2546 2547
= 2548 2286
imp 2206 2549
imp 2545 2550
= 1691 8
+ 2285 8
= 2548 2553
imp 2552 2554
imp 2545 2555
all 2556
= 2544 20
= 2548 243
imp 2552 2559
imp 2558 2560
all 2561
all 2562
+ 2546 2302
= 2564 243
imp 1653 2565
imp 2558 2566
all 2567
all 2568
all 2569
+ 639 2302
= 2571 243
imp 237 2572
imp 2558 2573
all 2574
all 2575
all 2576
all 2577
spec 658 1539 659
spec 2578 325 2579
spec 2570 1 2580
spec 2563 1539 2581
spec 2557 325 2582
spec 2551 8 2583
spec 6 1539 524
mp 2545 2584 2585
mp 2206 2586 1694
mp 2493 2543 2587
= 1540 2490
= 325 2488
+ 574 2494
= 325 2591
= 1545 0
+ 2591 0
= 1546 2594
imp 2593 2595
imp 2592 2596
= 2217 0
= 2358 11
imp 2598 2599
imp 1405 2600
all 2601
+ 325 20
= 2603 11
imp 213 2604
imp 1405 2605
all 2606
all 2607
spec 220 325 524
spec 2608 1540 2609
spec 2602 2488 2610
spec 2597 2490 2611
= 325 2487
= 325 733
imp 1841 2614
spec 229 325 736
spec 2615 2487 2616
= 325 226
imp 1841 2618
spec 745 325 746
spec 2619 325 2620
mp 1400 2621 1420
mp 2613 2617 2622
mp 2590 2612 2623
* 1539 754
* 1539 577
= 2626 2489
* 1539 1
= 2628 1
* 1539 586
= 2630 2495
* 1539 763
= 2632 2499
imp 2631 2633
imp 2629 2634
* 1539 600
= 2636 8
* 1539 772
= 2638 983
imp 2637 2639
imp 2629 2640
all 2641
= 2628 20
* 1539 615
= 2644 8
* 1539 782
= 2646 243
imp 2645 2647
imp 2643 2648
all 2649
all 2650
= 2217 8
* 1539 828
= 2653 243
imp 2652 2654
imp 2643 2655
all 2656
all 2657
all 2658
= 2230 20
* 1539 267
= 2661 243
imp 2652 2662
imp 2660 2663
all 2664
all 2665
all 2666
all 2667
spec 276 1539 524
spec 2668 1 2669
spec 2659 577 2670
spec 2651 1 2671
spec 2642 2489 2672
spec 2635 0 2673
spec 52 1539 524
mp 2629 2674 2675
* 1539 57
= 2677 1539
* 1539 671
= 2679 2547
imp 2629 2680
imp 2678 2681
= 2628 8
= 2679 2553
imp 2683 2684
imp 2678 2685
all 2686
= 2677 20
= 2679 243
imp 2683 2689
imp 2688 2690
all 2691
all 2692
* 1539 631
= 2694 243
imp 2652 2695
imp 2688 2696
all 2697
all 2698
all 2699
spec 2668 57 2669
spec 2700 1 2701
spec 2693 1539 2702
spec 2687 1 2703
spec 2682 8 2704
spec 59 1539 524
mp 2678 2705 2706
mp 2629 2707 2675
mp 2627 2676 2708
= 1539 1539
= 1545 2285
imp 213 2711
imp 2710 2712
= 1539 8
= 2217 65
imp 1154 2715
imp 2714 2716
all 2717
= 1545 65
imp 213 2719
imp 2714 2720
all 2721
all 2722
spec 260 1539 524
spec 2723 8 2724
spec 2718 1539 2725
spec 2713 754 2726
refl 1539
law 2728
mp 2710 2727 2729
mp 868 2730 912
subst 2593 2625 2490 2709 2731
mp 2589 2624 2732
subst 2352 2491 2202 2588 2733
mp 2348 2486 2734
subst 1548 2203 1552 2347 2735
subst 1548 1552 1530 2199 2736
mp 1543 1544 2737
intro 2738
mp 1490 1534 2739
+ 1480 0
= 2741 1469
imp 2742 95
all 2743
imp 2744 95
+ 1496 0
= 2746 1491
imp 2747 95
all 2748
imp 2749 95
+ 1491 8
= 1502 2751
imp 2752 95
all 2753
imp 2754 95
imp 367 2755
imp 2750 2756
+ 1719 0
= 2758 1513
imp 2759 95
all 2760
imp 2761 95
+ 1721 0
+ 1513 8
= 2763 2764
imp 2765 95
all 2766
imp 2767 95
imp 109 2768
imp 2762 2769
all 2770
* 325 233
s 2772
* 2773 325
+ 2774 0
= 2775 113
imp 2776 95
all 2777
imp 2778 95
+ 2774 20
+ 2780 0
= 2781 136
imp 2782 95
all 2783
imp 2784 95
imp 109 2785
imp 2779 2786
all 2787
all 2788
spec 145 1528 524
spec 2789 1477 2790
spec 2771 1529 2791
spec 2757 8 2792
= 1884 325
imp 2794 95
all 2795
imp 2796 95
+ 1495 0
= 2798 20
imp 2799 95
all 2800
imp 2801 95
= 1884 8
imp 2803 95
all 2804
imp 2805 95
= 2746 75
imp 2807 95
all 2808
imp 2809 95
imp 2806 2810
imp 2802 2811
+ 1718 0
= 2813 113
imp 2814 95
all 2815
imp 2816 95
* 1718 20
+ 2818 0
= 2819 149
imp 2820 95
all 2821
imp 2822 95
imp 109 2823
imp 2817 2824
all 2825
+ 2773 0
= 2827 113
imp 2828 95
all 2829
imp 2830 95
* 2773 20
+ 2832 0
= 2833 149
imp 2834 95
all 2835
imp 2836 95
imp 109 2837
imp 2831 2838
all 2839
all 2840
spec 158 369 524
spec 2841 0 2842
spec 2826 325 2843
spec 2812 325 2844
mp 367 2845 524
spec 98 325 524
mp 2797 2846 2847
mp 2745 2793 2848
mp 374 2849 524
mp 1486 2740 2850
mp 1476 1479 2851
intro 2852
intro 2853
gen 2854
gen 2855
mp 378 524 2856
= 370 113
imp 2858 95
all 2859
imp 2860 95
imp 2861 95
imp 367 95
= 11 326
imp 2864 95
all 2865
imp 2866 95
imp 2863 2867
spec 280 1401 524
spec 2868 20 2869
* 57 1535
* 136 325
+ 2871 2872
+ 2873 113
s 2874
+ 2875 0
= 2876 2874
imp 2877 95
all 2878
imp 2879 95
* 28 325
+ 2871 2881
+ 2882 20
spec 173 2883 524
* 214 1535
* 303 325
+ 2885 2886
+ 2887 369
+ 2888 0
= 2889 2874
imp 2890 95
all 2891
imp 2892 95
= 2876 2888
imp 2894 95
all 2895
imp 2896 95
* 134 325
+ 2871 2898
+ 2899 128
s 2900
+ 2901 0
* 236 1535
+ 2903 2886
+ 2904 327
= 2902 2905
imp 2906 95
all 2907
imp 2908 95
+ 2905 0
= 2910 8
imp 2911 95
all 2912
imp 2913 95
= 2902 8
imp 2915 95
all 2916
imp 2917 95
imp 2914 2918
imp 2909 2919
+ 233 113
* 2921 325
+ 2871 2922
+ 2923 233
s 2924
+ 2925 0
= 2926 20
imp 2927 95
all 2928
imp 2929 95
= 2926 8
imp 2931 95
all 2932
imp 2933 95
imp 109 2934
imp 2930 2935
all 2936
* 21 1535
+ 2938 2886
+ 2939 1529
s 2883
spec 126 2941 524
spec 2937 2940 2942
spec 2920 2883 2943
* 1535 8
+ 303 2945
+ 2941 2946
= 2947 2940
spec 2895 2946 524
* 1535 20
+ 303 2950
+ 2875 2951
= 2952 0
+ 2950 1538
+ 2945 2954
+ 1401 2955
= 0 2888
= 2888 0
+ 2950 1537
+ 2945 2959
+ 54 2960
+ 1401 707
+ 2961 2962
+ 2960 707
= 2964 2955
* 1535 113
+ 2966 1537
+ 2950 2967
+ 225 598
+ 2968 2969
+ 2966 1538
+ 2950 2971
= 2970 2972
+ 54 2968
+ 1401 2969
+ 2974 2975
+ 1401 2972
= 2976 2977
imp 2973 2978
imp 1562 2979
* 1535 128
+ 2981 1537
+ 2966 2982
+ 597 613
+ 2983 2984
= 2985 8
+ 54 2983
+ 1401 2984
+ 2987 2988
= 2989 1582
imp 2986 2990
imp 1562 2991
all 2992
* 1535 233
+ 2994 1537
+ 2981 2995
+ 612 627
+ 2996 2997
= 2998 8
+ 54 2996
+ 1401 2997
+ 3000 3001
= 3002 243
imp 2999 3003
imp 1587 3004
all 3005
all 3006
* 1535 232
+ 3008 1537
+ 2994 3009
+ 3010 113
= 3011 8
+ 54 3010
+ 3013 1605
= 3014 243
imp 3012 3015
imp 1587 3016
all 3017
all 3018
all 3019
spec 1620 2960 1621
spec 3020 707 3021
spec 3007 325 3022
spec 2993 2955 3023
spec 2980 0 3024
mp 1562 3025 1627
+ 2959 584
= 3027 2954
+ 1535 1
= 3029 1535
+ 2967 598
= 3031 2971
* 1535 0
+ 3033 2967
+ 3034 603
+ 3033 2971
= 3035 3036
imp 3032 3037
imp 3030 3038
+ 2982 613
= 3040 8
+ 3033 2982
+ 3042 618
+ 3033 8
= 3043 3044
imp 3041 3045
imp 3030 3046
all 3047
= 3029 20
+ 2995 627
= 3050 8
+ 3033 2995
+ 3052 630
= 3053 243
imp 3051 3054
imp 3049 3055
all 3056
all 3057
+ 3009 113
= 3059 8
+ 3033 3009
+ 3061 828
= 3062 243
imp 3060 3063
imp 3049 3064
all 3065
all 3066
all 3067
+ 3033 128
+ 3069 828
= 3070 243
imp 237 3071
imp 3049 3072
all 3073
all 3074
all 3075
all 3076
+ 1535 233
= 3078 20
+ 3069 241
= 3080 243
imp 237 3081
imp 3079 3082
all 3083
all 3084
all 3085
all 3086
all 3087
spec 252 1535 524
spec 3088 1 3089
spec 3077 2959 3090
spec 3068 584 3091
spec 3058 1535 3092
spec 3048 2954 3093
spec 3039 8 3094
spec 3 1535 524
mp 3030 3095 3096
= 1814 1538
+ 3033 1537
+ 3099 670
+ 3033 1538
= 3100 3101
imp 3098 3102
imp 3030 3103
= 1814 8
= 3100 3044
imp 3105 3106
imp 3030 3107
all 3108
= 3100 243
imp 3105 3110
imp 3049 3111
all 3112
all 3113
+ 1537 113
= 3115 8
+ 3099 828
= 3117 243
imp 3116 3118
imp 3049 3119
all 3120
all 3121
all 3122
spec 3077 1537 3090
spec 3123 57 3124
spec 3114 1535 3125
spec 3109 1538 3126
spec 3104 20 3127
mp 3030 3128 3096
mp 3098 3129 1827
mp 3028 3097 3130
mp 2965 3026 3131
= 1529 2962
= 2939 2961
+ 574 2968
= 2887 3135
+ 3135 0
= 2888 3137
imp 1707 3138
imp 3136 3139
= 2904 8
= 2905 11
imp 1713 3142
imp 3141 3143
all 3144
+ 233 128
* 3146 1535
+ 3147 2886
= 3148 8
+ 3148 20
= 3150 11
imp 213 3151
imp 3149 3152
all 3153
all 3154
spec 220 2939 524
spec 3155 1529 3156
spec 3145 2961 3157
spec 3140 2962 3158
= 2887 0
+ 2950 1
+ 2945 3161
+ 54 3162
+ 225 1537
+ 574 3164
+ 54 3165
+ 3163 3166
+ 3162 3165
= 3168 2960
+ 2966 1
+ 2950 3170
+ 597 1537
+ 225 3172
+ 3171 3173
= 3174 2968
+ 54 3171
+ 54 3173
+ 3176 3177
= 3178 2974
imp 3175 3179
imp 809 3180
+ 2981 1
+ 2966 3182
+ 612 1537
+ 597 3184
+ 3183 3185
= 3186 8
+ 54 3183
+ 54 3185
+ 3188 3189
= 3190 983
imp 3187 3191
imp 809 3192
all 3193
+ 2994 1
+ 2981 3195
+ 626 1537
+ 612 3197
+ 3196 3198
= 3199 8
+ 54 3196
+ 54 3198
+ 3201 3202
= 3203 243
imp 3200 3204
imp 988 3205
all 3206
all 3207
+ 3008 1
+ 2994 3209
+ 3210 113
= 3211 8
+ 54 3210
+ 3213 828
= 3214 243
imp 3212 3215
imp 988 3216
all 3217
all 3218
all 3219
spec 1012 3162 1013
spec 3220 3165 3221
spec 3208 1 3222
spec 3194 2960 3223
spec 3181 0 3224
mp 809 3225 864
+ 3161 3164
= 3227 2959
+ 3170 3172
= 3229 2967
+ 3033 3170
+ 54 3172
+ 3231 3232
= 3233 3034
imp 3230 3234
imp 3030 3235
+ 3182 3184
= 3237 8
+ 3033 3182
+ 54 3184
+ 3239 3240
= 3241 3044
imp 3238 3242
imp 3030 3243
all 3244
+ 3195 3197
= 3246 8
+ 3033 3195
+ 54 3197
+ 3248 3249
= 3250 243
imp 3247 3251
imp 3049 3252
all 3253
all 3254
+ 3209 113
= 3256 8
+ 3033 3209
+ 3258 828
= 3259 243
imp 3257 3260
imp 3049 3261
all 3262
all 3263
all 3264
spec 3077 3161 3090
spec 3265 3164 3266
spec 3255 1535 3267
spec 3245 2959 3268
spec 3236 8 3269
mp 3030 3270 3096
+ 1 1537
= 3272 1537
+ 3033 1
+ 54 1537
+ 3274 3275
= 3276 3099
imp 3273 3277
imp 3030 3278
= 3272 8
= 3276 3044
imp 3280 3281
imp 3030 3282
all 3283
= 3276 243
imp 3280 3285
imp 3049 3286
all 3287
all 3288
+ 3274 828
= 3290 243
imp 827 3291
imp 3049 3292
all 3293
all 3294
all 3295
spec 3077 1 3090
spec 3296 1537 3297
spec 3289 1535 3298
spec 3284 1537 3299
spec 3279 20 3300
mp 3030 3301 3096
spec 6 1537 524
mp 3273 3302 3303
mp 3228 3271 3304
mp 3169 3226 3305
= 2886 3166
= 2938 3163
+ 574 3171
= 2885 3309
= 2886 0
+ 3309 0
= 2887 3312
imp 3311 3313
imp 3310 3314
= 2903 8
= 2904 11
imp 3311 3317
imp 3316 3318
all 3319
= 3147 8
+ 3147 20
= 3322 11
imp 213 3323
imp 3321 3324
all 3325
all 3326
spec 220 2938 524
spec 3327 2886 3328
spec 3320 3163 3329
spec 3315 3166 3330
= 2885 0
* 1535 21
* 1535 214
= 3334 0
+ 566 586
+ 54 3336
* 1535 3337
* 1535 3336
= 3339 3162
* 1535 1
= 3341 1
+ 585 600
* 1535 3343
= 3344 3171
+ 54 3343
* 1535 3346
= 3347 3176
imp 3345 3348
imp 3342 3349
+ 599 615
* 1535 3351
= 3352 8
+ 54 3351
* 1535 3354
= 3355 983
imp 3353 3356
imp 3342 3357
all 3358
= 3341 20
+ 614 791
* 1535 3361
= 3362 8
+ 54 3361
* 1535 3364
= 3365 243
imp 3363 3366
imp 3360 3367
all 3368
all 3369
= 2966 8
* 1535 828
= 3372 243
imp 3371 3373
imp 3360 3374
all 3375
all 3376
all 3377
= 2981 20
* 1535 267
= 3380 243
imp 3371 3381
imp 3379 3382
all 3383
all 3384
all 3385
all 3386
spec 276 1535 524
spec 3387 1 3388
spec 3378 3336 3389
spec 3370 1 3390
spec 3359 3162 3391
spec 3350 0 3392
spec 52 1535 524
mp 3342 3393 3394
* 1535 586
= 3396 3161
* 1535 57
= 3398 1535
* 1535 600
= 3400 3170
* 1535 604
= 3402 3231
imp 3401 3403
imp 3399 3404
* 1535 615
= 3406 8
* 1535 619
= 3408 3044
imp 3407 3409
imp 3399 3410
all 3411
= 3398 20
* 1535 791
= 3414 8
+ 61 791
* 1535 3416
= 3417 243
imp 3415 3418
imp 3413 3419
all 3420
all 3421
* 1535 631
= 3423 243
imp 3371 3424
imp 3413 3425
all 3426
all 3427
all 3428
spec 3387 57 3388
spec 3429 586 3430
spec 3422 1535 3431
spec 3412 3161 3432
spec 3405 8 3433
spec 59 1535 524
mp 3399 3434 3435
* 1535 671
= 3437 3274
imp 3342 3438
imp 3399 3439
= 3341 8
= 3437 3044
imp 3441 3442
imp 3399 3443
all 3444
= 3437 243
imp 3441 3446
imp 3413 3447
all 3448
all 3449
spec 3429 1 3430
spec 3450 1535 3451
spec 3445 1 3452
spec 3440 20 3453
mp 3399 3454 3435
mp 3342 3455 3394
mp 3397 3436 3456
mp 3340 3395 3457
= 21 3337
= 1535 1535
= 3334 3033
imp 715 3461
imp 3460 3462
= 1535 8
= 236 0
* 1535 236
= 3466 65
imp 3465 3467
imp 3464 3468
all 3469
= 2950 65
imp 213 3471
imp 3464 3472
all 3473
all 3474
spec 260 1535 524
spec 3475 21 3476
spec 3470 1535 3477
spec 3463 3337 3478
refl 1535
law 3480
mp 3460 3479 3481
+ 54 869
+ 54 914
+ 3483 3484
+ 869 914
= 3486 3336
+ 225 600
+ 585 769
+ 3488 3489
= 3490 3343
+ 54 3488
+ 54 3489
+ 3492 3493
= 3494 3346
imp 3491 3495
imp 809 3496
+ 597 615
+ 599 779
+ 3498 3499
= 3500 8
+ 54 3498
+ 54 3499
+ 3502 3503
= 3504 983
imp 3501 3505
imp 809 3506
all 3507
+ 612 791
+ 614 1104
+ 3509 3510
= 3511 8
+ 54 3509
+ 54 3510
+ 3513 3514
= 3515 243
imp 3512 3516
imp 988 3517
all 3518
all 3519
* 57 232
+ 3521 1
+ 626 3522
+ 3523 113
= 3524 8
+ 54 3523
+ 3526 828
= 3527 243
imp 3525 3528
imp 988 3529
all 3530
all 3531
all 3532
spec 1012 869 1013
spec 3533 914 3534
spec 3520 1 3535
spec 3508 3336 3536
spec 3497 0 3537
mp 809 3538 864
= 770 600
= 774 604
imp 3540 3541
imp 583 3542
= 784 606
imp 781 3544
imp 583 3545
all 3546
+ 791 1104
= 3548 8
+ 794 1107
= 3550 243
imp 3549 3551
imp 611 3552
all 3553
all 3554
+ 3522 113
= 3556 8
+ 54 3522
+ 3558 631
= 3559 243
imp 3557 3560
imp 611 3561
all 3562
all 3563
all 3564
spec 647 586 660
spec 3565 760 3566
spec 3555 57 3567
spec 3547 586 3568
spec 3543 8 3569
mp 583 3570 666
spec 814 20 861
mp 669 3572 702
mp 809 3573 864
mp 762 3571 3574
mp 3487 3539 3575
= 8 3484
= 20 3483
+ 574 3488
= 113 3579
+ 3579 0
= 214 3581
imp 213 3582
imp 3580 3583
= 236 11
imp 1154 3585
imp 875 3586
all 3587
= 233 8
+ 233 20
= 3590 11
imp 213 3591
imp 3589 3592
all 3593
all 3594
spec 220 20 524
spec 3595 8 3596
spec 3588 3483 3597
spec 3584 3484 3598
= 0 3579
= 3579 0
+ 1 20
spec 6 20 524
+ 1 869
+ 1 3488
= 3605 5
= 3488 0
+ 1 600
= 3608 5
= 600 0
+ 20 1
add0 20
law 3612
= 600 2
spec 62 20 524
refl 586
law 3616
subst 3614 585 20 3615 3617
subst 3610 3611 20 3613 3618
refl 890
law 3620
subst 3609 586 20 3619 3621
+ 0 600
= 3488 3623
refl 869
law 3625
subst 3624 574 1 926 3626
subst 3607 890 3602 3622 3627
subst 3607 3602 20 3603 3628
refl 3604
law 3630
subst 3606 869 20 3629 3631
+ 0 3488
= 3579 3633
refl 3483
law 3635
subst 3634 54 1 906 3636
subst 3601 3604 3602 3632 3637
subst 3601 3602 20 3603 3638
subst 3600 3483 20 3639 3636
mp 3578 3599 3640
+ 574 3489
= 0 3642
= 3642 0
+ 1 914
+ 1 3489
= 3646 5
= 3489 0
+ 20 769
= 3649 28
= 769 0
= 769 2
spec 55 20 524
refl 760
law 3654
subst 3652 225 1 3653 3655
subst 3651 808 1 924 3656
refl 920
law 3658
subst 3650 760 1 3657 3659
+ 0 769
= 3489 3661
refl 914
law 3663
subst 3662 566 8 896 3664
subst 3648 920 431 3660 3665
subst 3648 431 8 894 3666
refl 3645
law 3668
subst 3647 914 8 3667 3669
+ 0 3489
= 3642 3671
refl 3484
law 3673
subst 3672 54 1 906 3674
subst 3644 3645 887 3670 3675
subst 3644 887 8 888 3676
subst 3643 3484 8 3677 3674
mp 3577 3641 3678
subst 715 3485 3337 3576 3679
mp 3459 3482 3680
subst 3335 3338 3163 3458 3681
* 214 0
* 0 214
= 3683 3684
spec 72 21 524
spec 3685 1535 3686
subst 3332 3333 3163 3682 3687
mp 3308 3331 3688
+ 54 2591
* 303 3690
* 303 2591
= 3692 3165
* 303 1
= 3694 1
+ 225 2504
* 303 3696
= 3697 3173
+ 54 3696
* 303 3699
= 3700 3177
imp 3698 3701
imp 3695 3702
+ 597 2515
* 303 3704
= 3705 8
+ 54 3704
* 303 3707
= 3708 983
imp 3706 3709
imp 3695 3710
all 3711
= 3694 20
+ 612 2527
* 303 3714
= 3715 8
+ 54 3714
* 303 3717
= 3718 243
imp 3716 3719
imp 3713 3720
all 3721
all 3722
* 303 113
= 3724 8
* 303 828
= 3726 243
imp 3725 3727
imp 3713 3728
all 3729
all 3730
all 3731
* 303 128
= 3733 20
* 303 267
= 3735 243
imp 3725 3736
imp 3734 3737
all 3738
all 3739
all 3740
all 3741
spec 276 303 524
spec 3742 1 3743
spec 3732 2591 3744
spec 3723 1 3745
spec 3712 3165 3746
spec 3703 0 3747
spec 52 303 524
mp 3695 3748 3749
* 303 2494
= 3751 3164
* 303 2504
= 3753 3172
* 303 2508
= 3755 3232
imp 3754 3756
imp 3695 3757
* 303 2515
= 3759 8
* 303 2519
= 3761 983
imp 3760 3762
imp 3695 3763
all 3764
* 303 2527
= 3766 8
* 303 2530
= 3768 243
imp 3767 3769
imp 3713 3770
all 3771
all 3772
spec 3732 2494 3744
spec 3773 1 3774
spec 3765 3164 3775
spec 3758 8 3776
mp 3695 3777 3749
= 2886 1537
* 303 2546
= 3780 3275
imp 3779 3781
imp 3695 3782
= 2886 8
= 3780 983
imp 3784 3785
imp 3695 3786
all 3787
= 3780 243
imp 3784 3789
imp 3713 3790
all 3791
all 3792
spec 3732 325 3744
spec 3793 1 3794
spec 3788 1537 3795
spec 3783 20 3796
mp 3695 3797 3749
* 303 0
* 0 303
= 3799 3800
spec 72 303 524
spec 3801 325 3802
subst 3311 1805 1537 1908 3803
mp 3779 3798 3804
mp 3752 3778 3805
mp 3693 3750 3806
= 325 3690
= 303 303
= 2886 3799
imp 1841 3810
imp 3809 3811
= 303 8
= 2886 65
imp 1841 3814
imp 3813 3815
all 3816
* 303 20
= 3818 65
imp 213 3819
imp 3813 3820
all 3821
all 3822
spec 260 303 524
spec 3823 325 3824
spec 3817 303 3825
spec 3812 3690 3826
= 303 0
+ 225 303
+ 574 3829
+ 54 3830
= 0 303
= 303 3830
= 303 733
imp 3828 3834
spec 229 303 736
spec 3835 3830 3836
= 303 3829
= 303 226
imp 3828 3839
spec 745 303 746
spec 3840 3829 3841
= 303 742
imp 3828 3843
+ 612 0
= 8 3845
imp 105 3846
all 3847
spec 230 20 524
spec 3848 303 3849
spec 3844 303 3850
refl 303
law 3852
mp 3809 3851 3853
mp 3838 3842 3854
mp 3833 3837 3855
subst 3832 303 3831 3856 3853
+ 57 57
= 3858 0
+ 54 707
+ 3860 3860
+ 707 707
= 3862 3830
+ 2969 2969
+ 597 303
+ 225 3865
= 3864 3866
+ 54 2969
+ 3868 3868
+ 54 3866
= 3869 3870
imp 3867 3871
imp 809 3872
+ 2984 2984
= 3874 8
+ 54 2984
+ 3876 3876
= 3877 983
imp 3875 3878
imp 809 3879
all 3880
+ 2997 2997
= 3882 8
+ 54 2997
+ 3884 3884
= 3885 243
imp 3883 3886
imp 988 3887
all 3888
all 3889
* 1 232
+ 3891 57
+ 626 3892
+ 3893 113
= 3894 8
+ 54 3893
+ 3896 828
= 3897 243
imp 3895 3898
imp 988 3899
all 3900
all 3901
all 3902
spec 1012 707 1013
spec 3903 707 3904
spec 3890 1 3905
spec 3881 3830 3906
spec 3873 0 3907
mp 809 3908 864
+ 584 584
= 3910 3829
+ 598 598
= 3912 3865
+ 603 603
+ 54 3865
= 3914 3915
imp 3913 3916
imp 809 3917
+ 613 613
= 3919 8
+ 618 618
= 3921 983
imp 3920 3922
imp 809 3923
all 3924
+ 627 627
= 3926 8
+ 630 630
= 3928 243
imp 3927 3929
imp 988 3930
all 3931
all 3932
+ 3892 113
= 3934 8
+ 54 3892
+ 3936 828
= 3937 243
imp 3935 3938
imp 988 3939
all 3940
all 3941
all 3942
spec 1012 584 1013
spec 3943 584 3944
spec 3933 1 3945
spec 3925 3829 3946
spec 3918 8 3947
mp 809 3948 864
= 3858 303
+ 670 670
+ 54 303
= 3951 3952
imp 3950 3953
imp 809 3954
= 3858 8
= 3951 983
imp 3956 3957
imp 809 3958
all 3959
= 3951 243
imp 3956 3961
imp 988 3962
all 3963
all 3964
spec 1039 57 1040
spec 3965 1 3966
spec 3960 303 3967
spec 3955 20 3968
mp 809 3969 864
s 668
= 3971 177
refl 3971
law 3973
subst 3972 668 57 702 3974
addS 57 1
law 3976
subst 3859 3971 303 3975 3977
mp 3950 3970 3978
mp 3911 3949 3979
mp 3863 3909 3980
= 57 3860
+ 574 2969
= 57 3983
+ 3983 0
= 3858 3985
imp 732 3986
imp 3984 3987
= 3858 11
imp 732 3989
imp 714 3990
all 3991
spec 726 57 727
spec 3992 3860 3993
spec 3988 3860 3994
spec 735 707 737
= 57 584
spec 741 584 747
= 57 742
imp 732 3999
spec 3848 57 3849
spec 4000 57 4001
mp 739 4002 750
mp 3997 3998 4003
mp 708 3996 4004
mp 3982 3995 4005
mp 3982 4006 4005
subst 3859 3861 3831 3981 4007
spec 223 57 524
subst 3828 3858 3831 4008 4009
subst 3828 3831 303 3857 4010
mp 3809 3827 4011
spec 2615 2591 2616
= 325 2494
spec 2619 2494 2620
= 325 742
imp 1841 4016
spec 3848 325 3849
spec 4017 325 4018
mp 1400 4019 1420
mp 4014 4015 4020
mp 2592 4013 4021
mp 3808 4012 4022
subst 3311 3691 3166 3807 4023
mp 3307 3689 4024
subst 3160 3167 2961 3306 4025
mp 3134 3159 4026
+ 574 760
+ 1401 4028
+ 3860 4029
+ 707 4028
= 4031 707
+ 225 769
+ 2969 4033
= 4034 2969
+ 1401 4033
+ 3868 4036
= 4037 2975
imp 4035 4038
imp 1562 4039
+ 597 779
+ 2984 4041
= 4042 8
+ 1401 4041
+ 3876 4044
= 4045 1582
imp 4043 4046
imp 1562 4047
all 4048
+ 612 1104
+ 2997 4050
= 4051 8
+ 1401 4050
+ 3884 4053
= 4054 243
imp 4052 4055
imp 1587 4056
all 4057
all 4058
+ 3896 1605
= 4060 243
imp 3895 4061
imp 1587 4062
all 4063
all 4064
all 4065
spec 1620 707 1621
spec 4066 4028 4067
spec 4059 325 4068
spec 4049 707 4069
spec 4040 0 4070
mp 1562 4071 1627
= 979 598
= 982 603
imp 4073 4074
imp 809 4075
= 992 983
imp 990 4077
imp 809 4078
all 4079
+ 627 1104
= 4081 8
+ 54 1104
+ 630 4083
= 4084 243
imp 4082 4085
imp 988 4086
all 4087
all 4088
spec 3943 760 3944
spec 4089 1 4090
spec 4080 584 4091
spec 4076 8 4092
mp 809 4093 864
spec 1023 20 1043
mp 809 4095 864
mp 669 4096 702
mp 973 4094 4097
mp 4032 4072 4098
= 1401 4029
= 1932 3985
imp 2137 4101
imp 3984 4102
spec 2144 3860 2145
spec 4103 4029 4104
mp 3982 4105 4005
+ 61 4028
* 325 4107
* 325 4028
= 4109 4028
* 325 4033
= 4111 4033
+ 61 4033
* 325 4113
= 4114 4036
imp 4112 4115
imp 1773 4116
* 325 4041
= 4118 8
+ 61 4041
* 325 4120
= 4121 1582
imp 4119 4122
imp 1773 4123
all 4124
* 325 4050
= 4126 8
+ 61 4050
* 325 4128
= 4129 243
imp 4127 4130
imp 2053 4131
all 4132
all 4133
spec 2065 4028 2066
spec 4134 325 4135
spec 4125 4028 4136
spec 4117 0 4137
mp 1773 4138 1902
= 2158 769
* 325 981
= 4141 981
imp 4140 4142
imp 1358 4143
* 325 991
= 4145 983
imp 2166 4146
imp 1358 4147
all 4148
* 325 1104
= 4150 8
* 325 4083
= 4152 243
imp 4151 4153
imp 1367 4154
all 4155
all 4156
spec 1380 760 1392
spec 4157 1 4158
spec 4149 760 4159
spec 4144 8 4160
mp 1358 4161 1397
spec 1361 20 1395
mp 1358 4163 1397
mp 1358 4164 1397
mp 2153 4162 4165
mp 4110 4139 4166
= 0 4107
spec 2184 4107 2186
mp 1400 4169 1420
+ 566 4033
= 0 4171
= 4171 0
+ 0 4028
+ 8 4033
= 4175 11
= 4033 0
+ 1 760
+ 1 769
= 4179 5
refl 4178
law 4181
subst 4180 760 1 3657 4182
= 4033 3661
refl 4028
law 4185
subst 4184 574 1 926 4186
subst 4177 4178 808 4183 4187
subst 4177 808 1 924 4188
refl 4174
law 4190
subst 4176 4028 1 4189 4191
+ 0 4033
= 4171 4193
refl 4107
law 4195
subst 4194 61 0 936 4196
subst 4173 4174 2 4192 4197
subst 4173 2 0 918 4198
subst 4172 4107 0 4199 4196
mp 4168 4170 4200
subst 2137 4108 4029 4167 4201
mp 4100 4106 4202
subst 2101 4030 2962 4099 4203
subst 1707 2100 2962 4204 2193
mp 3133 4027 4205
subst 2958 2963 2956 3132 4206
refl 2940
law 4208
subst 2957 2940 2956 4207 4209
+ 2950 1536
+ 574 4211
+ 1401 4212
+ 2945 3829
+ 54 4214
+ 4213 4215
+ 4212 4214
= 4217 2955
+ 2966 1536
+ 225 4219
+ 2950 3865
+ 4220 4221
= 4222 2972
+ 1401 4220
+ 54 4221
+ 4224 4225
= 4226 2977
imp 4223 4227
imp 2206 4228
+ 2981 1536
+ 597 4230
+ 612 303
+ 2966 4232
+ 4231 4233
= 4234 8
+ 1401 4231
+ 54 4233
+ 4236 4237
= 4238 1582
imp 4235 4239
imp 2206 4240
all 4241
+ 2994 1536
+ 612 4243
+ 626 303
+ 2981 4245
+ 4244 4246
= 4247 8
+ 1401 4244
+ 54 4246
+ 4249 4250
= 4251 243
imp 4248 4252
imp 2228 4253
all 4254
all 4255
+ 3008 1536
+ 626 4257
+ 4258 113
= 4259 8
+ 1401 4258
+ 4261 828
= 4262 243
imp 4260 4263
imp 2228 4264
all 4265
all 4266
all 4267
spec 2261 4212 2274
spec 4268 4214 4269
spec 4256 325 4270
spec 4242 2955 4271
spec 4229 0 4272
mp 2206 4273 1694
+ 4211 3829
= 4275 2954
+ 1 1535
= 4277 1535
+ 4219 3865
= 4279 2971
+ 54 4219
+ 3033 3865
+ 4281 4282
= 4283 3036
imp 4280 4284
imp 4278 4285
+ 4230 4232
= 4287 8
+ 54 4230
+ 3033 4232
+ 4289 4290
= 4291 3044
imp 4288 4292
imp 4278 4293
all 4294
= 4277 20
+ 4243 4245
= 4297 8
+ 54 4243
+ 3033 4245
+ 4299 4300
= 4301 243
imp 4298 4302
imp 4296 4303
all 4304
all 4305
+ 4257 113
= 4307 8
+ 54 4257
+ 3033 113
+ 4309 4310
= 4311 243
imp 4308 4312
imp 4296 4313
all 4314
all 4315
all 4316
+ 639 4310
= 4318 243
imp 237 4319
imp 4296 4320
all 4321
all 4322
all 4323
all 4324
spec 658 1535 659
spec 4325 4211 4326
spec 4317 3829 4327
spec 4306 1535 4328
spec 4295 2954 4329
spec 4286 8 4330
spec 6 1535 524
mp 4278 4331 4332
+ 1536 303
= 4334 1538
+ 3033 1536
+ 4336 3952
= 4337 3101
imp 4335 4338
imp 3030 4339
= 4334 8
= 4337 3044
imp 4341 4342
imp 3030 4343
all 4344
= 4337 243
imp 4341 4346
imp 3049 4347
all 4348
all 4349
+ 1536 113
= 4351 8
+ 4336 828
= 4353 243
imp 4352 4354
imp 3049 4355
all 4356
all 4357
all 4358
spec 3077 1536 3090
spec 4359 303 4360
spec 4350 1535 4361
spec 4345 1538 4362
spec 4340 20 4363
mp 3030 4364 3096
= 4334 0
+ 1536 57
s 4367
= 4368 177
= 4367 0
+ 1536 1
s 4371
= 4372 177
spec 3 1536 524
refl 4372
law 4375
subst 4373 4371 1536 4374 4376
addS 1536 1
law 4378
subst 4370 4372 1537 4377 4379
refl 4368
law 4381
subst 4369 4367 1537 4380 4382
addS 1536 57
law 4384
subst 4366 4368 1538 4383 4385
mp 4335 4365 4386
mp 4276 4333 4387
mp 4218 4274 4388
= 2946 4215
= 2941 4213
+ 368 4220
= 2875 4392
= 2951 0
+ 4392 0
= 2952 4395
imp 4394 4396
imp 4393 4397
= 2901 8
+ 303 2966
= 4400 0
+ 2901 4400
= 4402 11
imp 4401 4403
imp 4399 4404
all 4405
= 2925 8
+ 2925 20
= 4408 11
imp 213 4409
imp 4407 4410
all 4411
all 4412
spec 220 2941 524
spec 4413 2946 4414
spec 4406 4213 4415
spec 4398 4215 4416
= 2875 0
+ 57 2883
+ 57 2874
= 4420 0
+ 2950 1535
+ 574 4422
+ 1401 4423
+ 3860 4424
+ 707 4423
= 4426 4212
+ 2966 1535
+ 225 4428
+ 2969 4429
= 4430 4220
+ 1401 4429
+ 3868 4432
= 4433 4224
imp 4431 4434
imp 1562 4435
+ 2981 1535
+ 597 4437
+ 2984 4438
= 4439 8
+ 1401 4438
+ 3876 4441
= 4442 1582
imp 4440 4443
imp 1562 4444
all 4445
+ 2994 1535
+ 612 4447
+ 2997 4448
= 4449 8
+ 1401 4448
+ 3884 4451
= 4452 243
imp 4450 4453
imp 1587 4454
all 4455
all 4456
spec 4066 4423 4067
spec 4457 325 4458
spec 4446 4212 4459
spec 4436 0 4460
mp 1562 4461 1627
+ 584 4422
= 4463 4211
+ 598 4428
= 4465 4219
+ 54 4428
+ 603 4467
= 4468 4281
imp 4466 4469
imp 809 4470
+ 613 4437
= 4472 8
+ 54 4437
+ 618 4474
= 4475 983
imp 4473 4476
imp 809 4477
all 4478
+ 627 4447
= 4480 8
+ 54 4447
+ 630 4482
= 4483 243
imp 4481 4484
imp 988 4485
all 4486
all 4487
spec 3943 4422 3944
spec 4488 1 4489
spec 4479 4211 4490
spec 4471 8 4491
mp 809 4492 864
+ 57 1535
= 4494 1536
+ 3033 1535
+ 670 4496
= 4497 4336
imp 4495 4498
imp 4278 4499
= 4494 8
= 4497 3044
imp 4501 4502
imp 4278 4503
all 4504
= 4497 243
imp 4501 4506
imp 4296 4507
all 4508
all 4509
+ 670 4310
= 4511 243
imp 688 4512
imp 4296 4513
all 4514
all 4515
all 4516
spec 4325 57 4326
spec 4517 1535 4518
spec 4510 1535 4519
spec 4505 1536 4520
spec 4500 20 4521
mp 4278 4522 4332
= 4494 0
+ 1535 57
= 4525 0
s 3029
= 4527 177
refl 4527
law 4529
subst 4528 3029 1535 3096 4530
addS 1535 1
law 4532
subst 4526 4527 1536 4531 4533
spec 2338 1535 2339
subst 4524 4525 1536 4534 4535
mp 4495 4523 4536
mp 4464 4493 4537
mp 4427 4462 4538
= 2883 4424
= 2874 0
= 4420 3985
imp 4541 4542
imp 3984 4543
= 2900 0
+ 57 2900
= 4546 11
imp 4545 4547
imp 714 4548
all 4549
spec 726 2883 727
spec 4550 3860 4551
spec 4544 4424 4552
mp 3982 4553 4005
+ 326 1535
+ 574 4555
+ 1401 4556
+ 4557 3483
+ 4556 869
= 4559 4423
+ 417 1535
+ 225 4561
+ 4562 3488
= 4563 4429
+ 1401 4562
+ 4565 3492
= 4566 4432
imp 4564 4567
imp 2206 4568
+ 1381 1535
+ 597 4570
+ 4571 3498
= 4572 8
+ 1401 4571
+ 4574 3502
= 4575 1582
imp 4573 4576
imp 2206 4577
all 4578
+ 2772 1535
+ 612 4580
+ 4581 3509
= 4582 8
+ 1401 4581
+ 4584 3513
= 4585 243
imp 4583 4586
imp 2228 4587
all 4588
all 4589
* 325 232
+ 4591 1535
+ 626 4592
+ 4593 113
= 4594 8
+ 1401 4593
+ 4596 828
= 4597 243
imp 4595 4598
imp 2228 4599
all 4600
all 4601
all 4602
spec 2261 4556 2274
spec 4603 869 4604
spec 4590 325 4605
spec 4579 4423 4606
spec 4569 0 4607
mp 2206 4608 1694
+ 4555 586
= 4610 4422
+ 4561 600
= 4612 4428
+ 54 4561
+ 4614 772
= 4615 4467
imp 4613 4616
imp 809 4617
+ 4570 615
= 4619 8
+ 54 4570
+ 4621 782
= 4622 983
imp 4620 4623
imp 809 4624
all 4625
+ 4580 791
= 4627 8
+ 54 4580
+ 4629 794
= 4630 243
imp 4628 4631
imp 988 4632
all 4633
all 4634
+ 4592 113
= 4636 8
+ 54 4592
+ 4638 828
= 4639 243
imp 4637 4640
imp 988 4641
all 4642
all 4643
all 4644
spec 1012 4555 1013
spec 4645 586 4646
spec 4635 1 4647
spec 4626 4422 4648
spec 4618 8 4649
mp 809 4650 864
+ 1401 1535
+ 4652 671
= 4653 4496
imp 3030 4654
imp 1630 4655
= 3029 8
= 4653 3044
imp 4657 4658
imp 1630 4659
all 4660
= 1629 20
= 4653 243
imp 4657 4663
imp 4662 4664
all 4665
all 4666
+ 1535 113
= 4668 8
+ 4652 631
= 4670 243
imp 4669 4671
imp 4662 4672
all 4673
all 4674
all 4675
+ 2253 631
= 4677 243
imp 237 4678
imp 4662 4679
all 4680
all 4681
all 4682
all 4683
spec 2272 57 2273
spec 4684 1535 4685
spec 4676 1 4686
spec 4667 1535 4687
spec 4661 1535 4688
spec 4656 20 4689
mp 1630 4690 1700
mp 3030 4691 3096
mp 4611 4651 4692
mp 4560 4609 4693
= 2882 4557
+ 368 4562
= 2873 4696
+ 4696 0
= 2874 4698
imp 1154 4699
imp 4697 4700
= 2899 8
= 128 0
= 2900 11
imp 4703 4704
imp 4702 4705
all 4706
= 2923 8
+ 2923 20
= 4709 11
imp 213 4710
imp 4708 4711
all 4712
all 4713
spec 220 2882 524
spec 4714 20 4715
spec 4707 4557 4716
spec 4701 3483 4717
= 2873 0
+ 225 1535
+ 574 4720
+ 54 4721
+ 574 1940
+ 1401 4723
+ 4722 4724
+ 4721 4723
= 4726 4556
+ 597 1535
+ 225 4728
+ 225 1948
+ 4729 4730
= 4731 4562
+ 54 4729
+ 1401 4730
+ 4733 4734
= 4735 4565
imp 4732 4736
imp 1562 4737
+ 612 1535
+ 597 4739
+ 597 1957
+ 4740 4741
= 4742 8
+ 54 4740
+ 1401 4741
+ 4744 4745
= 4746 1582
imp 4743 4747
imp 1562 4748
all 4749
+ 626 1535
+ 612 4751
+ 2772 1
+ 612 4753
+ 4752 4754
= 4755 8
+ 54 4752
+ 1401 4754
+ 4757 4758
= 4759 243
imp 4756 4760
imp 1587 4761
all 4762
all 4763
+ 3891 1535
+ 626 4765
+ 4766 113
= 4767 8
+ 54 4766
+ 4769 1605
= 4770 243
imp 4768 4771
imp 1587 4772
all 4773
all 4774
all 4775
spec 1620 4721 1621
spec 4776 4723 4777
spec 4764 325 4778
spec 4750 4556 4779
spec 4738 0 4780
mp 1562 4781 1627
+ 4720 1940
= 4783 4555
+ 4728 1948
= 4785 4561
+ 54 4728
+ 4787 1951
= 4788 4614
imp 4786 4789
imp 809 4790
+ 4739 1957
= 4792 8
+ 54 4739
+ 4794 1960
= 4795 983
imp 4793 4796
imp 809 4797
all 4798
+ 4751 4753
= 4800 8
+ 54 4751
+ 54 4753
+ 4802 4803
= 4804 243
imp 4801 4805
imp 988 4806
all 4807
all 4808
+ 4765 113
= 4810 8
+ 54 4765
+ 4812 828
= 4813 243
imp 4811 4814
imp 988 4815
all 4816
all 4817
all 4818
spec 1012 4720 1013
spec 4819 1940 4820
spec 4809 1 4821
spec 4799 4555 4822
spec 4791 8 4823
mp 809 4824 864
+ 54 1535
+ 4826 1972
= 4827 4652
imp 3030 4828
imp 1562 4829
= 4827 1582
imp 4657 4831
imp 1562 4832
all 4833
= 4827 243
imp 4657 4835
imp 1587 4836
all 4837
all 4838
+ 4826 1605
= 4840 243
imp 4669 4841
imp 1587 4842
all 4843
all 4844
all 4845
spec 1620 1535 1621
spec 4846 1 4847
spec 4839 325 4848
spec 4834 1535 4849
spec 4830 20 4850
mp 1562 4851 1627
mp 3030 4852 3096
mp 4784 4825 4853
mp 4727 4782 4854
= 2881 4724
= 2871 4722
+ 574 4729
= 2871 4858
= 2872 0
+ 4858 0
= 2873 4861
imp 4860 4862
imp 4859 4863
= 2871 8
= 2898 0
= 2899 11
imp 4866 4867
imp 4865 4868
all 4869
+ 2871 20
= 4871 11
imp 213 4872
imp 4865 4873
all 4874
all 4875
spec 220 2871 524
spec 4876 2881 4877
spec 4870 4722 4878
spec 4864 4724 4879
= 2871 0
* 57 4722
* 57 4721
= 4883 4721
* 57 1
= 4885 1
* 57 4729
= 4887 4729
* 57 4733
= 4889 4733
imp 4888 4890
imp 4886 4891
* 57 4740
= 4893 8
* 57 4744
= 4895 983
imp 4894 4896
imp 4886 4897
all 4898
= 4885 20
* 57 4752
= 4901 8
* 57 4757
= 4903 243
imp 4902 4904
imp 4900 4905
all 4906
all 4907
= 599 8
* 57 828
= 4910 243
imp 4909 4911
imp 4900 4912
all 4913
all 4914
all 4915
= 614 20
* 57 267
= 4918 243
imp 4909 4919
imp 4917 4920
all 4921
all 4922
all 4923
all 4924
spec 276 57 524
spec 4925 1 4926
spec 4916 4721 4927
spec 4908 1 4928
spec 4899 4721 4929
spec 4892 0 4930
spec 52 57 524
mp 4886 4931 4932
* 57 4720
= 4934 4720
* 57 4728
= 4936 4728
* 57 4787
= 4938 4787
imp 4937 4939
imp 4886 4940
* 57 4739
= 4942 8
* 57 4794
= 4944 983
imp 4943 4945
imp 4886 4946
all 4947
* 57 4751
= 4949 8
* 57 4802
= 4951 243
imp 4950 4952
imp 4900 4953
all 4954
all 4955
spec 4916 4720 4927
spec 4956 1 4957
spec 4948 4720 4958
spec 4941 8 4959
mp 4886 4960 4932
= 2871 1535
* 57 4826
= 4963 4826
imp 4962 4964
imp 4886 4965
= 4963 983
imp 4865 4967
imp 4886 4968
all 4969
= 4963 243
imp 4865 4971
imp 4900 4972
all 4973
all 4974
spec 4916 1535 4927
spec 4975 1 4976
spec 4970 1535 4977
spec 4966 20 4978
mp 4886 4979 4932
spec 62 1535 524
mp 4962 4980 4981
mp 4935 4961 4982
mp 4884 4933 4983
= 1535 4722
= 1535 0
= 2871 61
imp 4986 4987
imp 739 4988
= 2871 65
imp 4986 4990
imp 714 4991
all 4992
= 585 65
imp 213 4994
imp 714 4995
all 4996
all 4997
spec 260 57 524
spec 4998 1535 4999
spec 4993 57 5000
spec 4989 4722 5001
mp 739 5002 750
= 1535 4721
= 1535 733
imp 4986 5005
spec 229 1535 736
spec 5006 4721 5007
= 1535 4720
= 1535 226
imp 4986 5010
spec 745 1535 746
spec 5011 4720 5012
= 1535 742
imp 4986 5014
spec 3848 1535 3849
spec 5015 1535 5016
mp 3460 5017 3481
mp 5009 5013 5018
mp 5004 5008 5019
mp 4985 5003 5020
subst 4881 4882 4722 4984 5021
mp 4857 4880 5022
* 325 28
* 325 136
= 5025 0
+ 61 869
* 325 5027
* 325 869
= 5029 4723
* 325 3488
= 5031 4730
+ 61 3488
* 325 5033
= 5034 4734
imp 5032 5035
imp 1773 5036
* 325 3498
= 5038 8
+ 61 3498
* 325 5040
= 5041 1582
imp 5039 5042
imp 1773 5043
all 5044
* 325 3509
= 5046 8
+ 61 3509
* 325 5048
= 5049 243
imp 5047 5050
imp 2053 5051
all 5052
all 5053
spec 2065 869 2066
spec 5054 325 5055
spec 5045 4723 5056
spec 5037 0 5057
mp 1773 5058 1902
= 2025 1948
= 2027 1951
imp 5060 5061
imp 1358 5062
= 2034 983
imp 2033 5064
imp 1358 5065
all 5066
* 325 791
= 5068 8
* 325 794
= 5070 243
imp 5069 5071
imp 1367 5072
all 5073
all 5074
spec 1380 586 1392
spec 5075 1 5076
spec 5067 1940 5077
spec 5063 8 5078
mp 1358 5079 1397
spec 2048 20 2069
mp 1773 5081 1902
mp 1358 5082 1397
mp 2020 5080 5083
mp 5030 5059 5084
= 28 5027
= 136 0
= 5025 1401
imp 5087 5088
imp 1400 5089
= 134 0
* 325 134
= 5092 65
imp 5091 5093
imp 1405 5094
all 5095
spec 1414 28 1415
spec 5096 325 5097
spec 5090 5027 5098
mp 1400 5099 1420
+ 3483 4107
+ 869 4028
= 5102 869
+ 3488 4033
= 5104 3488
+ 3492 4113
= 5106 5033
imp 5105 5107
imp 583 5108
+ 3498 4041
= 5110 8
+ 3502 4120
= 5112 606
imp 5111 5113
imp 583 5114
all 5115
+ 3509 4050
= 5117 8
+ 3513 4128
= 5119 243
imp 5118 5120
imp 611 5121
all 5122
all 5123
+ 3526 631
= 5125 243
imp 3525 5126
imp 611 5127
all 5128
all 5129
all 5130
spec 647 869 660
spec 5131 4028 5132
spec 5124 57 5133
spec 5116 869 5134
spec 5109 0 5135
mp 583 5136 666
+ 772 981
= 5138 772
imp 3540 5139
imp 809 5140
+ 782 991
= 5142 983
imp 781 5143
imp 809 5144
all 5145
+ 794 4083
= 5147 243
imp 3549 5148
imp 988 5149
all 5150
all 5151
+ 3558 828
= 5153 243
imp 3557 5154
imp 988 5155
all 5156
all 5157
all 5158
spec 1012 586 1013
spec 5159 760 5160
spec 5152 1 5161
spec 5146 586 5162
spec 5141 8 5163
mp 809 5164 864
mp 762 5165 3574
mp 5103 5137 5166
= 136 3581
imp 105 5168
imp 3580 5169
spec 3595 0 3596
spec 879 3483 5171
spec 5170 4107 5172
mp 3578 5173 3640
mp 4168 5174 4200
subst 5087 5101 5027 5167 5175
mp 5086 5100 5176
subst 5026 5028 4724 5085 5177
* 136 0
* 0 136
= 5179 5180
spec 72 28 524
spec 5181 325 5182
subst 4860 5024 4724 5178 5183
mp 4856 5023 5184
subst 4719 4725 4557 4855 5185
mp 4695 4718 5186
mp 3578 5187 3640
subst 4541 4558 4424 4694 5188
mp 4540 4554 5189
subst 4421 4425 4213 4539 5190
spec 223 2883 524
subst 4418 4419 4213 5191 5192
mp 4391 4417 5193
+ 2945 760
+ 54 5195
+ 3831 5196
+ 3830 5195
= 5198 4214
+ 2950 769
+ 3866 5200
= 5201 4221
+ 54 5200
+ 3870 5203
= 5204 4225
imp 5202 5205
imp 809 5206
+ 597 4232
+ 2966 779
+ 5208 5209
= 5210 8
+ 54 5208
+ 54 5209
+ 5212 5213
= 5214 983
imp 5211 5215
imp 809 5216
all 5217
+ 612 4245
+ 2981 1104
+ 5219 5220
= 5221 8
+ 54 5219
+ 54 5220
+ 5223 5224
= 5225 243
imp 5222 5226
imp 988 5227
all 5228
all 5229
+ 3891 303
+ 626 5231
+ 5232 113
= 5233 8
+ 54 5232
+ 5235 828
= 5236 243
imp 5234 5237
imp 988 5238
all 5239
all 5240
all 5241
spec 1012 3830 1013
spec 5242 5195 5243
spec 5230 1 5244
spec 5218 4214 5245
spec 5207 0 5246
mp 809 5247 864
+ 3829 760
= 5249 3829
+ 3865 769
= 5251 3865
+ 3033 769
+ 3915 5253
= 5254 4282
imp 5252 5255
imp 4278 5256
+ 4232 779
= 5258 8
+ 54 4232
+ 3033 779
+ 5260 5261
= 5262 3044
imp 5259 5263
imp 4278 5264
all 5265
+ 4245 1104
= 5267 8
+ 54 4245
+ 3033 1104
+ 5269 5270
= 5271 243
imp 5268 5272
imp 4296 5273
all 5274
all 5275
+ 5231 113
= 5277 8
+ 54 5231
+ 5279 4310
= 5280 243
imp 5278 5281
imp 4296 5282
all 5283
all 5284
all 5285
spec 4325 3829 4326
spec 5286 760 5287
spec 5276 1535 5288
spec 5266 3829 5289
spec 5257 8 5290
mp 4278 5291 4332
+ 303 1
= 5293 303
+ 3952 810
= 5295 3952
imp 5294 5296
imp 809 5297
= 5293 8
= 5295 983
imp 5299 5300
imp 809 5301
all 5302
= 5295 243
imp 5299 5304
imp 988 5305
all 5306
all 5307
+ 303 113
= 5309 8
+ 3952 828
= 5311 243
imp 5310 5312
imp 988 5313
all 5314
all 5315
all 5316
spec 1012 303 1013
spec 5317 1 5318
spec 5308 1 5319
spec 5303 303 5320
spec 5298 20 5321
mp 809 5322 864
spec 3 303 524
mp 5294 5323 5324
mp 5250 5292 5325
mp 5199 5248 5326
= 2945 5196
= 303 3831
+ 574 3866
= 303 5330
= 2950 0
+ 5330 0
= 2951 5333
imp 5332 5334
imp 5331 5335
= 2966 0
= 4400 11
imp 5337 5338
imp 3813 5339
all 5340
+ 303 20
= 5342 11
imp 213 5343
imp 3813 5344
all 5345
all 5346
spec 220 303 524
spec 5347 2945 5348
spec 5341 3831 5349
spec 5336 5196 5350
mp 5329 5351 3856
* 1535 3484
* 1535 914
= 5354 5195
* 1535 3489
= 5356 5200
* 1535 3493
= 5358 5203
imp 5357 5359
imp 3342 5360
* 1535 3499
= 5362 8
* 1535 3503
= 5364 983
imp 5363 5365
imp 3342 5366
all 5367
* 1535 3510
= 5369 8
* 1535 3514
= 5371 243
imp 5370 5372
imp 3360 5373
all 5374
all 5375
spec 3378 914 3389
spec 5376 1 5377
spec 5368 5195 5378
spec 5361 0 5379
mp 3342 5380 3394
* 1535 760
= 5382 760
* 1535 769
= 5384 769
* 1535 773
= 5386 5253
imp 5385 5387
imp 3399 5388
* 1535 779
= 5390 8
* 1535 783
= 5392 3044
imp 5391 5393
imp 3399 5394
all 5395
* 1535 1104
= 5397 8
* 1535 1107
= 5399 243
imp 5398 5400
imp 3413 5401
all 5402
all 5403
spec 3429 760 3430
spec 5404 1535 5405
spec 5396 760 5406
spec 5389 8 5407
mp 3399 5408 3435
* 1535 810
= 5410 810
imp 3342 5411
imp 3342 5412
= 5410 983
imp 3441 5414
imp 3342 5415
all 5416
= 5410 243
imp 3441 5418
imp 3360 5419
all 5420
all 5421
spec 3378 1 3389
spec 5422 1 5423
spec 5417 1 5424
spec 5413 20 5425
mp 3342 5426 3394
mp 3342 5427 3394
mp 5383 5409 5428
mp 5355 5381 5429
= 2950 3033
imp 213 5431
imp 3460 5432
= 2966 65
imp 1154 5434
imp 3464 5435
all 5436
spec 3475 8 3476
spec 5437 1535 5438
spec 5433 3484 5439
mp 3460 5440 3481
mp 3577 5441 3678
subst 5332 5353 5196 5430 5442
mp 5328 5352 5443
subst 4394 5197 4215 5327 5444
mp 4390 5194 5445
subst 2953 4216 2956 4389 5446
subst 2953 2956 2940 4210 5447
mp 2948 2949 5448
intro 5449
mp 2897 2944 5450
+ 2887 0
= 5452 2873
imp 5453 95
all 5454
imp 5455 95
+ 2904 0
= 5457 2899
imp 5458 95
all 5459
imp 5460 95
+ 2899 8
= 2910 5462
imp 5463 95
all 5464
imp 5465 95
imp 367 5466
imp 5461 5467
+ 3148 0
= 5469 2923
imp 5470 95
all 5471
imp 5472 95
+ 3150 0
+ 2923 8
= 5474 5475
imp 5476 95
all 5477
imp 5478 95
imp 109 5479
imp 5473 5480
all 5481
* 234 1535
+ 5483 2886
+ 5484 0
= 5485 113
imp 5486 95
all 5487
imp 5488 95
+ 5484 20
+ 5490 0
= 5491 136
imp 5492 95
all 5493
imp 5494 95
imp 109 5495
imp 5489 5496
all 5497
all 5498
spec 145 2939 524
spec 5499 2882 5500
spec 5482 1529 5501
spec 5468 20 5502
+ 2886 0
= 5504 2872
imp 5505 95
all 5506
imp 5507 95
+ 2885 0
= 5509 2871
imp 5510 95
all 5511
imp 5512 95
+ 2903 0
= 5514 2871
imp 5515 95
all 5516
imp 5517 95
= 5504 8
imp 5519 95
all 5520
imp 5521 95
+ 2871 8
= 5457 5523
imp 5524 95
all 5525
imp 5526 95
imp 5522 5527
imp 5518 5528
+ 3147 0
= 5530 2871
imp 5531 95
all 5532
imp 5533 95
+ 3322 0
= 5535 5523
imp 5536 95
all 5537
imp 5538 95
imp 109 5539
imp 5534 5540
all 5541
+ 5483 0
= 5543 113
imp 5544 95
all 5545
imp 5546 95
+ 5483 20
+ 5548 0
= 5549 136
imp 5550 95
all 5551
imp 5552 95
imp 109 5553
imp 5547 5554
all 5555
all 5556
spec 145 2938 524
spec 5557 2871 5558
spec 5542 2886 5559
spec 5529 2881 5560
+ 1535 0
= 5562 1535
imp 5563 95
all 5564
imp 5565 95
+ 236 0
= 5567 57
imp 5568 95
all 5569
imp 5570 95
= 5562 8
imp 5572 95
all 5573
imp 5574 95
= 5514 566
imp 5576 95
all 5577
imp 5578 95
imp 5575 5579
imp 5571 5580
+ 3146 0
= 5582 57
imp 5583 95
all 5584
imp 5585 95
* 3146 20
+ 5587 0
= 5588 566
imp 5589 95
all 5590
imp 5591 95
imp 109 5592
imp 5586 5593
all 5594
+ 234 0
= 5596 113
imp 5597 95
all 5598
imp 5599 95
* 234 20
+ 5601 0
= 5602 149
imp 5603 95
all 5604
imp 5605 95
imp 109 5606
imp 5600 5607
all 5608
all 5609
spec 158 21 524
spec 5610 57 5611
spec 5595 1535 5612
spec 5581 1535 5613
mp 383 5614 524
spec 98 1535 524
mp 5566 5615 5616
mp 5513 5561 5617
= 304 134
imp 5619 95
all 5620
imp 5621 95
* 134 8
= 5504 5623
imp 5624 95
all 5625
imp 5626 95
imp 2806 5627
imp 5622 5628
= 304 2921
imp 5630 95
all 5631
imp 5632 95
+ 3818 0
* 2921 8
= 5634 5635
imp 5636 95
all 5637
imp 5638 95
imp 109 5639
imp 5633 5640
all 5641
= 304 113
imp 5643 95
all 5644
imp 5645 95
= 5634 149
imp 5647 95
all 5648
imp 5649 95
imp 109 5650
imp 5646 5651
all 5652
all 5653
spec 158 303 524
spec 5654 28 5655
spec 5642 325 5656
spec 5629 325 5657
mp 387 5658 524
mp 2797 5659 2847
mp 5508 5618 5660
mp 5456 5503 5661
mp 2861 5662 524
mp 2893 5451 5663
mp 2880 2884 5664
intro 5665
mp 2862 2870 5666
intro 5667
intro 5668
intro 5669
gen 5670
gen 5671
gen 5672
mp 397 524 5673
+ 1469 326
+ 5675 113
s 5676
+ 5677 0
= 5678 5676
imp 5679 95
all 5680
imp 5681 95
+ 1477 368
+ 5683 20
spec 173 5684 524
+ 1492 369
+ 5686 0
= 5687 5676
imp 5688 95
all 5689
imp 5690 95
= 5678 5686
imp 5692 95
all 5693
imp 5694 95
+ 1491 417
+ 5696 128
s 5697
+ 5698 0
+ 1514 327
= 5699 5700
imp 5701 95
all 5702
imp 5703 95
+ 5700 0
= 5705 8
imp 5706 95
all 5707
imp 5708 95
= 5699 8
imp 5710 95
all 5711
imp 5712 95
imp 5709 5713
imp 5704 5714
+ 1513 1381
+ 5716 233
s 5717
+ 5718 0
= 5719 20
imp 5720 95
all 5721
imp 5722 95
= 5719 8
imp 5724 95
all 5725
imp 5726 95
imp 109 5727
imp 5723 5728
all 5729
+ 1470 1529
s 5684
spec 126 5732 524
spec 5730 5731 5733
spec 5715 5684 5734
+ 5732 1
= 5736 5731
spec 5693 1 524
+ 5677 1
= 5739 0
+ 1401 2350
= 0 5686
= 5686 0
+ 368 586
+ 54 5744
+ 5745 2962
+ 5744 707
= 5747 2350
+ 326 600
+ 5749 2969
+ 326 2216
= 5750 5751
+ 54 5749
+ 5753 2975
+ 1401 5751
= 5754 5755
imp 5752 5756
imp 1562 5757
+ 417 615
+ 5759 2984
= 5760 8
+ 54 5759
+ 5762 2988
= 5763 1582
imp 5761 5764
imp 1562 5765
all 5766
+ 1381 791
+ 5768 2997
= 5769 8
+ 54 5768
+ 5771 3001
= 5772 243
imp 5770 5773
imp 1587 5774
all 5775
all 5776
+ 2772 3522
+ 5778 113
= 5779 8
+ 54 5778
+ 5781 1605
= 5782 243
imp 5780 5783
imp 1587 5784
all 5785
all 5786
all 5787
spec 1620 5744 1621
spec 5788 707 5789
spec 5777 325 5790
spec 5767 2350 5791
spec 5758 0 5792
mp 1562 5793 1627
+ 586 584
= 5795 588
+ 600 598
= 5797 2216
+ 2387 603
= 5799 2221
imp 5798 5800
imp 2206 5801
+ 615 613
= 5803 8
+ 2393 618
= 5805 1582
imp 5804 5806
imp 2206 5807
all 5808
+ 791 627
= 5810 8
+ 1401 791
+ 5812 630
= 5813 243
imp 5811 5814
imp 2228 5815
all 5816
all 5817
+ 1401 3522
+ 5819 828
= 5820 243
imp 3557 5821
imp 2228 5822
all 5823
all 5824
all 5825
spec 2261 586 2274
spec 5826 584 5827
spec 5818 325 5828
spec 5809 588 5829
spec 5802 8 5830
mp 2206 5831 1694
+ 671 670
= 5833 673
imp 583 5834
imp 669 5835
= 582 8
= 5833 606
imp 5837 5838
imp 669 5839
all 5840
= 5833 243
imp 5837 5842
imp 820 5843
all 5844
all 5845
spec 835 57 858
spec 5846 57 5847
spec 5841 57 5848
spec 5836 20 5849
mp 669 5850 702
mp 583 5851 666
mp 5796 5832 5852
mp 5748 5794 5853
= 1470 5745
+ 574 5749
= 1492 5856
+ 5856 0
= 5686 5858
imp 1707 5859
imp 5857 5860
= 1514 8
= 5700 11
imp 1713 5863
imp 5862 5864
all 5865
* 128 325
+ 5867 233
= 5868 8
+ 5868 20
= 5870 11
imp 213 5871
imp 5869 5872
all 5873
all 5874
spec 220 1470 524
spec 5875 1529 5876
spec 5866 5745 5877
spec 5861 2962 5878
+ 54 2453
+ 5880 3483
+ 2453 869
= 5882 5744
+ 326 769
+ 5884 3488
= 5885 5749
+ 54 5884
+ 5887 3492
= 5888 5753
imp 5886 5889
imp 809 5890
+ 417 779
+ 5892 3498
= 5893 8
+ 54 5892
+ 5895 3502
= 5896 983
imp 5894 5897
imp 809 5898
all 5899
+ 1381 1104
+ 5901 3509
= 5902 8
+ 54 5901
+ 5904 3513
= 5905 243
imp 5903 5906
imp 988 5907
all 5908
all 5909
+ 3891 1
+ 2772 5911
+ 5912 113
= 5913 8
+ 54 5912
+ 5915 828
= 5916 243
imp 5914 5917
imp 988 5918
all 5919
all 5920
all 5921
spec 1012 2453 1013
spec 5922 869 5923
spec 5910 1 5924
spec 5900 5744 5925
spec 5891 0 5926
mp 809 5927 864
= 1089 600
= 2426 2387
imp 5929 5930
imp 2206 5931
= 2431 1582
imp 1097 5933
imp 2206 5934
all 5935
+ 1104 791
= 5937 8
+ 2437 794
= 5939 243
imp 5938 5940
imp 2228 5941
all 5942
all 5943
+ 5911 113
= 5945 8
+ 1401 5911
+ 5947 828
= 5948 243
imp 5946 5949
imp 2228 5950
all 5951
all 5952
all 5953
spec 2261 760 2274
spec 5954 586 5955
spec 5944 325 5956
spec 5936 586 5957
spec 5932 8 5958
mp 2206 5959 1694
spec 1124 20 1144
mp 583 5961 666
mp 809 5962 864
mp 1084 5960 5963
mp 5883 5928 5964
= 1469 5880
+ 574 5884
= 1491 5967
+ 5967 0
= 1492 5969
imp 1154 5970
imp 5968 5971
= 1514 11
imp 4703 5973
imp 2464 5974
all 5975
= 5867 8
+ 5867 20
= 5978 11
imp 213 5979
imp 5977 5980
all 5981
all 5982
spec 220 1469 524
spec 5983 20 5984
spec 5976 5880 5985
spec 5972 3483 5986
= 1491 0
* 325 3484
* 325 914
= 5990 2453
* 325 3489
= 5992 5884
* 325 3493
= 5994 5887
imp 5993 5995
imp 1358 5996
* 325 3499
= 5998 8
* 325 3503
= 6000 983
imp 5999 6001
imp 1358 6002
all 6003
* 325 3510
= 6005 8
* 325 3514
= 6007 243
imp 6006 6008
imp 1367 6009
all 6010
all 6011
spec 1380 914 1392
spec 6012 1 6013
spec 6004 2453 6014
spec 5997 0 6015
mp 1358 6016 1397
= 2160 2109
imp 4140 6018
imp 1773 6019
= 2167 1582
imp 2166 6021
imp 1773 6022
all 6023
* 325 1107
= 6025 243
imp 4151 6026
imp 2053 6027
all 6028
all 6029
spec 2065 760 2066
spec 6030 325 6031
spec 6024 760 6032
spec 6020 8 6033
mp 1773 6034 1902
mp 2153 6035 4165
mp 5991 6017 6036
spec 2076 3484 2082
mp 1400 6038 1420
mp 3577 6039 3678
subst 2002 5989 5880 6037 6040
* 0 20
= 76 6042
spec 72 8 524
spec 6043 325 6044
subst 5988 368 5880 6041 6045
mp 5966 5987 6046
mp 3578 6047 3640
subst 2411 5881 5745 5965 6048
mp 5855 5879 6049
mp 3133 6050 4205
subst 5743 5746 5741 5854 6051
refl 5731
law 6053
subst 5742 5731 5741 6052 6054
+ 54 4028
+ 5741 6056
+ 2350 4028
= 6058 2350
+ 5751 4033
= 6060 5751
+ 54 4033
+ 5755 6062
= 6063 5755
imp 6061 6064
imp 2206 6065
+ 417 2229
+ 6067 4041
= 6068 8
+ 1401 6067
+ 54 4041
+ 6070 6071
= 6072 1582
imp 6069 6073
imp 2206 6074
all 6075
+ 1381 2242
+ 6077 4050
= 6078 8
+ 1401 6077
+ 54 4050
+ 6080 6081
= 6082 243
imp 6079 6083
imp 2228 6084
all 6085
all 6086
+ 3521 57
+ 2772 6088
+ 6089 113
= 6090 8
+ 1401 6089
+ 6092 828
= 6093 243
imp 6091 6094
imp 2228 6095
all 6096
all 6097
all 6098
spec 2261 2350 2274
spec 6099 4028 6100
spec 6087 325 6101
spec 6076 2350 6102
spec 6066 0 6103
mp 2206 6104 1694
+ 588 760
= 6106 588
+ 2216 769
= 6108 2216
+ 2221 981
= 6110 2221
imp 6109 6111
imp 2206 6112
+ 2229 779
= 6114 8
+ 2234 991
= 6116 1582
imp 6115 6117
imp 2206 6118
all 6119
+ 2242 1104
= 6121 8
+ 2245 4083
= 6123 243
imp 6122 6124
imp 2228 6125
all 6126
all 6127
+ 6088 113
= 6129 8
+ 1401 6088
+ 6131 828
= 6132 243
imp 6130 6133
imp 2228 6134
all 6135
all 6136
all 6137
spec 2261 588 2274
spec 6138 760 6139
spec 6128 325 6140
spec 6120 588 6141
spec 6113 8 6142
mp 2206 6143 1694
spec 1272 20 1292
mp 669 6145 702
mp 669 6146 702
mp 6107 6144 6147
mp 6059 6105 6148
= 1 6056
= 5732 5741
+ 368 5751
= 5677 6152
+ 6152 0
= 5739 6154
imp 1049 6155
imp 6153 6156
= 5698 8
+ 5698 1
= 6159 11
imp 1049 6160
imp 6158 6161
all 6162
= 5718 8
+ 5718 20
= 6165 11
imp 213 6166
imp 6164 6167
all 6168
all 6169
spec 220 5732 524
spec 6170 1 6171
spec 6163 5741 6172
spec 6157 6056 6173
= 5677 0
+ 57 5684
+ 57 5676
= 6177 0
+ 1401 5744
+ 3860 6179
+ 707 5744
= 6181 2350
+ 2969 5749
= 6183 5751
+ 1401 5749
+ 3868 6185
= 6186 5755
imp 6184 6187
imp 1562 6188
+ 2984 5759
= 6190 8
+ 1401 5759
+ 3876 6192
= 6193 1582
imp 6191 6194
imp 1562 6195
all 6196
+ 2997 5768
= 6198 8
+ 1401 5768
+ 3884 6200
= 6201 243
imp 6199 6202
imp 1587 6203
all 6204
all 6205
spec 4066 5744 4067
spec 6206 325 6207
spec 6197 2350 6208
spec 6189 0 6209
mp 1562 6210 1627
= 601 2216
= 2388 2221
imp 6212 6213
imp 1562 6214
= 2394 1582
imp 617 6216
imp 1562 6217
all 6218
+ 627 791
= 6220 8
+ 630 5812
= 6222 243
imp 6221 6223
imp 1587 6224
all 6225
all 6226
+ 3936 1605
= 6228 243
imp 3935 6229
imp 1587 6230
all 6231
all 6232
all 6233
spec 1620 584 1621
spec 6234 586 6235
spec 6227 325 6236
spec 6219 588 6237
spec 6215 8 6238
mp 1562 6239 1627
spec 676 20 699
mp 583 6241 666
mp 669 6242 702
mp 589 6240 6243
mp 6182 6211 6244
= 5684 6179
= 5676 0
= 6177 3985
imp 6247 6248
imp 3984 6249
= 5697 0
+ 57 5697
= 6252 11
imp 6251 6253
imp 714 6254
all 6255
spec 726 5684 727
spec 6256 3860 6257
spec 6250 6179 6258
mp 3982 6259 4005
+ 1401 2453
+ 6261 3483
+ 1401 5884
+ 6263 3492
= 6264 6185
imp 5886 6265
imp 2206 6266
+ 1401 5892
+ 6268 3502
= 6269 1582
imp 5894 6270
imp 2206 6271
all 6272
+ 1401 5901
+ 6274 3513
= 6275 243
imp 5903 6276
imp 2228 6277
all 6278
all 6279
+ 1401 5912
+ 6281 828
= 6282 243
imp 5914 6283
imp 2228 6284
all 6285
all 6286
all 6287
spec 2261 2453 2274
spec 6288 869 6289
spec 6280 325 6290
spec 6273 5744 6291
spec 6267 0 6292
mp 2206 6293 1694
mp 5883 6294 5964
= 5683 6261
+ 368 5884
= 5675 6297
+ 6297 0
= 5676 6299
imp 1154 6300
imp 6298 6301
= 5696 8
= 5697 11
imp 4703 6304
imp 6303 6305
all 6306
= 5716 8
+ 5716 20
= 6309 11
imp 213 6310
imp 6308 6311
all 6312
all 6313
spec 220 5683 524
spec 6314 20 6315
spec 6307 6261 6316
spec 6302 3483 6317
= 5675 0
+ 4029 5880
+ 4028 2453
= 6321 2453
+ 4033 5884
= 6323 5884
+ 4036 5887
= 6325 6263
imp 6324 6326
imp 2206 6327
+ 4041 5892
= 6329 8
+ 4044 5895
= 6331 1582
imp 6330 6332
imp 2206 6333
all 6334
+ 4050 5901
= 6336 8
+ 4053 5904
= 6338 243
imp 6337 6339
imp 2228 6340
all 6341
all 6342
+ 626 5911
+ 6344 113
= 6345 8
+ 1401 6344
+ 6347 828
= 6348 243
imp 6346 6349
imp 2228 6350
all 6351
all 6352
all 6353
spec 2261 4028 2274
spec 6354 2453 6355
spec 6343 325 6356
spec 6335 2453 6357
spec 6328 0 6358
mp 2206 6359 1694
+ 760 760
= 6361 760
+ 769 769
= 6363 769
+ 981 2109
= 6365 2109
imp 6364 6366
imp 1562 6367
+ 779 779
= 6369 8
+ 991 2115
= 6371 1582
imp 6370 6372
imp 1562 6373
all 6374
+ 1104 1104
= 6376 8
+ 4083 2437
= 6378 243
imp 6377 6379
imp 1587 6380
all 6381
all 6382
+ 54 5911
+ 6384 1605
= 6385 243
imp 5946 6386
imp 1587 6387
all 6388
all 6389
all 6390
spec 1620 760 1621
spec 6391 760 6392
spec 6383 325 6393
spec 6375 760 6394
spec 6368 8 6395
mp 1562 6396 1627
+ 810 810
= 6398 810
imp 809 6399
imp 809 6400
= 6398 983
imp 815 6402
imp 809 6403
all 6404
= 6398 243
imp 815 6406
imp 988 6407
all 6408
all 6409
+ 810 828
= 6411 243
imp 827 6412
imp 988 6413
all 6414
all 6415
all 6416
spec 1012 1 1013
spec 6417 1 6418
spec 6410 1 6419
spec 6405 1 6420
spec 6401 20 6421
mp 809 6422 864
mp 809 6423 864
mp 6362 6397 6424
mp 6322 6360 6425
= 368 5880
= 1477 4029
+ 368 4033
= 1469 6429
+ 6429 0
= 5675 6431
imp 2002 6432
imp 6430 6433
= 5696 11
imp 2006 6435
imp 2459 6436
all 6437
spec 2470 368 2471
spec 6438 4029 6439
spec 6434 5880 6440
subst 2475 1401 4029 4202 2477
mp 6428 6441 6442
mp 6427 6443 6041
subst 6319 6320 6261 6426 6444
mp 6296 6318 6445
mp 3578 6446 3640
subst 6247 6262 6179 6295 6447
mp 6246 6260 6448
subst 6178 6180 5741 6245 6449
spec 223 5684 524
subst 6175 6176 5741 6450 6451
mp 6151 6174 6452
= 1 4028
spec 1063 4028 1064
= 1 760
spec 1068 760 1069
= 1 742
imp 1049 6458
spec 3848 1 3849
spec 6459 1 6460
mp 1066 6461 1072
mp 6456 6457 6462
mp 6454 6455 6463
mp 6150 6453 6464
subst 5740 6057 5741 6149 6465
subst 5740 5741 5731 6055 6466
mp 5737 5738 6467
intro 6468
mp 5695 5735 6469
+ 1492 0
= 6471 5675
imp 6472 95
all 6473
imp 6474 95
+ 1514 0
= 6476 5696
imp 6477 95
all 6478
imp 6479 95
+ 5696 8
= 5705 6481
imp 6482 95
all 6483
imp 6484 95
imp 367 6485
imp 6480 6486
+ 5868 0
= 6488 5716
imp 6489 95
all 6490
imp 6491 95
+ 5870 0
+ 5716 8
= 6493 6494
imp 6495 95
all 6496
imp 6497 95
imp 109 6498
imp 6492 6499
all 6500
* 233 325
+ 6502 232
+ 6503 0
= 6504 113
imp 6505 95
all 6506
imp 6507 95
+ 6503 20
+ 6509 0
= 6510 136
imp 6511 95
all 6512
imp 6513 95
imp 109 6514
imp 6508 6515
all 6516
all 6517
spec 145 1470 524
spec 6518 5683 6519
spec 6501 1529 6520
spec 6487 20 6521
+ 1491 0
= 6523 1469
imp 6524 95
all 6525
imp 6526 95
+ 1513 0
= 6528 1491
imp 6529 95
all 6530
imp 6531 95
= 129 8
imp 6533 95
all 6534
imp 6535 95
= 6476 2751
imp 6537 95
all 6538
imp 6539 95
imp 6536 6540
imp 6532 6541
+ 5867 0
= 6543 1513
imp 6544 95
all 6545
imp 6546 95
+ 5978 0
= 6548 2764
imp 6549 95
all 6550
imp 6551 95
imp 109 6552
imp 6547 6553
all 6554
+ 6502 0
= 6556 113
imp 6557 95
all 6558
imp 6559 95
+ 6502 20
+ 6561 0
= 6562 136
imp 6563 95
all 6564
imp 6565 95
imp 109 6566
imp 6560 6567
all 6568
all 6569
spec 145 1469 524
spec 6570 1477 6571
spec 6555 20 6572
spec 6542 368 6573
= 6528 75
imp 6575 95
all 6576
imp 6577 95
imp 2806 6578
imp 118 6579
+ 233 0
= 6581 113
imp 6582 95
all 6583
imp 6584 95
* 233 20
+ 6586 0
= 6587 149
imp 6588 95
all 6589
imp 6590 95
imp 109 6591
imp 6585 6592
all 6593
all 6594
spec 158 8 524
spec 6595 0 6596
spec 156 325 6597
spec 6580 325 6598
mp 109 6599 524
mp 2797 6600 2847
mp 6527 6574 6601
mp 401 6602 524
mp 6475 6522 6603
mp 2861 6604 524
mp 5691 6470 6605
mp 5682 5685 6606
intro 6607
mp 2862 2870 6608
intro 6609
intro 6610
gen 6611
gen 6612
gen 6613
mp 406 524 6614
= 304 214
imp 6616 95
all 6617
imp 6618 95
imp 6619 95
= 304 8
imp 6621 95
all 6622
imp 6623 95
imp 6624 95
imp 6625 324
spec 280 57 524
spec 6626 21 6627
+ 8 57
+ 6629 214
s 6630
+ 6631 0
= 6632 6630
imp 6633 95
all 6634
imp 6635 95
+ 2337 21
spec 173 6637 524
+ 20 136
+ 6639 303
+ 6640 0
= 6641 6630
imp 6642 95
all 6643
imp 6644 95
= 6632 6640
imp 6646 95
all 6647
imp 6648 95
+ 20 57
+ 6650 236
s 6651
+ 6652 0
+ 113 134
+ 6654 303
= 6653 6655
imp 6656 95
all 6657
imp 6658 95
+ 6655 0
= 6660 8
imp 6661 95
all 6662
imp 6663 95
= 6653 8
imp 6665 95
all 6666
imp 6667 95
imp 6664 6668
imp 6659 6669
+ 113 57
+ 6671 3146
s 6672
+ 6673 0
= 6674 20
imp 6675 95
all 6676
imp 6677 95
= 6674 8
imp 6679 95
all 6680
imp 6681 95
imp 109 6682
imp 6678 6683
all 6684
+ 34 303
s 6637
spec 126 6687 524
spec 6685 6686 6688
spec 6670 6637 6689
+ 6687 1
= 6691 6686
spec 6647 1 524
+ 6631 1
= 6694 0
+ 585 303
+ 566 6696
+ 61 6697
= 0 6640
= 6640 0
+ 61 3336
+ 6701 3831
+ 3336 3830
= 6703 6697
+ 3343 3866
+ 599 303
+ 585 6706
= 6705 6707
+ 61 3343
+ 6709 3870
+ 61 6707
= 6710 6711
imp 6708 6712
imp 669 6713
+ 3351 5208
= 6715 8
+ 61 3351
+ 6717 5212
= 6718 606
imp 6716 6719
imp 669 6720
all 6721
+ 3361 5219
= 6723 8
+ 61 3361
+ 6725 5223
= 6726 243
imp 6724 6727
imp 820 6728
all 6729
all 6730
+ 790 3522
+ 6732 113
= 6733 8
+ 61 6732
+ 6735 828
= 6736 243
imp 6734 6737
imp 820 6738
all 6739
all 6740
all 6741
spec 844 3336 857
spec 6742 3830 6743
spec 6731 57 6744
spec 6722 6697 6745
spec 6714 0 6746
mp 669 6747 702
+ 586 3829
= 6749 6696
+ 600 3865
= 6751 6706
+ 604 3915
+ 61 6706
= 6753 6754
imp 6752 6755
imp 669 6756
+ 615 4232
= 6758 8
+ 619 5260
= 6760 606
imp 6759 6761
imp 669 6762
all 6763
+ 791 4245
= 6765 8
+ 3416 5269
= 6767 243
imp 6766 6768
imp 820 6769
all 6770
all 6771
+ 61 3522
+ 6773 828
= 6774 243
imp 3557 6775
imp 820 6776
all 6777
all 6778
all 6779
spec 844 586 857
spec 6780 3829 6781
spec 6772 57 6782
spec 6764 6696 6783
spec 6757 8 6784
mp 669 6785 702
+ 1 303
= 6787 303
+ 671 3952
+ 61 303
= 6789 6790
imp 6788 6791
imp 669 6792
= 6787 8
= 6789 606
imp 6794 6795
imp 669 6796
all 6797
= 6789 243
imp 6794 6799
imp 820 6800
all 6801
all 6802
spec 835 303 858
spec 6803 57 6804
spec 6798 303 6805
spec 6793 20 6806
mp 669 6807 702
spec 6 303 524
mp 6788 6808 6809
mp 6750 6786 6810
mp 6704 6748 6811
= 34 6701
+ 566 3343
= 6639 6814
+ 6814 0
= 6640 6816
imp 3828 6817
imp 6815 6818
= 6654 8
= 6655 11
imp 3828 6821
imp 6820 6822
all 6823
+ 128 2921
= 6825 8
+ 6825 20
= 6827 11
imp 213 6828
imp 6826 6829
all 6830
all 6831
spec 220 34 524
spec 6832 303 6833
spec 6824 6701 6834
spec 6819 3831 6835
= 6639 0
+ 3484 5027
+ 914 869
= 6839 3336
+ 3489 3488
= 6841 3343
+ 3493 5033
= 6843 6709
imp 6842 6844
imp 583 6845
+ 3499 3498
= 6847 8
+ 3503 5040
= 6849 606
imp 6848 6850
imp 583 6851
all 6852
+ 3510 3509
= 6854 8
+ 3514 5048
= 6856 243
imp 6855 6857
imp 611 6858
all 6859
all 6860
+ 790 5911
+ 6862 113
= 6863 8
+ 54 6862
+ 6865 631
= 6866 243
imp 6864 6867
imp 611 6868
all 6869
all 6870
all 6871
spec 647 914 660
spec 6872 869 6873
spec 6861 57 6874
spec 6853 3336 6875
spec 6846 0 6876
mp 583 6877 666
= 1091 604
imp 5929 6879
imp 669 6880
= 1098 606
imp 1097 6882
imp 669 6883
all 6884
+ 1107 794
= 6886 243
imp 5938 6887
imp 820 6888
all 6889
all 6890
+ 61 5911
+ 6892 828
= 6893 243
imp 5946 6894
imp 820 6895
all 6896
all 6897
all 6898
spec 844 760 857
spec 6899 586 6900
spec 6891 57 6901
spec 6885 586 6902
spec 6881 8 6903
mp 669 6904 702
mp 1084 6905 5963
mp 6840 6878 6906
= 20 3642
+ 3642 0
= 6639 6909
imp 5087 6910
imp 6908 6911
= 6654 11
imp 5091 6913
imp 212 6914
all 6915
spec 880 28 881
spec 6916 3484 6917
spec 6912 5027 6918
mp 3577 6919 3678
mp 5086 6920 5176
subst 6837 6838 6701 6907 6921
mp 6813 6836 6922
mp 5329 6923 4010
subst 6700 6702 6698 6812 6924
refl 6686
law 6926
subst 6699 6686 6698 6925 6927
+ 6698 6056
+ 6697 4028
= 6930 6697
+ 6707 4033
= 6932 6707
+ 6711 6062
= 6934 6711
imp 6933 6935
imp 669 6936
+ 614 303
+ 599 6938
+ 6939 4041
= 6940 8
+ 61 6939
+ 6942 6071
= 6943 606
imp 6941 6944
imp 669 6945
all 6946
+ 790 303
+ 614 6948
+ 6949 4050
= 6950 8
+ 61 6949
+ 6952 6081
= 6953 243
imp 6951 6954
imp 820 6955
all 6956
all 6957
+ 3521 303
+ 790 6959
+ 6960 113
= 6961 8
+ 61 6960
+ 6963 828
= 6964 243
imp 6962 6965
imp 820 6966
all 6967
all 6968
all 6969
spec 844 6697 857
spec 6970 4028 6971
spec 6958 57 6972
spec 6947 6697 6973
spec 6937 0 6974
mp 669 6975 702
+ 6696 760
= 6977 6696
+ 6706 769
= 6979 6706
+ 6754 981
= 6981 6754
imp 6980 6982
imp 669 6983
+ 6938 779
= 6985 8
+ 61 6938
+ 6987 991
= 6988 606
imp 6986 6989
imp 669 6990
all 6991
+ 6948 1104
= 6993 8
+ 61 6948
+ 6995 4083
= 6996 243
imp 6994 6997
imp 820 6998
all 6999
all 7000
+ 6959 113
= 7002 8
+ 61 6959
+ 7004 828
= 7005 243
imp 7003 7006
imp 820 7007
all 7008
all 7009
all 7010
spec 844 6696 857
spec 7011 760 7012
spec 7001 57 7013
spec 6992 6696 7014
spec 6984 8 7015
mp 669 7016 702
+ 6790 810
= 7018 6790
imp 5294 7019
imp 669 7020
= 7018 606
imp 5299 7022
imp 669 7023
all 7024
= 7018 243
imp 5299 7026
imp 820 7027
all 7028
all 7029
+ 6790 828
= 7031 243
imp 5310 7032
imp 820 7033
all 7034
all 7035
all 7036
spec 844 303 857
spec 7037 1 7038
spec 7030 57 7039
spec 7025 303 7040
spec 7021 20 7041
mp 669 7042 702
mp 5294 7043 5324
mp 6978 7017 7044
mp 6931 6976 7045
= 6687 6698
+ 566 6707
= 6631 7048
+ 7048 0
= 6694 7050
imp 1049 7051
imp 7049 7052
= 6652 8
+ 6652 1
= 7055 11
imp 1049 7056
imp 7054 7057
all 7058
= 6673 8
+ 6673 20
= 7061 11
imp 213 7062
imp 7060 7063
all 7064
all 7065
spec 220 6687 524
spec 7066 1 7067
spec 7059 6698 7068
spec 7053 6056 7069
= 6631 0
+ 57 6637
+ 57 6630
= 7073 0
+ 566 588
+ 61 7075
+ 3860 7076
+ 707 7075
= 7078 6697
+ 585 2216
+ 2969 7080
= 7081 6707
+ 61 7080
+ 3868 7083
= 7084 6711
imp 7082 7085
imp 583 7086
+ 599 2229
+ 2984 7088
= 7089 8
+ 61 7088
+ 3876 7091
= 7092 606
imp 7090 7093
imp 583 7094
all 7095
+ 614 2242
+ 2997 7097
= 7098 8
+ 61 7097
+ 3884 7100
= 7101 243
imp 7099 7102
imp 611 7103
all 7104
all 7105
+ 3896 631
= 7107 243
imp 3895 7108
imp 611 7109
all 7110
all 7111
all 7112
spec 647 707 660
spec 7113 7075 7114
spec 7106 57 7115
spec 7096 6697 7116
spec 7087 0 7117
mp 583 7118 666
+ 584 588
= 7120 6696
+ 598 2216
= 7122 6706
+ 61 2216
+ 603 7124
= 7125 6754
imp 7123 7126
imp 583 7127
+ 613 2229
= 7129 8
+ 61 2229
+ 618 7131
= 7132 606
imp 7130 7133
imp 583 7134
all 7135
+ 627 2242
= 7137 8
+ 61 2242
+ 630 7139
= 7140 243
imp 7138 7141
imp 611 7142
all 7143
all 7144
+ 3936 631
= 7146 243
imp 3935 7147
imp 611 7148
all 7149
all 7150
all 7151
spec 647 584 660
spec 7152 588 7153
spec 7145 57 7154
spec 7136 6696 7155
spec 7128 8 7156
mp 583 7157 666
+ 670 673
= 7159 6790
imp 3950 7160
imp 583 7161
= 7159 606
imp 3956 7163
imp 583 7164
all 7165
= 7159 243
imp 3956 7167
imp 611 7168
all 7169
all 7170
spec 695 57 696
spec 7171 57 7172
spec 7166 303 7173
spec 7162 20 7174
mp 583 7175 666
mp 3950 7176 3978
mp 7121 7158 7177
mp 7079 7119 7178
= 6637 7076
= 6630 0
= 7073 3985
imp 7181 7182
imp 3984 7183
= 6651 0
+ 57 6651
= 7186 11
imp 7185 7187
imp 714 7188
all 7189
spec 726 6637 727
spec 7190 3860 7191
spec 7184 7076 7192
mp 3982 7193 4005
+ 61 707
+ 7195 3337
+ 707 3336
= 7197 7075
+ 2969 3343
= 7199 7080
+ 61 2969
+ 7201 3346
= 7202 7083
imp 7200 7203
imp 669 7204
+ 2984 3351
= 7206 8
+ 61 2984
+ 7208 3354
= 7209 606
imp 7207 7210
imp 669 7211
all 7212
+ 2997 3361
= 7214 8
+ 61 2997
+ 7216 3364
= 7217 243
imp 7215 7218
imp 820 7219
all 7220
all 7221
+ 61 3893
+ 7223 828
= 7224 243
imp 3895 7225
imp 820 7226
all 7227
all 7228
all 7229
spec 844 707 857
spec 7230 3336 7231
spec 7222 57 7232
spec 7213 7075 7233
spec 7205 0 7234
mp 669 7235 702
= 605 7124
imp 6212 7237
imp 583 7238
= 620 606
imp 617 7240
imp 583 7241
all 7242
+ 630 3416
= 7244 243
imp 6221 7245
imp 611 7246
all 7247
all 7248
spec 7152 586 7153
spec 7249 57 7250
spec 7243 588 7251
spec 7239 8 7252
mp 583 7253 666
mp 589 7254 6243
mp 7198 7236 7255
= 2337 7195
+ 566 2969
= 6629 7258
+ 7258 0
= 6630 7260
imp 715 7261
imp 7259 7262
= 6650 8
= 6651 11
imp 3465 7265
imp 7264 7266
all 7267
= 6671 8
+ 6671 20
= 7270 11
imp 213 7271
imp 7269 7272
all 7273
all 7274
spec 220 2337 524
spec 7275 21 7276
spec 7268 7195 7277
spec 7263 3337 7278
= 6629 0
+ 4107 3860
+ 4028 707
= 7282 707
+ 4033 2969
= 7284 2969
+ 4113 3868
= 7286 7201
imp 7285 7287
imp 669 7288
+ 4041 2984
= 7290 8
+ 4120 3876
= 7292 606
imp 7291 7293
imp 669 7294
all 7295
+ 4050 2997
= 7297 8
+ 4128 3884
= 7299 243
imp 7298 7300
imp 820 7301
all 7302
all 7303
+ 61 6344
+ 7305 828
= 7306 243
imp 6346 7307
imp 820 7308
all 7309
all 7310
all 7311
spec 844 4028 857
spec 7312 707 7313
spec 7304 57 7314
spec 7296 707 7315
spec 7289 0 7316
mp 669 7317 702
+ 760 584
= 7319 584
+ 769 598
= 7321 598
+ 981 603
= 7323 603
imp 7322 7324
imp 809 7325
+ 779 613
= 7327 8
+ 991 618
= 7329 983
imp 7328 7330
imp 809 7331
all 7332
+ 1104 627
= 7334 8
+ 4083 630
= 7336 243
imp 7335 7337
imp 988 7338
all 7339
all 7340
+ 6384 828
= 7342 243
imp 5946 7343
imp 988 7344
all 7345
all 7346
all 7347
spec 1012 760 1013
spec 7348 584 7349
spec 7341 1 7350
spec 7333 584 7351
spec 7326 8 7352
mp 809 7353 864
+ 810 670
= 7355 670
imp 583 7356
imp 809 7357
= 7355 983
imp 5837 7359
imp 809 7360
all 7361
= 7355 243
imp 5837 7363
imp 988 7364
all 7365
all 7366
spec 6417 57 6418
spec 7367 1 7368
spec 7362 57 7369
spec 7358 20 7370
mp 809 7371 864
mp 583 7372 666
mp 7320 7354 7373
mp 7283 7318 7374
= 8 4171
+ 4171 0
= 6629 7377
imp 732 7378
imp 7376 7379
= 6650 11
imp 732 7381
imp 40 7382
all 7383
spec 219 57 1159
spec 7384 4107 7385
spec 7380 3860 7386
mp 4168 7387 4200
mp 3982 7388 4005
subst 7280 7281 7195 7375 7389
mp 7257 7279 7390
mp 3459 7391 3680
subst 7181 7196 7076 7256 7392
mp 7180 7194 7393
subst 7074 7077 6698 7179 7394
spec 223 6637 524
subst 7071 7072 6698 7395 7396
mp 7047 7070 7397
mp 6150 7398 6464
subst 6695 6929 6698 7046 7399
subst 6695 6698 6686 6928 7400
mp 6692 6693 7401
intro 7402
mp 6649 6690 7403
+ 6639 0
= 7405 6629
imp 7406 95
all 7407
imp 7408 95
+ 6654 0
= 7410 6650
imp 7411 95
all 7412
imp 7413 95
+ 6650 8
= 6660 7415
imp 7416 95
all 7417
imp 7418 95
imp 6624 7419
imp 7414 7420
+ 6825 0
= 7422 6671
imp 7423 95
all 7424
imp 7425 95
+ 6827 0
+ 6671 8
= 7427 7428
imp 7429 95
all 7430
imp 7431 95
imp 109 7432
imp 7426 7433
all 7434
+ 232 128
+ 233 7436
+ 7437 0
= 7438 113
imp 7439 95
all 7440
imp 7441 95
+ 7437 20
+ 7443 0
= 7444 136
imp 7445 95
all 7446
imp 7447 95
imp 109 7448
imp 7442 7449
all 7450
all 7451
spec 145 34 524
spec 7452 2337 7453
spec 7435 303 7454
spec 7421 21 7455
= 135 8
imp 7457 95
all 7458
imp 7459 95
= 7410 21
imp 7461 95
all 7462
imp 7463 95
imp 7460 7464
imp 118 7465
+ 3590 0
= 7467 136
imp 7468 95
all 7469
imp 7470 95
imp 109 7471
imp 6585 7472
all 7473
all 7474
spec 145 8 524
spec 7475 0 7476
spec 143 28 7477
spec 7466 57 7478
mp 109 7479 524
mp 411 7480 524
mp 7409 7456 7481
mp 6619 7482 524
mp 6645 7404 7483
mp 6636 6638 7484
intro 7485
mp 6620 6628 7486
intro 7487
intro 7488
gen 7489
gen 7490
gen 7491
mp 416 524 7492
imp 2802 95
= 2813 8
imp 7495 95
all 7496
imp 7497 95
imp 7498 95
= 11 1381
imp 7500 95
all 7501
imp 7502 95
imp 7499 7503
spec 280 326 524
spec 7504 8 7505
+ 8 417
+ 7507 20
s 7508
+ 7509 0
= 7510 7508
imp 7511 95
all 7512
imp 7513 95
+ 0 326
+ 7515 8
spec 173 7516 524
+ 21 1495
+ 7518 0
= 7519 7508
imp 7520 95
all 7521
imp 7522 95
= 7510 7518
imp 7524 95
all 7525
imp 7526 95
+ 20 1381
+ 7528 113
s 7529
+ 7530 0
+ 214 1718
= 7531 7532
imp 7533 95
all 7534
imp 7535 95
+ 7532 0
= 7537 8
imp 7538 95
all 7539
imp 7540 95
= 7531 8
imp 7542 95
all 7543
imp 7544 95
imp 7541 7545
imp 7536 7546
+ 113 2772
+ 7548 128
s 7549
+ 7550 0
= 7551 20
imp 7552 95
all 7553
imp 7554 95
= 7551 8
imp 7556 95
all 7557
imp 7558 95
imp 109 7559
imp 7555 7560
all 7561
+ 11 327
s 7516
spec 126 7564 524
spec 7562 7563 7565
spec 7547 7516 7566
+ 7564 1
= 7568 7563
spec 7525 1 524
+ 7509 1
= 7571 0
+ 566 1740
+ 61 7573
= 0 7518
= 7518 0
+ 61 914
+ 574 1740
+ 54 7578
+ 7577 7579
+ 914 7578
= 7581 7573
+ 225 1748
+ 3489 7583
+ 585 1748
= 7584 7585
+ 61 3489
+ 54 7583
+ 7587 7588
+ 61 7585
= 7589 7590
imp 7586 7591
imp 669 7592
+ 597 1757
+ 3499 7594
= 7595 8
+ 61 3499
+ 54 7594
+ 7597 7598
= 7599 606
imp 7596 7600
imp 669 7601
all 7602
+ 2772 57
+ 612 7604
+ 3510 7605
= 7606 8
+ 61 3510
+ 54 7605
+ 7608 7609
= 7610 243
imp 7607 7611
imp 820 7612
all 7613
all 7614
+ 61 6862
+ 7616 828
= 7617 243
imp 6864 7618
imp 820 7619
all 7620
all 7621
all 7622
spec 844 914 857
spec 7623 7578 7624
spec 7615 57 7625
spec 7603 7573 7626
spec 7593 0 7627
mp 669 7628 702
+ 760 1740
= 7630 1740
+ 769 1748
= 7632 1748
+ 773 1751
+ 61 1748
= 7634 7635
imp 7633 7636
imp 669 7637
+ 779 1757
= 7639 8
+ 783 1760
= 7641 606
imp 7640 7642
imp 669 7643
all 7644
+ 1104 7604
= 7646 8
+ 54 7604
+ 1107 7648
= 7649 243
imp 7647 7650
imp 820 7651
all 7652
all 7653
spec 6899 1740 6900
spec 7654 57 7655
spec 7645 1740 7656
spec 7638 8 7657
mp 669 7658 702
+ 810 1776
= 7660 1776
imp 583 7661
imp 1562 7662
= 7660 1582
imp 5837 7664
imp 1562 7665
all 7666
= 7660 243
imp 5837 7668
imp 1587 7669
all 7670
all 7671
+ 810 1605
= 7673 243
imp 827 7674
imp 1587 7675
all 7676
all 7677
all 7678
spec 1620 1 1621
spec 7679 57 7680
spec 7672 325 7681
spec 7667 57 7682
spec 7663 20 7683
mp 1562 7684 1627
mp 583 7685 666
mp 7631 7659 7686
mp 7582 7629 7687
= 327 7579
= 11 7577
+ 566 3489
= 21 7691
+ 7691 0
= 7518 7693
imp 1922 7694
imp 7692 7695
= 214 8
= 1718 0
= 7532 11
imp 7698 7699
imp 7697 7700
all 7701
+ 236 20
= 7703 11
imp 213 7704
imp 237 7705
all 7706
all 7707
spec 220 11 524
spec 7708 327 7709
spec 7702 7577 7710
spec 7696 7579 7711
+ 3484 4107
+ 914 4028
= 7714 914
+ 3489 4033
= 7716 3489
+ 3493 4113
= 7718 7587
imp 7717 7719
imp 583 7720
+ 3499 4041
= 7722 8
+ 3503 4120
= 7724 606
imp 7723 7725
imp 583 7726
all 7727
+ 3510 4050
= 7729 8
+ 3514 4128
= 7731 243
imp 7730 7732
imp 611 7733
all 7734
all 7735
spec 6872 4028 6873
spec 7736 57 7737
spec 7728 914 7738
spec 7721 0 7739
mp 583 7740 666
+ 773 981
= 7742 773
imp 6364 7743
imp 669 7744
+ 783 991
= 7746 606
imp 6370 7747
imp 669 7748
all 7749
+ 1107 4083
= 7751 243
imp 6377 7752
imp 820 7753
all 7754
all 7755
spec 6899 760 6900
spec 7756 57 7757
spec 7750 760 7758
spec 7745 8 7759
mp 669 7760 702
mp 6362 7761 6424
mp 7715 7741 7762
= 21 6909
imp 105 7764
imp 6908 7765
spec 218 3484 882
spec 7766 4107 7767
mp 3577 7768 3678
mp 4168 7769 4200
subst 709 7713 7577 7763 7770
mp 7690 7712 7771
= 2007 0
+ 54 4723
+ 3860 7774
+ 707 4723
= 7776 7578
+ 2969 4730
= 7778 7583
+ 54 4730
+ 3868 7780
= 7781 7588
imp 7779 7782
imp 809 7783
+ 2984 4741
= 7785 8
+ 54 4741
+ 3876 7787
= 7788 983
imp 7786 7789
imp 809 7790
all 7791
+ 2997 4754
= 7793 8
+ 54 4754
+ 3884 7795
= 7796 243
imp 7794 7797
imp 988 7798
all 7799
all 7800
spec 3903 4723 3904
spec 7801 1 7802
spec 7792 7578 7803
spec 7784 0 7804
mp 809 7805 864
= 1949 1748
= 1952 1751
imp 7807 7808
imp 809 7809
= 1961 983
imp 1959 7811
imp 809 7812
all 7813
+ 627 4753
= 7815 8
+ 630 4803
= 7817 243
imp 7816 7818
imp 988 7819
all 7820
all 7821
spec 3943 1940 3944
spec 7822 1 7823
spec 7814 1740 7824
spec 7810 8 7825
mp 809 7826 864
spec 1976 20 1996
mp 1562 7828 1627
mp 669 7829 702
mp 1942 7827 7830
mp 7777 7806 7831
= 326 7774
= 2007 3985
imp 2006 7834
imp 3984 7835
= 1381 0
+ 57 1381
= 7838 11
imp 7837 7839
imp 714 7840
all 7841
spec 726 326 727
spec 7842 3860 7843
spec 7836 7774 7844
mp 3982 7845 4005
* 325 3483
* 325 3492
= 7848 7780
imp 5032 7849
imp 1358 7850
* 325 3502
= 7852 983
imp 5039 7853
imp 1358 7854
all 7855
* 325 3513
= 7857 243
imp 5047 7858
imp 1367 7859
all 7860
all 7861
spec 1380 869 1392
spec 7862 1 7863
spec 7856 4723 7864
spec 7851 0 7865
mp 1358 7866 1397
mp 5030 7867 5084
= 417 1401
imp 1154 7869
imp 1400 7870
= 1381 65
imp 4703 7872
imp 1405 7873
all 7874
spec 1414 20 1415
spec 7875 325 7876
spec 7871 3483 7877
mp 1400 7878 1420
mp 3578 7879 3640
subst 2006 7847 7774 7868 7880
mp 7833 7846 7881
subst 7773 7775 7579 7832 7882
spec 223 326 524
subst 1922 1933 7579 7883 7884
mp 7689 7772 7885
subst 7576 7580 7574 7688 7886
refl 7563
law 7888
subst 7575 7563 7574 7887 7889
+ 7574 6056
+ 7573 4028
= 7892 7573
+ 7585 4033
= 7894 7585
+ 7590 6062
= 7896 7590
imp 7895 7897
imp 669 7898
+ 599 1757
+ 7900 4041
= 7901 8
+ 61 7900
+ 7903 6071
= 7904 606
imp 7902 7905
imp 669 7906
all 7907
+ 614 7604
+ 7909 4050
= 7910 8
+ 61 7909
+ 7912 6081
= 7913 243
imp 7911 7914
imp 820 7915
all 7916
all 7917
+ 4591 57
+ 790 7919
+ 7920 113
= 7921 8
+ 61 7920
+ 7923 828
= 7924 243
imp 7922 7925
imp 820 7926
all 7927
all 7928
all 7929
spec 844 7573 857
spec 7930 4028 7931
spec 7918 57 7932
spec 7908 7573 7933
spec 7899 0 7934
mp 669 7935 702
+ 1740 760
= 7937 1740
+ 1748 769
= 7939 1748
+ 7635 981
= 7941 7635
imp 7940 7942
imp 669 7943
+ 1757 779
= 7945 8
+ 61 1757
+ 7947 991
= 7948 606
imp 7946 7949
imp 669 7950
all 7951
+ 7604 1104
= 7953 8
+ 61 7604
+ 7955 4083
= 7956 243
imp 7954 7957
imp 820 7958
all 7959
all 7960
+ 7919 113
= 7962 8
+ 61 7919
+ 7964 828
= 7965 243
imp 7963 7966
imp 820 7967
all 7968
all 7969
all 7970
spec 844 1740 857
spec 7971 760 7972
spec 7961 57 7973
spec 7952 1740 7974
spec 7944 8 7975
mp 669 7976 702
+ 1776 810
= 7978 1776
imp 669 7979
imp 2206 7980
= 7978 1582
imp 677 7982
imp 2206 7983
all 7984
= 7978 243
imp 677 7986
imp 2228 7987
all 7988
all 7989
+ 1776 828
= 7991 243
imp 688 7992
imp 2228 7993
all 7994
all 7995
all 7996
spec 2261 57 2274
spec 7997 1 7998
spec 7990 325 7999
spec 7985 57 8000
spec 7981 20 8001
mp 2206 8002 1694
mp 669 8003 702
mp 7938 7977 8004
mp 7893 7936 8005
= 7564 7574
+ 566 7585
= 7509 8008
+ 8008 0
= 7571 8010
imp 1049 8011
imp 8009 8012
= 7530 8
+ 7530 1
= 8015 11
imp 1049 8016
imp 8014 8017
all 8018
= 7550 8
+ 7550 20
= 8021 11
imp 213 8022
imp 8020 8023
all 8024
all 8025
spec 220 7564 524
spec 8026 1 8027
spec 8019 7574 8028
spec 8013 6056 8029
= 7509 0
+ 57 7516
+ 57 7508
= 8033 0
+ 566 1940
+ 61 8035
+ 3860 8036
+ 707 8035
= 8038 7573
+ 585 1948
+ 2969 8040
= 8041 7585
+ 61 8040
+ 3868 8043
= 8044 7590
imp 8042 8045
imp 583 8046
+ 599 1957
+ 2984 8048
= 8049 8
+ 61 8048
+ 3876 8051
= 8052 606
imp 8050 8053
imp 583 8054
all 8055
+ 614 4753
+ 2997 8057
= 8058 8
+ 61 8057
+ 3884 8060
= 8061 243
imp 8059 8062
imp 611 8063
all 8064
all 8065
spec 7113 8035 7114
spec 8066 57 8067
spec 8056 7573 8068
spec 8047 0 8069
mp 583 8070 666
+ 61 1948
+ 603 8072
= 8073 7635
imp 7807 8074
imp 583 8075
+ 61 1957
+ 618 8077
= 8078 606
imp 1959 8079
imp 583 8080
all 8081
+ 61 4753
+ 630 8083
= 8084 243
imp 7816 8085
imp 611 8086
all 8087
all 8088
spec 7152 1940 7153
spec 8089 57 8090
spec 8082 1740 8091
spec 8076 8 8092
mp 583 8093 666
mp 1942 8094 7830
mp 8039 8071 8095
= 7516 8036
= 7508 0
= 8033 3985
imp 8098 8099
imp 3984 8100
= 7529 0
+ 57 7529
= 8103 11
imp 8102 8104
imp 714 8105
all 8106
spec 726 7516 727
spec 8107 3860 8108
spec 8101 8036 8109
mp 3982 8110 4005
+ 61 4723
+ 8112 3484
+ 4723 914
= 8114 8035
+ 4730 3489
= 8116 8040
+ 61 4730
+ 8118 3493
= 8119 8043
imp 8117 8120
imp 669 8121
+ 4741 3499
= 8123 8
+ 61 4741
+ 8125 3503
= 8126 606
imp 8124 8127
imp 669 8128
all 8129
+ 4754 3510
= 8131 8
+ 61 4754
+ 8133 3514
= 8134 243
imp 8132 8135
imp 820 8136
all 8137
all 8138
+ 4591 1
+ 626 8140
+ 8141 113
= 8142 8
+ 61 8141
+ 8144 828
= 8145 243
imp 8143 8146
imp 820 8147
all 8148
all 8149
all 8150
spec 844 4723 857
spec 8151 914 8152
spec 8139 57 8153
spec 8130 8035 8154
spec 8122 0 8155
mp 669 8156 702
+ 1940 760
= 8158 1940
+ 1948 769
= 8160 1948
+ 1951 773
= 8162 8072
imp 8161 8163
imp 583 8164
+ 1957 779
= 8166 8
+ 1960 783
= 8168 606
imp 8167 8169
imp 583 8170
all 8171
+ 4753 1104
= 8173 8
+ 4803 1107
= 8175 243
imp 8174 8176
imp 611 8177
all 8178
all 8179
+ 8140 113
= 8181 8
+ 54 8140
+ 8183 631
= 8184 243
imp 8182 8185
imp 611 8186
all 8187
all 8188
all 8189
spec 647 1940 660
spec 8190 760 8191
spec 8180 57 8192
spec 8172 1940 8193
spec 8165 8 8194
mp 583 8195 666
+ 1972 810
= 8197 1972
imp 809 8198
imp 2206 8199
= 8197 1582
imp 815 8201
imp 2206 8202
all 8203
= 8197 243
imp 815 8205
imp 2228 8206
all 8207
all 8208
+ 1972 828
= 8210 243
imp 827 8211
imp 2228 8212
all 8213
all 8214
all 8215
spec 2261 1 2274
spec 8216 1 8217
spec 8209 325 8218
spec 8204 1 8219
spec 8200 20 8220
mp 2206 8221 1694
mp 809 8222 864
mp 8159 8196 8223
mp 8115 8157 8224
= 7515 8112
+ 566 4730
= 7507 8227
+ 8227 0
= 7508 8229
imp 213 8230
imp 8228 8231
= 7528 8
= 7529 11
imp 1154 8234
imp 8233 8235
all 8236
= 7548 8
+ 7548 20
= 8239 11
imp 213 8240
imp 8238 8241
all 8242
all 8243
spec 220 7515 524
spec 8244 8 8245
spec 8237 8112 8246
spec 8232 3484 8247
= 7507 0
+ 4107 7774
+ 4028 4723
= 8251 4723
+ 4033 4730
= 8253 4730
+ 4113 7780
= 8255 8118
imp 8254 8256
imp 669 8257
+ 4041 4741
= 8259 8
+ 4120 7787
= 8261 606
imp 8260 8262
imp 669 8263
all 8264
+ 4050 4754
= 8266 8
+ 4128 7795
= 8268 243
imp 8267 8269
imp 820 8270
all 8271
all 8272
spec 7312 4723 7313
spec 8273 57 8274
spec 8265 4723 8275
spec 8258 0 8276
mp 669 8277 702
+ 760 1940
= 8279 1940
+ 769 1948
= 8281 1948
+ 981 1951
= 8283 1951
imp 8282 8284
imp 809 8285
+ 779 1957
= 8287 8
+ 991 1960
= 8289 983
imp 8288 8290
imp 809 8291
all 8292
+ 1104 4753
= 8294 8
+ 4083 4803
= 8296 243
imp 8295 8297
imp 988 8298
all 8299
all 8300
spec 7348 1940 7349
spec 8301 1 8302
spec 8293 1940 8303
spec 8286 8 8304
mp 809 8305 864
+ 810 1972
= 8307 1972
imp 809 8308
imp 1562 8309
= 8307 1582
imp 815 8311
imp 1562 8312
all 8313
= 8307 243
imp 815 8315
imp 1587 8316
all 8317
all 8318
spec 7679 1 7680
spec 8319 325 8320
spec 8314 1 8321
spec 8310 20 8322
mp 1562 8323 1627
mp 809 8324 864
mp 8280 8306 8325
mp 8252 8278 8326
= 7507 7377
imp 2006 8328
imp 7376 8329
= 7528 11
imp 7837 8331
imp 40 8332
all 8333
spec 219 326 1159
spec 8334 4107 8335
spec 8330 7774 8336
mp 4168 8337 4200
mp 7833 8338 7881
subst 8249 8250 8112 8327 8339
mp 8226 8248 8340
mp 3577 8341 3678
subst 8098 8113 8036 8225 8342
mp 8097 8111 8343
subst 8034 8037 7574 8096 8344
spec 223 7516 524
subst 8031 8032 7574 8345 8346
mp 8007 8030 8347
mp 6150 8348 6464
subst 7572 7891 7574 8006 8349
subst 7572 7574 7563 7890 8350
mp 7569 7570 8351
intro 8352
mp 7527 7567 8353
= 22 7507
imp 8355 95
all 8356
imp 8357 95
= 379 7528
imp 8359 95
all 8360
imp 8361 95
+ 7528 8
= 7537 8363
imp 8364 95
all 8365
imp 8366 95
imp 7498 8367
imp 8362 8368
= 5567 7548
imp 8370 95
all 8371
imp 8372 95
+ 7703 0
+ 7548 8
= 8374 8375
imp 8376 95
all 8377
imp 8378 95
imp 109 8379
imp 8373 8380
all 8381
= 5582 113
imp 8383 95
all 8384
imp 8385 95
+ 3146 20
+ 8387 0
= 8388 136
imp 8389 95
all 8390
imp 8391 95
imp 109 8392
imp 8386 8393
all 8394
all 8395
spec 145 11 524
spec 8396 7515 8397
spec 8382 327 8398
spec 8369 8 8399
= 379 21
imp 8401 95
all 8402
imp 8403 95
imp 109 8404
imp 118 8405
spec 143 0 7477
spec 8406 326 8407
mp 109 8408 524
mp 421 8409 524
mp 8358 8400 8410
mp 2802 8411 524
mp 7523 8354 8412
mp 7514 7517 8413
intro 8414
mp 7494 7506 8415
intro 8416
intro 8417
gen 8418
gen 8419
gen 8420
mp 430 524 8421
spec 6626 0 6627
s 1188
+ 8424 0
= 8425 1188
imp 8426 95
all 8427
imp 8428 95
spec 173 222 524
+ 431 303
+ 8431 0
= 8432 1188
imp 8433 95
all 8434
imp 8435 95
= 8425 8431
imp 8437 95
all 8438
imp 8439 95
s 721
+ 8441 0
+ 3611 303
= 8442 8443
imp 8444 95
all 8445
imp 8446 95
+ 8443 0
= 8448 8
imp 8449 95
all 8450
imp 8451 95
= 8442 8
imp 8453 95
all 8454
imp 8455 95
imp 8452 8456
imp 8447 8457
s 687
+ 8459 0
= 8460 20
imp 8461 95
all 8462
imp 8463 95
= 8460 8
imp 8465 95
all 8466
imp 8467 95
imp 109 8468
imp 8464 8469
all 8470
+ 2 303
s 222
spec 126 8473 524
spec 8471 8472 8474
spec 8458 222 8475
+ 8473 1
= 8477 8472
spec 8438 1 524
+ 8424 1
= 8480 0
= 0 8431
= 8431 0
spec 6793 0 6806
mp 669 8484 702
mp 6788 8485 6809
= 303 3952
= 2 671
= 431 577
= 8431 1345
imp 3828 8490
imp 8489 8491
= 3611 8
= 8443 11
imp 3828 8494
imp 8493 8495
all 8496
+ 113 1
= 8498 8
+ 8498 20
= 8500 11
imp 213 8501
imp 8499 8502
all 8503
all 8504
spec 220 2 524
spec 8505 303 8506
spec 8497 671 8507
spec 8492 3952 8508
= 431 0
= 431 1345
imp 1049 8511
imp 1343 8512
= 3611 11
imp 1049 8514
imp 40 8515
all 8516
spec 219 1 1159
spec 8517 671 8518
spec 8513 810 8519
mp 1244 8520 1263
mp 1296 8521 1423
subst 8510 811 671 1341 8522
mp 8488 8509 8523
spec 3955 0 3968
mp 809 8525 864
mp 3950 8526 3978
= 3858 1246
imp 732 8528
imp 731 8529
spec 3992 670 3993
spec 8530 670 8531
mp 1245 8532 1254
mp 1245 8533 1254
subst 3859 3951 3952 8527 8534
subst 3828 3858 3952 8535 4009
mp 8487 8524 8536
subst 8483 6789 6790 8486 8537
refl 8472
law 8539
subst 8482 8472 6790 8538 8540
spec 7021 0 7041
mp 669 8542 702
mp 5294 8543 5324
= 8473 6790
+ 566 303
= 8424 8546
+ 8546 0
= 8480 8548
imp 1049 8549
imp 8547 8550
= 8441 8
+ 8441 1
= 8553 11
imp 1049 8554
imp 8552 8555
all 8556
= 8459 8
+ 8459 20
= 8559 11
imp 213 8560
imp 8558 8561
all 8562
all 8563
spec 220 8473 524
spec 8564 1 8565
spec 8557 6790 8566
spec 8551 810 8567
= 8424 0
+ 57 222
+ 57 1188
= 8571 0
spec 7162 0 7174
mp 583 8573 666
mp 3950 8574 3978
= 222 673
= 8571 1246
imp 1240 8577
imp 731 8578
= 721 0
+ 57 721
= 8581 11
imp 8580 8582
imp 714 8583
all 8584
spec 726 222 727
spec 8585 670 8586
spec 8579 673 8587
mp 1245 8588 1254
mp 8576 8589 1265
subst 8572 7159 6790 8575 8590
spec 223 222 524
subst 8569 8570 6790 8591 8592
mp 8545 8568 8593
mp 1296 8594 1423
subst 8481 7018 6790 8544 8595
subst 8481 6790 8472 8541 8596
mp 8478 8479 8597
intro 8598
mp 8440 8476 8599
+ 3611 0
= 8601 57
imp 8602 95
all 8603
imp 8604 95
= 8448 1188
imp 8606 95
all 8607
imp 8608 95
imp 6624 8609
imp 8605 8610
+ 8498 0
= 8612 57
imp 8613 95
all 8614
imp 8615 95
+ 8500 0
= 8617 1188
imp 8618 95
all 8619
imp 8620 95
imp 109 8621
imp 8616 8622
all 8623
+ 128 1
+ 8625 0
= 8626 113
imp 8627 95
all 8628
imp 8629 95
+ 8625 20
+ 8631 0
= 8632 136
imp 8633 95
all 8634
imp 8635 95
imp 109 8636
imp 8630 8637
all 8638
all 8639
spec 145 2 524
spec 8640 57 8641
spec 8624 303 8642
spec 8611 0 8643
mp 436 8644 524
mp 6624 8645 524
mp 8436 8600 8646
mp 8429 8430 8647
intro 8648
mp 6625 8423 8649
intro 8650
gen 8651
mp 438 524 8652
+ 356 8
s 8654
+ 8655 0
= 8656 8654
imp 8657 95
all 8658
imp 8659 95
+ 356 0
spec 173 8661 524
+ 8 303
+ 8663 0
= 8664 8654
imp 8665 95
all 8666
imp 8667 95
= 8656 8663
imp 8669 95
all 8670
imp 8671 95
+ 356 20
s 8673
+ 8674 0
+ 20 303
= 8675 8676
imp 8677 95
all 8678
imp 8679 95
+ 8676 0
= 8681 8
imp 8682 95
all 8683
imp 8684 95
= 8675 8
imp 8686 95
all 8687
imp 8688 95
imp 8685 8689
imp 8680 8690
+ 356 113
s 8692
+ 8693 0
= 8694 20
imp 8695 95
all 8696
imp 8697 95
= 8694 8
imp 8699 95
all 8700
imp 8701 95
imp 109 8702
imp 8698 8703
all 8704
+ 0 303
s 8661
spec 126 8707 524
spec 8705 8706 8708
spec 8691 8661 8709
+ 8707 57
= 8711 8706
spec 8670 57 524
+ 8655 57
= 8714 0
= 0 8663
= 8663 0
= 8663 1345
imp 3828 8718
imp 1343 8719
= 8676 11
imp 3828 8721
imp 40 8722
all 8723
spec 219 303 1159
spec 8724 671 8725
spec 8720 3952 8726
mp 1244 8727 1263
mp 8487 8728 8536
subst 8717 6789 6790 8486 8729
refl 8706
law 8731
subst 8716 8706 6790 8730 8732
+ 673 670
= 8734 6790
imp 3950 8735
imp 669 8736
= 8734 606
imp 3956 8738
imp 669 8739
all 8740
= 8734 243
imp 3956 8742
imp 820 8743
all 8744
all 8745
spec 1288 57 1289
spec 8746 57 8747
spec 8741 303 8748
spec 8737 0 8749
mp 669 8750 702
mp 3950 8751 3978
= 8707 673
= 8655 567
= 8714 1299
imp 732 8755
imp 8754 8756
= 8674 8
+ 8674 57
= 8759 11
imp 732 8760
imp 8758 8761
all 8762
= 8693 8
+ 8693 20
= 8765 11
imp 213 8766
imp 8764 8767
all 8768
all 8769
spec 220 8707 524
spec 8770 57 8771
spec 8763 673 8772
spec 8757 670 8773
= 8655 0
+ 57 8661
+ 57 8654
= 8777 0
= 8661 671
= 8654 0
= 8777 1246
imp 8780 8781
imp 731 8782
= 8673 0
+ 57 8673
= 8785 11
imp 8784 8786
imp 714 8787
all 8788
spec 726 8661 727
spec 8789 670 8790
spec 8783 671 8791
mp 1245 8792 1254
spec 1124 0 1144
mp 583 8794 666
mp 809 8795 864
= 356 755
+ 755 0
= 8654 8798
imp 105 8799
imp 8797 8800
= 8673 11
imp 213 8802
imp 1362 8803
all 8804
all 8805
spec 220 356 524
spec 8806 0 8807
spec 8805 810 8808
spec 8801 671 8809
mp 1342 8810 1425
mp 1244 8811 1263
subst 8780 1121 671 8796 8812
mp 8779 8793 8813
subst 8778 672 673 1243 8814
spec 223 8661 524
subst 8775 8776 673 8815 8816
mp 8753 8774 8817
mp 1245 8818 1254
subst 8715 8734 6790 8752 8819
subst 8715 6790 8706 8733 8820
mp 8712 8713 8821
intro 8822
mp 8672 8710 8823
= 28 356
imp 8825 95
all 8826
imp 8827 95
= 8681 8654
imp 8829 95
all 8830
imp 8831 95
imp 6624 8832
imp 8828 8833
= 114 356
imp 8835 95
all 8836
imp 8837 95
= 379 8654
imp 8839 95
all 8840
imp 8841 95
imp 109 8842
imp 8838 8843
all 8844
spec 145 0 524
spec 144 356 8846
spec 8845 303 8847
spec 8834 0 8848
mp 360 8849 524
mp 6624 8850 524
mp 8668 8824 8851
mp 8660 8662 8852
intro 8853
mp 6625 8423 8854
intro 8855
gen 8856
mp 440 524 8857
= 304 431
imp 8859 95
all 8860
imp 8861 95
imp 8862 95
spec 6626 2 6627
+ 57 431
s 8865
+ 8866 0
= 8867 8865
imp 8868 95
all 8869
imp 8870 95
+ 57 2
spec 173 8872 524
= 8664 8865
imp 8874 95
all 8875
imp 8876 95
= 8867 8663
imp 8878 95
all 8879
imp 8880 95
+ 57 3611
s 8882
+ 8883 0
= 8884 8676
imp 8885 95
all 8886
imp 8887 95
= 8884 8
imp 8889 95
all 8890
imp 8891 95
imp 8685 8892
imp 8888 8893
+ 57 8498
s 8895
+ 8896 0
= 8897 20
imp 8898 95
all 8899
imp 8900 95
= 8897 8
imp 8902 95
all 8903
imp 8904 95
imp 109 8905
imp 8901 8906
all 8907
s 8872
spec 126 8909 524
spec 8908 8706 8910
spec 8894 8872 8911
+ 8909 1
= 8913 8706
spec 8879 1 524
+ 8866 1
= 8916 0
= 8909 6790
= 8866 8546
= 8916 8548
imp 1049 8920
imp 8919 8921
= 8883 8
+ 8883 1
= 8924 11
imp 1049 8925
imp 8923 8926
all 8927
= 8896 8
+ 8896 20
= 8930 11
imp 213 8931
imp 8929 8932
all 8933
all 8934
spec 220 8909 524
spec 8935 1 8936
spec 8928 6790 8937
spec 8922 810 8938
= 8866 0
+ 57 8872
+ 57 8865
= 8942 0
= 8872 673
= 8865 0
= 8942 1246
imp 8945 8946
imp 731 8947
= 8882 0
+ 57 8882
= 8950 11
imp 8949 8951
imp 714 8952
all 8953
spec 726 8872 727
spec 8954 670 8955
spec 8948 673 8956
mp 1245 8957 1254
= 8865 1246
imp 8510 8959
imp 731 8960
= 3611 0
= 8882 11
imp 8962 8963
imp 714 8964
all 8965
spec 726 2 727
spec 8966 670 8967
spec 8961 671 8968
mp 1245 8969 1254
mp 8488 8970 8523
subst 8945 672 673 1243 8971
mp 8944 8958 8972
subst 8943 7159 6790 8575 8973
spec 223 8872 524
subst 8940 8941 6790 8974 8975
mp 8918 8939 8976
mp 1296 8977 1423
subst 8917 7018 6790 8544 8978
subst 8917 6790 8706 8733 8979
mp 8914 8915 8980
intro 8981
mp 8881 8912 8982
= 28 57
imp 8984 95
all 8985
imp 8986 95
= 8681 1188
imp 8988 95
all 8989
imp 8990 95
imp 6624 8991
imp 8987 8992
= 114 57
imp 8994 95
all 8995
imp 8996 95
= 379 1188
imp 8998 95
all 8999
imp 9000 95
imp 109 9001
imp 8997 9002
all 9003
spec 144 57 8846
spec 9004 303 9005
spec 8993 2 9006
mp 324 9007 524
mp 8862 9008 524
mp 8877 8983 9009
mp 8871 8873 9010
intro 9011
mp 8863 8864 9012
intro 9013
gen 9014
mp 442 524 9015
+ 563 0
= 9017 21
imp 9018 95
all 9019
imp 9020 95
= 22 563
imp 9022 95
all 9023
imp 9024 95
= 379 8
imp 9026 95
all 9027
imp 9028 95
= 11 214
imp 9030 95
all 9031
imp 9032 95
imp 9033 709
imp 9029 9034
spec 203 11 524
spec 9035 16 9036
s 563
+ 9038 0
= 9039 21
imp 9040 95
all 9041
imp 9042 95
imp 9043 95
s 957
+ 9045 0
= 9046 8
imp 9047 95
all 9048
imp 9049 95
imp 9050 95
= 11 957
imp 9052 95
all 9053
imp 9054 95
imp 9051 9055
spec 280 16 524
spec 9056 11 9057
= 283 21
imp 9059 95
all 9060
imp 9061 95
spec 173 11 524
= 283 9038
imp 9064 95
all 9065
imp 9066 95
= 530 9045
imp 9068 95
all 9069
imp 9070 95
imp 9050 534
imp 9071 9072
s 236
+ 9074 0
= 9075 20
imp 9076 95
all 9077
imp 9078 95
= 9075 8
imp 9080 95
all 9081
imp 9082 95
imp 109 9083
imp 9079 9084
all 9085
s 16
spec 126 12 524
spec 9086 9087 9088
spec 9073 11 9089
+ 12 1
= 9091 9087
spec 9065 1 524
+ 282 1
= 9094 0
= 0 9038
= 9038 0
mp 706 966 752
mp 952 9098 1165
subst 565 579 568 704 9099
spec 223 16 524
subst 9097 560 568 9100 9101
refl 9087
law 9103
subst 9096 9087 568 9102 9104
+ 568 968
+ 567 755
= 9107 567
+ 593 974
= 9109 593
imp 6107 9110
imp 669 9111
= 6108 8
+ 7124 981
= 9114 606
imp 9113 9115
imp 669 9116
all 9117
+ 7131 991
= 9119 243
imp 6115 9120
imp 820 9121
all 9122
all 9123
+ 7139 828
= 9125 243
imp 2244 9126
imp 820 9127
all 9128
all 9129
all 9130
spec 844 567 857
spec 9131 755 9132
spec 9124 57 9133
spec 9118 567 9134
spec 9112 0 9135
mp 669 9136 702
spec 1272 8 1292
mp 669 9138 702
mp 669 9139 702
mp 9108 9137 9140
= 12 568
= 282 7075
+ 7075 0
= 9094 9144
imp 1049 9145
imp 9143 9146
= 443 8
+ 443 1
= 9149 11
imp 1049 9150
imp 9148 9151
all 9152
= 9074 8
+ 9074 20
= 9155 11
imp 213 9156
imp 9154 9157
all 9158
all 9159
spec 220 12 524
spec 9160 1 9161
spec 9153 568 9162
spec 9147 968 9163
mp 9142 9164 948
mp 1048 9165 1074
subst 9095 9106 568 9141 9166
subst 9095 568 9087 9105 9167
mp 9092 9093 9168
intro 9169
mp 9067 9090 9170
mp 9043 9171 524
mp 9062 9063 9172
intro 9173
mp 9044 9058 9174
mp 9025 9037 9175
= 283 563
imp 9177 95
all 9178
imp 9179 95
imp 9180 95
imp 535 9033
spec 280 11 524
spec 9182 16 9183
= 9039 563
imp 9185 95
all 9186
imp 9187 95
spec 173 16 524
= 9039 282
imp 9190 95
all 9191
imp 9192 95
= 9046 443
imp 9194 95
all 9195
imp 9196 95
imp 534 9050
imp 9197 9198
+ 113 128
s 9200
+ 9201 0
= 9202 20
imp 9203 95
all 9204
imp 9205 95
= 9202 8
imp 9207 95
all 9208
imp 9209 95
imp 109 9210
imp 9206 9211
all 9212
spec 126 9087 524
spec 9213 12 9214
spec 9199 16 9215
+ 9087 1
= 9217 12
spec 9191 1 524
+ 9038 1
= 9220 0
= 9087 568
= 9038 7075
= 9220 9144
imp 1049 9224
imp 9223 9225
= 9045 8
+ 9045 1
= 9228 11
imp 1049 9229
imp 9227 9230
all 9231
= 9201 8
+ 9201 20
= 9234 11
imp 213 9235
imp 9233 9236
all 9237
all 9238
spec 220 9087 524
spec 9239 1 9240
spec 9232 568 9241
spec 9226 968 9242
mp 9222 9243 9102
mp 1048 9244 1074
subst 9221 9106 568 9141 9245
subst 9221 568 12 951 9246
mp 9218 9219 9247
intro 9248
mp 9193 9216 9249
mp 9180 9250 524
mp 9188 9189 9251
intro 9252
mp 9181 9184 9253
mp 9021 9176 9254
gen 9255
gen 9256
mp 19 524 9257
= 283 233
imp 9259 95
all 9260
imp 9261 95
= 6581 282
imp 9263 95
all 9264
imp 9265 95
+ 232 0
= 9267 8
imp 9268 95
all 9269
imp 9270 95
= 11 232
imp 9272 95
all 9273
imp 9274 95
= 233 0
imp 9275 9276
imp 9271 9277
spec 203 128 524
spec 9278 12 9279
s 282
+ 9281 0
= 9282 233
imp 9283 95
all 9284
imp 9285 95
imp 9286 95
s 443
+ 9288 0
= 9289 8
imp 9290 95
all 9291
imp 9292 95
imp 9293 95
= 11 443
imp 9295 95
all 9296
imp 9297 95
imp 9294 9298
spec 280 12 524
spec 9299 128 9300
+ 9155 8
+ 9302 233
s 9303
+ 9304 0
= 9305 9303
imp 9306 95
all 9307
imp 9308 95
+ 443 8
+ 9310 0
+ 9311 128
spec 173 9312 524
+ 3146 113
+ 9314 9281
+ 9315 0
= 9316 9303
imp 9317 95
all 9318
imp 9319 95
= 9305 9315
imp 9321 95
all 9322
imp 9323 95
s 3146
+ 9325 113
+ 9326 20
+ 9327 232
s 9328
+ 9329 0
+ 234 128
+ 9331 9288
= 9330 9332
imp 9333 95
all 9334
imp 9335 95
+ 9332 0
= 9337 8
imp 9338 95
all 9339
imp 9340 95
= 9330 8
imp 9342 95
all 9343
imp 9344 95
imp 9341 9345
imp 9336 9346
s 234
+ 9348 128
+ 9349 113
v n7
+ 9350 9351
s 9352
+ 9353 0
= 9354 20
imp 9355 95
all 9356
imp 9357 95
= 9354 8
imp 9359 95
all 9360
imp 9361 95
imp 109 9362
imp 9358 9363
all 9364
s 12
+ 7703 9366
s 9312
spec 126 9368 524
spec 9365 9367 9369
spec 9347 9312 9370
+ 9368 1
= 9372 9367
spec 9322 1 524
+ 9304 1
= 9375 0
+ 585 6939
+ 566 9377
+ 61 9378
= 0 9315
= 9315 0
+ 585 3351
+ 574 9382
+ 54 9383
+ 225 5208
+ 566 9385
+ 61 9386
+ 9384 9387
+ 9383 9386
= 9389 9378
+ 599 3361
+ 225 9391
+ 597 5219
+ 585 9393
+ 9392 9394
+ 599 6949
+ 585 9396
= 9395 9397
+ 54 9392
+ 61 9394
+ 9399 9400
+ 61 9397
= 9401 9402
imp 9398 9403
imp 583 9404
+ 614 6732
+ 597 9406
+ 612 5232
+ 599 9408
+ 9407 9409
= 9410 8
+ 54 9407
+ 61 9409
+ 9412 9413
= 9414 606
imp 9411 9415
imp 583 9416
all 9417
* 57 9351
+ 9419 1
+ 3521 9420
+ 790 9421
+ 612 9422
* 1 9351
+ 9424 303
+ 3891 9425
+ 626 9426
+ 614 9427
+ 9423 9428
= 9429 8
+ 54 9423
+ 61 9428
+ 9431 9432
= 9433 243
imp 9430 9434
imp 611 9435
all 9436
all 9437
v n8
* 57 9439
+ 9440 1
+ 9419 9441
+ 3521 9442
+ 626 9443
+ 9444 113
= 9445 8
+ 54 9444
+ 9447 631
= 9448 243
imp 9446 9449
imp 611 9450
all 9451
all 9452
all 9453
spec 647 9383 660
spec 9454 9386 9455
spec 9438 57 9456
spec 9418 9378 9457
spec 9405 0 9458
mp 583 9459 666
+ 9382 9385
= 9461 9377
+ 9391 9393
= 9463 9396
+ 54 9391
+ 61 9393
+ 9465 9466
+ 61 9396
= 9467 9468
imp 9464 9469
imp 583 9470
+ 9406 9408
= 9472 8
+ 54 9406
+ 61 9408
+ 9474 9475
= 9476 606
imp 9473 9477
imp 583 9478
all 9479
+ 9422 9427
= 9481 8
+ 54 9422
+ 61 9427
+ 9483 9484
= 9485 243
imp 9482 9486
imp 611 9487
all 9488
all 9489
+ 9443 113
= 9491 8
+ 54 9443
+ 9493 631
= 9494 243
imp 9492 9495
imp 611 9496
all 9497
all 9498
all 9499
spec 647 9382 660
spec 9500 9385 9501
spec 9490 57 9502
spec 9480 9377 9503
spec 9471 8 9504
mp 583 9505 666
= 6715 6939
= 6723 6949
= 6726 6952
imp 9508 9509
imp 669 9510
+ 6732 5232
= 9512 8
+ 6735 5235
= 9514 606
imp 9513 9515
imp 669 9516
all 9517
+ 9421 9426
= 9519 8
+ 61 9421
+ 54 9426
+ 9521 9522
= 9523 243
imp 9520 9524
imp 820 9525
all 9526
all 9527
+ 9442 113
= 9529 8
+ 61 9442
+ 9531 828
= 9532 243
imp 9530 9533
imp 820 9534
all 9535
all 9536
all 9537
spec 844 3351 857
spec 9538 5208 9539
spec 9528 57 9540
spec 9518 6939 9541
spec 9511 20 9542
mp 669 9543 702
= 6758 6938
= 6765 6948
= 6767 6995
imp 9546 9547
imp 669 9548
+ 3522 5231
= 9550 8
+ 6773 5279
= 9552 606
imp 9551 9553
imp 669 9554
all 9555
+ 9420 9425
= 9557 8
+ 61 9420
+ 54 9425
+ 9559 9560
= 9561 243
imp 9558 9562
imp 820 9563
all 9564
all 9565
+ 9441 113
= 9567 8
+ 61 9441
+ 9569 828
= 9570 243
imp 9568 9571
imp 820 9572
all 9573
all 9574
all 9575
spec 844 615 857
spec 9576 4232 9577
spec 9566 57 9578
spec 9556 6938 9579
spec 9549 113 9580
mp 669 9581 702
spec 6793 128 6806
mp 669 9583 702
mp 6788 9584 6809
mp 9545 9582 9585
mp 9507 9544 9586
mp 9462 9506 9587
mp 9390 9460 9588
= 9366 9387
= 7703 9384
+ 574 9392
= 9314 9592
= 9281 0
+ 9592 0
= 9315 9595
imp 9594 9596
imp 9593 9597
= 9331 8
= 9288 0
= 9332 11
imp 9600 9601
imp 9599 9602
all 9603
+ 9351 232
+ 9605 233
= 9606 8
+ 9606 20
= 9608 11
imp 213 9609
imp 9607 9610
all 9611
all 9612
spec 220 7703 524
spec 9613 9366 9614
spec 9604 9384 9615
spec 9598 9387 9616
= 9314 0
+ 225 3351
+ 574 9619
+ 54 9620
+ 585 4041
+ 574 9622
+ 54 9623
+ 9621 9624
+ 9620 9623
= 9626 9383
+ 597 3361
+ 225 9628
+ 599 4050
+ 225 9630
+ 9629 9631
= 9632 9392
+ 54 9629
+ 54 9631
+ 9634 9635
= 9636 9399
imp 9633 9637
imp 809 9638
+ 612 6732
+ 597 9640
+ 614 6344
+ 597 9642
+ 9641 9643
= 9644 8
+ 54 9641
+ 54 9643
+ 9646 9647
= 9648 983
imp 9645 9649
imp 809 9650
all 9651
+ 626 9421
+ 612 9653
+ 9424 1
+ 3891 9655
+ 790 9656
+ 612 9657
+ 9654 9658
= 9659 8
+ 54 9654
+ 54 9658
+ 9661 9662
= 9663 243
imp 9660 9664
imp 988 9665
all 9666
all 9667
+ 3891 9442
+ 626 9669
+ 9670 113
= 9671 8
+ 54 9670
+ 9673 828
= 9674 243
imp 9672 9675
imp 988 9676
all 9677
all 9678
all 9679
spec 1012 9620 1013
spec 9680 9623 9681
spec 9668 1 9682
spec 9652 9383 9683
spec 9639 0 9684
mp 809 9685 864
+ 9619 9622
= 9687 9382
+ 9628 9630
= 9689 9391
+ 54 9628
+ 54 9630
+ 9691 9692
= 9693 9465
imp 9690 9694
imp 809 9695
+ 9640 9642
= 9697 8
+ 54 9640
+ 54 9642
+ 9699 9700
= 9701 983
imp 9698 9702
imp 809 9703
all 9704
+ 9653 9657
= 9706 8
+ 54 9653
+ 54 9657
+ 9708 9709
= 9710 243
imp 9707 9711
imp 988 9712
all 9713
all 9714
+ 9669 113
= 9716 8
+ 54 9669
+ 9718 828
= 9719 243
imp 9717 9720
imp 988 9721
all 9722
all 9723
all 9724
spec 1012 9619 1013
spec 9725 9622 9726
spec 9715 1 9727
spec 9705 9382 9728
spec 9696 8 9729
mp 809 9730 864
+ 3351 4041
= 9732 3351
+ 3361 4050
= 9734 3361
+ 3364 4128
= 9736 6725
imp 9735 9737
imp 583 9738
+ 6732 6344
= 9740 8
+ 54 6732
+ 9742 7305
= 9743 606
imp 9741 9744
imp 583 9745
all 9746
+ 9421 9656
= 9748 8
+ 54 9421
+ 61 9656
+ 9750 9751
= 9752 243
imp 9749 9753
imp 611 9754
all 9755
all 9756
+ 54 9442
+ 9758 631
= 9759 243
imp 9530 9760
imp 611 9761
all 9762
all 9763
all 9764
spec 647 3351 660
spec 9765 4041 9766
spec 9757 57 9767
spec 9747 3351 9768
spec 9739 20 9769
mp 583 9770 666
= 780 615
= 3548 791
+ 3416 4083
= 9774 3416
imp 9773 9775
imp 669 9776
+ 3522 5911
= 9778 8
+ 6773 6384
= 9780 606
imp 9779 9781
imp 669 9782
all 9783
+ 9420 9655
= 9785 8
+ 54 9655
+ 9559 9787
= 9788 243
imp 9786 9789
imp 820 9790
all 9791
all 9792
spec 9576 779 9577
spec 9793 57 9794
spec 9784 615 9795
spec 9777 113 9796
mp 669 9797 702
spec 814 128 861
mp 669 9799 702
mp 809 9800 864
mp 9772 9798 9801
mp 9733 9771 9802
mp 9688 9731 9803
mp 9627 9686 9804
= 20 9624
= 236 9621
+ 574 9629
= 3146 9808
+ 9808 0
= 9314 9810
imp 1154 9811
imp 9809 9812
= 234 8
= 9331 11
imp 4703 9815
imp 9814 9816
all 9817
= 9605 8
+ 9605 20
= 9820 11
imp 213 9821
imp 9819 9822
all 9823
all 9824
spec 220 236 524
spec 9825 20 9826
spec 9818 9621 9827
spec 9813 9624 9828
= 3146 0
+ 225 3498
+ 574 9831
+ 54 9832
+ 225 3499
+ 574 9834
+ 54 9835
+ 9833 9836
+ 9832 9835
= 9838 9620
+ 597 3509
+ 225 9840
+ 597 3510
+ 225 9842
+ 9841 9843
= 9844 9629
+ 54 9841
+ 54 9843
+ 9846 9847
= 9848 9634
imp 9845 9849
imp 809 9850
+ 612 3523
+ 597 9852
+ 612 6862
+ 597 9854
+ 9853 9855
= 9856 8
+ 54 9853
+ 54 9855
+ 9858 9859
= 9860 983
imp 9857 9861
imp 809 9862
all 9863
+ 3891 9420
+ 626 9865
+ 612 9866
+ 3521 9655
+ 626 9868
+ 612 9869
+ 9867 9870
= 9871 8
+ 54 9867
+ 54 9870
+ 9873 9874
= 9875 243
imp 9872 9876
imp 988 9877
all 9878
all 9879
+ 9424 9441
+ 3891 9881
+ 626 9882
+ 9883 113
= 9884 8
+ 54 9883
+ 9886 828
= 9887 243
imp 9885 9888
imp 988 9889
all 9890
all 9891
all 9892
spec 1012 9832 1013
spec 9893 9835 9894
spec 9880 1 9895
spec 9864 9620 9896
spec 9851 0 9897
mp 809 9898 864
+ 9831 9834
= 9900 9619
+ 9840 9842
= 9902 9628
+ 54 9840
+ 54 9842
+ 9904 9905
= 9906 9691
imp 9903 9907
imp 809 9908
+ 9852 9854
= 9910 8
+ 54 9852
+ 54 9854
+ 9912 9913
= 9914 983
imp 9911 9915
imp 809 9916
all 9917
+ 9866 9869
= 9919 8
+ 54 9866
+ 54 9869
+ 9921 9922
= 9923 243
imp 9920 9924
imp 988 9925
all 9926
all 9927
+ 9882 113
= 9929 8
+ 54 9882
+ 9931 828
= 9932 243
imp 9930 9933
imp 988 9934
all 9935
all 9936
all 9937
spec 1012 9831 1013
spec 9938 9834 9939
spec 9928 1 9940
spec 9918 9619 9941
spec 9909 8 9942
mp 809 9943 864
= 3500 3351
= 3511 3361
= 3515 3364
imp 9946 9947
imp 809 9948
+ 3523 6862
= 9950 8
+ 3526 6865
= 9952 983
imp 9951 9953
imp 809 9954
all 9955
+ 9865 9868
= 9957 8
+ 54 9865
+ 54 9868
+ 9959 9960
= 9961 243
imp 9958 9962
imp 988 9963
all 9964
all 9965
+ 9881 113
= 9967 8
+ 54 9881
+ 9969 828
= 9970 243
imp 9968 9971
imp 988 9972
all 9973
all 9974
all 9975
spec 1012 3498 1013
spec 9976 3499 9977
spec 9966 1 9978
spec 9956 3351 9979
spec 9949 20 9980
mp 809 9981 864
= 3550 3416
imp 9773 9983
imp 583 9984
+ 3558 6892
= 9986 606
imp 9779 9987
imp 583 9988
all 9989
+ 54 9420
+ 61 9655
+ 9991 9992
= 9993 243
imp 9786 9994
imp 611 9995
all 9996
all 9997
+ 54 9441
+ 9999 631
= 10000 243
imp 9568 10001
imp 611 10002
all 10003
all 10004
all 10005
spec 647 615 660
spec 10006 779 10007
spec 9998 57 10008
spec 9990 615 10009
spec 9985 113 10010
mp 583 10011 666
mp 9772 10012 9801
mp 9945 9982 10013
mp 9901 9944 10014
mp 9839 9899 10015
= 113 9836
= 128 9833
+ 574 9841
= 233 10019
+ 10019 0
= 3146 10021
imp 4703 10022
imp 10020 10023
= 232 8
= 234 11
imp 9276 10026
imp 10025 10027
all 10028
= 9351 8
+ 9351 20
= 10031 11
imp 213 10032
imp 10030 10033
all 10034
all 10035
spec 220 128 524
spec 10036 113 10037
spec 10029 9833 10038
spec 10024 9836 10039
= 0 10019
= 10019 0
+ 1 128
spec 6 128 524
+ 1 9832
+ 1 9841
= 10046 5
= 9841 0
+ 1 9831
+ 1 9840
= 10050 5
= 9840 0
+ 1 3498
+ 1 3509
= 10054 5
= 3509 0
+ 1 615
+ 1 791
= 10058 5
= 791 0
add0 128
law 10061
= 791 2
spec 62 128 524
refl 615
law 10065
subst 10063 614 128 10064 10066
subst 10060 8625 128 10062 10067
refl 10057
law 10069
subst 10059 615 128 10068 10070
+ 0 791
= 3509 10072
spec 55 113 524
refl 3498
law 10075
subst 10073 597 1 10074 10076
subst 10056 10057 10043 10071 10077
subst 10056 10043 128 10044 10078
refl 10053
law 10080
subst 10055 3498 128 10079 10081
+ 0 3509
= 9840 10083
refl 9831
law 10085
subst 10084 225 1 3653 10086
subst 10052 10053 10043 10082 10087
subst 10052 10043 128 10044 10088
refl 10049
law 10090
subst 10051 9831 128 10089 10091
+ 0 9840
= 9841 10093
refl 9832
law 10095
subst 10094 574 1 926 10096
subst 10048 10049 10043 10092 10097
subst 10048 10043 128 10044 10098
refl 10045
law 10100
subst 10047 9832 128 10099 10101
+ 0 9841
= 10019 10103
refl 9833
law 10105
subst 10104 54 1 906 10106
subst 10042 10045 10043 10102 10107
subst 10042 10043 128 10044 10108
subst 10041 9833 128 10109 10106
mp 10018 10040 10110
+ 574 9843
= 0 10112
= 10112 0
spec 6 113 524
+ 1 9835
+ 1 9843
= 10117 5
= 9843 0
+ 1 9834
+ 1 9842
= 10121 5
= 9842 0
+ 1 3499
+ 1 3510
= 10125 5
= 3510 0
add0 113
law 10128
+ 113 779
+ 128 1104
= 10131 129
= 1104 0
= 1104 2
spec 55 128 524
refl 779
law 10136
subst 10134 612 1 10135 10137
subst 10133 808 1 924 10138
refl 10130
law 10140
subst 10132 779 1 10139 10141
+ 0 1104
= 3510 10143
spec 62 113 524
refl 3499
law 10146
subst 10144 599 113 10145 10147
subst 10127 10130 8498 10142 10148
subst 10127 8498 113 10129 10149
refl 10124
law 10151
subst 10126 3499 113 10150 10152
+ 0 3510
= 9842 10154
refl 9834
law 10156
subst 10155 225 1 3653 10157
subst 10123 10124 826 10153 10158
subst 10123 826 113 10115 10159
refl 10120
law 10161
subst 10122 9834 113 10160 10162
+ 0 9842
= 9843 10164
refl 9835
law 10166
subst 10165 574 1 926 10167
subst 10119 10120 826 10163 10168
subst 10119 826 113 10115 10169
refl 10116
law 10171
subst 10118 9835 113 10170 10172
+ 0 9843
= 10112 10174
refl 9836
law 10176
subst 10175 54 1 906 10177
subst 10114 10116 826 10173 10178
subst 10114 826 113 10115 10179
subst 10113 9836 113 10180 10177
mp 10017 10111 10181
subst 9830 9837 9621 10016 10182
mp 9807 9829 10183
+ 574 9631
= 0 10185
= 10185 0
+ 1 9623
+ 1 9631
= 10189 5
= 9631 0
+ 1 9622
+ 1 9630
= 10193 5
= 9630 0
+ 20 4041
+ 113 4050
= 10197 114
= 4050 0
+ 1 779
+ 1 1104
= 10201 5
refl 10200
law 10203
subst 10202 779 1 10139 10204
= 4050 10143
refl 4041
law 10207
subst 10206 597 1 10074 10208
subst 10199 10200 808 10205 10209
subst 10199 808 1 924 10210
refl 10196
law 10212
subst 10198 4041 1 10211 10213
+ 0 4050
= 9630 10215
refl 9622
law 10217
subst 10216 585 20 3615 10218
subst 10195 10196 3611 10214 10219
subst 10195 3611 20 3613 10220
refl 10192
law 10222
subst 10194 9622 20 10221 10223
+ 0 9630
= 9631 10225
refl 9623
law 10227
subst 10226 574 1 926 10228
subst 10191 10192 3602 10224 10229
subst 10191 3602 20 3603 10230
refl 10188
law 10232
subst 10190 9623 20 10231 10233
+ 0 9631
= 10185 10235
refl 9624
law 10237
subst 10236 54 1 906 10238
subst 10187 10188 3602 10234 10239
subst 10187 3602 20 3603 10240
subst 10186 9624 20 10241 10238
mp 9806 10184 10242
subst 9618 9625 9384 9805 10243
mp 9591 9617 10244
+ 57 12
+ 57 282
= 10247 0
+ 225 2984
+ 574 10249
+ 54 10250
+ 566 10249
+ 61 10252
+ 10251 10253
+ 10250 10252
= 10255 9386
+ 597 2997
+ 225 10257
+ 585 10257
+ 10258 10259
= 10260 9394
+ 54 10258
+ 61 10259
+ 10262 10263
= 10264 9400
imp 10261 10265
imp 583 10266
+ 612 3893
+ 597 10268
+ 599 10268
+ 10269 10270
= 10271 8
+ 54 10269
+ 61 10270
+ 10273 10274
= 10275 606
imp 10272 10276
imp 583 10277
all 10278
+ 9424 57
+ 3891 10280
+ 626 10281
+ 612 10282
+ 614 10282
+ 10283 10284
= 10285 8
+ 54 10283
+ 61 10284
+ 10287 10288
= 10289 243
imp 10286 10290
imp 611 10291
all 10292
all 10293
* 1 9439
+ 10295 57
+ 9424 10296
+ 3891 10297
+ 626 10298
+ 10299 113
= 10300 8
+ 54 10299
+ 10302 631
= 10303 243
imp 10301 10304
imp 611 10305
all 10306
all 10307
all 10308
spec 647 10250 660
spec 10309 10252 10310
spec 10294 57 10311
spec 10279 9386 10312
spec 10267 0 10313
mp 583 10314 666
+ 10249 10249
= 10316 9385
+ 10257 10257
= 10318 9393
+ 54 10257
+ 61 10257
+ 10320 10321
= 10322 9466
imp 10319 10323
imp 583 10324
+ 10268 10268
= 10326 8
+ 54 10268
+ 61 10268
+ 10328 10329
= 10330 606
imp 10327 10331
imp 583 10332
all 10333
+ 10282 10282
= 10335 8
+ 54 10282
+ 61 10282
+ 10337 10338
= 10339 243
imp 10336 10340
imp 611 10341
all 10342
all 10343
+ 10298 113
= 10345 8
+ 54 10298
+ 10347 631
= 10348 243
imp 10346 10349
imp 611 10350
all 10351
all 10352
all 10353
spec 647 10249 660
spec 10354 10249 10355
spec 10344 57 10356
spec 10334 9385 10357
spec 10325 8 10358
mp 583 10359 666
= 3874 5208
= 3882 5219
= 3885 5223
imp 10362 10363
imp 809 10364
+ 3893 3893
= 10366 8
+ 3896 3896
= 10368 983
imp 10367 10369
imp 809 10370
all 10371
+ 10281 10281
= 10373 8
+ 54 10281
+ 10375 10375
= 10376 243
imp 10374 10377
imp 988 10378
all 10379
all 10380
+ 10297 113
= 10382 8
+ 54 10297
+ 10384 828
= 10385 243
imp 10383 10386
imp 988 10387
all 10388
all 10389
all 10390
spec 1012 2984 1013
spec 10391 2984 10392
spec 10381 1 10393
spec 10372 5208 10394
spec 10365 20 10395
mp 809 10396 864
= 3919 4232
= 3926 4245
= 3928 5269
imp 10399 10400
imp 809 10401
+ 3892 3892
= 10403 8
+ 3936 3936
= 10405 983
imp 10404 10406
imp 809 10407
all 10408
+ 10280 10280
= 10410 8
+ 54 10280
+ 10412 10412
= 10413 243
imp 10411 10414
imp 988 10415
all 10416
all 10417
+ 10296 113
= 10419 8
+ 54 10296
+ 10421 828
= 10422 243
imp 10420 10423
imp 988 10424
all 10425
all 10426
all 10427
spec 1012 613 1013
spec 10428 613 10429
spec 10418 1 10430
spec 10409 4232 10431
spec 10402 113 10432
mp 809 10433 864
spec 3955 128 3968
mp 809 10435 864
mp 3950 10436 3978
mp 10398 10434 10437
mp 10361 10397 10438
mp 10317 10360 10439
mp 10256 10315 10440
= 12 10253
= 57 10251
+ 574 10258
= 57 10444
+ 10444 0
= 10247 10446
imp 570 10447
imp 10445 10448
= 443 0
+ 57 443
= 10451 11
imp 10450 10452
imp 714 10453
all 10454
spec 726 12 727
spec 10455 10251 10456
spec 10449 10253 10457
= 57 10250
spec 735 10250 737
= 57 10249
spec 741 10249 747
= 57 2984
spec 4000 2984 4001
= 57 613
= 57 3845
imp 732 10466
+ 626 0
= 8 10468
imp 105 10469
all 10470
spec 230 113 524
spec 10471 57 10472
spec 10467 613 10473
= 57 10468
imp 732 10475
+ 3891 0
= 8 10477
imp 105 10478
all 10479
spec 230 128 524
spec 10480 57 10481
spec 10476 57 10482
mp 739 10483 750
mp 10465 10474 10484
mp 10463 10464 10485
mp 10461 10462 10486
mp 10459 10460 10487
mp 10443 10458 10488
+ 225 4041
+ 566 10490
+ 61 10491
+ 10251 10492
+ 10250 10491
= 10494 10252
+ 597 4050
+ 585 10496
+ 10258 10497
= 10498 10259
+ 61 10497
+ 10262 10500
= 10501 10263
imp 10499 10502
imp 583 10503
+ 612 6344
+ 599 10505
+ 10269 10506
= 10507 8
+ 61 10506
+ 10273 10509
= 10510 606
imp 10508 10511
imp 583 10512
all 10513
+ 626 9656
+ 614 10515
+ 10283 10516
= 10517 8
+ 61 10516
+ 10287 10519
= 10520 243
imp 10518 10521
imp 611 10522
all 10523
all 10524
spec 10309 10491 10310
spec 10525 57 10526
spec 10514 10252 10527
spec 10504 0 10528
mp 583 10529 666
+ 10249 10490
= 10531 10249
+ 10257 10496
= 10533 10257
+ 61 10496
+ 10320 10535
= 10536 10321
imp 10534 10537
imp 583 10538
+ 10268 10505
= 10540 8
+ 61 10505
+ 10328 10542
= 10543 606
imp 10541 10544
imp 583 10545
all 10546
+ 10282 10515
= 10548 8
+ 61 10515
+ 10337 10550
= 10551 243
imp 10549 10552
imp 611 10553
all 10554
all 10555
spec 10354 10490 10355
spec 10556 57 10557
spec 10547 10249 10558
spec 10539 8 10559
mp 583 10560 666
= 4042 2984
= 4051 2997
+ 3884 6081
= 10564 3884
imp 10563 10565
imp 809 10566
+ 3893 6344
= 10568 8
+ 54 6344
+ 3896 10570
= 10571 983
imp 10569 10572
imp 809 10573
all 10574
+ 10281 9656
= 10576 8
+ 54 9656
+ 10375 10578
= 10579 243
imp 10577 10580
imp 988 10581
all 10582
all 10583
spec 10391 4041 10392
spec 10584 1 10585
spec 10575 2984 10586
spec 10567 20 10587
mp 809 10588 864
= 989 613
= 4081 627
= 4084 630
imp 10591 10592
imp 809 10593
+ 3892 5911
= 10595 8
+ 3936 6384
= 10597 983
imp 10596 10598
imp 809 10599
all 10600
+ 10280 9655
= 10602 8
+ 10412 9787
= 10604 243
imp 10603 10605
imp 988 10606
all 10607
all 10608
spec 10428 779 10429
spec 10609 1 10610
spec 10601 613 10611
spec 10594 113 10612
mp 809 10613 864
spec 1023 128 1043
mp 809 10615 864
mp 669 10616 702
mp 10590 10614 10617
mp 10562 10589 10618
mp 10532 10561 10619
mp 10495 10530 10620
= 11 10492
= 572 10446
imp 709 10623
imp 10445 10624
spec 720 10251 728
spec 10625 10492 10626
mp 10443 10627 10488
+ 54 10491
+ 574 10490
+ 61 10630
+ 10629 10631
+ 10491 10630
= 10633 10491
+ 225 10496
+ 10497 10635
= 10636 10497
+ 54 10497
+ 61 10635
+ 10638 10639
= 10640 10500
imp 10637 10641
imp 583 10642
+ 597 10505
+ 10506 10644
= 10645 8
+ 54 10506
+ 61 10644
+ 10647 10648
= 10649 606
imp 10646 10650
imp 583 10651
all 10652
+ 612 10515
+ 10516 10654
= 10655 8
+ 54 10516
+ 61 10654
+ 10657 10658
= 10659 243
imp 10656 10660
imp 611 10661
all 10662
all 10663
+ 10295 1
+ 9424 10665
+ 3891 10666
+ 790 10667
+ 10668 113
= 10669 8
+ 54 10668
+ 10671 631
= 10672 243
imp 10670 10673
imp 611 10674
all 10675
all 10676
all 10677
spec 647 10491 660
spec 10678 10630 10679
spec 10664 57 10680
spec 10653 10491 10681
spec 10643 0 10682
mp 583 10683 666
+ 10490 10490
= 10685 10490
+ 10496 10496
= 10687 10496
+ 54 10496
+ 10535 10689
= 10690 10535
imp 10688 10691
imp 669 10692
+ 10505 10505
= 10694 8
+ 54 10505
+ 10542 10696
= 10697 606
imp 10695 10698
imp 669 10699
all 10700
+ 10515 10515
= 10702 8
+ 54 10515
+ 10550 10704
= 10705 243
imp 10703 10706
imp 820 10707
all 10708
all 10709
+ 10667 113
= 10711 8
+ 61 10667
+ 10713 828
= 10714 243
imp 10712 10715
imp 820 10716
all 10717
all 10718
all 10719
spec 844 10490 857
spec 10720 10490 10721
spec 10710 57 10722
spec 10701 10490 10723
spec 10693 8 10724
mp 669 10725 702
+ 4041 4041
= 10727 4041
+ 4050 4050
= 10729 4050
+ 6081 6081
= 10731 6081
imp 10730 10732
imp 809 10733
+ 6344 6344
= 10735 8
+ 10570 10570
= 10737 983
imp 10736 10738
imp 809 10739
all 10740
+ 9656 9656
= 10742 8
+ 10578 10578
= 10744 243
imp 10743 10745
imp 988 10746
all 10747
all 10748
+ 10666 113
= 10750 8
+ 54 10666
+ 10752 828
= 10753 243
imp 10751 10754
imp 988 10755
all 10756
all 10757
all 10758
spec 1012 4041 1013
spec 10759 4041 10760
spec 10749 1 10761
spec 10741 4041 10762
spec 10734 20 10763
mp 809 10764 864
= 6369 779
= 6376 1104
+ 4083 4083
= 10768 4083
imp 10767 10769
imp 809 10770
+ 5911 5911
= 10772 8
+ 6384 6384
= 10774 983
imp 10773 10775
imp 809 10776
all 10777
+ 9655 9655
= 10779 8
+ 9787 9787
= 10781 243
imp 10780 10782
imp 988 10783
all 10784
all 10785
+ 10665 113
= 10787 8
+ 54 10665
+ 10789 828
= 10790 243
imp 10788 10791
imp 988 10792
all 10793
all 10794
all 10795
spec 1012 779 1013
spec 10796 779 10797
spec 10786 1 10798
spec 10778 779 10799
spec 10771 113 10800
mp 809 10801 864
spec 6401 128 6421
mp 809 10803 864
mp 809 10804 864
mp 10766 10802 10805
mp 10728 10765 10806
mp 10686 10726 10807
mp 10634 10684 10808
= 0 10631
= 8 10629
+ 574 10497
= 20 10812
+ 10812 0
= 21 10814
imp 105 10815
imp 10813 10816
spec 218 10629 882
spec 10817 10631 10818
= 0 10812
= 10812 0
+ 1 10491
+ 1 10497
= 10823 5
= 10497 0
+ 8 10490
+ 20 10496
= 10827 28
= 10496 0
+ 1 4041
+ 1 4050
= 10831 5
refl 10830
law 10833
subst 10832 4041 1 10211 10834
= 10496 10215
refl 10490
law 10837
subst 10836 225 1 3653 10838
subst 10829 10830 808 10835 10839
subst 10829 808 1 924 10840
refl 10826
law 10842
subst 10828 10490 1 10841 10843
+ 0 10496
= 10497 10845
refl 10491
law 10847
subst 10846 566 8 896 10848
subst 10825 10826 431 10844 10849
subst 10825 431 8 894 10850
refl 10822
law 10852
subst 10824 10491 8 10851 10853
+ 0 10497
= 10812 10855
refl 10629
law 10857
subst 10856 54 1 906 10858
subst 10821 10822 887 10854 10859
subst 10821 887 8 888 10860
subst 10820 10629 8 10861 10858
mp 10811 10819 10862
+ 566 10635
= 0 10864
= 10864 0
+ 0 10630
+ 8 10635
= 10868 11
= 10635 0
+ 1 10490
+ 1 10496
= 10872 5
refl 10871
law 10874
subst 10873 10490 1 10841 10875
= 10635 10845
refl 10630
law 10878
subst 10877 574 1 926 10879
subst 10870 10871 808 10876 10880
subst 10870 808 1 924 10881
refl 10867
law 10883
subst 10869 10630 1 10882 10884
+ 0 10635
= 10864 10886
refl 10631
law 10888
subst 10887 61 0 936 10889
subst 10866 10867 2 10885 10890
subst 10866 2 0 918 10891
subst 10865 10631 0 10892 10889
mp 10810 10863 10893
subst 709 10632 10492 10809 10894
mp 10622 10628 10895
subst 573 10493 10253 10621 10896
subst 570 571 10253 10897 947
mp 10442 10489 10898
subst 10248 10254 9387 10441 10899
spec 223 12 524
subst 9594 10246 9387 10900 10901
mp 9590 10245 10902
subst 9381 9388 9379 9589 10903
refl 9367
law 10905
subst 9380 9367 9379 10904 10906
+ 54 10630
+ 9379 10908
+ 9378 10630
= 10910 9378
+ 9397 10635
= 10912 9397
+ 54 10635
+ 9402 10914
= 10915 9402
imp 10913 10916
imp 669 10917
+ 614 6960
+ 599 10919
+ 10920 10644
= 10921 8
+ 61 10920
+ 54 10644
+ 10923 10924
= 10925 606
imp 10922 10926
imp 669 10927
all 10928
+ 9419 303
+ 3521 10930
+ 790 10931
+ 614 10932
+ 10933 10654
= 10934 8
+ 61 10933
+ 54 10654
+ 10936 10937
= 10938 243
imp 10935 10939
imp 820 10940
all 10941
all 10942
+ 9440 303
+ 9419 10944
+ 3521 10945
+ 790 10946
+ 10947 113
= 10948 8
+ 61 10947
+ 10950 828
= 10951 243
imp 10949 10952
imp 820 10953
all 10954
all 10955
all 10956
spec 844 9378 857
spec 10957 10630 10958
spec 10943 57 10959
spec 10929 9378 10960
spec 10918 0 10961
mp 669 10962 702
+ 9377 10490
= 10964 9377
+ 9396 10496
= 10966 9396
+ 9468 10689
= 10968 9468
imp 10967 10969
imp 669 10970
+ 10919 10505
= 10972 8
+ 61 10919
+ 10974 10696
= 10975 606
imp 10973 10976
imp 669 10977
all 10978
+ 10932 10515
= 10980 8
+ 61 10932
+ 10982 10704
= 10983 243
imp 10981 10984
imp 820 10985
all 10986
all 10987
+ 10946 113
= 10989 8
+ 61 10946
+ 10991 828
= 10992 243
imp 10990 10993
imp 820 10994
all 10995
all 10996
all 10997
spec 844 9377 857
spec 10998 10490 10999
spec 10988 57 11000
spec 10979 9377 11001
spec 10971 8 11002
mp 669 11003 702
= 6940 6939
= 6950 6949
= 6953 6952
imp 11006 11007
imp 669 11008
+ 6960 6344
= 11010 8
+ 6963 10570
= 11012 606
imp 11011 11013
imp 669 11014
all 11015
+ 10931 9656
= 11017 8
+ 61 10931
+ 11019 10578
= 11020 243
imp 11018 11021
imp 820 11022
all 11023
all 11024
+ 10945 113
= 11026 8
+ 61 10945
+ 11028 828
= 11029 243
imp 11027 11030
imp 820 11031
all 11032
all 11033
all 11034
spec 844 6939 857
spec 11035 4041 11036
spec 11025 57 11037
spec 11016 6939 11038
spec 11009 20 11039
mp 669 11040 702
= 6985 6938
= 6993 6948
= 6996 6995
imp 11043 11044
imp 669 11045
+ 6959 5911
= 11047 8
+ 7004 6384
= 11049 606
imp 11048 11050
imp 669 11051
all 11052
+ 10930 9655
= 11054 8
+ 61 10930
+ 11056 9787
= 11057 243
imp 11055 11058
imp 820 11059
all 11060
all 11061
+ 10944 113
= 11063 8
+ 61 10944
+ 11065 828
= 11066 243
imp 11064 11067
imp 820 11068
all 11069
all 11070
all 11071
spec 844 6938 857
spec 11072 779 11073
spec 11062 57 11074
spec 11053 6938 11075
spec 11046 113 11076
mp 669 11077 702
spec 7021 128 7041
mp 669 11079 702
mp 5294 11080 5324
mp 11042 11078 11081
mp 11005 11041 11082
mp 10965 11004 11083
mp 10911 10963 11084
= 1 10908
= 9368 9379
+ 566 9397
= 9304 11088
+ 11088 0
= 9375 11090
imp 1049 11091
imp 11089 11092
= 9329 8
+ 9329 1
= 11095 11
imp 1049 11096
imp 11094 11097
all 11098
= 9353 8
+ 9353 20
= 11101 11
imp 213 11102
imp 11100 11103
all 11104
all 11105
spec 220 9368 524
spec 11106 1 11107
spec 11099 9379 11108
spec 11093 10908 11109
= 9304 0
+ 57 9312
+ 57 9303
= 11113 0
+ 585 7088
+ 566 11115
+ 61 11116
+ 10251 11117
+ 10250 11116
= 11119 9378
+ 599 7097
+ 585 11121
+ 10258 11122
= 11123 9397
+ 61 11122
+ 10262 11125
= 11126 9402
imp 11124 11127
imp 583 11128
+ 790 6088
+ 614 11130
+ 599 11131
+ 10269 11132
= 11133 8
+ 61 11132
+ 10273 11135
= 11136 606
imp 11134 11137
imp 583 11138
all 11139
+ 9419 57
+ 3521 11141
+ 790 11142
+ 614 11143
+ 10283 11144
= 11145 8
+ 61 11144
+ 10287 11147
= 11148 243
imp 11146 11149
imp 611 11150
all 11151
all 11152
spec 10309 11116 10310
spec 11153 57 11154
spec 11140 9378 11155
spec 11129 0 11156
mp 583 11157 666
+ 10249 11115
= 11159 9377
+ 10257 11121
= 11161 9396
+ 61 11121
+ 10320 11163
= 11164 9468
imp 11162 11165
imp 583 11166
+ 10268 11131
= 11168 8
+ 61 11131
+ 10328 11170
= 11171 606
imp 11169 11172
imp 583 11173
all 11174
+ 10282 11143
= 11176 8
+ 61 11143
+ 10337 11178
= 11179 243
imp 11177 11180
imp 611 11181
all 11182
all 11183
spec 10354 11115 10355
spec 11184 57 11185
spec 11175 9377 11186
spec 11167 8 11187
mp 583 11188 666
= 7089 6939
= 7098 6949
= 7101 6952
imp 11191 11192
imp 583 11193
+ 3893 11130
= 11195 8
+ 61 11130
+ 3896 11197
= 11198 606
imp 11196 11199
imp 583 11200
all 11201
+ 10281 11142
= 11203 8
+ 61 11142
+ 10375 11205
= 11206 243
imp 11204 11207
imp 611 11208
all 11209
all 11210
+ 10384 631
= 11212 243
imp 10383 11213
imp 611 11214
all 11215
all 11216
all 11217
spec 647 2984 660
spec 11218 7088 11219
spec 11211 57 11220
spec 11202 6939 11221
spec 11194 20 11222
mp 583 11223 666
= 7129 6938
= 7137 6948
= 7140 6995
imp 11226 11227
imp 583 11228
+ 3892 6088
= 11230 8
+ 61 6088
+ 3936 11232
= 11233 606
imp 11231 11234
imp 583 11235
all 11236
+ 10280 11141
= 11238 8
+ 61 11141
+ 10412 11240
= 11241 243
imp 11239 11242
imp 611 11243
all 11244
all 11245
+ 10421 631
= 11247 243
imp 10420 11248
imp 611 11249
all 11250
all 11251
all 11252
spec 647 613 660
spec 11253 2229 11254
spec 11246 57 11255
spec 11237 6938 11256
spec 11229 113 11257
mp 583 11258 666
spec 7162 128 7174
mp 583 11260 666
mp 3950 11261 3978
mp 11225 11259 11262
mp 11190 11224 11263
mp 11160 11189 11264
mp 11120 11158 11265
= 9312 11117
= 9303 0
= 11113 10446
imp 11268 11269
imp 10445 11270
= 9328 0
+ 57 9328
= 11273 11
imp 11272 11274
imp 714 11275
all 11276
spec 726 9312 727
spec 11277 10251 11278
spec 11271 11117 11279
mp 10443 11280 10488
+ 599 613
+ 585 11282
+ 566 11283
+ 61 11284
+ 11285 9833
+ 11284 9832
= 11287 11116
+ 614 627
+ 599 11289
+ 585 11290
+ 11291 9841
= 11292 11122
+ 61 11291
+ 11294 9846
= 11295 11125
imp 11293 11296
imp 669 11297
+ 790 3892
+ 614 11299
+ 599 11300
+ 11301 9853
= 11302 8
+ 61 11301
+ 11304 9858
= 11305 606
imp 11303 11306
imp 669 11307
all 11308
+ 3521 10280
+ 790 11310
+ 614 11311
+ 11312 9867
= 11313 8
+ 61 11312
+ 11315 9873
= 11316 243
imp 11314 11317
imp 820 11318
all 11319
all 11320
+ 9419 10296
+ 3521 11322
+ 790 11323
+ 11324 113
= 11325 8
+ 61 11324
+ 11327 828
= 11328 243
imp 11326 11329
imp 820 11330
all 11331
all 11332
all 11333
spec 844 11284 857
spec 11334 9832 11335
spec 11321 57 11336
spec 11309 11116 11337
spec 11298 0 11338
mp 669 11339 702
+ 11283 9831
= 11341 11115
+ 11290 9840
= 11343 11121
+ 61 11290
+ 11345 9904
= 11346 11163
imp 11344 11347
imp 669 11348
+ 11300 9852
= 11350 8
+ 61 11300
+ 11352 9912
= 11353 606
imp 11351 11354
imp 669 11355
all 11356
+ 11311 9866
= 11358 8
+ 61 11311
+ 11360 9921
= 11361 243
imp 11359 11362
imp 820 11363
all 11364
all 11365
+ 11323 113
= 11367 8
+ 61 11323
+ 11369 828
= 11370 243
imp 11368 11371
imp 820 11372
all 11373
all 11374
all 11375
spec 844 11283 857
spec 11376 9831 11377
spec 11366 57 11378
spec 11357 11115 11379
spec 11349 8 11380
mp 669 11381 702
+ 11282 3498
= 11383 7088
+ 11289 3509
= 11385 7097
+ 61 11289
+ 11387 3513
= 11388 7100
imp 11386 11389
imp 669 11390
+ 11299 3523
= 11392 8
+ 61 11299
+ 11394 3526
= 11395 606
imp 11393 11396
imp 669 11397
all 11398
+ 11310 9865
= 11400 8
+ 61 11310
+ 11402 9959
= 11403 243
imp 11401 11404
imp 820 11405
all 11406
all 11407
+ 11322 113
= 11409 8
+ 61 11322
+ 11411 828
= 11412 243
imp 11410 11413
imp 820 11414
all 11415
all 11416
all 11417
spec 844 11282 857
spec 11418 3498 11419
spec 11408 57 11420
spec 11399 7088 11421
spec 11391 20 11422
mp 669 11423 702
= 616 2229
= 6220 2242
+ 61 627
+ 11427 794
= 11428 7139
imp 11426 11429
imp 669 11430
+ 3892 3522
= 11432 8
+ 61 3892
+ 11434 3558
= 11435 606
imp 11433 11436
imp 669 11437
all 11438
+ 10280 9420
= 11440 8
+ 61 10280
+ 11442 9991
= 11443 243
imp 11441 11444
imp 820 11445
all 11446
all 11447
+ 61 10296
+ 11449 828
= 11450 243
imp 10420 11451
imp 820 11452
all 11453
all 11454
all 11455
spec 844 613 857
spec 11456 615 11457
spec 11448 57 11458
spec 11439 2229 11459
spec 11431 113 11460
mp 669 11461 702
spec 676 128 699
mp 583 11463 666
mp 669 11464 702
mp 11425 11462 11465
mp 11384 11424 11466
mp 11342 11382 11467
mp 11288 11340 11468
= 9311 11285
+ 566 11291
= 9302 11471
+ 11471 0
= 9303 11473
imp 9276 11474
imp 11472 11475
= 9327 8
= 232 0
= 9328 11
imp 11478 11479
imp 11477 11480
all 11481
= 9350 8
+ 9350 20
= 11484 11
imp 213 11485
imp 11483 11486
all 11487
all 11488
spec 220 9311 524
spec 11489 128 11490
spec 11482 11285 11491
spec 11476 9833 11492
= 9302 0
+ 54 11284
+ 11495 10631
+ 11284 10630
= 11497 11284
+ 11291 10635
= 11499 11291
+ 54 11291
+ 11501 10639
= 11502 11294
imp 11500 11503
imp 583 11504
+ 11301 10644
= 11506 8
+ 54 11301
+ 11508 10648
= 11509 606
imp 11507 11510
imp 583 11511
all 11512
+ 11312 10654
= 11514 8
+ 54 11312
+ 11516 10658
= 11517 243
imp 11515 11518
imp 611 11519
all 11520
all 11521
+ 54 11324
+ 11523 631
= 11524 243
imp 11326 11525
imp 611 11526
all 11527
all 11528
all 11529
spec 647 11284 660
spec 11530 10630 11531
spec 11522 57 11532
spec 11513 11284 11533
spec 11505 0 11534
mp 583 11535 666
+ 11283 10490
= 11537 11283
+ 11290 10496
= 11539 11290
+ 11345 10689
= 11541 11345
imp 11540 11542
imp 669 11543
+ 11300 10505
= 11545 8
+ 11352 10696
= 11547 606
imp 11546 11548
imp 669 11549
all 11550
+ 11311 10515
= 11552 8
+ 11360 10704
= 11554 243
imp 11553 11555
imp 820 11556
all 11557
all 11558
spec 11376 10490 11377
spec 11559 57 11560
spec 11551 11283 11561
spec 11544 8 11562
mp 669 11563 702
+ 11282 4041
= 11565 11282
+ 11289 4050
= 11567 11289
+ 11387 6081
= 11569 11387
imp 11568 11570
imp 669 11571
+ 11299 6344
= 11573 8
+ 11394 10570
= 11575 606
imp 11574 11576
imp 669 11577
all 11578
+ 11310 9656
= 11580 8
+ 11402 10578
= 11582 243
imp 11581 11583
imp 820 11584
all 11585
all 11586
spec 11418 4041 11419
spec 11587 57 11588
spec 11579 11282 11589
spec 11572 20 11590
mp 669 11591 702
+ 11427 4083
= 11593 11427
imp 10591 11594
imp 669 11595
+ 11434 6384
= 11597 606
imp 10596 11598
imp 669 11599
all 11600
+ 11442 9787
= 11602 243
imp 10603 11603
imp 820 11604
all 11605
all 11606
spec 11456 779 11457
spec 11607 57 11608
spec 11601 613 11609
spec 11596 113 11610
mp 669 11611 702
mp 10590 11612 10617
mp 11566 11592 11613
mp 11538 11564 11614
mp 11498 11536 11615
= 9310 11495
+ 574 11291
= 9155 11618
+ 11618 0
= 9302 11620
imp 105 11621
imp 11619 11622
= 9326 8
= 9327 11
imp 213 11625
imp 11624 11626
all 11627
= 9349 8
+ 9349 20
= 11630 11
imp 213 11631
imp 11629 11632
all 11633
all 11634
spec 220 9310 524
spec 11635 0 11636
spec 11628 11495 11637
spec 11623 10631 11638
= 9155 0
+ 574 11283
+ 54 11641
+ 11642 10629
+ 11641 10491
= 11644 11284
+ 225 11290
+ 11646 10497
= 11647 11291
+ 54 11646
+ 11649 10638
= 11650 11501
imp 11648 11651
imp 809 11652
+ 597 11300
+ 11654 10506
= 11655 8
+ 54 11654
+ 11657 10647
= 11658 983
imp 11656 11659
imp 809 11660
all 11661
+ 612 11311
+ 11663 10516
= 11664 8
+ 54 11663
+ 11666 10657
= 11667 243
imp 11665 11668
imp 988 11669
all 11670
all 11671
+ 626 11323
+ 11673 113
= 11674 8
+ 54 11673
+ 11676 828
= 11677 243
imp 11675 11678
imp 988 11679
all 11680
all 11681
all 11682
spec 1012 11641 1013
spec 11683 10491 11684
spec 11672 1 11685
spec 11662 11284 11686
spec 11653 0 11687
mp 809 11688 864
+ 54 11290
+ 11690 10535
= 11691 11345
imp 11540 11692
imp 583 11693
+ 54 11300
+ 11695 10542
= 11696 606
imp 11546 11697
imp 583 11698
all 11699
+ 54 11311
+ 11701 10550
= 11702 243
imp 11553 11703
imp 611 11704
all 11705
all 11706
+ 54 11323
+ 11708 631
= 11709 243
imp 11368 11710
imp 611 11711
all 11712
all 11713
all 11714
spec 647 11283 660
spec 11715 10490 11716
spec 11707 57 11717
spec 11700 11283 11718
spec 11694 8 11719
mp 583 11720 666
mp 11538 11721 11614
mp 11645 11689 11722
= 443 11642
+ 574 11646
= 9074 11725
+ 11725 0
= 9155 11727
imp 213 11728
imp 11726 11729
= 9325 8
= 9326 11
imp 1154 11732
imp 11731 11733
all 11734
= 9348 8
+ 9348 20
= 11737 11
imp 213 11738
imp 11736 11739
all 11740
all 11741
spec 220 443 524
spec 11742 8 11743
spec 11735 11642 11744
spec 11730 10629 11745
= 9074 0
+ 57 236
= 11748 0
+ 585 3499
+ 574 11750
+ 54 11751
+ 10251 11752
+ 10250 11751
= 11754 11641
+ 599 3510
+ 225 11756
+ 10258 11757
= 11758 11646
+ 54 11757
+ 10262 11760
= 11761 11649
imp 11759 11762
imp 809 11763
+ 614 6862
+ 597 11765
+ 10269 11766
= 11767 8
+ 54 11766
+ 10273 11769
= 11770 983
imp 11768 11771
imp 809 11772
all 11773
+ 790 9868
+ 612 11775
+ 10283 11776
= 11777 8
+ 54 11776
+ 10287 11779
= 11780 243
imp 11778 11781
imp 988 11782
all 11783
all 11784
+ 10302 828
= 11786 243
imp 10301 11787
imp 988 11788
all 11789
all 11790
all 11791
spec 1012 10250 1013
spec 11792 11751 11793
spec 11785 1 11794
spec 11774 11641 11795
spec 11764 0 11796
mp 809 11797 864
+ 10249 11750
= 11799 11283
+ 10257 11756
= 11801 11290
+ 54 11756
+ 10320 11803
= 11804 11690
imp 11802 11805
imp 809 11806
+ 10268 11765
= 11808 8
+ 54 11765
+ 10328 11810
= 11811 983
imp 11809 11812
imp 809 11813
all 11814
+ 10282 11775
= 11816 8
+ 54 11775
+ 10337 11818
= 11819 243
imp 11817 11820
imp 988 11821
all 11822
all 11823
+ 10347 828
= 11825 243
imp 10346 11826
imp 988 11827
all 11828
all 11829
all 11830
spec 1012 10249 1013
spec 11831 11750 11832
spec 11824 1 11833
spec 11815 11283 11834
spec 11807 8 11835
mp 809 11836 864
+ 2984 3499
= 11838 11282
+ 2997 3510
= 11840 11289
+ 3884 7608
= 11842 11387
imp 11841 11843
imp 583 11844
+ 3893 6862
= 11846 8
+ 3896 7616
= 11848 606
imp 11847 11849
imp 583 11850
all 11851
+ 10281 9868
= 11853 8
+ 61 9868
+ 10375 11855
= 11856 243
imp 11854 11857
imp 611 11858
all 11859
all 11860
spec 11218 3499 11219
spec 11861 57 11862
spec 11852 11282 11863
spec 11845 20 11864
mp 583 11865 666
+ 630 1107
= 11867 11427
imp 10591 11868
imp 583 11869
+ 3936 6892
= 11871 606
imp 10596 11872
imp 583 11873
all 11874
+ 10412 9992
= 11876 243
imp 10603 11877
imp 611 11878
all 11879
all 11880
spec 11253 779 11254
spec 11881 57 11882
spec 11875 613 11883
spec 11870 113 11884
mp 583 11885 666
mp 10590 11886 10617
mp 11839 11866 11887
mp 11800 11837 11888
mp 11755 11798 11889
= 214 11752
= 11748 10446
imp 3465 11892
imp 10445 11893
+ 57 3146
= 11895 11
imp 9830 11896
imp 714 11897
all 11898
spec 726 214 727
spec 11899 10251 11900
spec 11894 11752 11901
mp 10443 11902 10488
+ 9836 9624
+ 9835 9623
= 11905 11751
+ 9843 9631
= 11907 11757
+ 9847 9635
= 11909 11760
imp 11908 11910
imp 809 11911
+ 9855 9643
= 11913 8
+ 9859 9647
= 11915 983
imp 11914 11916
imp 809 11917
all 11918
+ 9870 9658
= 11920 8
+ 9874 9662
= 11922 243
imp 11921 11923
imp 988 11924
all 11925
all 11926
+ 9419 10665
+ 3891 11928
+ 626 11929
+ 11930 113
= 11931 8
+ 54 11930
+ 11933 828
= 11934 243
imp 11932 11935
imp 988 11936
all 11937
all 11938
all 11939
spec 1012 9835 1013
spec 11940 9623 11941
spec 11927 1 11942
spec 11919 11751 11943
spec 11912 0 11944
mp 809 11945 864
+ 9834 9622
= 11947 11750
+ 9842 9630
= 11949 11756
+ 9905 9692
= 11951 11803
imp 11950 11952
imp 809 11953
+ 9854 9642
= 11955 8
+ 9913 9700
= 11957 983
imp 11956 11958
imp 809 11959
all 11960
+ 9869 9657
= 11962 8
+ 9922 9709
= 11964 243
imp 11963 11965
imp 988 11966
all 11967
all 11968
+ 11929 113
= 11970 8
+ 54 11929
+ 11972 828
= 11973 243
imp 11971 11974
imp 988 11975
all 11976
all 11977
all 11978
spec 1012 9834 1013
spec 11979 9622 11980
spec 11969 1 11981
spec 11961 11750 11982
spec 11954 8 11983
mp 809 11984 864
= 7722 3499
= 7729 3510
= 7731 7608
imp 11987 11988
imp 583 11989
+ 6862 6344
= 11991 8
+ 6865 7305
= 11993 606
imp 11992 11994
imp 583 11995
all 11996
+ 9868 9656
= 11998 8
+ 9960 9751
= 12000 243
imp 11999 12001
imp 611 12002
all 12003
all 12004
+ 11928 113
= 12006 8
+ 54 11928
+ 12008 631
= 12009 243
imp 12007 12010
imp 611 12011
all 12012
all 12013
all 12014
spec 647 3499 660
spec 12015 4041 12016
spec 12005 57 12017
spec 11997 3499 12018
spec 11990 20 12019
mp 583 12020 666
= 7751 1107
imp 10767 12022
imp 669 12023
+ 6892 6384
= 12025 606
imp 10773 12026
imp 669 12027
all 12028
+ 9992 9787
= 12030 243
imp 10780 12031
imp 820 12032
all 12033
all 12034
+ 61 10665
+ 12036 828
= 12037 243
imp 10788 12038
imp 820 12039
all 12040
all 12041
all 12042
spec 844 779 857
spec 12043 779 12044
spec 12035 57 12045
spec 12029 779 12046
spec 12024 113 12047
mp 669 12048 702
mp 10766 12049 10805
mp 11986 12021 12050
mp 11948 11985 12051
mp 11906 11946 12052
= 128 10112
+ 10112 0
= 236 12055
imp 1154 12056
imp 12054 12057
= 3146 11
imp 4703 12059
imp 3589 12060
all 12061
+ 232 20
= 12063 11
imp 213 12064
imp 10025 12065
all 12066
all 12067
spec 220 113 524
spec 12068 20 12069
spec 12062 9836 12070
spec 12058 9624 12071
mp 10017 12072 10181
mp 9806 12073 10242
subst 3465 11904 11752 12053 12074
mp 11891 11903 12075
subst 11749 11753 11642 11890 12076
spec 223 214 524
subst 11747 716 11642 12077 12078
mp 11724 11746 12079
mp 10811 12080 10862
subst 11640 11643 11495 11723 12081
mp 11617 11639 12082
mp 10810 12083 10893
subst 11494 11496 11285 11616 12084
mp 11470 11493 12085
mp 10018 12086 10110
subst 11268 11286 11117 11469 12087
mp 11267 11281 12088
subst 11114 11118 9379 11266 12089
spec 223 9312 524
subst 11111 11112 9379 12090 12091
mp 11087 11110 12092
= 1 10630
spec 1063 10630 1064
= 1 10490
spec 1068 10490 1069
= 1 4041
spec 6459 4041 6460
= 1 779
= 1 3845
imp 1049 12101
spec 10471 1 10472
spec 12102 779 12103
= 1 10468
imp 1049 12105
spec 10480 1 10481
spec 12106 1 12107
mp 1066 12108 1072
mp 12100 12104 12109
mp 12098 12099 12110
mp 12096 12097 12111
mp 12094 12095 12112
mp 11086 12093 12113
subst 9376 10909 9379 11085 12114
subst 9376 9379 9367 10907 12115
mp 9373 9374 12116
intro 12117
mp 9324 9371 12118
+ 9314 0
= 12120 9302
imp 12121 95
all 12122
imp 12123 95
+ 9331 0
= 12125 9327
imp 12126 95
all 12127
imp 12128 95
+ 9327 8
= 9337 12130
imp 12131 95
all 12132
imp 12133 95
imp 9293 12134
imp 12129 12135
+ 9606 0
= 12137 9350
imp 12138 95
all 12139
imp 12140 95
+ 9608 0
+ 9350 8
= 12142 12143
imp 12144 95
all 12145
imp 12146 95
imp 109 12147
imp 12141 12148
all 12149
+ 9439 9351
+ 12151 232
+ 12152 0
= 12153 113
imp 12154 95
all 12155
imp 12156 95
+ 12152 20
+ 12158 0
= 12159 136
imp 12160 95
all 12161
imp 12162 95
imp 109 12163
imp 12157 12164
all 12165
all 12166
spec 145 7703 524
spec 12167 9311 12168
spec 12150 9366 12169
spec 12136 128 12170
= 5582 9155
imp 12172 95
all 12173
imp 12174 95
= 5596 9326
imp 12176 95
all 12177
imp 12178 95
+ 9326 8
= 12125 12180
imp 12181 95
all 12182
imp 12183 95
imp 6536 12184
imp 12179 12185
+ 9605 0
= 12187 9349
imp 12188 95
all 12189
imp 12190 95
+ 9820 0
+ 9349 8
= 12192 12193
imp 12194 95
all 12195
imp 12196 95
imp 109 12197
imp 12191 12198
all 12199
+ 12151 0
= 12201 113
imp 12202 95
all 12203
imp 12204 95
+ 12151 20
+ 12206 0
= 12207 136
imp 12208 95
all 12209
imp 12210 95
imp 109 12211
imp 12205 12212
all 12213
all 12214
spec 145 236 524
spec 12215 9310 12216
spec 12200 20 12217
spec 12186 0 12218
= 129 20
imp 12220 95
all 12221
imp 12222 95
= 6581 9074
imp 12224 95
all 12225
imp 12226 95
= 9267 9325
imp 12228 95
all 12229
imp 12230 95
= 6581 8
imp 12232 95
all 12233
imp 12234 95
+ 9325 8
= 5596 12236
imp 12237 95
all 12238
imp 12239 95
imp 12235 12240
imp 12231 12241
+ 9351 0
= 12243 9348
imp 12244 95
all 12245
imp 12246 95
+ 10031 0
+ 9348 8
= 12248 12249
imp 12250 95
all 12251
imp 12252 95
imp 109 12253
imp 12247 12254
all 12255
+ 9439 0
= 12257 113
imp 12258 95
all 12259
imp 12260 95
+ 9439 20
+ 12262 0
= 12263 136
imp 12264 95
all 12265
imp 12266 95
imp 109 12267
imp 12261 12268
all 12269
all 12270
spec 145 128 524
spec 12271 443 12272
spec 12256 113 12273
spec 12242 8 12274
imp 9276 9271
spec 111 128 524
spec 12276 443 12277
mp 444 12278 524
mp 12227 12275 12279
imp 4703 12235
spec 111 113 524
spec 12281 8 12282
mp 212 12283 524
mp 12223 12280 12284
mp 12175 12219 12285
imp 1154 6536
spec 111 20 524
spec 12287 0 12288
mp 213 12289 524
mp 122 12286 12290
mp 12124 12171 12291
mp 9286 12292 524
mp 9320 12119 12293
mp 9309 9313 12294
intro 12295
mp 9287 9301 12296
mp 9266 9280 12297
s 233
+ 12299 0
= 12300 282
imp 12301 95
all 12302
imp 12303 95
imp 12304 95
s 232
+ 12306 0
= 12307 8
imp 12308 95
all 12309
imp 12310 95
imp 12311 95
imp 12312 9275
spec 280 128 524
spec 12313 12 12314
+ 9314 282
s 12316
+ 12317 0
= 12318 12316
imp 12319 95
all 12320
imp 12321 95
+ 7703 12
spec 173 12323 524
+ 9302 12299
+ 12325 0
= 12326 12316
imp 12327 95
all 12328
imp 12329 95
= 12318 12325
imp 12331 95
all 12332
imp 12333 95
+ 9331 443
s 12335
+ 12336 0
+ 9327 12306
= 12337 12338
imp 12339 95
all 12340
imp 12341 95
+ 12338 0
= 12343 8
imp 12344 95
all 12345
imp 12346 95
= 12337 8
imp 12348 95
all 12349
imp 12350 95
imp 12347 12351
imp 12342 12352
+ 9606 9074
s 12354
+ 12355 0
= 12356 20
imp 12357 95
all 12358
imp 12359 95
= 12356 8
imp 12361 95
all 12362
imp 12363 95
imp 109 12364
imp 12360 12365
all 12366
s 128
+ 9311 12368
s 12323
spec 126 12370 524
spec 12367 12369 12371
spec 12353 12323 12372
+ 12370 1
= 12374 12369
spec 12332 1 524
+ 12317 1
= 12377 0
= 0 12325
= 12325 0
+ 597 2229
+ 225 12381
+ 574 12382
+ 54 12383
+ 11285 12384
+ 11284 12383
= 12386 9378
+ 612 2242
+ 597 12388
+ 225 12389
+ 11291 12390
= 12391 9397
+ 54 12390
+ 11294 12393
= 12394 9402
imp 12392 12395
imp 669 12396
+ 626 6088
+ 612 12398
+ 597 12399
+ 11301 12400
= 12401 8
+ 54 12400
+ 11304 12403
= 12404 606
imp 12402 12405
imp 669 12406
all 12407
+ 3891 11141
+ 626 12409
+ 612 12410
+ 11312 12411
= 12412 8
+ 54 12411
+ 11315 12414
= 12415 243
imp 12413 12416
imp 820 12417
all 12418
all 12419
spec 11334 12383 11335
spec 12420 57 12421
spec 12408 9378 12422
spec 12397 0 12423
mp 669 12424 702
+ 11283 12382
= 12426 9377
+ 11290 12389
= 12428 9396
+ 54 12389
+ 11345 12430
= 12431 9468
imp 12429 12432
imp 669 12433
+ 11300 12399
= 12435 8
+ 54 12399
+ 11352 12437
= 12438 606
imp 12436 12439
imp 669 12440
all 12441
+ 11311 12410
= 12443 8
+ 54 12410
+ 11360 12445
= 12446 243
imp 12444 12447
imp 820 12448
all 12449
all 12450
spec 11376 12382 11377
spec 12451 57 12452
spec 12442 9377 12453
spec 12434 8 12454
mp 669 12455 702
+ 11282 12381
= 12457 6939
+ 11289 12388
= 12459 6949
+ 54 12388
+ 11387 12461
= 12462 6952
imp 12460 12463
imp 669 12464
+ 11299 12398
= 12466 8
+ 54 12398
+ 11394 12468
= 12469 606
imp 12467 12470
imp 669 12471
all 12472
+ 11310 12409
= 12474 8
+ 54 12409
+ 11402 12476
= 12477 243
imp 12475 12478
imp 820 12479
all 12480
all 12481
spec 11418 12381 11419
spec 12482 57 12483
spec 12473 6939 12484
spec 12465 20 12485
mp 669 12486 702
+ 54 2242
+ 11427 12488
= 12489 6995
imp 11226 12490
imp 669 12491
+ 54 6088
+ 11434 12493
= 12494 606
imp 11231 12495
imp 669 12496
all 12497
+ 54 11141
+ 11442 12499
= 12500 243
imp 11239 12501
imp 820 12502
all 12503
all 12504
spec 11456 2229 11457
spec 12505 57 12506
spec 12498 6938 12507
spec 12492 113 12508
mp 669 12509 702
mp 11225 12510 11262
mp 12458 12487 12511
mp 12427 12456 12512
mp 12387 12425 12513
= 12368 12384
= 12299 0
= 12325 11473
imp 12516 12517
imp 11472 12518
= 12306 0
= 12338 11
imp 12520 12521
imp 11477 12522
all 12523
spec 11489 12368 11490
spec 12524 11285 12525
spec 12519 12384 12526
mp 11470 12527 12085
+ 57 128
= 845 0
+ 10251 9833
+ 10250 9832
= 12532 12383
+ 10258 9841
= 12534 12390
+ 10262 9846
= 12536 12393
imp 12535 12537
imp 809 12538
+ 10269 9853
= 12540 8
+ 10273 9858
= 12542 983
imp 12541 12543
imp 809 12544
all 12545
+ 10283 9867
= 12547 8
+ 10287 9873
= 12549 243
imp 12548 12550
imp 988 12551
all 12552
all 12553
spec 11792 9832 11793
spec 12554 1 12555
spec 12546 12383 12556
spec 12539 0 12557
mp 809 12558 864
+ 10249 9831
= 12560 12382
+ 10257 9840
= 12562 12389
+ 10320 9904
= 12564 12430
imp 12563 12565
imp 809 12566
+ 10268 9852
= 12568 8
+ 10328 9912
= 12570 983
imp 12569 12571
imp 809 12572
all 12573
+ 10282 9866
= 12575 8
+ 10337 9921
= 12577 243
imp 12576 12578
imp 988 12579
all 12580
all 12581
spec 11831 9831 11832
spec 12582 1 12583
spec 12574 12382 12584
spec 12567 8 12585
mp 809 12586 864
+ 2984 3498
= 12588 12381
+ 2997 3509
= 12590 12388
+ 3884 3513
= 12592 12461
imp 12591 12593
imp 809 12594
+ 3893 3523
= 12596 8
+ 3896 3526
= 12598 983
imp 12597 12599
imp 809 12600
all 12601
+ 10281 9865
= 12603 8
+ 10375 9959
= 12605 243
imp 12604 12606
imp 988 12607
all 12608
all 12609
spec 10391 3498 10392
spec 12610 1 12611
spec 12602 12381 12612
spec 12595 20 12613
mp 809 12614 864
+ 630 794
= 12616 12488
imp 11426 12617
imp 809 12618
+ 3936 3558
= 12620 983
imp 11433 12621
imp 809 12622
all 12623
+ 10412 9991
= 12625 243
imp 11441 12626
imp 988 12627
all 12628
all 12629
spec 10428 615 10429
spec 12630 1 12631
spec 12624 2229 12632
spec 12619 113 12633
mp 809 12634 864
mp 11425 12635 11465
mp 12589 12615 12636
mp 12561 12587 12637
mp 12533 12559 12638
= 845 10446
imp 9276 12640
imp 10445 12641
+ 57 232
= 12643 11
imp 11478 12644
imp 714 12645
all 12646
spec 726 128 727
spec 12647 10251 12648
spec 12642 9833 12649
mp 10443 12650 10488
mp 10018 12651 10110
subst 12530 12531 12384 12639 12652
spec 223 128 524
subst 12516 12529 12384 12653 12654
mp 12515 12528 12655
subst 12380 12385 9379 12514 12656
refl 12369
law 12658
subst 12379 12369 9379 12657 12659
= 12370 9379
= 12317 11088
= 12377 11090
imp 1049 12663
imp 12662 12664
= 12336 8
+ 12336 1
= 12667 11
imp 1049 12668
imp 12666 12669
all 12670
= 12355 8
+ 12355 20
= 12673 11
imp 213 12674
imp 12672 12675
all 12676
all 12677
spec 220 12370 524
spec 12678 1 12679
spec 12671 9379 12680
spec 12665 10908 12681
= 12317 0
+ 57 12323
+ 57 12316
= 12685 0
= 12323 11117
= 12316 0
= 12685 10446
imp 12688 12689
imp 10445 12690
= 12335 0
+ 57 12335
= 12693 11
imp 12692 12694
imp 714 12695
all 12696
spec 726 12323 727
spec 12697 10251 12698
spec 12691 11117 12699
mp 10443 12700 10488
+ 9384 10253
+ 9383 10252
= 12703 11116
+ 9392 10259
= 12705 11122
+ 9399 10263
= 12707 11125
imp 12706 12708
imp 583 12709
+ 9407 10270
= 12711 8
+ 9412 10274
= 12713 606
imp 12712 12714
imp 583 12715
all 12716
+ 9423 10284
= 12718 8
+ 9431 10288
= 12720 243
imp 12719 12721
imp 611 12722
all 12723
all 12724
spec 9454 10252 9455
spec 12725 57 12726
spec 12717 11116 12727
spec 12710 0 12728
mp 583 12729 666
+ 9382 10249
= 12731 11115
+ 9391 10257
= 12733 11121
+ 9465 10321
= 12735 11163
imp 12734 12736
imp 583 12737
+ 9406 10268
= 12739 8
+ 9474 10329
= 12741 606
imp 12740 12742
imp 583 12743
all 12744
+ 9422 10282
= 12746 8
+ 9483 10338
= 12748 243
imp 12747 12749
imp 611 12750
all 12751
all 12752
spec 9500 10249 9501
spec 12753 57 12754
spec 12745 11115 12755
spec 12738 8 12756
mp 583 12757 666
+ 3351 2984
= 12759 7088
+ 3361 2997
= 12761 7097
+ 6725 3884
= 12763 7100
imp 12762 12764
imp 669 12765
+ 6732 3893
= 12767 8
+ 6735 3896
= 12769 606
imp 12768 12770
imp 669 12771
all 12772
+ 9421 10281
= 12774 8
+ 9521 10375
= 12776 243
imp 12775 12777
imp 820 12778
all 12779
all 12780
spec 9538 2984 9539
spec 12781 57 12782
spec 12773 7088 12783
spec 12766 20 12784
mp 669 12785 702
= 5803 2229
= 5810 2242
+ 3416 630
= 12789 7139
imp 12788 12790
imp 669 12791
+ 3522 3892
= 12793 8
+ 6773 3936
= 12795 606
imp 12794 12796
imp 669 12797
all 12798
+ 9420 10280
= 12800 8
+ 9559 10412
= 12802 243
imp 12801 12803
imp 820 12804
all 12805
all 12806
spec 9576 613 9577
spec 12807 57 12808
spec 12799 2229 12809
spec 12792 113 12810
mp 669 12811 702
spec 5836 128 5849
mp 669 12813 702
mp 583 12814 666
mp 12787 12812 12815
mp 12760 12786 12816
mp 12732 12758 12817
mp 12704 12730 12818
= 12316 9595
imp 570 12820
imp 9593 12821
= 12335 11
imp 10450 12823
imp 9599 12824
all 12825
spec 9613 12 9614
spec 12826 9384 12827
spec 12822 10253 12828
mp 9591 12829 10244
mp 10442 12830 10898
subst 12688 12702 11117 12819 12831
mp 12687 12701 12832
subst 12686 11118 9379 11266 12833
spec 223 12323 524
subst 12683 12684 9379 12834 12835
mp 12661 12682 12836
mp 11086 12837 12113
subst 12378 10909 9379 11085 12838
subst 12378 9379 12369 12660 12839
mp 12375 12376 12840
intro 12841
mp 12334 12373 12842
+ 9302 0
= 12844 9314
imp 12845 95
all 12846
imp 12847 95
+ 9327 0
= 12849 9331
imp 12850 95
all 12851
imp 12852 95
+ 9331 8
= 12343 12854
imp 12855 95
all 12856
imp 12857 95
imp 12311 12858
imp 12853 12859
+ 9350 0
= 12861 9606
imp 12862 95
all 12863
imp 12864 95
+ 11484 0
+ 9606 8
= 12866 12867
imp 12868 95
all 12869
imp 12870 95
imp 109 12871
imp 12865 12872
all 12873
s 9605
+ 12875 233
+ 12876 128
+ 12877 0
= 12878 113
imp 12879 95
all 12880
imp 12881 95
+ 12877 20
+ 12883 0
= 12884 136
imp 12885 95
all 12886
imp 12887 95
imp 109 12888
imp 12882 12889
all 12890
all 12891
spec 145 9311 524
spec 12892 7703 12893
spec 12874 12368 12894
spec 12860 12 12895
= 11 113
imp 12897 95
all 12898
imp 12899 95
+ 9155 0
= 12901 3146
imp 12902 95
all 12903
imp 12904 95
+ 9326 0
= 12906 234
imp 12907 95
all 12908
imp 12909 95
+ 234 8
= 12849 12911
imp 12912 95
all 12913
imp 12914 95
imp 109 12915
imp 12910 12916
+ 9349 0
= 12918 9605
imp 12919 95
all 12920
imp 12921 95
+ 11630 0
+ 9605 8
= 12923 12924
imp 12925 95
all 12926
imp 12927 95
imp 109 12928
imp 12922 12929
all 12930
+ 12876 0
= 12932 113
imp 12933 95
all 12934
imp 12935 95
+ 12876 20
+ 12937 0
= 12938 136
imp 12939 95
all 12940
imp 12941 95
imp 109 12942
imp 12936 12943
all 12944
all 12945
spec 145 9310 524
spec 12946 236 12947
spec 12931 0 12948
spec 12917 20 12949
= 28 128
imp 12951 95
all 12952
imp 12953 95
= 9075 233
imp 12955 95
all 12956
imp 12957 95
+ 9325 0
= 12959 232
imp 12960 95
all 12961
imp 12962 95
+ 232 8
= 12906 12964
imp 12965 95
all 12966
imp 12967 95
imp 122 12968
imp 12963 12969
+ 9348 0
= 12971 9351
imp 12972 95
all 12973
imp 12974 95
+ 11737 0
+ 9351 8
= 12976 12977
imp 12978 95
all 12979
imp 12980 95
imp 109 12981
imp 12975 12982
all 12983
+ 12875 0
= 12985 113
imp 12986 95
all 12987
imp 12988 95
+ 12875 20
+ 12990 0
= 12991 136
imp 12992 95
all 12993
imp 12994 95
imp 109 12995
imp 12989 12996
all 12997
all 12998
spec 145 443 524
spec 12999 128 13000
spec 12984 8 13001
spec 12970 113 13002
= 443 128
= 12959 8
imp 13005 95
all 13006
imp 13007 95
imp 11747 13008
spec 111 443 524
spec 13009 128 13010
= 0 233
refl 128
law 13013
subst 13012 128 443 524 13014
mp 13004 13011 13015
mp 12958 13003 13016
= 8 113
imp 213 122
spec 111 8 524
spec 13019 113 13020
= 0 128
refl 113
law 13023
subst 13022 113 8 524 13024
mp 13018 13021 13025
mp 12954 13017 13026
mp 12905 12950 13027
= 0 20
spec 111 0 524
spec 110 20 13030
= 0 113
refl 20
law 13033
subst 13032 20 0 524 13034
mp 13029 13031 13035
mp 12900 13028 13036
mp 12848 12896 13037
mp 12304 13038 524
mp 12330 12843 13039
mp 12322 12324 13040
intro 13041
mp 12305 12315 13042
mp 9262 12298 13043
intro 13044
intro 13045
intro 13046
gen 13047
gen 13048
gen 13049
gen 13050
gen 13051
mp 453 524 13052
+ 214 8
+ 13054 303
+ 13055 0
s 9310
= 13056 13057
imp 13058 95
all 13059
imp 13060 95
+ 13057 0
= 13062 13055
imp 13063 95
all 13064
imp 13065 95
s 9155
+ 13067 0
= 13068 8
imp 13069 95
all 13070
imp 13071 95
= 11 13067
imp 13073 95
all 13074
imp 13075 95
= 13057 0
imp 13076 13077
imp 13072 13078
spec 203 454 524
spec 13079 455 13080
s 13055
+ 13082 0
= 13083 13057
imp 13084 95
all 13085
imp 13086 95
imp 13087 95
+ 7703 303
s 13089
+ 13090 0
= 13091 8
imp 13092 95
all 13093
imp 13094 95
imp 13095 95
= 11 13089
imp 13097 95
all 13098
imp 13099 95
imp 13096 13100
spec 280 455 524
spec 13101 454 13102
s 13057
+ 13104 0
= 13105 13057
imp 13106 95
all 13107
imp 13108 95
spec 173 454 524
= 13105 13082
imp 13111 95
all 13112
imp 13113 95
s 13067
+ 13115 0
= 13116 13090
imp 13117 95
all 13118
imp 13119 95
= 13116 8
imp 13121 95
all 13122
imp 13123 95
imp 13095 13124
imp 13120 13125
s 9326
s 13127
+ 13128 0
= 13129 20
imp 13130 95
all 13131
imp 13132 95
= 13129 8
imp 13134 95
all 13135
imp 13136 95
imp 109 13137
imp 13133 13138
all 13139
s 455
s 454
spec 126 13142 524
spec 13140 13141 13143
spec 13126 454 13144
+ 13142 1
= 13146 13141
spec 13112 1 524
+ 13104 1
= 13149 0
+ 585 325
+ 566 13151
+ 61 13152
= 0 13082
= 13082 0
+ 57 455
+ 57 13055
= 13157 0
+ 3860 6698
+ 707 6697
= 13160 13152
+ 2969 6707
+ 599 325
+ 585 13163
= 13162 13164
+ 3868 6711
+ 61 13164
= 13166 13167
imp 13165 13168
imp 583 13169
+ 2984 6939
= 13171 8
+ 3876 6942
= 13173 606
imp 13172 13174
imp 583 13175
all 13176
+ 2997 6949
= 13178 8
+ 3884 6952
= 13180 243
imp 13179 13181
imp 611 13182
all 13183
all 13184
spec 7113 6697 7114
spec 13185 57 13186
spec 13177 13152 13187
spec 13170 0 13188
mp 583 13189 666
+ 584 6696
= 13191 13151
+ 598 6706
= 13193 13163
+ 603 6754
+ 61 13163
= 13195 13196
imp 13194 13197
imp 583 13198
+ 613 6938
= 13200 8
+ 618 6987
= 13202 606
imp 13201 13203
imp 583 13204
all 13205
+ 627 6948
= 13207 8
+ 630 6995
= 13209 243
imp 13208 13210
imp 611 13211
all 13212
all 13213
spec 7152 6696 7153
spec 13214 57 13215
spec 13206 13151 13216
spec 13199 8 13217
mp 583 13218 666
+ 57 303
= 13220 325
+ 670 6790
+ 61 325
= 13222 13223
imp 13221 13224
imp 583 13225
= 13220 8
= 13222 606
imp 13227 13228
imp 583 13229
all 13230
= 13222 243
imp 13227 13232
imp 611 13233
all 13234
all 13235
spec 695 303 696
spec 13236 57 13237
spec 13231 325 13238
spec 13226 20 13239
mp 583 13240 666
= 13220 0
+ 303 57
= 13243 0
s 5293
= 13245 177
refl 13245
law 13247
subst 13246 5293 303 5324 13248
addS 303 1
law 13250
subst 13244 13245 325 13249 13251
spec 2338 303 2339
subst 13242 13243 325 13252 13253
mp 13221 13241 13254
mp 13192 13219 13255
mp 13161 13190 13256
= 455 6698
= 13055 0
= 13157 3985
imp 13259 13260
imp 3984 13261
= 13089 0
+ 57 13089
= 13264 11
imp 13263 13265
imp 714 13266
all 13267
spec 726 455 727
spec 13268 3860 13269
spec 13262 6698 13270
mp 3982 13271 4005
= 22 6701
= 13054 6814
= 13055 6816
imp 3828 13275
imp 13274 13276
= 7703 8
= 13089 11
imp 3828 13279
imp 13278 13280
all 13281
= 9314 8
+ 9314 20
= 13284 11
imp 213 13285
imp 13283 13286
all 13287
all 13288
spec 220 22 524
spec 13289 303 13290
spec 13282 6701 13291
spec 13277 3831 13292
= 13054 0
+ 3337 4107
+ 3336 4028
= 13296 3336
+ 3343 4033
= 13298 3343
+ 3346 4113
= 13300 6709
imp 13299 13301
imp 583 13302
= 9732 8
+ 3354 4120
= 13305 606
imp 13304 13306
imp 583 13307
all 13308
= 9734 8
= 9736 243
imp 13310 13311
imp 611 13312
all 13313
all 13314
+ 9742 631
= 13316 243
imp 6734 13317
imp 611 13318
all 13319
all 13320
all 13321
spec 647 3336 660
spec 13322 4028 13323
spec 13315 57 13324
spec 13309 3336 13325
spec 13303 0 13326
mp 583 13327 666
+ 604 981
= 13329 604
imp 3540 13330
imp 669 13331
+ 619 991
= 13333 606
imp 781 13334
imp 669 13335
all 13336
= 9774 243
imp 3549 13338
imp 820 13339
all 13340
all 13341
spec 6780 760 6781
spec 13342 57 13343
spec 13337 586 13344
spec 13332 8 13345
mp 669 13346 702
mp 762 13347 3574
mp 13297 13328 13348
+ 574 3343
= 214 13350
+ 13350 0
= 13054 13352
imp 105 13353
imp 13351 13354
= 3146 8
= 8387 11
imp 213 13357
imp 13356 13358
all 13359
all 13360
spec 220 21 524
spec 13361 0 13362
spec 7707 3337 13363
spec 13355 4107 13364
mp 3459 13365 3680
mp 4168 13366 4200
subst 13294 13295 6701 13349 13367
mp 13273 13293 13368
mp 5329 13369 3856
subst 13259 6702 6698 6812 13370
mp 13258 13272 13371
subst 13158 13159 13153 13257 13372
spec 223 455 524
subst 13155 13156 13153 13373 13374
refl 13141
law 13376
subst 13154 13141 13153 13375 13377
+ 13153 6056
+ 13152 4028
= 13380 13152
+ 13164 4033
= 13382 13164
+ 13167 6062
= 13384 13167
imp 13383 13385
imp 669 13386
+ 614 325
+ 599 13388
+ 13389 4041
= 13390 8
+ 61 13389
+ 13392 6071
= 13393 606
imp 13391 13394
imp 669 13395
all 13396
+ 790 325
+ 614 13398
+ 13399 4050
= 13400 8
+ 61 13399
+ 13402 6081
= 13403 243
imp 13401 13404
imp 820 13405
all 13406
all 13407
+ 3521 325
+ 790 13409
+ 13410 113
= 13411 8
+ 61 13410
+ 13413 828
= 13414 243
imp 13412 13415
imp 820 13416
all 13417
all 13418
all 13419
spec 844 13152 857
spec 13420 4028 13421
spec 13408 57 13422
spec 13397 13152 13423
spec 13387 0 13424
mp 669 13425 702
+ 13151 760
= 13427 13151
+ 13163 769
= 13429 13163
+ 13196 981
= 13431 13196
imp 13430 13432
imp 669 13433
+ 13388 779
= 13435 8
+ 61 13388
+ 13437 991
= 13438 606
imp 13436 13439
imp 669 13440
all 13441
+ 13398 1104
= 13443 8
+ 61 13398
+ 13445 4083
= 13446 243
imp 13444 13447
imp 820 13448
all 13449
all 13450
+ 13409 113
= 13452 8
+ 61 13409
+ 13454 828
= 13455 243
imp 13453 13456
imp 820 13457
all 13458
all 13459
all 13460
spec 844 13151 857
spec 13461 760 13462
spec 13451 57 13463
spec 13442 13151 13464
spec 13434 8 13465
mp 669 13466 702
+ 13223 810
= 13468 13223
imp 2206 13469
imp 669 13470
= 13468 606
imp 2552 13472
imp 669 13473
all 13474
= 13468 243
imp 2552 13476
imp 820 13477
all 13478
all 13479
+ 13223 828
= 13481 243
imp 1653 13482
imp 820 13483
all 13484
all 13485
all 13486
spec 844 325 857
spec 13487 1 13488
spec 13480 57 13489
spec 13475 325 13490
spec 13471 20 13491
mp 669 13492 702
mp 2206 13493 1694
mp 13428 13467 13494
mp 13381 13426 13495
= 13142 13153
+ 566 13164
= 13104 13498
+ 13498 0
= 13149 13500
imp 1049 13501
imp 13499 13502
= 13115 8
+ 13115 1
= 13505 11
imp 1049 13506
imp 13504 13507
all 13508
= 13128 8
+ 13128 20
= 13511 11
imp 213 13512
imp 13510 13513
all 13514
all 13515
spec 220 13142 524
spec 13516 1 13517
spec 13509 13153 13518
spec 13503 6056 13519
= 13104 0
+ 57 454
+ 57 13057
= 13523 0
= 454 6698
= 13523 3985
imp 13077 13526
imp 3984 13527
= 13067 0
+ 57 13067
= 13530 11
imp 13529 13531
imp 714 13532
all 13533
spec 726 454 727
spec 13534 3860 13535
spec 13528 6698 13536
mp 3982 13537 4005
+ 57 283
+ 57 9310
= 13540 0
= 283 7076
= 9310 0
= 13540 3985
imp 13543 13544
imp 3984 13545
+ 57 9155
= 13547 11
imp 11640 13548
imp 714 13549
all 13550
spec 726 283 727
spec 13551 3860 13552
spec 13546 7076 13553
mp 3982 13554 4005
+ 54 7075
+ 13556 4107
+ 7075 4028
= 13558 7075
+ 7080 4033
= 13560 7080
+ 54 7080
+ 13562 4113
= 13563 7083
imp 13561 13564
imp 583 13565
+ 7088 4041
= 13567 8
+ 54 7088
+ 13569 4120
= 13570 606
imp 13568 13571
imp 583 13572
all 13573
+ 7097 4050
= 13575 8
+ 54 7097
+ 13577 4128
= 13578 243
imp 13576 13579
imp 611 13580
all 13581
all 13582
+ 11130 113
= 13584 8
+ 54 11130
+ 13586 631
= 13587 243
imp 13585 13588
imp 611 13589
all 13590
all 13591
all 13592
spec 647 7075 660
spec 13593 4028 13594
spec 13583 57 13595
spec 13574 7075 13596
spec 13566 0 13597
mp 583 13598 666
= 9114 7124
imp 6109 13600
imp 669 13601
= 9119 606
imp 6115 13603
imp 669 13604
all 13605
+ 7139 4083
= 13607 243
imp 6122 13608
imp 820 13609
all 13610
all 13611
+ 11232 828
= 13613 243
imp 6130 13614
imp 820 13615
all 13616
all 13617
all 13618
spec 844 588 857
spec 13619 760 13620
spec 13612 57 13621
spec 13606 588 13622
spec 13602 8 13623
mp 669 13624 702
mp 6107 13625 6147
mp 13559 13599 13626
= 282 13556
+ 574 7080
= 443 13629
+ 13629 0
= 9310 13631
imp 105 13632
imp 13630 13633
+ 9325 20
= 13635 11
imp 213 13636
imp 11731 13637
all 13638
all 13639
spec 220 282 524
spec 13640 0 13641
spec 9159 13556 13642
spec 13634 4107 13643
= 716 0
+ 3860 3337
+ 3868 3346
= 13647 13562
imp 7200 13648
imp 809 13649
+ 3876 3354
= 13651 983
imp 7207 13652
imp 809 13653
all 13654
+ 3884 3364
= 13656 243
imp 7215 13657
imp 988 13658
all 13659
all 13660
spec 3903 3336 3904
spec 13661 1 13662
spec 13655 7075 13663
spec 13650 0 13664
mp 809 13665 864
mp 7198 13666 7255
= 716 3985
imp 715 13668
imp 3984 13669
= 11748 11
imp 3465 13671
imp 714 13672
all 13673
spec 726 21 727
spec 13674 3860 13675
spec 13670 3337 13676
mp 3982 13677 4005
mp 3459 13678 3680
subst 13645 13646 13556 13667 13679
spec 223 21 524
subst 10450 572 13556 13680 13681
mp 13628 13644 13682
mp 4168 13683 4200
subst 13543 13557 7076 13627 13684
mp 13542 13555 13685
subst 13541 7077 6698 7179 13686
spec 223 283 524
subst 13077 13539 6698 13687 13688
mp 13525 13538 13689
subst 13524 13159 13153 13257 13690
spec 223 454 524
subst 13521 13522 13153 13691 13692
mp 13497 13520 13693
mp 6150 13694 6464
subst 13150 13379 13153 13496 13695
subst 13150 13153 13141 13378 13696
mp 13147 13148 13697
intro 13698
mp 13114 13145 13699
mp 13087 13700 524
mp 13109 13110 13701
intro 13702
mp 13088 13103 13703
mp 13066 13081 13704
= 13105 13055
imp 13706 95
all 13707
imp 13708 95
imp 13709 95
imp 13124 95
imp 13711 13076
spec 280 454 524
spec 13712 455 13713
= 13083 13055
imp 13715 95
all 13716
imp 13717 95
spec 173 455 524
= 13083 13104
imp 13720 95
all 13721
imp 13722 95
= 13091 13115
imp 13724 95
all 13725
imp 13726 95
imp 13124 13095
imp 13727 13728
+ 9314 303
s 13730
+ 13731 0
= 13732 20
imp 13733 95
all 13734
imp 13735 95
= 13732 8
imp 13737 95
all 13738
imp 13739 95
imp 109 13740
imp 13736 13741
all 13742
spec 126 13141 524
spec 13743 13142 13744
spec 13729 455 13745
+ 13141 1
= 13747 13142
spec 13721 1 524
+ 13082 1
= 13750 0
= 0 13104
refl 13142
law 13753
subst 13752 13142 13153 13693 13754
= 13141 13153
= 13082 13498
= 13750 13500
imp 1049 13758
imp 13757 13759
= 13090 8
+ 13090 1
= 13762 11
imp 1049 13763
imp 13761 13764
all 13765
= 13731 8
+ 13731 20
= 13768 11
imp 213 13769
imp 13767 13770
all 13771
all 13772
spec 220 13141 524
spec 13773 1 13774
spec 13766 13153 13775
spec 13760 6056 13776
mp 13756 13777 13375
mp 6150 13778 6464
subst 13751 13379 13153 13496 13779
subst 13751 13153 13142 13755 13780
mp 13748 13749 13781
intro 13782
mp 13723 13746 13783
mp 13709 13784 524
mp 13718 13719 13785
intro 13786
mp 13710 13714 13787
mp 13061 13705 13788
gen 13789
gen 13790
gen 13791
mp 459 524 13792
+ 113 282
s 13794
= 13056 13795
imp 13796 95
all 13797
imp 13798 95
+ 13795 0
= 13800 13055
imp 13801 95
all 13802
imp 13803 95
+ 128 443
s 13805
+ 13806 0
= 13807 8
imp 13808 95
all 13809
imp 13810 95
= 11 13806
imp 13812 95
all 13813
imp 13814 95
= 13795 0
imp 13815 13816
imp 13811 13817
spec 203 461 524
spec 13818 455 13819
= 13083 13795
imp 13821 95
all 13822
imp 13823 95
imp 13824 95
spec 13101 461 13102
s 13795
+ 13827 0
= 13828 13795
imp 13829 95
all 13830
imp 13831 95
spec 173 461 524
= 13828 13082
imp 13834 95
all 13835
imp 13836 95
s 13806
+ 13838 0
= 13839 13090
imp 13840 95
all 13841
imp 13842 95
= 13839 8
imp 13844 95
all 13845
imp 13846 95
imp 13095 13847
imp 13843 13848
+ 233 9074
s 13850
s 13851
+ 13852 0
= 13853 20
imp 13854 95
all 13855
imp 13856 95
= 13853 8
imp 13858 95
all 13859
imp 13860 95
imp 109 13861
imp 13857 13862
all 13863
s 461
spec 126 13865 524
spec 13864 13141 13866
spec 13849 461 13867
+ 13865 1
= 13869 13141
spec 13835 1 524
+ 13827 1
= 13872 0
= 13865 13153
= 13827 13498
= 13872 13500
imp 1049 13876
imp 13875 13877
= 13838 8
+ 13838 1
= 13880 11
imp 1049 13881
imp 13879 13882
all 13883
= 13852 8
+ 13852 20
= 13886 11
imp 213 13887
imp 13885 13888
all 13889
all 13890
spec 220 13865 524
spec 13891 1 13892
spec 13884 13153 13893
spec 13878 6056 13894
= 13827 0
+ 57 461
+ 57 13795
= 13898 0
= 461 6698
= 13898 3985
imp 13816 13901
imp 3984 13902
= 13806 0
+ 57 13806
= 13905 11
imp 13904 13906
imp 714 13907
all 13908
spec 726 461 727
spec 13909 3860 13910
spec 13903 6698 13911
mp 3982 13912 4005
+ 57 460
+ 57 13794
= 13915 0
= 460 7076
= 13794 0
= 13915 3985
imp 13918 13919
imp 3984 13920
= 13805 0
+ 57 13805
= 13923 11
imp 13922 13924
imp 714 13925
all 13926
spec 726 460 727
spec 13927 3860 13928
spec 13921 7076 13929
mp 3982 13930 4005
+ 566 584
+ 61 13932
+ 3483 13933
+ 869 13932
= 13935 7075
+ 585 598
+ 3488 13937
= 13938 7080
+ 61 13937
+ 3492 13940
= 13941 7083
imp 13939 13942
imp 583 13943
+ 3498 11282
= 13945 8
+ 61 11282
+ 3502 13947
= 13948 606
imp 13946 13949
imp 583 13950
all 13951
+ 3509 11289
= 13953 8
+ 3513 11387
= 13955 243
imp 13954 13956
imp 611 13957
all 13958
all 13959
spec 5131 13932 5132
spec 13960 57 13961
spec 13952 7075 13962
spec 13944 0 13963
mp 583 13964 666
+ 61 598
+ 772 13966
= 13967 7124
imp 5798 13968
imp 583 13969
+ 61 613
+ 782 13971
= 13972 606
imp 5804 13973
imp 583 13974
all 13975
+ 794 11427
= 13977 243
imp 5811 13978
imp 611 13979
all 13980
all 13981
spec 3565 584 3566
spec 13982 57 13983
spec 13976 588 13984
spec 13970 8 13985
mp 583 13986 666
mp 5796 13987 5852
mp 13936 13965 13988
= 12 13933
= 13794 3581
imp 570 13991
imp 3580 13992
= 13805 11
imp 10450 13994
imp 875 13995
all 13996
spec 3595 12 3596
spec 13997 3483 13998
spec 13993 13933 13999
mp 3578 14000 3640
+ 3860 7577
+ 707 914
= 14003 13932
+ 2969 3489
= 14005 13937
+ 3868 7587
= 14007 13940
imp 14006 14008
imp 583 14009
= 11838 8
+ 3876 7597
= 14012 606
imp 14011 14013
imp 583 14014
all 14015
= 11840 8
= 11842 243
imp 14017 14018
imp 611 14019
all 14020
all 14021
spec 7113 914 7114
spec 14022 57 14023
spec 14016 13932 14024
spec 14010 0 14025
mp 583 14026 666
+ 603 773
= 14028 13966
imp 4073 14029
imp 583 14030
+ 618 783
= 14032 606
imp 990 14033
imp 583 14034
all 14035
= 11867 243
imp 4082 14037
imp 611 14038
all 14039
all 14040
spec 7152 760 7153
spec 14041 57 14042
spec 14036 584 14043
spec 14031 8 14044
mp 583 14045 666
mp 973 14046 4097
mp 14004 14027 14047
= 572 3985
imp 709 14049
imp 3984 14050
spec 720 3860 728
spec 14051 7577 14052
mp 3982 14053 4005
mp 7690 14054 7771
subst 573 14002 13933 14048 14055
subst 570 571 13933 14056 947
mp 13990 14001 14057
subst 13918 13934 7076 13989 14058
mp 13917 13931 14059
subst 13916 7077 6698 7179 14060
spec 223 460 524
subst 13816 13914 6698 14061 14062
mp 13900 13913 14063
subst 13899 13159 13153 13257 14064
spec 223 461 524
subst 13896 13897 13153 14065 14066
mp 13874 13895 14067
mp 6150 14068 6464
subst 13873 13379 13153 13496 14069
subst 13873 13153 13141 13378 14070
mp 13870 13871 14071
intro 14072
mp 13837 13868 14073
mp 13824 14074 524
mp 13832 13833 14075
intro 14076
mp 13825 13826 14077
mp 13804 13820 14078
= 13828 13055
imp 14080 95
all 14081
imp 14082 95
imp 14083 95
imp 13847 95
imp 14085 13815
spec 280 461 524
spec 14086 455 14087
= 13083 13827
imp 14089 95
all 14090
imp 14091 95
= 13091 13838
imp 14093 95
all 14094
imp 14095 95
imp 13847 13095
imp 14096 14097
spec 13743 13865 13744
spec 14098 455 14099
= 13747 13865
spec 14090 1 524
= 0 13827
refl 13865
law 14104
subst 14103 13865 13153 14067 14105
subst 13751 13153 13865 14106 13780
mp 14101 14102 14107
intro 14108
mp 14092 14100 14109
mp 14083 14110 524
mp 13718 13719 14111
intro 14112
mp 14084 14088 14113
mp 13799 14079 14114
gen 14115
gen 14116
gen 14117
mp 465 524 14118
+ 2921 128
+ 14120 303
+ 14121 0
s 3590
+ 8 128
s 14124
+ 14123 14125
s 14126
= 14122 14127
imp 14128 95
all 14129
imp 14130 95
+ 14127 0
= 14132 14121
imp 14133 95
all 14134
imp 14135 95
+ 232 113
s 14137
+ 20 233
s 14139
+ 14138 14140
s 14141
+ 14142 0
= 14143 8
imp 14144 95
all 14145
imp 14146 95
= 11 14142
imp 14148 95
all 14149
imp 14150 95
= 14127 0
imp 14151 14152
imp 14147 14153
spec 203 472 524
spec 14154 474 14155
s 14121
+ 14157 0
= 14158 14127
imp 14159 95
all 14160
imp 14161 95
imp 14162 95
+ 7436 233
+ 14164 303
s 14165
+ 14166 0
= 14167 8
imp 14168 95
all 14169
imp 14170 95
imp 14171 95
= 11 14165
imp 14173 95
all 14174
imp 14175 95
imp 14172 14176
spec 280 474 524
spec 14177 472 14178
+ 113 14127
s 14180
+ 14181 0
= 14182 14180
imp 14183 95
all 14184
imp 14185 95
+ 20 472
spec 173 14187 524
+ 282 14157
+ 14189 0
= 14190 14180
imp 14191 95
all 14192
imp 14193 95
= 14182 14189
imp 14195 95
all 14196
imp 14197 95
+ 128 14142
s 14199
+ 14200 0
+ 443 14166
= 14201 14202
imp 14203 95
all 14204
imp 14205 95
+ 14202 0
= 14207 8
imp 14208 95
all 14209
imp 14210 95
= 14201 8
imp 14212 95
all 14213
imp 14214 95
imp 14211 14215
imp 14206 14216
+ 9351 128
s 14218
+ 113 232
s 14220
+ 14219 14221
s 14222
+ 233 14223
s 14224
+ 14225 0
= 14226 20
imp 14227 95
all 14228
imp 14229 95
= 14226 8
imp 14231 95
all 14232
imp 14233 95
imp 109 14234
imp 14230 14235
all 14236
s 474
+ 12 14238
s 14187
spec 126 14240 524
spec 14237 14239 14241
spec 14217 14187 14242
+ 14240 1
= 14244 14239
spec 14196 1 524
+ 14181 1
= 14247 0
+ 614 1535
+ 599 14249
+ 585 14250
+ 566 14251
+ 61 14252
= 0 14189
= 14189 0
+ 585 13389
+ 574 14256
+ 54 14257
+ 10253 14258
+ 10252 14257
= 14260 14252
+ 599 13399
+ 225 14262
+ 10259 14263
+ 790 1535
+ 614 14265
+ 599 14266
+ 585 14267
= 14264 14268
+ 54 14263
+ 10263 14270
+ 61 14268
= 14271 14272
imp 14269 14273
imp 669 14274
+ 614 13410
+ 597 14276
+ 10270 14277
= 14278 8
+ 54 14277
+ 10274 14280
= 14281 606
imp 14279 14282
imp 669 14283
all 14284
+ 9419 325
+ 3521 14286
+ 790 14287
+ 612 14288
+ 10284 14289
= 14290 8
+ 54 14289
+ 10288 14292
= 14293 243
imp 14291 14294
imp 820 14295
all 14296
all 14297
+ 790 10298
+ 14299 113
= 14300 8
+ 61 14299
+ 14302 828
= 14303 243
imp 14301 14304
imp 820 14305
all 14306
all 14307
all 14308
spec 844 10252 857
spec 14309 14257 14310
spec 14298 57 14311
spec 14285 14252 14312
spec 14275 0 14313
mp 669 14314 702
+ 10249 14256
= 14316 14251
+ 10257 14262
= 14318 14267
+ 54 14262
+ 10321 14320
+ 61 14267
= 14321 14322
imp 14319 14323
imp 669 14324
+ 10268 14276
= 14326 8
+ 54 14276
+ 10329 14328
= 14329 606
imp 14327 14330
imp 669 14331
all 14332
+ 10282 14288
= 14334 8
+ 54 14288
+ 10338 14336
= 14337 243
imp 14335 14338
imp 820 14339
all 14340
all 14341
+ 61 10298
+ 14343 828
= 14344 243
imp 10346 14345
imp 820 14346
all 14347
all 14348
all 14349
spec 844 10249 857
spec 14350 14256 14351
spec 14342 57 14352
spec 14333 14251 14353
spec 14325 8 14354
mp 669 14355 702
+ 2984 13389
= 14357 14250
+ 2997 13399
= 14359 14266
+ 3884 13402
+ 61 14266
= 14361 14362
imp 14360 14363
imp 583 14364
+ 3893 13410
= 14366 8
+ 3896 13413
= 14368 606
imp 14367 14369
imp 583 14370
all 14371
+ 10281 14287
= 14373 8
+ 61 14287
+ 10375 14375
= 14376 243
imp 14374 14377
imp 611 14378
all 14379
all 14380
spec 11218 13389 11219
spec 14381 57 14382
spec 14372 14250 14383
spec 14365 20 14384
mp 583 14385 666
+ 613 13388
= 14387 14249
+ 627 13398
= 14389 14265
+ 630 13445
+ 61 14265
= 14391 14392
imp 14390 14393
imp 583 14394
+ 3892 13409
= 14396 8
+ 3936 13454
= 14398 606
imp 14397 14399
imp 583 14400
all 14401
+ 10280 14286
= 14403 8
+ 61 14286
+ 10412 14405
= 14406 243
imp 14404 14407
imp 611 14408
all 14409
all 14410
spec 11253 13388 11254
spec 14411 57 14412
spec 14402 14249 14413
spec 14395 113 14414
mp 583 14415 666
+ 670 13223
+ 61 1535
= 14417 14418
imp 2282 14419
imp 583 14420
= 14417 606
imp 2291 14422
imp 583 14423
all 14424
= 14417 243
imp 2291 14426
imp 611 14427
all 14428
all 14429
spec 695 325 696
spec 14430 57 14431
spec 14425 1535 14432
spec 14421 128 14433
mp 583 14434 666
mp 2282 14435 2345
mp 14388 14416 14436
mp 14358 14386 14437
mp 14317 14356 14438
mp 14261 14315 14439
= 14238 14258
+ 566 10259
= 282 14442
= 14157 0
+ 14442 0
= 14189 14445
imp 14444 14446
imp 14443 14447
= 14166 0
= 14202 11
imp 14449 14450
imp 9148 14451
all 14452
spec 9160 14238 9161
spec 14453 10253 14454
spec 14448 14258 14455
mp 10442 14456 10898
+ 57 474
+ 57 14121
= 14459 0
+ 574 9377
+ 54 14461
+ 10251 14462
+ 10250 14461
= 14464 14257
+ 225 9396
+ 10258 14466
= 14467 14263
+ 54 14466
+ 10262 14469
= 14470 14270
imp 14468 14471
imp 809 14472
+ 597 10919
+ 10269 14474
= 14475 8
+ 54 14474
+ 10273 14477
= 14478 983
imp 14476 14479
imp 809 14480
all 14481
+ 612 10932
+ 10283 14483
= 14484 8
+ 54 14483
+ 10287 14486
= 14487 243
imp 14485 14488
imp 988 14489
all 14490
all 14491
spec 11792 14461 11793
spec 14492 1 14493
spec 14482 14257 14494
spec 14473 0 14495
mp 809 14496 864
+ 10249 9377
= 14498 14256
+ 10257 9396
= 14500 14262
+ 54 9396
+ 10320 14502
= 14503 14320
imp 14501 14504
imp 809 14505
+ 10268 10919
= 14507 8
+ 54 10919
+ 10328 14509
= 14510 983
imp 14508 14511
imp 809 14512
all 14513
+ 10282 10932
= 14515 8
+ 54 10932
+ 10337 14517
= 14518 243
imp 14516 14519
imp 988 14520
all 14521
all 14522
spec 11831 9377 11832
spec 14523 1 14524
spec 14514 14256 14525
spec 14506 8 14526
mp 809 14527 864
= 13171 13389
= 13178 13399
= 13180 13402
imp 14530 14531
imp 583 14532
+ 3893 6960
= 14534 8
+ 3896 6963
= 14536 606
imp 14535 14537
imp 583 14538
all 14539
+ 10281 10931
= 14541 8
+ 10375 11019
= 14543 243
imp 14542 14544
imp 611 14545
all 14546
all 14547
spec 11218 6939 11219
spec 14548 57 14549
spec 14540 13389 14550
spec 14533 20 14551
mp 583 14552 666
= 13200 13388
= 13207 13398
= 13209 13445
imp 14555 14556
imp 583 14557
+ 3892 6959
= 14559 8
+ 3936 7004
= 14561 606
imp 14560 14562
imp 583 14563
all 14564
+ 10280 10930
= 14566 8
+ 10412 11056
= 14568 243
imp 14567 14569
imp 611 14570
all 14571
all 14572
spec 11253 6938 11254
spec 14573 57 14574
spec 14565 13388 14575
spec 14558 113 14576
mp 583 14577 666
spec 13226 128 13239
mp 583 14579 666
mp 13221 14580 13254
mp 14554 14578 14581
mp 14529 14553 14582
mp 14499 14528 14583
mp 14465 14497 14584
= 474 14462
= 14121 0
= 14459 10446
imp 14587 14588
imp 10445 14589
= 14165 0
+ 57 14165
= 14592 11
imp 14591 14593
imp 714 14594
all 14595
spec 726 474 727
spec 14596 10251 14597
spec 14590 14462 14598
mp 10443 14599 10488
+ 574 9385
+ 54 14601
+ 9384 14602
+ 9383 14601
= 14604 14461
+ 225 9393
+ 9392 14606
= 14607 14466
+ 54 14606
+ 9399 14609
= 14610 14469
imp 14608 14611
imp 809 14612
+ 597 9408
+ 9407 14614
= 14615 8
+ 54 14614
+ 9412 14617
= 14618 983
imp 14616 14619
imp 809 14620
all 14621
+ 612 9427
+ 9423 14623
= 14624 8
+ 54 14623
+ 9431 14626
= 14627 243
imp 14625 14628
imp 988 14629
all 14630
all 14631
+ 9447 828
= 14633 243
imp 9446 14634
imp 988 14635
all 14636
all 14637
all 14638
spec 1012 9383 1013
spec 14639 14601 14640
spec 14632 1 14641
spec 14622 14461 14642
spec 14613 0 14643
mp 809 14644 864
+ 54 9393
+ 9465 14646
= 14647 14502
imp 9464 14648
imp 809 14649
+ 54 9408
+ 9474 14651
= 14652 983
imp 9473 14653
imp 809 14654
all 14655
+ 54 9427
+ 9483 14657
= 14658 243
imp 9482 14659
imp 988 14660
all 14661
all 14662
+ 9493 828
= 14664 243
imp 9492 14665
imp 988 14666
all 14667
all 14668
all 14669
spec 1012 9382 1013
spec 14670 9385 14671
spec 14663 1 14672
spec 14656 9377 14673
spec 14650 8 14674
mp 809 14675 864
mp 9462 14676 9587
mp 14605 14645 14677
= 303 14602
= 473 9384
= 14120 9592
= 14121 9595
imp 3828 14682
imp 14681 14683
= 14164 8
= 14165 11
imp 3828 14686
imp 14685 14687
all 14688
+ 9351 233
+ 14690 232
= 14691 8
+ 14691 20
= 14693 11
imp 213 14694
imp 14692 14695
all 14696
all 14697
spec 220 473 524
spec 14698 303 14699
spec 14689 9384 14700
spec 14684 14602 14701
= 14120 0
+ 585 3498
+ 574 14704
+ 54 14705
+ 14706 9836
+ 14705 9835
= 14708 9383
+ 599 3509
+ 225 14710
+ 14711 9843
= 14712 9392
+ 54 14711
+ 14714 9847
= 14715 9399
imp 14713 14716
imp 809 14717
+ 614 3523
+ 597 14719
+ 14720 9855
= 14721 8
+ 54 14720
+ 14723 9859
= 14724 983
imp 14722 14725
imp 809 14726
all 14727
+ 790 9865
+ 612 14729
+ 14730 9870
= 14731 8
+ 54 14730
+ 14733 9874
= 14734 243
imp 14732 14735
imp 988 14736
all 14737
all 14738
+ 3521 9881
+ 626 14740
+ 14741 113
= 14742 8
+ 54 14741
+ 14744 828
= 14745 243
imp 14743 14746
imp 988 14747
all 14748
all 14749
all 14750
spec 1012 14705 1013
spec 14751 9835 14752
spec 14739 1 14753
spec 14728 9383 14754
spec 14718 0 14755
mp 809 14756 864
+ 14704 9834
= 14758 9382
+ 14710 9842
= 14760 9391
+ 54 14710
+ 14762 9905
= 14763 9465
imp 14761 14764
imp 809 14765
+ 14719 9854
= 14767 8
+ 54 14719
+ 14769 9913
= 14770 983
imp 14768 14771
imp 809 14772
all 14773
+ 14729 9869
= 14775 8
+ 54 14729
+ 14777 9922
= 14778 243
imp 14776 14779
imp 988 14780
all 14781
all 14782
+ 14740 113
= 14784 8
+ 54 14740
+ 14786 828
= 14787 243
imp 14785 14788
imp 988 14789
all 14790
all 14791
all 14792
spec 1012 14704 1013
spec 14793 9834 14794
spec 14783 1 14795
spec 14774 9382 14796
spec 14766 8 14797
mp 809 14798 864
+ 5048 3514
= 14800 6725
imp 9946 14801
imp 669 14802
+ 61 3523
+ 14804 6865
= 14805 606
imp 9951 14806
imp 669 14807
all 14808
+ 61 9865
+ 14810 9960
= 14811 243
imp 9958 14812
imp 820 14813
all 14814
all 14815
+ 61 9881
+ 14817 828
= 14818 243
imp 9968 14819
imp 820 14820
all 14821
all 14822
all 14823
spec 844 3498 857
spec 14824 3499 14825
spec 14816 57 14826
spec 14809 3351 14827
spec 14803 20 14828
mp 669 14829 702
mp 9945 14830 10013
mp 14759 14799 14831
mp 14709 14757 14832
= 134 14706
+ 574 14711
= 2921 14835
+ 14835 0
= 14120 14837
imp 4703 14838
imp 14836 14839
= 7436 8
= 14164 11
imp 9276 14842
imp 14841 14843
all 14844
= 14690 8
+ 14690 20
= 14847 11
imp 213 14848
imp 14846 14849
all 14850
all 14851
spec 220 134 524
spec 14852 113 14853
spec 14845 14706 14854
spec 14840 9836 14855
= 2921 0
+ 9833 9624
+ 9832 9623
= 14859 14705
+ 9841 9631
= 14861 14711
+ 9846 9635
= 14863 14714
imp 14862 14864
imp 809 14865
+ 9853 9643
= 14867 8
+ 9858 9647
= 14869 983
imp 14868 14870
imp 809 14871
all 14872
+ 9867 9658
= 14874 8
+ 9873 9662
= 14876 243
imp 14875 14877
imp 988 14878
all 14879
all 14880
spec 9893 9623 9894
spec 14881 1 14882
spec 14873 14705 14883
spec 14866 0 14884
mp 809 14885 864
+ 9831 9622
= 14887 14704
+ 9840 9630
= 14889 14710
+ 9904 9692
= 14891 14762
imp 14890 14892
imp 809 14893
+ 9852 9642
= 14895 8
+ 9912 9700
= 14897 983
imp 14896 14898
imp 809 14899
all 14900
+ 9866 9657
= 14902 8
+ 9921 9709
= 14904 243
imp 14903 14905
imp 988 14906
all 14907
all 14908
spec 9938 9622 9939
spec 14909 1 14910
spec 14901 14704 14911
spec 14894 8 14912
mp 809 14913 864
= 5110 3498
= 5117 3509
= 5119 5048
imp 14916 14917
imp 583 14918
+ 3523 6344
= 14920 8
+ 3526 7305
= 14922 606
imp 14921 14923
imp 583 14924
all 14925
+ 9865 9656
= 14927 8
+ 9959 9751
= 14929 243
imp 14928 14930
imp 611 14931
all 14932
all 14933
+ 9969 631
= 14935 243
imp 9968 14936
imp 611 14937
all 14938
all 14939
all 14940
spec 647 3498 660
spec 14941 4041 14942
spec 14934 57 14943
spec 14926 3498 14944
spec 14919 20 14945
mp 583 14946 666
= 5147 794
imp 9773 14948
imp 809 14949
+ 3558 6384
= 14951 983
imp 9779 14952
imp 809 14953
all 14954
+ 9991 9787
= 14956 243
imp 9786 14957
imp 988 14958
all 14959
all 14960
+ 9999 828
= 14962 243
imp 9568 14963
imp 988 14964
all 14965
all 14966
all 14967
spec 1012 615 1013
spec 14968 779 14969
spec 14961 1 14970
spec 14955 615 14971
spec 14950 113 14972
mp 809 14973 864
mp 9772 14974 9801
mp 14915 14947 14975
mp 14888 14914 14976
mp 14860 14886 14977
= 2921 10021
imp 1154 14979
imp 10020 14980
= 7436 11
imp 4703 14982
imp 10025 14983
all 14984
spec 10036 20 10037
spec 14985 9833 14986
spec 14981 9624 14987
mp 10018 14988 10110
mp 9806 14989 10242
subst 14857 14858 14706 14978 14990
mp 14834 14856 14991
mp 10017 14992 10181
subst 14703 14707 9384 14833 14993
mp 14680 14702 14994
= 303 14601
spec 3835 14601 3836
= 303 9385
spec 3840 9385 3841
= 303 5208
spec 3844 5208 3850
= 303 4232
= 303 3845
imp 3828 15003
spec 10471 303 10472
spec 15004 4232 15005
= 303 10468
imp 3828 15007
spec 10480 303 10481
spec 15008 303 15009
mp 3809 15010 3853
mp 15002 15006 15011
mp 15000 15001 15012
mp 14998 14999 15013
mp 14996 14997 15014
mp 14679 14995 15015
subst 14587 14603 14462 14678 15016
mp 14586 14600 15017
subst 14460 14463 14258 14585 15018
spec 223 474 524
subst 14444 14458 14258 15019 15020
mp 14441 14457 15021
subst 14255 14259 14253 14440 15022
refl 14239
law 15024
subst 14254 14239 14253 15023 15025
+ 14253 10908
+ 14252 10630
= 15028 14252
+ 14268 10635
= 15030 14268
+ 14272 10914
= 15032 14272
imp 15031 15033
imp 669 15034
+ 3521 1535
+ 790 15036
+ 614 15037
+ 599 15038
+ 15039 10644
= 15040 8
+ 61 15039
+ 15042 10924
= 15043 606
imp 15041 15044
imp 669 15045
all 15046
+ 9419 1535
+ 3521 15048
+ 790 15049
+ 614 15050
+ 15051 10654
= 15052 8
+ 61 15051
+ 15054 10937
= 15055 243
imp 15053 15056
imp 820 15057
all 15058
all 15059
+ 9440 1535
+ 9419 15061
+ 3521 15062
+ 790 15063
+ 15064 113
= 15065 8
+ 61 15064
+ 15067 828
= 15068 243
imp 15066 15069
imp 820 15070
all 15071
all 15072
all 15073
spec 844 14252 857
spec 15074 10630 15075
spec 15060 57 15076
spec 15047 14252 15077
spec 15035 0 15078
mp 669 15079 702
+ 14251 10490
= 15081 14251
+ 14267 10496
= 15083 14267
+ 14322 10689
= 15085 14322
imp 15084 15086
imp 669 15087
+ 15038 10505
= 15089 8
+ 61 15038
+ 15091 10696
= 15092 606
imp 15090 15093
imp 669 15094
all 15095
+ 15050 10515
= 15097 8
+ 61 15050
+ 15099 10704
= 15100 243
imp 15098 15101
imp 820 15102
all 15103
all 15104
+ 15063 113
= 15106 8
+ 61 15063
+ 15108 828
= 15109 243
imp 15107 15110
imp 820 15111
all 15112
all 15113
all 15114
spec 844 14251 857
spec 15115 10490 15116
spec 15105 57 15117
spec 15096 14251 15118
spec 15088 8 15119
mp 669 15120 702
+ 14250 4041
= 15122 14250
+ 14266 4050
= 15124 14266
+ 14362 6081
= 15126 14362
imp 15125 15127
imp 669 15128
+ 15037 6344
= 15130 8
+ 61 15037
+ 15132 10570
= 15133 606
imp 15131 15134
imp 669 15135
all 15136
+ 15049 9656
= 15138 8
+ 61 15049
+ 15140 10578
= 15141 243
imp 15139 15142
imp 820 15143
all 15144
all 15145
+ 15062 113
= 15147 8
+ 61 15062
+ 15149 828
= 15150 243
imp 15148 15151
imp 820 15152
all 15153
all 15154
all 15155
spec 844 14250 857
spec 15156 4041 15157
spec 15146 57 15158
spec 15137 14250 15159
spec 15129 20 15160
mp 669 15161 702
+ 14249 779
= 15163 14249
+ 14265 1104
= 15165 14265
+ 14392 4083
= 15167 14392
imp 15166 15168
imp 669 15169
+ 15036 5911
= 15171 8
+ 61 15036
+ 15173 6384
= 15174 606
imp 15172 15175
imp 669 15176
all 15177
+ 15048 9655
= 15179 8
+ 61 15048
+ 15181 9787
= 15182 243
imp 15180 15183
imp 820 15184
all 15185
all 15186
+ 15061 113
= 15188 8
+ 61 15061
+ 15190 828
= 15191 243
imp 15189 15192
imp 820 15193
all 15194
all 15195
all 15196
spec 844 14249 857
spec 15197 779 15198
spec 15187 57 15199
spec 15178 14249 15200
spec 15170 113 15201
mp 669 15202 702
+ 14418 810
= 15204 14418
imp 3030 15205
imp 669 15206
= 15204 606
imp 4657 15208
imp 669 15209
all 15210
= 15204 243
imp 4657 15212
imp 820 15213
all 15214
all 15215
+ 14418 828
= 15217 243
imp 4669 15218
imp 820 15219
all 15220
all 15221
all 15222
spec 844 1535 857
spec 15223 1 15224
spec 15216 57 15225
spec 15211 1535 15226
spec 15207 128 15227
mp 669 15228 702
mp 3030 15229 3096
mp 15164 15203 15230
mp 15123 15162 15231
mp 15082 15121 15232
mp 15029 15080 15233
= 14240 14253
+ 566 14268
= 14181 15236
+ 15236 0
= 14247 15238
imp 1049 15239
imp 15237 15240
= 14200 8
+ 14200 1
= 15243 11
imp 1049 15244
imp 15242 15245
all 15246
= 14225 8
+ 14225 20
= 15249 11
imp 213 15250
imp 15248 15251
all 15252
all 15253
spec 220 14240 524
spec 15254 1 15255
spec 15247 14253 15256
spec 15241 10908 15257
= 14181 0
+ 57 14187
+ 57 14180
= 15261 0
+ 566 14256
+ 61 15263
+ 10251 15264
+ 10250 15263
= 15266 14252
+ 585 14262
+ 10258 15268
= 15269 14268
+ 61 15268
+ 10262 15271
= 15272 14272
imp 15270 15273
imp 583 15274
+ 599 14276
+ 10269 15276
= 15277 8
+ 61 15276
+ 10273 15279
= 15280 606
imp 15278 15281
imp 583 15282
all 15283
+ 614 14288
+ 10283 15285
= 15286 8
+ 61 15285
+ 10287 15288
= 15289 243
imp 15287 15290
imp 611 15291
all 15292
all 15293
spec 10309 15263 10310
spec 15294 57 15295
spec 15284 14252 15296
spec 15275 0 15297
mp 583 15298 666
+ 61 14262
+ 10320 15300
= 15301 14322
imp 14319 15302
imp 583 15303
+ 61 14276
+ 10328 15305
= 15306 606
imp 14327 15307
imp 583 15308
all 15309
+ 61 14288
+ 10337 15311
= 15312 243
imp 14335 15313
imp 611 15314
all 15315
all 15316
spec 10354 14256 10355
spec 15317 57 15318
spec 15310 14251 15319
spec 15304 8 15320
mp 583 15321 666
mp 14317 15322 14438
mp 15267 15299 15323
= 14187 15264
= 14180 0
= 15261 10446
imp 15326 15327
imp 10445 15328
= 14199 0
+ 57 14199
= 15331 11
imp 15330 15332
imp 714 15333
all 15334
spec 726 14187 727
spec 15335 10251 15336
spec 15329 15264 15337
mp 10443 15338 10488
+ 225 13389
+ 566 15340
+ 61 15341
+ 9624 15342
+ 9623 15341
= 15344 15263
+ 597 13399
+ 585 15346
+ 9631 15347
= 15348 15268
+ 61 15347
+ 9635 15350
= 15351 15271
imp 15349 15352
imp 583 15353
+ 612 13410
+ 599 15355
+ 9643 15356
= 15357 8
+ 61 15356
+ 9647 15359
= 15360 606
imp 15358 15361
imp 583 15362
all 15363
+ 626 14287
+ 614 15365
+ 9658 15366
= 15367 8
+ 61 15366
+ 9662 15369
= 15370 243
imp 15368 15371
imp 611 15372
all 15373
all 15374
+ 3521 10666
+ 626 15376
+ 15377 113
= 15378 8
+ 54 15377
+ 15380 631
= 15381 243
imp 15379 15382
imp 611 15383
all 15384
all 15385
all 15386
spec 647 9623 660
spec 15387 15341 15388
spec 15375 57 15389
spec 15364 15263 15390
spec 15354 0 15391
mp 583 15392 666
+ 9622 15340
= 15394 14256
+ 9630 15346
= 15396 14262
+ 61 15346
+ 9692 15398
= 15399 15300
imp 15397 15400
imp 583 15401
+ 9642 15355
= 15403 8
+ 61 15355
+ 9700 15405
= 15406 606
imp 15404 15407
imp 583 15408
all 15409
+ 9657 15365
= 15411 8
+ 61 15365
+ 9709 15413
= 15414 243
imp 15412 15415
imp 611 15416
all 15417
all 15418
+ 15376 113
= 15420 8
+ 54 15376
+ 15422 631
= 15423 243
imp 15421 15424
imp 611 15425
all 15426
all 15427
all 15428
spec 647 9622 660
spec 15429 15340 15430
spec 15419 57 15431
spec 15410 14256 15432
spec 15402 8 15433
mp 583 15434 666
+ 4041 13389
= 15436 13389
+ 4050 13399
= 15438 13399
+ 54 13399
+ 4128 15440
= 15441 13402
imp 15439 15442
imp 669 15443
+ 6344 13410
= 15445 8
+ 54 13410
+ 7305 15447
= 15448 606
imp 15446 15449
imp 669 15450
all 15451
+ 9656 14287
= 15453 8
+ 54 14287
+ 9751 15455
= 15456 243
imp 15454 15457
imp 820 15458
all 15459
all 15460
+ 61 10666
+ 15462 828
= 15463 243
imp 10751 15464
imp 820 15465
all 15466
all 15467
all 15468
spec 844 4041 857
spec 15469 13389 15470
spec 15461 57 15471
spec 15452 13389 15472
spec 15444 20 15473
mp 669 15474 702
+ 779 13388
= 15476 13388
+ 1104 13398
= 15478 13398
+ 4083 13445
= 15480 13445
imp 15479 15481
imp 583 15482
+ 5911 13409
= 15484 8
+ 6384 13454
= 15486 606
imp 15485 15487
imp 583 15488
all 15489
+ 9655 14286
= 15491 8
+ 9787 14405
= 15493 243
imp 15492 15494
imp 611 15495
all 15496
all 15497
+ 10789 631
= 15499 243
imp 10788 15500
imp 611 15501
all 15502
all 15503
all 15504
spec 647 779 660
spec 15505 13388 15506
spec 15498 57 15507
spec 15490 13388 15508
spec 15483 113 15509
mp 583 15510 666
+ 810 13223
= 15512 13223
imp 1562 15513
imp 583 15514
= 1561 8
= 15512 606
imp 15516 15517
imp 583 15518
all 15519
= 15512 243
imp 15516 15521
imp 611 15522
all 15523
all 15524
spec 1140 325 1141
spec 15525 57 15526
spec 15520 325 15527
spec 15515 128 15528
mp 583 15529 666
mp 1562 15530 1627
mp 15477 15511 15531
mp 15437 15475 15532
mp 15395 15435 15533
mp 15345 15393 15534
= 472 15342
= 113 10185
+ 10185 0
= 14180 15538
imp 14152 15539
imp 15537 15540
= 14142 0
= 14199 11
imp 15542 15543
imp 875 15544
all 15545
spec 3595 472 3596
spec 15546 9624 15547
spec 15541 15342 15548
mp 9806 15549 10242
+ 57 471
+ 57 14126
= 15552 0
+ 225 6939
+ 566 15554
+ 61 15555
+ 10251 15556
+ 10250 15555
= 15558 15341
+ 597 6949
+ 585 15560
+ 10258 15561
= 15562 15347
+ 61 15561
+ 10262 15564
= 15565 15350
imp 15563 15566
imp 583 15567
+ 612 6960
+ 599 15569
+ 10269 15570
= 15571 8
+ 61 15570
+ 10273 15573
= 15574 606
imp 15572 15575
imp 583 15576
all 15577
+ 626 10931
+ 614 15579
+ 10283 15580
= 15581 8
+ 61 15580
+ 10287 15583
= 15584 243
imp 15582 15585
imp 611 15586
all 15587
all 15588
spec 10309 15555 10310
spec 15589 57 15590
spec 15578 15341 15591
spec 15568 0 15592
mp 583 15593 666
+ 10249 15554
= 15595 15340
+ 10257 15560
= 15597 15346
+ 61 15560
+ 10320 15599
= 15600 15398
imp 15598 15601
imp 583 15602
+ 10268 15569
= 15604 8
+ 61 15569
+ 10328 15606
= 15607 606
imp 15605 15608
imp 583 15609
all 15610
+ 10282 15579
= 15612 8
+ 61 15579
+ 10337 15614
= 15615 243
imp 15613 15616
imp 611 15617
all 15618
all 15619
spec 10354 15554 10355
spec 15620 57 15621
spec 15611 15340 15622
spec 15603 8 15623
mp 583 15624 666
+ 54 6949
+ 3884 15626
= 15627 15440
imp 14530 15628
imp 809 15629
+ 54 6960
+ 3896 15631
= 15632 983
imp 14535 15633
imp 809 15634
all 15635
+ 54 10931
+ 10375 15637
= 15638 243
imp 14542 15639
imp 988 15640
all 15641
all 15642
spec 10391 6939 10392
spec 15643 1 15644
spec 15636 13389 15645
spec 15630 20 15646
mp 809 15647 864
mp 14529 15648 14582
mp 15596 15625 15649
mp 15559 15594 15650
= 471 15556
= 14126 0
= 15552 10446
imp 15653 15654
imp 10445 15655
= 14141 0
+ 57 14141
= 15658 11
imp 15657 15659
imp 714 15660
all 15661
spec 726 471 727
spec 15662 10251 15663
spec 15656 15556 15664
mp 10443 15665 10488
+ 566 12382
+ 54 15667
+ 225 11282
+ 574 15669
+ 61 15670
+ 15668 15671
+ 15667 15670
= 15673 15555
+ 585 12389
+ 597 11289
+ 225 15676
+ 15675 15677
= 15678 15561
+ 54 15675
+ 61 15677
+ 15680 15681
= 15682 15564
imp 15679 15683
imp 583 15684
+ 599 12399
+ 612 11299
+ 597 15687
+ 15686 15688
= 15689 8
+ 54 15686
+ 61 15688
+ 15691 15692
= 15693 606
imp 15690 15694
imp 583 15695
all 15696
+ 614 12410
+ 626 11310
+ 612 15699
+ 15698 15700
= 15701 8
+ 54 15698
+ 61 15700
+ 15703 15704
= 15705 243
imp 15702 15706
imp 611 15707
all 15708
all 15709
+ 9440 57
+ 9424 15711
+ 3891 15712
+ 790 15713
+ 15714 113
= 15715 8
+ 54 15714
+ 15717 631
= 15718 243
imp 15716 15719
imp 611 15720
all 15721
all 15722
all 15723
spec 647 15667 660
spec 15724 15670 15725
spec 15710 57 15726
spec 15697 15555 15727
spec 15685 0 15728
mp 583 15729 666
+ 12382 15669
= 15731 15554
+ 12389 15676
= 15733 15560
+ 61 12389
+ 54 15676
+ 15735 15736
= 15737 15599
imp 15734 15738
imp 669 15739
+ 12399 15687
= 15741 8
+ 61 12399
+ 54 15687
+ 15743 15744
= 15745 606
imp 15742 15746
imp 669 15747
all 15748
+ 12410 15699
= 15750 8
+ 61 12410
+ 54 15699
+ 15752 15753
= 15754 243
imp 15751 15755
imp 820 15756
all 15757
all 15758
+ 15713 113
= 15760 8
+ 61 15713
+ 15762 828
= 15763 243
imp 15761 15764
imp 820 15765
all 15766
all 15767
all 15768
spec 844 12382 857
spec 15769 15669 15770
spec 15759 57 15771
spec 15749 15554 15772
spec 15740 8 15773
mp 669 15774 702
+ 12381 11282
= 15776 6939
+ 12388 11289
= 15778 6949
+ 54 11289
+ 12461 15780
= 15781 15626
imp 15779 15782
imp 809 15783
+ 12398 11299
= 15785 8
+ 54 11299
+ 12468 15787
= 15788 983
imp 15786 15789
imp 809 15790
all 15791
+ 12409 11310
= 15793 8
+ 54 11310
+ 12476 15795
= 15796 243
imp 15794 15797
imp 988 15798
all 15799
all 15800
+ 15712 113
= 15802 8
+ 54 15712
+ 15804 828
= 15805 243
imp 15803 15806
imp 988 15807
all 15808
all 15809
all 15810
spec 1012 12381 1013
spec 15811 11282 15812
spec 15801 1 15813
spec 15792 6939 15814
spec 15784 20 15815
mp 809 15816 864
+ 2229 613
= 15818 6938
+ 2242 627
= 15820 6948
+ 12488 11427
= 15822 6995
imp 15821 15823
imp 583 15824
+ 6088 3892
= 15826 8
+ 12493 11434
= 15828 606
imp 15827 15829
imp 583 15830
all 15831
+ 11141 10280
= 15833 8
+ 12499 11442
= 15835 243
imp 15834 15836
imp 611 15837
all 15838
all 15839
+ 15711 113
= 15841 8
+ 54 15711
+ 15843 631
= 15844 243
imp 15842 15845
imp 611 15846
all 15847
all 15848
all 15849
spec 647 2229 660
spec 15850 613 15851
spec 15840 57 15852
spec 15832 6938 15853
spec 15825 113 15854
mp 583 15855 666
spec 8737 128 8749
mp 669 15857 702
mp 3950 15858 3978
mp 15819 15856 15859
mp 15777 15817 15860
mp 15732 15775 15861
mp 15674 15730 15862
= 470 15671
= 468 15668
+ 574 15675
= 14123 15866
= 14125 0
+ 15866 0
= 14126 15869
imp 15868 15870
imp 15867 15871
= 14138 8
= 14140 0
= 14141 11
imp 15874 15875
imp 15873 15876
all 15877
= 14219 8
+ 14219 20
= 15880 11
imp 213 15881
imp 15879 15882
all 15883
all 15884
spec 220 468 524
spec 15885 470 15886
spec 15878 15668 15887
spec 15872 15671 15888
= 14123 0
+ 57 467
+ 57 3590
= 15892 0
+ 566 9831
+ 54 15894
+ 10251 15895
+ 10250 15894
= 15897 15667
+ 585 9840
+ 10258 15899
= 15900 15675
+ 54 15899
+ 10262 15902
= 15903 15680
imp 15901 15904
imp 809 15905
+ 599 9852
+ 10269 15907
= 15908 8
+ 54 15907
+ 10273 15910
= 15911 983
imp 15909 15912
imp 809 15913
all 15914
+ 614 9866
+ 10283 15916
= 15917 8
+ 54 15916
+ 10287 15919
= 15920 243
imp 15918 15921
imp 988 15922
all 15923
all 15924
spec 11792 15894 11793
spec 15925 1 15926
spec 15915 15667 15927
spec 15906 0 15928
mp 809 15929 864
+ 61 9840
+ 10320 15931
= 15932 15735
imp 12563 15933
imp 583 15934
+ 61 9852
+ 10328 15936
= 15937 606
imp 12569 15938
imp 583 15939
all 15940
+ 61 9866
+ 10337 15942
= 15943 243
imp 12576 15944
imp 611 15945
all 15946
all 15947
spec 10354 9831 10355
spec 15948 57 15949
spec 15941 12382 15950
spec 15935 8 15951
mp 583 15952 666
mp 12561 15953 12637
mp 15898 15930 15954
= 467 15895
= 3590 0
= 15892 10446
imp 15957 15958
imp 10445 15959
= 14137 0
+ 57 14137
= 15962 11
imp 15961 15963
imp 714 15964
all 15965
spec 726 467 727
spec 15966 10251 15967
spec 15960 15895 15968
mp 10443 15969 10488
+ 9833 10629
+ 9832 10491
= 15972 15894
+ 9841 10497
= 15974 15899
+ 9846 10638
= 15976 15902
imp 15975 15977
imp 809 15978
+ 9853 10506
= 15980 8
+ 9858 10647
= 15982 983
imp 15981 15983
imp 809 15984
all 15985
+ 9867 10516
= 15987 8
+ 9873 10657
= 15989 243
imp 15988 15990
imp 988 15991
all 15992
all 15993
spec 9893 10491 9894
spec 15994 1 15995
spec 15986 15894 15996
spec 15979 0 15997
mp 809 15998 864
+ 9831 10490
= 16000 9831
+ 9840 10496
= 16002 9840
+ 9904 10535
= 16004 15931
imp 16003 16005
imp 583 16006
+ 9852 10505
= 16008 8
+ 9912 10542
= 16010 606
imp 16009 16011
imp 583 16012
all 16013
+ 9866 10515
= 16015 8
+ 9921 10550
= 16017 243
imp 16016 16018
imp 611 16019
all 16020
all 16021
+ 9931 631
= 16023 243
imp 9930 16024
imp 611 16025
all 16026
all 16027
all 16028
spec 647 9831 660
spec 16029 10490 16030
spec 16022 57 16031
spec 16014 9831 16032
spec 16007 8 16033
mp 583 16034 666
+ 3513 6081
= 16036 3513
imp 14916 16037
imp 809 16038
+ 3526 10570
= 16040 983
imp 14921 16041
imp 809 16042
all 16043
+ 9959 10578
= 16045 243
imp 14928 16046
imp 988 16047
all 16048
all 16049
spec 9976 4041 9977
spec 16050 1 16051
spec 16044 3498 16052
spec 16039 20 16053
mp 809 16054 864
mp 14915 16055 14975
mp 16001 16035 16056
mp 15973 15999 16057
= 3590 10021
imp 213 16059
imp 10020 16060
= 14137 11
imp 1154 16062
imp 10025 16063
all 16064
spec 10036 8 10037
spec 16065 9833 16066
spec 16061 10629 16067
mp 10018 16068 10110
mp 10811 16069 10862
subst 15957 15971 15895 16058 16070
mp 15956 15970 16071
subst 15893 15896 15668 15955 16072
spec 223 467 524
subst 15890 15891 15668 16073 16074
mp 15865 15889 16075
+ 57 469
+ 57 14124
= 16078 0
+ 61 9835
+ 10251 16080
+ 10250 9835
= 16082 15670
+ 10258 9843
= 16084 15677
+ 61 9843
+ 10262 16086
= 16087 15681
imp 16085 16088
imp 583 16089
+ 10269 9855
= 16091 8
+ 61 9855
+ 10273 16093
= 16094 606
imp 16092 16095
imp 583 16096
all 16097
+ 10283 9870
= 16099 8
+ 61 9870
+ 10287 16101
= 16102 243
imp 16100 16103
imp 611 16104
all 16105
all 16106
spec 10309 9835 10310
spec 16107 57 16108
spec 16098 15670 16109
spec 16090 0 16110
mp 583 16111 666
+ 10249 9834
= 16113 15669
+ 10257 9842
= 16115 15676
+ 10320 9905
= 16117 15736
imp 16116 16118
imp 809 16119
+ 10268 9854
= 16121 8
+ 10328 9913
= 16123 983
imp 16122 16124
imp 809 16125
all 16126
+ 10282 9869
= 16128 8
+ 10337 9922
= 16130 243
imp 16129 16131
imp 988 16132
all 16133
all 16134
spec 11831 9834 11832
spec 16135 1 16136
spec 16127 15669 16137
spec 16120 8 16138
mp 809 16139 864
+ 3884 3514
= 16141 15780
imp 11841 16142
imp 809 16143
+ 3896 6865
= 16145 983
imp 11847 16146
imp 809 16147
all 16148
+ 10375 9960
= 16150 243
imp 11854 16151
imp 988 16152
all 16153
all 16154
spec 10391 3499 10392
spec 16155 1 16156
spec 16149 11282 16157
spec 16144 20 16158
mp 809 16159 864
mp 11839 16160 11887
mp 16114 16140 16161
mp 16083 16112 16162
= 469 16080
= 14124 0
= 16078 10446
imp 16165 16166
imp 10445 16167
= 14139 0
+ 57 14139
= 16170 11
imp 16169 16171
imp 714 16172
all 16173
spec 726 469 727
spec 16174 10251 16175
spec 16168 16080 16176
mp 10443 16177 10488
+ 10631 9836
+ 10630 9835
= 16180 9835
+ 10635 9843
= 16182 9843
+ 10639 9847
= 16184 16086
imp 16183 16185
imp 669 16186
+ 10644 9855
= 16188 8
+ 10648 9859
= 16190 606
imp 16189 16191
imp 669 16192
all 16193
+ 10654 9870
= 16195 8
+ 10658 9874
= 16197 243
imp 16196 16198
imp 820 16199
all 16200
all 16201
+ 626 10667
+ 16203 113
= 16204 8
+ 61 16203
+ 16206 828
= 16207 243
imp 16205 16208
imp 820 16209
all 16210
all 16211
all 16212
spec 844 10630 857
spec 16213 9835 16214
spec 16202 57 16215
spec 16194 9835 16216
spec 16187 0 16217
mp 669 16218 702
+ 10490 9834
= 16220 9834
+ 10496 9842
= 16222 9842
+ 10689 9905
= 16224 9905
imp 16223 16225
imp 809 16226
+ 10505 9854
= 16228 8
+ 10696 9913
= 16230 983
imp 16229 16231
imp 809 16232
all 16233
+ 10515 9869
= 16235 8
+ 10704 9922
= 16237 243
imp 16236 16238
imp 988 16239
all 16240
all 16241
+ 54 10667
+ 16243 828
= 16244 243
imp 10712 16245
imp 988 16246
all 16247
all 16248
all 16249
spec 1012 10490 1013
spec 16250 9834 16251
spec 16242 1 16252
spec 16234 9834 16253
spec 16227 8 16254
mp 809 16255 864
+ 4041 3499
= 16257 3499
+ 4050 3510
= 16259 3510
+ 6081 3514
= 16261 3514
imp 16260 16262
imp 809 16263
+ 6344 6862
= 16265 8
+ 10570 6865
= 16267 983
imp 16266 16268
imp 809 16269
all 16270
+ 9656 9868
= 16272 8
+ 10578 9960
= 16274 243
imp 16273 16275
imp 988 16276
all 16277
all 16278
spec 10759 3499 10760
spec 16279 1 16280
spec 16271 3499 16281
spec 16264 20 16282
mp 809 16283 864
+ 4083 1107
= 16285 1107
imp 10767 16286
imp 583 16287
+ 6384 6892
= 16289 606
imp 10773 16290
imp 583 16291
all 16292
+ 9787 9992
= 16294 243
imp 10780 16295
imp 611 16296
all 16297
all 16298
spec 15505 779 15506
spec 16299 57 16300
spec 16293 779 16301
spec 16288 113 16302
mp 583 16303 666
mp 10766 16304 10805
mp 16258 16284 16305
mp 16221 16256 16306
mp 16181 16219 16307
= 8 10864
+ 10864 0
= 14124 16310
imp 4703 16311
imp 16309 16312
= 14139 11
imp 9276 16314
imp 40 16315
all 16316
spec 219 113 1159
spec 16317 10631 16318
spec 16313 9836 16319
mp 10810 16320 10893
mp 10017 16321 10181
subst 16165 16179 16080 16308 16322
mp 16164 16178 16323
subst 16079 16081 15671 16163 16324
spec 223 469 524
subst 15868 16077 15671 16325 16326
mp 15864 16076 16327
subst 15653 15672 15556 15863 16328
mp 15652 15666 16329
subst 15553 15557 15342 15651 16330
spec 223 471 524
subst 14152 15551 15342 16331 16332
mp 15536 15550 16333
subst 15326 15343 15264 15535 16334
mp 15325 15339 16335
subst 15262 15265 14253 15324 16336
spec 223 14187 524
subst 15259 15260 14253 16337 16338
mp 15235 15258 16339
mp 11086 16340 12113
subst 14248 15027 14253 15234 16341
subst 14248 14253 14239 15026 16342
mp 14245 14246 16343
intro 16344
mp 14198 14243 16345
= 283 113
imp 16347 95
all 16348
imp 16349 95
= 530 128
imp 16351 95
all 16352
imp 16353 95
= 14207 467
imp 16355 95
all 16356
imp 16357 95
imp 14171 16358
imp 16354 16359
+ 233 8
= 12901 16361
imp 16362 95
all 16363
imp 16364 95
imp 109 16365
imp 12958 16366
all 16367
= 12959 113
imp 16369 95
all 16370
imp 16371 95
+ 13635 0
= 16373 136
imp 16374 95
all 16375
imp 16376 95
imp 109 16377
imp 16372 16378
all 16379
all 16380
spec 145 12 524
spec 16381 20 16382
spec 16368 14238 16383
spec 16360 472 16384
= 12 20
imp 570 534
spec 111 12 524
spec 16387 20 16388
subst 13032 20 12 524 13034
mp 16386 16389 16390
mp 16350 16385 16391
mp 14162 16392 524
mp 14194 16346 16393
mp 14186 14188 16394
intro 16395
mp 14163 14179 16396
mp 14136 14156 16397
s 14127
+ 16399 0
= 16400 14121
imp 16401 95
all 16402
imp 16403 95
imp 16404 95
s 14142
+ 16406 0
= 16407 8
imp 16408 95
all 16409
imp 16410 95
imp 16411 95
imp 16412 14151
spec 280 472 524
spec 16413 474 16414
+ 282 14121
s 16416
+ 16417 0
= 16418 16416
imp 16419 95
all 16420
imp 16421 95
+ 12 474
spec 173 16423 524
+ 113 16399
+ 16425 0
= 16426 16416
imp 16427 95
all 16428
imp 16429 95
= 16418 16425
imp 16431 95
all 16432
imp 16433 95
+ 443 14165
s 16435
+ 16436 0
+ 128 16406
= 16437 16438
imp 16439 95
all 16440
imp 16441 95
+ 16438 0
= 16443 8
imp 16444 95
all 16445
imp 16446 95
= 16437 8
imp 16448 95
all 16449
imp 16450 95
imp 16447 16451
imp 16442 16452
+ 14691 303
+ 9074 16454
s 16455
+ 16456 0
= 16457 20
imp 16458 95
all 16459
imp 16460 95
= 16457 8
imp 16462 95
all 16463
imp 16464 95
imp 109 16465
imp 16461 16466
all 16467
s 472
+ 20 16469
s 16423
spec 126 16471 524
spec 16468 16470 16472
spec 16453 16423 16473
+ 16471 1
= 16475 16470
spec 16432 1 524
+ 16417 1
= 16478 0
= 0 16425
= 16425 0
+ 225 14250
+ 566 16482
+ 61 16483
+ 9624 16484
+ 9623 16483
= 16486 14252
+ 597 14266
+ 585 16488
+ 9631 16489
= 16490 14268
+ 61 16489
+ 9635 16492
= 16493 14272
imp 16491 16494
imp 583 16495
+ 612 15037
+ 599 16497
+ 9643 16498
= 16499 8
+ 61 16498
+ 9647 16501
= 16502 606
imp 16500 16503
imp 583 16504
all 16505
+ 626 15049
+ 614 16507
+ 9658 16508
= 16509 8
+ 61 16508
+ 9662 16511
= 16512 243
imp 16510 16513
imp 611 16514
all 16515
all 16516
spec 15387 16483 15388
spec 16517 57 16518
spec 16506 14252 16519
spec 16496 0 16520
mp 583 16521 666
+ 9622 16482
= 16523 14251
+ 9630 16488
= 16525 14267
+ 61 16488
+ 9692 16527
= 16528 14322
imp 16526 16529
imp 583 16530
+ 9642 16497
= 16532 8
+ 61 16497
+ 9700 16534
= 16535 606
imp 16533 16536
imp 583 16537
all 16538
+ 9657 16507
= 16540 8
+ 61 16507
+ 9709 16542
= 16543 243
imp 16541 16544
imp 611 16545
all 16546
all 16547
spec 15429 16482 15430
spec 16548 57 16549
spec 16539 14251 16550
spec 16531 8 16551
mp 583 16552 666
+ 4041 14250
= 16554 14250
+ 4050 14266
= 16556 14266
+ 54 14266
+ 4128 16558
= 16559 14362
imp 16557 16560
imp 669 16561
+ 6344 15037
= 16563 8
+ 54 15037
+ 7305 16565
= 16566 606
imp 16564 16567
imp 669 16568
all 16569
+ 9656 15049
= 16571 8
+ 54 15049
+ 9751 16573
= 16574 243
imp 16572 16575
imp 820 16576
all 16577
all 16578
spec 15469 14250 15470
spec 16579 57 16580
spec 16570 14250 16581
spec 16562 20 16582
mp 669 16583 702
+ 779 14249
= 16585 14249
+ 1104 14265
= 16587 14265
+ 4083 14392
= 16589 14392
imp 16588 16590
imp 583 16591
+ 5911 15036
= 16593 8
+ 6384 15173
= 16595 606
imp 16594 16596
imp 583 16597
all 16598
+ 9655 15048
= 16600 8
+ 9787 15181
= 16602 243
imp 16601 16603
imp 611 16604
all 16605
all 16606
spec 15505 14249 15506
spec 16607 57 16608
spec 16599 14249 16609
spec 16592 113 16610
mp 583 16611 666
+ 810 14418
= 16613 14418
imp 4278 16614
imp 583 16615
= 4277 8
= 16613 606
imp 16617 16618
imp 583 16619
all 16620
= 16613 243
imp 16617 16622
imp 611 16623
all 16624
all 16625
spec 1140 1535 1141
spec 16626 57 16627
spec 16621 1535 16628
spec 16616 128 16629
mp 583 16630 666
mp 4278 16631 4332
mp 16586 16612 16632
mp 16555 16584 16633
mp 16524 16553 16634
mp 16487 16522 16635
= 16469 16484
= 16399 0
= 16425 15538
imp 16638 16639
imp 15537 16640
= 16406 0
= 16438 11
imp 16642 16643
imp 875 16644
all 16645
spec 3595 16469 3596
spec 16646 9624 16647
spec 16641 16484 16648
mp 9806 16649 10242
+ 57 472
+ 57 14127
= 16652 0
+ 10251 15342
+ 10250 15341
= 16655 16483
+ 10258 15347
= 16657 16489
+ 10262 15350
= 16659 16492
imp 16658 16660
imp 583 16661
+ 10269 15356
= 16663 8
+ 10273 15359
= 16665 606
imp 16664 16666
imp 583 16667
all 16668
+ 10283 15366
= 16670 8
+ 10287 15369
= 16672 243
imp 16671 16673
imp 611 16674
all 16675
all 16676
spec 10309 15341 10310
spec 16677 57 16678
spec 16669 16483 16679
spec 16662 0 16680
mp 583 16681 666
+ 10249 15340
= 16683 16482
+ 10257 15346
= 16685 16488
+ 10320 15398
= 16687 16527
imp 16686 16688
imp 583 16689
+ 10268 15355
= 16691 8
+ 10328 15405
= 16693 606
imp 16692 16694
imp 583 16695
all 16696
+ 10282 15365
= 16698 8
+ 10337 15413
= 16700 243
imp 16699 16701
imp 611 16702
all 16703
all 16704
spec 10354 15340 10355
spec 16705 57 16706
spec 16697 16482 16707
spec 16690 8 16708
mp 583 16709 666
+ 3884 15440
= 16711 16558
imp 14360 16712
imp 809 16713
+ 3896 15447
= 16715 983
imp 14367 16716
imp 809 16717
all 16718
+ 10375 15455
= 16720 243
imp 14374 16721
imp 988 16722
all 16723
all 16724
spec 10391 13389 10392
spec 16725 1 16726
spec 16719 14250 16727
spec 16714 20 16728
mp 809 16729 864
mp 14358 16730 14437
mp 16684 16710 16731
mp 16656 16682 16732
= 16652 10446
imp 14152 16734
imp 10445 16735
+ 57 14142
= 16737 11
imp 15542 16738
imp 714 16739
all 16740
spec 726 472 727
spec 16741 10251 16742
spec 16736 15342 16743
mp 10443 16744 10488
mp 15536 16745 16333
subst 16653 16654 16484 16733 16746
spec 223 472 524
subst 16638 16651 16484 16747 16748
mp 16637 16650 16749
subst 16481 16485 14253 16636 16750
refl 16470
law 16752
subst 16480 16470 14253 16751 16753
= 16471 14253
= 16417 15236
= 16478 15238
imp 1049 16757
imp 16756 16758
= 16436 8
+ 16436 1
= 16761 11
imp 1049 16762
imp 16760 16763
all 16764
= 16456 8
+ 16456 20
= 16767 11
imp 213 16768
imp 16766 16769
all 16770
all 16771
spec 220 16471 524
spec 16772 1 16773
spec 16765 14253 16774
spec 16759 10908 16775
= 16417 0
+ 57 16423
+ 57 16416
= 16779 0
= 16423 15264
= 16416 0
= 16779 10446
imp 16782 16783
imp 10445 16784
= 16435 0
+ 57 16435
= 16787 11
imp 16786 16788
imp 714 16789
all 16790
spec 726 16423 727
spec 16791 10251 16792
spec 16785 15264 16793
mp 10443 16794 10488
+ 10253 14462
+ 10252 14461
= 16797 15263
+ 10259 14466
= 16799 15268
+ 10263 14469
= 16801 15271
imp 16800 16802
imp 669 16803
+ 10270 14474
= 16805 8
+ 10274 14477
= 16807 606
imp 16806 16808
imp 669 16809
all 16810
+ 10284 14483
= 16812 8
+ 10288 14486
= 16814 243
imp 16813 16815
imp 820 16816
all 16817
all 16818
spec 14309 14461 14310
spec 16819 57 16820
spec 16811 15263 16821
spec 16804 0 16822
mp 669 16823 702
+ 10321 14502
= 16825 15300
imp 14501 16826
imp 669 16827
+ 10329 14509
= 16829 606
imp 14508 16830
imp 669 16831
all 16832
+ 10338 14517
= 16834 243
imp 14516 16835
imp 820 16836
all 16837
all 16838
spec 14350 9377 14351
spec 16839 57 16840
spec 16833 14256 16841
spec 16828 8 16842
mp 669 16843 702
mp 14499 16844 14583
mp 16798 16824 16845
= 16416 14445
imp 14587 16847
imp 14443 16848
= 16435 11
imp 14591 16850
imp 9148 16851
all 16852
spec 9160 474 9161
spec 16853 10253 16854
spec 16849 14462 16855
mp 10442 16856 10898
mp 14586 16857 15017
subst 16782 16796 15264 16846 16858
mp 16781 16795 16859
subst 16780 15265 14253 15324 16860
spec 223 16423 524
subst 16777 16778 14253 16861 16862
mp 16755 16776 16863
mp 11086 16864 12113
subst 16479 15027 14253 15234 16865
subst 16479 14253 16470 16754 16866
mp 16476 16477 16867
intro 16868
mp 16434 16474 16869
= 114 282
imp 16871 95
all 16872
imp 16873 95
= 129 443
imp 16875 95
all 16876
imp 16877 95
= 16443 9310
imp 16879 95
all 16880
imp 16881 95
imp 16411 16882
imp 16878 16883
+ 9074 8
= 7467 16885
imp 16886 95
all 16887
imp 16888 95
imp 109 16889
imp 12227 16890
all 16891
= 9267 113
imp 16893 95
all 16894
imp 16895 95
+ 12063 0
= 16897 136
imp 16898 95
all 16899
imp 16900 95
imp 109 16901
imp 16896 16902
all 16903
all 16904
spec 145 20 524
spec 16905 12 16906
spec 16892 16469 16907
spec 16884 474 16908
spec 12287 12 12288
mp 466 16910 524
mp 16874 16909 16911
mp 16404 16912 524
mp 16430 16870 16913
mp 16422 16424 16914
intro 16915
mp 16405 16415 16916
mp 14131 16398 16917
intro 16918
gen 16919
gen 16920
gen 16921
gen 16922
gen 16923
mp 481 14119 16924
intro 16925
mp 484 13793 16926
intro 16927
mp 487 13053 16928
intro 16929
mp 490 9258 16930
intro 16931
mp 493 9016 16932
intro 16933
mp 496 8858 16934
intro 16935
mp 499 8653 16936
intro 16937
mp 502 8422 16938
intro 16939
mp 505 7493 16940
intro 16941
mp 508 6615 16942
intro 16943
mp 511 5674 16944
intro 16945
mp 514 2857 16946
intro 16947
mp 517 1468 16948
intro 16949
mp 520 1178 16950
intro 16951
mp 523 524 16952
= 5 20
imp 16954 95
all 16955
imp 16956 95
= 28 1
imp 16958 95
all 16959
imp 16960 95
imp 12900 213
imp 122 16962
spec 203 8 524
spec 16963 1 16964
imp 298 95
imp 302 95
= 11 1
imp 16968 95
all 16969
imp 16970 95
imp 16967 16971
spec 280 1 524
spec 16972 8 16973
= 8442 721
imp 16975 95
all 16976
imp 16977 95
spec 173 1188 524
+ 282 57
+ 16980 0
= 16981 721
imp 16982 95
all 16983
imp 16984 95
= 8442 16980
imp 16986 95
all 16987
imp 16988 95
+ 443 57
= 8460 16990
imp 16991 95
all 16992
imp 16993 95
+ 16990 0
= 16995 8
imp 16996 95
all 16997
imp 16998 95
imp 16999 8468
imp 16994 17000
s 12529
+ 17002 0
= 17003 20
imp 17004 95
all 17005
imp 17006 95
= 17003 8
imp 17008 95
all 17009
imp 17010 95
imp 109 17011
imp 17007 17012
all 17013
+ 12 57
spec 126 8424 524
spec 17014 17015 17016
spec 17001 1188 17017
= 8425 17015
spec 16987 0 524
+ 8441 8
= 17021 0
+ 61 8546
= 0 16980
= 16980 0
+ 568 576
+ 567 575
= 17027 8546
+ 588 584
= 17029 6696
+ 593 590
+ 61 6696
= 17031 17032
imp 17030 17033
imp 669 17034
+ 2216 598
= 17036 8
+ 7124 603
= 17038 606
imp 17037 17039
imp 669 17040
all 17041
= 15818 8
+ 7131 618
= 17044 243
imp 17043 17045
imp 820 17046
all 17047
all 17048
spec 9131 575 9132
spec 17049 57 17050
spec 17042 8546 17051
spec 17035 0 17052
mp 669 17053 702
spec 8737 8 8749
mp 669 17055 702
mp 3950 17056 3978
mp 17028 17054 17057
= 16980 9144
imp 732 17059
imp 9143 17060
= 16990 11
imp 732 17062
imp 9148 17063
all 17064
spec 9160 57 9161
spec 17065 568 17066
spec 17061 576 17067
mp 9142 17068 948
mp 706 17069 1078
subst 17025 17026 17023 17058 17070
refl 17015
law 17072
subst 17024 17015 17023 17071 17073
+ 54 8546
+ 17075 756
+ 8546 755
= 17077 8546
+ 54 6696
+ 17079 764
= 17080 17032
imp 6978 17081
imp 583 17082
= 6979 8
+ 54 6706
+ 17085 773
= 17086 606
imp 17084 17087
imp 583 17088
all 17089
+ 54 6938
+ 17091 783
= 17092 243
imp 6986 17093
imp 611 17094
all 17095
all 17096
+ 6948 113
= 17098 8
+ 54 6948
+ 17100 631
= 17101 243
imp 17099 17102
imp 611 17103
all 17104
all 17105
all 17106
spec 647 8546 660
spec 17107 755 17108
spec 17097 57 17109
spec 17090 8546 17110
spec 17083 0 17111
mp 583 17112 666
spec 7021 8 7041
mp 669 17114 702
mp 5294 17115 5324
mp 17078 17113 17116
= 8424 17075
+ 574 6696
= 8441 17119
+ 17119 0
= 17021 17121
imp 105 17122
imp 17120 17123
= 17002 8
+ 17002 20
= 17126 11
imp 213 17127
imp 17125 17128
all 17129
all 17130
spec 220 8424 524
spec 17131 0 17132
spec 8563 17075 17133
spec 17124 756 17134
= 8441 0
= 8581 0
+ 54 567
+ 576 17138
+ 575 567
= 17140 8546
+ 54 588
+ 590 17142
= 17143 17079
imp 7121 17144
imp 809 17145
= 7122 8
+ 54 2216
+ 603 17148
= 17149 983
imp 17147 17150
imp 809 17151
all 17152
+ 54 2229
+ 618 17154
= 17155 243
imp 7130 17156
imp 988 17157
all 17158
all 17159
spec 1004 567 1014
spec 17160 1 17161
spec 17153 8546 17162
spec 17146 0 17163
mp 809 17164 864
spec 7162 8 7174
mp 583 17166 666
mp 3950 17167 3978
mp 17141 17165 17168
= 1188 17138
= 8581 710
imp 8580 17171
imp 708 17172
= 687 0
+ 57 687
= 17175 11
imp 17174 17176
imp 714 17177
all 17178
spec 726 1188 727
spec 17179 576 17180
spec 17173 17138 17181
mp 706 17182 752
+ 576 754
+ 590 763
= 17185 17142
imp 589 17186
imp 809 17187
+ 603 772
= 17189 983
imp 602 17190
imp 809 17191
all 17192
+ 618 782
= 17194 243
imp 617 17195
imp 988 17196
all 17197
all 17198
spec 1004 577 1014
spec 17199 1 17200
spec 17193 567 17201
spec 17188 0 17202
mp 809 17203 864
mp 581 17204 703
= 721 710
imp 213 17206
imp 708 17207
= 687 11
imp 1154 17209
imp 714 17210
all 17211
spec 726 8 727
spec 17212 576 17213
spec 17208 754 17214
mp 706 17215 752
mp 868 17216 912
subst 8580 17184 17138 17205 17217
mp 17170 17183 17218
subst 17137 17139 17075 17169 17219
spec 223 1188 524
subst 17136 8571 17075 17220 17221
mp 17118 17135 17222
mp 867 17223 942
subst 17022 17076 17023 17117 17224
subst 17022 17023 17015 17074 17225
mp 17019 17020 17226
intro 17227
mp 16989 17018 17228
= 530 57
imp 17230 95
all 17231
imp 17232 95
= 16995 1188
imp 17234 95
all 17235
imp 17236 95
imp 302 17237
imp 17233 17238
= 9075 57
imp 17240 95
all 17241
imp 17242 95
= 12901 1188
imp 17244 95
all 17245
imp 17246 95
imp 109 17247
imp 17243 17248
all 17249
spec 16381 57 16382
spec 17250 57 17251
spec 17239 8 17252
mp 287 17253 524
mp 298 17254 524
mp 16985 17229 17255
mp 16978 16979 17256
intro 17257
mp 16966 16974 17258
mp 16961 16965 17259
= 161 1
imp 17261 95
all 17262
imp 17263 95
imp 17264 95
s 113
+ 17266 0
= 17267 8
imp 17268 95
all 17269
imp 17270 95
imp 17271 95
imp 17272 12900
spec 280 8 524
spec 17273 1 17274
= 222 160
imp 17276 95
all 17277
imp 17278 95
= 222 17266
imp 17280 95
all 17281
imp 17282 95
imp 17271 302
imp 17283 17284
spec 556 9 557
spec 17285 1 17286
= 1188 9
spec 17277 8 524
= 0 160
= 160 0
spec 223 8 524
subst 17291 1188 17138 17218 17292
refl 9
law 17294
subst 17290 9 17138 17293 17295
mp 706 17215 1078
mp 868 17297 912
subst 8580 17184 17138 17205 17298
subst 8580 17138 9 17296 17299
mp 17288 17289 17300
intro 17301
mp 17279 17287 17302
mp 17264 17303 524
mp 546 547 17304
intro 17305
mp 17265 17275 17306
mp 16957 17260 17307
intro 17308
gen 17309
gen 17310
mp 291 524 17311
spec 203 0 524
spec 202 1 17313
spec 16972 0 16973
= 16981 1188
imp 17316 95
all 17317
imp 17318 95
= 8425 16980
imp 17320 95
all 17321
imp 17322 95
= 8442 16990
imp 17324 95
all 17325
imp 17326 95
imp 16999 8456
imp 17327 17328
spec 8471 17015 8474
spec 17329 222 17330
+ 8473 8
= 17332 17015
spec 17321 8 524
+ 8424 20
= 17335 0
+ 574 303
+ 61 17337
+ 17338 754
+ 17337 577
= 17340 8546
+ 3829 586
= 17342 6696
+ 61 3829
+ 17344 763
= 17345 17032
imp 17343 17346
imp 669 17347
+ 3865 600
= 17349 8
+ 61 3865
+ 17351 772
= 17352 606
imp 17350 17353
imp 669 17354
all 17355
+ 4232 615
= 17357 8
+ 61 4232
+ 17359 782
= 17360 243
imp 17358 17361
imp 820 17362
all 17363
all 17364
+ 4245 113
= 17366 8
+ 61 4245
+ 17368 828
= 17369 243
imp 17367 17370
imp 820 17371
all 17372
all 17373
all 17374
spec 844 17337 857
spec 17375 577 17376
spec 17365 57 17377
spec 17356 8546 17378
spec 17348 0 17379
mp 669 17380 702
+ 3952 671
= 17382 6790
imp 5294 17383
imp 583 17384
= 17382 606
imp 5299 17386
imp 583 17387
all 17388
= 17382 243
imp 5299 17390
imp 611 17391
all 17392
all 17393
+ 3952 631
= 17395 243
imp 5310 17396
imp 611 17397
all 17398
all 17399
all 17400
spec 647 303 660
spec 17401 1 17402
spec 17394 57 17403
spec 17389 303 17404
spec 17385 8 17405
mp 583 17406 666
mp 5294 17407 5324
mp 17341 17381 17408
= 8473 17338
+ 566 3829
= 8424 17411
+ 17411 0
= 17335 17413
imp 213 17414
imp 17412 17415
+ 8441 113
= 17417 11
imp 1154 17418
imp 8552 17419
all 17420
spec 8564 8 8565
spec 17421 17338 17422
spec 17416 754 17423
+ 61 575
+ 576 17425
+ 575 575
= 17427 17337
+ 61 584
+ 590 17429
= 17430 17344
imp 3911 17431
imp 583 17432
= 3912 8
+ 603 13966
= 17435 606
imp 17434 17436
imp 583 17437
all 17438
+ 618 13971
= 17440 243
imp 3920 17441
imp 611 17442
all 17443
all 17444
spec 638 575 661
spec 17445 57 17446
spec 17439 17337 17447
spec 17433 0 17448
mp 583 17449 666
spec 3955 8 3968
mp 809 17451 864
mp 3950 17452 3978
mp 17428 17450 17453
= 222 17425
= 8571 710
imp 1240 17456
imp 708 17457
spec 8585 576 8586
spec 17458 17425 17459
mp 706 17460 752
+ 576 756
+ 590 764
= 17463 17429
imp 973 17464
imp 583 17465
= 14028 606
imp 980 17467
imp 583 17468
all 17469
= 14032 243
imp 990 17471
imp 611 17472
all 17473
all 17474
spec 638 755 661
spec 17475 57 17476
spec 17470 575 17477
spec 17466 0 17478
mp 583 17479 666
mp 971 17480 1046
= 1188 710
imp 105 17482
imp 708 17483
spec 725 576 1250
spec 17484 756 17485
mp 706 17486 752
mp 867 17487 942
subst 1240 17462 17425 17481 17488
mp 17455 17461 17489
subst 8572 17426 17338 17454 17490
subst 8569 8570 17338 17491 8592
mp 17410 17424 17492
mp 868 17493 912
subst 17336 17339 17023 17409 17494
subst 17336 17023 17015 17074 17495
mp 17333 17334 17496
intro 17497
mp 17323 17331 17498
spec 17239 0 17252
mp 287 17500 524
mp 302 17501 524
mp 17319 17499 17502
mp 8429 8430 17503
intro 17504
mp 16967 17315 17505
mp 16971 17314 17506
= 10 1
imp 17508 95
all 17509
imp 17510 95
imp 17511 95
spec 280 0 524
spec 279 1 17513
= 222 9
imp 17515 95
all 17516
imp 17517 95
imp 196 302
imp 17279 17519
spec 556 177 557
spec 17520 1 17521
= 222 177
spec 17516 0 524
= 0 9
= 9 0
spec 223 0 524
subst 17526 222 17425 17489 17527
refl 177
law 17529
subst 17525 177 17425 17528 17530
mp 706 17486 1078
mp 867 17532 942
subst 1240 17462 17425 17481 17533
subst 1240 17425 177 17531 17534
mp 17523 17524 17535
intro 17536
mp 17518 17522 17537
mp 17511 17538 524
mp 546 547 17539
intro 17540
mp 17512 17514 17541
mp 103 17507 17542
intro 17543
gen 17544
gen 17545
mp 294 524 17546
= 22 57
imp 17548 95
all 17549
imp 17550 95
imp 17551 95
imp 9029 95
= 10 214
imp 17554 95
all 17555
imp 17556 95
imp 17553 17557
spec 210 11 524
spec 17558 57 17559
+ 21 57
s 17561
+ 17562 0
= 17563 17561
imp 17564 95
all 17565
imp 17566 95
+ 11 57
spec 173 17568 524
+ 3858 21
+ 17570 0
= 17571 17561
imp 17572 95
all 17573
imp 17574 95
= 17563 17570
imp 17576 95
all 17577
imp 17578 95
+ 214 57
s 17580
+ 17581 0
+ 3858 214
= 17582 17583
imp 17584 95
all 17585
imp 17586 95
+ 17583 0
= 17588 8
imp 17589 95
all 17590
imp 17591 95
= 17582 8
imp 17593 95
all 17594
imp 17595 95
imp 17592 17596
imp 17587 17597
+ 236 57
s 17599
+ 17600 0
= 17601 20
imp 17602 95
all 17603
imp 17604 95
= 17601 8
imp 17606 95
all 17607
imp 17608 95
imp 109 17609
imp 17605 17610
all 17611
+ 3858 11
s 17568
spec 126 17614 524
spec 17612 17613 17615
spec 17598 17568 17616
+ 17614 1
= 17618 17613
spec 17577 1 524
+ 17562 1
= 17621 0
= 0 17570
= 17570 0
+ 54 17337
+ 17625 578
+ 54 3829
+ 17627 591
= 17628 17032
imp 17343 17629
imp 583 17630
+ 3915 604
= 17632 606
imp 17350 17633
imp 583 17634
all 17635
+ 5260 619
= 17637 243
imp 17358 17638
imp 611 17639
all 17640
all 17641
+ 5269 631
= 17643 243
imp 17367 17644
imp 611 17645
all 17646
all 17647
all 17648
spec 647 17337 660
spec 17649 577 17650
spec 17642 57 17651
spec 17636 8546 17652
spec 17631 0 17653
mp 583 17654 666
mp 17341 17655 17408
= 3858 17625
= 3858 3830
+ 3830 0
= 17570 17659
imp 709 17660
imp 17658 17661
= 17583 11
imp 715 17663
imp 3956 17664
all 17665
+ 3858 20
= 17667 11
imp 213 17668
imp 3956 17669
all 17670
all 17671
spec 220 3858 524
spec 17672 11 17673
spec 17666 17625 17674
spec 17662 578 17675
+ 576 576
+ 590 590
= 17678 17627
imp 3911 17679
imp 809 17680
= 3914 983
imp 17434 17682
imp 809 17683
all 17684
= 3921 243
imp 3920 17686
imp 988 17687
all 17688
all 17689
spec 1004 575 1014
spec 17690 1 17691
spec 17685 17337 17692
spec 17681 0 17693
mp 809 17694 864
mp 17428 17695 17453
= 3858 710
imp 732 17697
imp 708 17698
spec 3992 576 3993
spec 17699 576 17700
mp 706 17701 1078
mp 706 17702 1078
subst 3859 17677 17625 17696 17703
mp 17657 17676 17704
mp 705 17705 944
subst 17624 17626 17023 17656 17706
refl 17613
law 17708
subst 17623 17613 17023 17707 17709
+ 17023 968
+ 17032 974
= 17712 17032
imp 6978 17713
imp 669 17714
= 6981 606
imp 17084 17716
imp 669 17717
all 17718
= 6988 243
imp 6986 17720
imp 820 17721
all 17722
all 17723
+ 6995 828
= 17725 243
imp 17099 17726
imp 820 17727
all 17728
all 17729
all 17730
spec 844 8546 857
spec 17731 755 17732
spec 17724 57 17733
spec 17719 8546 17734
spec 17715 0 17735
mp 669 17736 702
mp 17078 17737 17116
= 17614 17023
= 17562 6697
+ 6697 0
= 17621 17741
imp 1049 17742
imp 17740 17743
= 17581 8
+ 17581 1
= 17746 11
imp 1049 17747
imp 17745 17748
all 17749
= 17600 8
+ 17600 20
= 17752 11
imp 213 17753
imp 17751 17754
all 17755
all 17756
spec 220 17614 524
spec 17757 1 17758
spec 17750 17023 17759
spec 17744 968 17760
= 17562 0
+ 57 17568
+ 57 17561
= 17764 0
+ 576 568
+ 590 593
= 17767 17032
imp 7121 17768
imp 583 17769
= 7125 606
imp 17147 17771
imp 583 17772
all 17773
= 7132 243
imp 7130 17775
imp 611 17776
all 17777
all 17778
spec 638 567 661
spec 17779 57 17780
spec 17774 8546 17781
spec 17770 0 17782
mp 583 17783 666
mp 17141 17784 17168
= 17568 568
= 17561 0
= 17764 710
imp 17787 17788
imp 708 17789
= 17580 0
+ 57 17580
= 17792 11
imp 17791 17793
imp 714 17794
all 17795
spec 726 17568 727
spec 17796 576 17797
spec 17790 568 17798
mp 706 17799 752
+ 578 576
+ 577 575
= 17802 567
+ 591 590
= 17804 593
imp 5796 17805
imp 669 17806
= 5797 8
+ 604 603
= 17809 606
imp 17808 17810
imp 669 17811
all 17812
+ 619 618
= 17814 243
imp 5804 17815
imp 820 17816
all 17817
all 17818
+ 3416 828
= 17820 243
imp 793 17821
imp 820 17822
all 17823
all 17824
all 17825
spec 844 577 857
spec 17826 575 17827
spec 17819 57 17828
spec 17813 567 17829
spec 17807 0 17830
mp 669 17831 702
spec 5836 8 5849
mp 669 17833 702
mp 583 17834 666
mp 17803 17832 17835
= 21 3336
+ 3336 0
= 17561 17838
imp 732 17839
imp 17837 17840
= 17580 11
imp 732 17842
imp 7697 17843
all 17844
spec 7708 57 7709
spec 17845 578 17846
spec 17841 576 17847
mp 705 17848 944
mp 706 17849 752
subst 17787 17801 568 17836 17850
mp 17786 17800 17851
subst 17765 17766 17023 17785 17852
spec 223 17568 524
subst 17762 17763 17023 17853 17854
mp 17739 17761 17855
mp 1048 17856 1074
subst 17622 17711 17023 17738 17857
subst 17622 17023 17613 17710 17858
mp 17619 17620 17859
intro 17860
mp 17579 17617 17861
+ 3858 0
= 17863 21
imp 17864 95
all 17865
imp 17866 95
= 17863 214
imp 17868 95
all 17869
imp 17870 95
= 17588 13054
imp 17872 95
all 17873
imp 17874 95
imp 9029 17875
imp 17871 17876
= 17863 236
imp 17878 95
all 17879
imp 17880 95
+ 17667 0
+ 236 8
= 17882 17883
imp 17884 95
all 17885
imp 17886 95
imp 109 17887
imp 17881 17888
all 17889
= 17863 113
imp 17891 95
all 17892
imp 17893 95
= 17882 136
imp 17895 95
all 17896
imp 17897 95
imp 109 17898
imp 17894 17899
all 17900
all 17901
spec 145 3858 524
spec 17902 11 17903
spec 17890 11 17904
spec 17877 57 17905
= 17863 136
imp 17907 95
all 17908
imp 17909 95
imp 302 17910
imp 1448 17911
= 222 128
imp 17913 95
all 17914
imp 17915 95
= 1205 467
imp 17917 95
all 17918
imp 17919 95
imp 109 17920
imp 17916 17921
all 17922
spec 1456 8 1457
spec 17923 57 17924
spec 17912 0 17925
mp 298 17926 524
mp 302 17927 524
mp 17867 17906 17928
mp 17551 17929 524
mp 17575 17862 17930
mp 17567 17569 17931
intro 17932
mp 17552 17560 17933
intro 17934
intro 17935
gen 17936
gen 17937
mp 312 524 17938
imp 287 95
spec 540 57 541
s 6629
+ 17942 0
= 17943 6629
imp 17944 95
all 17945
imp 17946 95
spec 173 2337 524
+ 10247 0
= 17949 6629
imp 17950 95
all 17951
imp 17952 95
= 17943 10247
imp 17954 95
all 17955
imp 17956 95
s 6650
+ 17958 0
= 17959 10451
imp 17960 95
all 17961
imp 17962 95
+ 10451 0
= 17964 8
imp 17965 95
all 17966
imp 17967 95
= 17959 8
imp 17969 95
all 17970
imp 17971 95
imp 17968 17972
imp 17963 17973
s 6671
+ 17975 0
= 17976 20
imp 17977 95
all 17978
imp 17979 95
= 17976 8
imp 17981 95
all 17982
imp 17983 95
imp 109 17984
imp 17980 17985
all 17986
s 2337
spec 126 17988 524
spec 17987 10246 17989
spec 17974 2337 17990
+ 17988 8
= 17992 10246
spec 17955 8 524
+ 17942 20
= 17995 0
= 0 10247
= 10247 710
imp 570 17998
imp 708 17999
spec 10455 576 10456
spec 18000 568 18001
mp 706 18002 1078
mp 9142 18003 948
subst 10248 17766 17023 17785 18004
refl 10246
law 18006
subst 17997 10246 17023 18005 18007
= 17988 17338
= 17942 17411
= 17995 17413
imp 213 18011
imp 18010 18012
= 17958 8
+ 17958 113
= 18015 11
imp 1154 18016
imp 18014 18017
all 18018
= 17975 8
+ 17975 20
= 18021 11
imp 213 18022
imp 18020 18023
all 18024
all 18025
spec 220 17988 524
spec 18026 8 18027
spec 18019 17338 18028
spec 18013 754 18029
= 17942 0
+ 57 2337
+ 57 6629
= 18033 0
= 2337 17425
= 18033 710
imp 7280 18036
imp 708 18037
= 6650 0
+ 57 6650
= 18040 11
imp 18039 18041
imp 714 18042
all 18043
spec 726 2337 727
spec 18044 576 18045
spec 18038 17425 18046
mp 706 18047 752
+ 756 576
+ 755 575
= 18050 575
+ 764 590
= 18052 17429
imp 7320 18053
imp 669 18054
= 7321 8
+ 773 603
= 18057 606
imp 18056 18058
imp 669 18059
all 18060
+ 783 618
= 18062 243
imp 7328 18063
imp 820 18064
all 18065
all 18066
spec 1114 575 1115
spec 18067 57 18068
spec 18061 575 18069
spec 18055 0 18070
mp 669 18071 702
spec 7358 8 7370
mp 809 18073 864
mp 583 18074 666
mp 18051 18072 18075
= 6629 1150
imp 732 18077
imp 1149 18078
spec 7384 756 7385
spec 18079 576 18080
mp 867 18081 942
mp 706 18082 752
subst 7280 18049 17425 18076 18083
mp 18035 18048 18084
subst 18034 17426 17338 17454 18085
spec 223 2337 524
subst 18031 18032 17338 18086 18087
mp 18009 18030 18088
mp 868 18089 912
subst 17996 17339 17023 17409 18090
subst 17996 17023 10246 18008 18091
mp 17993 17994 18092
intro 18093
mp 17957 17991 18094
= 17964 21
imp 18096 95
all 18097
imp 18098 95
imp 534 18099
imp 298 18100
spec 1455 12 1458
spec 18101 57 18102
mp 302 18103 524
mp 287 18104 524
mp 17953 18095 18105
mp 17947 17948 18106
intro 18107
mp 17940 17941 18108
intro 18109
intro 18110
gen 18111
gen 18112
mp 320 524 18113
+ 1491 57
+ 18115 9
s 18116
+ 18117 0
= 18118 18116
imp 18119 95
all 18120
imp 18121 95
+ 1469 57
+ 18123 177
spec 173 18124 524
* 57 325
+ 18126 8
+ 18127 327
+ 18128 0
= 18129 18116
imp 18130 95
all 18131
imp 18132 95
= 18118 18128
imp 18134 95
all 18135
imp 18136 95
+ 1513 57
+ 18138 160
s 18139
+ 18140 0
+ 18126 20
+ 18142 1495
= 18141 18143
imp 18144 95
all 18145
imp 18146 95
+ 18143 0
= 18148 8
imp 18149 95
all 18150
imp 18151 95
= 18141 8
imp 18153 95
all 18154
imp 18155 95
imp 18152 18156
imp 18147 18157
+ 5867 57
+ 18159 17266
s 18160
+ 18161 0
= 18162 20
imp 18163 95
all 18164
imp 18165 95
= 18162 8
imp 18167 95
all 18168
imp 18169 95
imp 109 18170
imp 18166 18171
all 18172
+ 18126 0
+ 18174 369
s 18124
spec 126 18176 524
spec 18173 18175 18177
spec 18158 18124 18178
+ 18176 57
= 18180 18175
spec 18135 57 524
+ 18117 57
= 18183 0
+ 368 1535
+ 61 18185
= 0 18128
= 18128 0
+ 61 2487
+ 18189 1736
+ 2487 1735
= 18191 18185
+ 2494 1740
= 18193 4555
+ 61 2494
+ 18195 1743
+ 61 4555
= 18196 18197
imp 18194 18198
imp 669 18199
+ 2504 1748
= 18201 8
+ 61 2504
+ 18203 1751
= 18204 606
imp 18202 18205
imp 669 18206
all 18207
+ 2515 1757
= 18209 8
+ 61 2515
+ 18211 1760
= 18212 243
imp 18210 18213
imp 820 18214
all 18215
all 18216
+ 61 2527
+ 18218 828
= 18219 243
imp 2529 18220
imp 820 18221
all 18222
all 18223
all 18224
spec 844 2487 857
spec 18225 1735 18226
spec 18217 57 18227
spec 18208 18185 18228
spec 18200 0 18229
mp 669 18230 702
+ 2546 1776
= 18232 4652
imp 1630 18233
imp 1562 18234
= 18232 1582
imp 1640 18236
imp 1562 18237
all 18238
= 18232 243
imp 1640 18240
imp 1587 18241
all 18242
all 18243
+ 2546 1605
= 18245 243
imp 1653 18246
imp 1587 18247
all 18248
all 18249
all 18250
spec 1620 325 1621
spec 18251 57 18252
spec 18244 325 18253
spec 18239 1535 18254
spec 18235 8 18255
mp 1562 18256 1627
mp 1630 18257 1700
mp 18192 18231 18258
= 18174 18189
+ 566 2494
= 18127 18261
+ 18261 0
= 18128 18263
imp 1713 18264
imp 18262 18265
= 18142 8
= 18143 11
imp 1922 18268
imp 18267 18269
all 18270
+ 18126 113
= 18272 8
+ 18272 20
= 18274 11
imp 213 18275
imp 18273 18276
all 18277
all 18278
spec 220 18174 524
spec 18279 369 18280
spec 18271 18189 18281
spec 18266 1736 18282
= 18127 0
+ 2488 756
+ 2487 755
= 18286 2487
+ 2494 760
= 18288 2494
+ 2498 764
= 18290 18195
imp 18289 18291
imp 583 18292
+ 2504 769
= 18294 8
+ 2508 773
= 18296 606
imp 18295 18297
imp 583 18298
all 18299
+ 2515 779
= 18301 8
+ 2519 783
= 18303 243
imp 18302 18304
imp 611 18305
all 18306
all 18307
+ 2530 631
= 18309 243
imp 2529 18310
imp 611 18311
all 18312
all 18313
all 18314
spec 647 2487 660
spec 18315 755 18316
spec 18308 57 18317
spec 18300 2487 18318
spec 18293 0 18319
mp 583 18320 666
+ 2546 810
= 18322 2546
imp 2206 18323
imp 809 18324
= 18322 983
imp 2552 18326
imp 809 18327
all 18328
= 18322 243
imp 2552 18330
imp 988 18331
all 18332
all 18333
+ 2546 828
= 18335 243
imp 1653 18336
imp 988 18337
all 18338
all 18339
all 18340
spec 1012 325 1013
spec 18341 1 18342
spec 18334 1 18343
spec 18329 325 18344
spec 18325 8 18345
mp 809 18346 864
mp 2206 18347 1694
mp 18287 18321 18348
= 18126 2488
= 18126 2591
= 18127 2594
imp 105 18352
imp 18351 18353
= 18126 8
= 18142 11
imp 213 18356
imp 18355 18357
all 18358
all 18359
spec 220 18126 524
spec 18360 0 18361
spec 18359 2488 18362
spec 18354 756 18363
= 18126 0
* 57 2488
* 57 2487
= 18367 2487
* 57 2494
= 18369 2494
* 57 2498
= 18371 2498
imp 18370 18372
imp 4886 18373
* 57 2504
= 18375 8
* 57 2508
= 18377 983
imp 18376 18378
imp 4886 18379
all 18380
* 57 2515
= 18382 8
* 57 2519
= 18384 243
imp 18383 18385
imp 4900 18386
all 18387
all 18388
spec 4916 2487 4927
spec 18389 1 18390
spec 18381 2487 18391
spec 18374 0 18392
mp 4886 18393 4932
= 18126 325
* 57 2546
= 18396 2546
imp 18395 18397
imp 4886 18398
= 18396 983
imp 18355 18400
imp 4886 18401
all 18402
= 18396 243
imp 18355 18404
imp 4900 18405
all 18406
all 18407
spec 4916 325 4927
spec 18408 1 18409
spec 18403 325 18410
spec 18399 8 18411
mp 4886 18412 4932
spec 62 325 524
mp 18395 18413 18414
mp 18368 18394 18415
= 18126 61
imp 1841 18417
imp 739 18418
= 18126 65
imp 1841 18420
imp 714 18421
all 18422
spec 4998 325 4999
spec 18423 57 18424
spec 18419 2488 18425
= 0 57
subst 18427 57 576 752 750
subst 732 576 57 18428 1078
mp 739 18426 18429
mp 2590 18430 2623
subst 18365 18366 2488 18416 18431
mp 18350 18364 18432
mp 867 18433 942
subst 18284 18285 18189 18349 18434
mp 18260 18283 18435
mp 1918 18436 2090
subst 18188 18190 18186 18259 18437
refl 18175
law 18439
subst 18187 18175 18186 18438 18440
+ 368 325
+ 61 18442
+ 18443 576
+ 18442 575
= 18445 18185
+ 326 325
+ 18447 584
= 18448 4555
+ 61 18447
+ 18450 590
= 18451 18197
imp 18449 18452
imp 669 18453
+ 417 325
+ 18455 598
= 18456 8
+ 61 18455
+ 18458 603
= 18459 606
imp 18457 18460
imp 669 18461
all 18462
+ 1381 325
+ 18464 613
= 18465 8
+ 61 18464
+ 18467 618
= 18468 243
imp 18466 18469
imp 820 18470
all 18471
all 18472
+ 2772 325
+ 18474 113
= 18475 8
+ 61 18474
+ 18477 828
= 18478 243
imp 18476 18479
imp 820 18480
all 18481
all 18482
all 18483
spec 844 18442 857
spec 18484 575 18485
spec 18473 57 18486
spec 18463 18185 18487
spec 18454 0 18488
mp 669 18489 702
+ 1401 325
+ 18491 670
= 18492 4652
imp 1630 18493
imp 2206 18494
= 18492 1582
imp 1640 18496
imp 2206 18497
all 18498
= 18492 243
imp 1640 18500
imp 2228 18501
all 18502
all 18503
+ 18491 828
= 18505 243
imp 1653 18506
imp 2228 18507
all 18508
all 18509
all 18510
spec 2261 325 2274
spec 18511 57 18512
spec 18504 325 18513
spec 18499 1535 18514
spec 18495 8 18515
mp 2206 18516 1694
mp 1630 18517 1700
mp 18446 18490 18518
= 18176 18443
+ 566 18447
= 18117 18521
+ 18521 0
= 18183 18523
imp 732 18524
imp 18522 18525
= 18140 8
+ 18140 57
= 18528 11
imp 732 18529
imp 18527 18530
all 18531
= 18161 8
+ 18161 20
= 18534 11
imp 213 18535
imp 18533 18536
all 18537
all 18538
spec 220 18176 524
spec 18539 57 18540
spec 18532 18443 18541
spec 18526 576 18542
= 18117 0
+ 57 18124
+ 57 18116
= 18546 0
+ 368 303
+ 61 18548
+ 576 18549
+ 575 18548
= 18551 18442
+ 326 303
+ 584 18553
= 18554 18447
+ 61 18553
+ 590 18556
= 18557 18450
imp 18555 18558
imp 583 18559
+ 417 303
+ 598 18561
= 18562 8
+ 61 18561
+ 603 18564
= 18565 606
imp 18563 18566
imp 583 18567
all 18568
+ 1381 303
+ 613 18570
= 18571 8
+ 61 18570
+ 618 18573
= 18574 243
imp 18572 18575
imp 611 18576
all 18577
all 18578
spec 638 18548 661
spec 18579 57 18580
spec 18569 18442 18581
spec 18560 0 18582
mp 583 18583 666
+ 1401 303
+ 670 18585
= 18586 18491
imp 13221 18587
imp 1562 18588
= 18586 1582
imp 13227 18590
imp 1562 18591
all 18592
= 18586 243
imp 13227 18594
imp 1587 18595
all 18596
all 18597
spec 1992 303 1993
spec 18598 325 18599
spec 18593 325 18600
spec 18589 8 18601
mp 1562 18602 1627
mp 13221 18603 13254
mp 18552 18584 18604
= 18124 18549
= 18116 0
= 18546 710
imp 18607 18608
imp 708 18609
= 18139 0
+ 57 18139
= 18612 11
imp 18611 18613
imp 714 18614
all 18615
spec 726 18124 727
spec 18616 576 18617
spec 18610 18549 18618
mp 706 18619 752
+ 1736 17425
+ 1735 575
= 18622 18548
+ 1740 584
= 18624 18553
+ 1743 17429
= 18626 18556
imp 18625 18627
imp 583 18628
+ 1748 598
= 18630 8
+ 1751 13966
= 18632 606
imp 18631 18633
imp 583 18634
all 18635
+ 1757 613
= 18637 8
+ 1760 13971
= 18639 243
imp 18638 18640
imp 611 18641
all 18642
all 18643
+ 7604 113
= 18645 8
+ 7648 631
= 18647 243
imp 18646 18648
imp 611 18649
all 18650
all 18651
all 18652
spec 647 1735 660
spec 18653 575 18654
spec 18644 57 18655
spec 18636 18548 18656
spec 18629 0 18657
mp 583 18658 666
+ 1776 670
= 18660 18585
imp 3950 18661
imp 2206 18662
= 18660 1582
imp 3956 18664
imp 2206 18665
all 18666
= 18660 243
imp 3956 18668
imp 2228 18669
all 18670
all 18671
spec 7997 57 7998
spec 18672 325 18673
spec 18667 303 18674
spec 18663 8 18675
mp 2206 18676 1694
mp 3950 18677 3978
mp 18623 18659 18678
= 177 17425
= 18123 1736
= 18115 7578
+ 7578 0
= 18116 18683
imp 17526 18684
imp 18682 18685
= 18138 8
= 18139 11
imp 17291 18688
imp 18687 18689
all 18690
= 18159 8
+ 18159 20
= 18693 11
imp 213 18694
imp 18692 18695
all 18696
all 18697
spec 220 18123 524
spec 18698 177 18699
spec 18691 1736 18700
spec 18686 17425 18701
= 18115 0
+ 1936 576
+ 1935 575
= 18705 1735
+ 1940 584
= 18707 1740
+ 1943 590
= 18709 1743
imp 18708 18710
imp 809 18711
+ 1948 598
= 18713 8
+ 1951 603
= 18715 983
imp 18714 18716
imp 809 18717
all 18718
+ 1957 613
= 18720 8
+ 1960 618
= 18722 243
imp 18721 18723
imp 988 18724
all 18725
all 18726
+ 4753 113
= 18728 8
+ 4803 828
= 18730 243
imp 18729 18731
imp 988 18732
all 18733
all 18734
all 18735
spec 1012 1935 1013
spec 18736 575 18737
spec 18727 1 18738
spec 18719 1735 18739
spec 18712 0 18740
mp 809 18741 864
+ 1972 670
= 18743 1776
imp 583 18744
imp 2206 18745
= 18743 1582
imp 5837 18747
imp 2206 18748
all 18749
= 18743 243
imp 5837 18751
imp 2228 18752
all 18753
all 18754
spec 8216 57 8217
spec 18755 325 18756
spec 18750 57 18757
spec 18746 8 18758
mp 2206 18759 1694
mp 583 18760 666
mp 18706 18742 18761
= 1469 1936
= 1491 4723
+ 4723 0
= 18115 18765
imp 732 18766
imp 18764 18767
= 18138 11
imp 732 18769
imp 2464 18770
all 18771
spec 5983 57 5984
spec 18772 1936 18773
spec 18768 576 18774
subst 5988 368 1936 2086 6045
mp 18763 18775 18776
mp 706 18777 752
subst 18703 18704 1736 18762 18778
mp 18681 18702 18779
mp 18680 18780 17528
subst 18607 18621 18549 18679 18781
mp 18606 18620 18782
subst 18547 18550 18443 18605 18783
spec 223 18124 524
subst 18544 18545 18443 18784 18785
mp 18520 18543 18786
mp 706 18787 752
subst 18184 18444 18186 18519 18788
subst 18184 18186 18175 18441 18789
mp 18181 18182 18790
intro 18791
mp 18137 18179 18792
+ 18127 0
= 18794 18115
imp 18795 95
all 18796
imp 18797 95
+ 18142 0
= 18799 18138
imp 18800 95
all 18801
imp 18802 95
= 2798 8
imp 18804 95
all 18805
imp 18806 95
+ 18138 8
= 18148 18808
imp 18809 95
all 18810
imp 18811 95
imp 18807 18812
imp 18803 18813
+ 18272 0
= 18815 18159
imp 18816 95
all 18817
imp 18818 95
+ 18274 0
+ 18159 8
= 18820 18821
imp 18822 95
all 18823
imp 18824 95
imp 109 18825
imp 18819 18826
all 18827
+ 18126 128
+ 18829 0
= 18830 113
imp 18831 95
all 18832
imp 18833 95
+ 18829 20
+ 18835 0
= 18836 136
imp 18837 95
all 18838
imp 18839 95
imp 109 18840
imp 18834 18841
all 18842
all 18843
spec 145 18174 524
spec 18844 18123 18845
spec 18828 369 18846
spec 18814 177 18847
= 18174 1491
imp 18849 95
all 18850
imp 18851 95
= 18174 1513
imp 18853 95
all 18854
imp 18855 95
= 18799 2764
imp 18857 95
all 18858
imp 18859 95
imp 109 18860
imp 18856 18861
= 18174 5867
imp 18863 95
all 18864
imp 18865 95
+ 5867 8
= 18799 18867
imp 18868 95
all 18869
imp 18870 95
imp 109 18871
imp 18866 18872
all 18873
= 18174 113
imp 18875 95
all 18876
imp 18877 95
= 18799 136
imp 18879 95
all 18880
imp 18881 95
imp 109 18882
imp 18878 18883
all 18884
all 18885
spec 145 18126 524
spec 18886 1469 18887
spec 18874 0 18888
spec 18862 57 18889
= 18174 149
imp 18891 95
all 18892
imp 18893 95
imp 2806 18894
imp 1448 18895
+ 585 0
* 128 8
= 18897 18898
imp 18899 95
all 18900
imp 18901 95
imp 109 18902
imp 17916 18903
all 18904
= 18897 149
imp 18906 95
all 18907
imp 18908 95
imp 109 18909
imp 1448 18910
all 18911
all 18912
spec 158 57 524
spec 18913 8 18914
spec 18905 325 18915
spec 18896 325 18916
mp 298 18917 524
mp 2797 18918 2847
mp 18852 18890 18919
mp 324 18920 524
mp 18798 18848 18921
mp 332 18922 524
mp 18133 18793 18923
mp 18122 18125 18924
intro 18925
intro 18926
intro 18927
gen 18928
gen 18929
mp 337 18114 18930
intro 18931
mp 340 17939 18932
intro 18933
mp 343 17547 18934
intro 18935
mp 346 17312 18936
intro 18937
mp 349 16953 18938
intro 18939
intro 18940
imp 188 95
spec 210 0 524
spec 209 8 18943
mp 18942 18944 524
mp 196 524 18945
intro 18946
dne 18947
intro 18948
gen 18949
gen 18950
mp 281 18941 18951
intro 18952
* 233 8
+ 18954 128
* 232 18955
= 18956 0
* 262 0
+ 18958 264
* 232 233
* 18960 8
* 232 128
+ 18961 18962
= 18963 0
+ 76 264
+ 149 18962
+ 149 0
= 18966 18967
refl 18965
law 18969
subst 18968 264 8 524 18970
+ 70 18962
= 18963 18972
refl 18959
law 18974
subst 18973 262 20 524 18975
subst 18964 18965 243 18971 18976
* 128 233
* 0 18978
* 113 233
+ 18979 18980
= 0 18963
+ 18979 264
* 233 232
* 8 18984
+ 18985 18962
+ 18985 0
= 18986 18987
* 0 232
= 238 18989
spec 72 233 524
spec 18990 113 18991
refl 18983
law 18993
subst 18988 264 18980 18992 18994
+ 0 18962
= 18963 18996
= 18961 0
* 18978 0
* 18984 8
= 19000 0
* 0 233
* 128 19002
* 8 232
* 233 19004
= 19005 0
* 0 128
* 19007 233
* 8 233
* 19009 0
* 8 240
= 19010 19011
spec 92 0 524
spec 91 128 19013
spec 19012 233 19014
* 266 233
* 18954 232
= 19017 18989
= 240 19002
spec 72 128 524
spec 19019 0 19020
refl 19016
law 19022
subst 19018 266 19007 19021 19023
= 0 19017
* 18954 0
* 233 65
= 19026 19027
* 232 8
* 19029 0
* 232 65
= 19030 19031
all 19032
spec 92 128 524
spec 19033 0 19034
spec 19028 233 19035
subst 19025 19016 19003 19036 19023
subst 19006 19016 19008 19024 19037
subst 19006 19008 18979 19015 19038
* 128 240
* 233 19029
= 19041 240
spec 18990 0 18991
refl 19040
law 19044
subst 19042 240 19002 19043 19045
* 18984 0
* 233 238
= 19047 19048
spec 19033 233 19034
spec 19049 0 19050
subst 19001 19040 19003 19046 19051
subst 19001 19003 18979 19039 19052
= 18961 70
spec 18990 128 18991
refl 18958
law 19056
subst 19054 262 18978 19055 19057
subst 18998 18999 18979 19053 19058
subst 18997 18958 18979 19059 18975
subst 18964 18983 18981 18995 19060
subst 18982 18959 18981 19061 18975
+ 19007 113
* 233 19063
+ 19009 128
* 232 19065
= 19066 0
* 233 19007
+ 19068 264
* 232 19009
+ 19070 18962
= 19071 0
= 19071 18996
= 19070 0
* 0 262
* 8 18960
= 19076 65
refl 19075
law 19078
subst 19077 262 18978 19055 19079
* 19002 128
* 19004 0
* 8 238
= 19082 19083
spec 91 233 19013
spec 19084 128 19085
* 240 128
* 19029 233
= 19088 19002
refl 19087
law 19090
subst 19089 240 19002 19043 19091
= 0 19088
* 9351 8
* 19094 0
* 9351 65
= 19095 19096
all 19097
spec 92 233 524
spec 19098 0 19099
spec 19032 128 19100
subst 19093 19087 19068 19101 19091
subst 19074 19087 19081 19092 19102
subst 19074 19081 19075 19086 19103
subst 19074 19075 18979 19080 19104
refl 19069
law 19106
subst 19073 19068 18979 19105 19107
subst 19072 18983 18981 18995 19108
+ 19009 0
* 232 19110
+ 19070 238
= 19111 19112
* 9351 11
* 9351 0
+ 19094 19115
= 19114 19116
all 19117
spec 80 233 524
spec 19118 19007 19119
spec 19113 113 19120
subst 19067 19069 18981 19109 19121
= 18956 238
+ 0 128
= 18955 19124
refl 267
law 19126
subst 19125 266 19007 19021 19127
refl 268
law 19129
subst 19123 267 19063 19128 19130
subst 18957 19064 18981 19122 19131
subst 18957 18981 18959 19062 19132
subst 18957 18959 243 18977 19133
intro 19134
intro 19135
gen 19136
gen 19137
gen 19138
gen 19139
gen 19140
gen 19141
mp 277 18953 19142
intro 19143
* 128 113
= 19145 0
* 8 20
* 20 113
= 19148 76
refl 19147
law 19150
subst 19149 20 0 524 19151
* 0 113
= 19145 19153
refl 254
law 19155
subst 19154 113 8 524 19156
subst 19146 19147 65 19152 19157
intro 19158
intro 19159
gen 19160
gen 19161
gen 19162
gen 19163
mp 261 19144 19164
intro 19165
+ 19094 233
+ 19029 128
+ 19167 19168
= 19169 0
* 234 0
+ 19171 236
* 9605 8
+ 19173 3146
= 19174 0
+ 76 236
+ 149 3146
= 19177 18967
refl 19176
law 19179
subst 19178 236 8 524 19180
+ 70 3146
= 19174 19182
refl 19172
law 19184
subst 19183 234 20 524 19185
subst 19175 19176 243 19181 19186
+ 18989 9200
+ 19002 19188
= 0 19174
+ 19002 18989
+ 19191 9200
* 8 9351
+ 19004 19193
+ 19194 0
+ 19193 0
+ 19004 19196
= 19195 19197
* 20 9351
+ 19199 8
+ 19200 0
+ 19199 11
= 19201 19202
all 19203
spec 26 19002 524
spec 19204 18989 19205
spec 19198 9200 19206
+ 19191 236
+ 19194 3146
= 19209 19195
+ 0 233
= 6581 19211
spec 18 128 524
spec 19212 113 19213
refl 19208
law 19215
subst 19210 236 9200 19214 19216
+ 0 3146
= 19174 19218
= 19173 0
+ 233 232
* 19221 0
+ 232 9351
* 19223 8
= 19224 0
+ 240 238
+ 19029 19094
= 19227 0
+ 19002 238
+ 19004 19094
+ 19004 0
= 19230 19231
* 0 9351
= 19115 19233
spec 72 232 524
spec 19234 0 19235
refl 19229
law 19237
subst 19232 238 18989 19236 19238
+ 0 19094
= 19227 19240
refl 19226
law 19242
subst 19241 240 19002 19043 19243
subst 19228 19229 19191 19239 19244
* 19223 0
+ 238 19115
= 19246 19247
* 12977 0
+ 19115 65
= 19249 19250
all 19251
spec 86 233 524
spec 19252 232 19253
spec 19248 0 19254
subst 19225 19226 19191 19245 19255
= 19173 70
+ 0 9351
= 12243 19258
spec 18 232 524
spec 19259 233 19260
refl 19171
law 19262
subst 19257 234 19221 19261 19263
subst 19220 19222 19191 19256 19264
subst 19219 19171 19191 19265 19185
subst 19175 19208 19192 19217 19266
subst 19175 19192 19189 19207 19267
subst 19190 19172 19189 19268 19185
+ 18989 128
+ 19002 113
+ 19270 19271
+ 19193 233
+ 19004 128
+ 19273 19274
= 19275 0
+ 19002 9200
+ 18989 19277
+ 19193 19231
= 19279 19197
* 20 9439
+ 19281 11
+ 19281 0
+ 8 19283
= 19282 19284
all 19285
spec 37 18989 524
spec 19286 19002 19287
spec 19280 9200 19288
+ 128 19271
+ 18989 19290
+ 233 19274
+ 19193 19292
= 19293 19196
= 19292 0
+ 19002 236
+ 19004 3146
= 19297 19231
refl 19296
law 19299
subst 19298 236 9200 19214 19300
+ 233 19231
+ 19004 6581
= 19302 19303
+ 232 11
+ 8 9267
= 19305 19306
all 19307
spec 37 128 524
spec 19308 19002 19309
spec 19304 113 19310
subst 19295 19296 19277 19301 19311
refl 19291
law 19313
subst 19294 19290 19277 19312 19314
+ 19273 0
+ 19193 6581
= 19316 19317
+ 19281 8
+ 19319 0
= 19320 19282
all 19321
spec 26 18989 524
spec 19322 128 19323
spec 19318 19271 19324
subst 19276 19291 19278 19315 19325
subst 19276 19278 19189 19289 19326
+ 19270 241
+ 19273 19168
= 19329 19316
= 19168 19124
refl 241
law 19332
subst 19331 240 19002 19043 19333
refl 19328
law 19335
subst 19330 241 19271 19334 19336
+ 0 19168
= 19169 19338
= 19167 19211
refl 239
law 19341
subst 19340 238 18989 19236 19342
refl 242
law 19344
subst 19339 239 19270 19343 19345
subst 19170 19328 19272 19337 19346
subst 19170 19272 19189 19327 19347
subst 19170 19189 19172 19269 19348
subst 19170 19172 243 19187 19349
intro 19350
intro 19351
gen 19352
gen 19353
gen 19354
gen 19355
gen 19356
gen 19357
gen 19358
mp 253 19166 19359
intro 19360
+ 597 8
= 0 19362
= 19362 0
spec 6 0 524
= 19362 16
refl 226
law 19367
subst 19366 225 1 3653 19368
subst 19364 5 0 19365 19369
subst 19363 226 0 19370 19368
subst 213 0 226 19371 524
intro 19372
gen 19373
gen 19374
gen 19375
mp 231 19361 19376
intro 19377
spec 18 0 524
spec 17 57 19379
= 0 6629
s 2
s 431
= 19383 177
refl 19382
law 19385
subst 19384 2 0 918 19386
addS 0 1
law 19388
subst 7280 19382 177 19387 19389
refl 2337
law 19391
subst 19381 2337 177 19390 19392
subst 17526 2337 222 19380 19393
gen 19394
mp 224 19378 19395
intro 19396
= 957 28
refl 563
law 19399
subst 19398 20 0 524 19400
= 236 469
refl 214
law 19403
subst 19402 113 8 524 19404
subst 3465 563 11 19401 19405
intro 19406
intro 19407
gen 19408
gen 19409
gen 19410
gen 19411
mp 221 19397 19412
intro 19413
= 0 8
imp 19415 95
spec 199 0 524
spec 198 8 19417
imp 122 95
imp 19419 12900
spec 190 8 524
spec 19420 0 19421
mp 184 19422 524
mp 188 19418 19423
spec 13019 0 13020
refl 0
law 19426
subst 19415 0 8 524 19427
mp 105 19425 19428
mp 109 524 19429
intro 19430
mp 19416 19424 19431
intro 19432
gen 19433
gen 19434
mp 211 19414 19435
intro 19436
= 161 20
imp 19438 95
all 19439
imp 19440 95
spec 173 8 524
= 17267 20
imp 19443 95
all 19444
imp 19445 95
imp 109 17271
imp 19446 19447
+ 12368 0
= 19449 20
imp 19450 95
all 19451
imp 19452 95
= 19449 8
imp 19454 95
all 19455
imp 19456 95
imp 109 19457
imp 19453 19458
all 19459
spec 126 9 524
spec 19460 0 19461
spec 19448 8 19462
imp 213 95
imp 19464 17271
imp 122 19465
spec 199 8 524
spec 19466 0 19467
mp 109 19468 524
mp 192 19469 524
mp 196 19463 19470
mp 188 19471 524
mp 19441 19442 19472
intro 19473
dne 19474
intro 19475
intro 19476
gen 19477
gen 19478
mp 204 19437 19479
intro 19480
spec 182 0 524
mp 176 19482 524
= 19449 113
imp 19484 95
all 19485
imp 19486 95
spec 19485 0 524
+ 12368 8
= 19489 0
= 0 134
refl 136
law 19492
subst 19491 136 20 524 19493
subst 13032 20 136 19494 13034
= 19489 129
refl 8
law 19497
subst 13029 8 177 524 19498
+ 113 177
+ 128 9
= 0 19501
= 19501 0
+ 113 222
+ 128 1188
= 19505 0
+ 57 114
= 15891 222
= 129 19124
spec 18 113 524
spec 19509 0 19510
refl 19507
law 19512
subst 19508 114 469 19511 19513
+ 128 222
+ 57 129
= 19515 19516
+ 233 11
+ 8 6581
= 19518 19519
all 19520
spec 37 113 524
spec 19521 57 19522
spec 19517 0 19523
subst 19506 19507 16077 19514 19524
= 19501 129
refl 19500
law 19527
subst 19526 177 222 19394 19528
subst 19503 19504 16077 19525 19529
subst 19502 19500 16077 19530 19528
+ 687 0
+ 12529 8
= 19533 0
+ 12529 0
= 19535 19516
= 1189 571
all 19537
spec 26 57 524
spec 19538 113 19539
spec 19536 0 19540
subst 19534 19507 16077 19514 19541
= 19489 16
= 12368 0
spec 19509 57 19510
+ 128 57
= 0 19546
= 19546 0
s 8498
s 8625
= 19550 177
refl 19549
law 19552
subst 19551 8498 113 10129 19553
addS 113 1
law 19555
subst 19548 19549 17266 19554 19556
refl 6671
law 19558
subst 19547 6671 17266 19557 19559
subst 19544 6671 687 19545 19560
refl 17267
law 19562
subst 19543 17266 687 19561 19563
subst 19490 19532 16077 19542 19564
subst 19490 16077 19500 19531 19565
subst 19496 177 8 19499 19566
subst 19490 136 20 19495 19567
mp 19443 19488 19568
intro 19569
mp 19487 524 19570
intro 19571
gen 19572
mp 180 19483 19573
intro 19574
dne 19575
mp 19446 524 19576
intro 19577
= 113 114
subst 19415 0 1 524 19427
= 0 8498
refl 3611
law 19582
subst 19581 3611 20 3613 19583
subst 19579 1 0 19580 19584
subst 1154 28 8 524 19585
mp 40 524 19586
intro 19587
dne 19588
mp 19446 524 19589
intro 19590
mp 176 19578 19591
intro 19592
dne 19593
mp 19446 524 19594
intro 19595
gen 19596
mp 108 524 19597
intro 19598
dne 19599
intro 19600
intro 19601
gen 19602
gen 19603
mp 200 19481 19604
intro 19605
= 11 160
imp 19607 95
all 19608
imp 19609 95
imp 278 19610
all 19611
imp 190 19612
all 19613
imp 103 95
imp 19615 16971
all 19616
ind 190
spec 103 0 524
mp 103 524 19619
intro 19620
dne 19621
intro 19622
gen 19623
mp 19617 19618 19624
= 28 17266
imp 19626 95
all 19627
imp 19628 95
= 11 12368
imp 19630 95
all 19631
imp 19632 95
spec 167 0 524
spec 166 20 19634
imp 6536 95
= 11 128
imp 19637 95
all 19638
imp 19639 95
imp 19636 19640
spec 19641 0 524
= 19449 9
imp 19643 95
all 19644
imp 19645 95
imp 6536 19646
spec 167 20 524
spec 19647 0 19648
mp 122 19649 524
subst 19457 177 8 19499 19650
mp 19446 524 19651
intro 19652
mp 19419 19642 19653
mp 12900 19635 19654
subst 19633 177 8 19499 19655
mp 19629 524 19656
intro 19657
gen 19658
mp 180 19483 19659
intro 19660
dne 19661
mp 19610 524 19662
intro 19663
= 11 17266
imp 19665 95
all 19666
imp 19667 95
spec 103 9 524
subst 19668 1 0 19580 19669
mp 19610 524 19670
intro 19671
mp 176 19664 19672
intro 19673
dne 19674
intro 19675
gen 19676
intro 19677
gen 19678
mp 19614 19625 19679
mp 191 19606 19680
intro 19681
= 177 1
imp 19683 95
= 9 177
imp 19685 95
all 19686
imp 19687 95
imp 19684 19688
imp 182 19689
all 19690
imp 1066 95
= 1 177
imp 19693 95
all 19694
imp 19695 95
imp 19692 19696
ind 182
mp 1066 524 1072
intro 19699
dne 19700
intro 19701
mp 19697 19698 19702
= 177 177
spec 19686 0 524
mp 19704 19705 17530
intro 19706
intro 19707
intro 19708
gen 19709
mp 19691 19703 19710
mp 183 19682 19711
intro 19712
nz 0
law 19714
+ 8 177
= 19716 431
+ 0 9
= 19718 2
= 9 1
imp 19719 19720
+ 0 160
= 19722 16
= 160 8
imp 19723 19724
all 19725
spec 49 177 524
spec 19726 1 19727
spec 19721 8 19728
+ 20 9
= 19730 0
+ 160 8
= 19732 0
= 0 3611
refl 431
law 19735
subst 19734 431 8 894 19736
subst 19733 8 431 19737 524
= 0 19732
+ 721 8
= 19740 0
= 572 222
= 28 45
spec 18 8 524
spec 19743 0 19744
refl 571
law 19746
subst 19742 11 16 19745 19747
+ 57 28
= 1205 19749
spec 19538 8 19539
spec 19750 0 19751
subst 19741 571 560 19748 19752
= 19732 16
spec 19743 57 19744
= 0 6650
s 3611
= 19757 177
refl 19383
law 19759
subst 19758 431 8 894 19760
addS 8 1
law 19762
subst 18039 19383 9 19761 19763
refl 6629
law 19765
subst 19756 6629 9 19764 19766
subst 17291 6629 1188 19755 19767
refl 10
law 19769
subst 19754 9 1188 19768 19770
subst 19733 1189 560 19753 19771
subst 19739 10 560 19772 19770
+ 8 222
+ 20 1188
= 19775 0
+ 20 222
= 19777 19749
+ 113 11
+ 8 114
= 19779 19780
all 19781
spec 37 8 524
spec 19782 57 19783
spec 19778 0 19784
subst 19776 571 560 19748 19785
= 19730 28
refl 19716
law 19788
subst 19787 177 222 19394 19789
subst 19731 19774 560 19786 19790
subst 19731 560 10 19773 19791
subst 19731 10 431 19738 19792
mp 19717 19729 19793
mp 19683 19715 19794
mp 95 524 19795
intro 19796
gen 19797
mp 171 524 19798
intro 19799
dne 19800
intro 19801
gen 19802
mp 174 19713 19803
intro 19804
= 17267 160
imp 19806 95
all 19807
imp 19808 95
spec 19807 0 524
+ 17266 8
= 19811 177
= 0 136
refl 28
law 19814
subst 19813 28 8 524 19815
subst 13029 8 28 19816 19498
= 19811 0
+ 57 45
s 28
s 136
= 0 19821
= 19821 0
+ 45 57
+ 8 113
+ 19825 57
= 19826 0
+ 0 721
= 19774 571
spec 37 0 524
spec 36 57 19830
spec 19829 20 19831
+ 0 6650
+ 8 6671
= 19834 11
= 114 469
spec 18 20 524
spec 19836 57 19837
refl 19833
law 19839
subst 19835 6650 721 19838 19840
+ 19825 0
= 19842 19780
spec 26 0 524
spec 25 20 19844
spec 19843 57 19845
subst 19827 19833 19828 19841 19846
subst 19827 19828 19819 19832 19847
s 45
= 0 19826
+ 45 1
s 19851
+ 19825 1
s 19853
= 19854 177
add0 45
law 19856
refl 19852
law 19858
subst 19855 19851 45 19857 19859
addS 45 1
law 19861
subst 19827 19852 19849 19860 19862
refl 19824
law 19864
subst 19850 19824 19849 19863 19865
= 19821 177
spec 19836 0 19837
refl 19820
law 19869
subst 19867 28 45 19868 19870
subst 19823 19849 19824 19866 19871
subst 19823 19824 19819 19848 19872
subst 19822 19820 19819 19873 19870
+ 687 8
= 19875 0
+ 57 136
= 19877 222
refl 19749
law 19879
subst 19878 28 45 19868 19880
= 19532 19507
spec 19538 20 19539
spec 19882 0 19883
subst 19876 19749 19819 19881 19884
= 19811 16
= 17266 0
= 0 6671
= 6671 0
= 19549 177
refl 19757
law 19891
subst 19890 3611 20 3613 19892
addS 20 1
law 19894
subst 19889 19757 160 19893 19895
refl 6650
law 19897
subst 19888 6650 160 19896 19898
subst 19887 6650 721 19838 19899
refl 161
law 19901
subst 19886 160 721 19900 19902
subst 19818 1205 19819 19885 19903
subst 19818 19819 19820 19874 19904
subst 19812 28 8 19817 19905
mp 162 19810 19906
intro 19907
mp 19809 524 19908
intro 19909
gen 19910
mp 108 524 19911
intro 19912
dne 19913
intro 19914
gen 19915
gen 19916
mp 168 19805 19917
intro 19918
+ 264 0
= 19920 147
imp 19921 95
all 19922
imp 19923 95
+ 18962 0
= 19925 264
imp 19926 95
all 19927
imp 19928 95
* 8 113
+ 19930 266
+ 264 19931
= 19932 147
spec 19927 19931 524
* 20 128
+ 19935 70
+ 18962 19936
= 19937 19153
= 0 12063
refl 16361
law 19940
subst 19939 16361 128 524 19941
subst 13012 128 16361 19942 13014
* 12063 8
+ 19935 19944
+ 18962 19945
* 12063 0
= 19946 19947
= 0 467
refl 114
law 19950
subst 19949 114 20 524 19951
subst 13032 20 114 19952 13034
= 19946 0
+ 19930 18980
+ 19002 19955
+ 70 19956
* 16361 114
* 12063 467
= 0 19959
= 19959 0
+ 8 233
* 19962 469
+ 20 232
* 19964 14124
= 19965 0
+ 70 19930
+ 19002 18980
+ 19967 19968
+ 19147 19935
* 128 232
+ 19004 19971
+ 19970 19972
= 19973 0
+ 19930 19968
+ 70 19975
+ 19935 19972
+ 19147 19977
+ 19147 0
= 19978 19979
+ 19935 19231
+ 19935 0
+ 19004 19982
= 19981 19983
+ 18980 11
+ 18980 0
+ 8 19986
= 19985 19987
all 19988
spec 37 19930 524
spec 19989 19002 19990
spec 19984 18980 19991
refl 19976
law 19993
subst 19980 19975 19956 19992 19994
+ 19970 0
+ 19147 19982
= 19996 19997
+ 19148 8
+ 19999 0
+ 19148 11
= 20000 20001
all 20002
spec 26 70 524
spec 20003 19930 20004
spec 19998 19968 20005
subst 19974 19976 19957 19995 20006
* 8 469
* 233 469
+ 20008 20009
* 20 14124
* 232 14124
+ 20011 20012
= 20013 0
+ 19967 20009
+ 19970 20012
= 20016 19996
= 20012 0
+ 240 264
+ 19029 18962
= 20020 0
+ 19002 264
+ 19004 18962
= 20023 19231
refl 20022
law 20025
subst 20024 264 18980 18992 20026
= 20020 18996
refl 20019
law 20029
subst 20028 240 19002 19043 20030
subst 20021 20022 19968 20027 20031
* 232 11
+ 19029 238
= 20033 20034
spec 19118 0 19119
spec 20035 113 20036
subst 20018 20019 19968 20032 20037
refl 20015
law 20039
subst 20017 20009 19968 20038 20040
+ 0 20012
= 20013 20042
= 20011 0
+ 65 19930
+ 75 19935
+ 0 19935
= 20046 20047
spec 6043 0 6044
refl 20045
law 20050
subst 20048 65 70 20049 20051
* 113 11
* 113 0
+ 149 20054
= 20053 20055
all 20056
spec 80 8 524
spec 20057 0 20058
spec 78 113 20059
subst 20044 20045 19967 20052 20060
refl 20010
law 20062
subst 20043 20008 19967 20061 20063
subst 20014 20015 19969 20041 20064
* 19964 0
+ 76 238
= 20066 20067
+ 20054 65
= 5179 20069
all 20070
spec 86 8 524
spec 20071 233 20072
spec 20068 469 20073
subst 19966 20010 19969 20065 20074
subst 19966 19969 19957 20007 20075
* 19962 114
* 19964 467
= 20078 20066
refl 20077
law 20080
subst 20079 114 469 19511 20081
* 0 467
= 19959 20083
+ 0 232
= 9267 20085
spec 18 233 524
spec 20086 8 20087
refl 19958
law 20089
subst 20084 16361 19962 20088 20090
subst 19961 20077 19963 20082 20091
subst 19961 19963 19957 20076 20092
subst 19960 19958 19957 20093 20090
+ 19002 19930
+ 70 20095
+ 18980 20096
+ 19004 19935
+ 19147 20098
+ 19971 20099
= 20100 0
+ 18980 20095
+ 70 20102
+ 19971 20098
+ 19147 20104
= 20105 19979
= 20104 0
+ 18980 19930
+ 19002 20108
+ 19971 19935
+ 19004 20110
= 20111 19231
+ 19971 0
+ 0 19971
= 20113 20114
spec 18 18980 524
spec 20115 19930 20116
refl 20109
law 20118
subst 20112 20108 19955 20117 20119
+ 19971 19231
+ 19004 20113
= 20121 20122
* 233 9351
+ 20124 11
+ 20124 0
+ 8 20126
= 20125 20127
all 20128
spec 37 18980 524
spec 20129 19002 20130
spec 20123 19930 20131
subst 20107 20109 19956 20120 20132
refl 20103
law 20134
subst 20106 20102 19956 20133 20135
+ 19971 19979
+ 19147 20113
= 20137 20138
spec 20129 70 20130
spec 20139 20095 20140
subst 20101 20103 19957 20136 20141
* 16361 0
+ 19930 20143
+ 18980 20144
+ 19971 19945
= 20146 20113
= 19945 0
+ 70 19002
+ 19930 20149
+ 19147 19004
+ 19935 20151
= 20152 0
+ 19930 19002
+ 70 20154
+ 19935 19004
+ 19147 20156
= 20157 19979
= 19982 20047
spec 18 19930 524
spec 20159 19002 20160
refl 20155
law 20162
subst 20158 20154 20095 20161 20163
+ 19935 19979
= 20165 19997
spec 19989 70 19990
spec 20166 19002 20167
subst 20153 20155 20096 20164 20168
= 19945 19982
= 19944 0
* 19962 0
* 19964 8
= 20173 0
+ 65 240
+ 75 19029
= 20176 0
+ 70 240
+ 19147 19029
= 20179 19979
refl 20178
law 20181
subst 20180 240 19002 19043 20182
+ 0 19029
= 20176 20184
refl 20175
law 20186
subst 20185 65 70 20049 20187
subst 20177 20178 20149 20183 20188
spec 20068 0 20073
subst 20174 20175 20149 20189 20190
= 19944 70
refl 20143
law 20193
subst 20192 16361 19962 20088 20194
subst 20171 20172 20149 20191 20195
refl 20144
law 20197
subst 20170 20143 20149 20196 20198
subst 20148 20150 20096 20169 20199
refl 20145
law 20201
subst 20147 20144 20096 20200 20202
+ 0 19945
= 19946 20204
+ 264 20144
refl 20206
law 20207
subst 20205 264 18980 18992 20208
subst 19954 20145 20097 20203 20209
subst 19954 20097 19957 20142 20210
subst 19954 19957 19958 20094 20211
subst 19948 114 20 19953 20212
subst 19938 16361 128 19943 20213
mp 19933 19934 20214
intro 20215
mp 19929 524 20216
intro 20217
gen 20218
mp 117 524 20219
intro 20220
dne 20221
mp 19924 524 20222
intro 20223
gen 20224
mp 132 524 20225
intro 20226
dne 20227
intro 20228
intro 20229
gen 20230
gen 20231
gen 20232
gen 20233
mp 159 19919 20234
intro 20235
+ 2921 0
= 20237 134
imp 20238 95
all 20239
imp 20240 95
+ 7436 0
= 20242 2921
imp 20243 95
all 20244
imp 20245 95
+ 2921 11
= 20247 134
spec 20244 11 524
+ 7436 21
= 20250 469
= 20250 16897
= 20250 0
+ 113 233
+ 8 20254
+ 0 20255
+ 16361 114
+ 12063 467
= 0 20258
= 20258 0
+ 19962 469
+ 19964 14124
= 20262 0
+ 0 20254
+ 8 20264
spec 19782 0 19783
spec 35 20254 20266
+ 233 469
+ 8 20268
+ 232 14124
+ 20 20270
= 20271 28
= 20270 0
+ 0 2921
+ 8 7436
= 20275 11
spec 20086 113 20087
refl 20274
law 20278
subst 20276 2921 20254 20277 20279
+ 9351 11
+ 8 12243
= 20281 20282
all 20283
spec 37 233 524
spec 20284 0 20285
spec 19307 113 20286
subst 20273 20274 20264 20280 20287
refl 20269
law 20289
subst 20272 20268 20264 20288 20290
+ 19964 0
+ 20 9267
= 20292 20293
= 407 19779
all 20295
spec 26 8 524
spec 20296 233 20297
spec 20294 469 20298
subst 20263 20269 20265 20291 20299
subst 20263 20265 20256 20267 20300
+ 19962 114
+ 19964 467
= 20303 20292
refl 20302
law 20305
subst 20304 114 469 19511 20306
+ 0 467
= 20258 20308
refl 20257
law 20310
subst 20309 16361 19962 20088 20311
subst 20260 20302 20261 20307 20312
subst 20260 20261 20256 20301 20313
subst 20259 20257 20256 20314 20311
+ 20254 16
+ 128 232
+ 20317 563
= 20318 0
+ 0 19962
+ 113 20320
+ 8 19964
+ 128 20322
= 20323 0
+ 113 19962
+ 0 20325
+ 128 19964
+ 8 20327
= 20328 11
+ 128 28
+ 20 129
= 20330 20331
spec 19521 8 19522
spec 20332 233 20333
refl 20326
law 20335
subst 20329 20325 20255 20334 20336
+ 128 11
+ 8 129
= 20338 20339
spec 19521 0 19522
spec 20340 19962 20341
subst 20324 20326 20256 20337 20342
+ 233 16
+ 113 20344
+ 232 563
+ 128 20346
= 20347 129
= 20346 0
+ 0 16361
+ 8 12063
= 20351 11
refl 20350
law 20353
subst 20352 16361 19962 20088 20354
spec 19307 8 20286
subst 20349 20350 20320 20355 20356
refl 20345
law 20358
subst 20348 20344 20320 20357 20359
+ 20317 0
+ 128 9267
= 20361 20362
+ 16361 0
= 20364 19518
all 20365
spec 26 113 524
spec 20366 233 20367
spec 20363 16 20368
subst 20319 20345 20321 20360 20369
subst 20319 20321 20256 20343 20370
+ 20254 11
+ 20317 21
= 20373 20361
refl 20372
law 20375
subst 20374 11 16 19745 20376
+ 0 21
= 20250 20378
refl 20247
law 20380
subst 20379 2921 20254 20277 20381
subst 20253 20372 20316 20377 20382
subst 20253 20316 20256 20371 20383
subst 20253 20256 20257 20315 20384
subst 20252 114 20 19953 20385
subst 20251 16361 128 19943 20386
mp 20248 20249 20387
intro 20388
mp 20246 524 20389
intro 20390
gen 20391
mp 117 524 20392
intro 20393
dne 20394
mp 20241 524 20395
intro 20396
gen 20397
mp 132 524 20398
intro 20399
dne 20400
intro 20401
intro 20402
gen 20403
gen 20404
gen 20405
gen 20406
mp 146 20236 20407
intro 20408
= 20338 20
spec 6583 11 524
+ 233 21
= 20412 0
= 20412 16
= 0 3590
refl 467
law 20416
subst 20415 467 113 524 20417
subst 13022 113 467 20418 13024
+ 0 14124
+ 467 0
+ 3590 8
= 0 20422
= 20422 0
+ 14124 0
+ 14139 8
= 20426 0
+ 8 19124
spec 35 128 20266
+ 20 16361
= 20430 28
spec 19212 0 19213
refl 20339
law 20433
subst 20431 129 19124 20432 20434
+ 14139 0
+ 20 6581
= 20436 20437
spec 20296 128 20297
spec 20438 0 20439
subst 20427 20339 20428 20435 20440
subst 20427 20428 20420 20429 20441
= 20422 16
spec 19212 8 19213
refl 20421
law 20445
subst 20443 467 14124 20444 20446
subst 20424 20425 20420 20442 20447
subst 20423 20421 20420 20448 20446
+ 128 16
+ 233 563
= 20451 0
+ 8 3590
= 20453 11
refl 20308
law 20455
subst 20454 467 14124 20444 20456
spec 19308 0 19309
spec 19520 8 20458
subst 20452 20308 20420 20457 20459
= 20412 6581
refl 20338
law 20462
subst 20461 11 16 19745 20463
subst 20413 20450 20420 20460 20464
subst 20413 20420 20421 20449 20465
subst 20414 467 113 20419 20466
subst 20413 114 20 19953 20467
mp 20410 20411 20468
intro 20469
mp 6585 524 20470
intro 20471
gen 20472
mp 117 524 20473
intro 20474
dne 20475
mp 12223 524 20476
intro 20477
gen 20478
mp 117 524 20479
intro 20480
dne 20481
intro 20482
intro 20483
gen 20484
gen 20485
gen 20486
mp 127 20409 20487
intro 20488
spec 107 1 524
subst 8962 8 0 524 894
mp 8510 20490 20491
intro 20492
intro 20493
gen 20494
gen 20495
mp 112 20489 20496
intro 20497
spec 101 0 524
mp 6 20499 19365
intro 20500
gen 20501
mp 104 20498 20502
intro 20503
spec 96 1 524
mp 3 20505 918
intro 20506
gen 20507
mp 99 20504 20508
intro 20509
* 75 177
* 8 177
* 20 20512
= 20511 20513
imp 90 20514
all 20515
* 65 1
* 8 51
= 20517 20518
ind 90
* 75 1
= 20521 0
* 8 1
* 20 1
= 20524 76
= 0 20523
mul0 0
law 20527
refl 51
law 20529
subst 20526 51 1 20528 20530
refl 20523
law 20532
subst 20525 1 51 20531 20533
= 0 20524
mul0 8
law 20536
subst 20535 20523 1 20537 20533
subst 1049 20523 20518 20534 20538
mul0 65
law 20540
subst 20522 1 20518 20539 20541
mp 20519 20520 20542
* 254 9
= 20544 0
+ 88 75
* 254 8
+ 20547 254
= 20548 0
+ 89 75
* 113 75
+ 20551 254
= 20552 0
+ 65 8
* 20 20554
+ 75 20
* 113 20556
= 20557 20054
* 20 9
= 0 20559
mulS 8 0
law 20561
refl 20512
law 20563
subst 20560 20512 20554 20562 20564
refl 20555
law 20566
subst 20558 20554 20512 20565 20567
= 0 20557
+ 75 0
* 113 20570
+ 20551 20054
= 20571 20572
* 128 11
+ 18898 266
= 20574 20575
all 20576
spec 80 20 524
spec 20577 65 20578
spec 20573 8 20579
subst 20569 20555 20550 20580 20567
subst 20553 20555 20513 20568 20581
+ 0 254
= 20548 20583
refl 20546
law 20585
subst 20584 88 89 524 20586
subst 20549 20550 20513 20582 20587
mulS 75 0
law 20589
subst 20545 20546 20513 20588 20590
intro 20591
gen 20592
mp 20516 20543 20593
gen 20594
gen 20595
mp 93 20510 20596
intro 20597
* 214 8
= 20599 0
* 0 21
* 8 214
= 20602 0
+ 6042 70
+ 19930 19147
= 20605 0
+ 76 70
+ 149 19147
= 20608 18967
spec 71 8 2476
refl 20607
law 20611
subst 20609 70 65 20610 20612
+ 0 19147
= 20605 20614
spec 71 20 2476
refl 20604
law 20617
subst 20615 6042 76 20616 20618
subst 20606 20607 83 20613 20619
* 8 114
+ 19930 65
= 20621 20622
spec 80 0 524
spec 79 20 20624
spec 20623 8 20625
subst 20603 20604 83 20620 20626
spec 3685 0 3686
subst 20600 20601 83 20627 20628
gen 20629
gen 20630
gen 20631
mp 87 20598 20632
intro 20633
* 20 19716
* 20 177
+ 75 20636
= 20635 20637
imp 78 20638
all 20639
* 8 2
+ 65 20523
= 20641 20642
ind 78
* 20 431
= 20645 0
= 75 0
+ 65 1
+ 75 1
= 20649 20570
refl 20648
law 20651
subst 20650 1 20523 20538 20652
= 0 20649
add0 65
law 20655
subst 20654 20648 65 20656 20652
subst 20647 20648 20642 20653 20657
= 20645 76
refl 20641
law 20660
subst 20659 2 0 918 20661
subst 20646 65 20642 20658 20662
mp 20643 20644 20663
* 113 19730
= 20665 0
* 20 12
* 113 282
= 20668 0
+ 74 20
* 113 21
+ 20671 113
= 20672 0
+ 77 20
+ 254 149
+ 20675 113
= 20676 0
+ 76 20
+ 75 20678
+ 149 113
+ 254 20680
+ 254 0
= 20681 20682
* 113 9
= 0 20684
mulS 20 0
law 20686
refl 20636
law 20688
subst 20685 20636 20678 20687 20689
refl 20679
law 20691
subst 20683 20678 20636 20690 20692
+ 20675 0
+ 254 18967
= 20694 20695
+ 19145 8
+ 20697 0
+ 19145 11
= 20698 20699
all 20700
spec 26 75 524
spec 20701 76 20702
spec 20696 20 20703
subst 20677 20679 20637 20693 20704
= 20672 469
refl 20670
law 20707
subst 20706 74 77 524 20708
subst 20673 20674 20637 20705 20709
mulS 20 11
law 20711
subst 20669 20670 20637 20710 20712
= 20665 20054
addS 8 0
law 20715
refl 20635
law 20717
subst 20714 19716 12 20716 20718
subst 20666 20667 20637 20713 20719
intro 20720
gen 20721
mp 20640 20664 20722
gen 20723
gen 20724
mp 81 20634 20725
intro 20726
* 177 8
= 20512 20728
imp 71 20729
all 20730
= 51 54
ind 71
= 20523 0
= 0 574
refl 54
law 20736
subst 20735 54 1 906 20737
subst 20734 1 54 20738 20528
mp 20732 20733 20739
= 20559 0
= 20556 0
+ 70 8
* 9 20
= 0 20744
spec 68 0 524
spec 67 8 20746
refl 20728
law 20748
subst 20745 20728 20743 20747 20749
= 20556 45
refl 20554
law 20752
subst 20751 65 70 524 20753
subst 20742 20743 20728 20750 20754
subst 20741 20554 20728 20755 20562
intro 20756
gen 20757
mp 20731 20740 20758
gen 20759
mp 73 20727 20760
intro 20761
* 9 177
+ 20512 177
= 20763 20764
imp 67 20765
all 20766
* 177 1
+ 51 1
= 20768 20769
ind 67
* 9 1
= 20772 0
+ 20523 1
= 0 20774
add0 51
law 20776
refl 20769
law 20778
subst 20775 20769 51 20777 20779
subst 1049 51 20769 20780 20531
mul0 177
law 20782
subst 20773 1 20769 20781 20783
mp 20770 20771 20784
* 160 9
= 20786 0
+ 64 9
* 160 8
+ 20789 160
= 20790 0
+ 66 9
+ 75 8
+ 20793 160
= 20794 0
+ 66 8
s 20796
+ 20793 20
s 20798
= 20799 0
+ 20554 0
s 20801
+ 20556 8
s 20803
= 20804 0
+ 20554 177
+ 20556 9
= 20807 19718
refl 20806
law 20809
subst 20808 20554 20512 20565 20810
= 0 20807
addS 20554 0
law 20813
subst 20812 20806 20802 20814 20810
subst 20805 20806 20764 20811 20815
= 20799 177
+ 20793 0
+ 20570 8
= 20818 20819
+ 254 8
+ 20821 0
+ 20682 8
= 20822 20823
all 20824
spec 32 65 524
spec 20825 0 20826
spec 20820 8 20827
refl 20797
law 20829
subst 20817 20796 20801 20828 20830
subst 20800 20802 20764 20816 20831
addS 66 8
law 20833
subst 20795 20797 20764 20832 20834
= 20790 19722
refl 20788
law 20837
subst 20836 64 66 524 20838
subst 20791 20792 20764 20835 20839
mulS 9 0
law 20841
subst 20787 20788 20764 20840 20842
intro 20843
gen 20844
mp 20767 20785 20845
gen 20846
mp 69 20762 20847
intro 20848
* 57 177
= 20850 177
imp 62 20851
all 20852
ind 62
mul0 57
law 20855
mp 4886 20854 20856
* 57 9
= 20858 0
= 567 0
s 671
s 577
= 20862 0
s 61
s 566
= 20865 177
refl 20864
law 20867
subst 20866 61 0 524 20868
= 20862 177
add0 61
law 20871
refl 20861
law 20873
subst 20870 671 61 20872 20874
subst 20863 20864 177 20869 20875
addS 61 1
law 20877
subst 20860 20861 177 20876 20878
mulS 57 0
law 20880
subst 20859 673 177 20879 20881
intro 20882
gen 20883
mp 20853 20857 20884
mp 63 20849 20885
intro 20886
* 8 57
= 20888 0
+ 51 0
+ 20523 8
= 20891 0
= 20891 16
refl 20890
law 20894
subst 20893 51 1 20528 20895
subst 20892 5 0 19365 20896
mulS 0 1
law 20898
subst 20889 20890 0 20897 20899
gen 20900
mp 60 20887 20901
intro 20902
* 1 177
= 20904 1
imp 55 20905
all 20906
* 1 1
= 20908 1
ind 55
mul0 1
law 20911
mp 20909 20910 20912
* 1 9
= 20914 0
= 755 0
add0 54
law 20917
subst 20916 54 1 524 20918
mulS 1 0
law 20920
subst 20915 810 1 20919 20921
intro 20922
gen 20923
mp 20907 20913 20924
mp 56 20903 20925
intro 20926
gen 20528
mp 53 20927 20928
intro 20929
= 114 28
= 113 20
imp 20931 20932
= 129 11
imp 20934 875
all 20935
spec 43 20 524
spec 20936 8 20937
spec 20933 0 20938
= 19825 0
spec 17 8 19379
subst 20940 16 11 20941 524
subst 5087 45 11 20942 19868
mp 39 20939 20943
intro 20944
gen 20945
gen 20946
gen 20947
mp 50 20930 20948
intro 20949
+ 20 177
= 20951 19716
imp 20952 40
imp 41 20953
all 20954
= 431 2
imp 20956 105
ind 41
subst 8962 2 0 918 524
subst 213 431 0 20959 19737
intro 20960
mp 20957 20958 20961
= 19820 12
inj 28 11
law 20964
+ 113 9
= 20966 0
subst 20967 19716 12 20716 524
= 0 20966
addS 20 0
law 20970
refl 20951
law 20972
subst 20969 20951 19820 20971 20973
subst 19823 20951 12 20968 20974
mp 20963 20965 20975
mp 39 524 20976
intro 20977
intro 20978
gen 20979
mp 20955 20962 20980
gen 20981
gen 20982
mp 44 20950 20983
intro 20984
+ 113 21
= 20986 0
+ 957 0
+ 20 114
= 20988 20989
spec 20296 20 20297
spec 20990 0 20991
= 13054 16
spec 19836 8 19837
refl 22
law 20995
subst 20993 21 563 20994 20996
subst 13294 9017 34 20992 20997
= 0 13054
+ 113 28
= 379 21000
= 20421 20338
all 21002
spec 26 20 524
spec 21003 8 21004
spec 21001 0 21005
subst 20999 22 23 21006 20996
subst 20987 22 34 20998 21007
gen 21008
gen 21009
gen 21010
mp 38 20985 21011
intro 21012
+ 20 16
+ 136 20
= 0 21015
spec 21003 0 21004
spec 20295 8 21017
refl 29
law 21019
subst 21016 29 21014 21018 21020
= 20986 114
refl 23
law 21023
subst 21022 11 16 19745 21024
subst 20987 21014 29 21021 21025
subst 13294 23 29 21026 21006
gen 21027
gen 21028
gen 21029
mp 33 21013 21030
intro 21031
+ 21 177
+ 20 19716
= 21033 21034
imp 24 21035
all 21036
+ 11 1
+ 8 2
= 21038 21039
ind 24
+ 21 1
= 21042 0
= 21 28
= 0 431
refl 2
law 21046
subst 21045 2 0 918 21047
refl 11
law 21049
subst 21044 0 2 21048 21050
add0 11
law 21052
subst 21043 11 21039 21051 21053
mp 21040 21041 21054
+ 214 9
= 21056 0
s 22
s 13054
= 21059 0
s 23
s 20986
= 21062 0
= 13794 114
= 0 19730
subst 21065 19716 12 20716 19789
refl 460
law 21067
subst 21064 12 19716 21066 21068
= 0 13794
addS 20 11
law 21071
subst 21070 460 21061 21072 21068
subst 21063 460 21034 21069 21073
= 21059 177
refl 21058
law 21076
subst 21075 22 23 524 21077
subst 21060 21061 21034 21074 21078
addS 21 0
law 21080
subst 21057 21058 21034 21079 21081
intro 21082
gen 21083
mp 21037 21055 21084
gen 21085
gen 21086
mp 27 21032 21087
intro 21088
+ 177 8
= 19716 21090
imp 17 21091
all 21092
= 2 5
ind 17
= 0 887
refl 5
law 21097
subst 21096 5 0 19365 21098
subst 8510 0 5 21099 918
mp 21094 21095 21100
+ 9 20
= 0 21102
spec 14 0 524
spec 13 8 21104
refl 21090
law 21106
subst 21103 21090 9087 21105 21107
= 282 177
subst 21109 11 16 524 950
subst 570 9087 21090 21108 21110
subst 19731 12 21090 21111 20716
intro 21112
gen 21113
mp 21093 21101 21114
gen 21115
mp 19 21089 21116
intro 21117
+ 9 177
s 19716
= 21119 21120
imp 13 21121
all 21122
+ 177 1
= 21124 19382
ind 13
+ 9 1
= 21127 0
subst 19685 0 2 21048 17530
add0 177
law 21130
subst 21128 177 19382 21129 21131
mp 21125 21126 21132
+ 160 9
= 21134 0
s 10
s 19732
= 21137 0
= 9281 177
refl 9366
law 21140
subst 21139 12 19716 21066 21141
= 21137 177
refl 21136
law 21144
subst 21143 10 12 524 21145
subst 21138 9366 21120 21142 21146
addS 9 0
law 21148
subst 21135 21136 21120 21147 21149
intro 21150
gen 21151
mp 21123 21133 21152
gen 21153
mp 15 21118 21154
intro 21155
+ 1 177
= 21157 177
imp 6 21158
all 21159
ind 6
mp 809 21161 924
+ 1 9
= 21163 0
s 5
s 887
= 21166 177
refl 21165
law 21168
subst 21167 5 0 524 21169
addS 1 0
law 21171
subst 21164 21165 177 21170 21172
intro 21173
gen 21174
mp 21160 21162 21175
mp 7 21156 21176
intro 21177
gen 918
mp 4 21178 21179"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 14 result1 bodyOk))
theorem exportedNegative :
    (((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (n0 + n1))) → False)) → False))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → (((∀ n1 : Nat, (((n0 + n1) = ((Nat.succ (Nat.succ (Nat.succ 0))) * 0)) → False)) → False) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1)) + n2) = n0) → False)) → False) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n1 + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((n0 + n1) + n3) = (Nat.succ 0)) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (n0 + n2)) → False)) → False) → ((∀ n3 : Nat, (((n0 + n3) = ((Nat.succ (Nat.succ (Nat.succ 0))) * n2)) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n1 + n3) = n2) → False)) → False) → (((∀ n3 : Nat, (((n0 + n3) = ((Nat.succ (Nat.succ (Nat.succ 0))) * n1)) → False)) → False) → ((∀ n3 : Nat, (((n0 + n3) = ((Nat.succ (Nat.succ (Nat.succ 0))) * n2)) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n1 + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((n0 + n2) + n3) = (Nat.succ 0)) → False)) → False) → ((∀ n3 : Nat, ((((n0 + n1) + n3) = (Nat.succ 0)) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n1 + n3) = n2) → False)) → False) → (((∀ n3 : Nat, (((n2 + n3) = ((Nat.succ (Nat.succ (Nat.succ 0))) * n0)) → False)) → False) → ((∀ n3 : Nat, (((n1 + n3) = ((Nat.succ (Nat.succ (Nat.succ 0))) * n0)) → False)) → False)))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, ((((n0 + 0) + n1) = (Nat.succ 0)) → False)) → False) → ((∀ n1 : Nat, (((n0 + n1) = (Nat.succ 0)) → False)) → False))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, (((n0 + n1) = ((Nat.succ (Nat.succ (Nat.succ 0))) * 0)) → False)) → False) → ((∀ n1 : Nat, (((n0 + n1) = (Nat.succ 0)) → False)) → False))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, (((n0 + n1) = (Nat.succ 0)) → False)) → False) → ((∀ n1 : Nat, ((((n0 + 0) + n1) = (Nat.succ 0)) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + n1) = (n1 + n0)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((n0 = (Nat.succ (n1 + n2))) → ((n1 = n3) → ((n2 = n4) → (n0 = (Nat.succ (n3 + n4))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((Nat.succ ((Nat.succ (n0 + n1)) + n2)) = (((n0 + n1) + n2) + (Nat.succ (Nat.succ 0))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((Nat.succ (n0 + (Nat.succ (n1 + n2)))) = (((n0 + n1) + n2) + (Nat.succ (Nat.succ 0))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((n2 = (Nat.succ (n3 + n4))) → ((Nat.succ ((Nat.succ (n0 + n3)) + (Nat.succ (n4 + n1)))) = (((n0 + n2) + n1) + (Nat.succ (Nat.succ 0)))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (n0 + n1)) + n2) = (Nat.succ 0)) → False)) → False) → (n0 = 0)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (n0 + n1)) + n2) = (Nat.succ 0)) → False)) → False) → (n1 = 0)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = (n0 + n1)) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ (n0 + n1))) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((n1 + n2) = (Nat.succ 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n0)) + n2) = (Nat.succ n1)) → False)) → False) → False))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (n0 + n1)))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) → ((∃ n1 : Nat, ((n0 + n1) = ((Nat.succ (Nat.succ (Nat.succ 0))) * 0))) → False))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1)) + n2) = n0)) → False)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n1 + n3) = n2)) → ((∃ n3 : Nat, (((n0 + n1) + n3) = (Nat.succ 0))) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (n0 + n2))) → (∃ n3 : Nat, ((n0 + n3) = ((Nat.succ (Nat.succ (Nat.succ 0))) * n2))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n1 + n3) = n2)) → ((∃ n3 : Nat, ((n0 + n3) = ((Nat.succ (Nat.succ (Nat.succ 0))) * n1))) → (∃ n3 : Nat, ((n0 + n3) = ((Nat.succ (Nat.succ (Nat.succ 0))) * n2)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n1 + n3) = n2)) → ((∃ n3 : Nat, (((n0 + n2) + n3) = (Nat.succ 0))) → (∃ n3 : Nat, (((n0 + n1) + n3) = (Nat.succ 0)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n1 + n3) = n2)) → ((∃ n3 : Nat, ((n2 + n3) = ((Nat.succ (Nat.succ (Nat.succ 0))) * n0))) → (∃ n3 : Nat, ((n1 + n3) = ((Nat.succ (Nat.succ (Nat.succ 0))) * n0)))))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (((n0 + 0) + n1) = (Nat.succ 0))) → (∃ n1 : Nat, ((n0 + n1) = (Nat.succ 0))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, ((n0 + n1) = ((Nat.succ (Nat.succ (Nat.succ 0))) * 0))) → (∃ n1 : Nat, ((n0 + n1) = (Nat.succ 0))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, ((n0 + n1) = (Nat.succ 0))) → (∃ n1 : Nat, (((n0 + 0) + n1) = (Nat.succ 0))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + n1) = (n1 + n0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((n0 = (Nat.succ (n1 + n2))) → ((n1 = n3) → ((n2 = n4) → (n0 = (Nat.succ (n3 + n4))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((Nat.succ ((Nat.succ (n0 + n1)) + n2)) = (((n0 + n1) + n2) + (Nat.succ (Nat.succ 0))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((Nat.succ (n0 + (Nat.succ (n1 + n2)))) = (((n0 + n1) + n2) + (Nat.succ (Nat.succ 0))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((n2 = (Nat.succ (n3 + n4))) → ((Nat.succ ((Nat.succ (n0 + n3)) + (Nat.succ (n4 + n1)))) = (((n0 + n2) + n1) + (Nat.succ (Nat.succ 0)))))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (n0 + n1)) + n2) = (Nat.succ 0))) → (n0 = 0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (n0 + n1)) + n2) = (Nat.succ 0))) → (n1 = 0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) → (∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = (n0 + n1))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) → (∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ (n0 + n1)))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → ((∃ n2 : Nat, ((n1 + n2) = (Nat.succ 0))) → ((∃ n2 : Nat, (((Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n0)) + n2) = (Nat.succ n1))) → False)))))))))) :=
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
