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
imp 216 9"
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
= 222 8
imp 282 95
all 283
imp 284 95
s 57
s 286
* 287 1
= 11 288
imp 289 95
all 290
imp 291 95
imp 292 95
imp 285 293
all 294
* 287 20
s 296
+ 297 0
= 298 8
imp 299 95
all 300
imp 301 95
* 287 8
s 303
+ 304 0
= 305 20
imp 306 95
all 307
imp 308 95
imp 309 95
imp 302 310
all 311
all 312
+ 214 0
= 314 57
imp 315 95
all 316
imp 317 95
+ 286 0
= 319 136
imp 320 95
all 321
imp 322 95
= 114 303
imp 324 95
all 325
imp 326 95
imp 323 327
imp 318 328
imp 109 329
all 330
all 331
all 332
= 114 296
imp 334 95
all 335
imp 336 95
imp 337 327
imp 109 338
all 339
all 340
all 341
+ 136 0
= 343 57
imp 344 95
all 345
imp 346 95
imp 347 318
imp 109 348
all 349
all 350
all 351
* 287 113
= 11 353
imp 354 95
all 355
imp 356 95
= 28 353
imp 358 95
all 359
imp 360 95
imp 357 361
imp 109 362
all 363
all 364
all 365
+ 8 1
+ 367 0
= 368 57
imp 369 95
all 370
imp 371 95
= 11 57
imp 373 95
all 374
imp 375 95
imp 372 376
all 377
imp 292 376
all 379
imp 376 372
all 381
s 214
= 128 383
= 128 12
imp 213 385
imp 212 386
imp 384 387
all 388
all 389
all 390
all 391
all 392
s 21
+ 394 0
s 395
+ 22 286
= 396 397
all 398
all 399
all 400
+ 20 12
s 402
= 403 397
all 404
all 405
all 406
= 20 12
+ 128 8
s 409
+ 0 113
s 411
+ 410 412
s 413
+ 134 113
+ 415 286
= 414 416
imp 408 417
all 418
all 419
all 420
all 421
all 422
imp 423 95
imp 407 424
imp 425 95
imp 426 95
imp 401 427
imp 428 95
imp 429 95
imp 393 430
imp 431 95
imp 432 95
imp 19 433
imp 434 95
imp 435 95
imp 382 436
imp 437 95
imp 438 95
imp 380 439
imp 440 95
imp 441 95
imp 378 442
imp 443 95
imp 444 95
imp 366 445
imp 446 95
imp 447 95
imp 352 448
imp 449 95
imp 450 95
imp 342 451
imp 452 95
imp 453 95
imp 333 454
imp 455 95
imp 456 95
imp 313 457
imp 458 95
imp 459 95
imp 295 460
imp 461 95
= 222 394
imp 463 95
all 464
imp 465 95
all 466
all 467
hyp
= 395 1
imp 470 95
all 471
imp 472 95
imp 473 95
+ 383 0
= 475 8
imp 476 95
all 477
imp 478 95
imp 479 95
= 10 383
imp 481 95
all 482
imp 483 95
imp 480 484
spec 210 12 469
spec 485 1 486
= 222 1
imp 488 95
all 489
imp 490 95
spec 173 1 469
= 222 383
imp 493 95
all 494
imp 495 95
imp 479 285
imp 496 497
= 222 20
imp 499 95
all 500
imp 501 95
imp 109 285
imp 502 503
all 504
spec 126 57 469
spec 505 12 506
spec 498 1 507
+ 57 16
= 509 12
spec 464 16 469
+ 8 20
+ 57 512
= 513 0
* 57 8
+ 515 57
+ 61 516
= 0 394
= 394 0
+ 57 11
+ 57 21
= 521 0
* 1 8
+ 523 57
+ 54 524
+ 515 1
+ 61 526
+ 525 527
+ 524 526
= 529 516
+ 1 57
= 531 57
+ 225 57
* 57 20
+ 534 1
+ 533 535
+ 534 57
= 536 537
+ 54 533
+ 61 535
+ 539 540
+ 61 537
= 541 542
imp 538 543
imp 532 544
* 1 113
+ 546 57
* 57 113
+ 548 1
+ 547 549
= 550 8
+ 54 547
+ 61 549
+ 552 553
+ 61 8
= 554 555
imp 551 556
imp 532 557
all 558
= 531 20
* 1 128
+ 561 57
* 57 128
+ 563 1
+ 562 564
= 565 8
+ 54 562
+ 61 564
+ 567 568
= 569 243
imp 566 570
imp 560 571
all 572
all 573
* 1 233
+ 575 57
+ 576 113
= 577 8
+ 54 576
+ 61 113
+ 579 580
= 581 243
imp 578 582
imp 560 583
all 584
all 585
all 586
+ 54 128
+ 588 580
= 589 243
imp 237 590
imp 560 591
all 592
all 593
all 594
all 595
+ 1 233
= 597 20
+ 588 241
= 599 243
imp 237 600
imp 598 601
all 602
all 603
all 604
all 605
all 606
spec 252 1 469
spec 607 57 608
spec 596 524 609
spec 587 526 610
spec 574 57 611
spec 559 516 612
spec 545 0 613
spec 6 57 469
mp 532 614 615
+ 57 1
= 617 57
+ 54 57
+ 61 1
+ 619 620
+ 61 57
= 621 622
imp 618 623
imp 532 624
= 617 8
= 621 555
imp 626 627
imp 532 628
all 629
= 621 243
imp 626 631
imp 560 632
all 633
all 634
+ 57 113
= 636 8
+ 619 580
= 638 243
imp 637 639
imp 560 640
all 641
all 642
all 643
spec 596 57 609
spec 644 1 645
spec 635 57 646
spec 630 57 647
spec 625 8 648
mp 532 649 615
spec 3 57 469
mp 618 650 651
mp 530 616 652
= 11 527
= 57 525
+ 523 533
= 57 656
= 21 0
+ 656 0
= 521 659
imp 658 660
imp 657 661
= 57 8
= 214 0
+ 57 214
= 665 11
imp 664 666
imp 663 667
all 668
+ 57 20
= 670 11
imp 213 671
imp 663 672
all 673
all 674
spec 220 57 469
spec 675 11 676
spec 669 525 677
spec 662 527 678
= 57 524
= 57 0
+ 523 0
= 57 682
imp 681 683
spec 230 0 469
spec 229 57 685
spec 684 524 686
= 57 57
= 57 226
imp 681 689
+ 546 0
= 8 691
imp 105 692
all 693
spec 230 8 469
spec 694 57 695
spec 690 57 696
refl 57
law 698
mp 688 697 699
mp 680 687 700
mp 655 679 701
+ 54 526
+ 523 1
+ 61 704
+ 703 705
+ 526 704
= 707 526
+ 225 1
+ 535 709
= 710 535
+ 54 535
+ 61 709
+ 712 713
= 714 540
imp 711 715
imp 532 716
+ 546 1
+ 549 718
= 719 8
+ 54 549
+ 61 718
+ 721 722
= 723 555
imp 720 724
imp 532 725
all 726
+ 561 1
+ 564 728
= 729 8
+ 54 564
+ 61 728
+ 731 732
= 733 243
imp 730 734
imp 560 735
all 736
all 737
* 57 233
+ 739 1
+ 740 113
= 741 8
+ 54 740
+ 743 580
= 744 243
imp 742 745
imp 560 746
all 747
all 748
all 749
spec 596 526 609
spec 750 704 751
spec 738 57 752
spec 727 526 753
spec 717 0 754
mp 532 755 615
+ 1 1
= 757 1
+ 54 1
+ 620 759
= 760 620
imp 758 761
imp 618 762
= 757 8
= 760 555
imp 764 765
imp 618 766
all 767
= 617 20
= 760 243
imp 764 770
imp 769 771
all 772
all 773
+ 1 113
= 775 8
+ 54 113
+ 620 777
= 778 243
imp 776 779
imp 769 780
all 781
all 782
all 783
+ 61 128
+ 785 777
= 786 243
imp 237 787
imp 769 788
all 789
all 790
all 791
all 792
+ 57 233
= 794 20
+ 785 241
= 796 243
imp 237 797
imp 795 798
all 799
all 800
all 801
all 802
all 803
spec 252 57 469
spec 804 1 805
spec 793 1 806
spec 784 1 807
spec 774 57 808
spec 768 1 809
spec 763 8 810
mp 618 811 651
spec 3 1 469
mp 758 812 813
mp 708 756 814
= 0 705
= 8 703
+ 523 535
= 20 818
+ 818 0
= 21 820
imp 105 821
imp 819 822
= 128 8
= 134 11
imp 213 825
imp 824 826
all 827
all 828
spec 220 8 469
spec 829 0 830
spec 218 703 831
spec 823 705 832
= 0 818
= 818 0
+ 1 8
spec 6 8 469
+ 1 526
+ 1 535
= 839 5
= 535 0
add0 8
law 842
= 535 2
spec 62 8 469
refl 526
law 846
subst 844 515 8 845 847
subst 841 367 8 843 848
refl 838
law 850
subst 840 526 8 849 851
+ 0 535
= 818 853
spec 55 0 469
refl 703
law 856
subst 854 54 1 855 857
subst 835 838 836 852 858
subst 835 836 8 837 859
subst 834 703 8 860 857
mp 817 833 861
+ 515 709
= 0 863
= 863 0
add0 0
law 866
+ 0 704
+ 8 709
= 869 11
= 709 0
add0 1
law 872
= 709 2
spec 55 8 469
refl 704
law 876
subst 874 523 1 875 877
subst 871 757 1 873 878
refl 868
law 880
subst 870 704 1 879 881
+ 0 709
= 863 883
spec 62 0 469
refl 705
law 886
subst 884 61 0 885 887
subst 865 868 2 882 888
subst 865 2 0 867 889
subst 864 705 0 890 887
mp 816 862 891
subst 658 706 527 815 892
mp 654 702 893
subst 522 528 517 653 894
spec 223 11 469
subst 519 520 517 895 896
refl 12
law 898
subst 518 12 517 897 899
= 16 527
= 512 0
= 513 659
imp 902 903
imp 657 904
+ 20 113
= 906 0
+ 57 906
= 908 11
imp 907 909
imp 663 910
all 911
spec 675 16 676
spec 912 525 913
spec 905 527 914
= 617 0
+ 54 704
+ 525 917
+ 524 704
= 919 524
+ 533 709
= 921 533
+ 54 709
+ 539 923
= 924 539
imp 922 925
imp 758 926
+ 547 718
= 928 8
+ 54 718
+ 552 930
+ 54 8
= 931 932
imp 929 933
imp 758 934
all 935
= 757 20
+ 562 728
= 938 8
+ 54 728
+ 567 940
= 941 243
imp 939 942
imp 937 943
all 944
all 945
+ 579 777
= 947 243
imp 578 948
imp 937 949
all 950
all 951
all 952
+ 588 777
= 954 243
imp 237 955
imp 937 956
all 957
all 958
all 959
all 960
spec 607 1 608
spec 961 524 962
spec 953 704 963
spec 946 1 964
spec 936 524 965
spec 927 0 966
mp 758 967 813
+ 619 759
= 969 619
imp 618 970
imp 758 971
= 969 932
imp 626 973
imp 758 974
all 975
= 969 243
imp 626 977
imp 937 978
all 979
all 980
+ 619 777
= 982 243
imp 637 983
imp 937 984
all 985
all 986
all 987
spec 961 57 962
spec 988 1 989
spec 981 1 990
spec 976 57 991
spec 972 8 992
mp 758 993 813
mp 618 994 651
mp 920 968 995
= 1 917
= 1 0
= 617 659
imp 998 999
imp 657 1000
= 617 11
imp 998 1002
imp 663 1003
all 1004
spec 675 1 676
spec 1005 525 1006
spec 1001 917 1007
mp 655 1008 701
= 1 704
= 1 682
imp 998 1011
spec 229 1 685
spec 1012 704 1013
= 1 1
= 1 226
imp 998 1016
spec 694 1 695
spec 1017 1 1018
refl 1
law 1020
mp 1015 1019 1021
mp 1010 1014 1022
mp 997 1009 1023
subst 916 918 525 996 1024
spec 223 1 469
subst 681 617 525 1025 1026
mp 655 915 1027
+ 705 703
+ 704 526
= 1030 526
+ 709 535
= 1032 535
+ 713 712
= 1034 540
imp 1033 1035
imp 618 1036
+ 718 549
= 1038 8
+ 722 721
= 1040 555
imp 1039 1041
imp 618 1042
all 1043
+ 728 564
= 1045 8
+ 732 731
= 1047 243
imp 1046 1048
imp 769 1049
all 1050
all 1051
+ 575 1
+ 1053 113
= 1054 8
+ 61 1053
+ 1056 777
= 1057 243
imp 1055 1058
imp 769 1059
all 1060
all 1061
all 1062
spec 793 704 806
spec 1063 526 1064
spec 1052 57 1065
spec 1044 526 1066
spec 1037 0 1067
mp 618 1068 651
+ 759 620
= 1070 620
imp 758 1071
imp 532 1072
= 1070 555
imp 764 1074
imp 532 1075
all 1076
= 1070 243
imp 764 1078
imp 560 1079
all 1080
all 1081
+ 759 580
= 1083 243
imp 776 1084
imp 560 1085
all 1086
all 1087
all 1088
spec 596 1 609
spec 1089 1 1090
spec 1082 57 1091
spec 1077 1 1092
spec 1073 8 1093
mp 532 1094 615
mp 758 1095 813
mp 1031 1069 1096
= 8 863
+ 863 0
= 512 1099
imp 213 1100
imp 1098 1101
= 113 0
= 906 11
imp 1103 1104
imp 40 1105
all 1106
spec 220 0 469
spec 219 8 1108
spec 1107 705 1109
spec 1102 703 1110
mp 816 1111 891
mp 817 1112 861
subst 902 1029 527 1097 1113
mp 901 1028 1114
subst 514 528 517 653 1115
subst 514 517 12 900 1116
mp 510 511 1117
intro 1118
mp 466 508 1119
mp 473 1120 469
mp 491 492 1121
intro 1122
mp 474 487 1123
gen 1124
gen 1125
mp 468 469 1126
+ 8 288
s 1128
+ 1129 0
= 1130 1128
imp 1131 95
all 1132
imp 1133 95
+ 0 288
spec 173 1135 469
+ 57 8
+ 1137 0
= 1138 1128
imp 1139 95
all 1140
imp 1141 95
= 1130 1137
imp 1143 95
all 1144
imp 1145 95
+ 20 288
s 1147
+ 1148 0
= 1149 670
imp 1150 95
all 1151
imp 1152 95
+ 670 0
= 1154 8
imp 1155 95
all 1156
imp 1157 95
= 1149 8
imp 1159 95
all 1160
imp 1161 95
imp 1158 1162
imp 1153 1163
+ 113 288
s 1165
+ 1166 0
= 1167 20
imp 1168 95
all 1169
imp 1170 95
= 1167 8
imp 1172 95
all 1173
imp 1174 95
imp 109 1175
imp 1171 1176
all 1177
s 1135
spec 126 1179 469
spec 1178 222 1180
spec 1164 1135 1181
+ 1179 1
= 1183 222
spec 1144 1 469
+ 1129 1
= 1186 0
= 0 1137
= 1137 0
spec 625 0 648
mp 532 1190 615
mp 618 1191 651
= 0 620
= 57 619
+ 524 0
= 1137 1195
imp 105 1196
imp 680 1197
spec 675 0 676
spec 674 619 1199
spec 1198 620 1200
spec 684 57 686
mp 688 1202 699
mp 1194 1201 1203
= 0 526
= 526 0
= 526 2
refl 620
law 1208
subst 1207 61 0 885 1209
subst 1206 2 0 867 1210
subst 1205 620 0 1211 1209
mp 1193 1204 1212
subst 1189 621 622 1192 1213
refl 222
law 1215
subst 1188 222 622 1214 1216
+ 622 759
= 1218 622
imp 618 1219
imp 618 1220
= 1218 555
imp 626 1222
imp 618 1223
all 1224
= 1218 243
imp 626 1226
imp 769 1227
all 1228
all 1229
+ 622 777
= 1231 243
imp 637 1232
imp 769 1233
all 1234
all 1235
all 1236
spec 793 57 806
spec 1237 1 1238
spec 1230 57 1239
spec 1225 57 1240
spec 1221 0 1241
mp 618 1242 651
mp 618 1243 651
= 1 759
= 1179 622
= 1129 516
+ 516 0
= 1186 1248
imp 998 1249
imp 1247 1250
= 1148 8
+ 1148 1
= 1253 11
imp 998 1254
imp 1252 1255
all 1256
= 1166 8
+ 1166 20
= 1259 11
imp 213 1260
imp 1258 1261
all 1262
all 1263
spec 220 1179 469
spec 1264 1 1265
spec 1257 622 1266
spec 1251 759 1267
= 1129 0
+ 57 1135
+ 57 1128
= 1271 0
= 1135 620
= 1128 0
= 1271 1195
imp 1274 1275
imp 680 1276
= 1147 0
+ 57 1147
= 1279 11
imp 1278 1280
imp 663 1281
all 1282
spec 675 1135 676
spec 1283 619 1284
spec 1277 620 1285
mp 1194 1286 1203
spec 763 0 810
mp 618 1288 651
mp 758 1289 813
= 288 759
= 8 526
= 288 0
+ 526 0
= 1128 1294
imp 1293 1295
imp 1292 1296
= 1147 11
imp 1293 1298
imp 40 1299
all 1300
spec 219 288 1108
spec 1301 620 1302
spec 1297 759 1303
mp 1193 1304 1212
* 287 759
= 288 1
= 1306 759
imp 1307 1308
imp 1307 1309
= 288 8
= 1306 932
imp 1311 1312
imp 1307 1313
all 1314
= 288 20
= 1306 243
imp 1311 1317
imp 1316 1318
all 1319
all 1320
= 353 8
* 287 777
= 1323 243
imp 1322 1324
imp 1316 1325
all 1326
all 1327
all 1328
* 287 128
= 1330 20
* 287 267
= 1332 243
imp 1322 1333
imp 1331 1334
all 1335
all 1336
all 1337
all 1338
spec 276 287 469
spec 1339 1 1340
spec 1329 1 1341
spec 1321 1 1342
spec 1315 1 1343
spec 1310 0 1344
spec 52 287 469
mp 1307 1345 1346
mp 1307 1347 1346
= 287 287
* 287 0
= 288 1350
imp 998 1351
imp 1349 1352
= 287 8
= 288 65
imp 998 1355
imp 1354 1356
all 1357
= 296 65
imp 213 1359
imp 1354 1360
all 1361
all 1362
spec 260 287 469
spec 1363 1 1364
spec 1358 287 1365
spec 1353 759 1366
refl 287
law 1368
mp 1349 1367 1369
spec 1012 1 1013
mp 1015 1371 1021
mp 1245 1370 1372
subst 1293 1306 759 1348 1373
mp 1291 1305 1374
subst 1274 760 620 1290 1375
mp 1273 1287 1376
subst 1272 621 622 1192 1377
spec 223 1135 469
subst 1269 1270 622 1378 1379
mp 1246 1268 1380
mp 1245 1381 1372
subst 1187 1218 622 1244 1382
subst 1187 622 222 1217 1383
mp 1184 1185 1384
intro 1385
mp 1146 1182 1386
= 1154 21
imp 1388 95
all 1389
imp 1390 95
imp 109 1391
imp 502 1392
= 222 113
imp 1394 95
all 1395
imp 1396 95
= 1154 136
imp 1398 95
all 1399
imp 1400 95
imp 109 1401
imp 1397 1402
all 1403
all 1404
spec 145 57 469
spec 1405 0 1406
spec 1404 0 1407
spec 1393 288 1408
mp 285 1409 469
mp 292 1410 469
mp 1142 1387 1411
mp 1134 1136 1412
intro 1413
intro 1414
gen 1415
mp 295 469 1416
* 8 287
+ 1418 20
s 1419
+ 1420 0
= 1421 1419
imp 1422 95
all 1423
imp 1424 95
* 0 287
+ 1426 8
spec 173 1427 469
* 297 287
+ 1429 304
+ 1430 0
= 1431 1419
imp 1432 95
all 1433
imp 1434 95
= 1421 1430
imp 1436 95
all 1437
imp 1438 95
* 20 287
+ 1440 113
s 1441
+ 1442 0
s 353
* 1444 287
+ 1445 297
= 1443 1446
imp 1447 95
all 1448
imp 1449 95
+ 1446 0
= 1451 8
imp 1452 95
all 1453
imp 1454 95
= 1443 8
imp 1456 95
all 1457
imp 1458 95
imp 1455 1459
imp 1450 1460
* 113 287
+ 1462 128
s 1463
+ 1464 0
= 1465 20
imp 1466 95
all 1467
imp 1468 95
= 1465 8
imp 1470 95
all 1471
imp 1472 95
imp 109 1473
imp 1469 1474
all 1475
* 304 287
s 1350
+ 1477 1478
s 1427
spec 126 1480 469
spec 1476 1479 1481
spec 1461 1427 1482
s 287
s 1484
s 1485
s 1486
s 1487
* 1488 8
+ 287 1489
+ 1480 1490
= 1491 1479
spec 1437 1490 469
* 1488 20
+ 287 1494
+ 1420 1495
= 1496 0
s 1488
* 1498 8
+ 1499 1484
+ 1350 1500
= 0 1430
= 1430 0
+ 1499 287
+ 54 1504
+ 1350 524
+ 1505 1506
+ 1504 524
= 1508 1500
+ 1 287
= 1510 287
* 1498 20
+ 1512 287
+ 1513 533
+ 1512 1484
= 1514 1515
+ 54 1513
+ 1350 533
+ 1517 1518
+ 1350 1515
= 1519 1520
imp 1516 1521
imp 1511 1522
* 1498 113
+ 1524 287
+ 1525 547
= 1526 8
+ 54 1525
+ 1350 547
+ 1528 1529
+ 1350 8
= 1530 1531
imp 1527 1532
imp 1511 1533
all 1534
= 1510 20
* 1498 128
+ 1537 287
+ 1538 562
= 1539 8
+ 54 1538
+ 1350 562
+ 1541 1542
= 1543 243
imp 1540 1544
imp 1536 1545
all 1546
all 1547
* 1498 233
+ 1549 287
+ 1550 113
= 1551 8
+ 54 1550
+ 1350 113
+ 1553 1554
= 1555 243
imp 1552 1556
imp 1536 1557
all 1558
all 1559
all 1560
+ 588 1554
= 1562 243
imp 237 1563
imp 1536 1564
all 1565
all 1566
all 1567
all 1568
spec 607 287 608
spec 1569 1504 1570
spec 1561 524 1571
spec 1548 287 1572
spec 1535 1500 1573
spec 1523 0 1574
spec 6 287 469
mp 1511 1575 1576
+ 287 57
= 1578 1484
+ 1498 1
= 1580 1498
* 1498 0
+ 1582 287
+ 1583 619
+ 1582 1484
= 1584 1585
imp 1579 1586
imp 1581 1587
= 1578 8
+ 1582 8
= 1584 1590
imp 1589 1591
imp 1581 1592
all 1593
= 1580 20
= 1584 243
imp 1589 1596
imp 1595 1597
all 1598
all 1599
+ 287 113
= 1601 8
+ 1583 777
= 1603 243
imp 1602 1604
imp 1595 1605
all 1606
all 1607
all 1608
+ 1582 128
+ 1610 777
= 1611 243
imp 237 1612
imp 1595 1613
all 1614
all 1615
all 1616
all 1617
+ 1498 233
= 1619 20
+ 1610 241
= 1621 243
imp 237 1622
imp 1620 1623
all 1624
all 1625
all 1626
all 1627
all 1628
spec 252 1498 469
spec 1629 1 1630
spec 1618 287 1631
spec 1609 57 1632
spec 1600 1498 1633
spec 1594 1484 1634
spec 1588 8 1635
spec 3 1498 469
mp 1581 1636 1637
= 1578 0
+ 287 1
s 1640
= 1641 177
spec 3 287 469
refl 1641
law 1644
subst 1642 1640 287 1643 1645
addS 287 1
law 1647
subst 1639 1641 1484 1646 1648
mp 1579 1638 1649
mp 1509 1577 1650
= 1478 1506
= 1477 1505
+ 523 1513
= 1429 1654
= 304 0
+ 1654 0
= 1430 1657
imp 1656 1658
imp 1655 1659
= 1445 8
= 297 0
= 1446 11
imp 1662 1663
imp 1661 1664
all 1665
s 1330
* 1667 287
= 1668 8
+ 1668 20
= 1670 11
imp 213 1671
imp 1669 1672
all 1673
all 1674
spec 220 1477 469
spec 1675 1478 1676
spec 1666 1505 1677
spec 1660 1506 1678
= 1429 0
* 287 304
* 287 297
= 1682 0
+ 303 57
+ 54 1684
* 287 1685
* 287 1684
= 1687 1504
+ 296 57
* 287 1689
= 1690 1513
+ 54 1689
* 287 1692
= 1693 1517
imp 1691 1694
imp 1307 1695
+ 353 57
* 287 1697
= 1698 8
+ 54 1697
* 287 1700
= 1701 932
imp 1699 1702
imp 1307 1703
all 1704
+ 1330 57
* 287 1706
= 1707 8
+ 54 1706
* 287 1709
= 1710 243
imp 1708 1711
imp 1316 1712
all 1713
all 1714
spec 1329 1684 1341
spec 1715 1 1716
spec 1705 1504 1717
spec 1696 0 1718
mp 1307 1719 1346
* 287 57
= 1721 287
* 287 287
= 1723 1498
+ 1350 57
* 287 1725
= 1726 1583
imp 1722 1727
imp 1724 1728
= 1721 8
= 1726 1590
imp 1730 1731
imp 1724 1732
all 1733
= 1723 20
= 1726 243
imp 1730 1736
imp 1735 1737
all 1738
all 1739
* 287 1554
= 1741 243
imp 1322 1742
imp 1735 1743
all 1744
all 1745
all 1746
spec 1339 287 1340
spec 1747 57 1748
spec 1740 1498 1749
spec 1734 287 1750
spec 1729 8 1751
= 1723 0
* 287 286
+ 1754 287
= 1755 0
+ 1486 287
= 1757 0
+ 1486 286
s 1759
= 1760 177
= 1759 0
+ 1486 57
s 1763
= 1764 177
= 1763 0
+ 1486 1
s 1767
= 1768 177
spec 3 1486 469
refl 1768
law 1771
subst 1769 1767 1486 1770 1772
addS 1486 1
law 1774
subst 1766 1768 1487 1773 1775
refl 1764
law 1777
subst 1765 1763 1487 1776 1778
addS 1486 57
law 1780
subst 1762 1764 1488 1779 1781
refl 1760
law 1783
subst 1761 1759 1488 1782 1784
addS 1486 286
law 1786
subst 1758 1760 1498 1785 1787
= 1754 1486
= 287 0
+ 1486 0
= 1755 1791
imp 1790 1792
imp 1789 1793
= 1754 8
= 1755 11
imp 1790 1796
imp 1795 1797
all 1798
+ 1754 20
= 1800 11
imp 213 1801
imp 1795 1802
all 1803
all 1804
spec 220 1754 469
spec 1805 287 1806
spec 1799 1486 1807
spec 1794 287 1808
= 1754 0
+ 1721 287
= 1811 0
+ 287 287
= 1813 0
+ 287 286
s 1815
= 1816 177
= 1815 0
s 1578
= 1819 177
refl 1819
law 1821
subst 1820 1578 1484 1649 1822
addS 287 57
law 1824
subst 1818 1819 1485 1823 1825
refl 1816
law 1827
subst 1817 1815 1485 1826 1828
addS 287 286
law 1830
subst 1814 1816 1486 1829 1831
+ 287 0
= 1811 1833
imp 1790 1834
imp 1722 1835
= 1811 11
imp 1790 1837
imp 1730 1838
all 1839
+ 1721 20
= 1841 11
imp 213 1842
imp 1730 1843
all 1844
all 1845
spec 220 1721 469
spec 1846 287 1847
spec 1840 287 1848
spec 1836 287 1849
spec 59 287 469
mp 1722 1850 1851
mp 1349 1852 1369
subst 1812 1813 1486 1832 1853
mulS 287 57
law 1855
subst 1810 1811 1486 1854 1856
mp 1789 1809 1857
mp 1349 1858 1369
subst 1756 1757 1498 1788 1859
mulS 287 286
law 1861
subst 1753 1755 1498 1860 1862
mp 1724 1752 1863
mp 1722 1864 1851
mp 1688 1720 1865
= 304 1685
= 1682 1350
imp 1662 1868
imp 1349 1869
= 1444 0
* 287 1444
= 1872 65
imp 1871 1873
imp 1354 1874
all 1875
spec 1363 304 1364
spec 1876 287 1877
spec 1870 1685 1878
mp 1349 1879 1369
+ 57 303
+ 57 296
= 1882 0
+ 303 1
+ 54 1884
+ 525 1885
+ 524 1884
= 1887 1684
+ 296 1
+ 533 1889
= 1890 1689
+ 54 1889
+ 539 1892
= 1893 1692
imp 1891 1894
imp 758 1895
+ 353 1
+ 547 1897
= 1898 8
+ 54 1897
+ 552 1900
= 1901 932
imp 1899 1902
imp 758 1903
all 1904
+ 1330 1
+ 562 1906
= 1907 8
+ 54 1906
+ 567 1909
= 1910 243
imp 1908 1911
imp 937 1912
all 1913
all 1914
spec 953 1884 963
spec 1915 1 1916
spec 1905 1684 1917
spec 1896 0 1918
mp 758 1919 813
+ 1350 1
+ 619 1921
= 1922 1725
imp 618 1923
imp 1511 1924
= 1922 1531
imp 626 1926
imp 1511 1927
all 1928
= 1922 243
imp 626 1930
imp 1536 1931
all 1932
all 1933
+ 619 1554
= 1935 243
imp 637 1936
imp 1536 1937
all 1938
all 1939
all 1940
spec 1569 57 1570
spec 1941 1 1942
spec 1934 287 1943
spec 1929 57 1944
spec 1925 8 1945
mp 1511 1946 1576
mp 618 1947 651
mp 1888 1920 1948
= 303 1885
= 296 0
= 1882 659
imp 1951 1952
imp 657 1953
= 353 0
+ 57 353
= 1956 11
imp 1955 1957
imp 663 1958
all 1959
spec 675 303 676
spec 1960 525 1961
spec 1954 1885 1962
mp 655 1963 701
* 287 703
* 287 526
= 1966 1884
* 287 535
= 1968 1889
* 287 712
= 1970 1892
imp 1969 1971
imp 1307 1972
* 287 549
= 1974 8
* 287 721
= 1976 932
imp 1975 1977
imp 1307 1978
all 1979
* 287 564
= 1981 8
* 287 731
= 1983 243
imp 1982 1984
imp 1316 1985
all 1986
all 1987
spec 1329 526 1341
spec 1988 1 1989
spec 1980 1884 1990
spec 1973 0 1991
mp 1307 1992 1346
* 287 620
= 1994 1921
imp 1307 1995
imp 1722 1996
= 1994 1531
imp 1311 1998
imp 1722 1999
all 2000
= 1721 20
= 1994 243
imp 1311 2003
imp 2002 2004
all 2005
all 2006
* 287 580
= 2008 243
imp 1322 2009
imp 2002 2010
all 2011
all 2012
all 2013
spec 1339 57 1340
spec 2014 1 2015
spec 2007 287 2016
spec 2001 1 2017
spec 1997 8 2018
mp 1722 2019 1851
mp 1307 2020 1346
mp 1967 1993 2021
= 296 1350
imp 213 2023
imp 1349 2024
= 353 65
imp 1103 2026
imp 1354 2027
all 2028
spec 1363 8 1364
spec 2029 287 2030
spec 2025 703 2031
mp 1349 2032 1369
mp 817 2033 861
subst 1951 1965 1885 2022 2034
mp 1950 1964 2035
subst 1883 1886 1685 1949 2036
spec 223 303 469
subst 1662 1881 1685 2037 2038
mp 1867 1880 2039
subst 1683 1686 1505 1866 2040
* 297 0
* 0 297
= 2042 2043
spec 72 304 469
spec 2044 287 2045
subst 1680 1681 1505 2041 2046
mp 1653 1679 2047
+ 57 1350
= 1881 0
+ 1350 704
+ 525 2051
+ 1350 709
+ 539 2053
= 2054 1518
imp 922 2055
imp 1511 2056
+ 1350 718
+ 552 2058
= 2059 1531
imp 929 2060
imp 1511 2061
all 2062
+ 1350 728
+ 567 2064
= 2065 243
imp 939 2066
imp 1536 2067
all 2068
all 2069
+ 579 1554
= 2071 243
imp 578 2072
imp 1536 2073
all 2074
all 2075
all 2076
spec 1569 524 1570
spec 2077 704 2078
spec 2070 287 2079
spec 2063 524 2080
spec 2057 0 2081
mp 1511 2082 1576
mp 920 2083 995
= 1350 2051
= 303 0
= 1881 659
imp 2086 2087
imp 657 2088
= 1882 11
imp 1951 2090
imp 663 2091
all 2092
spec 675 1350 676
spec 2093 525 2094
spec 2089 2051 2095
mp 655 2096 701
* 287 705
* 287 704
= 2099 704
* 287 709
= 2101 709
* 287 713
= 2103 2053
imp 2102 2104
imp 1722 2105
* 287 718
= 2107 8
* 287 722
= 2109 1531
imp 2108 2110
imp 1722 2111
all 2112
* 287 728
= 2114 8
* 287 732
= 2116 243
imp 2115 2117
imp 2002 2118
all 2119
all 2120
spec 2014 704 2015
spec 2121 287 2122
spec 2113 704 2123
spec 2106 0 2124
mp 1722 2125 1851
spec 1310 8 1344
mp 1307 2127 1346
mp 1307 2128 1346
mp 2100 2126 2129
= 303 1350
imp 105 2131
imp 1349 2132
spec 1363 0 1364
spec 1362 287 2134
spec 2133 705 2135
mp 1349 2136 1369
mp 816 2137 891
subst 2086 2098 2051 2130 2138
mp 2085 2097 2139
subst 2050 2052 1506 2084 2140
spec 223 1350 469
subst 1656 2049 1506 2141 2142
mp 1652 2048 2143
subst 1503 1507 1501 1651 2144
refl 1479
law 2146
subst 1502 1479 1501 2145 2147
+ 1350 516
+ 1489 287
+ 54 2150
+ 2149 2151
+ 516 2150
= 2153 1500
= 1640 287
+ 1494 287
+ 537 2156
= 2157 1515
+ 1350 537
+ 54 2156
+ 2159 2160
= 2161 1520
imp 2158 2162
imp 2155 2163
+ 548 57
* 1488 113
+ 2166 287
+ 2165 2167
= 2168 8
+ 1350 2165
+ 54 2167
+ 2170 2171
= 2172 1531
imp 2169 2173
imp 2155 2174
all 2175
= 1640 20
+ 563 57
* 1488 128
+ 2179 287
+ 2178 2180
= 2181 8
+ 1350 2178
+ 54 2180
+ 2183 2184
= 2185 243
imp 2182 2186
imp 2177 2187
all 2188
all 2189
+ 739 57
+ 2191 113
= 2192 8
+ 1350 2191
+ 2194 777
= 2195 243
imp 2193 2196
imp 2177 2197
all 2198
all 2199
all 2200
+ 1350 128
+ 2202 777
= 2203 243
imp 237 2204
imp 2177 2205
all 2206
all 2207
all 2208
all 2209
+ 287 233
= 2211 20
+ 2202 241
= 2213 243
imp 237 2214
imp 2212 2215
all 2216
all 2217
all 2218
all 2219
all 2220
spec 252 287 469
spec 2221 1 2222
spec 2210 516 2223
spec 2201 2150 2224
spec 2190 287 2225
spec 2176 1500 2226
spec 2164 0 2227
mp 2155 2228 1643
+ 57 287
= 2230 1484
+ 57 1488
= 2232 1498
* 1488 0
+ 2234 287
+ 622 2235
= 2236 1585
imp 2231 2237
imp 2233 2238
= 2230 8
= 2236 1590
imp 2240 2241
imp 2233 2242
all 2243
= 2232 20
= 2236 243
imp 2240 2246
imp 2245 2247
all 2248
all 2249
+ 2234 113
+ 622 2251
= 2252 243
imp 637 2253
imp 2245 2254
all 2255
all 2256
all 2257
+ 785 2251
= 2259 243
imp 237 2260
imp 2245 2261
all 2262
all 2263
all 2264
all 2265
spec 804 1488 805
spec 2266 57 2267
spec 2258 287 2268
spec 2250 1498 2269
spec 2244 1484 2270
spec 2239 8 2271
= 2232 0
+ 1488 57
= 2274 0
+ 1488 1
s 2276
= 2277 177
spec 3 1488 469
refl 2277
law 2280
subst 2278 2276 1488 2279 2281
addS 1488 1
law 2283
subst 2275 2277 1498 2282 2284
+ 0 57
= 222 2286
spec 18 57 469
spec 2287 1488 2288
subst 2273 2274 1498 2285 2289
mp 2233 2272 2290
= 2230 0
spec 2287 287 2288
subst 2292 1578 1484 1649 2293
mp 2231 2291 2294
mp 2154 2229 2295
= 1490 2151
= 1480 2149
+ 303 537
= 1420 2299
= 1495 0
+ 2299 0
= 1496 2302
imp 2301 2303
imp 2300 2304
= 1442 8
+ 287 2166
= 2307 0
+ 1442 2307
= 2309 11
imp 2308 2310
imp 2306 2311
all 2312
= 1464 8
+ 1464 20
= 2315 11
imp 213 2316
imp 2314 2317
all 2318
all 2319
spec 220 1480 469
spec 2320 1490 2321
spec 2313 2149 2322
spec 2305 2151 2323
= 1420 0
+ 57 1427
+ 57 1419
= 2327 0
+ 1350 526
+ 525 2329
+ 1350 535
+ 539 2331
= 2332 2159
imp 538 2333
imp 1511 2334
+ 1350 549
+ 552 2336
= 2337 1531
imp 551 2338
imp 1511 2339
all 2340
+ 1350 564
+ 567 2342
= 2343 243
imp 566 2344
imp 1536 2345
all 2346
all 2347
spec 2077 526 2078
spec 2348 287 2349
spec 2341 516 2350
spec 2335 0 2351
mp 1511 2352 1576
mp 530 2353 652
= 1427 2329
= 1419 0
= 2327 659
imp 2356 2357
imp 657 2358
= 1441 0
+ 57 1441
= 2361 11
imp 2360 2362
imp 663 2363
all 2364
spec 675 1427 676
spec 2365 525 2366
spec 2359 2329 2367
mp 655 2368 701
+ 2051 703
+ 2053 712
= 2371 2331
imp 1033 2372
imp 2155 2373
+ 2058 721
= 2375 1531
imp 1039 2376
imp 2155 2377
all 2378
+ 2064 731
= 2380 243
imp 1046 2381
imp 2177 2382
all 2383
all 2384
+ 1350 1053
+ 2386 777
= 2387 243
imp 1055 2388
imp 2177 2389
all 2390
all 2391
all 2392
spec 2210 704 2223
spec 2393 526 2394
spec 2385 287 2395
spec 2379 526 2396
spec 2374 0 2397
mp 2155 2398 1643
mp 1031 2399 1096
= 1426 2051
+ 303 709
= 1418 2402
+ 2402 0
= 1419 2404
imp 213 2405
imp 2403 2406
= 1440 8
= 1441 11
imp 1103 2409
imp 2408 2410
all 2411
= 1462 8
+ 1462 20
= 2414 11
imp 213 2415
imp 2413 2416
all 2417
all 2418
spec 220 1426 469
spec 2419 8 2420
spec 2412 2051 2421
spec 2407 703 2422
= 1418 0
spec 72 0 469
spec 71 287 2425
subst 2424 1350 2051 2139 2426
mp 2401 2423 2427
mp 817 2428 861
subst 2356 2370 2329 2400 2429
mp 2355 2369 2430
subst 2328 2330 2149 2354 2431
spec 223 1427 469
subst 2325 2326 2149 2432 2433
mp 2298 2324 2434
+ 523 287
+ 54 2436
+ 1489 1
+ 54 2438
+ 2437 2439
+ 2436 2438
= 2441 2150
+ 225 287
+ 1494 1
+ 2443 2444
= 2445 2156
+ 54 2443
+ 54 2444
+ 2447 2448
= 2449 2160
imp 2446 2450
imp 758 2451
+ 546 287
+ 2166 1
+ 2453 2454
= 2455 8
+ 54 2453
+ 54 2454
+ 2457 2458
= 2459 932
imp 2456 2460
imp 758 2461
all 2462
+ 561 287
+ 2179 1
+ 2464 2465
= 2466 8
+ 54 2464
+ 54 2465
+ 2468 2469
= 2470 243
imp 2467 2471
imp 937 2472
all 2473
all 2474
+ 575 287
+ 2476 113
= 2477 8
+ 54 2476
+ 2479 777
= 2480 243
imp 2478 2481
imp 937 2482
all 2483
all 2484
all 2485
spec 961 2436 962
spec 2486 2438 2487
spec 2475 1 2488
spec 2463 2150 2489
spec 2452 0 2490
mp 758 2491 813
+ 1 1488
= 2493 1488
+ 54 287
+ 2234 1
+ 2495 2496
= 2497 2235
imp 2155 2498
imp 2494 2499
= 1640 8
+ 2234 8
= 2497 2502
imp 2501 2503
imp 2494 2504
all 2505
= 2493 20
= 2497 243
imp 2501 2508
imp 2507 2509
all 2510
all 2511
+ 2495 2251
= 2513 243
imp 1602 2514
imp 2507 2515
all 2516
all 2517
all 2518
+ 588 2251
= 2520 243
imp 237 2521
imp 2507 2522
all 2523
all 2524
all 2525
all 2526
spec 607 1488 608
spec 2527 287 2528
spec 2519 1 2529
spec 2512 1488 2530
spec 2506 287 2531
spec 2500 8 2532
spec 6 1488 469
mp 2494 2533 2534
mp 2155 2535 1643
mp 2442 2492 2536
= 1489 2439
= 287 2437
+ 523 2443
= 287 2540
= 1494 0
+ 2540 0
= 1495 2543
imp 2542 2544
imp 2541 2545
= 2166 0
= 2307 11
imp 2547 2548
imp 1354 2549
all 2550
+ 287 20
= 2552 11
imp 213 2553
imp 1354 2554
all 2555
all 2556
spec 220 287 469
spec 2557 1489 2558
spec 2551 2437 2559
spec 2546 2439 2560
= 287 2436
= 287 682
imp 1790 2563
spec 229 287 685
spec 2564 2436 2565
= 287 226
imp 1790 2567
spec 694 287 695
spec 2568 287 2569
mp 1349 2570 1369
mp 2562 2566 2571
mp 2539 2561 2572
* 1488 703
* 1488 526
= 2575 2438
* 1488 1
= 2577 1
* 1488 535
= 2579 2444
* 1488 712
= 2581 2448
imp 2580 2582
imp 2578 2583
* 1488 549
= 2585 8
* 1488 721
= 2587 932
imp 2586 2588
imp 2578 2589
all 2590
= 2577 20
* 1488 564
= 2593 8
* 1488 731
= 2595 243
imp 2594 2596
imp 2592 2597
all 2598
all 2599
= 2166 8
* 1488 777
= 2602 243
imp 2601 2603
imp 2592 2604
all 2605
all 2606
all 2607
= 2179 20
* 1488 267
= 2610 243
imp 2601 2611
imp 2609 2612
all 2613
all 2614
all 2615
all 2616
spec 276 1488 469
spec 2617 1 2618
spec 2608 526 2619
spec 2600 1 2620
spec 2591 2438 2621
spec 2584 0 2622
spec 52 1488 469
mp 2578 2623 2624
* 1488 57
= 2626 1488
* 1488 620
= 2628 2496
imp 2578 2629
imp 2627 2630
= 2577 8
= 2628 2502
imp 2632 2633
imp 2627 2634
all 2635
= 2626 20
= 2628 243
imp 2632 2638
imp 2637 2639
all 2640
all 2641
* 1488 580
= 2643 243
imp 2601 2644
imp 2637 2645
all 2646
all 2647
all 2648
spec 2617 57 2618
spec 2649 1 2650
spec 2642 1488 2651
spec 2636 1 2652
spec 2631 8 2653
spec 59 1488 469
mp 2627 2654 2655
mp 2578 2656 2624
mp 2576 2625 2657
= 1488 1488
= 1494 2234
imp 213 2660
imp 2659 2661
= 1488 8
= 2166 65
imp 1103 2664
imp 2663 2665
all 2666
= 1494 65
imp 213 2668
imp 2663 2669
all 2670
all 2671
spec 260 1488 469
spec 2672 8 2673
spec 2667 1488 2674
spec 2662 703 2675
refl 1488
law 2677
mp 2659 2676 2678
mp 817 2679 861
subst 2542 2574 2439 2658 2680
mp 2538 2573 2681
subst 2301 2440 2151 2537 2682
mp 2297 2435 2683
subst 1497 2152 1501 2296 2684
subst 1497 1501 1479 2148 2685
mp 1492 1493 2686
intro 2687
mp 1439 1483 2688
+ 1429 0
= 2690 1418
imp 2691 95
all 2692
imp 2693 95
+ 1445 0
= 2695 1440
imp 2696 95
all 2697
imp 2698 95
+ 1440 8
= 1451 2700
imp 2701 95
all 2702
imp 2703 95
imp 302 2704
imp 2699 2705
+ 1668 0
= 2707 1462
imp 2708 95
all 2709
imp 2710 95
+ 1670 0
+ 1462 8
= 2712 2713
imp 2714 95
all 2715
imp 2716 95
imp 109 2717
imp 2711 2718
all 2719
* 287 233
s 2721
* 2722 287
+ 2723 0
= 2724 113
imp 2725 95
all 2726
imp 2727 95
+ 2723 20
+ 2729 0
= 2730 136
imp 2731 95
all 2732
imp 2733 95
imp 109 2734
imp 2728 2735
all 2736
all 2737
spec 145 1477 469
spec 2738 1426 2739
spec 2720 1478 2740
spec 2706 8 2741
= 1833 287
imp 2743 95
all 2744
imp 2745 95
+ 1444 0
= 2747 20
imp 2748 95
all 2749
imp 2750 95
= 1833 8
imp 2752 95
all 2753
imp 2754 95
= 2695 75
imp 2756 95
all 2757
imp 2758 95
imp 2755 2759
imp 2751 2760
+ 1667 0
= 2762 113
imp 2763 95
all 2764
imp 2765 95
* 1667 20
+ 2767 0
= 2768 149
imp 2769 95
all 2770
imp 2771 95
imp 109 2772
imp 2766 2773
all 2774
+ 2722 0
= 2776 113
imp 2777 95
all 2778
imp 2779 95
* 2722 20
+ 2781 0
= 2782 149
imp 2783 95
all 2784
imp 2785 95
imp 109 2786
imp 2780 2787
all 2788
all 2789
spec 158 304 469
spec 2790 0 2791
spec 2775 287 2792
spec 2761 287 2793
mp 302 2794 469
spec 98 287 469
mp 2746 2795 2796
mp 2694 2742 2797
mp 309 2798 469
mp 1435 2689 2799
mp 1425 1428 2800
intro 2801
intro 2802
gen 2803
gen 2804
mp 313 469 2805
= 305 113
imp 2807 95
all 2808
imp 2809 95
imp 2810 95
imp 302 95
= 11 296
imp 2813 95
all 2814
imp 2815 95
imp 2812 2816
spec 280 1350 469
spec 2817 20 2818
* 57 1484
* 136 287
+ 2820 2821
+ 2822 113
s 2823
+ 2824 0
= 2825 2823
imp 2826 95
all 2827
imp 2828 95
* 28 287
+ 2820 2830
+ 2831 20
spec 173 2832 469
* 214 1484
* 286 287
+ 2834 2835
+ 2836 304
+ 2837 0
= 2838 2823
imp 2839 95
all 2840
imp 2841 95
= 2825 2837
imp 2843 95
all 2844
imp 2845 95
* 134 287
+ 2820 2847
+ 2848 128
s 2849
+ 2850 0
* 236 1484
+ 2852 2835
+ 2853 297
= 2851 2854
imp 2855 95
all 2856
imp 2857 95
+ 2854 0
= 2859 8
imp 2860 95
all 2861
imp 2862 95
= 2851 8
imp 2864 95
all 2865
imp 2866 95
imp 2863 2867
imp 2858 2868
+ 233 113
* 2870 287
+ 2820 2871
+ 2872 233
s 2873
+ 2874 0
= 2875 20
imp 2876 95
all 2877
imp 2878 95
= 2875 8
imp 2880 95
all 2881
imp 2882 95
imp 109 2883
imp 2879 2884
all 2885
* 21 1484
+ 2887 2835
+ 2888 1478
s 2832
spec 126 2890 469
spec 2886 2889 2891
spec 2869 2832 2892
* 1484 8
+ 286 2894
+ 2890 2895
= 2896 2889
spec 2844 2895 469
* 1484 20
+ 286 2899
+ 2824 2900
= 2901 0
+ 2899 1487
+ 2894 2903
+ 1350 2904
= 0 2837
= 2837 0
+ 2899 1486
+ 2894 2908
+ 54 2909
+ 1350 656
+ 2910 2911
+ 2909 656
= 2913 2904
* 1484 113
+ 2915 1486
+ 2899 2916
+ 225 547
+ 2917 2918
+ 2915 1487
+ 2899 2920
= 2919 2921
+ 54 2917
+ 1350 2918
+ 2923 2924
+ 1350 2921
= 2925 2926
imp 2922 2927
imp 1511 2928
* 1484 128
+ 2930 1486
+ 2915 2931
+ 546 562
+ 2932 2933
= 2934 8
+ 54 2932
+ 1350 2933
+ 2936 2937
= 2938 1531
imp 2935 2939
imp 1511 2940
all 2941
* 1484 233
+ 2943 1486
+ 2930 2944
+ 561 576
+ 2945 2946
= 2947 8
+ 54 2945
+ 1350 2946
+ 2949 2950
= 2951 243
imp 2948 2952
imp 1536 2953
all 2954
all 2955
* 1484 232
+ 2957 1486
+ 2943 2958
+ 2959 113
= 2960 8
+ 54 2959
+ 2962 1554
= 2963 243
imp 2961 2964
imp 1536 2965
all 2966
all 2967
all 2968
spec 1569 2909 1570
spec 2969 656 2970
spec 2956 287 2971
spec 2942 2904 2972
spec 2929 0 2973
mp 1511 2974 1576
+ 2908 533
= 2976 2903
+ 1484 1
= 2978 1484
+ 2916 547
= 2980 2920
* 1484 0
+ 2982 2916
+ 2983 552
+ 2982 2920
= 2984 2985
imp 2981 2986
imp 2979 2987
+ 2931 562
= 2989 8
+ 2982 2931
+ 2991 567
+ 2982 8
= 2992 2993
imp 2990 2994
imp 2979 2995
all 2996
= 2978 20
+ 2944 576
= 2999 8
+ 2982 2944
+ 3001 579
= 3002 243
imp 3000 3003
imp 2998 3004
all 3005
all 3006
+ 2958 113
= 3008 8
+ 2982 2958
+ 3010 777
= 3011 243
imp 3009 3012
imp 2998 3013
all 3014
all 3015
all 3016
+ 2982 128
+ 3018 777
= 3019 243
imp 237 3020
imp 2998 3021
all 3022
all 3023
all 3024
all 3025
+ 1484 233
= 3027 20
+ 3018 241
= 3029 243
imp 237 3030
imp 3028 3031
all 3032
all 3033
all 3034
all 3035
all 3036
spec 252 1484 469
spec 3037 1 3038
spec 3026 2908 3039
spec 3017 533 3040
spec 3007 1484 3041
spec 2997 2903 3042
spec 2988 8 3043
spec 3 1484 469
mp 2979 3044 3045
= 1763 1487
+ 2982 1486
+ 3048 619
+ 2982 1487
= 3049 3050
imp 3047 3051
imp 2979 3052
= 1763 8
= 3049 2993
imp 3054 3055
imp 2979 3056
all 3057
= 3049 243
imp 3054 3059
imp 2998 3060
all 3061
all 3062
+ 1486 113
= 3064 8
+ 3048 777
= 3066 243
imp 3065 3067
imp 2998 3068
all 3069
all 3070
all 3071
spec 3026 1486 3039
spec 3072 57 3073
spec 3063 1484 3074
spec 3058 1487 3075
spec 3053 20 3076
mp 2979 3077 3045
mp 3047 3078 1776
mp 2977 3046 3079
mp 2914 2975 3080
= 1478 2911
= 2888 2910
+ 523 2917
= 2836 3084
+ 3084 0
= 2837 3086
imp 1656 3087
imp 3085 3088
= 2853 8
= 2854 11
imp 1662 3091
imp 3090 3092
all 3093
+ 233 128
* 3095 1484
+ 3096 2835
= 3097 8
+ 3097 20
= 3099 11
imp 213 3100
imp 3098 3101
all 3102
all 3103
spec 220 2888 469
spec 3104 1478 3105
spec 3094 2910 3106
spec 3089 2911 3107
= 2836 0
+ 2899 1
+ 2894 3110
+ 54 3111
+ 225 1486
+ 523 3113
+ 54 3114
+ 3112 3115
+ 3111 3114
= 3117 2909
+ 2915 1
+ 2899 3119
+ 546 1486
+ 225 3121
+ 3120 3122
= 3123 2917
+ 54 3120
+ 54 3122
+ 3125 3126
= 3127 2923
imp 3124 3128
imp 758 3129
+ 2930 1
+ 2915 3131
+ 561 1486
+ 546 3133
+ 3132 3134
= 3135 8
+ 54 3132
+ 54 3134
+ 3137 3138
= 3139 932
imp 3136 3140
imp 758 3141
all 3142
+ 2943 1
+ 2930 3144
+ 575 1486
+ 561 3146
+ 3145 3147
= 3148 8
+ 54 3145
+ 54 3147
+ 3150 3151
= 3152 243
imp 3149 3153
imp 937 3154
all 3155
all 3156
+ 2957 1
+ 2943 3158
+ 3159 113
= 3160 8
+ 54 3159
+ 3162 777
= 3163 243
imp 3161 3164
imp 937 3165
all 3166
all 3167
all 3168
spec 961 3111 962
spec 3169 3114 3170
spec 3157 1 3171
spec 3143 2909 3172
spec 3130 0 3173
mp 758 3174 813
+ 3110 3113
= 3176 2908
+ 3119 3121
= 3178 2916
+ 2982 3119
+ 54 3121
+ 3180 3181
= 3182 2983
imp 3179 3183
imp 2979 3184
+ 3131 3133
= 3186 8
+ 2982 3131
+ 54 3133
+ 3188 3189
= 3190 2993
imp 3187 3191
imp 2979 3192
all 3193
+ 3144 3146
= 3195 8
+ 2982 3144
+ 54 3146
+ 3197 3198
= 3199 243
imp 3196 3200
imp 2998 3201
all 3202
all 3203
+ 3158 113
= 3205 8
+ 2982 3158
+ 3207 777
= 3208 243
imp 3206 3209
imp 2998 3210
all 3211
all 3212
all 3213
spec 3026 3110 3039
spec 3214 3113 3215
spec 3204 1484 3216
spec 3194 2908 3217
spec 3185 8 3218
mp 2979 3219 3045
+ 1 1486
= 3221 1486
+ 2982 1
+ 54 1486
+ 3223 3224
= 3225 3048
imp 3222 3226
imp 2979 3227
= 3221 8
= 3225 2993
imp 3229 3230
imp 2979 3231
all 3232
= 3225 243
imp 3229 3234
imp 2998 3235
all 3236
all 3237
+ 3223 777
= 3239 243
imp 776 3240
imp 2998 3241
all 3242
all 3243
all 3244
spec 3026 1 3039
spec 3245 1486 3246
spec 3238 1484 3247
spec 3233 1486 3248
spec 3228 20 3249
mp 2979 3250 3045
spec 6 1486 469
mp 3222 3251 3252
mp 3177 3220 3253
mp 3118 3175 3254
= 2835 3115
= 2887 3112
+ 523 3120
= 2834 3258
= 2835 0
+ 3258 0
= 2836 3261
imp 3260 3262
imp 3259 3263
= 2852 8
= 2853 11
imp 3260 3266
imp 3265 3267
all 3268
= 3096 8
+ 3096 20
= 3271 11
imp 213 3272
imp 3270 3273
all 3274
all 3275
spec 220 2887 469
spec 3276 2835 3277
spec 3269 3112 3278
spec 3264 3115 3279
= 2834 0
* 1484 21
* 1484 214
= 3283 0
+ 515 535
+ 54 3285
* 1484 3286
* 1484 3285
= 3288 3111
* 1484 1
= 3290 1
+ 534 549
* 1484 3292
= 3293 3120
+ 54 3292
* 1484 3295
= 3296 3125
imp 3294 3297
imp 3291 3298
+ 548 564
* 1484 3300
= 3301 8
+ 54 3300
* 1484 3303
= 3304 932
imp 3302 3305
imp 3291 3306
all 3307
= 3290 20
+ 563 740
* 1484 3310
= 3311 8
+ 54 3310
* 1484 3313
= 3314 243
imp 3312 3315
imp 3309 3316
all 3317
all 3318
= 2915 8
* 1484 777
= 3321 243
imp 3320 3322
imp 3309 3323
all 3324
all 3325
all 3326
= 2930 20
* 1484 267
= 3329 243
imp 3320 3330
imp 3328 3331
all 3332
all 3333
all 3334
all 3335
spec 276 1484 469
spec 3336 1 3337
spec 3327 3285 3338
spec 3319 1 3339
spec 3308 3111 3340
spec 3299 0 3341
spec 52 1484 469
mp 3291 3342 3343
* 1484 535
= 3345 3110
* 1484 57
= 3347 1484
* 1484 549
= 3349 3119
* 1484 553
= 3351 3180
imp 3350 3352
imp 3348 3353
* 1484 564
= 3355 8
* 1484 568
= 3357 2993
imp 3356 3358
imp 3348 3359
all 3360
= 3347 20
* 1484 740
= 3363 8
+ 61 740
* 1484 3365
= 3366 243
imp 3364 3367
imp 3362 3368
all 3369
all 3370
* 1484 580
= 3372 243
imp 3320 3373
imp 3362 3374
all 3375
all 3376
all 3377
spec 3336 57 3337
spec 3378 535 3379
spec 3371 1484 3380
spec 3361 3110 3381
spec 3354 8 3382
spec 59 1484 469
mp 3348 3383 3384
* 1484 620
= 3386 3223
imp 3291 3387
imp 3348 3388
= 3290 8
= 3386 2993
imp 3390 3391
imp 3348 3392
all 3393
= 3386 243
imp 3390 3395
imp 3362 3396
all 3397
all 3398
spec 3378 1 3379
spec 3399 1484 3400
spec 3394 1 3401
spec 3389 20 3402
mp 3348 3403 3384
mp 3291 3404 3343
mp 3346 3385 3405
mp 3289 3344 3406
= 21 3286
= 1484 1484
= 3283 2982
imp 664 3410
imp 3409 3411
= 1484 8
= 236 0
* 1484 236
= 3415 65
imp 3414 3416
imp 3413 3417
all 3418
= 2899 65
imp 213 3420
imp 3413 3421
all 3422
all 3423
spec 260 1484 469
spec 3424 21 3425
spec 3419 1484 3426
spec 3412 3286 3427
refl 1484
law 3429
mp 3409 3428 3430
+ 54 818
+ 54 863
+ 3432 3433
+ 818 863
= 3435 3285
+ 225 549
+ 534 718
+ 3437 3438
= 3439 3292
+ 54 3437
+ 54 3438
+ 3441 3442
= 3443 3295
imp 3440 3444
imp 758 3445
+ 546 564
+ 548 728
+ 3447 3448
= 3449 8
+ 54 3447
+ 54 3448
+ 3451 3452
= 3453 932
imp 3450 3454
imp 758 3455
all 3456
+ 561 740
+ 563 1053
+ 3458 3459
= 3460 8
+ 54 3458
+ 54 3459
+ 3462 3463
= 3464 243
imp 3461 3465
imp 937 3466
all 3467
all 3468
* 57 232
+ 3470 1
+ 575 3471
+ 3472 113
= 3473 8
+ 54 3472
+ 3475 777
= 3476 243
imp 3474 3477
imp 937 3478
all 3479
all 3480
all 3481
spec 961 818 962
spec 3482 863 3483
spec 3469 1 3484
spec 3457 3285 3485
spec 3446 0 3486
mp 758 3487 813
= 719 549
= 723 553
imp 3489 3490
imp 532 3491
= 733 555
imp 730 3493
imp 532 3494
all 3495
+ 740 1053
= 3497 8
+ 743 1056
= 3499 243
imp 3498 3500
imp 560 3501
all 3502
all 3503
+ 3471 113
= 3505 8
+ 54 3471
+ 3507 580
= 3508 243
imp 3506 3509
imp 560 3510
all 3511
all 3512
all 3513
spec 596 535 609
spec 3514 709 3515
spec 3504 57 3516
spec 3496 535 3517
spec 3492 8 3518
mp 532 3519 615
spec 763 20 810
mp 618 3521 651
mp 758 3522 813
mp 711 3520 3523
mp 3436 3488 3524
= 8 3433
= 20 3432
+ 523 3437
= 113 3528
+ 3528 0
= 214 3530
imp 213 3531
imp 3529 3532
= 236 11
imp 1103 3534
imp 824 3535
all 3536
= 233 8
+ 233 20
= 3539 11
imp 213 3540
imp 3538 3541
all 3542
all 3543
spec 220 20 469
spec 3544 8 3545
spec 3537 3432 3546
spec 3533 3433 3547
= 0 3528
= 3528 0
+ 1 20
spec 6 20 469
+ 1 818
+ 1 3437
= 3554 5
= 3437 0
+ 1 549
= 3557 5
= 549 0
+ 20 1
add0 20
law 3561
= 549 2
spec 62 20 469
refl 535
law 3565
subst 3563 534 20 3564 3566
subst 3559 3560 20 3562 3567
refl 839
law 3569
subst 3558 535 20 3568 3570
+ 0 549
= 3437 3572
refl 818
law 3574
subst 3573 523 1 875 3575
subst 3556 839 3551 3571 3576
subst 3556 3551 20 3552 3577
refl 3553
law 3579
subst 3555 818 20 3578 3580
+ 0 3437
= 3528 3582
refl 3432
law 3584
subst 3583 54 1 855 3585
subst 3550 3553 3551 3581 3586
subst 3550 3551 20 3552 3587
subst 3549 3432 20 3588 3585
mp 3527 3548 3589
+ 523 3438
= 0 3591
= 3591 0
+ 1 863
+ 1 3438
= 3595 5
= 3438 0
+ 20 718
= 3598 28
= 718 0
= 718 2
spec 55 20 469
refl 709
law 3603
subst 3601 225 1 3602 3604
subst 3600 757 1 873 3605
refl 869
law 3607
subst 3599 709 1 3606 3608
+ 0 718
= 3438 3610
refl 863
law 3612
subst 3611 515 8 845 3613
subst 3597 869 367 3609 3614
subst 3597 367 8 843 3615
refl 3594
law 3617
subst 3596 863 8 3616 3618
+ 0 3438
= 3591 3620
refl 3433
law 3622
subst 3621 54 1 855 3623
subst 3593 3594 836 3619 3624
subst 3593 836 8 837 3625
subst 3592 3433 8 3626 3623
mp 3526 3590 3627
subst 664 3434 3286 3525 3628
mp 3408 3431 3629
subst 3284 3287 3112 3407 3630
* 214 0
* 0 214
= 3632 3633
spec 72 21 469
spec 3634 1484 3635
subst 3281 3282 3112 3631 3636
mp 3257 3280 3637
+ 54 2540
* 286 3639
* 286 2540
= 3641 3114
* 286 1
= 3643 1
+ 225 2453
* 286 3645
= 3646 3122
+ 54 3645
* 286 3648
= 3649 3126
imp 3647 3650
imp 3644 3651
+ 546 2464
* 286 3653
= 3654 8
+ 54 3653
* 286 3656
= 3657 932
imp 3655 3658
imp 3644 3659
all 3660
= 3643 20
+ 561 2476
* 286 3663
= 3664 8
+ 54 3663
* 286 3666
= 3667 243
imp 3665 3668
imp 3662 3669
all 3670
all 3671
* 286 113
= 3673 8
* 286 777
= 3675 243
imp 3674 3676
imp 3662 3677
all 3678
all 3679
all 3680
* 286 128
= 3682 20
* 286 267
= 3684 243
imp 3674 3685
imp 3683 3686
all 3687
all 3688
all 3689
all 3690
spec 276 286 469
spec 3691 1 3692
spec 3681 2540 3693
spec 3672 1 3694
spec 3661 3114 3695
spec 3652 0 3696
spec 52 286 469
mp 3644 3697 3698
* 286 2443
= 3700 3113
* 286 2453
= 3702 3121
* 286 2457
= 3704 3181
imp 3703 3705
imp 3644 3706
* 286 2464
= 3708 8
* 286 2468
= 3710 932
imp 3709 3711
imp 3644 3712
all 3713
* 286 2476
= 3715 8
* 286 2479
= 3717 243
imp 3716 3718
imp 3662 3719
all 3720
all 3721
spec 3681 2443 3693
spec 3722 1 3723
spec 3714 3113 3724
spec 3707 8 3725
mp 3644 3726 3698
= 2835 1486
* 286 2495
= 3729 3224
imp 3728 3730
imp 3644 3731
= 2835 8
= 3729 932
imp 3733 3734
imp 3644 3735
all 3736
= 3729 243
imp 3733 3738
imp 3662 3739
all 3740
all 3741
spec 3681 287 3693
spec 3742 1 3743
spec 3737 1486 3744
spec 3732 20 3745
mp 3644 3746 3698
* 286 0
* 0 286
= 3748 3749
spec 72 286 469
spec 3750 287 3751
subst 3260 1754 1486 1857 3752
mp 3728 3747 3753
mp 3701 3727 3754
mp 3642 3699 3755
= 287 3639
= 286 286
= 2835 3748
imp 1790 3759
imp 3758 3760
= 286 8
= 2835 65
imp 1790 3763
imp 3762 3764
all 3765
* 286 20
= 3767 65
imp 213 3768
imp 3762 3769
all 3770
all 3771
spec 260 286 469
spec 3772 287 3773
spec 3766 286 3774
spec 3761 3639 3775
= 286 0
+ 225 286
+ 523 3778
+ 54 3779
= 0 286
= 286 3779
= 286 682
imp 3777 3783
spec 229 286 685
spec 3784 3779 3785
= 286 3778
= 286 226
imp 3777 3788
spec 694 286 695
spec 3789 3778 3790
= 286 691
imp 3777 3792
+ 561 0
= 8 3794
imp 105 3795
all 3796
spec 230 20 469
spec 3797 286 3798
spec 3793 286 3799
refl 286
law 3801
mp 3758 3800 3802
mp 3787 3791 3803
mp 3782 3786 3804
subst 3781 286 3780 3805 3802
+ 57 57
= 3807 0
+ 54 656
+ 3809 3809
+ 656 656
= 3811 3779
+ 2918 2918
+ 546 286
+ 225 3814
= 3813 3815
+ 54 2918
+ 3817 3817
+ 54 3815
= 3818 3819
imp 3816 3820
imp 758 3821
+ 2933 2933
= 3823 8
+ 54 2933
+ 3825 3825
= 3826 932
imp 3824 3827
imp 758 3828
all 3829
+ 2946 2946
= 3831 8
+ 54 2946
+ 3833 3833
= 3834 243
imp 3832 3835
imp 937 3836
all 3837
all 3838
* 1 232
+ 3840 57
+ 575 3841
+ 3842 113
= 3843 8
+ 54 3842
+ 3845 777
= 3846 243
imp 3844 3847
imp 937 3848
all 3849
all 3850
all 3851
spec 961 656 962
spec 3852 656 3853
spec 3839 1 3854
spec 3830 3779 3855
spec 3822 0 3856
mp 758 3857 813
+ 533 533
= 3859 3778
+ 547 547
= 3861 3814
+ 552 552
+ 54 3814
= 3863 3864
imp 3862 3865
imp 758 3866
+ 562 562
= 3868 8
+ 567 567
= 3870 932
imp 3869 3871
imp 758 3872
all 3873
+ 576 576
= 3875 8
+ 579 579
= 3877 243
imp 3876 3878
imp 937 3879
all 3880
all 3881
+ 3841 113
= 3883 8
+ 54 3841
+ 3885 777
= 3886 243
imp 3884 3887
imp 937 3888
all 3889
all 3890
all 3891
spec 961 533 962
spec 3892 533 3893
spec 3882 1 3894
spec 3874 3778 3895
spec 3867 8 3896
mp 758 3897 813
= 3807 286
+ 619 619
+ 54 286
= 3900 3901
imp 3899 3902
imp 758 3903
= 3807 8
= 3900 932
imp 3905 3906
imp 758 3907
all 3908
= 3900 243
imp 3905 3910
imp 937 3911
all 3912
all 3913
spec 988 57 989
spec 3914 1 3915
spec 3909 286 3916
spec 3904 20 3917
mp 758 3918 813
s 617
= 3920 177
refl 3920
law 3922
subst 3921 617 57 651 3923
addS 57 1
law 3925
subst 3808 3920 286 3924 3926
mp 3899 3919 3927
mp 3860 3898 3928
mp 3812 3858 3929
= 57 3809
+ 523 2918
= 57 3932
+ 3932 0
= 3807 3934
imp 681 3935
imp 3933 3936
= 3807 11
imp 681 3938
imp 663 3939
all 3940
spec 675 57 676
spec 3941 3809 3942
spec 3937 3809 3943
spec 684 656 686
= 57 533
spec 690 533 696
= 57 691
imp 681 3948
spec 3797 57 3798
spec 3949 57 3950
mp 688 3951 699
mp 3946 3947 3952
mp 657 3945 3953
mp 3931 3944 3954
mp 3931 3955 3954
subst 3808 3810 3780 3930 3956
spec 223 57 469
subst 3777 3807 3780 3957 3958
subst 3777 3780 286 3806 3959
mp 3758 3776 3960
spec 2564 2540 2565
= 287 2443
spec 2568 2443 2569
= 287 691
imp 1790 3965
spec 3797 287 3798
spec 3966 287 3967
mp 1349 3968 1369
mp 3963 3964 3969
mp 2541 3962 3970
mp 3757 3961 3971
subst 3260 3640 3115 3756 3972
mp 3256 3638 3973
subst 3109 3116 2910 3255 3974
mp 3083 3108 3975
+ 523 709
+ 1350 3977
+ 3809 3978
+ 656 3977
= 3980 656
+ 225 718
+ 2918 3982
= 3983 2918
+ 1350 3982
+ 3817 3985
= 3986 2924
imp 3984 3987
imp 1511 3988
+ 546 728
+ 2933 3990
= 3991 8
+ 1350 3990
+ 3825 3993
= 3994 1531
imp 3992 3995
imp 1511 3996
all 3997
+ 561 1053
+ 2946 3999
= 4000 8
+ 1350 3999
+ 3833 4002
= 4003 243
imp 4001 4004
imp 1536 4005
all 4006
all 4007
+ 3845 1554
= 4009 243
imp 3844 4010
imp 1536 4011
all 4012
all 4013
all 4014
spec 1569 656 1570
spec 4015 3977 4016
spec 4008 287 4017
spec 3998 656 4018
spec 3989 0 4019
mp 1511 4020 1576
= 928 547
= 931 552
imp 4022 4023
imp 758 4024
= 941 932
imp 939 4026
imp 758 4027
all 4028
+ 576 1053
= 4030 8
+ 54 1053
+ 579 4032
= 4033 243
imp 4031 4034
imp 937 4035
all 4036
all 4037
spec 3892 709 3893
spec 4038 1 4039
spec 4029 533 4040
spec 4025 8 4041
mp 758 4042 813
spec 972 20 992
mp 758 4044 813
mp 618 4045 651
mp 922 4043 4046
mp 3981 4021 4047
= 1350 3978
= 1881 3934
imp 2086 4050
imp 3933 4051
spec 2093 3809 2094
spec 4052 3978 4053
mp 3931 4054 3954
+ 61 3977
* 287 4056
* 287 3977
= 4058 3977
* 287 3982
= 4060 3982
+ 61 3982
* 287 4062
= 4063 3985
imp 4061 4064
imp 1722 4065
* 287 3990
= 4067 8
+ 61 3990
* 287 4069
= 4070 1531
imp 4068 4071
imp 1722 4072
all 4073
* 287 3999
= 4075 8
+ 61 3999
* 287 4077
= 4078 243
imp 4076 4079
imp 2002 4080
all 4081
all 4082
spec 2014 3977 2015
spec 4083 287 4084
spec 4074 3977 4085
spec 4066 0 4086
mp 1722 4087 1851
= 2107 718
* 287 930
= 4090 930
imp 4089 4091
imp 1307 4092
* 287 940
= 4094 932
imp 2115 4095
imp 1307 4096
all 4097
* 287 1053
= 4099 8
* 287 4032
= 4101 243
imp 4100 4102
imp 1316 4103
all 4104
all 4105
spec 1329 709 1341
spec 4106 1 4107
spec 4098 709 4108
spec 4093 8 4109
mp 1307 4110 1346
spec 1310 20 1344
mp 1307 4112 1346
mp 1307 4113 1346
mp 2102 4111 4114
mp 4059 4088 4115
= 0 4056
spec 2133 4056 2135
mp 1349 4118 1369
+ 515 3982
= 0 4120
= 4120 0
+ 0 3977
+ 8 3982
= 4124 11
= 3982 0
+ 1 709
+ 1 718
= 4128 5
refl 4127
law 4130
subst 4129 709 1 3606 4131
= 3982 3610
refl 3977
law 4134
subst 4133 523 1 875 4135
subst 4126 4127 757 4132 4136
subst 4126 757 1 873 4137
refl 4123
law 4139
subst 4125 3977 1 4138 4140
+ 0 3982
= 4120 4142
refl 4056
law 4144
subst 4143 61 0 885 4145
subst 4122 4123 2 4141 4146
subst 4122 2 0 867 4147
subst 4121 4056 0 4148 4145
mp 4117 4119 4149
subst 2086 4057 3978 4116 4150
mp 4049 4055 4151
subst 2050 3979 2911 4048 4152
subst 1656 2049 2911 4153 2142
mp 3082 3976 4154
subst 2907 2912 2905 3081 4155
refl 2889
law 4157
subst 2906 2889 2905 4156 4158
+ 2899 1485
+ 523 4160
+ 1350 4161
+ 2894 3778
+ 54 4163
+ 4162 4164
+ 4161 4163
= 4166 2904
+ 2915 1485
+ 225 4168
+ 2899 3814
+ 4169 4170
= 4171 2921
+ 1350 4169
+ 54 4170
+ 4173 4174
= 4175 2926
imp 4172 4176
imp 2155 4177
+ 2930 1485
+ 546 4179
+ 561 286
+ 2915 4181
+ 4180 4182
= 4183 8
+ 1350 4180
+ 54 4182
+ 4185 4186
= 4187 1531
imp 4184 4188
imp 2155 4189
all 4190
+ 2943 1485
+ 561 4192
+ 575 286
+ 2930 4194
+ 4193 4195
= 4196 8
+ 1350 4193
+ 54 4195
+ 4198 4199
= 4200 243
imp 4197 4201
imp 2177 4202
all 4203
all 4204
+ 2957 1485
+ 575 4206
+ 4207 113
= 4208 8
+ 1350 4207
+ 4210 777
= 4211 243
imp 4209 4212
imp 2177 4213
all 4214
all 4215
all 4216
spec 2210 4161 2223
spec 4217 4163 4218
spec 4205 287 4219
spec 4191 2904 4220
spec 4178 0 4221
mp 2155 4222 1643
+ 4160 3778
= 4224 2903
+ 1 1484
= 4226 1484
+ 4168 3814
= 4228 2920
+ 54 4168
+ 2982 3814
+ 4230 4231
= 4232 2985
imp 4229 4233
imp 4227 4234
+ 4179 4181
= 4236 8
+ 54 4179
+ 2982 4181
+ 4238 4239
= 4240 2993
imp 4237 4241
imp 4227 4242
all 4243
= 4226 20
+ 4192 4194
= 4246 8
+ 54 4192
+ 2982 4194
+ 4248 4249
= 4250 243
imp 4247 4251
imp 4245 4252
all 4253
all 4254
+ 4206 113
= 4256 8
+ 54 4206
+ 2982 113
+ 4258 4259
= 4260 243
imp 4257 4261
imp 4245 4262
all 4263
all 4264
all 4265
+ 588 4259
= 4267 243
imp 237 4268
imp 4245 4269
all 4270
all 4271
all 4272
all 4273
spec 607 1484 608
spec 4274 4160 4275
spec 4266 3778 4276
spec 4255 1484 4277
spec 4244 2903 4278
spec 4235 8 4279
spec 6 1484 469
mp 4227 4280 4281
+ 1485 286
= 4283 1487
+ 2982 1485
+ 4285 3901
= 4286 3050
imp 4284 4287
imp 2979 4288
= 4283 8
= 4286 2993
imp 4290 4291
imp 2979 4292
all 4293
= 4286 243
imp 4290 4295
imp 2998 4296
all 4297
all 4298
+ 1485 113
= 4300 8
+ 4285 777
= 4302 243
imp 4301 4303
imp 2998 4304
all 4305
all 4306
all 4307
spec 3026 1485 3039
spec 4308 286 4309
spec 4299 1484 4310
spec 4294 1487 4311
spec 4289 20 4312
mp 2979 4313 3045
= 4283 0
+ 1485 57
s 4316
= 4317 177
= 4316 0
+ 1485 1
s 4320
= 4321 177
spec 3 1485 469
refl 4321
law 4324
subst 4322 4320 1485 4323 4325
addS 1485 1
law 4327
subst 4319 4321 1486 4326 4328
refl 4317
law 4330
subst 4318 4316 1486 4329 4331
addS 1485 57
law 4333
subst 4315 4317 1487 4332 4334
mp 4284 4314 4335
mp 4225 4282 4336
mp 4167 4223 4337
= 2895 4164
= 2890 4162
+ 303 4169
= 2824 4341
= 2900 0
+ 4341 0
= 2901 4344
imp 4343 4345
imp 4342 4346
= 2850 8
+ 286 2915
= 4349 0
+ 2850 4349
= 4351 11
imp 4350 4352
imp 4348 4353
all 4354
= 2874 8
+ 2874 20
= 4357 11
imp 213 4358
imp 4356 4359
all 4360
all 4361
spec 220 2890 469
spec 4362 2895 4363
spec 4355 4162 4364
spec 4347 4164 4365
= 2824 0
+ 57 2832
+ 57 2823
= 4369 0
+ 2899 1484
+ 523 4371
+ 1350 4372
+ 3809 4373
+ 656 4372
= 4375 4161
+ 2915 1484
+ 225 4377
+ 2918 4378
= 4379 4169
+ 1350 4378
+ 3817 4381
= 4382 4173
imp 4380 4383
imp 1511 4384
+ 2930 1484
+ 546 4386
+ 2933 4387
= 4388 8
+ 1350 4387
+ 3825 4390
= 4391 1531
imp 4389 4392
imp 1511 4393
all 4394
+ 2943 1484
+ 561 4396
+ 2946 4397
= 4398 8
+ 1350 4397
+ 3833 4400
= 4401 243
imp 4399 4402
imp 1536 4403
all 4404
all 4405
spec 4015 4372 4016
spec 4406 287 4407
spec 4395 4161 4408
spec 4385 0 4409
mp 1511 4410 1576
+ 533 4371
= 4412 4160
+ 547 4377
= 4414 4168
+ 54 4377
+ 552 4416
= 4417 4230
imp 4415 4418
imp 758 4419
+ 562 4386
= 4421 8
+ 54 4386
+ 567 4423
= 4424 932
imp 4422 4425
imp 758 4426
all 4427
+ 576 4396
= 4429 8
+ 54 4396
+ 579 4431
= 4432 243
imp 4430 4433
imp 937 4434
all 4435
all 4436
spec 3892 4371 3893
spec 4437 1 4438
spec 4428 4160 4439
spec 4420 8 4440
mp 758 4441 813
+ 57 1484
= 4443 1485
+ 2982 1484
+ 619 4445
= 4446 4285
imp 4444 4447
imp 4227 4448
= 4443 8
= 4446 2993
imp 4450 4451
imp 4227 4452
all 4453
= 4446 243
imp 4450 4455
imp 4245 4456
all 4457
all 4458
+ 619 4259
= 4460 243
imp 637 4461
imp 4245 4462
all 4463
all 4464
all 4465
spec 4274 57 4275
spec 4466 1484 4467
spec 4459 1484 4468
spec 4454 1485 4469
spec 4449 20 4470
mp 4227 4471 4281
= 4443 0
+ 1484 57
= 4474 0
s 2978
= 4476 177
refl 4476
law 4478
subst 4477 2978 1484 3045 4479
addS 1484 1
law 4481
subst 4475 4476 1485 4480 4482
spec 2287 1484 2288
subst 4473 4474 1485 4483 4484
mp 4444 4472 4485
mp 4413 4442 4486
mp 4376 4411 4487
= 2832 4373
= 2823 0
= 4369 3934
imp 4490 4491
imp 3933 4492
= 2849 0
+ 57 2849
= 4495 11
imp 4494 4496
imp 663 4497
all 4498
spec 675 2832 676
spec 4499 3809 4500
spec 4493 4373 4501
mp 3931 4502 3954
+ 296 1484
+ 523 4504
+ 1350 4505
+ 4506 3432
+ 4505 818
= 4508 4372
+ 353 1484
+ 225 4510
+ 4511 3437
= 4512 4378
+ 1350 4511
+ 4514 3441
= 4515 4381
imp 4513 4516
imp 2155 4517
+ 1330 1484
+ 546 4519
+ 4520 3447
= 4521 8
+ 1350 4520
+ 4523 3451
= 4524 1531
imp 4522 4525
imp 2155 4526
all 4527
+ 2721 1484
+ 561 4529
+ 4530 3458
= 4531 8
+ 1350 4530
+ 4533 3462
= 4534 243
imp 4532 4535
imp 2177 4536
all 4537
all 4538
* 287 232
+ 4540 1484
+ 575 4541
+ 4542 113
= 4543 8
+ 1350 4542
+ 4545 777
= 4546 243
imp 4544 4547
imp 2177 4548
all 4549
all 4550
all 4551
spec 2210 4505 2223
spec 4552 818 4553
spec 4539 287 4554
spec 4528 4372 4555
spec 4518 0 4556
mp 2155 4557 1643
+ 4504 535
= 4559 4371
+ 4510 549
= 4561 4377
+ 54 4510
+ 4563 721
= 4564 4416
imp 4562 4565
imp 758 4566
+ 4519 564
= 4568 8
+ 54 4519
+ 4570 731
= 4571 932
imp 4569 4572
imp 758 4573
all 4574
+ 4529 740
= 4576 8
+ 54 4529
+ 4578 743
= 4579 243
imp 4577 4580
imp 937 4581
all 4582
all 4583
+ 4541 113
= 4585 8
+ 54 4541
+ 4587 777
= 4588 243
imp 4586 4589
imp 937 4590
all 4591
all 4592
all 4593
spec 961 4504 962
spec 4594 535 4595
spec 4584 1 4596
spec 4575 4371 4597
spec 4567 8 4598
mp 758 4599 813
+ 1350 1484
+ 4601 620
= 4602 4445
imp 2979 4603
imp 1579 4604
= 2978 8
= 4602 2993
imp 4606 4607
imp 1579 4608
all 4609
= 1578 20
= 4602 243
imp 4606 4612
imp 4611 4613
all 4614
all 4615
+ 1484 113
= 4617 8
+ 4601 580
= 4619 243
imp 4618 4620
imp 4611 4621
all 4622
all 4623
all 4624
+ 2202 580
= 4626 243
imp 237 4627
imp 4611 4628
all 4629
all 4630
all 4631
all 4632
spec 2221 57 2222
spec 4633 1484 4634
spec 4625 1 4635
spec 4616 1484 4636
spec 4610 1484 4637
spec 4605 20 4638
mp 1579 4639 1649
mp 2979 4640 3045
mp 4560 4600 4641
mp 4509 4558 4642
= 2831 4506
+ 303 4511
= 2822 4645
+ 4645 0
= 2823 4647
imp 1103 4648
imp 4646 4649
= 2848 8
= 128 0
= 2849 11
imp 4652 4653
imp 4651 4654
all 4655
= 2872 8
+ 2872 20
= 4658 11
imp 213 4659
imp 4657 4660
all 4661
all 4662
spec 220 2831 469
spec 4663 20 4664
spec 4656 4506 4665
spec 4650 3432 4666
= 2822 0
+ 225 1484
+ 523 4669
+ 54 4670
+ 523 1889
+ 1350 4672
+ 4671 4673
+ 4670 4672
= 4675 4505
+ 546 1484
+ 225 4677
+ 225 1897
+ 4678 4679
= 4680 4511
+ 54 4678
+ 1350 4679
+ 4682 4683
= 4684 4514
imp 4681 4685
imp 1511 4686
+ 561 1484
+ 546 4688
+ 546 1906
+ 4689 4690
= 4691 8
+ 54 4689
+ 1350 4690
+ 4693 4694
= 4695 1531
imp 4692 4696
imp 1511 4697
all 4698
+ 575 1484
+ 561 4700
+ 2721 1
+ 561 4702
+ 4701 4703
= 4704 8
+ 54 4701
+ 1350 4703
+ 4706 4707
= 4708 243
imp 4705 4709
imp 1536 4710
all 4711
all 4712
+ 3840 1484
+ 575 4714
+ 4715 113
= 4716 8
+ 54 4715
+ 4718 1554
= 4719 243
imp 4717 4720
imp 1536 4721
all 4722
all 4723
all 4724
spec 1569 4670 1570
spec 4725 4672 4726
spec 4713 287 4727
spec 4699 4505 4728
spec 4687 0 4729
mp 1511 4730 1576
+ 4669 1889
= 4732 4504
+ 4677 1897
= 4734 4510
+ 54 4677
+ 4736 1900
= 4737 4563
imp 4735 4738
imp 758 4739
+ 4688 1906
= 4741 8
+ 54 4688
+ 4743 1909
= 4744 932
imp 4742 4745
imp 758 4746
all 4747
+ 4700 4702
= 4749 8
+ 54 4700
+ 54 4702
+ 4751 4752
= 4753 243
imp 4750 4754
imp 937 4755
all 4756
all 4757
+ 4714 113
= 4759 8
+ 54 4714
+ 4761 777
= 4762 243
imp 4760 4763
imp 937 4764
all 4765
all 4766
all 4767
spec 961 4669 962
spec 4768 1889 4769
spec 4758 1 4770
spec 4748 4504 4771
spec 4740 8 4772
mp 758 4773 813
+ 54 1484
+ 4775 1921
= 4776 4601
imp 2979 4777
imp 1511 4778
= 4776 1531
imp 4606 4780
imp 1511 4781
all 4782
= 4776 243
imp 4606 4784
imp 1536 4785
all 4786
all 4787
+ 4775 1554
= 4789 243
imp 4618 4790
imp 1536 4791
all 4792
all 4793
all 4794
spec 1569 1484 1570
spec 4795 1 4796
spec 4788 287 4797
spec 4783 1484 4798
spec 4779 20 4799
mp 1511 4800 1576
mp 2979 4801 3045
mp 4733 4774 4802
mp 4676 4731 4803
= 2830 4673
= 2820 4671
+ 523 4678
= 2820 4807
= 2821 0
+ 4807 0
= 2822 4810
imp 4809 4811
imp 4808 4812
= 2820 8
= 2847 0
= 2848 11
imp 4815 4816
imp 4814 4817
all 4818
+ 2820 20
= 4820 11
imp 213 4821
imp 4814 4822
all 4823
all 4824
spec 220 2820 469
spec 4825 2830 4826
spec 4819 4671 4827
spec 4813 4673 4828
= 2820 0
* 57 4671
* 57 4670
= 4832 4670
* 57 1
= 4834 1
* 57 4678
= 4836 4678
* 57 4682
= 4838 4682
imp 4837 4839
imp 4835 4840
* 57 4689
= 4842 8
* 57 4693
= 4844 932
imp 4843 4845
imp 4835 4846
all 4847
= 4834 20
* 57 4701
= 4850 8
* 57 4706
= 4852 243
imp 4851 4853
imp 4849 4854
all 4855
all 4856
= 548 8
* 57 777
= 4859 243
imp 4858 4860
imp 4849 4861
all 4862
all 4863
all 4864
= 563 20
* 57 267
= 4867 243
imp 4858 4868
imp 4866 4869
all 4870
all 4871
all 4872
all 4873
spec 276 57 469
spec 4874 1 4875
spec 4865 4670 4876
spec 4857 1 4877
spec 4848 4670 4878
spec 4841 0 4879
spec 52 57 469
mp 4835 4880 4881
* 57 4669
= 4883 4669
* 57 4677
= 4885 4677
* 57 4736
= 4887 4736
imp 4886 4888
imp 4835 4889
* 57 4688
= 4891 8
* 57 4743
= 4893 932
imp 4892 4894
imp 4835 4895
all 4896
* 57 4700
= 4898 8
* 57 4751
= 4900 243
imp 4899 4901
imp 4849 4902
all 4903
all 4904
spec 4865 4669 4876
spec 4905 1 4906
spec 4897 4669 4907
spec 4890 8 4908
mp 4835 4909 4881
= 2820 1484
* 57 4775
= 4912 4775
imp 4911 4913
imp 4835 4914
= 4912 932
imp 4814 4916
imp 4835 4917
all 4918
= 4912 243
imp 4814 4920
imp 4849 4921
all 4922
all 4923
spec 4865 1484 4876
spec 4924 1 4925
spec 4919 1484 4926
spec 4915 20 4927
mp 4835 4928 4881
spec 62 1484 469
mp 4911 4929 4930
mp 4884 4910 4931
mp 4833 4882 4932
= 1484 4671
= 1484 0
= 2820 61
imp 4935 4936
imp 688 4937
= 2820 65
imp 4935 4939
imp 663 4940
all 4941
= 534 65
imp 213 4943
imp 663 4944
all 4945
all 4946
spec 260 57 469
spec 4947 1484 4948
spec 4942 57 4949
spec 4938 4671 4950
mp 688 4951 699
= 1484 4670
= 1484 682
imp 4935 4954
spec 229 1484 685
spec 4955 4670 4956
= 1484 4669
= 1484 226
imp 4935 4959
spec 694 1484 695
spec 4960 4669 4961
= 1484 691
imp 4935 4963
spec 3797 1484 3798
spec 4964 1484 4965
mp 3409 4966 3430
mp 4958 4962 4967
mp 4953 4957 4968
mp 4934 4952 4969
subst 4830 4831 4671 4933 4970
mp 4806 4829 4971
* 287 28
* 287 136
= 4974 0
+ 61 818
* 287 4976
* 287 818
= 4978 4672
* 287 3437
= 4980 4679
+ 61 3437
* 287 4982
= 4983 4683
imp 4981 4984
imp 1722 4985
* 287 3447
= 4987 8
+ 61 3447
* 287 4989
= 4990 1531
imp 4988 4991
imp 1722 4992
all 4993
* 287 3458
= 4995 8
+ 61 3458
* 287 4997
= 4998 243
imp 4996 4999
imp 2002 5000
all 5001
all 5002
spec 2014 818 2015
spec 5003 287 5004
spec 4994 4672 5005
spec 4986 0 5006
mp 1722 5007 1851
= 1974 1897
= 1976 1900
imp 5009 5010
imp 1307 5011
= 1983 932
imp 1982 5013
imp 1307 5014
all 5015
* 287 740
= 5017 8
* 287 743
= 5019 243
imp 5018 5020
imp 1316 5021
all 5022
all 5023
spec 1329 535 1341
spec 5024 1 5025
spec 5016 1889 5026
spec 5012 8 5027
mp 1307 5028 1346
spec 1997 20 2018
mp 1722 5030 1851
mp 1307 5031 1346
mp 1969 5029 5032
mp 4979 5008 5033
= 28 4976
= 136 0
= 4974 1350
imp 5036 5037
imp 1349 5038
= 134 0
* 287 134
= 5041 65
imp 5040 5042
imp 1354 5043
all 5044
spec 1363 28 1364
spec 5045 287 5046
spec 5039 4976 5047
mp 1349 5048 1369
+ 3432 4056
+ 818 3977
= 5051 818
+ 3437 3982
= 5053 3437
+ 3441 4062
= 5055 4982
imp 5054 5056
imp 532 5057
+ 3447 3990
= 5059 8
+ 3451 4069
= 5061 555
imp 5060 5062
imp 532 5063
all 5064
+ 3458 3999
= 5066 8
+ 3462 4077
= 5068 243
imp 5067 5069
imp 560 5070
all 5071
all 5072
+ 3475 580
= 5074 243
imp 3474 5075
imp 560 5076
all 5077
all 5078
all 5079
spec 596 818 609
spec 5080 3977 5081
spec 5073 57 5082
spec 5065 818 5083
spec 5058 0 5084
mp 532 5085 615
+ 721 930
= 5087 721
imp 3489 5088
imp 758 5089
+ 731 940
= 5091 932
imp 730 5092
imp 758 5093
all 5094
+ 743 4032
= 5096 243
imp 3498 5097
imp 937 5098
all 5099
all 5100
+ 3507 777
= 5102 243
imp 3506 5103
imp 937 5104
all 5105
all 5106
all 5107
spec 961 535 962
spec 5108 709 5109
spec 5101 1 5110
spec 5095 535 5111
spec 5090 8 5112
mp 758 5113 813
mp 711 5114 3523
mp 5052 5086 5115
= 136 3530
imp 105 5117
imp 3529 5118
spec 3544 0 3545
spec 828 3432 5120
spec 5119 4056 5121
mp 3527 5122 3589
mp 4117 5123 4149
subst 5036 5050 4976 5116 5124
mp 5035 5049 5125
subst 4975 4977 4673 5034 5126
* 136 0
* 0 136
= 5128 5129
spec 72 28 469
spec 5130 287 5131
subst 4809 4973 4673 5127 5132
mp 4805 4972 5133
subst 4668 4674 4506 4804 5134
mp 4644 4667 5135
mp 3527 5136 3589
subst 4490 4507 4373 4643 5137
mp 4489 4503 5138
subst 4370 4374 4162 4488 5139
spec 223 2832 469
subst 4367 4368 4162 5140 5141
mp 4340 4366 5142
+ 2894 709
+ 54 5144
+ 3780 5145
+ 3779 5144
= 5147 4163
+ 2899 718
+ 3815 5149
= 5150 4170
+ 54 5149
+ 3819 5152
= 5153 4174
imp 5151 5154
imp 758 5155
+ 546 4181
+ 2915 728
+ 5157 5158
= 5159 8
+ 54 5157
+ 54 5158
+ 5161 5162
= 5163 932
imp 5160 5164
imp 758 5165
all 5166
+ 561 4194
+ 2930 1053
+ 5168 5169
= 5170 8
+ 54 5168
+ 54 5169
+ 5172 5173
= 5174 243
imp 5171 5175
imp 937 5176
all 5177
all 5178
+ 3840 286
+ 575 5180
+ 5181 113
= 5182 8
+ 54 5181
+ 5184 777
= 5185 243
imp 5183 5186
imp 937 5187
all 5188
all 5189
all 5190
spec 961 3779 962
spec 5191 5144 5192
spec 5179 1 5193
spec 5167 4163 5194
spec 5156 0 5195
mp 758 5196 813
+ 3778 709
= 5198 3778
+ 3814 718
= 5200 3814
+ 2982 718
+ 3864 5202
= 5203 4231
imp 5201 5204
imp 4227 5205
+ 4181 728
= 5207 8
+ 54 4181
+ 2982 728
+ 5209 5210
= 5211 2993
imp 5208 5212
imp 4227 5213
all 5214
+ 4194 1053
= 5216 8
+ 54 4194
+ 2982 1053
+ 5218 5219
= 5220 243
imp 5217 5221
imp 4245 5222
all 5223
all 5224
+ 5180 113
= 5226 8
+ 54 5180
+ 5228 4259
= 5229 243
imp 5227 5230
imp 4245 5231
all 5232
all 5233
all 5234
spec 4274 3778 4275
spec 5235 709 5236
spec 5225 1484 5237
spec 5215 3778 5238
spec 5206 8 5239
mp 4227 5240 4281
+ 286 1
= 5242 286
+ 3901 759
= 5244 3901
imp 5243 5245
imp 758 5246
= 5242 8
= 5244 932
imp 5248 5249
imp 758 5250
all 5251
= 5244 243
imp 5248 5253
imp 937 5254
all 5255
all 5256
+ 286 113
= 5258 8
+ 3901 777
= 5260 243
imp 5259 5261
imp 937 5262
all 5263
all 5264
all 5265
spec 961 286 962
spec 5266 1 5267
spec 5257 1 5268
spec 5252 286 5269
spec 5247 20 5270
mp 758 5271 813
spec 3 286 469
mp 5243 5272 5273
mp 5199 5241 5274
mp 5148 5197 5275
= 2894 5145
= 286 3780
+ 523 3815
= 286 5279
= 2899 0
+ 5279 0
= 2900 5282
imp 5281 5283
imp 5280 5284
= 2915 0
= 4349 11
imp 5286 5287
imp 3762 5288
all 5289
+ 286 20
= 5291 11
imp 213 5292
imp 3762 5293
all 5294
all 5295
spec 220 286 469
spec 5296 2894 5297
spec 5290 3780 5298
spec 5285 5145 5299
mp 5278 5300 3805
* 1484 3433
* 1484 863
= 5303 5144
* 1484 3438
= 5305 5149
* 1484 3442
= 5307 5152
imp 5306 5308
imp 3291 5309
* 1484 3448
= 5311 8
* 1484 3452
= 5313 932
imp 5312 5314
imp 3291 5315
all 5316
* 1484 3459
= 5318 8
* 1484 3463
= 5320 243
imp 5319 5321
imp 3309 5322
all 5323
all 5324
spec 3327 863 3338
spec 5325 1 5326
spec 5317 5144 5327
spec 5310 0 5328
mp 3291 5329 3343
* 1484 709
= 5331 709
* 1484 718
= 5333 718
* 1484 722
= 5335 5202
imp 5334 5336
imp 3348 5337
* 1484 728
= 5339 8
* 1484 732
= 5341 2993
imp 5340 5342
imp 3348 5343
all 5344
* 1484 1053
= 5346 8
* 1484 1056
= 5348 243
imp 5347 5349
imp 3362 5350
all 5351
all 5352
spec 3378 709 3379
spec 5353 1484 5354
spec 5345 709 5355
spec 5338 8 5356
mp 3348 5357 3384
* 1484 759
= 5359 759
imp 3291 5360
imp 3291 5361
= 5359 932
imp 3390 5363
imp 3291 5364
all 5365
= 5359 243
imp 3390 5367
imp 3309 5368
all 5369
all 5370
spec 3327 1 3338
spec 5371 1 5372
spec 5366 1 5373
spec 5362 20 5374
mp 3291 5375 3343
mp 3291 5376 3343
mp 5332 5358 5377
mp 5304 5330 5378
= 2899 2982
imp 213 5380
imp 3409 5381
= 2915 65
imp 1103 5383
imp 3413 5384
all 5385
spec 3424 8 3425
spec 5386 1484 5387
spec 5382 3433 5388
mp 3409 5389 3430
mp 3526 5390 3627
subst 5281 5302 5145 5379 5391
mp 5277 5301 5392
subst 4343 5146 4164 5276 5393
mp 4339 5143 5394
subst 2902 4165 2905 4338 5395
subst 2902 2905 2889 4159 5396
mp 2897 2898 5397
intro 5398
mp 2846 2893 5399
+ 2836 0
= 5401 2822
imp 5402 95
all 5403
imp 5404 95
+ 2853 0
= 5406 2848
imp 5407 95
all 5408
imp 5409 95
+ 2848 8
= 2859 5411
imp 5412 95
all 5413
imp 5414 95
imp 302 5415
imp 5410 5416
+ 3097 0
= 5418 2872
imp 5419 95
all 5420
imp 5421 95
+ 3099 0
+ 2872 8
= 5423 5424
imp 5425 95
all 5426
imp 5427 95
imp 109 5428
imp 5422 5429
all 5430
* 234 1484
+ 5432 2835
+ 5433 0
= 5434 113
imp 5435 95
all 5436
imp 5437 95
+ 5433 20
+ 5439 0
= 5440 136
imp 5441 95
all 5442
imp 5443 95
imp 109 5444
imp 5438 5445
all 5446
all 5447
spec 145 2888 469
spec 5448 2831 5449
spec 5431 1478 5450
spec 5417 20 5451
+ 2835 0
= 5453 2821
imp 5454 95
all 5455
imp 5456 95
+ 2834 0
= 5458 2820
imp 5459 95
all 5460
imp 5461 95
+ 2852 0
= 5463 2820
imp 5464 95
all 5465
imp 5466 95
= 5453 8
imp 5468 95
all 5469
imp 5470 95
+ 2820 8
= 5406 5472
imp 5473 95
all 5474
imp 5475 95
imp 5471 5476
imp 5467 5477
+ 3096 0
= 5479 2820
imp 5480 95
all 5481
imp 5482 95
+ 3271 0
= 5484 5472
imp 5485 95
all 5486
imp 5487 95
imp 109 5488
imp 5483 5489
all 5490
+ 5432 0
= 5492 113
imp 5493 95
all 5494
imp 5495 95
+ 5432 20
+ 5497 0
= 5498 136
imp 5499 95
all 5500
imp 5501 95
imp 109 5502
imp 5496 5503
all 5504
all 5505
spec 145 2887 469
spec 5506 2820 5507
spec 5491 2835 5508
spec 5478 2830 5509
+ 1484 0
= 5511 1484
imp 5512 95
all 5513
imp 5514 95
+ 236 0
= 5516 57
imp 5517 95
all 5518
imp 5519 95
= 5511 8
imp 5521 95
all 5522
imp 5523 95
= 5463 515
imp 5525 95
all 5526
imp 5527 95
imp 5524 5528
imp 5520 5529
+ 3095 0
= 5531 57
imp 5532 95
all 5533
imp 5534 95
* 3095 20
+ 5536 0
= 5537 515
imp 5538 95
all 5539
imp 5540 95
imp 109 5541
imp 5535 5542
all 5543
+ 234 0
= 5545 113
imp 5546 95
all 5547
imp 5548 95
* 234 20
+ 5550 0
= 5551 149
imp 5552 95
all 5553
imp 5554 95
imp 109 5555
imp 5549 5556
all 5557
all 5558
spec 158 21 469
spec 5559 57 5560
spec 5544 1484 5561
spec 5530 1484 5562
mp 318 5563 469
spec 98 1484 469
mp 5515 5564 5565
mp 5462 5510 5566
= 319 134
imp 5568 95
all 5569
imp 5570 95
* 134 8
= 5453 5572
imp 5573 95
all 5574
imp 5575 95
imp 2755 5576
imp 5571 5577
= 319 2870
imp 5579 95
all 5580
imp 5581 95
+ 3767 0
* 2870 8
= 5583 5584
imp 5585 95
all 5586
imp 5587 95
imp 109 5588
imp 5582 5589
all 5590
= 319 113
imp 5592 95
all 5593
imp 5594 95
= 5583 149
imp 5596 95
all 5597
imp 5598 95
imp 109 5599
imp 5595 5600
all 5601
all 5602
spec 158 286 469
spec 5603 28 5604
spec 5591 287 5605
spec 5578 287 5606
mp 323 5607 469
mp 2746 5608 2796
mp 5457 5567 5609
mp 5405 5452 5610
mp 2810 5611 469
mp 2842 5400 5612
mp 2829 2833 5613
intro 5614
mp 2811 2819 5615
intro 5616
intro 5617
intro 5618
gen 5619
gen 5620
gen 5621
mp 333 469 5622
+ 1418 296
+ 5624 113
s 5625
+ 5626 0
= 5627 5625
imp 5628 95
all 5629
imp 5630 95
+ 1426 303
+ 5632 20
spec 173 5633 469
+ 1441 304
+ 5635 0
= 5636 5625
imp 5637 95
all 5638
imp 5639 95
= 5627 5635
imp 5641 95
all 5642
imp 5643 95
+ 1440 353
+ 5645 128
s 5646
+ 5647 0
+ 1463 297
= 5648 5649
imp 5650 95
all 5651
imp 5652 95
+ 5649 0
= 5654 8
imp 5655 95
all 5656
imp 5657 95
= 5648 8
imp 5659 95
all 5660
imp 5661 95
imp 5658 5662
imp 5653 5663
+ 1462 1330
+ 5665 233
s 5666
+ 5667 0
= 5668 20
imp 5669 95
all 5670
imp 5671 95
= 5668 8
imp 5673 95
all 5674
imp 5675 95
imp 109 5676
imp 5672 5677
all 5678
+ 1419 1478
s 5633
spec 126 5681 469
spec 5679 5680 5682
spec 5664 5633 5683
+ 5681 1
= 5685 5680
spec 5642 1 469
+ 5626 1
= 5688 0
+ 1350 2299
= 0 5635
= 5635 0
+ 303 535
+ 54 5693
+ 5694 2911
+ 5693 656
= 5696 2299
+ 296 549
+ 5698 2918
+ 296 2165
= 5699 5700
+ 54 5698
+ 5702 2924
+ 1350 5700
= 5703 5704
imp 5701 5705
imp 1511 5706
+ 353 564
+ 5708 2933
= 5709 8
+ 54 5708
+ 5711 2937
= 5712 1531
imp 5710 5713
imp 1511 5714
all 5715
+ 1330 740
+ 5717 2946
= 5718 8
+ 54 5717
+ 5720 2950
= 5721 243
imp 5719 5722
imp 1536 5723
all 5724
all 5725
+ 2721 3471
+ 5727 113
= 5728 8
+ 54 5727
+ 5730 1554
= 5731 243
imp 5729 5732
imp 1536 5733
all 5734
all 5735
all 5736
spec 1569 5693 1570
spec 5737 656 5738
spec 5726 287 5739
spec 5716 2299 5740
spec 5707 0 5741
mp 1511 5742 1576
+ 535 533
= 5744 537
+ 549 547
= 5746 2165
+ 2336 552
= 5748 2170
imp 5747 5749
imp 2155 5750
+ 564 562
= 5752 8
+ 2342 567
= 5754 1531
imp 5753 5755
imp 2155 5756
all 5757
+ 740 576
= 5759 8
+ 1350 740
+ 5761 579
= 5762 243
imp 5760 5763
imp 2177 5764
all 5765
all 5766
+ 1350 3471
+ 5768 777
= 5769 243
imp 3506 5770
imp 2177 5771
all 5772
all 5773
all 5774
spec 2210 535 2223
spec 5775 533 5776
spec 5767 287 5777
spec 5758 537 5778
spec 5751 8 5779
mp 2155 5780 1643
+ 620 619
= 5782 622
imp 532 5783
imp 618 5784
= 531 8
= 5782 555
imp 5786 5787
imp 618 5788
all 5789
= 5782 243
imp 5786 5791
imp 769 5792
all 5793
all 5794
spec 784 57 807
spec 5795 57 5796
spec 5790 57 5797
spec 5785 20 5798
mp 618 5799 651
mp 532 5800 615
mp 5745 5781 5801
mp 5697 5743 5802
= 1419 5694
+ 523 5698
= 1441 5805
+ 5805 0
= 5635 5807
imp 1656 5808
imp 5806 5809
= 1463 8
= 5649 11
imp 1662 5812
imp 5811 5813
all 5814
* 128 287
+ 5816 233
= 5817 8
+ 5817 20
= 5819 11
imp 213 5820
imp 5818 5821
all 5822
all 5823
spec 220 1419 469
spec 5824 1478 5825
spec 5815 5694 5826
spec 5810 2911 5827
+ 54 2402
+ 5829 3432
+ 2402 818
= 5831 5693
+ 296 718
+ 5833 3437
= 5834 5698
+ 54 5833
+ 5836 3441
= 5837 5702
imp 5835 5838
imp 758 5839
+ 353 728
+ 5841 3447
= 5842 8
+ 54 5841
+ 5844 3451
= 5845 932
imp 5843 5846
imp 758 5847
all 5848
+ 1330 1053
+ 5850 3458
= 5851 8
+ 54 5850
+ 5853 3462
= 5854 243
imp 5852 5855
imp 937 5856
all 5857
all 5858
+ 3840 1
+ 2721 5860
+ 5861 113
= 5862 8
+ 54 5861
+ 5864 777
= 5865 243
imp 5863 5866
imp 937 5867
all 5868
all 5869
all 5870
spec 961 2402 962
spec 5871 818 5872
spec 5859 1 5873
spec 5849 5693 5874
spec 5840 0 5875
mp 758 5876 813
= 1038 549
= 2375 2336
imp 5878 5879
imp 2155 5880
= 2380 1531
imp 1046 5882
imp 2155 5883
all 5884
+ 1053 740
= 5886 8
+ 2386 743
= 5888 243
imp 5887 5889
imp 2177 5890
all 5891
all 5892
+ 5860 113
= 5894 8
+ 1350 5860
+ 5896 777
= 5897 243
imp 5895 5898
imp 2177 5899
all 5900
all 5901
all 5902
spec 2210 709 2223
spec 5903 535 5904
spec 5893 287 5905
spec 5885 535 5906
spec 5881 8 5907
mp 2155 5908 1643
spec 1073 20 1093
mp 532 5910 615
mp 758 5911 813
mp 1033 5909 5912
mp 5832 5877 5913
= 1418 5829
+ 523 5833
= 1440 5916
+ 5916 0
= 1441 5918
imp 1103 5919
imp 5917 5920
= 1463 11
imp 4652 5922
imp 2413 5923
all 5924
= 5816 8
+ 5816 20
= 5927 11
imp 213 5928
imp 5926 5929
all 5930
all 5931
spec 220 1418 469
spec 5932 20 5933
spec 5925 5829 5934
spec 5921 3432 5935
= 1440 0
* 287 3433
* 287 863
= 5939 2402
* 287 3438
= 5941 5833
* 287 3442
= 5943 5836
imp 5942 5944
imp 1307 5945
* 287 3448
= 5947 8
* 287 3452
= 5949 932
imp 5948 5950
imp 1307 5951
all 5952
* 287 3459
= 5954 8
* 287 3463
= 5956 243
imp 5955 5957
imp 1316 5958
all 5959
all 5960
spec 1329 863 1341
spec 5961 1 5962
spec 5953 2402 5963
spec 5946 0 5964
mp 1307 5965 1346
= 2109 2058
imp 4089 5967
imp 1722 5968
= 2116 1531
imp 2115 5970
imp 1722 5971
all 5972
* 287 1056
= 5974 243
imp 4100 5975
imp 2002 5976
all 5977
all 5978
spec 2014 709 2015
spec 5979 287 5980
spec 5973 709 5981
spec 5969 8 5982
mp 1722 5983 1851
mp 2102 5984 4114
mp 5940 5966 5985
spec 2025 3433 2031
mp 1349 5987 1369
mp 3526 5988 3627
subst 1951 5938 5829 5986 5989
* 0 20
= 76 5991
spec 72 8 469
spec 5992 287 5993
subst 5937 303 5829 5990 5994
mp 5915 5936 5995
mp 3527 5996 3589
subst 2360 5830 5694 5914 5997
mp 5804 5828 5998
mp 3082 5999 4154
subst 5692 5695 5690 5803 6000
refl 5680
law 6002
subst 5691 5680 5690 6001 6003
+ 54 3977
+ 5690 6005
+ 2299 3977
= 6007 2299
+ 5700 3982
= 6009 5700
+ 54 3982
+ 5704 6011
= 6012 5704
imp 6010 6013
imp 2155 6014
+ 353 2178
+ 6016 3990
= 6017 8
+ 1350 6016
+ 54 3990
+ 6019 6020
= 6021 1531
imp 6018 6022
imp 2155 6023
all 6024
+ 1330 2191
+ 6026 3999
= 6027 8
+ 1350 6026
+ 54 3999
+ 6029 6030
= 6031 243
imp 6028 6032
imp 2177 6033
all 6034
all 6035
+ 3470 57
+ 2721 6037
+ 6038 113
= 6039 8
+ 1350 6038
+ 6041 777
= 6042 243
imp 6040 6043
imp 2177 6044
all 6045
all 6046
all 6047
spec 2210 2299 2223
spec 6048 3977 6049
spec 6036 287 6050
spec 6025 2299 6051
spec 6015 0 6052
mp 2155 6053 1643
+ 537 709
= 6055 537
+ 2165 718
= 6057 2165
+ 2170 930
= 6059 2170
imp 6058 6060
imp 2155 6061
+ 2178 728
= 6063 8
+ 2183 940
= 6065 1531
imp 6064 6066
imp 2155 6067
all 6068
+ 2191 1053
= 6070 8
+ 2194 4032
= 6072 243
imp 6071 6073
imp 2177 6074
all 6075
all 6076
+ 6037 113
= 6078 8
+ 1350 6037
+ 6080 777
= 6081 243
imp 6079 6082
imp 2177 6083
all 6084
all 6085
all 6086
spec 2210 537 2223
spec 6087 709 6088
spec 6077 287 6089
spec 6069 537 6090
spec 6062 8 6091
mp 2155 6092 1643
spec 1221 20 1241
mp 618 6094 651
mp 618 6095 651
mp 6056 6093 6096
mp 6008 6054 6097
= 1 6005
= 5681 5690
+ 303 5700
= 5626 6101
+ 6101 0
= 5688 6103
imp 998 6104
imp 6102 6105
= 5647 8
+ 5647 1
= 6108 11
imp 998 6109
imp 6107 6110
all 6111
= 5667 8
+ 5667 20
= 6114 11
imp 213 6115
imp 6113 6116
all 6117
all 6118
spec 220 5681 469
spec 6119 1 6120
spec 6112 5690 6121
spec 6106 6005 6122
= 5626 0
+ 57 5633
+ 57 5625
= 6126 0
+ 1350 5693
+ 3809 6128
+ 656 5693
= 6130 2299
+ 2918 5698
= 6132 5700
+ 1350 5698
+ 3817 6134
= 6135 5704
imp 6133 6136
imp 1511 6137
+ 2933 5708
= 6139 8
+ 1350 5708
+ 3825 6141
= 6142 1531
imp 6140 6143
imp 1511 6144
all 6145
+ 2946 5717
= 6147 8
+ 1350 5717
+ 3833 6149
= 6150 243
imp 6148 6151
imp 1536 6152
all 6153
all 6154
spec 4015 5693 4016
spec 6155 287 6156
spec 6146 2299 6157
spec 6138 0 6158
mp 1511 6159 1576
= 550 2165
= 2337 2170
imp 6161 6162
imp 1511 6163
= 2343 1531
imp 566 6165
imp 1511 6166
all 6167
+ 576 740
= 6169 8
+ 579 5761
= 6171 243
imp 6170 6172
imp 1536 6173
all 6174
all 6175
+ 3885 1554
= 6177 243
imp 3884 6178
imp 1536 6179
all 6180
all 6181
all 6182
spec 1569 533 1570
spec 6183 535 6184
spec 6176 287 6185
spec 6168 537 6186
spec 6164 8 6187
mp 1511 6188 1576
spec 625 20 648
mp 532 6190 615
mp 618 6191 651
mp 538 6189 6192
mp 6131 6160 6193
= 5633 6128
= 5625 0
= 6126 3934
imp 6196 6197
imp 3933 6198
= 5646 0
+ 57 5646
= 6201 11
imp 6200 6202
imp 663 6203
all 6204
spec 675 5633 676
spec 6205 3809 6206
spec 6199 6128 6207
mp 3931 6208 3954
+ 1350 2402
+ 6210 3432
+ 1350 5833
+ 6212 3441
= 6213 6134
imp 5835 6214
imp 2155 6215
+ 1350 5841
+ 6217 3451
= 6218 1531
imp 5843 6219
imp 2155 6220
all 6221
+ 1350 5850
+ 6223 3462
= 6224 243
imp 5852 6225
imp 2177 6226
all 6227
all 6228
+ 1350 5861
+ 6230 777
= 6231 243
imp 5863 6232
imp 2177 6233
all 6234
all 6235
all 6236
spec 2210 2402 2223
spec 6237 818 6238
spec 6229 287 6239
spec 6222 5693 6240
spec 6216 0 6241
mp 2155 6242 1643
mp 5832 6243 5913
= 5632 6210
+ 303 5833
= 5624 6246
+ 6246 0
= 5625 6248
imp 1103 6249
imp 6247 6250
= 5645 8
= 5646 11
imp 4652 6253
imp 6252 6254
all 6255
= 5665 8
+ 5665 20
= 6258 11
imp 213 6259
imp 6257 6260
all 6261
all 6262
spec 220 5632 469
spec 6263 20 6264
spec 6256 6210 6265
spec 6251 3432 6266
= 5624 0
+ 3978 5829
+ 3977 2402
= 6270 2402
+ 3982 5833
= 6272 5833
+ 3985 5836
= 6274 6212
imp 6273 6275
imp 2155 6276
+ 3990 5841
= 6278 8
+ 3993 5844
= 6280 1531
imp 6279 6281
imp 2155 6282
all 6283
+ 3999 5850
= 6285 8
+ 4002 5853
= 6287 243
imp 6286 6288
imp 2177 6289
all 6290
all 6291
+ 575 5860
+ 6293 113
= 6294 8
+ 1350 6293
+ 6296 777
= 6297 243
imp 6295 6298
imp 2177 6299
all 6300
all 6301
all 6302
spec 2210 3977 2223
spec 6303 2402 6304
spec 6292 287 6305
spec 6284 2402 6306
spec 6277 0 6307
mp 2155 6308 1643
+ 709 709
= 6310 709
+ 718 718
= 6312 718
+ 930 2058
= 6314 2058
imp 6313 6315
imp 1511 6316
+ 728 728
= 6318 8
+ 940 2064
= 6320 1531
imp 6319 6321
imp 1511 6322
all 6323
+ 1053 1053
= 6325 8
+ 4032 2386
= 6327 243
imp 6326 6328
imp 1536 6329
all 6330
all 6331
+ 54 5860
+ 6333 1554
= 6334 243
imp 5895 6335
imp 1536 6336
all 6337
all 6338
all 6339
spec 1569 709 1570
spec 6340 709 6341
spec 6332 287 6342
spec 6324 709 6343
spec 6317 8 6344
mp 1511 6345 1576
+ 759 759
= 6347 759
imp 758 6348
imp 758 6349
= 6347 932
imp 764 6351
imp 758 6352
all 6353
= 6347 243
imp 764 6355
imp 937 6356
all 6357
all 6358
+ 759 777
= 6360 243
imp 776 6361
imp 937 6362
all 6363
all 6364
all 6365
spec 961 1 962
spec 6366 1 6367
spec 6359 1 6368
spec 6354 1 6369
spec 6350 20 6370
mp 758 6371 813
mp 758 6372 813
mp 6311 6346 6373
mp 6271 6309 6374
= 303 5829
= 1426 3978
+ 303 3982
= 1418 6378
+ 6378 0
= 5624 6380
imp 1951 6381
imp 6379 6382
= 5645 11
imp 1955 6384
imp 2408 6385
all 6386
spec 2419 303 2420
spec 6387 3978 6388
spec 6383 5829 6389
subst 2424 1350 3978 4151 2426
mp 6377 6390 6391
mp 6376 6392 5990
subst 6268 6269 6210 6375 6393
mp 6245 6267 6394
mp 3527 6395 3589
subst 6196 6211 6128 6244 6396
mp 6195 6209 6397
subst 6127 6129 5690 6194 6398
spec 223 5633 469
subst 6124 6125 5690 6399 6400
mp 6100 6123 6401
= 1 3977
spec 1012 3977 1013
= 1 709
spec 1017 709 1018
= 1 691
imp 998 6407
spec 3797 1 3798
spec 6408 1 6409
mp 1015 6410 1021
mp 6405 6406 6411
mp 6403 6404 6412
mp 6099 6402 6413
subst 5689 6006 5690 6098 6414
subst 5689 5690 5680 6004 6415
mp 5686 5687 6416
intro 6417
mp 5644 5684 6418
+ 1441 0
= 6420 5624
imp 6421 95
all 6422
imp 6423 95
+ 1463 0
= 6425 5645
imp 6426 95
all 6427
imp 6428 95
+ 5645 8
= 5654 6430
imp 6431 95
all 6432
imp 6433 95
imp 302 6434
imp 6429 6435
+ 5817 0
= 6437 5665
imp 6438 95
all 6439
imp 6440 95
+ 5819 0
+ 5665 8
= 6442 6443
imp 6444 95
all 6445
imp 6446 95
imp 109 6447
imp 6441 6448
all 6449
* 233 287
+ 6451 232
+ 6452 0
= 6453 113
imp 6454 95
all 6455
imp 6456 95
+ 6452 20
+ 6458 0
= 6459 136
imp 6460 95
all 6461
imp 6462 95
imp 109 6463
imp 6457 6464
all 6465
all 6466
spec 145 1419 469
spec 6467 5632 6468
spec 6450 1478 6469
spec 6436 20 6470
+ 1440 0
= 6472 1418
imp 6473 95
all 6474
imp 6475 95
+ 1462 0
= 6477 1440
imp 6478 95
all 6479
imp 6480 95
= 129 8
imp 6482 95
all 6483
imp 6484 95
= 6425 2700
imp 6486 95
all 6487
imp 6488 95
imp 6485 6489
imp 6481 6490
+ 5816 0
= 6492 1462
imp 6493 95
all 6494
imp 6495 95
+ 5927 0
= 6497 2713
imp 6498 95
all 6499
imp 6500 95
imp 109 6501
imp 6496 6502
all 6503
+ 6451 0
= 6505 113
imp 6506 95
all 6507
imp 6508 95
+ 6451 20
+ 6510 0
= 6511 136
imp 6512 95
all 6513
imp 6514 95
imp 109 6515
imp 6509 6516
all 6517
all 6518
spec 145 1418 469
spec 6519 1426 6520
spec 6504 20 6521
spec 6491 303 6522
= 6477 75
imp 6524 95
all 6525
imp 6526 95
imp 2755 6527
imp 118 6528
+ 233 0
= 6530 113
imp 6531 95
all 6532
imp 6533 95
* 233 20
+ 6535 0
= 6536 149
imp 6537 95
all 6538
imp 6539 95
imp 109 6540
imp 6534 6541
all 6542
all 6543
spec 158 8 469
spec 6544 0 6545
spec 156 287 6546
spec 6529 287 6547
mp 109 6548 469
mp 2746 6549 2796
mp 6476 6523 6550
mp 337 6551 469
mp 6424 6471 6552
mp 2810 6553 469
mp 5640 6419 6554
mp 5631 5634 6555
intro 6556
mp 2811 2819 6557
intro 6558
intro 6559
gen 6560
gen 6561
gen 6562
mp 342 469 6563
= 319 214
imp 6565 95
all 6566
imp 6567 95
imp 6568 95
= 319 8
imp 6570 95
all 6571
imp 6572 95
imp 6573 95
imp 6574 376
spec 280 57 469
spec 6575 21 6576
+ 8 57
+ 6578 214
s 6579
+ 6580 0
= 6581 6579
imp 6582 95
all 6583
imp 6584 95
+ 2286 21
spec 173 6586 469
+ 20 136
+ 6588 286
+ 6589 0
= 6590 6579
imp 6591 95
all 6592
imp 6593 95
= 6581 6589
imp 6595 95
all 6596
imp 6597 95
+ 20 57
+ 6599 236
s 6600
+ 6601 0
+ 113 134
+ 6603 286
= 6602 6604
imp 6605 95
all 6606
imp 6607 95
+ 6604 0
= 6609 8
imp 6610 95
all 6611
imp 6612 95
= 6602 8
imp 6614 95
all 6615
imp 6616 95
imp 6613 6617
imp 6608 6618
+ 113 57
+ 6620 3095
s 6621
+ 6622 0
= 6623 20
imp 6624 95
all 6625
imp 6626 95
= 6623 8
imp 6628 95
all 6629
imp 6630 95
imp 109 6631
imp 6627 6632
all 6633
+ 34 286
s 6586
spec 126 6636 469
spec 6634 6635 6637
spec 6619 6586 6638
+ 6636 1
= 6640 6635
spec 6596 1 469
+ 6580 1
= 6643 0
+ 534 286
+ 515 6645
+ 61 6646
= 0 6589
= 6589 0
+ 61 3285
+ 6650 3780
+ 3285 3779
= 6652 6646
+ 3292 3815
+ 548 286
+ 534 6655
= 6654 6656
+ 61 3292
+ 6658 3819
+ 61 6656
= 6659 6660
imp 6657 6661
imp 618 6662
+ 3300 5157
= 6664 8
+ 61 3300
+ 6666 5161
= 6667 555
imp 6665 6668
imp 618 6669
all 6670
+ 3310 5168
= 6672 8
+ 61 3310
+ 6674 5172
= 6675 243
imp 6673 6676
imp 769 6677
all 6678
all 6679
+ 739 3471
+ 6681 113
= 6682 8
+ 61 6681
+ 6684 777
= 6685 243
imp 6683 6686
imp 769 6687
all 6688
all 6689
all 6690
spec 793 3285 806
spec 6691 3779 6692
spec 6680 57 6693
spec 6671 6646 6694
spec 6663 0 6695
mp 618 6696 651
+ 535 3778
= 6698 6645
+ 549 3814
= 6700 6655
+ 553 3864
+ 61 6655
= 6702 6703
imp 6701 6704
imp 618 6705
+ 564 4181
= 6707 8
+ 568 5209
= 6709 555
imp 6708 6710
imp 618 6711
all 6712
+ 740 4194
= 6714 8
+ 3365 5218
= 6716 243
imp 6715 6717
imp 769 6718
all 6719
all 6720
+ 61 3471
+ 6722 777
= 6723 243
imp 3506 6724
imp 769 6725
all 6726
all 6727
all 6728
spec 793 535 806
spec 6729 3778 6730
spec 6721 57 6731
spec 6713 6645 6732
spec 6706 8 6733
mp 618 6734 651
+ 1 286
= 6736 286
+ 620 3901
+ 61 286
= 6738 6739
imp 6737 6740
imp 618 6741
= 6736 8
= 6738 555
imp 6743 6744
imp 618 6745
all 6746
= 6738 243
imp 6743 6748
imp 769 6749
all 6750
all 6751
spec 784 286 807
spec 6752 57 6753
spec 6747 286 6754
spec 6742 20 6755
mp 618 6756 651
spec 6 286 469
mp 6737 6757 6758
mp 6699 6735 6759
mp 6653 6697 6760
= 34 6650
+ 515 3292
= 6588 6763
+ 6763 0
= 6589 6765
imp 3777 6766
imp 6764 6767
= 6603 8
= 6604 11
imp 3777 6770
imp 6769 6771
all 6772
+ 128 2870
= 6774 8
+ 6774 20
= 6776 11
imp 213 6777
imp 6775 6778
all 6779
all 6780
spec 220 34 469
spec 6781 286 6782
spec 6773 6650 6783
spec 6768 3780 6784
= 6588 0
+ 3433 4976
+ 863 818
= 6788 3285
+ 3438 3437
= 6790 3292
+ 3442 4982
= 6792 6658
imp 6791 6793
imp 532 6794
+ 3448 3447
= 6796 8
+ 3452 4989
= 6798 555
imp 6797 6799
imp 532 6800
all 6801
+ 3459 3458
= 6803 8
+ 3463 4997
= 6805 243
imp 6804 6806
imp 560 6807
all 6808
all 6809
+ 739 5860
+ 6811 113
= 6812 8
+ 54 6811
+ 6814 580
= 6815 243
imp 6813 6816
imp 560 6817
all 6818
all 6819
all 6820
spec 596 863 609
spec 6821 818 6822
spec 6810 57 6823
spec 6802 3285 6824
spec 6795 0 6825
mp 532 6826 615
= 1040 553
imp 5878 6828
imp 618 6829
= 1047 555
imp 1046 6831
imp 618 6832
all 6833
+ 1056 743
= 6835 243
imp 5887 6836
imp 769 6837
all 6838
all 6839
+ 61 5860
+ 6841 777
= 6842 243
imp 5895 6843
imp 769 6844
all 6845
all 6846
all 6847
spec 793 709 806
spec 6848 535 6849
spec 6840 57 6850
spec 6834 535 6851
spec 6830 8 6852
mp 618 6853 651
mp 1033 6854 5912
mp 6789 6827 6855
= 20 3591
+ 3591 0
= 6588 6858
imp 5036 6859
imp 6857 6860
= 6603 11
imp 5040 6862
imp 212 6863
all 6864
spec 829 28 830
spec 6865 3433 6866
spec 6861 4976 6867
mp 3526 6868 3627
mp 5035 6869 5125
subst 6786 6787 6650 6856 6870
mp 6762 6785 6871
mp 5278 6872 3959
subst 6649 6651 6647 6761 6873
refl 6635
law 6875
subst 6648 6635 6647 6874 6876
+ 6647 6005
+ 6646 3977
= 6879 6646
+ 6656 3982
= 6881 6656
+ 6660 6011
= 6883 6660
imp 6882 6884
imp 618 6885
+ 563 286
+ 548 6887
+ 6888 3990
= 6889 8
+ 61 6888
+ 6891 6020
= 6892 555
imp 6890 6893
imp 618 6894
all 6895
+ 739 286
+ 563 6897
+ 6898 3999
= 6899 8
+ 61 6898
+ 6901 6030
= 6902 243
imp 6900 6903
imp 769 6904
all 6905
all 6906
+ 3470 286
+ 739 6908
+ 6909 113
= 6910 8
+ 61 6909
+ 6912 777
= 6913 243
imp 6911 6914
imp 769 6915
all 6916
all 6917
all 6918
spec 793 6646 806
spec 6919 3977 6920
spec 6907 57 6921
spec 6896 6646 6922
spec 6886 0 6923
mp 618 6924 651
+ 6645 709
= 6926 6645
+ 6655 718
= 6928 6655
+ 6703 930
= 6930 6703
imp 6929 6931
imp 618 6932
+ 6887 728
= 6934 8
+ 61 6887
+ 6936 940
= 6937 555
imp 6935 6938
imp 618 6939
all 6940
+ 6897 1053
= 6942 8
+ 61 6897
+ 6944 4032
= 6945 243
imp 6943 6946
imp 769 6947
all 6948
all 6949
+ 6908 113
= 6951 8
+ 61 6908
+ 6953 777
= 6954 243
imp 6952 6955
imp 769 6956
all 6957
all 6958
all 6959
spec 793 6645 806
spec 6960 709 6961
spec 6950 57 6962
spec 6941 6645 6963
spec 6933 8 6964
mp 618 6965 651
+ 6739 759
= 6967 6739
imp 5243 6968
imp 618 6969
= 6967 555
imp 5248 6971
imp 618 6972
all 6973
= 6967 243
imp 5248 6975
imp 769 6976
all 6977
all 6978
+ 6739 777
= 6980 243
imp 5259 6981
imp 769 6982
all 6983
all 6984
all 6985
spec 793 286 806
spec 6986 1 6987
spec 6979 57 6988
spec 6974 286 6989
spec 6970 20 6990
mp 618 6991 651
mp 5243 6992 5273
mp 6927 6966 6993
mp 6880 6925 6994
= 6636 6647
+ 515 6656
= 6580 6997
+ 6997 0
= 6643 6999
imp 998 7000
imp 6998 7001
= 6601 8
+ 6601 1
= 7004 11
imp 998 7005
imp 7003 7006
all 7007
= 6622 8
+ 6622 20
= 7010 11
imp 213 7011
imp 7009 7012
all 7013
all 7014
spec 220 6636 469
spec 7015 1 7016
spec 7008 6647 7017
spec 7002 6005 7018
= 6580 0
+ 57 6586
+ 57 6579
= 7022 0
+ 515 537
+ 61 7024
+ 3809 7025
+ 656 7024
= 7027 6646
+ 534 2165
+ 2918 7029
= 7030 6656
+ 61 7029
+ 3817 7032
= 7033 6660
imp 7031 7034
imp 532 7035
+ 548 2178
+ 2933 7037
= 7038 8
+ 61 7037
+ 3825 7040
= 7041 555
imp 7039 7042
imp 532 7043
all 7044
+ 563 2191
+ 2946 7046
= 7047 8
+ 61 7046
+ 3833 7049
= 7050 243
imp 7048 7051
imp 560 7052
all 7053
all 7054
+ 3845 580
= 7056 243
imp 3844 7057
imp 560 7058
all 7059
all 7060
all 7061
spec 596 656 609
spec 7062 7024 7063
spec 7055 57 7064
spec 7045 6646 7065
spec 7036 0 7066
mp 532 7067 615
+ 533 537
= 7069 6645
+ 547 2165
= 7071 6655
+ 61 2165
+ 552 7073
= 7074 6703
imp 7072 7075
imp 532 7076
+ 562 2178
= 7078 8
+ 61 2178
+ 567 7080
= 7081 555
imp 7079 7082
imp 532 7083
all 7084
+ 576 2191
= 7086 8
+ 61 2191
+ 579 7088
= 7089 243
imp 7087 7090
imp 560 7091
all 7092
all 7093
+ 3885 580
= 7095 243
imp 3884 7096
imp 560 7097
all 7098
all 7099
all 7100
spec 596 533 609
spec 7101 537 7102
spec 7094 57 7103
spec 7085 6645 7104
spec 7077 8 7105
mp 532 7106 615
+ 619 622
= 7108 6739
imp 3899 7109
imp 532 7110
= 7108 555
imp 3905 7112
imp 532 7113
all 7114
= 7108 243
imp 3905 7116
imp 560 7117
all 7118
all 7119
spec 644 57 645
spec 7120 57 7121
spec 7115 286 7122
spec 7111 20 7123
mp 532 7124 615
mp 3899 7125 3927
mp 7070 7107 7126
mp 7028 7068 7127
= 6586 7025
= 6579 0
= 7022 3934
imp 7130 7131
imp 3933 7132
= 6600 0
+ 57 6600
= 7135 11
imp 7134 7136
imp 663 7137
all 7138
spec 675 6586 676
spec 7139 3809 7140
spec 7133 7025 7141
mp 3931 7142 3954
+ 61 656
+ 7144 3286
+ 656 3285
= 7146 7024
+ 2918 3292
= 7148 7029
+ 61 2918
+ 7150 3295
= 7151 7032
imp 7149 7152
imp 618 7153
+ 2933 3300
= 7155 8
+ 61 2933
+ 7157 3303
= 7158 555
imp 7156 7159
imp 618 7160
all 7161
+ 2946 3310
= 7163 8
+ 61 2946
+ 7165 3313
= 7166 243
imp 7164 7167
imp 769 7168
all 7169
all 7170
+ 61 3842
+ 7172 777
= 7173 243
imp 3844 7174
imp 769 7175
all 7176
all 7177
all 7178
spec 793 656 806
spec 7179 3285 7180
spec 7171 57 7181
spec 7162 7024 7182
spec 7154 0 7183
mp 618 7184 651
= 554 7073
imp 6161 7186
imp 532 7187
= 569 555
imp 566 7189
imp 532 7190
all 7191
+ 579 3365
= 7193 243
imp 6170 7194
imp 560 7195
all 7196
all 7197
spec 7101 535 7102
spec 7198 57 7199
spec 7192 537 7200
spec 7188 8 7201
mp 532 7202 615
mp 538 7203 6192
mp 7147 7185 7204
= 2286 7144
+ 515 2918
= 6578 7207
+ 7207 0
= 6579 7209
imp 664 7210
imp 7208 7211
= 6599 8
= 6600 11
imp 3414 7214
imp 7213 7215
all 7216
= 6620 8
+ 6620 20
= 7219 11
imp 213 7220
imp 7218 7221
all 7222
all 7223
spec 220 2286 469
spec 7224 21 7225
spec 7217 7144 7226
spec 7212 3286 7227
= 6578 0
+ 4056 3809
+ 3977 656
= 7231 656
+ 3982 2918
= 7233 2918
+ 4062 3817
= 7235 7150
imp 7234 7236
imp 618 7237
+ 3990 2933
= 7239 8
+ 4069 3825
= 7241 555
imp 7240 7242
imp 618 7243
all 7244
+ 3999 2946
= 7246 8
+ 4077 3833
= 7248 243
imp 7247 7249
imp 769 7250
all 7251
all 7252
+ 61 6293
+ 7254 777
= 7255 243
imp 6295 7256
imp 769 7257
all 7258
all 7259
all 7260
spec 793 3977 806
spec 7261 656 7262
spec 7253 57 7263
spec 7245 656 7264
spec 7238 0 7265
mp 618 7266 651
+ 709 533
= 7268 533
+ 718 547
= 7270 547
+ 930 552
= 7272 552
imp 7271 7273
imp 758 7274
+ 728 562
= 7276 8
+ 940 567
= 7278 932
imp 7277 7279
imp 758 7280
all 7281
+ 1053 576
= 7283 8
+ 4032 579
= 7285 243
imp 7284 7286
imp 937 7287
all 7288
all 7289
+ 6333 777
= 7291 243
imp 5895 7292
imp 937 7293
all 7294
all 7295
all 7296
spec 961 709 962
spec 7297 533 7298
spec 7290 1 7299
spec 7282 533 7300
spec 7275 8 7301
mp 758 7302 813
+ 759 619
= 7304 619
imp 532 7305
imp 758 7306
= 7304 932
imp 5786 7308
imp 758 7309
all 7310
= 7304 243
imp 5786 7312
imp 937 7313
all 7314
all 7315
spec 6366 57 6367
spec 7316 1 7317
spec 7311 57 7318
spec 7307 20 7319
mp 758 7320 813
mp 532 7321 615
mp 7269 7303 7322
mp 7232 7267 7323
= 8 4120
+ 4120 0
= 6578 7326
imp 681 7327
imp 7325 7328
= 6599 11
imp 681 7330
imp 40 7331
all 7332
spec 219 57 1108
spec 7333 4056 7334
spec 7329 3809 7335
mp 4117 7336 4149
mp 3931 7337 3954
subst 7229 7230 7144 7324 7338
mp 7206 7228 7339
mp 3408 7340 3629
subst 7130 7145 7025 7205 7341
mp 7129 7143 7342
subst 7023 7026 6647 7128 7343
spec 223 6586 469
subst 7020 7021 6647 7344 7345
mp 6996 7019 7346
mp 6099 7347 6413
subst 6644 6878 6647 6995 7348
subst 6644 6647 6635 6877 7349
mp 6641 6642 7350
intro 7351
mp 6598 6639 7352
+ 6588 0
= 7354 6578
imp 7355 95
all 7356
imp 7357 95
+ 6603 0
= 7359 6599
imp 7360 95
all 7361
imp 7362 95
+ 6599 8
= 6609 7364
imp 7365 95
all 7366
imp 7367 95
imp 6573 7368
imp 7363 7369
+ 6774 0
= 7371 6620
imp 7372 95
all 7373
imp 7374 95
+ 6776 0
+ 6620 8
= 7376 7377
imp 7378 95
all 7379
imp 7380 95
imp 109 7381
imp 7375 7382
all 7383
+ 232 128
+ 233 7385
+ 7386 0
= 7387 113
imp 7388 95
all 7389
imp 7390 95
+ 7386 20
+ 7392 0
= 7393 136
imp 7394 95
all 7395
imp 7396 95
imp 109 7397
imp 7391 7398
all 7399
all 7400
spec 145 34 469
spec 7401 2286 7402
spec 7384 286 7403
spec 7370 21 7404
= 135 8
imp 7406 95
all 7407
imp 7408 95
= 7359 21
imp 7410 95
all 7411
imp 7412 95
imp 7409 7413
imp 118 7414
+ 3539 0
= 7416 136
imp 7417 95
all 7418
imp 7419 95
imp 109 7420
imp 6534 7421
all 7422
all 7423
spec 145 8 469
spec 7424 0 7425
spec 143 28 7426
spec 7415 57 7427
mp 109 7428 469
mp 347 7429 469
mp 7358 7405 7430
mp 6568 7431 469
mp 6594 7353 7432
mp 6585 6587 7433
intro 7434
mp 6569 6577 7435
intro 7436
intro 7437
gen 7438
gen 7439
gen 7440
mp 352 469 7441
imp 2751 95
= 2762 8
imp 7444 95
all 7445
imp 7446 95
imp 7447 95
= 11 1330
imp 7449 95
all 7450
imp 7451 95
imp 7448 7452
spec 280 296 469
spec 7453 8 7454
+ 8 353
+ 7456 20
s 7457
+ 7458 0
= 7459 7457
imp 7460 95
all 7461
imp 7462 95
+ 0 296
+ 7464 8
spec 173 7465 469
+ 21 1444
+ 7467 0
= 7468 7457
imp 7469 95
all 7470
imp 7471 95
= 7459 7467
imp 7473 95
all 7474
imp 7475 95
+ 20 1330
+ 7477 113
s 7478
+ 7479 0
+ 214 1667
= 7480 7481
imp 7482 95
all 7483
imp 7484 95
+ 7481 0
= 7486 8
imp 7487 95
all 7488
imp 7489 95
= 7480 8
imp 7491 95
all 7492
imp 7493 95
imp 7490 7494
imp 7485 7495
+ 113 2721
+ 7497 128
s 7498
+ 7499 0
= 7500 20
imp 7501 95
all 7502
imp 7503 95
= 7500 8
imp 7505 95
all 7506
imp 7507 95
imp 109 7508
imp 7504 7509
all 7510
+ 11 297
s 7465
spec 126 7513 469
spec 7511 7512 7514
spec 7496 7465 7515
+ 7513 1
= 7517 7512
spec 7474 1 469
+ 7458 1
= 7520 0
+ 515 1689
+ 61 7522
= 0 7467
= 7467 0
+ 61 863
+ 523 1689
+ 54 7527
+ 7526 7528
+ 863 7527
= 7530 7522
+ 225 1697
+ 3438 7532
+ 534 1697
= 7533 7534
+ 61 3438
+ 54 7532
+ 7536 7537
+ 61 7534
= 7538 7539
imp 7535 7540
imp 618 7541
+ 546 1706
+ 3448 7543
= 7544 8
+ 61 3448
+ 54 7543
+ 7546 7547
= 7548 555
imp 7545 7549
imp 618 7550
all 7551
+ 2721 57
+ 561 7553
+ 3459 7554
= 7555 8
+ 61 3459
+ 54 7554
+ 7557 7558
= 7559 243
imp 7556 7560
imp 769 7561
all 7562
all 7563
+ 61 6811
+ 7565 777
= 7566 243
imp 6813 7567
imp 769 7568
all 7569
all 7570
all 7571
spec 793 863 806
spec 7572 7527 7573
spec 7564 57 7574
spec 7552 7522 7575
spec 7542 0 7576
mp 618 7577 651
+ 709 1689
= 7579 1689
+ 718 1697
= 7581 1697
+ 722 1700
+ 61 1697
= 7583 7584
imp 7582 7585
imp 618 7586
+ 728 1706
= 7588 8
+ 732 1709
= 7590 555
imp 7589 7591
imp 618 7592
all 7593
+ 1053 7553
= 7595 8
+ 54 7553
+ 1056 7597
= 7598 243
imp 7596 7599
imp 769 7600
all 7601
all 7602
spec 6848 1689 6849
spec 7603 57 7604
spec 7594 1689 7605
spec 7587 8 7606
mp 618 7607 651
+ 759 1725
= 7609 1725
imp 532 7610
imp 1511 7611
= 7609 1531
imp 5786 7613
imp 1511 7614
all 7615
= 7609 243
imp 5786 7617
imp 1536 7618
all 7619
all 7620
+ 759 1554
= 7622 243
imp 776 7623
imp 1536 7624
all 7625
all 7626
all 7627
spec 1569 1 1570
spec 7628 57 7629
spec 7621 287 7630
spec 7616 57 7631
spec 7612 20 7632
mp 1511 7633 1576
mp 532 7634 615
mp 7580 7608 7635
mp 7531 7578 7636
= 297 7528
= 11 7526
+ 515 3438
= 21 7640
+ 7640 0
= 7467 7642
imp 1871 7643
imp 7641 7644
= 214 8
= 1667 0
= 7481 11
imp 7647 7648
imp 7646 7649
all 7650
+ 236 20
= 7652 11
imp 213 7653
imp 237 7654
all 7655
all 7656
spec 220 11 469
spec 7657 297 7658
spec 7651 7526 7659
spec 7645 7528 7660
+ 3433 4056
+ 863 3977
= 7663 863
+ 3438 3982
= 7665 3438
+ 3442 4062
= 7667 7536
imp 7666 7668
imp 532 7669
+ 3448 3990
= 7671 8
+ 3452 4069
= 7673 555
imp 7672 7674
imp 532 7675
all 7676
+ 3459 3999
= 7678 8
+ 3463 4077
= 7680 243
imp 7679 7681
imp 560 7682
all 7683
all 7684
spec 6821 3977 6822
spec 7685 57 7686
spec 7677 863 7687
spec 7670 0 7688
mp 532 7689 615
+ 722 930
= 7691 722
imp 6313 7692
imp 618 7693
+ 732 940
= 7695 555
imp 6319 7696
imp 618 7697
all 7698
+ 1056 4032
= 7700 243
imp 6326 7701
imp 769 7702
all 7703
all 7704
spec 6848 709 6849
spec 7705 57 7706
spec 7699 709 7707
spec 7694 8 7708
mp 618 7709 651
mp 6311 7710 6373
mp 7664 7690 7711
= 21 6858
imp 105 7713
imp 6857 7714
spec 218 3433 831
spec 7715 4056 7716
mp 3526 7717 3627
mp 4117 7718 4149
subst 658 7662 7526 7712 7719
mp 7639 7661 7720
= 1956 0
+ 54 4672
+ 3809 7723
+ 656 4672
= 7725 7527
+ 2918 4679
= 7727 7532
+ 54 4679
+ 3817 7729
= 7730 7537
imp 7728 7731
imp 758 7732
+ 2933 4690
= 7734 8
+ 54 4690
+ 3825 7736
= 7737 932
imp 7735 7738
imp 758 7739
all 7740
+ 2946 4703
= 7742 8
+ 54 4703
+ 3833 7744
= 7745 243
imp 7743 7746
imp 937 7747
all 7748
all 7749
spec 3852 4672 3853
spec 7750 1 7751
spec 7741 7527 7752
spec 7733 0 7753
mp 758 7754 813
= 1898 1697
= 1901 1700
imp 7756 7757
imp 758 7758
= 1910 932
imp 1908 7760
imp 758 7761
all 7762
+ 576 4702
= 7764 8
+ 579 4752
= 7766 243
imp 7765 7767
imp 937 7768
all 7769
all 7770
spec 3892 1889 3893
spec 7771 1 7772
spec 7763 1689 7773
spec 7759 8 7774
mp 758 7775 813
spec 1925 20 1945
mp 1511 7777 1576
mp 618 7778 651
mp 1891 7776 7779
mp 7726 7755 7780
= 296 7723
= 1956 3934
imp 1955 7783
imp 3933 7784
= 1330 0
+ 57 1330
= 7787 11
imp 7786 7788
imp 663 7789
all 7790
spec 675 296 676
spec 7791 3809 7792
spec 7785 7723 7793
mp 3931 7794 3954
* 287 3432
* 287 3441
= 7797 7729
imp 4981 7798
imp 1307 7799
* 287 3451
= 7801 932
imp 4988 7802
imp 1307 7803
all 7804
* 287 3462
= 7806 243
imp 4996 7807
imp 1316 7808
all 7809
all 7810
spec 1329 818 1341
spec 7811 1 7812
spec 7805 4672 7813
spec 7800 0 7814
mp 1307 7815 1346
mp 4979 7816 5033
= 353 1350
imp 1103 7818
imp 1349 7819
= 1330 65
imp 4652 7821
imp 1354 7822
all 7823
spec 1363 20 1364
spec 7824 287 7825
spec 7820 3432 7826
mp 1349 7827 1369
mp 3527 7828 3589
subst 1955 7796 7723 7817 7829
mp 7782 7795 7830
subst 7722 7724 7528 7781 7831
spec 223 296 469
subst 1871 1882 7528 7832 7833
mp 7638 7721 7834
subst 7525 7529 7523 7637 7835
refl 7512
law 7837
subst 7524 7512 7523 7836 7838
+ 7523 6005
+ 7522 3977
= 7841 7522
+ 7534 3982
= 7843 7534
+ 7539 6011
= 7845 7539
imp 7844 7846
imp 618 7847
+ 548 1706
+ 7849 3990
= 7850 8
+ 61 7849
+ 7852 6020
= 7853 555
imp 7851 7854
imp 618 7855
all 7856
+ 563 7553
+ 7858 3999
= 7859 8
+ 61 7858
+ 7861 6030
= 7862 243
imp 7860 7863
imp 769 7864
all 7865
all 7866
+ 4540 57
+ 739 7868
+ 7869 113
= 7870 8
+ 61 7869
+ 7872 777
= 7873 243
imp 7871 7874
imp 769 7875
all 7876
all 7877
all 7878
spec 793 7522 806
spec 7879 3977 7880
spec 7867 57 7881
spec 7857 7522 7882
spec 7848 0 7883
mp 618 7884 651
+ 1689 709
= 7886 1689
+ 1697 718
= 7888 1697
+ 7584 930
= 7890 7584
imp 7889 7891
imp 618 7892
+ 1706 728
= 7894 8
+ 61 1706
+ 7896 940
= 7897 555
imp 7895 7898
imp 618 7899
all 7900
+ 7553 1053
= 7902 8
+ 61 7553
+ 7904 4032
= 7905 243
imp 7903 7906
imp 769 7907
all 7908
all 7909
+ 7868 113
= 7911 8
+ 61 7868
+ 7913 777
= 7914 243
imp 7912 7915
imp 769 7916
all 7917
all 7918
all 7919
spec 793 1689 806
spec 7920 709 7921
spec 7910 57 7922
spec 7901 1689 7923
spec 7893 8 7924
mp 618 7925 651
+ 1725 759
= 7927 1725
imp 618 7928
imp 2155 7929
= 7927 1531
imp 626 7931
imp 2155 7932
all 7933
= 7927 243
imp 626 7935
imp 2177 7936
all 7937
all 7938
+ 1725 777
= 7940 243
imp 637 7941
imp 2177 7942
all 7943
all 7944
all 7945
spec 2210 57 2223
spec 7946 1 7947
spec 7939 287 7948
spec 7934 57 7949
spec 7930 20 7950
mp 2155 7951 1643
mp 618 7952 651
mp 7887 7926 7953
mp 7842 7885 7954
= 7513 7523
+ 515 7534
= 7458 7957
+ 7957 0
= 7520 7959
imp 998 7960
imp 7958 7961
= 7479 8
+ 7479 1
= 7964 11
imp 998 7965
imp 7963 7966
all 7967
= 7499 8
+ 7499 20
= 7970 11
imp 213 7971
imp 7969 7972
all 7973
all 7974
spec 220 7513 469
spec 7975 1 7976
spec 7968 7523 7977
spec 7962 6005 7978
= 7458 0
+ 57 7465
+ 57 7457
= 7982 0
+ 515 1889
+ 61 7984
+ 3809 7985
+ 656 7984
= 7987 7522
+ 534 1897
+ 2918 7989
= 7990 7534
+ 61 7989
+ 3817 7992
= 7993 7539
imp 7991 7994
imp 532 7995
+ 548 1906
+ 2933 7997
= 7998 8
+ 61 7997
+ 3825 8000
= 8001 555
imp 7999 8002
imp 532 8003
all 8004
+ 563 4702
+ 2946 8006
= 8007 8
+ 61 8006
+ 3833 8009
= 8010 243
imp 8008 8011
imp 560 8012
all 8013
all 8014
spec 7062 7984 7063
spec 8015 57 8016
spec 8005 7522 8017
spec 7996 0 8018
mp 532 8019 615
+ 61 1897
+ 552 8021
= 8022 7584
imp 7756 8023
imp 532 8024
+ 61 1906
+ 567 8026
= 8027 555
imp 1908 8028
imp 532 8029
all 8030
+ 61 4702
+ 579 8032
= 8033 243
imp 7765 8034
imp 560 8035
all 8036
all 8037
spec 7101 1889 7102
spec 8038 57 8039
spec 8031 1689 8040
spec 8025 8 8041
mp 532 8042 615
mp 1891 8043 7779
mp 7988 8020 8044
= 7465 7985
= 7457 0
= 7982 3934
imp 8047 8048
imp 3933 8049
= 7478 0
+ 57 7478
= 8052 11
imp 8051 8053
imp 663 8054
all 8055
spec 675 7465 676
spec 8056 3809 8057
spec 8050 7985 8058
mp 3931 8059 3954
+ 61 4672
+ 8061 3433
+ 4672 863
= 8063 7984
+ 4679 3438
= 8065 7989
+ 61 4679
+ 8067 3442
= 8068 7992
imp 8066 8069
imp 618 8070
+ 4690 3448
= 8072 8
+ 61 4690
+ 8074 3452
= 8075 555
imp 8073 8076
imp 618 8077
all 8078
+ 4703 3459
= 8080 8
+ 61 4703
+ 8082 3463
= 8083 243
imp 8081 8084
imp 769 8085
all 8086
all 8087
+ 4540 1
+ 575 8089
+ 8090 113
= 8091 8
+ 61 8090
+ 8093 777
= 8094 243
imp 8092 8095
imp 769 8096
all 8097
all 8098
all 8099
spec 793 4672 806
spec 8100 863 8101
spec 8088 57 8102
spec 8079 7984 8103
spec 8071 0 8104
mp 618 8105 651
+ 1889 709
= 8107 1889
+ 1897 718
= 8109 1897
+ 1900 722
= 8111 8021
imp 8110 8112
imp 532 8113
+ 1906 728
= 8115 8
+ 1909 732
= 8117 555
imp 8116 8118
imp 532 8119
all 8120
+ 4702 1053
= 8122 8
+ 4752 1056
= 8124 243
imp 8123 8125
imp 560 8126
all 8127
all 8128
+ 8089 113
= 8130 8
+ 54 8089
+ 8132 580
= 8133 243
imp 8131 8134
imp 560 8135
all 8136
all 8137
all 8138
spec 596 1889 609
spec 8139 709 8140
spec 8129 57 8141
spec 8121 1889 8142
spec 8114 8 8143
mp 532 8144 615
+ 1921 759
= 8146 1921
imp 758 8147
imp 2155 8148
= 8146 1531
imp 764 8150
imp 2155 8151
all 8152
= 8146 243
imp 764 8154
imp 2177 8155
all 8156
all 8157
+ 1921 777
= 8159 243
imp 776 8160
imp 2177 8161
all 8162
all 8163
all 8164
spec 2210 1 2223
spec 8165 1 8166
spec 8158 287 8167
spec 8153 1 8168
spec 8149 20 8169
mp 2155 8170 1643
mp 758 8171 813
mp 8108 8145 8172
mp 8064 8106 8173
= 7464 8061
+ 515 4679
= 7456 8176
+ 8176 0
= 7457 8178
imp 213 8179
imp 8177 8180
= 7477 8
= 7478 11
imp 1103 8183
imp 8182 8184
all 8185
= 7497 8
+ 7497 20
= 8188 11
imp 213 8189
imp 8187 8190
all 8191
all 8192
spec 220 7464 469
spec 8193 8 8194
spec 8186 8061 8195
spec 8181 3433 8196
= 7456 0
+ 4056 7723
+ 3977 4672
= 8200 4672
+ 3982 4679
= 8202 4679
+ 4062 7729
= 8204 8067
imp 8203 8205
imp 618 8206
+ 3990 4690
= 8208 8
+ 4069 7736
= 8210 555
imp 8209 8211
imp 618 8212
all 8213
+ 3999 4703
= 8215 8
+ 4077 7744
= 8217 243
imp 8216 8218
imp 769 8219
all 8220
all 8221
spec 7261 4672 7262
spec 8222 57 8223
spec 8214 4672 8224
spec 8207 0 8225
mp 618 8226 651
+ 709 1889
= 8228 1889
+ 718 1897
= 8230 1897
+ 930 1900
= 8232 1900
imp 8231 8233
imp 758 8234
+ 728 1906
= 8236 8
+ 940 1909
= 8238 932
imp 8237 8239
imp 758 8240
all 8241
+ 1053 4702
= 8243 8
+ 4032 4752
= 8245 243
imp 8244 8246
imp 937 8247
all 8248
all 8249
spec 7297 1889 7298
spec 8250 1 8251
spec 8242 1889 8252
spec 8235 8 8253
mp 758 8254 813
+ 759 1921
= 8256 1921
imp 758 8257
imp 1511 8258
= 8256 1531
imp 764 8260
imp 1511 8261
all 8262
= 8256 243
imp 764 8264
imp 1536 8265
all 8266
all 8267
spec 7628 1 7629
spec 8268 287 8269
spec 8263 1 8270
spec 8259 20 8271
mp 1511 8272 1576
mp 758 8273 813
mp 8229 8255 8274
mp 8201 8227 8275
= 7456 7326
imp 1955 8277
imp 7325 8278
= 7477 11
imp 7786 8280
imp 40 8281
all 8282
spec 219 296 1108
spec 8283 4056 8284
spec 8279 7723 8285
mp 4117 8286 4149
mp 7782 8287 7830
subst 8198 8199 8061 8276 8288
mp 8175 8197 8289
mp 3526 8290 3627
subst 8047 8062 7985 8174 8291
mp 8046 8060 8292
subst 7983 7986 7523 8045 8293
spec 223 7465 469
subst 7980 7981 7523 8294 8295
mp 7956 7979 8296
mp 6099 8297 6413
subst 7521 7840 7523 7955 8298
subst 7521 7523 7512 7839 8299
mp 7518 7519 8300
intro 8301
mp 7476 7516 8302
= 22 7456
imp 8304 95
all 8305
imp 8306 95
= 314 7477
imp 8308 95
all 8309
imp 8310 95
+ 7477 8
= 7486 8312
imp 8313 95
all 8314
imp 8315 95
imp 7447 8316
imp 8311 8317
= 5516 7497
imp 8319 95
all 8320
imp 8321 95
+ 7652 0
+ 7497 8
= 8323 8324
imp 8325 95
all 8326
imp 8327 95
imp 109 8328
imp 8322 8329
all 8330
= 5531 113
imp 8332 95
all 8333
imp 8334 95
+ 3095 20
+ 8336 0
= 8337 136
imp 8338 95
all 8339
imp 8340 95
imp 109 8341
imp 8335 8342
all 8343
all 8344
spec 145 11 469
spec 8345 7464 8346
spec 8331 297 8347
spec 8318 8 8348
= 314 21
imp 8350 95
all 8351
imp 8352 95
imp 109 8353
imp 118 8354
spec 143 0 7426
spec 8355 296 8356
mp 109 8357 469
mp 357 8358 469
mp 8307 8349 8359
mp 2751 8360 469
mp 7472 8303 8361
mp 7463 7466 8362
intro 8363
mp 7443 7455 8364
intro 8365
intro 8366
gen 8367
gen 8368
gen 8369
mp 366 469 8370
spec 6575 0 6576
s 1137
+ 8373 0
= 8374 1137
imp 8375 95
all 8376
imp 8377 95
spec 173 222 469
+ 367 286
+ 8380 0
= 8381 1137
imp 8382 95
all 8383
imp 8384 95
= 8374 8380
imp 8386 95
all 8387
imp 8388 95
s 670
+ 8390 0
+ 3560 286
= 8391 8392
imp 8393 95
all 8394
imp 8395 95
+ 8392 0
= 8397 8
imp 8398 95
all 8399
imp 8400 95
= 8391 8
imp 8402 95
all 8403
imp 8404 95
imp 8401 8405
imp 8396 8406
s 636
+ 8408 0
= 8409 20
imp 8410 95
all 8411
imp 8412 95
= 8409 8
imp 8414 95
all 8415
imp 8416 95
imp 109 8417
imp 8413 8418
all 8419
+ 2 286
s 222
spec 126 8422 469
spec 8420 8421 8423
spec 8407 222 8424
+ 8422 1
= 8426 8421
spec 8387 1 469
+ 8373 1
= 8429 0
= 0 8380
= 8380 0
spec 6742 0 6755
mp 618 8433 651
mp 6737 8434 6758
= 286 3901
= 2 620
= 367 526
= 8380 1294
imp 3777 8439
imp 8438 8440
= 3560 8
= 8392 11
imp 3777 8443
imp 8442 8444
all 8445
+ 113 1
= 8447 8
+ 8447 20
= 8449 11
imp 213 8450
imp 8448 8451
all 8452
all 8453
spec 220 2 469
spec 8454 286 8455
spec 8446 620 8456
spec 8441 3901 8457
= 367 0
= 367 1294
imp 998 8460
imp 1292 8461
= 3560 11
imp 998 8463
imp 40 8464
all 8465
spec 219 1 1108
spec 8466 620 8467
spec 8462 759 8468
mp 1193 8469 1212
mp 1245 8470 1372
subst 8459 760 620 1290 8471
mp 8437 8458 8472
spec 3904 0 3917
mp 758 8474 813
mp 3899 8475 3927
= 3807 1195
imp 681 8477
imp 680 8478
spec 3941 619 3942
spec 8479 619 8480
mp 1194 8481 1203
mp 1194 8482 1203
subst 3808 3900 3901 8476 8483
subst 3777 3807 3901 8484 3958
mp 8436 8473 8485
subst 8432 6738 6739 8435 8486
refl 8421
law 8488
subst 8431 8421 6739 8487 8489
spec 6970 0 6990
mp 618 8491 651
mp 5243 8492 5273
= 8422 6739
+ 515 286
= 8373 8495
+ 8495 0
= 8429 8497
imp 998 8498
imp 8496 8499
= 8390 8
+ 8390 1
= 8502 11
imp 998 8503
imp 8501 8504
all 8505
= 8408 8
+ 8408 20
= 8508 11
imp 213 8509
imp 8507 8510
all 8511
all 8512
spec 220 8422 469
spec 8513 1 8514
spec 8506 6739 8515
spec 8500 759 8516
= 8373 0
+ 57 222
+ 57 1137
= 8520 0
spec 7111 0 7123
mp 532 8522 615
mp 3899 8523 3927
= 222 622
= 8520 1195
imp 1189 8526
imp 680 8527
= 670 0
+ 57 670
= 8530 11
imp 8529 8531
imp 663 8532
all 8533
spec 675 222 676
spec 8534 619 8535
spec 8528 622 8536
mp 1194 8537 1203
mp 8525 8538 1214
subst 8521 7108 6739 8524 8539
spec 223 222 469
subst 8518 8519 6739 8540 8541
mp 8494 8517 8542
mp 1245 8543 1372
subst 8430 6967 6739 8493 8544
subst 8430 6739 8421 8490 8545
mp 8427 8428 8546
intro 8547
mp 8389 8425 8548
+ 3560 0
= 8550 57
imp 8551 95
all 8552
imp 8553 95
= 8397 1137
imp 8555 95
all 8556
imp 8557 95
imp 6573 8558
imp 8554 8559
+ 8447 0
= 8561 57
imp 8562 95
all 8563
imp 8564 95
+ 8449 0
= 8566 1137
imp 8567 95
all 8568
imp 8569 95
imp 109 8570
imp 8565 8571
all 8572
+ 128 1
+ 8574 0
= 8575 113
imp 8576 95
all 8577
imp 8578 95
+ 8574 20
+ 8580 0
= 8581 136
imp 8582 95
all 8583
imp 8584 95
imp 109 8585
imp 8579 8586
all 8587
all 8588
spec 145 2 469
spec 8589 57 8590
spec 8573 286 8591
spec 8560 0 8592
mp 372 8593 469
mp 6573 8594 469
mp 8385 8549 8595
mp 8378 8379 8596
intro 8597
mp 6574 8372 8598
intro 8599
gen 8600
mp 378 469 8601
+ 288 8
s 8603
+ 8604 0
= 8605 8603
imp 8606 95
all 8607
imp 8608 95
+ 288 0
spec 173 8610 469
+ 8 286
+ 8612 0
= 8613 8603
imp 8614 95
all 8615
imp 8616 95
= 8605 8612
imp 8618 95
all 8619
imp 8620 95
+ 288 20
s 8622
+ 8623 0
+ 20 286
= 8624 8625
imp 8626 95
all 8627
imp 8628 95
+ 8625 0
= 8630 8
imp 8631 95
all 8632
imp 8633 95
= 8624 8
imp 8635 95
all 8636
imp 8637 95
imp 8634 8638
imp 8629 8639
+ 288 113
s 8641
+ 8642 0
= 8643 20
imp 8644 95
all 8645
imp 8646 95
= 8643 8
imp 8648 95
all 8649
imp 8650 95
imp 109 8651
imp 8647 8652
all 8653
+ 0 286
s 8610
spec 126 8656 469
spec 8654 8655 8657
spec 8640 8610 8658
+ 8656 57
= 8660 8655
spec 8619 57 469
+ 8604 57
= 8663 0
= 0 8612
= 8612 0
= 8612 1294
imp 3777 8667
imp 1292 8668
= 8625 11
imp 3777 8670
imp 40 8671
all 8672
spec 219 286 1108
spec 8673 620 8674
spec 8669 3901 8675
mp 1193 8676 1212
mp 8436 8677 8485
subst 8666 6738 6739 8435 8678
refl 8655
law 8680
subst 8665 8655 6739 8679 8681
+ 622 619
= 8683 6739
imp 3899 8684
imp 618 8685
= 8683 555
imp 3905 8687
imp 618 8688
all 8689
= 8683 243
imp 3905 8691
imp 769 8692
all 8693
all 8694
spec 1237 57 1238
spec 8695 57 8696
spec 8690 286 8697
spec 8686 0 8698
mp 618 8699 651
mp 3899 8700 3927
= 8656 622
= 8604 516
= 8663 1248
imp 681 8704
imp 8703 8705
= 8623 8
+ 8623 57
= 8708 11
imp 681 8709
imp 8707 8710
all 8711
= 8642 8
+ 8642 20
= 8714 11
imp 213 8715
imp 8713 8716
all 8717
all 8718
spec 220 8656 469
spec 8719 57 8720
spec 8712 622 8721
spec 8706 619 8722
= 8604 0
+ 57 8610
+ 57 8603
= 8726 0
= 8610 620
= 8603 0
= 8726 1195
imp 8729 8730
imp 680 8731
= 8622 0
+ 57 8622
= 8734 11
imp 8733 8735
imp 663 8736
all 8737
spec 675 8610 676
spec 8738 619 8739
spec 8732 620 8740
mp 1194 8741 1203
spec 1073 0 1093
mp 532 8743 615
mp 758 8744 813
= 288 704
+ 704 0
= 8603 8747
imp 105 8748
imp 8746 8749
= 8622 11
imp 213 8751
imp 1311 8752
all 8753
all 8754
spec 220 288 469
spec 8755 0 8756
spec 8754 759 8757
spec 8750 620 8758
mp 1291 8759 1374
mp 1193 8760 1212
subst 8729 1070 620 8745 8761
mp 8728 8742 8762
subst 8727 621 622 1192 8763
spec 223 8610 469
subst 8724 8725 622 8764 8765
mp 8702 8723 8766
mp 1194 8767 1203
subst 8664 8683 6739 8701 8768
subst 8664 6739 8655 8682 8769
mp 8661 8662 8770
intro 8771
mp 8621 8659 8772
= 28 288
imp 8774 95
all 8775
imp 8776 95
= 8630 8603
imp 8778 95
all 8779
imp 8780 95
imp 6573 8781
imp 8777 8782
= 114 288
imp 8784 95
all 8785
imp 8786 95
= 314 8603
imp 8788 95
all 8789
imp 8790 95
imp 109 8791
imp 8787 8792
all 8793
spec 145 0 469
spec 144 288 8795
spec 8794 286 8796
spec 8783 0 8797
mp 292 8798 469
mp 6573 8799 469
mp 8617 8773 8800
mp 8609 8611 8801
intro 8802
mp 6574 8372 8803
intro 8804
gen 8805
mp 380 469 8806
= 319 367
imp 8808 95
all 8809
imp 8810 95
imp 8811 95
spec 6575 2 6576
+ 57 367
s 8814
+ 8815 0
= 8816 8814
imp 8817 95
all 8818
imp 8819 95
+ 57 2
spec 173 8821 469
= 8613 8814
imp 8823 95
all 8824
imp 8825 95
= 8816 8612
imp 8827 95
all 8828
imp 8829 95
+ 57 3560
s 8831
+ 8832 0
= 8833 8625
imp 8834 95
all 8835
imp 8836 95
= 8833 8
imp 8838 95
all 8839
imp 8840 95
imp 8634 8841
imp 8837 8842
+ 57 8447
s 8844
+ 8845 0
= 8846 20
imp 8847 95
all 8848
imp 8849 95
= 8846 8
imp 8851 95
all 8852
imp 8853 95
imp 109 8854
imp 8850 8855
all 8856
s 8821
spec 126 8858 469
spec 8857 8655 8859
spec 8843 8821 8860
+ 8858 1
= 8862 8655
spec 8828 1 469
+ 8815 1
= 8865 0
= 8858 6739
= 8815 8495
= 8865 8497
imp 998 8869
imp 8868 8870
= 8832 8
+ 8832 1
= 8873 11
imp 998 8874
imp 8872 8875
all 8876
= 8845 8
+ 8845 20
= 8879 11
imp 213 8880
imp 8878 8881
all 8882
all 8883
spec 220 8858 469
spec 8884 1 8885
spec 8877 6739 8886
spec 8871 759 8887
= 8815 0
+ 57 8821
+ 57 8814
= 8891 0
= 8821 622
= 8814 0
= 8891 1195
imp 8894 8895
imp 680 8896
= 8831 0
+ 57 8831
= 8899 11
imp 8898 8900
imp 663 8901
all 8902
spec 675 8821 676
spec 8903 619 8904
spec 8897 622 8905
mp 1194 8906 1203
= 8814 1195
imp 8459 8908
imp 680 8909
= 3560 0
= 8831 11
imp 8911 8912
imp 663 8913
all 8914
spec 675 2 676
spec 8915 619 8916
spec 8910 620 8917
mp 1194 8918 1203
mp 8437 8919 8472
subst 8894 621 622 1192 8920
mp 8893 8907 8921
subst 8892 7108 6739 8524 8922
spec 223 8821 469
subst 8889 8890 6739 8923 8924
mp 8867 8888 8925
mp 1245 8926 1372
subst 8866 6967 6739 8493 8927
subst 8866 6739 8655 8682 8928
mp 8863 8864 8929
intro 8930
mp 8830 8861 8931
= 28 57
imp 8933 95
all 8934
imp 8935 95
= 8630 1137
imp 8937 95
all 8938
imp 8939 95
imp 6573 8940
imp 8936 8941
= 114 57
imp 8943 95
all 8944
imp 8945 95
= 314 1137
imp 8947 95
all 8948
imp 8949 95
imp 109 8950
imp 8946 8951
all 8952
spec 144 57 8795
spec 8953 286 8954
spec 8942 2 8955
mp 376 8956 469
mp 8811 8957 469
mp 8826 8932 8958
mp 8820 8822 8959
intro 8960
mp 8812 8813 8961
intro 8962
gen 8963
mp 382 469 8964
+ 512 0
= 8966 21
imp 8967 95
all 8968
imp 8969 95
= 22 512
imp 8971 95
all 8972
imp 8973 95
= 314 8
imp 8975 95
all 8976
imp 8977 95
= 11 214
imp 8979 95
all 8980
imp 8981 95
imp 8982 658
imp 8978 8983
spec 203 11 469
spec 8984 16 8985
s 512
+ 8987 0
= 8988 21
imp 8989 95
all 8990
imp 8991 95
imp 8992 95
s 906
+ 8994 0
= 8995 8
imp 8996 95
all 8997
imp 8998 95
imp 8999 95
= 11 906
imp 9001 95
all 9002
imp 9003 95
imp 9000 9004
spec 280 16 469
spec 9005 11 9006
= 395 21
imp 9008 95
all 9009
imp 9010 95
spec 173 11 469
= 395 8987
imp 9013 95
all 9014
imp 9015 95
= 475 8994
imp 9017 95
all 9018
imp 9019 95
imp 8999 479
imp 9020 9021
s 236
+ 9023 0
= 9024 20
imp 9025 95
all 9026
imp 9027 95
= 9024 8
imp 9029 95
all 9030
imp 9031 95
imp 109 9032
imp 9028 9033
all 9034
s 16
spec 126 12 469
spec 9035 9036 9037
spec 9022 11 9038
+ 12 1
= 9040 9036
spec 9014 1 469
+ 394 1
= 9043 0
= 0 8987
= 8987 0
mp 655 915 701
mp 901 9047 1114
subst 514 528 517 653 9048
spec 223 16 469
subst 9046 509 517 9049 9050
refl 9036
law 9052
subst 9045 9036 517 9051 9053
+ 517 917
+ 516 704
= 9056 516
+ 542 923
= 9058 542
imp 6056 9059
imp 618 9060
= 6057 8
+ 7073 930
= 9063 555
imp 9062 9064
imp 618 9065
all 9066
+ 7080 940
= 9068 243
imp 6064 9069
imp 769 9070
all 9071
all 9072
+ 7088 777
= 9074 243
imp 2193 9075
imp 769 9076
all 9077
all 9078
all 9079
spec 793 516 806
spec 9080 704 9081
spec 9073 57 9082
spec 9067 516 9083
spec 9061 0 9084
mp 618 9085 651
spec 1221 8 1241
mp 618 9087 651
mp 618 9088 651
mp 9057 9086 9089
= 12 517
= 394 7024
+ 7024 0
= 9043 9093
imp 998 9094
imp 9092 9095
= 383 8
+ 383 1
= 9098 11
imp 998 9099
imp 9097 9100
all 9101
= 9023 8
+ 9023 20
= 9104 11
imp 213 9105
imp 9103 9106
all 9107
all 9108
spec 220 12 469
spec 9109 1 9110
spec 9102 517 9111
spec 9096 917 9112
mp 9091 9113 897
mp 997 9114 1023
subst 9044 9055 517 9090 9115
subst 9044 517 9036 9054 9116
mp 9041 9042 9117
intro 9118
mp 9016 9039 9119
mp 8992 9120 469
mp 9011 9012 9121
intro 9122
mp 8993 9007 9123
mp 8974 8986 9124
= 395 512
imp 9126 95
all 9127
imp 9128 95
imp 9129 95
imp 480 8982
spec 280 11 469
spec 9131 16 9132
= 8988 512
imp 9134 95
all 9135
imp 9136 95
spec 173 16 469
= 8988 394
imp 9139 95
all 9140
imp 9141 95
= 8995 383
imp 9143 95
all 9144
imp 9145 95
imp 479 8999
imp 9146 9147
+ 113 128
s 9149
+ 9150 0
= 9151 20
imp 9152 95
all 9153
imp 9154 95
= 9151 8
imp 9156 95
all 9157
imp 9158 95
imp 109 9159
imp 9155 9160
all 9161
spec 126 9036 469
spec 9162 12 9163
spec 9148 16 9164
+ 9036 1
= 9166 12
spec 9140 1 469
+ 8987 1
= 9169 0
= 9036 517
= 8987 7024
= 9169 9093
imp 998 9173
imp 9172 9174
= 8994 8
+ 8994 1
= 9177 11
imp 998 9178
imp 9176 9179
all 9180
= 9150 8
+ 9150 20
= 9183 11
imp 213 9184
imp 9182 9185
all 9186
all 9187
spec 220 9036 469
spec 9188 1 9189
spec 9181 517 9190
spec 9175 917 9191
mp 9171 9192 9051
mp 997 9193 1023
subst 9170 9055 517 9090 9194
subst 9170 517 12 900 9195
mp 9167 9168 9196
intro 9197
mp 9142 9165 9198
mp 9129 9199 469
mp 9137 9138 9200
intro 9201
mp 9130 9133 9202
mp 8970 9125 9203
gen 9204
gen 9205
mp 19 469 9206
= 395 233
imp 9208 95
all 9209
imp 9210 95
= 6530 394
imp 9212 95
all 9213
imp 9214 95
+ 232 0
= 9216 8
imp 9217 95
all 9218
imp 9219 95
= 11 232
imp 9221 95
all 9222
imp 9223 95
= 233 0
imp 9224 9225
imp 9220 9226
spec 203 128 469
spec 9227 12 9228
s 394
+ 9230 0
= 9231 233
imp 9232 95
all 9233
imp 9234 95
imp 9235 95
s 383
+ 9237 0
= 9238 8
imp 9239 95
all 9240
imp 9241 95
imp 9242 95
= 11 383
imp 9244 95
all 9245
imp 9246 95
imp 9243 9247
spec 280 12 469
spec 9248 128 9249
+ 9104 8
+ 9251 233
s 9252
+ 9253 0
= 9254 9252
imp 9255 95
all 9256
imp 9257 95
+ 383 8
+ 9259 0
+ 9260 128
spec 173 9261 469
+ 3095 113
+ 9263 9230
+ 9264 0
= 9265 9252
imp 9266 95
all 9267
imp 9268 95
= 9254 9264
imp 9270 95
all 9271
imp 9272 95
s 3095
+ 9274 113
+ 9275 20
+ 9276 232
s 9277
+ 9278 0
+ 234 128
+ 9280 9237
= 9279 9281
imp 9282 95
all 9283
imp 9284 95
+ 9281 0
= 9286 8
imp 9287 95
all 9288
imp 9289 95
= 9279 8
imp 9291 95
all 9292
imp 9293 95
imp 9290 9294
imp 9285 9295
s 234
+ 9297 128
+ 9298 113
v n7
+ 9299 9300
s 9301
+ 9302 0
= 9303 20
imp 9304 95
all 9305
imp 9306 95
= 9303 8
imp 9308 95
all 9309
imp 9310 95
imp 109 9311
imp 9307 9312
all 9313
s 12
+ 7652 9315
s 9261
spec 126 9317 469
spec 9314 9316 9318
spec 9296 9261 9319
+ 9317 1
= 9321 9316
spec 9271 1 469
+ 9253 1
= 9324 0
+ 534 6888
+ 515 9326
+ 61 9327
= 0 9264
= 9264 0
+ 534 3300
+ 523 9331
+ 54 9332
+ 225 5157
+ 515 9334
+ 61 9335
+ 9333 9336
+ 9332 9335
= 9338 9327
+ 548 3310
+ 225 9340
+ 546 5168
+ 534 9342
+ 9341 9343
+ 548 6898
+ 534 9345
= 9344 9346
+ 54 9341
+ 61 9343
+ 9348 9349
+ 61 9346
= 9350 9351
imp 9347 9352
imp 532 9353
+ 563 6681
+ 546 9355
+ 561 5181
+ 548 9357
+ 9356 9358
= 9359 8
+ 54 9356
+ 61 9358
+ 9361 9362
= 9363 555
imp 9360 9364
imp 532 9365
all 9366
* 57 9300
+ 9368 1
+ 3470 9369
+ 739 9370
+ 561 9371
* 1 9300
+ 9373 286
+ 3840 9374
+ 575 9375
+ 563 9376
+ 9372 9377
= 9378 8
+ 54 9372
+ 61 9377
+ 9380 9381
= 9382 243
imp 9379 9383
imp 560 9384
all 9385
all 9386
v n8
* 57 9388
+ 9389 1
+ 9368 9390
+ 3470 9391
+ 575 9392
+ 9393 113
= 9394 8
+ 54 9393
+ 9396 580
= 9397 243
imp 9395 9398
imp 560 9399
all 9400
all 9401
all 9402
spec 596 9332 609
spec 9403 9335 9404
spec 9387 57 9405
spec 9367 9327 9406
spec 9354 0 9407
mp 532 9408 615
+ 9331 9334
= 9410 9326
+ 9340 9342
= 9412 9345
+ 54 9340
+ 61 9342
+ 9414 9415
+ 61 9345
= 9416 9417
imp 9413 9418
imp 532 9419
+ 9355 9357
= 9421 8
+ 54 9355
+ 61 9357
+ 9423 9424
= 9425 555
imp 9422 9426
imp 532 9427
all 9428
+ 9371 9376
= 9430 8
+ 54 9371
+ 61 9376
+ 9432 9433
= 9434 243
imp 9431 9435
imp 560 9436
all 9437
all 9438
+ 9392 113
= 9440 8
+ 54 9392
+ 9442 580
= 9443 243
imp 9441 9444
imp 560 9445
all 9446
all 9447
all 9448
spec 596 9331 609
spec 9449 9334 9450
spec 9439 57 9451
spec 9429 9326 9452
spec 9420 8 9453
mp 532 9454 615
= 6664 6888
= 6672 6898
= 6675 6901
imp 9457 9458
imp 618 9459
+ 6681 5181
= 9461 8
+ 6684 5184
= 9463 555
imp 9462 9464
imp 618 9465
all 9466
+ 9370 9375
= 9468 8
+ 61 9370
+ 54 9375
+ 9470 9471
= 9472 243
imp 9469 9473
imp 769 9474
all 9475
all 9476
+ 9391 113
= 9478 8
+ 61 9391
+ 9480 777
= 9481 243
imp 9479 9482
imp 769 9483
all 9484
all 9485
all 9486
spec 793 3300 806
spec 9487 5157 9488
spec 9477 57 9489
spec 9467 6888 9490
spec 9460 20 9491
mp 618 9492 651
= 6707 6887
= 6714 6897
= 6716 6944
imp 9495 9496
imp 618 9497
+ 3471 5180
= 9499 8
+ 6722 5228
= 9501 555
imp 9500 9502
imp 618 9503
all 9504
+ 9369 9374
= 9506 8
+ 61 9369
+ 54 9374
+ 9508 9509
= 9510 243
imp 9507 9511
imp 769 9512
all 9513
all 9514
+ 9390 113
= 9516 8
+ 61 9390
+ 9518 777
= 9519 243
imp 9517 9520
imp 769 9521
all 9522
all 9523
all 9524
spec 793 564 806
spec 9525 4181 9526
spec 9515 57 9527
spec 9505 6887 9528
spec 9498 113 9529
mp 618 9530 651
spec 6742 128 6755
mp 618 9532 651
mp 6737 9533 6758
mp 9494 9531 9534
mp 9456 9493 9535
mp 9411 9455 9536
mp 9339 9409 9537
= 9315 9336
= 7652 9333
+ 523 9341
= 9263 9541
= 9230 0
+ 9541 0
= 9264 9544
imp 9543 9545
imp 9542 9546
= 9280 8
= 9237 0
= 9281 11
imp 9549 9550
imp 9548 9551
all 9552
+ 9300 232
+ 9554 233
= 9555 8
+ 9555 20
= 9557 11
imp 213 9558
imp 9556 9559
all 9560
all 9561
spec 220 7652 469
spec 9562 9315 9563
spec 9553 9333 9564
spec 9547 9336 9565
= 9263 0
+ 225 3300
+ 523 9568
+ 54 9569
+ 534 3990
+ 523 9571
+ 54 9572
+ 9570 9573
+ 9569 9572
= 9575 9332
+ 546 3310
+ 225 9577
+ 548 3999
+ 225 9579
+ 9578 9580
= 9581 9341
+ 54 9578
+ 54 9580
+ 9583 9584
= 9585 9348
imp 9582 9586
imp 758 9587
+ 561 6681
+ 546 9589
+ 563 6293
+ 546 9591
+ 9590 9592
= 9593 8
+ 54 9590
+ 54 9592
+ 9595 9596
= 9597 932
imp 9594 9598
imp 758 9599
all 9600
+ 575 9370
+ 561 9602
+ 9373 1
+ 3840 9604
+ 739 9605
+ 561 9606
+ 9603 9607
= 9608 8
+ 54 9603
+ 54 9607
+ 9610 9611
= 9612 243
imp 9609 9613
imp 937 9614
all 9615
all 9616
+ 3840 9391
+ 575 9618
+ 9619 113
= 9620 8
+ 54 9619
+ 9622 777
= 9623 243
imp 9621 9624
imp 937 9625
all 9626
all 9627
all 9628
spec 961 9569 962
spec 9629 9572 9630
spec 9617 1 9631
spec 9601 9332 9632
spec 9588 0 9633
mp 758 9634 813
+ 9568 9571
= 9636 9331
+ 9577 9579
= 9638 9340
+ 54 9577
+ 54 9579
+ 9640 9641
= 9642 9414
imp 9639 9643
imp 758 9644
+ 9589 9591
= 9646 8
+ 54 9589
+ 54 9591
+ 9648 9649
= 9650 932
imp 9647 9651
imp 758 9652
all 9653
+ 9602 9606
= 9655 8
+ 54 9602
+ 54 9606
+ 9657 9658
= 9659 243
imp 9656 9660
imp 937 9661
all 9662
all 9663
+ 9618 113
= 9665 8
+ 54 9618
+ 9667 777
= 9668 243
imp 9666 9669
imp 937 9670
all 9671
all 9672
all 9673
spec 961 9568 962
spec 9674 9571 9675
spec 9664 1 9676
spec 9654 9331 9677
spec 9645 8 9678
mp 758 9679 813
+ 3300 3990
= 9681 3300
+ 3310 3999
= 9683 3310
+ 3313 4077
= 9685 6674
imp 9684 9686
imp 532 9687
+ 6681 6293
= 9689 8
+ 54 6681
+ 9691 7254
= 9692 555
imp 9690 9693
imp 532 9694
all 9695
+ 9370 9605
= 9697 8
+ 54 9370
+ 61 9605
+ 9699 9700
= 9701 243
imp 9698 9702
imp 560 9703
all 9704
all 9705
+ 54 9391
+ 9707 580
= 9708 243
imp 9479 9709
imp 560 9710
all 9711
all 9712
all 9713
spec 596 3300 609
spec 9714 3990 9715
spec 9706 57 9716
spec 9696 3300 9717
spec 9688 20 9718
mp 532 9719 615
= 729 564
= 3497 740
+ 3365 4032
= 9723 3365
imp 9722 9724
imp 618 9725
+ 3471 5860
= 9727 8
+ 6722 6333
= 9729 555
imp 9728 9730
imp 618 9731
all 9732
+ 9369 9604
= 9734 8
+ 54 9604
+ 9508 9736
= 9737 243
imp 9735 9738
imp 769 9739
all 9740
all 9741
spec 9525 728 9526
spec 9742 57 9743
spec 9733 564 9744
spec 9726 113 9745
mp 618 9746 651
spec 763 128 810
mp 618 9748 651
mp 758 9749 813
mp 9721 9747 9750
mp 9682 9720 9751
mp 9637 9680 9752
mp 9576 9635 9753
= 20 9573
= 236 9570
+ 523 9578
= 3095 9757
+ 9757 0
= 9263 9759
imp 1103 9760
imp 9758 9761
= 234 8
= 9280 11
imp 4652 9764
imp 9763 9765
all 9766
= 9554 8
+ 9554 20
= 9769 11
imp 213 9770
imp 9768 9771
all 9772
all 9773
spec 220 236 469
spec 9774 20 9775
spec 9767 9570 9776
spec 9762 9573 9777
= 3095 0
+ 225 3447
+ 523 9780
+ 54 9781
+ 225 3448
+ 523 9783
+ 54 9784
+ 9782 9785
+ 9781 9784
= 9787 9569
+ 546 3458
+ 225 9789
+ 546 3459
+ 225 9791
+ 9790 9792
= 9793 9578
+ 54 9790
+ 54 9792
+ 9795 9796
= 9797 9583
imp 9794 9798
imp 758 9799
+ 561 3472
+ 546 9801
+ 561 6811
+ 546 9803
+ 9802 9804
= 9805 8
+ 54 9802
+ 54 9804
+ 9807 9808
= 9809 932
imp 9806 9810
imp 758 9811
all 9812
+ 3840 9369
+ 575 9814
+ 561 9815
+ 3470 9604
+ 575 9817
+ 561 9818
+ 9816 9819
= 9820 8
+ 54 9816
+ 54 9819
+ 9822 9823
= 9824 243
imp 9821 9825
imp 937 9826
all 9827
all 9828
+ 9373 9390
+ 3840 9830
+ 575 9831
+ 9832 113
= 9833 8
+ 54 9832
+ 9835 777
= 9836 243
imp 9834 9837
imp 937 9838
all 9839
all 9840
all 9841
spec 961 9781 962
spec 9842 9784 9843
spec 9829 1 9844
spec 9813 9569 9845
spec 9800 0 9846
mp 758 9847 813
+ 9780 9783
= 9849 9568
+ 9789 9791
= 9851 9577
+ 54 9789
+ 54 9791
+ 9853 9854
= 9855 9640
imp 9852 9856
imp 758 9857
+ 9801 9803
= 9859 8
+ 54 9801
+ 54 9803
+ 9861 9862
= 9863 932
imp 9860 9864
imp 758 9865
all 9866
+ 9815 9818
= 9868 8
+ 54 9815
+ 54 9818
+ 9870 9871
= 9872 243
imp 9869 9873
imp 937 9874
all 9875
all 9876
+ 9831 113
= 9878 8
+ 54 9831
+ 9880 777
= 9881 243
imp 9879 9882
imp 937 9883
all 9884
all 9885
all 9886
spec 961 9780 962
spec 9887 9783 9888
spec 9877 1 9889
spec 9867 9568 9890
spec 9858 8 9891
mp 758 9892 813
= 3449 3300
= 3460 3310
= 3464 3313
imp 9895 9896
imp 758 9897
+ 3472 6811
= 9899 8
+ 3475 6814
= 9901 932
imp 9900 9902
imp 758 9903
all 9904
+ 9814 9817
= 9906 8
+ 54 9814
+ 54 9817
+ 9908 9909
= 9910 243
imp 9907 9911
imp 937 9912
all 9913
all 9914
+ 9830 113
= 9916 8
+ 54 9830
+ 9918 777
= 9919 243
imp 9917 9920
imp 937 9921
all 9922
all 9923
all 9924
spec 961 3447 962
spec 9925 3448 9926
spec 9915 1 9927
spec 9905 3300 9928
spec 9898 20 9929
mp 758 9930 813
= 3499 3365
imp 9722 9932
imp 532 9933
+ 3507 6841
= 9935 555
imp 9728 9936
imp 532 9937
all 9938
+ 54 9369
+ 61 9604
+ 9940 9941
= 9942 243
imp 9735 9943
imp 560 9944
all 9945
all 9946
+ 54 9390
+ 9948 580
= 9949 243
imp 9517 9950
imp 560 9951
all 9952
all 9953
all 9954
spec 596 564 609
spec 9955 728 9956
spec 9947 57 9957
spec 9939 564 9958
spec 9934 113 9959
mp 532 9960 615
mp 9721 9961 9750
mp 9894 9931 9962
mp 9850 9893 9963
mp 9788 9848 9964
= 113 9785
= 128 9782
+ 523 9790
= 233 9968
+ 9968 0
= 3095 9970
imp 4652 9971
imp 9969 9972
= 232 8
= 234 11
imp 9225 9975
imp 9974 9976
all 9977
= 9300 8
+ 9300 20
= 9980 11
imp 213 9981
imp 9979 9982
all 9983
all 9984
spec 220 128 469
spec 9985 113 9986
spec 9978 9782 9987
spec 9973 9785 9988
= 0 9968
= 9968 0
+ 1 128
spec 6 128 469
+ 1 9781
+ 1 9790
= 9995 5
= 9790 0
+ 1 9780
+ 1 9789
= 9999 5
= 9789 0
+ 1 3447
+ 1 3458
= 10003 5
= 3458 0
+ 1 564
+ 1 740
= 10007 5
= 740 0
add0 128
law 10010
= 740 2
spec 62 128 469
refl 564
law 10014
subst 10012 563 128 10013 10015
subst 10009 8574 128 10011 10016
refl 10006
law 10018
subst 10008 564 128 10017 10019
+ 0 740
= 3458 10021
spec 55 113 469
refl 3447
law 10024
subst 10022 546 1 10023 10025
subst 10005 10006 9992 10020 10026
subst 10005 9992 128 9993 10027
refl 10002
law 10029
subst 10004 3447 128 10028 10030
+ 0 3458
= 9789 10032
refl 9780
law 10034
subst 10033 225 1 3602 10035
subst 10001 10002 9992 10031 10036
subst 10001 9992 128 9993 10037
refl 9998
law 10039
subst 10000 9780 128 10038 10040
+ 0 9789
= 9790 10042
refl 9781
law 10044
subst 10043 523 1 875 10045
subst 9997 9998 9992 10041 10046
subst 9997 9992 128 9993 10047
refl 9994
law 10049
subst 9996 9781 128 10048 10050
+ 0 9790
= 9968 10052
refl 9782
law 10054
subst 10053 54 1 855 10055
subst 9991 9994 9992 10051 10056
subst 9991 9992 128 9993 10057
subst 9990 9782 128 10058 10055
mp 9967 9989 10059
+ 523 9792
= 0 10061
= 10061 0
spec 6 113 469
+ 1 9784
+ 1 9792
= 10066 5
= 9792 0
+ 1 9783
+ 1 9791
= 10070 5
= 9791 0
+ 1 3448
+ 1 3459
= 10074 5
= 3459 0
add0 113
law 10077
+ 113 728
+ 128 1053
= 10080 129
= 1053 0
= 1053 2
spec 55 128 469
refl 728
law 10085
subst 10083 561 1 10084 10086
subst 10082 757 1 873 10087
refl 10079
law 10089
subst 10081 728 1 10088 10090
+ 0 1053
= 3459 10092
spec 62 113 469
refl 3448
law 10095
subst 10093 548 113 10094 10096
subst 10076 10079 8447 10091 10097
subst 10076 8447 113 10078 10098
refl 10073
law 10100
subst 10075 3448 113 10099 10101
+ 0 3459
= 9791 10103
refl 9783
law 10105
subst 10104 225 1 3602 10106
subst 10072 10073 775 10102 10107
subst 10072 775 113 10064 10108
refl 10069
law 10110
subst 10071 9783 113 10109 10111
+ 0 9791
= 9792 10113
refl 9784
law 10115
subst 10114 523 1 875 10116
subst 10068 10069 775 10112 10117
subst 10068 775 113 10064 10118
refl 10065
law 10120
subst 10067 9784 113 10119 10121
+ 0 9792
= 10061 10123
refl 9785
law 10125
subst 10124 54 1 855 10126
subst 10063 10065 775 10122 10127
subst 10063 775 113 10064 10128
subst 10062 9785 113 10129 10126
mp 9966 10060 10130
subst 9779 9786 9570 9965 10131
mp 9756 9778 10132
+ 523 9580
= 0 10134
= 10134 0
+ 1 9572
+ 1 9580
= 10138 5
= 9580 0
+ 1 9571
+ 1 9579
= 10142 5
= 9579 0
+ 20 3990
+ 113 3999
= 10146 114
= 3999 0
+ 1 728
+ 1 1053
= 10150 5
refl 10149
law 10152
subst 10151 728 1 10088 10153
= 3999 10092
refl 3990
law 10156
subst 10155 546 1 10023 10157
subst 10148 10149 757 10154 10158
subst 10148 757 1 873 10159
refl 10145
law 10161
subst 10147 3990 1 10160 10162
+ 0 3999
= 9579 10164
refl 9571
law 10166
subst 10165 534 20 3564 10167
subst 10144 10145 3560 10163 10168
subst 10144 3560 20 3562 10169
refl 10141
law 10171
subst 10143 9571 20 10170 10172
+ 0 9579
= 9580 10174
refl 9572
law 10176
subst 10175 523 1 875 10177
subst 10140 10141 3551 10173 10178
subst 10140 3551 20 3552 10179
refl 10137
law 10181
subst 10139 9572 20 10180 10182
+ 0 9580
= 10134 10184
refl 9573
law 10186
subst 10185 54 1 855 10187
subst 10136 10137 3551 10183 10188
subst 10136 3551 20 3552 10189
subst 10135 9573 20 10190 10187
mp 9755 10133 10191
subst 9567 9574 9333 9754 10192
mp 9540 9566 10193
+ 57 12
+ 57 394
= 10196 0
+ 225 2933
+ 523 10198
+ 54 10199
+ 515 10198
+ 61 10201
+ 10200 10202
+ 10199 10201
= 10204 9335
+ 546 2946
+ 225 10206
+ 534 10206
+ 10207 10208
= 10209 9343
+ 54 10207
+ 61 10208
+ 10211 10212
= 10213 9349
imp 10210 10214
imp 532 10215
+ 561 3842
+ 546 10217
+ 548 10217
+ 10218 10219
= 10220 8
+ 54 10218
+ 61 10219
+ 10222 10223
= 10224 555
imp 10221 10225
imp 532 10226
all 10227
+ 9373 57
+ 3840 10229
+ 575 10230
+ 561 10231
+ 563 10231
+ 10232 10233
= 10234 8
+ 54 10232
+ 61 10233
+ 10236 10237
= 10238 243
imp 10235 10239
imp 560 10240
all 10241
all 10242
* 1 9388
+ 10244 57
+ 9373 10245
+ 3840 10246
+ 575 10247
+ 10248 113
= 10249 8
+ 54 10248
+ 10251 580
= 10252 243
imp 10250 10253
imp 560 10254
all 10255
all 10256
all 10257
spec 596 10199 609
spec 10258 10201 10259
spec 10243 57 10260
spec 10228 9335 10261
spec 10216 0 10262
mp 532 10263 615
+ 10198 10198
= 10265 9334
+ 10206 10206
= 10267 9342
+ 54 10206
+ 61 10206
+ 10269 10270
= 10271 9415
imp 10268 10272
imp 532 10273
+ 10217 10217
= 10275 8
+ 54 10217
+ 61 10217
+ 10277 10278
= 10279 555
imp 10276 10280
imp 532 10281
all 10282
+ 10231 10231
= 10284 8
+ 54 10231
+ 61 10231
+ 10286 10287
= 10288 243
imp 10285 10289
imp 560 10290
all 10291
all 10292
+ 10247 113
= 10294 8
+ 54 10247
+ 10296 580
= 10297 243
imp 10295 10298
imp 560 10299
all 10300
all 10301
all 10302
spec 596 10198 609
spec 10303 10198 10304
spec 10293 57 10305
spec 10283 9334 10306
spec 10274 8 10307
mp 532 10308 615
= 3823 5157
= 3831 5168
= 3834 5172
imp 10311 10312
imp 758 10313
+ 3842 3842
= 10315 8
+ 3845 3845
= 10317 932
imp 10316 10318
imp 758 10319
all 10320
+ 10230 10230
= 10322 8
+ 54 10230
+ 10324 10324
= 10325 243
imp 10323 10326
imp 937 10327
all 10328
all 10329
+ 10246 113
= 10331 8
+ 54 10246
+ 10333 777
= 10334 243
imp 10332 10335
imp 937 10336
all 10337
all 10338
all 10339
spec 961 2933 962
spec 10340 2933 10341
spec 10330 1 10342
spec 10321 5157 10343
spec 10314 20 10344
mp 758 10345 813
= 3868 4181
= 3875 4194
= 3877 5218
imp 10348 10349
imp 758 10350
+ 3841 3841
= 10352 8
+ 3885 3885
= 10354 932
imp 10353 10355
imp 758 10356
all 10357
+ 10229 10229
= 10359 8
+ 54 10229
+ 10361 10361
= 10362 243
imp 10360 10363
imp 937 10364
all 10365
all 10366
+ 10245 113
= 10368 8
+ 54 10245
+ 10370 777
= 10371 243
imp 10369 10372
imp 937 10373
all 10374
all 10375
all 10376
spec 961 562 962
spec 10377 562 10378
spec 10367 1 10379
spec 10358 4181 10380
spec 10351 113 10381
mp 758 10382 813
spec 3904 128 3917
mp 758 10384 813
mp 3899 10385 3927
mp 10347 10383 10386
mp 10310 10346 10387
mp 10266 10309 10388
mp 10205 10264 10389
= 12 10202
= 57 10200
+ 523 10207
= 57 10393
+ 10393 0
= 10196 10395
imp 519 10396
imp 10394 10397
= 383 0
+ 57 383
= 10400 11
imp 10399 10401
imp 663 10402
all 10403
spec 675 12 676
spec 10404 10200 10405
spec 10398 10202 10406
= 57 10199
spec 684 10199 686
= 57 10198
spec 690 10198 696
= 57 2933
spec 3949 2933 3950
= 57 562
= 57 3794
imp 681 10415
+ 575 0
= 8 10417
imp 105 10418
all 10419
spec 230 113 469
spec 10420 57 10421
spec 10416 562 10422
= 57 10417
imp 681 10424
+ 3840 0
= 8 10426
imp 105 10427
all 10428
spec 230 128 469
spec 10429 57 10430
spec 10425 57 10431
mp 688 10432 699
mp 10414 10423 10433
mp 10412 10413 10434
mp 10410 10411 10435
mp 10408 10409 10436
mp 10392 10407 10437
+ 225 3990
+ 515 10439
+ 61 10440
+ 10200 10441
+ 10199 10440
= 10443 10201
+ 546 3999
+ 534 10445
+ 10207 10446
= 10447 10208
+ 61 10446
+ 10211 10449
= 10450 10212
imp 10448 10451
imp 532 10452
+ 561 6293
+ 548 10454
+ 10218 10455
= 10456 8
+ 61 10455
+ 10222 10458
= 10459 555
imp 10457 10460
imp 532 10461
all 10462
+ 575 9605
+ 563 10464
+ 10232 10465
= 10466 8
+ 61 10465
+ 10236 10468
= 10469 243
imp 10467 10470
imp 560 10471
all 10472
all 10473
spec 10258 10440 10259
spec 10474 57 10475
spec 10463 10201 10476
spec 10453 0 10477
mp 532 10478 615
+ 10198 10439
= 10480 10198
+ 10206 10445
= 10482 10206
+ 61 10445
+ 10269 10484
= 10485 10270
imp 10483 10486
imp 532 10487
+ 10217 10454
= 10489 8
+ 61 10454
+ 10277 10491
= 10492 555
imp 10490 10493
imp 532 10494
all 10495
+ 10231 10464
= 10497 8
+ 61 10464
+ 10286 10499
= 10500 243
imp 10498 10501
imp 560 10502
all 10503
all 10504
spec 10303 10439 10304
spec 10505 57 10506
spec 10496 10198 10507
spec 10488 8 10508
mp 532 10509 615
= 3991 2933
= 4000 2946
+ 3833 6030
= 10513 3833
imp 10512 10514
imp 758 10515
+ 3842 6293
= 10517 8
+ 54 6293
+ 3845 10519
= 10520 932
imp 10518 10521
imp 758 10522
all 10523
+ 10230 9605
= 10525 8
+ 54 9605
+ 10324 10527
= 10528 243
imp 10526 10529
imp 937 10530
all 10531
all 10532
spec 10340 3990 10341
spec 10533 1 10534
spec 10524 2933 10535
spec 10516 20 10536
mp 758 10537 813
= 938 562
= 4030 576
= 4033 579
imp 10540 10541
imp 758 10542
+ 3841 5860
= 10544 8
+ 3885 6333
= 10546 932
imp 10545 10547
imp 758 10548
all 10549
+ 10229 9604
= 10551 8
+ 10361 9736
= 10553 243
imp 10552 10554
imp 937 10555
all 10556
all 10557
spec 10377 728 10378
spec 10558 1 10559
spec 10550 562 10560
spec 10543 113 10561
mp 758 10562 813
spec 972 128 992
mp 758 10564 813
mp 618 10565 651
mp 10539 10563 10566
mp 10511 10538 10567
mp 10481 10510 10568
mp 10444 10479 10569
= 11 10441
= 521 10395
imp 658 10572
imp 10394 10573
spec 669 10200 677
spec 10574 10441 10575
mp 10392 10576 10437
+ 54 10440
+ 523 10439
+ 61 10579
+ 10578 10580
+ 10440 10579
= 10582 10440
+ 225 10445
+ 10446 10584
= 10585 10446
+ 54 10446
+ 61 10584
+ 10587 10588
= 10589 10449
imp 10586 10590
imp 532 10591
+ 546 10454
+ 10455 10593
= 10594 8
+ 54 10455
+ 61 10593
+ 10596 10597
= 10598 555
imp 10595 10599
imp 532 10600
all 10601
+ 561 10464
+ 10465 10603
= 10604 8
+ 54 10465
+ 61 10603
+ 10606 10607
= 10608 243
imp 10605 10609
imp 560 10610
all 10611
all 10612
+ 10244 1
+ 9373 10614
+ 3840 10615
+ 739 10616
+ 10617 113
= 10618 8
+ 54 10617
+ 10620 580
= 10621 243
imp 10619 10622
imp 560 10623
all 10624
all 10625
all 10626
spec 596 10440 609
spec 10627 10579 10628
spec 10613 57 10629
spec 10602 10440 10630
spec 10592 0 10631
mp 532 10632 615
+ 10439 10439
= 10634 10439
+ 10445 10445
= 10636 10445
+ 54 10445
+ 10484 10638
= 10639 10484
imp 10637 10640
imp 618 10641
+ 10454 10454
= 10643 8
+ 54 10454
+ 10491 10645
= 10646 555
imp 10644 10647
imp 618 10648
all 10649
+ 10464 10464
= 10651 8
+ 54 10464
+ 10499 10653
= 10654 243
imp 10652 10655
imp 769 10656
all 10657
all 10658
+ 10616 113
= 10660 8
+ 61 10616
+ 10662 777
= 10663 243
imp 10661 10664
imp 769 10665
all 10666
all 10667
all 10668
spec 793 10439 806
spec 10669 10439 10670
spec 10659 57 10671
spec 10650 10439 10672
spec 10642 8 10673
mp 618 10674 651
+ 3990 3990
= 10676 3990
+ 3999 3999
= 10678 3999
+ 6030 6030
= 10680 6030
imp 10679 10681
imp 758 10682
+ 6293 6293
= 10684 8
+ 10519 10519
= 10686 932
imp 10685 10687
imp 758 10688
all 10689
+ 9605 9605
= 10691 8
+ 10527 10527
= 10693 243
imp 10692 10694
imp 937 10695
all 10696
all 10697
+ 10615 113
= 10699 8
+ 54 10615
+ 10701 777
= 10702 243
imp 10700 10703
imp 937 10704
all 10705
all 10706
all 10707
spec 961 3990 962
spec 10708 3990 10709
spec 10698 1 10710
spec 10690 3990 10711
spec 10683 20 10712
mp 758 10713 813
= 6318 728
= 6325 1053
+ 4032 4032
= 10717 4032
imp 10716 10718
imp 758 10719
+ 5860 5860
= 10721 8
+ 6333 6333
= 10723 932
imp 10722 10724
imp 758 10725
all 10726
+ 9604 9604
= 10728 8
+ 9736 9736
= 10730 243
imp 10729 10731
imp 937 10732
all 10733
all 10734
+ 10614 113
= 10736 8
+ 54 10614
+ 10738 777
= 10739 243
imp 10737 10740
imp 937 10741
all 10742
all 10743
all 10744
spec 961 728 962
spec 10745 728 10746
spec 10735 1 10747
spec 10727 728 10748
spec 10720 113 10749
mp 758 10750 813
spec 6350 128 6370
mp 758 10752 813
mp 758 10753 813
mp 10715 10751 10754
mp 10677 10714 10755
mp 10635 10675 10756
mp 10583 10633 10757
= 0 10580
= 8 10578
+ 523 10446
= 20 10761
+ 10761 0
= 21 10763
imp 105 10764
imp 10762 10765
spec 218 10578 831
spec 10766 10580 10767
= 0 10761
= 10761 0
+ 1 10440
+ 1 10446
= 10772 5
= 10446 0
+ 8 10439
+ 20 10445
= 10776 28
= 10445 0
+ 1 3990
+ 1 3999
= 10780 5
refl 10779
law 10782
subst 10781 3990 1 10160 10783
= 10445 10164
refl 10439
law 10786
subst 10785 225 1 3602 10787
subst 10778 10779 757 10784 10788
subst 10778 757 1 873 10789
refl 10775
law 10791
subst 10777 10439 1 10790 10792
+ 0 10445
= 10446 10794
refl 10440
law 10796
subst 10795 515 8 845 10797
subst 10774 10775 367 10793 10798
subst 10774 367 8 843 10799
refl 10771
law 10801
subst 10773 10440 8 10800 10802
+ 0 10446
= 10761 10804
refl 10578
law 10806
subst 10805 54 1 855 10807
subst 10770 10771 836 10803 10808
subst 10770 836 8 837 10809
subst 10769 10578 8 10810 10807
mp 10760 10768 10811
+ 515 10584
= 0 10813
= 10813 0
+ 0 10579
+ 8 10584
= 10817 11
= 10584 0
+ 1 10439
+ 1 10445
= 10821 5
refl 10820
law 10823
subst 10822 10439 1 10790 10824
= 10584 10794
refl 10579
law 10827
subst 10826 523 1 875 10828
subst 10819 10820 757 10825 10829
subst 10819 757 1 873 10830
refl 10816
law 10832
subst 10818 10579 1 10831 10833
+ 0 10584
= 10813 10835
refl 10580
law 10837
subst 10836 61 0 885 10838
subst 10815 10816 2 10834 10839
subst 10815 2 0 867 10840
subst 10814 10580 0 10841 10838
mp 10759 10812 10842
subst 658 10581 10441 10758 10843
mp 10571 10577 10844
subst 522 10442 10202 10570 10845
subst 519 520 10202 10846 896
mp 10391 10438 10847
subst 10197 10203 9336 10390 10848
spec 223 12 469
subst 9543 10195 9336 10849 10850
mp 9539 10194 10851
subst 9330 9337 9328 9538 10852
refl 9316
law 10854
subst 9329 9316 9328 10853 10855
+ 54 10579
+ 9328 10857
+ 9327 10579
= 10859 9327
+ 9346 10584
= 10861 9346
+ 54 10584
+ 9351 10863
= 10864 9351
imp 10862 10865
imp 618 10866
+ 563 6909
+ 548 10868
+ 10869 10593
= 10870 8
+ 61 10869
+ 54 10593
+ 10872 10873
= 10874 555
imp 10871 10875
imp 618 10876
all 10877
+ 9368 286
+ 3470 10879
+ 739 10880
+ 563 10881
+ 10882 10603
= 10883 8
+ 61 10882
+ 54 10603
+ 10885 10886
= 10887 243
imp 10884 10888
imp 769 10889
all 10890
all 10891
+ 9389 286
+ 9368 10893
+ 3470 10894
+ 739 10895
+ 10896 113
= 10897 8
+ 61 10896
+ 10899 777
= 10900 243
imp 10898 10901
imp 769 10902
all 10903
all 10904
all 10905
spec 793 9327 806
spec 10906 10579 10907
spec 10892 57 10908
spec 10878 9327 10909
spec 10867 0 10910
mp 618 10911 651
+ 9326 10439
= 10913 9326
+ 9345 10445
= 10915 9345
+ 9417 10638
= 10917 9417
imp 10916 10918
imp 618 10919
+ 10868 10454
= 10921 8
+ 61 10868
+ 10923 10645
= 10924 555
imp 10922 10925
imp 618 10926
all 10927
+ 10881 10464
= 10929 8
+ 61 10881
+ 10931 10653
= 10932 243
imp 10930 10933
imp 769 10934
all 10935
all 10936
+ 10895 113
= 10938 8
+ 61 10895
+ 10940 777
= 10941 243
imp 10939 10942
imp 769 10943
all 10944
all 10945
all 10946
spec 793 9326 806
spec 10947 10439 10948
spec 10937 57 10949
spec 10928 9326 10950
spec 10920 8 10951
mp 618 10952 651
= 6889 6888
= 6899 6898
= 6902 6901
imp 10955 10956
imp 618 10957
+ 6909 6293
= 10959 8
+ 6912 10519
= 10961 555
imp 10960 10962
imp 618 10963
all 10964
+ 10880 9605
= 10966 8
+ 61 10880
+ 10968 10527
= 10969 243
imp 10967 10970
imp 769 10971
all 10972
all 10973
+ 10894 113
= 10975 8
+ 61 10894
+ 10977 777
= 10978 243
imp 10976 10979
imp 769 10980
all 10981
all 10982
all 10983
spec 793 6888 806
spec 10984 3990 10985
spec 10974 57 10986
spec 10965 6888 10987
spec 10958 20 10988
mp 618 10989 651
= 6934 6887
= 6942 6897
= 6945 6944
imp 10992 10993
imp 618 10994
+ 6908 5860
= 10996 8
+ 6953 6333
= 10998 555
imp 10997 10999
imp 618 11000
all 11001
+ 10879 9604
= 11003 8
+ 61 10879
+ 11005 9736
= 11006 243
imp 11004 11007
imp 769 11008
all 11009
all 11010
+ 10893 113
= 11012 8
+ 61 10893
+ 11014 777
= 11015 243
imp 11013 11016
imp 769 11017
all 11018
all 11019
all 11020
spec 793 6887 806
spec 11021 728 11022
spec 11011 57 11023
spec 11002 6887 11024
spec 10995 113 11025
mp 618 11026 651
spec 6970 128 6990
mp 618 11028 651
mp 5243 11029 5273
mp 10991 11027 11030
mp 10954 10990 11031
mp 10914 10953 11032
mp 10860 10912 11033
= 1 10857
= 9317 9328
+ 515 9346
= 9253 11037
+ 11037 0
= 9324 11039
imp 998 11040
imp 11038 11041
= 9278 8
+ 9278 1
= 11044 11
imp 998 11045
imp 11043 11046
all 11047
= 9302 8
+ 9302 20
= 11050 11
imp 213 11051
imp 11049 11052
all 11053
all 11054
spec 220 9317 469
spec 11055 1 11056
spec 11048 9328 11057
spec 11042 10857 11058
= 9253 0
+ 57 9261
+ 57 9252
= 11062 0
+ 534 7037
+ 515 11064
+ 61 11065
+ 10200 11066
+ 10199 11065
= 11068 9327
+ 548 7046
+ 534 11070
+ 10207 11071
= 11072 9346
+ 61 11071
+ 10211 11074
= 11075 9351
imp 11073 11076
imp 532 11077
+ 739 6037
+ 563 11079
+ 548 11080
+ 10218 11081
= 11082 8
+ 61 11081
+ 10222 11084
= 11085 555
imp 11083 11086
imp 532 11087
all 11088
+ 9368 57
+ 3470 11090
+ 739 11091
+ 563 11092
+ 10232 11093
= 11094 8
+ 61 11093
+ 10236 11096
= 11097 243
imp 11095 11098
imp 560 11099
all 11100
all 11101
spec 10258 11065 10259
spec 11102 57 11103
spec 11089 9327 11104
spec 11078 0 11105
mp 532 11106 615
+ 10198 11064
= 11108 9326
+ 10206 11070
= 11110 9345
+ 61 11070
+ 10269 11112
= 11113 9417
imp 11111 11114
imp 532 11115
+ 10217 11080
= 11117 8
+ 61 11080
+ 10277 11119
= 11120 555
imp 11118 11121
imp 532 11122
all 11123
+ 10231 11092
= 11125 8
+ 61 11092
+ 10286 11127
= 11128 243
imp 11126 11129
imp 560 11130
all 11131
all 11132
spec 10303 11064 10304
spec 11133 57 11134
spec 11124 9326 11135
spec 11116 8 11136
mp 532 11137 615
= 7038 6888
= 7047 6898
= 7050 6901
imp 11140 11141
imp 532 11142
+ 3842 11079
= 11144 8
+ 61 11079
+ 3845 11146
= 11147 555
imp 11145 11148
imp 532 11149
all 11150
+ 10230 11091
= 11152 8
+ 61 11091
+ 10324 11154
= 11155 243
imp 11153 11156
imp 560 11157
all 11158
all 11159
+ 10333 580
= 11161 243
imp 10332 11162
imp 560 11163
all 11164
all 11165
all 11166
spec 596 2933 609
spec 11167 7037 11168
spec 11160 57 11169
spec 11151 6888 11170
spec 11143 20 11171
mp 532 11172 615
= 7078 6887
= 7086 6897
= 7089 6944
imp 11175 11176
imp 532 11177
+ 3841 6037
= 11179 8
+ 61 6037
+ 3885 11181
= 11182 555
imp 11180 11183
imp 532 11184
all 11185
+ 10229 11090
= 11187 8
+ 61 11090
+ 10361 11189
= 11190 243
imp 11188 11191
imp 560 11192
all 11193
all 11194
+ 10370 580
= 11196 243
imp 10369 11197
imp 560 11198
all 11199
all 11200
all 11201
spec 596 562 609
spec 11202 2178 11203
spec 11195 57 11204
spec 11186 6887 11205
spec 11178 113 11206
mp 532 11207 615
spec 7111 128 7123
mp 532 11209 615
mp 3899 11210 3927
mp 11174 11208 11211
mp 11139 11173 11212
mp 11109 11138 11213
mp 11069 11107 11214
= 9261 11066
= 9252 0
= 11062 10395
imp 11217 11218
imp 10394 11219
= 9277 0
+ 57 9277
= 11222 11
imp 11221 11223
imp 663 11224
all 11225
spec 675 9261 676
spec 11226 10200 11227
spec 11220 11066 11228
mp 10392 11229 10437
+ 548 562
+ 534 11231
+ 515 11232
+ 61 11233
+ 11234 9782
+ 11233 9781
= 11236 11065
+ 563 576
+ 548 11238
+ 534 11239
+ 11240 9790
= 11241 11071
+ 61 11240
+ 11243 9795
= 11244 11074
imp 11242 11245
imp 618 11246
+ 739 3841
+ 563 11248
+ 548 11249
+ 11250 9802
= 11251 8
+ 61 11250
+ 11253 9807
= 11254 555
imp 11252 11255
imp 618 11256
all 11257
+ 3470 10229
+ 739 11259
+ 563 11260
+ 11261 9816
= 11262 8
+ 61 11261
+ 11264 9822
= 11265 243
imp 11263 11266
imp 769 11267
all 11268
all 11269
+ 9368 10245
+ 3470 11271
+ 739 11272
+ 11273 113
= 11274 8
+ 61 11273
+ 11276 777
= 11277 243
imp 11275 11278
imp 769 11279
all 11280
all 11281
all 11282
spec 793 11233 806
spec 11283 9781 11284
spec 11270 57 11285
spec 11258 11065 11286
spec 11247 0 11287
mp 618 11288 651
+ 11232 9780
= 11290 11064
+ 11239 9789
= 11292 11070
+ 61 11239
+ 11294 9853
= 11295 11112
imp 11293 11296
imp 618 11297
+ 11249 9801
= 11299 8
+ 61 11249
+ 11301 9861
= 11302 555
imp 11300 11303
imp 618 11304
all 11305
+ 11260 9815
= 11307 8
+ 61 11260
+ 11309 9870
= 11310 243
imp 11308 11311
imp 769 11312
all 11313
all 11314
+ 11272 113
= 11316 8
+ 61 11272
+ 11318 777
= 11319 243
imp 11317 11320
imp 769 11321
all 11322
all 11323
all 11324
spec 793 11232 806
spec 11325 9780 11326
spec 11315 57 11327
spec 11306 11064 11328
spec 11298 8 11329
mp 618 11330 651
+ 11231 3447
= 11332 7037
+ 11238 3458
= 11334 7046
+ 61 11238
+ 11336 3462
= 11337 7049
imp 11335 11338
imp 618 11339
+ 11248 3472
= 11341 8
+ 61 11248
+ 11343 3475
= 11344 555
imp 11342 11345
imp 618 11346
all 11347
+ 11259 9814
= 11349 8
+ 61 11259
+ 11351 9908
= 11352 243
imp 11350 11353
imp 769 11354
all 11355
all 11356
+ 11271 113
= 11358 8
+ 61 11271
+ 11360 777
= 11361 243
imp 11359 11362
imp 769 11363
all 11364
all 11365
all 11366
spec 793 11231 806
spec 11367 3447 11368
spec 11357 57 11369
spec 11348 7037 11370
spec 11340 20 11371
mp 618 11372 651
= 565 2178
= 6169 2191
+ 61 576
+ 11376 743
= 11377 7088
imp 11375 11378
imp 618 11379
+ 3841 3471
= 11381 8
+ 61 3841
+ 11383 3507
= 11384 555
imp 11382 11385
imp 618 11386
all 11387
+ 10229 9369
= 11389 8
+ 61 10229
+ 11391 9940
= 11392 243
imp 11390 11393
imp 769 11394
all 11395
all 11396
+ 61 10245
+ 11398 777
= 11399 243
imp 10369 11400
imp 769 11401
all 11402
all 11403
all 11404
spec 793 562 806
spec 11405 564 11406
spec 11397 57 11407
spec 11388 2178 11408
spec 11380 113 11409
mp 618 11410 651
spec 625 128 648
mp 532 11412 615
mp 618 11413 651
mp 11374 11411 11414
mp 11333 11373 11415
mp 11291 11331 11416
mp 11237 11289 11417
= 9260 11234
+ 515 11240
= 9251 11420
+ 11420 0
= 9252 11422
imp 9225 11423
imp 11421 11424
= 9276 8
= 232 0
= 9277 11
imp 11427 11428
imp 11426 11429
all 11430
= 9299 8
+ 9299 20
= 11433 11
imp 213 11434
imp 11432 11435
all 11436
all 11437
spec 220 9260 469
spec 11438 128 11439
spec 11431 11234 11440
spec 11425 9782 11441
= 9251 0
+ 54 11233
+ 11444 10580
+ 11233 10579
= 11446 11233
+ 11240 10584
= 11448 11240
+ 54 11240
+ 11450 10588
= 11451 11243
imp 11449 11452
imp 532 11453
+ 11250 10593
= 11455 8
+ 54 11250
+ 11457 10597
= 11458 555
imp 11456 11459
imp 532 11460
all 11461
+ 11261 10603
= 11463 8
+ 54 11261
+ 11465 10607
= 11466 243
imp 11464 11467
imp 560 11468
all 11469
all 11470
+ 54 11273
+ 11472 580
= 11473 243
imp 11275 11474
imp 560 11475
all 11476
all 11477
all 11478
spec 596 11233 609
spec 11479 10579 11480
spec 11471 57 11481
spec 11462 11233 11482
spec 11454 0 11483
mp 532 11484 615
+ 11232 10439
= 11486 11232
+ 11239 10445
= 11488 11239
+ 11294 10638
= 11490 11294
imp 11489 11491
imp 618 11492
+ 11249 10454
= 11494 8
+ 11301 10645
= 11496 555
imp 11495 11497
imp 618 11498
all 11499
+ 11260 10464
= 11501 8
+ 11309 10653
= 11503 243
imp 11502 11504
imp 769 11505
all 11506
all 11507
spec 11325 10439 11326
spec 11508 57 11509
spec 11500 11232 11510
spec 11493 8 11511
mp 618 11512 651
+ 11231 3990
= 11514 11231
+ 11238 3999
= 11516 11238
+ 11336 6030
= 11518 11336
imp 11517 11519
imp 618 11520
+ 11248 6293
= 11522 8
+ 11343 10519
= 11524 555
imp 11523 11525
imp 618 11526
all 11527
+ 11259 9605
= 11529 8
+ 11351 10527
= 11531 243
imp 11530 11532
imp 769 11533
all 11534
all 11535
spec 11367 3990 11368
spec 11536 57 11537
spec 11528 11231 11538
spec 11521 20 11539
mp 618 11540 651
+ 11376 4032
= 11542 11376
imp 10540 11543
imp 618 11544
+ 11383 6333
= 11546 555
imp 10545 11547
imp 618 11548
all 11549
+ 11391 9736
= 11551 243
imp 10552 11552
imp 769 11553
all 11554
all 11555
spec 11405 728 11406
spec 11556 57 11557
spec 11550 562 11558
spec 11545 113 11559
mp 618 11560 651
mp 10539 11561 10566
mp 11515 11541 11562
mp 11487 11513 11563
mp 11447 11485 11564
= 9259 11444
+ 523 11240
= 9104 11567
+ 11567 0
= 9251 11569
imp 105 11570
imp 11568 11571
= 9275 8
= 9276 11
imp 213 11574
imp 11573 11575
all 11576
= 9298 8
+ 9298 20
= 11579 11
imp 213 11580
imp 11578 11581
all 11582
all 11583
spec 220 9259 469
spec 11584 0 11585
spec 11577 11444 11586
spec 11572 10580 11587
= 9104 0
+ 523 11232
+ 54 11590
+ 11591 10578
+ 11590 10440
= 11593 11233
+ 225 11239
+ 11595 10446
= 11596 11240
+ 54 11595
+ 11598 10587
= 11599 11450
imp 11597 11600
imp 758 11601
+ 546 11249
+ 11603 10455
= 11604 8
+ 54 11603
+ 11606 10596
= 11607 932
imp 11605 11608
imp 758 11609
all 11610
+ 561 11260
+ 11612 10465
= 11613 8
+ 54 11612
+ 11615 10606
= 11616 243
imp 11614 11617
imp 937 11618
all 11619
all 11620
+ 575 11272
+ 11622 113
= 11623 8
+ 54 11622
+ 11625 777
= 11626 243
imp 11624 11627
imp 937 11628
all 11629
all 11630
all 11631
spec 961 11590 962
spec 11632 10440 11633
spec 11621 1 11634
spec 11611 11233 11635
spec 11602 0 11636
mp 758 11637 813
+ 54 11239
+ 11639 10484
= 11640 11294
imp 11489 11641
imp 532 11642
+ 54 11249
+ 11644 10491
= 11645 555
imp 11495 11646
imp 532 11647
all 11648
+ 54 11260
+ 11650 10499
= 11651 243
imp 11502 11652
imp 560 11653
all 11654
all 11655
+ 54 11272
+ 11657 580
= 11658 243
imp 11317 11659
imp 560 11660
all 11661
all 11662
all 11663
spec 596 11232 609
spec 11664 10439 11665
spec 11656 57 11666
spec 11649 11232 11667
spec 11643 8 11668
mp 532 11669 615
mp 11487 11670 11563
mp 11594 11638 11671
= 383 11591
+ 523 11595
= 9023 11674
+ 11674 0
= 9104 11676
imp 213 11677
imp 11675 11678
= 9274 8
= 9275 11
imp 1103 11681
imp 11680 11682
all 11683
= 9297 8
+ 9297 20
= 11686 11
imp 213 11687
imp 11685 11688
all 11689
all 11690
spec 220 383 469
spec 11691 8 11692
spec 11684 11591 11693
spec 11679 10578 11694
= 9023 0
+ 57 236
= 11697 0
+ 534 3448
+ 523 11699
+ 54 11700
+ 10200 11701
+ 10199 11700
= 11703 11590
+ 548 3459
+ 225 11705
+ 10207 11706
= 11707 11595
+ 54 11706
+ 10211 11709
= 11710 11598
imp 11708 11711
imp 758 11712
+ 563 6811
+ 546 11714
+ 10218 11715
= 11716 8
+ 54 11715
+ 10222 11718
= 11719 932
imp 11717 11720
imp 758 11721
all 11722
+ 739 9817
+ 561 11724
+ 10232 11725
= 11726 8
+ 54 11725
+ 10236 11728
= 11729 243
imp 11727 11730
imp 937 11731
all 11732
all 11733
+ 10251 777
= 11735 243
imp 10250 11736
imp 937 11737
all 11738
all 11739
all 11740
spec 961 10199 962
spec 11741 11700 11742
spec 11734 1 11743
spec 11723 11590 11744
spec 11713 0 11745
mp 758 11746 813
+ 10198 11699
= 11748 11232
+ 10206 11705
= 11750 11239
+ 54 11705
+ 10269 11752
= 11753 11639
imp 11751 11754
imp 758 11755
+ 10217 11714
= 11757 8
+ 54 11714
+ 10277 11759
= 11760 932
imp 11758 11761
imp 758 11762
all 11763
+ 10231 11724
= 11765 8
+ 54 11724
+ 10286 11767
= 11768 243
imp 11766 11769
imp 937 11770
all 11771
all 11772
+ 10296 777
= 11774 243
imp 10295 11775
imp 937 11776
all 11777
all 11778
all 11779
spec 961 10198 962
spec 11780 11699 11781
spec 11773 1 11782
spec 11764 11232 11783
spec 11756 8 11784
mp 758 11785 813
+ 2933 3448
= 11787 11231
+ 2946 3459
= 11789 11238
+ 3833 7557
= 11791 11336
imp 11790 11792
imp 532 11793
+ 3842 6811
= 11795 8
+ 3845 7565
= 11797 555
imp 11796 11798
imp 532 11799
all 11800
+ 10230 9817
= 11802 8
+ 61 9817
+ 10324 11804
= 11805 243
imp 11803 11806
imp 560 11807
all 11808
all 11809
spec 11167 3448 11168
spec 11810 57 11811
spec 11801 11231 11812
spec 11794 20 11813
mp 532 11814 615
+ 579 1056
= 11816 11376
imp 10540 11817
imp 532 11818
+ 3885 6841
= 11820 555
imp 10545 11821
imp 532 11822
all 11823
+ 10361 9941
= 11825 243
imp 10552 11826
imp 560 11827
all 11828
all 11829
spec 11202 728 11203
spec 11830 57 11831
spec 11824 562 11832
spec 11819 113 11833
mp 532 11834 615
mp 10539 11835 10566
mp 11788 11815 11836
mp 11749 11786 11837
mp 11704 11747 11838
= 214 11701
= 11697 10395
imp 3414 11841
imp 10394 11842
+ 57 3095
= 11844 11
imp 9779 11845
imp 663 11846
all 11847
spec 675 214 676
spec 11848 10200 11849
spec 11843 11701 11850
mp 10392 11851 10437
+ 9785 9573
+ 9784 9572
= 11854 11700
+ 9792 9580
= 11856 11706
+ 9796 9584
= 11858 11709
imp 11857 11859
imp 758 11860
+ 9804 9592
= 11862 8
+ 9808 9596
= 11864 932
imp 11863 11865
imp 758 11866
all 11867
+ 9819 9607
= 11869 8
+ 9823 9611
= 11871 243
imp 11870 11872
imp 937 11873
all 11874
all 11875
+ 9368 10614
+ 3840 11877
+ 575 11878
+ 11879 113
= 11880 8
+ 54 11879
+ 11882 777
= 11883 243
imp 11881 11884
imp 937 11885
all 11886
all 11887
all 11888
spec 961 9784 962
spec 11889 9572 11890
spec 11876 1 11891
spec 11868 11700 11892
spec 11861 0 11893
mp 758 11894 813
+ 9783 9571
= 11896 11699
+ 9791 9579
= 11898 11705
+ 9854 9641
= 11900 11752
imp 11899 11901
imp 758 11902
+ 9803 9591
= 11904 8
+ 9862 9649
= 11906 932
imp 11905 11907
imp 758 11908
all 11909
+ 9818 9606
= 11911 8
+ 9871 9658
= 11913 243
imp 11912 11914
imp 937 11915
all 11916
all 11917
+ 11878 113
= 11919 8
+ 54 11878
+ 11921 777
= 11922 243
imp 11920 11923
imp 937 11924
all 11925
all 11926
all 11927
spec 961 9783 962
spec 11928 9571 11929
spec 11918 1 11930
spec 11910 11699 11931
spec 11903 8 11932
mp 758 11933 813
= 7671 3448
= 7678 3459
= 7680 7557
imp 11936 11937
imp 532 11938
+ 6811 6293
= 11940 8
+ 6814 7254
= 11942 555
imp 11941 11943
imp 532 11944
all 11945
+ 9817 9605
= 11947 8
+ 9909 9700
= 11949 243
imp 11948 11950
imp 560 11951
all 11952
all 11953
+ 11877 113
= 11955 8
+ 54 11877
+ 11957 580
= 11958 243
imp 11956 11959
imp 560 11960
all 11961
all 11962
all 11963
spec 596 3448 609
spec 11964 3990 11965
spec 11954 57 11966
spec 11946 3448 11967
spec 11939 20 11968
mp 532 11969 615
= 7700 1056
imp 10716 11971
imp 618 11972
+ 6841 6333
= 11974 555
imp 10722 11975
imp 618 11976
all 11977
+ 9941 9736
= 11979 243
imp 10729 11980
imp 769 11981
all 11982
all 11983
+ 61 10614
+ 11985 777
= 11986 243
imp 10737 11987
imp 769 11988
all 11989
all 11990
all 11991
spec 793 728 806
spec 11992 728 11993
spec 11984 57 11994
spec 11978 728 11995
spec 11973 113 11996
mp 618 11997 651
mp 10715 11998 10754
mp 11935 11970 11999
mp 11897 11934 12000
mp 11855 11895 12001
= 128 10061
+ 10061 0
= 236 12004
imp 1103 12005
imp 12003 12006
= 3095 11
imp 4652 12008
imp 3538 12009
all 12010
+ 232 20
= 12012 11
imp 213 12013
imp 9974 12014
all 12015
all 12016
spec 220 113 469
spec 12017 20 12018
spec 12011 9785 12019
spec 12007 9573 12020
mp 9966 12021 10130
mp 9755 12022 10191
subst 3414 11853 11701 12002 12023
mp 11840 11852 12024
subst 11698 11702 11591 11839 12025
spec 223 214 469
subst 11696 665 11591 12026 12027
mp 11673 11695 12028
mp 10760 12029 10811
subst 11589 11592 11444 11672 12030
mp 11566 11588 12031
mp 10759 12032 10842
subst 11443 11445 11234 11565 12033
mp 11419 11442 12034
mp 9967 12035 10059
subst 11217 11235 11066 11418 12036
mp 11216 11230 12037
subst 11063 11067 9328 11215 12038
spec 223 9261 469
subst 11060 11061 9328 12039 12040
mp 11036 11059 12041
= 1 10579
spec 1012 10579 1013
= 1 10439
spec 1017 10439 1018
= 1 3990
spec 6408 3990 6409
= 1 728
= 1 3794
imp 998 12050
spec 10420 1 10421
spec 12051 728 12052
= 1 10417
imp 998 12054
spec 10429 1 10430
spec 12055 1 12056
mp 1015 12057 1021
mp 12049 12053 12058
mp 12047 12048 12059
mp 12045 12046 12060
mp 12043 12044 12061
mp 11035 12042 12062
subst 9325 10858 9328 11034 12063
subst 9325 9328 9316 10856 12064
mp 9322 9323 12065
intro 12066
mp 9273 9320 12067
+ 9263 0
= 12069 9251
imp 12070 95
all 12071
imp 12072 95
+ 9280 0
= 12074 9276
imp 12075 95
all 12076
imp 12077 95
+ 9276 8
= 9286 12079
imp 12080 95
all 12081
imp 12082 95
imp 9242 12083
imp 12078 12084
+ 9555 0
= 12086 9299
imp 12087 95
all 12088
imp 12089 95
+ 9557 0
+ 9299 8
= 12091 12092
imp 12093 95
all 12094
imp 12095 95
imp 109 12096
imp 12090 12097
all 12098
+ 9388 9300
+ 12100 232
+ 12101 0
= 12102 113
imp 12103 95
all 12104
imp 12105 95
+ 12101 20
+ 12107 0
= 12108 136
imp 12109 95
all 12110
imp 12111 95
imp 109 12112
imp 12106 12113
all 12114
all 12115
spec 145 7652 469
spec 12116 9260 12117
spec 12099 9315 12118
spec 12085 128 12119
= 5531 9104
imp 12121 95
all 12122
imp 12123 95
= 5545 9275
imp 12125 95
all 12126
imp 12127 95
+ 9275 8
= 12074 12129
imp 12130 95
all 12131
imp 12132 95
imp 6485 12133
imp 12128 12134
+ 9554 0
= 12136 9298
imp 12137 95
all 12138
imp 12139 95
+ 9769 0
+ 9298 8
= 12141 12142
imp 12143 95
all 12144
imp 12145 95
imp 109 12146
imp 12140 12147
all 12148
+ 12100 0
= 12150 113
imp 12151 95
all 12152
imp 12153 95
+ 12100 20
+ 12155 0
= 12156 136
imp 12157 95
all 12158
imp 12159 95
imp 109 12160
imp 12154 12161
all 12162
all 12163
spec 145 236 469
spec 12164 9259 12165
spec 12149 20 12166
spec 12135 0 12167
= 129 20
imp 12169 95
all 12170
imp 12171 95
= 6530 9023
imp 12173 95
all 12174
imp 12175 95
= 9216 9274
imp 12177 95
all 12178
imp 12179 95
= 6530 8
imp 12181 95
all 12182
imp 12183 95
+ 9274 8
= 5545 12185
imp 12186 95
all 12187
imp 12188 95
imp 12184 12189
imp 12180 12190
+ 9300 0
= 12192 9297
imp 12193 95
all 12194
imp 12195 95
+ 9980 0
+ 9297 8
= 12197 12198
imp 12199 95
all 12200
imp 12201 95
imp 109 12202
imp 12196 12203
all 12204
+ 9388 0
= 12206 113
imp 12207 95
all 12208
imp 12209 95
+ 9388 20
+ 12211 0
= 12212 136
imp 12213 95
all 12214
imp 12215 95
imp 109 12216
imp 12210 12217
all 12218
all 12219
spec 145 128 469
spec 12220 383 12221
spec 12205 113 12222
spec 12191 8 12223
imp 9225 9220
spec 111 128 469
spec 12225 383 12226
mp 384 12227 469
mp 12176 12224 12228
imp 4652 12184
spec 111 113 469
spec 12230 8 12231
mp 212 12232 469
mp 12172 12229 12233
mp 12124 12168 12234
imp 1103 6485
spec 111 20 469
spec 12236 0 12237
mp 213 12238 469
mp 122 12235 12239
mp 12073 12120 12240
mp 9235 12241 469
mp 9269 12068 12242
mp 9258 9262 12243
intro 12244
mp 9236 9250 12245
mp 9215 9229 12246
s 233
+ 12248 0
= 12249 394
imp 12250 95
all 12251
imp 12252 95
imp 12253 95
s 232
+ 12255 0
= 12256 8
imp 12257 95
all 12258
imp 12259 95
imp 12260 95
imp 12261 9224
spec 280 128 469
spec 12262 12 12263
+ 9263 394
s 12265
+ 12266 0
= 12267 12265
imp 12268 95
all 12269
imp 12270 95
+ 7652 12
spec 173 12272 469
+ 9251 12248
+ 12274 0
= 12275 12265
imp 12276 95
all 12277
imp 12278 95
= 12267 12274
imp 12280 95
all 12281
imp 12282 95
+ 9280 383
s 12284
+ 12285 0
+ 9276 12255
= 12286 12287
imp 12288 95
all 12289
imp 12290 95
+ 12287 0
= 12292 8
imp 12293 95
all 12294
imp 12295 95
= 12286 8
imp 12297 95
all 12298
imp 12299 95
imp 12296 12300
imp 12291 12301
+ 9555 9023
s 12303
+ 12304 0
= 12305 20
imp 12306 95
all 12307
imp 12308 95
= 12305 8
imp 12310 95
all 12311
imp 12312 95
imp 109 12313
imp 12309 12314
all 12315
s 128
+ 9260 12317
s 12272
spec 126 12319 469
spec 12316 12318 12320
spec 12302 12272 12321
+ 12319 1
= 12323 12318
spec 12281 1 469
+ 12266 1
= 12326 0
= 0 12274
= 12274 0
+ 546 2178
+ 225 12330
+ 523 12331
+ 54 12332
+ 11234 12333
+ 11233 12332
= 12335 9327
+ 561 2191
+ 546 12337
+ 225 12338
+ 11240 12339
= 12340 9346
+ 54 12339
+ 11243 12342
= 12343 9351
imp 12341 12344
imp 618 12345
+ 575 6037
+ 561 12347
+ 546 12348
+ 11250 12349
= 12350 8
+ 54 12349
+ 11253 12352
= 12353 555
imp 12351 12354
imp 618 12355
all 12356
+ 3840 11090
+ 575 12358
+ 561 12359
+ 11261 12360
= 12361 8
+ 54 12360
+ 11264 12363
= 12364 243
imp 12362 12365
imp 769 12366
all 12367
all 12368
spec 11283 12332 11284
spec 12369 57 12370
spec 12357 9327 12371
spec 12346 0 12372
mp 618 12373 651
+ 11232 12331
= 12375 9326
+ 11239 12338
= 12377 9345
+ 54 12338
+ 11294 12379
= 12380 9417
imp 12378 12381
imp 618 12382
+ 11249 12348
= 12384 8
+ 54 12348
+ 11301 12386
= 12387 555
imp 12385 12388
imp 618 12389
all 12390
+ 11260 12359
= 12392 8
+ 54 12359
+ 11309 12394
= 12395 243
imp 12393 12396
imp 769 12397
all 12398
all 12399
spec 11325 12331 11326
spec 12400 57 12401
spec 12391 9326 12402
spec 12383 8 12403
mp 618 12404 651
+ 11231 12330
= 12406 6888
+ 11238 12337
= 12408 6898
+ 54 12337
+ 11336 12410
= 12411 6901
imp 12409 12412
imp 618 12413
+ 11248 12347
= 12415 8
+ 54 12347
+ 11343 12417
= 12418 555
imp 12416 12419
imp 618 12420
all 12421
+ 11259 12358
= 12423 8
+ 54 12358
+ 11351 12425
= 12426 243
imp 12424 12427
imp 769 12428
all 12429
all 12430
spec 11367 12330 11368
spec 12431 57 12432
spec 12422 6888 12433
spec 12414 20 12434
mp 618 12435 651
+ 54 2191
+ 11376 12437
= 12438 6944
imp 11175 12439
imp 618 12440
+ 54 6037
+ 11383 12442
= 12443 555
imp 11180 12444
imp 618 12445
all 12446
+ 54 11090
+ 11391 12448
= 12449 243
imp 11188 12450
imp 769 12451
all 12452
all 12453
spec 11405 2178 11406
spec 12454 57 12455
spec 12447 6887 12456
spec 12441 113 12457
mp 618 12458 651
mp 11174 12459 11211
mp 12407 12436 12460
mp 12376 12405 12461
mp 12336 12374 12462
= 12317 12333
= 12248 0
= 12274 11422
imp 12465 12466
imp 11421 12467
= 12255 0
= 12287 11
imp 12469 12470
imp 11426 12471
all 12472
spec 11438 12317 11439
spec 12473 11234 12474
spec 12468 12333 12475
mp 11419 12476 12034
+ 57 128
= 794 0
+ 10200 9782
+ 10199 9781
= 12481 12332
+ 10207 9790
= 12483 12339
+ 10211 9795
= 12485 12342
imp 12484 12486
imp 758 12487
+ 10218 9802
= 12489 8
+ 10222 9807
= 12491 932
imp 12490 12492
imp 758 12493
all 12494
+ 10232 9816
= 12496 8
+ 10236 9822
= 12498 243
imp 12497 12499
imp 937 12500
all 12501
all 12502
spec 11741 9781 11742
spec 12503 1 12504
spec 12495 12332 12505
spec 12488 0 12506
mp 758 12507 813
+ 10198 9780
= 12509 12331
+ 10206 9789
= 12511 12338
+ 10269 9853
= 12513 12379
imp 12512 12514
imp 758 12515
+ 10217 9801
= 12517 8
+ 10277 9861
= 12519 932
imp 12518 12520
imp 758 12521
all 12522
+ 10231 9815
= 12524 8
+ 10286 9870
= 12526 243
imp 12525 12527
imp 937 12528
all 12529
all 12530
spec 11780 9780 11781
spec 12531 1 12532
spec 12523 12331 12533
spec 12516 8 12534
mp 758 12535 813
+ 2933 3447
= 12537 12330
+ 2946 3458
= 12539 12337
+ 3833 3462
= 12541 12410
imp 12540 12542
imp 758 12543
+ 3842 3472
= 12545 8
+ 3845 3475
= 12547 932
imp 12546 12548
imp 758 12549
all 12550
+ 10230 9814
= 12552 8
+ 10324 9908
= 12554 243
imp 12553 12555
imp 937 12556
all 12557
all 12558
spec 10340 3447 10341
spec 12559 1 12560
spec 12551 12330 12561
spec 12544 20 12562
mp 758 12563 813
+ 579 743
= 12565 12437
imp 11375 12566
imp 758 12567
+ 3885 3507
= 12569 932
imp 11382 12570
imp 758 12571
all 12572
+ 10361 9940
= 12574 243
imp 11390 12575
imp 937 12576
all 12577
all 12578
spec 10377 564 10378
spec 12579 1 12580
spec 12573 2178 12581
spec 12568 113 12582
mp 758 12583 813
mp 11374 12584 11414
mp 12538 12564 12585
mp 12510 12536 12586
mp 12482 12508 12587
= 794 10395
imp 9225 12589
imp 10394 12590
+ 57 232
= 12592 11
imp 11427 12593
imp 663 12594
all 12595
spec 675 128 676
spec 12596 10200 12597
spec 12591 9782 12598
mp 10392 12599 10437
mp 9967 12600 10059
subst 12479 12480 12333 12588 12601
spec 223 128 469
subst 12465 12478 12333 12602 12603
mp 12464 12477 12604
subst 12329 12334 9328 12463 12605
refl 12318
law 12607
subst 12328 12318 9328 12606 12608
= 12319 9328
= 12266 11037
= 12326 11039
imp 998 12612
imp 12611 12613
= 12285 8
+ 12285 1
= 12616 11
imp 998 12617
imp 12615 12618
all 12619
= 12304 8
+ 12304 20
= 12622 11
imp 213 12623
imp 12621 12624
all 12625
all 12626
spec 220 12319 469
spec 12627 1 12628
spec 12620 9328 12629
spec 12614 10857 12630
= 12266 0
+ 57 12272
+ 57 12265
= 12634 0
= 12272 11066
= 12265 0
= 12634 10395
imp 12637 12638
imp 10394 12639
= 12284 0
+ 57 12284
= 12642 11
imp 12641 12643
imp 663 12644
all 12645
spec 675 12272 676
spec 12646 10200 12647
spec 12640 11066 12648
mp 10392 12649 10437
+ 9333 10202
+ 9332 10201
= 12652 11065
+ 9341 10208
= 12654 11071
+ 9348 10212
= 12656 11074
imp 12655 12657
imp 532 12658
+ 9356 10219
= 12660 8
+ 9361 10223
= 12662 555
imp 12661 12663
imp 532 12664
all 12665
+ 9372 10233
= 12667 8
+ 9380 10237
= 12669 243
imp 12668 12670
imp 560 12671
all 12672
all 12673
spec 9403 10201 9404
spec 12674 57 12675
spec 12666 11065 12676
spec 12659 0 12677
mp 532 12678 615
+ 9331 10198
= 12680 11064
+ 9340 10206
= 12682 11070
+ 9414 10270
= 12684 11112
imp 12683 12685
imp 532 12686
+ 9355 10217
= 12688 8
+ 9423 10278
= 12690 555
imp 12689 12691
imp 532 12692
all 12693
+ 9371 10231
= 12695 8
+ 9432 10287
= 12697 243
imp 12696 12698
imp 560 12699
all 12700
all 12701
spec 9449 10198 9450
spec 12702 57 12703
spec 12694 11064 12704
spec 12687 8 12705
mp 532 12706 615
+ 3300 2933
= 12708 7037
+ 3310 2946
= 12710 7046
+ 6674 3833
= 12712 7049
imp 12711 12713
imp 618 12714
+ 6681 3842
= 12716 8
+ 6684 3845
= 12718 555
imp 12717 12719
imp 618 12720
all 12721
+ 9370 10230
= 12723 8
+ 9470 10324
= 12725 243
imp 12724 12726
imp 769 12727
all 12728
all 12729
spec 9487 2933 9488
spec 12730 57 12731
spec 12722 7037 12732
spec 12715 20 12733
mp 618 12734 651
= 5752 2178
= 5759 2191
+ 3365 579
= 12738 7088
imp 12737 12739
imp 618 12740
+ 3471 3841
= 12742 8
+ 6722 3885
= 12744 555
imp 12743 12745
imp 618 12746
all 12747
+ 9369 10229
= 12749 8
+ 9508 10361
= 12751 243
imp 12750 12752
imp 769 12753
all 12754
all 12755
spec 9525 562 9526
spec 12756 57 12757
spec 12748 2178 12758
spec 12741 113 12759
mp 618 12760 651
spec 5785 128 5798
mp 618 12762 651
mp 532 12763 615
mp 12736 12761 12764
mp 12709 12735 12765
mp 12681 12707 12766
mp 12653 12679 12767
= 12265 9544
imp 519 12769
imp 9542 12770
= 12284 11
imp 10399 12772
imp 9548 12773
all 12774
spec 9562 12 9563
spec 12775 9333 12776
spec 12771 10202 12777
mp 9540 12778 10193
mp 10391 12779 10847
subst 12637 12651 11066 12768 12780
mp 12636 12650 12781
subst 12635 11067 9328 11215 12782
spec 223 12272 469
subst 12632 12633 9328 12783 12784
mp 12610 12631 12785
mp 11035 12786 12062
subst 12327 10858 9328 11034 12787
subst 12327 9328 12318 12609 12788
mp 12324 12325 12789
intro 12790
mp 12283 12322 12791
+ 9251 0
= 12793 9263
imp 12794 95
all 12795
imp 12796 95
+ 9276 0
= 12798 9280
imp 12799 95
all 12800
imp 12801 95
+ 9280 8
= 12292 12803
imp 12804 95
all 12805
imp 12806 95
imp 12260 12807
imp 12802 12808
+ 9299 0
= 12810 9555
imp 12811 95
all 12812
imp 12813 95
+ 11433 0
+ 9555 8
= 12815 12816
imp 12817 95
all 12818
imp 12819 95
imp 109 12820
imp 12814 12821
all 12822
s 9554
+ 12824 233
+ 12825 128
+ 12826 0
= 12827 113
imp 12828 95
all 12829
imp 12830 95
+ 12826 20
+ 12832 0
= 12833 136
imp 12834 95
all 12835
imp 12836 95
imp 109 12837
imp 12831 12838
all 12839
all 12840
spec 145 9260 469
spec 12841 7652 12842
spec 12823 12317 12843
spec 12809 12 12844
= 11 113
imp 12846 95
all 12847
imp 12848 95
+ 9104 0
= 12850 3095
imp 12851 95
all 12852
imp 12853 95
+ 9275 0
= 12855 234
imp 12856 95
all 12857
imp 12858 95
+ 234 8
= 12798 12860
imp 12861 95
all 12862
imp 12863 95
imp 109 12864
imp 12859 12865
+ 9298 0
= 12867 9554
imp 12868 95
all 12869
imp 12870 95
+ 11579 0
+ 9554 8
= 12872 12873
imp 12874 95
all 12875
imp 12876 95
imp 109 12877
imp 12871 12878
all 12879
+ 12825 0
= 12881 113
imp 12882 95
all 12883
imp 12884 95
+ 12825 20
+ 12886 0
= 12887 136
imp 12888 95
all 12889
imp 12890 95
imp 109 12891
imp 12885 12892
all 12893
all 12894
spec 145 9259 469
spec 12895 236 12896
spec 12880 0 12897
spec 12866 20 12898
= 28 128
imp 12900 95
all 12901
imp 12902 95
= 9024 233
imp 12904 95
all 12905
imp 12906 95
+ 9274 0
= 12908 232
imp 12909 95
all 12910
imp 12911 95
+ 232 8
= 12855 12913
imp 12914 95
all 12915
imp 12916 95
imp 122 12917
imp 12912 12918
+ 9297 0
= 12920 9300
imp 12921 95
all 12922
imp 12923 95
+ 11686 0
+ 9300 8
= 12925 12926
imp 12927 95
all 12928
imp 12929 95
imp 109 12930
imp 12924 12931
all 12932
+ 12824 0
= 12934 113
imp 12935 95
all 12936
imp 12937 95
+ 12824 20
+ 12939 0
= 12940 136
imp 12941 95
all 12942
imp 12943 95
imp 109 12944
imp 12938 12945
all 12946
all 12947
spec 145 383 469
spec 12948 128 12949
spec 12933 8 12950
spec 12919 113 12951
= 383 128
= 12908 8
imp 12954 95
all 12955
imp 12956 95
imp 11696 12957
spec 111 383 469
spec 12958 128 12959
= 0 233
refl 128
law 12962
subst 12961 128 383 469 12963
mp 12953 12960 12964
mp 12907 12952 12965
= 8 113
imp 213 122
spec 111 8 469
spec 12968 113 12969
= 0 128
refl 113
law 12972
subst 12971 113 8 469 12973
mp 12967 12970 12974
mp 12903 12966 12975
mp 12854 12899 12976
= 0 20
spec 111 0 469
spec 110 20 12979
= 0 113
refl 20
law 12982
subst 12981 20 0 469 12983
mp 12978 12980 12984
mp 12849 12977 12985
mp 12797 12845 12986
mp 12253 12987 469
mp 12279 12792 12988
mp 12271 12273 12989
intro 12990
mp 12254 12264 12991
mp 9211 12247 12992
intro 12993
intro 12994
intro 12995
gen 12996
gen 12997
gen 12998
gen 12999
gen 13000
mp 393 469 13001
+ 214 8
+ 13003 286
+ 13004 0
s 9259
= 13005 13006
imp 13007 95
all 13008
imp 13009 95
+ 13006 0
= 13011 13004
imp 13012 95
all 13013
imp 13014 95
s 9104
+ 13016 0
= 13017 8
imp 13018 95
all 13019
imp 13020 95
= 11 13016
imp 13022 95
all 13023
imp 13024 95
= 13006 0
imp 13025 13026
imp 13021 13027
spec 203 396 469
spec 13028 397 13029
s 13004
+ 13031 0
= 13032 13006
imp 13033 95
all 13034
imp 13035 95
imp 13036 95
+ 7652 286
s 13038
+ 13039 0
= 13040 8
imp 13041 95
all 13042
imp 13043 95
imp 13044 95
= 11 13038
imp 13046 95
all 13047
imp 13048 95
imp 13045 13049
spec 280 397 469
spec 13050 396 13051
s 13006
+ 13053 0
= 13054 13006
imp 13055 95
all 13056
imp 13057 95
spec 173 396 469
= 13054 13031
imp 13060 95
all 13061
imp 13062 95
s 13016
+ 13064 0
= 13065 13039
imp 13066 95
all 13067
imp 13068 95
= 13065 8
imp 13070 95
all 13071
imp 13072 95
imp 13044 13073
imp 13069 13074
s 9275
s 13076
+ 13077 0
= 13078 20
imp 13079 95
all 13080
imp 13081 95
= 13078 8
imp 13083 95
all 13084
imp 13085 95
imp 109 13086
imp 13082 13087
all 13088
s 397
s 396
spec 126 13091 469
spec 13089 13090 13092
spec 13075 396 13093
+ 13091 1
= 13095 13090
spec 13061 1 469
+ 13053 1
= 13098 0
+ 534 287
+ 515 13100
+ 61 13101
= 0 13031
= 13031 0
+ 57 397
+ 57 13004
= 13106 0
+ 3809 6647
+ 656 6646
= 13109 13101
+ 2918 6656
+ 548 287
+ 534 13112
= 13111 13113
+ 3817 6660
+ 61 13113
= 13115 13116
imp 13114 13117
imp 532 13118
+ 2933 6888
= 13120 8
+ 3825 6891
= 13122 555
imp 13121 13123
imp 532 13124
all 13125
+ 2946 6898
= 13127 8
+ 3833 6901
= 13129 243
imp 13128 13130
imp 560 13131
all 13132
all 13133
spec 7062 6646 7063
spec 13134 57 13135
spec 13126 13101 13136
spec 13119 0 13137
mp 532 13138 615
+ 533 6645
= 13140 13100
+ 547 6655
= 13142 13112
+ 552 6703
+ 61 13112
= 13144 13145
imp 13143 13146
imp 532 13147
+ 562 6887
= 13149 8
+ 567 6936
= 13151 555
imp 13150 13152
imp 532 13153
all 13154
+ 576 6897
= 13156 8
+ 579 6944
= 13158 243
imp 13157 13159
imp 560 13160
all 13161
all 13162
spec 7101 6645 7102
spec 13163 57 13164
spec 13155 13100 13165
spec 13148 8 13166
mp 532 13167 615
+ 57 286
= 13169 287
+ 619 6739
+ 61 287
= 13171 13172
imp 13170 13173
imp 532 13174
= 13169 8
= 13171 555
imp 13176 13177
imp 532 13178
all 13179
= 13171 243
imp 13176 13181
imp 560 13182
all 13183
all 13184
spec 644 286 645
spec 13185 57 13186
spec 13180 287 13187
spec 13175 20 13188
mp 532 13189 615
= 13169 0
+ 286 57
= 13192 0
s 5242
= 13194 177
refl 13194
law 13196
subst 13195 5242 286 5273 13197
addS 286 1
law 13199
subst 13193 13194 287 13198 13200
spec 2287 286 2288
subst 13191 13192 287 13201 13202
mp 13170 13190 13203
mp 13141 13168 13204
mp 13110 13139 13205
= 397 6647
= 13004 0
= 13106 3934
imp 13208 13209
imp 3933 13210
= 13038 0
+ 57 13038
= 13213 11
imp 13212 13214
imp 663 13215
all 13216
spec 675 397 676
spec 13217 3809 13218
spec 13211 6647 13219
mp 3931 13220 3954
= 22 6650
= 13003 6763
= 13004 6765
imp 3777 13224
imp 13223 13225
= 7652 8
= 13038 11
imp 3777 13228
imp 13227 13229
all 13230
= 9263 8
+ 9263 20
= 13233 11
imp 213 13234
imp 13232 13235
all 13236
all 13237
spec 220 22 469
spec 13238 286 13239
spec 13231 6650 13240
spec 13226 3780 13241
= 13003 0
+ 3286 4056
+ 3285 3977
= 13245 3285
+ 3292 3982
= 13247 3292
+ 3295 4062
= 13249 6658
imp 13248 13250
imp 532 13251
= 9681 8
+ 3303 4069
= 13254 555
imp 13253 13255
imp 532 13256
all 13257
= 9683 8
= 9685 243
imp 13259 13260
imp 560 13261
all 13262
all 13263
+ 9691 580
= 13265 243
imp 6683 13266
imp 560 13267
all 13268
all 13269
all 13270
spec 596 3285 609
spec 13271 3977 13272
spec 13264 57 13273
spec 13258 3285 13274
spec 13252 0 13275
mp 532 13276 615
+ 553 930
= 13278 553
imp 3489 13279
imp 618 13280
+ 568 940
= 13282 555
imp 730 13283
imp 618 13284
all 13285
= 9723 243
imp 3498 13287
imp 769 13288
all 13289
all 13290
spec 6729 709 6730
spec 13291 57 13292
spec 13286 535 13293
spec 13281 8 13294
mp 618 13295 651
mp 711 13296 3523
mp 13246 13277 13297
+ 523 3292
= 214 13299
+ 13299 0
= 13003 13301
imp 105 13302
imp 13300 13303
= 3095 8
= 8336 11
imp 213 13306
imp 13305 13307
all 13308
all 13309
spec 220 21 469
spec 13310 0 13311
spec 7656 3286 13312
spec 13304 4056 13313
mp 3408 13314 3629
mp 4117 13315 4149
subst 13243 13244 6650 13298 13316
mp 13222 13242 13317
mp 5278 13318 3805
subst 13208 6651 6647 6761 13319
mp 13207 13221 13320
subst 13107 13108 13102 13206 13321
spec 223 397 469
subst 13104 13105 13102 13322 13323
refl 13090
law 13325
subst 13103 13090 13102 13324 13326
+ 13102 6005
+ 13101 3977
= 13329 13101
+ 13113 3982
= 13331 13113
+ 13116 6011
= 13333 13116
imp 13332 13334
imp 618 13335
+ 563 287
+ 548 13337
+ 13338 3990
= 13339 8
+ 61 13338
+ 13341 6020
= 13342 555
imp 13340 13343
imp 618 13344
all 13345
+ 739 287
+ 563 13347
+ 13348 3999
= 13349 8
+ 61 13348
+ 13351 6030
= 13352 243
imp 13350 13353
imp 769 13354
all 13355
all 13356
+ 3470 287
+ 739 13358
+ 13359 113
= 13360 8
+ 61 13359
+ 13362 777
= 13363 243
imp 13361 13364
imp 769 13365
all 13366
all 13367
all 13368
spec 793 13101 806
spec 13369 3977 13370
spec 13357 57 13371
spec 13346 13101 13372
spec 13336 0 13373
mp 618 13374 651
+ 13100 709
= 13376 13100
+ 13112 718
= 13378 13112
+ 13145 930
= 13380 13145
imp 13379 13381
imp 618 13382
+ 13337 728
= 13384 8
+ 61 13337
+ 13386 940
= 13387 555
imp 13385 13388
imp 618 13389
all 13390
+ 13347 1053
= 13392 8
+ 61 13347
+ 13394 4032
= 13395 243
imp 13393 13396
imp 769 13397
all 13398
all 13399
+ 13358 113
= 13401 8
+ 61 13358
+ 13403 777
= 13404 243
imp 13402 13405
imp 769 13406
all 13407
all 13408
all 13409
spec 793 13100 806
spec 13410 709 13411
spec 13400 57 13412
spec 13391 13100 13413
spec 13383 8 13414
mp 618 13415 651
+ 13172 759
= 13417 13172
imp 2155 13418
imp 618 13419
= 13417 555
imp 2501 13421
imp 618 13422
all 13423
= 13417 243
imp 2501 13425
imp 769 13426
all 13427
all 13428
+ 13172 777
= 13430 243
imp 1602 13431
imp 769 13432
all 13433
all 13434
all 13435
spec 793 287 806
spec 13436 1 13437
spec 13429 57 13438
spec 13424 287 13439
spec 13420 20 13440
mp 618 13441 651
mp 2155 13442 1643
mp 13377 13416 13443
mp 13330 13375 13444
= 13091 13102
+ 515 13113
= 13053 13447
+ 13447 0
= 13098 13449
imp 998 13450
imp 13448 13451
= 13064 8
+ 13064 1
= 13454 11
imp 998 13455
imp 13453 13456
all 13457
= 13077 8
+ 13077 20
= 13460 11
imp 213 13461
imp 13459 13462
all 13463
all 13464
spec 220 13091 469
spec 13465 1 13466
spec 13458 13102 13467
spec 13452 6005 13468
= 13053 0
+ 57 396
+ 57 13006
= 13472 0
= 396 6647
= 13472 3934
imp 13026 13475
imp 3933 13476
= 13016 0
+ 57 13016
= 13479 11
imp 13478 13480
imp 663 13481
all 13482
spec 675 396 676
spec 13483 3809 13484
spec 13477 6647 13485
mp 3931 13486 3954
+ 57 395
+ 57 9259
= 13489 0
= 395 7025
= 9259 0
= 13489 3934
imp 13492 13493
imp 3933 13494
+ 57 9104
= 13496 11
imp 11589 13497
imp 663 13498
all 13499
spec 675 395 676
spec 13500 3809 13501
spec 13495 7025 13502
mp 3931 13503 3954
+ 54 7024
+ 13505 4056
+ 7024 3977
= 13507 7024
+ 7029 3982
= 13509 7029
+ 54 7029
+ 13511 4062
= 13512 7032
imp 13510 13513
imp 532 13514
+ 7037 3990
= 13516 8
+ 54 7037
+ 13518 4069
= 13519 555
imp 13517 13520
imp 532 13521
all 13522
+ 7046 3999
= 13524 8
+ 54 7046
+ 13526 4077
= 13527 243
imp 13525 13528
imp 560 13529
all 13530
all 13531
+ 11079 113
= 13533 8
+ 54 11079
+ 13535 580
= 13536 243
imp 13534 13537
imp 560 13538
all 13539
all 13540
all 13541
spec 596 7024 609
spec 13542 3977 13543
spec 13532 57 13544
spec 13523 7024 13545
spec 13515 0 13546
mp 532 13547 615
= 9063 7073
imp 6058 13549
imp 618 13550
= 9068 555
imp 6064 13552
imp 618 13553
all 13554
+ 7088 4032
= 13556 243
imp 6071 13557
imp 769 13558
all 13559
all 13560
+ 11181 777
= 13562 243
imp 6079 13563
imp 769 13564
all 13565
all 13566
all 13567
spec 793 537 806
spec 13568 709 13569
spec 13561 57 13570
spec 13555 537 13571
spec 13551 8 13572
mp 618 13573 651
mp 6056 13574 6096
mp 13508 13548 13575
= 394 13505
+ 523 7029
= 383 13578
+ 13578 0
= 9259 13580
imp 105 13581
imp 13579 13582
+ 9274 20
= 13584 11
imp 213 13585
imp 11680 13586
all 13587
all 13588
spec 220 394 469
spec 13589 0 13590
spec 9108 13505 13591
spec 13583 4056 13592
= 665 0
+ 3809 3286
+ 3817 3295
= 13596 13511
imp 7149 13597
imp 758 13598
+ 3825 3303
= 13600 932
imp 7156 13601
imp 758 13602
all 13603
+ 3833 3313
= 13605 243
imp 7164 13606
imp 937 13607
all 13608
all 13609
spec 3852 3285 3853
spec 13610 1 13611
spec 13604 7024 13612
spec 13599 0 13613
mp 758 13614 813
mp 7147 13615 7204
= 665 3934
imp 664 13617
imp 3933 13618
= 11697 11
imp 3414 13620
imp 663 13621
all 13622
spec 675 21 676
spec 13623 3809 13624
spec 13619 3286 13625
mp 3931 13626 3954
mp 3408 13627 3629
subst 13594 13595 13505 13616 13628
spec 223 21 469
subst 10399 521 13505 13629 13630
mp 13577 13593 13631
mp 4117 13632 4149
subst 13492 13506 7025 13576 13633
mp 13491 13504 13634
subst 13490 7026 6647 7128 13635
spec 223 395 469
subst 13026 13488 6647 13636 13637
mp 13474 13487 13638
subst 13473 13108 13102 13206 13639
spec 223 396 469
subst 13470 13471 13102 13640 13641
mp 13446 13469 13642
mp 6099 13643 6413
subst 13099 13328 13102 13445 13644
subst 13099 13102 13090 13327 13645
mp 13096 13097 13646
intro 13647
mp 13063 13094 13648
mp 13036 13649 469
mp 13058 13059 13650
intro 13651
mp 13037 13052 13652
mp 13015 13030 13653
= 13054 13004
imp 13655 95
all 13656
imp 13657 95
imp 13658 95
imp 13073 95
imp 13660 13025
spec 280 396 469
spec 13661 397 13662
= 13032 13004
imp 13664 95
all 13665
imp 13666 95
spec 173 397 469
= 13032 13053
imp 13669 95
all 13670
imp 13671 95
= 13040 13064
imp 13673 95
all 13674
imp 13675 95
imp 13073 13044
imp 13676 13677
+ 9263 286
s 13679
+ 13680 0
= 13681 20
imp 13682 95
all 13683
imp 13684 95
= 13681 8
imp 13686 95
all 13687
imp 13688 95
imp 109 13689
imp 13685 13690
all 13691
spec 126 13090 469
spec 13692 13091 13693
spec 13678 397 13694
+ 13090 1
= 13696 13091
spec 13670 1 469
+ 13031 1
= 13699 0
= 0 13053
refl 13091
law 13702
subst 13701 13091 13102 13642 13703
= 13090 13102
= 13031 13447
= 13699 13449
imp 998 13707
imp 13706 13708
= 13039 8
+ 13039 1
= 13711 11
imp 998 13712
imp 13710 13713
all 13714
= 13680 8
+ 13680 20
= 13717 11
imp 213 13718
imp 13716 13719
all 13720
all 13721
spec 220 13090 469
spec 13722 1 13723
spec 13715 13102 13724
spec 13709 6005 13725
mp 13705 13726 13324
mp 6099 13727 6413
subst 13700 13328 13102 13445 13728
subst 13700 13102 13091 13704 13729
mp 13697 13698 13730
intro 13731
mp 13672 13695 13732
mp 13658 13733 469
mp 13667 13668 13734
intro 13735
mp 13659 13663 13736
mp 13010 13654 13737
gen 13738
gen 13739
gen 13740
mp 401 469 13741
+ 113 394
s 13743
= 13005 13744
imp 13745 95
all 13746
imp 13747 95
+ 13744 0
= 13749 13004
imp 13750 95
all 13751
imp 13752 95
+ 128 383
s 13754
+ 13755 0
= 13756 8
imp 13757 95
all 13758
imp 13759 95
= 11 13755
imp 13761 95
all 13762
imp 13763 95
= 13744 0
imp 13764 13765
imp 13760 13766
spec 203 403 469
spec 13767 397 13768
= 13032 13744
imp 13770 95
all 13771
imp 13772 95
imp 13773 95
spec 13050 403 13051
s 13744
+ 13776 0
= 13777 13744
imp 13778 95
all 13779
imp 13780 95
spec 173 403 469
= 13777 13031
imp 13783 95
all 13784
imp 13785 95
s 13755
+ 13787 0
= 13788 13039
imp 13789 95
all 13790
imp 13791 95
= 13788 8
imp 13793 95
all 13794
imp 13795 95
imp 13044 13796
imp 13792 13797
+ 233 9023
s 13799
s 13800
+ 13801 0
= 13802 20
imp 13803 95
all 13804
imp 13805 95
= 13802 8
imp 13807 95
all 13808
imp 13809 95
imp 109 13810
imp 13806 13811
all 13812
s 403
spec 126 13814 469
spec 13813 13090 13815
spec 13798 403 13816
+ 13814 1
= 13818 13090
spec 13784 1 469
+ 13776 1
= 13821 0
= 13814 13102
= 13776 13447
= 13821 13449
imp 998 13825
imp 13824 13826
= 13787 8
+ 13787 1
= 13829 11
imp 998 13830
imp 13828 13831
all 13832
= 13801 8
+ 13801 20
= 13835 11
imp 213 13836
imp 13834 13837
all 13838
all 13839
spec 220 13814 469
spec 13840 1 13841
spec 13833 13102 13842
spec 13827 6005 13843
= 13776 0
+ 57 403
+ 57 13744
= 13847 0
= 403 6647
= 13847 3934
imp 13765 13850
imp 3933 13851
= 13755 0
+ 57 13755
= 13854 11
imp 13853 13855
imp 663 13856
all 13857
spec 675 403 676
spec 13858 3809 13859
spec 13852 6647 13860
mp 3931 13861 3954
+ 57 402
+ 57 13743
= 13864 0
= 402 7025
= 13743 0
= 13864 3934
imp 13867 13868
imp 3933 13869
= 13754 0
+ 57 13754
= 13872 11
imp 13871 13873
imp 663 13874
all 13875
spec 675 402 676
spec 13876 3809 13877
spec 13870 7025 13878
mp 3931 13879 3954
+ 515 533
+ 61 13881
+ 3432 13882
+ 818 13881
= 13884 7024
+ 534 547
+ 3437 13886
= 13887 7029
+ 61 13886
+ 3441 13889
= 13890 7032
imp 13888 13891
imp 532 13892
+ 3447 11231
= 13894 8
+ 61 11231
+ 3451 13896
= 13897 555
imp 13895 13898
imp 532 13899
all 13900
+ 3458 11238
= 13902 8
+ 3462 11336
= 13904 243
imp 13903 13905
imp 560 13906
all 13907
all 13908
spec 5080 13881 5081
spec 13909 57 13910
spec 13901 7024 13911
spec 13893 0 13912
mp 532 13913 615
+ 61 547
+ 721 13915
= 13916 7073
imp 5747 13917
imp 532 13918
+ 61 562
+ 731 13920
= 13921 555
imp 5753 13922
imp 532 13923
all 13924
+ 743 11376
= 13926 243
imp 5760 13927
imp 560 13928
all 13929
all 13930
spec 3514 533 3515
spec 13931 57 13932
spec 13925 537 13933
spec 13919 8 13934
mp 532 13935 615
mp 5745 13936 5801
mp 13885 13914 13937
= 12 13882
= 13743 3530
imp 519 13940
imp 3529 13941
= 13754 11
imp 10399 13943
imp 824 13944
all 13945
spec 3544 12 3545
spec 13946 3432 13947
spec 13942 13882 13948
mp 3527 13949 3589
+ 3809 7526
+ 656 863
= 13952 13881
+ 2918 3438
= 13954 13886
+ 3817 7536
= 13956 13889
imp 13955 13957
imp 532 13958
= 11787 8
+ 3825 7546
= 13961 555
imp 13960 13962
imp 532 13963
all 13964
= 11789 8
= 11791 243
imp 13966 13967
imp 560 13968
all 13969
all 13970
spec 7062 863 7063
spec 13971 57 13972
spec 13965 13881 13973
spec 13959 0 13974
mp 532 13975 615
+ 552 722
= 13977 13915
imp 4022 13978
imp 532 13979
+ 567 732
= 13981 555
imp 939 13982
imp 532 13983
all 13984
= 11816 243
imp 4031 13986
imp 560 13987
all 13988
all 13989
spec 7101 709 7102
spec 13990 57 13991
spec 13985 533 13992
spec 13980 8 13993
mp 532 13994 615
mp 922 13995 4046
mp 13953 13976 13996
= 521 3934
imp 658 13998
imp 3933 13999
spec 669 3809 677
spec 14000 7526 14001
mp 3931 14002 3954
mp 7639 14003 7720
subst 522 13951 13882 13997 14004
subst 519 520 13882 14005 896
mp 13939 13950 14006
subst 13867 13883 7025 13938 14007
mp 13866 13880 14008
subst 13865 7026 6647 7128 14009
spec 223 402 469
subst 13765 13863 6647 14010 14011
mp 13849 13862 14012
subst 13848 13108 13102 13206 14013
spec 223 403 469
subst 13845 13846 13102 14014 14015
mp 13823 13844 14016
mp 6099 14017 6413
subst 13822 13328 13102 13445 14018
subst 13822 13102 13090 13327 14019
mp 13819 13820 14020
intro 14021
mp 13786 13817 14022
mp 13773 14023 469
mp 13781 13782 14024
intro 14025
mp 13774 13775 14026
mp 13753 13769 14027
= 13777 13004
imp 14029 95
all 14030
imp 14031 95
imp 14032 95
imp 13796 95
imp 14034 13764
spec 280 403 469
spec 14035 397 14036
= 13032 13776
imp 14038 95
all 14039
imp 14040 95
= 13040 13787
imp 14042 95
all 14043
imp 14044 95
imp 13796 13044
imp 14045 14046
spec 13692 13814 13693
spec 14047 397 14048
= 13696 13814
spec 14039 1 469
= 0 13776
refl 13814
law 14053
subst 14052 13814 13102 14016 14054
subst 13700 13102 13814 14055 13729
mp 14050 14051 14056
intro 14057
mp 14041 14049 14058
mp 14032 14059 469
mp 13667 13668 14060
intro 14061
mp 14033 14037 14062
mp 13748 14028 14063
gen 14064
gen 14065
gen 14066
mp 407 469 14067
+ 2870 128
+ 14069 286
+ 14070 0
s 3539
+ 8 128
s 14073
+ 14072 14074
s 14075
= 14071 14076
imp 14077 95
all 14078
imp 14079 95
+ 14076 0
= 14081 14070
imp 14082 95
all 14083
imp 14084 95
+ 232 113
s 14086
+ 20 233
s 14088
+ 14087 14089
s 14090
+ 14091 0
= 14092 8
imp 14093 95
all 14094
imp 14095 95
= 11 14091
imp 14097 95
all 14098
imp 14099 95
= 14076 0
imp 14100 14101
imp 14096 14102
spec 203 414 469
spec 14103 416 14104
s 14070
+ 14106 0
= 14107 14076
imp 14108 95
all 14109
imp 14110 95
imp 14111 95
+ 7385 233
+ 14113 286
s 14114
+ 14115 0
= 14116 8
imp 14117 95
all 14118
imp 14119 95
imp 14120 95
= 11 14114
imp 14122 95
all 14123
imp 14124 95
imp 14121 14125
spec 280 416 469
spec 14126 414 14127
+ 113 14076
s 14129
+ 14130 0
= 14131 14129
imp 14132 95
all 14133
imp 14134 95
+ 20 414
spec 173 14136 469
+ 394 14106
+ 14138 0
= 14139 14129
imp 14140 95
all 14141
imp 14142 95
= 14131 14138
imp 14144 95
all 14145
imp 14146 95
+ 128 14091
s 14148
+ 14149 0
+ 383 14115
= 14150 14151
imp 14152 95
all 14153
imp 14154 95
+ 14151 0
= 14156 8
imp 14157 95
all 14158
imp 14159 95
= 14150 8
imp 14161 95
all 14162
imp 14163 95
imp 14160 14164
imp 14155 14165
+ 9300 128
s 14167
+ 113 232
s 14169
+ 14168 14170
s 14171
+ 233 14172
s 14173
+ 14174 0
= 14175 20
imp 14176 95
all 14177
imp 14178 95
= 14175 8
imp 14180 95
all 14181
imp 14182 95
imp 109 14183
imp 14179 14184
all 14185
s 416
+ 12 14187
s 14136
spec 126 14189 469
spec 14186 14188 14190
spec 14166 14136 14191
+ 14189 1
= 14193 14188
spec 14145 1 469
+ 14130 1
= 14196 0
+ 563 1484
+ 548 14198
+ 534 14199
+ 515 14200
+ 61 14201
= 0 14138
= 14138 0
+ 534 13338
+ 523 14205
+ 54 14206
+ 10202 14207
+ 10201 14206
= 14209 14201
+ 548 13348
+ 225 14211
+ 10208 14212
+ 739 1484
+ 563 14214
+ 548 14215
+ 534 14216
= 14213 14217
+ 54 14212
+ 10212 14219
+ 61 14217
= 14220 14221
imp 14218 14222
imp 618 14223
+ 563 13359
+ 546 14225
+ 10219 14226
= 14227 8
+ 54 14226
+ 10223 14229
= 14230 555
imp 14228 14231
imp 618 14232
all 14233
+ 9368 287
+ 3470 14235
+ 739 14236
+ 561 14237
+ 10233 14238
= 14239 8
+ 54 14238
+ 10237 14241
= 14242 243
imp 14240 14243
imp 769 14244
all 14245
all 14246
+ 739 10247
+ 14248 113
= 14249 8
+ 61 14248
+ 14251 777
= 14252 243
imp 14250 14253
imp 769 14254
all 14255
all 14256
all 14257
spec 793 10201 806
spec 14258 14206 14259
spec 14247 57 14260
spec 14234 14201 14261
spec 14224 0 14262
mp 618 14263 651
+ 10198 14205
= 14265 14200
+ 10206 14211
= 14267 14216
+ 54 14211
+ 10270 14269
+ 61 14216
= 14270 14271
imp 14268 14272
imp 618 14273
+ 10217 14225
= 14275 8
+ 54 14225
+ 10278 14277
= 14278 555
imp 14276 14279
imp 618 14280
all 14281
+ 10231 14237
= 14283 8
+ 54 14237
+ 10287 14285
= 14286 243
imp 14284 14287
imp 769 14288
all 14289
all 14290
+ 61 10247
+ 14292 777
= 14293 243
imp 10295 14294
imp 769 14295
all 14296
all 14297
all 14298
spec 793 10198 806
spec 14299 14205 14300
spec 14291 57 14301
spec 14282 14200 14302
spec 14274 8 14303
mp 618 14304 651
+ 2933 13338
= 14306 14199
+ 2946 13348
= 14308 14215
+ 3833 13351
+ 61 14215
= 14310 14311
imp 14309 14312
imp 532 14313
+ 3842 13359
= 14315 8
+ 3845 13362
= 14317 555
imp 14316 14318
imp 532 14319
all 14320
+ 10230 14236
= 14322 8
+ 61 14236
+ 10324 14324
= 14325 243
imp 14323 14326
imp 560 14327
all 14328
all 14329
spec 11167 13338 11168
spec 14330 57 14331
spec 14321 14199 14332
spec 14314 20 14333
mp 532 14334 615
+ 562 13337
= 14336 14198
+ 576 13347
= 14338 14214
+ 579 13394
+ 61 14214
= 14340 14341
imp 14339 14342
imp 532 14343
+ 3841 13358
= 14345 8
+ 3885 13403
= 14347 555
imp 14346 14348
imp 532 14349
all 14350
+ 10229 14235
= 14352 8
+ 61 14235
+ 10361 14354
= 14355 243
imp 14353 14356
imp 560 14357
all 14358
all 14359
spec 11202 13337 11203
spec 14360 57 14361
spec 14351 14198 14362
spec 14344 113 14363
mp 532 14364 615
+ 619 13172
+ 61 1484
= 14366 14367
imp 2231 14368
imp 532 14369
= 14366 555
imp 2240 14371
imp 532 14372
all 14373
= 14366 243
imp 2240 14375
imp 560 14376
all 14377
all 14378
spec 644 287 645
spec 14379 57 14380
spec 14374 1484 14381
spec 14370 128 14382
mp 532 14383 615
mp 2231 14384 2294
mp 14337 14365 14385
mp 14307 14335 14386
mp 14266 14305 14387
mp 14210 14264 14388
= 14187 14207
+ 515 10208
= 394 14391
= 14106 0
+ 14391 0
= 14138 14394
imp 14393 14395
imp 14392 14396
= 14115 0
= 14151 11
imp 14398 14399
imp 9097 14400
all 14401
spec 9109 14187 9110
spec 14402 10202 14403
spec 14397 14207 14404
mp 10391 14405 10847
+ 57 416
+ 57 14070
= 14408 0
+ 523 9326
+ 54 14410
+ 10200 14411
+ 10199 14410
= 14413 14206
+ 225 9345
+ 10207 14415
= 14416 14212
+ 54 14415
+ 10211 14418
= 14419 14219
imp 14417 14420
imp 758 14421
+ 546 10868
+ 10218 14423
= 14424 8
+ 54 14423
+ 10222 14426
= 14427 932
imp 14425 14428
imp 758 14429
all 14430
+ 561 10881
+ 10232 14432
= 14433 8
+ 54 14432
+ 10236 14435
= 14436 243
imp 14434 14437
imp 937 14438
all 14439
all 14440
spec 11741 14410 11742
spec 14441 1 14442
spec 14431 14206 14443
spec 14422 0 14444
mp 758 14445 813
+ 10198 9326
= 14447 14205
+ 10206 9345
= 14449 14211
+ 54 9345
+ 10269 14451
= 14452 14269
imp 14450 14453
imp 758 14454
+ 10217 10868
= 14456 8
+ 54 10868
+ 10277 14458
= 14459 932
imp 14457 14460
imp 758 14461
all 14462
+ 10231 10881
= 14464 8
+ 54 10881
+ 10286 14466
= 14467 243
imp 14465 14468
imp 937 14469
all 14470
all 14471
spec 11780 9326 11781
spec 14472 1 14473
spec 14463 14205 14474
spec 14455 8 14475
mp 758 14476 813
= 13120 13338
= 13127 13348
= 13129 13351
imp 14479 14480
imp 532 14481
+ 3842 6909
= 14483 8
+ 3845 6912
= 14485 555
imp 14484 14486
imp 532 14487
all 14488
+ 10230 10880
= 14490 8
+ 10324 10968
= 14492 243
imp 14491 14493
imp 560 14494
all 14495
all 14496
spec 11167 6888 11168
spec 14497 57 14498
spec 14489 13338 14499
spec 14482 20 14500
mp 532 14501 615
= 13149 13337
= 13156 13347
= 13158 13394
imp 14504 14505
imp 532 14506
+ 3841 6908
= 14508 8
+ 3885 6953
= 14510 555
imp 14509 14511
imp 532 14512
all 14513
+ 10229 10879
= 14515 8
+ 10361 11005
= 14517 243
imp 14516 14518
imp 560 14519
all 14520
all 14521
spec 11202 6887 11203
spec 14522 57 14523
spec 14514 13337 14524
spec 14507 113 14525
mp 532 14526 615
spec 13175 128 13188
mp 532 14528 615
mp 13170 14529 13203
mp 14503 14527 14530
mp 14478 14502 14531
mp 14448 14477 14532
mp 14414 14446 14533
= 416 14411
= 14070 0
= 14408 10395
imp 14536 14537
imp 10394 14538
= 14114 0
+ 57 14114
= 14541 11
imp 14540 14542
imp 663 14543
all 14544
spec 675 416 676
spec 14545 10200 14546
spec 14539 14411 14547
mp 10392 14548 10437
+ 523 9334
+ 54 14550
+ 9333 14551
+ 9332 14550
= 14553 14410
+ 225 9342
+ 9341 14555
= 14556 14415
+ 54 14555
+ 9348 14558
= 14559 14418
imp 14557 14560
imp 758 14561
+ 546 9357
+ 9356 14563
= 14564 8
+ 54 14563
+ 9361 14566
= 14567 932
imp 14565 14568
imp 758 14569
all 14570
+ 561 9376
+ 9372 14572
= 14573 8
+ 54 14572
+ 9380 14575
= 14576 243
imp 14574 14577
imp 937 14578
all 14579
all 14580
+ 9396 777
= 14582 243
imp 9395 14583
imp 937 14584
all 14585
all 14586
all 14587
spec 961 9332 962
spec 14588 14550 14589
spec 14581 1 14590
spec 14571 14410 14591
spec 14562 0 14592
mp 758 14593 813
+ 54 9342
+ 9414 14595
= 14596 14451
imp 9413 14597
imp 758 14598
+ 54 9357
+ 9423 14600
= 14601 932
imp 9422 14602
imp 758 14603
all 14604
+ 54 9376
+ 9432 14606
= 14607 243
imp 9431 14608
imp 937 14609
all 14610
all 14611
+ 9442 777
= 14613 243
imp 9441 14614
imp 937 14615
all 14616
all 14617
all 14618
spec 961 9331 962
spec 14619 9334 14620
spec 14612 1 14621
spec 14605 9326 14622
spec 14599 8 14623
mp 758 14624 813
mp 9411 14625 9536
mp 14554 14594 14626
= 286 14551
= 415 9333
= 14069 9541
= 14070 9544
imp 3777 14631
imp 14630 14632
= 14113 8
= 14114 11
imp 3777 14635
imp 14634 14636
all 14637
+ 9300 233
+ 14639 232
= 14640 8
+ 14640 20
= 14642 11
imp 213 14643
imp 14641 14644
all 14645
all 14646
spec 220 415 469
spec 14647 286 14648
spec 14638 9333 14649
spec 14633 14551 14650
= 14069 0
+ 534 3447
+ 523 14653
+ 54 14654
+ 14655 9785
+ 14654 9784
= 14657 9332
+ 548 3458
+ 225 14659
+ 14660 9792
= 14661 9341
+ 54 14660
+ 14663 9796
= 14664 9348
imp 14662 14665
imp 758 14666
+ 563 3472
+ 546 14668
+ 14669 9804
= 14670 8
+ 54 14669
+ 14672 9808
= 14673 932
imp 14671 14674
imp 758 14675
all 14676
+ 739 9814
+ 561 14678
+ 14679 9819
= 14680 8
+ 54 14679
+ 14682 9823
= 14683 243
imp 14681 14684
imp 937 14685
all 14686
all 14687
+ 3470 9830
+ 575 14689
+ 14690 113
= 14691 8
+ 54 14690
+ 14693 777
= 14694 243
imp 14692 14695
imp 937 14696
all 14697
all 14698
all 14699
spec 961 14654 962
spec 14700 9784 14701
spec 14688 1 14702
spec 14677 9332 14703
spec 14667 0 14704
mp 758 14705 813
+ 14653 9783
= 14707 9331
+ 14659 9791
= 14709 9340
+ 54 14659
+ 14711 9854
= 14712 9414
imp 14710 14713
imp 758 14714
+ 14668 9803
= 14716 8
+ 54 14668
+ 14718 9862
= 14719 932
imp 14717 14720
imp 758 14721
all 14722
+ 14678 9818
= 14724 8
+ 54 14678
+ 14726 9871
= 14727 243
imp 14725 14728
imp 937 14729
all 14730
all 14731
+ 14689 113
= 14733 8
+ 54 14689
+ 14735 777
= 14736 243
imp 14734 14737
imp 937 14738
all 14739
all 14740
all 14741
spec 961 14653 962
spec 14742 9783 14743
spec 14732 1 14744
spec 14723 9331 14745
spec 14715 8 14746
mp 758 14747 813
+ 4997 3463
= 14749 6674
imp 9895 14750
imp 618 14751
+ 61 3472
+ 14753 6814
= 14754 555
imp 9900 14755
imp 618 14756
all 14757
+ 61 9814
+ 14759 9909
= 14760 243
imp 9907 14761
imp 769 14762
all 14763
all 14764
+ 61 9830
+ 14766 777
= 14767 243
imp 9917 14768
imp 769 14769
all 14770
all 14771
all 14772
spec 793 3447 806
spec 14773 3448 14774
spec 14765 57 14775
spec 14758 3300 14776
spec 14752 20 14777
mp 618 14778 651
mp 9894 14779 9962
mp 14708 14748 14780
mp 14658 14706 14781
= 134 14655
+ 523 14660
= 2870 14784
+ 14784 0
= 14069 14786
imp 4652 14787
imp 14785 14788
= 7385 8
= 14113 11
imp 9225 14791
imp 14790 14792
all 14793
= 14639 8
+ 14639 20
= 14796 11
imp 213 14797
imp 14795 14798
all 14799
all 14800
spec 220 134 469
spec 14801 113 14802
spec 14794 14655 14803
spec 14789 9785 14804
= 2870 0
+ 9782 9573
+ 9781 9572
= 14808 14654
+ 9790 9580
= 14810 14660
+ 9795 9584
= 14812 14663
imp 14811 14813
imp 758 14814
+ 9802 9592
= 14816 8
+ 9807 9596
= 14818 932
imp 14817 14819
imp 758 14820
all 14821
+ 9816 9607
= 14823 8
+ 9822 9611
= 14825 243
imp 14824 14826
imp 937 14827
all 14828
all 14829
spec 9842 9572 9843
spec 14830 1 14831
spec 14822 14654 14832
spec 14815 0 14833
mp 758 14834 813
+ 9780 9571
= 14836 14653
+ 9789 9579
= 14838 14659
+ 9853 9641
= 14840 14711
imp 14839 14841
imp 758 14842
+ 9801 9591
= 14844 8
+ 9861 9649
= 14846 932
imp 14845 14847
imp 758 14848
all 14849
+ 9815 9606
= 14851 8
+ 9870 9658
= 14853 243
imp 14852 14854
imp 937 14855
all 14856
all 14857
spec 9887 9571 9888
spec 14858 1 14859
spec 14850 14653 14860
spec 14843 8 14861
mp 758 14862 813
= 5059 3447
= 5066 3458
= 5068 4997
imp 14865 14866
imp 532 14867
+ 3472 6293
= 14869 8
+ 3475 7254
= 14871 555
imp 14870 14872
imp 532 14873
all 14874
+ 9814 9605
= 14876 8
+ 9908 9700
= 14878 243
imp 14877 14879
imp 560 14880
all 14881
all 14882
+ 9918 580
= 14884 243
imp 9917 14885
imp 560 14886
all 14887
all 14888
all 14889
spec 596 3447 609
spec 14890 3990 14891
spec 14883 57 14892
spec 14875 3447 14893
spec 14868 20 14894
mp 532 14895 615
= 5096 743
imp 9722 14897
imp 758 14898
+ 3507 6333
= 14900 932
imp 9728 14901
imp 758 14902
all 14903
+ 9940 9736
= 14905 243
imp 9735 14906
imp 937 14907
all 14908
all 14909
+ 9948 777
= 14911 243
imp 9517 14912
imp 937 14913
all 14914
all 14915
all 14916
spec 961 564 962
spec 14917 728 14918
spec 14910 1 14919
spec 14904 564 14920
spec 14899 113 14921
mp 758 14922 813
mp 9721 14923 9750
mp 14864 14896 14924
mp 14837 14863 14925
mp 14809 14835 14926
= 2870 9970
imp 1103 14928
imp 9969 14929
= 7385 11
imp 4652 14931
imp 9974 14932
all 14933
spec 9985 20 9986
spec 14934 9782 14935
spec 14930 9573 14936
mp 9967 14937 10059
mp 9755 14938 10191
subst 14806 14807 14655 14927 14939
mp 14783 14805 14940
mp 9966 14941 10130
subst 14652 14656 9333 14782 14942
mp 14629 14651 14943
= 286 14550
spec 3784 14550 3785
= 286 9334
spec 3789 9334 3790
= 286 5157
spec 3793 5157 3799
= 286 4181
= 286 3794
imp 3777 14952
spec 10420 286 10421
spec 14953 4181 14954
= 286 10417
imp 3777 14956
spec 10429 286 10430
spec 14957 286 14958
mp 3758 14959 3802
mp 14951 14955 14960
mp 14949 14950 14961
mp 14947 14948 14962
mp 14945 14946 14963
mp 14628 14944 14964
subst 14536 14552 14411 14627 14965
mp 14535 14549 14966
subst 14409 14412 14207 14534 14967
spec 223 416 469
subst 14393 14407 14207 14968 14969
mp 14390 14406 14970
subst 14204 14208 14202 14389 14971
refl 14188
law 14973
subst 14203 14188 14202 14972 14974
+ 14202 10857
+ 14201 10579
= 14977 14201
+ 14217 10584
= 14979 14217
+ 14221 10863
= 14981 14221
imp 14980 14982
imp 618 14983
+ 3470 1484
+ 739 14985
+ 563 14986
+ 548 14987
+ 14988 10593
= 14989 8
+ 61 14988
+ 14991 10873
= 14992 555
imp 14990 14993
imp 618 14994
all 14995
+ 9368 1484
+ 3470 14997
+ 739 14998
+ 563 14999
+ 15000 10603
= 15001 8
+ 61 15000
+ 15003 10886
= 15004 243
imp 15002 15005
imp 769 15006
all 15007
all 15008
+ 9389 1484
+ 9368 15010
+ 3470 15011
+ 739 15012
+ 15013 113
= 15014 8
+ 61 15013
+ 15016 777
= 15017 243
imp 15015 15018
imp 769 15019
all 15020
all 15021
all 15022
spec 793 14201 806
spec 15023 10579 15024
spec 15009 57 15025
spec 14996 14201 15026
spec 14984 0 15027
mp 618 15028 651
+ 14200 10439
= 15030 14200
+ 14216 10445
= 15032 14216
+ 14271 10638
= 15034 14271
imp 15033 15035
imp 618 15036
+ 14987 10454
= 15038 8
+ 61 14987
+ 15040 10645
= 15041 555
imp 15039 15042
imp 618 15043
all 15044
+ 14999 10464
= 15046 8
+ 61 14999
+ 15048 10653
= 15049 243
imp 15047 15050
imp 769 15051
all 15052
all 15053
+ 15012 113
= 15055 8
+ 61 15012
+ 15057 777
= 15058 243
imp 15056 15059
imp 769 15060
all 15061
all 15062
all 15063
spec 793 14200 806
spec 15064 10439 15065
spec 15054 57 15066
spec 15045 14200 15067
spec 15037 8 15068
mp 618 15069 651
+ 14199 3990
= 15071 14199
+ 14215 3999
= 15073 14215
+ 14311 6030
= 15075 14311
imp 15074 15076
imp 618 15077
+ 14986 6293
= 15079 8
+ 61 14986
+ 15081 10519
= 15082 555
imp 15080 15083
imp 618 15084
all 15085
+ 14998 9605
= 15087 8
+ 61 14998
+ 15089 10527
= 15090 243
imp 15088 15091
imp 769 15092
all 15093
all 15094
+ 15011 113
= 15096 8
+ 61 15011
+ 15098 777
= 15099 243
imp 15097 15100
imp 769 15101
all 15102
all 15103
all 15104
spec 793 14199 806
spec 15105 3990 15106
spec 15095 57 15107
spec 15086 14199 15108
spec 15078 20 15109
mp 618 15110 651
+ 14198 728
= 15112 14198
+ 14214 1053
= 15114 14214
+ 14341 4032
= 15116 14341
imp 15115 15117
imp 618 15118
+ 14985 5860
= 15120 8
+ 61 14985
+ 15122 6333
= 15123 555
imp 15121 15124
imp 618 15125
all 15126
+ 14997 9604
= 15128 8
+ 61 14997
+ 15130 9736
= 15131 243
imp 15129 15132
imp 769 15133
all 15134
all 15135
+ 15010 113
= 15137 8
+ 61 15010
+ 15139 777
= 15140 243
imp 15138 15141
imp 769 15142
all 15143
all 15144
all 15145
spec 793 14198 806
spec 15146 728 15147
spec 15136 57 15148
spec 15127 14198 15149
spec 15119 113 15150
mp 618 15151 651
+ 14367 759
= 15153 14367
imp 2979 15154
imp 618 15155
= 15153 555
imp 4606 15157
imp 618 15158
all 15159
= 15153 243
imp 4606 15161
imp 769 15162
all 15163
all 15164
+ 14367 777
= 15166 243
imp 4618 15167
imp 769 15168
all 15169
all 15170
all 15171
spec 793 1484 806
spec 15172 1 15173
spec 15165 57 15174
spec 15160 1484 15175
spec 15156 128 15176
mp 618 15177 651
mp 2979 15178 3045
mp 15113 15152 15179
mp 15072 15111 15180
mp 15031 15070 15181
mp 14978 15029 15182
= 14189 14202
+ 515 14217
= 14130 15185
+ 15185 0
= 14196 15187
imp 998 15188
imp 15186 15189
= 14149 8
+ 14149 1
= 15192 11
imp 998 15193
imp 15191 15194
all 15195
= 14174 8
+ 14174 20
= 15198 11
imp 213 15199
imp 15197 15200
all 15201
all 15202
spec 220 14189 469
spec 15203 1 15204
spec 15196 14202 15205
spec 15190 10857 15206
= 14130 0
+ 57 14136
+ 57 14129
= 15210 0
+ 515 14205
+ 61 15212
+ 10200 15213
+ 10199 15212
= 15215 14201
+ 534 14211
+ 10207 15217
= 15218 14217
+ 61 15217
+ 10211 15220
= 15221 14221
imp 15219 15222
imp 532 15223
+ 548 14225
+ 10218 15225
= 15226 8
+ 61 15225
+ 10222 15228
= 15229 555
imp 15227 15230
imp 532 15231
all 15232
+ 563 14237
+ 10232 15234
= 15235 8
+ 61 15234
+ 10236 15237
= 15238 243
imp 15236 15239
imp 560 15240
all 15241
all 15242
spec 10258 15212 10259
spec 15243 57 15244
spec 15233 14201 15245
spec 15224 0 15246
mp 532 15247 615
+ 61 14211
+ 10269 15249
= 15250 14271
imp 14268 15251
imp 532 15252
+ 61 14225
+ 10277 15254
= 15255 555
imp 14276 15256
imp 532 15257
all 15258
+ 61 14237
+ 10286 15260
= 15261 243
imp 14284 15262
imp 560 15263
all 15264
all 15265
spec 10303 14205 10304
spec 15266 57 15267
spec 15259 14200 15268
spec 15253 8 15269
mp 532 15270 615
mp 14266 15271 14387
mp 15216 15248 15272
= 14136 15213
= 14129 0
= 15210 10395
imp 15275 15276
imp 10394 15277
= 14148 0
+ 57 14148
= 15280 11
imp 15279 15281
imp 663 15282
all 15283
spec 675 14136 676
spec 15284 10200 15285
spec 15278 15213 15286
mp 10392 15287 10437
+ 225 13338
+ 515 15289
+ 61 15290
+ 9573 15291
+ 9572 15290
= 15293 15212
+ 546 13348
+ 534 15295
+ 9580 15296
= 15297 15217
+ 61 15296
+ 9584 15299
= 15300 15220
imp 15298 15301
imp 532 15302
+ 561 13359
+ 548 15304
+ 9592 15305
= 15306 8
+ 61 15305
+ 9596 15308
= 15309 555
imp 15307 15310
imp 532 15311
all 15312
+ 575 14236
+ 563 15314
+ 9607 15315
= 15316 8
+ 61 15315
+ 9611 15318
= 15319 243
imp 15317 15320
imp 560 15321
all 15322
all 15323
+ 3470 10615
+ 575 15325
+ 15326 113
= 15327 8
+ 54 15326
+ 15329 580
= 15330 243
imp 15328 15331
imp 560 15332
all 15333
all 15334
all 15335
spec 596 9572 609
spec 15336 15290 15337
spec 15324 57 15338
spec 15313 15212 15339
spec 15303 0 15340
mp 532 15341 615
+ 9571 15289
= 15343 14205
+ 9579 15295
= 15345 14211
+ 61 15295
+ 9641 15347
= 15348 15249
imp 15346 15349
imp 532 15350
+ 9591 15304
= 15352 8
+ 61 15304
+ 9649 15354
= 15355 555
imp 15353 15356
imp 532 15357
all 15358
+ 9606 15314
= 15360 8
+ 61 15314
+ 9658 15362
= 15363 243
imp 15361 15364
imp 560 15365
all 15366
all 15367
+ 15325 113
= 15369 8
+ 54 15325
+ 15371 580
= 15372 243
imp 15370 15373
imp 560 15374
all 15375
all 15376
all 15377
spec 596 9571 609
spec 15378 15289 15379
spec 15368 57 15380
spec 15359 14205 15381
spec 15351 8 15382
mp 532 15383 615
+ 3990 13338
= 15385 13338
+ 3999 13348
= 15387 13348
+ 54 13348
+ 4077 15389
= 15390 13351
imp 15388 15391
imp 618 15392
+ 6293 13359
= 15394 8
+ 54 13359
+ 7254 15396
= 15397 555
imp 15395 15398
imp 618 15399
all 15400
+ 9605 14236
= 15402 8
+ 54 14236
+ 9700 15404
= 15405 243
imp 15403 15406
imp 769 15407
all 15408
all 15409
+ 61 10615
+ 15411 777
= 15412 243
imp 10700 15413
imp 769 15414
all 15415
all 15416
all 15417
spec 793 3990 806
spec 15418 13338 15419
spec 15410 57 15420
spec 15401 13338 15421
spec 15393 20 15422
mp 618 15423 651
+ 728 13337
= 15425 13337
+ 1053 13347
= 15427 13347
+ 4032 13394
= 15429 13394
imp 15428 15430
imp 532 15431
+ 5860 13358
= 15433 8
+ 6333 13403
= 15435 555
imp 15434 15436
imp 532 15437
all 15438
+ 9604 14235
= 15440 8
+ 9736 14354
= 15442 243
imp 15441 15443
imp 560 15444
all 15445
all 15446
+ 10738 580
= 15448 243
imp 10737 15449
imp 560 15450
all 15451
all 15452
all 15453
spec 596 728 609
spec 15454 13337 15455
spec 15447 57 15456
spec 15439 13337 15457
spec 15432 113 15458
mp 532 15459 615
+ 759 13172
= 15461 13172
imp 1511 15462
imp 532 15463
= 1510 8
= 15461 555
imp 15465 15466
imp 532 15467
all 15468
= 15461 243
imp 15465 15470
imp 560 15471
all 15472
all 15473
spec 1089 287 1090
spec 15474 57 15475
spec 15469 287 15476
spec 15464 128 15477
mp 532 15478 615
mp 1511 15479 1576
mp 15426 15460 15480
mp 15386 15424 15481
mp 15344 15384 15482
mp 15294 15342 15483
= 414 15291
= 113 10134
+ 10134 0
= 14129 15487
imp 14101 15488
imp 15486 15489
= 14091 0
= 14148 11
imp 15491 15492
imp 824 15493
all 15494
spec 3544 414 3545
spec 15495 9573 15496
spec 15490 15291 15497
mp 9755 15498 10191
+ 57 413
+ 57 14075
= 15501 0
+ 225 6888
+ 515 15503
+ 61 15504
+ 10200 15505
+ 10199 15504
= 15507 15290
+ 546 6898
+ 534 15509
+ 10207 15510
= 15511 15296
+ 61 15510
+ 10211 15513
= 15514 15299
imp 15512 15515
imp 532 15516
+ 561 6909
+ 548 15518
+ 10218 15519
= 15520 8
+ 61 15519
+ 10222 15522
= 15523 555
imp 15521 15524
imp 532 15525
all 15526
+ 575 10880
+ 563 15528
+ 10232 15529
= 15530 8
+ 61 15529
+ 10236 15532
= 15533 243
imp 15531 15534
imp 560 15535
all 15536
all 15537
spec 10258 15504 10259
spec 15538 57 15539
spec 15527 15290 15540
spec 15517 0 15541
mp 532 15542 615
+ 10198 15503
= 15544 15289
+ 10206 15509
= 15546 15295
+ 61 15509
+ 10269 15548
= 15549 15347
imp 15547 15550
imp 532 15551
+ 10217 15518
= 15553 8
+ 61 15518
+ 10277 15555
= 15556 555
imp 15554 15557
imp 532 15558
all 15559
+ 10231 15528
= 15561 8
+ 61 15528
+ 10286 15563
= 15564 243
imp 15562 15565
imp 560 15566
all 15567
all 15568
spec 10303 15503 10304
spec 15569 57 15570
spec 15560 15289 15571
spec 15552 8 15572
mp 532 15573 615
+ 54 6898
+ 3833 15575
= 15576 15389
imp 14479 15577
imp 758 15578
+ 54 6909
+ 3845 15580
= 15581 932
imp 14484 15582
imp 758 15583
all 15584
+ 54 10880
+ 10324 15586
= 15587 243
imp 14491 15588
imp 937 15589
all 15590
all 15591
spec 10340 6888 10341
spec 15592 1 15593
spec 15585 13338 15594
spec 15579 20 15595
mp 758 15596 813
mp 14478 15597 14531
mp 15545 15574 15598
mp 15508 15543 15599
= 413 15505
= 14075 0
= 15501 10395
imp 15602 15603
imp 10394 15604
= 14090 0
+ 57 14090
= 15607 11
imp 15606 15608
imp 663 15609
all 15610
spec 675 413 676
spec 15611 10200 15612
spec 15605 15505 15613
mp 10392 15614 10437
+ 515 12331
+ 54 15616
+ 225 11231
+ 523 15618
+ 61 15619
+ 15617 15620
+ 15616 15619
= 15622 15504
+ 534 12338
+ 546 11238
+ 225 15625
+ 15624 15626
= 15627 15510
+ 54 15624
+ 61 15626
+ 15629 15630
= 15631 15513
imp 15628 15632
imp 532 15633
+ 548 12348
+ 561 11248
+ 546 15636
+ 15635 15637
= 15638 8
+ 54 15635
+ 61 15637
+ 15640 15641
= 15642 555
imp 15639 15643
imp 532 15644
all 15645
+ 563 12359
+ 575 11259
+ 561 15648
+ 15647 15649
= 15650 8
+ 54 15647
+ 61 15649
+ 15652 15653
= 15654 243
imp 15651 15655
imp 560 15656
all 15657
all 15658
+ 9389 57
+ 9373 15660
+ 3840 15661
+ 739 15662
+ 15663 113
= 15664 8
+ 54 15663
+ 15666 580
= 15667 243
imp 15665 15668
imp 560 15669
all 15670
all 15671
all 15672
spec 596 15616 609
spec 15673 15619 15674
spec 15659 57 15675
spec 15646 15504 15676
spec 15634 0 15677
mp 532 15678 615
+ 12331 15618
= 15680 15503
+ 12338 15625
= 15682 15509
+ 61 12338
+ 54 15625
+ 15684 15685
= 15686 15548
imp 15683 15687
imp 618 15688
+ 12348 15636
= 15690 8
+ 61 12348
+ 54 15636
+ 15692 15693
= 15694 555
imp 15691 15695
imp 618 15696
all 15697
+ 12359 15648
= 15699 8
+ 61 12359
+ 54 15648
+ 15701 15702
= 15703 243
imp 15700 15704
imp 769 15705
all 15706
all 15707
+ 15662 113
= 15709 8
+ 61 15662
+ 15711 777
= 15712 243
imp 15710 15713
imp 769 15714
all 15715
all 15716
all 15717
spec 793 12331 806
spec 15718 15618 15719
spec 15708 57 15720
spec 15698 15503 15721
spec 15689 8 15722
mp 618 15723 651
+ 12330 11231
= 15725 6888
+ 12337 11238
= 15727 6898
+ 54 11238
+ 12410 15729
= 15730 15575
imp 15728 15731
imp 758 15732
+ 12347 11248
= 15734 8
+ 54 11248
+ 12417 15736
= 15737 932
imp 15735 15738
imp 758 15739
all 15740
+ 12358 11259
= 15742 8
+ 54 11259
+ 12425 15744
= 15745 243
imp 15743 15746
imp 937 15747
all 15748
all 15749
+ 15661 113
= 15751 8
+ 54 15661
+ 15753 777
= 15754 243
imp 15752 15755
imp 937 15756
all 15757
all 15758
all 15759
spec 961 12330 962
spec 15760 11231 15761
spec 15750 1 15762
spec 15741 6888 15763
spec 15733 20 15764
mp 758 15765 813
+ 2178 562
= 15767 6887
+ 2191 576
= 15769 6897
+ 12437 11376
= 15771 6944
imp 15770 15772
imp 532 15773
+ 6037 3841
= 15775 8
+ 12442 11383
= 15777 555
imp 15776 15778
imp 532 15779
all 15780
+ 11090 10229
= 15782 8
+ 12448 11391
= 15784 243
imp 15783 15785
imp 560 15786
all 15787
all 15788
+ 15660 113
= 15790 8
+ 54 15660
+ 15792 580
= 15793 243
imp 15791 15794
imp 560 15795
all 15796
all 15797
all 15798
spec 596 2178 609
spec 15799 562 15800
spec 15789 57 15801
spec 15781 6887 15802
spec 15774 113 15803
mp 532 15804 615
spec 8686 128 8698
mp 618 15806 651
mp 3899 15807 3927
mp 15768 15805 15808
mp 15726 15766 15809
mp 15681 15724 15810
mp 15623 15679 15811
= 412 15620
= 410 15617
+ 523 15624
= 14072 15815
= 14074 0
+ 15815 0
= 14075 15818
imp 15817 15819
imp 15816 15820
= 14087 8
= 14089 0
= 14090 11
imp 15823 15824
imp 15822 15825
all 15826
= 14168 8
+ 14168 20
= 15829 11
imp 213 15830
imp 15828 15831
all 15832
all 15833
spec 220 410 469
spec 15834 412 15835
spec 15827 15617 15836
spec 15821 15620 15837
= 14072 0
+ 57 409
+ 57 3539
= 15841 0
+ 515 9780
+ 54 15843
+ 10200 15844
+ 10199 15843
= 15846 15616
+ 534 9789
+ 10207 15848
= 15849 15624
+ 54 15848
+ 10211 15851
= 15852 15629
imp 15850 15853
imp 758 15854
+ 548 9801
+ 10218 15856
= 15857 8
+ 54 15856
+ 10222 15859
= 15860 932
imp 15858 15861
imp 758 15862
all 15863
+ 563 9815
+ 10232 15865
= 15866 8
+ 54 15865
+ 10236 15868
= 15869 243
imp 15867 15870
imp 937 15871
all 15872
all 15873
spec 11741 15843 11742
spec 15874 1 15875
spec 15864 15616 15876
spec 15855 0 15877
mp 758 15878 813
+ 61 9789
+ 10269 15880
= 15881 15684
imp 12512 15882
imp 532 15883
+ 61 9801
+ 10277 15885
= 15886 555
imp 12518 15887
imp 532 15888
all 15889
+ 61 9815
+ 10286 15891
= 15892 243
imp 12525 15893
imp 560 15894
all 15895
all 15896
spec 10303 9780 10304
spec 15897 57 15898
spec 15890 12331 15899
spec 15884 8 15900
mp 532 15901 615
mp 12510 15902 12586
mp 15847 15879 15903
= 409 15844
= 3539 0
= 15841 10395
imp 15906 15907
imp 10394 15908
= 14086 0
+ 57 14086
= 15911 11
imp 15910 15912
imp 663 15913
all 15914
spec 675 409 676
spec 15915 10200 15916
spec 15909 15844 15917
mp 10392 15918 10437
+ 9782 10578
+ 9781 10440
= 15921 15843
+ 9790 10446
= 15923 15848
+ 9795 10587
= 15925 15851
imp 15924 15926
imp 758 15927
+ 9802 10455
= 15929 8
+ 9807 10596
= 15931 932
imp 15930 15932
imp 758 15933
all 15934
+ 9816 10465
= 15936 8
+ 9822 10606
= 15938 243
imp 15937 15939
imp 937 15940
all 15941
all 15942
spec 9842 10440 9843
spec 15943 1 15944
spec 15935 15843 15945
spec 15928 0 15946
mp 758 15947 813
+ 9780 10439
= 15949 9780
+ 9789 10445
= 15951 9789
+ 9853 10484
= 15953 15880
imp 15952 15954
imp 532 15955
+ 9801 10454
= 15957 8
+ 9861 10491
= 15959 555
imp 15958 15960
imp 532 15961
all 15962
+ 9815 10464
= 15964 8
+ 9870 10499
= 15966 243
imp 15965 15967
imp 560 15968
all 15969
all 15970
+ 9880 580
= 15972 243
imp 9879 15973
imp 560 15974
all 15975
all 15976
all 15977
spec 596 9780 609
spec 15978 10439 15979
spec 15971 57 15980
spec 15963 9780 15981
spec 15956 8 15982
mp 532 15983 615
+ 3462 6030
= 15985 3462
imp 14865 15986
imp 758 15987
+ 3475 10519
= 15989 932
imp 14870 15990
imp 758 15991
all 15992
+ 9908 10527
= 15994 243
imp 14877 15995
imp 937 15996
all 15997
all 15998
spec 9925 3990 9926
spec 15999 1 16000
spec 15993 3447 16001
spec 15988 20 16002
mp 758 16003 813
mp 14864 16004 14924
mp 15950 15984 16005
mp 15922 15948 16006
= 3539 9970
imp 213 16008
imp 9969 16009
= 14086 11
imp 1103 16011
imp 9974 16012
all 16013
spec 9985 8 9986
spec 16014 9782 16015
spec 16010 10578 16016
mp 9967 16017 10059
mp 10760 16018 10811
subst 15906 15920 15844 16007 16019
mp 15905 15919 16020
subst 15842 15845 15617 15904 16021
spec 223 409 469
subst 15839 15840 15617 16022 16023
mp 15814 15838 16024
+ 57 411
+ 57 14073
= 16027 0
+ 61 9784
+ 10200 16029
+ 10199 9784
= 16031 15619
+ 10207 9792
= 16033 15626
+ 61 9792
+ 10211 16035
= 16036 15630
imp 16034 16037
imp 532 16038
+ 10218 9804
= 16040 8
+ 61 9804
+ 10222 16042
= 16043 555
imp 16041 16044
imp 532 16045
all 16046
+ 10232 9819
= 16048 8
+ 61 9819
+ 10236 16050
= 16051 243
imp 16049 16052
imp 560 16053
all 16054
all 16055
spec 10258 9784 10259
spec 16056 57 16057
spec 16047 15619 16058
spec 16039 0 16059
mp 532 16060 615
+ 10198 9783
= 16062 15618
+ 10206 9791
= 16064 15625
+ 10269 9854
= 16066 15685
imp 16065 16067
imp 758 16068
+ 10217 9803
= 16070 8
+ 10277 9862
= 16072 932
imp 16071 16073
imp 758 16074
all 16075
+ 10231 9818
= 16077 8
+ 10286 9871
= 16079 243
imp 16078 16080
imp 937 16081
all 16082
all 16083
spec 11780 9783 11781
spec 16084 1 16085
spec 16076 15618 16086
spec 16069 8 16087
mp 758 16088 813
+ 3833 3463
= 16090 15729
imp 11790 16091
imp 758 16092
+ 3845 6814
= 16094 932
imp 11796 16095
imp 758 16096
all 16097
+ 10324 9909
= 16099 243
imp 11803 16100
imp 937 16101
all 16102
all 16103
spec 10340 3448 10341
spec 16104 1 16105
spec 16098 11231 16106
spec 16093 20 16107
mp 758 16108 813
mp 11788 16109 11836
mp 16063 16089 16110
mp 16032 16061 16111
= 411 16029
= 14073 0
= 16027 10395
imp 16114 16115
imp 10394 16116
= 14088 0
+ 57 14088
= 16119 11
imp 16118 16120
imp 663 16121
all 16122
spec 675 411 676
spec 16123 10200 16124
spec 16117 16029 16125
mp 10392 16126 10437
+ 10580 9785
+ 10579 9784
= 16129 9784
+ 10584 9792
= 16131 9792
+ 10588 9796
= 16133 16035
imp 16132 16134
imp 618 16135
+ 10593 9804
= 16137 8
+ 10597 9808
= 16139 555
imp 16138 16140
imp 618 16141
all 16142
+ 10603 9819
= 16144 8
+ 10607 9823
= 16146 243
imp 16145 16147
imp 769 16148
all 16149
all 16150
+ 575 10616
+ 16152 113
= 16153 8
+ 61 16152
+ 16155 777
= 16156 243
imp 16154 16157
imp 769 16158
all 16159
all 16160
all 16161
spec 793 10579 806
spec 16162 9784 16163
spec 16151 57 16164
spec 16143 9784 16165
spec 16136 0 16166
mp 618 16167 651
+ 10439 9783
= 16169 9783
+ 10445 9791
= 16171 9791
+ 10638 9854
= 16173 9854
imp 16172 16174
imp 758 16175
+ 10454 9803
= 16177 8
+ 10645 9862
= 16179 932
imp 16178 16180
imp 758 16181
all 16182
+ 10464 9818
= 16184 8
+ 10653 9871
= 16186 243
imp 16185 16187
imp 937 16188
all 16189
all 16190
+ 54 10616
+ 16192 777
= 16193 243
imp 10661 16194
imp 937 16195
all 16196
all 16197
all 16198
spec 961 10439 962
spec 16199 9783 16200
spec 16191 1 16201
spec 16183 9783 16202
spec 16176 8 16203
mp 758 16204 813
+ 3990 3448
= 16206 3448
+ 3999 3459
= 16208 3459
+ 6030 3463
= 16210 3463
imp 16209 16211
imp 758 16212
+ 6293 6811
= 16214 8
+ 10519 6814
= 16216 932
imp 16215 16217
imp 758 16218
all 16219
+ 9605 9817
= 16221 8
+ 10527 9909
= 16223 243
imp 16222 16224
imp 937 16225
all 16226
all 16227
spec 10708 3448 10709
spec 16228 1 16229
spec 16220 3448 16230
spec 16213 20 16231
mp 758 16232 813
+ 4032 1056
= 16234 1056
imp 10716 16235
imp 532 16236
+ 6333 6841
= 16238 555
imp 10722 16239
imp 532 16240
all 16241
+ 9736 9941
= 16243 243
imp 10729 16244
imp 560 16245
all 16246
all 16247
spec 15454 728 15455
spec 16248 57 16249
spec 16242 728 16250
spec 16237 113 16251
mp 532 16252 615
mp 10715 16253 10754
mp 16207 16233 16254
mp 16170 16205 16255
mp 16130 16168 16256
= 8 10813
+ 10813 0
= 14073 16259
imp 4652 16260
imp 16258 16261
= 14088 11
imp 9225 16263
imp 40 16264
all 16265
spec 219 113 1108
spec 16266 10580 16267
spec 16262 9785 16268
mp 10759 16269 10842
mp 9966 16270 10130
subst 16114 16128 16029 16257 16271
mp 16113 16127 16272
subst 16028 16030 15620 16112 16273
spec 223 411 469
subst 15817 16026 15620 16274 16275
mp 15813 16025 16276
subst 15602 15621 15505 15812 16277
mp 15601 15615 16278
subst 15502 15506 15291 15600 16279
spec 223 413 469
subst 14101 15500 15291 16280 16281
mp 15485 15499 16282
subst 15275 15292 15213 15484 16283
mp 15274 15288 16284
subst 15211 15214 14202 15273 16285
spec 223 14136 469
subst 15208 15209 14202 16286 16287
mp 15184 15207 16288
mp 11035 16289 12062
subst 14197 14976 14202 15183 16290
subst 14197 14202 14188 14975 16291
mp 14194 14195 16292
intro 16293
mp 14147 14192 16294
= 395 113
imp 16296 95
all 16297
imp 16298 95
= 475 128
imp 16300 95
all 16301
imp 16302 95
= 14156 409
imp 16304 95
all 16305
imp 16306 95
imp 14120 16307
imp 16303 16308
+ 233 8
= 12850 16310
imp 16311 95
all 16312
imp 16313 95
imp 109 16314
imp 12907 16315
all 16316
= 12908 113
imp 16318 95
all 16319
imp 16320 95
+ 13584 0
= 16322 136
imp 16323 95
all 16324
imp 16325 95
imp 109 16326
imp 16321 16327
all 16328
all 16329
spec 145 12 469
spec 16330 20 16331
spec 16317 14187 16332
spec 16309 414 16333
= 12 20
imp 519 479
spec 111 12 469
spec 16336 20 16337
subst 12981 20 12 469 12983
mp 16335 16338 16339
mp 16299 16334 16340
mp 14111 16341 469
mp 14143 16295 16342
mp 14135 14137 16343
intro 16344
mp 14112 14128 16345
mp 14085 14105 16346
s 14076
+ 16348 0
= 16349 14070
imp 16350 95
all 16351
imp 16352 95
imp 16353 95
s 14091
+ 16355 0
= 16356 8
imp 16357 95
all 16358
imp 16359 95
imp 16360 95
imp 16361 14100
spec 280 414 469
spec 16362 416 16363
+ 394 14070
s 16365
+ 16366 0
= 16367 16365
imp 16368 95
all 16369
imp 16370 95
+ 12 416
spec 173 16372 469
+ 113 16348
+ 16374 0
= 16375 16365
imp 16376 95
all 16377
imp 16378 95
= 16367 16374
imp 16380 95
all 16381
imp 16382 95
+ 383 14114
s 16384
+ 16385 0
+ 128 16355
= 16386 16387
imp 16388 95
all 16389
imp 16390 95
+ 16387 0
= 16392 8
imp 16393 95
all 16394
imp 16395 95
= 16386 8
imp 16397 95
all 16398
imp 16399 95
imp 16396 16400
imp 16391 16401
+ 14640 286
+ 9023 16403
s 16404
+ 16405 0
= 16406 20
imp 16407 95
all 16408
imp 16409 95
= 16406 8
imp 16411 95
all 16412
imp 16413 95
imp 109 16414
imp 16410 16415
all 16416
s 414
+ 20 16418
s 16372
spec 126 16420 469
spec 16417 16419 16421
spec 16402 16372 16422
+ 16420 1
= 16424 16419
spec 16381 1 469
+ 16366 1
= 16427 0
= 0 16374
= 16374 0
+ 225 14199
+ 515 16431
+ 61 16432
+ 9573 16433
+ 9572 16432
= 16435 14201
+ 546 14215
+ 534 16437
+ 9580 16438
= 16439 14217
+ 61 16438
+ 9584 16441
= 16442 14221
imp 16440 16443
imp 532 16444
+ 561 14986
+ 548 16446
+ 9592 16447
= 16448 8
+ 61 16447
+ 9596 16450
= 16451 555
imp 16449 16452
imp 532 16453
all 16454
+ 575 14998
+ 563 16456
+ 9607 16457
= 16458 8
+ 61 16457
+ 9611 16460
= 16461 243
imp 16459 16462
imp 560 16463
all 16464
all 16465
spec 15336 16432 15337
spec 16466 57 16467
spec 16455 14201 16468
spec 16445 0 16469
mp 532 16470 615
+ 9571 16431
= 16472 14200
+ 9579 16437
= 16474 14216
+ 61 16437
+ 9641 16476
= 16477 14271
imp 16475 16478
imp 532 16479
+ 9591 16446
= 16481 8
+ 61 16446
+ 9649 16483
= 16484 555
imp 16482 16485
imp 532 16486
all 16487
+ 9606 16456
= 16489 8
+ 61 16456
+ 9658 16491
= 16492 243
imp 16490 16493
imp 560 16494
all 16495
all 16496
spec 15378 16431 15379
spec 16497 57 16498
spec 16488 14200 16499
spec 16480 8 16500
mp 532 16501 615
+ 3990 14199
= 16503 14199
+ 3999 14215
= 16505 14215
+ 54 14215
+ 4077 16507
= 16508 14311
imp 16506 16509
imp 618 16510
+ 6293 14986
= 16512 8
+ 54 14986
+ 7254 16514
= 16515 555
imp 16513 16516
imp 618 16517
all 16518
+ 9605 14998
= 16520 8
+ 54 14998
+ 9700 16522
= 16523 243
imp 16521 16524
imp 769 16525
all 16526
all 16527
spec 15418 14199 15419
spec 16528 57 16529
spec 16519 14199 16530
spec 16511 20 16531
mp 618 16532 651
+ 728 14198
= 16534 14198
+ 1053 14214
= 16536 14214
+ 4032 14341
= 16538 14341
imp 16537 16539
imp 532 16540
+ 5860 14985
= 16542 8
+ 6333 15122
= 16544 555
imp 16543 16545
imp 532 16546
all 16547
+ 9604 14997
= 16549 8
+ 9736 15130
= 16551 243
imp 16550 16552
imp 560 16553
all 16554
all 16555
spec 15454 14198 15455
spec 16556 57 16557
spec 16548 14198 16558
spec 16541 113 16559
mp 532 16560 615
+ 759 14367
= 16562 14367
imp 4227 16563
imp 532 16564
= 4226 8
= 16562 555
imp 16566 16567
imp 532 16568
all 16569
= 16562 243
imp 16566 16571
imp 560 16572
all 16573
all 16574
spec 1089 1484 1090
spec 16575 57 16576
spec 16570 1484 16577
spec 16565 128 16578
mp 532 16579 615
mp 4227 16580 4281
mp 16535 16561 16581
mp 16504 16533 16582
mp 16473 16502 16583
mp 16436 16471 16584
= 16418 16433
= 16348 0
= 16374 15487
imp 16587 16588
imp 15486 16589
= 16355 0
= 16387 11
imp 16591 16592
imp 824 16593
all 16594
spec 3544 16418 3545
spec 16595 9573 16596
spec 16590 16433 16597
mp 9755 16598 10191
+ 57 414
+ 57 14076
= 16601 0
+ 10200 15291
+ 10199 15290
= 16604 16432
+ 10207 15296
= 16606 16438
+ 10211 15299
= 16608 16441
imp 16607 16609
imp 532 16610
+ 10218 15305
= 16612 8
+ 10222 15308
= 16614 555
imp 16613 16615
imp 532 16616
all 16617
+ 10232 15315
= 16619 8
+ 10236 15318
= 16621 243
imp 16620 16622
imp 560 16623
all 16624
all 16625
spec 10258 15290 10259
spec 16626 57 16627
spec 16618 16432 16628
spec 16611 0 16629
mp 532 16630 615
+ 10198 15289
= 16632 16431
+ 10206 15295
= 16634 16437
+ 10269 15347
= 16636 16476
imp 16635 16637
imp 532 16638
+ 10217 15304
= 16640 8
+ 10277 15354
= 16642 555
imp 16641 16643
imp 532 16644
all 16645
+ 10231 15314
= 16647 8
+ 10286 15362
= 16649 243
imp 16648 16650
imp 560 16651
all 16652
all 16653
spec 10303 15289 10304
spec 16654 57 16655
spec 16646 16431 16656
spec 16639 8 16657
mp 532 16658 615
+ 3833 15389
= 16660 16507
imp 14309 16661
imp 758 16662
+ 3845 15396
= 16664 932
imp 14316 16665
imp 758 16666
all 16667
+ 10324 15404
= 16669 243
imp 14323 16670
imp 937 16671
all 16672
all 16673
spec 10340 13338 10341
spec 16674 1 16675
spec 16668 14199 16676
spec 16663 20 16677
mp 758 16678 813
mp 14307 16679 14386
mp 16633 16659 16680
mp 16605 16631 16681
= 16601 10395
imp 14101 16683
imp 10394 16684
+ 57 14091
= 16686 11
imp 15491 16687
imp 663 16688
all 16689
spec 675 414 676
spec 16690 10200 16691
spec 16685 15291 16692
mp 10392 16693 10437
mp 15485 16694 16282
subst 16602 16603 16433 16682 16695
spec 223 414 469
subst 16587 16600 16433 16696 16697
mp 16586 16599 16698
subst 16430 16434 14202 16585 16699
refl 16419
law 16701
subst 16429 16419 14202 16700 16702
= 16420 14202
= 16366 15185
= 16427 15187
imp 998 16706
imp 16705 16707
= 16385 8
+ 16385 1
= 16710 11
imp 998 16711
imp 16709 16712
all 16713
= 16405 8
+ 16405 20
= 16716 11
imp 213 16717
imp 16715 16718
all 16719
all 16720
spec 220 16420 469
spec 16721 1 16722
spec 16714 14202 16723
spec 16708 10857 16724
= 16366 0
+ 57 16372
+ 57 16365
= 16728 0
= 16372 15213
= 16365 0
= 16728 10395
imp 16731 16732
imp 10394 16733
= 16384 0
+ 57 16384
= 16736 11
imp 16735 16737
imp 663 16738
all 16739
spec 675 16372 676
spec 16740 10200 16741
spec 16734 15213 16742
mp 10392 16743 10437
+ 10202 14411
+ 10201 14410
= 16746 15212
+ 10208 14415
= 16748 15217
+ 10212 14418
= 16750 15220
imp 16749 16751
imp 618 16752
+ 10219 14423
= 16754 8
+ 10223 14426
= 16756 555
imp 16755 16757
imp 618 16758
all 16759
+ 10233 14432
= 16761 8
+ 10237 14435
= 16763 243
imp 16762 16764
imp 769 16765
all 16766
all 16767
spec 14258 14410 14259
spec 16768 57 16769
spec 16760 15212 16770
spec 16753 0 16771
mp 618 16772 651
+ 10270 14451
= 16774 15249
imp 14450 16775
imp 618 16776
+ 10278 14458
= 16778 555
imp 14457 16779
imp 618 16780
all 16781
+ 10287 14466
= 16783 243
imp 14465 16784
imp 769 16785
all 16786
all 16787
spec 14299 9326 14300
spec 16788 57 16789
spec 16782 14205 16790
spec 16777 8 16791
mp 618 16792 651
mp 14448 16793 14532
mp 16747 16773 16794
= 16365 14394
imp 14536 16796
imp 14392 16797
= 16384 11
imp 14540 16799
imp 9097 16800
all 16801
spec 9109 416 9110
spec 16802 10202 16803
spec 16798 14411 16804
mp 10391 16805 10847
mp 14535 16806 14966
subst 16731 16745 15213 16795 16807
mp 16730 16744 16808
subst 16729 15214 14202 15273 16809
spec 223 16372 469
subst 16726 16727 14202 16810 16811
mp 16704 16725 16812
mp 11035 16813 12062
subst 16428 14976 14202 15183 16814
subst 16428 14202 16419 16703 16815
mp 16425 16426 16816
intro 16817
mp 16383 16423 16818
= 114 394
imp 16820 95
all 16821
imp 16822 95
= 129 383
imp 16824 95
all 16825
imp 16826 95
= 16392 9259
imp 16828 95
all 16829
imp 16830 95
imp 16360 16831
imp 16827 16832
+ 9023 8
= 7416 16834
imp 16835 95
all 16836
imp 16837 95
imp 109 16838
imp 12176 16839
all 16840
= 9216 113
imp 16842 95
all 16843
imp 16844 95
+ 12012 0
= 16846 136
imp 16847 95
all 16848
imp 16849 95
imp 109 16850
imp 16845 16851
all 16852
all 16853
spec 145 20 469
spec 16854 12 16855
spec 16841 16418 16856
spec 16833 416 16857
spec 12236 12 12237
mp 408 16859 469
mp 16823 16858 16860
mp 16353 16861 469
mp 16379 16819 16862
mp 16371 16373 16863
intro 16864
mp 16354 16364 16865
mp 14080 16347 16866
intro 16867
gen 16868
gen 16869
gen 16870
gen 16871
gen 16872
mp 423 14068 16873
intro 16874
mp 426 13742 16875
intro 16876
mp 429 13002 16877
intro 16878
mp 432 9207 16879
intro 16880
mp 435 8965 16881
intro 16882
mp 438 8807 16883
intro 16884
mp 441 8602 16885
intro 16886
mp 444 8371 16887
intro 16888
mp 447 7442 16889
intro 16890
mp 450 6564 16891
intro 16892
mp 453 5623 16893
intro 16894
mp 456 2806 16895
intro 16896
mp 459 1417 16897
intro 16898
mp 462 1127 16899
intro 16900
intro 16901
imp 188 95
spec 210 0 469
spec 209 8 16904
mp 16903 16905 469
mp 196 469 16906
intro 16907
dne 16908
intro 16909
gen 16910
gen 16911
mp 281 16902 16912
intro 16913
* 233 8
+ 16915 128
* 232 16916
= 16917 0
* 262 0
+ 16919 264
* 232 233
* 16921 8
* 232 128
+ 16922 16923
= 16924 0
+ 76 264
+ 149 16923
+ 149 0
= 16927 16928
refl 16926
law 16930
subst 16929 264 8 469 16931
+ 70 16923
= 16924 16933
refl 16920
law 16935
subst 16934 262 20 469 16936
subst 16925 16926 243 16932 16937
* 128 233
* 0 16939
* 113 233
+ 16940 16941
= 0 16924
+ 16940 264
* 233 232
* 8 16945
+ 16946 16923
+ 16946 0
= 16947 16948
* 0 232
= 238 16950
spec 72 233 469
spec 16951 113 16952
refl 16944
law 16954
subst 16949 264 16941 16953 16955
+ 0 16923
= 16924 16957
= 16922 0
* 16939 0
* 16945 8
= 16961 0
* 0 233
* 128 16963
* 8 232
* 233 16965
= 16966 0
* 0 128
* 16968 233
* 8 233
* 16970 0
* 8 240
= 16971 16972
spec 92 0 469
spec 91 128 16974
spec 16973 233 16975
* 266 233
* 16915 232
= 16978 16950
= 240 16963
spec 72 128 469
spec 16980 0 16981
refl 16977
law 16983
subst 16979 266 16968 16982 16984
= 0 16978
* 16915 0
* 233 65
= 16987 16988
* 232 8
* 16990 0
* 232 65
= 16991 16992
all 16993
spec 92 128 469
spec 16994 0 16995
spec 16989 233 16996
subst 16986 16977 16964 16997 16984
subst 16967 16977 16969 16985 16998
subst 16967 16969 16940 16976 16999
* 128 240
* 233 16990
= 17002 240
spec 16951 0 16952
refl 17001
law 17005
subst 17003 240 16963 17004 17006
* 16945 0
* 233 238
= 17008 17009
spec 16994 233 16995
spec 17010 0 17011
subst 16962 17001 16964 17007 17012
subst 16962 16964 16940 17000 17013
= 16922 70
spec 16951 128 16952
refl 16919
law 17017
subst 17015 262 16939 17016 17018
subst 16959 16960 16940 17014 17019
subst 16958 16919 16940 17020 16936
subst 16925 16944 16942 16956 17021
subst 16943 16920 16942 17022 16936
+ 16968 113
* 233 17024
+ 16970 128
* 232 17026
= 17027 0
* 233 16968
+ 17029 264
* 232 16970
+ 17031 16923
= 17032 0
= 17032 16957
= 17031 0
* 0 262
* 8 16921
= 17037 65
refl 17036
law 17039
subst 17038 262 16939 17016 17040
* 16963 128
* 16965 0
* 8 238
= 17043 17044
spec 91 233 16974
spec 17045 128 17046
* 240 128
* 16990 233
= 17049 16963
refl 17048
law 17051
subst 17050 240 16963 17004 17052
= 0 17049
* 9300 8
* 17055 0
* 9300 65
= 17056 17057
all 17058
spec 92 233 469
spec 17059 0 17060
spec 16993 128 17061
subst 17054 17048 17029 17062 17052
subst 17035 17048 17042 17053 17063
subst 17035 17042 17036 17047 17064
subst 17035 17036 16940 17041 17065
refl 17030
law 17067
subst 17034 17029 16940 17066 17068
subst 17033 16944 16942 16956 17069
+ 16970 0
* 232 17071
+ 17031 238
= 17072 17073
* 9300 11
* 9300 0
+ 17055 17076
= 17075 17077
all 17078
spec 80 233 469
spec 17079 16968 17080
spec 17074 113 17081
subst 17028 17030 16942 17070 17082
= 16917 238
+ 0 128
= 16916 17085
refl 267
law 17087
subst 17086 266 16968 16982 17088
refl 268
law 17090
subst 17084 267 17024 17089 17091
subst 16918 17025 16942 17083 17092
subst 16918 16942 16920 17023 17093
subst 16918 16920 243 16938 17094
intro 17095
intro 17096
gen 17097
gen 17098
gen 17099
gen 17100
gen 17101
gen 17102
mp 277 16914 17103
intro 17104
* 128 113
= 17106 0
* 8 20
* 20 113
= 17109 76
refl 17108
law 17111
subst 17110 20 0 469 17112
* 0 113
= 17106 17114
refl 254
law 17116
subst 17115 113 8 469 17117
subst 17107 17108 65 17113 17118
intro 17119
intro 17120
gen 17121
gen 17122
gen 17123
gen 17124
mp 261 17105 17125
intro 17126
+ 17055 233
+ 16990 128
+ 17128 17129
= 17130 0
* 234 0
+ 17132 236
* 9554 8
+ 17134 3095
= 17135 0
+ 76 236
+ 149 3095
= 17138 16928
refl 17137
law 17140
subst 17139 236 8 469 17141
+ 70 3095
= 17135 17143
refl 17133
law 17145
subst 17144 234 20 469 17146
subst 17136 17137 243 17142 17147
+ 16950 9149
+ 16963 17149
= 0 17135
+ 16963 16950
+ 17152 9149
* 8 9300
+ 16965 17154
+ 17155 0
+ 17154 0
+ 16965 17157
= 17156 17158
* 20 9300
+ 17160 8
+ 17161 0
+ 17160 11
= 17162 17163
all 17164
spec 26 16963 469
spec 17165 16950 17166
spec 17159 9149 17167
+ 17152 236
+ 17155 3095
= 17170 17156
+ 0 233
= 6530 17172
spec 18 128 469
spec 17173 113 17174
refl 17169
law 17176
subst 17171 236 9149 17175 17177
+ 0 3095
= 17135 17179
= 17134 0
+ 233 232
* 17182 0
+ 232 9300
* 17184 8
= 17185 0
+ 240 238
+ 16990 17055
= 17188 0
+ 16963 238
+ 16965 17055
+ 16965 0
= 17191 17192
* 0 9300
= 17076 17194
spec 72 232 469
spec 17195 0 17196
refl 17190
law 17198
subst 17193 238 16950 17197 17199
+ 0 17055
= 17188 17201
refl 17187
law 17203
subst 17202 240 16963 17004 17204
subst 17189 17190 17152 17200 17205
* 17184 0
+ 238 17076
= 17207 17208
* 12926 0
+ 17076 65
= 17210 17211
all 17212
spec 86 233 469
spec 17213 232 17214
spec 17209 0 17215
subst 17186 17187 17152 17206 17216
= 17134 70
+ 0 9300
= 12192 17219
spec 18 232 469
spec 17220 233 17221
refl 17132
law 17223
subst 17218 234 17182 17222 17224
subst 17181 17183 17152 17217 17225
subst 17180 17132 17152 17226 17146
subst 17136 17169 17153 17178 17227
subst 17136 17153 17150 17168 17228
subst 17151 17133 17150 17229 17146
+ 16950 128
+ 16963 113
+ 17231 17232
+ 17154 233
+ 16965 128
+ 17234 17235
= 17236 0
+ 16963 9149
+ 16950 17238
+ 17154 17192
= 17240 17158
* 20 9388
+ 17242 11
+ 17242 0
+ 8 17244
= 17243 17245
all 17246
spec 37 16950 469
spec 17247 16963 17248
spec 17241 9149 17249
+ 128 17232
+ 16950 17251
+ 233 17235
+ 17154 17253
= 17254 17157
= 17253 0
+ 16963 236
+ 16965 3095
= 17258 17192
refl 17257
law 17260
subst 17259 236 9149 17175 17261
+ 233 17192
+ 16965 6530
= 17263 17264
+ 232 11
+ 8 9216
= 17266 17267
all 17268
spec 37 128 469
spec 17269 16963 17270
spec 17265 113 17271
subst 17256 17257 17238 17262 17272
refl 17252
law 17274
subst 17255 17251 17238 17273 17275
+ 17234 0
+ 17154 6530
= 17277 17278
+ 17242 8
+ 17280 0
= 17281 17243
all 17282
spec 26 16950 469
spec 17283 128 17284
spec 17279 17232 17285
subst 17237 17252 17239 17276 17286
subst 17237 17239 17150 17250 17287
+ 17231 241
+ 17234 17129
= 17290 17277
= 17129 17085
refl 241
law 17293
subst 17292 240 16963 17004 17294
refl 17289
law 17296
subst 17291 241 17232 17295 17297
+ 0 17129
= 17130 17299
= 17128 17172
refl 239
law 17302
subst 17301 238 16950 17197 17303
refl 242
law 17305
subst 17300 239 17231 17304 17306
subst 17131 17289 17233 17298 17307
subst 17131 17233 17150 17288 17308
subst 17131 17150 17133 17230 17309
subst 17131 17133 243 17148 17310
intro 17311
intro 17312
gen 17313
gen 17314
gen 17315
gen 17316
gen 17317
gen 17318
gen 17319
mp 253 17127 17320
intro 17321
+ 546 8
= 0 17323
= 17323 0
spec 6 0 469
= 17323 16
refl 226
law 17328
subst 17327 225 1 3602 17329
subst 17325 5 0 17326 17330
subst 17324 226 0 17331 17329
subst 213 0 226 17332 469
intro 17333
gen 17334
gen 17335
gen 17336
mp 231 17322 17337
intro 17338
= 9 0
spec 18 0 469
spec 17 57 17341
= 0 6578
s 2
s 367
= 17345 177
refl 17344
law 17347
subst 17346 2 0 867 17348
addS 0 1
law 17350
subst 7229 17344 177 17349 17351
refl 2286
law 17353
subst 17343 2286 177 17352 17354
subst 17340 2286 222 17342 17355
gen 17356
mp 224 17339 17357
intro 17358
= 906 28
refl 512
law 17361
subst 17360 20 0 469 17362
= 236 411
refl 214
law 17365
subst 17364 113 8 469 17366
subst 3414 512 11 17363 17367
intro 17368
intro 17369
gen 17370
gen 17371
gen 17372
gen 17373
mp 221 17359 17374
intro 17375
= 0 8
imp 17377 95
spec 199 0 469
spec 198 8 17379
imp 122 95
imp 17381 12849
spec 190 8 469
spec 17382 0 17383
mp 184 17384 469
mp 188 17380 17385
spec 12968 0 12969
refl 0
law 17388
subst 17377 0 8 469 17389
mp 105 17387 17390
mp 109 469 17391
intro 17392
mp 17378 17386 17393
intro 17394
gen 17395
gen 17396
mp 211 17376 17397
intro 17398
= 161 20
imp 17400 95
all 17401
imp 17402 95
spec 173 8 469
s 113
+ 17405 0
= 17406 20
imp 17407 95
all 17408
imp 17409 95
= 17406 8
imp 17411 95
all 17412
imp 17413 95
imp 109 17414
imp 17410 17415
+ 12317 0
= 17417 20
imp 17418 95
all 17419
imp 17420 95
= 17417 8
imp 17422 95
all 17423
imp 17424 95
imp 109 17425
imp 17421 17426
all 17427
spec 126 9 469
spec 17428 0 17429
spec 17416 8 17430
imp 213 95
imp 17432 17414
imp 122 17433
spec 199 8 469
spec 17434 0 17435
mp 109 17436 469
mp 192 17437 469
mp 196 17431 17438
mp 188 17439 469
mp 17403 17404 17440
intro 17441
dne 17442
intro 17443
intro 17444
gen 17445
gen 17446
mp 204 17399 17447
intro 17448
spec 182 0 469
mp 176 17450 469
= 17417 113
imp 17452 95
all 17453
imp 17454 95
spec 17453 0 469
+ 12317 8
= 17457 0
= 0 134
refl 136
law 17460
subst 17459 136 20 469 17461
subst 12981 20 136 17462 12983
= 17457 129
refl 8
law 17465
subst 12978 8 177 469 17466
+ 113 177
+ 128 9
= 0 17469
= 17469 0
+ 113 222
+ 128 1137
= 17473 0
+ 57 114
= 15840 222
= 129 17085
spec 18 113 469
spec 17477 0 17478
refl 17475
law 17480
subst 17476 114 411 17479 17481
+ 128 222
+ 57 129
= 17483 17484
+ 233 11
+ 8 6530
= 17486 17487
all 17488
spec 37 113 469
spec 17489 57 17490
spec 17485 0 17491
subst 17474 17475 16026 17482 17492
= 17469 129
refl 17468
law 17495
subst 17494 177 222 17356 17496
subst 17471 17472 16026 17493 17497
subst 17470 17468 16026 17498 17496
+ 636 0
+ 12478 8
= 17501 0
+ 12478 0
= 17503 17484
= 1138 520
all 17505
spec 26 57 469
spec 17506 113 17507
spec 17504 0 17508
subst 17502 17475 16026 17482 17509
= 17457 16
= 12317 0
spec 17477 57 17478
+ 128 57
= 0 17514
= 17514 0
s 8447
s 8574
= 17518 177
refl 17517
law 17520
subst 17519 8447 113 10078 17521
addS 113 1
law 17523
subst 17516 17517 17405 17522 17524
refl 6620
law 17526
subst 17515 6620 17405 17525 17527
subst 17512 6620 636 17513 17528
refl 17406
law 17530
subst 17511 17405 636 17529 17531
subst 17458 17500 16026 17510 17532
subst 17458 16026 17468 17499 17533
subst 17464 177 8 17467 17534
subst 17458 136 20 17463 17535
mp 17407 17456 17536
intro 17537
mp 17455 469 17538
intro 17539
gen 17540
mp 180 17451 17541
intro 17542
dne 17543
mp 17410 469 17544
intro 17545
= 113 114
subst 17377 0 1 469 17389
= 0 8447
refl 3560
law 17550
subst 17549 3560 20 3562 17551
subst 17547 1 0 17548 17552
subst 1103 28 8 469 17553
mp 40 469 17554
intro 17555
dne 17556
mp 17410 469 17557
intro 17558
mp 176 17546 17559
intro 17560
dne 17561
mp 17410 469 17562
intro 17563
gen 17564
mp 108 469 17565
intro 17566
dne 17567
intro 17568
intro 17569
gen 17570
gen 17571
mp 200 17449 17572
intro 17573
= 11 160
imp 17575 95
all 17576
imp 17577 95
imp 278 17578
all 17579
imp 190 17580
all 17581
imp 103 95
= 11 1
imp 17584 95
all 17585
imp 17586 95
imp 17583 17587
all 17588
ind 190
spec 103 0 469
mp 103 469 17591
intro 17592
dne 17593
intro 17594
gen 17595
mp 17589 17590 17596
= 28 17405
imp 17598 95
all 17599
imp 17600 95
= 11 12317
imp 17602 95
all 17603
imp 17604 95
spec 167 0 469
spec 166 20 17606
imp 6485 95
= 11 128
imp 17609 95
all 17610
imp 17611 95
imp 17608 17612
spec 17613 0 469
= 17417 9
imp 17615 95
all 17616
imp 17617 95
imp 6485 17618
spec 167 20 469
spec 17619 0 17620
mp 122 17621 469
subst 17425 177 8 17467 17622
mp 17410 469 17623
intro 17624
mp 17381 17614 17625
mp 12849 17607 17626
subst 17605 177 8 17467 17627
mp 17601 469 17628
intro 17629
gen 17630
mp 180 17451 17631
intro 17632
dne 17633
mp 17578 469 17634
intro 17635
= 11 17405
imp 17637 95
all 17638
imp 17639 95
spec 103 9 469
subst 17640 1 0 17548 17641
mp 17578 469 17642
intro 17643
mp 176 17636 17644
intro 17645
dne 17646
intro 17647
gen 17648
intro 17649
gen 17650
mp 17582 17597 17651
mp 191 17574 17652
intro 17653
= 177 1
imp 17655 95
= 9 177
imp 17657 95
all 17658
imp 17659 95
imp 17656 17660
imp 182 17661
all 17662
imp 1015 95
= 1 177
imp 17665 95
all 17666
imp 17667 95
imp 17664 17668
ind 182
mp 1015 469 1021
intro 17671
dne 17672
intro 17673
mp 17669 17670 17674
= 177 177
spec 17658 0 469
refl 177
law 17678
mp 17676 17677 17679
intro 17680
intro 17681
intro 17682
gen 17683
mp 17663 17675 17684
mp 183 17654 17685
intro 17686
nz 0
law 17688
+ 8 177
= 17690 367
+ 0 9
= 17692 2
= 9 1
imp 17693 17694
+ 0 160
= 17696 16
= 160 8
imp 17697 17698
all 17699
spec 49 177 469
spec 17700 1 17701
spec 17695 8 17702
+ 20 9
= 17704 0
+ 160 8
= 17706 0
= 0 3560
refl 367
law 17709
subst 17708 367 8 843 17710
subst 17707 8 367 17711 469
= 0 17706
+ 670 8
= 17714 0
= 521 222
= 28 45
spec 18 8 469
spec 17717 0 17718
refl 520
law 17720
subst 17716 11 16 17719 17721
+ 57 28
= 1154 17723
spec 17506 8 17507
spec 17724 0 17725
subst 17715 520 509 17722 17726
= 17706 16
= 160 0
spec 17717 57 17718
= 0 6599
= 6599 0
s 3560
= 17733 177
refl 17345
law 17735
subst 17734 367 8 843 17736
addS 8 1
law 17738
subst 17732 17345 9 17737 17739
refl 6578
law 17741
subst 17731 6578 9 17740 17742
subst 17729 6578 1137 17730 17743
refl 10
law 17745
subst 17728 9 1137 17744 17746
subst 17707 1138 509 17727 17747
subst 17713 10 509 17748 17746
+ 8 222
+ 20 1137
= 17751 0
+ 20 222
= 17753 17723
+ 113 11
+ 8 114
= 17755 17756
all 17757
spec 37 8 469
spec 17758 57 17759
spec 17754 0 17760
subst 17752 520 509 17722 17761
= 17704 28
refl 17690
law 17764
subst 17763 177 222 17356 17765
subst 17705 17750 509 17762 17766
subst 17705 509 10 17749 17767
subst 17705 10 367 17712 17768
mp 17691 17703 17769
mp 17655 17689 17770
mp 95 469 17771
intro 17772
gen 17773
mp 171 469 17774
intro 17775
dne 17776
intro 17777
gen 17778
mp 174 17687 17779
intro 17780
= 17406 160
imp 17782 95
all 17783
imp 17784 95
spec 17783 0 469
+ 17405 8
= 17787 177
= 0 136
refl 28
law 17790
subst 17789 28 8 469 17791
subst 12978 8 28 17792 17466
= 17787 0
+ 57 45
s 28
s 136
= 0 17797
= 17797 0
+ 45 57
+ 8 113
+ 17801 57
= 17802 0
+ 0 670
= 17750 520
spec 37 0 469
spec 36 57 17806
spec 17805 20 17807
+ 0 6599
+ 8 6620
= 17810 11
= 114 411
spec 18 20 469
spec 17812 57 17813
refl 17809
law 17815
subst 17811 6599 670 17814 17816
+ 17801 0
= 17818 17756
spec 26 0 469
spec 25 20 17820
spec 17819 57 17821
subst 17803 17809 17804 17817 17822
subst 17803 17804 17795 17808 17823
s 45
= 0 17802
+ 45 1
s 17827
+ 17801 1
s 17829
= 17830 177
add0 45
law 17832
refl 17828
law 17834
subst 17831 17827 45 17833 17835
addS 45 1
law 17837
subst 17803 17828 17825 17836 17838
refl 17800
law 17840
subst 17826 17800 17825 17839 17841
= 17797 177
spec 17812 0 17813
refl 17796
law 17845
subst 17843 28 45 17844 17846
subst 17799 17825 17800 17842 17847
subst 17799 17800 17795 17824 17848
subst 17798 17796 17795 17849 17846
+ 636 8
= 17851 0
+ 57 136
= 17853 222
refl 17723
law 17855
subst 17854 28 45 17844 17856
= 17500 17475
spec 17506 20 17507
spec 17858 0 17859
subst 17852 17723 17795 17857 17860
= 17787 16
= 17405 0
= 0 6620
= 6620 0
= 17517 177
refl 17733
law 17867
subst 17866 3560 20 3562 17868
addS 20 1
law 17870
subst 17865 17733 160 17869 17871
refl 6599
law 17873
subst 17864 6599 160 17872 17874
subst 17863 6599 670 17814 17875
refl 161
law 17877
subst 17862 160 670 17876 17878
subst 17794 1154 17795 17861 17879
subst 17794 17795 17796 17850 17880
subst 17788 28 8 17793 17881
mp 162 17786 17882
intro 17883
mp 17785 469 17884
intro 17885
gen 17886
mp 108 469 17887
intro 17888
dne 17889
intro 17890
gen 17891
gen 17892
mp 168 17781 17893
intro 17894
+ 264 0
= 17896 147
imp 17897 95
all 17898
imp 17899 95
+ 16923 0
= 17901 264
imp 17902 95
all 17903
imp 17904 95
* 8 113
+ 17906 266
+ 264 17907
= 17908 147
spec 17903 17907 469
* 20 128
+ 17911 70
+ 16923 17912
= 17913 17114
= 0 12012
refl 16310
law 17916
subst 17915 16310 128 469 17917
subst 12961 128 16310 17918 12963
* 12012 8
+ 17911 17920
+ 16923 17921
* 12012 0
= 17922 17923
= 0 409
refl 114
law 17926
subst 17925 114 20 469 17927
subst 12981 20 114 17928 12983
= 17922 0
+ 17906 16941
+ 16963 17931
+ 70 17932
* 16310 114
* 12012 409
= 0 17935
= 17935 0
+ 8 233
* 17938 411
+ 20 232
* 17940 14073
= 17941 0
+ 70 17906
+ 16963 16941
+ 17943 17944
+ 17108 17911
* 128 232
+ 16965 17947
+ 17946 17948
= 17949 0
+ 17906 17944
+ 70 17951
+ 17911 17948
+ 17108 17953
+ 17108 0
= 17954 17955
+ 17911 17192
+ 17911 0
+ 16965 17958
= 17957 17959
+ 16941 11
+ 16941 0
+ 8 17962
= 17961 17963
all 17964
spec 37 17906 469
spec 17965 16963 17966
spec 17960 16941 17967
refl 17952
law 17969
subst 17956 17951 17932 17968 17970
+ 17946 0
+ 17108 17958
= 17972 17973
+ 17109 8
+ 17975 0
+ 17109 11
= 17976 17977
all 17978
spec 26 70 469
spec 17979 17906 17980
spec 17974 17944 17981
subst 17950 17952 17933 17971 17982
* 8 411
* 233 411
+ 17984 17985
* 20 14073
* 232 14073
+ 17987 17988
= 17989 0
+ 17943 17985
+ 17946 17988
= 17992 17972
= 17988 0
+ 240 264
+ 16990 16923
= 17996 0
+ 16963 264
+ 16965 16923
= 17999 17192
refl 17998
law 18001
subst 18000 264 16941 16953 18002
= 17996 16957
refl 17995
law 18005
subst 18004 240 16963 17004 18006
subst 17997 17998 17944 18003 18007
* 232 11
+ 16990 238
= 18009 18010
spec 17079 0 17080
spec 18011 113 18012
subst 17994 17995 17944 18008 18013
refl 17991
law 18015
subst 17993 17985 17944 18014 18016
+ 0 17988
= 17989 18018
= 17987 0
+ 65 17906
+ 75 17911
+ 0 17911
= 18022 18023
spec 5992 0 5993
refl 18021
law 18026
subst 18024 65 70 18025 18027
* 113 11
* 113 0
+ 149 18030
= 18029 18031
all 18032
spec 80 8 469
spec 18033 0 18034
spec 78 113 18035
subst 18020 18021 17943 18028 18036
refl 17986
law 18038
subst 18019 17984 17943 18037 18039
subst 17990 17991 17945 18017 18040
* 17940 0
+ 76 238
= 18042 18043
+ 18030 65
= 5128 18045
all 18046
spec 86 8 469
spec 18047 233 18048
spec 18044 411 18049
subst 17942 17986 17945 18041 18050
subst 17942 17945 17933 17983 18051
* 17938 114
* 17940 409
= 18054 18042
refl 18053
law 18056
subst 18055 114 411 17479 18057
* 0 409
= 17935 18059
+ 0 232
= 9216 18061
spec 18 233 469
spec 18062 8 18063
refl 17934
law 18065
subst 18060 16310 17938 18064 18066
subst 17937 18053 17939 18058 18067
subst 17937 17939 17933 18052 18068
subst 17936 17934 17933 18069 18066
+ 16963 17906
+ 70 18071
+ 16941 18072
+ 16965 17911
+ 17108 18074
+ 17947 18075
= 18076 0
+ 16941 18071
+ 70 18078
+ 17947 18074
+ 17108 18080
= 18081 17955
= 18080 0
+ 16941 17906
+ 16963 18084
+ 17947 17911
+ 16965 18086
= 18087 17192
+ 17947 0
+ 0 17947
= 18089 18090
spec 18 16941 469
spec 18091 17906 18092
refl 18085
law 18094
subst 18088 18084 17931 18093 18095
+ 17947 17192
+ 16965 18089
= 18097 18098
* 233 9300
+ 18100 11
+ 18100 0
+ 8 18102
= 18101 18103
all 18104
spec 37 16941 469
spec 18105 16963 18106
spec 18099 17906 18107
subst 18083 18085 17932 18096 18108
refl 18079
law 18110
subst 18082 18078 17932 18109 18111
+ 17947 17955
+ 17108 18089
= 18113 18114
spec 18105 70 18106
spec 18115 18071 18116
subst 18077 18079 17933 18112 18117
* 16310 0
+ 17906 18119
+ 16941 18120
+ 17947 17921
= 18122 18089
= 17921 0
+ 70 16963
+ 17906 18125
+ 17108 16965
+ 17911 18127
= 18128 0
+ 17906 16963
+ 70 18130
+ 17911 16965
+ 17108 18132
= 18133 17955
= 17958 18023
spec 18 17906 469
spec 18135 16963 18136
refl 18131
law 18138
subst 18134 18130 18071 18137 18139
+ 17911 17955
= 18141 17973
spec 17965 70 17966
spec 18142 16963 18143
subst 18129 18131 18072 18140 18144
= 17921 17958
= 17920 0
* 17938 0
* 17940 8
= 18149 0
+ 65 240
+ 75 16990
= 18152 0
+ 70 240
+ 17108 16990
= 18155 17955
refl 18154
law 18157
subst 18156 240 16963 17004 18158
+ 0 16990
= 18152 18160
refl 18151
law 18162
subst 18161 65 70 18025 18163
subst 18153 18154 18125 18159 18164
spec 18044 0 18049
subst 18150 18151 18125 18165 18166
= 17920 70
refl 18119
law 18169
subst 18168 16310 17938 18064 18170
subst 18147 18148 18125 18167 18171
refl 18120
law 18173
subst 18146 18119 18125 18172 18174
subst 18124 18126 18072 18145 18175
refl 18121
law 18177
subst 18123 18120 18072 18176 18178
+ 0 17921
= 17922 18180
+ 264 18120
refl 18182
law 18183
subst 18181 264 16941 16953 18184
subst 17930 18121 18073 18179 18185
subst 17930 18073 17933 18118 18186
subst 17930 17933 17934 18070 18187
subst 17924 114 20 17929 18188
subst 17914 16310 128 17919 18189
mp 17909 17910 18190
intro 18191
mp 17905 469 18192
intro 18193
gen 18194
mp 117 469 18195
intro 18196
dne 18197
mp 17900 469 18198
intro 18199
gen 18200
mp 132 469 18201
intro 18202
dne 18203
intro 18204
intro 18205
gen 18206
gen 18207
gen 18208
gen 18209
mp 159 17895 18210
intro 18211
+ 2870 0
= 18213 134
imp 18214 95
all 18215
imp 18216 95
+ 7385 0
= 18218 2870
imp 18219 95
all 18220
imp 18221 95
+ 2870 11
= 18223 134
spec 18220 11 469
+ 7385 21
= 18226 411
= 18226 16846
= 18226 0
+ 113 233
+ 8 18230
+ 0 18231
+ 16310 114
+ 12012 409
= 0 18234
= 18234 0
+ 17938 411
+ 17940 14073
= 18238 0
+ 0 18230
+ 8 18240
spec 17758 0 17759
spec 35 18230 18242
+ 233 411
+ 8 18244
+ 232 14073
+ 20 18246
= 18247 28
= 18246 0
+ 0 2870
+ 8 7385
= 18251 11
spec 18062 113 18063
refl 18250
law 18254
subst 18252 2870 18230 18253 18255
+ 9300 11
+ 8 12192
= 18257 18258
all 18259
spec 37 233 469
spec 18260 0 18261
spec 17268 113 18262
subst 18249 18250 18240 18256 18263
refl 18245
law 18265
subst 18248 18244 18240 18264 18266
+ 17940 0
+ 20 9216
= 18268 18269
= 343 17755
all 18271
spec 26 8 469
spec 18272 233 18273
spec 18270 411 18274
subst 18239 18245 18241 18267 18275
subst 18239 18241 18232 18243 18276
+ 17938 114
+ 17940 409
= 18279 18268
refl 18278
law 18281
subst 18280 114 411 17479 18282
+ 0 409
= 18234 18284
refl 18233
law 18286
subst 18285 16310 17938 18064 18287
subst 18236 18278 18237 18283 18288
subst 18236 18237 18232 18277 18289
subst 18235 18233 18232 18290 18287
+ 18230 16
+ 128 232
+ 18293 512
= 18294 0
+ 0 17938
+ 113 18296
+ 8 17940
+ 128 18298
= 18299 0
+ 113 17938
+ 0 18301
+ 128 17940
+ 8 18303
= 18304 11
+ 128 28
+ 20 129
= 18306 18307
spec 17489 8 17490
spec 18308 233 18309
refl 18302
law 18311
subst 18305 18301 18231 18310 18312
+ 128 11
+ 8 129
= 18314 18315
spec 17489 0 17490
spec 18316 17938 18317
subst 18300 18302 18232 18313 18318
+ 233 16
+ 113 18320
+ 232 512
+ 128 18322
= 18323 129
= 18322 0
+ 0 16310
+ 8 12012
= 18327 11
refl 18326
law 18329
subst 18328 16310 17938 18064 18330
spec 17268 8 18262
subst 18325 18326 18296 18331 18332
refl 18321
law 18334
subst 18324 18320 18296 18333 18335
+ 18293 0
+ 128 9216
= 18337 18338
+ 16310 0
= 18340 17486
all 18341
spec 26 113 469
spec 18342 233 18343
spec 18339 16 18344
subst 18295 18321 18297 18336 18345
subst 18295 18297 18232 18319 18346
+ 18230 11
+ 18293 21
= 18349 18337
refl 18348
law 18351
subst 18350 11 16 17719 18352
+ 0 21
= 18226 18354
refl 18223
law 18356
subst 18355 2870 18230 18253 18357
subst 18229 18348 18292 18353 18358
subst 18229 18292 18232 18347 18359
subst 18229 18232 18233 18291 18360
subst 18228 114 20 17929 18361
subst 18227 16310 128 17919 18362
mp 18224 18225 18363
intro 18364
mp 18222 469 18365
intro 18366
gen 18367
mp 117 469 18368
intro 18369
dne 18370
mp 18217 469 18371
intro 18372
gen 18373
mp 132 469 18374
intro 18375
dne 18376
intro 18377
intro 18378
gen 18379
gen 18380
gen 18381
gen 18382
mp 146 18212 18383
intro 18384
= 18314 20
spec 6532 11 469
+ 233 21
= 18388 0
= 18388 16
= 0 3539
refl 409
law 18392
subst 18391 409 113 469 18393
subst 12971 113 409 18394 12973
+ 0 14073
+ 409 0
+ 3539 8
= 0 18398
= 18398 0
+ 14073 0
+ 14088 8
= 18402 0
+ 8 17085
spec 35 128 18242
+ 20 16310
= 18406 28
spec 17173 0 17174
refl 18315
law 18409
subst 18407 129 17085 18408 18410
+ 14088 0
+ 20 6530
= 18412 18413
spec 18272 128 18273
spec 18414 0 18415
subst 18403 18315 18404 18411 18416
subst 18403 18404 18396 18405 18417
= 18398 16
spec 17173 8 17174
refl 18397
law 18421
subst 18419 409 14073 18420 18422
subst 18400 18401 18396 18418 18423
subst 18399 18397 18396 18424 18422
+ 128 16
+ 233 512
= 18427 0
+ 8 3539
= 18429 11
refl 18284
law 18431
subst 18430 409 14073 18420 18432
spec 17269 0 17270
spec 17488 8 18434
subst 18428 18284 18396 18433 18435
= 18388 6530
refl 18314
law 18438
subst 18437 11 16 17719 18439
subst 18389 18426 18396 18436 18440
subst 18389 18396 18397 18425 18441
subst 18390 409 113 18395 18442
subst 18389 114 20 17929 18443
mp 18386 18387 18444
intro 18445
mp 6534 469 18446
intro 18447
gen 18448
mp 117 469 18449
intro 18450
dne 18451
mp 12172 469 18452
intro 18453
gen 18454
mp 117 469 18455
intro 18456
dne 18457
intro 18458
intro 18459
gen 18460
gen 18461
gen 18462
mp 127 18385 18463
intro 18464
spec 107 1 469
subst 8911 8 0 469 843
mp 8459 18466 18467
intro 18468
intro 18469
gen 18470
gen 18471
mp 112 18465 18472
intro 18473
spec 101 0 469
mp 6 18475 17326
intro 18476
gen 18477
mp 104 18474 18478
intro 18479
spec 96 1 469
mp 3 18481 867
intro 18482
gen 18483
mp 99 18480 18484
intro 18485
* 75 177
* 8 177
* 20 18488
= 18487 18489
imp 90 18490
all 18491
* 65 1
* 8 51
= 18493 18494
ind 90
* 75 1
= 18497 0
* 8 1
* 20 1
= 18500 76
= 0 18499
mul0 0
law 18503
refl 51
law 18505
subst 18502 51 1 18504 18506
refl 18499
law 18508
subst 18501 1 51 18507 18509
= 0 18500
mul0 8
law 18512
subst 18511 18499 1 18513 18509
subst 998 18499 18494 18510 18514
mul0 65
law 18516
subst 18498 1 18494 18515 18517
mp 18495 18496 18518
* 254 9
= 18520 0
+ 88 75
* 254 8
+ 18523 254
= 18524 0
+ 89 75
* 113 75
+ 18527 254
= 18528 0
+ 65 8
* 20 18530
+ 75 20
* 113 18532
= 18533 18030
* 20 9
= 0 18535
mulS 8 0
law 18537
refl 18488
law 18539
subst 18536 18488 18530 18538 18540
refl 18531
law 18542
subst 18534 18530 18488 18541 18543
= 0 18533
+ 75 0
* 113 18546
+ 18527 18030
= 18547 18548
* 128 11
* 128 8
+ 18551 266
= 18550 18552
all 18553
spec 80 20 469
spec 18554 65 18555
spec 18549 8 18556
subst 18545 18531 18526 18557 18543
subst 18529 18531 18489 18544 18558
+ 0 254
= 18524 18560
refl 18522
law 18562
subst 18561 88 89 469 18563
subst 18525 18526 18489 18559 18564
mulS 75 0
law 18566
subst 18521 18522 18489 18565 18567
intro 18568
gen 18569
mp 18492 18519 18570
gen 18571
gen 18572
mp 93 18486 18573
intro 18574
* 214 8
= 18576 0
* 0 21
* 8 214
= 18579 0
+ 5991 70
+ 17906 17108
= 18582 0
+ 76 70
+ 149 17108
= 18585 16928
spec 71 8 2425
refl 18584
law 18588
subst 18586 70 65 18587 18589
+ 0 17108
= 18582 18591
spec 71 20 2425
refl 18581
law 18594
subst 18592 5991 76 18593 18595
subst 18583 18584 83 18590 18596
* 8 114
+ 17906 65
= 18598 18599
spec 80 0 469
spec 79 20 18601
spec 18600 8 18602
subst 18580 18581 83 18597 18603
spec 3634 0 3635
subst 18577 18578 83 18604 18605
gen 18606
gen 18607
gen 18608
mp 87 18575 18609
intro 18610
* 20 17690
* 20 177
+ 75 18613
= 18612 18614
imp 78 18615
all 18616
* 8 2
+ 65 18499
= 18618 18619
ind 78
* 20 367
= 18622 0
= 75 0
+ 65 1
+ 75 1
= 18626 18546
refl 18625
law 18628
subst 18627 1 18499 18514 18629
= 0 18626
add0 65
law 18632
subst 18631 18625 65 18633 18629
subst 18624 18625 18619 18630 18634
= 18622 76
refl 18618
law 18637
subst 18636 2 0 867 18638
subst 18623 65 18619 18635 18639
mp 18620 18621 18640
* 113 17704
= 18642 0
* 20 12
* 113 394
= 18645 0
+ 74 20
* 113 21
+ 18648 113
= 18649 0
+ 77 20
+ 254 149
+ 18652 113
= 18653 0
+ 76 20
+ 75 18655
+ 149 113
+ 254 18657
+ 254 0
= 18658 18659
* 113 9
= 0 18661
mulS 20 0
law 18663
refl 18613
law 18665
subst 18662 18613 18655 18664 18666
refl 18656
law 18668
subst 18660 18655 18613 18667 18669
+ 18652 0
+ 254 16928
= 18671 18672
+ 17106 8
+ 18674 0
+ 17106 11
= 18675 18676
all 18677
spec 26 75 469
spec 18678 76 18679
spec 18673 20 18680
subst 18654 18656 18614 18670 18681
= 18649 411
refl 18647
law 18684
subst 18683 74 77 469 18685
subst 18650 18651 18614 18682 18686
mulS 20 11
law 18688
subst 18646 18647 18614 18687 18689
= 18642 18030
addS 8 0
law 18692
refl 18612
law 18694
subst 18691 17690 12 18693 18695
subst 18643 18644 18614 18690 18696
intro 18697
gen 18698
mp 18617 18641 18699
gen 18700
gen 18701
mp 81 18611 18702
intro 18703
* 177 8
= 18488 18705
imp 71 18706
all 18707
= 51 54
ind 71
= 18499 0
= 0 523
refl 54
law 18713
subst 18712 54 1 855 18714
subst 18711 1 54 18715 18504
mp 18709 18710 18716
= 18535 0
= 18532 0
+ 70 8
* 9 20
= 0 18721
spec 68 0 469
spec 67 8 18723
refl 18705
law 18725
subst 18722 18705 18720 18724 18726
= 18532 45
refl 18530
law 18729
subst 18728 65 70 469 18730
subst 18719 18720 18705 18727 18731
subst 18718 18530 18705 18732 18538
intro 18733
gen 18734
mp 18708 18717 18735
gen 18736
mp 73 18704 18737
intro 18738
* 9 177
+ 18488 177
= 18740 18741
imp 67 18742
all 18743
* 177 1
+ 51 1
= 18745 18746
ind 67
* 9 1
= 18749 0
+ 18499 1
= 0 18751
add0 51
law 18753
refl 18746
law 18755
subst 18752 18746 51 18754 18756
subst 998 51 18746 18757 18507
mul0 177
law 18759
subst 18750 1 18746 18758 18760
mp 18747 18748 18761
* 160 9
= 18763 0
+ 64 9
* 160 8
+ 18766 160
= 18767 0
+ 66 9
+ 75 8
+ 18770 160
= 18771 0
+ 66 8
s 18773
+ 18770 20
s 18775
= 18776 0
+ 18530 0
s 18778
+ 18532 8
s 18780
= 18781 0
+ 18530 177
+ 18532 9
= 18784 17692
refl 18783
law 18786
subst 18785 18530 18488 18541 18787
= 0 18784
addS 18530 0
law 18790
subst 18789 18783 18779 18791 18787
subst 18782 18783 18741 18788 18792
= 18776 177
+ 18770 0
+ 18546 8
= 18795 18796
+ 254 8
+ 18798 0
+ 18659 8
= 18799 18800
all 18801
spec 32 65 469
spec 18802 0 18803
spec 18797 8 18804
refl 18774
law 18806
subst 18794 18773 18778 18805 18807
subst 18777 18779 18741 18793 18808
addS 66 8
law 18810
subst 18772 18774 18741 18809 18811
= 18767 17696
refl 18765
law 18814
subst 18813 64 66 469 18815
subst 18768 18769 18741 18812 18816
mulS 9 0
law 18818
subst 18764 18765 18741 18817 18819
intro 18820
gen 18821
mp 18744 18762 18822
gen 18823
mp 69 18739 18824
intro 18825
* 57 177
= 18827 177
imp 62 18828
all 18829
ind 62
mul0 57
law 18832
mp 4835 18831 18833
* 57 9
= 18835 0
= 516 0
s 620
s 526
= 18839 0
s 61
s 515
= 18842 177
refl 18841
law 18844
subst 18843 61 0 469 18845
= 18839 177
add0 61
law 18848
refl 18838
law 18850
subst 18847 620 61 18849 18851
subst 18840 18841 177 18846 18852
addS 61 1
law 18854
subst 18837 18838 177 18853 18855
mulS 57 0
law 18857
subst 18836 622 177 18856 18858
intro 18859
gen 18860
mp 18830 18834 18861
mp 63 18826 18862
intro 18863
* 8 57
= 18865 0
+ 51 0
+ 18499 8
= 18868 0
= 18868 16
refl 18867
law 18871
subst 18870 51 1 18504 18872
subst 18869 5 0 17326 18873
mulS 0 1
law 18875
subst 18866 18867 0 18874 18876
gen 18877
mp 60 18864 18878
intro 18879
* 1 177
= 18881 1
imp 55 18882
all 18883
* 1 1
= 18885 1
ind 55
mul0 1
law 18888
mp 18886 18887 18889
* 1 9
= 18891 0
= 704 0
add0 54
law 18894
subst 18893 54 1 469 18895
mulS 1 0
law 18897
subst 18892 759 1 18896 18898
intro 18899
gen 18900
mp 18884 18890 18901
mp 56 18880 18902
intro 18903
gen 18504
mp 53 18904 18905
intro 18906
= 114 28
= 113 20
imp 18908 18909
= 129 11
imp 18911 824
all 18912
spec 43 20 469
spec 18913 8 18914
spec 18910 0 18915
= 17801 0
spec 17 8 17341
subst 18917 16 11 18918 469
subst 5036 45 11 18919 17844
mp 39 18916 18920
intro 18921
gen 18922
gen 18923
gen 18924
mp 50 18907 18925
intro 18926
+ 20 177
= 18928 17690
imp 18929 40
imp 41 18930
all 18931
= 367 2
imp 18933 105
ind 41
subst 8911 2 0 867 469
subst 213 367 0 18936 17711
intro 18937
mp 18934 18935 18938
= 17796 12
inj 28 11
law 18941
+ 113 9
= 18943 0
subst 18944 17690 12 18693 469
= 0 18943
addS 20 0
law 18947
refl 18928
law 18949
subst 18946 18928 17796 18948 18950
subst 17799 18928 12 18945 18951
mp 18940 18942 18952
mp 39 469 18953
intro 18954
intro 18955
gen 18956
mp 18932 18939 18957
gen 18958
gen 18959
mp 44 18927 18960
intro 18961
+ 113 21
= 18963 0
+ 906 0
+ 20 114
= 18965 18966
spec 18272 20 18273
spec 18967 0 18968
= 13003 16
spec 17812 8 17813
refl 22
law 18972
subst 18970 21 512 18971 18973
subst 13243 8966 34 18969 18974
= 0 13003
+ 113 28
= 314 18977
= 18397 18314
all 18979
spec 26 20 469
spec 18980 8 18981
spec 18978 0 18982
subst 18976 22 23 18983 18973
subst 18964 22 34 18975 18984
gen 18985
gen 18986
gen 18987
mp 38 18962 18988
intro 18989
+ 20 16
+ 136 20
= 0 18992
spec 18980 0 18981
spec 18271 8 18994
refl 29
law 18996
subst 18993 29 18991 18995 18997
= 18963 114
refl 23
law 19000
subst 18999 11 16 17719 19001
subst 18964 18991 29 18998 19002
subst 13243 23 29 19003 18983
gen 19004
gen 19005
gen 19006
mp 33 18990 19007
intro 19008
+ 21 177
+ 20 17690
= 19010 19011
imp 24 19012
all 19013
+ 11 1
+ 8 2
= 19015 19016
ind 24
+ 21 1
= 19019 0
= 21 28
= 0 367
refl 2
law 19023
subst 19022 2 0 867 19024
refl 11
law 19026
subst 19021 0 2 19025 19027
add0 11
law 19029
subst 19020 11 19016 19028 19030
mp 19017 19018 19031
+ 214 9
= 19033 0
s 22
s 13003
= 19036 0
s 23
s 18963
= 19039 0
= 13743 114
= 0 17704
subst 19042 17690 12 18693 17765
refl 402
law 19044
subst 19041 12 17690 19043 19045
= 0 13743
addS 20 11
law 19048
subst 19047 402 19038 19049 19045
subst 19040 402 19011 19046 19050
= 19036 177
refl 19035
law 19053
subst 19052 22 23 469 19054
subst 19037 19038 19011 19051 19055
addS 21 0
law 19057
subst 19034 19035 19011 19056 19058
intro 19059
gen 19060
mp 19014 19032 19061
gen 19062
gen 19063
mp 27 19009 19064
intro 19065
+ 177 8
= 17690 19067
imp 17 19068
all 19069
= 2 5
ind 17
= 0 836
refl 5
law 19074
subst 19073 5 0 17326 19075
subst 8459 0 5 19076 867
mp 19071 19072 19077
+ 9 20
= 0 19079
spec 14 0 469
spec 13 8 19081
refl 19067
law 19083
subst 19080 19067 9036 19082 19084
= 394 177
subst 19086 11 16 469 899
subst 519 9036 19067 19085 19087
subst 17705 12 19067 19088 18693
intro 19089
gen 19090
mp 19070 19078 19091
gen 19092
mp 19 19066 19093
intro 19094
+ 9 177
s 17690
= 19096 19097
imp 13 19098
all 19099
+ 177 1
= 19101 17344
ind 13
+ 9 1
= 19104 0
subst 17657 0 2 19025 17679
add0 177
law 19107
subst 19105 177 17344 19106 19108
mp 19102 19103 19109
+ 160 9
= 19111 0
s 10
s 17706
= 19114 0
= 9230 177
refl 9315
law 19117
subst 19116 12 17690 19043 19118
= 19114 177
refl 19113
law 19121
subst 19120 10 12 469 19122
subst 19115 9315 19097 19119 19123
addS 9 0
law 19125
subst 19112 19113 19097 19124 19126
intro 19127
gen 19128
mp 19100 19110 19129
gen 19130
mp 15 19095 19131
intro 19132
+ 1 177
= 19134 177
imp 6 19135
all 19136
ind 6
mp 758 19138 873
+ 1 9
= 19140 0
s 5
s 836
= 19143 177
refl 19142
law 19145
subst 19144 5 0 469 19146
addS 1 0
law 19148
subst 19141 19142 177 19147 19149
intro 19150
gen 19151
mp 19137 19139 19152
mp 7 19133 19153
intro 19154
gen 867
mp 4 19155 19156"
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
    (((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (n0 + n1))) → False)) → False))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → (((∀ n1 : Nat, (((n0 + n1) = ((Nat.succ (Nat.succ (Nat.succ 0))) * 0)) → False)) → False) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1)) + n2) = n0) → False)) → False) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n1 + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((n0 + n1) + n3) = (Nat.succ 0)) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (n0 + n2)) → False)) → False) → ((∀ n3 : Nat, (((n0 + n3) = ((Nat.succ (Nat.succ (Nat.succ 0))) * n2)) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n1 + n3) = n2) → False)) → False) → (((∀ n3 : Nat, (((n0 + n3) = ((Nat.succ (Nat.succ (Nat.succ 0))) * n1)) → False)) → False) → ((∀ n3 : Nat, (((n0 + n3) = ((Nat.succ (Nat.succ (Nat.succ 0))) * n2)) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n1 + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((n0 + n2) + n3) = (Nat.succ 0)) → False)) → False) → ((∀ n3 : Nat, ((((n0 + n1) + n3) = (Nat.succ 0)) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n1 + n3) = n2) → False)) → False) → (((∀ n3 : Nat, (((n2 + n3) = ((Nat.succ (Nat.succ (Nat.succ 0))) * n0)) → False)) → False) → ((∀ n3 : Nat, (((n1 + n3) = ((Nat.succ (Nat.succ (Nat.succ 0))) * n0)) → False)) → False)))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, ((((n0 + 0) + n1) = (Nat.succ 0)) → False)) → False) → ((∀ n1 : Nat, (((n0 + n1) = (Nat.succ 0)) → False)) → False))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, (((n0 + n1) = ((Nat.succ (Nat.succ (Nat.succ 0))) * 0)) → False)) → False) → ((∀ n1 : Nat, (((n0 + n1) = (Nat.succ 0)) → False)) → False))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, (((n0 + n1) = (Nat.succ 0)) → False)) → False) → ((∀ n1 : Nat, ((((n0 + 0) + n1) = (Nat.succ 0)) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + n1) = (n1 + n0)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((n0 = (Nat.succ (n1 + n2))) → ((n1 = n3) → ((n2 = n4) → (n0 = (Nat.succ (n3 + n4))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((Nat.succ ((Nat.succ (n0 + n1)) + n2)) = (((n0 + n1) + n2) + (Nat.succ (Nat.succ 0))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((Nat.succ (n0 + (Nat.succ (n1 + n2)))) = (((n0 + n1) + n2) + (Nat.succ (Nat.succ 0))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((n2 = (Nat.succ (n3 + n4))) → ((Nat.succ ((Nat.succ (n0 + n3)) + (Nat.succ (n4 + n1)))) = (((n0 + n2) + n1) + (Nat.succ (Nat.succ 0)))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (n0 + n1)))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) → ((∃ n1 : Nat, ((n0 + n1) = ((Nat.succ (Nat.succ (Nat.succ 0))) * 0))) → False))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1)) + n2) = n0)) → False)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n1 + n3) = n2)) → ((∃ n3 : Nat, (((n0 + n1) + n3) = (Nat.succ 0))) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (n0 + n2))) → (∃ n3 : Nat, ((n0 + n3) = ((Nat.succ (Nat.succ (Nat.succ 0))) * n2))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n1 + n3) = n2)) → ((∃ n3 : Nat, ((n0 + n3) = ((Nat.succ (Nat.succ (Nat.succ 0))) * n1))) → (∃ n3 : Nat, ((n0 + n3) = ((Nat.succ (Nat.succ (Nat.succ 0))) * n2)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n1 + n3) = n2)) → ((∃ n3 : Nat, (((n0 + n2) + n3) = (Nat.succ 0))) → (∃ n3 : Nat, (((n0 + n1) + n3) = (Nat.succ 0)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n1 + n3) = n2)) → ((∃ n3 : Nat, ((n2 + n3) = ((Nat.succ (Nat.succ (Nat.succ 0))) * n0))) → (∃ n3 : Nat, ((n1 + n3) = ((Nat.succ (Nat.succ (Nat.succ 0))) * n0)))))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (((n0 + 0) + n1) = (Nat.succ 0))) → (∃ n1 : Nat, ((n0 + n1) = (Nat.succ 0))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, ((n0 + n1) = ((Nat.succ (Nat.succ (Nat.succ 0))) * 0))) → (∃ n1 : Nat, ((n0 + n1) = (Nat.succ 0))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, ((n0 + n1) = (Nat.succ 0))) → (∃ n1 : Nat, (((n0 + 0) + n1) = (Nat.succ 0))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + n1) = (n1 + n0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((n0 = (Nat.succ (n1 + n2))) → ((n1 = n3) → ((n2 = n4) → (n0 = (Nat.succ (n3 + n4))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((Nat.succ ((Nat.succ (n0 + n1)) + n2)) = (((n0 + n1) + n2) + (Nat.succ (Nat.succ 0))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((Nat.succ (n0 + (Nat.succ (n1 + n2)))) = (((n0 + n1) + n2) + (Nat.succ (Nat.succ 0))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((n2 = (Nat.succ (n3 + n4))) → ((Nat.succ ((Nat.succ (n0 + n3)) + (Nat.succ (n4 + n1)))) = (((n0 + n2) + n1) + (Nat.succ (Nat.succ 0)))))))))))))))))))))))) :=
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
