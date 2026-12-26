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
v n1
* 1 4
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n2
* 2 6
+ 13 0
= 12 14
imp 15 8
all 16
imp 17 8
imp 18 8
imp 11 19
imp 20 8
v n3
s 22
+ 23 2
v n7
= 24 25
imp 26 8
all 27
imp 28 8
s 12
+ 30 2
v n4
* 23 32
s 33
= 31 34
imp 35 8
all 36
imp 37 8
v n5
* 2 34
+ 40 12
= 39 41
imp 42 8
all 43
imp 44 8
imp 45 8
imp 38 46
imp 47 8
s 1
+ 49 2
= 50 12
imp 51 8
all 52
imp 53 8
s 49
s 55
* 4 4
* 56 57
s 56
s 59
s 60
s 61
s 62
s 63
+ 58 64
= 2 65
imp 54 66
+ 12 2
= 68 1
imp 69 8
all 70
imp 71 8
* 56 4
s 64
s 74
s 75
s 76
+ 73 77
= 2 78
imp 72 79
imp 80 8
imp 67 81
imp 82 8
s 4
+ 84 2
s 23
* 86 32
s 87
= 85 88
imp 89 8
all 90
imp 91 8
* 2 88
+ 93 4
= 39 94
imp 95 8
all 96
imp 97 8
imp 98 8
imp 92 99
imp 100 8
imp 83 101
imp 48 102
imp 29 103
all 104
all 105
all 106
s 32
* 108 4
s 109
= 24 110
imp 111 8
all 112
imp 113 8
* 2 110
+ 115 22
= 12 116
imp 117 8
all 118
imp 119 8
imp 120 8
imp 114 121
imp 122 8
imp 123 8
imp 107 124
imp 125 8
imp 126 8
imp 21 127
imp 128 8
imp 129 8
all 130
imp 131 8
imp 132 8
all 133
imp 134 8
imp 135 8
all 136
imp 137 8
all 138
v n8
= 24 140
imp 141 8
all 142
imp 143 8
imp 144 103
all 145
all 146
all 147
s 39
* 149 4
s 150
= 24 151
imp 152 8
all 153
imp 154 8
* 2 151
+ 156 22
= 12 157
imp 158 8
all 159
imp 160 8
imp 161 8
imp 155 162
imp 163 8
imp 164 8
imp 148 165
imp 166 8
imp 167 8
imp 21 168
imp 169 8
imp 170 8
all 171
imp 172 8
imp 173 8
all 174
imp 175 8
= 12 4
imp 135 177
imp 176 178
all 179
all 180
all 181
imp 182 8
imp 139 183
imp 184 8"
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
* 51 5
s 217
= 216 218
imp 219 89
all 220
imp 221 89
* 1 218
+ 223 0
= 17 224
imp 225 89
all 226
imp 227 89
imp 228 89
imp 222 229
imp 230 89
s 112
+ 232 1
= 233 0
imp 234 89
all 235
imp 236 89
* 232 127
s 238
= 169 239
imp 240 89
all 241
imp 242 89
v n5
* 1 239
+ 245 17
= 244 246
imp 247 89
all 248
imp 249 89
imp 250 89
imp 243 251
imp 252 89
s 51
+ 254 1
= 255 17
imp 256 89
all 257
imp 258 89
s 254
s 260
* 5 5
* 261 262
s 261
s 264
s 265
s 266
s 267
s 268
+ 263 269
= 1 270
imp 259 271
= 25 51
imp 273 89
all 274
imp 275 89
* 261 5
s 269
s 278
s 279
s 280
+ 277 281
= 1 282
imp 276 283
imp 284 89
imp 272 285
imp 286 89
s 232
* 288 127
s 289
= 7 290
imp 291 89
all 292
imp 293 89
* 1 290
+ 295 5
= 244 296
imp 297 89
all 298
imp 299 89
imp 300 89
imp 294 301
imp 302 89
imp 287 303
imp 253 304
imp 237 305
all 306
all 307
all 308
imp 231 89
imp 309 310
imp 311 89
imp 312 89
imp 231 313
imp 314 89
imp 315 89
all 316
imp 317 89
imp 318 89
all 319
imp 320 89
imp 287 89
all 322
imp 323 89
all 324
= 216 6
imp 326 89
all 327
imp 328 89
all 329
= 216 17
imp 331 89
all 332
imp 333 89
= 216 5
imp 335 89
all 336
imp 337 89
= 216 69
imp 339 89
all 340
imp 341 89
imp 338 342
imp 334 343
all 344
all 345
* 112 1
= 347 17
imp 348 89
all 349
imp 350 89
= 347 69
imp 352 89
all 353
imp 354 89
imp 351 355
all 356
all 357
all 358
imp 173 108
all 360
all 361
= 25 69
imp 363 89
all 364
imp 365 89
imp 338 366
all 367
all 368
= 8 112
imp 370 89
all 371
imp 372 89
= 59 17
imp 374 89
all 375
imp 376 89
imp 373 377
imp 338 378
all 379
imp 121 89
imp 380 381
imp 382 89
imp 383 89
imp 338 384
imp 385 89
imp 386 89
all 387
imp 388 89
all 389
all 390
= 7 232
imp 392 89
all 393
imp 394 89
* 232 1
+ 396 5
= 397 17
imp 398 89
all 399
imp 400 89
imp 401 89
imp 395 402
imp 403 89
imp 404 89
all 405
imp 406 89
all 407
all 408
* 168 112
s 410
= 7 411
imp 412 89
all 413
imp 414 89
* 411 1
+ 416 5
= 417 127
imp 418 89
all 419
imp 420 89
imp 421 89
imp 415 422
imp 423 89
* 1 411
+ 425 5
= 127 426
imp 427 89
all 428
imp 429 89
imp 430 89
imp 415 431
imp 432 89
imp 424 433
all 434
all 435
all 436
all 437
imp 433 89
all 439
imp 440 89
all 441
all 442
all 443
imp 338 197
all 445
* 5 262
s 447
= 58 448
imp 449 89
all 450
imp 451 89
imp 338 452
all 453
* 112 17
* 455 59
* 148 70
= 456 457
all 458
all 459
all 460
all 461
= 216 127
imp 463 89
all 464
imp 465 89
= 8 127
imp 467 89
all 468
imp 469 89
= 59 244
imp 471 89
all 472
imp 473 89
imp 470 474
imp 338 475
all 476
= 25 112
imp 478 89
all 479
imp 480 89
= 7 17
imp 482 89
all 483
imp 484 89
* 168 244
s 486
* 487 5
* 232 244
s 489
* 490 1
s 491
= 488 492
imp 493 89
all 494
imp 495 89
imp 496 89
all 497
imp 498 89
imp 485 499
imp 481 500
imp 477 501
imp 466 502
all 503
all 504
all 505
all 506
s 70
* 5 508
+ 509 1
* 17 510
s 511
s 69
* 513 508
= 512 514
all 515
all 516
all 517
= 59 112
imp 519 89
all 520
imp 521 89
imp 204 522
imp 338 523
all 524
= 7 112
imp 526 89
all 527
imp 528 89
* 6 127
s 530
* 531 1
* 239 17
s 533
= 532 534
imp 535 89
all 536
imp 537 89
imp 529 538
all 539
imp 540 89
all 541
imp 542 89
imp 525 543
imp 334 544
all 545
all 546
s 396
+ 455 5
* 548 549
+ 17 550
* 1 549
+ 552 17
* 553 232
+ 554 5
= 551 555
all 556
all 557
all 558
all 559
* 239 1
= 561 5
imp 562 89
all 563
imp 564 89
+ 244 5
= 566 246
imp 567 89
all 568
imp 569 89
imp 570 89
imp 243 571
imp 572 89
imp 565 573
imp 253 574
all 575
all 576
all 577
all 578
all 579
= 216 112
imp 581 89
all 582
imp 583 89
= 59 127
imp 585 89
all 586
imp 587 89
imp 373 588
imp 338 589
all 590
= 5 246
imp 592 89
all 593
imp 594 89
imp 595 89
imp 243 596
imp 597 89
= 169 244
imp 599 89
all 600
imp 601 89
v n6
* 168 603
s 604
= 7 605
imp 606 89
all 607
imp 608 89
v n7
* 1 605
+ 611 5
= 610 612
imp 613 89
all 614
imp 615 89
imp 616 89
imp 609 617
imp 618 89
= 112 612
imp 620 89
all 621
imp 622 89
imp 623 89
imp 609 624
imp 625 89
imp 619 626
imp 602 627
all 628
all 629
imp 630 89
imp 598 631
imp 632 89
imp 633 89
all 634
imp 635 89
imp 373 636
imp 591 637
imp 584 638
all 639
all 640
all 641
all 642
imp 433 470
all 644
all 645
all 646
all 647
imp 200 485
all 649
all 650
s 127
+ 652 1
s 244
= 653 654
imp 655 89
all 656
imp 657 89
* 652 5
+ 659 112
= 660 244
* 652 1
+ 662 17
= 663 244
imp 664 204
imp 661 665
imp 658 666
all 667
all 668
all 669
all 670
all 671
all 672
= 169 232
imp 674 89
all 675
imp 676 89
+ 396 17
= 678 127
imp 679 89
all 680
imp 681 89
imp 682 89
imp 677 683
imp 684 89
= 397 127
imp 686 89
all 687
imp 688 89
imp 689 89
imp 395 690
imp 691 89
imp 692 104
imp 685 693
all 694
all 695
all 696
all 697
imp 433 424
all 699
all 700
all 701
all 702
= 7 239
imp 704 89
all 705
imp 706 89
+ 245 5
= 244 708
imp 709 89
all 710
imp 711 89
imp 712 89
imp 707 713
imp 714 89
imp 715 104
imp 253 716
all 717
all 718
all 719
all 720
all 721
= 128 5
imp 723 89
all 724
imp 725 89
* 168 127
s 727
= 7 728
imp 729 89
all 730
imp 731 89
* 1 728
+ 733 5
= 112 734
imp 735 89
all 736
imp 737 89
imp 738 89
imp 732 739
imp 740 89
imp 619 741
imp 602 742
all 743
all 744
imp 745 89
all 746
imp 747 89
imp 726 748
imp 380 749
imp 338 750
all 751
all 752
all 753
all 754
s 659
= 233 756
imp 757 89
all 758
imp 759 89
* 1 756
+ 761 112
= 17 762
imp 763 89
all 764
imp 765 89
imp 766 89
imp 760 767
imp 768 89
= 169 603
imp 770 89
all 771
imp 772 89
* 168 610
s 774
= 7 775
imp 776 89
all 777
imp 778 89
v n8
* 1 775
+ 781 5
= 780 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 779 787
imp 788 89
imp 789 433
imp 773 790
all 791
all 792
imp 793 89
imp 769 794
imp 795 89
imp 796 89
all 797
imp 798 89
imp 799 89
all 800
imp 801 89
all 802
all 803
all 804
all 805
* 168 780
s 807
= 7 808
imp 809 89
all 810
imp 811 89
v n9
* 1 808
+ 814 5
= 813 815
imp 816 89
all 817
imp 818 89
imp 819 89
imp 812 820
imp 821 89
imp 822 619
imp 602 823
all 824
all 825
= 169 112
imp 827 89
all 828
imp 829 89
= 244 734
imp 831 89
all 832
imp 833 89
imp 834 89
imp 732 835
imp 836 89
imp 837 619
imp 830 838
imp 826 839
all 840
all 841
all 842
all 843
all 844
all 845
all 846
imp 186 89
imp 848 204
all 849
all 850
= 255 112
imp 852 89
all 853
imp 854 89
* 17 17
* 261 856
+ 857 269
= 5 858
imp 855 859
= 113 51
imp 861 89
all 862
imp 863 89
* 261 17
+ 865 281
= 5 866
imp 864 867
imp 868 89
imp 860 869
imp 870 89
= 1 858
imp 855 872
= 1 866
imp 864 874
imp 875 89
imp 873 876
imp 877 89
imp 878 104
imp 871 879
all 880
all 881
all 882
= 233 780
imp 884 89
all 885
imp 886 89
imp 887 305
all 888
all 889
all 890
* 654 5
s 892
= 653 893
imp 894 89
all 895
imp 896 89
* 1 893
+ 898 127
= 17 899
imp 900 89
all 901
imp 902 89
imp 903 89
imp 897 904
imp 905 89
imp 906 89
imp 891 907
imp 908 89
imp 909 89
imp 231 910
imp 911 89
imp 912 89
all 913
imp 914 89
imp 915 89
all 916
imp 917 89
s 780
= 233 919
imp 920 89
all 921
imp 922 89
imp 923 305
all 924
all 925
all 926
s 654
* 928 5
s 929
= 233 930
imp 931 89
all 932
imp 933 89
* 1 930
+ 935 112
= 17 936
imp 937 89
all 938
imp 939 89
imp 940 89
imp 934 941
imp 942 89
imp 943 89
imp 927 944
imp 945 89
imp 946 89
imp 231 947
imp 948 89
imp 949 89
all 950
imp 951 89
imp 952 89
all 953
imp 954 89
imp 287 955
imp 918 956
all 957
all 958
all 959
= 233 610
imp 961 89
all 962
imp 963 89
imp 964 305
all 965
all 966
all 967
imp 769 89
imp 968 969
imp 970 89
imp 971 89
imp 231 972
imp 973 89
imp 974 89
all 975
imp 976 89
imp 977 89
all 978
imp 979 89
imp 980 89
all 981
imp 982 89
all 983
s 610
= 233 985
imp 986 89
all 987
imp 988 89
imp 989 305
all 990
all 991
all 992
s 652
* 994 5
s 995
= 233 996
imp 997 89
all 998
imp 999 89
* 1 996
+ 1001 112
= 17 1002
imp 1003 89
all 1004
imp 1005 89
imp 1006 89
imp 1000 1007
imp 1008 89
imp 1009 89
imp 993 1010
imp 1011 89
imp 1012 89
imp 231 1013
imp 1014 89
imp 1015 89
all 1016
imp 1017 89
imp 1018 89
all 1019
imp 1020 89
= 233 893
imp 1022 89
all 1023
imp 1024 89
+ 898 112
= 17 1026
imp 1027 89
all 1028
imp 1029 89
imp 1030 89
imp 1025 1031
imp 1032 89
imp 1033 89
imp 891 1034
imp 1035 89
imp 1036 89
imp 231 1037
imp 1038 89
imp 1039 89
all 1040
imp 1041 89
imp 1042 89
all 1043
imp 1044 89
= 255 5
imp 1046 89
all 1047
imp 1048 89
* 1 1
* 261 1050
+ 1051 269
= 5 1052
imp 1049 1053
= 8 51
imp 1055 89
all 1056
imp 1057 89
* 261 1
+ 1059 281
= 5 1060
imp 1058 1061
imp 1062 89
imp 1054 1063
imp 1064 89
imp 1065 89
imp 1045 1066
imp 1067 89
imp 1068 89
all 1069
imp 1070 89
imp 1021 1071
all 1072
all 1073
= 8 262
imp 1075 89
all 1076
imp 1077 89
all 1078
imp 287 186
all 1080
all 1081
= 233 218
imp 1083 89
all 1084
imp 1085 89
+ 223 112
= 17 1087
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
imp 1086 1092
imp 1093 89
imp 1094 89
imp 309 1095
imp 1096 89
imp 1097 89
imp 231 1098
imp 1099 89
imp 1100 89
all 1101
imp 1102 89
imp 1103 89
all 1104
imp 1105 89
imp 1106 191
all 1107
imp 1045 104
imp 918 1109
all 1110
all 1111
all 1112
= 233 127
imp 1114 89
all 1115
imp 1116 89
= 233 813
imp 1118 89
all 1119
imp 1120 89
imp 1121 305
all 1122
all 1123
all 1124
s 603
* 1126 5
s 1127
= 233 1128
imp 1129 89
all 1130
imp 1131 89
* 1 1128
+ 1133 112
= 17 1134
imp 1135 89
all 1136
imp 1137 89
imp 1138 89
imp 1132 1139
imp 1140 89
imp 1141 89
imp 1125 1142
imp 1143 89
imp 1144 89
imp 231 1145
imp 1146 89
imp 1147 89
all 1148
imp 1149 89
imp 1150 89
all 1151
imp 1152 89
imp 1153 186
imp 918 1154
imp 1117 1155
all 1156
all 1157
all 1158
all 1159
imp 980 37
imp 1045 1161
all 1162
all 1163
all 1164
hyp
mp 984 1166 1166
mp 1165 1167 1166
intro 1168
intro 1169
= 233 17
imp 1171 89
all 1172
imp 1173 89
imp 1174 89
imp 830 89
= 112 1
imp 470 1177
imp 726 1178
spec 214 17 1166
spec 1179 5 1180
= 233 5
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
imp 1186 373
spec 850 5 1166
spec 1187 17 1188
mp 1176 1189 1166
mp 117 1181 1190
= 653 5
imp 1192 89
all 1193
imp 1194 89
imp 1195 89
imp 1196 470
spec 850 17 1166
spec 1197 5 1198
mp 1175 1199 1166
mp 481 1191 1200
mp 37 1166 1201
intro 1202
spec 181 1 1166
= 653 244
imp 1205 89
all 1206
imp 1207 89
= 653 1128
imp 1209 89
all 1210
imp 1211 89
+ 1133 127
= 17 1213
imp 1214 89
all 1215
imp 1216 89
imp 1217 89
imp 1212 1218
imp 1219 89
imp 1220 89
imp 1125 1221
imp 1222 89
imp 1223 89
imp 231 1224
imp 1225 89
imp 1226 89
all 1227
imp 1228 89
imp 1229 89
all 1230
imp 1231 89
v n10
= 233 1233
imp 1234 89
all 1235
imp 1236 89
imp 1237 305
all 1238
all 1239
all 1240
* 985 5
s 1242
= 233 1243
imp 1244 89
all 1245
imp 1246 89
* 1 1243
+ 1248 112
= 17 1249
imp 1250 89
all 1251
imp 1252 89
imp 1253 89
imp 1247 1254
imp 1255 89
imp 1256 89
imp 1241 1257
imp 1258 89
imp 1259 89
imp 231 1260
imp 1261 89
imp 1262 89
all 1263
imp 1264 89
imp 1265 89
all 1266
imp 1267 89
imp 1268 186
imp 1232 1269
imp 1208 1270
all 1271
= 233 603
imp 1273 89
all 1274
imp 1275 89
v n11
= 233 1277
imp 1278 89
all 1279
imp 1280 89
imp 1281 305
all 1282
all 1283
all 1284
* 919 5
s 1286
= 233 1287
imp 1288 89
all 1289
imp 1290 89
* 1 1287
+ 1292 112
= 17 1293
imp 1294 89
all 1295
imp 1296 89
imp 1297 89
imp 1291 1298
imp 1299 89
imp 1300 89
imp 1285 1301
imp 1302 89
imp 1303 89
imp 231 1304
imp 1305 89
imp 1306 89
all 1307
imp 1308 89
imp 1309 89
all 1310
imp 1311 89
imp 1312 186
imp 918 1313
imp 1276 1314
all 1315
all 1316
spec 1159 17 1166
spec 1317 5 1318
spec 1272 1 1319
spec 1156 1 1320
mp 830 1321 1166
mp 980 1322 1166
mp 1045 1323 1166
mp 180 1204 1324
intro 1325
dne 1326
mp 37 1166 1327
intro 1328
mp 1176 1203 1329
intro 1330
dne 1331
mp 37 1166 1332
intro 1333
= 653 112
imp 1335 89
all 1336
imp 1337 89
imp 1045 186
imp 1232 1339
imp 1338 1340
+ 654 1
= 1342 127
imp 1343 89
all 1344
imp 1345 89
= 653 1243
imp 1347 89
all 1348
imp 1349 89
+ 1248 127
= 17 1351
imp 1352 89
all 1353
imp 1354 89
imp 1355 89
imp 1350 1356
imp 1357 89
imp 1358 89
imp 1241 1359
imp 1360 89
imp 1361 89
imp 231 1362
imp 1363 89
imp 1364 89
all 1365
imp 1366 89
imp 1367 89
all 1368
imp 1369 89
imp 1370 1154
imp 1346 1371
all 1372
= 233 244
imp 1374 89
all 1375
imp 1376 89
imp 918 1269
imp 1377 1378
all 1379
all 1380
spec 1159 5 1166
spec 1381 17 1382
spec 1373 1 1383
spec 1341 1 1384
mp 1174 1385 1166
mp 1045 1386 1166
mp 980 1387 1166
mp 180 1204 1388
intro 1389
dne 1390
mp 37 1166 1391
intro 1392
mp 1175 1334 1393
intro 1394
dne 1395
intro 1396
intro 1397
gen 1398
gen 1399
gen 1400
mp 1165 1170 1401
intro 1402
= 233 652
imp 1404 89
all 1405
imp 1406 89
s 813
= 233 1408
imp 1409 89
all 1410
imp 1411 89
imp 1412 305
all 1413
all 1414
all 1415
s 1126
* 1417 5
s 1418
= 233 1419
imp 1420 89
all 1421
imp 1422 89
* 1 1419
+ 1424 112
= 17 1425
imp 1426 89
all 1427
imp 1428 89
imp 1429 89
imp 1423 1430
imp 1431 89
imp 1432 89
imp 1416 1433
imp 1434 89
imp 1435 89
imp 231 1436
imp 1437 89
imp 1438 89
all 1439
imp 1440 89
imp 1441 89
all 1442
imp 1443 89
imp 1444 186
imp 918 1445
imp 1407 1446
all 1447
all 1448
all 1449
imp 1159 1450
all 1451
imp 1106 186
imp 918 1453
imp 237 1454
all 1455
all 1456
all 1457
ind 1159
= 233 112
imp 1460 89
all 1461
imp 1462 89
spec 181 17 1166
= 2 112
imp 1465 89
all 1466
imp 1467 89
= 653 0
imp 1469 89
all 1470
imp 1471 89
imp 97 1195
imp 1472 1473
= 1342 17
imp 1475 89
all 1476
imp 1477 89
= 1342 5
imp 1479 89
all 1480
imp 1481 89
imp 108 1482
imp 1478 1483
all 1484
spec 125 168 1166
spec 1485 0 1486
spec 1474 17 1487
mp 237 1488 1166
spec 97 17 1166
mp 1468 1489 1490
mp 1463 1464 1491
intro 1492
dne 1493
intro 1494
intro 1495
intro 1496
gen 1497
gen 1498
gen 1499
mp 1458 1459 1500
imp 1268 1066
imp 1502 89
imp 1503 89
all 1504
s 1233
= 233 1506
imp 1507 89
all 1508
imp 1509 89
imp 1510 305
all 1511
all 1512
all 1513
s 985
* 1515 5
s 1516
= 233 1517
imp 1518 89
all 1519
imp 1520 89
* 1 1517
+ 1522 112
= 17 1523
imp 1524 89
all 1525
imp 1526 89
imp 1527 89
imp 1521 1528
imp 1529 89
imp 1530 89
imp 1514 1531
imp 1532 89
imp 1533 89
imp 231 1534
imp 1535 89
imp 1536 89
all 1537
imp 1538 89
imp 1539 89
all 1540
imp 1541 89
imp 1312 1066
imp 1543 89
imp 1544 89
all 1545
imp 1546 89
imp 1542 1547
spec 1073 112 1166
spec 1548 1 1549
mp 1444 1550 1166
= 112 127
imp 1552 89
= 653 17
imp 1554 89
all 1555
imp 1556 89
imp 108 1195
imp 1557 1558
spec 1485 1 1486
spec 1559 5 1560
= 1342 1128
imp 1562 89
all 1563
imp 1564 89
+ 1133 244
= 17 1566
imp 1567 89
all 1568
imp 1569 89
imp 1570 89
imp 1565 1571
imp 1572 89
imp 1573 89
imp 1125 1574
imp 1575 89
imp 1576 89
imp 231 1577
imp 1578 89
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
all 1583
imp 1584 89
= 1342 603
imp 1586 89
all 1587
imp 1588 89
+ 1126 1
= 1590 1243
imp 1591 89
all 1592
imp 1593 89
+ 1248 603
= 17 1595
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
imp 1594 1600
imp 1601 89
imp 1602 89
imp 1241 1603
imp 1604 89
imp 1605 89
imp 231 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
all 1612
imp 1613 89
imp 1312 1195
imp 1614 1615
imp 1589 1616
= 1590 610
imp 1618 89
all 1619
imp 1620 89
= 653 1287
imp 1622 89
all 1623
imp 1624 89
+ 1292 127
= 17 1626
imp 1627 89
all 1628
imp 1629 89
imp 1630 89
imp 1625 1631
imp 1632 89
imp 1633 89
imp 1285 1634
imp 1635 89
imp 1636 89
imp 231 1637
imp 1638 89
imp 1639 89
all 1640
imp 1641 89
imp 1642 89
all 1643
imp 1644 89
v n12
= 233 1646
imp 1647 89
all 1648
imp 1649 89
imp 1650 305
all 1651
all 1652
all 1653
* 1408 5
s 1655
= 233 1656
imp 1657 89
all 1658
imp 1659 89
* 1 1656
+ 1661 112
= 17 1662
imp 1663 89
all 1664
imp 1665 89
imp 1666 89
imp 1660 1667
imp 1668 89
imp 1669 89
imp 1654 1670
imp 1671 89
imp 1672 89
imp 231 1673
imp 1674 89
imp 1675 89
all 1676
imp 1677 89
imp 1678 89
all 1679
imp 1680 89
imp 1681 186
imp 1645 1682
imp 1621 1683
all 1684
v n13
= 233 1686
imp 1687 89
all 1688
imp 1689 89
imp 1690 305
all 1691
all 1692
all 1693
* 1506 5
s 1695
= 233 1696
imp 1697 89
all 1698
imp 1699 89
* 1 1696
+ 1701 112
= 17 1702
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
imp 1700 1707
imp 1708 89
imp 1709 89
imp 1694 1710
imp 1711 89
imp 1712 89
imp 231 1713
imp 1714 89
imp 1715 89
all 1716
imp 1717 89
imp 1718 89
all 1719
imp 1720 89
imp 1721 186
imp 918 1722
imp 887 1723
all 1724
all 1725
spec 1726 112 1166
spec 1685 17 1727
spec 1617 1 1728
mp 1208 1729 1166
mp 1585 1730 1166
mp 1268 1731 1166
mp 1185 1561 1732
= 25 168
imp 1734 89
all 1735
imp 1736 89
imp 186 108
imp 1737 1738
spec 125 1 1166
spec 124 193 1740
spec 1739 5 1741
spec 102 1 1166
mp 102 1742 1743
spec 1081 1 1166
spec 1080 5 1745
mp 1065 1746 1166
mp 485 1744 1747
mp 204 1733 1748
intro 1749
= 128 244
imp 1751 89
all 1752
imp 1753 89
+ 244 1
= 1755 5
imp 1756 89
all 1757
imp 1758 89
= 127 1
imp 1760 89
imp 1761 1482
imp 1759 1762
spec 210 112 1166
spec 1763 127 1764
= 1342 6
imp 1766 89
all 1767
imp 1768 89
imp 1769 1759
spec 361 112 1166
spec 1770 127 1771
mp 658 1772 1166
mp 1754 1765 1773
mp 1553 1774 1166
mp 1208 1750 1775
mp 1174 1166 1776
intro 1777
= 1 112
= 1342 1243
imp 1780 89
all 1781
imp 1782 89
+ 1248 244
= 17 1784
imp 1785 89
all 1786
imp 1787 89
imp 1788 89
imp 1783 1789
imp 1790 89
imp 1791 89
imp 1241 1792
imp 1793 89
imp 1794 89
imp 231 1795
imp 1796 89
imp 1797 89
all 1798
imp 1799 89
imp 1800 89
all 1801
imp 1802 89
= 1590 1287
imp 1804 89
all 1805
imp 1806 89
+ 1292 603
= 17 1808
imp 1809 89
all 1810
imp 1811 89
imp 1812 89
imp 1807 1813
imp 1814 89
imp 1815 89
imp 1285 1816
imp 1817 89
imp 1818 89
imp 231 1819
imp 1820 89
imp 1821 89
all 1822
imp 1823 89
imp 1824 89
all 1825
imp 1826 89
imp 1312 1177
imp 1827 1828
= 653 1656
imp 1830 89
all 1831
imp 1832 89
+ 1661 127
= 17 1834
imp 1835 89
all 1836
imp 1837 89
imp 1838 89
imp 1833 1839
imp 1840 89
imp 1841 89
imp 1654 1842
imp 1843 89
imp 1844 89
imp 231 1845
imp 1846 89
imp 1847 89
all 1848
imp 1849 89
imp 1850 89
all 1851
imp 1852 89
imp 1681 104
imp 1853 1854
all 1855
spec 1112 127 1166
spec 1856 17 1857
spec 1829 1 1858
imp 1276 305
all 1860
all 1861
all 1862
* 232 5
s 1864
= 1590 1865
imp 1866 89
all 1867
imp 1868 89
* 1 1865
+ 1870 603
= 17 1871
imp 1872 89
all 1873
imp 1874 89
imp 1875 89
imp 1869 1876
imp 1877 89
imp 1878 89
imp 1863 1879
imp 1880 89
imp 1881 89
imp 231 1882
imp 1883 89
imp 1884 89
all 1885
imp 1886 89
imp 1887 89
all 1888
imp 1889 89
subst 1890 112 127 1166 1166
mp 1803 1859 1891
mp 1268 1892 1166
refl 17
law 1894
subst 1779 17 1 1893 1895
subst 529 1 17 1896 1747
mp 1174 1166 1897
intro 1898
mp 1553 1778 1899
intro 1900
dne 1901
intro 1902
mp 1065 1166 1166
intro 1904
intro 1905
mp 1502 1166 1906
intro 1907
dne 1908
mp 1065 1903 1909
intro 1910
mp 1268 1166 1166
intro 1912
intro 1913
mp 1502 1166 1914
intro 1915
dne 1916
mp 1268 1911 1917
intro 1918
mp 1503 1919 1166
mp 1174 1166 1920
intro 1921
gen 1922
mp 1505 1551 1923
intro 1924
dne 1925
intro 1926
intro 1927
intro 1928
gen 1929
gen 1930
gen 1931
intro 1932
gen 1933
mp 1452 1501 1934
mp 1160 1403 1935
intro 1936
= 653 930
imp 1938 89
all 1939
imp 1940 89
+ 935 127
= 17 1942
imp 1943 89
all 1944
imp 1945 89
imp 1946 89
imp 1941 1947
imp 1948 89
imp 1949 89
imp 927 1950
imp 1951 89
imp 1952 89
imp 231 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
imp 1958 89
all 1959
imp 1960 89
imp 955 104
imp 1961 1962
all 1963
all 1964
imp 1112 1965
all 1966
= 653 218
imp 1968 89
all 1969
imp 1970 89
+ 223 127
= 17 1972
imp 1973 89
all 1974
imp 1975 89
imp 1976 89
imp 1971 1977
imp 1978 89
imp 1979 89
imp 309 1980
imp 1981 89
imp 1982 89
imp 231 1983
imp 1984 89
imp 1985 89
all 1986
imp 1987 89
imp 1988 89
all 1989
imp 1990 89
imp 1106 104
imp 1991 1992
all 1993
all 1994
ind 1112
= 17 1
= 1 5
spec 1107 1 1166
mp 1106 1999 1166
refl 1
law 2001
subst 1998 1 0 2000 2002
spec 1107 5 1166
mp 1991 2004 1166
subst 1997 0 1 2003 2005
intro 2006
intro 2007
gen 2008
gen 2009
mp 1995 1996 2010
= 17 1052
imp 1049 2012
= 17 1060
imp 1058 2014
imp 2015 89
imp 2013 2016
imp 2017 89
imp 2018 89
imp 1153 2019
imp 2020 89
imp 2021 89
all 2022
imp 1505 89
imp 1444 2024
spec 1073 17 1166
spec 2025 5 2026
mp 1961 2027 1166
imp 1268 2019
imp 2029 89
imp 2030 89
all 2031
= 653 1419
imp 2033 89
all 2034
imp 2035 89
+ 1424 127
= 17 2037
imp 2038 89
all 2039
imp 2040 89
imp 2041 89
imp 2036 2042
imp 2043 89
imp 2044 89
imp 1416 2045
imp 2046 89
imp 2047 89
imp 231 2048
imp 2049 89
imp 2050 89
all 2051
imp 2052 89
imp 2053 89
all 2054
imp 2055 89
spec 1548 5 1549
mp 2056 2057 1166
= 112 17
= 17 270
imp 259 2060
= 17 282
imp 276 2062
imp 2063 89
imp 2061 2064
imp 2065 89
= 112 270
imp 259 2067
= 112 282
imp 276 2069
imp 2070 89
imp 2068 2071
imp 2072 89
= 127 858
imp 855 2074
= 127 866
imp 864 2076
imp 2077 89
imp 2075 2078
imp 2079 89
imp 878 1760
imp 2080 2081
= 255 127
imp 2083 89
all 2084
imp 2085 89
* 112 112
* 261 2087
+ 2088 269
= 5 2089
imp 2086 2090
= 128 51
imp 2092 89
all 2093
imp 2094 89
* 261 112
+ 2096 281
= 5 2097
imp 2095 2098
imp 2099 89
imp 2091 2100
imp 2101 89
= 1 2089
imp 2086 2103
= 1 2097
imp 2095 2105
imp 2106 89
imp 2104 2107
imp 2108 89
imp 2109 104
imp 2102 2110
all 2111
spec 882 5 1166
spec 2112 112 2113
spec 2082 17 2114
mp 2073 2115 1166
= 112 1052
imp 1049 2117
= 112 1060
imp 1058 2119
imp 2120 89
imp 2118 2121
imp 2122 89
= 1 17
= 1342 1287
imp 2125 89
all 2126
imp 2127 89
+ 1292 244
= 17 2129
imp 2130 89
all 2131
imp 2132 89
imp 2133 89
imp 2128 2134
imp 2135 89
imp 2136 89
imp 1285 2137
imp 2138 89
imp 2139 89
imp 231 2140
imp 2141 89
imp 2142 89
all 2143
imp 2144 89
imp 2145 89
all 2146
imp 2147 89
imp 1312 1997
imp 2148 2149
spec 1856 5 1166
spec 2150 1 2151
mp 1370 2152 1166
mp 1268 2153 1166
refl 5
law 2155
subst 2124 5 1 2154 2156
subst 2123 1 5 2157 1166
mp 2066 2116 2158
intro 2159
mp 2018 1166 1166
intro 2161
intro 2162
mp 2029 1166 2163
intro 2164
dne 2165
mp 2018 2160 2166
intro 2167
mp 2029 1166 1914
intro 2169
dne 2170
mp 1268 2168 2171
intro 2172
mp 2030 2173 1166
mp 2059 1166 2174
intro 2175
gen 2176
mp 2032 2058 2177
intro 2178
dne 2179
intro 2180
mp 2020 1166 2163
intro 2182
dne 2183
mp 2018 2181 2184
intro 2185
mp 1153 1166 1166
intro 2187
intro 2188
mp 2020 1166 2189
intro 2190
dne 2191
mp 1153 2186 2192
intro 2193
mp 2021 2194 1166
mp 37 1166 2195
intro 2196
gen 2197
mp 2023 2028 2198
intro 2199
dne 2200
intro 2201
intro 2202
gen 2203
gen 2204
intro 2205
gen 2206
mp 1967 2011 2207
mp 1113 1937 2208
intro 2209
= 5 0
= 17 0
* 51 17
s 2213
= 653 2214
imp 2215 89
all 2216
imp 2217 89
* 1 2214
+ 2219 127
= 112 2220
imp 2221 89
all 2222
imp 2223 89
imp 2224 89
imp 2218 2225
imp 2226 89
= 7 2214
imp 2228 89
all 2229
imp 2230 89
+ 2219 5
= 112 2232
imp 2233 89
all 2234
imp 2235 89
imp 2236 89
imp 2231 2237
imp 2238 89
imp 2239 1177
imp 2227 2240
* 51 112
s 2242
= 169 2243
imp 2244 89
all 2245
imp 2246 89
* 1 2243
+ 2248 17
= 127 2249
imp 2250 89
all 2251
imp 2252 89
imp 2253 89
imp 2247 2254
imp 2255 89
= 7 2243
imp 2257 89
all 2258
imp 2259 89
+ 2248 5
= 127 2261
imp 2262 89
all 2263
imp 2264 89
imp 2265 89
imp 2260 2266
imp 2267 89
imp 2268 104
imp 2256 2269
all 2270
= 603 246
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
imp 243 2276
imp 2277 89
= 603 708
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
imp 707 2283
imp 2284 89
imp 2285 104
imp 2278 2286
all 2287
all 2288
all 2289
spec 721 5 1166
spec 2290 1 2291
spec 719 0 2292
spec 2271 17 2293
spec 2241 0 2294
mp 1094 2295 1166
mp 231 2296 1166
intro 2297
mp 1094 1166 1166
intro 2299
intro 2300
mp 1096 1166 2301
intro 2302
dne 2303
mp 1094 2298 2304
intro 2305
mp 309 1166 1166
intro 2307
intro 2308
mp 1096 1166 2309
intro 2310
dne 2311
mp 309 2306 2312
intro 2313
mp 1097 1166 1166
intro 2315
intro 2316
mp 1099 1166 2317
intro 2318
dne 2319
mp 1097 2314 2320
intro 2321
mp 231 1166 1166
intro 2323
intro 2324
mp 1099 1166 2325
intro 2326
dne 2327
mp 231 2322 2328
intro 2329
mp 1100 2330 1166
mp 2212 1166 2331
intro 2332
gen 2333
mp 1102 1166 2334
intro 2335
dne 2336
mp 2211 1166 2337
intro 2338
gen 2339
mp 1105 1166 2340
intro 2341
dne 2342
intro 2343
gen 2344
mp 1108 2210 2345
intro 2346
imp 259 89
mp 284 1166 1166
intro 2349
intro 2350
mp 286 1166 2351
intro 2352
dne 2353
imp 1049 89
imp 2355 1058
spec 850 51 1166
spec 2356 5 2357
mp 2348 2358 1166
mp 276 2354 2359
subst 1998 1 282 2360 2002
* 260 5
+ 2362 280
+ 6 2363
= 2364 282
= 169 866
imp 2366 89
spec 2367 2363 1166
* 260 17
+ 2369 280
+ 168 2370
= 2371 1
+ 5 5
+ 5 2373
+ 5 2374
+ 51 2375
+ 51 2376
+ 51 2377
+ 51 2378
+ 51 2379
+ 51 2380
+ 51 2381
+ 51 2382
+ 51 2383
+ 51 2384
+ 51 2385
+ 51 2386
+ 51 2387
+ 51 2388
= 866 1
+ 51 51
+ 51 2391
+ 51 2392
+ 51 2393
+ 51 2394
+ 51 2395
+ 51 2396
+ 51 2397
+ 51 2398
+ 51 2399
+ 51 2400
+ 51 2401
+ 51 2402
+ 2375 2403
+ 17 17
+ 17 2405
+ 17 2406
+ 2407 2403
= 2408 1
+ 51 2374
+ 51 2410
+ 51 2411
+ 51 2412
+ 51 2413
+ 51 2414
+ 51 2415
+ 51 2416
+ 51 2417
+ 51 2418
+ 51 2419
+ 51 2420
+ 51 2421
+ 51 2422
+ 5 2423
+ 51 2406
+ 51 2425
+ 51 2426
+ 51 2427
+ 51 2428
+ 51 2429
+ 51 2430
+ 51 2431
+ 51 2432
+ 51 2433
+ 51 2434
+ 51 2435
+ 51 2436
+ 51 2437
+ 17 2438
= 2439 1
+ 5 2422
+ 51 2441
+ 17 2437
+ 51 2443
= 2444 216
= 2443 1
+ 5 2421
+ 51 2447
+ 17 2436
+ 51 2449
= 2450 216
= 2449 1
+ 5 2420
+ 51 2453
+ 17 2435
+ 51 2455
= 2456 216
= 2455 1
+ 5 2419
+ 51 2459
+ 17 2434
+ 51 2461
= 2462 216
= 2461 1
+ 5 2418
+ 51 2465
+ 17 2433
+ 51 2467
= 2468 216
= 2467 1
+ 5 2417
+ 51 2471
+ 17 2432
+ 51 2473
= 2474 216
= 2473 1
+ 5 2416
+ 51 2477
+ 17 2431
+ 51 2479
= 2480 216
= 2479 1
+ 5 2415
+ 51 2483
+ 17 2430
+ 51 2485
= 2486 216
= 2485 1
+ 5 2414
+ 51 2489
+ 17 2429
+ 51 2491
= 2492 216
= 2491 1
+ 5 2413
+ 51 2495
+ 17 2428
+ 51 2497
= 2498 216
= 2497 1
+ 5 2412
+ 51 2501
+ 17 2427
+ 51 2503
= 2504 216
= 2503 1
+ 5 2411
+ 51 2507
+ 17 2426
+ 51 2509
= 2510 216
= 2509 1
+ 5 2410
+ 51 2513
+ 17 2425
+ 51 2515
= 2516 216
+ 17 216
+ 51 25
= 2518 2519
+ 112 8
+ 5 113
= 2521 2522
all 2523
spec 34 5 1166
spec 2524 51 2525
spec 2520 2374 2526
refl 2514
law 2528
subst 2517 2513 2376 2527 2529
spec 2520 2410 2526
subst 2512 2514 2377 2530 2531
refl 2508
law 2533
subst 2511 2507 2377 2532 2534
spec 2520 2411 2526
subst 2506 2508 2378 2535 2536
refl 2502
law 2538
subst 2505 2501 2378 2537 2539
spec 2520 2412 2526
subst 2500 2502 2379 2540 2541
refl 2496
law 2543
subst 2499 2495 2379 2542 2544
spec 2520 2413 2526
subst 2494 2496 2380 2545 2546
refl 2490
law 2548
subst 2493 2489 2380 2547 2549
spec 2520 2414 2526
subst 2488 2490 2381 2550 2551
refl 2484
law 2553
subst 2487 2483 2381 2552 2554
spec 2520 2415 2526
subst 2482 2484 2382 2555 2556
refl 2478
law 2558
subst 2481 2477 2382 2557 2559
spec 2520 2416 2526
subst 2476 2478 2383 2560 2561
refl 2472
law 2563
subst 2475 2471 2383 2562 2564
spec 2520 2417 2526
subst 2470 2472 2384 2565 2566
refl 2466
law 2568
subst 2469 2465 2384 2567 2569
spec 2520 2418 2526
subst 2464 2466 2385 2570 2571
refl 2460
law 2573
subst 2463 2459 2385 2572 2574
spec 2520 2419 2526
subst 2458 2460 2386 2575 2576
refl 2454
law 2578
subst 2457 2453 2386 2577 2579
spec 2520 2420 2526
subst 2452 2454 2387 2580 2581
refl 2448
law 2583
subst 2451 2447 2387 2582 2584
spec 2520 2421 2526
subst 2446 2448 2388 2585 2586
refl 2442
law 2588
subst 2445 2441 2388 2587 2589
spec 2520 2422 2526
subst 2440 2442 2389 2590 2591
+ 2374 2403
+ 5 2593
+ 2406 2403
+ 17 2595
= 2596 25
= 2595 1
+ 51 2373
+ 51 2599
+ 51 2600
+ 51 2601
+ 51 2602
+ 51 2603
+ 51 2604
+ 51 2605
+ 51 2606
+ 51 2607
+ 51 2608
+ 51 2609
+ 51 2610
+ 51 2611
+ 5 2612
+ 51 2405
+ 51 2614
+ 51 2615
+ 51 2616
+ 51 2617
+ 51 2618
+ 51 2619
+ 51 2620
+ 51 2621
+ 51 2622
+ 51 2623
+ 51 2624
+ 51 2625
+ 51 2626
+ 17 2627
= 2628 1
+ 5 2611
+ 51 2630
+ 17 2626
+ 51 2632
= 2633 216
= 2632 1
+ 5 2610
+ 51 2636
+ 17 2625
+ 51 2638
= 2639 216
= 2638 1
+ 5 2609
+ 51 2642
+ 17 2624
+ 51 2644
= 2645 216
= 2644 1
+ 5 2608
+ 51 2648
+ 17 2623
+ 51 2650
= 2651 216
= 2650 1
+ 5 2607
+ 51 2654
+ 17 2622
+ 51 2656
= 2657 216
= 2656 1
+ 5 2606
+ 51 2660
+ 17 2621
+ 51 2662
= 2663 216
= 2662 1
+ 5 2605
+ 51 2666
+ 17 2620
+ 51 2668
= 2669 216
= 2668 1
+ 5 2604
+ 51 2672
+ 17 2619
+ 51 2674
= 2675 216
= 2674 1
+ 5 2603
+ 51 2678
+ 17 2618
+ 51 2680
= 2681 216
= 2680 1
+ 5 2602
+ 51 2684
+ 17 2617
+ 51 2686
= 2687 216
= 2686 1
+ 5 2601
+ 51 2690
+ 17 2616
+ 51 2692
= 2693 216
= 2692 1
+ 5 2600
+ 51 2696
+ 17 2615
+ 51 2698
= 2699 216
= 2698 1
+ 5 2599
+ 51 2702
+ 17 2614
+ 51 2704
= 2705 216
spec 2520 2373 2526
refl 2703
law 2708
subst 2706 2702 2410 2707 2709
spec 2520 2599 2526
subst 2701 2703 2411 2710 2711
refl 2697
law 2713
subst 2700 2696 2411 2712 2714
spec 2520 2600 2526
subst 2695 2697 2412 2715 2716
refl 2691
law 2718
subst 2694 2690 2412 2717 2719
spec 2520 2601 2526
subst 2689 2691 2413 2720 2721
refl 2685
law 2723
subst 2688 2684 2413 2722 2724
spec 2520 2602 2526
subst 2683 2685 2414 2725 2726
refl 2679
law 2728
subst 2682 2678 2414 2727 2729
spec 2520 2603 2526
subst 2677 2679 2415 2730 2731
refl 2673
law 2733
subst 2676 2672 2415 2732 2734
spec 2520 2604 2526
subst 2671 2673 2416 2735 2736
refl 2667
law 2738
subst 2670 2666 2416 2737 2739
spec 2520 2605 2526
subst 2665 2667 2417 2740 2741
refl 2661
law 2743
subst 2664 2660 2417 2742 2744
spec 2520 2606 2526
subst 2659 2661 2418 2745 2746
refl 2655
law 2748
subst 2658 2654 2418 2747 2749
spec 2520 2607 2526
subst 2653 2655 2419 2750 2751
refl 2649
law 2753
subst 2652 2648 2419 2752 2754
spec 2520 2608 2526
subst 2647 2649 2420 2755 2756
refl 2643
law 2758
subst 2646 2642 2420 2757 2759
spec 2520 2609 2526
subst 2641 2643 2421 2760 2761
refl 2637
law 2763
subst 2640 2636 2421 2762 2764
spec 2520 2610 2526
subst 2635 2637 2422 2765 2766
refl 2631
law 2768
subst 2634 2630 2422 2767 2769
spec 2520 2611 2526
subst 2629 2631 2423 2770 2771
+ 2373 2403
+ 5 2773
+ 2405 2403
+ 17 2775
= 2776 25
= 2775 1
+ 51 5
+ 51 2779
+ 51 2780
+ 51 2781
+ 51 2782
+ 51 2783
+ 51 2784
+ 51 2785
+ 51 2786
+ 51 2787
+ 51 2788
+ 51 2789
+ 51 2790
+ 51 2791
+ 5 2792
+ 51 17
+ 51 2794
+ 51 2795
+ 51 2796
+ 51 2797
+ 51 2798
+ 51 2799
+ 51 2800
+ 51 2801
+ 51 2802
+ 51 2803
+ 51 2804
+ 51 2805
+ 51 2806
+ 17 2807
= 2808 1
+ 5 2791
+ 51 2810
+ 17 2806
+ 51 2812
= 2813 216
= 2812 1
+ 5 2790
+ 51 2816
+ 17 2805
+ 51 2818
= 2819 216
= 2818 1
+ 5 2789
+ 51 2822
+ 17 2804
+ 51 2824
= 2825 216
= 2824 1
+ 5 2788
+ 51 2828
+ 17 2803
+ 51 2830
= 2831 216
= 2830 1
+ 5 2787
+ 51 2834
+ 17 2802
+ 51 2836
= 2837 216
= 2836 1
+ 5 2786
+ 51 2840
+ 17 2801
+ 51 2842
= 2843 216
= 2842 1
+ 5 2785
+ 51 2846
+ 17 2800
+ 51 2848
= 2849 216
= 2848 1
+ 5 2784
+ 51 2852
+ 17 2799
+ 51 2854
= 2855 216
= 2854 1
+ 5 2783
+ 51 2858
+ 17 2798
+ 51 2860
= 2861 216
= 2860 1
+ 5 2782
+ 51 2864
+ 17 2797
+ 51 2866
= 2867 216
= 2866 1
+ 5 2781
+ 51 2870
+ 17 2796
+ 51 2872
= 2873 216
= 2872 1
+ 5 2780
+ 51 2876
+ 17 2795
+ 51 2878
= 2879 216
= 2878 1
+ 5 2779
+ 51 2882
+ 17 2794
+ 51 2884
= 2885 216
spec 2520 5 2526
refl 2883
law 2888
subst 2886 2882 2599 2887 2889
spec 2520 2779 2526
subst 2881 2883 2600 2890 2891
refl 2877
law 2893
subst 2880 2876 2600 2892 2894
spec 2520 2780 2526
subst 2875 2877 2601 2895 2896
refl 2871
law 2898
subst 2874 2870 2601 2897 2899
spec 2520 2781 2526
subst 2869 2871 2602 2900 2901
refl 2865
law 2903
subst 2868 2864 2602 2902 2904
spec 2520 2782 2526
subst 2863 2865 2603 2905 2906
refl 2859
law 2908
subst 2862 2858 2603 2907 2909
spec 2520 2783 2526
subst 2857 2859 2604 2910 2911
refl 2853
law 2913
subst 2856 2852 2604 2912 2914
spec 2520 2784 2526
subst 2851 2853 2605 2915 2916
refl 2847
law 2918
subst 2850 2846 2605 2917 2919
spec 2520 2785 2526
subst 2845 2847 2606 2920 2921
refl 2841
law 2923
subst 2844 2840 2606 2922 2924
spec 2520 2786 2526
subst 2839 2841 2607 2925 2926
refl 2835
law 2928
subst 2838 2834 2607 2927 2929
spec 2520 2787 2526
subst 2833 2835 2608 2930 2931
refl 2829
law 2933
subst 2832 2828 2608 2932 2934
spec 2520 2788 2526
subst 2827 2829 2609 2935 2936
refl 2823
law 2938
subst 2826 2822 2609 2937 2939
spec 2520 2789 2526
subst 2821 2823 2610 2940 2941
refl 2817
law 2943
subst 2820 2816 2610 2942 2944
spec 2520 2790 2526
subst 2815 2817 2611 2945 2946
refl 2811
law 2948
subst 2814 2810 2611 2947 2949
spec 2520 2791 2526
subst 2809 2811 2612 2950 2951
+ 5 2403
+ 5 2953
+ 17 2403
+ 17 2955
= 2956 25
= 2955 1
+ 5 2402
+ 51 2959
+ 17 2402
+ 51 2961
= 2962 216
= 2961 1
+ 5 2401
+ 51 2965
+ 17 2401
+ 51 2967
= 2968 216
= 2967 1
+ 5 2400
+ 51 2971
+ 17 2400
+ 51 2973
= 2974 216
= 2973 1
+ 5 2399
+ 51 2977
+ 17 2399
+ 51 2979
= 2980 216
= 2979 1
+ 5 2398
+ 51 2983
+ 17 2398
+ 51 2985
= 2986 216
= 2985 1
+ 5 2397
+ 51 2989
+ 17 2397
+ 51 2991
= 2992 216
= 2991 1
+ 5 2396
+ 51 2995
+ 17 2396
+ 51 2997
= 2998 216
= 2997 1
+ 5 2395
+ 51 3001
+ 17 2395
+ 51 3003
= 3004 216
= 3003 1
+ 5 2394
+ 51 3007
+ 17 2394
+ 51 3009
= 3010 216
= 3009 1
+ 5 2393
+ 51 3013
+ 17 2393
+ 51 3015
= 3016 216
= 3015 1
+ 5 2392
+ 51 3019
+ 17 2392
+ 51 3021
= 3022 216
= 3021 1
+ 5 2391
+ 51 3025
+ 17 2391
+ 51 3027
= 3028 216
= 3027 1
+ 5 51
+ 51 3031
+ 17 51
+ 51 3033
= 3034 216
= 25 42
spec 15 5 1166
spec 3036 51 3037
refl 3032
law 3039
subst 3035 3031 2779 3038 3040
spec 2520 51 2526
subst 3030 3032 2780 3041 3042
refl 3026
law 3044
subst 3029 3025 2780 3043 3045
spec 2520 2391 2526
subst 3024 3026 2781 3046 3047
refl 3020
law 3049
subst 3023 3019 2781 3048 3050
spec 2520 2392 2526
subst 3018 3020 2782 3051 3052
refl 3014
law 3054
subst 3017 3013 2782 3053 3055
spec 2520 2393 2526
subst 3012 3014 2783 3056 3057
refl 3008
law 3059
subst 3011 3007 2783 3058 3060
spec 2520 2394 2526
subst 3006 3008 2784 3061 3062
refl 3002
law 3064
subst 3005 3001 2784 3063 3065
spec 2520 2395 2526
subst 3000 3002 2785 3066 3067
refl 2996
law 3069
subst 2999 2995 2785 3068 3070
spec 2520 2396 2526
subst 2994 2996 2786 3071 3072
refl 2990
law 3074
subst 2993 2989 2786 3073 3075
spec 2520 2397 2526
subst 2988 2990 2787 3076 3077
refl 2984
law 3079
subst 2987 2983 2787 3078 3080
spec 2520 2398 2526
subst 2982 2984 2788 3081 3082
refl 2978
law 3084
subst 2981 2977 2788 3083 3085
spec 2520 2399 2526
subst 2976 2978 2789 3086 3087
refl 2972
law 3089
subst 2975 2971 2789 3088 3090
spec 2520 2400 2526
subst 2970 2972 2790 3091 3092
refl 2966
law 3094
subst 2969 2965 2790 3093 3095
spec 2520 2401 2526
subst 2964 2966 2791 3096 3097
refl 2960
law 3099
subst 2963 2959 2791 3098 3100
spec 2520 2402 2526
subst 2958 2960 2792 3101 3102
refl 2954
law 3104
subst 2957 2953 2792 3103 3105
+ 2405 1
+ 17 25
= 3107 3108
= 159 2521
all 3110
spec 23 5 1166
spec 3111 5 3112
spec 3109 2403 3113
subst 2778 2954 2793 3106 3114
subst 2778 2793 2612 2952 3115
refl 2774
law 3117
subst 2777 2773 2612 3116 3118
+ 2406 1
+ 17 3107
= 3120 3121
spec 3111 2373 3112
spec 3122 2403 3123
subst 2598 2774 2613 3119 3124
subst 2598 2613 2423 2772 3125
refl 2594
law 3127
subst 2597 2593 2423 3126 3128
+ 2407 1
+ 17 3120
= 3130 3131
spec 3111 2374 3112
spec 3132 2403 3133
subst 2409 2594 2424 3129 3134
subst 2409 2424 2389 2592 3135
+ 2375 281
+ 2407 281
= 3138 3130
= 281 1
+ 2402 51
= 3141 1
+ 2401 51
+ 51 3143
= 3144 216
= 3143 1
+ 2400 51
+ 51 3147
= 3148 216
= 3147 1
+ 2399 51
+ 51 3151
= 3152 216
= 3151 1
+ 2398 51
+ 51 3155
= 3156 216
= 3155 1
+ 2397 51
+ 51 3159
= 3160 216
= 3159 1
+ 2396 51
+ 51 3163
= 3164 216
= 3163 1
+ 2395 51
+ 51 3167
= 3168 216
= 3167 1
+ 2394 51
+ 51 3171
= 3172 216
= 3171 1
+ 2393 51
+ 51 3175
= 3176 216
= 3175 1
+ 2392 51
+ 51 3179
= 3180 216
= 3179 1
+ 2391 51
+ 51 3183
= 3184 216
+ 2391 1
+ 51 216
= 3186 3187
+ 2779 1
+ 51 8
= 3189 3190
all 3191
spec 23 51 1166
spec 3192 51 3193
spec 3188 51 3194
refl 3184
law 3196
subst 3185 3183 2392 3195 3197
+ 2392 1
+ 51 3186
= 3199 3200
spec 3192 2391 3193
spec 3201 51 3202
subst 3182 3184 2393 3198 3203
refl 3180
law 3205
subst 3181 3179 2393 3204 3206
+ 2393 1
+ 51 3199
= 3208 3209
spec 3192 2392 3193
spec 3210 51 3211
subst 3178 3180 2394 3207 3212
refl 3176
law 3214
subst 3177 3175 2394 3213 3215
+ 2394 1
+ 51 3208
= 3217 3218
spec 3192 2393 3193
spec 3219 51 3220
subst 3174 3176 2395 3216 3221
refl 3172
law 3223
subst 3173 3171 2395 3222 3224
+ 2395 1
+ 51 3217
= 3226 3227
spec 3192 2394 3193
spec 3228 51 3229
subst 3170 3172 2396 3225 3230
refl 3168
law 3232
subst 3169 3167 2396 3231 3233
+ 2396 1
+ 51 3226
= 3235 3236
spec 3192 2395 3193
spec 3237 51 3238
subst 3166 3168 2397 3234 3239
refl 3164
law 3241
subst 3165 3163 2397 3240 3242
+ 2397 1
+ 51 3235
= 3244 3245
spec 3192 2396 3193
spec 3246 51 3247
subst 3162 3164 2398 3243 3248
refl 3160
law 3250
subst 3161 3159 2398 3249 3251
+ 2398 1
+ 51 3244
= 3253 3254
spec 3192 2397 3193
spec 3255 51 3256
subst 3158 3160 2399 3252 3257
refl 3156
law 3259
subst 3157 3155 2399 3258 3260
+ 2399 1
+ 51 3253
= 3262 3263
spec 3192 2398 3193
spec 3264 51 3265
subst 3154 3156 2400 3261 3266
refl 3152
law 3268
subst 3153 3151 2400 3267 3269
+ 2400 1
+ 51 3262
= 3271 3272
spec 3192 2399 3193
spec 3273 51 3274
subst 3150 3152 2401 3270 3275
refl 3148
law 3277
subst 3149 3147 2401 3276 3278
+ 2401 1
+ 51 3271
= 3280 3281
spec 3192 2400 3193
spec 3282 51 3283
subst 3146 3148 2402 3279 3284
refl 3144
law 3286
subst 3145 3143 2402 3285 3287
+ 2402 1
+ 51 3280
= 3289 3290
spec 3192 2401 3193
spec 3291 51 3292
subst 3142 3144 2403 3288 3293
s 2402
= 1 3141
+ 2402 0
s 3297
= 3298 193
add0 2402
law 3300
refl 3298
law 3302
subst 3299 3297 2402 3301 3303
addS 2402 0
law 3305
subst 3142 3298 3295 3304 3306
refl 3141
law 3308
subst 3296 3141 3295 3307 3309
= 281 193
= 280 1
s 2401
= 1 3143
+ 2401 0
s 3315
= 3316 193
add0 2401
law 3318
refl 3316
law 3320
subst 3317 3315 2401 3319 3321
addS 2401 0
law 3323
subst 3146 3316 3313 3322 3324
refl 3143
law 3326
subst 3314 3143 3313 3325 3327
= 280 193
= 279 1
s 2400
= 1 3147
+ 2400 0
s 3333
= 3334 193
add0 2400
law 3336
refl 3334
law 3338
subst 3335 3333 2400 3337 3339
addS 2400 0
law 3341
subst 3150 3334 3331 3340 3342
refl 3147
law 3344
subst 3332 3147 3331 3343 3345
= 279 193
= 278 1
s 2399
= 1 3151
+ 2399 0
s 3351
= 3352 193
add0 2399
law 3354
refl 3352
law 3356
subst 3353 3351 2399 3355 3357
addS 2399 0
law 3359
subst 3154 3352 3349 3358 3360
refl 3151
law 3362
subst 3350 3151 3349 3361 3363
= 278 193
= 269 1
s 2398
= 1 3155
+ 2398 0
s 3369
= 3370 193
add0 2398
law 3372
refl 3370
law 3374
subst 3371 3369 2398 3373 3375
addS 2398 0
law 3377
subst 3158 3370 3367 3376 3378
refl 3155
law 3380
subst 3368 3155 3367 3379 3381
= 269 193
= 268 1
s 2397
= 1 3159
+ 2397 0
s 3387
= 3388 193
add0 2397
law 3390
refl 3388
law 3392
subst 3389 3387 2397 3391 3393
addS 2397 0
law 3395
subst 3162 3388 3385 3394 3396
refl 3159
law 3398
subst 3386 3159 3385 3397 3399
= 268 193
= 267 1
s 2396
= 1 3163
+ 2396 0
s 3405
= 3406 193
add0 2396
law 3408
refl 3406
law 3410
subst 3407 3405 2396 3409 3411
addS 2396 0
law 3413
subst 3166 3406 3403 3412 3414
refl 3163
law 3416
subst 3404 3163 3403 3415 3417
= 267 193
= 266 1
s 2395
= 1 3167
+ 2395 0
s 3423
= 3424 193
add0 2395
law 3426
refl 3424
law 3428
subst 3425 3423 2395 3427 3429
addS 2395 0
law 3431
subst 3170 3424 3421 3430 3432
refl 3167
law 3434
subst 3422 3167 3421 3433 3435
= 266 193
= 265 1
s 2394
= 1 3171
+ 2394 0
s 3441
= 3442 193
add0 2394
law 3444
refl 3442
law 3446
subst 3443 3441 2394 3445 3447
addS 2394 0
law 3449
subst 3174 3442 3439 3448 3450
refl 3171
law 3452
subst 3440 3171 3439 3451 3453
= 265 193
= 264 1
s 2393
= 1 3175
+ 2393 0
s 3459
= 3460 193
add0 2393
law 3462
refl 3460
law 3464
subst 3461 3459 2393 3463 3465
addS 2393 0
law 3467
subst 3178 3460 3457 3466 3468
refl 3175
law 3470
subst 3458 3175 3457 3469 3471
= 264 193
= 261 1
s 2392
= 1 3179
+ 2392 0
s 3477
= 3478 193
add0 2392
law 3480
refl 3478
law 3482
subst 3479 3477 2392 3481 3483
addS 2392 0
law 3485
subst 3182 3478 3475 3484 3486
refl 3179
law 3488
subst 3476 3179 3475 3487 3489
= 261 193
= 260 1
s 2391
= 1 3183
= 3183 1
+ 2391 0
s 3496
= 3497 193
add0 2391
law 3499
refl 3497
law 3501
subst 3498 3496 2391 3500 3502
addS 2391 0
law 3504
subst 3495 3497 3493 3503 3505
refl 3183
law 3507
subst 3494 3183 3493 3506 3508
= 260 193
= 1 2391
= 2391 1
+ 51 0
s 3513
= 3514 193
add0 51
law 3516
refl 3514
law 3518
subst 3515 3513 51 3517 3519
addS 51 0
law 3521
subst 3512 3514 254 3520 3522
refl 2391
law 3524
subst 3511 2391 254 3523 3525
refl 260
law 3527
subst 3510 254 2391 3526 3528
subst 3492 3493 3183 3509 3529
subst 3492 3183 2392 3195 3530
refl 261
law 3532
subst 3491 260 2392 3531 3533
subst 3474 3475 3179 3490 3534
subst 3474 3179 2393 3204 3535
refl 264
law 3537
subst 3473 261 2393 3536 3538
subst 3456 3457 3175 3472 3539
subst 3456 3175 2394 3213 3540
refl 265
law 3542
subst 3455 264 2394 3541 3543
subst 3438 3439 3171 3454 3544
subst 3438 3171 2395 3222 3545
refl 266
law 3547
subst 3437 265 2395 3546 3548
subst 3420 3421 3167 3436 3549
subst 3420 3167 2396 3231 3550
refl 267
law 3552
subst 3419 266 2396 3551 3553
subst 3402 3403 3163 3418 3554
subst 3402 3163 2397 3240 3555
refl 268
law 3557
subst 3401 267 2397 3556 3558
subst 3384 3385 3159 3400 3559
subst 3384 3159 2398 3249 3560
refl 269
law 3562
subst 3383 268 2398 3561 3563
subst 3366 3367 3155 3382 3564
subst 3366 3155 2399 3258 3565
refl 278
law 3567
subst 3365 269 2399 3566 3568
subst 3348 3349 3151 3364 3569
subst 3348 3151 2400 3267 3570
refl 279
law 3572
subst 3347 278 2400 3571 3573
subst 3330 3331 3147 3346 3574
subst 3330 3147 2401 3276 3575
refl 280
law 3577
subst 3329 279 2401 3576 3578
subst 3312 3313 3143 3328 3579
subst 3312 3143 2402 3285 3580
refl 281
law 3582
subst 3311 280 2402 3581 3583
subst 3140 3295 3141 3310 3584
subst 3140 3141 2403 3294 3585
refl 3137
law 3587
subst 3139 281 2403 3586 3588
+ 1 281
= 866 3590
= 865 1
* 2393 5
* 2393 17
= 3594 1
* 2392 5
+ 217 3596
* 2392 17
+ 2213 3598
= 3599 1
+ 5 3596
+ 17 3598
= 3602 25
= 3598 1
* 2391 5
+ 217 3605
* 2391 17
+ 2213 3607
= 3608 1
+ 5 3605
+ 17 3607
= 3611 25
= 3607 1
+ 217 217
+ 2213 2213
= 3615 1
+ 5 217
+ 17 2213
= 3618 25
spec 56 5 1166
refl 3617
law 3621
subst 3619 217 5 3620 3622
+ 1 2213
= 3615 3624
refl 3614
law 3626
subst 3625 217 5 3620 3627
subst 3616 3617 2373 3623 3628
* 2391 1
+ 55 55
= 3630 3631
* 2779 1
+ 55 59
= 3633 3634
all 3635
spec 80 51 1166
spec 3636 51 3637
spec 3632 5 3638
subst 3613 3614 2373 3629 3639
refl 3610
law 3641
subst 3612 3605 2373 3640 3642
+ 1 3607
= 3608 3644
refl 3606
law 3646
subst 3645 217 5 3620 3647
subst 3609 3610 2374 3643 3648
* 2392 1
+ 55 3630
= 3650 3651
spec 3636 2391 3637
spec 3652 5 3653
subst 3604 3606 2374 3649 3654
refl 3601
law 3656
subst 3603 3596 2374 3655 3657
+ 1 3598
= 3599 3659
refl 3597
law 3661
subst 3660 217 5 3620 3662
subst 3600 3601 2375 3658 3663
* 2393 1
+ 55 3650
= 3665 3666
spec 3636 2392 3637
spec 3667 5 3668
subst 3595 3597 2375 3664 3669
* 1 17
= 865 3671
refl 277
law 3673
subst 3672 261 2393 3536 3674
subst 3592 3593 2375 3670 3675
refl 282
law 3677
subst 3591 277 2375 3676 3678
subst 2390 3137 2404 3589 3679
subst 2390 2404 2389 3136 3680
subst 874 282 2389 3681 3678
+ 2779 2422
+ 2794 2437
= 3684 1
+ 2794 1
= 3686 2519
spec 3192 5 3193
spec 3687 2422 3688
subst 3685 2442 2389 2590 3689
+ 2779 2363
+ 2794 2370
= 3692 3686
= 2370 1
+ 2374 2402
+ 2406 2402
= 3696 1
+ 2373 2402
+ 5 3698
+ 2405 2402
+ 17 3700
= 3701 25
= 3700 1
+ 5 2959
+ 17 2961
= 3705 25
refl 3704
law 3707
subst 3706 2959 2791 3098 3708
spec 3109 2402 3113
subst 3703 3704 2810 3709 3710
subst 3703 2810 2611 2947 3711
refl 3699
law 3713
subst 3702 3698 2611 3712 3714
spec 3122 2402 3123
subst 3697 3699 2630 3715 3716
subst 3697 2630 2422 2767 3717
+ 2374 280
+ 2406 280
= 3720 3120
refl 3719
law 3722
subst 3721 280 2402 3581 3723
+ 1 280
= 2370 3725
= 2369 1
= 2369 3671
refl 2362
law 3729
subst 3728 260 2392 3531 3730
subst 3727 3596 2374 3655 3731
refl 2363
law 3733
subst 3726 2362 2374 3732 3734
subst 3694 3719 3695 3724 3735
subst 3694 3695 2422 3718 3736
refl 3691
law 3738
subst 3693 2363 2422 3737 3739
+ 1 2370
= 2371 3741
= 168 1
= 1 3033
= 3033 1
+ 5 0
s 3746
+ 17 0
s 3748
= 3749 193
add0 5
law 3751
refl 3747
law 3753
subst 3750 3746 5 3752 3754
addS 5 0
law 3756
subst 3745 3747 6 3755 3757
refl 3031
law 3759
subst 3744 3031 6 3758 3760
subst 3743 3031 2779 3038 3761
refl 2364
law 3763
subst 3742 6 2779 3762 3764
subst 2372 3691 3683 3740 3765
subst 2372 3683 2389 3690 3766
subst 2372 2389 282 3682 3767
mp 2365 2368 3768
intro 3769
subst 1185 282 1 2361 3770
mp 186 1166 3771
intro 3772
mp 272 1166 1166
intro 3774
intro 3775
mp 286 1166 3776
intro 3777
dne 3778
mp 259 3779 1166
subst 1998 1 270 3780 2002
s 856
+ 3782 1
= 3783 858
imp 3784 89
all 3785
imp 3786 89
= 169 3782
imp 3788 89
all 3789
imp 3790 89
s 2087
= 233 3792
imp 3793 89
all 3794
imp 3795 89
+ 3792 1
= 3797 5
imp 3798 89
all 3799
imp 3800 89
imp 3801 1185
imp 3796 3802
all 1559
s 262
spec 125 6 1166
spec 3804 3805 3806
spec 3803 270 3807
= 25 856
imp 3809 89
all 3810
imp 3811 89
= 233 6
imp 3813 89
all 3814
imp 3815 89
imp 121 3816
spec 175 5 1166
spec 3817 262 3818
spec 1078 5 1166
mp 3812 3819 3820
mp 3791 3808 3821
* 260 262
+ 3823 268
+ 3805 3824
= 3825 270
spec 3785 3824 1166
* 260 856
+ 3828 268
+ 3782 3829
= 3830 1
+ 262 262
+ 262 3832
+ 262 3833
+ 51 3834
+ 51 3835
+ 51 3836
+ 51 3837
+ 51 3838
+ 51 3839
+ 51 3840
+ 51 3841
+ 51 3842
+ 51 3843
= 858 1
+ 3834 2399
+ 856 856
+ 856 3847
+ 856 3848
+ 3849 2399
= 3850 1
+ 51 3833
+ 51 3852
+ 51 3853
+ 51 3854
+ 51 3855
+ 51 3856
+ 51 3857
+ 51 3858
+ 51 3859
+ 51 3860
+ 262 3861
+ 51 3848
+ 51 3863
+ 51 3864
+ 51 3865
+ 51 3866
+ 51 3867
+ 51 3868
+ 51 3869
+ 51 3870
+ 51 3871
+ 856 3872
= 3873 1
+ 262 3860
+ 51 3875
+ 856 3871
+ 51 3877
= 3878 216
= 3877 1
+ 262 3859
+ 51 3881
+ 856 3870
+ 51 3883
= 3884 216
= 3883 1
+ 262 3858
+ 51 3887
+ 856 3869
+ 51 3889
= 3890 216
= 3889 1
+ 262 3857
+ 51 3893
+ 856 3868
+ 51 3895
= 3896 216
= 3895 1
+ 262 3856
+ 51 3899
+ 856 3867
+ 51 3901
= 3902 216
= 3901 1
+ 262 3855
+ 51 3905
+ 856 3866
+ 51 3907
= 3908 216
= 3907 1
+ 262 3854
+ 51 3911
+ 856 3865
+ 51 3913
= 3914 216
= 3913 1
+ 262 3853
+ 51 3917
+ 856 3864
+ 51 3919
= 3920 216
= 3919 1
+ 262 3852
+ 51 3923
+ 856 3863
+ 51 3925
= 3926 216
+ 856 216
+ 856 1
+ 51 3929
= 3928 3930
+ 2087 8
+ 2087 1
+ 5 3933
= 3932 3934
all 3935
spec 34 262 1166
spec 3936 51 3937
spec 3931 3833 3938
refl 3924
law 3940
subst 3927 3923 3835 3939 3941
spec 3931 3852 3938
subst 3922 3924 3836 3942 3943
refl 3918
law 3945
subst 3921 3917 3836 3944 3946
spec 3931 3853 3938
subst 3916 3918 3837 3947 3948
refl 3912
law 3950
subst 3915 3911 3837 3949 3951
spec 3931 3854 3938
subst 3910 3912 3838 3952 3953
refl 3906
law 3955
subst 3909 3905 3838 3954 3956
spec 3931 3855 3938
subst 3904 3906 3839 3957 3958
refl 3900
law 3960
subst 3903 3899 3839 3959 3961
spec 3931 3856 3938
subst 3898 3900 3840 3962 3963
refl 3894
law 3965
subst 3897 3893 3840 3964 3966
spec 3931 3857 3938
subst 3892 3894 3841 3967 3968
refl 3888
law 3970
subst 3891 3887 3841 3969 3971
spec 3931 3858 3938
subst 3886 3888 3842 3972 3973
refl 3882
law 3975
subst 3885 3881 3842 3974 3976
spec 3931 3859 3938
subst 3880 3882 3843 3977 3978
refl 3876
law 3980
subst 3879 3875 3843 3979 3981
spec 3931 3860 3938
subst 3874 3876 3844 3982 3983
+ 3833 2399
+ 262 3985
+ 3848 2399
+ 856 3987
= 3988 3929
= 3987 1
+ 51 3832
+ 51 3991
+ 51 3992
+ 51 3993
+ 51 3994
+ 51 3995
+ 51 3996
+ 51 3997
+ 51 3998
+ 51 3999
+ 262 4000
+ 51 3847
+ 51 4002
+ 51 4003
+ 51 4004
+ 51 4005
+ 51 4006
+ 51 4007
+ 51 4008
+ 51 4009
+ 51 4010
+ 856 4011
= 4012 1
+ 262 3999
+ 51 4014
+ 856 4010
+ 51 4016
= 4017 216
= 4016 1
+ 262 3998
+ 51 4020
+ 856 4009
+ 51 4022
= 4023 216
= 4022 1
+ 262 3997
+ 51 4026
+ 856 4008
+ 51 4028
= 4029 216
= 4028 1
+ 262 3996
+ 51 4032
+ 856 4007
+ 51 4034
= 4035 216
= 4034 1
+ 262 3995
+ 51 4038
+ 856 4006
+ 51 4040
= 4041 216
= 4040 1
+ 262 3994
+ 51 4044
+ 856 4005
+ 51 4046
= 4047 216
= 4046 1
+ 262 3993
+ 51 4050
+ 856 4004
+ 51 4052
= 4053 216
= 4052 1
+ 262 3992
+ 51 4056
+ 856 4003
+ 51 4058
= 4059 216
= 4058 1
+ 262 3991
+ 51 4062
+ 856 4002
+ 51 4064
= 4065 216
spec 3931 3832 3938
refl 4063
law 4068
subst 4066 4062 3852 4067 4069
spec 3931 3991 3938
subst 4061 4063 3853 4070 4071
refl 4057
law 4073
subst 4060 4056 3853 4072 4074
spec 3931 3992 3938
subst 4055 4057 3854 4075 4076
refl 4051
law 4078
subst 4054 4050 3854 4077 4079
spec 3931 3993 3938
subst 4049 4051 3855 4080 4081
refl 4045
law 4083
subst 4048 4044 3855 4082 4084
spec 3931 3994 3938
subst 4043 4045 3856 4085 4086
refl 4039
law 4088
subst 4042 4038 3856 4087 4089
spec 3931 3995 3938
subst 4037 4039 3857 4090 4091
refl 4033
law 4093
subst 4036 4032 3857 4092 4094
spec 3931 3996 3938
subst 4031 4033 3858 4095 4096
refl 4027
law 4098
subst 4030 4026 3858 4097 4099
spec 3931 3997 3938
subst 4025 4027 3859 4100 4101
refl 4021
law 4103
subst 4024 4020 3859 4102 4104
spec 3931 3998 3938
subst 4019 4021 3860 4105 4106
refl 4015
law 4108
subst 4018 4014 3860 4107 4109
spec 3931 3999 3938
subst 4013 4015 3861 4110 4111
+ 3832 2399
+ 262 4113
+ 3847 2399
+ 856 4115
= 4116 3929
= 4115 1
+ 51 262
+ 51 4119
+ 51 4120
+ 51 4121
+ 51 4122
+ 51 4123
+ 51 4124
+ 51 4125
+ 51 4126
+ 51 4127
+ 262 4128
+ 51 856
+ 51 4130
+ 51 4131
+ 51 4132
+ 51 4133
+ 51 4134
+ 51 4135
+ 51 4136
+ 51 4137
+ 51 4138
+ 856 4139
= 4140 1
+ 262 4127
+ 51 4142
+ 856 4138
+ 51 4144
= 4145 216
= 4144 1
+ 262 4126
+ 51 4148
+ 856 4137
+ 51 4150
= 4151 216
= 4150 1
+ 262 4125
+ 51 4154
+ 856 4136
+ 51 4156
= 4157 216
= 4156 1
+ 262 4124
+ 51 4160
+ 856 4135
+ 51 4162
= 4163 216
= 4162 1
+ 262 4123
+ 51 4166
+ 856 4134
+ 51 4168
= 4169 216
= 4168 1
+ 262 4122
+ 51 4172
+ 856 4133
+ 51 4174
= 4175 216
= 4174 1
+ 262 4121
+ 51 4178
+ 856 4132
+ 51 4180
= 4181 216
= 4180 1
+ 262 4120
+ 51 4184
+ 856 4131
+ 51 4186
= 4187 216
= 4186 1
+ 262 4119
+ 51 4190
+ 856 4130
+ 51 4192
= 4193 216
spec 3931 262 3938
refl 4191
law 4196
subst 4194 4190 3991 4195 4197
spec 3931 4119 3938
subst 4189 4191 3992 4198 4199
refl 4185
law 4201
subst 4188 4184 3992 4200 4202
spec 3931 4120 3938
subst 4183 4185 3993 4203 4204
refl 4179
law 4206
subst 4182 4178 3993 4205 4207
spec 3931 4121 3938
subst 4177 4179 3994 4208 4209
refl 4173
law 4211
subst 4176 4172 3994 4210 4212
spec 3931 4122 3938
subst 4171 4173 3995 4213 4214
refl 4167
law 4216
subst 4170 4166 3995 4215 4217
spec 3931 4123 3938
subst 4165 4167 3996 4218 4219
refl 4161
law 4221
subst 4164 4160 3996 4220 4222
spec 3931 4124 3938
subst 4159 4161 3997 4223 4224
refl 4155
law 4226
subst 4158 4154 3997 4225 4227
spec 3931 4125 3938
subst 4153 4155 3998 4228 4229
refl 4149
law 4231
subst 4152 4148 3998 4230 4232
spec 3931 4126 3938
subst 4147 4149 3999 4233 4234
refl 4143
law 4236
subst 4146 4142 3999 4235 4237
spec 3931 4127 3938
subst 4141 4143 4000 4238 4239
+ 262 2399
+ 262 4241
+ 856 2399
+ 856 4243
= 4244 3929
= 4243 1
+ 262 2398
+ 51 4247
+ 856 2398
+ 51 4249
= 4250 216
= 4249 1
+ 262 2397
+ 51 4253
+ 856 2397
+ 51 4255
= 4256 216
= 4255 1
+ 262 2396
+ 51 4259
+ 856 2396
+ 51 4261
= 4262 216
= 4261 1
+ 262 2395
+ 51 4265
+ 856 2395
+ 51 4267
= 4268 216
= 4267 1
+ 262 2394
+ 51 4271
+ 856 2394
+ 51 4273
= 4274 216
= 4273 1
+ 262 2393
+ 51 4277
+ 856 2393
+ 51 4279
= 4280 216
= 4279 1
+ 262 2392
+ 51 4283
+ 856 2392
+ 51 4285
= 4286 216
= 4285 1
+ 262 2391
+ 51 4289
+ 856 2391
+ 51 4291
= 4292 216
= 4291 1
+ 262 51
+ 51 4295
+ 856 51
+ 51 4297
= 4298 216
+ 1 856
= 3929 4300
spec 15 262 1166
spec 4301 51 4302
refl 4296
law 4304
subst 4299 4295 4119 4303 4305
spec 3931 51 3938
subst 4294 4296 4120 4306 4307
refl 4290
law 4309
subst 4293 4289 4120 4308 4310
spec 3931 2391 3938
subst 4288 4290 4121 4311 4312
refl 4284
law 4314
subst 4287 4283 4121 4313 4315
spec 3931 2392 3938
subst 4282 4284 4122 4316 4317
refl 4278
law 4319
subst 4281 4277 4122 4318 4320
spec 3931 2393 3938
subst 4276 4278 4123 4321 4322
refl 4272
law 4324
subst 4275 4271 4123 4323 4325
spec 3931 2394 3938
subst 4270 4272 4124 4326 4327
refl 4266
law 4329
subst 4269 4265 4124 4328 4330
spec 3931 2395 3938
subst 4264 4266 4125 4331 4332
refl 4260
law 4334
subst 4263 4259 4125 4333 4335
spec 3931 2396 3938
subst 4258 4260 4126 4336 4337
refl 4254
law 4339
subst 4257 4253 4126 4338 4340
spec 3931 2397 3938
subst 4252 4254 4127 4341 4342
refl 4248
law 4344
subst 4251 4247 4127 4343 4345
spec 3931 2398 3938
subst 4246 4248 4128 4346 4347
refl 4242
law 4349
subst 4245 4241 4128 4348 4350
+ 3847 1
+ 856 3929
= 4352 4353
+ 2087 5
+ 4355 1
= 4356 3932
all 4357
spec 23 262 1166
spec 4358 262 4359
spec 4354 2399 4360
subst 4118 4242 4129 4351 4361
subst 4118 4129 4000 4240 4362
refl 4114
law 4364
subst 4117 4113 4000 4363 4365
+ 3848 1
+ 856 4352
= 4367 4368
spec 4358 3832 4359
spec 4369 2399 4370
subst 3990 4114 4001 4366 4371
subst 3990 4001 3861 4112 4372
refl 3986
law 4374
subst 3989 3985 3861 4373 4375
+ 3849 1
+ 856 4367
= 4377 4378
spec 4358 3833 4359
spec 4379 2399 4380
subst 3851 3986 3862 4376 4381
subst 3851 3862 3844 3984 4382
+ 3834 269
+ 3849 269
= 4385 4377
refl 4384
law 4387
subst 4386 269 2399 3566 4388
+ 1 269
= 858 4390
= 857 1
* 2393 262
* 2393 856
= 4394 1
* 51 262
* 2392 262
+ 4396 4397
* 51 856
* 2392 856
+ 4399 4400
= 4401 1
+ 262 4397
+ 856 4400
= 4404 3929
= 4400 1
* 2391 262
+ 4396 4407
* 2391 856
+ 4399 4409
= 4410 1
+ 262 4407
+ 856 4409
= 4413 3929
= 4409 1
+ 4396 4396
+ 4399 4399
= 4417 1
+ 262 4396
+ 856 4399
= 4420 3929
spec 56 262 1166
refl 4419
law 4423
subst 4421 4396 262 4422 4424
+ 1 4399
= 4417 4426
refl 4416
law 4428
subst 4427 4396 262 4422 4429
subst 4418 4419 3832 4425 4430
spec 3632 262 3638
subst 4415 4416 3832 4431 4432
refl 4412
law 4434
subst 4414 4407 3832 4433 4435
+ 1 4409
= 4410 4437
refl 4408
law 4439
subst 4438 4396 262 4422 4440
subst 4411 4412 3833 4436 4441
spec 3652 262 3653
subst 4406 4408 3833 4442 4443
refl 4403
law 4445
subst 4405 4397 3833 4444 4446
+ 1 4400
= 4401 4448
refl 4398
law 4450
subst 4449 4396 262 4422 4451
subst 4402 4403 3834 4447 4452
spec 3667 262 3668
subst 4395 4398 3834 4453 4454
* 1 856
= 857 4456
refl 263
law 4458
subst 4457 261 2393 3536 4459
subst 4392 4393 3834 4455 4460
refl 270
law 4462
subst 4391 263 3834 4461 4463
subst 3845 4384 3846 4389 4464
subst 3845 3846 3844 4383 4465
subst 872 270 3844 4466 4463
+ 4119 3860
+ 4130 3871
= 4469 1
+ 4130 1
= 4471 3930
spec 3192 262 3193
spec 4472 3860 4473
subst 4470 3876 3844 3982 4474
+ 4119 3824
+ 4130 3829
= 4477 4471
= 3829 1
+ 3833 2398
+ 3848 2398
= 4481 1
+ 3832 2398
+ 262 4483
+ 3847 2398
+ 856 4485
= 4486 3929
= 4485 1
+ 262 4247
+ 856 4249
= 4490 3929
refl 4489
law 4492
subst 4491 4247 4127 4343 4493
spec 4354 2398 4360
subst 4488 4489 4142 4494 4495
subst 4488 4142 3999 4235 4496
refl 4484
law 4498
subst 4487 4483 3999 4497 4499
spec 4369 2398 4370
subst 4482 4484 4014 4500 4501
subst 4482 4014 3860 4107 4502
+ 3833 268
+ 3848 268
= 4505 4367
refl 4504
law 4507
subst 4506 268 2398 3561 4508
+ 1 268
= 3829 4510
= 3828 1
= 3828 4456
refl 3823
law 4514
subst 4513 260 2392 3531 4515
subst 4512 4397 3833 4444 4516
refl 3824
law 4518
subst 4511 3823 3833 4517 4519
subst 4479 4504 4480 4509 4520
subst 4479 4480 3860 4503 4521
refl 4476
law 4523
subst 4478 3824 3860 4522 4524
+ 1 3829
= 3830 4526
= 3782 1
= 1 4297
= 4297 1
+ 262 0
s 4531
+ 856 0
s 4533
= 4534 193
add0 262
law 4536
refl 4532
law 4538
subst 4535 4531 262 4537 4539
addS 262 0
law 4541
subst 4530 4532 3805 4540 4542
refl 4295
law 4544
subst 4529 4295 3805 4543 4545
subst 4528 4295 4119 4303 4546
refl 3825
law 4548
subst 4527 3805 4119 4547 4549
subst 3831 4476 4468 4525 4550
subst 3831 4468 3844 4475 4551
subst 3831 3844 270 4467 4552
mp 3826 3827 4553
intro 4554
mp 3787 3822 4555
subst 1185 270 1 3781 4556
mp 186 1166 4557
intro 4558
mp 2348 3773 4559
intro 4560
dne 4561
intro 4562
gen 4563
gen 4564
mp 1082 2347 4565
intro 4566
* 5 51
+ 4568 1
= 4569 262
imp 4570 89
all 4571
imp 4572 89
= 8 4568
imp 4574 89
all 4575
imp 4576 89
* 17 51
= 25 4578
imp 4579 89
all 4580
imp 4581 89
+ 4578 1
= 4583 5
imp 4584 89
all 4585
imp 4586 89
imp 4587 108
imp 4582 4588
spec 124 52 1740
spec 4589 1050 4590
= 1 52
spec 110 1 1166
spec 109 52 4593
= 1 4568
spec 53 1 1166
refl 52
law 4597
subst 4595 52 1 4596 4598
mp 4592 4594 4599
mp 4577 4591 4600
+ 262 1
= 4602 262
imp 4603 89
all 4604
imp 4605 89
= 4583 856
imp 4607 89
all 4608
imp 4609 89
= 3929 5
imp 4611 89
all 4612
imp 4613 89
imp 4614 4587
imp 4610 4615
* 112 51
+ 4617 1
= 4618 17
imp 4619 89
all 4620
imp 4621 89
= 4618 5
imp 4623 89
all 4624
imp 4625 89
imp 108 4626
imp 4622 4627
all 4628
spec 125 52 1166
spec 4629 1050 4630
spec 4616 1050 4631
= 25 17
imp 4633 89
all 4634
imp 4635 89
= 4583 69
imp 4637 89
all 4638
imp 4639 89
imp 338 4640
imp 4636 4641
= 113 112
imp 4643 89
all 4644
imp 4645 89
+ 455 1
= 4647 148
imp 4648 89
all 4649
imp 4650 89
imp 108 4651
imp 4646 4652
all 4653
spec 157 1 1166
spec 156 1 4655
spec 4654 51 4656
spec 4642 1 4657
spec 92 1 1166
mp 92 4658 4659
= 0 1
imp 4661 89
imp 4662 338
imp 97 4663
spec 210 0 1166
spec 4664 1 4665
spec 97 1 1166
mp 97 4666 4667
refl 0
law 4669
subst 191 0 1 1166 4670
mp 191 1166 4671
intro 4672
mp 4662 4668 4673
mp 338 4660 4674
mp 4573 4632 4675
= 1050 1050
= 262 1
imp 4678 4614
spec 110 1050 1166
spec 4679 1050 4680
refl 1050
law 4682
mp 4677 4681 4683
mp 4606 4676 4684
mp 4573 4601 4685
mp 1078 1166 4686
intro 4687
= 1 1050
spec 109 1050 4593
subst 1998 1 0 1166 2002
* 0 0
= 1 4692
mul0 0
law 4694
refl 4692
law 4696
subst 4693 4692 0 4695 4697
subst 4689 0 1 4691 4698
mp 4689 4690 4699
mp 1078 1166 4700
intro 4701
mp 192 4688 4702
intro 4703
dne 4704
gen 4705
mp 1079 4567 4706
intro 4707
imp 2023 89
imp 2123 89
imp 1268 4710
imp 4711 89
imp 4712 89
all 4713
imp 4714 89
* 654 17
s 4716
= 7 4717
imp 4718 89
all 4719
imp 4720 89
* 1 4717
+ 4722 5
= 112 4723
imp 4724 89
all 4725
imp 4726 89
imp 4727 89
imp 4721 4728
imp 4729 89
imp 4730 89
all 4731
= 244 426
imp 4733 89
all 4734
imp 4735 89
imp 4736 89
imp 415 4737
imp 4738 89
imp 4739 89
all 4740
imp 4741 89
all 4742
spec 443 5 1166
spec 4743 1 4744
spec 441 112 4745
= 127 1052
imp 1049 4747
= 127 1060
imp 1058 4749
imp 4750 89
imp 4748 4751
imp 4752 89
imp 4753 89
imp 1312 4754
imp 4755 89
imp 4756 89
all 4757
imp 4758 89
spec 324 1 1166
= 244 1052
imp 1049 4761
= 244 1060
imp 1058 4763
imp 4764 89
imp 4762 4765
imp 4766 89
imp 4767 89
imp 1681 4768
imp 4769 89
imp 4770 89
all 4771
imp 4772 89
= 127 270
imp 259 4774
= 127 282
imp 276 4776
imp 4777 89
imp 4775 4778
imp 4779 89
imp 4780 89
imp 1645 4781
imp 4782 89
spec 4771 5 1166
= 244 224
imp 4785 89
all 4786
imp 4787 89
imp 4788 89
imp 222 4789
imp 4790 89
= 780 246
imp 4792 89
all 4793
imp 4794 89
imp 4795 89
imp 243 4796
imp 4797 89
= 780 296
imp 4799 89
all 4800
imp 4801 89
imp 4802 89
imp 294 4803
imp 4804 89
imp 287 4805
imp 4798 4806
imp 1237 4807
all 4808
all 4809
all 4810
= 244 1249
imp 4812 89
all 4813
imp 4814 89
imp 4815 89
imp 1247 4816
imp 4817 89
imp 4818 89
imp 4811 4819
imp 4820 89
imp 4821 89
imp 4791 4822
imp 4823 89
imp 4824 89
all 4825
imp 4826 89
spec 1643 112 1166
= 216 2243
imp 4829 89
all 4830
imp 4831 89
+ 2248 0
= 127 4833
imp 4834 89
all 4835
imp 4836 89
imp 4837 89
imp 4832 4838
imp 4839 89
* 232 603
s 4841
= 169 4842
imp 4843 89
all 4844
imp 4845 89
* 1 4842
+ 4847 17
= 610 4848
imp 4849 89
all 4850
imp 4851 89
imp 4852 89
imp 4846 4853
imp 4854 89
* 288 603
s 4856
= 7 4857
imp 4858 89
all 4859
imp 4860 89
* 1 4857
+ 4862 5
= 610 4863
imp 4864 89
all 4865
imp 4866 89
imp 4867 89
imp 4861 4868
imp 4869 89
imp 287 4870
imp 4855 4871
imp 1121 4872
all 4873
all 4874
all 4875
* 1126 112
s 4877
= 169 4878
imp 4879 89
all 4880
imp 4881 89
* 1 4878
+ 4883 17
= 127 4884
imp 4885 89
all 4886
imp 4887 89
imp 4888 89
imp 4882 4889
imp 4890 89
imp 4891 89
imp 4876 4892
imp 4893 89
imp 4894 89
imp 4840 4895
imp 4896 89
spec 4825 17 1166
mp 4840 1166 1166
= 653 1506
imp 4900 89
all 4901
imp 4902 89
* 652 610
s 4904
= 233 4905
imp 4906 89
all 4907
imp 4908 89
* 1 4905
+ 4910 112
= 780 4911
imp 4912 89
all 4913
imp 4914 89
imp 4915 89
imp 4909 4916
imp 4917 89
* 994 610
s 4919
= 7 4920
imp 4921 89
all 4922
imp 4923 89
* 1 4920
+ 4925 5
= 780 4926
imp 4927 89
all 4928
imp 4929 89
imp 4930 89
imp 4924 4931
imp 4932 89
imp 878 4933
imp 4918 4934
imp 4903 4935
s 1277
= 1342 4937
imp 4938 89
all 4939
imp 4940 89
* 654 780
s 4942
= 169 4943
imp 4944 89
all 4945
imp 4946 89
* 1 4943
+ 4948 17
= 813 4949
imp 4950 89
all 4951
imp 4952 89
imp 4953 89
imp 4947 4954
imp 4955 89
* 928 780
s 4957
= 7 4958
imp 4959 89
all 4960
imp 4961 89
* 1 4958
+ 4963 5
= 813 4964
imp 4965 89
all 4966
imp 4967 89
imp 4968 89
imp 4962 4969
imp 4970 89
imp 287 4971
imp 4956 4972
imp 4941 4973
all 4974
s 1646
= 233 4976
imp 4977 89
all 4978
imp 4979 89
* 232 813
s 4981
= 169 4982
imp 4983 89
all 4984
imp 4985 89
* 1 4982
+ 4987 17
= 1233 4988
imp 4989 89
all 4990
imp 4991 89
imp 4992 89
imp 4986 4993
imp 4994 89
* 288 813
s 4996
= 7 4997
imp 4998 89
all 4999
imp 5000 89
* 1 4997
+ 5002 5
= 1233 5003
imp 5004 89
all 5005
imp 5006 89
imp 5007 89
imp 5001 5008
imp 5009 89
imp 287 5010
imp 4995 5011
imp 4980 5012
all 5013
all 5014
spec 5015 17 1166
spec 4975 5 5016
spec 4936 1 5017
+ 813 1
= 5019 1408
imp 5020 89
all 5021
imp 5022 89
= 653 1233
imp 5024 89
all 5025
imp 5026 89
+ 1233 1
= 5028 5
imp 5029 89
all 5030
imp 5031 89
imp 5032 1195
imp 5027 5033
spec 1485 780 1486
spec 5034 919 5035
mp 1121 5036 1166
spec 102 780 1166
mp 5023 5037 5038
mp 1412 5018 5039
mp 4855 5040 1166
mp 287 5041 1166
intro 5042
intro 5043
intro 5044
gen 5045
gen 5046
gen 5047
mp 4876 1166 5048
mp 4891 5049 1166
intro 5050
mp 4894 4899 5051
intro 5052
mp 4897 4898 5053
intro 5054
mp 4827 4828 5055
intro 5056
mp 1645 1166 5057
= 1 244
* 1417 112
s 5060
= 7 5061
imp 5062 89
all 5063
imp 5064 89
* 1 5061
+ 5066 5
= 127 5067
imp 5068 89
all 5069
imp 5070 89
imp 5071 89
imp 5065 5072
imp 5073 89
= 1342 5061
imp 5075 89
all 5076
imp 5077 89
+ 5066 244
= 127 5079
imp 5080 89
all 5081
imp 5082 89
imp 5083 89
imp 5078 5084
imp 5085 89
* 1515 127
s 5087
= 1590 5088
imp 5089 89
all 5090
imp 5091 89
* 1 5088
+ 5093 603
= 244 5094
imp 5095 89
all 5096
imp 5097 89
imp 5098 89
imp 5092 5099
imp 5100 89
= 7 5088
imp 5102 89
all 5103
imp 5104 89
+ 5093 5
= 244 5106
imp 5107 89
all 5108
imp 5109 89
imp 5110 89
imp 5105 5111
imp 5112 89
= 244 1
imp 5113 5114
imp 5101 5115
s 919
* 5117 244
s 5118
= 169 5119
imp 5120 89
all 5121
imp 5122 89
* 1 5119
+ 5124 17
= 603 5125
imp 5126 89
all 5127
imp 5128 89
imp 5129 89
imp 5123 5130
imp 5131 89
= 7 5119
imp 5133 89
all 5134
imp 5135 89
+ 5124 5
= 603 5137
imp 5138 89
all 5139
imp 5140 89
imp 5141 89
imp 5136 5142
imp 5143 89
imp 5144 104
imp 5132 5145
all 5146
= 7 4842
imp 5148 89
all 5149
imp 5150 89
+ 4847 5
= 610 5152
imp 5153 89
all 5154
imp 5155 89
imp 5156 89
imp 5151 5157
imp 5158 89
imp 5159 104
imp 4855 5160
all 5161
all 5162
= 780 708
imp 5164 89
all 5165
imp 5166 89
imp 5167 89
imp 707 5168
imp 5169 89
imp 5170 104
imp 4798 5171
all 5172
all 5173
all 5174
spec 721 112 1166
spec 5175 17 5176
spec 5163 654 5177
spec 5147 127 5178
spec 5116 1 5179
mp 5086 5180 1166
= 1590 1126
imp 5182 89
all 5183
imp 5184 89
+ 985 1
= 5186 985
imp 5187 89
all 5188
imp 5189 89
* 985 127
s 5191
= 233 5192
imp 5193 89
all 5194
imp 5195 89
* 1 5192
+ 5197 112
= 244 5198
imp 5199 89
all 5200
imp 5201 89
imp 5202 89
imp 5196 5203
imp 5204 89
imp 878 5113
imp 5205 5206
imp 5190 5207
+ 919 1
= 5209 919
imp 5210 89
all 5211
imp 5212 89
* 919 244
s 5214
= 169 5215
imp 5216 89
all 5217
imp 5218 89
* 1 5215
+ 5220 17
= 603 5221
imp 5222 89
all 5223
imp 5224 89
imp 5225 89
imp 5219 5226
imp 5227 89
imp 287 5144
imp 5228 5229
imp 5213 5230
all 5231
imp 1412 4872
all 5233
all 5234
spec 5235 244 1166
spec 5232 5 5236
spec 5208 1 5237
spec 92 654 1166
mp 5185 5238 5239
mp 4891 5240 1166
mp 287 5241 1166
mp 5074 5181 5242
refl 127
law 5244
subst 5059 127 1 5243 5245
subst 878 1 127 5246 1166
mp 4780 5058 5247
intro 5248
mp 4783 4784 5249
intro 5250
mp 4773 1166 5251
intro 5252
gen 5253
mp 323 4760 5254
intro 5255
dne 5256
mp 4759 1166 5257
intro 5258
gen 5259
mp 4732 4746 5260
intro 5261
dne 5262
intro 5263
mp 1009 1166 1166
intro 5265
intro 5266
mp 1011 1166 5267
intro 5268
dne 5269
mp 1009 5264 5270
intro 5271
mp 993 1166 1166
intro 5273
intro 5274
mp 1011 1166 5275
intro 5276
dne 5277
mp 993 5272 5278
intro 5279
mp 1012 1166 1166
intro 5281
intro 5282
mp 1014 1166 5283
intro 5284
dne 5285
mp 1012 5280 5286
intro 5287
mp 1014 1166 2325
intro 5289
dne 5290
mp 231 5288 5291
intro 5292
mp 1015 5293 1166
mp 4715 1166 5294
intro 5295
gen 5296
mp 1017 1166 5297
intro 5298
dne 5299
mp 4709 1166 5300
intro 5301
gen 5302
mp 1020 1166 5303
intro 5304
dne 5305
intro 5306
gen 5307
gen 5308
mp 1074 4708 5309
intro 5310
imp 1021 89
all 5312
imp 5313 89
imp 983 5314
all 5315
imp 1106 89
all 5317
imp 5318 89
ind 983
spec 5317 0 1166
mp 321 5321 1166
intro 5322
mp 5319 5320 5323
imp 955 89
all 5325
imp 5326 89
imp 1444 89
all 5328
imp 5329 89
spec 5328 1 1166
imp 878 1444
imp 1585 5332
imp 287 1542
imp 1370 5334
all 5335
spec 959 17 1166
spec 5336 5 5337
spec 5333 1 5338
mp 918 5339 1166
mp 287 5340 1166
mp 955 5331 5341
intro 5342
mp 5330 1166 5343
intro 5344
gen 5345
mp 323 4760 5346
intro 5347
dne 5348
mp 5327 1166 5349
intro 5350
gen 5351
mp 982 1166 5352
intro 5353
dne 5354
intro 5355
gen 5356
mp 5316 5324 5357
mp 984 5311 5358
intro 5359
= 1342 1517
imp 5361 89
all 5362
imp 5363 89
+ 1522 244
= 17 5365
imp 5366 89
all 5367
imp 5368 89
imp 5369 89
imp 5364 5370
imp 5371 89
imp 5372 89
imp 1514 5373
imp 5374 89
imp 5375 89
imp 231 5376
imp 5377 89
imp 5378 89
all 5379
imp 5380 89
imp 5381 89
all 5382
imp 5383 89
= 169 1408
imp 5385 89
all 5386
imp 5387 89
= 7 487
imp 5389 89
all 5390
imp 5391 89
* 1 487
+ 5393 5
= 603 5394
imp 5395 89
all 5396
imp 5397 89
imp 5398 89
imp 5392 5399
imp 5400 89
imp 5401 433
imp 5388 5402
all 5403
all 5404
imp 5405 89
imp 5372 5406
imp 5407 89
imp 5408 89
all 5409
imp 5410 89
imp 5411 89
all 5412
* 5117 5
s 5414
= 233 5415
imp 5416 89
all 5417
imp 5418 89
* 1 5415
+ 5420 112
= 17 5421
imp 5422 89
all 5423
imp 5424 89
imp 5425 89
imp 5419 5426
imp 5427 89
= 169 1506
imp 5429 89
all 5430
imp 5431 89
imp 619 433
imp 5432 5433
all 5434
all 5435
imp 5436 89
imp 5428 5437
imp 5438 89
imp 5439 89
all 5440
imp 5441 89
imp 5442 89
all 5443
imp 5444 89
= 813 782
imp 5446 89
all 5447
imp 5448 89
imp 5449 89
imp 779 5450
imp 5451 89
imp 5452 433
imp 773 5453
all 5454
all 5455
imp 5456 89
imp 769 5457
imp 5458 89
imp 5459 89
all 5460
imp 5461 89
imp 5462 89
all 5463
imp 5464 89
all 5465
all 5466
spec 805 5 1166
spec 5467 1 5468
spec 803 652 5469
spec 5445 17 5470
= 233 4937
imp 5472 89
all 5473
imp 5474 89
imp 5475 305
all 5476
all 5477
all 5478
= 1590 5415
imp 5480 89
all 5481
imp 5482 89
+ 5420 603
= 17 5484
imp 5485 89
all 5486
imp 5487 89
imp 5488 89
imp 5483 5489
imp 5490 89
imp 5491 89
imp 5479 5492
imp 5493 89
imp 5494 89
imp 231 5495
imp 5496 89
imp 5497 89
all 5498
imp 5499 89
imp 5500 89
all 5501
imp 5502 89
imp 4980 305
all 5504
all 5505
all 5506
s 1408
* 5508 5
s 5509
= 5186 5510
imp 5511 89
all 5512
imp 5513 89
* 1 5510
+ 5515 610
= 17 5516
imp 5517 89
all 5518
imp 5519 89
imp 5520 89
imp 5514 5521
imp 5522 89
imp 5523 89
imp 5507 5524
imp 5525 89
imp 5526 89
imp 231 5527
imp 5528 89
imp 5529 89
all 5530
imp 5531 89
imp 5532 89
all 5533
imp 5534 89
= 112 224
imp 5536 89
all 5537
imp 5538 89
imp 5539 89
imp 222 5540
imp 5541 89
= 603 296
imp 5543 89
all 5544
imp 5545 89
imp 5546 89
imp 294 5547
imp 5548 89
imp 287 5549
imp 2278 5550
imp 5475 5551
all 5552
all 5553
all 5554
= 112 5484
imp 5556 89
all 5557
imp 5558 89
imp 5559 89
imp 5483 5560
imp 5561 89
imp 5562 89
imp 5555 5563
imp 5564 89
imp 5565 89
imp 5542 5566
imp 5567 89
imp 5568 89
all 5569
imp 5570 89
spec 5533 5 1166
spec 5569 1 1166
= 216 985
imp 5574 89
all 5575
imp 5576 89
= 216 919
imp 5578 89
all 5579
imp 5580 89
* 51 127
s 5582
= 7 5583
imp 5584 89
all 5585
imp 5586 89
* 1 5583
+ 5588 5
= 244 5589
imp 5590 89
all 5591
imp 5592 89
imp 5593 89
imp 5587 5594
imp 5595 89
imp 5596 2239
imp 5581 5597
spec 5404 0 1166
spec 5598 0 5599
spec 329 603 1166
mp 5577 5600 5601
mp 4840 5602 1166
mp 231 1166 5603
= 17 813
imp 5605 89
+ 288 1
= 5607 1506
imp 5608 89
all 5609
imp 5610 89
+ 994 1
= 5612 4937
imp 5613 89
all 5614
imp 5615 89
* 994 244
s 5617
= 7 5618
imp 5619 89
all 5620
imp 5621 89
* 1 5618
+ 5623 5
= 603 5624
imp 5625 89
all 5626
imp 5627 89
imp 5628 89
imp 5622 5629
imp 5630 89
imp 4933 5631
imp 5616 5632
= 169 4976
imp 5634 89
all 5635
imp 5636 89
imp 5637 823
all 5638
spec 5639 168 1166
spec 5633 1 5640
= 5612 6
imp 5642 89
all 5643
imp 5644 89
imp 1195 5645
spec 175 168 1166
spec 5646 813 5647
mp 1237 5648 1166
mp 5611 5641 5649
= 653 1277
imp 5651 89
all 5652
imp 5653 89
imp 5654 4935
= 1342 1646
imp 5656 89
all 5657
imp 5658 89
imp 5659 4973
all 5660
imp 1690 5012
all 5662
all 5663
spec 5664 17 1166
spec 5661 5 5665
spec 5655 1 5666
mp 1237 5667 1166
all 5639
s 1686
= 169 5670
imp 5671 89
all 5672
imp 5673 89
* 168 813
s 5675
= 7 5676
imp 5677 89
all 5678
imp 5679 89
* 1 5676
+ 5681 5
= 1233 5682
imp 5683 89
all 5684
imp 5685 89
imp 5686 89
imp 5680 5687
imp 5688 89
imp 5689 789
imp 5674 5690
all 5691
all 5692
= 653 4937
imp 5694 89
all 5695
imp 5696 89
* 652 244
s 5698
= 7 5699
imp 5700 89
all 5701
imp 5702 89
* 1 5699
+ 5704 5
= 603 5705
imp 5706 89
all 5707
imp 5708 89
imp 5709 89
imp 5703 5710
imp 5711 89
= 7 4905
imp 5713 89
all 5714
imp 5715 89
+ 4910 5
= 780 5717
imp 5718 89
all 5719
imp 5720 89
imp 5721 89
imp 5716 5722
imp 5723 89
imp 5712 5724
imp 5697 5725
imp 5693 5726
v n14
s 5728
= 169 5729
imp 5730 89
all 5731
imp 5732 89
* 168 1233
s 5734
= 7 5735
imp 5736 89
all 5737
imp 5738 89
* 1 5735
+ 5740 5
= 1277 5741
imp 5742 89
all 5743
imp 5744 89
imp 5745 89
imp 5739 5746
imp 5747 89
imp 5748 822
imp 5733 5749
all 5750
all 5751
imp 619 822
imp 5637 5753
imp 5752 5754
all 5755
* 168 1277
s 5757
= 7 5758
imp 5759 89
all 5760
imp 5761 89
* 1 5758
+ 5763 5
= 1646 5764
imp 5765 89
all 5766
imp 5767 89
imp 5768 89
imp 5762 5769
imp 5770 89
imp 5771 5689
imp 602 5772
all 5773
all 5774
imp 789 5689
imp 830 5776
imp 5775 5777
all 5778
all 5779
* 168 1646
s 5781
= 7 5782
imp 5783 89
all 5784
imp 5785 89
* 1 5782
+ 5787 5
= 1686 5788
imp 5789 89
all 5790
imp 5791 89
imp 5792 89
imp 5786 5793
imp 5794 89
= 1277 612
imp 5796 89
all 5797
imp 5798 89
imp 5799 89
imp 609 5800
imp 5801 89
imp 5795 5802
imp 602 5803
all 5804
all 5805
= 813 734
imp 5807 89
all 5808
imp 5809 89
imp 5810 89
imp 732 5811
imp 5812 89
imp 5813 5748
imp 830 5814
imp 5806 5815
all 5816
all 5817
all 5818
* 168 1686
s 5820
= 7 5821
imp 5822 89
all 5823
imp 5824 89
* 1 5821
+ 5826 5
= 5728 5827
imp 5828 89
all 5829
imp 5830 89
imp 5831 89
imp 5825 5832
imp 5833 89
imp 5834 619
imp 602 5835
all 5836
all 5837
imp 837 5771
imp 830 5839
imp 5838 5840
all 5841
all 5842
all 5843
all 5844
v n15
= 5846 815
imp 5847 89
all 5848
imp 5849 89
imp 5850 89
imp 812 5851
imp 5852 89
imp 5853 619
imp 602 5854
all 5855
all 5856
= 1686 612
imp 5858 89
all 5859
imp 5860 89
imp 5861 89
imp 609 5862
imp 5863 89
imp 837 5864
imp 830 5865
imp 5857 5866
all 5867
all 5868
all 5869
all 5870
all 5871
spec 846 603 1166
spec 5872 244 5873
spec 5845 127 5874
spec 5819 112 5875
spec 5780 1408 5876
spec 5756 17 5877
spec 5727 5 5878
mp 5669 5879 1166
mp 1510 5880 1166
mp 253 5881 1166
mp 4855 5668 5882
mp 287 5883 1166
mp 4870 5650 5884
intro 5885
= 113 1233
imp 5887 89
all 5888
imp 5889 89
imp 1177 89
imp 5891 1195
imp 726 5892
spec 210 17 1166
spec 5893 813 5894
= 653 6
imp 5896 89
all 5897
imp 5898 89
imp 5899 726
spec 361 17 1166
spec 5900 813 5901
mp 1510 5902 1166
mp 5890 5895 5903
mp 5606 5904 1166
mp 1237 5886 5905
mp 303 1166 5906
intro 5907
s 6
* 5909 244
s 5910
= 169 5911
imp 5912 89
all 5913
imp 5914 89
* 1 5911
+ 5916 17
= 603 5917
imp 5918 89
all 5919
imp 5920 89
imp 5921 89
imp 5915 5922
imp 5923 89
subst 1779 17 813 1166 1895
s 4937
* 5926 244
s 5927
= 7 5928
imp 5929 89
all 5930
imp 5931 89
* 1 5928
+ 5933 5
= 603 5934
imp 5935 89
all 5936
imp 5937 89
imp 5938 89
imp 5932 5939
imp 5940 89
= 255 813
imp 5942 89
all 5943
imp 5944 89
* 780 780
* 261 5946
+ 5947 269
= 1 5948
imp 5945 5949
= 5019 51
imp 5951 89
all 5952
imp 5953 89
* 261 780
+ 5955 281
= 1 5956
imp 5954 5957
imp 5958 89
imp 5950 5959
imp 5960 89
= 610 5948
imp 5945 5962
= 610 5956
imp 5954 5964
imp 5965 89
imp 5963 5966
imp 5967 89
= 255 1233
imp 5969 89
all 5970
imp 5971 89
* 813 813
* 261 5973
+ 5974 269
= 780 5975
imp 5972 5976
= 5028 51
imp 5978 89
all 5979
imp 5980 89
* 261 813
+ 5982 281
= 780 5983
imp 5981 5984
imp 5985 89
imp 5977 5986
imp 5987 89
= 1 5975
imp 5972 5989
= 1 5983
imp 5981 5991
imp 5992 89
imp 5990 5993
imp 5994 89
= 780 1
imp 5995 5996
imp 5988 5997
= 255 1277
imp 5999 89
all 6000
imp 6001 89
* 1233 1233
* 261 6003
+ 6004 269
= 5 6005
imp 6002 6006
+ 1277 1
= 6008 51
imp 6009 89
all 6010
imp 6011 89
* 261 1233
+ 6013 281
= 5 6014
imp 6012 6015
imp 6016 89
imp 6007 6017
imp 6018 89
= 1 6005
imp 6002 6020
= 1 6014
imp 6012 6022
imp 6023 89
imp 6021 6024
imp 6025 89
imp 6026 104
imp 6019 6027
all 6028
spec 882 780 1166
spec 6029 610 6030
spec 5998 1 6031
mp 5968 6032 1166
= 1 813
* 1506 127
s 6035
= 169 6036
imp 6037 89
all 6038
imp 6039 89
* 1 6036
+ 6041 17
= 244 6042
imp 6043 89
all 6044
imp 6045 89
imp 6046 89
imp 6040 6047
imp 6048 89
+ 1408 1
= 6050 6036
imp 6051 89
all 6052
imp 6053 89
+ 6041 813
= 244 6055
imp 6056 89
all 6057
imp 6058 89
imp 6059 89
imp 6054 6060
imp 6061 89
+ 1506 1
* 4937 244
s 6064
= 6063 6065
imp 6066 89
all 6067
imp 6068 89
* 1 6065
+ 6070 1233
= 603 6071
imp 6072 89
all 6073
imp 6074 89
imp 6075 89
imp 6069 6076
imp 6077 89
= 7 6065
imp 6079 89
all 6080
imp 6081 89
+ 6070 5
= 603 6083
imp 6084 89
all 6085
imp 6086 89
imp 6087 89
imp 6082 6088
imp 6089 89
= 813 1
imp 6090 6091
imp 6078 6092
* 4976 603
s 6094
= 169 6095
imp 6096 89
all 6097
imp 6098 89
* 1 6095
+ 6100 17
= 610 6101
imp 6102 89
all 6103
imp 6104 89
imp 6105 89
imp 6099 6106
imp 6107 89
= 7 6095
imp 6109 89
all 6110
imp 6111 89
+ 6100 5
= 610 6113
imp 6114 89
all 6115
imp 6116 89
imp 6117 89
imp 6112 6118
imp 6119 89
imp 6120 104
imp 6108 6121
all 6122
* 232 610
s 6124
= 169 6125
imp 6126 89
all 6127
imp 6128 89
* 1 6125
+ 6130 17
= 780 6131
imp 6132 89
all 6133
imp 6134 89
imp 6135 89
imp 6129 6136
imp 6137 89
= 7 6125
imp 6139 89
all 6140
imp 6141 89
+ 6130 5
= 780 6143
imp 6144 89
all 6145
imp 6146 89
imp 6147 89
imp 6142 6148
imp 6149 89
imp 6150 104
imp 6138 6151
all 6152
all 6153
= 813 246
imp 6155 89
all 6156
imp 6157 89
imp 6158 89
imp 243 6159
imp 6160 89
= 813 708
imp 6162 89
all 6163
imp 6164 89
imp 6165 89
imp 707 6166
imp 6167 89
imp 6168 104
imp 6161 6169
all 6170
all 6171
all 6172
spec 721 127 1166
spec 6173 112 6174
spec 6154 813 6175
spec 6123 780 6176
spec 6093 5 6177
* 1506 603
s 6179
= 6050 6180
imp 6181 89
all 6182
imp 6183 89
* 1 6180
+ 6185 813
= 610 6186
imp 6187 89
all 6188
imp 6189 89
imp 6190 89
imp 6184 6191
imp 6192 89
= 6063 1506
imp 6194 89
all 6195
imp 6196 89
+ 4937 1
= 6198 4937
imp 6199 89
all 6200
imp 6201 89
* 4937 610
s 6203
= 7 6204
imp 6205 89
all 6206
imp 6207 89
* 1 6204
+ 6209 5
= 780 6210
imp 6211 89
all 6212
imp 6213 89
imp 6214 89
imp 6208 6215
imp 6216 89
imp 6217 6090
imp 6202 6218
spec 5639 813 1166
spec 6219 780 6220
spec 92 1408 1166
mp 6197 6221 6222
mp 6193 6223 1166
mp 6062 6178 6224
* 6 244
s 6226
= 233 6227
imp 6228 89
all 6229
imp 6230 89
* 1 6227
+ 6232 112
= 603 6233
imp 6234 89
all 6235
imp 6236 89
imp 6237 89
imp 6231 6238
imp 6239 89
subst 6240 17 813 1166 1166
mp 6049 6225 6241
refl 780
law 6243
subst 6034 780 5 6242 6244
subst 1065 5 780 6245 1166
mp 5961 6033 6246
subst 5941 610 1 6247 1166
subst 5924 813 17 5925 6248
mp 303 1166 6249
intro 6250
mp 5606 5908 6251
intro 6252
dne 6253
intro 6254
intro 6255
intro 6256
gen 6257
gen 6258
gen 6259
mp 1514 1166 6260
mp 5372 6261 1166
intro 6262
mp 5375 5604 6263
intro 6264
mp 5378 5573 6265
intro 6266
mp 5571 5572 6267
intro 6268
intro 6269
mp 5405 1166 1166
intro 6271
intro 6272
mp 5407 1166 6273
intro 6274
dne 6275
mp 5405 6270 6276
intro 6277
mp 5372 1166 1166
intro 6279
intro 6280
mp 5407 1166 6281
intro 6282
dne 6283
mp 5372 6278 6284
intro 6285
mp 5408 6286 1166
mp 5535 1166 6287
intro 6288
gen 6289
mp 5410 1166 6290
intro 6291
dne 6292
mp 5503 1166 6293
intro 6294
gen 6295
mp 5413 5471 6296
intro 6297
dne 6298
intro 6299
mp 906 1166 1166
intro 6301
intro 6302
mp 908 1166 6303
intro 6304
dne 6305
mp 906 6300 6306
intro 6307
mp 891 1166 1166
intro 6309
intro 6310
mp 908 1166 6311
intro 6312
dne 6313
mp 891 6308 6314
intro 6315
mp 909 1166 1166
intro 6317
intro 6318
mp 911 1166 6319
intro 6320
dne 6321
mp 909 6316 6322
intro 6323
mp 911 1166 2325
intro 6325
dne 6326
mp 231 6324 6327
intro 6328
mp 912 6329 1166
mp 5384 1166 6330
intro 6331
gen 6332
mp 914 1166 6333
intro 6334
dne 6335
mp 2056 1166 6336
intro 6337
gen 6338
mp 917 1166 6339
intro 6340
dne 6341
intro 6342
intro 6343
gen 6344
gen 6345
gen 6346
mp 960 5360 6347
intro 6348
imp 855 89
mp 875 1166 1166
intro 6351
intro 6352
mp 877 1166 6353
intro 6354
dne 6355
spec 2356 17 2357
mp 6350 6357 1166
mp 864 6356 6358
subst 1998 1 866 6359 2002
mp 868 1166 1166
intro 6361
intro 6362
mp 870 1166 6363
intro 6364
dne 6365
mp 864 6366 6358
subst 1997 866 1 6360 6367
mp 104 1166 6368
intro 6369
mp 873 1166 1166
intro 6371
intro 6372
mp 877 1166 6373
intro 6374
dne 6375
mp 855 6376 1166
subst 1998 1 858 6377 2002
mp 860 1166 1166
intro 6379
intro 6380
mp 870 1166 6381
intro 6382
dne 6383
mp 855 6384 1166
subst 1997 858 1 6378 6385
mp 104 1166 6386
intro 6387
mp 6350 6370 6388
intro 6389
dne 6390
intro 6391
intro 6392
gen 6393
gen 6394
gen 6395
mp 883 6349 6396
intro 6397
imp 204 89
spec 650 1 1166
spec 649 5 6400
mp 6399 6401 1166
mp 186 1166 6402
intro 6403
dne 6404
intro 6405
gen 6406
gen 6407
mp 851 6398 6408
intro 6409
imp 6150 89
all 6411
imp 822 89
all 6413
imp 6414 89
= 1233 426
imp 6416 89
all 6417
imp 6418 89
imp 6419 89
imp 415 6420
imp 6421 89
imp 6422 89
all 6423
imp 6424 89
all 6425
spec 443 603 1166
spec 6426 244 6427
spec 6415 5 6428
* 652 780
s 6430
= 7 6431
imp 6432 89
all 6433
imp 6434 89
* 1 6431
+ 6436 5
= 813 6437
imp 6438 89
all 6439
imp 6440 89
imp 6441 89
imp 6435 6442
imp 6443 89
= 169 490
imp 6445 89
all 6446
imp 6447 89
* 1 490
+ 6449 17
= 603 6450
imp 6451 89
all 6452
imp 6453 89
imp 6454 89
imp 6448 6455
imp 6456 89
= 7 490
imp 6458 89
all 6459
imp 6460 89
+ 6449 5
= 603 6462
imp 6463 89
all 6464
imp 6465 89
imp 6466 89
imp 6461 6467
imp 6468 89
* 652 603
s 6470
= 169 6471
imp 6472 89
all 6473
imp 6474 89
* 1 6471
+ 6476 17
= 610 6477
imp 6478 89
all 6479
imp 6480 89
imp 6481 89
imp 6475 6482
imp 6483 89
= 7 6471
imp 6485 89
all 6486
imp 6487 89
+ 6476 5
= 610 6489
imp 6490 89
all 6491
imp 6492 89
imp 6493 89
imp 6488 6494
imp 6495 89
imp 6496 104
imp 6484 6497
* 654 610
s 6499
= 169 6500
imp 6501 89
all 6502
imp 6503 89
* 1 6500
+ 6505 17
= 780 6506
imp 6507 89
all 6508
imp 6509 89
imp 6510 89
imp 6504 6511
imp 6512 89
= 7 6500
imp 6514 89
all 6515
imp 6516 89
+ 6505 5
= 780 6518
imp 6519 89
all 6520
imp 6521 89
imp 6522 89
imp 6517 6523
imp 6524 89
imp 6525 104
imp 6513 6526
all 6527
* 232 780
s 6529
= 169 6530
imp 6531 89
all 6532
imp 6533 89
* 1 6530
+ 6535 17
= 813 6536
imp 6537 89
all 6538
imp 6539 89
imp 6540 89
imp 6534 6541
imp 6542 89
= 7 6530
imp 6544 89
all 6545
imp 6546 89
+ 6535 5
= 813 6548
imp 6549 89
all 6550
imp 6551 89
imp 6552 89
imp 6547 6553
imp 6554 89
imp 6555 104
imp 6543 6556
all 6557
all 6558
= 1233 246
imp 6560 89
all 6561
imp 6562 89
imp 6563 89
imp 243 6564
imp 6565 89
= 1233 708
imp 6567 89
all 6568
imp 6569 89
imp 6570 89
imp 707 6571
imp 6572 89
imp 6573 104
imp 6566 6574
all 6575
all 6576
all 6577
spec 721 244 1166
spec 6578 127 6579
spec 6559 17 6580
spec 6528 1 6581
spec 6498 5 6582
imp 6444 6496
imp 1208 6584
imp 773 5690
all 6586
spec 6587 17 1166
spec 6585 1 6588
mp 1117 6589 1166
mp 6150 6590 1166
mp 6469 6583 6591
mp 6457 6592 1166
subst 6444 1 5 6593 1166
mp 6138 1166 6594
intro 6595
gen 6596
mp 6412 6429 6597
intro 6598
dne 6599
intro 6600
intro 6601
intro 6602
gen 6603
gen 6604
gen 6605
gen 6606
gen 6607
gen 6608
gen 6609
mp 847 6410 6610
intro 6611
imp 470 377
imp 338 6613
all 6614
+ 244 17
+ 6616 1
= 6617 5
imp 6618 89
all 6619
imp 6620 89
imp 6621 89
imp 6615 6622
imp 6623 89
imp 6624 89
imp 338 6625
imp 6626 89
imp 6627 89
all 6628
+ 603 112
+ 6630 1
= 6631 5
imp 6632 89
all 6633
imp 6634 89
imp 6635 89
imp 380 6636
imp 6637 89
imp 6638 89
imp 338 6639
imp 6640 89
imp 6641 89
all 6642
imp 6643 89
spec 390 113 1166
spec 6644 5 6645
= 169 610
imp 6647 89
all 6648
imp 6649 89
imp 822 433
imp 6650 6651
all 6652
all 6653
imp 6654 89
imp 906 6655
imp 6656 89
imp 6657 89
all 6658
imp 6659 89
imp 6660 89
all 6661
imp 6662 89
imp 789 741
imp 773 6664
all 6665
all 6666
imp 6667 89
all 6668
= 8 244
imp 6670 89
all 6671
imp 6672 89
imp 6673 377
imp 338 6674
all 6675
+ 603 1
= 6677 5
imp 6678 89
all 6679
imp 6680 89
imp 822 741
imp 6650 6682
all 6683
all 6684
imp 6685 89
all 6686
imp 6687 89
imp 6681 6688
imp 6676 6689
imp 338 6690
+ 610 1
= 6692 5
imp 6693 89
all 6694
imp 6695 89
imp 5689 741
imp 602 6697
all 6698
all 6699
imp 6700 89
all 6701
imp 6702 89
imp 6696 6703
imp 380 6704
imp 338 6705
all 6706
+ 780 1
= 6708 5
imp 6709 89
all 6710
imp 6711 89
imp 5802 741
imp 602 6713
all 6714
all 6715
imp 6716 89
all 6717
imp 6718 89
imp 6712 6719
imp 380 6720
imp 338 6721
all 6722
all 6723
spec 754 127 1166
spec 6724 112 6725
spec 6707 17 6726
spec 6691 1 6727
mp 338 6728 1166
mp 6615 6729 1166
= 1755 6616
imp 6731 89
all 6732
imp 6733 89
= 6677 6630
imp 6735 89
all 6736
imp 6737 89
imp 6635 6681
imp 6738 6739
= 6692 17
imp 6741 89
all 6742
imp 6743 89
imp 108 6696
imp 6744 6745
all 6746
+ 127 5
spec 125 127 1166
spec 6747 6748 6749
spec 6740 1 6750
= 6748 6748
spec 6732 5 1166
refl 6748
law 6754
mp 6752 6753 6755
intro 6756
mp 6734 6751 6757
mp 6621 6758 1166
mp 1759 6730 6759
= 169 780
imp 6761 89
all 6762
imp 6763 89
imp 5689 433
imp 6764 6765
all 6766
all 6767
imp 6768 89
imp 1573 6769
imp 6770 89
imp 6771 89
all 6772
imp 6773 89
imp 6774 89
all 6775
imp 6776 89
* 654 112
s 6778
= 653 6779
imp 6780 89
all 6781
imp 6782 89
* 1 6779
+ 6784 127
= 5 6785
imp 6786 89
all 6787
imp 6788 89
imp 6789 89
imp 6783 6790
imp 6791 89
= 127 5394
imp 6793 89
all 6794
imp 6795 89
imp 6796 89
imp 5392 6797
imp 6798 89
= 112 5394
imp 6800 89
all 6801
imp 6802 89
imp 6803 89
imp 5392 6804
imp 6805 89
imp 6799 6806
imp 6650 6807
all 6808
all 6809
imp 6810 89
imp 6792 6811
imp 6812 89
imp 6813 89
all 6814
imp 6673 522
imp 338 6816
all 6817
= 8 603
imp 6819 89
all 6820
imp 6821 89
imp 6822 588
imp 338 6823
all 6824
* 1126 127
s 6826
= 169 6827
imp 6828 89
all 6829
imp 6830 89
* 1 6827
+ 6832 17
= 5 6833
imp 6834 89
all 6835
imp 6836 89
imp 6837 89
imp 6831 6838
imp 6839 89
= 244 612
imp 6841 89
all 6842
imp 6843 89
imp 6844 89
imp 609 6845
imp 6846 89
imp 6847 626
imp 6764 6848
all 6849
all 6850
imp 6851 89
imp 6840 6852
imp 6853 89
imp 6854 89
all 6855
imp 6856 89
imp 373 6857
imp 6825 6858
imp 584 6859
imp 373 474
imp 338 6861
all 6862
= 5 6450
imp 6864 89
all 6865
imp 6866 89
imp 6867 89
imp 6448 6868
imp 6869 89
= 603 782
imp 6871 89
all 6872
imp 6873 89
imp 6874 89
imp 779 6875
imp 6876 89
= 112 782
imp 6878 89
all 6879
imp 6880 89
imp 6881 89
imp 779 6882
imp 6883 89
imp 6877 6884
imp 602 6885
all 6886
all 6887
imp 6888 89
imp 6870 6889
imp 6890 89
imp 6891 89
all 6892
imp 6893 89
imp 470 6894
imp 6863 6895
imp 466 6896
all 6897
spec 642 1 1166
spec 641 5 6899
spec 6898 112 6900
spec 6860 17 6901
mp 334 6902 1166
mp 6818 6903 1166
= 6631 17
imp 6905 89
all 6906
imp 6907 89
= 113 6630
imp 6909 89
all 6910
imp 6911 89
+ 610 127
= 128 6913
imp 6914 89
all 6915
imp 6916 89
+ 6913 1
= 6918 5
imp 6919 89
all 6920
imp 6921 89
imp 6922 726
imp 6917 6923
= 1755 17
imp 6925 89
all 6926
imp 6927 89
imp 108 1759
imp 6928 6929
all 6930
spec 125 17 1166
spec 6931 6616 6932
spec 6924 5 6933
+ 17 244
= 6935 6616
spec 6910 244 1166
+ 1 112
= 113 6938
spec 15 17 1166
spec 6939 244 6940
mp 6936 6937 6941
intro 6942
mp 6912 6934 6943
mp 6908 6944 1166
mp 117 6904 6945
= 169 813
imp 6947 89
all 6948
imp 6949 89
imp 5748 433
imp 6950 6951
all 6952
all 6953
imp 6954 89
imp 1602 6955
imp 6956 89
imp 6957 89
all 6958
imp 6959 89
imp 6960 89
all 6961
imp 6962 89
spec 6961 1 1166
imp 822 6806
imp 6650 6965
all 6966
all 6967
imp 6968 89
imp 6792 6969
imp 6970 89
spec 6772 17 1166
mp 6792 1166 1166
= 244 5152
imp 6974 89
all 6975
imp 6976 89
imp 6977 89
imp 5151 6978
imp 6979 89
= 127 5152
imp 6981 89
all 6982
imp 6983 89
imp 6984 89
imp 5151 6985
imp 6986 89
imp 6980 6987
imp 887 6988
= 244 782
imp 6990 89
all 6991
imp 6992 89
imp 6993 89
imp 779 6994
imp 6995 89
imp 6877 6996
imp 6950 6997
all 6998
spec 6999 5 1166
spec 6989 1 7000
mp 6650 7001 1166
= 7 4982
imp 7003 89
all 7004
imp 7005 89
+ 4987 5
= 1233 7007
imp 7008 89
all 7009
imp 7010 89
imp 7011 89
imp 7006 7012
imp 7013 89
imp 7014 6980
imp 887 7015
imp 5748 6877
imp 6950 7017
all 7018
spec 7019 5 1166
spec 7016 1 7020
mp 6650 7021 1166
mp 822 7022 1166
mp 6799 7002 7023
intro 7024
intro 7025
gen 7026
gen 7027
mp 6968 6973 7028
intro 7029
mp 6971 6972 7030
intro 7031
mp 6774 6964 7032
intro 7033
intro 7034
mp 6810 1166 1166
intro 7036
intro 7037
mp 6812 1166 7038
intro 7039
dne 7040
mp 6810 7035 7041
intro 7042
intro 6973
intro 7044
mp 6812 1166 7045
intro 7046
dne 7047
mp 6792 7043 7048
intro 7049
mp 6813 7050 1166
mp 6963 1166 7051
intro 7052
gen 7053
mp 6815 6946 7054
intro 7055
dne 7056
mp 6777 1166 7057
intro 7058
gen 7059
mp 6669 6760 7060
intro 7061
dne 7062
intro 7063
mp 6621 1166 1166
intro 7065
intro 7066
mp 6623 1166 7067
intro 7068
dne 7069
mp 6621 7064 7070
intro 7071
mp 6615 1166 1166
intro 7073
intro 7074
mp 6623 1166 7075
intro 7076
dne 7077
mp 6615 7072 7078
intro 7079
mp 6624 1166 1166
intro 7081
intro 7082
mp 6626 1166 7083
intro 7084
dne 7085
mp 6624 7080 7086
intro 7087
mp 338 1166 1166
intro 7089
intro 7090
mp 6626 1166 7091
intro 7092
dne 7093
mp 338 7088 7094
intro 7095
mp 6627 7096 1166
mp 6663 1166 7097
intro 7098
gen 7099
mp 6629 6646 7100
intro 7101
dne 7102
gen 7103
gen 7104
gen 7105
gen 7106
mp 806 6612 7107
intro 7108
= 169 127
imp 7110 89
all 7111
imp 7112 89
imp 789 6806
imp 7113 7114
all 7115
all 7116
imp 7117 89
all 7118
imp 7119 89
imp 373 7120
all 7121
spec 7121 5 1166
spec 92 5 1166
mp 4636 7123 7124
intro 7125
= 169 652
imp 7127 89
all 7128
imp 7129 89
imp 7130 7114
all 7131
all 7132
imp 7133 89
all 7134
imp 7135 89
imp 529 7136
imp 7121 7137
all 7138
= 2 17
imp 7140 89
all 7141
imp 7142 89
= 169 0
imp 7144 89
all 7145
imp 7146 89
imp 7147 742
all 7148
all 7149
imp 7150 89
all 7151
imp 7152 89
imp 7143 7153
ind 7121
= 0 426
imp 7156 89
all 7157
imp 7158 89
imp 7159 89
imp 415 7160
imp 7161 89
imp 5401 7162
imp 7147 7163
all 7164
all 7165
spec 7151 0 1166
= 169 17
imp 7168 89
all 7169
imp 7170 89
spec 181 5 1166
imp 97 1185
imp 237 7173
spec 3804 0 3806
spec 7174 5 7175
mp 7147 7176 1166
spec 97 5 1166
mp 7143 7177 7178
mp 7171 7172 7179
intro 7180
dne 7181
intro 7182
intro 7183
gen 7184
gen 7185
mp 7166 7167 7186
intro 7187
intro 7188
mp 7154 7155 7189
mp 373 1166 1166
= 169 654
imp 7192 89
all 7193
imp 7194 89
imp 822 626
imp 7195 7196
all 7197
all 7198
imp 7199 89
all 7200
imp 7201 89
imp 5159 89
all 7203
imp 789 89
all 7205
imp 7206 89
= 813 426
imp 7208 89
all 7209
imp 7210 89
imp 7211 89
imp 415 7212
imp 7213 89
imp 7214 89
all 7215
imp 7216 89
all 7217
spec 443 244 1166
spec 7218 127 7219
spec 7207 5 7220
= 169 1126
imp 7222 89
all 7223
imp 7224 89
imp 5689 6884
imp 7225 7226
all 7227
all 7228
imp 7229 89
all 7230
imp 7231 89
= 169 5699
imp 7233 89
all 7234
imp 7235 89
+ 5704 17
= 5 7237
imp 7238 89
all 7239
imp 7240 89
imp 7241 89
imp 7236 7242
imp 7243 89
imp 6996 6884
imp 773 7245
all 7246
all 7247
imp 7248 89
imp 7244 7249
imp 7250 89
imp 7251 89
all 7252
= 216 244
imp 7254 89
all 7255
imp 7256 89
= 59 603
imp 7258 89
all 7259
imp 7260 89
imp 6673 7261
imp 338 7262
all 7263
* 654 603
s 7265
= 169 7266
imp 7267 89
all 7268
imp 7269 89
* 1 7266
+ 7271 17
= 5 7272
imp 7273 89
all 7274
imp 7275 89
imp 7276 89
imp 7270 7277
imp 7278 89
= 603 815
imp 7280 89
all 7281
imp 7282 89
imp 7283 89
imp 812 7284
imp 7285 89
= 112 815
imp 7287 89
all 7288
imp 7289 89
imp 7290 89
imp 812 7291
imp 7292 89
imp 7286 7293
imp 6650 7294
all 7295
all 7296
imp 7297 89
imp 7279 7298
imp 7299 89
imp 7300 89
all 7301
imp 7302 89
imp 6673 7303
imp 7264 7304
imp 7257 7305
= 216 603
imp 7307 89
all 7308
imp 7309 89
= 59 610
imp 7311 89
all 7312
imp 7313 89
imp 373 7314
imp 338 7315
all 7316
= 5 6131
imp 7318 89
all 7319
imp 7320 89
imp 7321 89
imp 6129 7322
imp 7323 89
= 610 5682
imp 7325 89
all 7326
imp 7327 89
imp 7328 89
imp 5680 7329
imp 7330 89
= 112 5682
imp 7332 89
all 7333
imp 7334 89
imp 7335 89
imp 5680 7336
imp 7337 89
imp 7331 7338
imp 602 7339
all 7340
all 7341
imp 7342 89
imp 7324 7343
imp 7344 89
imp 7345 89
all 7346
imp 7347 89
imp 6822 7348
imp 7317 7349
imp 7310 7350
all 7351
= 780 612
imp 7353 89
all 7354
imp 7355 89
imp 7356 89
imp 609 7357
imp 7358 89
imp 7359 626
imp 602 7360
all 7361
all 7362
imp 7363 89
imp 598 7364
imp 7365 89
imp 7366 89
all 7367
imp 7368 89
imp 373 7369
imp 591 7370
imp 584 7371
all 7372
all 7373
spec 642 5 1166
spec 7374 112 7375
spec 7352 17 7376
spec 7306 1 7377
mp 466 7378 1166
= 8 610
imp 7380 89
all 7381
imp 7382 89
imp 7383 7261
imp 338 7384
spec 7385 1 1166
mp 338 7386 1166
= 128 603
imp 7388 89
all 7389
imp 7390 89
= 25 244
imp 7392 89
all 7393
imp 7394 89
imp 1759 108
imp 7395 7396
spec 124 112 1740
spec 7397 244 7398
mp 470 7399 1166
mp 7391 7400 1166
mp 6822 7387 7401
intro 7402
intro 7403
gen 7404
mp 477 7379 7405
= 6692 127
imp 7407 89
all 7408
imp 7409 89
= 25 780
imp 7411 89
all 7412
imp 7413 89
imp 6712 108
imp 7414 7415
spec 124 603 1740
spec 7416 112 7417
= 8 780
imp 7419 89
all 7420
imp 7421 89
imp 5724 7422
= 8 813
imp 7424 89
all 7425
imp 7426 89
imp 822 7427
all 7428
= 8 1233
imp 7430 89
all 7431
imp 7432 89
imp 6422 7433
all 7434
all 7435
spec 647 603 1166
spec 7436 244 7437
spec 7429 17 7438
spec 7423 1 7439
mp 5159 7440 1166
mp 7383 7418 7441
mp 7410 7442 1166
mp 470 7406 7443
= 169 985
imp 7445 89
all 7446
imp 7447 89
imp 5748 7293
imp 7448 7449
all 7450
all 7451
imp 7452 89
all 7453
imp 7454 89
spec 7453 1 1166
= 5 244
imp 7457 89
= 603 6548
imp 7459 89
all 7460
imp 7461 89
imp 7462 89
imp 6547 7463
imp 7464 89
= 127 6548
imp 7466 89
all 7467
imp 7468 89
imp 7469 89
imp 6547 7470
imp 7471 89
imp 7465 7472
imp 964 7473
= 244 5682
imp 7475 89
all 7476
imp 7477 89
imp 7478 89
imp 5680 7479
imp 7480 89
imp 7331 7481
imp 6764 7482
all 7483
spec 7484 5 1166
spec 7474 1 7485
mp 773 7486 1166
* 232 1233
s 7488
= 7 7489
imp 7490 89
all 7491
imp 7492 89
* 1 7489
+ 7494 5
= 1277 7495
imp 7496 89
all 7497
imp 7498 89
imp 7499 89
imp 7493 7500
imp 7501 89
imp 7502 7465
imp 964 7503
imp 5771 7331
imp 6764 7505
all 7506
spec 7507 5 1166
spec 7504 1 7508
mp 773 7509 1166
mp 5689 7510 1166
mp 6996 7487 7511
intro 7512
= 25 603
imp 7514 89
all 7515
imp 7516 89
imp 1997 89
imp 7518 1185
imp 121 7519
spec 210 5 1166
spec 7520 244 7521
imp 3816 121
spec 361 5 1166
spec 7523 244 7524
mp 7225 7525 1166
mp 7517 7522 7526
mp 7458 7527 1166
mp 773 7513 7528
mp 6884 1166 7529
intro 7530
* 6 780
s 7532
= 169 7533
imp 7534 89
all 7535
imp 7536 89
* 1 7533
+ 7538 17
= 127 7539
imp 7540 89
all 7541
imp 7542 89
imp 7543 89
imp 7537 7544
imp 7545 89
subst 2124 5 244 1166 2156
* 1126 813
s 7548
= 7 7549
imp 7550 89
all 7551
imp 7552 89
* 1 7549
+ 7554 5
= 1233 7555
imp 7556 89
all 7557
imp 7558 89
imp 7559 89
imp 7553 7560
imp 7561 89
* 985 780
s 7563
= 7 7564
imp 7565 89
all 7566
imp 7567 89
* 1 7564
+ 7569 5
= 127 7570
imp 7571 89
all 7572
imp 7573 89
imp 7574 89
imp 7568 7575
imp 7576 89
= 653 7549
imp 7578 89
all 7579
imp 7580 89
+ 7554 127
= 1233 7582
imp 7583 89
all 7584
imp 7585 89
imp 7586 89
imp 7581 7587
imp 7588 89
* 985 1233
s 7590
= 1342 7591
imp 7592 89
all 7593
imp 7594 89
* 1 7591
+ 7596 244
= 1277 7597
imp 7598 89
all 7599
imp 7600 89
imp 7601 89
imp 7595 7602
imp 7603 89
= 7 7591
imp 7605 89
all 7606
imp 7607 89
+ 7596 5
= 1277 7609
imp 7610 89
all 7611
imp 7612 89
imp 7613 89
imp 7608 7614
imp 7615 89
imp 7616 1760
imp 7604 7617
* 919 1277
s 7619
= 169 7620
imp 7621 89
all 7622
imp 7623 89
* 1 7620
+ 7625 17
= 1646 7626
imp 7627 89
all 7628
imp 7629 89
imp 7630 89
imp 7624 7631
imp 7632 89
= 7 7620
imp 7634 89
all 7635
imp 7636 89
+ 7625 5
= 1646 7638
imp 7639 89
all 7640
imp 7641 89
imp 7642 89
imp 7637 7643
imp 7644 89
imp 7645 104
imp 7633 7646
all 7647
* 232 1646
s 7649
= 169 7650
imp 7651 89
all 7652
imp 7653 89
* 1 7650
+ 7655 17
= 1686 7656
imp 7657 89
all 7658
imp 7659 89
imp 7660 89
imp 7654 7661
imp 7662 89
= 7 7650
imp 7664 89
all 7665
imp 7666 89
+ 7655 5
= 1686 7668
imp 7669 89
all 7670
imp 7671 89
imp 7672 89
imp 7667 7673
imp 7674 89
imp 7675 104
imp 7663 7676
all 7677
all 7678
= 5728 246
imp 7680 89
all 7681
imp 7682 89
imp 7683 89
imp 243 7684
imp 7685 89
= 5728 708
imp 7687 89
all 7688
imp 7689 89
imp 7690 89
imp 707 7691
imp 7692 89
imp 7693 104
imp 7686 7694
all 7695
all 7696
all 7697
spec 721 813 1166
spec 7698 780 7699
spec 7679 244 7700
spec 7648 112 7701
spec 7618 1 7702
mp 7589 7703 1166
mp 7562 7704 1166
subst 7577 112 1 7705 1166
intro 7706
* 6 1233
s 7708
= 169 7709
imp 7710 89
all 7711
imp 7712 89
* 1 7709
+ 7714 17
= 1277 7715
imp 7716 89
all 7717
imp 7718 89
imp 7719 89
imp 7713 7720
imp 7721 89
= 1 603
refl 244
law 7724
subst 7723 244 5 7547 7725
subst 7722 5 244 7726 1166
mp 7562 7707 7727
subst 7546 244 5 7547 7728
mp 6884 1166 7729
intro 7730
mp 7458 7531 7731
intro 7732
dne 7733
intro 7734
intro 7735
gen 7736
gen 7737
mp 7229 7456 7738
intro 7739
intro 7740
mp 7248 1166 1166
intro 7742
intro 7743
mp 7250 1166 7744
intro 7745
dne 7746
mp 7248 7741 7747
intro 7748
mp 7244 1166 1166
intro 7750
intro 7751
mp 7250 1166 7752
intro 7753
dne 7754
mp 7244 7749 7755
intro 7756
mp 7251 7757 1166
mp 7455 1166 7758
intro 7759
gen 7760
mp 7253 7444 7761
intro 7762
dne 7763
mp 7232 1166 7764
intro 7765
gen 7766
mp 7204 7221 7767
intro 7768
dne 7769
mp 7202 1166 7770
intro 7771
gen 7772
mp 7119 7191 7773
intro 7774
dne 7775
intro 7776
spec 1739 17 1741
mp 102 7778 1743
mp 529 7779 1166
mp 373 7777 7780
intro 7781
intro 7782
gen 7783
mp 7139 7190 7784
mp 7122 7126 7785
intro 7786
intro 7787
intro 7788
gen 7789
gen 7790
gen 7791
gen 7792
mp 755 7109 7793
intro 7794
+ 561 5
= 7796 244
imp 7797 89
all 7798
imp 7799 89
imp 7800 89
imp 707 7801
imp 7802 89
+ 561 17
= 7804 244
imp 7805 89
all 7806
imp 7807 89
imp 7808 89
imp 243 7809
imp 7810 89
= 233 5699
imp 7812 89
all 7813
imp 7814 89
* 5699 1
+ 7816 112
= 7817 603
imp 7818 89
all 7819
imp 7820 89
imp 7821 89
imp 7815 7822
imp 7823 89
+ 7816 5
= 7825 603
imp 7826 89
all 7827
imp 7828 89
imp 7829 89
imp 5703 7830
imp 7831 89
imp 7832 1997
imp 7824 7833
* 7266 1
+ 7835 17
= 7836 610
imp 7837 89
all 7838
imp 7839 89
imp 7840 89
imp 7270 7841
imp 7842 89
= 7 7266
imp 7844 89
all 7845
imp 7846 89
+ 7835 5
= 7848 610
imp 7849 89
all 7850
imp 7851 89
imp 7852 89
imp 7847 7853
imp 7854 89
imp 7855 104
imp 7843 7856
all 7857
= 678 780
imp 7859 89
all 7860
imp 7861 89
imp 7862 89
imp 677 7863
imp 7864 89
= 397 780
imp 7866 89
all 7867
imp 7868 89
imp 7869 89
imp 395 7870
imp 7871 89
imp 7872 104
imp 7865 7873
all 7874
all 7875
spec 697 127 1166
spec 7876 410 7877
spec 7858 5 7878
spec 7834 1 7879
imp 5712 7832
* 605 1
+ 7882 5
= 7883 610
imp 7884 89
all 7885
imp 7886 89
imp 7887 89
imp 609 7888
imp 7889 89
imp 619 7890
all 7891
= 780 426
imp 7893 89
all 7894
imp 7895 89
imp 7896 89
imp 415 7897
imp 7898 89
= 417 780
imp 7900 89
all 7901
imp 7902 89
imp 7903 89
imp 415 7904
imp 7905 89
imp 7899 7906
all 7907
all 7908
spec 702 127 1166
spec 7909 112 7910
spec 7892 17 7911
spec 7881 5 7912
mp 253 7913 1166
mp 7811 7880 7914
spec 7881 1 7912
mp 715 7916 1166
mp 7803 7915 7917
intro 7918
intro 7919
gen 7920
gen 7921
gen 7922
gen 7923
gen 7924
mp 722 7795 7925
intro 7926
mp 415 1166 1166
intro 7928
intro 7929
mp 432 1166 7930
intro 7931
dne 7932
mp 415 1166 7933
mp 430 1166 1166
intro 7935
intro 7936
mp 432 1166 7937
intro 7938
dne 7939
spec 7806 1 1166
* 239 5
+ 7942 17
= 7943 1
subst 5059 127 426 1166 5245
= 7943 42
= 561 245
spec 66 411 1166
spec 7947 1 7948
refl 417
law 7950
subst 7946 416 425 7949 7951
subst 7944 426 127 7945 7952
mp 418 7941 7953
intro 7954
mp 7808 1166 7955
intro 7956
gen 7957
mp 429 7940 7958
intro 7959
dne 7960
mp 421 7934 7961
intro 7962
intro 7963
gen 7964
gen 7965
gen 7966
gen 7967
mp 703 7927 7968
intro 7969
imp 664 89
all 7971
+ 659 17
= 660 7973
+ 1 127
= 7975 6938
= 127 112
imp 7976 7977
+ 1 244
= 7979 13
= 244 5
imp 7980 7981
all 7982
spec 46 112 1166
spec 7983 17 7984
spec 7978 659 7985
+ 4716 127
= 7987 1
= 603 1
* 654 1
+ 7990 112
+ 4716 112
= 7991 7992
imp 373 1997
imp 121 7994
spec 214 5 1166
spec 7995 1 7996
= 233 654
imp 7998 89
all 7999
imp 8000 89
= 653 1126
imp 8002 89
all 8003
imp 8004 89
+ 892 112
= 8006 603
+ 7990 127
= 8008 603
imp 8009 204
imp 8007 8010
imp 8005 8011
= 1342 985
imp 8013 89
all 8014
imp 8015 89
+ 1127 127
= 8017 610
* 1126 1
+ 8019 244
= 8020 610
imp 8021 204
imp 8018 8022
imp 8016 8023
all 8024
= 1590 919
imp 8026 89
all 8027
imp 8028 89
+ 1242 244
= 8030 780
* 985 1
+ 8032 17
= 8033 780
imp 8034 204
imp 8031 8035
imp 8029 8036
all 8037
all 8038
= 653 1408
imp 8040 89
all 8041
imp 8042 89
+ 1286 112
= 8044 813
* 919 1
+ 8046 17
= 8047 813
imp 8048 204
imp 8045 8049
imp 8043 8050
all 8051
all 8052
all 8053
= 660 1233
= 663 1233
imp 8056 204
imp 8055 8057
imp 658 8058
all 8059
all 8060
all 8061
all 8062
spec 672 244 1166
spec 8063 127 8064
spec 8054 17 8065
spec 8039 112 8066
spec 8025 1 8067
spec 8012 5 8068
mp 8001 8069 1166
mp 664 8070 1166
mp 661 8071 1166
mp 108 7997 8072
= 1342 1126
imp 8074 89
all 8075
imp 8076 89
= 7987 603
= 7991 603
imp 8079 373
imp 8078 8080
imp 8077 8081
= 1590 985
imp 8083 89
all 8084
imp 8085 89
+ 1127 244
= 8087 610
+ 8019 127
= 8089 610
imp 8090 204
imp 8088 8091
imp 8086 8092
all 8093
= 5186 919
imp 8095 89
all 8096
imp 8097 89
+ 1242 603
= 8099 780
imp 8100 8035
imp 8098 8101
all 8102
all 8103
spec 8054 112 8065
spec 8104 17 8105
spec 8094 5 8106
spec 8082 1 8107
mp 658 8108 1166
mp 661 8109 1166
mp 664 8110 1166
mp 204 8073 8111
subst 2124 5 1 8112 2156
subst 1998 1 5 8113 2002
refl 7973
law 8115
subst 7993 5 1 8114 8116
= 1 8006
refl 663
law 8119
subst 8118 663 244 1166 8120
subst 7989 663 7973 8117 8121
subst 7988 244 7973 8122 1166
mp 7974 7986 8123
mp 2059 1166 8124
intro 8125
gen 8126
mp 7972 1166 8127
intro 8128
dne 8129
mp 37 1166 8130
intro 8131
gen 8132
mp 681 1166 8133
intro 8134
dne 8135
intro 8136
mp 689 1166 1166
intro 8138
intro 8139
mp 691 1166 8140
intro 8141
dne 8142
mp 689 8137 8143
intro 8144
mp 395 1166 1166
intro 8146
intro 8147
mp 691 1166 8148
intro 8149
dne 8150
mp 395 8145 8151
intro 8152
mp 692 8153 1166
intro 8154
mp 682 1166 1166
intro 8156
intro 8157
mp 684 1166 8158
intro 8159
dne 8160
mp 682 8155 8161
intro 8162
mp 677 1166 1166
intro 8164
intro 8165
mp 684 1166 8166
intro 8167
dne 8168
mp 677 8163 8169
intro 8170
mp 685 8171 1166
intro 8172
intro 8173
gen 8174
gen 8175
gen 8176
gen 8177
mp 698 7970 8178
intro 8179
s 7987
+ 8181 1
= 8182 7987
imp 8183 89
all 8184
imp 8185 89
spec 181 660 1166
+ 8006 1
= 8188 7987
imp 8189 89
all 8190
imp 8191 89
= 8182 8006
imp 8193 89
all 8194
imp 8195 89
+ 4877 244
s 8197
+ 8198 1
* 1126 17
+ 8200 127
= 8199 8201
imp 8202 89
all 8203
imp 8204 89
+ 8201 1
= 8206 5
imp 8207 89
all 8208
imp 8209 89
= 8199 5
imp 8211 89
all 8212
imp 8213 89
imp 8210 8214
imp 8205 8215
+ 5191 603
s 8217
+ 8218 1
= 8219 17
imp 8220 89
all 8221
imp 8222 89
= 8219 5
imp 8224 89
all 8225
imp 8226 89
imp 108 8227
imp 8223 8228
all 8229
s 660
spec 125 8231 1166
spec 8230 663 8232
spec 8216 660 8233
+ 4716 654
+ 8235 1
= 8236 8006
imp 8237 89
all 8238
imp 8239 89
= 8182 8235
imp 8241 89
all 8242
imp 8243 89
+ 4877 1126
= 8199 8245
imp 8246 89
all 8247
imp 8248 89
+ 8245 1
= 8250 5
imp 8251 89
all 8252
imp 8253 89
imp 8254 8214
imp 8249 8255
+ 659 652
spec 8230 8257 8232
spec 8256 663 8258
+ 4716 652
+ 8260 1
= 8261 8235
imp 8262 89
all 8263
imp 8264 89
= 8182 8260
imp 8266 89
all 8267
imp 8268 89
+ 4877 654
= 8199 8270
imp 8271 89
all 8272
imp 8273 89
+ 8270 1
= 8275 5
imp 8276 89
all 8277
imp 8278 89
imp 8279 8214
imp 8274 8280
+ 659 232
spec 8230 8282 8232
spec 8281 8257 8283
= 8231 8282
= 8181 1
imp 8286 8214
spec 110 8231 1166
spec 8287 8282 8288
= 1 8260
addS 659 112
law 8291
refl 8282
law 8293
subst 8290 8282 8231 8292 8294
mp 8285 8289 8295
mp 8269 8284 8296
+ 4716 1
= 8298 4716
imp 8299 89
all 8300
imp 8301 89
+ 4877 1
= 8303 4877
imp 8304 89
all 8305
imp 8306 89
+ 4877 5
= 8275 8308
imp 8309 89
all 8310
imp 8311 89
imp 1482 8312
imp 8307 8313
+ 5191 1
= 8315 5191
imp 8316 89
all 8317
imp 8318 89
+ 5191 17
+ 8320 1
+ 5191 5
= 8321 8322
imp 8323 89
all 8324
imp 8325 89
imp 108 8326
imp 8319 8327
all 8328
+ 5214 1
= 8330 112
imp 8331 89
all 8332
imp 8333 89
+ 5214 17
+ 8335 1
= 8336 135
imp 8337 89
all 8338
imp 8339 89
imp 108 8340
imp 8334 8341
all 8342
all 8343
spec 144 659 1166
spec 8344 659 8345
spec 8329 232 8346
spec 8314 652 8347
spec 92 659 1166
mp 8302 8348 8349
mp 658 8350 1166
mp 8265 8297 8351
mp 8244 8259 8352
+ 892 1
= 8354 8006
imp 8355 89
all 8356
imp 8357 89
= 8236 892
imp 8359 89
all 8360
imp 8361 89
= 8250 8200
imp 8363 89
all 8364
imp 8365 89
+ 8200 1
= 8367 5
imp 8368 89
all 8369
imp 8370 89
imp 8371 8254
imp 8366 8372
+ 5191 985
+ 8374 1
= 8375 17
imp 8376 89
all 8377
imp 8378 89
= 8375 5
imp 8380 89
all 8381
imp 8382 89
imp 108 8383
imp 8379 8384
all 8385
spec 125 8257 1166
spec 8386 662 8387
spec 8373 663 8388
* 654 168
+ 8390 1
= 8391 892
imp 8392 89
all 8393
imp 8394 89
= 8236 8390
imp 8396 89
all 8397
imp 8398 89
* 1126 232
= 8250 8400
imp 8401 89
all 8402
imp 8403 89
+ 8400 1
= 8405 5
imp 8406 89
all 8407
imp 8408 89
imp 8409 8254
imp 8404 8410
* 652 6
spec 8386 8412 8387
spec 8411 662 8413
= 8257 8412
= 8235 1
imp 8416 8254
spec 110 8257 1166
spec 8417 8412 8418
= 1 8390
mulS 652 5
law 8421
refl 8412
law 8423
subst 8420 8412 8257 8422 8424
mp 8415 8419 8425
mp 8399 8414 8426
= 1342 654
imp 8428 89
all 8429
imp 8430 89
= 8405 1127
imp 8432 89
all 8433
imp 8434 89
imp 1185 8435
imp 5185 8436
* 985 17
+ 8438 1
= 8439 1242
imp 8440 89
all 8441
imp 8442 89
imp 108 8443
imp 5190 8444
all 8445
= 5209 112
imp 8447 89
all 8448
imp 8449 89
* 919 17
+ 8451 1
= 8452 148
imp 8453 89
all 8454
imp 8455 89
imp 108 8456
imp 8450 8457
all 8458
all 8459
spec 157 652 1166
spec 8460 652 8461
spec 8446 6 8462
spec 8437 1 8463
spec 92 652 1166
mp 8431 8464 8465
mp 186 8466 1166
mp 8395 8427 8467
mp 8362 8389 8468
= 663 663
spec 8356 17 1166
mp 8470 8471 8120
intro 8472
mp 8358 8469 8473
mp 8240 8353 8474
mp 8196 8234 8475
= 663 660
= 8006 1
imp 8478 8210
spec 110 663 1166
spec 8479 660 8480
= 1 7987
refl 660
law 8483
subst 8482 660 244 1166 8484
subst 8478 244 660 8485 1166
mp 8477 8481 8486
mp 8192 8476 8487
mp 8186 8187 8488
intro 8489
mp 186 8490 6402
intro 8491
dne 8492
intro 8493
intro 8494
intro 8495
gen 8496
gen 8497
gen 8498
gen 8499
gen 8500
gen 8501
mp 673 8180 8502
intro 8503
imp 1998 89
spec 210 1 1166
spec 209 5 8506
imp 381 373
spec 206 5 1166
spec 8508 1 8509
mp 200 8510 1166
mp 204 8507 8511
imp 1997 121
spec 110 5 1166
spec 8513 1 8514
subst 1998 1 5 1166 2002
mp 104 8515 8516
mp 108 1166 8517
intro 8518
mp 8505 8512 8519
intro 8520
gen 8521
gen 8522
mp 651 8504 8523
intro 8524
+ 5 425
= 8526 127
spec 7393 425 1166
* 5 239
+ 17 8529
= 8530 1
spec 3036 425 3037
subst 8531 426 127 7945 8532
mp 8527 8528 8533
intro 8534
mp 7395 1166 8535
intro 8536
gen 8537
mp 429 7940 8538
intro 8539
dne 8540
intro 8541
gen 8542
gen 8543
gen 8544
gen 8545
mp 648 8525 8546
intro 8547
= 7 127
imp 8549 89
all 8550
imp 8551 89
* 6227 1
* 5699 17
s 8554
= 8553 8555
imp 8556 89
all 8557
imp 8558 89
imp 8552 8559
all 8560
imp 8561 89
all 8562
imp 204 474
imp 338 8564
all 8565
* 6 603
s 8567
* 8568 1
* 4842 17
s 8570
= 8569 8571
imp 8572 89
all 8573
imp 8574 89
imp 529 8575
all 8576
imp 8577 89
all 8578
imp 8579 89
imp 8566 8580
imp 466 8581
spec 546 17 1166
spec 8582 5 8583
mp 584 8584 1166
mp 591 8585 1166
+ 5704 112
= 5 8587
imp 8588 89
all 8589
imp 8590 89
imp 8591 89
imp 7815 8592
imp 8593 89
imp 789 6884
imp 773 8595
all 8596
all 8597
imp 8598 89
imp 8594 8599
imp 8600 89
imp 8601 89
all 8602
imp 8603 89
s 7942
* 238 244
+ 8606 17
* 8605 8607
+ 244 8608
= 8609 246
imp 8610 89
all 8611
imp 8612 89
imp 8613 89
imp 243 8614
imp 8615 89
* 7266 112
s 8617
* 7265 610
+ 8619 127
* 8618 8620
+ 610 8621
= 8622 612
imp 8623 89
all 8624
imp 8625 89
imp 8626 89
imp 609 8627
imp 8628 89
imp 619 8629
imp 602 8630
all 8631
all 8632
imp 8633 89
imp 8616 8634
imp 8635 89
s 416
* 410 127
+ 8638 5
* 8637 8639
+ 127 8640
spec 8602 8641 1166
= 25 238
imp 8643 89
all 8644
imp 8645 89
spec 3817 410 3818
= 128 238
imp 8648 89
all 8649
imp 8650 89
= 25 127
imp 8652 89
all 8653
imp 8654 89
= 113 244
imp 8656 89
all 8657
imp 8658 89
imp 1759 121
imp 8659 8660
= 128 17
imp 8662 89
all 8663
imp 8664 89
imp 108 726
imp 8665 8666
all 8667
spec 125 5 1166
spec 8668 112 8669
spec 8661 410 8670
mp 8655 8671 1166
+ 5582 1
= 8673 238
imp 8674 89
all 8675
imp 8676 89
= 128 5582
imp 8678 89
all 8679
imp 8680 89
* 51 244
= 1755 8682
imp 8683 89
all 8684
imp 8685 89
+ 8682 1
= 8687 5
imp 8688 89
all 8689
imp 8690 89
imp 8691 1759
imp 8686 8692
= 6677 17
imp 8694 89
all 8695
imp 8696 89
imp 108 6681
imp 8697 8698
all 8699
spec 125 112 1166
spec 8700 2242 8701
spec 8693 410 8702
= 112 2242
imp 1760 1759
spec 110 112 1166
spec 8705 2242 8706
= 1 5582
spec 56 112 1166
refl 2242
law 8710
subst 8708 2242 112 8709 8711
mp 8704 8707 8712
mp 8681 8703 8713
= 128 127
imp 8715 89
all 8716
imp 8717 89
= 216 232
imp 8719 89
all 8720
imp 8721 89
= 216 652
imp 8723 89
all 8724
imp 8725 89
= 8687 659
imp 8727 89
all 8728
imp 8729 89
imp 1759 8730
imp 8726 8731
= 216 654
imp 8733 89
all 8734
imp 8735 89
+ 2213 1
= 8737 892
imp 8738 89
all 8739
imp 8740 89
imp 108 8741
imp 8736 8742
all 8743
= 8737 148
imp 8745 89
all 8746
imp 8747 89
imp 108 8748
imp 584 8749
all 8750
all 8751
spec 157 51 1166
spec 8752 168 8753
spec 8744 112 8754
spec 8732 112 8755
spec 329 17 1166
mp 8722 8756 8757
spec 92 112 1166
mp 8718 8758 8759
mp 8677 8714 8760
mp 8651 8672 8761
mp 8646 8647 8762
mp 243 1166 8763
* 1 8639
+ 8765 127
* 8766 411
+ 8767 5
= 8641 8768
spec 8611 8766 1166
s 561
* 8771 8607
+ 244 8772
* 1 8607
+ 8774 244
* 8775 239
+ 8776 17
= 8773 8777
s 7816
* 5698 603
+ 8780 5
* 8779 8781
+ 603 8782
* 1 8781
+ 8784 603
* 8785 5699
+ 8786 5
= 8783 8787
all 8788
s 7835
* 7265 17
+ 8791 5
* 8790 8792
+ 17 8793
* 1 8792
+ 8795 17
* 8796 7266
+ 8797 5
= 8794 8798
all 8799
all 8800
spec 559 410 1166
spec 8801 127 8802
spec 8789 5 8803
spec 8778 1 8804
mp 8769 8770 8805
intro 8806
mp 8613 8764 8807
intro 8808
mp 8616 1166 8809
= 7882 8621
imp 8811 89
all 8812
imp 8813 89
* 6125 1
= 8815 5
imp 8816 89
all 8817
imp 8818 89
+ 780 5
= 8820 6131
imp 8821 89
all 8822
imp 8823 89
imp 8824 89
imp 6129 8825
imp 8826 89
imp 8819 8827
imp 6138 8828
+ 8780 112
* 8555 8830
= 169 6431
imp 8832 89
all 8833
imp 8834 89
+ 6436 17
= 813 8836
imp 8837 89
all 8838
imp 8839 89
imp 8840 89
imp 8835 8841
imp 8842 89
* 6431 1
= 8844 5
imp 8845 89
all 8846
imp 8847 89
+ 813 5
= 8849 8836
imp 8850 89
all 8851
imp 8852 89
imp 8853 89
imp 8835 8854
imp 8855 89
imp 8848 8856
imp 8843 8857
all 8858
* 4982 1
= 8860 5
imp 8861 89
all 8862
imp 8863 89
+ 1233 5
= 8865 4988
imp 8866 89
all 8867
imp 8868 89
imp 8869 89
imp 4986 8870
imp 8871 89
imp 8864 8872
imp 4995 8873
all 8874
all 8875
= 1277 246
imp 8877 89
all 8878
imp 8879 89
imp 8880 89
imp 243 8881
imp 8882 89
+ 1277 5
= 8884 246
imp 8885 89
all 8886
imp 8887 89
imp 8888 89
imp 243 8889
imp 8890 89
imp 565 8891
imp 8883 8892
all 8893
all 8894
all 8895
spec 579 603 1166
spec 8896 244 8897
spec 8876 5 8898
spec 8859 1 8899
spec 8829 8831 8900
mp 619 8901 1166
= 7882 8618
imp 8903 89
all 8904
imp 8905 89
* 1126 610
s 8907
* 8908 127
s 8909
= 8815 8910
imp 8911 89
all 8912
imp 8913 89
* 8910 5
= 8815 8915
imp 8916 89
all 8917
imp 8918 89
imp 8914 8919
= 8844 17
imp 8921 89
all 8922
imp 8923 89
= 8844 69
imp 8925 89
all 8926
imp 8927 89
imp 8924 8928
all 8929
spec 358 6227 1166
spec 8930 8555 8931
spec 8920 8830 8932
= 7 603
imp 8934 89
all 8935
imp 8936 89
* 6 610
s 8938
* 8939 1
= 8940 8910
imp 8941 89
all 8942
imp 8943 89
imp 8937 8944
spec 8945 5 1166
mp 602 8946 1166
mp 8906 8933 8947
mp 8814 8902 8948
intro 8949
intro 8950
gen 8951
gen 8952
mp 8633 8810 8953
intro 8954
mp 8636 8642 8955
intro 8956
mp 8604 1166 8957
intro 8958
gen 8959
mp 8563 8586 8960
intro 8961
dne 8962
intro 8963
intro 8964
intro 8965
gen 8966
gen 8967
gen 8968
gen 8969
mp 643 8548 8970
intro 8971
mp 243 1166 1166
intro 8973
intro 8974
mp 252 1166 8975
intro 8976
dne 8977
mp 243 1166 8978
mp 250 1166 1166
intro 8980
intro 8981
mp 252 1166 8982
intro 8983
dne 8984
+ 603 17
= 8986 8587
imp 8987 89
all 8988
imp 8989 89
= 7816 17
imp 8991 89
all 8992
+ 610 112
+ 7271 127
= 8994 8995
imp 8996 89
all 8997
imp 8998 89
* 8 5699
+ 9000 112
= 8986 9001
spec 8997 8 1166
* 18 7266
+ 9004 127
= 6938 9005
* 5 5699
+ 9007 112
= 1 610
refl 603
law 9010
subst 9009 603 9008 1166 9011
* 17 7266
+ 9013 127
+ 9014 1
= 9015 9005
* 7266 5
= 1 9017
refl 7816
law 9019
subst 9018 7816 17 1166 9020
subst 1779 17 7816 9021 1895
+ 9014 9017
= 9023 1
* 127 244
* 1 9025
* 1 244
* 5 9025
* 5 244
+ 9029 112
+ 9028 9030
+ 5 9031
+ 9027 9032
+ 9026 9033
+ 1 9034
= 1 9005
= 9005 1
+ 9028 9029
+ 5 9038
+ 9027 9039
+ 9026 9040
+ 1 9041
+ 9042 112
* 244 603
* 5 9044
* 5 603
* 17 9044
* 17 603
+ 9047 9048
+ 17 9049
+ 9046 9050
+ 9045 9051
+ 5 9052
+ 9053 127
= 9054 1
+ 9041 112
+ 1 9056
+ 9052 127
+ 5 9058
= 9059 8
= 9058 1
+ 9040 112
+ 9026 9062
+ 9051 127
+ 9045 9064
+ 9045 1
= 9065 9066
= 9064 1
+ 9039 112
+ 9027 9069
+ 9050 127
+ 9046 9071
+ 9046 1
= 9072 9073
= 9071 1
+ 9038 112
+ 5 9076
+ 9049 127
+ 17 9078
= 9079 25
+ 9049 1
+ 9048 1
+ 9047 9082
= 9081 9083
* 603 610
* 112 9085
+ 9086 5
+ 9087 1
+ 9086 8
= 9088 9089
all 9090
spec 23 9028 1166
spec 9091 9029 9092
spec 9084 112 9093
refl 9077
law 9095
subst 9080 9076 9031 9094 9096
+ 9050 1
+ 17 9081
= 9098 9099
spec 3111 9038 3112
spec 9100 112 9101
subst 9075 9077 9032 9097 9102
refl 9070
law 9104
subst 9074 9069 9032 9103 9105
+ 9051 1
+ 9046 9098
= 9107 9108
* 17 610
+ 9110 5
+ 9111 1
+ 9110 8
= 9112 9113
all 9114
spec 23 9027 1166
spec 9115 9039 9116
spec 9109 112 9117
subst 9068 9070 9033 9106 9118
refl 9063
law 9120
subst 9067 9062 9033 9119 9121
+ 9052 1
+ 9045 9107
= 9123 9124
* 17 9085
+ 9126 5
+ 9127 1
+ 9126 8
= 9128 9129
all 9130
spec 23 9026 1166
spec 9131 9040 9132
spec 9125 112 9133
subst 9061 9063 9034 9122 9134
refl 9057
law 9136
subst 9060 9056 9034 9135 9137
+ 9053 1
+ 5 9123
= 9139 9140
spec 23 1 1166
spec 22 9041 9142
spec 9141 112 9143
subst 9055 9057 9035 9138 9144
= 9005 7975
= 9004 1
+ 9025 244
+ 51 9148
* 13 9149
+ 5 17
+ 9044 603
+ 51 9152
* 9151 9153
= 9154 1
+ 9026 9027
+ 1 9156
+ 9157 9039
+ 9045 9046
+ 5 9159
+ 9160 9050
= 9161 1
+ 9156 9039
+ 1 9163
+ 9159 9050
+ 5 9165
= 9166 8
+ 9159 1
+ 9045 9073
= 9168 9169
spec 9131 9027 9132
spec 9170 9039 9171
refl 9164
law 9173
subst 9167 9163 9041 9172 9174
+ 9160 1
+ 5 9168
= 9176 9177
spec 22 9156 9142
spec 9178 9039 9179
subst 9162 9164 9042 9175 9180
* 1 9149
* 5 9149
+ 9182 9183
* 5 9153
* 17 9153
+ 9185 9186
= 9187 1
+ 9157 9183
+ 9160 9186
= 9190 9176
= 9186 1
* 5 9148
+ 4568 9193
* 17 9152
+ 4578 9195
= 9196 1
+ 5 9193
+ 17 9195
= 9199 25
+ 9044 1
* 17 9201
+ 9047 70
= 9202 9203
* 112 8
+ 148 347
= 9205 9206
all 9207
spec 74 5 1166
spec 9208 9025 9209
spec 9204 244 9210
refl 9198
law 9212
subst 9200 9193 9038 9211 9213
+ 1 9195
= 9196 9215
spec 53 5 1166
refl 9194
law 9218
subst 9216 4568 5 9217 9219
subst 9197 9198 9039 9214 9220
* 17 216
+ 4578 70
= 9222 9223
spec 9208 51 9209
spec 9224 9148 9225
subst 9192 9194 9039 9221 9226
refl 9189
law 9228
subst 9191 9183 9039 9227 9229
+ 1 9186
= 9187 9231
= 9185 1
* 1 9148
+ 52 9234
* 5 9152
+ 4568 9236
= 9237 1
+ 1 9234
+ 5 9236
= 9240 8
* 5 9201
+ 9045 59
= 9242 9243
spec 74 1 1166
spec 73 9025 9245
spec 9244 244 9246
refl 9239
law 9248
subst 9241 9234 9156 9247 9249
+ 1 9236
= 9237 9251
refl 9235
law 9253
subst 9252 52 1 4596 9254
subst 9238 9239 9157 9250 9255
* 5 216
+ 4568 59
= 9257 9258
spec 73 51 9245
spec 9259 9148 9260
subst 9233 9235 9157 9256 9261
refl 9184
law 9263
subst 9232 9182 9157 9262 9264
subst 9188 9189 9158 9230 9265
* 9151 1
+ 59 70
= 9267 9268
spec 80 1 1166
spec 79 5 9270
spec 9269 9149 9271
subst 9155 9184 9158 9266 9272
subst 9155 9158 9042 9181 9273
* 13 5699
* 9151 7266
= 9276 9267
= 7266 1
+ 9148 51
+ 9152 51
= 9280 1
+ 51 244
+ 9025 9282
+ 9044 216
+ 51 9201
= 9284 9285
+ 9085 8
+ 9085 1
+ 5 9288
= 9287 9289
all 9290
spec 34 9025 1166
spec 9291 51 9292
spec 9286 244 9293
+ 244 51
+ 9025 9295
+ 603 51
+ 9044 9297
= 9298 9201
+ 1 603
= 6677 9300
spec 15 244 1166
spec 9301 51 9302
refl 9296
law 9304
subst 9299 9295 9282 9303 9305
+ 9152 1
+ 9044 6677
= 9307 9308
+ 9085 5
+ 9310 1
= 9311 9287
all 9312
spec 23 9025 1166
spec 9313 244 9314
spec 9309 51 9315
subst 9281 9296 9283 9306 9316
subst 9281 9283 9149 9294 9317
s 9148
= 1 9280
+ 9148 0
s 9321
+ 9152 0
s 9323
= 9324 193
add0 9148
law 9326
refl 9322
law 9328
subst 9325 9321 9148 9327 9329
addS 9148 0
law 9331
subst 9281 9322 9319 9330 9332
refl 9279
law 9334
subst 9320 9279 9319 9333 9335
= 7266 193
= 7265 1
+ 51 127
* 9339 244
* 9282 603
= 9341 1
+ 244 9025
spec 9301 9025 9302
+ 8682 9025
* 51 603
+ 9346 9044
+ 1 9044
= 9347 9348
spec 56 244 1166
refl 9345
law 9351
subst 9349 8682 244 9350 9352
* 9282 1
* 244 1
+ 55 9355
= 9354 9356
spec 3636 127 3637
spec 9357 244 9358
subst 9342 9345 9343 9353 9359
subst 9342 9343 9148 9344 9360
* 1 603
= 7265 9362
= 654 1
+ 127 51
= 1755 7979
spec 15 127 1166
spec 9366 51 9367
= 1 9295
= 9295 1
+ 127 0
s 9371
+ 244 0
s 9373
= 9374 193
add0 127
law 9376
refl 9372
law 9378
subst 9375 9371 127 9377 9379
addS 127 0
law 9381
subst 9370 9372 652 9380 9382
refl 9365
law 9384
subst 9369 9365 652 9383 9385
subst 9364 9365 9339 9368 9386
refl 5698
law 9388
subst 9363 652 9339 9387 9389
subst 9338 9340 9148 9361 9390
refl 5699
law 9392
subst 9337 5698 9148 9391 9393
subst 9278 9319 9279 9336 9394
subst 9278 9279 9149 9318 9395
refl 9275
law 9397
subst 9277 5699 9149 9396 9398
= 9004 7271
spec 3036 1 3037
refl 9000
law 9402
subst 9400 8 13 9401 9403
subst 9147 9275 9150 9399 9404
subst 9147 9150 9042 9274 9405
refl 9001
law 9407
subst 9146 9000 9042 9406 9408
subst 9037 9043 9035 9145 9409
subst 9036 9001 9035 9410 9408
+ 9032 9157
+ 9048 127
+ 9047 9413
+ 17 9414
+ 9415 9160
= 9416 1
+ 9027 9031
+ 9026 9418
+ 1 9419
+ 5 9420
+ 9046 9414
+ 9045 9422
+ 5 9423
+ 17 9424
= 9425 1
+ 5 9419
+ 1 9427
+ 17 9423
+ 5 9429
= 9430 8
= 9429 1
+ 5 9418
+ 9026 9433
+ 17 9422
+ 9045 9435
= 9436 9066
+ 17 9073
+ 9046 25
= 9438 9439
spec 2524 9027 2525
spec 9440 9031 9441
refl 9434
law 9443
subst 9437 9433 9033 9442 9444
+ 17 9066
+ 9045 25
= 9446 9447
spec 2524 9026 2525
spec 9448 9418 9449
subst 9432 9434 9034 9445 9450
refl 9428
law 9452
subst 9431 9427 9034 9451 9453
spec 2524 1 2525
spec 32 9419 9455
subst 9426 9428 9035 9454 9456
+ 9031 9157
+ 5 9458
+ 9414 9160
+ 17 9460
= 9461 25
= 9460 1
+ 9027 9030
+ 9026 9464
+ 1 9465
+ 9028 9466
+ 9046 9413
+ 9045 9468
+ 5 9469
+ 9047 9470
= 9471 1
+ 9028 9465
+ 1 9473
+ 9047 9469
+ 5 9475
= 9476 8
= 9475 1
+ 9028 9464
+ 9026 9479
+ 9047 9468
+ 9045 9481
= 9482 9066
+ 9047 9073
+ 9047 1
+ 9046 9485
= 9484 9486
+ 9086 1
+ 5 9488
= 9089 9489
all 9490
spec 34 9028 1166
spec 9491 9027 9492
spec 9487 9030 9493
refl 9480
law 9495
subst 9483 9479 9418 9494 9496
+ 9047 9066
+ 9045 9485
= 9498 9499
spec 9491 9026 9492
spec 9500 9464 9501
subst 9478 9480 9419 9497 9502
refl 9474
law 9504
subst 9477 9473 9419 9503 9505
+ 9047 8
+ 5 9485
= 9507 9508
spec 9491 1 9492
spec 9509 9465 9510
subst 9472 9474 9420 9506 9511
+ 9030 9157
+ 9028 9513
+ 9413 9160
+ 9047 9515
= 9516 9485
= 9515 1
+ 9027 112
+ 9026 9519
+ 1 9520
+ 9029 9521
+ 9046 127
+ 9045 9523
+ 5 9524
+ 9048 9525
= 9526 1
+ 9029 9520
+ 1 9528
+ 9048 9524
+ 5 9530
= 9531 8
= 9530 1
+ 9029 9519
+ 9026 9534
+ 9048 9523
+ 9045 9536
= 9537 9066
+ 9048 9073
+ 9046 9082
= 9539 9540
* 112 610
+ 9542 8
+ 9542 1
+ 5 9544
= 9543 9545
all 9546
spec 34 9029 1166
spec 9547 9027 9548
spec 9541 112 9549
refl 9535
law 9551
subst 9538 9534 9464 9550 9552
+ 9048 9066
+ 9045 9082
= 9554 9555
spec 9547 9026 9548
spec 9556 9519 9557
subst 9533 9535 9465 9553 9558
refl 9529
law 9560
subst 9532 9528 9465 9559 9561
+ 9048 8
+ 5 9082
= 9563 9564
spec 9547 1 9548
spec 9565 9520 9566
subst 9527 9529 9466 9562 9567
+ 112 9157
+ 9029 9569
+ 127 9160
+ 9048 9571
= 9572 9082
= 9571 1
+ 112 9156
+ 1 9575
+ 127 9159
+ 5 9577
= 9578 8
= 9577 1
+ 112 9027
+ 9026 9581
+ 127 9046
+ 9045 9583
= 9584 9066
= 128 7975
spec 15 112 1166
spec 9586 9027 9587
refl 9582
law 9589
subst 9585 9581 9519 9588 9590
+ 127 9066
+ 9045 128
= 9592 9593
+ 244 8
+ 5 1755
= 9595 9596
all 9597
spec 34 112 1166
spec 9598 9026 9599
spec 9594 9027 9600
subst 9580 9582 9520 9591 9601
refl 9576
law 9603
subst 9579 9575 9520 9602 9604
+ 127 8
+ 5 128
= 9606 9607
spec 9598 1 9599
spec 9608 9156 9609
subst 9574 9576 9521 9605 9610
refl 9570
law 9612
subst 9573 9569 9521 9611 9613
+ 9413 1
+ 9048 128
= 9615 9616
+ 9542 5
+ 9618 1
= 9619 9543
all 9620
spec 23 9029 1166
spec 9621 112 9622
spec 9617 9157 9623
subst 9518 9570 9522 9614 9624
subst 9518 9522 9466 9568 9625
refl 9514
law 9627
subst 9517 9513 9466 9626 9628
+ 9414 1
+ 9047 9615
= 9630 9631
spec 9091 9030 9092
spec 9632 9157 9633
subst 9463 9514 9467 9629 9634
subst 9463 9467 9420 9512 9635
refl 9459
law 9637
subst 9462 9458 9420 9636 9638
+ 9415 1
+ 17 9630
= 9640 9641
spec 3111 9031 3112
spec 9642 9157 9643
subst 9417 9459 9421 9639 9644
subst 9417 9421 9035 9457 9645
+ 9032 7816
+ 9415 9017
= 9648 9640
= 9017 1
* 9149 1
* 9153 5
= 9652 1
* 9148 1
+ 55 9654
* 9152 5
+ 217 9656
= 9657 1
+ 1 9654
+ 5 9656
= 9660 8
= 9656 1
* 9025 1
+ 9663 9355
* 9044 5
* 603 5
+ 9665 9666
= 9667 1
+ 9026 9355
+ 9045 9666
= 9670 9066
* 603 1
= 9672 9362
spec 66 244 1166
spec 9673 1 9674
refl 9669
law 9676
subst 9671 9355 9027 9675 9677
+ 1 9666
= 9667 9679
= 9665 1
* 127 9027
* 244 9046
= 9683 1
* 1 127
* 9685 244
* 9029 1
* 5 9355
= 9687 9688
spec 86 1 1166
spec 85 127 9690
spec 9689 244 9691
* 127 1
* 9693 244
* 244 5
* 9695 603
= 9696 9362
= 9355 9027
spec 66 127 1166
spec 9698 1 9699
refl 9694
law 9701
subst 9697 9693 9685 9700 9702
= 1 9696
* 9695 1
* 244 59
= 9705 9706
* 9666 1
* 603 59
= 9708 9709
all 9710
spec 86 127 1166
spec 9711 1 9712
spec 9707 244 9713
subst 9704 9694 9682 9714 9702
subst 9684 9694 9686 9703 9715
subst 9684 9686 9026 9692 9716
* 127 9355
* 244 9666
= 9719 9355
refl 9718
law 9721
subst 9720 9355 9027 9675 9722
* 9044 1
* 244 9672
= 9724 9725
spec 9711 244 9712
spec 9726 1 9727
subst 9681 9718 9682 9723 9728
subst 9681 9682 9026 9717 9729
refl 9664
law 9731
subst 9680 9663 9026 9730 9732
subst 9668 9669 9156 9678 9733
* 9152 1
+ 9724 9672
= 9735 9736
* 9310 1
* 9085 1
+ 9739 59
= 9738 9740
all 9741
spec 80 9025 1166
spec 9742 244 9743
spec 9737 1 9744
subst 9662 9664 9156 9734 9745
refl 9659
law 9747
subst 9661 9654 9156 9746 9748
+ 1 9656
= 9657 9750
spec 56 1 1166
refl 9655
law 9753
subst 9751 55 1 9752 9754
subst 9658 9659 9157 9749 9755
* 9153 1
+ 55 9735
= 9757 9758
spec 3636 9148 3637
spec 9759 1 9760
subst 9653 9655 9157 9756 9761
= 9017 64
subst 9763 5699 9149 9396 9020
subst 9650 9651 9157 9762 9764
refl 9647
law 9766
subst 9649 7816 9157 9765 9767
+ 1 9017
= 9023 9769
= 9014 1
= 9014 7975
= 9013 1
= 9013 70
refl 9007
law 9775
subst 9774 5699 9149 9396 9776
subst 9773 9183 9039 9227 9777
refl 9008
law 9779
subst 9772 9007 9039 9778 9780
subst 9771 9069 9032 9103 9781
+ 9008 7816
refl 9783
law 9784
subst 9770 9008 9032 9782 9785
subst 9024 9647 9412 9768 9786
subst 9024 9412 9035 9646 9787
subst 9024 9035 9001 9411 9788
subst 9016 7816 17 9022 9789
subst 9006 9008 603 9012 9790
mp 9002 9003 9791
intro 9792
mp 8999 1166 9793
intro 9794
gen 9795
mp 8993 1166 9796
intro 9797
dne 9798
mp 8990 1166 9799
intro 9800
gen 9801
mp 249 8985 9802
intro 9803
dne 9804
mp 570 8979 9805
intro 9806
intro 9807
intro 9808
gen 9809
gen 9810
gen 9811
gen 9812
gen 9813
mp 580 8972 9814
intro 9815
* 127 112
+ 9817 17
* 756 9818
+ 112 9819
= 9820 1
* 5 112
* 1 9822
* 17 112
* 1 9824
* 17 2087
* 1 9826
+ 17 9824
+ 5 9828
+ 9827 9829
+ 9825 9830
+ 9823 9831
+ 64 9832
* 5 9818
+ 9834 112
* 9835 652
+ 9836 17
= 1 9837
= 9837 1
+ 9827 9828
+ 9825 9840
+ 9823 9841
+ 64 9842
+ 9843 5
* 5 17
* 17 127
* 5 9846
* 112 127
* 5 9848
* 127 127
* 112 9850
* 5 9851
+ 112 9848
+ 9852 9853
+ 9849 9854
+ 9847 9855
+ 9845 9856
+ 9857 17
= 9858 1
+ 9842 5
+ 64 9860
+ 9856 17
+ 9845 9862
+ 9845 1
= 9863 9864
= 9862 1
+ 9841 5
+ 9823 9867
+ 9855 17
+ 9847 9869
+ 9847 1
= 9870 9871
= 9869 1
+ 9840 5
+ 9825 9874
+ 9854 17
+ 9849 9876
+ 9849 1
= 9877 9878
= 9876 1
+ 9828 5
+ 9827 9881
+ 9853 17
+ 9852 9883
+ 9852 1
= 9884 9885
= 9883 1
+ 5 9824
+ 17 9888
+ 112 25
+ 17 113
= 9890 9891
all 9608
spec 34 17 1166
spec 9893 5 9894
spec 9892 9824 9895
+ 9824 5
+ 17 9897
+ 9848 17
+ 112 9899
= 9900 113
+ 9848 1
+ 1 9848
= 9902 9903
spec 15 9824 1166
spec 9904 5 9905
refl 9898
law 9907
subst 9901 9897 9888 9906 9908
+ 9853 1
+ 112 9902
= 9910 9911
+ 6748 1
= 9913 9606
all 9914
spec 23 17 1166
spec 9915 9824 9916
spec 9912 5 9917
subst 9887 9898 9889 9909 9918
subst 9887 9889 9829 9896 9919
refl 9882
law 9921
subst 9886 9881 9829 9920 9922
+ 9854 1
+ 9852 9910
= 9924 9925
* 244 244
* 127 9927
* 17 9928
+ 9929 5
+ 9930 1
+ 9929 8
= 9931 9932
all 9933
spec 23 9827 1166
spec 9934 9828 9935
spec 9926 5 9936
subst 9880 9882 9830 9923 9937
refl 9875
law 9939
subst 9879 9874 9830 9938 9940
+ 9855 1
+ 9849 9924
= 9942 9943
* 17 9025
+ 9945 5
+ 9946 1
+ 9945 8
= 9947 9948
all 9949
spec 23 9825 1166
spec 9950 9840 9951
spec 9944 5 9952
subst 9873 9875 9831 9941 9953
refl 9868
law 9955
subst 9872 9867 9831 9954 9956
+ 9856 1
+ 9847 9942
= 9958 9959
* 112 244
* 17 9961
+ 9962 5
+ 9963 1
+ 9962 8
= 9964 9965
all 9966
spec 23 9823 1166
spec 9967 9841 9968
spec 9960 5 9969
subst 9866 9868 9832 9957 9970
refl 9861
law 9972
subst 9865 9860 9832 9971 9973
+ 9857 1
+ 9845 9958
= 9975 9976
+ 9897 1
+ 9824 8
= 9978 9979
all 9980
spec 23 64 1166
spec 9981 9842 9982
spec 9977 5 9983
subst 9859 9861 9833 9974 9984
= 9837 42
= 9836 1
+ 9825 17
+ 64 9988
+ 51 112
* 9989 9990
+ 9849 112
+ 9845 9992
* 9993 9339
= 9994 1
+ 64 9823
+ 9996 9841
+ 9845 9847
+ 9998 1
+ 9845 9871
= 9999 10000
spec 9981 9823 9982
spec 10001 9841 10002
* 64 9990
* 9988 9990
+ 10004 10005
* 9845 9339
* 9992 9339
+ 10007 10008
= 10009 1
+ 9996 10005
+ 9998 10008
= 10012 9999
= 10008 1
+ 9825 9827
+ 10015 9828
+ 9849 9852
+ 10017 1
+ 9849 9885
= 10018 10019
spec 9950 9827 9951
spec 10020 9828 10021
* 9825 9990
* 17 9990
+ 10023 10024
* 9849 9339
* 112 9339
+ 10026 10027
= 10028 1
+ 10015 10024
+ 10017 10027
= 10031 10018
= 10027 1
+ 4578 9824
+ 4617 9848
= 10035 9903
spec 53 17 1166
refl 10034
law 10038
subst 10036 4578 17 10037 10039
* 112 216
+ 4617 347
= 10041 10042
* 127 8
* 127 5
+ 10045 9693
= 10044 10046
all 10047
spec 74 17 1166
spec 10048 51 10049
spec 10043 112 10050
subst 10033 10034 9828 10040 10051
refl 10030
law 10053
subst 10032 10024 9828 10052 10054
+ 1 10027
= 10028 10056
= 10026 1
* 9825 51
* 9825 112
+ 10059 10060
* 9849 51
* 9849 127
+ 10062 10063
= 10064 1
+ 9825 10060
+ 9849 10063
= 10067 9878
= 10063 1
* 9824 112
* 1 10070
* 9848 127
* 5 10072
= 10073 59
* 9848 1
* 112 9693
= 10075 10076
* 10045 1
* 127 59
= 10078 10079
all 10080
spec 86 17 1166
spec 10081 112 10082
spec 10077 112 10083
refl 10071
law 10085
subst 10074 10070 9826 10084 10086
* 9849 1
* 5 10075
= 10088 10089
spec 85 9824 9690
spec 10090 112 10091
subst 10069 10071 9827 10087 10092
refl 10066
law 10094
subst 10068 10060 9827 10093 10095
+ 1 10063
= 10064 10097
spec 53 9825 1166
refl 10061
law 10100
subst 10098 10059 9825 10099 10101
subst 10065 10066 10015 10096 10102
* 9849 216
+ 10062 10088
= 10104 10105
* 9945 8
* 9945 5
* 9945 1
+ 10108 10109
= 10107 10110
all 10111
spec 74 9825 1166
spec 10112 51 10113
spec 10106 112 10114
subst 10058 10061 10015 10103 10115
refl 10025
law 10117
subst 10057 10023 10015 10116 10118
subst 10029 10030 10016 10055 10119
* 9992 1
+ 10088 347
= 10121 10122
* 9946 1
+ 10109 59
= 10124 10125
all 10126
spec 80 9825 1166
spec 10127 17 10128
spec 10123 9990 10129
subst 10014 10025 10016 10120 10130
subst 10014 10016 9841 10022 10131
refl 10011
law 10133
subst 10013 10005 9841 10132 10134
+ 1 10008
= 10009 10136
= 10007 1
* 64 51
* 64 112
+ 10139 10140
* 9845 51
* 9845 127
+ 10142 10143
= 10144 1
+ 64 10140
+ 9845 10143
= 10147 9864
* 9845 1
* 5 70
= 10149 10150
spec 85 5 9690
spec 10151 112 10152
refl 10146
law 10154
subst 10148 10140 9823 10153 10155
+ 1 10143
= 10144 10157
spec 53 64 1166
refl 10141
law 10160
subst 10158 10139 64 10159 10161
subst 10145 10146 9996 10156 10162
* 9845 216
+ 10142 10149
= 10164 10165
* 9824 8
* 9824 5
* 9824 1
+ 10168 10169
= 10167 10170
all 10171
spec 74 64 1166
spec 10172 51 10173
spec 10166 112 10174
subst 10138 10141 9996 10163 10175
refl 10006
law 10177
subst 10137 10004 9996 10176 10178
subst 10010 10011 9997 10135 10179
* 9993 1
+ 10149 10121
= 10181 10182
* 9897 1
+ 10169 59
= 10184 10185
all 10186
spec 80 64 1166
spec 10187 9988 10188
spec 10183 9990 10189
subst 9995 10006 9997 10180 10190
subst 9995 9997 9843 10003 10191
* 9989 232
* 9993 652
= 10194 10181
= 652 1
+ 112 51
spec 9586 51 9587
= 1 9365
= 9365 1
+ 112 0
s 10201
= 9372 193
add0 112
law 10204
refl 10202
law 10206
subst 10203 10201 112 10205 10207
addS 112 0
law 10209
subst 10200 10202 232 10208 10210
refl 10197
law 10212
subst 10199 10197 232 10211 10213
subst 10196 10197 9990 10198 10214
refl 10193
law 10216
subst 10195 232 9990 10215 10217
* 1 652
= 9836 10219
= 9835 1
+ 64 9825
+ 10222 17
+ 9845 9849
+ 10224 1
+ 9845 9878
= 10225 10226
spec 9981 9825 9982
spec 10227 17 10228
= 9835 6938
= 9834 1
* 1 9888
* 5 25
+ 9845 59
= 10233 10234
spec 73 5 9245
spec 10235 9824 10236
= 9834 59
= 9818 1
= 9818 42
= 9693 9685
spec 66 112 1166
spec 10241 17 10242
refl 549
law 10244
subst 10240 455 9824 10243 10245
subst 10239 9897 9888 9906 10246
refl 552
law 10248
subst 10238 549 9888 10247 10249
subst 10231 10232 10222 10237 10250
refl 553
law 10252
subst 10230 552 10222 10251 10253
subst 10221 10223 9989 10229 10254
refl 554
law 10256
subst 10220 553 9989 10255 10257
subst 9987 10193 9991 10218 10258
subst 9987 9991 9843 10192 10259
refl 555
law 10261
subst 9986 554 9843 10260 10262
subst 9839 9844 9833 9985 10263
subst 9838 555 9833 10264 10262
+ 9827 9888
+ 9825 10266
+ 9823 10267
+ 64 10268
+ 17 10269
+ 17 9848
+ 9852 10271
+ 9849 10272
+ 9847 10273
+ 9845 10274
+ 112 10275
= 10276 1
+ 17 10268
+ 64 10278
+ 112 10274
+ 9845 10280
= 10281 9864
= 10280 1
+ 17 10267
+ 9823 10284
+ 112 10273
+ 9847 10286
= 10287 9871
= 10286 1
+ 17 10266
+ 9825 10290
+ 112 10272
+ 9849 10292
= 10293 9878
= 10292 1
+ 9827 9889
+ 112 10271
+ 9852 10297
= 10298 9885
refl 10296
law 10300
subst 10299 9889 9829 9896 10301
+ 112 9885
+ 9852 113
= 10303 10304
spec 9893 9827 9894
spec 10305 9888 10306
subst 10295 10296 9830 10302 10307
refl 10291
law 10309
subst 10294 10290 9830 10308 10310
+ 112 9878
+ 9849 113
= 10312 10313
spec 9893 9825 9894
spec 10314 10266 10315
subst 10289 10291 9831 10311 10316
refl 10285
law 10318
subst 10288 10284 9831 10317 10319
+ 112 9871
+ 9847 113
= 10321 10322
spec 9893 9823 9894
spec 10323 10267 10324
subst 10283 10285 9832 10320 10325
refl 10279
law 10327
subst 10282 10278 9832 10326 10328
+ 112 9864
+ 9845 113
= 10330 10331
spec 9893 64 9894
spec 10332 10268 10333
subst 10277 10279 9833 10329 10334
= 9820 113
= 9819 1
* 1 112
+ 1 10338
+ 51 10339
* 10340 9888
* 5 127
+ 5 10342
+ 51 10343
* 10344 10271
= 10345 1
+ 9823 10015
+ 64 10347
+ 9888 10348
+ 9847 10017
+ 9845 10350
+ 10271 10351
= 10352 1
+ 9827 9824
+ 9825 10354
+ 9823 10355
+ 64 10356
+ 5 10357
+ 9852 9848
+ 9849 10359
+ 9847 10360
+ 9845 10361
+ 17 10362
= 10363 1
+ 5 10356
+ 64 10365
+ 17 10361
+ 9845 10367
= 10368 9864
= 10367 1
+ 5 10355
+ 9823 10371
+ 17 10360
+ 9847 10373
= 10374 9871
= 10373 1
+ 5 10354
+ 9825 10377
+ 17 10359
+ 9849 10379
= 10380 9878
+ 17 9885
+ 9852 25
= 10382 10383
spec 2524 9827 2525
spec 10384 9824 10385
refl 10378
law 10387
subst 10381 10377 10266 10386 10388
+ 17 9878
+ 9849 25
= 10390 10391
spec 2524 9825 2525
spec 10392 10354 10393
subst 10376 10378 10267 10389 10394
refl 10372
law 10396
subst 10375 10371 10267 10395 10397
+ 17 9871
+ 9847 25
= 10399 10400
spec 2524 9823 2525
spec 10401 10355 10402
subst 10370 10372 10268 10398 10403
refl 10366
law 10405
subst 10369 10365 10268 10404 10406
+ 17 9864
+ 9845 25
= 10408 10409
spec 2524 64 2525
spec 10410 10356 10411
subst 10364 10366 10269 10407 10412
+ 9824 10348
+ 5 10414
+ 9848 10351
+ 17 10416
= 10417 25
= 10416 1
+ 9824 10347
+ 64 10420
+ 9848 10350
+ 9845 10422
= 10423 9864
= 10422 1
+ 9824 10015
+ 9823 10426
+ 9848 10017
+ 9847 10428
= 10429 9871
= 10428 1
+ 9824 9827
+ 9825 10432
+ 9848 9852
+ 9849 10434
= 10435 9878
spec 9904 9827 9905
refl 10433
law 10438
subst 10436 10432 10354 10437 10439
+ 9848 9878
+ 9849 9902
= 10441 10442
+ 9025 8
+ 9025 1
+ 5 10445
= 10444 10446
all 10447
spec 34 9824 1166
spec 10448 9825 10449
spec 10443 9827 10450
subst 10431 10433 10355 10440 10451
refl 10427
law 10453
subst 10430 10426 10355 10452 10454
+ 9848 9871
+ 9847 9902
= 10456 10457
spec 10448 9823 10449
spec 10458 10015 10459
subst 10425 10427 10356 10455 10460
refl 10421
law 10462
subst 10424 10420 10356 10461 10463
+ 9848 9864
+ 9845 9902
= 10465 10466
spec 10448 64 10449
spec 10467 10347 10468
subst 10419 10421 10357 10464 10469
refl 10415
law 10471
subst 10418 10414 10357 10470 10472
+ 10271 1
+ 17 9902
= 10474 10475
spec 3111 9824 3112
spec 10476 10348 10477
subst 10353 10415 10358 10473 10478
subst 10353 10358 10269 10413 10479
* 51 9888
* 10339 9888
+ 10481 10482
* 51 10271
* 10343 10271
+ 10484 10485
= 10486 1
+ 9888 10482
+ 10271 10485
= 10489 10474
= 10485 1
+ 9823 9827
+ 10222 10492
+ 9847 9852
+ 10224 10494
= 10495 1
+ 9825 10492
+ 64 10497
+ 9849 10494
+ 9845 10499
= 10500 9864
+ 9849 9871
+ 9847 9878
= 10502 10503
+ 9945 1
+ 5 10505
= 9948 10506
all 10507
spec 34 9825 1166
spec 10508 9823 10509
spec 10504 9827 10510
refl 10498
law 10512
subst 10501 10497 10347 10511 10513
spec 10227 10492 10228
subst 10496 10498 10348 10514 10515
* 10338 9888
+ 10232 10517
* 5 10271
* 10342 10271
+ 10519 10520
= 10521 1
+ 10222 10517
+ 10224 10520
= 10524 10225
= 10520 1
* 10338 5
* 10338 9824
+ 10527 10528
* 10342 17
* 10342 9848
+ 10530 10531
= 10532 1
+ 9823 10528
+ 9847 10531
= 10535 9871
= 10531 1
* 112 9824
* 1 10538
* 127 9848
* 5 10540
= 10541 59
= 10540 1
* 455 112
* 9817 127
= 10545 9685
refl 10544
law 10547
subst 10546 455 9824 10243 10548
= 1 10545
* 9817 1
* 127 347
= 10551 10552
all 9707
spec 86 112 1166
spec 10554 17 10555
spec 10553 112 10556
subst 10550 10544 10538 10557 10548
subst 10543 10544 10070 10549 10558
subst 10543 10070 9826 10084 10559
refl 10539
law 10561
subst 10542 10538 9826 10560 10562
* 10342 1
* 5 9693
= 10564 10565
spec 85 112 9690
spec 10566 9824 10567
subst 10537 10539 9827 10563 10568
refl 10534
law 10570
subst 10536 10528 9827 10569 10571
+ 1 10531
= 10532 10573
= 10530 1
* 1 148
* 5 146
= 10577 59
spec 10241 5 10242
refl 10576
law 10580
subst 10578 148 9822 10579 10581
spec 10566 5 10567
subst 10575 10576 9823 10582 10583
refl 10529
law 10585
subst 10574 10527 9823 10584 10586
subst 10533 10534 10492 10572 10587
* 10342 25
+ 10530 10564
= 10589 10590
* 17 244
* 10592 8
* 10592 5
* 10592 1
+ 10594 10595
= 10593 10596
all 10597
spec 74 10338 1166
spec 10598 5 10599
spec 10591 9824 10600
subst 10526 10529 10492 10588 10601
refl 10523
law 10603
subst 10525 10517 10492 10602 10604
+ 1 10520
= 10521 10606
refl 10518
law 10608
subst 10607 10232 10222 10237 10609
subst 10522 10523 10493 10605 10610
* 10343 1
+ 59 10564
= 10612 10613
spec 79 10338 9270
spec 10614 9888 10615
subst 10491 10518 10493 10611 10616
subst 10491 10493 10348 10516 10617
refl 10488
law 10619
subst 10490 10482 10348 10618 10620
+ 1 10485
= 10486 10622
= 10484 1
* 51 9824
+ 217 10625
* 51 9848
+ 2213 10627
= 10628 1
+ 5 10625
+ 17 10627
= 10631 25
spec 56 9824 1166
refl 10630
law 10634
subst 10632 10625 9824 10633 10635
+ 1 10627
= 10628 10637
refl 10626
law 10639
subst 10638 217 5 3620 10640
subst 10629 10630 9888 10636 10641
* 51 25
+ 2213 55
= 10643 10644
* 51 8
+ 217 55
= 10646 10647
all 10648
spec 74 51 1166
spec 10649 5 10650
spec 10645 9824 10651
subst 10624 10626 9888 10642 10652
refl 10483
law 10654
subst 10623 10481 9888 10653 10655
subst 10487 10488 10349 10621 10656
* 10344 1
+ 55 10612
= 10658 10659
spec 3636 10339 3637
spec 10660 9888 10661
subst 10346 10483 10349 10657 10662
subst 10346 10349 10269 10480 10663
* 10340 549
* 10344 9818
= 10666 10658
refl 10665
law 10668
subst 10667 549 9888 10247 10669
* 1 9818
= 9819 10671
= 756 1
+ 10339 51
+ 10343 51
= 10675 1
+ 51 10338
+ 1 10677
+ 5 216
= 10679 3190
spec 34 1 1166
spec 33 51 10681
spec 10680 10338 10682
+ 10338 51
+ 1 10684
+ 10342 51
+ 5 10686
= 10687 8
+ 10342 1
+ 1 10342
= 10689 10690
spec 15 10338 1166
spec 10691 51 10692
refl 10685
law 10694
subst 10688 10684 10677 10693 10695
+ 10343 1
+ 5 10689
= 10697 10698
spec 22 10338 9142
spec 10699 51 10700
subst 10676 10685 10678 10696 10701
subst 10676 10678 10340 10683 10702
s 10339
= 1 10675
+ 10339 0
s 10706
+ 10343 0
s 10708
= 10709 193
add0 10339
law 10711
refl 10707
law 10713
subst 10710 10706 10339 10712 10714
addS 10339 0
law 10716
subst 10676 10707 10704 10715 10717
refl 10674
law 10719
subst 10705 10674 10704 10718 10720
= 756 193
= 659 1
* 9990 1
* 9339 5
= 10725 1
+ 55 347
+ 217 10045
= 10728 1
+ 1 347
+ 5 10045
= 10731 8
spec 10241 1 10242
refl 10730
law 10734
subst 10732 347 10338 10733 10735
+ 1 10045
= 10728 10737
refl 10727
law 10739
subst 10738 55 1 9752 10740
subst 10729 10730 10339 10736 10741
* 9339 1
+ 55 9693
= 10743 10744
spec 3636 112 3637
spec 10745 1 10746
subst 10726 10727 10339 10742 10747
= 659 64
refl 396
law 10750
subst 10749 232 9990 10215 10751
subst 10723 10724 10339 10748 10752
refl 548
law 10754
subst 10722 396 10339 10753 10755
subst 10673 10704 10674 10721 10756
subst 10673 10674 10340 10703 10757
refl 550
law 10759
subst 10672 548 10340 10758 10760
subst 10337 10665 10341 10670 10761
subst 10337 10341 10269 10664 10762
refl 551
law 10764
subst 10336 550 10269 10763 10765
subst 9821 10270 9833 10335 10766
subst 9821 9833 555 10265 10767
gen 10768
gen 10769
gen 10770
gen 10771
mp 560 9816 10772
intro 10773
imp 529 8559
all 10775
imp 10776 89
all 10777
imp 10778 89
imp 204 10779
all 10780
spec 10780 1 1166
mp 92 10782 4659
intro 10783
imp 395 8559
all 10785
imp 10786 89
all 10787
imp 10788 89
imp 485 10789
imp 10780 10790
all 10791
= 7 0
imp 10793 89
all 10794
imp 10795 89
imp 10796 538
all 10797
imp 10798 89
all 10799
imp 10800 89
imp 97 10801
ind 10780
* 6 112
s 10804
* 10805 1
* 411 0
s 10807
= 10806 10808
imp 10809 89
all 10810
imp 10811 89
imp 10796 10812
all 10813
spec 10799 0 1166
imp 97 186
imp 7147 10816
imp 108 1185
imp 1174 10818
all 10819
spec 125 193 1166
spec 10820 0 10821
spec 10817 1 10822
mp 10796 10823 1166
mp 97 10824 4667
mp 180 1204 10825
intro 10826
dne 10827
intro 10828
gen 10829
mp 10814 10815 10830
intro 10831
intro 10832
mp 10802 10803 10833
mp 485 1744 1166
mp 204 1166 10835
= 7 652
imp 10837 89
all 10838
imp 10839 89
* 7266 17
s 10841
= 8569 10842
imp 10843 89
all 10844
imp 10845 89
imp 10840 10846
all 10847
imp 10848 89
all 10849
imp 10850 89
* 490 5
= 10852 8779
imp 10853 89
all 10854
imp 10855 89
imp 10856 89
all 10857
* 605 5
= 10859 8790
imp 10860 89
all 10861
imp 10862 89
imp 10863 89
all 10864
imp 10865 89
imp 8552 10866
imp 8718 10867
imp 7264 10868
imp 7257 10869
imp 6822 7314
imp 338 10871
all 10872
* 775 5
s 8815
= 10874 10875
imp 10876 89
all 10877
imp 10878 89
imp 10879 89
all 10880
imp 10881 89
imp 485 10882
imp 7395 10883
imp 10873 10884
imp 7310 10885
all 10886
= 216 610
imp 10888 89
all 10889
imp 10890 89
= 59 780
imp 10892 89
all 10893
imp 10894 89
imp 470 10895
imp 338 10896
all 10897
* 808 5
* 6530 1
s 10900
= 10899 10901
imp 10902 89
all 10903
imp 10904 89
imp 10905 89
all 10906
imp 10907 89
imp 485 10908
imp 481 10909
imp 10898 10910
imp 10891 10911
all 10912
all 10913
spec 506 112 1166
spec 10914 17 10915
spec 10887 17 10916
spec 10870 5 10917
mp 466 10918 1166
mp 477 10919 1166
spec 92 17 1166
mp 4646 10920 10921
mp 830 10922 1166
= 7 654
imp 10924 89
all 10925
imp 10926 89
* 8908 17
s 10928
= 8940 10929
imp 10930 89
all 10931
imp 10932 89
imp 10927 10933
all 10934
imp 10935 89
all 10936
imp 10937 89
= 7 1126
imp 10939 89
all 10940
imp 10941 89
* 7533 1
* 7564 17
s 10944
= 10943 10945
imp 10946 89
all 10947
imp 10948 89
imp 10942 10949
all 10950
imp 10951 89
all 10952
imp 10953 89
* 127 10929
+ 10955 17
* 8908 10956
s 10957
= 8940 10958
imp 10959 89
all 10960
imp 10961 89
imp 10927 10962
all 10963
* 17 8779
+ 10965 1
spec 10952 10966 1166
* 808 1
= 10968 5
imp 10969 89
all 10970
imp 10971 89
s 9017
* 8618 10973
* 112 10973
+ 10975 5
* 7266 10976
s 10977
= 1 10958
* 8908 1
s 10980
* 127 10981
+ 10982 1
* 8908 10983
s 10984
* 8910 10981
= 10985 10986
* 7564 1
s 10988
* 5 10989
+ 10990 1
* 7564 10991
s 10992
* 7564 5
s 10994
* 10995 10989
= 10993 10996
all 10997
spec 517 7266 1166
spec 10998 112 10999
spec 10987 5 11000
refl 10978
law 11002
subst 10979 10978 10974 11001 11003
= 1 127
imp 11005 89
* 8910 10929
= 8940 11007
imp 11008 89
all 11009
imp 11010 89
* 7564 244
s 11012
= 10968 11013
imp 11014 89
all 11015
imp 11016 89
* 11013 5
= 10968 11018
imp 11019 89
all 11020
imp 11021 89
imp 11017 11022
= 8860 17
imp 11024 89
all 11025
imp 11026 89
= 8860 69
imp 11028 89
all 11029
imp 11030 89
imp 11027 11031
all 11032
* 193 603
s 11034
spec 358 11035 1166
spec 11033 8618 11036
spec 11023 10973 11037
= 7 244
imp 11039 89
all 11040
imp 11041 89
= 10943 11013
imp 11043 89
all 11044
imp 11045 89
imp 8937 11046
spec 11047 1 1166
spec 209 127 8506
spec 361 1 1166
spec 360 127 11050
mp 10927 11051 1166
mp 6673 11049 11052
mp 11006 11053 1166
mp 11042 11048 11054
mp 8944 11038 11055
mp 11011 1166 11056
intro 11057
* 7564 112
s 11059
* 11013 11060
= 10943 11061
imp 11062 89
all 11063
imp 11064 89
subst 1998 1 127 1166 2002
* 1126 780
s 11067
* 11068 1
= 11069 5
imp 11070 89
all 11071
imp 11072 89
* 10973 8618
= 1 11007
* 8910 1
* 1 8910
= 11076 11077
spec 66 8618 1166
spec 11078 10973 11079
refl 10974
law 11081
subst 11075 10974 11074 11080 11082
* 6500 1
= 11084 10929
imp 11085 89
all 11086
imp 11087 89
= 11069 11060
imp 11089 89
all 11090
imp 11091 89
* 11060 5
= 11069 11093
imp 11094 89
all 11095
imp 11096 89
imp 11092 11097
* 985 813
s 11099
* 11100 1
= 11101 17
imp 11102 89
all 11103
imp 11104 89
= 11101 69
imp 11106 89
all 11107
imp 11108 89
imp 11105 11109
all 11110
spec 358 6471 1166
spec 11111 10973 11112
spec 11098 8618 11113
* 6471 17
= 11115 10973
spec 11086 17 1166
mp 11116 11117 1166
intro 11118
mp 11088 11114 11119
subst 11073 11074 10974 11083 11120
subst 11065 127 1 11066 11121
mp 11011 1166 11122
intro 11123
mp 11006 11058 11124
intro 11125
dne 11126
subst 10972 10974 10978 11004 11127
intro 11128
gen 11129
mp 10964 10967 11130
intro 11131
mp 10954 1166 11132
intro 11133
gen 11134
mp 10855 1166 11135
intro 11136
dne 11137
mp 10938 1166 11138
intro 11139
gen 11140
mp 10858 10923 11141
intro 11142
dne 11143
mp 10851 1166 11144
intro 11145
gen 11146
mp 10778 10836 11147
intro 11148
dne 11149
intro 11150
intro 11151
gen 11152
mp 10792 10834 11153
mp 10781 10784 11154
intro 11155
intro 11156
gen 11157
gen 11158
mp 547 10774 11159
intro 11160
s 148
* 17 11162
+ 11163 5
* 112 11164
s 11165
= 11166 1
* 5 856
* 1 11168
+ 3671 9845
+ 11169 11170
+ 51 11171
s 455
* 11173 11162
= 1 11174
= 11174 1
+ 51 9845
+ 51 3671
* 11177 11178
+ 51 9824
+ 51 9822
* 11180 11181
= 11182 1
+ 11169 9845
+ 11178 11184
* 5 9826
+ 11186 9824
+ 11181 11187
= 11188 1
+ 3671 11184
+ 51 11190
+ 9822 11187
+ 51 11192
= 11193 216
+ 11186 1
+ 9822 11195
+ 9822 1
+ 11186 11197
= 11196 11198
+ 9846 8
+ 9846 1
+ 5 11201
= 11200 11202
all 11203
spec 34 3671 1166
spec 11204 11169 11205
spec 11199 9845 11206
refl 11191
law 11208
subst 11194 11190 11171 11207 11209
+ 11181 1
+ 51 11197
= 11211 11212
spec 3192 3671 3193
spec 11213 11184 11214
subst 11189 11191 11172 11210 11215
* 51 11178
* 9845 11178
+ 11217 11218
* 51 11181
* 9824 11181
+ 11220 11221
= 11222 1
+ 11178 11218
+ 11181 11221
= 11225 11211
= 11221 1
+ 9845 11169
+ 9824 1
+ 1 9824
= 11229 11230
spec 15 9845 1166
spec 11231 11169 11232
* 9845 3671
+ 10142 11234
* 9824 51
* 9824 9822
+ 11236 11237
= 11238 1
+ 9845 11234
+ 9824 11237
= 11241 11229
= 11237 1
* 5 4456
* 5 2087
* 17 11245
= 11246 1
* 64 856
spec 10151 856 10152
* 59 856
* 69 2087
* 1 2087
= 11251 11252
= 70 3671
spec 66 5 1166
spec 11254 1 11255
refl 11250
law 11257
subst 11253 59 64 11256 11258
= 1 11251
* 148 1
* 112 59
= 11261 11262
all 11263
spec 86 5 1166
spec 11264 1 11265
spec 84 856 11266
subst 11260 11250 11244 11267 11258
subst 11247 11250 11248 11259 11268
subst 11247 11248 11169 11249 11269
* 17 3671
* 5 11271
* 112 9822
* 17 11273
= 11274 70
= 11273 1
* 3671 17
* 9822 1
* 5 347
= 11278 11279
spec 85 17 9690
spec 11280 17 11281
* 70 17
* 148 112
= 11284 10338
= 347 10338
spec 66 17 1166
spec 11286 1 11287
refl 11283
law 11289
subst 11285 70 3671 11288 11290
= 1 11284
spec 10081 1 10082
spec 11263 17 11293
subst 11292 11283 11271 11294 11290
subst 11276 11283 11277 11291 11295
subst 11276 11277 4456 11282 11296
refl 11272
law 11298
subst 11275 11271 4456 11297 11299
* 17 347
= 10169 11301
spec 11264 17 11265
spec 11302 3671 11303
subst 11243 11272 11244 11300 11304
subst 11243 11244 11169 11270 11305
refl 11240
law 11307
subst 11242 11234 11169 11306 11308
+ 1 11237
= 11238 11310
spec 53 9845 1166
refl 11235
law 11313
subst 11311 10142 9845 11312 11314
subst 11239 11240 11228 11309 11315
* 9824 216
+ 11236 10169
= 11317 11318
* 9848 8
* 9848 5
+ 11321 10075
= 11320 11322
all 11323
spec 74 9845 1166
spec 11324 51 11325
spec 11319 3671 11326
subst 11227 11235 11228 11316 11327
subst 11227 11228 11184 11233 11328
refl 11224
law 11330
subst 11226 11218 11184 11329 11331
+ 1 11221
= 11222 11333
= 11220 1
* 51 51
* 51 3671
+ 11336 11337
* 51 9822
+ 11336 11339
= 11340 1
+ 51 11337
+ 51 11339
= 11343 216
spec 56 3671 1166
refl 11342
law 11346
subst 11344 11337 3671 11345 11347
+ 1 11339
= 11340 11349
spec 56 51 1166
refl 11338
law 11352
subst 11350 11336 51 11351 11353
subst 11341 11342 11178 11348 11354
* 51 216
+ 11336 55
= 11356 11357
spec 10649 51 10650
spec 11358 3671 11359
subst 11335 11338 11178 11355 11360
refl 11219
law 11362
subst 11334 11217 11178 11361 11363
subst 11223 11224 11185 11332 11364
* 11180 1
+ 55 10169
= 11366 11367
spec 3636 9845 3637
spec 11368 11178 11369
subst 11183 11219 11185 11365 11370
subst 11183 11185 11172 11216 11371
* 11177 508
* 11180 11162
= 11374 11366
= 11162 1
+ 3671 51
+ 1 9822
= 11197 11378
spec 15 3671 1166
spec 11379 51 11380
s 3671
+ 9822 51
= 1 11383
= 11383 1
+ 3671 0
s 11386
+ 9822 0
s 11388
= 11389 193
add0 3671
law 11391
refl 11387
law 11393
subst 11390 11386 3671 11392 11394
addS 3671 0
law 11396
subst 11385 11387 11382 11395 11397
refl 11377
law 11399
subst 11384 11377 11382 11398 11400
= 11162 193
refl 508
law 11403
subst 11402 70 3671 11288 11404
subst 11376 11382 11377 11401 11405
subst 11376 11377 11178 11381 11406
refl 11373
law 11408
subst 11375 508 11178 11407 11409
* 1 11162
= 11174 11411
= 11173 1
+ 9845 51
spec 11231 51 11232
s 9845
+ 9824 51
= 1 11417
= 11417 1
+ 9845 0
s 11420
+ 9824 0
s 11422
= 11423 193
add0 9845
law 11425
refl 11421
law 11427
subst 11424 11420 9845 11426 11428
addS 9845 0
law 11430
subst 11419 11421 11416 11429 11431
refl 11414
law 11433
subst 11418 11414 11416 11432 11434
= 11173 193
spec 11286 5 11287
refl 513
law 11438
subst 11436 69 9845 11437 11439
subst 11413 11416 11414 11435 11440
subst 11413 11414 11177 11415 11441
refl 514
law 11443
subst 11412 513 11177 11442 11444
subst 11176 11373 11179 11410 11445
subst 11176 11179 11172 11372 11446
subst 11175 514 11172 11447 11444
+ 11171 51
+ 9822 9824
+ 11186 11450
+ 11451 51
= 11452 1
+ 51 11170
+ 11169 11454
+ 11186 216
+ 51 11195
= 11456 11457
* 17 9851
+ 11459 8
+ 11459 1
+ 5 11461
= 11460 11462
all 11463
spec 34 11169 1166
spec 11464 51 11465
spec 11458 11170 11466
+ 11170 51
+ 11169 11468
+ 11450 51
+ 11186 11470
= 11471 11195
= 11470 1
+ 3671 11177
+ 9822 216
= 11475 11212
spec 11204 51 11205
spec 11476 9845 11477
+ 3671 11414
+ 9822 11417
= 11480 11197
refl 11479
law 11482
subst 11481 11414 11177 11415 11483
+ 11450 1
+ 9822 11229
= 11485 11486
+ 9846 5
+ 11488 1
= 11489 11200
all 11490
spec 23 3671 1166
spec 11491 9845 11492
spec 11487 51 11493
subst 11473 11479 11474 11484 11494
subst 11473 11474 11454 11478 11495
refl 11469
law 11497
subst 11472 11468 11454 11496 11498
+ 11451 1
+ 11186 11485
= 11500 11501
+ 11459 5
+ 11503 1
= 11504 11460
all 11505
spec 23 11169 1166
spec 11506 11170 11507
spec 11502 51 11508
subst 11453 11469 11455 11499 11509
subst 11453 11455 11172 11467 11510
s 11171
= 1 11452
+ 11171 0
s 11514
+ 11451 0
s 11516
= 11517 193
add0 11171
law 11519
refl 11515
law 11521
subst 11518 11514 11171 11520 11522
addS 11171 0
law 11524
subst 11453 11515 11512 11523 11525
refl 11449
law 11527
subst 11513 11449 11512 11526 11528
= 11166 193
= 11165 1
* 1 9845
+ 11532 5
+ 1 11533
* 17 11534
* 5 9824
+ 11536 17
+ 5 11537
* 112 11538
= 11539 1
* 17 11533
+ 70 11541
* 112 11537
+ 148 11543
= 11544 1
+ 3671 11541
+ 9822 11543
= 11547 11197
= 11543 1
* 17 11532
+ 11550 69
* 112 11536
+ 11552 455
= 11553 1
+ 11169 69
+ 11186 455
= 11556 11195
refl 11555
law 11558
subst 11557 69 9845 11437 11559
+ 1 455
= 11553 11561
= 11552 1
* 17 9845
* 1 11564
* 5 10538
= 11566 59
= 10538 1
* 9845 17
spec 11302 17 11303
* 69 17
= 10544 10338
refl 11571
law 11573
subst 11572 69 9845 11437 11574
= 1 10544
* 455 1
* 112 70
= 11577 11578
spec 10081 5 10082
spec 11579 17 11580
subst 11576 11571 11564 11581 11574
subst 11568 11571 11569 11575 11582
subst 11568 11569 11168 11570 11583
refl 11565
law 11585
subst 11567 11564 11168 11584 11586
* 3671 9845
spec 11280 9845 11281
* 70 9845
* 148 9824
= 11591 9825
refl 11590
law 11593
subst 11592 70 3671 11288 11594
= 1 11591
spec 11263 9845 11293
subst 11596 11590 11550 11597 11594
subst 11563 11590 11588 11595 11598
subst 11563 11588 11565 11589 11599
subst 11563 11565 11169 11587 11600
refl 11551
law 11602
subst 11562 11550 11169 11601 11603
subst 11554 11555 11184 11560 11604
+ 11536 1
* 112 11606
+ 11552 347
= 11607 11608
spec 10048 11532 10049
spec 11609 5 11610
subst 11549 11551 11184 11605 11611
refl 11546
law 11613
subst 11548 11541 11184 11612 11614
+ 1 11543
= 11544 11616
refl 11542
law 11618
subst 11617 70 3671 11288 11619
subst 11545 11546 11190 11615 11620
spec 10048 1 10049
spec 9207 11533 11622
subst 11540 11542 11190 11621 11623
subst 11540 11190 11171 11207 11624
= 11165 347
= 11164 1
+ 11533 1
+ 11537 5
= 11629 1
+ 11532 13
+ 11536 8
+ 5 11606
= 11632 11633
* 17 9848
+ 11635 8
+ 11635 1
+ 5 11637
= 11636 11638
all 11639
spec 34 11532 1166
spec 11640 1 11641
spec 11634 5 11642
+ 11532 8
+ 11536 18
= 11645 11606
refl 11644
law 11647
subst 11646 8 13 9401 11648
+ 11537 1
+ 11536 25
= 11650 11651
+ 11635 5
+ 11653 1
= 11654 11636
all 11655
spec 23 11532 1166
spec 11656 5 11657
spec 11652 1 11658
subst 11630 11644 11631 11649 11659
subst 11630 11631 11534 11643 11660
= 11164 13
= 11163 1
* 5 11178
* 17 11181
= 11665 1
+ 5 11532
spec 3036 11532 3037
* 5 3671
+ 4568 11669
* 17 9822
+ 4578 11671
= 11672 1
+ 5 11669
+ 17 11671
= 11675 25
= 11671 1
* 64 17
spec 10151 17 10152
* 59 17
* 69 112
= 11681 10338
refl 11680
law 11683
subst 11682 59 64 11256 11684
= 1 11681
spec 84 17 11266
subst 11686 11680 11669 11687 11684
subst 11677 11680 11678 11685 11688
subst 11677 11678 11532 11679 11689
refl 11674
law 11691
subst 11676 11669 11532 11690 11692
+ 1 11671
= 11672 11694
refl 11670
law 11696
subst 11695 4568 5 9217 11697
subst 11673 11674 11667 11693 11698
spec 9224 3671 9225
subst 11666 11670 11667 11699 11700
subst 11666 11667 11533 11668 11701
= 11163 70
refl 509
law 11704
subst 11703 508 11178 11407 11705
subst 11663 11664 11533 11702 11706
refl 510
law 11708
subst 11662 509 11533 11707 11709
subst 11627 11628 11534 11661 11710
refl 511
law 11712
subst 11626 510 11534 11711 11713
subst 11531 11535 11171 11625 11714
refl 512
law 11716
subst 11530 511 11171 11715 11717
subst 11167 11512 11449 11529 11718
subst 11167 11449 11172 11511 11719
subst 11167 11172 514 11448 11720
gen 11721
gen 11722
gen 11723
mp 518 11161 11724
intro 11725
* 4842 5
* 6471 1
s 11728
= 11727 11729
imp 11730 89
all 11731
imp 11732 89
imp 11733 89
all 11734
imp 11735 89
= 58 244
imp 11737 89
all 11738
spec 7263 193 1166
spec 329 1 1166
mp 329 11740 11741
= 113 127
imp 11743 89
all 11744
imp 11745 89
imp 726 186
imp 7113 11747
spec 10820 17 10821
spec 11748 112 11749
+ 193 5
= 11751 17
spec 527 5 1166
+ 6 17
= 11754 1
+ 51 13
+ 168 5
= 1 11757
= 11757 1
+ 2794 5
= 11760 1
+ 51 18
= 11762 216
refl 3190
law 11764
subst 11763 8 13 9401 11765
spec 3687 1 3688
subst 11761 3190 11756 11766 11767
= 11757 13
refl 7
law 11770
subst 11769 6 2779 3762 11771
subst 11759 3189 11756 11768 11772
subst 11758 7 11756 11773 11771
+ 216 5
spec 3192 1 3193
spec 3191 5 11776
= 11754 42
= 6 1
+ 1 51
spec 15 1 1166
spec 14 51 11781
= 1 3031
= 3031 1
+ 1 0
s 11785
= 3747 193
add0 1
law 11788
refl 11786
law 11790
subst 11787 11785 1 11789 11791
addS 1 0
law 11793
subst 11784 11786 193 11792 11794
refl 11780
law 11796
subst 11783 11780 193 11795 11797
subst 11779 11780 216 11782 11798
refl 11751
law 11800
subst 11778 193 216 11799 11801
subst 11755 11775 11756 11777 11802
subst 11755 11756 7 11774 11803
subst 11755 7 17 1166 11804
mp 11752 11753 11805
intro 11806
mp 529 11750 11807
mp 11746 11808 1166
mp 8552 11742 11809
* 4905 5
s 11084
= 11811 11812
imp 11813 89
all 11814
imp 11815 89
imp 11816 89
all 11817
imp 11818 89
* 4842 1
* 4841 4841
* 4841 11821
s 11822
= 11820 11823
imp 11824 89
all 11825
= 216 4841
imp 11827 89
all 11828
imp 11829 89
spec 453 486 1166
= 216 659
imp 11832 89
all 11833
imp 11834 89
imp 338 11835
imp 8726 11836
spec 345 168 1166
spec 11837 244 11838
mp 8722 11839 8757
mp 7310 11840 1166
mp 11830 11831 11841
* 4943 5
s 11069
= 11843 11844
imp 11845 89
all 11846
imp 11847 89
imp 11848 89
all 11849
imp 11850 89
* 652 17
* 652 4904
* 11852 11853
+ 11854 5
* 4905 11855
= 11856 11812
imp 11857 89
all 11858
imp 11859 89
* 232 4841
* 1864 11861
+ 11862 1
spec 11849 11863 1166
* 4842 11863
* 6471 11862
s 11866
= 11865 11867
spec 11858 11862 1166
= 11856 1
* 4842 11862
+ 11871 11820
* 4905 11854
+ 11873 11811
= 11874 1
+ 11871 11823
* 4904 4904
* 4904 11877
s 11878
+ 11873 11879
= 11880 1
* 604 11862
s 11882
+ 11871 11883
* 6124 11854
s 11885
+ 11873 11886
= 11887 1
+ 4842 604
* 11889 11862
s 11890
+ 4905 6124
* 11892 11854
s 11893
* 1 11854
s 11895
= 11894 11896
= 1 6500
= 6500 1
+ 232 168
* 11900 603
s 11901
+ 652 232
* 11903 610
s 11904
= 11905 1
+ 4841 604
s 11907
= 1 11892
+ 4905 1
+ 4904 1
s 11911
= 11910 11912
spec 11 4841 1166
spec 11913 604 11914
refl 11889
law 11916
subst 11909 11889 11908 11915 11917
= 11905 193
* 11903 1
+ 662 396
= 11920 11921
+ 654 5
* 11923 1
+ 7990 59
= 11924 11925
all 11926
spec 80 232 1166
spec 11927 168 11928
spec 11922 603 11929
refl 11902
law 11931
subst 11919 11901 11907 11930 11932
subst 11906 11908 11889 11918 11933
* 1 610
s 11935
= 6500 11936
+ 232 17
s 11938
= 1 11903
addS 232 17
law 11941
refl 11900
law 11943
subst 11940 11900 11939 11942 11944
= 654 193
+ 652 112
= 1 11947
refl 11938
law 11949
subst 11948 11938 127 1166 11950
refl 652
law 11952
subst 11946 127 11938 11951 11953
subst 9364 11939 11900 11945 11954
refl 6471
law 11956
subst 11937 652 11900 11955 11957
subst 11899 11902 11889 11934 11958
subst 11898 6471 11889 11959 11957
refl 11891
law 11961
subst 11897 11889 6471 11960 11962
+ 11871 11882
s 11964
+ 11873 11885
s 11966
= 11967 193
= 1 11893
* 11892 1
* 4905 1
* 6124 1
+ 11971 11972
= 11970 11973
+ 4943 5
* 11975 1
* 4943 1
+ 11977 59
= 11976 11978
all 11979
spec 80 4842 1166
spec 11980 604 11981
spec 11974 11862 11982
refl 11890
law 11984
subst 11969 11890 11964 11983 11985
refl 11965
law 11987
subst 11968 11964 11890 11986 11988
addS 11871 11882
law 11990
subst 11888 11965 11891 11989 11991
subst 11888 11891 11867 11963 11992
+ 11873 193
= 11880 11994
= 1 11885
= 11885 1
* 168 1864
* 603 11861
* 11998 11999
* 610 11853
* 1 12001
= 12002 11878
* 232 11852
= 1 12004
= 12004 1
* 168 5
* 232 12007
* 232 17
* 652 12009
= 12010 662
refl 12008
law 12012
subst 12011 12007 603 1166 12013
+ 11536 9822
+ 9845 12015
+ 5 12016
= 1 12010
= 12010 1
+ 5 9845
* 9990 12020
* 9339 9828
= 12022 1
+ 12020 12015
+ 9828 1
+ 17 11229
= 12025 12026
spec 3111 9845 3112
spec 12027 12015 12028
* 51 12020
* 112 12020
+ 12030 12031
* 51 9828
* 127 9828
+ 12033 12034
= 12035 1
+ 12020 12031
+ 9828 12034
= 12038 12025
= 12034 1
+ 9822 11536
+ 1 9846
= 11201 12042
spec 15 9822 1166
spec 12043 11536 12044
* 112 9845
+ 148 12046
* 127 9824
+ 146 12048
= 12049 1
+ 9822 12046
+ 9846 12048
= 12052 11201
= 12048 1
* 5 455
* 17 9817
= 12056 70
refl 12055
law 12058
subst 12057 455 9824 10243 12059
* 9822 17
* 9846 1
* 17 9693
= 12062 12063
spec 11264 112 11265
spec 12064 17 12065
* 148 17
* 146 112
= 12068 10338
refl 12067
law 12070
subst 12069 148 9822 10579 12071
= 1 12068
* 146 1
* 127 70
= 12074 12075
spec 10554 5 10555
spec 12076 17 12077
subst 12073 12067 12046 12078 12071
subst 12054 12067 12061 12072 12079
subst 12054 12061 12055 12066 12080
subst 12054 12055 11536 12060 12081
refl 12051
law 12083
subst 12053 12046 11536 12082 12084
+ 1 12048
= 12049 12086
refl 12047
law 12088
subst 12087 148 9822 10579 12089
subst 12050 12051 12041 12085 12090
* 127 25
+ 146 9693
= 12092 12093
* 244 8
+ 9695 9355
= 12095 12096
all 12097
spec 74 112 1166
spec 12098 5 12099
spec 12094 9845 12100
subst 12040 12047 12041 12091 12101
subst 12040 12041 12015 12045 12102
refl 12037
law 12104
subst 12039 12031 12015 12103 12105
+ 1 12034
= 12035 12107
= 12033 1
* 51 9845
+ 217 12110
+ 2213 10625
= 12112 1
+ 5 12110
+ 17 10625
= 12115 25
spec 56 9845 1166
refl 12114
law 12118
subst 12116 12110 9845 12117 12119
+ 1 10625
= 12112 12121
refl 12111
law 12123
subst 12122 217 5 3620 12124
subst 12113 12114 12020 12120 12125
spec 10645 9845 10651
subst 12109 12111 12020 12126 12127
refl 12032
law 12129
subst 12108 12030 12020 12128 12130
subst 12036 12037 12024 12106 12131
spec 10745 12020 10746
subst 12023 12032 12024 12132 12133
subst 12023 12024 12017 12029 12134
* 9990 12007
* 9339 12009
= 12137 10743
= 12009 1
* 2794 5
* 9990 17
= 12141 1
+ 217 69
+ 2213 455
= 12144 1
+ 5 69
+ 17 455
= 12147 25
refl 12146
law 12149
subst 12148 69 9845 11437 12150
= 12144 11561
refl 12143
law 12153
subst 12152 217 5 3620 12154
subst 12145 12146 12020 12151 12155
= 10724 10727
spec 3636 17 3637
spec 12157 5 12158
subst 12142 12143 12020 12156 12159
= 12009 3671
= 232 1
spec 6939 51 6940
= 1 10197
= 10197 1
= 10202 193
add0 17
law 12167
refl 3749
law 12169
subst 12166 3748 17 12168 12170
addS 17 0
law 12172
subst 12165 3749 168 12171 12173
refl 3033
law 12175
subst 12164 3033 168 12174 12176
subst 12162 3033 2794 12163 12177
refl 12007
law 12179
subst 12161 168 2794 12178 12180
subst 12139 12140 12020 12160 12181
refl 12136
law 12183
subst 12138 12007 12020 12182 12184
* 1 12009
= 12010 12186
subst 12187 232 9990 10215 12013
subst 12019 12136 12021 12185 12188
subst 12019 12021 12017 12135 12189
subst 12018 12008 12017 12190 12013
+ 5 9822
* 2794 12192
+ 17 9846
* 9990 12194
= 12195 1
+ 9845 11536
+ 12192 12197
+ 9824 11635
+ 12194 12199
= 12200 1
+ 9822 12197
+ 5 12202
+ 9846 12199
+ 17 12204
= 12205 25
= 12204 1
+ 9845 12041
+ 9846 11635
+ 9824 12209
= 12210 11229
refl 12208
law 12212
subst 12211 12041 12015 12045 12213
+ 9846 11229
+ 9824 11201
= 12215 12216
+ 9961 8
+ 9961 1
+ 5 12219
= 12218 12220
all 12221
spec 34 9822 1166
spec 12222 9845 12223
spec 12217 11536 12224
subst 12207 12208 12016 12214 12225
refl 12203
law 12227
subst 12206 12202 12016 12226 12228
+ 12194 1
+ 17 11201
= 12230 12231
spec 3111 9822 3112
spec 12232 12197 12233
subst 12201 12203 12017 12229 12234
* 51 12192
* 17 12192
+ 12236 12237
* 51 12194
* 112 12194
+ 12239 12240
= 12241 1
+ 12192 12237
+ 12194 12240
= 12244 12230
= 12240 1
+ 69 11671
* 112 9846
+ 455 12248
= 12249 1
+ 9845 11671
+ 9824 12248
= 12252 11229
= 12248 1
* 9845 112
spec 11302 112 11303
* 455 127
= 12257 9685
refl 11681
law 12259
subst 12258 69 9845 11437 12260
= 1 12257
spec 11579 112 11580
subst 12262 11681 11671 12263 12260
subst 12254 11681 12255 12261 12264
subst 12254 12255 11536 12256 12265
refl 12251
law 12267
subst 12253 11671 11536 12266 12268
+ 1 12248
= 12249 12270
refl 12247
law 12272
subst 12271 69 9845 11437 12273
subst 12250 12251 12197 12269 12274
* 112 25
+ 455 347
= 12276 12277
spec 10048 5 10049
spec 12278 9822 12279
subst 12246 12247 12197 12275 12280
refl 12243
law 12282
subst 12245 12237 12197 12281 12283
+ 1 12240
= 12241 12285
= 12239 1
+ 217 11339
* 51 9846
+ 2213 12289
= 12290 1
+ 5 11339
+ 17 12289
= 12293 25
spec 56 9822 1166
refl 12292
law 12296
subst 12294 11339 9822 12295 12297
+ 1 12289
= 12290 12299
refl 12288
law 12301
subst 12300 217 5 3620 12302
subst 12291 12292 12192 12298 12303
spec 10645 9822 10651
subst 12287 12288 12192 12304 12305
refl 12238
law 12307
subst 12286 12236 12192 12306 12308
subst 12242 12243 12198 12284 12309
spec 12157 12192 12158
subst 12196 12238 12198 12310 12311
subst 12196 12198 12017 12235 12312
* 2794 1864
* 9990 11852
= 12315 10724
= 11852 1
* 9990 5
* 9339 17
= 12319 1
+ 217 148
+ 2213 146
= 12322 1
+ 5 148
+ 17 146
= 12325 25
refl 12324
law 12327
subst 12326 148 9822 10579 12328
+ 1 146
= 12322 12330
refl 12321
law 12332
subst 12331 217 5 3620 12333
subst 12323 12324 12192 12329 12334
spec 10745 5 10746
subst 12320 12321 12192 12335 12336
= 11852 3671
refl 1864
law 12339
subst 12338 232 9990 10215 12340
subst 12317 12318 12192 12337 12341
refl 12314
law 12343
subst 12316 1864 12192 12342 12344
* 1 11852
= 12004 12346
refl 11998
law 12348
subst 12347 168 2794 12178 12349
subst 12006 12314 12193 12345 12350
subst 12006 12193 12017 12313 12351
subst 12006 12017 12008 12191 12352
subst 12006 12008 4841 12014 12353
subst 12005 11998 4841 12354 12349
* 4904 1
= 12356 11878
= 1 12001
= 12001 1
* 603 232
* 12360 4841
* 610 652
* 12362 4904
* 1 4904
= 12363 12364
* 610 1
= 12366 11935
spec 66 603 1166
spec 12367 232 12368
refl 12361
law 12370
subst 12365 12360 4841 12369 12371
= 1 12363
* 12362 1
* 610 662
= 12374 12375
* 780 5
* 12377 1
* 780 59
= 12378 12379
all 12380
spec 86 603 1166
spec 12381 232 12382
spec 12376 4841 12383
subst 12373 12361 11999 12384 12371
subst 12359 12361 11821 12372 12385
refl 11999
law 12387
subst 12358 11999 11821 12386 12388
refl 11822
law 12390
subst 12357 11821 11999 12389 12391
subst 12003 4841 11998 12355 12392
* 11852 1
* 6124 12394
* 12004 12366
= 12395 12396
* 6430 59
* 780 1
* 659 12399
= 12398 12400
all 12401
* 4716 59
* 892 70
= 12403 12404
all 12405
all 12406
spec 461 168 1166
spec 12407 603 12408
spec 12402 1864 12409
spec 12397 11861 12410
subst 11997 12000 11822 12393 12411
refl 11882
law 12413
subst 11996 11882 11822 12412 12414
refl 11876
law 12416
subst 11995 11822 11882 12415 12417
subst 11881 11884 11867 11993 12418
+ 11873 1
= 11874 12420
refl 11872
law 12422
subst 12421 11820 11823 1166 12423
subst 11875 11876 11867 12419 12424
+ 11854 1
* 4905 12426
+ 11873 11971
= 12427 12428
* 4943 8
+ 11843 11977
= 12430 12431
all 12432
spec 74 4842 1166
spec 12433 11862 12434
spec 12429 1 12435
subst 11870 11872 11867 12425 12436
mp 11868 11869 12437
intro 12438
mp 11860 11864 12439
intro 12440
mp 11851 1166 12441
intro 12442
gen 12443
mp 11826 11842 12444
intro 12445
dne 12446
mp 11819 1166 12447
intro 12448
gen 12449
mp 11739 11810 12450
intro 12451
dne 12452
mp 11736 1166 12453
intro 12454
gen 12455
mp 484 1166 12456
intro 12457
dne 12458
intro 12459
intro 12460
intro 12461
intro 12462
gen 12463
gen 12464
gen 12465
gen 12466
mp 507 11726 12467
intro 12468
* 9817 69
= 12470 1
* 112 83
* 112 69
* 127 12473
= 12474 1
* 112 10150
* 146 148
= 1 12477
spec 12076 70 12077
refl 457
law 12480
subst 12478 457 12476 12479 12481
= 12474 9693
= 12473 1
* 17 148
= 1 12485
= 12485 1
= 12485 70
refl 10150
law 12489
subst 12488 70 3671 11288 12490
subst 12487 11669 11532 11690 12491
subst 12486 10150 11532 12492 12490
* 17 64
= 12046 1
* 1 69
= 12055 59
refl 12496
law 12498
subst 12497 69 9845 11437 12499
* 3671 5
spec 11280 5 11281
* 70 5
= 12067 3671
refl 12503
law 12505
subst 12504 70 3671 11288 12506
= 1 12067
spec 11263 5 11293
subst 12508 12503 12494 12509 12506
subst 12495 12503 12501 12507 12510
subst 12495 12501 12496 12502 12511
subst 12495 12496 11532 12500 12512
= 12473 347
refl 83
law 12515
subst 12514 59 64 11256 12516
subst 12484 12494 11532 12513 12517
subst 12484 11532 10150 12493 12518
refl 12472
law 12520
subst 12483 83 10150 12519 12521
subst 12475 12476 457 12482 12522
spec 10553 59 10556
subst 12471 12472 457 12523 12524
gen 12525
gen 12526
gen 12527
gen 12528
mp 462 12469 12529
intro 12530
spec 445 1 1166
mp 338 12532 1166
* 168 1
* 17 856
s 12535
= 12534 12536
imp 12537 89
all 12538
imp 12539 89
s 59
* 6 12541
= 12542 448
spec 12538 12541 1166
s 64
* 193 12545
* 1 1050
s 12547
= 12546 12548
subst 2124 5 193 1166 2156
* 6 5
s 12551
* 5909 12552
= 12553 1
+ 1050 12547
+ 1050 12555
+ 1050 12556
+ 1 12557
+ 1 12558
+ 1 12559
+ 51 12560
+ 51 12561
* 193 193
* 193 12563
s 12564
* 6 6
* 6 12566
s 12567
= 1 12568
= 12568 1
+ 12561 51
+ 262 447
+ 262 12572
+ 262 12573
+ 5 12574
+ 5 12575
+ 5 12576
+ 51 12577
+ 12578 51
= 12579 1
+ 12560 51
+ 51 12581
+ 12577 51
+ 51 12583
= 12584 216
= 12583 1
+ 51 12559
+ 1 12587
spec 10680 12559 10682
+ 12559 51
+ 1 12590
+ 12576 51
+ 5 12592
= 12593 8
= 12592 1
+ 51 12558
+ 1 12596
spec 10680 12558 10682
+ 12558 51
+ 1 12599
+ 12575 51
+ 5 12601
= 12602 8
= 12601 1
+ 51 12557
+ 1 12605
spec 10680 12557 10682
+ 12557 51
+ 1 12608
+ 12574 51
+ 5 12610
= 12611 8
= 12610 1
+ 51 12556
+ 1050 12614
+ 262 216
+ 51 4602
= 12616 12617
+ 856 8
+ 5 3929
= 12619 12620
all 12621
spec 34 1050 1166
spec 12622 51 12623
spec 12618 12556 12624
+ 12556 51
+ 1050 12626
+ 12573 51
+ 262 12628
= 12629 4602
= 12628 1
+ 51 12555
+ 1050 12632
spec 12618 12555 12624
+ 12555 51
+ 1050 12635
+ 12572 51
+ 262 12637
= 12638 4602
= 12637 1
+ 51 12547
+ 1050 12641
spec 12618 12547 12624
+ 12547 51
+ 1050 12644
+ 447 51
+ 262 12646
= 12647 4602
+ 447 1
+ 1 447
= 12649 12650
spec 15 12547 1166
spec 12651 51 12652
refl 12645
law 12654
subst 12648 12644 12641 12653 12655
+ 12572 1
+ 262 12649
= 12657 12658
+ 856 5
+ 12660 1
= 12661 12619
all 12662
spec 23 1050 1166
spec 12663 12547 12664
spec 12659 51 12665
subst 12640 12645 12642 12656 12666
subst 12640 12642 12632 12643 12667
refl 12636
law 12669
subst 12639 12635 12632 12668 12670
+ 12573 1
+ 262 12657
= 12672 12673
spec 12663 12555 12664
spec 12674 51 12675
subst 12631 12636 12633 12671 12676
subst 12631 12633 12614 12634 12677
refl 12627
law 12679
subst 12630 12626 12614 12678 12680
+ 12574 1
+ 262 12672
= 12682 12683
spec 12663 12556 12664
spec 12684 51 12685
subst 12613 12627 12615 12681 12686
subst 12613 12615 12605 12625 12687
refl 12609
law 12689
subst 12612 12608 12605 12688 12690
+ 12575 1
+ 5 12682
= 12692 12693
spec 22 12557 9142
spec 12694 51 12695
subst 12604 12609 12606 12691 12696
subst 12604 12606 12596 12607 12697
refl 12600
law 12699
subst 12603 12599 12596 12698 12700
+ 12576 1
+ 5 12692
= 12702 12703
spec 22 12558 9142
spec 12704 51 12705
subst 12595 12600 12597 12701 12706
subst 12595 12597 12587 12598 12707
refl 12591
law 12709
subst 12594 12590 12587 12708 12710
+ 12577 1
+ 5 12702
= 12712 12713
spec 22 12559 9142
spec 12714 51 12715
subst 12586 12591 12588 12711 12716
subst 12586 12588 12561 12589 12717
refl 12582
law 12719
subst 12585 12581 12561 12718 12720
+ 12578 1
+ 51 12712
= 12722 12723
spec 3192 12560 3193
spec 12724 51 12725
subst 12580 12582 12562 12721 12726
s 12561
= 1 12579
+ 12561 0
s 12730
+ 12578 0
s 12732
= 12733 193
add0 12561
law 12735
refl 12731
law 12737
subst 12734 12730 12561 12736 12738
addS 12561 0
law 12740
subst 12580 12731 12728 12739 12741
refl 12571
law 12743
subst 12729 12571 12728 12742 12744
= 12568 193
= 12567 1
+ 1 1050
+ 1 12748
+ 51 12749
* 216 12750
+ 5 262
+ 5 12752
+ 51 12753
* 2779 12754
= 12755 1
+ 1 12556
+ 12750 12757
+ 5 12573
+ 12754 12759
= 12760 1
+ 12749 12757
+ 51 12762
+ 12753 12759
+ 51 12764
= 12765 216
= 12764 1
+ 12748 12757
+ 1 12768
+ 12752 12759
+ 5 12770
= 12771 8
= 12770 1
+ 1050 12757
+ 1 12774
+ 262 12759
+ 5 12776
= 12777 8
+ 262 8
+ 5 4602
= 12779 12780
spec 12622 1 12623
spec 12781 12556 12782
refl 12775
law 12784
subst 12778 12774 12558 12783 12785
+ 12752 1
= 12787 12780
spec 22 1050 9142
spec 12788 12757 12789
subst 12773 12775 12559 12786 12790
refl 12769
law 12792
subst 12772 12768 12559 12791 12793
+ 12753 1
+ 5 12787
= 12795 12796
spec 22 12748 9142
spec 12797 12757 12798
subst 12767 12769 12560 12794 12799
refl 12763
law 12801
subst 12766 12762 12560 12800 12802
+ 12754 1
+ 51 12795
= 12804 12805
spec 3192 12749 3193
spec 12806 12757 12807
subst 12761 12763 12561 12803 12808
* 51 12750
* 1 12750
+ 12810 12811
* 51 12754
* 5 12754
+ 12813 12814
= 12815 1
+ 12750 12811
+ 12754 12814
= 12818 12804
= 12814 1
* 1 12749
+ 52 12821
* 5 12753
+ 4568 12823
= 12824 1
+ 1 12821
+ 5 12823
= 12827 8
= 12823 1
* 1 12748
+ 1050 12830
* 5 12752
+ 262 12832
= 12833 4602
* 5 8
+ 262 59
= 12835 12836
spec 73 1 9245
spec 12837 1050 12838
refl 12831
law 12840
subst 12834 12830 12555 12839 12841
spec 12837 12748 12838
subst 12829 12831 12556 12842 12843
refl 12826
law 12845
subst 12828 12821 12556 12844 12846
+ 1 12823
= 12824 12848
refl 12822
law 12850
subst 12849 52 1 4596 12851
subst 12825 12826 12757 12847 12852
spec 9259 12749 9260
subst 12820 12822 12757 12853 12854
refl 12817
law 12856
subst 12819 12811 12757 12855 12857
+ 1 12814
= 12815 12859
= 12813 1
* 51 12749
+ 11336 12862
* 51 12753
+ 11336 12864
= 12865 1
+ 51 12862
+ 51 12864
= 12868 216
= 12864 1
* 51 12748
+ 55 12871
* 51 12752
+ 217 12873
= 12874 1
+ 1 12871
+ 5 12873
= 12877 8
= 12873 1
* 51 1050
+ 55 12880
+ 217 4396
= 12882 1
+ 1 12880
+ 5 4396
= 12885 8
spec 56 1050 1166
refl 12884
law 12888
subst 12886 12880 1050 12887 12889
+ 1 4396
= 12882 12891
refl 12881
law 12893
subst 12892 55 1 9752 12894
subst 12883 12884 12748 12890 12895
spec 10649 1 10650
spec 10648 1050 12897
subst 12879 12881 12748 12896 12898
refl 12876
law 12900
subst 12878 12871 12748 12899 12901
+ 1 12873
= 12874 12903
refl 12872
law 12905
subst 12904 55 1 9752 12906
subst 12875 12876 12749 12902 12907
spec 10648 12748 12897
subst 12870 12872 12749 12908 12909
refl 12867
law 12911
subst 12869 12862 12749 12910 12912
+ 1 12864
= 12865 12914
refl 12863
law 12916
subst 12915 11336 51 11351 12917
subst 12866 12867 12750 12913 12918
spec 11358 12749 11359
subst 12861 12863 12750 12919 12920
refl 12812
law 12922
subst 12860 12810 12750 12921 12923
subst 12816 12817 12758 12858 12924
spec 3636 1 3637
spec 3635 12750 12926
subst 12756 12812 12758 12925 12927
subst 12756 12758 12561 12809 12928
* 216 12563
* 2779 12566
= 12931 3633
= 12566 1
* 216 216
* 2779 2779
= 12935 1
+ 216 12748
spec 3191 12748 11776
* 1 216
+ 11356 12939
* 51 2779
* 5 2779
+ 12941 12942
= 12943 1
+ 216 12939
+ 2779 12942
= 12946 3189
= 12942 1
+ 52 1050
+ 4568 262
+ 1 262
= 12950 12951
refl 12949
law 12953
subst 12952 52 1 4596 12954
spec 9259 1 9260
subst 12948 12949 12748 12955 12956
refl 12945
law 12958
subst 12947 12939 12748 12957 12959
+ 1 12942
= 12943 12961
= 12941 1
+ 11336 217
= 12964 1
+ 51 55
+ 51 217
= 12967 216
refl 12966
law 12969
subst 12968 55 1 9752 12970
+ 1 217
= 12964 12972
refl 11357
law 12974
subst 12973 11336 51 11351 12975
subst 12965 12966 216 12971 12976
spec 11358 1 11359
subst 12963 11357 216 12977 12978
refl 12940
law 12980
subst 12962 11356 216 12979 12981
subst 12944 12945 12937 12960 12982
spec 3635 216 12926
subst 12936 12940 12937 12983 12984
subst 12936 12937 12750 12938 12985
* 216 193
* 2779 6
= 12988 3633
refl 12987
law 12990
subst 12989 193 216 11799 12991
* 1 6
= 12566 12993
refl 12563
law 12995
subst 12994 193 216 11799 12996
subst 12933 12987 12934 12992 12997
subst 12933 12934 12750 12986 12998
refl 12930
law 13000
subst 12932 12563 12750 12999 13001
* 1 12566
= 12567 13003
refl 12564
law 13005
subst 13004 193 216 11799 13006
subst 12747 12930 12751 13002 13007
subst 12747 12751 12561 12929 13008
refl 12565
law 13010
subst 12746 12564 12561 13009 13011
subst 12570 12728 12571 12745 13012
subst 12570 12571 12562 12727 13013
subst 12569 12565 12562 13014 13011
+ 51 12748
* 3187 13016
+ 51 12752
* 2780 13018
= 13019 1
+ 1 12757
+ 51 13021
+ 13016 13022
+ 5 12759
+ 51 13024
+ 13018 13025
= 13026 1
+ 12748 13022
+ 51 13028
+ 12752 13025
+ 51 13030
= 13031 216
= 13030 1
+ 1050 13022
+ 1 13034
+ 262 13025
+ 5 13036
= 13037 8
= 13036 1
+ 1050 13021
+ 51 13040
+ 262 13024
+ 51 13042
= 13043 216
= 13042 1
spec 12781 12757 12782
subst 13045 12775 12559 12786 13046
refl 13041
law 13048
subst 13044 13040 12559 13047 13049
spec 12618 13021 12624
subst 13039 13041 12587 13050 13051
refl 13035
law 13053
subst 13038 13034 12587 13052 13054
spec 12788 13022 12789
subst 13033 13035 12588 13055 13056
subst 13033 12588 12561 12589 13057
refl 13029
law 13059
subst 13032 13028 12561 13058 13060
+ 13018 1
+ 51 12787
= 13062 13063
spec 3192 12748 3193
spec 13064 13022 13065
subst 13027 13029 12562 13061 13066
* 51 13016
* 216 13016
+ 13068 13069
* 51 13018
* 2779 13018
+ 13071 13072
= 13073 1
+ 13016 13069
+ 13018 13072
= 13076 13062
= 13072 1
+ 1 12555
+ 13016 13079
+ 5 12572
+ 13018 13081
= 13082 1
+ 12748 13079
+ 51 13084
+ 12752 13081
+ 51 13086
= 13087 216
= 13086 1
+ 1050 13079
+ 1 13090
+ 262 13081
+ 5 13092
= 13093 8
spec 12781 12555 12782
refl 13091
law 13096
subst 13094 13090 12757 13095 13097
spec 12788 13079 12789
subst 13089 13091 13021 13098 13099
refl 13085
law 13101
subst 13088 13084 13021 13100 13102
spec 13064 13079 13065
subst 13083 13085 13022 13103 13104
* 1 13016
+ 13068 13106
* 5 13018
+ 13071 13108
= 13109 1
+ 13016 13106
+ 13018 13108
= 13112 13062
= 13108 1
+ 52 12830
+ 4568 12832
= 13116 1
+ 1 12830
+ 5 12832
= 13119 8
refl 13118
law 13121
subst 13120 12830 12555 12839 13122
+ 1 12832
= 13116 13124
refl 13115
law 13126
subst 13125 52 1 4596 13127
subst 13117 13118 13079 13123 13128
spec 9259 12748 9260
subst 13114 13115 13079 13129 13130
refl 13111
law 13132
subst 13113 13106 13079 13131 13133
+ 1 13108
= 13109 13135
= 13071 1
+ 11336 12871
+ 11336 12873
= 13139 1
+ 51 12871
+ 51 12873
= 13142 216
refl 13141
law 13144
subst 13143 12871 12748 12899 13145
= 13139 12903
refl 13138
law 13148
subst 13147 11336 51 11351 13149
subst 13140 13141 13016 13146 13150
spec 11358 12748 11359
subst 13137 13138 13016 13151 13152
refl 13107
law 13154
subst 13136 13068 13016 13153 13155
subst 13110 13111 13080 13134 13156
spec 3635 13016 12926
subst 13078 13107 13080 13157 13158
subst 13078 13080 13022 13105 13159
refl 13075
law 13161
subst 13077 13069 13022 13160 13162
+ 1 13072
= 13073 13164
refl 13070
law 13166
subst 13165 13068 13016 13153 13167
subst 13074 13075 13023 13163 13168
* 2780 1
+ 55 3633
= 13170 13171
spec 3636 216 3637
spec 13172 13016 13173
subst 13020 13070 13023 13169 13174
subst 13020 13023 12562 13067 13175
* 193 1
s 13177
* 3187 13178
* 2780 12552
= 13180 13170
= 12552 1
+ 12748 51
+ 12752 51
= 13184 1
+ 51 1050
+ 1 13186
spec 10680 1050 10682
+ 1050 51
+ 1 13189
+ 5 4295
= 13191 8
= 4602 12951
spec 15 1050 1166
spec 13193 51 13194
refl 13190
law 13196
subst 13192 13189 13186 13195 13197
spec 12788 51 12789
subst 13185 13190 13187 13198 13199
subst 13185 13187 13016 13188 13200
s 12748
= 1 13184
+ 12748 0
s 13204
+ 12752 0
s 13206
= 13207 193
add0 12748
law 13209
refl 13205
law 13211
subst 13208 13204 12748 13210 13212
addS 12748 0
law 13214
subst 13185 13205 13202 13213 13215
refl 13183
law 13217
subst 13203 13183 13202 13216 13218
= 12552 193
= 12551 1
* 216 1
* 2779 5
= 13223 1
+ 55 1050
+ 217 262
= 13226 12951
refl 13225
law 13228
subst 13227 55 1 9752 13229
spec 3635 1 12926
subst 13224 13225 12748 13230 13231
= 12551 64
refl 13177
law 13234
subst 13233 193 216 11799 13235
subst 13221 13222 12748 13232 13236
refl 13178
law 13238
subst 13220 13177 12748 13237 13239
subst 13182 13202 13183 13219 13240
subst 13182 13183 13016 13201 13241
refl 13179
law 13243
subst 13181 13178 13016 13242 13244
* 1 12552
= 12553 13246
s 193
= 5909 1
+ 216 51
+ 2779 51
= 13251 1
+ 51 11780
= 3032 216
refl 13253
law 13255
subst 13254 11780 216 11782 13256
spec 3191 51 11776
subst 13252 13253 3187 13257 13258
s 216
= 1 13251
+ 216 0
s 13262
+ 2779 0
s 13264
= 13265 193
add0 216
law 13267
refl 13263
law 13269
subst 13266 13262 216 13268 13270
addS 216 0
law 13272
subst 13252 13263 13260 13271 13273
refl 13250
law 13275
subst 13261 13250 13260 13274 13276
= 5909 193
refl 13248
law 13279
subst 13278 193 216 11799 13280
subst 13249 13260 13250 13277 13281
subst 13249 13250 3187 13259 13282
* 13248 13178
refl 13284
law 13285
subst 13247 13248 3187 13283 13286
subst 12554 13179 13017 13245 13287
subst 12554 13017 12562 13176 13288
subst 12554 12562 12565 13015 13289
subst 12549 193 5 12550 13290
mp 12543 12544 13291
intro 13292
mp 12540 1166 13293
intro 13294
gen 13295
mp 196 12533 13296
intro 13297
dne 13298
intro 13299
gen 13300
mp 454 12531 13301
intro 13302
spec 198 1 1166
imp 338 4662
spec 189 0 1166
spec 13305 1 13306
mp 338 13307 1166
mp 4661 13308 4691
intro 13309
mp 192 13304 13310
intro 13311
gen 13312
mp 446 13303 13313
intro 13314
imp 424 89
all 13316
= 7796 17
imp 13318 89
all 13319
imp 13320 89
imp 13321 89
imp 707 13322
imp 13323 89
imp 13324 89
all 13325
imp 13326 89
* 193 5
spec 408 13328 1166
spec 13327 17 13329
imp 715 89
all 13331
imp 13332 89
spec 13331 1 1166
imp 7803 715
* 487 1
+ 13336 5
= 13337 603
imp 13338 89
all 13339
imp 13340 89
imp 13341 89
imp 5392 13342
imp 13343 89
imp 13344 5401
all 13345
= 417 610
imp 13347 89
all 13348
imp 13349 89
imp 13350 89
imp 415 13351
imp 13352 89
= 610 426
imp 13354 89
all 13355
imp 13356 89
imp 13357 89
imp 415 13358
imp 13359 89
imp 13353 13360
all 13361
all 13362
spec 437 112 1166
spec 13363 17 13364
spec 13346 5 13365
spec 13335 1 13366
mp 424 13367 1166
mp 433 13334 13368
intro 13369
mp 13333 1166 13370
intro 13371
gen 13372
mp 13317 13330 13373
intro 13374
dne 13375
gen 13376
gen 13377
gen 13378
mp 444 13315 13379
intro 13380
mp 423 1166 7930
intro 13382
dne 13383
mp 415 1166 13384
mp 421 1166 1166
intro 13386
intro 13387
mp 423 1166 13388
intro 13389
dne 13390
spec 248 1 1166
= 1 7943
subst 13393 417 127 1166 7951
subst 5114 417 426 7952 13394
mp 427 13392 13395
intro 13396
mp 250 1166 13397
intro 13398
gen 13399
mp 420 13391 13400
intro 13401
dne 13402
mp 430 13385 13403
intro 13404
intro 13405
gen 13406
gen 13407
gen 13408
gen 13409
mp 438 13381 13410
intro 13411
= 397 168
imp 13413 89
all 13414
imp 13415 89
imp 13416 89
imp 395 13417
imp 13418 89
imp 13419 89
all 13420
imp 13421 89
imp 407 13422
all 13423
= 7 168
imp 13425 89
all 13426
imp 13427 89
+ 12534 5
= 13429 0
imp 13430 89
all 13431
imp 13432 89
imp 13433 89
imp 13428 13434
imp 13435 89
imp 13436 89
all 13437
imp 13438 89
ind 407
+ 58 0
= 13441 0
imp 13442 89
all 13443
imp 13444 89
imp 13445 89
imp 329 13446
imp 13447 89
spec 13437 0 1166
mp 329 1166 11741
* 193 0
+ 13451 0
= 13452 0
spec 13443 0 1166
* 6 0
+ 13455 0
= 13456 1
mul0 193
law 13458
add0 13451
law 13460
subst 13457 13451 0 13459 13461
mp 13453 13454 13462
intro 13463
mp 13445 13450 13464
intro 13465
mp 13448 13449 13466
intro 13467
mp 13439 13440 13468
+ 662 5
= 13470 232
imp 13471 89
all 13472
imp 13473 89
imp 13474 89
imp 10840 13475
imp 13476 89
imp 13477 89
all 13478
imp 13479 89
mp 401 1166 1166
intro 13481
intro 13482
mp 403 1166 13483
intro 13484
dne 13485
+ 7990 5
= 13487 652
imp 13488 89
all 13489
imp 13490 89
imp 13491 89
imp 10927 13492
imp 13493 89
imp 13494 89
all 13495
imp 13496 89
= 6 232
imp 13498 89
s 168
+ 13500 1
= 13501 652
imp 13502 89
all 13503
imp 13504 89
+ 662 168
= 13506 232
imp 13507 89
all 13508
imp 13509 89
imp 13510 89
imp 13505 13511
imp 13512 89
spec 13495 6 1166
imp 3743 89
= 5607 5
imp 13516 89
all 13517
imp 13518 89
imp 13515 13519
imp 1185 13520
spec 210 6 1166
spec 13521 232 13522
mp 7130 13523 1166
mp 13499 13524 1166
mp 13505 1166 13525
+ 396 6
= 13527 168
spec 13508 1 1166
+ 659 168
= 13530 1
s 397
s 7973
= 13533 193
refl 13532
law 13535
subst 13534 397 17 1166 13536
addS 396 5
law 13538
subst 13531 13532 168 13537 13539
mp 13528 13529 13540
intro 13541
mp 13510 13526 13542
intro 13543
mp 13513 13514 13544
intro 13545
mp 13497 1166 13546
intro 13547
+ 662 0
= 13549 232
imp 13550 89
all 13551
imp 13552 89
imp 13553 89
imp 8726 13554
imp 13555 89
spec 13495 0 1166
spec 329 112 1166
mp 8726 1166 13558
* 232 193
+ 13560 0
= 13561 168
spec 13551 193 1166
+ 8412 0
= 13564 1
+ 396 232
= 8257 1
+ 64 1
+ 64 168
= 13568 13569
= 1 652
= 1 168
refl 6
law 13573
subst 13572 6 232 1166 13574
refl 232
law 13576
subst 13571 232 6 13575 13577
+ 58 6
refl 13579
law 13580
subst 13570 6 232 13578 13581
subst 13567 13527 168 13540 13582
mulS 232 1
law 13584
add0 13560
law 13586
subst 13565 13560 13566 13585 13587
subst 13565 13566 168 13583 13588
mp 13562 13563 13589
intro 13590
mp 13553 13559 13591
intro 13592
mp 13556 13557 13593
intro 13594
mp 13497 1166 13595
intro 13596
mp 13499 13548 13597
intro 13598
dne 13599
mp 13497 1166 13600
intro 13601
gen 13602
mp 400 13486 13603
intro 13604
dne 13605
intro 13606
mp 403 1166 8148
intro 13608
dne 13609
mp 395 13607 13610
mp 13480 1166 13611
intro 13612
gen 13613
mp 406 1166 13614
intro 13615
dne 13616
intro 13617
gen 13618
mp 13424 13469 13619
gen 13620
mp 409 13412 13621
intro 13622
= 8 232
imp 13624 89
all 13625
imp 13626 89
imp 13627 377
imp 338 13628
all 13629
imp 13630 381
imp 13631 89
imp 13632 89
imp 338 13633
imp 13634 89
imp 13635 89
all 13636
imp 13637 89
imp 389 13638
all 13639
= 8 0
imp 13641 89
all 13642
imp 13643 89
imp 13644 377
imp 338 13645
all 13646
imp 13647 200
imp 13648 89
imp 13649 89
imp 338 13650
imp 13651 89
imp 13652 89
all 13653
imp 13654 89
ind 389
= 59 168
imp 13657 89
all 13658
imp 13659 89
imp 13644 13660
imp 338 13661
all 13662
imp 102 89
imp 13663 13664
imp 13665 89
imp 13666 89
imp 329 13667
imp 13668 89
spec 13653 193 1166
= 216 0
imp 13671 89
all 13672
imp 13673 89
spec 181 0 1166
imp 108 338
imp 334 13676
all 13677
spec 125 51 1166
spec 13678 1 13679
spec 13677 0 13680
mp 338 13681 1166
mp 13644 13682 1166
mp 13674 13675 13683
intro 13684
dne 13685
intro 13686
intro 13687
gen 13688
mp 13663 1166 13689
mp 102 13690 1743
intro 13691
mp 13666 13450 13692
intro 13693
mp 13669 13670 13694
intro 13695
mp 13655 13656 13696
= 8 652
imp 13698 89
all 13699
imp 13700 89
imp 13701 377
imp 338 13702
all 13703
imp 726 89
imp 13704 13705
imp 13706 89
imp 13707 89
imp 338 13708
imp 13709 89
imp 13710 89
all 13711
imp 13712 89
* 5 168
= 216 13714
imp 13715 89
all 13716
imp 13717 89
* 17 232
= 59 13719
imp 13720 89
all 13721
imp 13722 89
imp 13627 13723
imp 338 13724
all 13725
= 113 13714
imp 13727 89
all 13728
imp 13729 89
imp 13730 89
imp 13726 13731
imp 13732 89
imp 13733 89
imp 13718 13734
imp 13735 89
spec 13711 12993 1166
= 216 168
imp 13738 89
all 13739
imp 13740 89
spec 345 1 1166
spec 344 6 13742
mp 338 13743 1166
spec 329 5 1166
mp 13741 13744 13745
mp 13718 1166 13746
imp 13572 89
= 70 112
imp 13749 89
all 13750
imp 13751 89
= 70 148
imp 13753 89
all 13754
imp 13755 89
imp 13752 13756
spec 358 1 1166
spec 357 5 13758
spec 13757 168 13759
imp 470 522
imp 338 13761
spec 13762 1 1166
mp 338 13763 1166
spec 360 17 11050
spec 209 168 8506
mp 13627 13766 1166
mp 13748 13767 1166
mp 395 13765 13768
mp 373 13764 13769
mp 377 13760 13770
mp 13723 1166 13771
intro 13772
= 64 13714
spec 13721 5 1166
= 3671 13719
subst 1998 1 168 1166 2002
* 1 232
= 396 13778
spec 66 168 1166
spec 13779 5 13780
subst 13776 168 1 13777 13781
mp 13774 13775 13782
intro 13783
mp 13723 1166 13784
intro 13785
mp 13748 13773 13786
intro 13787
dne 13788
intro 13789
intro 13790
gen 13791
mp 13726 1166 13792
= 8 13714
imp 13794 89
all 13795
imp 13796 89
spec 6931 1 6932
spec 8667 12993 13798
mp 121 13799 1166
spec 368 1 1166
spec 367 6 13801
mp 13741 13802 13745
mp 13797 13800 13803
mp 13730 13793 13804
intro 13805
mp 13733 13747 13806
intro 13807
mp 13736 13737 13808
intro 13809
intro 13810
mp 121 1166 1166
intro 13812
intro 13813
mp 382 1166 13814
intro 13815
dne 13816
mp 121 13811 13817
intro 13818
mp 380 1166 1166
intro 13820
intro 13821
mp 382 1166 13822
intro 13823
dne 13824
mp 380 13819 13825
intro 13826
mp 383 1166 1166
intro 13828
intro 13829
mp 385 1166 13830
intro 13831
dne 13832
mp 383 13827 13833
intro 13834
mp 385 1166 7091
intro 13836
dne 13837
mp 338 13835 13838
intro 13839
mp 386 13840 1166
mp 13713 1166 13841
intro 13842
gen 13843
mp 388 1166 13844
intro 13845
dne 13846
intro 13847
gen 13848
mp 13640 13697 13849
gen 13850
mp 391 13623 13851
intro 13852
= 113 4617
imp 13854 89
all 13855
imp 13856 89
imp 4626 121
imp 13857 13858
spec 8668 4568 8669
spec 13859 59 13860
= 5 4568
spec 8513 4568 8514
= 1 4578
refl 4568
law 13865
subst 13864 4568 5 9217 13866
mp 13862 13863 13867
mp 4582 13861 13868
= 4618 148
imp 13870 89
all 13871
imp 13872 89
imp 338 13873
imp 4646 13874
= 147 10045
imp 13876 89
all 13877
imp 13878 89
imp 108 13879
imp 8718 13880
all 13881
= 1755 112
imp 13883 89
all 13884
imp 13885 89
* 244 17
+ 13887 1
= 13888 148
imp 13889 89
all 13890
imp 13891 89
imp 108 13892
imp 13886 13893
all 13894
all 13895
spec 157 5 1166
spec 13896 5 13897
spec 13882 51 13898
spec 13875 1 13899
mp 4636 13900 7124
mp 338 13901 1166
mp 4640 13869 13902
intro 13903
gen 13904
gen 13905
mp 369 13853 13906
intro 13907
+ 3033 1
= 13909 3031
imp 13910 89
all 13911
imp 13912 89
= 9913 18
imp 13914 89
all 13915
imp 13916 89
imp 13917 8665
all 13918
spec 166 5 1166
spec 13919 1 13920
spec 164 51 13921
= 169 3031
imp 13923 89
all 13924
imp 13925 89
= 13909 168
imp 13927 89
all 13928
imp 13929 89
+ 10197 1
= 13931 232
imp 13932 89
all 13933
imp 13934 89
= 13931 5
imp 13936 89
all 13937
imp 13938 89
imp 1185 13939
imp 13935 13940
+ 9365 1
= 13942 17
imp 13943 89
all 13944
imp 13945 89
= 13942 5
imp 13947 89
all 13948
imp 13949 89
imp 108 13950
imp 13946 13951
all 13952
spec 125 3031 1166
spec 13953 6 13954
spec 13941 11780 13955
= 3031 6
imp 3745 13939
spec 110 3031 1166
spec 13958 6 13959
subst 13572 6 2779 3762 13574
subst 3745 2779 6 13961 3038
mp 13957 13960 13962
mp 13930 13956 13963
= 7 3031
imp 13965 89
all 13966
imp 13967 89
= 233 168
imp 13969 89
all 13970
imp 13971 89
imp 186 1185
imp 13972 13973
spec 3804 193 3806
spec 13974 11780 13975
mp 173 13976 1166
= 193 11780
imp 11779 186
spec 110 193 1166
spec 13979 11780 13980
subst 11783 11780 216 11782 11797
subst 11779 216 11780 13982 11799
mp 13978 13981 13983
mp 13968 13977 13984
mp 13926 13964 13985
mp 13913 13922 13986
intro 13987
gen 13988
gen 13989
mp 362 13908 13990
intro 13991
= 9693 455
imp 13993 89
all 13994
imp 13995 89
* 112 64
= 13997 69
spec 13994 64 1166
* 127 9845
= 14000 1
* 347 5
* 10045 17
= 14003 3671
refl 14002
law 14005
subst 14004 347 17 1166 14006
= 1 14003
spec 10554 1 10555
spec 10080 5 14009
subst 14008 14002 13997 14010 14006
subst 14001 14002 69 14007 14011
mp 13998 13999 14012
intro 14013
mp 13996 1166 14014
intro 14015
gen 14016
mp 350 1166 14017
intro 14018
dne 14019
intro 14020
gen 14021
gen 14022
gen 14023
mp 359 13992 14024
intro 14025
+ 11336 1
= 14027 69
imp 14028 89
all 14029
imp 14030 89
= 216 11336
imp 14032 89
all 14033
imp 14034 89
= 14027 5
imp 14036 89
all 14037
imp 14038 89
imp 14039 338
imp 14035 14040
spec 13678 11336 13679
spec 14041 59 14042
= 51 11336
= 51 1
imp 14045 338
spec 110 51 1166
spec 14046 11336 14047
= 1 11336
refl 11336
law 14050
subst 14049 11336 51 11351 14051
mp 14044 14048 14052
mp 14035 14043 14053
= 14027 148
imp 14055 89
all 14056
imp 14057 89
imp 338 14058
imp 584 14059
= 8737 10045
imp 14061 89
all 14062
imp 14063 89
imp 108 14064
imp 466 14065
all 14066
spec 8752 5 8753
spec 14067 51 14068
spec 14060 1 14069
mp 334 14070 1166
mp 338 14071 1166
mp 14031 14054 14072
intro 14073
intro 14074
gen 14075
gen 14076
mp 346 14026 14077
intro 14078
imp 97 329
spec 175 0 1166
spec 14080 1 14081
mp 97 14082 4667
gen 14083
mp 330 14079 14084
intro 14085
= 1060 1052
imp 1049 14087
= 1060 1060
imp 1058 14089
imp 14090 89
imp 14088 14091
imp 14092 89
spec 322 1060 1166
mp 1049 1166 1166
intro 14095
dne 14096
intro 14097
mp 14088 1166 14098
refl 1060
law 14100
intro 14101
mp 14090 14099 14102
intro 14103
mp 14093 14094 14104
intro 14105
mp 324 1166 14106
intro 14107
= 1052 1052
imp 1049 14109
= 1052 1060
imp 1058 14111
imp 14112 89
imp 14110 14113
imp 14114 89
spec 322 1052 1166
refl 1052
law 14117
intro 14118
mp 14110 1166 14119
= 255 51
imp 14121 89
all 14122
imp 14123 89
spec 181 51 1166
imp 108 1049
imp 259 14126
all 14127
spec 125 254 1166
spec 14128 1 14129
spec 14127 51 14130
mp 1049 14131 1166
mp 1058 14132 1166
mp 14124 14125 14133
intro 14134
dne 14135
intro 14136
mp 14112 14120 14137
intro 14138
mp 14115 14116 14139
intro 14140
mp 324 1166 14141
intro 14142
mp 2355 14108 14143
intro 14144
dne 14145
gen 14146
mp 325 14086 14147
intro 14148
= 0 224
imp 14150 89
all 14151
imp 14152 89
imp 14153 89
imp 222 14154
imp 14155 89
= 0 246
imp 14157 89
all 14158
imp 14159 89
imp 14160 89
imp 243 14161
imp 14162 89
= 0 296
imp 14164 89
all 14165
imp 14166 89
imp 14167 89
imp 294 14168
imp 14169 89
imp 287 14170
imp 14163 14171
imp 237 14172
all 14173
all 14174
all 14175
imp 14156 89
imp 14176 14177
imp 14178 89
imp 14179 89
imp 14156 14180
imp 14181 89
imp 14182 89
all 14183
imp 14184 89
spec 319 0 1166
* 51 0
s 14187
= 216 14188
imp 14189 89
all 14190
imp 14191 89
* 1 14188
+ 14193 0
= 0 14194
imp 14195 89
all 14196
imp 14197 89
imp 14198 89
imp 14192 14199
imp 14200 89
* 232 0
s 14202
= 169 14203
imp 14204 89
all 14205
imp 14206 89
* 1 14203
+ 14208 17
= 0 14209
imp 14210 89
all 14211
imp 14212 89
imp 14213 89
imp 14207 14214
imp 14215 89
* 288 0
s 14217
= 7 14218
imp 14219 89
all 14220
imp 14221 89
* 1 14218
+ 14223 5
= 0 14224
imp 14225 89
all 14226
imp 14227 89
imp 14228 89
imp 14222 14229
imp 14230 89
imp 287 14231
imp 14216 14232
imp 237 14233
all 14234
all 14235
all 14236
imp 14201 89
imp 14237 14238
imp 14239 89
imp 14240 89
imp 14201 14241
imp 14242 89
spec 14183 0 1166
= 3513 14188
spec 14190 0 1166
= 3513 1
= 1 14188
= 14188 193
mul0 51
law 14250
refl 14188
law 14252
subst 14249 14187 0 14251 14253
subst 14248 14188 51 14254 14253
subst 14247 51 14188 14255 3517
mp 14245 14246 14256
intro 14257
mp 14192 1166 14258
* 0 14188
+ 14260 0
= 0 14261
spec 14196 0 1166
= 1 14261
= 14261 1
+ 0 0
add0 0
law 14267
= 14261 11785
= 14260 1
* 0 51
spec 49 51 1166
= 14260 48
refl 14260
law 14274
subst 14273 14188 51 14254 14275
subst 14270 14271 0 14272 14276
refl 14261
law 14278
subst 14269 14260 0 14277 14279
subst 14265 14266 0 14268 14280
subst 14264 14261 0 14281 14279
mp 14262 14263 14282
intro 14283
mp 14198 14259 14284
intro 14285
mp 14201 1166 14286
mp 14237 1166 1500
mp 14201 14288 14286
intro 14289
mp 14240 14287 14290
intro 14291
mp 14243 14244 14292
intro 14293
mp 14185 14186 14294
intro 14295
mp 321 14149 14296
intro 14297
spec 3804 1 3806
spec 10819 5 14299
spec 7520 1 7521
mp 108 14301 1166
mp 187 14302 1166
mp 186 14300 14303
mp 204 14304 1166
mp 7171 7172 14305
intro 14306
dne 14307
intro 14308
intro 14309
gen 14310
gen 14311
mp 215 14298 14312
intro 14313
mp 192 13304 1166
spec 1336 1 1166
+ 652 5
= 14317 1
= 1 133
refl 135
law 14320
subst 14319 135 17 1166 14321
subst 1779 17 135 14322 1895
= 14317 128
+ 51 6938
+ 112 193
+ 127 6
= 1 14327
= 14327 1
+ 112 216
+ 127 2779
= 14331 1
+ 51 113
+ 51 6748
= 14334 216
spec 9586 1 9587
refl 14333
law 14337
subst 14335 113 6938 14336 14338
+ 127 216
+ 51 128
= 14340 14341
spec 9598 51 9599
spec 14342 1 14343
subst 14332 14333 14325 14339 14344
= 14327 128
refl 14326
law 14347
subst 14346 193 216 11799 14348
subst 14329 14330 14325 14345 14349
subst 14328 14326 14325 14350 14348
+ 9990 1
+ 9339 5
= 14353 1
+ 9339 1
= 14355 14341
spec 3192 112 3193
spec 14356 1 14357
subst 14354 14333 14325 14339 14358
= 14317 13
refl 233
law 14361
subst 14360 232 9990 10215 14362
subst 14318 14352 14325 14359 14363
subst 14318 14325 14326 14351 14364
subst 14324 193 5 12550 14365
subst 14318 135 17 14323 14366
mp 1171 14316 14367
intro 14368
mp 1338 1166 14369
intro 14370
gen 14371
mp 196 14315 14372
intro 14373
dne 14374
mp 1174 1166 14375
intro 14376
= 112 113
= 1 10201
refl 3748
law 14380
subst 14379 3748 17 12168 14381
subst 14378 0 1 4691 14382
subst 1177 25 5 1166 14383
mp 37 1166 14384
intro 14385
dne 14386
mp 1174 1166 14387
intro 14388
mp 192 14377 14389
intro 14390
dne 14391
mp 1174 1166 14392
intro 14393
gen 14394
mp 107 1166 14395
intro 14396
dne 14397
intro 14398
intro 14399
gen 14400
gen 14401
mp 211 14314 14402
intro 14403
= 8 168
imp 14405 89
all 14406
imp 14407 89
imp 848 14408
all 14409
imp 206 14410
all 14411
imp 97 89
imp 14413 13644
all 14414
ind 206
mp 97 1166 4667
intro 14417
dne 14418
intro 14419
gen 14420
mp 14415 14416 14421
= 25 232
imp 14423 89
all 14424
imp 14425 89
spec 175 1 1166
spec 174 17 14427
imp 13705 470
spec 14429 1 1166
imp 726 5899
spec 175 17 1166
spec 14431 1 14432
mp 121 14433 1166
subst 1195 193 5 12550 14434
mp 1174 1166 14435
intro 14436
mp 381 14430 14437
mp 373 14428 14438
subst 13701 193 5 12550 14439
mp 14426 1166 14440
intro 14441
gen 14442
mp 196 14315 14443
intro 14444
dne 14445
mp 14408 1166 14446
intro 14447
spec 97 6 1166
subst 13627 0 1 4691 14449
mp 14408 1166 14450
intro 14451
mp 192 14448 14452
intro 14453
dne 14454
intro 14455
gen 14456
intro 14457
gen 14458
mp 14412 14422 14459
mp 207 14404 14460
intro 14461
= 193 0
imp 14463 89
= 6 193
imp 14465 89
all 14466
imp 14467 89
imp 14464 14468
imp 198 14469
all 14470
= 0 0
imp 14472 89
= 0 193
imp 14474 89
all 14475
imp 14476 89
imp 14473 14477
ind 198
mp 14472 1166 4670
intro 14480
dne 14481
intro 14482
mp 14478 14479 14483
= 193 193
spec 14466 1 1166
refl 193
law 14487
mp 14485 14486 14488
intro 14489
intro 14490
intro 14491
gen 14492
mp 14471 14484 14493
mp 199 14462 14494
intro 14495
mp 186 14300 1166
spec 109 5 4593
subst 2124 5 1 1166 2156
mp 1998 14498 14499
mp 204 14497 14500
mp 7171 7172 14501
intro 14502
intro 14503
gen 14504
gen 14505
mp 190 14496 14506
intro 14507
nz 1
law 14509
+ 5 193
= 14511 3746
+ 1 6
= 14513 11785
= 6 0
imp 14514 14515
+ 1 168
= 14517 13
= 168 5
imp 14518 14519
all 14520
spec 46 193 1166
spec 14521 0 14522
spec 14516 5 14523
+ 17 6
= 14525 1
= 1 3748
refl 3746
law 14528
subst 14527 3746 5 3752 14529
subst 11759 5 3746 14530 1166
+ 17 2779
= 14532 1
spec 2520 1 2526
subst 14533 3190 11756 11766 14534
= 14525 25
refl 14511
law 14537
subst 14536 193 216 11799 14538
subst 14526 10679 11756 14535 14539
subst 14526 11756 7 11774 14540
subst 14526 7 3746 14531 14541
mp 14512 14524 14542
mp 14463 14510 14543
mp 89 1166 14544
intro 14545
gen 14546
mp 179 1166 14547
intro 14548
dne 14549
intro 14550
gen 14551
mp 182 14508 14552
intro 14553
spec 13970 1 1166
+ 232 5
= 14556 193
= 1 135
refl 25
law 14559
subst 14558 25 5 1166 14560
subst 2124 5 25 14561 2156
= 14556 1
+ 51 42
s 25
s 135
= 1 14566
= 14566 1
+ 42 51
+ 5 112
+ 14570 51
= 14571 1
+ 1 2794
spec 10680 17 10682
+ 1 3033
+ 5 10197
= 14576 8
refl 14575
law 14578
subst 14577 3033 2794 12163 14579
+ 14570 1
= 14581 2522
spec 22 17 9142
spec 14582 51 14583
subst 14572 14575 14573 14580 14584
subst 14572 14573 14564 14574 14585
s 42
= 1 14571
+ 42 0
s 14589
+ 14570 0
s 14591
= 14592 193
add0 42
law 14594
refl 14590
law 14596
subst 14593 14589 42 14595 14597
addS 42 0
law 14599
subst 14572 14590 14587 14598 14600
refl 14569
law 14602
subst 14588 14569 14587 14601 14603
= 14566 193
spec 6939 1 6940
refl 14565
law 14607
subst 14605 25 42 14606 14608
subst 14568 14587 14569 14604 14609
subst 14568 14569 14564 14586 14610
subst 14567 14565 14564 14611 14608
+ 9990 5
= 14613 1
+ 51 135
= 14615 216
refl 2519
law 14617
subst 14616 25 42 14606 14618
= 14352 14333
spec 3192 17 3193
spec 14620 1 14621
subst 14614 2519 14564 14619 14622
= 14556 13
refl 169
law 14625
subst 14624 168 2794 12178 14626
subst 14563 3686 14564 14623 14627
subst 14563 14564 14565 14612 14628
subst 14557 25 5 14562 14629
mp 170 14555 14630
intro 14631
mp 13972 1166 14632
intro 14633
gen 14634
mp 107 1166 14635
intro 14636
dne 14637
intro 14638
gen 14639
gen 14640
mp 176 14554 14641
intro 14642
spec 130 1 1166
+ 113 5
= 14645 18
= 9913 113
= 6748 112
imp 14647 14648
= 6617 8
= 6616 5
imp 14650 14651
all 14652
spec 40 113 1166
spec 14653 17 14654
spec 14649 5 14655
+ 6748 17
= 14657 1
+ 1 14570
+ 133 5
= 1 14660
= 14660 1
+ 17 127
+ 14663 5
= 14664 1
+ 5 6938
spec 32 112 9455
+ 17 6748
= 14668 25
refl 2522
law 14670
subst 14669 113 6938 14336 14671
+ 14663 1
+ 17 128
= 14673 14674
spec 3111 112 3112
spec 14675 1 14676
subst 14665 2522 14666 14672 14677
subst 14665 14666 14659 14667 14678
= 14660 13
spec 9586 5 9587
refl 159
law 14682
subst 14680 135 14570 14681 14683
subst 14662 14581 14659 14679 14684
subst 14661 159 14659 14685 14683
+ 6938 5
+ 5 127
+ 14688 17
= 14689 1
+ 1 135
+ 5 133
= 14692 8
refl 14691
law 14694
subst 14693 135 14570 14681 14695
+ 14688 1
= 14697 9607
spec 22 112 9142
spec 14698 5 14699
subst 14690 14691 14659 14696 14700
= 14657 42
refl 14645
law 14703
subst 14702 113 6938 14336 14704
subst 14658 14687 14659 14701 14705
subst 14658 14659 159 14686 14706
subst 14658 159 18 1166 14707
mp 14646 14656 14708
mp 114 14644 14709
intro 14710
mp 132 1166 14711
intro 14712
gen 14713
mp 162 1166 14714
intro 14715
dne 14716
intro 14717
gen 14718
gen 14719
gen 14720
mp 167 14643 14721
intro 14722
* 244 112
+ 14724 1
= 14725 146
imp 14726 89
all 14727
imp 14728 89
* 603 127
+ 14730 1
= 14731 14724
imp 14732 89
all 14733
imp 14734 89
+ 9822 9693
+ 14724 14736
= 14737 146
spec 14733 14736 1166
+ 9846 64
+ 14730 14740
= 14741 10338
= 1 8986
refl 566
law 14744
subst 14743 566 127 1166 14745
subst 5059 127 566 14746 5245
* 8986 5
+ 9846 14748
+ 14730 14749
* 8986 1
= 14750 14751
= 1 6748
refl 113
law 14754
subst 14753 113 17 1166 14755
subst 1779 17 113 14756 1895
= 14750 1
+ 9822 9961
+ 9027 14759
+ 64 14760
* 566 113
* 8986 6748
= 1 14763
= 14763 1
+ 5 244
* 14766 6938
+ 17 603
* 14768 14688
= 14769 1
+ 64 9822
+ 9027 9961
+ 14771 14772
+ 9845 9846
* 127 603
+ 9046 14775
+ 14774 14776
= 14777 1
+ 9822 14772
+ 64 14779
+ 9846 14776
+ 9845 14781
= 14782 9864
+ 9846 9073
+ 9046 11201
= 14784 14785
spec 12222 9027 12223
spec 14786 9961 14787
refl 14780
law 14789
subst 14783 14779 14760 14788 14790
+ 14774 1
+ 9845 11201
= 14792 14793
spec 9981 9822 9982
spec 14794 14772 14795
subst 14778 14780 14761 14791 14796
* 5 6938
* 244 6938
+ 14798 14799
* 17 14688
* 603 14688
+ 14801 14802
= 14803 1
+ 14771 14799
+ 14774 14802
= 14806 14792
= 14802 1
+ 9355 14724
+ 9666 14730
= 14810 1
+ 9027 14724
+ 9046 14730
= 14813 9073
spec 9673 112 9674
refl 14812
law 14816
subst 14814 14724 9961 14815 14817
+ 1 14730
= 14810 14819
refl 14809
law 14821
subst 14820 9355 9027 9675 14822
subst 14811 14812 14772 14818 14823
* 603 8
+ 9666 9672
= 14825 14826
* 610 8
* 610 5
+ 14829 12366
= 14828 14830
all 14831
spec 74 244 1166
spec 14832 1 14833
spec 14827 112 14834
subst 14808 14809 14772 14824 14835
refl 14805
law 14837
subst 14807 14799 14772 14836 14838
+ 1 14802
= 14803 14840
= 14801 1
+ 59 9822
+ 69 9846
= 14844 12042
refl 14843
law 14846
subst 14845 59 64 11256 14847
spec 9208 1 9209
spec 72 112 14849
subst 14842 14843 14771 14848 14850
refl 14800
law 14852
subst 14841 14798 14771 14851 14853
subst 14804 14805 14773 14839 14854
* 14768 1
+ 70 9672
= 14856 14857
* 135 1
+ 347 59
= 14859 14860
all 14861
spec 80 5 1166
spec 14862 244 14863
spec 14858 6938 14864
subst 14770 14800 14773 14855 14865
subst 14770 14773 14761 14797 14866
* 14766 113
* 14768 6748
= 14869 14856
refl 14868
law 14871
subst 14870 113 6938 14336 14872
* 1 6748
= 14763 14874
spec 9301 5 9302
refl 14762
law 14877
subst 14875 566 14766 14876 14878
subst 14765 14868 14767 14873 14879
subst 14765 14767 14761 14867 14880
subst 14764 14762 14761 14881 14878
+ 9027 9822
+ 64 14883
+ 9961 14884
+ 9046 9846
+ 9845 14886
+ 14775 14887
= 14888 1
+ 9961 14883
+ 64 14890
+ 14775 14886
+ 9845 14892
= 14893 9864
= 14892 1
+ 9961 9822
+ 9027 14896
+ 14775 9846
+ 9046 14898
= 14899 9073
+ 14775 1
+ 1 14775
= 14901 14902
spec 15 9961 1166
spec 14903 9822 14904
refl 14897
law 14906
subst 14900 14896 14759 14905 14907
+ 14775 9073
+ 9046 14901
= 14909 14910
* 244 610
+ 14912 8
+ 14912 1
+ 5 14914
= 14913 14915
all 14916
spec 34 9961 1166
spec 14917 9027 14918
spec 14911 9822 14919
subst 14895 14897 14760 14908 14920
refl 14891
law 14922
subst 14894 14890 14760 14921 14923
+ 14775 9864
+ 9845 14901
= 14925 14926
spec 14917 64 14918
spec 14927 14883 14928
subst 14889 14891 14761 14924 14929
* 566 1
+ 9822 14931
+ 9961 14932
+ 14775 14749
= 14934 14901
= 14749 1
+ 64 9027
+ 9822 14937
+ 9845 9046
+ 9846 14939
= 14940 1
+ 9822 9027
+ 64 14942
+ 9846 9046
+ 9845 14944
= 14945 9864
spec 12043 9027 12044
refl 14943
law 14948
subst 14946 14942 14883 14947 14949
+ 9846 9864
= 14951 14793
spec 12222 64 12223
spec 14952 9027 14953
subst 14941 14943 14884 14950 14954
= 14749 11201
= 14748 1
* 14766 1
* 14768 5
= 14959 1
+ 59 9355
+ 69 9666
= 14962 1
+ 64 9355
+ 9845 9666
= 14965 9864
refl 14964
law 14967
subst 14966 9355 9027 9675 14968
= 14962 9679
refl 14961
law 14971
subst 14970 59 64 11256 14972
subst 14963 14964 14937 14969 14973
spec 14858 1 14864
subst 14960 14961 14937 14974 14975
= 14748 64
refl 14931
law 14978
subst 14977 566 14766 14876 14979
subst 14957 14958 14937 14976 14980
refl 14932
law 14982
subst 14956 14931 14937 14981 14983
subst 14936 14938 14884 14955 14984
refl 14933
law 14986
subst 14935 14932 14884 14985 14987
+ 1 14749
= 14750 14989
+ 14724 14932
refl 14991
law 14992
subst 14990 14724 9961 14815 14993
subst 14758 14933 14885 14988 14994
subst 14758 14885 14761 14930 14995
subst 14758 14761 14762 14882 14996
subst 14752 113 17 14757 14997
subst 14742 566 127 14747 14998
mp 14738 14739 14999
intro 15000
mp 14735 1166 15001
intro 15002
gen 15003
mp 116 1166 15004
intro 15005
dne 15006
mp 14729 1166 15007
intro 15008
gen 15009
mp 131 1166 15010
intro 15011
dne 15012
intro 15013
intro 15014
gen 15015
gen 15016
gen 15017
gen 15018
mp 158 14723 15019
intro 15020
+ 244 112
+ 15022 1
= 15023 133
imp 15024 89
all 15025
imp 15026 89
+ 603 127
+ 15028 1
= 15029 15022
imp 15030 89
all 15031
imp 15032 89
+ 15022 8
= 15034 133
spec 15031 8 1166
+ 15028 18
= 15037 6938
+ 8986 1
= 15037 15039
= 15037 1
+ 112 244
+ 5 15042
+ 1 15043
+ 566 113
+ 8986 6748
= 1 15046
= 15046 1
+ 14766 6938
+ 14768 14688
= 15050 1
+ 1 15042
+ 5 15052
spec 32 15042 9455
+ 244 6938
+ 5 15055
+ 603 14688
+ 17 15057
= 15058 25
= 15057 1
+ 1 15022
+ 5 15028
= 15062 8
spec 9301 112 9302
refl 15061
law 15065
subst 15063 15022 15042 15064 15066
+ 603 8
+ 5 6677
= 15068 15069
+ 610 8
+ 5 6692
= 15071 15072
all 15073
spec 34 244 1166
spec 15074 1 15075
spec 15070 112 15076
subst 15060 15061 15052 15067 15077
refl 15056
law 15079
subst 15059 15055 15052 15078 15080
+ 14768 1
+ 17 6677
= 15082 15083
spec 3111 244 3112
spec 15084 6938 15085
subst 15051 15056 15053 15081 15086
subst 15051 15053 15044 15054 15087
+ 14766 113
+ 14768 6748
= 15090 15082
refl 15089
law 15092
subst 15091 113 6938 14336 15093
+ 1 6748
= 15046 15095
refl 15045
law 15097
subst 15096 566 14766 14876 15098
subst 15048 15089 15049 15094 15099
subst 15048 15049 15044 15088 15100
subst 15047 15045 15044 15101 15098
+ 15042 13
+ 127 603
+ 15104 9151
= 15105 1
+ 1 14766
+ 112 15107
+ 5 14768
+ 127 15109
= 15110 1
+ 112 14766
+ 1 15112
+ 127 14768
+ 5 15114
= 15115 8
+ 127 25
= 15117 14674
spec 9598 5 9599
spec 15118 244 15119
refl 15113
law 15121
subst 15116 15112 15043 15120 15122
spec 9608 14766 9609
subst 15111 15113 15044 15123 15124
+ 244 13
+ 112 15126
+ 603 9151
+ 127 15128
= 15129 128
= 15128 1
+ 1 566
+ 5 8986
= 15133 8
refl 15132
law 15135
subst 15134 566 14766 14876 15136
spec 15070 5 15076
subst 15131 15132 15107 15137 15138
refl 15127
law 15140
subst 15130 15126 15107 15139 15141
+ 15104 1
+ 127 6677
= 15143 15144
+ 566 1
= 15146 9595
all 15147
spec 23 112 1166
spec 15148 244 15149
spec 15145 13 15150
subst 15106 15127 15108 15142 15151
subst 15106 15108 15044 15125 15152
+ 15042 8
+ 15104 18
= 15155 15143
refl 15154
law 15157
subst 15156 8 13 9401 15158
+ 1 18
= 15037 15160
refl 15034
law 15162
subst 15161 15022 15042 15064 15163
subst 15041 15154 15103 15159 15164
subst 15041 15103 15044 15153 15165
subst 15041 15044 15045 15102 15166
subst 15040 113 17 14757 15167
subst 15038 566 127 14747 15168
mp 15035 15036 15169
intro 15170
mp 15033 1166 15171
intro 15172
gen 15173
mp 116 1166 15174
intro 15175
dne 15176
mp 15027 1166 15177
intro 15178
gen 15179
mp 131 1166 15180
intro 15181
dne 15182
intro 15183
intro 15184
gen 15185
gen 15186
gen 15187
gen 15188
mp 145 15021 15189
intro 15190
= 9606 17
spec 13884 8 1166
+ 244 18
= 15194 1
= 15194 13
= 1 6616
subst 15197 6748 112 1166 6755
refl 112
law 15199
subst 11005 112 6748 15198 15200
+ 1 14688
+ 6616 5
= 1 15203
= 15203 1
+ 6935 5
= 15206 1
+ 5 7975
spec 32 127 9455
+ 17 566
= 15210 25
spec 9366 1 9367
refl 9607
law 15213
subst 15211 128 7975 15212 15214
+ 6935 1
+ 17 1755
= 15216 15217
spec 3111 127 3112
spec 15218 1 15219
subst 15207 9607 15208 15215 15220
subst 15207 15208 15202 15209 15221
= 15203 13
spec 9366 5 9367
refl 9913
law 15225
subst 15223 6748 14688 15224 15226
subst 15205 14697 15202 15222 15227
subst 15204 9913 15202 15228 15226
+ 127 13
+ 244 9151
= 15231 1
+ 5 6616
= 15233 8
refl 15095
law 15235
subst 15234 6748 14688 15224 15236
all 15070
spec 34 127 1166
spec 15238 1 15239
spec 9597 5 15240
subst 15232 15095 15202 15237 15241
= 15194 1755
refl 9606
law 15244
subst 15243 8 13 9401 15245
subst 15195 15230 15202 15242 15246
subst 15195 15202 9913 15229 15247
subst 15196 6748 112 15201 15248
subst 15195 113 17 14757 15249
mp 15192 15193 15250
intro 15251
mp 13886 1166 15252
intro 15253
gen 15254
mp 116 1166 15255
intro 15256
dne 15257
mp 8665 1166 15258
intro 15259
gen 15260
mp 116 1166 15261
intro 15262
dne 15263
intro 15264
intro 15265
gen 15266
gen 15267
gen 15268
mp 126 15191 15269
intro 15270
= 3746 1
spec 106 0 1166
= 3748 1
subst 15274 5 1 1166 3752
mp 15272 15273 15275
intro 15276
intro 15277
gen 15278
gen 15279
mp 111 15271 15280
intro 15281
= 11780 193
spec 100 51 1166
= 1 6
subst 15285 193 216 11799 14488
subst 11784 216 193 15286 11782
mp 15283 15284 15287
intro 15288
gen 15289
mp 103 15282 15290
intro 15291
spec 95 1 1166
spec 3 1 1166
mp 3 15293 15294
intro 15295
gen 15296
mp 98 15292 15297
intro 15298
= 11785 1
spec 90 0 1166
mp 15300 15301 11789
intro 15302
gen 15303
mp 93 15299 15304
intro 15305
* 69 193
* 5 193
* 17 15308
= 15307 15309
imp 84 15310
all 15311
* 59 0
* 1 0
* 5 15314
= 15313 15315
ind 84
* 69 0
= 15318 1
* 5 0
* 17 0
= 15321 70
= 1 15320
mul0 1
law 15324
refl 15314
law 15326
subst 15323 15314 0 15325 15327
refl 15320
law 15329
subst 15322 0 15314 15328 15330
= 1 15321
mul0 5
law 15333
subst 15332 15320 0 15334 15330
subst 4661 15320 15315 15331 15335
mul0 59
law 15337
subst 15319 0 15315 15336 15338
mp 15316 15317 15339
* 455 6
= 15341 1
+ 82 69
* 455 5
+ 15344 455
= 15345 1
+ 83 69
+ 12473 455
= 15348 1
+ 59 5
* 17 15350
+ 69 17
* 112 15352
= 15353 347
* 17 6
= 1 15355
mulS 5 1
law 15357
refl 15308
law 15359
subst 15356 15308 15350 15358 15360
refl 15351
law 15362
subst 15354 15350 15308 15361 15363
= 1 15353
+ 69 1
* 112 15366
+ 12473 347
= 15367 15368
spec 10048 59 10049
spec 15369 5 15370
subst 15365 15351 15347 15371 15363
subst 15349 15351 15309 15364 15372
= 15345 11561
refl 15343
law 15375
subst 15374 82 83 1166 15376
subst 15346 15347 15309 15373 15377
mulS 69 1
law 15379
subst 15342 15343 15309 15378 15380
intro 15381
gen 15382
mp 15312 15340 15383
gen 15384
gen 15385
mp 87 15306 15386
intro 15387
+ 112 17
* 15389 5
= 15390 1
* 1 18
* 5 15389
= 15393 1
+ 3671 64
+ 9822 9845
= 15396 1
+ 70 64
+ 148 9845
+ 148 1
= 15399 15400
spec 66 1 1166
spec 65 5 15402
refl 15398
law 15404
subst 15401 64 59 15403 15405
+ 1 9845
= 15396 15407
spec 65 17 15402
refl 15395
law 15410
subst 15408 3671 70 15409 15411
subst 15397 15398 77 15406 15412
* 5 113
+ 9822 59
= 15414 15415
spec 73 17 9245
spec 15416 5 15417
subst 15394 15395 77 15413 15418
* 15389 1
* 1 15389
= 15420 15421
spec 66 18 1166
spec 15422 1 15423
subst 15391 15392 77 15419 15424
gen 15425
gen 15426
gen 15427
mp 81 15388 15428
intro 15429
* 17 14511
* 17 193
+ 69 15432
= 15431 15433
imp 72 15434
all 15435
* 5 11785
+ 59 15320
= 15437 15438
ind 72
* 17 3746
= 15441 1
= 69 1
+ 59 0
+ 69 0
= 15445 15366
refl 15444
law 15447
subst 15446 0 15320 15335 15448
= 1 15445
add0 59
law 15451
subst 15450 15444 59 15452 15448
subst 15443 15444 15438 15449 15453
= 15441 70
refl 15437
law 15456
subst 15455 11785 1 11789 15457
subst 15442 59 15438 15454 15458
mp 15439 15440 15459
* 112 14525
= 15461 1
* 17 9
s 18
* 112 15464
= 15465 1
+ 68 17
* 112 18
+ 15468 112
= 15469 1
+ 71 17
+ 455 148
+ 15472 112
= 15473 1
+ 70 17
+ 69 15475
+ 148 112
+ 455 15477
= 15478 4647
* 112 6
= 1 15480
mulS 17 1
law 15482
refl 15432
law 15484
subst 15481 15432 15475 15483 15485
refl 15476
law 15487
subst 15479 15475 15432 15486 15488
+ 15472 1
+ 455 15400
= 15490 15491
+ 9817 5
+ 15493 1
+ 9817 8
= 15494 15495
all 15496
spec 23 69 1166
spec 15497 70 15498
spec 15492 17 15499
subst 15474 15476 15433 15489 15500
= 15469 6938
refl 15467
law 15503
subst 15502 68 71 1166 15504
subst 15470 15471 15433 15501 15505
mulS 17 8
law 15507
subst 15466 15467 15433 15506 15508
= 15461 347
addS 5 1
law 15511
refl 15431
law 15513
subst 15510 14511 9 15512 15514
subst 15462 15463 15433 15509 15515
intro 15516
gen 15517
mp 15436 15460 15518
gen 15519
gen 15520
mp 75 15430 15521
intro 15522
= 15308 13328
imp 65 15524
all 15525
= 15314 48
ind 65
= 15320 1
* 0 5
= 1 15530
spec 49 1 1166
refl 48
law 15533
subst 15531 48 0 15532 15534
subst 15529 0 48 15535 15325
mp 15527 15528 15536
= 15355 1
= 15352 1
+ 64 5
* 6 17
= 1 15541
spec 62 1 1166
spec 61 5 15543
refl 13328
law 15545
subst 15542 13328 15540 15544 15546
= 15352 42
refl 15350
law 15549
subst 15548 59 64 1166 15550
subst 15539 15540 13328 15547 15551
subst 15538 15350 13328 15552 15358
intro 15553
gen 15554
mp 15526 15537 15555
gen 15556
mp 67 15523 15557
intro 15558
* 6 193
+ 15308 193
= 15560 15561
imp 61 15562
all 15563
+ 15314 0
= 13451 15565
ind 61
= 13455 1
+ 15320 0
= 1 15569
add0 15314
law 15571
refl 15565
law 15573
subst 15570 15565 15314 15572 15574
subst 4661 15314 15565 15575 15328
subst 15568 0 15565 15576 13459
mp 15566 15567 15577
* 168 6
= 15579 1
+ 12007 168
= 15581 1
+ 60 6
+ 69 5
+ 15584 168
= 15585 1
+ 60 5
s 15587
+ 15584 17
s 15589
= 15590 1
+ 15350 1
s 15592
+ 15352 5
s 15594
= 15595 1
+ 15350 193
+ 15352 6
= 15598 14513
refl 15597
law 15600
subst 15599 15350 15308 15361 15601
= 1 15598
addS 15350 1
law 15604
subst 15603 15597 15593 15605 15601
subst 15596 15597 15561 15602 15606
= 15590 193
+ 15584 1
+ 15366 5
= 15609 15610
+ 549 1
+ 4647 5
= 15612 15613
all 15614
spec 29 59 1166
spec 15615 1 15616
spec 15611 5 15617
refl 15588
law 15619
subst 15608 15587 15592 15618 15620
subst 15591 15593 15561 15607 15621
addS 60 5
law 15623
subst 15586 15588 15561 15622 15624
= 15581 14517
subst 15626 58 60 1166 13581
subst 15582 15583 15561 15625 15627
mulS 6 1
law 15629
subst 15580 13579 15561 15628 15630
intro 15631
gen 15632
mp 15564 15578 15633
gen 15634
mp 63 15559 15635
intro 15636
* 51 193
= 15638 193
imp 56 15639
all 15640
= 14187 0
ind 56
mp 15642 15643 14251
* 51 6
= 15645 1
+ 55 51
+ 217 51
= 15648 1
+ 55 0
s 15650
+ 217 0
s 15652
= 15653 1
s 55
= 218 193
refl 15655
law 15657
subst 15656 55 1 1166 15658
= 15653 193
add0 55
law 15661
refl 15651
law 15663
subst 15660 15650 55 15662 15664
subst 15654 15655 193 15659 15665
addS 55 0
law 15667
subst 15649 15651 193 15666 15668
mulS 51 1
law 15670
subst 15646 15647 193 15669 15671
intro 15672
gen 15673
mp 15641 15644 15674
mp 57 15637 15675
intro 15676
= 4568 1
+ 15314 1
+ 15320 5
= 15680 1
= 15680 13
refl 15679
law 15683
subst 15682 15314 0 15325 15684
subst 15681 2 1 15294 15685
mulS 1 0
law 15687
subst 15678 15679 1 15686 15688
gen 15689
mp 54 15677 15690
intro 15691
* 0 193
= 15693 0
imp 49 15694
all 15695
= 4692 0
ind 49
mp 15697 15698 4695
* 0 6
= 15700 1
+ 48 0
+ 15530 0
= 15703 1
add0 48
law 15705
subst 15704 48 0 1166 15706
mulS 0 1
law 15708
subst 15701 15702 0 15707 15709
intro 15710
gen 15711
mp 15696 15699 15712
mp 50 15692 15713
intro 15714
= 113 25
imp 15716 2059
= 128 8
= 127 5
imp 15718 15719
all 15720
spec 40 17 1166
spec 15721 5 15722
spec 15717 1 15723
= 135 1
= 14570 1
spec 14 5 11781
subst 15726 13 8 15727 1166
subst 15725 42 8 15728 14606
mp 36 15724 15729
intro 15730
gen 15731
gen 15732
gen 15733
mp 47 15715 15734
intro 15735
+ 17 193
= 15737 14511
imp 15738 37
imp 38 15739
all 15740
= 3746 11785
imp 15742 104
ind 38
subst 15274 11785 1 11789 1166
subst 1997 3746 1 15745 14530
intro 15746
mp 15743 15744 15747
= 14565 9
inj 25 8
law 15750
+ 112 6
= 15752 1
subst 15753 14511 9 15512 1166
= 1 15752
addS 17 1
law 15756
refl 15737
law 15758
subst 15755 15737 14565 15757 15759
subst 14568 15737 9 15754 15760
mp 15749 15751 15761
mp 36 1166 15762
intro 15763
intro 15764
gen 15765
mp 15741 15748 15766
gen 15767
gen 15768
mp 41 15736 15769
intro 15770
+ 112 18
= 15772 1
+ 15389 5
= 15774 1
+ 9151 1
+ 17 112
+ 15777 1
= 15778 9891
spec 3111 17 3112
spec 15779 1 15780
= 15774 13
spec 6939 5 6940
refl 19
law 15784
subst 15782 18 9151 15783 15785
subst 15775 15776 31 15781 15786
= 1 15774
+ 15389 1
= 15789 9890
spec 9915 5 9916
spec 15790 1 15791
subst 15788 19 20 15792 15785
subst 15773 19 31 15787 15793
gen 15794
gen 15795
gen 15796
mp 35 15771 15797
intro 15798
+ 17 13
+ 135 17
= 1 15801
spec 9915 1 9916
spec 3110 5 15803
refl 26
law 15805
subst 15802 26 15800 15804 15806
= 15772 113
refl 20
law 15809
subst 15808 8 13 9401 15810
subst 15773 15800 26 15807 15811
subst 15775 20 26 15812 15792
gen 15813
gen 15814
gen 15815
mp 30 15799 15816
intro 15817
+ 18 193
+ 17 14511
= 15819 15820
imp 21 15821
all 15822
+ 8 0
+ 5 11785
= 15824 15825
ind 21
+ 18 0
= 15828 1
= 18 25
= 1 3746
refl 11785
law 15832
subst 15831 11785 1 11789 15833
refl 8
law 15835
subst 15830 1 11785 15834 15836
add0 8
law 15838
subst 15829 8 15825 15837 15839
mp 15826 15827 15840
+ 15389 6
= 15842 1
s 19
s 15774
= 15845 1
s 20
s 15772
= 15848 1
+ 17 9
+ 112 15464
= 15851 113
= 1 14525
subst 15853 14511 9 15512 14538
refl 15850
law 15855
subst 15852 9 14511 15854 15856
= 1 15851
addS 17 8
law 15859
subst 15858 15850 15847 15860 15856
subst 15849 15850 15820 15857 15861
= 15845 193
refl 15844
law 15864
subst 15863 19 20 1166 15865
subst 15846 15847 15820 15862 15866
addS 18 1
law 15868
subst 15843 15844 15820 15867 15869
intro 15870
gen 15871
mp 15823 15841 15872
gen 15873
gen 15874
mp 24 15818 15875
intro 15876
= 14511 11751
imp 14 15878
all 15879
= 11785 2
ind 14
+ 0 5
= 1 15883
refl 2
law 15885
subst 15884 2 1 15294 15886
subst 15272 1 2 15887 11789
mp 15881 15882 15888
= 15464 1
s 13
= 1 11754
spec 11 1 1166
spec 10 5 15893
subst 15892 11751 15891 15894 11801
= 15464 193
refl 9
law 15897
subst 15896 8 13 1166 15898
subst 15890 15891 11751 15895 15899
subst 14526 9 11751 15900 15512
intro 15901
gen 15902
mp 15880 15889 15903
gen 15904
mp 16 15877 15905
intro 15906
+ 6 193
s 14511
= 15908 15909
imp 10 15910
all 15911
+ 193 0
= 15913 11786
ind 10
+ 6 0
= 15916 1
subst 14465 1 11785 15834 14488
add0 193
law 15919
subst 15917 193 11786 15918 15920
mp 15914 15915 15921
+ 168 6
= 15923 1
s 7
s 11757
= 15926 1
s 9
s 15464
= 15929 193
refl 15928
law 15931
subst 15930 9 14511 15854 15932
= 15926 193
refl 15925
law 15935
subst 15934 7 9 1166 15936
subst 15927 15928 15909 15933 15937
addS 6 1
law 15939
subst 15924 15925 15909 15938 15940
intro 15941
gen 15942
mp 15912 15922 15943
gen 15944
mp 12 15907 15945
intro 15946
+ 0 193
= 15948 193
imp 3 15949
all 15950
= 14266 0
ind 3
mp 15952 15953 14268
+ 0 6
= 15955 1
s 2
s 15883
= 15958 193
refl 15957
law 15960
subst 15959 2 1 1166 15961
addS 0 1
law 15963
subst 15956 15957 193 15962 15964
intro 15965
gen 15966
mp 15951 15954 15967
mp 4 15947 15968"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 15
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
noncomputable def part7 := take Peanis.Theory.pa part6.rest 8
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 4
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 4
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 15 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 8 result7
    (link Peanis.Theory.pa target part7.rest 4 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 4 result10 bodyOk)))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n4) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n5) → False)) → False) → (n6 = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * (n5 * n5)) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))) → ((((∀ n7 : Nat, (((n5 + n7) = (Nat.succ 0)) → False)) → False) → (n6 = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n5) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))))) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)) → False)) → False) → False)) → False))))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n6) → False)) → False) → (n7 = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * (n6 * n6)) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))) → ((((∀ n8 : Nat, (((n6 + n8) = (Nat.succ 0)) → False)) → False) → (n7 = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n6) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))))) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n6) → False)) → False) → (n7 = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * (n6 * n6)) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))) → ((((∀ n8 : Nat, (((n6 + n8) = (Nat.succ 0)) → False)) → False) → (n7 = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n6) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))))) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n0 = n1)))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n4) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n5)) → (n6 = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * (n5 * n5)) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))) ∧ ((∃ n7 : Nat, ((n5 + n7) = (Nat.succ 0))) → (n6 = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n5) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))))) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n6)) → (n7 = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * (n6 * n6)) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))) ∧ ((∃ n8 : Nat, ((n6 + n8) = (Nat.succ 0))) → (n7 = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n6) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)))))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n6)) → (n7 = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * (n6 * n6)) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))) ∧ ((∃ n8 : Nat, ((n6 + n8) = (Nat.succ 0))) → (n7 = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n6) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) → (n0 = n1))))))) :=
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
