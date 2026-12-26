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
  peanis_table% "v n7
s 0
v n0
+ 1 2
v n6
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n4
v n5
* 11 11
+ 12 4
= 10 13
imp 9 14
+ 4 2
= 16 0
imp 17 6
all 18
imp 19 6
* 4 4
+ 21 4
+ 22 11
= 10 23
imp 20 24
imp 25 6
imp 15 26
imp 27 6
v n2
* 29 29
+ 30 2
= 31 11
imp 32 6
all 33
imp 34 6
s 11
+ 36 2
s 29
* 38 38
= 37 39
imp 40 6
all 41
imp 42 6
imp 43 6
imp 35 44
imp 45 6
v n1
* 47 47
+ 48 2
= 49 10
s 47
+ 51 2
= 52 29
imp 53 6
all 54
imp 55 6
v n3
= 57 2
= 29 47
imp 59 6
imp 58 60
imp 61 6
imp 56 62
+ 29 2
= 64 47
imp 65 6
all 66
imp 67 6
= 57 47
+ 47 29
= 70 2
imp 71 6
imp 69 72
imp 73 6
imp 68 74
imp 75 6
imp 63 76
imp 77 6
imp 78 6
imp 50 79
imp 80 6
imp 81 6
imp 46 82
imp 83 6
= 57 4
= 29 11
imp 86 6
imp 85 87
imp 88 6
imp 84 89
imp 28 90
all 91
all 92
all 93
all 94
all 95
all 96
all 97
* 57 57
+ 99 2
= 100 4
imp 101 6
all 102
imp 103 6
s 4
+ 105 2
s 57
* 107 107
= 106 108
imp 109 6
all 110
imp 111 6
imp 112 6
imp 104 113
imp 114 6
+ 30 47
= 116 11
+ 38 2
= 118 57
imp 119 6
all 120
imp 121 6
= 10 47
= 57 29
imp 124 6
imp 123 125
imp 126 6
imp 122 127
+ 57 2
= 129 29
imp 130 6
all 131
imp 132 6
= 10 29
+ 29 57
= 135 47
imp 136 6
imp 134 137
imp 138 6
imp 133 139
imp 140 6
imp 128 141
imp 142 6
imp 143 6
imp 117 144
imp 145 6
imp 146 6
imp 115 147
imp 148 6
= 37 10
imp 150 6
all 151
imp 152 6
+ 99 10
= 2 154
imp 153 155
+ 10 2
= 157 11
imp 158 6
all 159
imp 160 6
* 10 10
+ 162 10
+ 163 57
= 2 164
imp 161 165
imp 166 6
imp 156 167
imp 168 6
= 2 11
imp 169 170
imp 149 171
all 172
all 173
all 174
all 175
all 176
all 177
= 129 11
imp 179 6
all 180
imp 181 6
+ 10 57
+ 183 2
= 184 11
imp 185 6
all 186
imp 187 6
z
= 10 189
imp 190 6
s 10
+ 192 2
= 193 11
imp 194 6
all 195
imp 196 6
imp 191 197
= 57 189
= 29 189
imp 200 6
imp 199 201
imp 202 6
imp 190 203
imp 204 6
imp 198 205
imp 206 6
imp 207 6
imp 188 208
imp 209 6
imp 210 6
imp 182 211
imp 212 6
imp 213 6
imp 161 214
imp 215 6
imp 84 216
all 217
all 218
all 219
all 220
all 221
+ 107 2
= 223 29
imp 224 6
all 225
imp 226 6
+ 48 29
= 2 228
imp 227 229
= 64 57
imp 231 6
all 232
imp 233 6
+ 30 29
+ 235 47
= 2 236
imp 234 237
imp 238 6
imp 230 239
imp 240 6
= 129 47
imp 242 6
all 243
imp 244 6
+ 57 29
+ 246 2
= 247 47
imp 248 6
all 249
imp 250 6
imp 251 6
imp 68 252
imp 253 6
imp 254 6
imp 245 255
imp 256 6
imp 241 257
all 258
all 259
all 260
imp 261 6
imp 222 262
imp 263 6
imp 264 6
imp 178 265
imp 266 6
imp 267 6
imp 98 268
imp 269 6
s 189
s 271
= 193 272
imp 273 6
all 274
imp 275 6
* 272 11
+ 277 57
= 278 4
imp 279 6
imp 276 280
imp 281 6
= 223 272
imp 283 6
all 284
imp 285 6
* 272 10
+ 287 29
= 288 11
imp 289 6
imp 286 290
imp 291 6
= 118 47
imp 293 6
all 294
imp 295 6
* 2 2
+ 297 47
= 10 298
imp 296 299
+ 47 2
= 301 29
imp 302 6
all 303
imp 304 6
+ 48 47
+ 306 2
= 10 307
imp 305 308
imp 309 6
imp 300 310
imp 311 6
s 272
s 313
+ 0 314
= 37 315
imp 316 6
all 317
imp 318 6
= 118 315
imp 320 6
all 321
imp 322 6
= 52 315
imp 324 6
all 325
imp 326 6
+ 4 314
* 272 287
+ 329 314
= 328 330
imp 200 331
imp 199 332
= 29 271
+ 287 271
* 272 335
+ 336 314
= 328 337
imp 334 338
imp 199 339
= 57 271
+ 329 271
+ 342 314
= 328 343
imp 200 344
imp 341 345
+ 336 271
+ 347 314
= 328 348
imp 334 349
imp 341 350
imp 351 6
imp 346 352
imp 353 6
imp 354 6
imp 340 355
imp 356 6
imp 357 6
imp 333 358
imp 359 6
imp 360 6
imp 327 361
imp 362 6
imp 363 6
imp 323 364
imp 365 6
imp 366 6
imp 319 367
imp 368 6
imp 312 369
imp 292 370
imp 282 371
all 372
all 373
all 374
all 375
all 376
all 377
all 378
= 118 314
imp 380 6
all 381
imp 382 6
= 2 189
imp 383 384
+ 314 2
= 386 29
imp 387 6
all 388
imp 389 6
v n8
= 328 391
= 106 11
imp 393 6
all 394
imp 395 6
+ 162 11
= 0 397
imp 396 398
+ 11 2
= 400 4
imp 401 6
all 402
imp 403 6
+ 12 11
+ 405 10
= 0 406
imp 404 407
imp 408 6
imp 399 409
imp 410 6
v n9
= 37 412
imp 413 6
all 414
imp 415 6
= 118 412
imp 417 6
all 418
imp 419 6
= 52 412
imp 421 6
all 422
imp 423 6
imp 424 6
imp 420 425
imp 426 6
imp 427 6
imp 416 428
imp 429 6
imp 430 6
imp 411 431
imp 432 6
imp 433 6
imp 312 434
imp 435 6
imp 436 6
imp 292 437
imp 438 6
imp 439 6
imp 282 440
imp 441 6
imp 442 6
imp 392 443
imp 444 6
imp 445 6
all 446
imp 447 6
imp 448 6
all 449
imp 450 6
imp 451 6
all 452
imp 453 6
imp 454 6
all 455
imp 456 6
imp 457 6
all 458
imp 459 6
imp 460 6
all 461
imp 462 6
imp 463 6
all 464
imp 465 6
imp 390 466
imp 467 6
imp 385 468
imp 469 6
imp 470 6
all 471
imp 472 6
all 473
= 118 11
imp 475 6
all 476
imp 477 6
* 38 57
s 479
= 52 480
imp 481 6
all 482
imp 483 6
* 2 480
+ 485 47
= 10 486
imp 487 6
all 488
imp 489 6
imp 490 6
imp 484 491
imp 492 6
imp 493 470
imp 478 494
all 495
all 496
imp 497 6
all 498
imp 499 6
imp 500 6
all 501
imp 502 6
all 503
imp 504 6
imp 474 505
imp 506 6
imp 507 6
imp 379 508
imp 509 6
imp 510 6
imp 270 511
imp 512 6
* 192 47
s 514
= 223 515
imp 516 6
all 517
imp 518 6
* 2 515
+ 520 57
= 29 521
imp 522 6
all 523
imp 524 6
imp 525 6
imp 519 526
imp 527 6
= 118 4
imp 529 6
all 530
imp 531 6
* 38 0
s 533
= 52 534
imp 535 6
all 536
imp 537 6
* 2 534
+ 539 47
= 391 540
imp 541 6
all 542
imp 543 6
imp 544 6
imp 538 545
imp 546 6
imp 547 493
imp 532 548
all 549
all 550
imp 551 6
imp 528 552
imp 553 6
imp 554 6
all 555
imp 556 6
imp 557 6
all 558
imp 559 6
all 560
all 561
all 562
all 563
+ 271 2
* 51 391
s 566
= 565 567
imp 568 6
all 569
imp 570 6
* 2 567
+ 572 189
= 412 573
imp 574 6
all 575
imp 576 6
imp 577 6
imp 571 578
imp 579 6
v n12
s 581
+ 582 2
* 51 4
s 584
= 583 585
imp 586 6
all 587
imp 588 6
* 2 585
+ 590 581
= 0 591
imp 592 6
all 593
imp 594 6
imp 595 6
imp 589 596
imp 597 6
v n11
s 599
+ 600 2
* 51 10
s 602
= 601 603
imp 604 6
all 605
imp 606 6
* 2 603
+ 608 599
= 11 609
imp 610 6
all 611
imp 612 6
imp 613 6
imp 607 614
imp 615 6
v n10
s 617
+ 618 2
* 51 29
s 620
= 619 621
imp 622 6
all 623
imp 624 6
* 2 621
+ 626 617
= 57 627
imp 628 6
all 629
imp 630 6
imp 631 6
imp 625 632
imp 633 6
imp 634 6
imp 616 635
imp 636 6
imp 637 6
imp 598 638
imp 639 6
imp 640 6
imp 580 641
imp 642 6
v n13
* 36 644
s 645
= 193 646
imp 647 6
all 648
imp 649 6
v n14
* 2 646
+ 652 10
= 651 653
imp 654 6
all 655
imp 656 6
imp 657 6
imp 650 658
imp 659 6
* 36 599
s 661
= 223 662
imp 663 6
all 664
imp 665 6
* 2 662
+ 667 57
= 581 668
imp 669 6
all 670
imp 671 6
imp 672 6
imp 666 673
imp 674 6
* 36 412
s 676
= 118 677
imp 678 6
all 679
imp 680 6
* 2 677
+ 682 29
= 617 683
imp 684 6
all 685
imp 686 6
imp 687 6
imp 681 688
imp 689 6
* 36 0
s 691
= 52 692
imp 693 6
all 694
imp 695 6
* 2 692
+ 697 47
= 391 698
imp 699 6
all 700
imp 701 6
imp 702 6
imp 696 703
imp 704 6
imp 705 6
imp 690 706
imp 707 6
imp 708 6
imp 675 709
imp 710 6
imp 711 6
imp 660 712
imp 713 6
+ 29 10
s 715
+ 716 2
v n18
= 717 718
imp 719 6
all 720
imp 721 6
imp 384 6
imp 200 723
imp 724 6
imp 725 6
= 2 51
imp 727 6
imp 334 728
imp 729 6
imp 730 6
= 10 272
= 57 298
imp 296 733
= 57 307
imp 305 735
imp 736 6
imp 734 737
imp 738 6
imp 739 60
imp 740 6
imp 741 6
imp 732 742
imp 743 6
imp 744 6
all 745
imp 746 6
imp 747 6
all 748
imp 749 6
imp 750 6
= 10 313
= 29 2
imp 753 6
imp 739 754
imp 755 6
imp 756 6
imp 752 757
imp 758 6
imp 759 6
all 760
imp 761 6
imp 762 6
all 763
imp 764 6
imp 765 6
= 29 154
imp 153 767
= 29 164
imp 161 769
imp 770 6
imp 768 771
imp 772 6
* 272 29
* 272 774
+ 775 314
= 0 776
= 52 599
imp 778 6
all 779
imp 780 6
v n19
* 51 782
s 783
= 619 784
imp 785 6
all 786
imp 787 6
v n20
* 2 784
+ 790 617
= 789 791
imp 792 6
all 793
imp 794 6
imp 795 6
imp 788 796
imp 797 6
v n17
* 51 799
s 800
= 106 801
imp 802 6
all 803
imp 804 6
* 2 801
+ 806 4
= 718 807
imp 808 6
all 809
imp 810 6
imp 811 6
imp 805 812
imp 813 6
s 391
+ 815 2
v n15
* 51 817
s 818
= 816 819
imp 820 6
all 821
imp 822 6
v n16
* 2 819
+ 825 391
= 824 826
imp 827 6
all 828
imp 829 6
imp 830 6
imp 823 831
imp 832 6
* 51 644
s 834
= 223 835
imp 836 6
all 837
imp 838 6
* 2 835
+ 840 57
= 651 841
imp 842 6
all 843
imp 844 6
imp 845 6
imp 839 846
imp 847 6
imp 848 6
imp 833 849
imp 850 6
imp 851 6
imp 814 852
imp 853 6
imp 854 6
imp 798 855
imp 856 6
imp 857 6
imp 781 858
imp 859 6
imp 860 6
all 861
imp 862 6
= 37 801
imp 864 6
all 865
imp 866 6
+ 806 11
= 718 868
imp 869 6
all 870
imp 871 6
imp 872 6
imp 867 873
imp 874 6
= 118 835
imp 876 6
all 877
imp 878 6
+ 840 29
= 651 880
imp 881 6
all 882
imp 883 6
imp 884 6
imp 879 885
imp 886 6
imp 887 6
imp 833 888
imp 889 6
imp 890 6
imp 875 891
imp 892 6
imp 893 6
imp 798 894
imp 895 6
imp 896 6
imp 781 897
imp 898 6
imp 899 6
all 900
imp 901 6
= 11 298
imp 296 903
= 11 307
imp 305 905
imp 906 6
imp 904 907
imp 908 6
imp 909 6
imp 902 910
imp 911 6
imp 912 6
imp 863 913
imp 914 6
imp 915 6
imp 777 916
imp 917 6
imp 918 6
imp 773 919
imp 920 6
imp 921 6
all 922
imp 923 6
imp 924 6
all 925
imp 926 6
imp 927 6
all 928
imp 929 6
imp 930 6
all 931
imp 932 6
imp 933 6
all 934
imp 935 6
imp 936 6
= 193 57
imp 938 6
all 939
imp 940 6
+ 30 57
= 47 942
imp 941 943
= 129 10
imp 945 6
all 946
imp 947 6
+ 99 57
+ 949 29
= 47 950
imp 948 951
imp 952 6
imp 944 953
imp 954 6
* 272 47
+ 956 271
* 272 957
+ 958 314
= 4 959
= 52 617
imp 961 6
all 962
imp 963 6
s 412
+ 965 2
* 51 718
s 967
= 966 968
imp 969 6
all 970
imp 971 6
* 2 968
+ 973 412
= 782 974
imp 975 6
all 976
imp 977 6
imp 978 6
imp 972 979
imp 980 6
* 51 824
s 982
= 193 983
imp 984 6
all 985
imp 986 6
* 2 983
+ 988 10
= 799 989
imp 990 6
all 991
imp 992 6
imp 993 6
imp 987 994
imp 995 6
* 51 651
s 997
= 3 998
imp 999 6
all 1000
imp 1001 6
* 2 998
+ 1003 0
= 817 1004
imp 1005 6
all 1006
imp 1007 6
imp 1008 6
imp 1002 1009
imp 1010 6
* 51 581
s 1012
= 118 1013
imp 1014 6
all 1015
imp 1016 6
* 2 1013
+ 1018 29
= 644 1019
imp 1020 6
all 1021
imp 1022 6
imp 1023 6
imp 1017 1024
imp 1025 6
imp 1026 6
imp 1011 1027
imp 1028 6
imp 1029 6
imp 996 1030
imp 1031 6
imp 1032 6
imp 981 1033
imp 1034 6
imp 1035 6
imp 964 1036
imp 1037 6
imp 1038 6
all 1039
imp 1040 6
= 37 983
imp 1042 6
all 1043
imp 1044 6
+ 988 11
= 799 1046
imp 1047 6
all 1048
imp 1049 6
imp 1050 6
imp 1045 1051
imp 1052 6
= 118 998
imp 1054 6
all 1055
imp 1056 6
+ 1003 29
= 817 1058
imp 1059 6
all 1060
imp 1061 6
imp 1062 6
imp 1057 1063
imp 1064 6
= 106 1013
imp 1066 6
all 1067
imp 1068 6
+ 1018 4
= 644 1070
imp 1071 6
all 1072
imp 1073 6
imp 1074 6
imp 1069 1075
imp 1076 6
imp 1077 6
imp 1065 1078
imp 1079 6
imp 1080 6
imp 1053 1081
imp 1082 6
imp 1083 6
imp 981 1084
imp 1085 6
imp 1086 6
imp 964 1087
imp 1088 6
imp 1089 6
all 1090
imp 1091 6
imp 1092 6
imp 1041 1093
imp 1094 6
imp 1095 6
imp 960 1096
imp 1097 6
imp 1098 6
imp 955 1099
imp 1100 6
imp 1101 6
all 1102
imp 1103 6
imp 1104 6
all 1105
imp 1106 6
imp 1107 6
all 1108
imp 1109 6
imp 1110 6
all 1111
imp 1112 6
imp 1113 6
* 272 956
+ 1115 271
+ 1116 314
= 4 1117
= 52 189
imp 1119 6
all 1120
imp 1121 6
* 189 189
+ 1123 2
= 11 1124
imp 1122 1125
+ 189 2
= 1127 47
imp 1128 6
all 1129
imp 1130 6
+ 297 2
+ 1132 189
= 11 1133
imp 1131 1134
imp 1135 6
imp 1126 1136
imp 1137 6
imp 1138 1093
imp 1139 6
imp 1140 6
imp 1118 1141
imp 1142 6
imp 1143 6
imp 955 1144
imp 1145 6
imp 1146 6
all 1147
imp 1148 6
imp 1149 6
all 1150
imp 1151 6
imp 1152 6
all 1153
imp 1154 6
imp 1155 6
all 1156
imp 1157 6
imp 1158 6
= 966 391
imp 1160 6
all 1161
imp 1162 6
* 0 0
+ 1164 391
= 4 1165
imp 1163 1166
+ 391 2
= 1168 412
imp 1169 6
all 1170
imp 1171 6
* 391 391
+ 1173 391
+ 1174 0
= 4 1175
imp 1172 1176
imp 1177 6
imp 1167 1178
imp 1179 6
* 272 4
* 272 1181
+ 1182 271
+ 1183 314
= 599 1184
= 106 36
imp 1186 6
all 1187
imp 1188 6
* 192 192
+ 1190 11
= 617 1191
imp 1189 1192
= 37 4
imp 1194 6
all 1195
imp 1196 6
+ 405 192
= 617 1198
imp 1197 1199
imp 1200 6
imp 1193 1201
imp 1202 6
= 57 397
imp 396 1204
= 57 406
imp 404 1206
imp 1207 6
imp 1205 1208
imp 1209 6
= 52 817
imp 1211 6
all 1212
imp 1213 6
s 651
s 1215
+ 1216 2
v n23
* 51 1218
s 1219
= 1217 1220
imp 1221 6
all 1222
imp 1223 6
v n24
* 2 1220
+ 1226 1215
= 1225 1227
imp 1228 6
all 1229
imp 1230 6
imp 1231 6
imp 1224 1232
imp 1233 6
s 644
+ 1235 2
v n21
* 51 1237
s 1238
= 1236 1239
imp 1240 6
all 1241
imp 1242 6
v n22
* 2 1239
+ 1245 644
= 1244 1246
imp 1247 6
all 1248
imp 1249 6
imp 1250 6
imp 1243 1251
imp 1252 6
= 37 784
imp 1254 6
all 1255
imp 1256 6
+ 790 11
= 789 1258
imp 1259 6
all 1260
imp 1261 6
imp 1262 6
imp 1257 1263
imp 1264 6
= 193 801
imp 1266 6
all 1267
imp 1268 6
+ 806 10
= 718 1270
imp 1271 6
all 1272
imp 1273 6
imp 1274 6
imp 1269 1275
imp 1276 6
imp 1277 6
imp 1265 1278
imp 1279 6
imp 1280 6
imp 1253 1281
imp 1282 6
imp 1283 6
imp 1234 1284
imp 1285 6
imp 1286 6
imp 1214 1287
imp 1288 6
imp 1289 6
all 1290
imp 1291 6
= 37 57
imp 1293 6
all 1294
imp 1295 6
+ 30 10
= 47 1297
imp 1296 1298
+ 163 29
= 47 1300
imp 182 1301
imp 1302 6
imp 1299 1303
imp 1304 6
= 106 29
imp 1306 6
all 1307
imp 1308 6
+ 48 11
= 2 1310
imp 1309 1311
= 64 4
imp 1313 6
all 1314
imp 1315 6
+ 405 47
= 2 1317
imp 1316 1318
imp 1319 6
imp 1312 1320
imp 1321 6
+ 1215 2
= 1323 1220
imp 1324 6
all 1325
imp 1326 6
+ 1226 651
= 1225 1328
imp 1329 6
all 1330
imp 1331 6
imp 1332 6
imp 1327 1333
imp 1334 6
= 966 1239
imp 1336 6
all 1337
imp 1338 6
+ 1245 412
= 1244 1340
imp 1341 6
all 1342
imp 1343 6
imp 1344 6
imp 1339 1345
imp 1346 6
= 118 784
imp 1348 6
all 1349
imp 1350 6
+ 790 29
= 789 1352
imp 1353 6
all 1354
imp 1355 6
imp 1356 6
imp 1351 1357
imp 1358 6
= 601 801
imp 1360 6
all 1361
imp 1362 6
+ 806 599
= 718 1364
imp 1365 6
all 1366
imp 1367 6
imp 1368 6
imp 1363 1369
imp 1370 6
imp 1371 6
imp 1359 1372
imp 1373 6
imp 1374 6
imp 1347 1375
imp 1376 6
imp 1377 6
imp 1335 1378
imp 1379 6
imp 1380 6
imp 1214 1381
imp 1382 6
imp 1383 6
all 1384
imp 1385 6
imp 1386 6
imp 1322 1387
imp 1388 6
imp 1389 6
imp 1305 1390
imp 1391 6
imp 1392 6
imp 1292 1393
imp 1394 6
imp 1395 6
imp 1210 1396
imp 1397 6
imp 1398 6
imp 1203 1399
imp 1400 6
imp 1401 6
imp 1185 1402
imp 1403 6
imp 1404 6
imp 1180 1405
imp 1406 6
imp 1407 6
all 1408
imp 1409 6
imp 1410 6
all 1411
imp 1412 6
imp 1413 6
all 1414
imp 1415 6
imp 1416 6
all 1417
imp 1418 6
imp 1419 6
all 1420
imp 1421 6
imp 1422 6
all 1423
imp 1424 6
imp 1425 6
all 1426
imp 1427 6
imp 1428 6
all 1429
imp 1430 6
imp 1431 6
all 1432
imp 1433 6
imp 1434 6
+ 774 271
* 272 1436
+ 1437 271
+ 1438 314
= 11 1439
= 816 801
imp 1441 6
all 1442
imp 1443 6
+ 806 391
= 718 1445
imp 1446 6
all 1447
imp 1448 6
imp 1449 6
imp 1444 1450
imp 1451 6
= 193 819
imp 1453 6
all 1454
imp 1455 6
+ 825 10
= 824 1457
imp 1458 6
all 1459
imp 1460 6
imp 1461 6
imp 1456 1462
imp 1463 6
= 106 835
imp 1465 6
all 1466
imp 1467 6
+ 840 4
= 651 1469
imp 1470 6
all 1471
imp 1472 6
imp 1473 6
imp 1468 1474
imp 1475 6
* 51 599
s 1477
= 565 1478
imp 1479 6
all 1480
imp 1481 6
* 2 1478
+ 1483 189
= 581 1484
imp 1485 6
all 1486
imp 1487 6
imp 1488 6
imp 1482 1489
imp 1490 6
imp 1491 6
imp 1476 1492
imp 1493 6
imp 1494 6
imp 1464 1495
imp 1496 6
imp 1497 6
imp 1452 1498
imp 1499 6
imp 1500 6
imp 424 1501
imp 1502 6
imp 1503 6
all 1504
imp 1505 6
imp 58 6
imp 1506 1507
imp 1508 6
imp 1509 6
imp 312 1510
imp 1511 6
imp 1512 6
imp 1440 1513
imp 1514 6
imp 1515 6
all 1516
imp 1517 6
imp 1518 6
all 1519
imp 1520 6
imp 1521 6
all 1522
imp 1523 6
imp 1524 6
= 0 348
= 4 942
imp 941 1527
= 4 950
imp 948 1529
imp 1530 6
imp 1528 1531
imp 1532 6
= 47 189
imp 1534 6
= 193 107
imp 1536 6
all 1537
imp 1538 6
+ 39 57
= 2 1540
imp 1539 1541
= 223 10
imp 1543 6
all 1544
imp 1545 6
+ 949 38
= 2 1547
imp 1546 1548
imp 1549 6
imp 1542 1550
imp 1551 6
s 618
+ 1553 2
= 1554 784
imp 1555 6
all 1556
imp 1557 6
+ 790 618
= 789 1559
imp 1560 6
all 1561
imp 1562 6
imp 1563 6
imp 1558 1564
imp 1565 6
= 966 801
imp 1567 6
all 1568
imp 1569 6
+ 806 412
= 718 1571
imp 1572 6
all 1573
imp 1574 6
imp 1575 6
imp 1570 1576
imp 1577 6
= 118 819
imp 1579 6
all 1580
imp 1581 6
+ 825 29
= 824 1583
imp 1584 6
all 1585
imp 1586 6
imp 1587 6
imp 1582 1588
imp 1589 6
= 3 835
imp 1591 6
all 1592
imp 1593 6
+ 840 0
= 651 1595
imp 1596 6
all 1597
imp 1598 6
imp 1599 6
imp 1594 1600
imp 1601 6
imp 1602 6
imp 1590 1603
imp 1604 6
imp 1605 6
imp 1578 1606
imp 1607 6
imp 1608 6
imp 1566 1609
imp 1610 6
imp 1611 6
imp 781 1612
imp 1613 6
imp 1614 6
all 1615
imp 1616 6
imp 1617 6
imp 1552 1618
imp 1619 6
imp 1620 6
imp 1535 1621
imp 1622 6
imp 1623 6
imp 863 1624
imp 1625 6
imp 1626 6
imp 1533 1627
imp 1628 6
imp 1629 6
imp 1526 1630
imp 1631 6
imp 1632 6
all 1633
imp 1634 6
imp 1635 6
all 1636
imp 1637 6
imp 1638 6
all 1639
imp 1640 6
imp 1641 6
all 1642
imp 1643 6
imp 1644 6
all 1645
imp 1646 6
imp 1525 1647
imp 1435 1648
imp 1159 1649
imp 1114 1650
imp 937 1651
imp 766 1652
imp 751 1653
imp 731 1654
imp 726 1655
imp 1656 6
imp 722 1657
imp 1658 6
imp 714 1659
imp 404 1660
all 1661
all 1662
all 1663
all 1664
all 1665
imp 1666 6
imp 643 1667
imp 1668 6
imp 1669 6
all 1670
imp 1671 6
imp 1672 6
all 1673
imp 1674 6
imp 1675 6
all 1676
imp 1677 6
imp 1678 6
all 1679
imp 1680 6
imp 1681 6
all 1682
imp 1683 6
imp 1684 6
all 1685
imp 1686 6
imp 1687 6
all 1688
imp 1689 6
imp 1690 6
all 1691
imp 1692 6
imp 1693 6
all 1694
imp 1695 6
= 118 10
imp 1697 6
all 1698
imp 1699 6
imp 1696 1700
all 1701
all 1702
all 1703
all 1704
= 400 10
imp 1706 6
all 1707
imp 1708 6
= 717 782
imp 1710 6
all 1711
imp 1712 6
imp 1713 1657
imp 1714 6
imp 714 1715
imp 404 1716
all 1717
all 1718
all 1719
all 1720
all 1721
imp 1722 6
imp 643 1723
imp 1724 6
imp 1725 6
all 1726
imp 1727 6
imp 1728 6
all 1729
imp 1730 6
imp 1731 6
all 1732
imp 1733 6
imp 1734 6
all 1735
imp 1736 6
imp 1737 6
all 1738
imp 1739 6
imp 1740 6
all 1741
imp 1742 6
imp 1743 6
all 1744
imp 1745 6
imp 1746 6
all 1747
imp 1748 6
imp 1749 6
all 1750
imp 1751 6
imp 1752 1696
imp 1709 1753
all 1754
all 1755
all 1756
all 1757
all 1758
imp 1759 6
imp 1705 1760
imp 1761 6
imp 1762 6
imp 564 1763
imp 1764 6
imp 1765 6
imp 513 1766
imp 1767 6"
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
= 7 17
imp 216 89
all 217
imp 218 89
imp 200 219
all 220
all 221
imp 186 89
imp 223 204
all 224
all 225
* 17 17
+ 227 1
= 228 112
imp 229 89
all 230
imp 231 89
* 5 5
+ 233 1
= 234 112
imp 235 89
all 236
imp 237 89
s 112
+ 239 1
* 6 6
= 240 241
imp 242 89
all 243
imp 244 89
imp 245 89
imp 238 246
imp 247 89
imp 248 108
imp 232 249
all 250
all 251
all 252
* 168 168
= 240 254
imp 255 89
all 256
imp 257 89
imp 258 89
imp 232 259
imp 260 89
imp 248 104
imp 261 262
all 263
all 264
all 265
imp 173 108
all 267
all 268
= 8 233
imp 270 89
all 271
imp 272 89
all 273
= 8 0
imp 275 89
all 276
imp 277 89
imp 278 191
all 279
* 0 0
+ 281 1
= 282 0
imp 283 89
all 284
imp 285 89
+ 51 1
* 51 51
= 287 288
imp 289 89
all 290
imp 291 89
imp 292 89
imp 286 293
imp 294 89
s 233
+ 296 1
= 297 241
imp 298 89
all 299
imp 300 89
all 301
= 234 233
imp 303 89
all 304
imp 305 89
imp 301 89
imp 306 307
imp 308 89
all 309
= 234 17
imp 311 89
all 312
imp 313 89
= 169 241
imp 315 89
all 316
imp 317 89
imp 318 89
imp 314 319
imp 320 89
= 234 239
imp 322 89
all 323
imp 324 89
s 239
+ 326 1
= 327 241
imp 328 89
all 329
imp 330 89
imp 331 89
imp 325 332
imp 333 89
imp 334 89
all 335
imp 336 89
imp 321 337
all 338
all 339
imp 321 89
all 341
imp 342 89
all 343
s 135
+ 345 1
= 346 18
imp 347 89
all 348
imp 349 89
= 240 17
imp 351 89
all 352
imp 353 89
imp 350 354
all 355
all 356
all 357
= 287 5
imp 359 89
all 360
imp 361 89
imp 362 197
all 363
= 287 6
imp 365 89
all 366
imp 367 89
all 368
= 7 239
imp 370 89
all 371
imp 372 89
* 239 1
+ 374 5
= 375 17
imp 376 89
all 377
imp 378 89
imp 379 89
imp 373 380
imp 381 89
imp 382 89
all 383
imp 384 89
all 385
all 386
= 7 112
imp 388 89
all 389
imp 390 89
+ 69 1
= 392 112
imp 393 89
imp 391 394
imp 395 89
imp 396 89
all 397
imp 398 89
imp 399 89
all 400
imp 401 89
imp 362 402
all 403
all 404
= 287 17
imp 406 89
all 407
imp 408 89
= 287 69
imp 410 89
all 411
imp 412 89
imp 362 413
imp 409 414
all 415
all 416
* 112 1
= 418 17
imp 419 89
all 420
imp 421 89
= 418 69
imp 423 89
all 424
imp 425 89
imp 422 426
all 427
all 428
all 429
= 25 69
imp 431 89
all 432
imp 433 89
imp 362 434
all 435
all 436
= 8 112
imp 438 89
all 439
imp 440 89
= 59 17
imp 442 89
all 443
imp 444 89
imp 441 445
imp 362 446
all 447
imp 121 89
imp 448 449
imp 450 89
imp 451 89
imp 362 452
imp 453 89
imp 454 89
all 455
imp 456 89
all 457
all 458
* 168 112
s 460
= 7 461
imp 462 89
all 463
imp 464 89
* 461 1
+ 466 5
= 467 127
imp 468 89
all 469
imp 470 89
imp 471 89
imp 465 472
imp 473 89
* 1 461
+ 475 5
= 127 476
imp 477 89
all 478
imp 479 89
imp 480 89
imp 465 481
imp 482 89
imp 474 483
all 484
all 485
all 486
all 487
imp 483 89
all 489
imp 490 89
all 491
all 492
all 493
* 5 233
s 495
= 58 496
imp 497 89
all 498
imp 499 89
imp 362 500
all 501
* 112 17
* 503 59
* 148 70
= 504 505
all 506
all 507
all 508
all 509
= 287 127
imp 511 89
all 512
imp 513 89
= 8 127
imp 515 89
all 516
imp 517 89
v n5
= 59 519
imp 520 89
all 521
imp 522 89
imp 518 523
imp 362 524
all 525
= 25 112
imp 527 89
all 528
imp 529 89
* 168 519
s 531
* 532 5
* 239 519
s 534
* 535 1
s 536
= 533 537
imp 538 89
all 539
imp 540 89
imp 541 89
all 542
imp 543 89
imp 219 544
imp 530 545
imp 526 546
imp 514 547
all 548
all 549
all 550
all 551
s 70
* 5 553
+ 554 1
* 17 555
s 556
s 69
* 558 553
= 557 559
all 560
all 561
all 562
= 59 112
imp 564 89
all 565
imp 566 89
imp 204 567
imp 362 568
all 569
* 6 127
s 571
* 572 1
* 239 127
s 574
* 575 17
s 576
= 573 577
imp 578 89
all 579
imp 580 89
imp 391 581
all 582
imp 583 89
all 584
imp 585 89
imp 570 586
imp 409 587
all 588
all 589
s 374
+ 503 5
* 591 592
+ 17 593
* 1 592
+ 595 17
* 596 239
+ 597 5
= 594 598
all 599
all 600
all 601
all 602
= 169 575
imp 604 89
all 605
imp 606 89
* 1 575
+ 608 17
= 519 609
imp 610 89
all 611
imp 612 89
imp 613 89
imp 607 614
imp 615 89
* 575 1
= 617 5
imp 618 89
all 619
imp 620 89
+ 519 5
= 622 609
imp 623 89
all 624
imp 625 89
imp 626 89
imp 607 627
imp 628 89
imp 621 629
imp 616 630
all 631
all 632
all 633
all 634
all 635
= 287 112
imp 637 89
all 638
imp 639 89
= 59 127
imp 641 89
all 642
imp 643 89
imp 441 644
imp 362 645
all 646
= 5 609
imp 648 89
all 649
imp 650 89
imp 651 89
imp 607 652
imp 653 89
= 169 519
imp 655 89
all 656
imp 657 89
v n6
* 168 659
s 660
= 7 661
imp 662 89
all 663
imp 664 89
v n7
* 1 661
+ 667 5
= 666 668
imp 669 89
all 670
imp 671 89
imp 672 89
imp 665 673
imp 674 89
= 112 668
imp 676 89
all 677
imp 678 89
imp 679 89
imp 665 680
imp 681 89
imp 675 682
imp 658 683
all 684
all 685
imp 686 89
imp 654 687
imp 688 89
imp 689 89
all 690
imp 691 89
imp 441 692
imp 647 693
imp 640 694
all 695
all 696
all 697
all 698
imp 483 518
all 700
all 701
all 702
all 703
s 127
+ 705 1
s 519
= 706 707
imp 708 89
all 709
imp 710 89
* 705 5
+ 712 112
= 713 519
* 705 1
+ 715 17
= 716 519
imp 717 204
imp 714 718
imp 711 719
all 720
all 721
all 722
all 723
all 724
all 725
= 169 239
imp 727 89
all 728
imp 729 89
+ 374 17
= 731 127
imp 732 89
all 733
imp 734 89
imp 735 89
imp 730 736
imp 737 89
= 375 127
imp 739 89
all 740
imp 741 89
imp 742 89
imp 373 743
imp 744 89
imp 745 104
imp 738 746
all 747
all 748
all 749
all 750
imp 483 474
all 752
all 753
all 754
all 755
= 7 575
imp 757 89
all 758
imp 759 89
+ 608 5
= 519 761
imp 762 89
all 763
imp 764 89
imp 765 89
imp 760 766
imp 767 89
imp 768 104
imp 616 769
all 770
all 771
all 772
all 773
all 774
= 128 5
imp 776 89
all 777
imp 778 89
* 168 127
s 780
= 7 781
imp 782 89
all 783
imp 784 89
* 1 781
+ 786 5
= 112 787
imp 788 89
all 789
imp 790 89
imp 791 89
imp 785 792
imp 793 89
imp 675 794
imp 658 795
all 796
all 797
imp 798 89
all 799
imp 800 89
imp 779 801
imp 448 802
imp 362 803
all 804
all 805
all 806
all 807
s 712
= 240 809
imp 810 89
all 811
imp 812 89
* 1 809
+ 814 112
= 17 815
imp 816 89
all 817
imp 818 89
imp 819 89
imp 813 820
imp 821 89
= 169 659
imp 823 89
all 824
imp 825 89
* 168 666
s 827
= 7 828
imp 829 89
all 830
imp 831 89
v n8
* 1 828
+ 834 5
= 833 835
imp 836 89
all 837
imp 838 89
imp 839 89
imp 832 840
imp 841 89
imp 842 483
imp 826 843
all 844
all 845
imp 846 89
imp 822 847
imp 848 89
imp 849 89
all 850
imp 851 89
imp 852 89
all 853
imp 854 89
all 855
all 856
all 857
all 858
* 168 833
s 860
= 7 861
imp 862 89
all 863
imp 864 89
v n9
* 1 861
+ 867 5
= 866 868
imp 869 89
all 870
imp 871 89
imp 872 89
imp 865 873
imp 874 89
imp 875 675
imp 658 876
all 877
all 878
= 169 112
imp 880 89
all 881
imp 882 89
= 519 787
imp 884 89
all 885
imp 886 89
imp 887 89
imp 785 888
imp 889 89
imp 890 675
imp 883 891
imp 879 892
all 893
all 894
all 895
all 896
all 897
all 898
all 899
+ 233 17
= 1 901
imp 354 902
+ 227 17
+ 904 5
= 1 905
imp 530 906
imp 907 89
imp 903 908
imp 909 89
* 112 112
+ 911 1
= 912 5
imp 913 89
all 914
imp 915 89
* 239 239
= 7 917
imp 918 89
all 919
imp 920 89
imp 921 89
imp 916 922
imp 923 89
imp 530 924
imp 910 925
all 926
all 927
all 928
= 228 5
imp 930 89
all 931
imp 932 89
= 7 254
imp 934 89
all 935
imp 936 89
imp 937 89
imp 933 938
imp 939 89
imp 354 940
imp 910 941
all 942
all 943
all 944
+ 707 1
= 946 127
imp 947 89
all 948
imp 949 89
+ 911 127
= 1 951
imp 950 952
= 128 519
imp 954 89
all 955
imp 956 89
* 127 127
+ 958 127
+ 959 112
= 1 960
imp 957 961
imp 962 89
imp 953 963
imp 964 89
= 127 17
= 112 5
imp 967 89
imp 966 968
imp 969 89
imp 910 970
imp 965 971
all 972
all 973
all 974
all 975
all 976
= 228 519
imp 978 89
all 979
imp 980 89
= 946 254
imp 982 89
all 983
imp 984 89
imp 985 89
imp 981 986
imp 987 89
= 234 127
= 112 1
imp 37 89
imp 990 991
imp 992 89
imp 219 993
+ 5 17
= 995 1
imp 996 89
imp 967 997
imp 998 89
imp 108 999
imp 1000 89
imp 994 1001
imp 1002 89
imp 1003 89
imp 989 1004
imp 1005 89
imp 1006 89
imp 988 1007
imp 1008 89
= 706 112
imp 1010 89
all 1011
imp 1012 89
+ 227 112
= 127 1014
imp 1013 1015
= 113 127
imp 1017 89
all 1018
imp 1019 89
+ 911 112
+ 1021 17
= 127 1022
imp 1020 1023
imp 1024 89
imp 1016 1025
imp 1026 89
imp 1009 1027
all 1028
all 1029
all 1030
all 1031
all 1032
= 5 1014
imp 1013 1034
= 5 1022
imp 1020 1036
imp 1037 89
imp 1035 1038
imp 1039 89
= 1 1014
imp 1013 1041
= 1 1022
imp 1020 1043
imp 1044 89
imp 1042 1045
imp 1046 89
imp 1047 104
imp 1040 1048
all 1049
all 1050
all 1051
all 1052
imp 910 121
all 1054
all 1055
all 1056
imp 910 108
all 1058
all 1059
all 1060
+ 112 17
+ 1062 1
= 1063 5
imp 1064 89
all 1065
imp 1066 89
imp 910 1067
all 1068
all 1069
all 1070
= 240 5
imp 1072 89
all 1073
imp 1074 89
imp 192 1075
imp 910 1076
all 1077
all 1078
all 1079
* 1 1
+ 1081 5
= 0 1082
imp 186 1083
+ 233 5
+ 1085 1
= 0 1086
imp 204 1087
imp 1088 89
imp 1084 1089
imp 1090 89
= 5 0
imp 1092 192
imp 1093 89
imp 1091 1094
all 1095
all 1096
imp 121 200
imp 1098 89
imp 910 1099
all 1100
all 1101
all 1102
s 51
= 706 1104
imp 1105 89
all 1106
imp 1107 89
* 1104 519
+ 1109 112
= 1110 659
imp 1111 89
imp 1108 1112
imp 1113 89
= 240 1104
imp 1115 89
all 1116
imp 1117 89
* 1104 127
+ 1119 17
= 1120 519
imp 1121 89
imp 1118 1122
imp 1123 89
= 127 1082
imp 186 1125
= 127 1086
imp 204 1127
imp 1128 89
imp 1126 1129
imp 1130 89
s 1104
s 1132
+ 666 1133
= 946 1134
imp 1135 89
all 1136
imp 1137 89
= 169 1134
imp 1139 89
all 1140
imp 1141 89
= 7 1134
imp 1143 89
all 1144
imp 1145 89
= 112 0
= 17 0
+ 659 1133
* 1104 1119
+ 1150 1133
= 1149 1151
imp 1148 1152
imp 1147 1153
= 17 51
+ 1119 51
* 1104 1156
+ 1157 1133
= 1149 1158
imp 1155 1159
imp 1147 1160
= 112 51
+ 1150 51
+ 1163 1133
= 1149 1164
imp 1148 1165
imp 1162 1166
+ 1157 51
+ 1168 1133
= 1149 1169
imp 1155 1170
imp 1162 1171
imp 1172 89
imp 1167 1173
imp 1174 89
imp 1175 89
imp 1161 1176
imp 1177 89
imp 1178 89
imp 1154 1179
imp 1180 89
imp 1181 89
imp 1146 1182
imp 1183 89
imp 1184 89
imp 1142 1185
imp 1186 89
imp 1187 89
imp 1138 1188
imp 1189 89
imp 1131 1190
imp 1124 1191
imp 1114 1192
all 1193
all 1194
all 1195
all 1196
all 1197
all 1198
all 1199
= 17 1082
imp 186 1201
= 17 1086
imp 204 1203
imp 1204 89
imp 1202 1205
imp 1206 89
imp 1207 89
all 1208
imp 1209 89
imp 1210 89
all 1211
imp 1212 89
all 1213
imp 910 89
all 1215
imp 1216 89
all 1217
all 1218
= 169 1133
imp 1220 89
all 1221
imp 1222 89
imp 1223 191
+ 1133 1
= 1225 17
imp 1226 89
all 1227
imp 1228 89
= 1149 833
s 659
+ 1231 1
= 1232 519
imp 1233 89
all 1234
imp 1235 89
+ 958 519
= 666 1237
imp 1236 1238
+ 519 1
= 1240 659
imp 1241 89
all 1242
imp 1243 89
* 519 519
+ 1245 519
+ 1246 127
= 666 1247
imp 1244 1248
imp 1249 89
imp 1239 1250
imp 1251 89
= 946 866
imp 1253 89
all 1254
imp 1255 89
= 169 866
imp 1257 89
all 1258
imp 1259 89
= 7 866
imp 1261 89
all 1262
imp 1263 89
imp 1264 89
imp 1260 1265
imp 1266 89
imp 1267 89
imp 1256 1268
imp 1269 89
imp 1270 89
imp 1252 1271
imp 1272 89
imp 1273 89
imp 1131 1274
imp 1275 89
imp 1276 89
imp 1124 1277
imp 1278 89
imp 1279 89
imp 1114 1280
imp 1281 89
imp 1282 89
imp 1230 1283
imp 1284 89
imp 1285 89
all 1286
imp 1287 89
imp 1288 89
all 1289
imp 1290 89
imp 1291 89
all 1292
imp 1293 89
imp 1294 89
all 1295
imp 1296 89
imp 1297 89
all 1298
imp 1299 89
imp 1300 89
all 1301
imp 1302 89
imp 1303 89
all 1304
imp 1305 89
imp 1229 1306
imp 1307 89
imp 1224 1308
imp 1309 89
imp 1310 89
all 1311
imp 1312 89
all 1313
imp 219 1313
all 1315
imp 483 1310
imp 658 1317
all 1318
all 1319
imp 1320 89
all 1321
imp 1322 89
imp 1323 89
all 1324
imp 1325 89
imp 1316 1326
all 1327
all 1326
* 6 833
s 1330
= 287 1331
imp 1332 89
all 1333
imp 1334 89
* 1 1331
+ 1336 0
= 866 1337
imp 1338 89
all 1339
imp 1340 89
imp 1341 89
imp 1335 1342
imp 1343 89
v n12
s 1345
+ 1346 1
* 6 659
s 1348
= 1347 1349
imp 1350 89
all 1351
imp 1352 89
* 1 1349
+ 1354 1345
= 666 1355
imp 1356 89
all 1357
imp 1358 89
imp 1359 89
imp 1353 1360
imp 1361 89
v n11
s 1363
+ 1364 1
= 1365 572
imp 1366 89
all 1367
imp 1368 89
* 1 572
+ 1370 1363
= 519 1371
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
imp 1369 1376
imp 1377 89
v n10
s 1379
+ 1380 1
* 6 17
s 1382
= 1381 1383
imp 1384 89
all 1385
imp 1386 89
* 1 1383
+ 1388 1379
= 112 1389
imp 1390 89
all 1391
imp 1392 89
imp 1393 89
imp 1387 1394
imp 1395 89
imp 1396 89
imp 1378 1397
imp 1398 89
imp 1399 89
imp 1362 1400
imp 1401 89
imp 1402 89
imp 1344 1403
imp 1404 89
v n13
* 707 1406
s 1407
= 706 1408
imp 1409 89
all 1410
imp 1411 89
v n14
* 1 1408
+ 1414 127
= 1413 1415
imp 1416 89
all 1417
imp 1418 89
imp 1419 89
imp 1412 1420
imp 1421 89
* 707 1363
s 1423
= 240 1424
imp 1425 89
all 1426
imp 1427 89
* 1 1424
+ 1429 112
= 1345 1430
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
imp 1428 1435
imp 1436 89
* 707 866
s 1438
= 169 1439
imp 1440 89
all 1441
imp 1442 89
* 1 1439
+ 1444 17
= 1379 1445
imp 1446 89
all 1447
imp 1448 89
imp 1449 89
imp 1443 1450
imp 1451 89
* 707 666
s 1453
= 7 1454
imp 1455 89
all 1456
imp 1457 89
* 1 1454
+ 1459 5
= 833 1460
imp 1461 89
all 1462
imp 1463 89
imp 1464 89
imp 1458 1465
imp 1466 89
imp 1467 89
imp 1452 1468
imp 1469 89
imp 1470 89
imp 1437 1471
imp 1472 89
imp 1473 89
imp 1422 1474
imp 1475 89
+ 17 127
s 1477
+ 1478 1
v n18
= 1479 1480
imp 1481 89
all 1482
imp 1483 89
imp 1148 192
imp 1485 89
imp 1486 89
= 1 6
imp 1488 89
imp 1155 1489
imp 1490 89
imp 1491 89
= 127 1104
= 112 1082
imp 186 1494
= 112 1086
imp 204 1496
imp 1497 89
imp 1495 1498
imp 1499 89
imp 1500 991
imp 1501 89
imp 1502 89
imp 1493 1503
imp 1504 89
imp 1505 89
all 1506
imp 1507 89
imp 1508 89
all 1509
imp 1510 89
imp 1511 89
= 127 1132
= 17 1
imp 1514 89
imp 1500 1515
imp 1516 89
imp 1517 89
imp 1513 1518
imp 1519 89
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
all 1524
imp 1525 89
imp 1526 89
= 17 951
imp 950 1528
= 17 960
imp 957 1530
imp 1531 89
imp 1529 1532
imp 1533 89
* 1104 17
* 1104 1535
+ 1536 1133
= 666 1537
= 7 1363
imp 1539 89
all 1540
imp 1541 89
v n19
* 6 1543
s 1544
= 1381 1545
imp 1546 89
all 1547
imp 1548 89
v n20
* 1 1545
+ 1551 1379
= 1550 1552
imp 1553 89
all 1554
imp 1555 89
imp 1556 89
imp 1549 1557
imp 1558 89
v n17
* 6 1560
s 1561
= 1232 1562
imp 1563 89
all 1564
imp 1565 89
* 1 1562
+ 1567 659
= 1480 1568
imp 1569 89
all 1570
imp 1571 89
imp 1572 89
imp 1566 1573
imp 1574 89
s 833
+ 1576 1
v n15
* 6 1578
s 1579
= 1577 1580
imp 1581 89
all 1582
imp 1583 89
v n16
* 1 1580
+ 1586 833
= 1585 1587
imp 1588 89
all 1589
imp 1590 89
imp 1591 89
imp 1584 1592
imp 1593 89
* 6 1406
s 1595
= 240 1596
imp 1597 89
all 1598
imp 1599 89
* 1 1596
+ 1601 112
= 1413 1602
imp 1603 89
all 1604
imp 1605 89
imp 1606 89
imp 1600 1607
imp 1608 89
imp 1609 89
imp 1594 1610
imp 1611 89
imp 1612 89
imp 1575 1613
imp 1614 89
imp 1615 89
imp 1559 1616
imp 1617 89
imp 1618 89
imp 1542 1619
imp 1620 89
imp 1621 89
all 1622
imp 1623 89
= 946 1562
imp 1625 89
all 1626
imp 1627 89
+ 1567 519
= 1480 1629
imp 1630 89
all 1631
imp 1632 89
imp 1633 89
imp 1628 1634
imp 1635 89
= 169 1596
imp 1637 89
all 1638
imp 1639 89
+ 1601 17
= 1413 1641
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
imp 1640 1646
imp 1647 89
imp 1648 89
imp 1594 1649
imp 1650 89
imp 1651 89
imp 1636 1652
imp 1653 89
imp 1654 89
imp 1559 1655
imp 1656 89
imp 1657 89
imp 1542 1658
imp 1659 89
imp 1660 89
all 1661
imp 1662 89
= 519 1082
imp 186 1664
= 519 1086
imp 204 1666
imp 1667 89
imp 1665 1668
imp 1669 89
imp 1670 89
imp 1663 1671
imp 1672 89
imp 1673 89
imp 1624 1674
imp 1675 89
imp 1676 89
imp 1538 1677
imp 1678 89
imp 1679 89
imp 1534 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
imp 1685 89
all 1686
imp 1687 89
imp 1688 89
all 1689
imp 1690 89
imp 1691 89
all 1692
imp 1693 89
imp 1694 89
all 1695
imp 1696 89
imp 1697 89
* 1104 5
+ 1699 51
* 1104 1700
+ 1701 1133
= 659 1702
= 7 1379
imp 1704 89
all 1705
imp 1706 89
s 866
+ 1708 1
* 6 1480
s 1710
= 1709 1711
imp 1712 89
all 1713
imp 1714 89
* 1 1711
+ 1716 866
= 1543 1717
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
imp 1715 1722
imp 1723 89
* 6 1585
s 1725
= 706 1726
imp 1727 89
all 1728
imp 1729 89
* 1 1726
+ 1731 127
= 1560 1732
imp 1733 89
all 1734
imp 1735 89
imp 1736 89
imp 1730 1737
imp 1738 89
s 666
+ 1740 1
* 6 1413
s 1742
= 1741 1743
imp 1744 89
all 1745
imp 1746 89
* 1 1743
+ 1748 666
= 1578 1749
imp 1750 89
all 1751
imp 1752 89
imp 1753 89
imp 1747 1754
imp 1755 89
* 6 1345
s 1757
= 169 1758
imp 1759 89
all 1760
imp 1761 89
* 1 1758
+ 1763 17
= 1406 1764
imp 1765 89
all 1766
imp 1767 89
imp 1768 89
imp 1762 1769
imp 1770 89
imp 1771 89
imp 1756 1772
imp 1773 89
imp 1774 89
imp 1739 1775
imp 1776 89
imp 1777 89
imp 1724 1778
imp 1779 89
imp 1780 89
imp 1707 1781
imp 1782 89
imp 1783 89
all 1784
imp 1785 89
= 946 1726
imp 1787 89
all 1788
imp 1789 89
+ 1731 519
= 1560 1791
imp 1792 89
all 1793
imp 1794 89
imp 1795 89
imp 1790 1796
imp 1797 89
= 169 1743
imp 1799 89
all 1800
imp 1801 89
+ 1748 17
= 1578 1803
imp 1804 89
all 1805
imp 1806 89
imp 1807 89
imp 1802 1808
imp 1809 89
= 1232 1758
imp 1811 89
all 1812
imp 1813 89
+ 1763 659
= 1406 1815
imp 1816 89
all 1817
imp 1818 89
imp 1819 89
imp 1814 1820
imp 1821 89
imp 1822 89
imp 1810 1823
imp 1824 89
imp 1825 89
imp 1798 1826
imp 1827 89
imp 1828 89
imp 1724 1829
imp 1830 89
imp 1831 89
imp 1707 1832
imp 1833 89
imp 1834 89
all 1835
imp 1836 89
imp 1837 89
imp 1786 1838
imp 1839 89
imp 1840 89
imp 1703 1841
imp 1842 89
imp 1843 89
imp 1040 1844
imp 1845 89
imp 1846 89
all 1847
imp 1848 89
imp 1849 89
all 1850
imp 1851 89
imp 1852 89
all 1853
imp 1854 89
imp 1855 89
all 1856
imp 1857 89
imp 1858 89
* 1104 1699
+ 1860 51
+ 1861 1133
= 659 1862
= 7 0
imp 1864 89
all 1865
imp 1866 89
= 519 282
imp 1867 1868
+ 1081 1
+ 1870 0
= 519 1871
imp 97 1872
imp 1873 89
imp 1869 1874
imp 1875 89
imp 1876 1838
imp 1877 89
imp 1878 89
imp 1863 1879
imp 1880 89
imp 1881 89
imp 1040 1882
imp 1883 89
imp 1884 89
all 1885
imp 1886 89
imp 1887 89
all 1888
imp 1889 89
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
all 1894
imp 1895 89
imp 1896 89
= 1709 833
imp 1898 89
all 1899
imp 1900 89
* 666 666
+ 1902 833
= 659 1903
imp 1901 1904
+ 833 1
= 1906 866
imp 1907 89
all 1908
imp 1909 89
* 833 833
+ 1911 833
+ 1912 666
= 659 1913
imp 1910 1914
imp 1915 89
imp 1905 1916
imp 1917 89
* 1104 659
* 1104 1919
+ 1920 51
+ 1921 1133
= 1363 1922
= 1232 707
imp 1924 89
all 1925
imp 1926 89
* 705 705
+ 1928 519
= 1379 1929
imp 1927 1930
= 946 659
imp 1932 89
all 1933
imp 1934 89
+ 1246 705
= 1379 1936
imp 1935 1937
imp 1938 89
imp 1931 1939
imp 1940 89
= 112 1237
imp 1236 1942
= 112 1247
imp 1244 1944
imp 1945 89
imp 1943 1946
imp 1947 89
= 7 1578
imp 1949 89
all 1950
imp 1951 89
s 1413
s 1953
+ 1954 1
v n23
* 6 1956
s 1957
= 1955 1958
imp 1959 89
all 1960
imp 1961 89
v n24
* 1 1958
+ 1964 1953
= 1963 1965
imp 1966 89
all 1967
imp 1968 89
imp 1969 89
imp 1962 1970
imp 1971 89
s 1406
+ 1973 1
v n21
* 6 1975
s 1976
= 1974 1977
imp 1978 89
all 1979
imp 1980 89
v n22
* 1 1977
+ 1983 1406
= 1982 1984
imp 1985 89
all 1986
imp 1987 89
imp 1988 89
imp 1981 1989
imp 1990 89
= 946 1545
imp 1992 89
all 1993
imp 1994 89
+ 1551 519
= 1550 1996
imp 1997 89
all 1998
imp 1999 89
imp 2000 89
imp 1995 2001
imp 2002 89
= 706 1562
imp 2004 89
all 2005
imp 2006 89
+ 1567 127
= 1480 2008
imp 2009 89
all 2010
imp 2011 89
imp 2012 89
imp 2007 2013
imp 2014 89
imp 2015 89
imp 2003 2016
imp 2017 89
imp 2018 89
imp 1991 2019
imp 2020 89
imp 2021 89
imp 1972 2022
imp 2023 89
imp 2024 89
imp 1952 2025
imp 2026 89
imp 2027 89
all 2028
imp 2029 89
= 946 112
imp 2031 89
all 2032
imp 2033 89
+ 227 127
= 5 2035
imp 2034 2036
= 113 519
imp 2038 89
all 2039
imp 2040 89
+ 959 17
= 5 2042
imp 2041 2043
imp 2044 89
imp 2037 2045
imp 2046 89
= 1232 17
imp 2048 89
all 2049
imp 2050 89
+ 233 519
= 1 2052
imp 2051 2053
= 25 659
imp 2055 89
all 2056
imp 2057 89
+ 1246 5
= 1 2059
imp 2058 2060
imp 2061 89
imp 2054 2062
imp 2063 89
+ 1953 1
= 2065 1958
imp 2066 89
all 2067
imp 2068 89
+ 1964 1413
= 1963 2070
imp 2071 89
all 2072
imp 2073 89
imp 2074 89
imp 2069 2075
imp 2076 89
= 1709 1977
imp 2078 89
all 2079
imp 2080 89
+ 1983 866
= 1982 2082
imp 2083 89
all 2084
imp 2085 89
imp 2086 89
imp 2081 2087
imp 2088 89
= 169 1545
imp 2090 89
all 2091
imp 2092 89
+ 1551 17
= 1550 2094
imp 2095 89
all 2096
imp 2097 89
imp 2098 89
imp 2093 2099
imp 2100 89
= 1365 1562
imp 2102 89
all 2103
imp 2104 89
+ 1567 1363
= 1480 2106
imp 2107 89
all 2108
imp 2109 89
imp 2110 89
imp 2105 2111
imp 2112 89
imp 2113 89
imp 2101 2114
imp 2115 89
imp 2116 89
imp 2089 2117
imp 2118 89
imp 2119 89
imp 2077 2120
imp 2121 89
imp 2122 89
imp 1952 2123
imp 2124 89
imp 2125 89
all 2126
imp 2127 89
imp 2128 89
imp 2064 2129
imp 2130 89
imp 2131 89
imp 2047 2132
imp 2133 89
imp 2134 89
imp 2030 2135
imp 2136 89
imp 2137 89
imp 1948 2138
imp 2139 89
imp 2140 89
imp 1941 2141
imp 2142 89
imp 2143 89
imp 1923 2144
imp 2145 89
imp 2146 89
imp 1918 2147
imp 2148 89
imp 2149 89
all 2150
imp 2151 89
imp 2152 89
all 2153
imp 2154 89
imp 2155 89
all 2156
imp 2157 89
imp 2158 89
all 2159
imp 2160 89
imp 2161 89
all 2162
imp 2163 89
imp 2164 89
all 2165
imp 2166 89
imp 2167 89
all 2168
imp 2169 89
imp 2170 89
all 2171
imp 2172 89
imp 2173 89
all 2174
imp 2175 89
imp 2176 89
+ 1535 51
* 1104 2178
+ 2179 51
+ 2180 1133
= 519 2181
= 1577 1562
imp 2183 89
all 2184
imp 2185 89
+ 1567 833
= 1480 2187
imp 2188 89
all 2189
imp 2190 89
imp 2191 89
imp 2186 2192
imp 2193 89
= 706 1580
imp 2195 89
all 2196
imp 2197 89
+ 1586 127
= 1585 2199
imp 2200 89
all 2201
imp 2202 89
imp 2203 89
imp 2198 2204
imp 2205 89
= 1232 1596
imp 2207 89
all 2208
imp 2209 89
+ 1601 659
= 1413 2211
imp 2212 89
all 2213
imp 2214 89
imp 2215 89
imp 2210 2216
imp 2217 89
* 6 1363
s 2219
= 287 2220
imp 2221 89
all 2222
imp 2223 89
* 1 2220
+ 2225 0
= 1345 2226
imp 2227 89
all 2228
imp 2229 89
imp 2230 89
imp 2224 2231
imp 2232 89
imp 2233 89
imp 2218 2234
imp 2235 89
imp 2236 89
imp 2206 2237
imp 2238 89
imp 2239 89
imp 2194 2240
imp 2241 89
imp 2242 89
imp 1264 2243
imp 2244 89
imp 2245 89
all 2246
imp 2247 89
imp 990 89
imp 2248 2249
imp 2250 89
imp 2251 89
imp 1131 2252
imp 2253 89
imp 2254 89
imp 2182 2255
imp 2256 89
imp 2257 89
all 2258
imp 2259 89
imp 2260 89
all 2261
imp 2262 89
imp 2263 89
all 2264
imp 2265 89
imp 2266 89
= 666 1169
= 659 1014
imp 1013 2269
= 659 1022
imp 1020 2271
imp 2272 89
imp 2270 2273
imp 2274 89
imp 1092 89
= 706 239
imp 2277 89
all 2278
imp 2279 89
+ 254 112
= 1 2281
imp 2280 2282
= 240 127
imp 2284 89
all 2285
imp 2286 89
+ 1021 168
= 1 2288
imp 2287 2289
imp 2290 89
imp 2283 2291
imp 2292 89
s 1380
+ 2294 1
= 2295 1545
imp 2296 89
all 2297
imp 2298 89
+ 1551 1380
= 1550 2300
imp 2301 89
all 2302
imp 2303 89
imp 2304 89
imp 2299 2305
imp 2306 89
= 1709 1562
imp 2308 89
all 2309
imp 2310 89
+ 1567 866
= 1480 2312
imp 2313 89
all 2314
imp 2315 89
imp 2316 89
imp 2311 2317
imp 2318 89
= 169 1580
imp 2320 89
all 2321
imp 2322 89
+ 1586 17
= 1585 2324
imp 2325 89
all 2326
imp 2327 89
imp 2328 89
imp 2323 2329
imp 2330 89
= 1741 1596
imp 2332 89
all 2333
imp 2334 89
+ 1601 666
= 1413 2336
imp 2337 89
all 2338
imp 2339 89
imp 2340 89
imp 2335 2341
imp 2342 89
imp 2343 89
imp 2331 2344
imp 2345 89
imp 2346 89
imp 2319 2347
imp 2348 89
imp 2349 89
imp 2307 2350
imp 2351 89
imp 2352 89
imp 1542 2353
imp 2354 89
imp 2355 89
all 2356
imp 2357 89
imp 2358 89
imp 2293 2359
imp 2360 89
imp 2361 89
imp 2276 2362
imp 2363 89
imp 2364 89
imp 1624 2365
imp 2366 89
imp 2367 89
imp 2275 2368
imp 2369 89
imp 2370 89
imp 2268 2371
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
imp 2376 89
all 2377
imp 2378 89
imp 2379 89
all 2380
imp 2381 89
imp 2382 89
all 2383
imp 2384 89
imp 2385 89
all 2386
imp 2387 89
imp 2267 2388
imp 2177 2389
imp 1897 2390
imp 1859 2391
imp 1698 2392
imp 1527 2393
imp 1512 2394
imp 1492 2395
imp 1487 2396
imp 2397 89
imp 1484 2398
imp 2399 89
imp 1476 2400
imp 1244 2401
all 2402
all 2403
all 2404
all 2405
all 2406
imp 2407 89
imp 1405 2408
imp 2409 89
imp 2410 89
all 2411
imp 2412 89
imp 2413 89
all 2414
imp 2415 89
imp 2416 89
all 2417
imp 2418 89
imp 2419 89
all 2420
imp 2421 89
imp 2422 89
all 2423
imp 2424 89
imp 2425 89
all 2426
imp 2427 89
imp 2428 89
all 2429
imp 2430 89
imp 2431 89
all 2432
imp 2433 89
imp 2434 89
all 2435
imp 2436 89
= 169 127
imp 2438 89
all 2439
imp 2440 89
imp 2437 2441
all 2442
all 2443
all 2444
all 2445
= 1240 127
imp 2447 89
all 2448
imp 2449 89
= 1479 1543
imp 2451 89
all 2452
imp 2453 89
imp 2454 2398
imp 2455 89
imp 1476 2456
imp 1244 2457
all 2458
all 2459
all 2460
all 2461
all 2462
imp 2463 89
imp 1405 2464
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
all 2470
imp 2471 89
imp 2472 89
all 2473
imp 2474 89
imp 2475 89
all 2476
imp 2477 89
imp 2478 89
all 2479
imp 2480 89
imp 2481 89
all 2482
imp 2483 89
imp 2484 89
all 2485
imp 2486 89
imp 2487 89
all 2488
imp 2489 89
imp 2490 89
all 2491
imp 2492 89
imp 2493 2437
imp 2450 2494
all 2495
all 2496
all 2497
all 2498
all 2499
imp 2500 89
imp 2446 2501
imp 2502 89
imp 2503 89
imp 859 2504
imp 2505 89
= 1741 659
imp 2507 89
all 2508
imp 2509 89
+ 1245 659
= 127 2511
imp 2510 2512
+ 659 1
= 2514 666
imp 2515 89
all 2516
imp 2517 89
* 659 659
+ 2519 659
+ 2520 519
= 127 2521
imp 2518 2522
imp 2523 89
imp 2513 2524
imp 2525 89
= 112 659
= 17 519
imp 2528 89
imp 2527 2529
imp 2530 89
imp 1009 2531
imp 2526 2532
all 2533
all 2534
all 2535
all 2536
all 2537
all 2538
all 2539
= 912 659
imp 2541 89
all 2542
imp 2543 89
= 1232 917
imp 2545 89
all 2546
imp 2547 89
imp 2548 89
imp 2544 2549
imp 2550 89
+ 227 5
= 2552 519
= 127 5
= 112 17
imp 2555 89
imp 2554 2556
imp 2557 89
imp 883 2558
+ 17 112
= 2560 5
imp 2561 89
imp 966 2562
imp 2563 89
imp 117 2564
imp 2565 89
imp 2559 2566
imp 2567 89
imp 2568 89
imp 2553 2569
imp 2570 89
imp 2571 89
imp 2551 2572
imp 2573 89
= 1 519
imp 965 2575
imp 2574 2576
all 2577
all 2578
all 2579
all 2580
all 2581
all 2582
+ 127 112
+ 2584 1
= 2585 519
imp 2586 89
all 2587
imp 2588 89
= 127 0
imp 2590 89
= 706 519
imp 2592 89
all 2593
imp 2594 89
imp 2591 2595
imp 1148 89
imp 1147 2597
imp 2598 89
imp 2590 2599
imp 2600 89
imp 2596 2601
imp 2602 89
imp 2603 89
imp 2589 2604
imp 2605 89
imp 2606 89
imp 2041 2607
imp 2608 89
imp 2609 89
imp 957 2610
imp 2611 89
imp 1009 2612
all 2613
all 2614
all 2615
all 2616
all 2617
imp 1067 89
imp 108 2619
imp 2620 89
imp 2621 89
imp 121 2622
imp 2623 89
imp 910 2624
all 2625
all 2626
all 2627
imp 2628 89
imp 2618 2629
imp 2630 89
imp 2631 89
imp 2583 2632
imp 2633 89
imp 2634 89
imp 2540 2635
imp 2636 89
imp 1329 89
imp 1314 2638
imp 2639 89
imp 2640 89
imp 1200 2641
imp 2642 89
imp 2643 89
imp 2637 2644
imp 2645 89
hyp
= 1577 666
imp 2648 89
all 2649
imp 2650 89
+ 2519 666
= 1 2652
imp 2651 2653
+ 666 1
= 2655 833
imp 2656 89
all 2657
imp 2658 89
+ 1902 666
+ 2660 659
= 1 2661
imp 2659 2662
imp 2663 89
imp 2654 2664
imp 2665 89
= 127 666
imp 2527 89
imp 2667 2668
imp 2669 89
imp 2666 2670
imp 965 2671
= 1 1237
imp 1236 2673
= 1 1247
imp 1244 2675
imp 2676 89
imp 2674 2677
imp 2678 89
= 1709 17
imp 2680 89
all 2681
imp 2682 89
+ 233 833
= 1 2684
imp 2683 2685
= 25 866
imp 2687 89
all 2688
imp 2689 89
+ 1912 5
= 1 2691
imp 2690 2692
imp 2693 89
imp 2686 2694
imp 2695 89
= 519 833
imp 2554 89
imp 2697 2698
imp 2699 89
imp 2696 2700
imp 2679 2701
all 2702
= 1 2511
imp 2510 2704
= 1 2521
imp 2518 2706
imp 2707 89
imp 2705 2708
imp 2709 89
= 659 17
= 519 5
imp 2712 89
imp 2711 2713
imp 2714 89
imp 910 2715
imp 2710 2716
all 2717
all 2718
= 1577 127
imp 2720 89
all 2721
imp 2722 89
+ 911 666
= 1 2724
imp 2723 2725
= 128 833
imp 2727 89
all 2728
imp 2729 89
+ 2660 112
= 1 2731
imp 2730 2732
imp 2733 89
imp 2726 2734
imp 2735 89
= 666 17
imp 2737 968
imp 2738 89
imp 910 2739
imp 2736 2740
all 2741
all 2742
all 2743
spec 976 112 2647
spec 2744 17 2745
spec 2719 659 2746
spec 2703 519 2747
spec 2672 127 2748
= 127 1
imp 2750 2556
imp 2751 89
imp 391 2752
= 2560 1
imp 2754 89
imp 966 2755
imp 2756 89
imp 121 2757
imp 2758 89
imp 2753 2759
imp 2760 89
imp 2761 89
imp 978 2762
imp 2763 89
imp 2764 89
imp 2551 2765
imp 2766 89
= 519 951
imp 950 2768
= 519 960
imp 957 2770
imp 2771 89
imp 2769 2772
imp 2773 89
imp 2767 2774
= 228 666
imp 2776 89
all 2777
imp 2778 89
= 1741 254
imp 2780 89
all 2781
imp 2782 89
imp 2783 89
imp 2779 2784
imp 2785 89
= 234 659
= 519 1
imp 2788 2698
imp 2789 89
imp 219 2790
+ 5 127
= 2792 1
imp 2793 89
imp 2712 2794
imp 2795 89
imp 108 2796
imp 2797 89
imp 2791 2798
imp 2799 89
imp 2800 89
imp 2787 2801
imp 2802 89
imp 2803 89
imp 2786 2804
imp 2805 89
= 659 1237
imp 1236 2807
= 659 1247
imp 1244 2809
imp 2810 89
imp 2808 2811
imp 2812 89
imp 2806 2813
all 2814
= 228 833
imp 2816 89
all 2817
imp 2818 89
= 1577 254
imp 2820 89
all 2821
imp 2822 89
imp 2823 89
imp 2819 2824
imp 2825 89
= 234 666
= 659 1
imp 2828 991
imp 2829 89
imp 219 2830
= 659 5
imp 2832 997
imp 2833 89
imp 108 2834
imp 2835 89
imp 2831 2836
imp 2837 89
imp 2838 89
imp 2827 2839
imp 2840 89
imp 2841 89
imp 2826 2842
imp 2843 89
= 1741 112
imp 2845 89
all 2846
imp 2847 89
+ 227 659
= 666 2849
imp 2848 2850
= 113 666
imp 2852 89
all 2853
imp 2854 89
+ 2520 17
= 666 2856
imp 2855 2857
imp 2858 89
imp 2851 2859
imp 2860 89
imp 2844 2861
all 2862
all 2863
= 228 866
imp 2865 89
all 2866
imp 2867 89
= 1709 254
imp 2869 89
all 2870
imp 2871 89
imp 2872 89
imp 2868 2873
imp 2874 89
= 234 833
imp 2876 1004
imp 2877 89
imp 2878 89
imp 2875 2879
imp 2880 89
= 833 1014
imp 1013 2882
= 833 1022
imp 1020 2884
imp 2885 89
imp 2883 2886
imp 2887 89
imp 2881 2888
all 2889
all 2890
all 2891
spec 1032 127 2647
spec 2892 112 2893
spec 2864 17 2894
spec 2815 5 2895
spec 2775 1 2896
mp 1009 2897 2647
mp 1027 2749 2898
mp 2526 2899 2647
intro 2900
intro 2901
gen 2902
gen 2903
gen 2904
gen 2905
gen 2906
gen 2907
gen 2908
mp 2540 2647 2909
= 5 1237
imp 1236 2911
= 5 1247
imp 1244 2913
imp 2914 89
imp 2912 2915
imp 2916 89
imp 2679 104
imp 2917 2918
= 5 2511
imp 2510 2920
= 5 2521
imp 2518 2922
imp 2923 89
imp 2921 2924
imp 2925 89
imp 2710 104
imp 2926 2927
all 2928
= 1577 112
imp 2930 89
all 2931
imp 2932 89
+ 227 666
= 5 2934
imp 2933 2935
= 113 833
imp 2937 89
all 2938
imp 2939 89
+ 2660 17
= 5 2941
imp 2940 2942
imp 2943 89
imp 2936 2944
imp 2945 89
= 1 2934
imp 2933 2947
= 1 2941
imp 2940 2949
imp 2950 89
imp 2948 2951
imp 2952 89
imp 2953 104
imp 2946 2954
all 2955
all 2956
spec 1052 127 2647
spec 2957 112 2958
spec 2929 1 2959
spec 2919 519 2960
mp 965 2961 2647
+ 958 1
= 2963 666
imp 2964 89
all 2965
imp 2966 89
= 1741 1928
imp 2968 89
all 2969
imp 2970 89
imp 2971 89
imp 2967 2972
imp 2973 89
= 7 127
imp 2975 89
all 2976
imp 2977 89
= 127 112
imp 2979 89
imp 2788 2980
imp 2981 89
imp 2978 2982
= 519 112
+ 112 127
= 2985 1
imp 2986 89
imp 2984 2987
imp 2988 89
imp 779 2989
imp 2990 89
imp 2983 2991
imp 2992 89
imp 2993 89
imp 2541 2994
imp 2995 89
imp 2996 89
imp 2974 2997
imp 2998 89
imp 2999 2813
imp 2828 2713
imp 3001 89
imp 219 3002
+ 5 519
= 3004 1
imp 3005 89
imp 2832 3006
imp 3007 89
imp 108 3008
imp 3009 89
imp 3003 3010
imp 3011 89
imp 3012 89
imp 2827 3013
imp 3014 89
imp 3015 89
imp 2826 3016
imp 3017 89
= 666 2511
imp 2510 3019
= 666 2521
imp 2518 3021
imp 3022 89
imp 3020 3023
imp 3024 89
imp 3018 3025
all 3026
= 666 1
imp 3028 991
imp 3029 89
imp 219 3030
= 666 5
imp 3032 997
imp 3033 89
imp 108 3034
imp 3035 89
imp 3031 3036
imp 3037 89
imp 3038 89
imp 2876 3039
imp 3040 89
imp 3041 89
imp 2875 3042
imp 3043 89
= 833 2934
imp 2933 3045
= 833 2941
imp 2940 3047
imp 3048 89
imp 3046 3049
imp 3050 89
imp 3044 3051
all 3052
all 3053
= 228 1379
imp 3055 89
all 3056
imp 3057 89
= 1381 254
imp 3059 89
all 3060
imp 3061 89
imp 3062 89
imp 3058 3063
imp 3064 89
= 234 866
imp 3066 1004
imp 3067 89
imp 3068 89
imp 3065 3069
imp 3070 89
= 866 1014
imp 1013 3072
= 866 1022
imp 1020 3074
imp 3075 89
imp 3073 3076
imp 3077 89
imp 3071 3078
all 3079
all 3080
all 3081
spec 1032 519 2647
spec 3082 127 3083
spec 3054 112 3084
spec 3027 17 3085
spec 3000 5 3086
mp 2574 3087 2647
mp 2774 2962 3088
intro 3089
intro 3090
gen 3091
gen 3092
gen 3093
gen 3094
gen 3095
gen 3096
mp 2583 2647 3097
= 1240 5
imp 3099 89
all 3100
imp 3101 89
imp 965 3102
= 2514 5
imp 3104 89
all 3105
imp 3106 89
imp 2064 3107
all 3108
spec 1056 112 2647
spec 3109 17 3110
spec 3103 127 3111
mp 1027 3112 2647
mp 957 2647 3113
imp 965 779
imp 2064 108
all 3116
spec 1060 112 2647
spec 3117 17 3118
spec 3115 127 3119
mp 1027 3120 2647
mp 2041 2647 3121
+ 519 127
+ 3123 1
= 3124 5
imp 3125 89
all 3126
imp 3127 89
imp 965 3128
+ 659 17
+ 3130 1
= 3131 5
imp 3132 89
all 3133
imp 3134 89
imp 2064 3135
all 3136
spec 1070 112 2647
spec 3137 17 3138
spec 3129 127 3139
mp 1027 3140 2647
mp 2589 2647 3141
= 946 5
imp 3143 89
all 3144
imp 3145 89
imp 192 3146
imp 965 3147
= 1232 5
imp 3149 89
all 3150
imp 3151 89
imp 192 3152
imp 2064 3153
all 3154
spec 1079 112 2647
spec 3155 17 3156
spec 3148 127 3157
mp 1027 3158 2647
mp 2591 3159 2647
intro 3160
mp 2596 2647 3161
= 0 1014
imp 1013 3163
= 0 1022
imp 1020 3165
imp 3166 89
imp 3164 3167
imp 3168 89
+ 1081 127
= 0 3170
imp 3146 3171
= 8 519
imp 3173 89
all 3174
imp 3175 89
+ 959 1
= 0 3177
imp 3176 3178
imp 3179 89
imp 3172 3180
imp 3181 89
imp 2590 192
imp 3183 89
imp 3182 3184
spec 1096 112 2647
spec 3185 17 3186
subst 965 127 0 2647 2647
mp 3169 3187 3188
intro 3189
mp 2600 3162 3190
intro 3191
mp 2603 3142 3192
intro 3193
mp 2606 3122 3194
intro 3195
mp 2609 3114 3196
intro 3197
intro 3198
mp 1027 3199 2898
intro 3200
gen 3201
gen 3202
gen 3203
gen 3204
gen 3205
mp 2618 2647 3206
imp 1047 779
= 946 17
imp 3209 89
all 3210
imp 3211 89
+ 233 127
= 1 3213
imp 3212 3214
= 25 519
imp 3216 89
all 3217
imp 3218 89
+ 959 5
= 1 3220
imp 3219 3221
imp 3222 89
imp 3215 3223
imp 3224 89
imp 3225 3102
all 3226
spec 1056 17 2647
spec 3227 5 3228
spec 3208 1 3229
mp 910 3230 2647
mp 121 2647 3231
imp 1047 121
imp 3225 108
all 3234
spec 1060 17 2647
spec 3235 5 3236
spec 3233 1 3237
mp 910 3238 2647
mp 108 2647 3239
= 2585 5
imp 3241 89
all 3242
imp 3243 89
imp 1047 3244
+ 519 17
+ 3246 1
= 3247 5
imp 3248 89
all 3249
imp 3250 89
imp 3225 3251
all 3252
spec 1070 17 2647
spec 3253 5 3254
spec 3245 1 3255
mp 910 3256 2647
mp 1067 3240 3257
intro 3258
mp 2621 3232 3259
intro 3260
intro 3261
gen 3262
gen 3263
gen 3264
mp 2628 3207 3265
intro 3266
mp 2631 3098 3267
intro 3268
mp 2634 2910 3269
intro 3270
mp 2637 2647 3271
mp 1200 2647 2647
mp 1314 2647 2647
mp 1329 3274 2647
intro 3275
mp 2640 3273 3276
intro 3277
mp 2643 3272 3278
intro 3279
mp 2646 2647 3280
mp 859 2647 2647
mp 2446 2647 2647
mp 2500 3283 2647
intro 3284
mp 2503 3282 3285
intro 3286
mp 2506 3281 3287
intro 3288
intro 3289
= 1974 1349
imp 3291 89
all 3292
imp 3293 89
+ 1354 1406
= 666 3295
imp 3296 89
all 3297
imp 3298 89
imp 3299 89
imp 3294 3300
imp 3301 89
= 1347 572
imp 3303 89
all 3304
imp 3305 89
+ 1370 1345
= 519 3307
imp 3308 89
all 3309
imp 3310 89
imp 3311 89
imp 3306 3312
imp 3313 89
= 1365 1383
imp 3315 89
all 3316
imp 3317 89
+ 1388 1363
= 112 3319
imp 3320 89
all 3321
imp 3322 89
imp 3323 89
imp 3318 3324
imp 3325 89
imp 3326 89
imp 3314 3327
imp 3328 89
imp 3329 89
imp 3302 3330
imp 3331 89
imp 3332 89
imp 1344 3333
imp 3334 89
imp 3335 2464
imp 3336 89
imp 3337 89
all 3338
imp 3339 89
imp 3340 89
all 3341
imp 3342 89
imp 3343 89
all 3344
imp 3345 89
imp 3346 89
all 3347
imp 3348 89
imp 3349 89
all 3350
imp 3351 89
imp 3352 89
all 3353
imp 3354 89
imp 3355 89
all 3356
imp 3357 89
imp 3358 89
all 3359
imp 3360 89
imp 3361 89
all 3362
imp 3363 89
= 2065 1349
imp 3365 89
all 3366
imp 3367 89
+ 1354 1413
= 666 3369
imp 3370 89
all 3371
imp 3372 89
imp 3373 89
imp 3368 3374
imp 3375 89
= 1974 572
imp 3377 89
all 3378
imp 3379 89
+ 1370 1406
= 519 3381
imp 3382 89
all 3383
imp 3384 89
imp 3385 89
imp 3380 3386
imp 3387 89
= 1347 1383
imp 3389 89
all 3390
imp 3391 89
+ 1388 1345
= 112 3393
imp 3394 89
all 3395
imp 3396 89
imp 3397 89
imp 3392 3398
imp 3399 89
imp 3400 89
imp 3388 3401
imp 3402 89
imp 3403 89
imp 3376 3404
imp 3405 89
imp 3406 89
imp 1344 3407
imp 3408 89
= 1479 1550
imp 3410 89
all 3411
imp 3412 89
imp 3413 2398
imp 3414 89
imp 1476 3415
imp 1244 3416
all 3417
all 3418
all 3419
all 3420
all 3421
imp 3422 89
imp 3409 3423
imp 3424 89
imp 3425 89
all 3426
imp 3427 89
imp 3428 89
all 3429
imp 3430 89
imp 3431 89
all 3432
imp 3433 89
imp 3434 89
all 3435
imp 3436 89
imp 3437 89
all 3438
imp 3439 89
imp 3440 89
all 3441
imp 3442 89
imp 3443 89
all 3444
imp 3445 89
imp 3446 89
all 3447
imp 3448 89
imp 3449 89
all 3450
imp 3451 89
s 1578
+ 3453 1
= 3454 1349
imp 3455 89
all 3456
imp 3457 89
+ 1354 1578
= 666 3459
imp 3460 89
all 3461
imp 3462 89
imp 3463 89
imp 3458 3464
imp 3465 89
= 2065 572
imp 3467 89
all 3468
imp 3469 89
+ 1370 1413
= 519 3471
imp 3472 89
all 3473
imp 3474 89
imp 3475 89
imp 3470 3476
imp 3477 89
= 1974 1383
imp 3479 89
all 3480
imp 3481 89
+ 1388 1406
= 112 3483
imp 3484 89
all 3485
imp 3486 89
imp 3487 89
imp 3482 3488
imp 3489 89
imp 3490 89
imp 3478 3491
imp 3492 89
imp 3493 89
imp 3466 3494
imp 3495 89
imp 3496 89
imp 1344 3497
imp 3498 89
= 1479 1975
imp 3500 89
all 3501
imp 3502 89
imp 3503 2398
imp 3504 89
imp 1476 3505
imp 1244 3506
all 3507
all 3508
all 3509
all 3510
all 3511
imp 3512 89
imp 3499 3513
imp 3514 89
imp 3515 89
all 3516
imp 3517 89
imp 3518 89
all 3519
imp 3520 89
imp 3521 89
all 3522
imp 3523 89
imp 3524 89
all 3525
imp 3526 89
imp 3527 89
all 3528
imp 3529 89
imp 3530 89
all 3531
imp 3532 89
imp 3533 89
all 3534
imp 3535 89
imp 3536 89
all 3537
imp 3538 89
imp 3539 89
all 3540
imp 3541 89
s 1585
+ 3543 1
= 3544 1349
imp 3545 89
all 3546
imp 3547 89
+ 1354 1585
= 666 3549
imp 3550 89
all 3551
imp 3552 89
imp 3553 89
imp 3548 3554
imp 3555 89
= 3454 572
imp 3557 89
all 3558
imp 3559 89
+ 1370 1578
= 519 3561
imp 3562 89
all 3563
imp 3564 89
imp 3565 89
imp 3560 3566
imp 3567 89
= 2065 1383
imp 3569 89
all 3570
imp 3571 89
+ 1388 1413
= 112 3573
imp 3574 89
all 3575
imp 3576 89
imp 3577 89
imp 3572 3578
imp 3579 89
imp 3580 89
imp 3568 3581
imp 3582 89
imp 3583 89
imp 3556 3584
imp 3585 89
imp 3586 89
imp 1344 3587
imp 3588 89
= 1479 1982
imp 3590 89
all 3591
imp 3592 89
imp 3593 2398
imp 3594 89
imp 1476 3595
imp 1244 3596
all 3597
all 3598
all 3599
all 3600
all 3601
imp 3602 89
imp 3589 3603
imp 3604 89
imp 3605 89
all 3606
imp 3607 89
imp 3608 89
all 3609
imp 3610 89
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
all 3615
imp 3616 89
imp 3617 89
all 3618
imp 3619 89
imp 3620 89
all 3621
imp 3622 89
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
all 3627
imp 3628 89
imp 3629 89
all 3630
imp 3631 89
s 1560
+ 3633 1
= 3634 1349
imp 3635 89
all 3636
imp 3637 89
+ 1354 1560
= 666 3639
imp 3640 89
all 3641
imp 3642 89
imp 3643 89
imp 3638 3644
imp 3645 89
= 3544 572
imp 3647 89
all 3648
imp 3649 89
+ 1370 1585
= 519 3651
imp 3652 89
all 3653
imp 3654 89
imp 3655 89
imp 3650 3656
imp 3657 89
= 3454 1383
imp 3659 89
all 3660
imp 3661 89
+ 1388 1578
= 112 3663
imp 3664 89
all 3665
imp 3666 89
imp 3667 89
imp 3662 3668
imp 3669 89
imp 3670 89
imp 3658 3671
imp 3672 89
imp 3673 89
imp 3646 3674
imp 3675 89
imp 3676 89
imp 1344 3677
imp 3678 89
= 1479 1956
imp 3680 89
all 3681
imp 3682 89
imp 3683 2398
imp 3684 89
imp 1476 3685
imp 1244 3686
all 3687
all 3688
all 3689
all 3690
all 3691
imp 3692 89
imp 3679 3693
imp 3694 89
imp 3695 89
all 3696
imp 3697 89
imp 3698 89
all 3699
imp 3700 89
imp 3701 89
all 3702
imp 3703 89
imp 3704 89
all 3705
imp 3706 89
imp 3707 89
all 3708
imp 3709 89
imp 3710 89
all 3711
imp 3712 89
imp 3713 89
all 3714
imp 3715 89
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
all 3720
imp 3721 89
s 1480
+ 3723 1
= 3724 1349
imp 3725 89
all 3726
imp 3727 89
+ 1354 1480
= 666 3729
imp 3730 89
all 3731
imp 3732 89
imp 3733 89
imp 3728 3734
imp 3735 89
= 3634 572
imp 3737 89
all 3738
imp 3739 89
+ 1370 1560
= 519 3741
imp 3742 89
all 3743
imp 3744 89
imp 3745 89
imp 3740 3746
imp 3747 89
= 3544 1383
imp 3749 89
all 3750
imp 3751 89
+ 1388 1585
= 112 3753
imp 3754 89
all 3755
imp 3756 89
imp 3757 89
imp 3752 3758
imp 3759 89
imp 3760 89
imp 3748 3761
imp 3762 89
imp 3763 89
imp 3736 3764
imp 3765 89
imp 3766 89
imp 1344 3767
imp 3768 89
= 1479 1963
imp 3770 89
all 3771
imp 3772 89
imp 3773 2398
imp 3774 89
imp 1476 3775
imp 1244 3776
all 3777
all 3778
all 3779
all 3780
all 3781
imp 3782 89
imp 3769 3783
imp 3784 89
imp 3785 89
all 3786
imp 3787 89
imp 3788 89
all 3789
imp 3790 89
imp 3791 89
all 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
imp 3800 89
all 3801
imp 3802 89
imp 3803 89
all 3804
imp 3805 89
imp 3806 89
all 3807
imp 3808 89
imp 3809 89
all 3810
imp 3811 89
s 1543
+ 3813 1
= 3814 1349
imp 3815 89
all 3816
imp 3817 89
+ 1354 1543
= 666 3819
imp 3820 89
all 3821
imp 3822 89
imp 3823 89
imp 3818 3824
imp 3825 89
= 3724 572
imp 3827 89
all 3828
imp 3829 89
+ 1370 1480
= 519 3831
imp 3832 89
all 3833
imp 3834 89
imp 3835 89
imp 3830 3836
imp 3837 89
= 3634 1383
imp 3839 89
all 3840
imp 3841 89
+ 1388 1560
= 112 3843
imp 3844 89
all 3845
imp 3846 89
imp 3847 89
imp 3842 3848
imp 3849 89
imp 3850 89
imp 3838 3851
imp 3852 89
imp 3853 89
imp 3826 3854
imp 3855 89
imp 3856 89
imp 1344 3857
imp 3858 89
v n25
= 1479 3860
imp 3861 89
all 3862
imp 3863 89
imp 3864 2398
imp 3865 89
imp 1476 3866
imp 1244 3867
all 3868
all 3869
all 3870
all 3871
all 3872
imp 3873 89
imp 3859 3874
imp 3875 89
imp 3876 89
all 3877
imp 3878 89
imp 3879 89
all 3880
imp 3881 89
imp 3882 89
all 3883
imp 3884 89
imp 3885 89
all 3886
imp 3887 89
imp 3888 89
all 3889
imp 3890 89
imp 3891 89
all 3892
imp 3893 89
imp 3894 89
all 3895
imp 3896 89
imp 3897 89
all 3898
imp 3899 89
imp 3900 89
all 3901
imp 3902 89
s 1550
+ 3904 1
= 3905 1349
imp 3906 89
all 3907
imp 3908 89
+ 1354 1550
= 666 3910
imp 3911 89
all 3912
imp 3913 89
imp 3914 89
imp 3909 3915
imp 3916 89
= 3814 572
imp 3918 89
all 3919
imp 3920 89
+ 1370 1543
= 519 3922
imp 3923 89
all 3924
imp 3925 89
imp 3926 89
imp 3921 3927
imp 3928 89
= 3724 1383
imp 3930 89
all 3931
imp 3932 89
+ 1388 1480
= 112 3934
imp 3935 89
all 3936
imp 3937 89
imp 3938 89
imp 3933 3939
imp 3940 89
imp 3941 89
imp 3929 3942
imp 3943 89
imp 3944 89
imp 3917 3945
imp 3946 89
imp 3947 89
imp 1344 3948
imp 3949 89
v n26
= 1479 3951
imp 3952 89
all 3953
imp 3954 89
imp 3955 2398
imp 3956 89
imp 1476 3957
imp 1244 3958
all 3959
all 3960
all 3961
all 3962
all 3963
imp 3964 89
imp 3950 3965
imp 3966 89
imp 3967 89
all 3968
imp 3969 89
imp 3970 89
all 3971
imp 3972 89
imp 3973 89
all 3974
imp 3975 89
imp 3976 89
all 3977
imp 3978 89
imp 3979 89
all 3980
imp 3981 89
imp 3982 89
all 3983
imp 3984 89
imp 3985 89
all 3986
imp 3987 89
imp 3988 89
all 3989
imp 3990 89
imp 3991 89
all 3992
imp 3993 89
s 1975
+ 3995 1
= 3996 1349
imp 3997 89
all 3998
imp 3999 89
+ 1354 1975
= 666 4001
imp 4002 89
all 4003
imp 4004 89
imp 4005 89
imp 4000 4006
imp 4007 89
= 3905 572
imp 4009 89
all 4010
imp 4011 89
+ 1370 1550
= 519 4013
imp 4014 89
all 4015
imp 4016 89
imp 4017 89
imp 4012 4018
imp 4019 89
= 3814 1383
imp 4021 89
all 4022
imp 4023 89
+ 1388 1543
= 112 4025
imp 4026 89
all 4027
imp 4028 89
imp 4029 89
imp 4024 4030
imp 4031 89
imp 4032 89
imp 4020 4033
imp 4034 89
imp 4035 89
imp 4008 4036
imp 4037 89
imp 4038 89
imp 1344 4039
imp 4040 89
v n27
= 1479 4042
imp 4043 89
all 4044
imp 4045 89
imp 4046 2398
imp 4047 89
imp 1476 4048
imp 1244 4049
all 4050
all 4051
all 4052
all 4053
all 4054
imp 4055 89
imp 4041 4056
imp 4057 89
imp 4058 89
all 4059
imp 4060 89
imp 4061 89
all 4062
imp 4063 89
imp 4064 89
all 4065
imp 4066 89
imp 4067 89
all 4068
imp 4069 89
imp 4070 89
all 4071
imp 4072 89
imp 4073 89
all 4074
imp 4075 89
imp 4076 89
all 4077
imp 4078 89
imp 4079 89
all 4080
imp 4081 89
imp 4082 89
all 4083
imp 4084 89
= 1560 1337
imp 4086 89
all 4087
imp 4088 89
imp 4089 89
imp 1335 4090
imp 4091 89
imp 4092 3948
imp 4093 89
= 1982 1415
imp 4095 89
all 4096
imp 4097 89
imp 4098 89
imp 1412 4099
imp 4100 89
imp 4101 1474
imp 4102 89
v n28
= 4104 1552
imp 4105 89
all 4106
imp 4107 89
imp 4108 89
imp 1549 4109
imp 4110 89
imp 4111 1616
imp 4112 89
imp 4113 89
imp 1542 4114
imp 4115 89
imp 4116 89
all 4117
imp 4118 89
imp 4111 1655
imp 4120 89
imp 4121 89
imp 1542 4122
imp 4123 89
imp 4124 89
all 4125
imp 4126 89
imp 4127 1671
imp 4128 89
imp 4129 89
imp 4119 4130
imp 4131 89
imp 4132 89
imp 1538 4133
imp 4134 89
imp 4135 89
imp 1534 4136
imp 4137 89
imp 4138 89
all 4139
imp 4140 89
imp 4141 89
all 4142
imp 4143 89
imp 4144 89
all 4145
imp 4146 89
imp 4147 89
all 4148
imp 4149 89
imp 4150 89
all 4151
imp 4152 89
imp 4153 89
= 4042 1717
imp 4155 89
all 4156
imp 4157 89
imp 4158 89
imp 1715 4159
imp 4160 89
imp 4161 1778
imp 4162 89
imp 4163 89
imp 1707 4164
imp 4165 89
imp 4166 89
all 4167
imp 4168 89
imp 4161 1829
imp 4170 89
imp 4171 89
imp 1707 4172
imp 4173 89
imp 4174 89
all 4175
imp 4176 89
imp 4177 89
imp 4169 4178
imp 4179 89
imp 4180 89
imp 1703 4181
imp 4182 89
imp 4183 89
imp 1040 4184
imp 4185 89
imp 4186 89
all 4187
imp 4188 89
imp 4189 89
all 4190
imp 4191 89
imp 4192 89
all 4193
imp 4194 89
imp 4195 89
all 4196
imp 4197 89
imp 4198 89
imp 1876 4178
imp 4200 89
imp 4201 89
imp 1863 4202
imp 4203 89
imp 4204 89
imp 1040 4205
imp 4206 89
imp 4207 89
all 4208
imp 4209 89
imp 4210 89
all 4211
imp 4212 89
imp 4213 89
all 4214
imp 4215 89
imp 4216 89
all 4217
imp 4218 89
imp 4219 89
v n32
= 4221 1965
imp 4222 89
all 4223
imp 4224 89
imp 4225 89
imp 1962 4226
imp 4227 89
imp 4228 2022
imp 4229 89
imp 4230 89
imp 1952 4231
imp 4232 89
imp 4233 89
all 4234
imp 4235 89
= 4221 2070
imp 4237 89
all 4238
imp 4239 89
imp 4240 89
imp 2069 4241
imp 4242 89
imp 4243 2120
imp 4244 89
imp 4245 89
imp 1952 4246
imp 4247 89
imp 4248 89
all 4249
imp 4250 89
imp 4251 89
imp 2064 4252
imp 4253 89
imp 4254 89
imp 2047 4255
imp 4256 89
imp 4257 89
imp 4236 4258
imp 4259 89
imp 4260 89
imp 1948 4261
imp 4262 89
imp 4263 89
imp 1941 4264
imp 4265 89
imp 4266 89
imp 1923 4267
imp 4268 89
imp 4269 89
imp 1918 4270
imp 4271 89
imp 4272 89
all 4273
imp 4274 89
imp 4275 89
all 4276
imp 4277 89
imp 4278 89
all 4279
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
imp 4284 89
all 4285
imp 4286 89
imp 4287 89
all 4288
imp 4289 89
imp 4290 89
all 4291
imp 4292 89
imp 4293 89
all 4294
imp 4295 89
imp 4296 89
all 4297
imp 4298 89
imp 4299 89
= 3951 2187
imp 4301 89
all 4302
imp 4303 89
imp 4304 89
imp 2186 4305
imp 4306 89
imp 4307 2240
imp 4308 89
imp 4309 89
imp 1264 4310
imp 4311 89
imp 4312 89
all 4313
imp 4314 89
imp 4315 2249
imp 4316 89
imp 4317 89
imp 1131 4318
imp 4319 89
imp 4320 89
imp 2182 4321
imp 4322 89
imp 4323 89
all 4324
imp 4325 89
imp 4326 89
all 4327
imp 4328 89
imp 4329 89
all 4330
imp 4331 89
imp 4332 89
= 4104 2300
imp 4334 89
all 4335
imp 4336 89
imp 4337 89
imp 2299 4338
imp 4339 89
imp 4340 2350
imp 4341 89
imp 4342 89
imp 1542 4343
imp 4344 89
imp 4345 89
all 4346
imp 4347 89
imp 4348 89
imp 2293 4349
imp 4350 89
imp 4351 89
imp 2276 4352
imp 4353 89
imp 4354 89
imp 4119 4355
imp 4356 89
imp 4357 89
imp 2275 4358
imp 4359 89
imp 4360 89
imp 2268 4361
imp 4362 89
imp 4363 89
all 4364
imp 4365 89
imp 4366 89
all 4367
imp 4368 89
imp 4369 89
all 4370
imp 4371 89
imp 4372 89
all 4373
imp 4374 89
imp 4375 89
all 4376
imp 4377 89
imp 4333 4378
imp 4300 4379
imp 4220 4380
imp 4199 4381
imp 4154 4382
imp 1527 4383
imp 1512 4384
imp 1492 4385
imp 1487 4386
imp 4387 89
imp 3955 4388
imp 4389 89
imp 4103 4390
imp 1244 4391
all 4392
all 4393
all 4394
all 4395
all 4396
imp 4397 89
imp 4094 4398
imp 4399 89
imp 4400 89
all 4401
imp 4402 89
imp 4403 89
all 4404
imp 4405 89
imp 4406 89
all 4407
imp 4408 89
imp 4409 89
all 4410
imp 4411 89
imp 4412 89
all 4413
imp 4414 89
imp 4415 89
all 4416
imp 4417 89
imp 4418 89
all 4419
imp 4420 89
imp 4421 89
all 4422
imp 4423 89
spec 4083 833 2647
= 287 1580
imp 4426 89
all 4427
imp 4428 89
+ 1586 0
= 1585 4430
imp 4431 89
all 4432
imp 4433 89
imp 4434 89
imp 4429 4435
imp 4436 89
imp 4437 3857
imp 4438 89
* 707 1550
s 4440
= 706 4441
imp 4442 89
all 4443
imp 4444 89
* 1 4441
+ 4446 127
= 1975 4447
imp 4448 89
all 4449
imp 4450 89
imp 4451 89
imp 4445 4452
imp 4453 89
imp 4454 1474
imp 4455 89
* 6 3951
s 4457
= 1381 4458
imp 4459 89
all 4460
imp 4461 89
* 1 4458
+ 4463 1379
= 4042 4464
imp 4465 89
all 4466
imp 4467 89
imp 4468 89
imp 4462 4469
imp 4470 89
imp 4471 1616
imp 4472 89
imp 4473 89
imp 1542 4474
imp 4475 89
imp 4476 89
all 4477
imp 4478 89
imp 4471 1655
imp 4480 89
imp 4481 89
imp 1542 4482
imp 4483 89
imp 4484 89
all 4485
imp 4486 89
imp 4487 1671
imp 4488 89
imp 4489 89
imp 4479 4490
imp 4491 89
imp 4492 89
imp 1538 4493
imp 4494 89
imp 4495 89
imp 1534 4496
imp 4497 89
imp 4498 89
all 4499
imp 4500 89
imp 4501 89
all 4502
imp 4503 89
imp 4504 89
all 4505
imp 4506 89
imp 4507 89
all 4508
imp 4509 89
imp 4510 89
all 4511
imp 4512 89
imp 4513 89
* 6 3860
s 4515
= 1709 4516
imp 4517 89
all 4518
imp 4519 89
* 1 4516
+ 4521 866
= 3951 4522
imp 4523 89
all 4524
imp 4525 89
imp 4526 89
imp 4520 4527
imp 4528 89
imp 4529 1778
imp 4530 89
imp 4531 89
imp 1707 4532
imp 4533 89
imp 4534 89
all 4535
imp 4536 89
imp 4529 1829
imp 4538 89
imp 4539 89
imp 1707 4540
imp 4541 89
imp 4542 89
all 4543
imp 4544 89
imp 4545 89
imp 4537 4546
imp 4547 89
imp 4548 89
imp 1703 4549
imp 4550 89
imp 4551 89
imp 1040 4552
imp 4553 89
imp 4554 89
all 4555
imp 4556 89
imp 4557 89
all 4558
imp 4559 89
imp 4560 89
all 4561
imp 4562 89
imp 4563 89
all 4564
imp 4565 89
imp 4566 89
imp 1876 4546
imp 4568 89
imp 4569 89
imp 1863 4570
imp 4571 89
imp 4572 89
imp 1040 4573
imp 4574 89
imp 4575 89
all 4576
imp 4577 89
imp 4578 89
all 4579
imp 4580 89
imp 4581 89
all 4582
imp 4583 89
imp 4584 89
all 4585
imp 4586 89
imp 4587 89
v n30
* 6 4589
s 4590
= 1955 4591
imp 4592 89
all 4593
imp 4594 89
v n31
* 1 4591
+ 4597 1953
= 4596 4598
imp 4599 89
all 4600
imp 4601 89
imp 4602 89
imp 4595 4603
imp 4604 89
imp 4605 2022
imp 4606 89
imp 4607 89
imp 1952 4608
imp 4609 89
imp 4610 89
all 4611
imp 4612 89
= 2065 4591
imp 4614 89
all 4615
imp 4616 89
+ 4597 1413
= 4596 4618
imp 4619 89
all 4620
imp 4621 89
imp 4622 89
imp 4617 4623
imp 4624 89
imp 4625 2120
imp 4626 89
imp 4627 89
imp 1952 4628
imp 4629 89
imp 4630 89
all 4631
imp 4632 89
imp 4633 89
imp 2064 4634
imp 4635 89
imp 4636 89
imp 2047 4637
imp 4638 89
imp 4639 89
imp 4613 4640
imp 4641 89
imp 4642 89
imp 1948 4643
imp 4644 89
imp 4645 89
imp 1941 4646
imp 4647 89
imp 4648 89
imp 1923 4649
imp 4650 89
imp 4651 89
imp 1918 4652
imp 4653 89
imp 4654 89
all 4655
imp 4656 89
imp 4657 89
all 4658
imp 4659 89
imp 4660 89
all 4661
imp 4662 89
imp 4663 89
all 4664
imp 4665 89
imp 4666 89
all 4667
imp 4668 89
imp 4669 89
all 4670
imp 4671 89
imp 4672 89
all 4673
imp 4674 89
imp 4675 89
all 4676
imp 4677 89
imp 4678 89
all 4679
imp 4680 89
imp 4681 89
* 6 1963
s 4683
= 1577 4684
imp 4685 89
all 4686
imp 4687 89
* 1 4684
+ 4689 833
= 3860 4690
imp 4691 89
all 4692
imp 4693 89
imp 4694 89
imp 4688 4695
imp 4696 89
imp 4697 2240
imp 4698 89
imp 4699 89
imp 1264 4700
imp 4701 89
imp 4702 89
all 4703
imp 4704 89
imp 4705 2249
imp 4706 89
imp 4707 89
imp 1131 4708
imp 4709 89
imp 4710 89
imp 2182 4711
imp 4712 89
imp 4713 89
all 4714
imp 4715 89
imp 4716 89
all 4717
imp 4718 89
imp 4719 89
all 4720
imp 4721 89
imp 4722 89
= 2295 4458
imp 4724 89
all 4725
imp 4726 89
+ 4463 1380
= 4042 4728
imp 4729 89
all 4730
imp 4731 89
imp 4732 89
imp 4727 4733
imp 4734 89
imp 4735 2350
imp 4736 89
imp 4737 89
imp 1542 4738
imp 4739 89
imp 4740 89
all 4741
imp 4742 89
imp 4743 89
imp 2293 4744
imp 4745 89
imp 4746 89
imp 2276 4747
imp 4748 89
imp 4749 89
imp 4479 4750
imp 4751 89
imp 4752 89
imp 2275 4753
imp 4754 89
imp 4755 89
imp 2268 4756
imp 4757 89
imp 4758 89
all 4759
imp 4760 89
imp 4761 89
all 4762
imp 4763 89
imp 4764 89
all 4765
imp 4766 89
imp 4767 89
all 4768
imp 4769 89
imp 4770 89
all 4771
imp 4772 89
imp 4723 4773
imp 4682 4774
imp 4588 4775
imp 4567 4776
imp 4514 4777
imp 1527 4778
imp 1512 4779
imp 1492 4780
imp 1487 4781
imp 4782 89
imp 3864 4783
imp 4784 89
imp 4456 4785
imp 1244 4786
all 4787
all 4788
all 4789
all 4790
all 4791
imp 4792 89
imp 4439 4793
imp 4794 89
imp 4795 89
all 4796
imp 4797 89
imp 4798 89
all 4799
imp 4800 89
imp 4801 89
all 4802
imp 4803 89
imp 4804 89
all 4805
imp 4806 89
imp 4807 89
all 4808
imp 4809 89
imp 4810 89
all 4811
imp 4812 89
imp 4813 89
all 4814
imp 4815 89
spec 4422 666 2647
= 287 1743
imp 4818 89
all 4819
imp 4820 89
+ 1748 0
= 1578 4822
imp 4823 89
all 4824
imp 4825 89
imp 4826 89
imp 4821 4827
imp 4828 89
= 1406 3729
imp 4830 89
all 4831
imp 4832 89
imp 4833 89
imp 3728 4834
imp 4835 89
imp 4836 3764
imp 4837 89
imp 4838 89
imp 4829 4839
imp 4840 89
* 707 1543
s 4842
= 706 4843
imp 4844 89
all 4845
imp 4846 89
* 1 4843
+ 4848 127
= 1550 4849
imp 4850 89
all 4851
imp 4852 89
imp 4853 89
imp 4847 4854
imp 4855 89
= 1480 1430
imp 4857 89
all 4858
imp 4859 89
imp 4860 89
imp 1428 4861
imp 4862 89
imp 4863 1471
imp 4864 89
imp 4865 89
imp 4856 4866
imp 4867 89
= 1381 4516
imp 4869 89
all 4870
imp 4871 89
+ 4521 1379
= 3951 4873
imp 4874 89
all 4875
imp 4876 89
imp 4877 89
imp 4872 4878
imp 4879 89
= 1963 1568
imp 4881 89
all 4882
imp 4883 89
imp 4884 89
imp 1566 4885
imp 4886 89
imp 4887 1613
imp 4888 89
imp 4889 89
imp 4880 4890
imp 4891 89
imp 4892 89
imp 1542 4893
imp 4894 89
imp 4895 89
all 4896
imp 4897 89
= 1963 1629
imp 4899 89
all 4900
imp 4901 89
imp 4902 89
imp 1628 4903
imp 4904 89
imp 4905 1652
imp 4906 89
imp 4907 89
imp 4880 4908
imp 4909 89
imp 4910 89
imp 1542 4911
imp 4912 89
imp 4913 89
all 4914
imp 4915 89
imp 4916 1671
imp 4917 89
imp 4918 89
imp 4898 4919
imp 4920 89
imp 4921 89
imp 1538 4922
imp 4923 89
imp 4924 89
imp 1534 4925
imp 4926 89
imp 4927 89
all 4928
imp 4929 89
imp 4930 89
all 4931
imp 4932 89
imp 4933 89
all 4934
imp 4935 89
imp 4936 89
all 4937
imp 4938 89
imp 4939 89
all 4940
imp 4941 89
imp 4942 89
= 1709 4684
imp 4944 89
all 4945
imp 4946 89
+ 4689 866
= 3860 4948
imp 4949 89
all 4950
imp 4951 89
imp 4952 89
imp 4947 4953
imp 4954 89
= 1956 1732
imp 4956 89
all 4957
imp 4958 89
imp 4959 89
imp 1730 4960
imp 4961 89
imp 4962 1775
imp 4963 89
imp 4964 89
imp 4955 4965
imp 4966 89
imp 4967 89
imp 1707 4968
imp 4969 89
imp 4970 89
all 4971
imp 4972 89
= 1956 1791
imp 4974 89
all 4975
imp 4976 89
imp 4977 89
imp 1790 4978
imp 4979 89
imp 4980 1826
imp 4981 89
imp 4982 89
imp 4955 4983
imp 4984 89
imp 4985 89
imp 1707 4986
imp 4987 89
imp 4988 89
all 4989
imp 4990 89
imp 4991 89
imp 4973 4992
imp 4993 89
imp 4994 89
imp 1703 4995
imp 4996 89
imp 4997 89
imp 1040 4998
imp 4999 89
imp 5000 89
all 5001
imp 5002 89
imp 5003 89
all 5004
imp 5005 89
imp 5006 89
all 5007
imp 5008 89
imp 5009 89
all 5010
imp 5011 89
imp 5012 89
imp 1876 4992
imp 5014 89
imp 5015 89
imp 1863 5016
imp 5017 89
imp 5018 89
imp 1040 5019
imp 5020 89
imp 5021 89
all 5022
imp 5023 89
imp 5024 89
all 5025
imp 5026 89
imp 5027 89
all 5028
imp 5029 89
imp 5030 89
all 5031
imp 5032 89
imp 5033 89
v n29
* 6 5035
s 5036
= 1955 5037
imp 5038 89
all 5039
imp 5040 89
* 1 5037
+ 5042 1953
= 4589 5043
imp 5044 89
all 5045
imp 5046 89
imp 5047 89
imp 5041 5048
imp 5049 89
= 4104 1984
imp 5051 89
all 5052
imp 5053 89
imp 5054 89
imp 1981 5055
imp 5056 89
imp 5057 2019
imp 5058 89
imp 5059 89
imp 5050 5060
imp 5061 89
imp 5062 89
imp 1952 5063
imp 5064 89
imp 5065 89
all 5066
imp 5067 89
= 2065 5037
imp 5069 89
all 5070
imp 5071 89
+ 5042 1413
= 4589 5073
imp 5074 89
all 5075
imp 5076 89
imp 5077 89
imp 5072 5078
imp 5079 89
= 4104 2082
imp 5081 89
all 5082
imp 5083 89
imp 5084 89
imp 2081 5085
imp 5086 89
imp 5087 2117
imp 5088 89
imp 5089 89
imp 5080 5090
imp 5091 89
imp 5092 89
imp 1952 5093
imp 5094 89
imp 5095 89
all 5096
imp 5097 89
imp 5098 89
imp 2064 5099
imp 5100 89
imp 5101 89
imp 2047 5102
imp 5103 89
imp 5104 89
imp 5068 5105
imp 5106 89
imp 5107 89
imp 1948 5108
imp 5109 89
imp 5110 89
imp 1941 5111
imp 5112 89
imp 5113 89
imp 1923 5114
imp 5115 89
imp 5116 89
imp 1918 5117
imp 5118 89
imp 5119 89
all 5120
imp 5121 89
imp 5122 89
all 5123
imp 5124 89
imp 5125 89
all 5126
imp 5127 89
imp 5128 89
all 5129
imp 5130 89
imp 5131 89
all 5132
imp 5133 89
imp 5134 89
all 5135
imp 5136 89
imp 5137 89
all 5138
imp 5139 89
imp 5140 89
all 5141
imp 5142 89
imp 5143 89
all 5144
imp 5145 89
imp 5146 89
= 1577 1958
imp 5148 89
all 5149
imp 5150 89
+ 1964 833
= 1963 5152
imp 5153 89
all 5154
imp 5155 89
imp 5156 89
imp 5151 5157
imp 5158 89
= 1982 2199
imp 5160 89
all 5161
imp 5162 89
imp 5163 89
imp 2198 5164
imp 5165 89
imp 5166 2237
imp 5167 89
imp 5168 89
imp 5159 5169
imp 5170 89
imp 5171 89
imp 1264 5172
imp 5173 89
imp 5174 89
all 5175
imp 5176 89
imp 5177 2249
imp 5178 89
imp 5179 89
imp 1131 5180
imp 5181 89
imp 5182 89
imp 2182 5183
imp 5184 89
imp 5185 89
all 5186
imp 5187 89
imp 5188 89
all 5189
imp 5190 89
imp 5191 89
all 5192
imp 5193 89
imp 5194 89
= 2295 4516
imp 5196 89
all 5197
imp 5198 89
+ 4521 1380
= 3951 5200
imp 5201 89
all 5202
imp 5203 89
imp 5204 89
imp 5199 5205
imp 5206 89
= 1963 2312
imp 5208 89
all 5209
imp 5210 89
imp 5211 89
imp 2311 5212
imp 5213 89
imp 5214 2347
imp 5215 89
imp 5216 89
imp 5207 5217
imp 5218 89
imp 5219 89
imp 1542 5220
imp 5221 89
imp 5222 89
all 5223
imp 5224 89
imp 5225 89
imp 2293 5226
imp 5227 89
imp 5228 89
imp 2276 5229
imp 5230 89
imp 5231 89
imp 4898 5232
imp 5233 89
imp 5234 89
imp 2275 5235
imp 5236 89
imp 5237 89
imp 2268 5238
imp 5239 89
imp 5240 89
all 5241
imp 5242 89
imp 5243 89
all 5244
imp 5245 89
imp 5246 89
all 5247
imp 5248 89
imp 5249 89
all 5250
imp 5251 89
imp 5252 89
all 5253
imp 5254 89
imp 5195 5255
imp 5147 5256
imp 5034 5257
imp 5013 5258
imp 4943 5259
imp 1527 5260
imp 1512 5261
imp 1492 5262
imp 1487 5263
imp 5264 89
imp 3773 5265
imp 5266 89
imp 4868 5267
imp 1244 5268
all 5269
all 5270
all 5271
all 5272
all 5273
imp 5274 89
imp 4841 5275
imp 5276 89
imp 5277 89
all 5278
imp 5279 89
imp 5280 89
all 5281
imp 5282 89
imp 5283 89
all 5284
imp 5285 89
imp 5286 89
all 5287
imp 5288 89
imp 5289 89
all 5290
imp 5291 89
imp 5292 89
all 5293
imp 5294 89
spec 4814 659 2647
= 287 1596
imp 5297 89
all 5298
imp 5299 89
+ 1601 0
= 1413 5301
imp 5302 89
all 5303
imp 5304 89
imp 5305 89
imp 5300 5306
imp 5307 89
= 3634 2220
imp 5309 89
all 5310
imp 5311 89
+ 2225 1560
= 1345 5313
imp 5314 89
all 5315
imp 5316 89
imp 5317 89
imp 5312 5318
imp 5319 89
imp 5320 3674
imp 5321 89
imp 5322 89
imp 5308 5323
imp 5324 89
* 707 1480
s 5326
= 706 5327
imp 5328 89
all 5329
imp 5330 89
* 1 5327
+ 5332 127
= 1543 5333
imp 5334 89
all 5335
imp 5336 89
imp 5337 89
imp 5331 5338
imp 5339 89
* 707 1585
s 5341
= 240 5342
imp 5343 89
all 5344
imp 5345 89
* 1 5342
+ 5347 112
= 1560 5348
imp 5349 89
all 5350
imp 5351 89
imp 5352 89
imp 5346 5353
imp 5354 89
imp 5355 1471
imp 5356 89
imp 5357 89
imp 5340 5358
imp 5359 89
= 1381 4684
imp 5361 89
all 5362
imp 5363 89
+ 4689 1379
= 3860 5365
imp 5366 89
all 5367
imp 5368 89
imp 5369 89
imp 5364 5370
imp 5371 89
* 6 1982
s 5373
= 1232 5374
imp 5375 89
all 5376
imp 5377 89
* 1 5374
+ 5379 659
= 1956 5380
imp 5381 89
all 5382
imp 5383 89
imp 5384 89
imp 5378 5385
imp 5386 89
imp 5387 1613
imp 5388 89
imp 5389 89
imp 5372 5390
imp 5391 89
imp 5392 89
imp 1542 5393
imp 5394 89
imp 5395 89
all 5396
imp 5397 89
= 946 5374
imp 5399 89
all 5400
imp 5401 89
+ 5379 519
= 1956 5403
imp 5404 89
all 5405
imp 5406 89
imp 5407 89
imp 5402 5408
imp 5409 89
imp 5410 1652
imp 5411 89
imp 5412 89
imp 5372 5413
imp 5414 89
imp 5415 89
imp 1542 5416
imp 5417 89
imp 5418 89
all 5419
imp 5420 89
imp 5421 1671
imp 5422 89
imp 5423 89
imp 5398 5424
imp 5425 89
imp 5426 89
imp 1538 5427
imp 5428 89
imp 5429 89
imp 1534 5430
imp 5431 89
imp 5432 89
all 5433
imp 5434 89
imp 5435 89
all 5436
imp 5437 89
imp 5438 89
all 5439
imp 5440 89
imp 5441 89
all 5442
imp 5443 89
imp 5444 89
all 5445
imp 5446 89
imp 5447 89
= 1709 1958
imp 5449 89
all 5450
imp 5451 89
+ 1964 866
= 1963 5453
imp 5454 89
all 5455
imp 5456 89
imp 5457 89
imp 5452 5458
imp 5459 89
= 706 1977
imp 5461 89
all 5462
imp 5463 89
+ 1983 127
= 1982 5465
imp 5466 89
all 5467
imp 5468 89
imp 5469 89
imp 5464 5470
imp 5471 89
imp 5472 1775
imp 5473 89
imp 5474 89
imp 5460 5475
imp 5476 89
imp 5477 89
imp 1707 5478
imp 5479 89
imp 5480 89
all 5481
imp 5482 89
= 946 1977
imp 5484 89
all 5485
imp 5486 89
+ 1983 519
= 1982 5488
imp 5489 89
all 5490
imp 5491 89
imp 5492 89
imp 5487 5493
imp 5494 89
imp 5495 1826
imp 5496 89
imp 5497 89
imp 5460 5498
imp 5499 89
imp 5500 89
imp 1707 5501
imp 5502 89
imp 5503 89
all 5504
imp 5505 89
imp 5506 89
imp 5483 5507
imp 5508 89
imp 5509 89
imp 1703 5510
imp 5511 89
imp 5512 89
imp 1040 5513
imp 5514 89
imp 5515 89
all 5516
imp 5517 89
imp 5518 89
all 5519
imp 5520 89
imp 5521 89
all 5522
imp 5523 89
imp 5524 89
all 5525
imp 5526 89
imp 5527 89
imp 1876 5507
imp 5529 89
imp 5530 89
imp 1863 5531
imp 5532 89
imp 5533 89
imp 1040 5534
imp 5535 89
imp 5536 89
all 5537
imp 5538 89
imp 5539 89
all 5540
imp 5541 89
imp 5542 89
all 5543
imp 5544 89
imp 5545 89
all 5546
imp 5547 89
imp 5548 89
* 6 4104
s 5550
= 1955 5551
imp 5552 89
all 5553
imp 5554 89
* 1 5551
+ 5556 1953
= 5035 5557
imp 5558 89
all 5559
imp 5560 89
imp 5561 89
imp 5555 5562
imp 5563 89
= 1974 4458
imp 5565 89
all 5566
imp 5567 89
+ 4463 1406
= 4042 5569
imp 5570 89
all 5571
imp 5572 89
imp 5573 89
imp 5568 5574
imp 5575 89
imp 5576 2019
imp 5577 89
imp 5578 89
imp 5564 5579
imp 5580 89
imp 5581 89
imp 1952 5582
imp 5583 89
imp 5584 89
all 5585
imp 5586 89
= 2065 5551
imp 5588 89
all 5589
imp 5590 89
+ 5556 1413
= 5035 5592
imp 5593 89
all 5594
imp 5595 89
imp 5596 89
imp 5591 5597
imp 5598 89
= 1709 4458
imp 5600 89
all 5601
imp 5602 89
+ 4463 866
= 4042 5604
imp 5605 89
all 5606
imp 5607 89
imp 5608 89
imp 5603 5609
imp 5610 89
imp 5611 2117
imp 5612 89
imp 5613 89
imp 5599 5614
imp 5615 89
imp 5616 89
imp 1952 5617
imp 5618 89
imp 5619 89
all 5620
imp 5621 89
imp 5622 89
imp 2064 5623
imp 5624 89
imp 5625 89
imp 2047 5626
imp 5627 89
imp 5628 89
imp 5587 5629
imp 5630 89
imp 5631 89
imp 1948 5632
imp 5633 89
imp 5634 89
imp 1941 5635
imp 5636 89
imp 5637 89
imp 1923 5638
imp 5639 89
imp 5640 89
imp 1918 5641
imp 5642 89
imp 5643 89
all 5644
imp 5645 89
imp 5646 89
all 5647
imp 5648 89
imp 5649 89
all 5650
imp 5651 89
imp 5652 89
all 5653
imp 5654 89
imp 5655 89
all 5656
imp 5657 89
imp 5658 89
all 5659
imp 5660 89
imp 5661 89
all 5662
imp 5663 89
imp 5664 89
all 5665
imp 5666 89
imp 5667 89
all 5668
imp 5669 89
imp 5670 89
= 1577 5374
imp 5672 89
all 5673
imp 5674 89
+ 5379 833
= 1956 5676
imp 5677 89
all 5678
imp 5679 89
imp 5680 89
imp 5675 5681
imp 5682 89
* 6 1550
s 5684
= 706 5685
imp 5686 89
all 5687
imp 5688 89
* 1 5685
+ 5690 127
= 1975 5691
imp 5692 89
all 5693
imp 5694 89
imp 5695 89
imp 5689 5696
imp 5697 89
imp 5698 2237
imp 5699 89
imp 5700 89
imp 5683 5701
imp 5702 89
imp 5703 89
imp 1264 5704
imp 5705 89
imp 5706 89
all 5707
imp 5708 89
imp 5709 2249
imp 5710 89
imp 5711 89
imp 1131 5712
imp 5713 89
imp 5714 89
imp 2182 5715
imp 5716 89
imp 5717 89
all 5718
imp 5719 89
imp 5720 89
all 5721
imp 5722 89
imp 5723 89
all 5724
imp 5725 89
imp 5726 89
= 2295 4684
imp 5728 89
all 5729
imp 5730 89
+ 4689 1380
= 3860 5732
imp 5733 89
all 5734
imp 5735 89
imp 5736 89
imp 5731 5737
imp 5738 89
= 1709 5374
imp 5740 89
all 5741
imp 5742 89
+ 5379 866
= 1956 5744
imp 5745 89
all 5746
imp 5747 89
imp 5748 89
imp 5743 5749
imp 5750 89
imp 5751 2347
imp 5752 89
imp 5753 89
imp 5739 5754
imp 5755 89
imp 5756 89
imp 1542 5757
imp 5758 89
imp 5759 89
all 5760
imp 5761 89
imp 5762 89
imp 2293 5763
imp 5764 89
imp 5765 89
imp 2276 5766
imp 5767 89
imp 5768 89
imp 5398 5769
imp 5770 89
imp 5771 89
imp 2275 5772
imp 5773 89
imp 5774 89
imp 2268 5775
imp 5776 89
imp 5777 89
all 5778
imp 5779 89
imp 5780 89
all 5781
imp 5782 89
imp 5783 89
all 5784
imp 5785 89
imp 5786 89
all 5787
imp 5788 89
imp 5789 89
all 5790
imp 5791 89
imp 5727 5792
imp 5671 5793
imp 5549 5794
imp 5528 5795
imp 5448 5796
imp 1527 5797
imp 1512 5798
imp 1492 5799
imp 1487 5800
imp 5801 89
imp 3683 5802
imp 5803 89
imp 5360 5804
imp 1244 5805
all 5806
all 5807
all 5808
all 5809
all 5810
imp 5811 89
imp 5325 5812
imp 5813 89
imp 5814 89
all 5815
imp 5816 89
imp 5817 89
all 5818
imp 5819 89
imp 5820 89
all 5821
imp 5822 89
imp 5823 89
all 5824
imp 5825 89
imp 5826 89
all 5827
imp 5828 89
spec 5293 519 2647
= 287 1758
imp 5831 89
all 5832
imp 5833 89
+ 1763 0
= 1406 5835
imp 5836 89
all 5837
imp 5838 89
imp 5839 89
imp 5834 5840
imp 5841 89
* 6 1379
s 5843
= 3544 5844
imp 5845 89
all 5846
imp 5847 89
* 1 5844
+ 5849 1585
= 1363 5850
imp 5851 89
all 5852
imp 5853 89
imp 5854 89
imp 5848 5855
imp 5856 89
= 866 3561
imp 5858 89
all 5859
imp 5860 89
imp 5861 89
imp 3560 5862
imp 5863 89
imp 5864 3581
imp 5865 89
imp 5866 89
imp 5857 5867
imp 5868 89
imp 5869 89
imp 5842 5870
imp 5871 89
* 707 1560
s 5873
= 706 5874
imp 5875 89
all 5876
imp 5877 89
* 1 5874
+ 5879 127
= 1480 5880
imp 5881 89
all 5882
imp 5883 89
imp 5884 89
imp 5878 5885
imp 5886 89
* 707 1578
s 5888
= 240 5889
imp 5890 89
all 5891
imp 5892 89
* 1 5889
+ 5894 112
= 1585 5895
imp 5896 89
all 5897
imp 5898 89
imp 5899 89
imp 5893 5900
imp 5901 89
= 1413 1445
imp 5903 89
all 5904
imp 5905 89
imp 5906 89
imp 1443 5907
imp 5908 89
imp 5909 1468
imp 5910 89
imp 5911 89
imp 5902 5912
imp 5913 89
imp 5914 89
imp 5887 5915
imp 5916 89
= 1381 1958
imp 5918 89
all 5919
imp 5920 89
+ 1964 1379
= 1963 5922
imp 5923 89
all 5924
imp 5925 89
imp 5926 89
imp 5921 5927
imp 5928 89
= 1232 1977
imp 5930 89
all 5931
imp 5932 89
+ 1983 659
= 1982 5934
imp 5935 89
all 5936
imp 5937 89
imp 5938 89
imp 5933 5939
imp 5940 89
= 1550 1587
imp 5942 89
all 5943
imp 5944 89
imp 5945 89
imp 1584 5946
imp 5947 89
imp 5948 1610
imp 5949 89
imp 5950 89
imp 5941 5951
imp 5952 89
imp 5953 89
imp 5929 5954
imp 5955 89
imp 5956 89
imp 1542 5957
imp 5958 89
imp 5959 89
all 5960
imp 5961 89
imp 5948 1649
imp 5963 89
imp 5964 89
imp 5495 5965
imp 5966 89
imp 5967 89
imp 5929 5968
imp 5969 89
imp 5970 89
imp 1542 5971
imp 5972 89
imp 5973 89
all 5974
imp 5975 89
imp 5976 1671
imp 5977 89
imp 5978 89
imp 5962 5979
imp 5980 89
imp 5981 89
imp 1538 5982
imp 5983 89
imp 5984 89
imp 1534 5985
imp 5986 89
imp 5987 89
all 5988
imp 5989 89
imp 5990 89
all 5991
imp 5992 89
imp 5993 89
all 5994
imp 5995 89
imp 5996 89
all 5997
imp 5998 89
imp 5999 89
all 6000
imp 6001 89
imp 6002 89
= 1543 1749
imp 6004 89
all 6005
imp 6006 89
imp 6007 89
imp 1747 6008
imp 6009 89
imp 6010 1772
imp 6011 89
imp 6012 89
imp 5698 6013
imp 6014 89
imp 6015 89
imp 5751 6016
imp 6017 89
imp 6018 89
imp 1707 6019
imp 6020 89
imp 6021 89
all 6022
imp 6023 89
= 946 5685
imp 6025 89
all 6026
imp 6027 89
+ 5690 519
= 1975 6029
imp 6030 89
all 6031
imp 6032 89
imp 6033 89
imp 6028 6034
imp 6035 89
= 1543 1803
imp 6037 89
all 6038
imp 6039 89
imp 6040 89
imp 1802 6041
imp 6042 89
imp 6043 1823
imp 6044 89
imp 6045 89
imp 6036 6046
imp 6047 89
imp 6048 89
imp 5751 6049
imp 6050 89
imp 6051 89
imp 1707 6052
imp 6053 89
imp 6054 89
all 6055
imp 6056 89
imp 6057 89
imp 6024 6058
imp 6059 89
imp 6060 89
imp 1703 6061
imp 6062 89
imp 6063 89
imp 1040 6064
imp 6065 89
imp 6066 89
all 6067
imp 6068 89
imp 6069 89
all 6070
imp 6071 89
imp 6072 89
all 6073
imp 6074 89
imp 6075 89
all 6076
imp 6077 89
imp 6078 89
imp 1876 6058
imp 6080 89
imp 6081 89
imp 1863 6082
imp 6083 89
imp 6084 89
imp 1040 6085
imp 6086 89
imp 6087 89
all 6088
imp 6089 89
imp 6090 89
all 6091
imp 6092 89
imp 6093 89
all 6094
imp 6095 89
imp 6096 89
all 6097
imp 6098 89
imp 6099 89
* 6 4042
s 6101
= 1955 6102
imp 6103 89
all 6104
imp 6105 89
* 1 6102
+ 6107 1953
= 4104 6108
imp 6109 89
all 6110
imp 6111 89
imp 6112 89
imp 6106 6113
imp 6114 89
= 1974 4516
imp 6116 89
all 6117
imp 6118 89
+ 4521 1406
= 3951 6120
imp 6121 89
all 6122
imp 6123 89
imp 6124 89
imp 6119 6125
imp 6126 89
= 1963 1996
imp 6128 89
all 6129
imp 6130 89
imp 6131 89
imp 1995 6132
imp 6133 89
imp 6134 2016
imp 6135 89
imp 6136 89
imp 6127 6137
imp 6138 89
imp 6139 89
imp 6115 6140
imp 6141 89
imp 6142 89
imp 1952 6143
imp 6144 89
imp 6145 89
all 6146
imp 6147 89
= 2065 6102
imp 6149 89
all 6150
imp 6151 89
+ 6107 1413
= 4104 6153
imp 6154 89
all 6155
imp 6156 89
imp 6157 89
imp 6152 6158
imp 6159 89
= 1963 2094
imp 6161 89
all 6162
imp 6163 89
imp 6164 89
imp 2093 6165
imp 6166 89
imp 6167 2114
imp 6168 89
imp 6169 89
imp 4529 6170
imp 6171 89
imp 6172 89
imp 6160 6173
imp 6174 89
imp 6175 89
imp 1952 6176
imp 6177 89
imp 6178 89
all 6179
imp 6180 89
imp 6181 89
imp 2064 6182
imp 6183 89
imp 6184 89
imp 2047 6185
imp 6186 89
imp 6187 89
imp 6148 6188
imp 6189 89
imp 6190 89
imp 1948 6191
imp 6192 89
imp 6193 89
imp 1941 6194
imp 6195 89
imp 6196 89
imp 1923 6197
imp 6198 89
imp 6199 89
imp 1918 6200
imp 6201 89
imp 6202 89
all 6203
imp 6204 89
imp 6205 89
all 6206
imp 6207 89
imp 6208 89
all 6209
imp 6210 89
imp 6211 89
all 6212
imp 6213 89
imp 6214 89
all 6215
imp 6216 89
imp 6217 89
all 6218
imp 6219 89
imp 6220 89
all 6221
imp 6222 89
imp 6223 89
all 6224
imp 6225 89
imp 6226 89
all 6227
imp 6228 89
imp 6229 89
= 1577 1977
imp 6231 89
all 6232
imp 6233 89
+ 1983 833
= 1982 6235
imp 6236 89
all 6237
imp 6238 89
imp 6239 89
imp 6234 6240
imp 6241 89
= 706 1545
imp 6243 89
all 6244
imp 6245 89
+ 1551 127
= 1550 6247
imp 6248 89
all 6249
imp 6250 89
imp 6251 89
imp 6246 6252
imp 6253 89
= 1480 2211
imp 6255 89
all 6256
imp 6257 89
imp 6258 89
imp 2210 6259
imp 6260 89
imp 6261 2234
imp 6262 89
imp 6263 89
imp 6254 6264
imp 6265 89
imp 6266 89
imp 6242 6267
imp 6268 89
imp 6269 89
imp 1264 6270
imp 6271 89
imp 6272 89
all 6273
imp 6274 89
imp 6275 2249
imp 6276 89
imp 6277 89
imp 1131 6278
imp 6279 89
imp 6280 89
imp 2182 6281
imp 6282 89
imp 6283 89
all 6284
imp 6285 89
imp 6286 89
all 6287
imp 6288 89
imp 6289 89
all 6290
imp 6291 89
imp 6292 89
= 2295 1958
imp 6294 89
all 6295
imp 6296 89
+ 1964 1380
= 1963 6298
imp 6299 89
all 6300
imp 6301 89
imp 6302 89
imp 6297 6303
imp 6304 89
= 1550 2324
imp 6306 89
all 6307
imp 6308 89
imp 6309 89
imp 2323 6310
imp 6311 89
imp 6312 2344
imp 6313 89
imp 6314 89
imp 2089 6315
imp 6316 89
imp 6317 89
imp 6305 6318
imp 6319 89
imp 6320 89
imp 1542 6321
imp 6322 89
imp 6323 89
all 6324
imp 6325 89
imp 6326 89
imp 2293 6327
imp 6328 89
imp 6329 89
imp 2276 6330
imp 6331 89
imp 6332 89
imp 5962 6333
imp 6334 89
imp 6335 89
imp 2275 6336
imp 6337 89
imp 6338 89
imp 2268 6339
imp 6340 89
imp 6341 89
all 6342
imp 6343 89
imp 6344 89
all 6345
imp 6346 89
imp 6347 89
all 6348
imp 6349 89
imp 6350 89
all 6351
imp 6352 89
imp 6353 89
all 6354
imp 6355 89
imp 6293 6356
imp 6230 6357
imp 6100 6358
imp 6079 6359
imp 6003 6360
imp 1527 6361
imp 1512 6362
imp 1492 6363
imp 1487 6364
imp 6365 89
imp 3593 6366
imp 6367 89
imp 5917 6368
imp 1244 6369
all 6370
all 6371
all 6372
all 6373
all 6374
imp 6375 89
imp 5872 6376
imp 6377 89
imp 6378 89
all 6379
imp 6380 89
imp 6381 89
all 6382
imp 6383 89
imp 6384 89
all 6385
imp 6386 89
imp 6387 89
all 6388
imp 6389 89
spec 5827 127 2647
* 6 866
s 6392
= 3454 6393
imp 6394 89
all 6395
imp 6396 89
* 1 6393
+ 6398 1578
= 1379 6399
imp 6400 89
all 6401
imp 6402 89
imp 6403 89
imp 6397 6404
imp 6405 89
* 6 666
s 6407
= 2065 6408
imp 6409 89
all 6410
imp 6411 89
* 1 6408
+ 6413 1413
= 833 6414
imp 6415 89
all 6416
imp 6417 89
imp 6418 89
imp 6412 6419
imp 6420 89
imp 6421 3491
imp 6422 89
imp 6423 89
imp 6406 6424
imp 6425 89
imp 6426 89
imp 2233 6427
imp 6428 89
= 706 5342
imp 6430 89
all 6431
imp 6432 89
+ 5347 127
= 1560 6434
imp 6435 89
all 6436
imp 6437 89
imp 6438 89
imp 6433 6439
imp 6440 89
* 707 1413
s 6442
= 240 6443
imp 6444 89
all 6445
imp 6446 89
* 1 6443
+ 6448 112
= 1578 6449
imp 6450 89
all 6451
imp 6452 89
imp 6453 89
imp 6447 6454
imp 6455 89
* 707 1345
s 6457
= 169 6458
imp 6459 89
all 6460
imp 6461 89
* 1 6458
+ 6463 17
= 1406 6464
imp 6465 89
all 6466
imp 6467 89
imp 6468 89
imp 6462 6469
imp 6470 89
imp 6471 1468
imp 6472 89
imp 6473 89
imp 6456 6474
imp 6475 89
imp 6476 89
imp 6441 6477
imp 6478 89
= 1381 5374
imp 6480 89
all 6481
imp 6482 89
+ 5379 1379
= 1956 6484
imp 6485 89
all 6486
imp 6487 89
imp 6488 89
imp 6483 6489
imp 6490 89
= 1232 5685
imp 6492 89
all 6493
imp 6494 89
+ 5690 659
= 1975 6496
imp 6497 89
all 6498
imp 6499 89
imp 6500 89
imp 6495 6501
imp 6502 89
= 1577 1711
imp 6504 89
all 6505
imp 6506 89
+ 1716 833
= 1543 6508
imp 6509 89
all 6510
imp 6511 89
imp 6512 89
imp 6507 6513
imp 6514 89
imp 6515 1610
imp 6516 89
imp 6517 89
imp 6503 6518
imp 6519 89
imp 6520 89
imp 6491 6521
imp 6522 89
imp 6523 89
imp 1542 6524
imp 6525 89
imp 6526 89
all 6527
imp 6528 89
imp 6515 1649
imp 6530 89
imp 6531 89
imp 6036 6532
imp 6533 89
imp 6534 89
imp 6491 6535
imp 6536 89
imp 6537 89
imp 1542 6538
imp 6539 89
imp 6540 89
all 6541
imp 6542 89
imp 6543 1671
imp 6544 89
imp 6545 89
imp 6529 6546
imp 6547 89
imp 6548 89
imp 1538 6549
imp 6550 89
imp 6551 89
imp 1534 6552
imp 6553 89
imp 6554 89
all 6555
imp 6556 89
imp 6557 89
all 6558
imp 6559 89
imp 6560 89
all 6561
imp 6562 89
imp 6563 89
all 6564
imp 6565 89
imp 6566 89
all 6567
imp 6568 89
imp 6569 89
= 1741 1562
imp 6571 89
all 6572
imp 6573 89
+ 1567 666
= 1480 6575
imp 6576 89
all 6577
imp 6578 89
imp 6579 89
imp 6574 6580
imp 6581 89
imp 6582 1772
imp 6583 89
imp 6584 89
imp 6254 6585
imp 6586 89
imp 6587 89
imp 2089 6588
imp 6589 89
imp 6590 89
imp 1707 6591
imp 6592 89
imp 6593 89
all 6594
imp 6595 89
= 169 1562
imp 6597 89
all 6598
imp 6599 89
+ 1567 17
= 1480 6601
imp 6602 89
all 6603
imp 6604 89
imp 6605 89
imp 6600 6606
imp 6607 89
imp 6608 1823
imp 6609 89
imp 6610 89
imp 2003 6611
imp 6612 89
imp 6613 89
imp 2089 6614
imp 6615 89
imp 6616 89
imp 1707 6617
imp 6618 89
imp 6619 89
all 6620
imp 6621 89
imp 6622 89
imp 6596 6623
imp 6624 89
imp 6625 89
imp 1703 6626
imp 6627 89
imp 6628 89
imp 1040 6629
imp 6630 89
imp 6631 89
all 6632
imp 6633 89
imp 6634 89
all 6635
imp 6636 89
imp 6637 89
all 6638
imp 6639 89
imp 6640 89
all 6641
imp 6642 89
imp 6643 89
imp 1876 6623
imp 6645 89
imp 6646 89
imp 1863 6647
imp 6648 89
imp 6649 89
imp 1040 6650
imp 6651 89
imp 6652 89
all 6653
imp 6654 89
imp 6655 89
all 6656
imp 6657 89
imp 6658 89
all 6659
imp 6660 89
imp 6661 89
all 6662
imp 6663 89
imp 6664 89
= 1955 4458
imp 6666 89
all 6667
imp 6668 89
+ 4463 1953
= 4042 6670
imp 6671 89
all 6672
imp 6673 89
imp 6674 89
imp 6669 6675
imp 6676 89
= 1974 4684
imp 6678 89
all 6679
imp 6680 89
+ 4689 1406
= 3860 6682
imp 6683 89
all 6684
imp 6685 89
imp 6686 89
imp 6681 6687
imp 6688 89
imp 5410 2016
imp 6690 89
imp 6691 89
imp 6689 6692
imp 6693 89
imp 6694 89
imp 6677 6695
imp 6696 89
imp 6697 89
imp 1952 6698
imp 6699 89
imp 6700 89
all 6701
imp 6702 89
= 2065 4458
imp 6704 89
all 6705
imp 6706 89
+ 4463 1413
= 4042 6708
imp 6709 89
all 6710
imp 6711 89
imp 6712 89
imp 6707 6713
imp 6714 89
= 169 5374
imp 6716 89
all 6717
imp 6718 89
+ 5379 17
= 1956 6720
imp 6721 89
all 6722
imp 6723 89
imp 6724 89
imp 6719 6725
imp 6726 89
imp 6727 2114
imp 6728 89
imp 6729 89
imp 4955 6730
imp 6731 89
imp 6732 89
imp 6715 6733
imp 6734 89
imp 6735 89
imp 1952 6736
imp 6737 89
imp 6738 89
all 6739
imp 6740 89
imp 6741 89
imp 2064 6742
imp 6743 89
imp 6744 89
imp 2047 6745
imp 6746 89
imp 6747 89
imp 6703 6748
imp 6749 89
imp 6750 89
imp 1948 6751
imp 6752 89
imp 6753 89
imp 1941 6754
imp 6755 89
imp 6756 89
imp 1923 6757
imp 6758 89
imp 6759 89
imp 1918 6760
imp 6761 89
imp 6762 89
all 6763
imp 6764 89
imp 6765 89
all 6766
imp 6767 89
imp 6768 89
all 6769
imp 6770 89
imp 6771 89
all 6772
imp 6773 89
imp 6774 89
all 6775
imp 6776 89
imp 6777 89
all 6778
imp 6779 89
imp 6780 89
all 6781
imp 6782 89
imp 6783 89
all 6784
imp 6785 89
imp 6786 89
all 6787
imp 6788 89
imp 6789 89
= 1577 5685
imp 6791 89
all 6792
imp 6793 89
+ 5690 833
= 1975 6795
imp 6796 89
all 6797
imp 6798 89
imp 6799 89
imp 6794 6800
imp 6801 89
= 706 1711
imp 6803 89
all 6804
imp 6805 89
+ 1716 127
= 1543 6807
imp 6808 89
all 6809
imp 6810 89
imp 6811 89
imp 6806 6812
imp 6813 89
= 1232 1726
imp 6815 89
all 6816
imp 6817 89
+ 1731 659
= 1560 6819
imp 6820 89
all 6821
imp 6822 89
imp 6823 89
imp 6818 6824
imp 6825 89
imp 6826 2234
imp 6827 89
imp 6828 89
imp 6814 6829
imp 6830 89
imp 6831 89
imp 6802 6832
imp 6833 89
imp 6834 89
imp 1264 6835
imp 6836 89
imp 6837 89
all 6838
imp 6839 89
imp 6840 2249
imp 6841 89
imp 6842 89
imp 1131 6843
imp 6844 89
imp 6845 89
imp 2182 6846
imp 6847 89
imp 6848 89
all 6849
imp 6850 89
imp 6851 89
all 6852
imp 6853 89
imp 6854 89
all 6855
imp 6856 89
imp 6857 89
= 2295 5374
imp 6859 89
all 6860
imp 6861 89
+ 5379 1380
= 1956 6863
imp 6864 89
all 6865
imp 6866 89
imp 6867 89
imp 6862 6868
imp 6869 89
= 1709 5685
imp 6871 89
all 6872
imp 6873 89
+ 5690 866
= 1975 6875
imp 6876 89
all 6877
imp 6878 89
imp 6879 89
imp 6874 6880
imp 6881 89
= 169 1711
imp 6883 89
all 6884
imp 6885 89
+ 1716 17
= 1543 6887
imp 6888 89
all 6889
imp 6890 89
imp 6891 89
imp 6886 6892
imp 6893 89
imp 6894 2344
imp 6895 89
imp 6896 89
imp 6882 6897
imp 6898 89
imp 6899 89
imp 6870 6900
imp 6901 89
imp 6902 89
imp 1542 6903
imp 6904 89
imp 6905 89
all 6906
imp 6907 89
imp 6908 89
imp 2293 6909
imp 6910 89
imp 6911 89
imp 2276 6912
imp 6913 89
imp 6914 89
imp 6529 6915
imp 6916 89
imp 6917 89
imp 2275 6918
imp 6919 89
imp 6920 89
imp 2268 6921
imp 6922 89
imp 6923 89
all 6924
imp 6925 89
imp 6926 89
all 6927
imp 6928 89
imp 6929 89
all 6930
imp 6931 89
imp 6932 89
all 6933
imp 6934 89
imp 6935 89
all 6936
imp 6937 89
imp 6858 6938
imp 6790 6939
imp 6665 6940
imp 6644 6941
imp 6570 6942
imp 1527 6943
imp 1512 6944
imp 1492 6945
imp 1487 6946
imp 6947 89
imp 3503 6948
imp 6949 89
imp 6479 6950
imp 1244 6951
all 6952
all 6953
all 6954
all 6955
all 6956
imp 6957 89
imp 6429 6958
imp 6959 89
imp 6960 89
all 6961
imp 6962 89
imp 6963 89
all 6964
imp 6965 89
imp 6966 89
all 6967
imp 6968 89
spec 6388 112 2647
= 287 5844
imp 6971 89
all 6972
imp 6973 89
+ 5849 0
= 1363 6975
imp 6976 89
all 6977
imp 6978 89
imp 6979 89
imp 6974 6980
imp 6981 89
= 2065 1331
imp 6983 89
all 6984
imp 6985 89
+ 1336 1413
= 866 6987
imp 6988 89
all 6989
imp 6990 89
imp 6991 89
imp 6986 6992
imp 6993 89
= 519 3393
imp 6995 89
all 6996
imp 6997 89
imp 6998 89
imp 3392 6999
imp 7000 89
imp 7001 89
imp 3302 7002
imp 7003 89
imp 7004 89
imp 6994 7005
imp 7006 89
imp 7007 89
imp 6982 7008
imp 7009 89
= 706 5889
imp 7011 89
all 7012
imp 7013 89
+ 5894 127
= 1585 7015
imp 7016 89
all 7017
imp 7018 89
imp 7019 89
imp 7014 7020
imp 7021 89
= 240 1408
imp 7023 89
all 7024
imp 7025 89
+ 1414 112
= 1413 7027
imp 7028 89
all 7029
imp 7030 89
imp 7031 89
imp 7026 7032
imp 7033 89
= 169 1424
imp 7035 89
all 7036
imp 7037 89
+ 1429 17
= 1345 7039
imp 7040 89
all 7041
imp 7042 89
imp 7043 89
imp 7038 7044
imp 7045 89
= 1379 1460
imp 7047 89
all 7048
imp 7049 89
imp 7050 89
imp 1458 7051
imp 7052 89
imp 7053 89
imp 7046 7054
imp 7055 89
imp 7056 89
imp 7034 7057
imp 7058 89
imp 7059 89
imp 7022 7060
imp 7061 89
= 1381 1977
imp 7063 89
all 7064
imp 7065 89
+ 1983 1379
= 1982 7067
imp 7068 89
all 7069
imp 7070 89
imp 7071 89
imp 7066 7072
imp 7073 89
= 1232 1545
imp 7075 89
all 7076
imp 7077 89
+ 1551 659
= 1550 7079
imp 7080 89
all 7081
imp 7082 89
imp 7083 89
imp 7078 7084
imp 7085 89
= 1585 1602
imp 7087 89
all 7088
imp 7089 89
imp 7090 89
imp 1600 7091
imp 7092 89
imp 7093 89
imp 2194 7094
imp 7095 89
imp 7096 89
imp 7086 7097
imp 7098 89
imp 7099 89
imp 7074 7100
imp 7101 89
imp 7102 89
imp 1542 7103
imp 7104 89
imp 7105 89
all 7106
imp 7107 89
= 1585 1641
imp 7109 89
all 7110
imp 7111 89
imp 7112 89
imp 1640 7113
imp 7114 89
imp 7115 89
imp 2194 7116
imp 7117 89
imp 7118 89
imp 2003 7119
imp 7120 89
imp 7121 89
imp 7074 7122
imp 7123 89
imp 7124 89
imp 1542 7125
imp 7126 89
imp 7127 89
all 7128
imp 7129 89
imp 7130 1671
imp 7131 89
imp 7132 89
imp 7108 7133
imp 7134 89
imp 7135 89
imp 1538 7136
imp 7137 89
imp 7138 89
imp 1534 7139
imp 7140 89
imp 7141 89
all 7142
imp 7143 89
imp 7144 89
all 7145
imp 7146 89
imp 7147 89
all 7148
imp 7149 89
imp 7150 89
all 7151
imp 7152 89
imp 7153 89
all 7154
imp 7155 89
imp 7156 89
= 1741 1726
imp 7158 89
all 7159
imp 7160 89
+ 1731 666
= 1560 7162
imp 7163 89
all 7164
imp 7165 89
imp 7166 89
imp 7161 7167
imp 7168 89
= 1578 1764
imp 7170 89
all 7171
imp 7172 89
imp 7173 89
imp 1762 7174
imp 7175 89
imp 7176 89
imp 7169 7177
imp 7178 89
imp 7179 89
imp 6814 7180
imp 7181 89
imp 7182 89
imp 6882 7183
imp 7184 89
imp 7185 89
imp 1707 7186
imp 7187 89
imp 7188 89
all 7189
imp 7190 89
= 946 1711
imp 7192 89
all 7193
imp 7194 89
+ 1716 519
= 1543 7196
imp 7197 89
all 7198
imp 7199 89
imp 7200 89
imp 7195 7201
imp 7202 89
= 169 1726
imp 7204 89
all 7205
imp 7206 89
+ 1731 17
= 1560 7208
imp 7209 89
all 7210
imp 7211 89
imp 7212 89
imp 7207 7213
imp 7214 89
= 1578 1815
imp 7216 89
all 7217
imp 7218 89
imp 7219 89
imp 1814 7220
imp 7221 89
imp 7222 89
imp 7215 7223
imp 7224 89
imp 7225 89
imp 7203 7226
imp 7227 89
imp 7228 89
imp 6882 7229
imp 7230 89
imp 7231 89
imp 1707 7232
imp 7233 89
imp 7234 89
all 7235
imp 7236 89
imp 7237 89
imp 7191 7238
imp 7239 89
imp 7240 89
imp 1703 7241
imp 7242 89
imp 7243 89
imp 1040 7244
imp 7245 89
imp 7246 89
all 7247
imp 7248 89
imp 7249 89
all 7250
imp 7251 89
imp 7252 89
all 7253
imp 7254 89
imp 7255 89
all 7256
imp 7257 89
imp 7258 89
imp 1876 7238
imp 7260 89
imp 7261 89
imp 1863 7262
imp 7263 89
imp 7264 89
imp 1040 7265
imp 7266 89
imp 7267 89
all 7268
imp 7269 89
imp 7270 89
all 7271
imp 7272 89
imp 7273 89
all 7274
imp 7275 89
imp 7276 89
all 7277
imp 7278 89
imp 7279 89
= 1955 4516
imp 7281 89
all 7282
imp 7283 89
+ 4521 1953
= 3951 7285
imp 7286 89
all 7287
imp 7288 89
imp 7289 89
imp 7284 7290
imp 7291 89
= 1974 1958
imp 7293 89
all 7294
imp 7295 89
+ 1964 1406
= 1963 7297
imp 7298 89
all 7299
imp 7300 89
imp 7301 89
imp 7296 7302
imp 7303 89
= 1550 2008
imp 7305 89
all 7306
imp 7307 89
imp 7308 89
imp 2007 7309
imp 7310 89
imp 7311 89
imp 5495 7312
imp 7313 89
imp 7314 89
imp 7304 7315
imp 7316 89
imp 7317 89
imp 7292 7318
imp 7319 89
imp 7320 89
imp 1952 7321
imp 7322 89
imp 7323 89
all 7324
imp 7325 89
= 2065 4516
imp 7327 89
all 7328
imp 7329 89
+ 4521 1413
= 3951 7331
imp 7332 89
all 7333
imp 7334 89
imp 7335 89
imp 7330 7336
imp 7337 89
= 169 1977
imp 7339 89
all 7340
imp 7341 89
+ 1983 17
= 1982 7343
imp 7344 89
all 7345
imp 7346 89
imp 7347 89
imp 7342 7348
imp 7349 89
= 1550 2106
imp 7351 89
all 7352
imp 7353 89
imp 7354 89
imp 2105 7355
imp 7356 89
imp 7357 89
imp 7350 7358
imp 7359 89
imp 7360 89
imp 5460 7361
imp 7362 89
imp 7363 89
imp 7338 7364
imp 7365 89
imp 7366 89
imp 1952 7367
imp 7368 89
imp 7369 89
all 7370
imp 7371 89
imp 7372 89
imp 2064 7373
imp 7374 89
imp 7375 89
imp 2047 7376
imp 7377 89
imp 7378 89
imp 7326 7379
imp 7380 89
imp 7381 89
imp 1948 7382
imp 7383 89
imp 7384 89
imp 1941 7385
imp 7386 89
imp 7387 89
imp 1923 7388
imp 7389 89
imp 7390 89
imp 1918 7391
imp 7392 89
imp 7393 89
all 7394
imp 7395 89
imp 7396 89
all 7397
imp 7398 89
imp 7399 89
all 7400
imp 7401 89
imp 7402 89
all 7403
imp 7404 89
imp 7405 89
all 7406
imp 7407 89
imp 7408 89
all 7409
imp 7410 89
imp 7411 89
all 7412
imp 7413 89
imp 7414 89
all 7415
imp 7416 89
imp 7417 89
all 7418
imp 7419 89
imp 7420 89
= 1577 1545
imp 7422 89
all 7423
imp 7424 89
+ 1551 833
= 1550 7426
imp 7427 89
all 7428
imp 7429 89
imp 7430 89
imp 7425 7431
imp 7432 89
= 1232 1580
imp 7434 89
all 7435
imp 7436 89
+ 1586 659
= 1585 7438
imp 7439 89
all 7440
imp 7441 89
imp 7442 89
imp 7437 7443
imp 7444 89
= 1413 2226
imp 7446 89
all 7447
imp 7448 89
imp 7449 89
imp 2224 7450
imp 7451 89
imp 7452 89
imp 7445 7453
imp 7454 89
imp 7455 89
imp 2015 7456
imp 7457 89
imp 7458 89
imp 7433 7459
imp 7460 89
imp 7461 89
imp 1264 7462
imp 7463 89
imp 7464 89
all 7465
imp 7466 89
imp 7467 2249
imp 7468 89
imp 7469 89
imp 1131 7470
imp 7471 89
imp 7472 89
imp 2182 7473
imp 7474 89
imp 7475 89
all 7476
imp 7477 89
imp 7478 89
all 7479
imp 7480 89
imp 7481 89
all 7482
imp 7483 89
imp 7484 89
= 2295 1977
imp 7486 89
all 7487
imp 7488 89
+ 1983 1380
= 1982 7490
imp 7491 89
all 7492
imp 7493 89
imp 7494 89
imp 7489 7495
imp 7496 89
= 1709 1545
imp 7498 89
all 7499
imp 7500 89
+ 1551 866
= 1550 7502
imp 7503 89
all 7504
imp 7505 89
imp 7506 89
imp 7501 7507
imp 7508 89
= 1585 2336
imp 7510 89
all 7511
imp 7512 89
imp 7513 89
imp 2335 7514
imp 7515 89
imp 7516 89
imp 6608 7517
imp 7518 89
imp 7519 89
imp 7509 7520
imp 7521 89
imp 7522 89
imp 7497 7523
imp 7524 89
imp 7525 89
imp 1542 7526
imp 7527 89
imp 7528 89
all 7529
imp 7530 89
imp 7531 89
imp 2293 7532
imp 7533 89
imp 7534 89
imp 2276 7535
imp 7536 89
imp 7537 89
imp 7108 7538
imp 7539 89
imp 7540 89
imp 2275 7541
imp 7542 89
imp 7543 89
imp 2268 7544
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
imp 7555 89
all 7556
imp 7557 89
imp 7558 89
all 7559
imp 7560 89
imp 7485 7561
imp 7421 7562
imp 7280 7563
imp 7259 7564
imp 7157 7565
imp 1527 7566
imp 1512 7567
imp 1492 7568
imp 1487 7569
imp 7570 89
imp 3413 7571
imp 7572 89
imp 7062 7573
imp 1244 7574
all 7575
all 7576
all 7577
all 7578
all 7579
imp 7580 89
imp 7010 7581
imp 7582 89
imp 7583 89
all 7584
imp 7585 89
imp 7586 89
all 7587
imp 7588 89
spec 6967 17 2647
= 287 6393
imp 7591 89
all 7592
imp 7593 89
+ 6398 0
= 1379 7595
imp 7596 89
all 7597
imp 7598 89
imp 7599 89
imp 7594 7600
imp 7601 89
= 1974 6408
imp 7603 89
all 7604
imp 7605 89
+ 6413 1406
= 833 7607
imp 7608 89
all 7609
imp 7610 89
imp 7611 89
imp 7606 7612
imp 7613 89
* 6 519
s 7615
= 1347 7616
imp 7617 89
all 7618
imp 7619 89
* 1 7616
+ 7621 1345
= 659 7622
imp 7623 89
all 7624
imp 7625 89
imp 7626 89
imp 7620 7627
imp 7628 89
* 6 112
s 7630
= 1365 7631
imp 7632 89
all 7633
imp 7634 89
* 1 7631
+ 7636 1363
= 127 7637
imp 7638 89
all 7639
imp 7640 89
imp 7641 89
imp 7635 7642
imp 7643 89
imp 7644 89
imp 7629 7645
imp 7646 89
imp 7647 89
imp 7614 7648
imp 7649 89
imp 7650 89
imp 7602 7651
imp 7652 89
= 706 6443
imp 7654 89
all 7655
imp 7656 89
+ 6448 127
= 1578 7658
imp 7659 89
all 7660
imp 7661 89
imp 7662 89
imp 7657 7663
imp 7664 89
= 240 6458
imp 7666 89
all 7667
imp 7668 89
+ 6463 112
= 1406 7670
imp 7671 89
all 7672
imp 7673 89
imp 7674 89
imp 7669 7675
imp 7676 89
* 707 1379
s 7678
= 169 7679
imp 7680 89
all 7681
imp 7682 89
* 1 7679
+ 7684 17
= 1363 7685
imp 7686 89
all 7687
imp 7688 89
imp 7689 89
imp 7683 7690
imp 7691 89
* 707 833
s 7693
= 7 7694
imp 7695 89
all 7696
imp 7697 89
* 1 7694
+ 7699 5
= 866 7700
imp 7701 89
all 7702
imp 7703 89
imp 7704 89
imp 7698 7705
imp 7706 89
imp 7707 89
imp 7692 7708
imp 7709 89
imp 7710 89
imp 7677 7711
imp 7712 89
imp 7713 89
imp 7665 7714
imp 7715 89
= 1381 5685
imp 7717 89
all 7718
imp 7719 89
+ 5690 1379
= 1975 7721
imp 7722 89
all 7723
imp 7724 89
imp 7725 89
imp 7720 7726
imp 7727 89
= 1232 1711
imp 7729 89
all 7730
imp 7731 89
+ 1716 659
= 1543 7733
imp 7734 89
all 7735
imp 7736 89
imp 7737 89
imp 7732 7738
imp 7739 89
= 1577 1726
imp 7741 89
all 7742
imp 7743 89
+ 1731 833
= 1560 7745
imp 7746 89
all 7747
imp 7748 89
imp 7749 89
imp 7744 7750
imp 7751 89
= 240 1743
imp 7753 89
all 7754
imp 7755 89
+ 1748 112
= 1578 7757
imp 7758 89
all 7759
imp 7760 89
imp 7761 89
imp 7756 7762
imp 7763 89
imp 7764 89
imp 7752 7765
imp 7766 89
imp 7767 89
imp 7740 7768
imp 7769 89
imp 7770 89
imp 7728 7771
imp 7772 89
imp 7773 89
imp 1542 7774
imp 7775 89
imp 7776 89
all 7777
imp 7778 89
imp 1810 89
imp 7752 7780
imp 7781 89
imp 7782 89
imp 7203 7783
imp 7784 89
imp 7785 89
imp 7728 7786
imp 7787 89
imp 7788 89
imp 1542 7789
imp 7790 89
imp 7791 89
all 7792
imp 7793 89
imp 7794 1671
imp 7795 89
imp 7796 89
imp 7779 7797
imp 7798 89
imp 7799 89
imp 1538 7800
imp 7801 89
imp 7802 89
imp 1534 7803
imp 7804 89
imp 7805 89
all 7806
imp 7807 89
imp 7808 89
all 7809
imp 7810 89
imp 7811 89
all 7812
imp 7813 89
imp 7814 89
all 7815
imp 7816 89
imp 7817 89
all 7818
imp 7819 89
imp 7820 89
= 1741 1580
imp 7822 89
all 7823
imp 7824 89
+ 1586 666
= 1585 7826
imp 7827 89
all 7828
imp 7829 89
imp 7830 89
imp 7825 7831
imp 7832 89
imp 7833 1649
imp 7834 89
imp 7835 89
imp 2015 7836
imp 7837 89
imp 7838 89
imp 7509 7839
imp 7840 89
imp 7841 89
imp 1707 7842
imp 7843 89
imp 7844 89
all 7845
imp 7846 89
imp 2218 89
imp 2331 7848
imp 7849 89
imp 7850 89
imp 1636 7851
imp 7852 89
imp 7853 89
imp 7509 7854
imp 7855 89
imp 7856 89
imp 1707 7857
imp 7858 89
imp 7859 89
all 7860
imp 7861 89
imp 7862 89
imp 7847 7863
imp 7864 89
imp 7865 89
imp 1703 7866
imp 7867 89
imp 7868 89
imp 1040 7869
imp 7870 89
imp 7871 89
all 7872
imp 7873 89
imp 7874 89
all 7875
imp 7876 89
imp 7877 89
all 7878
imp 7879 89
imp 7880 89
all 7881
imp 7882 89
imp 7883 89
imp 1876 7863
imp 7885 89
imp 7886 89
imp 1863 7887
imp 7888 89
imp 7889 89
imp 1040 7890
imp 7891 89
imp 7892 89
all 7893
imp 7894 89
imp 7895 89
all 7896
imp 7897 89
imp 7898 89
all 7899
imp 7900 89
imp 7901 89
all 7902
imp 7903 89
imp 7904 89
= 1955 4684
imp 7906 89
all 7907
imp 7908 89
+ 4689 1953
= 3860 7910
imp 7911 89
all 7912
imp 7913 89
imp 7914 89
imp 7909 7915
imp 7916 89
= 1974 5374
imp 7918 89
all 7919
imp 7920 89
+ 5379 1406
= 1956 7922
imp 7923 89
all 7924
imp 7925 89
imp 7926 89
imp 7921 7927
imp 7928 89
imp 6814 89
imp 6036 7930
imp 7931 89
imp 7932 89
imp 7929 7933
imp 7934 89
imp 7935 89
imp 7917 7936
imp 7937 89
imp 7938 89
imp 1952 7939
imp 7940 89
imp 7941 89
all 7942
imp 7943 89
= 2065 4684
imp 7945 89
all 7946
imp 7947 89
+ 4689 1413
= 3860 7949
imp 7950 89
all 7951
imp 7952 89
imp 7953 89
imp 7948 7954
imp 7955 89
= 169 5685
imp 7957 89
all 7958
imp 7959 89
+ 5690 17
= 1975 7961
imp 7962 89
all 7963
imp 7964 89
imp 7965 89
imp 7960 7966
imp 7967 89
= 1365 1711
imp 7969 89
all 7970
imp 7971 89
+ 1716 1363
= 1543 7973
imp 7974 89
all 7975
imp 7976 89
imp 7977 89
imp 7972 7978
imp 7979 89
imp 7980 89
imp 7968 7981
imp 7982 89
imp 7983 89
imp 5751 7984
imp 7985 89
imp 7986 89
imp 7956 7987
imp 7988 89
imp 7989 89
imp 1952 7990
imp 7991 89
imp 7992 89
all 7993
imp 7994 89
imp 7995 89
imp 2064 7996
imp 7997 89
imp 7998 89
imp 2047 7999
imp 8000 89
imp 8001 89
imp 7944 8002
imp 8003 89
imp 8004 89
imp 1948 8005
imp 8006 89
imp 8007 89
imp 1941 8008
imp 8009 89
imp 8010 89
imp 1923 8011
imp 8012 89
imp 8013 89
imp 1918 8014
imp 8015 89
imp 8016 89
all 8017
imp 8018 89
imp 8019 89
all 8020
imp 8021 89
imp 8022 89
all 8023
imp 8024 89
imp 8025 89
all 8026
imp 8027 89
imp 8028 89
all 8029
imp 8030 89
imp 8031 89
all 8032
imp 8033 89
imp 8034 89
all 8035
imp 8036 89
imp 8037 89
all 8038
imp 8039 89
imp 8040 89
all 8041
imp 8042 89
imp 8043 89
= 1232 1743
imp 8045 89
all 8046
imp 8047 89
+ 1748 659
= 1578 8049
imp 8050 89
all 8051
imp 8052 89
imp 8053 89
imp 8048 8054
imp 8055 89
imp 5842 89
imp 8056 8057
imp 8058 89
imp 8059 89
imp 1739 8060
imp 8061 89
imp 8062 89
imp 6515 8063
imp 8064 89
imp 8065 89
imp 1264 8066
imp 8067 89
imp 8068 89
all 8069
imp 8070 89
imp 8071 2249
imp 8072 89
imp 8073 89
imp 1131 8074
imp 8075 89
imp 8076 89
imp 2182 8077
imp 8078 89
imp 8079 89
all 8080
imp 8081 89
imp 8082 89
all 8083
imp 8084 89
imp 8085 89
all 8086
imp 8087 89
imp 8088 89
= 2295 5685
imp 8090 89
all 8091
imp 8092 89
+ 5690 1380
= 1975 8094
imp 8095 89
all 8096
imp 8097 89
imp 8098 89
imp 8093 8099
imp 8100 89
imp 1756 89
imp 7215 8102
imp 8103 89
imp 8104 89
imp 1724 8105
imp 8106 89
imp 8107 89
imp 8101 8108
imp 8109 89
imp 8110 89
imp 1542 8111
imp 8112 89
imp 8113 89
all 8114
imp 8115 89
imp 8116 89
imp 2293 8117
imp 8118 89
imp 8119 89
imp 2276 8120
imp 8121 89
imp 8122 89
imp 7779 8123
imp 8124 89
imp 8125 89
imp 2275 8126
imp 8127 89
imp 8128 89
imp 2268 8129
imp 8130 89
imp 8131 89
all 8132
imp 8133 89
imp 8134 89
all 8135
imp 8136 89
imp 8137 89
all 8138
imp 8139 89
imp 8140 89
all 8141
imp 8142 89
imp 8143 89
all 8144
imp 8145 89
imp 8089 8146
imp 8044 8147
imp 7905 8148
imp 7884 8149
imp 7821 8150
imp 1527 8151
imp 1512 8152
imp 1492 8153
imp 1487 8154
imp 8155 89
imp 2454 8156
imp 8157 89
imp 7716 8158
imp 1244 8159
all 8160
all 8161
all 8162
all 8163
all 8164
imp 8165 89
imp 7653 8166
imp 8167 89
imp 8168 89
all 8169
imp 8170 89
spec 7587 5 2647
spec 8169 1 2647
mp 1405 2647 2647
+ 1543 1
= 8175 1480
imp 8176 89
all 8177
imp 8178 89
+ 112 519
s 8180
+ 8181 1
= 8182 1550
imp 8183 89
all 8184
imp 8185 89
+ 1550 1
= 8187 5
imp 8188 89
all 8189
imp 8190 89
= 8182 5
imp 8192 89
all 8193
imp 8194 89
imp 8191 8195
imp 8186 8196
+ 127 659
s 8198
+ 8199 1
= 8200 17
imp 8201 89
all 8202
imp 8203 89
= 8200 5
imp 8205 89
all 8206
imp 8207 89
imp 108 8208
imp 8204 8209
all 8210
+ 5 112
s 8212
spec 125 8213 2647
spec 8211 1480 8214
spec 8197 1560 8215
* 1231 1413
s 8217
= 946 8218
imp 8219 89
all 8220
imp 8221 89
* 1 8218
+ 8223 519
= 1578 8224
imp 8225 89
all 8226
imp 8227 89
imp 8228 89
imp 8222 8229
imp 8230 89
* 1231 1345
s 8232
= 706 8233
imp 8234 89
all 8235
imp 8236 89
* 1 8233
+ 8238 127
= 1406 8239
imp 8240 89
all 8241
imp 8242 89
imp 8243 89
imp 8237 8244
imp 8245 89
* 1231 1379
s 8247
= 240 8248
imp 8249 89
all 8250
imp 8251 89
* 1 8248
+ 8253 112
= 1363 8254
imp 8255 89
all 8256
imp 8257 89
imp 8258 89
imp 8252 8259
imp 8260 89
* 1231 833
s 8262
= 7 8263
imp 8264 89
all 8265
imp 8266 89
* 1 8263
+ 8268 5
= 866 8269
imp 8270 89
all 8271
imp 8272 89
imp 8273 89
imp 8267 8274
imp 8275 89
imp 8276 89
imp 8261 8277
imp 8278 89
imp 8279 89
imp 8246 8280
imp 8281 89
imp 8282 89
imp 8231 8283
imp 8284 89
imp 1147 192
imp 8286 89
imp 8287 89
= 1 168
imp 8289 89
imp 1162 8290
imp 8291 89
imp 8292 89
= 519 1104
imp 1131 991
imp 8295 89
imp 8296 89
imp 8294 8297
imp 8298 89
imp 8299 89
all 8300
imp 8301 89
imp 8302 89
all 8303
imp 8304 89
imp 8305 89
= 519 1132
imp 1131 1515
imp 8308 89
imp 8309 89
imp 8307 8310
imp 8311 89
imp 8312 89
all 8313
imp 8314 89
imp 8315 89
all 8316
imp 8317 89
imp 8318 89
= 833 1537
= 7 1345
imp 8321 89
all 8322
imp 8323 89
= 1365 5685
imp 8325 89
all 8326
imp 8327 89
+ 5690 1363
= 1975 8329
imp 8330 89
all 8331
imp 8332 89
imp 8333 89
imp 8328 8334
imp 8335 89
= 1709 1726
imp 8337 89
all 8338
imp 8339 89
+ 1731 866
= 1560 8341
imp 8342 89
all 8343
imp 8344 89
imp 8345 89
imp 8340 8346
imp 8347 89
imp 8348 7765
imp 8349 89
imp 8350 89
imp 7740 8351
imp 8352 89
imp 8353 89
imp 8336 8354
imp 8355 89
imp 8356 89
imp 8324 8357
imp 8358 89
imp 8359 89
all 8360
imp 8361 89
imp 8348 7780
imp 8363 89
imp 8364 89
imp 7203 8365
imp 8366 89
imp 8367 89
imp 8336 8368
imp 8369 89
imp 8370 89
imp 8324 8371
imp 8372 89
imp 8373 89
all 8374
imp 8375 89
imp 8376 1671
imp 8377 89
imp 8378 89
imp 8362 8379
imp 8380 89
imp 8381 89
imp 8320 8382
imp 8383 89
imp 8384 89
imp 1534 8385
imp 8386 89
imp 8387 89
all 8388
imp 8389 89
imp 8390 89
all 8391
imp 8392 89
imp 8393 89
all 8394
imp 8395 89
imp 8396 89
all 8397
imp 8398 89
imp 8399 89
all 8400
imp 8401 89
imp 8402 89
= 666 1702
imp 2015 1652
imp 8405 89
imp 8406 89
imp 1559 8407
imp 8408 89
imp 8409 89
imp 1542 8410
imp 8411 89
imp 8412 89
all 8413
imp 8414 89
imp 1559 7854
imp 8416 89
imp 8417 89
imp 1542 8418
imp 8419 89
imp 8420 89
all 8421
imp 8422 89
imp 8423 89
imp 8415 8424
imp 8425 89
imp 8426 89
imp 8404 8427
imp 8428 89
imp 8429 89
imp 1040 8430
imp 8431 89
imp 8432 89
all 8433
imp 8434 89
imp 8435 89
all 8436
imp 8437 89
imp 8438 89
all 8439
imp 8440 89
imp 8441 89
all 8442
imp 8443 89
imp 8444 89
= 666 1862
= 659 282
imp 1867 8447
= 659 1871
imp 97 8449
imp 8450 89
imp 8448 8451
imp 8452 89
imp 8453 8424
imp 8454 89
imp 8455 89
imp 8446 8456
imp 8457 89
imp 8458 89
imp 1040 8459
imp 8460 89
imp 8461 89
all 8462
imp 8463 89
imp 8464 89
all 8465
imp 8466 89
imp 8467 89
all 8468
imp 8469 89
imp 8470 89
all 8471
imp 8472 89
imp 8473 89
= 1345 1922
= 1363 1929
imp 1927 8476
= 1363 1936
imp 1935 8478
imp 8479 89
imp 8477 8480
imp 8481 89
= 7 1585
imp 8483 89
all 8484
imp 8485 89
s 3453
+ 8487 1
= 8488 4684
imp 8489 89
all 8490
imp 8491 89
+ 4689 3453
= 3860 8493
imp 8494 89
all 8495
imp 8496 89
imp 8497 89
imp 8492 8498
imp 8499 89
= 2065 5374
imp 8501 89
all 8502
imp 8503 89
+ 5379 1413
= 1956 8505
imp 8506 89
all 8507
imp 8508 89
imp 8509 89
imp 8504 8510
imp 8511 89
imp 8512 7933
imp 8513 89
imp 8514 89
imp 8500 8515
imp 8516 89
imp 8517 89
imp 8486 8518
imp 8519 89
imp 8520 89
all 8521
imp 8522 89
= 3454 4684
imp 8524 89
all 8525
imp 8526 89
+ 4689 1578
= 3860 8528
imp 8529 89
all 8530
imp 8531 89
imp 8532 89
imp 8527 8533
imp 8534 89
imp 8535 7987
imp 8536 89
imp 8537 89
imp 8486 8538
imp 8539 89
imp 8540 89
all 8541
imp 8542 89
imp 8543 89
imp 2064 8544
imp 8545 89
imp 8546 89
imp 2047 8547
imp 8548 89
imp 8549 89
imp 8523 8550
imp 8551 89
imp 8552 89
imp 1948 8553
imp 8554 89
imp 8555 89
imp 8482 8556
imp 8557 89
imp 8558 89
imp 8475 8559
imp 8560 89
imp 8561 89
imp 1918 8562
imp 8563 89
imp 8564 89
all 8565
imp 8566 89
imp 8567 89
all 8568
imp 8569 89
imp 8570 89
all 8571
imp 8572 89
imp 8573 89
all 8574
imp 8575 89
imp 8576 89
all 8577
imp 8578 89
imp 8579 89
all 8580
imp 8581 89
imp 8582 89
all 8583
imp 8584 89
imp 8585 89
all 8586
imp 8587 89
imp 8588 89
all 8589
imp 8590 89
imp 8591 89
= 659 2181
imp 1756 8057
imp 8594 89
imp 8595 89
imp 1739 8596
imp 8597 89
imp 8598 89
imp 1724 8599
imp 8600 89
imp 8601 89
imp 1707 8602
imp 8603 89
imp 8604 89
all 8605
imp 8606 89
imp 8607 2249
imp 8608 89
imp 8609 89
imp 1670 8610
imp 8611 89
imp 8612 89
imp 8593 8613
imp 8614 89
imp 8615 89
all 8616
imp 8617 89
imp 8618 89
all 8619
imp 8620 89
imp 8621 89
all 8622
imp 8623 89
imp 8624 89
= 833 1169
= 666 1014
imp 1013 8627
= 666 1022
imp 1020 8629
imp 8630 89
imp 8628 8631
imp 8632 89
s 1364
+ 8634 1
= 8635 5685
imp 8636 89
all 8637
imp 8638 89
+ 5690 1364
= 1975 8640
imp 8641 89
all 8642
imp 8643 89
imp 8644 89
imp 8639 8645
imp 8646 89
= 1381 1711
imp 8648 89
all 8649
imp 8650 89
+ 1716 1379
= 1543 8652
imp 8653 89
all 8654
imp 8655 89
imp 8656 89
imp 8651 8657
imp 8658 89
imp 8659 8105
imp 8660 89
imp 8661 89
imp 8647 8662
imp 8663 89
imp 8664 89
imp 8324 8665
imp 8666 89
imp 8667 89
all 8668
imp 8669 89
imp 8670 89
imp 2293 8671
imp 8672 89
imp 8673 89
imp 2276 8674
imp 8675 89
imp 8676 89
imp 8362 8677
imp 8678 89
imp 8679 89
imp 8633 8680
imp 8681 89
imp 8682 89
imp 8626 8683
imp 8684 89
imp 8685 89
all 8686
imp 8687 89
imp 8688 89
all 8689
imp 8690 89
imp 8691 89
all 8692
imp 8693 89
imp 8694 89
all 8695
imp 8696 89
imp 8697 89
all 8698
imp 8699 89
imp 8625 8700
imp 8592 8701
imp 8474 8702
imp 8445 8703
imp 8403 8704
imp 8319 8705
imp 8306 8706
imp 8293 8707
imp 8288 8708
imp 8709 89
imp 8186 8710
imp 8711 89
imp 8285 8712
imp 2518 8713
* 1740 1578
s 8715
= 1232 8716
imp 8717 89
all 8718
imp 8719 89
* 1 8716
+ 8721 659
= 1585 8722
imp 8723 89
all 8724
imp 8725 89
imp 8726 89
imp 8720 8727
imp 8728 89
* 1740 1406
s 8730
= 946 8731
imp 8732 89
all 8733
imp 8734 89
* 1 8731
+ 8736 519
= 1413 8737
imp 8738 89
all 8739
imp 8740 89
imp 8741 89
imp 8735 8742
imp 8743 89
* 1740 1363
s 8745
= 169 8746
imp 8747 89
all 8748
imp 8749 89
* 1 8746
+ 8751 17
= 1345 8752
imp 8753 89
all 8754
imp 8755 89
imp 8756 89
imp 8750 8757
imp 8758 89
* 1740 866
s 8760
= 7 8761
imp 8762 89
all 8763
imp 8764 89
* 1 8761
+ 8766 5
= 1379 8767
imp 8768 89
all 8769
imp 8770 89
imp 8771 89
imp 8765 8772
imp 8773 89
imp 8774 89
imp 8759 8775
imp 8776 89
imp 8777 89
imp 8744 8778
imp 8779 89
imp 8780 89
imp 8729 8781
imp 8782 89
+ 17 659
s 8784
+ 8785 1
= 8786 1975
imp 8787 89
all 8788
imp 8789 89
imp 3184 89
= 127 51
imp 8792 1489
imp 8793 89
imp 8794 89
= 659 1104
imp 8796 1503
imp 8797 89
imp 8798 89
all 8799
imp 8800 89
imp 8801 89
all 8802
imp 8803 89
imp 8804 89
= 659 1132
imp 8806 1518
imp 8807 89
imp 8808 89
all 8809
imp 8810 89
imp 8811 89
all 8812
imp 8813 89
imp 8814 89
= 866 1537
= 7 1406
imp 8817 89
all 8818
imp 8819 89
= 1347 1977
imp 8821 89
all 8822
imp 8823 89
+ 1983 1345
= 1982 8825
imp 8826 89
all 8827
imp 8828 89
imp 8829 89
imp 8824 8830
imp 8831 89
= 240 1580
imp 8833 89
all 8834
imp 8835 89
+ 1586 112
= 1585 8837
imp 8838 89
all 8839
imp 8840 89
imp 8841 89
imp 8836 8842
imp 8843 89
imp 8844 89
imp 2194 8845
imp 8846 89
imp 8847 89
imp 7086 8848
imp 8849 89
imp 8850 89
imp 8832 8851
imp 8852 89
imp 8853 89
imp 8820 8854
imp 8855 89
imp 8856 89
all 8857
imp 8858 89
imp 2331 89
imp 2194 8860
imp 8861 89
imp 8862 89
imp 2003 8863
imp 8864 89
imp 8865 89
imp 8832 8866
imp 8867 89
imp 8868 89
imp 8820 8869
imp 8870 89
imp 8871 89
all 8872
imp 8873 89
imp 8874 1671
imp 8875 89
imp 8876 89
imp 8859 8877
imp 8878 89
imp 8879 89
imp 8816 8880
imp 8881 89
imp 8882 89
imp 1534 8883
imp 8884 89
imp 8885 89
all 8886
imp 8887 89
imp 8888 89
all 8889
imp 8890 89
imp 8891 89
all 8892
imp 8893 89
imp 8894 89
all 8895
imp 8896 89
imp 8897 89
all 8898
imp 8899 89
imp 8900 89
= 833 1702
imp 7169 7780
imp 8903 89
imp 8904 89
imp 6814 8905
imp 8906 89
imp 8907 89
imp 8336 8908
imp 8909 89
imp 8910 89
imp 8324 8911
imp 8912 89
imp 8913 89
all 8914
imp 8915 89
imp 8056 89
imp 7215 8917
imp 8918 89
imp 8919 89
imp 7203 8920
imp 8921 89
imp 8922 89
imp 8336 8923
imp 8924 89
imp 8925 89
imp 8324 8926
imp 8927 89
imp 8928 89
all 8929
imp 8930 89
imp 8931 89
imp 8916 8932
imp 8933 89
imp 8934 89
imp 8902 8935
imp 8936 89
imp 8937 89
imp 1040 8938
imp 8939 89
imp 8940 89
all 8941
imp 8942 89
imp 8943 89
all 8944
imp 8945 89
imp 8946 89
all 8947
imp 8948 89
imp 8949 89
all 8950
imp 8951 89
imp 8952 89
= 833 1862
imp 1876 8932
imp 8955 89
imp 8956 89
imp 8954 8957
imp 8958 89
imp 8959 89
imp 1040 8960
imp 8961 89
imp 8962 89
all 8963
imp 8964 89
imp 8965 89
all 8966
imp 8967 89
imp 8968 89
all 8969
imp 8970 89
imp 8971 89
all 8972
imp 8973 89
imp 8974 89
= 1406 1922
= 7 1560
imp 8977 89
all 8978
imp 8979 89
s 3543
+ 8981 1
= 8982 4516
imp 8983 89
all 8984
imp 8985 89
+ 4521 3543
= 3951 8987
imp 8988 89
all 8989
imp 8990 89
imp 8991 89
imp 8986 8992
imp 8993 89
= 3454 1958
imp 8995 89
all 8996
imp 8997 89
+ 1964 1578
= 1963 8999
imp 9000 89
all 9001
imp 9002 89
imp 9003 89
imp 8998 9004
imp 9005 89
imp 6254 89
imp 5495 9007
imp 9008 89
imp 9009 89
imp 9006 9010
imp 9011 89
imp 9012 89
imp 8994 9013
imp 9014 89
imp 9015 89
imp 8980 9016
imp 9017 89
imp 9018 89
all 9019
imp 9020 89
= 3544 4516
imp 9022 89
all 9023
imp 9024 89
+ 4521 1585
= 3951 9026
imp 9027 89
all 9028
imp 9029 89
imp 9030 89
imp 9025 9031
imp 9032 89
= 1365 1545
imp 9034 89
all 9035
imp 9036 89
+ 1551 1363
= 1550 9038
imp 9039 89
all 9040
imp 9041 89
imp 9042 89
imp 9037 9043
imp 9044 89
imp 9045 89
imp 7350 9046
imp 9047 89
imp 9048 89
imp 5460 9049
imp 9050 89
imp 9051 89
imp 9033 9052
imp 9053 89
imp 9054 89
imp 8980 9055
imp 9056 89
imp 9057 89
all 9058
imp 9059 89
imp 9060 89
imp 2064 9061
imp 9062 89
imp 9063 89
imp 2047 9064
imp 9065 89
imp 9066 89
imp 9021 9067
imp 9068 89
imp 9069 89
imp 1948 9070
imp 9071 89
imp 9072 89
imp 1941 9073
imp 9074 89
imp 9075 89
imp 8976 9076
imp 9077 89
imp 9078 89
imp 1918 9079
imp 9080 89
imp 9081 89
all 9082
imp 9083 89
imp 9084 89
all 9085
imp 9086 89
imp 9087 89
all 9088
imp 9089 89
imp 9090 89
all 9091
imp 9092 89
imp 9093 89
all 9094
imp 9095 89
imp 9096 89
all 9097
imp 9098 89
imp 9099 89
all 9100
imp 9101 89
imp 9102 89
all 9103
imp 9104 89
imp 9105 89
all 9106
imp 9107 89
imp 9108 89
= 666 2181
imp 5308 89
imp 7445 9111
imp 9112 89
imp 9113 89
imp 2015 9114
imp 9115 89
imp 9116 89
imp 1559 9117
imp 9118 89
imp 9119 89
imp 1542 9120
imp 9121 89
imp 9122 89
all 9123
imp 9124 89
imp 9125 2249
imp 9126 89
imp 9127 89
imp 1131 9128
imp 9129 89
imp 9130 89
imp 9110 9131
imp 9132 89
imp 9133 89
all 9134
imp 9135 89
imp 9136 89
all 9137
imp 9138 89
imp 9139 89
all 9140
imp 9141 89
imp 9142 89
= 866 1169
s 1346
+ 9145 1
= 9146 1977
imp 9147 89
all 9148
imp 9149 89
+ 1983 1346
= 1982 9151
imp 9152 89
all 9153
imp 9154 89
imp 9155 89
imp 9150 9156
imp 9157 89
imp 7833 89
imp 6608 9159
imp 9160 89
imp 9161 89
imp 9045 9162
imp 9163 89
imp 9164 89
imp 9158 9165
imp 9166 89
imp 9167 89
imp 8820 9168
imp 9169 89
imp 9170 89
all 9171
imp 9172 89
imp 9173 89
imp 2293 9174
imp 9175 89
imp 9176 89
imp 2276 9177
imp 9178 89
imp 9179 89
imp 8859 9180
imp 9181 89
imp 9182 89
imp 2275 9183
imp 9184 89
imp 9185 89
imp 9144 9186
imp 9187 89
imp 9188 89
all 9189
imp 9190 89
imp 9191 89
all 9192
imp 9193 89
imp 9194 89
all 9195
imp 9196 89
imp 9197 89
all 9198
imp 9199 89
imp 9200 89
all 9201
imp 9202 89
imp 9143 9203
imp 9109 9204
imp 8975 9205
imp 8953 9206
imp 8901 9207
imp 8815 9208
imp 8805 9209
imp 8795 9210
imp 8791 9211
imp 9212 89
imp 8790 9213
imp 9214 89
imp 8783 9215
imp 2659 9216
all 9217
* 1576 1585
s 9219
= 1741 9220
imp 9221 89
all 9222
imp 9223 89
* 1 9220
+ 9225 666
= 1560 9226
imp 9227 89
all 9228
imp 9229 89
imp 9230 89
imp 9224 9231
imp 9232 89
* 1576 1413
s 9234
= 240 9235
imp 9236 89
all 9237
imp 9238 89
* 1 9235
+ 9240 112
= 1578 9241
imp 9242 89
all 9243
imp 9244 89
imp 9245 89
imp 9239 9246
imp 9247 89
* 1576 1345
s 9249
= 169 9250
imp 9251 89
all 9252
imp 9253 89
* 1 9250
+ 9255 17
= 1406 9256
imp 9257 89
all 9258
imp 9259 89
imp 9260 89
imp 9254 9261
imp 9262 89
* 1576 1379
s 9264
= 7 9265
imp 9266 89
all 9267
imp 9268 89
* 1 9265
+ 9270 5
= 1363 9271
imp 9272 89
all 9273
imp 9274 89
imp 9275 89
imp 9269 9276
imp 9277 89
imp 9278 89
imp 9263 9279
imp 9280 89
imp 9281 89
imp 9248 9282
imp 9283 89
imp 9284 89
imp 9233 9285
imp 9286 89
+ 17 666
s 9288
+ 9289 1
= 9290 1982
imp 9291 89
all 9292
imp 9293 89
= 7 1413
imp 9295 89
all 9296
imp 9297 89
= 240 1726
imp 9299 89
all 9300
imp 9301 89
+ 1731 112
= 1560 9303
imp 9304 89
all 9305
imp 9306 89
imp 9307 89
imp 9302 9308
imp 9309 89
imp 9310 89
imp 6515 9311
imp 9312 89
imp 9313 89
imp 6503 9314
imp 9315 89
imp 9316 89
imp 7929 9317
imp 9318 89
imp 9319 89
imp 9298 9320
imp 9321 89
imp 9322 89
all 9323
imp 9324 89
imp 7215 89
imp 6515 9326
imp 9327 89
imp 9328 89
imp 6036 9329
imp 9330 89
imp 9331 89
imp 7929 9332
imp 9333 89
imp 9334 89
imp 9298 9335
imp 9336 89
imp 9337 89
all 9338
imp 9339 89
imp 9340 1671
imp 9341 89
imp 9342 89
imp 9325 9343
imp 9344 89
imp 9345 89
imp 1538 9346
imp 9347 89
imp 9348 89
imp 1534 9349
imp 9350 89
imp 9351 89
all 9352
imp 9353 89
imp 9354 89
all 9355
imp 9356 89
imp 9357 89
all 9358
imp 9359 89
imp 9360 89
all 9361
imp 9362 89
imp 9363 89
all 9364
imp 9365 89
imp 9366 89
imp 6582 8860
imp 9368 89
imp 9369 89
imp 6254 9370
imp 9371 89
imp 9372 89
imp 8832 9373
imp 9374 89
imp 9375 89
imp 8820 9376
imp 9377 89
imp 9378 89
all 9379
imp 9380 89
imp 7445 89
imp 6608 9382
imp 9383 89
imp 9384 89
imp 2003 9385
imp 9386 89
imp 9387 89
imp 8832 9388
imp 9389 89
imp 9390 89
imp 8820 9391
imp 9392 89
imp 9393 89
all 9394
imp 9395 89
imp 9396 89
imp 9381 9397
imp 9398 89
imp 9399 89
imp 1703 9400
imp 9401 89
imp 9402 89
imp 1040 9403
imp 9404 89
imp 9405 89
all 9406
imp 9407 89
imp 9408 89
all 9409
imp 9410 89
imp 9411 89
all 9412
imp 9413 89
imp 9414 89
all 9415
imp 9416 89
imp 9417 89
imp 1876 9397
imp 9419 89
imp 9420 89
imp 1863 9421
imp 9422 89
imp 9423 89
imp 1040 9424
imp 9425 89
imp 9426 89
all 9427
imp 9428 89
imp 9429 89
all 9430
imp 9431 89
imp 9432 89
all 9433
imp 9434 89
imp 9435 89
all 9436
imp 9437 89
imp 9438 89
= 7 1480
imp 9440 89
all 9441
imp 9442 89
s 3633
+ 9444 1
= 9445 4458
imp 9446 89
all 9447
imp 9448 89
+ 4463 3633
= 4042 9450
imp 9451 89
all 9452
imp 9453 89
imp 9454 89
imp 9449 9455
imp 9456 89
imp 5698 89
imp 5410 9458
imp 9459 89
imp 9460 89
imp 6689 9461
imp 9462 89
imp 9463 89
imp 9457 9464
imp 9465 89
imp 9466 89
imp 9443 9467
imp 9468 89
imp 9469 89
all 9470
imp 9471 89
= 3634 4458
imp 9473 89
all 9474
imp 9475 89
+ 4463 1560
= 4042 9477
imp 9478 89
all 9479
imp 9480 89
imp 9481 89
imp 9476 9482
imp 9483 89
imp 8336 89
imp 6727 9485
imp 9486 89
imp 9487 89
imp 4955 9488
imp 9489 89
imp 9490 89
imp 9484 9491
imp 9492 89
imp 9493 89
imp 9443 9494
imp 9495 89
imp 9496 89
all 9497
imp 9498 89
imp 9499 89
imp 2064 9500
imp 9501 89
imp 9502 89
imp 2047 9503
imp 9504 89
imp 9505 89
imp 9472 9506
imp 9507 89
imp 9508 89
imp 1948 9509
imp 9510 89
imp 9511 89
imp 1941 9512
imp 9513 89
imp 9514 89
imp 1923 9515
imp 9516 89
imp 9517 89
imp 1918 9518
imp 9519 89
imp 9520 89
all 9521
imp 9522 89
imp 9523 89
all 9524
imp 9525 89
imp 9526 89
all 9527
imp 9528 89
imp 9529 89
all 9530
imp 9531 89
imp 9532 89
all 9533
imp 9534 89
imp 9535 89
all 9536
imp 9537 89
imp 9538 89
all 9539
imp 9540 89
imp 9541 89
all 9542
imp 9543 89
imp 9544 89
all 9545
imp 9546 89
imp 9547 89
imp 4829 89
imp 6826 9549
imp 9550 89
imp 9551 89
imp 6814 9552
imp 9553 89
imp 9554 89
imp 8336 9555
imp 9556 89
imp 9557 89
imp 8324 9558
imp 9559 89
imp 9560 89
all 9561
imp 9562 89
imp 9563 2249
imp 9564 89
imp 9565 89
imp 1131 9566
imp 9567 89
imp 9568 89
imp 2182 9569
imp 9570 89
imp 9571 89
all 9572
imp 9573 89
imp 9574 89
all 9575
imp 9576 89
imp 9577 89
all 9578
imp 9579 89
imp 9580 89
s 1973
+ 9582 1
= 9583 5374
imp 9584 89
all 9585
imp 9586 89
+ 5379 1973
= 1956 9588
imp 9589 89
all 9590
imp 9591 89
imp 9592 89
imp 9587 9593
imp 9594 89
imp 7169 89
imp 6894 9596
imp 9597 89
imp 9598 89
imp 6882 9599
imp 9600 89
imp 9601 89
imp 9595 9602
imp 9603 89
imp 9604 89
imp 9298 9605
imp 9606 89
imp 9607 89
all 9608
imp 9609 89
imp 9610 89
imp 2293 9611
imp 9612 89
imp 9613 89
imp 2276 9614
imp 9615 89
imp 9616 89
imp 9325 9617
imp 9618 89
imp 9619 89
imp 2275 9620
imp 9621 89
imp 9622 89
imp 2268 9623
imp 9624 89
imp 9625 89
all 9626
imp 9627 89
imp 9628 89
all 9629
imp 9630 89
imp 9631 89
all 9632
imp 9633 89
imp 9634 89
all 9635
imp 9636 89
imp 9637 89
all 9638
imp 9639 89
imp 9581 9640
imp 9548 9641
imp 9439 9642
imp 9418 9643
imp 9367 9644
imp 1527 9645
imp 1512 9646
imp 1492 9647
imp 1487 9648
imp 9649 89
imp 9294 9650
imp 9651 89
imp 9287 9652
imp 1910 9653
all 9654
all 9655
+ 866 1
= 9657 1379
imp 9658 89
all 9659
imp 9660 89
* 1708 1560
s 9662
= 706 9663
imp 9664 89
all 9665
imp 9666 89
* 1 9663
+ 9668 127
= 1480 9669
imp 9670 89
all 9671
imp 9672 89
imp 9673 89
imp 9667 9674
imp 9675 89
* 1708 1578
s 9677
= 240 9678
imp 9679 89
all 9680
imp 9681 89
* 1 9678
+ 9683 112
= 1585 9684
imp 9685 89
all 9686
imp 9687 89
imp 9688 89
imp 9682 9689
imp 9690 89
* 1708 1406
s 9692
= 169 9693
imp 9694 89
all 9695
imp 9696 89
* 1 9693
+ 9698 17
= 1413 9699
imp 9700 89
all 9701
imp 9702 89
imp 9703 89
imp 9697 9704
imp 9705 89
* 1708 1363
s 9707
= 7 9708
imp 9709 89
all 9710
imp 9711 89
* 1 9708
+ 9713 5
= 1345 9714
imp 9715 89
all 9716
imp 9717 89
imp 9718 89
imp 9712 9719
imp 9720 89
imp 9721 89
imp 9706 9722
imp 9723 89
imp 9724 89
imp 9691 9725
imp 9726 89
imp 9727 89
imp 9676 9728
imp 9729 89
= 240 1562
imp 9731 89
all 9732
imp 9733 89
+ 1567 112
= 1480 9735
imp 9736 89
all 9737
imp 9738 89
imp 9739 89
imp 9734 9740
imp 9741 89
imp 9742 89
imp 7433 9743
imp 9744 89
imp 9745 89
imp 5941 9746
imp 9747 89
imp 9748 89
imp 5929 9749
imp 9750 89
imp 9751 89
imp 1952 9752
imp 9753 89
imp 9754 89
all 9755
imp 9756 89
imp 6608 89
imp 7433 9758
imp 9759 89
imp 9760 89
imp 5495 9761
imp 9762 89
imp 9763 89
imp 5929 9764
imp 9765 89
imp 9766 89
imp 1952 9767
imp 9768 89
imp 9769 89
all 9770
imp 9771 89
imp 9772 1671
imp 9773 89
imp 9774 89
imp 9757 9775
imp 9776 89
imp 9777 89
imp 1538 9778
imp 9779 89
imp 9780 89
imp 1534 9781
imp 9782 89
imp 9783 89
all 9784
imp 9785 89
imp 9786 89
all 9787
imp 9788 89
imp 9789 89
all 9790
imp 9791 89
imp 9792 89
all 9793
imp 9794 89
imp 9795 89
all 9796
imp 9797 89
imp 9798 89
= 1741 1711
imp 9800 89
all 9801
imp 9802 89
+ 1716 666
= 1543 9804
imp 9805 89
all 9806
imp 9807 89
imp 9808 89
imp 9803 9809
imp 9810 89
imp 9811 9326
imp 9812 89
imp 9813 89
imp 5698 9814
imp 9815 89
imp 9816 89
imp 5751 9817
imp 9818 89
imp 9819 89
imp 9298 9820
imp 9821 89
imp 9822 89
all 9823
imp 9824 89
imp 6826 89
imp 6894 9826
imp 9827 89
imp 9828 89
imp 6036 9829
imp 9830 89
imp 9831 89
imp 5751 9832
imp 9833 89
imp 9834 89
imp 9298 9835
imp 9836 89
imp 9837 89
all 9838
imp 9839 89
imp 9840 89
imp 9825 9841
imp 9842 89
imp 9843 89
imp 1703 9844
imp 9845 89
imp 9846 89
imp 1040 9847
imp 9848 89
imp 9849 89
all 9850
imp 9851 89
imp 9852 89
all 9853
imp 9854 89
imp 9855 89
all 9856
imp 9857 89
imp 9858 89
all 9859
imp 9860 89
imp 9861 89
imp 1876 9841
imp 9863 89
imp 9864 89
imp 1863 9865
imp 9866 89
imp 9867 89
imp 1040 9868
imp 9869 89
imp 9870 89
all 9871
imp 9872 89
imp 9873 89
all 9874
imp 9875 89
imp 9876 89
all 9877
imp 9878 89
imp 9879 89
all 9880
imp 9881 89
imp 9882 89
= 7 1543
imp 9884 89
all 9885
imp 9886 89
= 946 1958
imp 9888 89
all 9889
imp 9890 89
+ 1964 519
= 1963 9892
imp 9893 89
all 9894
imp 9895 89
imp 9896 89
imp 9891 9897
imp 9898 89
imp 5472 89
imp 9899 9900
imp 9901 89
imp 9902 89
imp 6127 9903
imp 9904 89
imp 9905 89
imp 6115 9906
imp 9907 89
imp 9908 89
imp 9887 9909
imp 9910 89
imp 9911 89
all 9912
imp 9913 89
= 169 1958
imp 9915 89
all 9916
imp 9917 89
+ 1964 17
= 1963 9919
imp 9920 89
all 9921
imp 9922 89
imp 9923 89
imp 9918 9924
imp 9925 89
= 1365 1977
imp 9927 89
all 9928
imp 9929 89
+ 1983 1363
= 1982 9931
imp 9932 89
all 9933
imp 9934 89
imp 9935 89
imp 9930 9936
imp 9937 89
imp 9938 89
imp 9926 9939
imp 9940 89
imp 9941 89
imp 4529 9942
imp 9943 89
imp 9944 89
imp 6160 9945
imp 9946 89
imp 9947 89
imp 9887 9948
imp 9949 89
imp 9950 89
all 9951
imp 9952 89
imp 9953 89
imp 2064 9954
imp 9955 89
imp 9956 89
imp 2047 9957
imp 9958 89
imp 9959 89
imp 9914 9960
imp 9961 89
imp 9962 89
imp 1948 9963
imp 9964 89
imp 9965 89
imp 1941 9966
imp 9967 89
imp 9968 89
imp 1923 9969
imp 9970 89
imp 9971 89
imp 1918 9972
imp 9973 89
imp 9974 89
all 9975
imp 9976 89
imp 9977 89
all 9978
imp 9979 89
imp 9980 89
all 9981
imp 9982 89
imp 9983 89
all 9984
imp 9985 89
imp 9986 89
all 9987
imp 9988 89
imp 9989 89
all 9990
imp 9991 89
imp 9992 89
all 9993
imp 9994 89
imp 9995 89
all 9996
imp 9997 89
imp 9998 89
all 9999
imp 10000 89
imp 10001 89
imp 4437 89
imp 1575 10003
imp 10004 89
imp 10005 89
imp 6254 10006
imp 10007 89
imp 10008 89
imp 6242 10009
imp 10010 89
imp 10011 89
imp 8820 10012
imp 10013 89
imp 10014 89
all 10015
imp 10016 89
imp 10017 2249
imp 10018 89
imp 10019 89
imp 1131 10020
imp 10021 89
imp 10022 89
imp 2182 10023
imp 10024 89
imp 10025 89
all 10026
imp 10027 89
imp 10028 89
all 10029
imp 10030 89
imp 10031 89
all 10032
imp 10033 89
imp 10034 89
imp 6582 89
imp 2101 10036
imp 10037 89
imp 10038 89
imp 2089 10039
imp 10040 89
imp 10041 89
imp 6305 10042
imp 10043 89
imp 10044 89
imp 1952 10045
imp 10046 89
imp 10047 89
all 10048
imp 10049 89
imp 10050 89
imp 2293 10051
imp 10052 89
imp 10053 89
imp 2276 10054
imp 10055 89
imp 10056 89
imp 9757 10057
imp 10058 89
imp 10059 89
imp 2275 10060
imp 10061 89
imp 10062 89
imp 2268 10063
imp 10064 89
imp 10065 89
all 10066
imp 10067 89
imp 10068 89
all 10069
imp 10070 89
imp 10071 89
all 10072
imp 10073 89
imp 10074 89
all 10075
imp 10076 89
imp 10077 89
all 10078
imp 10079 89
imp 10035 10080
imp 10002 10081
imp 9883 10082
imp 9862 10083
imp 9799 10084
imp 1527 10085
imp 1512 10086
imp 1492 10087
imp 1487 10088
imp 10089 89
imp 3683 10090
imp 10091 89
imp 9730 10092
imp 9661 10093
all 10094
all 10095
all 10096
= 1240 1363
imp 10098 89
all 10099
imp 10100 89
= 169 6443
imp 10102 89
all 10103
imp 10104 89
+ 6448 17
= 1578 10106
imp 10107 89
all 10108
imp 10109 89
imp 10110 89
imp 10105 10111
imp 10112 89
= 7 6458
imp 10114 89
all 10115
imp 10116 89
+ 6463 5
= 1406 10118
imp 10119 89
all 10120
imp 10121 89
imp 10122 89
imp 10117 10123
imp 10124 89
imp 10125 89
imp 10113 10126
imp 10127 89
imp 10128 89
imp 5355 10129
imp 10130 89
imp 10131 89
imp 5340 10132
imp 10133 89
= 240 1711
imp 10135 89
all 10136
imp 10137 89
+ 1716 112
= 1543 10139
imp 10140 89
all 10141
imp 10142 89
imp 10143 89
imp 10138 10144
imp 10145 89
imp 10146 89
imp 6802 10147
imp 10148 89
imp 10149 89
imp 5387 10150
imp 10151 89
imp 10152 89
imp 5372 10153
imp 10154 89
imp 10155 89
imp 1542 10156
imp 10157 89
imp 10158 89
all 10159
imp 10160 89
imp 6894 89
imp 6802 10162
imp 10163 89
imp 10164 89
imp 5410 10165
imp 10166 89
imp 10167 89
imp 5372 10168
imp 10169 89
imp 10170 89
imp 1542 10171
imp 10172 89
imp 10173 89
all 10174
imp 10175 89
imp 10176 1671
imp 10177 89
imp 10178 89
imp 10161 10179
imp 10180 89
imp 10181 89
imp 1538 10182
imp 10183 89
imp 10184 89
imp 1534 10185
imp 10186 89
imp 10187 89
all 10188
imp 10189 89
imp 10190 89
all 10191
imp 10192 89
imp 10193 89
all 10194
imp 10195 89
imp 10196 89
all 10197
imp 10198 89
imp 10199 89
all 10200
imp 10201 89
imp 10202 89
= 1741 1545
imp 10204 89
all 10205
imp 10206 89
+ 1551 666
= 1550 10208
imp 10209 89
all 10210
imp 10211 89
imp 10212 89
imp 10207 10213
imp 10214 89
imp 10215 9758
imp 10216 89
imp 10217 89
imp 5472 10218
imp 10219 89
imp 10220 89
imp 5460 10221
imp 10222 89
imp 10223 89
imp 1707 10224
imp 10225 89
imp 10226 89
all 10227
imp 10228 89
imp 1575 89
imp 2101 10230
imp 10231 89
imp 10232 89
imp 5495 10233
imp 10234 89
imp 10235 89
imp 5460 10236
imp 10237 89
imp 10238 89
imp 1707 10239
imp 10240 89
imp 10241 89
all 10242
imp 10243 89
imp 10244 89
imp 10229 10245
imp 10246 89
imp 10247 89
imp 1703 10248
imp 10249 89
imp 10250 89
imp 1040 10251
imp 10252 89
imp 10253 89
all 10254
imp 10255 89
imp 10256 89
all 10257
imp 10258 89
imp 10259 89
all 10260
imp 10261 89
imp 10262 89
all 10263
imp 10264 89
imp 10265 89
imp 1876 10245
imp 10267 89
imp 10268 89
imp 1863 10269
imp 10270 89
imp 10271 89
imp 1040 10272
imp 10273 89
imp 10274 89
all 10275
imp 10276 89
imp 10277 89
all 10278
imp 10279 89
imp 10280 89
all 10281
imp 10282 89
imp 10283 89
all 10284
imp 10285 89
imp 10286 89
= 946 4684
imp 10288 89
all 10289
imp 10290 89
+ 4689 519
= 3860 10292
imp 10293 89
all 10294
imp 10295 89
imp 10296 89
imp 10291 10297
imp 10298 89
= 706 5374
imp 10300 89
all 10301
imp 10302 89
+ 5379 127
= 1956 10304
imp 10305 89
all 10306
imp 10307 89
imp 10308 89
imp 10303 10309
imp 10310 89
imp 10311 89
imp 10299 10312
imp 10313 89
imp 10314 89
imp 5576 10315
imp 10316 89
imp 10317 89
imp 5564 10318
imp 10319 89
imp 10320 89
imp 1952 10321
imp 10322 89
imp 10323 89
all 10324
imp 10325 89
= 169 4684
imp 10327 89
all 10328
imp 10329 89
+ 4689 17
= 3860 10331
imp 10332 89
all 10333
imp 10334 89
imp 10335 89
imp 10330 10336
imp 10337 89
= 1365 5374
imp 10339 89
all 10340
imp 10341 89
+ 5379 1363
= 1956 10343
imp 10344 89
all 10345
imp 10346 89
imp 10347 89
imp 10342 10348
imp 10349 89
imp 10350 89
imp 10338 10351
imp 10352 89
imp 10353 89
imp 5611 10354
imp 10355 89
imp 10356 89
imp 5599 10357
imp 10358 89
imp 10359 89
imp 1952 10360
imp 10361 89
imp 10362 89
all 10363
imp 10364 89
imp 10365 89
imp 2064 10366
imp 10367 89
imp 10368 89
imp 2047 10369
imp 10370 89
imp 10371 89
imp 10326 10372
imp 10373 89
imp 10374 89
imp 1948 10375
imp 10376 89
imp 10377 89
imp 1941 10378
imp 10379 89
imp 10380 89
imp 1923 10381
imp 10382 89
imp 10383 89
imp 1918 10384
imp 10385 89
imp 10386 89
all 10387
imp 10388 89
imp 10389 89
all 10390
imp 10391 89
imp 10392 89
all 10393
imp 10394 89
imp 10395 89
all 10396
imp 10397 89
imp 10398 89
all 10399
imp 10400 89
imp 10401 89
all 10402
imp 10403 89
imp 10404 89
all 10405
imp 10406 89
imp 10407 89
all 10408
imp 10409 89
imp 10410 89
all 10411
imp 10412 89
imp 10413 89
= 287 1726
imp 10415 89
all 10416
imp 10417 89
+ 1731 0
= 1560 10419
imp 10420 89
all 10421
imp 10422 89
imp 10423 89
imp 10418 10424
imp 10425 89
imp 10426 89
imp 7740 10427
imp 10428 89
imp 10429 89
imp 5698 10430
imp 10431 89
imp 10432 89
imp 5683 10433
imp 10434 89
imp 10435 89
imp 1264 10436
imp 10437 89
imp 10438 89
all 10439
imp 10440 89
imp 10441 2249
imp 10442 89
imp 10443 89
imp 1131 10444
imp 10445 89
imp 10446 89
imp 2182 10447
imp 10448 89
imp 10449 89
all 10450
imp 10451 89
imp 10452 89
all 10453
imp 10454 89
imp 10455 89
all 10456
imp 10457 89
imp 10458 89
imp 9811 89
imp 7968 10460
imp 10461 89
imp 10462 89
imp 5751 10463
imp 10464 89
imp 10465 89
imp 5739 10466
imp 10467 89
imp 10468 89
imp 1542 10469
imp 10470 89
imp 10471 89
all 10472
imp 10473 89
imp 10474 89
imp 2293 10475
imp 10476 89
imp 10477 89
imp 2276 10478
imp 10479 89
imp 10480 89
imp 10161 10481
imp 10482 89
imp 10483 89
imp 2275 10484
imp 10485 89
imp 10486 89
imp 2268 10487
imp 10488 89
imp 10489 89
all 10490
imp 10491 89
imp 10492 89
all 10493
imp 10494 89
imp 10495 89
all 10496
imp 10497 89
imp 10498 89
all 10499
imp 10500 89
imp 10501 89
all 10502
imp 10503 89
imp 10459 10504
imp 10414 10505
imp 10287 10506
imp 10266 10507
imp 10203 10508
imp 1527 10509
imp 1512 10510
imp 1492 10511
imp 1487 10512
imp 10513 89
imp 3773 10514
imp 10515 89
imp 10134 10516
imp 10101 10517
all 10518
all 10519
all 10520
all 10521
spec 10522 127 2647
spec 10097 112 10523
spec 9656 17 10524
spec 9218 5 10525
spec 8714 1 10526
mp 1244 10527 2647
mp 1476 10528 2647
mp 2454 2647 2647
intro 10530
intro 10531
mp 2455 10529 10532
intro 10533
dne 10534
mp 2454 8216 10535
mp 8179 10536 2647
mp 1484 2647 10537
mp 2397 2647 2647
intro 10539
intro 10540
mp 2455 10529 10541
intro 10542
dne 10543
mp 2397 10538 10544
intro 10545
intro 10546
intro 10547
gen 10548
gen 10549
gen 10550
gen 10551
gen 10552
mp 2407 8174 10553
intro 10554
mp 2410 8173 10555
intro 10556
mp 8171 8172 10557
intro 10558
mp 7589 7590 10559
intro 10560
mp 6969 6970 10561
intro 10562
mp 6390 6391 10563
intro 10564
mp 5829 5830 10565
intro 10566
mp 5295 5296 10567
intro 10568
mp 4816 4817 10569
intro 10570
mp 4424 4425 10571
intro 10572
intro 10573
mp 2463 2647 2647
intro 10575
intro 10576
mp 2465 2647 10577
intro 10578
dne 10579
mp 2463 10574 10580
intro 10581
intro 8174
intro 10583
mp 2465 2647 10584
intro 10585
dne 10586
mp 1405 10582 10587
intro 10588
mp 2466 10589 2647
mp 4085 2647 10590
intro 10591
gen 10592
mp 2468 2647 10593
intro 10594
dne 10595
mp 3994 2647 10596
intro 10597
gen 10598
mp 2471 2647 10599
intro 10600
dne 10601
mp 3903 2647 10602
intro 10603
gen 10604
mp 2474 2647 10605
intro 10606
dne 10607
mp 3812 2647 10608
intro 10609
gen 10610
mp 2477 2647 10611
intro 10612
dne 10613
mp 3722 2647 10614
intro 10615
gen 10616
mp 2480 2647 10617
intro 10618
dne 10619
mp 3632 2647 10620
intro 10621
gen 10622
mp 2483 2647 10623
intro 10624
dne 10625
mp 3542 2647 10626
intro 10627
gen 10628
mp 2486 2647 10629
intro 10630
dne 10631
mp 3452 2647 10632
intro 10633
gen 10634
mp 2489 2647 10635
intro 10636
dne 10637
mp 3364 2647 10638
intro 10639
gen 10640
mp 2492 2647 10641
intro 10642
dne 10643
intro 10644
intro 10645
gen 10646
gen 10647
gen 10648
gen 10649
gen 10650
mp 2500 3290 10651
intro 10652
= 240 519
imp 10654 89
all 10655
imp 10656 89
= 706 659
imp 10658 89
all 10659
imp 10660 89
= 946 666
imp 10662 89
all 10663
imp 10664 89
= 1232 833
imp 10666 89
all 10667
imp 10668 89
= 1741 866
imp 10670 89
all 10671
imp 10672 89
= 1577 1379
imp 10674 89
all 10675
imp 10676 89
= 1709 1363
imp 10678 89
all 10679
imp 10680 89
= 1381 1345
imp 10682 89
all 10683
imp 10684 89
= 1365 1406
imp 10686 89
all 10687
imp 10688 89
+ 1379 0
add0 1379
law 10691
+ 1363 0
s 10693
+ 10694 1
= 10695 1406
imp 10696 89
all 10697
imp 10698 89
= 1363 0
= 866 0
imp 10701 89
imp 10700 10702
imp 10703 89
imp 10704 89
= 1363 51
= 866 1380
imp 10707 89
imp 10706 10708
imp 10709 89
imp 10710 89
= 1406 1104
= 1345 1082
imp 186 10713
= 1345 1086
imp 204 10715
imp 10716 89
imp 10714 10717
imp 10718 89
= 1363 5
imp 10720 89
imp 10719 10721
imp 10722 89
imp 10723 89
imp 10712 10724
imp 10725 89
imp 10726 89
all 10727
imp 10728 89
imp 10729 89
all 10730
imp 10731 89
imp 10732 89
= 1406 1132
= 1363 1
imp 10735 89
imp 10719 10736
imp 10737 89
imp 10738 89
imp 10734 10739
imp 10740 89
imp 10741 89
all 10742
imp 10743 89
imp 10744 89
all 10745
imp 10746 89
imp 10747 89
= 1585 1537
= 7 666
imp 10750 89
all 10751
imp 10752 89
= 3634 5844
imp 10754 89
all 10755
imp 10756 89
+ 5849 1560
= 1363 10758
imp 10759 89
all 10760
imp 10761 89
imp 10762 89
imp 10757 10763
imp 10764 89
= 240 1331
imp 10766 89
all 10767
imp 10768 89
+ 1336 112
= 866 10770
imp 10771 89
all 10772
imp 10773 89
imp 10774 89
imp 10769 10775
imp 10776 89
imp 10777 89
imp 10765 10778
imp 10779 89
imp 10780 89
imp 1822 10781
imp 10782 89
imp 10783 89
imp 4829 10784
imp 10785 89
imp 10786 89
imp 10753 10787
imp 10788 89
imp 10789 89
all 10790
imp 10791 89
= 946 1758
imp 10793 89
all 10794
imp 10795 89
+ 1763 519
= 1406 10797
imp 10798 89
all 10799
imp 10800 89
imp 10801 89
imp 10796 10802
imp 10803 89
= 169 1331
imp 10805 89
all 10806
imp 10807 89
+ 1336 17
= 866 10809
imp 10810 89
all 10811
imp 10812 89
imp 10813 89
imp 10808 10814
imp 10815 89
imp 10816 89
imp 10765 10817
imp 10818 89
imp 10819 89
imp 10804 10820
imp 10821 89
imp 10822 89
imp 4829 10823
imp 10824 89
imp 10825 89
imp 10753 10826
imp 10827 89
imp 10828 89
all 10829
imp 10830 89
= 1413 1082
imp 186 10832
= 1413 1086
imp 204 10834
imp 10835 89
imp 10833 10836
imp 10837 89
imp 10838 89
imp 10831 10839
imp 10840 89
imp 10841 89
imp 10792 10842
imp 10843 89
imp 10844 89
imp 10749 10845
imp 10846 89
imp 10847 89
imp 1534 10848
imp 10849 89
imp 10850 89
all 10851
imp 10852 89
imp 10853 89
all 10854
imp 10855 89
imp 10856 89
all 10857
imp 10858 89
imp 10859 89
all 10860
imp 10861 89
imp 10862 89
all 10863
imp 10864 89
imp 10865 89
= 1578 1702
= 7 659
imp 10868 89
all 10869
imp 10870 89
= 706 2220
imp 10872 89
all 10873
imp 10874 89
+ 2225 127
= 1345 10876
imp 10877 89
all 10878
imp 10879 89
imp 10880 89
imp 10875 10881
imp 10882 89
= 3544 6393
imp 10884 89
all 10885
imp 10886 89
+ 6398 1585
= 1379 10888
imp 10889 89
all 10890
imp 10891 89
imp 10892 89
imp 10887 10893
imp 10894 89
= 169 6408
imp 10896 89
all 10897
imp 10898 89
+ 6413 17
= 833 10900
imp 10901 89
all 10902
imp 10903 89
imp 10904 89
imp 10899 10905
imp 10906 89
imp 10907 89
imp 10895 10908
imp 10909 89
imp 10910 89
imp 10883 10911
imp 10912 89
imp 10913 89
imp 5308 10914
imp 10915 89
imp 10916 89
imp 10871 10917
imp 10918 89
imp 10919 89
all 10920
imp 10921 89
= 946 2220
imp 10923 89
all 10924
imp 10925 89
+ 2225 519
= 1345 10927
imp 10928 89
all 10929
imp 10930 89
imp 10931 89
imp 10926 10932
imp 10933 89
= 169 6393
imp 10935 89
all 10936
imp 10937 89
+ 6398 17
= 1379 10939
imp 10940 89
all 10941
imp 10942 89
imp 10943 89
imp 10938 10944
imp 10945 89
= 3454 6408
imp 10947 89
all 10948
imp 10949 89
+ 6413 1578
= 833 10951
imp 10952 89
all 10953
imp 10954 89
imp 10955 89
imp 10950 10956
imp 10957 89
imp 10958 89
imp 10946 10959
imp 10960 89
imp 10961 89
imp 10934 10962
imp 10963 89
imp 10964 89
imp 5308 10965
imp 10966 89
imp 10967 89
imp 10871 10968
imp 10969 89
imp 10970 89
all 10971
imp 10972 89
imp 10973 89
imp 10922 10974
imp 10975 89
imp 10976 89
imp 10867 10977
imp 10978 89
imp 10979 89
imp 1040 10980
imp 10981 89
imp 10982 89
all 10983
imp 10984 89
imp 10985 89
all 10986
imp 10987 89
imp 10988 89
all 10989
imp 10990 89
imp 10991 89
all 10992
imp 10993 89
imp 10994 89
= 1578 1862
= 1413 282
imp 1867 10997
= 1413 1871
imp 97 10999
imp 11000 89
imp 10998 11001
imp 11002 89
imp 11003 10974
imp 11004 89
imp 11005 89
imp 10996 11006
imp 11007 89
imp 11008 89
imp 1040 11009
imp 11010 89
imp 11011 89
all 11012
imp 11013 89
imp 11014 89
all 11015
imp 11016 89
imp 11017 89
all 11018
imp 11019 89
imp 11020 89
all 11021
imp 11022 89
imp 11023 89
= 1550 1922
= 1543 1929
imp 1927 11026
= 1543 1936
imp 1935 11028
imp 11029 89
imp 11027 11030
imp 11031 89
+ 1104 1
= 11033 1711
imp 11034 89
all 11035
imp 11036 89
+ 1716 51
= 1543 11038
imp 11039 89
all 11040
imp 11041 89
imp 11042 89
imp 11037 11043
imp 11044 89
s 1982
+ 11046 1
= 11047 1726
imp 11048 89
all 11049
imp 11050 89
+ 1731 1982
= 1560 11052
imp 11053 89
all 11054
imp 11055 89
imp 11056 89
imp 11051 11057
imp 11058 89
= 946 1743
imp 11060 89
all 11061
imp 11062 89
+ 1748 519
= 1578 11064
imp 11065 89
all 11066
imp 11067 89
imp 11068 89
imp 11063 11069
imp 11070 89
= 706 1758
imp 11072 89
all 11073
imp 11074 89
+ 1763 127
= 1406 11076
imp 11077 89
all 11078
imp 11079 89
imp 11080 89
imp 11075 11081
imp 11082 89
imp 11083 89
imp 11071 11084
imp 11085 89
imp 11086 89
imp 11059 11087
imp 11088 89
imp 11089 89
imp 11045 11090
imp 11091 89
imp 11092 89
imp 1542 11093
imp 11094 89
imp 11095 89
all 11096
imp 11097 89
= 287 1711
imp 11099 89
all 11100
imp 11101 89
+ 1716 0
= 1543 11103
imp 11104 89
all 11105
imp 11106 89
imp 11107 89
imp 11102 11108
imp 11109 89
= 3905 1758
imp 11111 89
all 11112
imp 11113 89
+ 1763 1550
= 1406 11115
imp 11116 89
all 11117
imp 11118 89
imp 11119 89
imp 11114 11120
imp 11121 89
imp 11122 89
imp 1810 11123
imp 11124 89
imp 11125 89
imp 8348 11126
imp 11127 89
imp 11128 89
imp 11110 11129
imp 11130 89
imp 11131 89
imp 1542 11132
imp 11133 89
imp 11134 89
all 11135
imp 11136 89
imp 11137 89
imp 2064 11138
imp 11139 89
imp 11140 89
imp 2047 11141
imp 11142 89
imp 11143 89
imp 11098 11144
imp 11145 89
imp 11146 89
imp 1948 11147
imp 11148 89
imp 11149 89
imp 11032 11150
imp 11151 89
imp 11152 89
imp 11025 11153
imp 11154 89
imp 11155 89
imp 1918 11156
imp 11157 89
imp 11158 89
all 11159
imp 11160 89
imp 11161 89
all 11162
imp 11163 89
imp 11164 89
all 11165
imp 11166 89
imp 11167 89
all 11168
imp 11169 89
imp 11170 89
all 11171
imp 11172 89
imp 11173 89
all 11174
imp 11175 89
imp 11176 89
all 11177
imp 11178 89
imp 11179 89
all 11180
imp 11181 89
imp 11182 89
all 11183
imp 11184 89
imp 11185 89
= 1413 2181
= 1406 1082
imp 186 11188
= 1406 1086
imp 204 11190
imp 11191 89
imp 11189 11192
imp 11193 89
= 7 519
imp 11195 89
all 11196
imp 11197 89
= 706 5844
imp 11199 89
all 11200
imp 11201 89
+ 5849 127
= 1363 11203
imp 11204 89
all 11205
imp 11206 89
imp 11207 89
imp 11202 11208
imp 11209 89
= 3454 1331
imp 11211 89
all 11212
imp 11213 89
+ 1336 1578
= 866 11215
imp 11216 89
all 11217
imp 11218 89
imp 11219 89
imp 11214 11220
imp 11221 89
= 287 1349
imp 11223 89
all 11224
imp 11225 89
+ 1354 0
= 666 11227
imp 11228 89
all 11229
imp 11230 89
imp 11231 89
imp 11226 11232
imp 11233 89
imp 11234 89
imp 11222 11235
imp 11236 89
imp 11237 89
imp 11210 11238
imp 11239 89
imp 11240 89
imp 5842 11241
imp 11242 89
imp 11243 89
imp 11198 11244
imp 11245 89
imp 11246 89
all 11247
imp 11248 89
= 1345 1
imp 11250 89
imp 11249 11251
imp 11252 89
imp 11253 89
imp 11194 11254
imp 11255 89
imp 11256 89
imp 11187 11257
imp 11258 89
imp 11259 89
all 11260
imp 11261 89
imp 11262 89
all 11263
imp 11264 89
imp 11265 89
all 11266
imp 11267 89
imp 11268 89
= 1585 1169
= 1578 1014
imp 1013 11271
= 1578 1022
imp 1020 11273
imp 11274 89
imp 11272 11275
imp 11276 89
= 11033 1743
imp 11278 89
all 11279
imp 11280 89
+ 1748 51
= 1578 11282
imp 11283 89
all 11284
imp 11285 89
imp 11286 89
imp 11281 11287
imp 11288 89
= 3724 1758
imp 11290 89
all 11291
imp 11292 89
+ 1763 1480
= 1406 11294
imp 11295 89
all 11296
imp 11297 89
imp 11298 89
imp 11293 11299
imp 11300 89
= 169 5844
imp 11302 89
all 11303
imp 11304 89
+ 5849 17
= 1363 11306
imp 11307 89
all 11308
imp 11309 89
imp 11310 89
imp 11305 11311
imp 11312 89
= 3544 1331
imp 11314 89
all 11315
imp 11316 89
+ 1336 1585
= 866 11318
imp 11319 89
all 11320
imp 11321 89
imp 11322 89
imp 11317 11323
imp 11324 89
imp 11325 89
imp 11313 11326
imp 11327 89
imp 11328 89
imp 11301 11329
imp 11330 89
imp 11331 89
imp 11289 11332
imp 11333 89
imp 11334 89
imp 10753 11335
imp 11336 89
imp 11337 89
all 11338
imp 11339 89
imp 11340 89
imp 2293 11341
imp 11342 89
imp 11343 89
imp 2276 11344
imp 11345 89
imp 11346 89
imp 10792 11347
imp 11348 89
imp 11349 89
imp 11277 11350
imp 11351 89
imp 11352 89
imp 11270 11353
imp 11354 89
imp 11355 89
all 11356
imp 11357 89
imp 11358 89
all 11359
imp 11360 89
imp 11361 89
all 11362
imp 11363 89
imp 11364 89
all 11365
imp 11366 89
imp 11367 89
all 11368
imp 11369 89
imp 11269 11370
imp 11186 11371
imp 11024 11372
imp 10995 11373
imp 10866 11374
imp 10748 11375
imp 10733 11376
imp 10711 11377
imp 10705 11378
imp 11379 89
imp 10699 11380
= 25 17
imp 11382 89
all 11383
imp 11384 89
* 168 866
s 11386
= 287 11387
imp 11388 89
all 11389
imp 11390 89
* 1 11387
+ 11392 0
= 1379 11393
imp 11394 89
all 11395
imp 11396 89
imp 11397 89
imp 11391 11398
imp 11399 89
= 1974 828
imp 11401 89
all 11402
imp 11403 89
+ 834 1406
= 833 11405
imp 11406 89
all 11407
imp 11408 89
imp 11409 89
imp 11404 11410
imp 11411 89
= 1347 532
imp 11413 89
all 11414
imp 11415 89
* 1 532
+ 11417 1345
= 659 11418
imp 11419 89
all 11420
imp 11421 89
imp 11422 89
imp 11416 11423
imp 11424 89
imp 11425 489
imp 11426 89
imp 11427 89
imp 11412 11428
imp 11429 89
imp 11430 89
imp 11400 11431
imp 11432 89
+ 1345 0
s 11434
+ 11435 1
= 11436 1413
imp 11437 89
all 11438
imp 11439 89
= 1345 0
imp 11441 192
imp 11442 89
imp 11443 89
= 1345 51
= 1 1364
imp 11446 89
imp 11445 11447
imp 11448 89
imp 11449 89
= 1413 1104
imp 11194 991
imp 11452 89
imp 11453 89
imp 11451 11454
imp 11455 89
imp 11456 89
all 11457
imp 11458 89
imp 11459 89
all 11460
imp 11461 89
imp 11462 89
= 1413 1132
imp 11194 1515
imp 11465 89
imp 11466 89
imp 11464 11467
imp 11468 89
imp 11469 89
all 11470
imp 11471 89
imp 11472 89
all 11473
imp 11474 89
imp 11475 89
= 1560 1537
= 7 833
imp 11478 89
all 11479
imp 11480 89
= 3724 2220
imp 11482 89
all 11483
imp 11484 89
+ 2225 1480
= 1345 11486
imp 11487 89
all 11488
imp 11489 89
imp 11490 89
imp 11485 11491
imp 11492 89
= 240 6393
imp 11494 89
all 11495
imp 11496 89
+ 6398 112
= 1379 11498
imp 11499 89
all 11500
imp 11501 89
imp 11502 89
imp 11497 11503
imp 11504 89
imp 11505 89
imp 11493 11506
imp 11507 89
imp 11508 89
imp 2218 11509
imp 11510 89
imp 11511 89
imp 4437 11512
imp 11513 89
imp 11514 89
imp 11481 11515
imp 11516 89
imp 11517 89
all 11518
imp 11519 89
= 946 1596
imp 11521 89
all 11522
imp 11523 89
+ 1601 519
= 1413 11525
imp 11526 89
all 11527
imp 11528 89
imp 11529 89
imp 11524 11530
imp 11531 89
imp 10946 89
imp 11493 11533
imp 11534 89
imp 11535 89
imp 11532 11536
imp 11537 89
imp 11538 89
imp 4437 11539
imp 11540 89
imp 11541 89
imp 11481 11542
imp 11543 89
imp 11544 89
all 11545
imp 11546 89
imp 11547 1671
imp 11548 89
imp 11549 89
imp 11520 11550
imp 11551 89
imp 11552 89
imp 11477 11553
imp 11554 89
imp 11555 89
imp 1534 11556
imp 11557 89
imp 11558 89
all 11559
imp 11560 89
imp 11561 89
all 11562
imp 11563 89
imp 11564 89
all 11565
imp 11566 89
imp 11567 89
all 11568
imp 11569 89
imp 11570 89
all 11571
imp 11572 89
imp 11573 89
= 1585 1702
imp 11083 10820
imp 11576 89
imp 11577 89
imp 4829 11578
imp 11579 89
imp 11580 89
imp 10753 11581
imp 11582 89
imp 11583 89
all 11584
imp 11585 89
= 1232 1331
imp 11587 89
all 11588
imp 11589 89
+ 1336 659
= 866 11591
imp 11592 89
all 11593
imp 11594 89
imp 11595 89
imp 11590 11596
imp 11597 89
imp 11598 89
imp 11313 11599
imp 11600 89
imp 11601 89
imp 10804 11602
imp 11603 89
imp 11604 89
imp 4829 11605
imp 11606 89
imp 11607 89
imp 10753 11608
imp 11609 89
imp 11610 89
all 11611
imp 11612 89
imp 11613 89
imp 11586 11614
imp 11615 89
imp 11616 89
imp 11575 11617
imp 11618 89
imp 11619 89
imp 1040 11620
imp 11621 89
imp 11622 89
all 11623
imp 11624 89
imp 11625 89
all 11626
imp 11627 89
imp 11628 89
all 11629
imp 11630 89
imp 11631 89
all 11632
imp 11633 89
imp 11634 89
= 1585 1862
= 1578 282
imp 1867 11637
= 1578 1871
imp 97 11639
imp 11640 89
imp 11638 11641
imp 11642 89
imp 11643 11614
imp 11644 89
imp 11645 89
imp 11636 11646
imp 11647 89
imp 11648 89
imp 1040 11649
imp 11650 89
imp 11651 89
all 11652
imp 11653 89
imp 11654 89
all 11655
imp 11656 89
imp 11657 89
all 11658
imp 11659 89
imp 11660 89
all 11661
imp 11662 89
imp 11663 89
= 1975 1922
= 1550 1929
imp 1927 11666
= 1550 1936
imp 1935 11668
imp 11669 89
imp 11667 11670
imp 11671 89
= 11033 1545
imp 11673 89
all 11674
imp 11675 89
+ 1551 51
= 1550 11677
imp 11678 89
all 11679
imp 11680 89
imp 11681 89
imp 11676 11682
imp 11683 89
s 1956
+ 11685 1
= 11686 1562
imp 11687 89
all 11688
imp 11689 89
+ 1567 1956
= 1480 11691
imp 11692 89
all 11693
imp 11694 89
imp 11695 89
imp 11690 11696
imp 11697 89
= 946 1580
imp 11699 89
all 11700
imp 11701 89
+ 1586 519
= 1585 11703
imp 11704 89
all 11705
imp 11706 89
imp 11707 89
imp 11702 11708
imp 11709 89
= 706 1596
imp 11711 89
all 11712
imp 11713 89
+ 1601 127
= 1413 11715
imp 11716 89
all 11717
imp 11718 89
imp 11719 89
imp 11714 11720
imp 11721 89
imp 11722 89
imp 11710 11723
imp 11724 89
imp 11725 89
imp 11698 11726
imp 11727 89
imp 11728 89
imp 11684 11729
imp 11730 89
imp 11731 89
imp 8324 11732
imp 11733 89
imp 11734 89
all 11735
imp 11736 89
= 287 1545
imp 11738 89
all 11739
imp 11740 89
+ 1551 0
= 1550 11742
imp 11743 89
all 11744
imp 11745 89
imp 11746 89
imp 11741 11747
imp 11748 89
= 1365 1596
imp 11750 89
all 11751
imp 11752 89
+ 1601 1363
= 1413 11754
imp 11755 89
all 11756
imp 11757 89
imp 11758 89
imp 11753 11759
imp 11760 89
imp 11761 89
imp 2331 11762
imp 11763 89
imp 11764 89
imp 2319 11765
imp 11766 89
imp 11767 89
imp 11749 11768
imp 11769 89
imp 11770 89
imp 8324 11771
imp 11772 89
imp 11773 89
all 11774
imp 11775 89
imp 11776 89
imp 2064 11777
imp 11778 89
imp 11779 89
imp 2047 11780
imp 11781 89
imp 11782 89
imp 11737 11783
imp 11784 89
imp 11785 89
imp 1948 11786
imp 11787 89
imp 11788 89
imp 11672 11789
imp 11790 89
imp 11791 89
imp 11665 11792
imp 11793 89
imp 11794 89
imp 1918 11795
imp 11796 89
imp 11797 89
all 11798
imp 11799 89
imp 11800 89
all 11801
imp 11802 89
imp 11803 89
all 11804
imp 11805 89
imp 11806 89
all 11807
imp 11808 89
imp 11809 89
all 11810
imp 11811 89
imp 11812 89
all 11813
imp 11814 89
imp 11815 89
all 11816
imp 11817 89
imp 11818 89
all 11819
imp 11820 89
imp 11821 89
all 11822
imp 11823 89
imp 11824 89
= 1578 2181
= 287 6408
imp 11827 89
all 11828
imp 11829 89
+ 6413 0
= 833 11831
imp 11832 89
all 11833
imp 11834 89
imp 11835 89
imp 11830 11836
imp 11837 89
imp 11838 89
imp 10895 11839
imp 11840 89
imp 11841 89
imp 10883 11842
imp 11843 89
imp 11844 89
imp 5308 11845
imp 11846 89
imp 11847 89
imp 10871 11848
imp 11849 89
imp 11850 89
all 11851
imp 11852 89
imp 11853 2249
imp 11854 89
imp 11855 89
imp 10838 11856
imp 11857 89
imp 11858 89
imp 11826 11859
imp 11860 89
imp 11861 89
all 11862
imp 11863 89
imp 11864 89
all 11865
imp 11866 89
imp 11867 89
all 11868
imp 11869 89
imp 11870 89
= 1560 1169
= 1585 1014
imp 1013 11873
= 1585 1022
imp 1020 11875
imp 11876 89
imp 11874 11877
imp 11878 89
= 11033 1580
imp 11880 89
all 11881
imp 11882 89
+ 1586 51
= 1585 11884
imp 11885 89
all 11886
imp 11887 89
imp 11888 89
imp 11883 11889
imp 11890 89
= 3814 1596
imp 11892 89
all 11893
imp 11894 89
+ 1601 1543
= 1413 11896
imp 11897 89
all 11898
imp 11899 89
imp 11900 89
imp 11895 11901
imp 11902 89
= 169 2220
imp 11904 89
all 11905
imp 11906 89
+ 2225 17
= 1345 11908
imp 11909 89
all 11910
imp 11911 89
imp 11912 89
imp 11907 11913
imp 11914 89
= 1741 6393
imp 11916 89
all 11917
imp 11918 89
+ 6398 666
= 1379 11920
imp 11921 89
all 11922
imp 11923 89
imp 11924 89
imp 11919 11925
imp 11926 89
imp 11927 89
imp 11915 11928
imp 11929 89
imp 11930 89
imp 11903 11931
imp 11932 89
imp 11933 89
imp 11891 11934
imp 11935 89
imp 11936 89
imp 11481 11937
imp 11938 89
imp 11939 89
all 11940
imp 11941 89
imp 11942 89
imp 2293 11943
imp 11944 89
imp 11945 89
imp 2276 11946
imp 11947 89
imp 11948 89
imp 11520 11949
imp 11950 89
imp 11951 89
imp 11879 11952
imp 11953 89
imp 11954 89
imp 11872 11955
imp 11956 89
imp 11957 89
all 11958
imp 11959 89
imp 11960 89
all 11961
imp 11962 89
imp 11963 89
all 11964
imp 11965 89
imp 11966 89
all 11967
imp 11968 89
imp 11969 89
all 11970
imp 11971 89
imp 11871 11972
imp 11825 11973
imp 11664 11974
imp 11635 11975
imp 11574 11976
imp 11476 11977
imp 11463 11978
imp 11450 11979
imp 11444 11980
imp 11981 89
imp 11440 11982
imp 11983 89
imp 11433 11984
imp 11385 11985
= 113 112
imp 11987 89
all 11988
imp 11989 89
* 239 1379
s 11991
= 287 11992
imp 11993 89
all 11994
imp 11995 89
* 1 11992
+ 11997 0
= 1363 11998
imp 11999 89
all 12000
imp 12001 89
imp 12002 89
imp 11996 12003
imp 12004 89
* 239 833
s 12006
= 2065 12007
imp 12008 89
all 12009
imp 12010 89
* 1 12007
+ 12012 1413
= 866 12013
imp 12014 89
all 12015
imp 12016 89
imp 12017 89
imp 12011 12018
imp 12019 89
* 239 659
s 12021
= 169 12022
imp 12023 89
all 12024
imp 12025 89
* 1 12022
+ 12027 17
= 666 12028
imp 12029 89
all 12030
imp 12031 89
imp 12032 89
imp 12026 12033
imp 12034 89
imp 768 89
imp 12035 12036
imp 12037 89
imp 12038 89
imp 12020 12039
imp 12040 89
imp 12041 89
imp 12005 12042
imp 12043 89
+ 17 0
s 12045
+ 12046 1
= 12047 1578
imp 12048 89
all 12049
imp 12050 89
= 1406 0
imp 12052 192
imp 12053 89
imp 12054 89
= 1406 51
imp 12056 1489
imp 12057 89
imp 12058 89
= 1578 1104
imp 12060 1503
imp 12061 89
imp 12062 89
all 12063
imp 12064 89
imp 12065 89
all 12066
imp 12067 89
imp 12068 89
= 1578 1132
imp 12070 1518
imp 12071 89
imp 12072 89
all 12073
imp 12074 89
imp 12075 89
all 12076
imp 12077 89
imp 12078 89
= 1480 1537
= 1577 1758
imp 12081 89
all 12082
imp 12083 89
+ 1763 833
= 1406 12085
imp 12086 89
all 12087
imp 12088 89
imp 12089 89
imp 12084 12090
imp 12091 89
= 240 5844
imp 12093 89
all 12094
imp 12095 89
+ 5849 112
= 1363 12097
imp 12098 89
all 12099
imp 12100 89
imp 12101 89
imp 12096 12102
imp 12103 89
imp 12104 89
imp 12092 12105
imp 12106 89
imp 12107 89
imp 8056 12108
imp 12109 89
imp 12110 89
imp 10426 12111
imp 12112 89
imp 12113 89
imp 1264 12114
imp 12115 89
imp 12116 89
all 12117
imp 12118 89
imp 11313 89
imp 12092 12120
imp 12121 89
imp 12122 89
imp 11071 12123
imp 12124 89
imp 12125 89
imp 10426 12126
imp 12127 89
imp 12128 89
imp 1264 12129
imp 12130 89
imp 12131 89
all 12132
imp 12133 89
imp 12134 1671
imp 12135 89
imp 12136 89
imp 12119 12137
imp 12138 89
imp 12139 89
imp 12080 12140
imp 12141 89
imp 12142 89
imp 1534 12143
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
imp 12157 89
all 12158
imp 12159 89
imp 12160 89
= 1560 1702
= 1741 2220
imp 12163 89
all 12164
imp 12165 89
+ 2225 666
= 1345 12167
imp 12168 89
all 12169
imp 12170 89
imp 12171 89
imp 12166 12172
imp 12173 89
imp 12174 11533
imp 12175 89
imp 12176 89
imp 11722 12177
imp 12178 89
imp 12179 89
imp 4437 12180
imp 12181 89
imp 12182 89
imp 11481 12183
imp 12184 89
imp 12185 89
all 12186
imp 12187 89
= 1232 6393
imp 12189 89
all 12190
imp 12191 89
+ 6398 659
= 1379 12193
imp 12194 89
all 12195
imp 12196 89
imp 12197 89
imp 12192 12198
imp 12199 89
imp 12200 89
imp 11915 12201
imp 12202 89
imp 12203 89
imp 11532 12204
imp 12205 89
imp 12206 89
imp 4437 12207
imp 12208 89
imp 12209 89
imp 11481 12210
imp 12211 89
imp 12212 89
all 12213
imp 12214 89
imp 12215 89
imp 12188 12216
imp 12217 89
imp 12218 89
imp 12162 12219
imp 12220 89
imp 12221 89
imp 1040 12222
imp 12223 89
imp 12224 89
all 12225
imp 12226 89
imp 12227 89
all 12228
imp 12229 89
imp 12230 89
all 12231
imp 12232 89
imp 12233 89
all 12234
imp 12235 89
imp 12236 89
= 1560 1862
imp 1876 12216
imp 12239 89
imp 12240 89
imp 12238 12241
imp 12242 89
imp 12243 89
imp 1040 12244
imp 12245 89
imp 12246 89
all 12247
imp 12248 89
imp 12249 89
all 12250
imp 12251 89
imp 12252 89
all 12253
imp 12254 89
imp 12255 89
all 12256
imp 12257 89
imp 12258 89
= 1982 1922
= 11033 5685
imp 12261 89
all 12262
imp 12263 89
+ 5690 51
= 1975 12265
imp 12266 89
all 12267
imp 12268 89
imp 12269 89
imp 12264 12270
imp 12271 89
s 1963
+ 12273 1
= 12274 1711
imp 12275 89
all 12276
imp 12277 89
+ 1716 1963
= 1543 12279
imp 12280 89
all 12281
imp 12282 89
imp 12283 89
imp 12278 12284
imp 12285 89
= 706 1743
imp 12287 89
all 12288
imp 12289 89
+ 1748 127
= 1578 12291
imp 12292 89
all 12293
imp 12294 89
imp 12295 89
imp 12290 12296
imp 12297 89
imp 12298 89
imp 1798 12299
imp 12300 89
imp 12301 89
imp 12286 12302
imp 12303 89
imp 12304 89
imp 12272 12305
imp 12306 89
imp 12307 89
imp 8820 12308
imp 12309 89
imp 12310 89
all 12311
imp 12312 89
= 287 5685
imp 12314 89
all 12315
imp 12316 89
+ 5690 0
= 1975 12318
imp 12319 89
all 12320
imp 12321 89
imp 12322 89
imp 12317 12323
imp 12324 89
= 1365 1743
imp 12326 89
all 12327
imp 12328 89
+ 1748 1363
= 1578 12330
imp 12331 89
all 12332
imp 12333 89
imp 12334 89
imp 12329 12335
imp 12336 89
imp 12337 89
imp 7215 12338
imp 12339 89
imp 12340 89
imp 1724 12341
imp 12342 89
imp 12343 89
imp 12325 12344
imp 12345 89
imp 12346 89
imp 8820 12347
imp 12348 89
imp 12349 89
all 12350
imp 12351 89
imp 12352 89
imp 2064 12353
imp 12354 89
imp 12355 89
imp 2047 12356
imp 12357 89
imp 12358 89
imp 12313 12359
imp 12360 89
imp 12361 89
imp 1948 12362
imp 12363 89
imp 12364 89
imp 1941 12365
imp 12366 89
imp 12367 89
imp 12260 12368
imp 12369 89
imp 12370 89
imp 1918 12371
imp 12372 89
imp 12373 89
all 12374
imp 12375 89
imp 12376 89
all 12377
imp 12378 89
imp 12379 89
all 12380
imp 12381 89
imp 12382 89
all 12383
imp 12384 89
imp 12385 89
all 12386
imp 12387 89
imp 12388 89
all 12389
imp 12390 89
imp 12391 89
all 12392
imp 12393 89
imp 12394 89
all 12395
imp 12396 89
imp 12397 89
all 12398
imp 12399 89
imp 12400 89
= 1585 2181
= 1232 5844
imp 12403 89
all 12404
imp 12405 89
+ 5849 659
= 1363 12407
imp 12408 89
all 12409
imp 12410 89
imp 12411 89
imp 12406 12412
imp 12413 89
imp 1344 89
imp 12414 12415
imp 12416 89
imp 12417 89
imp 11083 12418
imp 12419 89
imp 12420 89
imp 4829 12421
imp 12422 89
imp 12423 89
imp 10753 12424
imp 12425 89
imp 12426 89
all 12427
imp 12428 89
imp 12429 2249
imp 12430 89
imp 12431 89
imp 1131 12432
imp 12433 89
imp 12434 89
imp 12402 12435
imp 12436 89
imp 12437 89
all 12438
imp 12439 89
imp 12440 89
all 12441
imp 12442 89
imp 12443 89
all 12444
imp 12445 89
imp 12446 89
= 1480 1169
= 11033 1726
imp 12449 89
all 12450
imp 12451 89
+ 1731 51
= 1560 12453
imp 12454 89
all 12455
imp 12456 89
imp 12457 89
imp 12452 12458
imp 12459 89
= 3905 1743
imp 12461 89
all 12462
imp 12463 89
+ 1748 1550
= 1578 12465
imp 12466 89
all 12467
imp 12468 89
imp 12469 89
imp 12464 12470
imp 12471 89
= 1741 5844
imp 12473 89
all 12474
imp 12475 89
+ 5849 666
= 1363 12477
imp 12478 89
all 12479
imp 12480 89
imp 12481 89
imp 12476 12482
imp 12483 89
imp 12484 89
imp 1771 12485
imp 12486 89
imp 12487 89
imp 12472 12488
imp 12489 89
imp 12490 89
imp 12460 12491
imp 12492 89
imp 12493 89
imp 1264 12494
imp 12495 89
imp 12496 89
all 12497
imp 12498 89
imp 12499 89
imp 2293 12500
imp 12501 89
imp 12502 89
imp 2276 12503
imp 12504 89
imp 12505 89
imp 12119 12506
imp 12507 89
imp 12508 89
imp 2275 12509
imp 12510 89
imp 12511 89
imp 12448 12512
imp 12513 89
imp 12514 89
all 12515
imp 12516 89
imp 12517 89
all 12518
imp 12519 89
imp 12520 89
all 12521
imp 12522 89
imp 12523 89
all 12524
imp 12525 89
imp 12526 89
all 12527
imp 12528 89
imp 12447 12529
imp 12401 12530
imp 12259 12531
imp 12237 12532
imp 12161 12533
imp 12079 12534
imp 12069 12535
imp 12059 12536
imp 12055 12537
imp 12538 89
imp 12051 12539
imp 12540 89
imp 12044 12541
imp 11990 12542
all 12543
= 128 127
imp 12545 89
all 12546
imp 12547 89
* 705 1363
s 12549
= 287 12550
imp 12551 89
all 12552
imp 12553 89
* 1 12550
+ 12555 0
= 1345 12556
imp 12557 89
all 12558
imp 12559 89
imp 12560 89
imp 12554 12561
imp 12562 89
* 705 866
s 12564
= 240 12565
imp 12566 89
all 12567
imp 12568 89
* 1 12565
+ 12570 112
= 1379 12571
imp 12572 89
all 12573
imp 12574 89
imp 12575 89
imp 12569 12576
imp 12577 89
* 705 666
s 12579
= 169 12580
imp 12581 89
all 12582
imp 12583 89
* 1 12580
+ 12585 17
= 833 12586
imp 12587 89
all 12588
imp 12589 89
imp 12590 89
imp 12584 12591
imp 12592 89
* 705 519
s 12594
= 7 12595
imp 12596 89
all 12597
imp 12598 89
* 1 12595
+ 12600 5
= 659 12601
imp 12602 89
all 12603
imp 12604 89
imp 12605 89
imp 12599 12606
imp 12607 89
imp 12608 89
imp 12593 12609
imp 12610 89
imp 12611 89
imp 12578 12612
imp 12613 89
imp 12614 89
imp 12563 12615
imp 12616 89
= 12047 1585
imp 12618 89
all 12619
imp 12620 89
= 287 1562
imp 12622 89
all 12623
imp 12624 89
+ 1567 0
= 1480 12626
imp 12627 89
all 12628
imp 12629 89
imp 12630 89
imp 12625 12631
imp 12632 89
= 1577 1596
imp 12634 89
all 12635
imp 12636 89
+ 1601 833
= 1413 12638
imp 12639 89
all 12640
imp 12641 89
imp 12642 89
imp 12637 12643
imp 12644 89
= 240 2220
imp 12646 89
all 12647
imp 12648 89
+ 2225 112
= 1345 12650
imp 12651 89
all 12652
imp 12653 89
imp 12654 89
imp 12649 12655
imp 12656 89
imp 12657 89
imp 12645 12658
imp 12659 89
imp 12660 89
imp 7445 12661
imp 12662 89
imp 12663 89
imp 12633 12664
imp 12665 89
imp 12666 89
imp 1707 12667
imp 12668 89
imp 12669 89
all 12670
imp 12671 89
imp 11915 89
imp 12645 12673
imp 12674 89
imp 12675 89
imp 11710 12676
imp 12677 89
imp 12678 89
imp 12633 12679
imp 12680 89
imp 12681 89
imp 1707 12682
imp 12683 89
imp 12684 89
all 12685
imp 12686 89
imp 12687 1671
imp 12688 89
imp 12689 89
imp 12672 12690
imp 12691 89
imp 12692 89
imp 1538 12693
imp 12694 89
imp 12695 89
imp 1534 12696
imp 12697 89
imp 12698 89
all 12699
imp 12700 89
imp 12701 89
all 12702
imp 12703 89
imp 12704 89
all 12705
imp 12706 89
imp 12707 89
all 12708
imp 12709 89
imp 12710 89
all 12711
imp 12712 89
imp 12713 89
= 1741 1758
imp 12715 89
all 12716
imp 12717 89
+ 1763 666
= 1406 12719
imp 12720 89
all 12721
imp 12722 89
imp 12723 89
imp 12718 12724
imp 12725 89
imp 12726 12120
imp 12727 89
imp 12728 89
imp 12298 12729
imp 12730 89
imp 12731 89
imp 10426 12732
imp 12733 89
imp 12734 89
imp 1264 12735
imp 12736 89
imp 12737 89
all 12738
imp 12739 89
imp 12414 89
imp 1771 12741
imp 12742 89
imp 12743 89
imp 11071 12744
imp 12745 89
imp 12746 89
imp 10426 12747
imp 12748 89
imp 12749 89
imp 1264 12750
imp 12751 89
imp 12752 89
all 12753
imp 12754 89
imp 12755 89
imp 12740 12756
imp 12757 89
imp 12758 89
imp 1703 12759
imp 12760 89
imp 12761 89
imp 1040 12762
imp 12763 89
imp 12764 89
all 12765
imp 12766 89
imp 12767 89
all 12768
imp 12769 89
imp 12770 89
all 12771
imp 12772 89
imp 12773 89
all 12774
imp 12775 89
imp 12776 89
imp 1876 12756
imp 12778 89
imp 12779 89
imp 1863 12780
imp 12781 89
imp 12782 89
imp 1040 12783
imp 12784 89
imp 12785 89
all 12786
imp 12787 89
imp 12788 89
all 12789
imp 12790 89
imp 12791 89
all 12792
imp 12793 89
imp 12794 89
all 12795
imp 12796 89
imp 12797 89
= 11033 1977
imp 12799 89
all 12800
imp 12801 89
+ 1983 51
= 1982 12803
imp 12804 89
all 12805
imp 12806 89
imp 12807 89
imp 12802 12808
imp 12809 89
= 1974 1545
imp 12811 89
all 12812
imp 12813 89
+ 1551 1406
= 1550 12815
imp 12816 89
all 12817
imp 12818 89
imp 12819 89
imp 12814 12820
imp 12821 89
imp 2206 89
imp 1636 12823
imp 12824 89
imp 12825 89
imp 12822 12826
imp 12827 89
imp 12828 89
imp 12810 12829
imp 12830 89
imp 12831 89
imp 9298 12832
imp 12833 89
imp 12834 89
all 12835
imp 12836 89
= 287 1977
imp 12838 89
all 12839
imp 12840 89
+ 1983 0
= 1982 12842
imp 12843 89
all 12844
imp 12845 89
imp 12846 89
imp 12841 12847
imp 12848 89
= 1365 1580
imp 12850 89
all 12851
imp 12852 89
+ 1586 1363
= 1585 12854
imp 12855 89
all 12856
imp 12857 89
imp 12858 89
imp 12853 12859
imp 12860 89
imp 12861 89
imp 6608 12862
imp 12863 89
imp 12864 89
imp 7509 12865
imp 12866 89
imp 12867 89
imp 12849 12868
imp 12869 89
imp 12870 89
imp 9298 12871
imp 12872 89
imp 12873 89
all 12874
imp 12875 89
imp 12876 89
imp 2064 12877
imp 12878 89
imp 12879 89
imp 2047 12880
imp 12881 89
imp 12882 89
imp 12837 12883
imp 12884 89
imp 12885 89
imp 1948 12886
imp 12887 89
imp 12888 89
imp 1941 12889
imp 12890 89
imp 12891 89
imp 1923 12892
imp 12893 89
imp 12894 89
imp 1918 12895
imp 12896 89
imp 12897 89
all 12898
imp 12899 89
imp 12900 89
all 12901
imp 12902 89
imp 12903 89
all 12904
imp 12905 89
imp 12906 89
all 12907
imp 12908 89
imp 12909 89
all 12910
imp 12911 89
imp 12912 89
all 12913
imp 12914 89
imp 12915 89
all 12916
imp 12917 89
imp 12918 89
all 12919
imp 12920 89
imp 12921 89
all 12922
imp 12923 89
imp 12924 89
= 1232 2220
imp 12926 89
all 12927
imp 12928 89
+ 2225 659
= 1345 12930
imp 12931 89
all 12932
imp 12933 89
imp 12934 89
imp 12929 12935
imp 12936 89
imp 7602 89
imp 12937 12938
imp 12939 89
imp 12940 89
imp 11722 12941
imp 12942 89
imp 12943 89
imp 4437 12944
imp 12945 89
imp 12946 89
imp 11481 12947
imp 12948 89
imp 12949 89
all 12950
imp 12951 89
imp 12952 2249
imp 12953 89
imp 12954 89
imp 1131 12955
imp 12956 89
imp 12957 89
imp 2182 12958
imp 12959 89
imp 12960 89
all 12961
imp 12962 89
imp 12963 89
all 12964
imp 12965 89
imp 12966 89
all 12967
imp 12968 89
imp 12969 89
= 11033 1562
imp 12971 89
all 12972
imp 12973 89
+ 1567 51
= 1480 12975
imp 12976 89
all 12977
imp 12978 89
imp 12979 89
imp 12974 12980
imp 12981 89
= 1709 1580
imp 12983 89
all 12984
imp 12985 89
+ 1586 866
= 1585 12987
imp 12988 89
all 12989
imp 12990 89
imp 12991 89
imp 12986 12992
imp 12993 89
imp 12174 89
imp 1648 12995
imp 12996 89
imp 12997 89
imp 12994 12998
imp 12999 89
imp 13000 89
imp 12982 13001
imp 13002 89
imp 13003 89
imp 1707 13004
imp 13005 89
imp 13006 89
all 13007
imp 13008 89
imp 13009 89
imp 2293 13010
imp 13011 89
imp 13012 89
imp 2276 13013
imp 13014 89
imp 13015 89
imp 12672 13016
imp 13017 89
imp 13018 89
imp 2275 13019
imp 13020 89
imp 13021 89
imp 2268 13022
imp 13023 89
imp 13024 89
all 13025
imp 13026 89
imp 13027 89
all 13028
imp 13029 89
imp 13030 89
all 13031
imp 13032 89
imp 13033 89
all 13034
imp 13035 89
imp 13036 89
all 13037
imp 13038 89
imp 12970 13039
imp 12925 13040
imp 12798 13041
imp 12777 13042
imp 12714 13043
imp 1527 13044
imp 1512 13045
imp 1492 13046
imp 1487 13047
imp 13048 89
imp 12621 13049
imp 13050 89
imp 12617 13051
imp 12548 13052
all 13053
all 13054
= 1240 519
imp 13056 89
all 13057
imp 13058 89
= 706 6458
imp 13060 89
all 13061
imp 13062 89
+ 6463 127
= 1406 13064
imp 13065 89
all 13066
imp 13067 89
imp 13068 89
imp 13063 13069
imp 13070 89
= 240 7679
imp 13072 89
all 13073
imp 13074 89
+ 7684 112
= 1363 13076
imp 13077 89
all 13078
imp 13079 89
imp 13080 89
imp 13075 13081
imp 13082 89
= 169 7694
imp 13084 89
all 13085
imp 13086 89
+ 7699 17
= 866 13088
imp 13089 89
all 13090
imp 13091 89
imp 13092 89
imp 13087 13093
imp 13094 89
* 707 659
s 13096
= 7 13097
imp 13098 89
all 13099
imp 13100 89
* 1 13097
+ 13102 5
= 666 13103
imp 13104 89
all 13105
imp 13106 89
imp 13107 89
imp 13101 13108
imp 13109 89
imp 13110 89
imp 13095 13111
imp 13112 89
imp 13113 89
imp 13083 13114
imp 13115 89
imp 13116 89
imp 13071 13117
imp 13118 89
= 1479 1560
imp 13120 89
all 13121
imp 13122 89
= 1577 1743
imp 13124 89
all 13125
imp 13126 89
+ 1748 833
= 1578 13128
imp 13129 89
all 13130
imp 13131 89
imp 13132 89
imp 13127 13133
imp 13134 89
= 240 1758
imp 13136 89
all 13137
imp 13138 89
+ 1763 112
= 1406 13140
imp 13141 89
all 13142
imp 13143 89
imp 13144 89
imp 13139 13145
imp 13146 89
imp 13147 89
imp 13135 13148
imp 13149 89
imp 13150 89
imp 6826 13151
imp 13152 89
imp 13153 89
imp 8659 13154
imp 13155 89
imp 13156 89
imp 1542 13157
imp 13158 89
imp 13159 89
all 13160
imp 13161 89
imp 13135 1772
imp 13163 89
imp 13164 89
imp 1798 13165
imp 13166 89
imp 13167 89
imp 8659 13168
imp 13169 89
imp 13170 89
imp 1542 13171
imp 13172 89
imp 13173 89
all 13174
imp 13175 89
imp 13176 1671
imp 13177 89
imp 13178 89
imp 13162 13179
imp 13180 89
imp 13181 89
imp 1538 13182
imp 13183 89
imp 13184 89
imp 1534 13185
imp 13186 89
imp 13187 89
all 13188
imp 13189 89
imp 13190 89
all 13191
imp 13192 89
imp 13193 89
all 13194
imp 13195 89
imp 13196 89
all 13197
imp 13198 89
imp 13199 89
all 13200
imp 13201 89
imp 13202 89
imp 2343 12673
imp 13204 89
imp 13205 89
imp 2206 13206
imp 13207 89
imp 13208 89
imp 2319 13209
imp 13210 89
imp 13211 89
imp 1707 13212
imp 13213 89
imp 13214 89
all 13215
imp 13216 89
imp 12937 89
imp 1648 13218
imp 13219 89
imp 13220 89
imp 11710 13221
imp 13222 89
imp 13223 89
imp 2319 13224
imp 13225 89
imp 13226 89
imp 1707 13227
imp 13228 89
imp 13229 89
all 13230
imp 13231 89
imp 13232 89
imp 13217 13233
imp 13234 89
imp 13235 89
imp 1703 13236
imp 13237 89
imp 13238 89
imp 1040 13239
imp 13240 89
imp 13241 89
all 13242
imp 13243 89
imp 13244 89
all 13245
imp 13246 89
imp 13247 89
all 13248
imp 13249 89
imp 13250 89
all 13251
imp 13252 89
imp 13253 89
imp 1876 13233
imp 13255 89
imp 13256 89
imp 1863 13257
imp 13258 89
imp 13259 89
imp 1040 13260
imp 13261 89
imp 13262 89
all 13263
imp 13264 89
imp 13265 89
all 13266
imp 13267 89
imp 13268 89
all 13269
imp 13270 89
imp 13271 89
all 13272
imp 13273 89
imp 13274 89
= 1955 5374
imp 13276 89
all 13277
imp 13278 89
+ 5379 1953
= 1956 13280
imp 13281 89
all 13282
imp 13283 89
imp 13284 89
imp 13279 13285
imp 13286 89
= 1974 5685
imp 13288 89
all 13289
imp 13290 89
+ 5690 1406
= 1975 13292
imp 13293 89
all 13294
imp 13295 89
imp 13296 89
imp 13291 13297
imp 13298 89
imp 1739 89
imp 7203 13300
imp 13301 89
imp 13302 89
imp 13299 13303
imp 13304 89
imp 13305 89
imp 13287 13306
imp 13307 89
imp 13308 89
imp 1952 13309
imp 13310 89
imp 13311 89
all 13312
imp 13313 89
= 1365 1726
imp 13315 89
all 13316
imp 13317 89
+ 1731 1363
= 1560 13319
imp 13320 89
all 13321
imp 13322 89
imp 13323 89
imp 13318 13324
imp 13325 89
imp 13326 89
imp 6894 13327
imp 13328 89
imp 13329 89
imp 6882 13330
imp 13331 89
imp 13332 89
imp 8512 13333
imp 13334 89
imp 13335 89
imp 1952 13336
imp 13337 89
imp 13338 89
all 13339
imp 13340 89
imp 13341 89
imp 2064 13342
imp 13343 89
imp 13344 89
imp 2047 13345
imp 13346 89
imp 13347 89
imp 13314 13348
imp 13349 89
imp 13350 89
imp 1948 13351
imp 13352 89
imp 13353 89
imp 1941 13354
imp 13355 89
imp 13356 89
imp 1923 13357
imp 13358 89
imp 13359 89
imp 1918 13360
imp 13361 89
imp 13362 89
all 13363
imp 13364 89
imp 13365 89
all 13366
imp 13367 89
imp 13368 89
all 13369
imp 13370 89
imp 13371 89
all 13372
imp 13373 89
imp 13374 89
all 13375
imp 13376 89
imp 13377 89
all 13378
imp 13379 89
imp 13380 89
all 13381
imp 13382 89
imp 13383 89
all 13384
imp 13385 89
imp 13386 89
all 13387
imp 13388 89
imp 13389 89
imp 6982 89
imp 1822 13391
imp 13392 89
imp 13393 89
imp 12298 13394
imp 13395 89
imp 13396 89
imp 7752 13397
imp 13398 89
imp 13399 89
imp 1264 13400
imp 13401 89
imp 13402 89
all 13403
imp 13404 89
imp 13405 2249
imp 13406 89
imp 13407 89
imp 1131 13408
imp 13409 89
imp 13410 89
imp 2182 13411
imp 13412 89
imp 13413 89
all 13414
imp 13415 89
imp 13416 89
all 13417
imp 13418 89
imp 13419 89
all 13420
imp 13421 89
imp 13422 89
= 2295 1711
imp 13424 89
all 13425
imp 13426 89
+ 1716 1380
= 1543 13428
imp 13429 89
all 13430
imp 13431 89
imp 13432 89
imp 13427 13433
imp 13434 89
imp 12726 89
imp 1810 13436
imp 13437 89
imp 13438 89
imp 8348 13439
imp 13440 89
imp 13441 89
imp 13435 13442
imp 13443 89
imp 13444 89
imp 1542 13445
imp 13446 89
imp 13447 89
all 13448
imp 13449 89
imp 13450 89
imp 2293 13451
imp 13452 89
imp 13453 89
imp 2276 13454
imp 13455 89
imp 13456 89
imp 13162 13457
imp 13458 89
imp 13459 89
imp 2275 13460
imp 13461 89
imp 13462 89
imp 2268 13463
imp 13464 89
imp 13465 89
all 13466
imp 13467 89
imp 13468 89
all 13469
imp 13470 89
imp 13471 89
all 13472
imp 13473 89
imp 13474 89
all 13475
imp 13476 89
imp 13477 89
all 13478
imp 13479 89
imp 13423 13480
imp 13390 13481
imp 13275 13482
imp 13254 13483
imp 13203 13484
imp 1527 13485
imp 1512 13486
imp 1492 13487
imp 1487 13488
imp 13489 89
imp 13123 13490
imp 13491 89
imp 13119 13492
imp 13059 13493
all 13494
all 13495
all 13496
spec 2406 1 2647
spec 13497 0 13498
spec 13055 1363 13499
spec 12544 1379 13500
spec 11986 866 13501
spec 92 1 2647
mp 92 13502 13503
mp 1405 13504 2647
mp 10699 2647 2647
intro 13506
intro 13507
mp 11381 13505 13508
intro 13509
dne 13510
subst 9298 10690 1379 10692 13511
intro 13512
mp 2407 2647 2647
intro 13514
intro 13515
mp 2409 2647 13516
intro 13517
dne 13518
mp 2407 13513 13519
intro 13520
mp 2409 2647 10584
intro 13522
dne 13523
mp 1405 13521 13524
intro 13525
mp 2410 13526 2647
mp 10689 2647 13527
intro 13528
gen 13529
mp 2412 2647 13530
intro 13531
dne 13532
mp 10685 2647 13533
intro 13534
gen 13535
mp 2415 2647 13536
intro 13537
dne 13538
mp 10681 2647 13539
intro 13540
gen 13541
mp 2418 2647 13542
intro 13543
dne 13544
mp 10677 2647 13545
intro 13546
gen 13547
mp 2421 2647 13548
intro 13549
dne 13550
mp 10673 2647 13551
intro 13552
gen 13553
mp 2424 2647 13554
intro 13555
dne 13556
mp 10669 2647 13557
intro 13558
gen 13559
mp 2427 2647 13560
intro 13561
dne 13562
mp 10665 2647 13563
intro 13564
gen 13565
mp 2430 2647 13566
intro 13567
dne 13568
mp 10661 2647 13569
intro 13570
gen 13571
mp 2433 2647 13572
intro 13573
dne 13574
mp 10657 2647 13575
intro 13576
gen 13577
mp 2436 2647 13578
intro 13579
dne 13580
intro 13581
gen 13582
gen 13583
gen 13584
gen 13585
mp 2446 10653 13586
intro 13587
spec 1327 1 2647
spec 1313 1 2647
intro 13590
gen 13591
mp 1316 13589 13592
gen 13593
mp 1329 13588 13594
intro 13595
= 7 168
imp 13597 89
all 13598
imp 13599 89
imp 13600 1313
all 13601
= 169 707
imp 13603 89
all 13604
imp 13605 89
imp 13606 1317
all 13607
all 13608
imp 13609 89
all 13610
imp 13611 89
imp 13612 89
all 13613
imp 13614 89
imp 13602 13615
imp 1327 13616
all 13617
imp 1867 1313
all 13619
= 169 0
imp 13621 89
all 13622
imp 13623 89
imp 13624 1317
all 13625
all 13626
imp 13627 89
all 13628
imp 13629 89
imp 13630 89
all 13631
imp 13632 89
imp 13620 13633
ind 1327
= 0 476
imp 13636 89
all 13637
imp 13638 89
imp 13639 89
imp 465 13640
imp 13641 89
imp 13642 1310
imp 13624 13643
all 13644
all 13645
imp 13646 89
all 13647
imp 13648 89
spec 13631 0 2647
* 168 0
s 13651
= 7 13652
imp 13653 89
all 13654
imp 13655 89
* 1 13652
+ 13657 5
= 0 13658
imp 13659 89
all 13660
imp 13661 89
imp 13662 89
imp 13656 13663
imp 13664 89
imp 13665 1310
imp 13624 13666
all 13667
all 13668
spec 13647 0 2647
= 169 17
imp 13671 89
all 13672
imp 13673 89
spec 181 5 2647
= 2 17
imp 13676 89
all 13677
imp 13678 89
= 240 0
imp 13680 89
all 13681
imp 13682 89
imp 97 1075
imp 13683 13684
= 706 17
imp 13686 89
all 13687
imp 13688 89
= 706 5
imp 13690 89
all 13691
imp 13692 89
imp 108 13693
imp 13689 13694
all 13695
spec 125 6 2647
spec 13696 0 13697
spec 13685 5 13698
mp 13624 13699 2647
spec 97 5 2647
mp 13679 13700 13701
mp 13674 13675 13702
intro 13703
dne 13704
intro 13705
intro 13706
gen 13707
gen 13708
mp 13669 13670 13709
intro 13710
mp 13649 13650 13711
intro 13712
intro 13713
mp 13634 13635 13714
imp 373 1313
spec 13716 1 2647
= 25 168
imp 13718 89
all 13719
imp 13720 89
imp 121 186
imp 883 13722
imp 108 1075
imp 354 13724
all 13725
spec 125 193 2647
spec 13726 5 13727
spec 13723 6 13728
mp 219 13729 2647
spec 102 5 2647
mp 13721 13730 13731
mp 13600 13717 13732
intro 13733
gen 13734
mp 1316 2647 13735
= 169 1231
imp 13737 89
all 13738
imp 13739 89
imp 13740 1317
all 13741
all 13742
imp 13743 89
all 13744
imp 13745 89
imp 13746 89
all 13747
imp 13748 89
= 169 1740
imp 13750 89
all 13751
imp 13752 89
imp 13753 1317
all 13754
all 13755
imp 13756 89
all 13757
imp 13758 89
imp 13759 89
all 13760
imp 13761 89
= 706 1133
imp 13763 89
all 13764
imp 13765 89
imp 13766 191
= 1225 127
imp 13768 89
all 13769
imp 13770 89
= 1149 1379
= 946 1363
imp 13773 89
all 13774
imp 13775 89
= 169 1363
imp 13777 89
all 13778
imp 13779 89
imp 1542 89
imp 13780 13781
imp 13782 89
imp 13783 89
imp 13776 13784
imp 13785 89
imp 13786 89
imp 1252 13787
imp 13788 89
imp 13789 89
imp 1131 13790
imp 13791 89
imp 13792 89
imp 1124 13793
imp 13794 89
imp 13795 89
imp 1114 13796
imp 13797 89
imp 13798 89
imp 13772 13799
imp 13800 89
imp 13801 89
all 13802
imp 13803 89
imp 13804 89
all 13805
imp 13806 89
imp 13807 89
all 13808
imp 13809 89
imp 13810 89
all 13811
imp 13812 89
imp 13813 89
all 13814
imp 13815 89
imp 13816 89
all 13817
imp 13818 89
imp 13819 89
all 13820
imp 13821 89
imp 13771 13822
imp 13823 89
imp 13767 13824
imp 13825 89
imp 13826 89
all 13827
= 240 239
imp 13829 89
all 13830
imp 13831 89
= 7 705
imp 13833 89
all 13834
imp 13835 89
imp 13836 1313
spec 13837 17 2647
spec 92 168 2647
mp 13832 13838 13839
= 169 1576
imp 13841 89
all 13842
imp 13843 89
imp 13844 1317
all 13845
all 13846
imp 13847 89
all 13848
imp 13849 89
imp 13850 89
all 13851
imp 13852 89
* 1231 5
s 13854
= 240 13855
imp 13856 89
all 13857
imp 13858 89
* 1 13855
+ 13860 112
= 17 13861
imp 13862 89
all 13863
imp 13864 89
imp 13865 89
imp 13859 13866
imp 13867 89
= 169 833
imp 13869 89
all 13870
imp 13871 89
imp 675 483
imp 13872 13873
all 13874
all 13875
imp 13876 89
imp 13868 13877
imp 13878 89
imp 13879 89
all 13880
imp 13881 89
imp 13882 89
all 13883
* 1740 5
s 13885
= 240 13886
imp 13887 89
all 13888
imp 13889 89
* 1 13886
+ 13891 112
= 17 13892
imp 13893 89
all 13894
imp 13895 89
imp 13896 89
imp 13890 13897
imp 13898 89
imp 1260 843
all 13900
all 13901
imp 13902 89
imp 13899 13903
imp 13904 89
imp 13905 89
all 13906
imp 13907 89
imp 13908 89
all 13909
imp 13910 89
imp 875 483
imp 826 13912
all 13913
all 13914
imp 13915 89
imp 822 13916
imp 13917 89
imp 13918 89
all 13919
imp 13920 89
imp 13921 89
all 13922
imp 13923 89
all 13924
= 1379 835
imp 13926 89
all 13927
imp 13928 89
imp 13929 89
imp 832 13930
imp 13931 89
imp 13932 483
imp 826 13933
all 13934
all 13935
imp 13936 89
imp 822 13937
imp 13938 89
imp 13939 89
all 13940
imp 13941 89
imp 13942 89
all 13943
imp 13944 89
all 13945
all 13946
spec 858 17 2647
spec 13947 5 13948
spec 13925 112 13949
spec 13911 1 13950
= 169 1708
imp 13952 89
all 13953
imp 13954 89
imp 13955 1317
all 13956
all 13957
imp 13958 89
all 13959
imp 13960 89
imp 13961 89
all 13962
imp 13963 89
= 169 1380
imp 13965 89
all 13966
imp 13967 89
imp 13968 1317
all 13969
all 13970
imp 13971 89
all 13972
imp 13973 89
imp 13974 89
all 13975
imp 13976 89
= 519 476
imp 13978 89
all 13979
imp 13980 89
imp 13981 89
imp 465 13982
imp 13983 89
imp 13984 1310
imp 13955 13985
all 13986
all 13987
imp 13988 89
all 13989
imp 13990 89
spec 13975 5 2647
spec 13989 1 2647
= 5 666
imp 13994 89
= 240 866
imp 13996 89
all 13997
imp 13998 89
* 239 666
s 14000
= 7 14001
imp 14002 89
all 14003
imp 14004 89
* 1 14001
+ 14006 5
= 833 14007
imp 14008 89
all 14009
imp 14010 89
imp 14011 89
imp 14005 14012
imp 14013 89
= 240 1133
imp 14015 89
all 14016
imp 14017 89
imp 14018 191
= 1225 112
imp 14020 89
all 14021
imp 14022 89
= 1149 866
= 946 1379
imp 14025 89
all 14026
imp 14027 89
= 169 1379
imp 14029 89
all 14030
imp 14031 89
imp 1707 89
imp 14032 14033
imp 14034 89
imp 14035 89
imp 14028 14036
imp 14037 89
imp 14038 89
imp 1252 14039
imp 14040 89
imp 14041 89
imp 1131 14042
imp 14043 89
imp 14044 89
imp 1124 14045
imp 14046 89
imp 14047 89
imp 1114 14048
imp 14049 89
imp 14050 89
imp 14024 14051
imp 14052 89
imp 14053 89
all 14054
imp 14055 89
imp 14056 89
all 14057
imp 14058 89
imp 14059 89
all 14060
imp 14061 89
imp 14062 89
all 14063
imp 14064 89
imp 14065 89
all 14066
imp 14067 89
imp 14068 89
all 14069
imp 14070 89
imp 14071 89
all 14072
imp 14073 89
imp 14023 14074
imp 14075 89
imp 14019 14076
imp 14077 89
imp 14014 14078
imp 13999 14079
imp 875 1310
imp 14032 14081
all 14082
spec 14083 5 2647
spec 14080 1 14084
mp 13872 14085 2647
= 7 532
imp 14087 89
all 14088
imp 14089 89
+ 11417 5
= 659 14091
imp 14092 89
all 14093
imp 14094 89
imp 14095 89
imp 14090 14096
imp 14097 89
imp 875 14098
imp 14032 14099
all 14100
all 14101
= 7 11387
imp 14103 89
all 14104
imp 14105 89
+ 11392 5
= 1379 14107
imp 14108 89
all 14109
imp 14110 89
imp 14111 89
imp 14106 14112
imp 14113 89
imp 14114 675
imp 13780 14115
all 14116
all 14117
imp 768 14014
imp 13999 14119
imp 14118 14120
= 169 1345
imp 14122 89
all 14123
imp 14124 89
* 168 1379
s 14126
= 7 14127
imp 14128 89
all 14129
imp 14130 89
* 1 14127
+ 14132 5
= 1363 14133
imp 14134 89
all 14135
imp 14136 89
imp 14137 89
imp 14131 14138
imp 14139 89
imp 14140 842
imp 14125 14141
all 14142
all 14143
imp 14098 875
imp 14032 14145
imp 14144 14146
all 14147
* 168 1363
s 14149
= 7 14150
imp 14151 89
all 14152
imp 14153 89
* 1 14150
+ 14155 5
= 1345 14156
imp 14157 89
all 14158
imp 14159 89
imp 14160 89
imp 14154 14161
imp 14162 89
imp 14163 875
imp 658 14164
all 14165
all 14166
imp 675 14114
imp 883 14168
imp 14167 14169
all 14170
all 14171
* 168 1345
s 14173
= 7 14174
imp 14175 89
all 14176
imp 14177 89
* 1 14174
+ 14179 5
= 1406 14180
imp 14181 89
all 14182
imp 14183 89
imp 14184 89
imp 14178 14185
imp 14186 89
= 1379 668
imp 14188 89
all 14189
imp 14190 89
imp 14191 89
imp 665 14192
imp 14193 89
imp 14187 14194
imp 658 14195
all 14196
all 14197
= 833 787
imp 14199 89
all 14200
imp 14201 89
imp 14202 89
imp 785 14203
imp 14204 89
imp 14205 14140
imp 883 14206
imp 14198 14207
all 14208
all 14209
all 14210
* 168 1406
s 14212
= 7 14213
imp 14214 89
all 14215
imp 14216 89
* 1 14213
+ 14218 5
= 1413 14219
imp 14220 89
all 14221
imp 14222 89
imp 14223 89
imp 14217 14224
imp 14225 89
imp 14226 675
imp 658 14227
all 14228
all 14229
imp 890 14163
imp 883 14231
imp 14230 14232
all 14233
all 14234
all 14235
all 14236
= 1578 868
imp 14238 89
all 14239
imp 14240 89
imp 14241 89
imp 865 14242
imp 14243 89
imp 14244 675
imp 658 14245
all 14246
all 14247
= 1406 668
imp 14249 89
all 14250
imp 14251 89
imp 14252 89
imp 665 14253
imp 14254 89
imp 890 14255
imp 883 14256
imp 14248 14257
all 14258
all 14259
all 14260
all 14261
all 14262
spec 899 659 2647
spec 14263 519 14264
spec 14237 112 14265
spec 14211 17 14266
spec 14172 666 14267
spec 14148 5 14268
spec 14121 1 14269
mp 14102 14270 2647
mp 13872 14271 2647
mp 483 14272 2647
mp 675 14086 14273
intro 14274
= 25 833
imp 14276 89
all 14277
imp 14278 89
imp 1515 1075
imp 121 14280
spec 210 5 2647
spec 14281 666 14282
= 240 6
imp 14284 89
all 14285
imp 14286 89
imp 14287 121
spec 268 5 2647
spec 14288 666 14289
mp 13844 14290 2647
mp 14279 14283 14291
mp 13995 14292 2647
mp 13872 14275 14293
mp 1310 2647 14294
intro 14295
= 7 1133
imp 14297 89
all 14298
imp 14299 89
imp 14300 1092
= 1225 5
imp 14302 89
all 14303
imp 14304 89
= 1149 666
= 833 1237
imp 1236 14307
= 833 1247
imp 1244 14309
imp 14310 89
imp 14308 14311
imp 14312 89
= 946 833
imp 14314 89
all 14315
imp 14316 89
imp 11481 89
imp 13872 14318
imp 14319 89
imp 14320 89
imp 14317 14321
imp 14322 89
imp 14323 89
imp 14313 14324
imp 14325 89
imp 14326 89
imp 1131 14327
imp 14328 89
imp 14329 89
imp 1124 14330
imp 14331 89
imp 14332 89
imp 1114 14333
imp 14334 89
imp 14335 89
imp 14306 14336
imp 14337 89
imp 14338 89
all 14339
imp 14340 89
imp 14341 89
all 14342
imp 14343 89
imp 14344 89
all 14345
imp 14346 89
imp 14347 89
all 14348
imp 14349 89
imp 14350 89
all 14351
imp 14352 89
imp 14353 89
all 14354
imp 14355 89
imp 14356 89
all 14357
imp 14358 89
imp 14305 14359
imp 14360 89
imp 14301 14361
imp 14362 89
= 1 17
refl 5
law 14365
subst 14364 5 666 2647 14366
= 1709 1133
imp 14368 89
all 14369
imp 14370 89
imp 14371 191
= 1225 866
imp 14373 89
all 14374
imp 14375 89
= 1149 1578
= 946 1585
imp 14378 89
all 14379
imp 14380 89
= 169 1585
imp 14382 89
all 14383
imp 14384 89
imp 8486 89
imp 14385 14386
imp 14387 89
imp 14388 89
imp 14381 14389
imp 14390 89
imp 14391 89
imp 1252 14392
imp 14393 89
imp 14394 89
imp 1131 14395
imp 14396 89
imp 14397 89
imp 1124 14398
imp 14399 89
imp 14400 89
imp 1114 14401
imp 14402 89
imp 14403 89
imp 14377 14404
imp 14405 89
imp 14406 89
all 14407
imp 14408 89
imp 14409 89
all 14410
imp 14411 89
imp 14412 89
all 14413
imp 14414 89
imp 14415 89
all 14416
imp 14417 89
imp 14418 89
all 14419
imp 14420 89
imp 14421 89
all 14422
imp 14423 89
imp 14424 89
all 14425
imp 14426 89
imp 14376 14427
imp 14428 89
imp 14372 14429
imp 14430 89
* 1576 112
s 14432
= 7 14433
imp 14434 89
all 14435
imp 14436 89
* 1 14433
+ 14438 5
= 127 14439
imp 14440 89
all 14441
imp 14442 89
imp 14443 89
imp 14437 14444
imp 14445 89
= 946 14433
imp 14447 89
all 14448
imp 14449 89
+ 14438 519
= 127 14451
imp 14452 89
all 14453
imp 14454 89
imp 14455 89
imp 14450 14456
imp 14457 89
* 1708 127
s 14459
= 1232 14460
imp 14461 89
all 14462
imp 14463 89
* 1 14460
+ 14465 659
= 519 14466
imp 14467 89
all 14468
imp 14469 89
imp 14470 89
imp 14464 14471
imp 14472 89
= 7 14460
imp 14474 89
all 14475
imp 14476 89
+ 14465 5
= 519 14478
imp 14479 89
all 14480
imp 14481 89
imp 14482 89
imp 14477 14483
imp 14484 89
imp 14485 2788
imp 14473 14486
* 1380 519
s 14488
= 169 14489
imp 14490 89
all 14491
imp 14492 89
* 1 14489
+ 14494 17
= 659 14495
imp 14496 89
all 14497
imp 14498 89
imp 14499 89
imp 14493 14500
imp 14501 89
= 7 14489
imp 14503 89
all 14504
imp 14505 89
+ 14494 5
= 659 14507
imp 14508 89
all 14509
imp 14510 89
imp 14511 89
imp 14506 14512
imp 14513 89
imp 14514 104
imp 14502 14515
all 14516
= 7 12022
imp 14518 89
all 14519
imp 14520 89
+ 12027 5
= 666 14522
imp 14523 89
all 14524
imp 14525 89
imp 14526 89
imp 14521 14527
imp 14528 89
imp 14529 104
imp 12035 14530
all 14531
all 14532
= 833 609
imp 14534 89
all 14535
imp 14536 89
imp 14537 89
imp 607 14538
imp 14539 89
= 833 761
imp 14541 89
all 14542
imp 14543 89
imp 14544 89
imp 760 14545
imp 14546 89
imp 14547 104
imp 14540 14548
all 14549
all 14550
all 14551
spec 774 112 2647
spec 14552 17 14553
spec 14533 666 14554
spec 14517 127 14555
spec 14487 1 14556
mp 14458 14557 2647
= 169 572
imp 14559 89
all 14560
imp 14561 89
+ 1370 17
= 519 14563
imp 14564 89
all 14565
imp 14566 89
imp 14567 89
imp 14562 14568
imp 14569 89
subst 14570 5 666 2647 2647
mp 14446 14558 14571
subst 14431 127 1 14572 2647
subst 14363 666 5 14367 14573
mp 1310 2647 14574
intro 14575
mp 13995 14296 14576
intro 14577
dne 14578
intro 14579
intro 14580
gen 14581
gen 14582
mp 13847 13993 14583
intro 14584
mp 13991 13992 14585
intro 14586
intro 14587
mp 13876 2647 2647
intro 14589
intro 14590
mp 13878 2647 14591
intro 14592
dne 14593
mp 13876 14588 14594
intro 14595
mp 13868 2647 2647
intro 14597
intro 14598
mp 13878 2647 14599
intro 14600
dne 14601
mp 13868 14596 14602
intro 14603
mp 13879 14604 2647
mp 13977 2647 14605
intro 14606
gen 14607
mp 13881 2647 14608
intro 14609
dne 14610
mp 13964 2647 14611
intro 14612
gen 14613
mp 13884 13951 14614
intro 14615
dne 14616
mp 13853 2647 14617
intro 14618
gen 14619
mp 13828 13840 14620
intro 14621
dne 14622
mp 13762 2647 14623
intro 14624
gen 14625
mp 1322 2647 14626
intro 14627
dne 14628
mp 13749 2647 14629
intro 14630
gen 14631
mp 1325 13736 14632
intro 14633
dne 14634
intro 14635
intro 14636
gen 14637
mp 13618 13715 14638
mp 1328 13596 14639
intro 14640
imp 14300 89
spec 225 1 2647
spec 224 1133 14643
mp 14642 14644 2647
imp 14078 89
all 14646
imp 14647 89
= 7 1104
imp 14649 89
all 14650
imp 14651 89
+ 1699 1
= 14653 17
imp 14654 89
imp 14652 14655
imp 14656 89
imp 14657 89
all 14658
imp 14659 89
imp 14660 89
all 14661
= 287 1104
imp 14663 89
all 14664
imp 14665 89
spec 404 1 2647
spec 403 1104 14667
+ 51 51
= 14669 1104
spec 14664 51 2647
= 1 1104
= 1 14669
= 14669 1
+ 51 0
s 14675
= 14676 193
add0 51
law 14678
refl 14676
law 14680
subst 14677 14675 51 14679 14681
addS 51 0
law 14683
subst 14674 14676 1104 14682 14684
refl 14669
law 14686
subst 14673 14669 1104 14685 14687
refl 1104
law 14689
subst 14672 1104 14669 14688 14690
mp 14670 14671 14691
intro 14692
mp 14666 14668 14693
imp 13828 89
= 946 1133
imp 14696 89
all 14697
imp 14698 89
imp 14699 191
= 1225 519
imp 14701 89
all 14702
imp 14703 89
= 1149 1363
= 946 1345
imp 14706 89
all 14707
imp 14708 89
imp 8324 89
imp 14125 14710
imp 14711 89
imp 14712 89
imp 14709 14713
imp 14714 89
imp 14715 89
imp 1252 14716
imp 14717 89
imp 14718 89
imp 1131 14719
imp 14720 89
imp 14721 89
imp 1124 14722
imp 14723 89
imp 14724 89
imp 1114 14725
imp 14726 89
imp 14727 89
imp 14705 14728
imp 14729 89
imp 14730 89
all 14731
imp 14732 89
imp 14733 89
all 14734
imp 14735 89
imp 14736 89
all 14737
imp 14738 89
imp 14739 89
all 14740
imp 14741 89
imp 14742 89
all 14743
imp 14744 89
imp 14745 89
all 14746
imp 14747 89
imp 14748 89
all 14749
imp 14750 89
imp 14704 14751
imp 14752 89
imp 14700 14753
imp 14754 89
imp 14755 89
all 14756
imp 14757 89
= 14653 112
imp 14759 89
imp 14652 14760
imp 14761 89
imp 14762 89
all 14763
imp 14764 89
imp 14765 89
all 14766
= 392 127
imp 14768 89
imp 391 14769
imp 14770 89
imp 14771 89
all 14772
imp 14773 89
imp 14774 89
all 14775
imp 14776 89
imp 362 14777
spec 404 5 2647
spec 14778 1104 14779
mp 14666 14780 14693
= 1232 1133
imp 14782 89
all 14783
imp 14784 89
imp 14785 191
= 1225 659
imp 14787 89
all 14788
imp 14789 89
= 1149 1345
= 946 1406
imp 14792 89
all 14793
imp 14794 89
= 169 1406
imp 14796 89
all 14797
imp 14798 89
imp 8820 89
imp 14799 14800
imp 14801 89
imp 14802 89
imp 14795 14803
imp 14804 89
imp 14805 89
imp 1252 14806
imp 14807 89
imp 14808 89
imp 1131 14809
imp 14810 89
imp 14811 89
imp 1124 14812
imp 14813 89
imp 14814 89
imp 1114 14815
imp 14816 89
imp 14817 89
imp 14791 14818
imp 14819 89
imp 14820 89
all 14821
imp 14822 89
imp 14823 89
all 14824
imp 14825 89
imp 14826 89
all 14827
imp 14828 89
imp 14829 89
all 14830
imp 14831 89
imp 14832 89
all 14833
imp 14834 89
imp 14835 89
all 14836
imp 14837 89
imp 14838 89
all 14839
imp 14840 89
imp 14790 14841
imp 14842 89
imp 14786 14843
imp 14844 89
imp 14845 89
all 14846
imp 14847 89
= 1741 1133
imp 14849 89
all 14850
imp 14851 89
imp 14852 191
= 1225 666
imp 14854 89
all 14855
imp 14856 89
= 1149 1406
= 946 1413
imp 14859 89
all 14860
imp 14861 89
= 169 1413
imp 14863 89
all 14864
imp 14865 89
imp 9298 89
imp 14866 14867
imp 14868 89
imp 14869 89
imp 14862 14870
imp 14871 89
imp 14872 89
imp 1252 14873
imp 14874 89
imp 14875 89
imp 1131 14876
imp 14877 89
imp 14878 89
imp 1124 14879
imp 14880 89
imp 14881 89
imp 1114 14882
imp 14883 89
imp 14884 89
imp 14858 14885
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
imp 14899 89
all 14900
imp 14901 89
imp 14902 89
all 14903
imp 14904 89
imp 14905 89
all 14906
imp 14907 89
imp 14857 14908
imp 14909 89
imp 14853 14910
imp 14911 89
imp 14912 89
all 14913
imp 14914 89
imp 1500 89
all 14916
imp 14917 89
imp 14918 89
all 14919
spec 1213 5 2647
= 1577 1133
imp 14922 89
all 14923
imp 14924 89
imp 14925 191
= 1225 833
imp 14927 89
all 14928
imp 14929 89
= 1149 1413
= 946 1578
imp 14932 89
all 14933
imp 14934 89
= 169 1578
imp 14936 89
all 14937
imp 14938 89
imp 1952 89
imp 14939 14940
imp 14941 89
imp 14942 89
imp 14935 14943
imp 14944 89
imp 14945 89
imp 1252 14946
imp 14947 89
imp 14948 89
imp 1131 14949
imp 14950 89
imp 14951 89
imp 1124 14952
imp 14953 89
imp 14954 89
imp 1114 14955
imp 14956 89
imp 14957 89
imp 14931 14958
imp 14959 89
imp 14960 89
all 14961
imp 14962 89
imp 14963 89
all 14964
imp 14965 89
imp 14966 89
all 14967
imp 14968 89
imp 14969 89
all 14970
imp 14971 89
imp 14972 89
all 14973
imp 14974 89
imp 14975 89
all 14976
imp 14977 89
imp 14978 89
all 14979
imp 14980 89
imp 14930 14981
imp 14982 89
imp 14926 14983
imp 14984 89
imp 14985 89
all 14986
imp 14987 89
imp 14431 89
all 14989
imp 14990 89
= 1741 519
imp 14992 89
all 14993
imp 14994 89
+ 958 659
= 1 14996
imp 14995 14997
= 1240 666
imp 14999 89
all 15000
imp 15001 89
+ 2520 127
= 1 15003
imp 15002 15004
imp 15005 89
imp 14998 15006
imp 15007 89
imp 15008 89
all 15009
= 1577 17
imp 15011 89
all 15012
imp 15013 89
+ 233 666
= 1 15015
imp 15014 15016
+ 2660 5
= 1 15018
imp 14279 15019
imp 15020 89
imp 15017 15021
imp 15022 89
imp 15023 89
all 15024
imp 15025 89
spec 1218 519 2647
spec 15026 112 15027
= 1381 1133
imp 15029 89
all 15030
imp 15031 89
imp 15032 191
= 1225 1379
imp 15034 89
all 15035
imp 15036 89
= 1149 1585
= 946 1560
imp 15039 89
all 15040
imp 15041 89
= 169 1560
imp 15043 89
all 15044
imp 15045 89
imp 8980 89
imp 15046 15047
imp 15048 89
imp 15049 89
imp 15042 15050
imp 15051 89
imp 15052 89
imp 1252 15053
imp 15054 89
imp 15055 89
imp 1131 15056
imp 15057 89
imp 15058 89
imp 1124 15059
imp 15060 89
imp 15061 89
imp 1114 15062
imp 15063 89
imp 15064 89
imp 15038 15065
imp 15066 89
imp 15067 89
all 15068
imp 15069 89
imp 15070 89
all 15071
imp 15072 89
imp 15073 89
all 15074
imp 15075 89
imp 15076 89
all 15077
imp 15078 89
imp 15079 89
all 15080
imp 15081 89
imp 15082 89
all 15083
imp 15084 89
imp 15085 89
all 15086
imp 15087 89
imp 15037 15088
imp 15089 89
imp 15033 15090
imp 15091 89
imp 15092 89
all 15093
imp 15094 89
spec 15093 1 2647
mp 14371 2647 2647
intro 15097
dne 15098
intro 15099
mp 14372 2647 15100
+ 1406 1133
= 15102 1413
= 1110 1406
imp 15104 89
imp 1108 15105
imp 15106 89
imp 2813 14946
imp 15108 89
imp 15109 89
imp 1131 15110
imp 15111 89
imp 15112 89
imp 1124 15113
imp 15114 89
imp 15115 89
imp 15107 15116
imp 15117 89
imp 15118 89
imp 15103 15119
imp 15120 89
imp 15121 89
all 15122
imp 15123 89
imp 15124 89
all 15125
imp 15126 89
imp 15127 89
all 15128
imp 15129 89
imp 15130 89
all 15131
imp 15132 89
imp 15133 89
all 15134
imp 15135 89
imp 15136 89
all 15137
imp 15138 89
spec 14425 666 2647
+ 1345 1133
= 15141 1406
* 1104 1363
+ 15143 112
= 15144 1345
imp 15145 89
imp 1108 15146
imp 15147 89
= 1120 1363
imp 15149 89
imp 1118 15150
imp 15151 89
= 1347 519
imp 15153 89
all 15154
imp 15155 89
+ 958 1363
= 519 15157
imp 15156 15158
= 1240 1345
imp 15160 89
all 15161
imp 15162 89
* 1363 1363
+ 15164 1363
+ 15165 127
= 519 15166
imp 15163 15167
imp 15168 89
imp 15159 15169
imp 15170 89
imp 15171 14873
imp 15172 89
imp 15173 89
imp 1131 15174
imp 15175 89
imp 15176 89
imp 15152 15177
imp 15178 89
imp 15179 89
imp 15148 15180
imp 15181 89
imp 15182 89
imp 15142 15183
imp 15184 89
imp 15185 89
all 15186
imp 15187 89
imp 15188 89
all 15189
imp 15190 89
imp 15191 89
all 15192
imp 15193 89
imp 15194 89
all 15195
imp 15196 89
imp 15197 89
all 15198
imp 15199 89
spec 15137 659 2647
+ 1363 1133
= 15202 1345
* 1104 1379
+ 15204 112
= 15205 1363
imp 15206 89
imp 1108 15207
imp 15208 89
* 1104 833
+ 15210 17
= 15211 1379
imp 15212 89
imp 1118 15213
imp 15214 89
= 833 1082
imp 186 15216
= 833 1086
imp 204 15218
imp 15219 89
imp 15217 15220
imp 15221 89
= 1365 866
imp 15223 89
all 15224
imp 15225 89
+ 1911 1379
= 127 15227
imp 15226 15228
= 9657 1363
imp 15230 89
all 15231
imp 15232 89
* 1379 1379
+ 15234 1379
+ 15235 833
= 127 15236
imp 15233 15237
imp 15238 89
imp 15229 15239
imp 15240 89
= 1709 1406
imp 15242 89
all 15243
imp 15244 89
imp 15245 14803
imp 15246 89
imp 15247 89
imp 15241 15248
imp 15249 89
imp 15250 89
imp 15222 15251
imp 15252 89
imp 15253 89
imp 15215 15254
imp 15255 89
imp 15256 89
imp 15209 15257
imp 15258 89
imp 15259 89
imp 15203 15260
imp 15261 89
imp 15262 89
all 15263
imp 15264 89
imp 15265 89
all 15266
imp 15267 89
imp 15268 89
all 15269
imp 15270 89
imp 15271 89
all 15272
imp 15273 89
spec 15198 127 2647
+ 1379 1133
= 15276 1363
= 1709 1104
imp 15278 89
all 15279
imp 15280 89
* 1104 866
+ 15282 833
= 15283 1379
imp 15284 89
imp 15281 15285
imp 15286 89
* 1104 666
+ 15288 17
= 15289 866
imp 15290 89
imp 1118 15291
imp 15292 89
= 666 1082
imp 186 15294
= 666 1086
imp 204 15296
imp 15297 89
imp 15295 15298
imp 15299 89
= 1381 833
imp 15301 89
all 15302
imp 15303 89
+ 1902 866
= 112 15305
imp 15304 15306
= 1906 1379
imp 15308 89
all 15309
imp 15310 89
* 866 866
+ 15312 866
+ 15313 666
= 112 15314
imp 15311 15315
imp 15316 89
imp 15307 15317
imp 15318 89
= 1577 1345
imp 15320 89
all 15321
imp 15322 89
imp 15323 14713
imp 15324 89
imp 15325 89
imp 15319 15326
imp 15327 89
imp 15328 89
imp 15300 15329
imp 15330 89
imp 15331 89
imp 15293 15332
imp 15333 89
imp 15334 89
imp 15287 15335
imp 15336 89
imp 15337 89
imp 15277 15338
imp 15339 89
imp 15340 89
all 15341
imp 15342 89
imp 15343 89
all 15344
imp 15345 89
imp 15346 89
all 15347
imp 15348 89
spec 15272 519 2647
+ 866 1133
= 15351 1379
= 1577 1104
imp 15353 89
all 15354
imp 15355 89
+ 15210 666
= 15357 866
imp 15358 89
imp 15356 15359
imp 15360 89
= 1232 1104
imp 15362 89
all 15363
imp 15364 89
+ 1919 519
= 15366 833
imp 15367 89
imp 15365 15368
imp 15369 89
= 659 1082
imp 186 15371
= 659 1086
imp 204 15373
imp 15374 89
imp 15372 15375
imp 15376 89
= 1709 666
imp 15378 89
all 15379
imp 15380 89
+ 2519 833
= 17 15382
imp 15381 15383
= 2655 866
imp 15385 89
all 15386
imp 15387 89
+ 1912 659
= 17 15389
imp 15388 15390
imp 15391 89
imp 15384 15392
imp 15393 89
= 1741 1363
imp 15395 89
all 15396
imp 15397 89
imp 15398 13784
imp 15399 89
imp 15400 89
imp 15394 15401
imp 15402 89
imp 15403 89
imp 15377 15404
imp 15405 89
imp 15406 89
imp 15370 15407
imp 15408 89
imp 15409 89
imp 15361 15410
imp 15411 89
imp 15412 89
imp 15352 15413
imp 15414 89
imp 15415 89
all 15416
imp 15417 89
imp 15418 89
all 15419
imp 15420 89
spec 15347 112 2647
+ 833 1133
= 15423 866
= 1741 1104
imp 15425 89
all 15426
imp 15427 89
+ 15288 659
= 15429 833
imp 15430 89
imp 15428 15431
imp 15432 89
= 946 1104
imp 15434 89
all 15435
imp 15436 89
+ 1109 127
= 15438 666
imp 15439 89
imp 15437 15440
imp 15441 89
+ 1081 112
= 519 15443
imp 13693 15444
+ 1021 1
= 519 15446
imp 518 15447
imp 15448 89
imp 15445 15449
imp 15450 89
= 1577 659
imp 15452 89
all 15453
imp 15454 89
+ 1245 666
= 5 15456
imp 15455 15457
= 2514 833
imp 15459 89
all 15460
imp 15461 89
+ 2660 519
= 5 15463
imp 15462 15464
imp 15465 89
imp 15458 15466
imp 15467 89
= 1232 1379
imp 15469 89
all 15470
imp 15471 89
= 706 1379
imp 15473 89
all 15474
imp 15475 89
imp 15476 14033
imp 15477 89
imp 15478 89
imp 15472 15479
imp 15480 89
imp 15481 89
imp 15468 15482
imp 15483 89
imp 15484 89
imp 15451 15485
imp 15486 89
imp 15487 89
imp 15442 15488
imp 15489 89
imp 15490 89
imp 15433 15491
imp 15492 89
imp 15493 89
imp 15424 15494
imp 15495 89
imp 15496 89
all 15497
imp 15498 89
spec 15419 17 2647
= 1134 833
= 15366 666
imp 15502 89
imp 15365 15503
imp 15504 89
+ 1119 112
= 15506 659
imp 15507 89
imp 1108 15508
imp 15509 89
= 127 901
imp 354 15511
= 127 905
imp 530 15513
imp 15514 89
imp 15512 15515
imp 15516 89
imp 1260 89
imp 13999 15518
imp 15519 89
imp 15520 89
imp 1256 15521
imp 15522 89
imp 15523 89
imp 15008 15524
imp 15525 89
imp 15526 89
imp 15517 15527
imp 15528 89
imp 15529 89
imp 15510 15530
imp 15531 89
imp 15532 89
imp 15505 15533
imp 15534 89
imp 15535 89
imp 15501 15536
imp 15537 89
spec 15497 5 2647
= 15423 1
+ 1133 666
+ 51 666
+ 51 15542
+ 51 15543
+ 51 15544
+ 1133 833
= 1 15546
= 15546 1
+ 51 14669
+ 51 15549
+ 15550 666
+ 15550 833
= 15552 1
+ 15549 666
+ 51 15554
+ 15549 833
+ 51 15556
= 15557 287
= 15556 1
+ 14669 666
+ 51 15560
+ 14669 833
+ 51 15562
= 15563 287
+ 14669 1
+ 51 287
= 15565 15566
+ 51 5
+ 15568 1
+ 51 8
= 15569 15570
all 15571
spec 23 51 2647
spec 15572 51 15573
spec 15567 666 15574
refl 15561
law 15576
subst 15564 15560 15543 15575 15577
+ 15549 1
+ 51 15565
= 15579 15580
spec 15572 14669 15573
spec 15581 666 15582
subst 15559 15561 15544 15578 15583
refl 15555
law 15585
subst 15558 15554 15544 15584 15586
+ 15550 1
+ 51 15579
= 15588 15589
spec 15572 15549 15573
spec 15590 666 15591
subst 15553 15555 15545 15587 15592
+ 1 833
= 15546 15594
= 1133 1
+ 15549 51
= 15597 1
+ 14669 51
+ 51 15599
= 15600 287
spec 15567 51 15574
refl 15600
law 15603
subst 15601 15599 15549 15602 15604
spec 15581 51 15582
subst 15598 15600 15550 15605 15606
s 15549
= 1 15597
+ 15549 0
s 15610
= 15611 193
add0 15549
law 15613
refl 15611
law 15615
subst 15612 15610 15549 15614 15616
addS 15549 0
law 15618
subst 15598 15611 15608 15617 15619
refl 15597
law 15621
subst 15609 15597 15608 15620 15622
= 1133 193
= 1132 1
s 14669
= 1 15599
= 15599 1
+ 14669 0
s 15629
= 15630 193
add0 14669
law 15632
refl 15630
law 15634
subst 15631 15629 14669 15633 15635
addS 14669 0
law 15637
subst 15628 15630 15626 15636 15638
refl 15599
law 15640
subst 15627 15599 15626 15639 15641
= 1132 193
refl 1132
law 15644
subst 15643 1104 14669 14688 15645
subst 15625 15626 15599 15642 15646
subst 15625 15599 15549 15602 15647
refl 1133
law 15649
subst 15624 1132 15549 15648 15650
subst 15596 15608 15597 15623 15651
subst 15596 15597 15550 15607 15652
refl 15541
law 15654
subst 15595 1133 15550 15653 15655
subst 15548 15551 15545 15593 15656
subst 15547 15541 15545 15657 15655
+ 666 15550
+ 833 15550
= 15660 1
+ 666 15549
+ 51 15662
+ 833 15549
+ 51 15664
= 15665 287
= 15664 1
+ 666 14669
+ 51 15668
+ 833 14669
+ 51 15670
= 15671 287
= 15670 1
+ 666 51
+ 51 15674
+ 833 51
+ 51 15676
= 15677 287
= 1906 15594
spec 15 666 2647
spec 15679 51 15680
refl 15675
law 15682
subst 15678 15674 15542 15681 15683
+ 833 287
+ 51 1906
= 15685 15686
+ 866 8
+ 5 9657
= 15688 15689
all 15690
spec 34 666 2647
spec 15691 51 15692
spec 15687 51 15693
subst 15673 15675 15543 15684 15694
refl 15669
law 15696
subst 15672 15668 15543 15695 15697
spec 15687 14669 15693
subst 15667 15669 15544 15698 15699
refl 15663
law 15701
subst 15666 15662 15544 15700 15702
spec 15687 15549 15693
subst 15661 15663 15545 15703 15704
= 15423 1906
refl 1134
law 15707
subst 15706 1133 15550 15653 15708
subst 15540 15659 15545 15705 15709
subst 15540 15545 15541 15658 15710
subst 15540 15541 833 2647 15711
mp 15501 2647 15712
mp 15505 2647 2647
mp 15510 2647 2647
mp 15517 2647 2647
mp 15008 2647 2647
= 946 15423
imp 15718 89
all 15719
imp 15720 89
= 240 15423
imp 15722 89
all 15723
imp 15724 89
= 169 15423
imp 15726 89
all 15727
imp 15728 89
= 519 0
= 1134 1151
imp 1147 15731
imp 15730 15732
= 1134 1158
imp 1162 15734
imp 15730 15735
= 519 51
= 1134 1164
imp 1147 15738
imp 15737 15739
= 1134 1169
imp 1162 15741
imp 15737 15742
imp 15743 89
imp 15740 15744
imp 15745 89
imp 15746 89
imp 15736 15747
imp 15748 89
imp 15749 89
imp 15733 15750
imp 15751 89
imp 15752 89
imp 15729 15753
imp 15754 89
imp 15755 89
imp 15725 15756
imp 15757 89
imp 15758 89
imp 15721 15759
= 1232 15351
imp 15761 89
all 15762
imp 15763 89
= 706 15351
imp 15765 89
all 15766
imp 15767 89
= 7 15351
imp 15769 89
all 15770
imp 15771 89
= 659 0
* 1104 1109
+ 15774 1133
= 15423 15775
imp 2590 15776
imp 15773 15777
+ 1109 51
* 1104 15779
+ 15780 1133
= 15423 15781
imp 8792 15782
imp 15773 15783
= 659 51
+ 15774 51
+ 15786 1133
= 15423 15787
imp 2590 15788
imp 15785 15789
+ 15780 51
+ 15791 1133
= 15423 15792
imp 8792 15793
imp 15785 15794
imp 15795 89
imp 15790 15796
imp 15797 89
imp 15798 89
imp 15784 15799
imp 15800 89
imp 15801 89
imp 15778 15802
imp 15803 89
imp 15804 89
imp 15772 15805
imp 15806 89
imp 15807 89
imp 15768 15808
imp 15809 89
imp 15810 89
imp 15764 15811
imp 15812 89
imp 15451 15813
imp 15442 15814
imp 15433 15815
= 1741 15276
imp 15817 89
all 15818
imp 15819 89
= 169 15276
imp 15821 89
all 15822
imp 15823 89
= 7 15276
imp 15825 89
all 15826
imp 15827 89
= 666 0
+ 1920 1133
= 15351 15830
imp 15730 15831
imp 15829 15832
+ 1919 51
* 1104 15834
+ 15835 1133
= 15351 15836
imp 15737 15837
imp 15829 15838
= 666 51
= 15351 1922
imp 15730 15841
imp 15840 15842
+ 15835 51
+ 15844 1133
= 15351 15845
imp 15737 15846
imp 15840 15847
imp 15848 89
imp 15843 15849
imp 15850 89
imp 15851 89
imp 15839 15852
imp 15853 89
imp 15854 89
imp 15833 15855
imp 15856 89
imp 15857 89
imp 15828 15858
imp 15859 89
imp 15860 89
imp 15824 15861
imp 15862 89
imp 15863 89
imp 15820 15864
imp 15865 89
imp 15377 15866
imp 15370 15867
imp 15361 15868
all 15869
= 1577 15202
imp 15871 89
all 15872
imp 15873 89
= 169 15202
imp 15875 89
all 15876
imp 15877 89
= 7 15202
imp 15879 89
all 15880
imp 15881 89
= 833 0
* 1104 15288
+ 15884 1133
= 15276 15885
imp 1148 15886
imp 15883 15887
+ 15288 51
* 1104 15889
+ 15890 1133
= 15276 15891
imp 1155 15892
imp 15883 15893
= 833 51
+ 15884 51
+ 15896 1133
= 15276 15897
imp 1148 15898
imp 15895 15899
+ 15890 51
+ 15901 1133
= 15276 15902
imp 1155 15903
imp 15895 15904
imp 15905 89
imp 15900 15906
imp 15907 89
imp 15908 89
imp 15894 15909
imp 15910 89
imp 15911 89
imp 15888 15912
imp 15913 89
imp 15914 89
imp 15882 15915
imp 15916 89
imp 15917 89
imp 15878 15918
imp 15919 89
imp 15920 89
imp 15874 15921
imp 15922 89
imp 15300 15923
imp 15293 15924
imp 15287 15925
all 15926
all 15927
= 1709 15141
imp 15929 89
all 15930
imp 15931 89
= 169 15141
imp 15933 89
all 15934
imp 15935 89
= 7 15141
imp 15937 89
all 15938
imp 15939 89
* 1104 15210
+ 15941 1133
= 15202 15942
imp 1148 15943
imp 1147 15944
+ 15210 51
* 1104 15946
+ 15947 1133
= 15202 15948
imp 1155 15949
imp 1147 15950
+ 15941 51
+ 15952 1133
= 15202 15953
imp 1148 15954
imp 1162 15955
+ 15947 51
+ 15957 1133
= 15202 15958
imp 1155 15959
imp 1162 15960
imp 15961 89
imp 15956 15962
imp 15963 89
imp 15964 89
imp 15951 15965
imp 15966 89
imp 15967 89
imp 15945 15968
imp 15969 89
imp 15970 89
imp 15940 15971
imp 15972 89
imp 15973 89
imp 15936 15974
imp 15975 89
imp 15976 89
imp 15932 15977
imp 15978 89
imp 15222 15979
imp 15215 15980
imp 15209 15981
all 15982
all 15983
all 15984
= 946 15102
imp 15986 89
all 15987
imp 15988 89
= 169 15102
imp 15990 89
all 15991
imp 15992 89
= 7 15102
imp 15994 89
all 15995
imp 15996 89
= 15141 1151
imp 1148 15998
imp 1147 15999
= 15141 1158
imp 1155 16001
imp 1147 16002
= 15141 1164
imp 1148 16004
imp 1162 16005
= 15141 1169
imp 1155 16007
imp 1162 16008
imp 16009 89
imp 16006 16010
imp 16011 89
imp 16012 89
imp 16003 16013
imp 16014 89
imp 16015 89
imp 16000 16016
imp 16017 89
imp 16018 89
imp 15997 16019
imp 16020 89
imp 16021 89
imp 15993 16022
imp 16023 89
imp 16024 89
imp 15989 16025
imp 16026 89
imp 1131 16027
imp 15152 16028
imp 15148 16029
all 16030
all 16031
all 16032
all 16033
+ 1413 1133
= 946 16035
imp 16036 89
all 16037
imp 16038 89
= 169 16035
imp 16040 89
all 16041
imp 16042 89
= 7 16035
imp 16044 89
all 16045
imp 16046 89
= 15102 1151
imp 1148 16048
imp 1147 16049
= 15102 1158
imp 1155 16051
imp 1147 16052
= 15102 1164
imp 1148 16054
imp 1162 16055
= 15102 1169
imp 1155 16057
imp 1162 16058
imp 16059 89
imp 16056 16060
imp 16061 89
imp 16062 89
imp 16053 16063
imp 16064 89
imp 16065 89
imp 16050 16066
imp 16067 89
imp 16068 89
imp 16047 16069
imp 16070 89
imp 16071 89
imp 16043 16072
imp 16073 89
imp 16074 89
imp 16039 16075
imp 16076 89
imp 1131 16077
imp 1124 16078
imp 15107 16079
all 16080
all 16081
all 16082
all 16083
all 16084
spec 1199 666 2647
spec 16085 659 16086
spec 16034 127 16087
spec 15985 519 16088
spec 15928 112 16089
spec 15870 17 16090
spec 15816 5 16091
mp 15505 16092 2647
mp 15510 16093 2647
mp 15517 16094 2647
mp 15721 2647 2647
intro 16096
intro 16097
mp 15760 16095 16098
intro 16099
dne 16100
subst 3152 1134 833 15712 16101
mp 1256 2647 16102
mp 15758 2647 2647
intro 16104
intro 16105
mp 15760 16095 16106
intro 16107
dne 16108
mp 15725 2647 2647
intro 16110
intro 16111
mp 15757 16109 16112
intro 16113
dne 16114
subst 13693 1134 833 15712 16115
mp 13999 2647 16116
mp 15755 2647 2647
intro 16118
intro 16119
mp 15757 16109 16120
intro 16121
dne 16122
mp 15729 2647 2647
intro 16124
intro 16125
mp 15754 16123 16126
intro 16127
dne 16128
subst 1075 1134 833 15712 16129
mp 1260 16117 16130
intro 16131
mp 15520 16103 16132
intro 16133
mp 15523 15717 16134
intro 16135
mp 15526 15716 16136
intro 16137
mp 15529 15715 16138
intro 16139
mp 15532 15714 16140
intro 16141
mp 15535 15713 16142
intro 16143
mp 15538 15539 16144
intro 16145
mp 15499 15500 16146
intro 16147
mp 15421 15422 16148
intro 16149
mp 15349 15350 16150
intro 16151
mp 15274 15275 16152
intro 16153
mp 15200 15201 16154
intro 16155
mp 15139 15140 16156
intro 16157
intro 16158
mp 14428 15101 16159
intro 16160
mp 14431 15096 16161
intro 16162
mp 15095 2647 16163
intro 16164
gen 16165
mp 15010 15028 16166
intro 16167
dne 16168
mp 14991 2647 16169
intro 16170
gen 16171
mp 14917 2647 16172
intro 16173
dne 16174
mp 14988 2647 16175
intro 16176
gen 16177
mp 14920 14921 16178
intro 16179
dne 16180
mp 14915 2647 16181
intro 16182
gen 16183
mp 14764 2647 16184
intro 16185
dne 16186
mp 14848 2647 16187
intro 16188
gen 16189
mp 14767 14781 16190
intro 16191
dne 16192
mp 14758 2647 16193
intro 16194
gen 16195
mp 14659 2647 16196
intro 16197
dne 16198
mp 14695 2647 16199
intro 16200
gen 16201
mp 14662 14694 16202
intro 16203
dne 16204
mp 14648 2647 16205
intro 16206
gen 16207
mp 14304 14645 16208
intro 16209
dne 16210
mp 1313 2647 16211
intro 16212
= 0 0
imp 14300 16214
= 0 1237
imp 1236 16216
= 0 1247
imp 1244 16218
imp 16219 89
imp 16217 16220
imp 16221 89
imp 16222 14324
imp 16223 89
imp 16224 89
imp 1131 16225
imp 16226 89
imp 16227 89
imp 1124 16228
imp 16229 89
imp 16230 89
imp 1114 16231
imp 16232 89
imp 16233 89
imp 14306 16234
imp 16235 89
imp 16236 89
all 16237
imp 16238 89
imp 16239 89
all 16240
imp 16241 89
imp 16242 89
all 16243
imp 16244 89
imp 16245 89
all 16246
imp 16247 89
imp 16248 89
all 16249
imp 16250 89
imp 16251 89
all 16252
imp 16253 89
imp 16254 89
all 16255
imp 16256 89
imp 14305 16257
imp 16258 89
imp 16215 16259
imp 16260 89
spec 1311 0 2647
refl 0
law 16263
intro 16264
mp 16215 2647 16265
spec 181 1 2647
imp 14305 186
imp 1223 16268
spec 13726 1133 13727
spec 16269 1 16270
mp 14300 16271 2647
mp 14305 16272 2647
mp 180 16267 16273
intro 16274
dne 16275
intro 16276
mp 16258 16266 16277
intro 16278
mp 16261 16262 16279
intro 16280
mp 1313 2647 16281
intro 16282
mp 14642 16213 16283
intro 16284
dne 16285
gen 16286
mp 1314 14641 16287
intro 16288
= 1086 1082
imp 186 16290
= 1086 1086
imp 204 16292
imp 16293 89
imp 16291 16294
imp 16295 89
spec 1215 1086 2647
mp 186 2647 2647
intro 16298
dne 16299
intro 16300
mp 16291 2647 16301
refl 1086
law 16303
intro 16304
mp 16293 16302 16305
intro 16306
mp 16296 16297 16307
intro 16308
mp 1217 2647 16309
intro 16310
= 1082 1082
imp 186 16312
= 1082 1086
imp 204 16314
imp 16315 89
imp 16313 16316
imp 16317 89
spec 1215 1082 2647
refl 1082
law 16320
intro 16321
mp 16313 2647 16322
spec 13696 1 13697
spec 13725 5 16324
mp 186 16325 2647
mp 204 16326 2647
mp 13674 13675 16327
intro 16328
dne 16329
intro 16330
mp 16315 16323 16331
intro 16332
mp 16318 16319 16333
intro 16334
mp 1217 2647 16335
intro 16336
mp 223 16311 16337
intro 16338
dne 16339
gen 16340
gen 16341
mp 1219 16289 16342
intro 16343
spec 343 1 2647
imp 14920 89
mp 314 2647 2647
intro 16347
intro 16348
mp 320 2647 16349
intro 16350
dne 16351
imp 1131 89
all 16353
imp 16354 89
imp 16355 89
all 16356
imp 16357 89
imp 219 89
spec 224 5 14643
mp 16359 16360 2647
all 1671
imp 16362 89
imp 16363 89
all 16364
imp 16365 89
= 127 15443
imp 13693 16367
= 127 15446
imp 518 16369
imp 16370 89
imp 16368 16371
imp 16372 89
imp 16373 89
all 16374
imp 16375 89
spec 16364 17 2647
+ 1081 17
= 112 16378
imp 1075 16379
+ 904 1
= 112 16381
imp 441 16382
imp 16383 89
imp 16380 16384
imp 16385 89
spec 16374 1 2647
= 240 112
imp 16388 89
all 16389
imp 16390 89
spec 181 17 2647
imp 108 3146
imp 3212 16393
all 16394
spec 125 168 2647
spec 16395 1 16396
spec 13695 17 16397
mp 1075 16398 2647
mp 441 16399 2647
mp 16391 16392 16400
intro 16401
dne 16402
intro 16403
mp 16380 2647 16404
+ 1021 5
= 1 16406
= 16406 1
+ 227 25
+ 911 135
= 16410 1
+ 911 17
= 912 16412
= 1 135
refl 25
law 16415
subst 16414 25 5 2647 16416
refl 2552
law 16418
subst 16413 5 25 16417 16419
subst 16411 2552 112 2647 16420
+ 17 227
+ 1 16422
= 1 16410
+ 227 42
+ 911 8212
= 16426 1
+ 1 904
+ 5 1021
= 16429 8
+ 1 911
= 912 16431
spec 15 227 2647
spec 16432 17 16433
refl 16428
law 16435
subst 16430 904 16422 16434 16436
+ 911 8
+ 5 912
= 16438 16439
+ 958 8
+ 5 2963
= 16441 16442
all 16443
spec 34 227 2647
spec 16444 1 16445
spec 16440 17 16446
subst 16427 16428 16423 16437 16447
= 16410 912
+ 1 112
= 113 16450
spec 15 17 2647
spec 16451 1 16452
refl 16409
law 16454
subst 16449 25 42 16453 16455
subst 16411 16425 16423 16448 16456
subst 16424 16409 16423 16457 16455
+ 16422 1
+ 112 911
+ 16460 5
= 16461 1
+ 1 227
+ 17 16463
+ 112 8
+ 5 113
= 16465 16466
+ 127 8
+ 5 128
= 16468 16469
all 16470
spec 34 17 2647
spec 16471 1 16472
spec 16467 227 16473
+ 17 228
+ 911 5
+ 112 16476
= 16477 113
spec 16432 1 16433
refl 16475
law 16480
subst 16478 228 16463 16479 16481
+ 16460 1
+ 112 912
= 16483 16484
+ 127 5
+ 16486 1
= 16487 16468
all 16488
spec 23 17 2647
spec 16489 227 16490
spec 16485 1 16491
subst 16462 16475 16464 16482 16492
subst 16462 16464 16423 16474 16493
= 16406 13
refl 16381
law 16496
subst 16495 904 16422 16434 16497
subst 16408 16459 16423 16494 16498
subst 16408 16423 16409 16458 16499
subst 16408 16409 112 16421 16500
subst 16407 16381 112 16501 16497
intro 16502
mp 16383 16405 16503
intro 16504
mp 16386 16387 16505
intro 16506
mp 16376 16377 16507
intro 16508
intro 16509
spec 268 1 2647
spec 267 17 16511
s 16429
+ 16513 1
+ 239 1021
= 16514 16515
imp 16516 89
all 16517
imp 16518 89
s 18
+ 16520 1
+ 705 5
= 16521 16522
imp 16523 89
all 16524
imp 16525 89
= 169 705
imp 16527 89
all 16528
imp 16529 89
imp 16526 16530
spec 357 1 2647
spec 356 168 16532
spec 16531 904 16533
= 706 16515
imp 16535 89
all 16536
imp 16537 89
= 16514 705
imp 16539 89
all 16540
imp 16541 89
+ 17 959
s 16543
+ 16544 1
= 16545 707
imp 16546 89
all 16547
imp 16548 89
= 16545 5
imp 16550 89
all 16551
imp 16552 89
imp 3146 16553
imp 16549 16554
+ 168 904
+ 112 1246
s 16557
+ 16558 1
= 16559 17
imp 16560 89
all 16561
imp 16562 89
= 16559 5
imp 16564 89
all 16565
imp 16566 89
imp 108 16567
imp 16563 16568
all 16569
s 16428
spec 125 16571 2647
spec 16570 239 16572
spec 16555 16556 16573
= 16571 239
= 16513 1
imp 16576 16553
spec 110 16571 2647
spec 16577 239 16578
s 16381
s 16406
= 16581 193
refl 16580
law 16583
subst 16582 16381 112 16501 16584
+ 51 16423
= 1 16581
= 16581 1
+ 16423 51
+ 5 16460
+ 16590 51
= 16591 1
+ 51 16422
+ 1 16593
+ 5 287
= 16595 15570
spec 34 1 2647
spec 33 51 16597
spec 16596 16422 16598
+ 16422 51
+ 1 16600
+ 16460 51
+ 5 16602
= 16603 8
= 16602 1
+ 51 227
+ 17 16606
+ 112 287
+ 51 113
= 16608 16609
spec 16471 51 16472
spec 16610 227 16611
+ 227 51
+ 17 16613
+ 911 51
+ 112 16615
= 16616 113
spec 16432 51 16433
refl 16614
law 16619
subst 16617 16613 16606 16618 16620
spec 16485 51 16491
subst 16605 16614 16607 16621 16622
subst 16605 16607 16593 16612 16623
refl 16601
law 16625
subst 16604 16600 16593 16624 16626
+ 16590 1
+ 5 16483
= 16628 16629
spec 23 1 2647
spec 22 16422 16631
spec 16630 51 16632
subst 16592 16601 16594 16627 16633
subst 16592 16594 16586 16599 16634
s 16423
= 1 16591
+ 16423 0
s 16638
+ 16590 0
s 16640
= 16641 193
add0 16423
law 16643
refl 16639
law 16645
subst 16642 16638 16423 16644 16646
addS 16423 0
law 16648
subst 16592 16639 16636 16647 16649
refl 16589
law 16651
subst 16637 16589 16636 16650 16652
subst 16582 16381 16423 16499 16584
subst 16588 16636 16589 16653 16654
subst 16588 16589 16586 16635 16655
subst 16587 16580 16586 16656 16584
= 16513 193
refl 16571
law 16659
subst 16658 16428 16423 16437 16660
subst 16576 16636 16589 16653 16661
subst 16576 16589 16586 16635 16662
subst 16576 16586 16580 16657 16663
subst 16576 16580 239 16585 16664
mp 16575 16579 16665
mp 16542 16574 16666
+ 917 1
= 16668 16515
imp 16669 89
all 16670
imp 16671 89
= 706 917
imp 16673 89
all 16674
imp 16675 89
= 946 1928
imp 16677 89
all 16678
imp 16679 89
+ 1928 1
= 16681 5
imp 16682 89
all 16683
imp 16684 89
imp 16685 3146
imp 16680 16686
imp 108 3152
imp 2051 16688
all 16689
spec 125 239 2647
spec 16690 254 16691
spec 16687 16556 16692
= 912 127
imp 16694 89
all 16695
imp 16696 89
imp 16676 89
imp 16697 16698
mp 16676 2647 2647
intro 16700
intro 16701
mp 16699 2647 16702
intro 16703
dne 16704
mp 16676 16693 16705
= 254 16556
= 917 1
imp 16708 16685
spec 110 254 2647
spec 16709 16556 16710
+ 17 16422
+ 51 16712
= 1 16515
= 16515 1
+ 51 17
+ 16716 16422
+ 51 112
+ 16718 1
= 16719 16609
spec 15572 17 15573
spec 16720 16422 16721
+ 16716 904
+ 16718 1021
= 16724 16719
refl 16723
law 16726
subst 16725 904 16422 16434 16727
+ 1 1021
= 16515 16729
= 239 1
+ 17 51
spec 16451 51 16452
+ 112 51
= 1 16734
= 16734 1
+ 112 0
s 16737
= 16738 193
add0 17
law 16740
refl 12046
law 16742
subst 16739 12045 17 16741 16743
addS 17 0
law 16745
subst 16736 12046 168 16744 16746
refl 16732
law 16748
subst 16735 16732 168 16747 16749
subst 16731 16732 16716 16733 16750
refl 16556
law 16752
subst 16730 168 16716 16751 16753
subst 16715 16723 16717 16728 16754
subst 16715 16717 16713 16722 16755
subst 16714 16556 16713 16756 16753
* 16716 16716
* 16718 16718
= 16759 1
* 51 16716
* 17 16716
+ 16761 16762
* 51 16718
* 112 16718
+ 16764 16765
= 16766 1
+ 16716 16762
+ 16718 16765
= 16769 16719
= 16765 1
* 17 51
+ 16772 227
* 112 51
+ 16774 911
= 16775 16431
spec 53 17 2647
refl 16773
law 16778
subst 16776 16772 17 16777 16779
* 112 287
+ 16774 418
= 16781 16782
* 127 8
* 127 5
* 127 1
+ 16785 16786
= 16784 16787
all 16788
spec 74 17 2647
spec 16789 51 16790
spec 16783 17 16791
subst 16771 16773 16422 16780 16792
refl 16768
law 16794
subst 16770 16762 16422 16793 16795
+ 1 16765
= 16766 16797
= 16764 1
* 51 17
+ 288 16800
* 51 112
+ 288 16802
= 16803 1
+ 51 16800
+ 51 16802
= 16806 287
spec 56 17 2647
refl 16805
law 16809
subst 16807 16800 17 16808 16810
+ 1 16802
= 16803 16812
spec 56 51 2647
refl 16801
law 16815
subst 16813 288 51 16814 16816
subst 16804 16805 16716 16811 16817
* 51 287
+ 288 55
= 16819 16820
* 51 8
* 51 5
+ 16823 55
= 16822 16824
all 16825
spec 74 51 2647
spec 16826 51 16827
spec 16821 17 16828
subst 16799 16801 16716 16818 16829
refl 16763
law 16831
subst 16798 16761 16716 16830 16832
subst 16767 16768 16717 16796 16833
* 16718 1
+ 55 418
= 16835 16836
* 15568 1
+ 55 59
= 16838 16839
all 16840
spec 80 51 2647
spec 16841 17 16842
spec 16837 16716 16843
subst 16760 16763 16717 16834 16844
subst 16760 16717 16713 16722 16845
* 16716 168
* 16718 239
= 16848 16835
refl 16847
law 16850
subst 16849 168 16716 16751 16851
* 1 239
= 917 16853
refl 254
law 16855
subst 16854 168 16716 16751 16856
subst 16708 16847 16758 16852 16857
subst 16708 16758 16713 16846 16858
subst 16708 16713 16556 16757 16859
mp 16707 16711 16860
mp 16672 16706 16861
mp 16538 16667 16862
mp 16519 16534 16863
mp 373 16512 16864
mp 441 16510 16865
mp 16366 2647 16866
intro 16867
gen 16868
mp 107 16361 16869
intro 16870
dne 16871
mp 16358 2647 16872
intro 16873
spec 16356 1 2647
= 17 234
imp 219 16876
+ 1870 5
= 17 16878
imp 108 16879
imp 16880 89
imp 16877 16881
imp 16882 89
spec 14916 5 2647
= 1 2552
refl 234
law 16886
subst 16885 234 17 2647 16887
intro 16888
mp 16877 2647 16889
spec 13723 1 13728
mp 219 16891 2647
mp 108 16892 2647
mp 180 16267 16893
intro 16894
dne 16895
intro 16896
mp 16880 16890 16897
intro 16898
mp 16883 16884 16899
intro 16900
mp 14918 16875 16901
intro 16902
mp 16358 2647 16903
intro 16904
mp 16359 16874 16905
intro 16906
dne 16907
mp 16358 2647 16908
intro 16909
gen 16910
mp 313 16352 16911
intro 16912
dne 16913
mp 16346 2647 16914
intro 16915
gen 16916
mp 342 16345 16917
intro 16918
dne 16919
gen 16920
mp 1214 16344 16921
intro 16922
+ 5 1133
= 1232 16924
imp 16925 89
all 16926
imp 16927 89
* 1133 127
+ 16929 1535
+ 16930 112
= 1 666
* 1104 1
+ 16933 127
* 1133 519
* 1104 112
+ 16935 16936
+ 16937 127
= 16934 16938
= 1 659
= 1 1110
mp 1121 2647 2647
intro 16942
intro 16943
mp 1123 2647 16944
intro 16945
dne 16946
refl 1120
law 16948
subst 16941 1120 519 16947 16949
refl 519
law 16951
subst 16940 519 1120 16950 16952
* 1104 1110
+ 16954 127
= 16955 1
+ 127 127
+ 127 16957
+ 127 16958
+ 112 16959
+ 17 16960
+ 17 16961
= 1 16938
= 16938 1
+ 17 16959
+ 17 16965
+ 16966 112
+ 519 519
+ 519 16968
+ 519 16969
+ 112 16970
+ 112 16971
+ 16972 127
= 16973 1
+ 16965 112
+ 17 16975
+ 16971 127
+ 112 16977
= 16978 113
= 16977 1
+ 16959 112
+ 17 16981
+ 16970 127
+ 112 16983
= 16984 113
= 16983 1
+ 112 16958
+ 127 16987
+ 519 128
+ 127 1240
= 16989 16990
+ 659 8
+ 5 2514
= 16992 16993
all 16994
spec 34 127 2647
spec 16995 112 16996
spec 16991 16958 16997
+ 16958 112
+ 127 16999
+ 16969 127
+ 519 17001
= 17002 1240
= 17001 1
+ 112 16957
+ 127 17005
spec 16991 16957 16997
+ 16957 112
+ 127 17008
+ 16968 127
+ 519 17010
= 17011 1240
= 17010 1
+ 127 2985
spec 16991 127 16997
+ 127 2584
+ 519 3123
= 17017 1240
+ 1 519
= 1240 17019
spec 15 127 2647
spec 17020 112 17021
refl 17016
law 17023
subst 17018 2584 2985 17022 17024
+ 16968 1
+ 519 1240
= 17026 17027
+ 659 5
+ 17029 1
= 17030 16992
all 17031
spec 23 127 2647
spec 17032 127 17033
spec 17028 112 17034
subst 17013 17016 17014 17025 17035
subst 17013 17014 17005 17015 17036
refl 17009
law 17038
subst 17012 17008 17005 17037 17039
+ 16969 1
+ 519 17026
= 17041 17042
spec 17032 16957 17033
spec 17043 112 17044
subst 17004 17009 17006 17040 17045
subst 17004 17006 16987 17007 17046
refl 17000
law 17048
subst 17003 16999 16987 17047 17049
+ 16970 1
+ 519 17041
= 17051 17052
spec 17032 16958 17033
spec 17053 112 17054
subst 16986 17000 16988 17050 17055
subst 16986 16988 16960 16998 17056
refl 16982
law 17058
subst 16985 16981 16960 17057 17059
+ 16971 1
+ 112 17051
= 17061 17062
spec 16489 16959 16490
spec 17063 112 17064
subst 16980 16982 16961 17060 17065
refl 16976
law 17067
subst 16979 16975 16961 17066 17068
+ 16972 1
+ 112 17061
= 17070 17071
spec 16489 16965 16490
spec 17072 112 17073
subst 16974 16976 16962 17069 17074
+ 1 127
= 16938 17076
= 16937 1
+ 17 17
+ 16959 17079
+ 112 112
+ 16970 17081
= 17082 1
+ 17 16958
+ 17 17084
+ 127 17085
+ 112 16969
+ 112 17087
+ 519 17088
= 17089 1
+ 127 17084
+ 17 17091
+ 519 17087
+ 112 17093
= 17094 113
+ 519 113
+ 112 1240
= 17096 17097
spec 16995 17 16996
spec 17098 16958 17099
refl 17092
law 17101
subst 17095 17091 16965 17100 17102
spec 17098 17084 17099
subst 17090 17092 16966 17103 17104
+ 16958 17079
+ 127 17106
+ 16969 17081
+ 519 17108
= 17109 1240
= 17108 1
+ 17 16957
+ 17 17112
+ 127 17113
+ 112 16968
+ 112 17115
+ 519 17116
= 17117 1
+ 127 17112
+ 17 17119
+ 519 17115
+ 112 17121
= 17122 113
spec 17098 16957 17099
refl 17120
law 17125
subst 17123 17119 17084 17124 17126
spec 17098 17112 17099
subst 17118 17120 17085 17127 17128
+ 16957 17079
+ 127 17130
+ 16968 17081
+ 519 17132
= 17133 1240
= 17132 1
+ 17 1477
+ 127 17136
+ 112 8180
+ 519 17138
= 17139 1
+ 127 1477
+ 17 17141
+ 519 8180
+ 112 17143
= 17144 113
spec 17098 127 17099
refl 17142
law 17147
subst 17145 17141 17112 17146 17148
spec 17098 1477 17099
subst 17140 17142 17113 17149 17150
+ 127 17079
+ 127 17152
+ 519 17081
+ 519 17154
= 17155 1240
= 17154 1
+ 17 133
+ 519 112
+ 112 17159
= 17160 113
spec 17020 17 17021
refl 17158
law 17163
subst 17161 133 1477 17162 17164
spec 17098 17 17099
subst 17157 17158 17136 17165 17166
refl 17153
law 17168
subst 17156 17152 17136 17167 17169
spec 17028 17079 17034
subst 17135 17153 17137 17170 17171
subst 17135 17137 17113 17151 17172
refl 17131
law 17174
subst 17134 17130 17113 17173 17175
spec 17043 17079 17044
subst 17111 17131 17114 17176 17177
subst 17111 17114 17085 17129 17178
refl 17107
law 17180
subst 17110 17106 17085 17179 17181
spec 17053 17079 17054
subst 17083 17107 17086 17182 17183
subst 17083 17086 16966 17105 17184
+ 16959 1535
+ 16970 16936
= 17187 17051
= 16936 1
* 14669 17
* 14669 112
= 17191 1
+ 16800 16800
+ 16802 16802
= 17194 1
+ 17 16800
+ 112 16802
= 17197 113
refl 17196
law 17199
subst 17198 16800 17 16808 17200
= 17194 16812
refl 17193
law 17203
subst 17202 16800 17 16808 17204
subst 17195 17196 17079 17201 17205
* 14669 1
+ 55 55
= 17207 17208
spec 16841 51 16842
spec 17209 17 17210
subst 17192 17193 17079 17206 17211
* 1 112
= 16936 17213
refl 1535
law 17215
subst 17214 1104 14669 14688 17216
subst 17189 17190 17079 17212 17217
refl 17186
law 17219
subst 17188 1535 17079 17218 17220
+ 1 16936
= 16937 17222
= 16935 1
* 15550 127
* 15550 519
= 17226 1
* 51 127
* 15549 127
+ 17228 17229
* 51 519
* 15549 519
+ 17231 17232
= 17233 1
+ 127 17229
+ 519 17232
= 17236 1240
= 17232 1
* 14669 127
+ 17228 17239
* 14669 519
+ 17231 17241
= 17242 1
+ 127 17239
+ 519 17241
= 17245 1240
= 17241 1
+ 17228 17228
+ 17231 17231
= 17249 1
+ 127 17228
+ 519 17231
= 17252 1240
spec 56 127 2647
refl 17251
law 17255
subst 17253 17228 127 17254 17256
+ 1 17231
= 17249 17258
refl 17248
law 17260
subst 17259 17228 127 17254 17261
subst 17250 17251 16957 17257 17262
spec 17209 127 17210
subst 17247 17248 16957 17263 17264
refl 17244
law 17266
subst 17246 17239 16957 17265 17267
+ 1 17241
= 17242 17269
refl 17240
law 17271
subst 17270 17228 127 17254 17272
subst 17243 17244 16958 17268 17273
* 15549 1
+ 55 17207
= 17275 17276
spec 16841 14669 16842
spec 17277 127 17278
subst 17238 17240 16958 17274 17279
refl 17235
law 17281
subst 17237 17229 16958 17280 17282
+ 1 17232
= 17233 17284
refl 17230
law 17286
subst 17285 17228 127 17254 17287
subst 17234 17235 16959 17283 17288
* 15550 1
+ 55 17275
= 17290 17291
spec 16841 15549 16842
spec 17292 127 17293
subst 17227 17230 16959 17289 17294
* 1 519
= 16935 17296
refl 16929
law 17298
subst 17297 1133 15550 15653 17299
subst 17224 17225 16959 17295 17300
refl 16930
law 17302
subst 17223 16929 16959 17301 17303
subst 17078 17186 17080 17221 17304
subst 17078 17080 16966 17185 17305
refl 16931
law 17307
subst 17077 16930 16966 17306 17308
subst 16964 16967 16962 17075 17309
subst 16963 16931 16962 17310 17308
= 16955 17076
* 1104 1120
= 16954 1
* 14669 17112
* 14669 17115
= 17316 1
+ 17112 17112
+ 17115 17115
= 17319 1
+ 16957 17112
+ 17 17321
+ 16968 17115
+ 112 17323
= 17324 113
= 17323 1
+ 127 17119
+ 519 17121
= 17328 1240
refl 17327
law 17330
subst 17329 17119 17084 17124 17331
spec 17028 17112 17034
subst 17326 17327 17091 17332 17333
subst 17326 17091 16965 17100 17334
refl 17322
law 17336
subst 17325 17321 16965 17335 17337
+ 17115 1
+ 112 17026
= 17339 17340
spec 16489 16957 16490
spec 17341 17112 17342
subst 17320 17322 16966 17338 17343
* 51 17112
+ 17345 17345
* 51 17115
+ 17347 17347
= 17348 1
+ 17112 17345
+ 17115 17347
= 17351 17339
= 17347 1
* 51 16957
+ 16800 17354
* 51 16968
+ 16802 17356
= 17357 1
+ 17 17354
+ 112 17356
= 17360 113
= 17356 1
* 51 1240
+ 17231 55
= 17363 17364
spec 16826 127 16827
spec 17365 127 17366
subst 17362 17248 16957 17263 17367
refl 17359
law 17369
subst 17361 17354 16957 17368 17370
+ 1 17356
= 17357 17372
refl 17355
law 17374
subst 17373 16800 17 16808 17375
subst 17358 17359 17112 17371 17376
* 51 113
+ 16802 55
= 17378 17379
spec 16826 17 16827
spec 17380 16957 17381
subst 17353 17355 17112 17377 17382
refl 17350
law 17384
subst 17352 17345 17112 17383 17385
+ 1 17347
= 17348 17387
refl 17346
law 17389
subst 17388 17345 17112 17383 17390
subst 17349 17350 17318 17386 17391
spec 17209 17112 17210
subst 17317 17346 17318 17392 17393
subst 17317 17318 16966 17344 17394
* 14669 1120
* 14669 1110
= 17397 17207
= 1110 1
+ 16957 17
+ 16968 112
= 17401 1
+ 127 133
+ 519 17159
= 17404 1240
refl 17403
law 17406
subst 17405 133 1477 17162 17407
spec 17028 17 17034
subst 17402 17403 17141 17408 17409
subst 17402 17141 17112 17146 17410
= 1110 16450
= 1109 1
= 1109 17296
refl 1119
law 17415
subst 17414 1104 14669 14688 17416
subst 17413 17239 16957 17265 17417
subst 17412 1119 16957 17418 16949
subst 17399 17400 17112 17411 17419
refl 17396
law 17421
subst 17398 1120 17112 17420 17422
* 1 1110
= 16954 17424
refl 17313
law 17426
subst 17425 1104 14669 14688 17427
subst 17314 17396 17315 17423 17428
subst 17314 17315 16966 17395 17429
+ 17313 112
refl 17431
law 17432
subst 17312 17313 16966 17430 17433
subst 16956 16967 16962 17075 17434
subst 16956 16962 16931 17311 17435
subst 16939 1120 519 16953 17436
+ 1919 127
= 1 17438
mp 1111 2647 2647
intro 17440
intro 17441
mp 1113 2647 17442
intro 17443
dne 17444
refl 1110
law 17446
subst 17439 1110 659 17445 17447
subst 3028 1110 16931 17437 17448
refl 659
law 17450
subst 16932 659 16931 17449 17451
* 1132 127
+ 17453 1535
+ 112 1132
+ 17454 17455
+ 705 17456
+ 16931 1133
= 17457 17458
+ 16938 1133
= 946 17460
imp 17461 89
spec 17462 17456 2647
* 1132 519
+ 17464 16936
+ 127 1132
+ 17465 17466
+ 707 17467
= 17468 1
+ 51 16962
+ 51 17470
+ 51 17471
+ 51 17472
= 1 17460
= 17460 1
+ 16962 15550
+ 127 16970
+ 112 17477
+ 112 17478
+ 17479 15550
= 17480 1
+ 51 16961
+ 51 17482
+ 51 17483
+ 51 17484
+ 17 17485
+ 51 17478
+ 51 17487
+ 51 17488
+ 51 17489
+ 112 17490
= 17491 1
+ 17 17484
+ 51 17493
+ 112 17489
+ 51 17495
= 17496 287
= 17495 1
+ 17 17483
+ 51 17499
+ 112 17488
+ 51 17501
= 17502 287
= 17501 1
+ 17 17482
+ 51 17505
+ 112 17487
+ 51 17507
= 17508 287
spec 16610 16961 16611
refl 17506
law 17511
subst 17509 17505 17470 17510 17512
spec 16610 17482 16611
subst 17504 17506 17471 17513 17514
refl 17500
law 17516
subst 17503 17499 17471 17515 17517
spec 16610 17483 16611
subst 17498 17500 17472 17518 17519
refl 17494
law 17521
subst 17497 17493 17472 17520 17522
spec 16610 17484 16611
subst 17492 17494 17473 17523 17524
+ 16961 15550
+ 17 17526
+ 17478 15550
+ 112 17528
= 17529 113
= 17528 1
+ 51 16960
+ 51 17532
+ 51 17533
+ 51 17534
+ 17 17535
+ 51 17477
+ 51 17537
+ 51 17538
+ 51 17539
+ 112 17540
= 17541 1
+ 17 17534
+ 51 17543
+ 112 17539
+ 51 17545
= 17546 287
= 17545 1
+ 17 17533
+ 51 17549
+ 112 17538
+ 51 17551
= 17552 287
= 17551 1
+ 17 17532
+ 51 17555
+ 112 17537
+ 51 17557
= 17558 287
spec 16610 16960 16611
refl 17556
law 17561
subst 17559 17555 17482 17560 17562
spec 16610 17532 16611
subst 17554 17556 17483 17563 17564
refl 17550
law 17566
subst 17553 17549 17483 17565 17567
spec 16610 17533 16611
subst 17548 17550 17484 17568 17569
refl 17544
law 17571
subst 17547 17543 17484 17570 17572
spec 16610 17534 16611
subst 17542 17544 17485 17573 17574
+ 16960 15550
+ 17 17576
+ 17477 15550
+ 112 17578
= 17579 113
= 17578 1
+ 51 16959
+ 51 17582
+ 51 17583
+ 51 17584
+ 112 17585
+ 51 16970
+ 51 17587
+ 51 17588
+ 51 17589
+ 127 17590
= 17591 1
+ 112 17584
+ 51 17593
+ 127 17589
+ 51 17595
= 17596 287
= 17595 1
+ 112 17583
+ 51 17599
+ 127 17588
+ 51 17601
= 17602 287
= 17601 1
+ 112 17582
+ 51 17605
+ 127 17587
+ 51 17607
= 17608 287
+ 127 287
+ 51 128
= 17610 17611
+ 519 8
+ 5 1240
= 17613 17614
all 17615
spec 34 112 2647
spec 17616 51 17617
spec 17612 16959 17618
refl 17606
law 17620
subst 17609 17605 17532 17619 17621
spec 17612 17582 17618
subst 17604 17606 17533 17622 17623
refl 17600
law 17625
subst 17603 17599 17533 17624 17626
spec 17612 17583 17618
subst 17598 17600 17534 17627 17628
refl 17594
law 17630
subst 17597 17593 17534 17629 17631
spec 17612 17584 17618
subst 17592 17594 17535 17632 17633
+ 16959 15550
+ 112 17635
+ 16970 15550
+ 127 17637
= 17638 128
= 17637 1
+ 51 16958
+ 51 17641
+ 51 17642
+ 51 17643
+ 127 17644
+ 51 16969
+ 51 17646
+ 51 17647
+ 51 17648
+ 519 17649
= 17650 1
+ 127 17643
+ 51 17652
+ 519 17648
+ 51 17654
= 17655 287
= 17654 1
+ 127 17642
+ 51 17658
+ 519 17647
+ 51 17660
= 17661 287
= 17660 1
+ 127 17641
+ 51 17664
+ 519 17646
+ 51 17666
= 17667 287
+ 519 287
+ 51 1240
= 17669 17670
spec 16995 51 16996
spec 17671 16958 17672
refl 17665
law 17674
subst 17668 17664 17582 17673 17675
spec 17671 17641 17672
subst 17663 17665 17583 17676 17677
refl 17659
law 17679
subst 17662 17658 17583 17678 17680
spec 17671 17642 17672
subst 17657 17659 17584 17681 17682
refl 17653
law 17684
subst 17656 17652 17584 17683 17685
spec 17671 17643 17672
subst 17651 17653 17585 17686 17687
+ 16958 15550
+ 127 17689
+ 16969 15550
+ 519 17691
= 17692 1240
= 17691 1
+ 51 16957
+ 51 17695
+ 51 17696
+ 51 17697
+ 127 17698
+ 51 16968
+ 51 17700
+ 51 17701
+ 51 17702
+ 519 17703
= 17704 1
+ 127 17697
+ 51 17706
+ 519 17702
+ 51 17708
= 17709 287
= 17708 1
+ 127 17696
+ 51 17712
+ 519 17701
+ 51 17714
= 17715 287
= 17714 1
+ 127 17695
+ 51 17718
+ 519 17700
+ 51 17720
= 17721 287
spec 17671 16957 17672
refl 17719
law 17724
subst 17722 17718 17641 17723 17725
spec 17671 17695 17672
subst 17717 17719 17642 17726 17727
refl 17713
law 17729
subst 17716 17712 17642 17728 17730
spec 17671 17696 17672
subst 17711 17713 17643 17731 17732
refl 17707
law 17734
subst 17710 17706 17643 17733 17735
spec 17671 17697 17672
subst 17705 17707 17644 17736 17737
+ 16957 15550
+ 127 17739
+ 16968 15550
+ 519 17741
= 17742 1240
= 17741 1
+ 51 127
+ 51 17745
+ 51 17746
+ 51 17747
+ 127 17748
+ 51 519
+ 51 17750
+ 51 17751
+ 51 17752
+ 519 17753
= 17754 1
+ 127 17747
+ 51 17756
+ 519 17752
+ 51 17758
= 17759 287
= 17758 1
+ 127 17746
+ 51 17762
+ 519 17751
+ 51 17764
= 17765 287
= 17764 1
+ 127 17745
+ 51 17768
+ 519 17750
+ 51 17770
= 17771 287
spec 17671 127 17672
refl 17769
law 17774
subst 17772 17768 17695 17773 17775
spec 17671 17745 17672
subst 17767 17769 17696 17776 17777
refl 17763
law 17779
subst 17766 17762 17696 17778 17780
spec 17671 17746 17672
subst 17761 17763 17697 17781 17782
refl 17757
law 17784
subst 17760 17756 17697 17783 17785
spec 17671 17747 17672
subst 17755 17757 17698 17786 17787
+ 127 15550
+ 127 17789
+ 519 15550
+ 519 17791
= 17792 1240
= 17791 1
+ 127 15549
+ 51 17795
+ 519 15549
+ 51 17797
= 17798 287
= 17797 1
+ 127 14669
+ 51 17801
+ 519 14669
+ 51 17803
= 17804 287
= 17803 1
+ 127 51
+ 51 17807
+ 519 51
+ 51 17809
= 17810 287
spec 17020 51 17021
refl 17808
law 17813
subst 17811 17807 17745 17812 17814
spec 17671 51 17672
subst 17806 17808 17746 17815 17816
refl 17802
law 17818
subst 17805 17801 17746 17817 17819
spec 17671 14669 17672
subst 17800 17802 17747 17820 17821
refl 17796
law 17823
subst 17799 17795 17747 17822 17824
spec 17671 15549 17672
subst 17794 17796 17748 17825 17826
refl 17790
law 17828
subst 17793 17789 17748 17827 17829
spec 17028 15550 17034
subst 17744 17790 17749 17830 17831
subst 17744 17749 17698 17788 17832
refl 17740
law 17834
subst 17743 17739 17698 17833 17835
spec 17043 15550 17044
subst 17694 17740 17699 17836 17837
subst 17694 17699 17644 17738 17838
refl 17690
law 17840
subst 17693 17689 17644 17839 17841
spec 17053 15550 17054
subst 17640 17690 17645 17842 17843
subst 17640 17645 17585 17688 17844
refl 17636
law 17846
subst 17639 17635 17585 17845 17847
+ 17477 1
+ 127 17051
= 17849 17850
+ 622 1
= 17852 17613
all 17853
spec 23 112 2647
spec 17854 16959 17855
spec 17851 15550 17856
subst 17581 17636 17586 17848 17857
subst 17581 17586 17535 17634 17858
refl 17577
law 17860
subst 17580 17576 17535 17859 17861
+ 17478 1
+ 112 17849
= 17863 17864
spec 16489 16960 16490
spec 17865 15550 17866
subst 17531 17577 17536 17862 17867
subst 17531 17536 17485 17575 17868
refl 17527
law 17870
subst 17530 17526 17485 17869 17871
+ 17479 1
+ 112 17863
= 17873 17874
spec 16489 16961 16490
spec 17875 15550 17876
subst 17481 17527 17486 17872 17877
subst 17481 17486 17473 17525 17878
+ 16962 1133
+ 17479 1133
= 17881 17873
refl 17880
law 17883
subst 17882 1133 15550 15653 17884
+ 1 1133
= 17460 17886
refl 17458
law 17888
subst 17887 16931 16962 17310 17889
subst 17475 17880 17476 17885 17890
subst 17475 17476 17473 17879 17891
subst 17474 17458 17473 17892 17889
+ 17 16987
+ 17 17894
+ 51 17895
+ 51 17896
+ 51 17897
+ 17745 17898
+ 127 16969
+ 112 17900
+ 112 17901
+ 51 17902
+ 51 17903
+ 51 17904
+ 17750 17905
= 17906 1
+ 127 17898
+ 51 17908
+ 519 17905
+ 51 17910
= 17911 287
= 17910 1
+ 127 17897
+ 51 17914
+ 519 17904
+ 51 17916
= 17917 287
= 17916 1
+ 127 17896
+ 51 17920
+ 519 17903
+ 51 17922
= 17923 287
= 17922 1
+ 127 17895
+ 51 17926
+ 519 17902
+ 51 17928
= 17929 287
= 17928 1
+ 127 17894
+ 17 17932
+ 519 17901
+ 112 17934
= 17935 113
= 17934 1
+ 17 16988
+ 519 17900
+ 112 17939
= 17940 113
refl 17938
law 17942
subst 17941 16988 16960 16998 17943
spec 17098 16987 17099
subst 17937 17938 16961 17944 17945
refl 17933
law 17947
subst 17936 17932 16961 17946 17948
spec 17098 17894 17099
subst 17931 17933 16962 17949 17950
refl 17927
law 17952
subst 17930 17926 16962 17951 17953
spec 17671 17895 17672
subst 17925 17927 17470 17954 17955
refl 17921
law 17957
subst 17924 17920 17470 17956 17958
spec 17671 17896 17672
subst 17919 17921 17471 17959 17960
refl 17915
law 17962
subst 17918 17914 17471 17961 17963
spec 17671 17897 17672
subst 17913 17915 17472 17964 17965
refl 17909
law 17967
subst 17912 17908 17472 17966 17968
+ 17750 1
= 17970 17670
spec 15572 127 15573
spec 17971 17898 17972
subst 17907 17909 17473 17969 17973
+ 17745 17456
+ 17750 17467
= 17976 17970
= 17467 1
+ 51 16718
+ 51 17979
+ 17085 17980
+ 17088 17747
= 17982 1
+ 51 17894
+ 51 17984
+ 51 17985
+ 17 17986
+ 51 17901
+ 51 17988
+ 51 17989
+ 112 17990
= 17991 1
+ 17 17985
+ 51 17993
+ 112 17989
+ 51 17995
= 17996 287
= 17995 1
+ 17 17984
+ 51 17999
+ 112 17988
+ 51 18001
= 18002 287
spec 16610 17894 16611
refl 18000
law 18005
subst 18003 17999 17896 18004 18006
spec 16610 17984 16611
subst 17998 18000 17897 18007 18008
refl 17994
law 18010
subst 17997 17993 17897 18009 18011
spec 16610 17985 16611
subst 17992 17994 17898 18012 18013
+ 17084 17980
+ 17 18015
+ 17087 17747
+ 112 18017
= 18018 113
= 18017 1
+ 51 16987
+ 51 18021
+ 51 18022
+ 17 18023
+ 51 17900
+ 51 18025
+ 51 18026
+ 112 18027
= 18028 1
+ 17 18022
+ 51 18030
+ 112 18026
+ 51 18032
= 18033 287
= 18032 1
+ 17 18021
+ 51 18036
+ 112 18025
+ 51 18038
= 18039 287
spec 16610 16987 16611
refl 18037
law 18042
subst 18040 18036 17984 18041 18043
spec 16610 18021 16611
subst 18035 18037 17985 18044 18045
refl 18031
law 18047
subst 18034 18030 17985 18046 18048
spec 16610 18022 16611
subst 18029 18031 17986 18049 18050
+ 16958 17980
+ 17 18052
+ 16969 17747
+ 112 18054
= 18055 113
= 18054 1
+ 51 17005
+ 51 18058
+ 51 18059
+ 127 18060
+ 127 16968
+ 51 18062
+ 51 18063
+ 51 18064
+ 519 18065
= 18066 1
+ 127 18059
+ 51 18068
+ 519 18064
+ 51 18070
= 18071 287
= 18070 1
+ 127 18058
+ 51 18074
+ 519 18063
+ 51 18076
= 18077 287
= 18076 1
+ 51 17006
+ 519 18062
+ 51 18081
= 18082 287
refl 18080
law 18084
subst 18083 17006 16987 17007 18085
spec 17671 17005 17672
subst 18079 18080 18021 18086 18087
refl 18075
law 18089
subst 18078 18074 18021 18088 18090
spec 17671 18058 17672
subst 18073 18075 18022 18091 18092
refl 18069
law 18094
subst 18072 18068 18022 18093 18095
spec 17671 18059 17672
subst 18067 18069 18023 18096 18097
+ 16957 17980
+ 127 18099
+ 16968 17747
+ 519 18101
= 18102 1240
= 18101 1
+ 51 2985
+ 51 18105
+ 51 18106
+ 127 18107
+ 127 519
+ 51 18109
+ 51 18110
+ 51 18111
+ 519 18112
= 18113 1
+ 127 18106
+ 51 18115
+ 519 18111
+ 51 18117
= 18118 287
= 18117 1
+ 127 18105
+ 51 18121
+ 519 18110
+ 51 18123
= 18124 287
= 18123 1
+ 51 17014
+ 519 18109
+ 51 18128
= 18129 287
refl 18127
law 18131
subst 18130 17014 17005 17015 18132
spec 17671 2985 17672
subst 18126 18127 18058 18133 18134
refl 18122
law 18136
subst 18125 18121 18058 18135 18137
spec 17671 18105 17672
subst 18120 18122 18059 18138 18139
refl 18116
law 18141
subst 18119 18115 18059 18140 18142
spec 17671 18106 17672
subst 18114 18116 18060 18143 18144
+ 127 17980
+ 127 18146
+ 519 17747
+ 519 18148
= 18149 1240
= 18148 1
+ 127 17979
+ 51 18152
+ 519 17746
+ 51 18154
= 18155 287
= 18154 1
+ 127 16718
+ 51 18158
+ 519 17745
+ 51 18160
= 18161 287
= 18160 1
+ 51 2584
+ 51 3123
= 18165 287
refl 18164
law 18167
subst 18166 2584 2985 17022 18168
spec 17671 112 17672
subst 18163 18164 18105 18169 18170
refl 18159
law 18172
subst 18162 18158 18105 18171 18173
spec 17671 16718 17672
subst 18157 18159 18106 18174 18175
refl 18153
law 18177
subst 18156 18152 18106 18176 18178
spec 17671 17979 17672
subst 18151 18153 18107 18179 18180
refl 18147
law 18182
subst 18150 18146 18107 18181 18183
spec 17028 17980 17034
subst 18104 18147 18108 18184 18185
subst 18104 18108 18060 18145 18186
refl 18100
law 18188
subst 18103 18099 18060 18187 18189
spec 17043 17980 17044
subst 18057 18100 18061 18190 18191
subst 18057 18061 18023 18098 18192
refl 18053
law 18194
subst 18056 18052 18023 18193 18195
+ 17087 1
+ 112 17041
= 18197 18198
spec 16489 16958 16490
spec 18199 17980 18200
subst 18020 18053 18024 18196 18201
subst 18020 18024 17986 18051 18202
refl 18016
law 18204
subst 18019 18015 17986 18203 18205
+ 17088 1
+ 112 18197
= 18207 18208
spec 16489 17084 16490
spec 18209 17980 18210
subst 17983 18016 17987 18206 18211
subst 17983 17987 17898 18014 18212
+ 17085 17455
+ 17088 17466
= 18215 18207
= 17466 1
+ 112 15549
= 17795 1
+ 112 14669
+ 51 18220
= 17802 287
= 17801 1
+ 51 16734
= 17808 287
= 128 17076
spec 15 112 2647
spec 18226 51 18227
refl 18224
law 18229
subst 18225 16734 16718 18228 18230
spec 17612 51 17618
subst 18223 18224 17979 18231 18232
refl 18221
law 18234
subst 18222 18220 17979 18233 18235
spec 17612 14669 17618
subst 18219 18221 17980 18236 18237
= 17466 128
refl 17455
law 18240
subst 18239 1132 15549 15648 18241
subst 18217 18218 17980 18238 18242
refl 18214
law 18244
subst 18216 17455 17980 18243 18245
+ 1 17466
= 17467 18247
= 17465 1
+ 16958 1535
+ 16969 16936
= 18251 17041
refl 18250
law 18253
subst 18252 1535 17079 17218 18254
= 17465 17222
= 17464 1
= 17464 17296
refl 17453
law 18259
subst 18258 1132 15549 15648 18260
subst 18257 17229 16958 17280 18261
refl 17454
law 18263
subst 18256 17453 16958 18262 18264
subst 18249 18250 17106 18255 18265
subst 18249 17106 17085 17179 18266
refl 17456
law 18268
subst 18248 17454 17085 18267 18269
subst 17978 18214 17981 18246 18270
subst 17978 17981 17898 18213 18271
refl 17975
law 18273
subst 17977 17456 17898 18272 18274
+ 1 17467
= 17468 18276
= 707 1
= 1 17809
= 17809 1
+ 127 0
s 18281
+ 519 0
s 18283
= 18284 193
add0 127
law 18286
refl 18282
law 18288
subst 18285 18281 127 18287 18289
addS 127 0
law 18291
subst 18280 18282 705 18290 18292
refl 17807
law 18294
subst 18279 17807 705 18293 18295
subst 18278 17807 17745 17812 18296
refl 17457
law 18298
subst 18277 705 17745 18297 18299
subst 17469 17975 17899 18275 18300
subst 17469 17899 17473 17974 18301
subst 17469 17473 17458 17893 18302
mp 17459 17463 18303
intro 18304
subst 16928 16931 659 17452 18305
mp 1138 2647 18306
= 240 1231
imp 18308 89
all 18309
imp 18310 89
imp 3152 1075
imp 18311 18312
spec 13696 705 13697
spec 18313 1149 18314
imp 121 14287
spec 175 5 2647
spec 18316 127 18317
imp 3176 89
imp 3219 18319
+ 233 112
= 1 18321
imp 13689 18322
= 25 127
imp 18324 89
all 18325
imp 18326 89
imp 18327 16407
imp 18328 89
imp 18323 18329
imp 18330 89
imp 779 200
imp 18332 89
imp 18331 18333
all 18334
spec 1102 5 2647
spec 18335 1 18336
spec 1100 127 18337
mp 1131 18338 2647
mp 3219 2647 2647
intro 18340
intro 18341
mp 18320 18339 18342
intro 18343
dne 18344
mp 3219 18318 18345
mp 13606 18315 18346
mp 1138 18347 18306
mp 1142 2647 18348
= 7 707
imp 18350 89
all 18351
imp 18352 89
imp 3152 186
imp 13740 18354
spec 13726 705 13727
spec 18355 1149 18356
spec 175 1 2647
spec 174 127 18358
mp 3176 2647 2647
intro 18360
intro 18361
mp 18320 18339 18362
intro 18363
dne 18364
mp 3176 18359 18365
mp 18353 18357 18366
mp 1138 18367 18306
mp 1146 2647 18368
= 1134 1
+ 16937 1
+ 18371 1133
= 18372 15775
= 1 127
refl 112
law 18375
subst 18374 112 0 2647 18376
+ 16935 16933
+ 18378 0
+ 18379 1133
= 18380 15775
= 1 112
refl 17
law 18383
subst 18382 17 0 2647 18384
* 1104 0
+ 16935 18386
+ 18387 0
+ 18388 1133
= 18389 1
= 1 15775
= 15775 1
+ 16959 1133
+ 16970 1133
= 18394 17051
refl 18393
law 18396
subst 18395 1133 15550 15653 18397
= 15775 17886
= 15774 1
* 14669 16957
* 14669 16968
= 18402 1
+ 16957 16957
spec 17028 16957 17034
+ 17354 17354
+ 17356 17356
= 18407 1
+ 16957 17354
+ 16968 17356
= 18410 17026
refl 18409
law 18412
subst 18411 17354 16957 17368 18413
= 18407 17372
refl 18406
law 18416
subst 18415 17354 16957 17368 18417
subst 18408 18409 18404 18414 18418
spec 17209 16957 17210
subst 18403 18406 18404 18419 18420
subst 18403 18404 16959 18405 18421
* 14669 1119
* 14669 1109
= 18424 17207
refl 18423
law 18426
subst 18425 1119 16957 17418 18427
* 1 1109
= 15774 18429
refl 1150
law 18431
subst 18430 1104 14669 14688 18432
subst 18400 18423 18401 18428 18433
subst 18400 18401 16959 18422 18434
refl 1151
law 18436
subst 18399 1150 16959 18435 18437
subst 18392 18393 17635 18398 18438
subst 18392 17635 17585 17845 18439
subst 18391 1151 17585 18440 18437
= 18389 17886
+ 16929 18386
+ 18443 0
= 18388 1
+ 16959 0
add0 16959
law 18447
+ 1 0
= 18388 18449
= 18387 1
+ 16959 18386
+ 16970 18386
= 18453 17051
= 18386 1
* 14669 0
mul0 14669
law 18457
* 1 0
= 18386 18459
refl 18386
law 18461
subst 18460 1104 14669 14688 18462
subst 18455 18456 0 18458 18463
refl 18452
law 18465
subst 18454 18386 0 18464 18466
+ 1 18386
= 18387 18468
refl 18443
law 18470
subst 18469 16929 16959 17301 18471
subst 18451 18452 18446 18467 18472
subst 18451 18446 16959 18448 18473
refl 18444
law 18475
subst 18450 18443 16959 18474 18476
subst 18445 18446 16959 18448 18477
+ 18444 1133
refl 18479
law 18480
subst 18442 18444 16959 18478 18481
subst 18390 18393 17635 18398 18482
subst 18390 17635 17585 17845 18483
subst 18390 17585 1151 18441 18484
subst 18381 0 17 18385 18485
subst 18373 0 112 18377 18486
= 1134 17886
refl 1149
law 18489
subst 18488 659 16931 17449 18490
subst 18370 17458 1151 18487 18491
intro 18492
intro 18493
mp 1154 2647 18494
= 18372 15781
= 18380 15781
subst 18382 17 51 2647 18384
* 1104 51
+ 16935 18499
+ 18500 0
+ 18501 1133
= 18502 1
+ 51 17585
+ 51 18504
= 1 15781
= 15781 1
+ 17583 15550
+ 17588 15550
= 18509 1
+ 17582 15550
+ 51 18511
+ 17587 15550
+ 51 18513
= 18514 287
= 18513 1
+ 51 17635
+ 51 17637
= 18518 287
refl 18517
law 18520
subst 18519 17635 17585 17845 18521
+ 17587 1
+ 51 17051
= 18523 18524
spec 15572 16959 15573
spec 18525 15550 18526
subst 18516 18517 18504 18522 18527
refl 18512
law 18529
subst 18515 18511 18504 18528 18530
+ 17588 1
+ 51 18523
= 18532 18533
spec 15572 17582 15573
spec 18534 15550 18535
subst 18510 18512 18505 18531 18536
+ 17583 1133
+ 17588 1133
= 18539 18532
refl 18538
law 18541
subst 18540 1133 15550 15653 18542
= 15781 17886
= 15780 1
* 14669 17695
* 14669 17700
= 18547 1
+ 17695 17695
+ 17700 17700
= 18550 1
+ 16957 17695
+ 51 18552
+ 16968 17700
+ 51 18554
= 18555 287
= 18554 1
+ 127 17718
+ 519 17720
= 18559 1240
refl 18558
law 18561
subst 18560 17718 17641 17723 18562
spec 17028 17695 17034
subst 18557 18558 17664 18563 18564
subst 18557 17664 17582 17673 18565
refl 18553
law 18567
subst 18556 18552 17582 18566 18568
+ 17700 1
+ 51 17026
= 18570 18571
spec 15572 16957 15573
spec 18572 17695 18573
subst 18551 18553 17583 18569 18574
* 51 17695
+ 18576 18576
* 51 17700
+ 18578 18578
= 18579 1
+ 17695 18576
+ 17700 18578
= 18582 18570
= 18578 1
+ 288 17354
+ 288 17356
= 18586 1
+ 51 17354
+ 51 17356
= 18589 287
refl 18588
law 18591
subst 18590 17354 16957 17368 18592
= 18586 17372
refl 18585
law 18595
subst 18594 288 51 16814 18596
subst 18587 18588 17695 18593 18597
spec 16821 16957 16828
subst 18584 18585 17695 18598 18599
refl 18581
law 18601
subst 18583 18576 17695 18600 18602
+ 1 18578
= 18579 18604
refl 18577
law 18606
subst 18605 18576 17695 18600 18607
subst 18580 18581 18549 18603 18608
spec 17209 17695 17210
subst 18548 18577 18549 18609 18610
subst 18548 18549 17583 18575 18611
* 14669 1156
* 14669 15779
= 18614 17207
= 15779 1
+ 16957 51
+ 16968 51
= 18618 1
+ 127 17807
+ 519 17809
= 18621 1240
refl 18620
law 18623
subst 18622 17807 17745 17812 18624
spec 17028 51 17034
subst 18619 18620 17768 18625 18626
subst 18619 17768 17695 17773 18627
+ 1 51
= 15779 18629
refl 1156
law 18631
subst 18630 1119 16957 17418 18632
subst 18616 18617 17695 18628 18633
refl 18613
law 18635
subst 18615 1156 17695 18634 18636
* 1 15779
= 15780 18638
refl 1157
law 18640
subst 18639 1104 14669 14688 18641
subst 18545 18613 18546 18637 18642
subst 18545 18546 17583 18612 18643
refl 1158
law 18645
subst 18544 1157 17583 18644 18646
subst 18507 18538 18508 18543 18647
subst 18507 18508 18505 18537 18648
subst 18506 1158 18505 18649 18646
= 18502 17886
+ 16929 18499
+ 18652 0
= 18501 1
+ 17583 0
add0 17583
law 18656
= 18501 18449
= 18500 1
+ 16959 14669
+ 16970 14669
= 18661 1
+ 16958 14669
+ 127 18663
+ 16969 14669
+ 519 18665
= 18666 1240
= 18665 1
+ 16957 14669
+ 127 18669
+ 16968 14669
+ 519 18671
= 18672 1240
= 18671 1
+ 127 17801
+ 519 17803
= 18676 1240
refl 18675
law 18678
subst 18677 17801 17746 17817 18679
spec 17028 14669 17034
subst 18674 18675 17762 18680 18681
subst 18674 17762 17696 17778 18682
refl 18670
law 18684
subst 18673 18669 17696 18683 18685
spec 17043 14669 17044
subst 18668 18670 17712 18686 18687
subst 18668 17712 17642 17728 18688
refl 18664
law 18690
subst 18667 18663 17642 18689 18691
spec 17053 14669 17054
subst 18662 18664 17658 18692 18693
subst 18662 17658 17583 17678 18694
+ 16959 18499
+ 16970 18499
= 18697 17051
= 18499 1
* 14669 51
= 18700 1
+ 288 288
= 18702 1
+ 51 288
= 18704 287
refl 18704
law 18706
subst 18705 288 51 16814 18707
+ 1 288
= 18702 18709
refl 18702
law 18711
subst 18710 288 51 16814 18712
subst 18703 18704 14669 18708 18713
spec 17209 51 17210
subst 18701 18702 14669 18714 18715
= 18499 52
refl 18499
law 18718
subst 18717 1104 14669 14688 18719
subst 18699 18700 14669 18716 18720
refl 18696
law 18722
subst 18698 18499 14669 18721 18723
+ 1 18499
= 18500 18725
refl 18652
law 18727
subst 18726 16929 16959 17301 18728
subst 18659 18696 18660 18724 18729
subst 18659 18660 17583 18695 18730
refl 18653
law 18732
subst 18658 18652 17583 18731 18733
subst 18654 18655 17583 18657 18734
+ 18653 1133
refl 18736
law 18737
subst 18651 18653 17583 18735 18738
subst 18503 18538 18508 18543 18739
subst 18503 18508 18505 18537 18740
subst 18503 18505 1158 18650 18741
subst 18497 51 17 18498 18742
subst 18496 0 112 18377 18743
subst 18370 17458 1158 18744 18491
intro 18745
intro 18746
mp 1161 2647 18747
= 18372 15787
subst 18374 112 51 2647 18376
+ 18378 51
+ 18751 1133
= 18752 15787
+ 18387 51
+ 18754 1133
= 18755 1
= 1 15787
= 15787 1
+ 17582 1133
+ 17587 1133
= 18760 18523
refl 18759
law 18762
subst 18761 1133 15550 15653 18763
= 15787 17886
= 15786 1
+ 16959 51
+ 16970 51
= 18768 1
+ 16958 51
+ 127 18770
+ 16969 51
+ 519 18772
= 18773 1240
= 18772 1
+ 127 18617
+ 519 18618
= 18777 1240
refl 18776
law 18779
subst 18778 18617 17695 18628 18780
spec 17043 51 17044
subst 18775 18776 17718 18781 18782
subst 18775 17718 17641 17723 18783
refl 18771
law 18785
subst 18774 18770 17641 18784 18786
spec 17053 51 17054
subst 18769 18771 17664 18787 18788
subst 18769 17664 17582 17673 18789
= 15786 18629
refl 1163
law 18792
subst 18791 1150 16959 18435 18793
subst 18766 18767 17582 18790 18794
refl 1164
law 18796
subst 18765 1163 17582 18795 18797
subst 18758 18759 18511 18764 18798
subst 18758 18511 18504 18528 18799
subst 18757 1164 18504 18800 18797
= 18755 17886
+ 18443 51
= 18754 1
= 18754 18629
refl 18803
law 18806
subst 18805 18443 16959 18474 18807
subst 18804 18767 17582 18790 18808
+ 18803 1133
refl 18810
law 18811
subst 18802 18803 17582 18809 18812
subst 18756 18759 18511 18764 18813
subst 18756 18511 18504 18528 18814
subst 18756 18504 1164 18801 18815
subst 18753 0 17 18385 18816
subst 18749 51 112 18750 18817
subst 18370 17458 1164 18818 18491
intro 18819
intro 18820
mp 1167 2647 18821
= 18372 15792
= 18752 15792
+ 18500 51
+ 18825 1133
= 18826 1
+ 51 18505
= 1 15792
= 15792 1
+ 17584 15550
+ 17589 15550
= 18832 1
+ 51 18508
+ 51 18509
= 18835 287
refl 18834
law 18837
subst 18836 18508 18505 18537 18838
+ 17589 1
+ 51 18532
= 18840 18841
spec 15572 17583 15573
spec 18842 15550 18843
subst 18833 18834 18828 18839 18844
+ 17584 1133
+ 17589 1133
= 18847 18840
refl 18846
law 18849
subst 18848 1133 15550 15653 18850
= 15792 17886
= 15791 1
+ 17583 51
+ 17588 51
= 18855 1
+ 17582 51
+ 51 18857
+ 17587 51
+ 51 18859
= 18860 287
= 18859 1
+ 51 18767
+ 51 18768
= 18864 287
refl 18863
law 18866
subst 18865 18767 17582 18790 18867
spec 18525 51 18526
subst 18862 18863 17583 18868 18869
refl 18858
law 18871
subst 18861 18857 17583 18870 18872
spec 18534 51 18535
subst 18856 18858 17584 18873 18874
= 15791 18629
refl 1168
law 18877
subst 18876 1157 17583 18644 18878
subst 18853 18854 17584 18875 18879
refl 1169
law 18881
subst 18852 1168 17584 18880 18882
subst 18830 18846 18831 18851 18883
subst 18830 18831 18828 18845 18884
subst 18829 1169 18828 18885 18882
= 18826 17886
+ 18652 51
= 18825 1
= 18825 18629
refl 18888
law 18891
subst 18890 18652 17583 18731 18892
subst 18889 18854 17584 18875 18893
+ 18888 1133
refl 18895
law 18896
subst 18887 18888 17584 18894 18897
subst 18827 18846 18831 18851 18898
subst 18827 18831 18828 18845 18899
subst 18827 18828 1169 18886 18900
subst 18824 51 17 18498 18901
subst 18823 51 112 18750 18902
subst 18370 17458 1169 18903 18491
intro 18904
intro 18905
mp 1172 18822 18906
intro 18907
mp 1175 18748 18908
intro 18909
mp 1178 18495 18910
intro 18911
mp 1181 18369 18912
intro 18913
mp 1184 18349 18914
intro 18915
mp 1187 18307 18916
intro 18917
intro 18918
intro 18919
intro 18920
gen 18921
gen 18922
gen 18923
gen 18924
gen 18925
gen 18926
gen 18927
mp 1200 16923 18928
intro 18929
imp 354 89
= 1 5
mp 907 2647 2647
intro 18933
intro 18934
mp 909 2647 18935
intro 18936
dne 18937
imp 13693 89
imp 18939 518
spec 225 17 2647
spec 18940 5 18941
mp 18931 18942 2647
mp 530 18938 18943
refl 1
law 18945
subst 18932 1 905 18944 18946
+ 17 2552
= 18948 905
= 113 1022
imp 18950 89
spec 18951 2552 2647
+ 112 16412
= 18953 1
+ 5 16422
= 1022 1
+ 16422 5
+ 16460 17
= 18958 1
+ 5 227
+ 17 18960
+ 112 25
+ 17 113
= 18962 18963
spec 16471 5 16472
spec 18964 227 18965
= 18953 113
spec 16432 5 16433
refl 18948
law 18969
subst 18967 2552 18960 18968 18970
spec 16485 5 16491
subst 18959 18948 18961 18971 18972
subst 18959 18961 18955 18966 18973
= 1022 42
refl 905
law 18976
subst 18975 904 16422 16434 18977
subst 18956 18957 18955 18974 18978
subst 1043 905 18955 18979 18977
subst 18954 18961 18955 18966 18971
subst 18954 18955 905 18980 18981
mp 18949 18952 18982
intro 18983
subst 779 905 1 18947 18984
mp 121 2647 18985
+ 5 904
= 18987 905
= 25 1022
imp 18989 89
spec 18990 904 2647
+ 17 1021
= 18992 1
= 18992 25
refl 18987
law 18995
subst 18994 904 16422 16434 18996
subst 18993 18955 905 18980 18997
mp 18988 18991 18998
intro 18999
subst 121 905 1 18947 19000
mp 108 18986 19001
intro 19002
mp 1099 2647 19003
intro 19004
mp 903 2647 2647
intro 19006
intro 19007
mp 909 2647 19008
intro 19009
dne 19010
mp 354 19011 2647
subst 18932 1 901 19012 18946
+ 17 233
= 19014 901
= 113 1014
imp 19016 89
spec 19017 233 2647
spec 16451 233 16452
mp 19015 19018 19019
intro 19020
subst 779 901 1 19013 19021
mp 121 2647 19022
= 228 1014
imp 19024 89
all 19025
imp 19026 89
= 25 227
imp 19028 89
all 19029
imp 19030 89
= 113 911
imp 19032 89
all 19033
imp 19034 89
imp 916 121
imp 19035 19036
= 128 17
imp 19038 89
all 19039
imp 19040 89
imp 108 779
imp 19041 19042
all 19043
spec 125 5 2647
spec 19044 233 19045
spec 19037 901 19046
spec 273 5 2647
mp 19031 19047 19048
= 901 901
spec 19025 17 2647
refl 901
law 19052
mp 19050 19051 19053
intro 19054
mp 19027 19049 19055
subst 121 901 1 19013 19056
mp 108 19023 19057
intro 19058
mp 1099 2647 19059
intro 19060
mp 18931 19005 19061
intro 19062
dne 19063
intro 19064
gen 19065
gen 19066
gen 19067
mp 1103 18930 19068
intro 19069
= 25 0
imp 19071 89
all 19072
imp 19073 89
spec 279 5 2647
imp 18331 779
all 19076
spec 1056 5 2647
spec 19077 1 19078
spec 1054 0 19079
mp 1091 19080 2647
mp 19074 19075 19081
mp 1092 2647 19082
spec 279 1 2647
imp 18331 108
all 19085
spec 1060 5 2647
spec 19086 1 19087
spec 1058 0 19088
mp 1091 19089 2647
mp 278 19084 19090
mp 191 19083 19091
intro 19092
intro 19093
gen 19094
gen 19095
mp 1097 19070 19096
intro 19097
mp 530 18938 2647
subst 18932 1 905 19099 18946
= 16719 1022
imp 19101 89
all 19102
imp 19103 89
= 240 16718
imp 19105 89
all 19106
imp 19107 89
= 706 17745
imp 19109 89
all 19110
imp 19111 89
+ 17745 1
= 19113 5
imp 19114 89
all 19115
imp 19116 89
imp 19117 13693
imp 19112 19118
spec 16395 16716 16396
spec 19119 905 19120
= 168 16716
imp 16731 13693
spec 110 168 2647
spec 19123 16716 19124
mp 19122 19125 16751
mp 19108 19121 19126
+ 911 1062
+ 19128 1
= 19129 1022
imp 19130 89
all 19131
imp 19132 89
= 16719 19128
imp 19134 89
all 19135
imp 19136 89
+ 958 2584
= 19113 19138
imp 19139 89
all 19140
imp 19141 89
+ 19138 1
= 19143 5
imp 19144 89
all 19145
imp 19146 89
imp 19147 19117
imp 19142 19148
= 17970 17
imp 19150 89
all 19151
imp 19152 89
= 17970 5
imp 19154 89
all 19155
imp 19156 89
imp 108 19157
imp 19153 19158
all 19159
+ 227 18
spec 125 16716 2647
spec 19160 19161 19162
spec 19149 905 19163
= 113 1062
imp 19165 89
all 19166
imp 19167 89
= 287 911
imp 19169 89
all 19170
imp 19171 89
= 287 958
imp 19173 89
all 19174
imp 19175 89
+ 958 5
= 19113 19177
imp 19178 89
all 19179
imp 19180 89
imp 779 19181
imp 19176 19182
= 287 1245
imp 19184 89
all 19185
imp 19186 89
+ 16716 1
+ 1245 5
= 19188 19189
imp 19190 89
all 19191
imp 19192 89
imp 108 19193
imp 19187 19194
all 19195
= 19188 135
imp 19197 89
all 19198
imp 19199 89
imp 108 19200
imp 640 19201
all 19202
all 19203
spec 144 51 2647
spec 19204 227 19205
spec 19196 17 19206
spec 19183 18 19207
imp 779 362
imp 514 19209
imp 108 362
imp 409 19211
all 19212
spec 125 51 2647
spec 19213 17 19214
spec 19210 227 19215
= 0 17
imp 19217 89
= 2 112
imp 19219 89
all 19220
imp 19221 89
= 0 1
imp 19223 89
imp 19224 362
imp 97 19225
spec 210 0 2647
spec 19226 17 19227
spec 97 17 2647
mp 19222 19228 19229
+ 1870 17
= 19231 0
+ 281 0
+ 19233 1
= 19234 0
subst 121 17 0 2647 2647
mp 19074 19075 19236
subst 14364 5 0 19237 14366
+ 19233 0
= 19239 1
+ 0 0
add0 0
law 19242
= 19239 18449
= 19233 1
= 19233 18449
mul0 0
law 19247
refl 19233
law 19249
subst 19246 281 0 19248 19250
subst 19245 19241 0 19243 19251
refl 19239
law 19253
subst 19244 19233 0 19252 19254
subst 19240 19241 0 19243 19255
subst 19235 0 5 19238 19256
subst 19232 0 17 18385 19257
subst 104 905 0 19258 19099
mp 191 2647 19259
intro 19260
subst 191 0 17 2647 16264
mp 1148 19261 19262
intro 19263
mp 19218 19230 19264
mp 640 19216 19265
spec 273 17 2647
mp 19035 19266 19267
mp 19172 19208 19268
= 18 18
spec 19166 5 2647
refl 18
law 19272
mp 19270 19271 19273
intro 19274
mp 19168 19269 19275
mp 19137 19164 19276
= 19161 905
= 19128 1
imp 19279 19147
spec 110 19161 2647
spec 19280 905 19281
+ 227 995
+ 911 2560
= 19284 1
+ 911 25
+ 17 912
= 19286 19287
spec 16444 5 16445
spec 19288 17 19289
subst 19285 18987 18955 18997 19290
= 19128 912
spec 16451 5 16452
refl 19161
law 19294
subst 19292 18 995 19293 19295
subst 19279 19283 18955 19291 19296
subst 19279 18955 905 18980 19297
mp 19278 19282 19298
mp 19133 19277 19299
mp 19104 19127 19300
subst 13693 905 1 19100 19301
intro 19302
mp 530 19303 18943
mp 1075 2647 19304
intro 19305
= 16719 1014
imp 19307 89
all 19308
imp 19309 89
spec 19119 901 19120
mp 19108 19311 19126
+ 1014 1
= 19313 1014
imp 19314 89
all 19315
imp 19316 89
= 19113 951
imp 19318 89
all 19319
imp 19320 89
+ 951 1
= 19322 5
imp 19323 89
all 19324
imp 19325 89
imp 19326 19117
imp 19321 19327
spec 19160 901 19162
spec 19328 901 19329
= 287 227
imp 19331 89
all 19332
imp 19333 89
= 19113 16476
imp 19335 89
all 19336
imp 19337 89
imp 779 19338
imp 19172 19339
= 19188 19177
imp 19341 89
all 19342
imp 19343 89
imp 108 19344
imp 19176 19345
all 19346
spec 19204 233 19205
spec 19347 17 19348
spec 19340 17 19349
imp 121 362
imp 640 19351
spec 19213 5 19214
spec 19352 233 19353
= 0 5
imp 19355 89
spec 19226 5 19227
mp 13679 19357 13701
imp 121 13693
imp 1013 19359
spec 16395 5 16396
spec 19360 17 19361
mp 354 19362 2647
subst 14364 5 0 2647 14366
subst 518 0 5 19364 19229
mp 530 19363 19365
mp 16391 16392 19366
intro 19367
subst 191 0 5 2647 16264
mp 1092 19368 19369
intro 19370
mp 19356 19358 19371
mp 409 19354 19372
mp 19031 19373 19048
mp 19334 19350 19374
spec 92 17 2647
mp 11990 19375 19376
mp 19310 19330 19377
= 1014 1
imp 19379 19326
spec 110 901 2647
spec 19380 901 19381
mp 19050 19382 19053
mp 19317 19378 19383
mp 19310 19312 19384
subst 13693 901 1 19013 19385
mp 1075 2647 19386
intro 19387
mp 18931 19306 19388
intro 19389
dne 19390
intro 19391
intro 19392
gen 19393
gen 19394
gen 19395
mp 1080 19098 19396
intro 19397
= 1063 1022
imp 19399 89
all 19400
imp 19401 89
= 1063 1062
imp 19403 89
all 19404
imp 19405 89
= 2585 2584
imp 19407 89
all 19408
imp 19409 89
imp 3244 3244
imp 19410 19411
= 3124 17
imp 19413 89
all 19414
imp 19415 89
imp 108 3128
imp 19416 19417
all 19418
spec 125 18 2647
spec 19419 18 19420
spec 19412 905 19421
= 1062 1
imp 19423 3244
spec 110 18 2647
spec 19424 18 19425
mp 19270 19426 19273
mp 19406 19422 19427
= 1063 19128
imp 19429 89
all 19430
imp 19431 89
= 2585 19138
imp 19433 89
all 19434
imp 19435 89
imp 19147 3244
imp 19436 19437
spec 19419 19161 19420
spec 19438 905 19439
+ 18 227
= 19441 19161
spec 19430 227 2647
+ 1062 911
= 19444 1
= 1 19128
subst 19446 19161 18955 19297 19295
+ 995 227
+ 2560 1
= 19449 18963
= 159 16465
all 19451
spec 23 5 2647
spec 19452 17 19453
spec 19450 227 19454
= 19444 16431
refl 19441
law 19457
subst 19456 18 995 19293 19458
subst 19445 19448 18955 19455 19459
subst 19445 18955 19161 19447 19460
mp 19442 19443 19461
intro 19462
mp 19432 19440 19463
mp 19133 19464 19299
mp 19402 19428 19465
subst 3244 905 1 19100 19466
intro 19467
mp 530 19468 18943
mp 1067 2647 19469
intro 19470
= 19449 1014
imp 19472 89
all 19473
imp 19474 89
= 1063 2560
imp 19476 89
all 19477
imp 19478 89
= 2585 2985
imp 19480 89
all 19481
imp 19482 89
+ 2985 1
= 19484 5
imp 19485 89
all 19486
imp 19487 89
imp 19488 3244
imp 19483 19489
spec 19419 995 19420
spec 19490 901 19491
= 18 995
spec 19424 995 19425
mp 19493 19494 19293
mp 19479 19492 19495
= 19484 951
imp 19497 89
all 19498
imp 19499 89
imp 19326 19488
imp 19500 19501
+ 18109 1
= 19503 17
imp 19504 89
all 19505
imp 19506 89
= 19503 5
imp 19508 89
all 19509
imp 19510 89
imp 108 19511
imp 19507 19512
all 19513
spec 125 995 2647
spec 19514 901 19515
spec 19502 901 19516
= 19484 16476
imp 19518 89
all 19519
imp 19520 89
imp 779 19521
imp 19035 19522
= 128 958
imp 19524 89
all 19525
imp 19526 89
= 134 19177
imp 19528 89
all 19529
imp 19530 89
imp 108 19531
imp 19527 19532
all 19533
= 1240 112
imp 19535 89
all 19536
imp 19537 89
= 3247 135
imp 19539 89
all 19540
imp 19541 89
imp 108 19542
imp 19538 19543
all 19544
all 19545
spec 144 5 2647
spec 19546 233 19547
spec 19534 17 19548
spec 19523 17 19549
mp 19031 19550 19048
mp 11990 19551 19376
mp 19475 19517 19552
mp 19317 19553 19383
mp 19475 19496 19554
subst 3244 901 1 19013 19555
mp 1067 2647 19556
intro 19557
mp 18931 19471 19558
intro 19559
dne 19560
intro 19561
gen 19562
gen 19563
gen 19564
mp 1071 19398 19565
intro 19566
subst 121 905 1 19100 19000
intro 19568
mp 530 19569 18943
mp 108 2647 19570
intro 19571
mp 108 2647 19057
intro 19573
mp 18931 19572 19574
intro 19575
dne 19576
intro 19577
gen 19578
gen 19579
gen 19580
mp 1061 19567 19581
intro 19582
= 15446 1022
imp 19584 89
all 19585
imp 19586 89
= 113 1021
imp 19588 89
all 19589
imp 19590 89
= 128 959
imp 19592 89
all 19593
imp 19594 89
= 3177 5
imp 19596 89
all 19597
imp 19598 89
imp 19599 779
imp 19595 19600
= 1240 17
imp 19602 89
all 19603
imp 19604 89
imp 108 3102
imp 19605 19606
all 19607
spec 125 17 2647
spec 19608 904 19609
spec 19601 905 19610
= 16422 904
spec 19589 227 2647
= 1 1021
refl 904
law 19615
subst 19614 904 16422 16434 19616
mp 19612 19613 19617
intro 19618
mp 19591 19611 19619
= 905 905
spec 19585 5 2647
mp 19621 19622 18977
intro 19623
mp 19587 19620 19624
subst 779 905 1 19100 19625
intro 19626
mp 530 19627 18943
mp 121 2647 19628
intro 19629
intro 19023
mp 18931 19630 19631
intro 19632
dne 19633
intro 19634
gen 19635
gen 19636
gen 19637
mp 1057 19583 19638
intro 19639
imp 1013 89
mp 1044 2647 2647
intro 19642
intro 19643
mp 1046 2647 19644
intro 19645
dne 19646
mp 1020 19647 2647
subst 18932 1 1022 19648 18946
mp 1037 2647 2647
intro 19650
intro 19651
mp 1039 2647 19652
intro 19653
dne 19654
mp 1020 19655 2647
subst 1514 1022 1 19649 19656
intro 19657
imp 3146 89
imp 19659 3176
spec 225 112 2647
spec 19660 17 19661
mp 19641 19662 2647
mp 1020 19658 19663
mp 104 2647 19664
intro 19665
mp 1042 2647 2647
intro 19667
intro 19668
mp 1046 2647 19669
intro 19670
dne 19671
mp 1013 19672 2647
subst 18932 1 1014 19673 18946
mp 1035 2647 2647
intro 19675
intro 19676
mp 1039 2647 19677
intro 19678
dne 19679
mp 1013 19680 2647
subst 1514 1014 1 19674 19681
mp 104 2647 19682
intro 19683
mp 19641 19666 19684
intro 19685
dne 19686
intro 19687
intro 19688
gen 19689
gen 19690
gen 19691
gen 19692
mp 1053 19640 19693
intro 19694
= 706 127
imp 19696 89
all 19697
imp 19698 89
spec 181 112 2647
imp 779 3146
imp 950 19701
spec 16690 17 16691
spec 19702 112 19703
mp 1013 19704 2647
mp 1020 19705 2647
mp 19699 19700 19706
intro 19707
dne 19708
intro 19709
mp 1016 2647 19710
= 2552 1
+ 233 995
+ 1081 16450
= 19714 960
subst 18374 112 5 2647 18376
subst 14364 5 112 19716 14366
= 19138 1
+ 17 16460
= 960 1
+ 127 958
+ 19721 112
= 19722 1
+ 17 911
+ 112 19724
+ 127 113
+ 112 128
= 19726 19727
spec 17616 17 17617
spec 19728 911 19729
+ 958 112
+ 127 19731
= 19732 128
+ 1 958
= 2963 19734
spec 15 911 2647
spec 19735 17 19736
refl 18953
law 19738
subst 19733 16412 19724 19737 19739
+ 19721 1
+ 127 2963
= 19741 19742
spec 17854 911 17855
spec 19743 17 19744
subst 19723 18953 19725 19740 19745
subst 19723 19725 19719 19730 19746
= 960 16450
spec 19735 112 19736
refl 1022
law 19750
subst 19748 1021 16460 19749 19751
subst 19720 18958 19719 19747 19752
subst 961 1022 19719 19753 19751
+ 958 2985
= 19755 1
+ 112 959
= 19757 113
refl 18992
law 19759
subst 19758 1021 16460 19749 19760
+ 958 113
+ 112 2963
= 19762 19763
+ 1245 8
+ 1245 1
+ 5 19766
= 19765 19767
all 19768
spec 34 911 2647
spec 19769 17 19770
spec 19764 112 19771
subst 19756 18992 19719 19761 19772
= 19138 2963
spec 18226 17 18227
refl 19128
law 19776
subst 19774 1062 2560 19775 19777
subst 19718 19284 19719 19773 19778
subst 19718 19719 1022 19754 19779
subst 19715 112 5 19717 19780
= 2552 228
= 1 2560
refl 995
law 19784
subst 19783 995 1 2647 19785
subst 19782 1 995 19786 16887
subst 19712 19713 1022 19781 19787
subst 16885 234 127 2647 16887
subst 2788 234 1022 19788 19789
intro 19790
mp 1024 19711 19791
intro 19792
intro 19793
= 1063 17079
imp 19795 89
all 19796
imp 19797 89
= 16487 135
imp 19799 89
all 19800
imp 19801 89
imp 19802 132
= 17852 18
imp 19804 89
all 19805
imp 19806 89
imp 19807 19605
all 19808
spec 166 17 2647
spec 19809 5 19810
spec 19803 5 19811
= 8 17079
imp 19813 89
all 19814
imp 19815 89
= 2585 17
imp 19817 89
all 19818
imp 19819 89
imp 108 3244
imp 19820 19821
+ 5 5
spec 19419 1 19420
spec 19822 19823 19824
= 18 1
spec 19424 1 19425
subst 19423 995 1 2647 19293
mp 19826 19827 19828
mp 1067 19825 19829
+ 17079 1
= 19831 17079
imp 19832 89
all 19833
imp 19834 89
= 25 17081
imp 19836 89
all 19837
imp 19838 89
+ 17081 1
= 19840 5
imp 19841 89
all 19842
imp 19843 89
imp 19844 108
imp 19839 19845
spec 125 1 2647
spec 124 19823 19847
spec 19846 19823 19848
+ 18960 1
+ 17079 227
= 19850 19851
imp 19852 89
all 19853
imp 19854 89
+ 17081 5
= 19 19856
imp 19857 89
all 19858
imp 19859 89
imp 19860 19839
spec 166 1 2647
spec 165 19823 19862
spec 19861 233 19863
= 1240 19851
imp 19865 89
all 19866
imp 19867 89
= 19850 519
imp 19869 89
all 19870
imp 19871 89
+ 19724 1
= 19873 659
imp 19874 89
all 19875
imp 19876 89
= 19873 5
imp 19878 89
all 19879
imp 19880 89
imp 3107 19881
imp 19877 19882
+ 19823 233
+ 112 958
+ 19885 1
= 19886 17
imp 19887 89
all 19888
imp 19889 89
= 19886 5
imp 19891 89
all 19892
imp 19893 89
imp 108 19894
imp 19890 19895
all 19896
+ 1 233
spec 125 19898 2647
spec 19897 127 19899
spec 19883 19884 19900
= 19898 127
= 18960 1
imp 19903 19881
spec 110 19898 2647
spec 19904 127 19905
= 228 16463
spec 15 233 2647
spec 19907 1 19908
subst 16885 234 19898 19909 16887
subst 19903 234 127 2647 19910
mp 19902 19906 19911
mp 19872 19901 19912
+ 19851 1
= 19914 19851
imp 19915 89
all 19916
imp 19917 89
+ 17081 911
= 2514 19919
imp 19920 89
all 19921
imp 19922 89
+ 19919 1
= 19924 5
imp 19925 89
all 19926
imp 19927 89
imp 19928 3107
imp 19923 19929
= 2655 17
imp 19931 89
all 19932
imp 19933 89
= 2655 5
imp 19935 89
all 19936
imp 19937 89
imp 108 19938
imp 19934 19939
all 19940
spec 125 127 2647
spec 19941 19884 19942
spec 19930 19884 19943
s 19851
= 946 19945
imp 19946 89
all 19947
imp 19948 89
= 1232 6
imp 19950 89
all 19951
imp 19952 89
imp 19953 3107
spec 268 127 2647
spec 19954 19884 19955
= 946 707
imp 19957 89
all 19958
imp 19959 89
= 1232 1231
imp 19961 89
all 19962
imp 19963 89
imp 3152 3152
imp 19964 19965
s 19884
= 1741 17
imp 19968 89
all 19969
imp 19970 89
= 1741 5
imp 19972 89
all 19973
imp 19974 89
imp 108 19975
imp 19971 19976
all 19977
spec 125 705 2647
spec 19978 705 19979
spec 19966 19967 19980
= 705 705
imp 18278 3152
spec 110 705 2647
spec 19983 705 19984
refl 705
law 19986
mp 19982 19985 19987
mp 19960 19981 19988
+ 254 1
= 19990 19945
imp 19991 89
all 19992
imp 19993 89
= 16668 5
imp 19995 89
all 19996
imp 19997 89
imp 19998 3152
imp 2548 19999
spec 19978 241 19979
spec 20000 19967 20001
mp 985 2647 2647
intro 20003
intro 20004
mp 987 2647 20005
intro 20006
dne 20007
mp 985 20002 20008
= 241 19967
= 254 1
imp 20011 19998
spec 110 241 2647
spec 20012 19967 20013
+ 5 233
+ 5 20015
+ 51 20016
= 1 19945
= 19945 1
+ 20016 51
+ 16712 51
= 20021 1
+ 51 20015
+ 5 20023
+ 17 287
+ 51 25
= 20025 20026
all 16467
spec 34 5 2647
spec 20028 51 20029
spec 20027 20015 20030
+ 20015 51
+ 5 20032
+ 17 16600
= 20034 25
= 16600 1
+ 51 233
+ 5 20037
spec 20027 233 20030
+ 233 51
+ 5 20040
= 16614 25
spec 19907 51 19908
refl 20041
law 20044
subst 20042 20040 20037 20043 20045
= 16459 16475
spec 19452 233 19453
spec 20047 51 20048
subst 20036 20041 20038 20046 20049
subst 20036 20038 20023 20039 20050
refl 20033
law 20052
subst 20035 20032 20023 20051 20053
+ 16712 1
+ 17 16459
= 20055 20056
spec 19452 20015 19453
spec 20057 51 20058
subst 20022 20033 20024 20054 20059
subst 20022 20024 20017 20031 20060
s 20016
= 1 20021
+ 20016 0
s 20064
+ 16712 0
s 20066
= 20067 193
add0 20016
law 20069
refl 20065
law 20071
subst 20068 20064 20016 20070 20072
addS 20016 0
law 20074
subst 20022 20065 20062 20073 20075
refl 20020
law 20077
subst 20063 20020 20062 20076 20078
= 19945 193
+ 17 25
= 19831 20081
spec 19452 5 19453
spec 20082 233 20083
refl 19967
law 20085
subst 20080 19884 20016 20084 20086
subst 20019 20062 20020 20079 20087
subst 20019 20020 20017 20061 20088
subst 20018 19967 20017 20089 20086
* 15568 15568
= 16758 1
+ 15568 20015
= 19188 20026
spec 15572 5 15573
spec 20094 20015 20095
* 51 15568
* 5 15568
+ 20097 20098
= 16763 1
+ 15568 20098
= 16768 19188
= 16762 1
* 5 51
+ 20104 233
= 16773 16463
spec 53 5 2647
refl 20105
law 20108
subst 20106 20104 5 20107 20109
* 17 287
+ 16772 70
= 20111 20112
* 112 8
+ 148 418
= 20114 20115
all 20116
spec 74 5 2647
spec 20117 51 20118
spec 20113 5 20119
subst 20103 20105 20015 20110 20120
refl 20101
law 20122
subst 20102 20098 20015 20121 20123
+ 1 16762
= 16763 20125
= 16761 1
+ 288 16823
= 16801 1
+ 51 16823
= 16805 287
spec 56 5 2647
refl 20130
law 20133
subst 20131 16823 5 20132 20134
+ 1 16800
= 16801 20136
refl 20128
law 20138
subst 20137 288 51 16814 20139
subst 20129 20130 15568 20135 20140
spec 16821 5 16828
subst 20127 20128 15568 20141 20142
refl 20099
law 20144
subst 20126 20097 15568 20143 20145
subst 20100 20101 20093 20124 20146
* 16716 1
+ 55 70
= 20148 20149
spec 16841 5 16842
spec 20150 15568 20151
subst 20092 20099 20093 20147 20152
subst 20092 20093 20017 20096 20153
* 15568 6
= 16847 20148
= 168 1
+ 5 51
= 25 42
spec 15 5 2647
spec 20159 51 20160
= 1 16732
= 16732 1
+ 5 0
s 20164
= 12046 193
add0 5
law 20167
refl 20165
law 20169
subst 20166 20164 5 20168 20170
addS 5 0
law 20172
subst 20163 20165 6 20171 20173
refl 20158
law 20175
subst 20162 20158 6 20174 20176
subst 20157 20158 15568 20161 20177
refl 20155
law 20179
subst 20156 6 15568 20178 20180
* 1 168
= 254 20182
refl 241
law 20184
subst 20183 6 15568 20178 20185
subst 20011 20155 20091 20181 20186
subst 20011 20091 20017 20154 20187
subst 20011 20017 19967 20090 20188
mp 20010 20014 20189
mp 19994 20009 20190
mp 19949 19989 20191
mp 19949 19956 20192
mp 19868 19944 20193
= 19884 19884
= 19851 1
imp 20196 19928
spec 110 19884 2647
spec 20197 19884 20198
refl 19884
law 20200
mp 20195 20199 20201
mp 19918 20194 20202
mp 19868 19913 20203
mp 19855 19864 20204
mp 19816 19849 20205
= 19823 19823
= 17079 1
imp 20208 19844
spec 110 19823 2647
spec 20209 19823 20210
refl 19823
law 20212
mp 20207 20211 20213
mp 19835 20206 20214
mp 19816 19830 20215
mp 19798 19812 20216
subst 779 5 112 19716 20217
mp 1020 19794 20218
intro 20219
mp 996 2647 2647
intro 20221
intro 20222
mp 998 2647 20223
intro 20224
dne 20225
mp 996 20220 20226
intro 20227
mp 967 2647 2647
intro 20229
intro 20230
mp 998 2647 20231
intro 20232
dne 20233
mp 967 20228 20234
intro 20235
mp 108 2647 2647
mp 999 20236 20237
intro 20238
mp 108 20239 16361
mp 1027 2647 20240
intro 20241
= 1082 951
subst 18382 17 5 2647 18384
subst 14364 5 17 20244 14366
= 912 951
subst 18374 112 1 2647 18376
subst 18932 1 112 20247 18946
refl 1014
law 20249
subst 20246 112 1 20248 20250
subst 20243 17 5 20245 20251
subst 2788 234 1014 20252 19789
intro 20253
mp 1016 2647 20254
mp 1024 20255 19710
intro 20256
intro 20257
subst 391 1 112 20247 2647
subst 3146 5 17 20244 20259
mp 1013 20258 20260
intro 20261
mp 37 2647 2647
intro 20263
intro 20264
mp 992 2647 20265
intro 20266
dne 20267
mp 37 20262 20268
intro 20269
mp 990 2647 2647
intro 20271
intro 20272
mp 992 2647 20273
intro 20274
dne 20275
mp 990 20270 20276
intro 20277
mp 219 2647 2647
mp 993 20278 20279
mp 1027 2647 20280
intro 20281
mp 16359 20242 20282
intro 20283
dne 20284
intro 20285
mp 1000 2647 2647
intro 20287
intro 20288
mp 1002 2647 20289
intro 20290
dne 20291
mp 1000 20286 20292
intro 20293
mp 994 2647 2647
intro 20295
intro 20296
mp 1002 2647 20297
intro 20298
dne 20299
mp 994 20294 20300
intro 20301
mp 1003 2647 2647
intro 20303
intro 20304
mp 1005 2647 20305
intro 20306
dne 20307
mp 1003 20302 20308
intro 20309
mp 989 2647 2647
intro 20311
intro 20312
mp 1005 2647 20313
intro 20314
dne 20315
mp 989 20310 20316
intro 20317
mp 1006 2647 2647
intro 20319
intro 20320
mp 1008 2647 20321
intro 20322
dne 20323
mp 1006 20318 20324
intro 20325
mp 988 2647 2647
intro 20327
intro 20328
mp 1008 2647 20329
intro 20330
dne 20331
mp 988 20326 20332
intro 20333
mp 1009 20334 2647
intro 20335
gen 20336
gen 20337
gen 20338
gen 20339
gen 20340
mp 1033 19695 20341
intro 20342
imp 950 89
mp 966 2647 2647
= 960 3220
= 17076 42
imp 20347 966
= 17019 13
imp 20349 2712
all 20350
spec 46 112 2647
spec 20351 5 20352
spec 20348 959 20353
= 1247 1
+ 1246 17
= 19231 20356
refl 127
law 20358
subst 2575 127 17 2647 20359
subst 18382 17 127 20360 18384
refl 3220
law 20362
subst 20357 127 17 20361 20363
subst 104 905 3220 20364 19099
mp 962 2647 2647
intro 20366
intro 20367
mp 964 2647 20368
intro 20369
dne 20370
mp 957 20371 2647
subst 18932 1 960 20372 18946
subst 20355 1 3220 20365 20373
mp 20346 20354 20374
mp 967 20345 20375
intro 20376
intro 20377
= 19766 5
imp 20379 89
all 20380
imp 20381 89
* 707 707
= 7 20383
imp 20384 89
all 20385
imp 20386 89
imp 20387 89
imp 20382 20388
imp 20389 89
+ 2519 1
= 20391 17
imp 20392 89
all 20393
imp 20394 89
* 1231 1231
= 169 20396
imp 20397 89
all 20398
imp 20399 89
imp 20400 89
imp 20395 20401
imp 20402 89
imp 321 2788
imp 20403 20404
spec 265 1 2647
spec 264 127 20406
spec 20405 17 20407
= 20391 5
imp 20409 89
all 20410
imp 20411 89
= 7 20396
imp 20413 89
all 20414
imp 20415 89
imp 20416 89
imp 20412 20417
imp 20418 89
imp 1244 20419
imp 2679 20420
+ 233 659
= 1 20422
imp 19971 20423
= 25 666
imp 20425 89
all 20426
imp 20427 89
+ 2520 5
= 1 20429
imp 20428 20430
imp 20431 89
imp 20424 20432
imp 20433 89
+ 1902 1
= 20435 5
imp 20436 89
all 20437
imp 20438 89
* 1740 1740
= 7 20440
imp 20441 89
all 20442
imp 20443 89
imp 20444 89
imp 20439 20445
imp 20446 89
imp 20428 20447
imp 20434 20448
all 20449
spec 928 127 2647
spec 20450 112 20451
spec 20421 1 20452
mp 965 20453 2647
mp 957 20454 2647
mp 20390 20408 20455
= 2963 5
imp 20457 89
all 20458
imp 20459 89
= 7 1928
imp 20461 89
all 20462
imp 20463 89
imp 20464 89
imp 20460 20465
imp 20466 89
imp 1020 20467
imp 1047 20468
imp 3219 20390
imp 3225 20470
all 20471
spec 928 17 2647
spec 20472 5 20473
spec 20469 1 20474
mp 910 20475 2647
mp 530 20476 2647
mp 924 20456 20477
mp 966 20378 20478
intro 20479
mp 530 20480 18943
mp 970 2647 20481
intro 20482
= 17 2584
subst 18382 17 2584 2647 18384
= 2584 2584
= 1240 3123
imp 20487 89
spec 20488 112 2647
refl 2584
law 20490
mp 20486 20489 20491
intro 20492
subst 3107 2584 17 20485 20493
subst 518 127 5 2647 20494
mp 530 19363 20495
mp 16391 16392 20496
intro 20497
dne 20498
intro 20499
+ 958 17
= 20501 19138
+ 1 3123
= 16450 20503
= 112 3123
imp 20504 20505
= 17076 13
imp 20507 2554
all 20508
spec 46 17 2647
spec 20509 2584 20510
spec 20506 958 20511
+ 1245 112
= 20513 1
+ 112 19721
+ 1245 3123
= 1 20516
= 20516 1
+ 1245 18109
= 20519 1
+ 127 1246
= 20521 128
+ 1 1245
= 19766 20523
spec 15 958 2647
spec 20524 127 20525
refl 19757
law 20527
subst 20522 959 19721 20526 20528
+ 1245 128
+ 127 19766
= 20530 20531
+ 2519 8
+ 5 20391
= 20533 20534
all 20535
spec 34 958 2647
spec 20536 112 20537
spec 20532 127 20538
subst 20520 19757 20515 20529 20539
= 20516 19766
refl 19138
law 20542
subst 20541 2584 2985 17022 20543
subst 20518 19755 20515 20540 20544
subst 20517 19138 20515 20545 20543
+ 519 1245
+ 20547 127
= 20548 1
+ 127 19885
spec 16991 958 16997
+ 1245 127
+ 519 20552
= 20553 1240
spec 20524 112 20525
refl 19732
law 20556
subst 20554 19731 19885 20555 20557
+ 20547 1
+ 519 19766
= 20559 20560
spec 17032 958 17033
spec 20561 112 20562
subst 20549 19732 20550 20558 20563
subst 20549 20550 20515 20551 20564
= 1247 17076
refl 960
law 20567
subst 20566 959 19721 20526 20568
subst 20355 19722 20515 20565 20569
subst 20355 20515 19138 20546 20570
subst 104 960 19138 20571 20372
subst 19379 1 19138 20572 19013
= 15443 1014
subst 2575 127 5 2647 20359
subst 20574 5 127 20575 19053
subst 20514 901 19138 20573 20576
mp 20502 20512 20577
mp 20484 20500 20578
intro 20579
spec 20405 5 20407
mp 20390 20581 20455
imp 1013 924
imp 1047 20583
imp 3212 940
imp 3225 20585
all 20586
spec 944 17 2647
spec 20587 5 20588
spec 20584 1 20589
mp 910 20590 2647
mp 354 20591 2647
mp 940 20582 20592
mp 2554 20580 20593
mp 970 2647 20594
intro 20595
mp 18931 20483 20596
intro 20597
dne 20598
intro 20599
imp 3152 89
= 8 659
imp 20602 89
all 20603
imp 20604 89
imp 20601 20605
spec 225 127 2647
spec 20606 112 20607
mp 20344 20608 2647
mp 957 20600 20609
mp 970 2647 20610
intro 20611
= 127 135
= 946 519
imp 20614 89
all 20615
imp 20616 89
spec 181 127 2647
imp 3102 3152
imp 1236 20619
spec 19978 112 19979
spec 20620 127 20621
mp 950 20622 2647
subst 2575 127 135 2647 20359
= 135 135
= 128 133
imp 20626 89
spec 20627 5 2647
refl 135
law 20629
mp 20625 20628 20630
intro 20631
subst 3102 135 127 20624 20632
mp 957 20623 20633
mp 20617 20618 20634
intro 20635
dne 20636
intro 20637
= 951 16410
+ 1 133
= 17019 20640
= 519 133
imp 20641 20642
+ 1 659
= 20644 13
imp 20645 2832
all 20646
spec 46 127 2647
spec 20647 135 20648
spec 20643 911 20649
= 1237 1
+ 958 133
= 19231 20652
subst 18374 112 17 2647 18376
subst 18382 17 112 20654 18384
= 2042 1
= 1 20652
= 20652 1
+ 958 1477
= 20659 1
= 16543 25
refl 16429
law 20662
subst 20661 1021 16460 19749 20663
+ 958 25
+ 17 2963
= 20665 20666
spec 19769 5 19770
spec 20667 112 20668
subst 20660 16429 16590 20664 20669
= 20652 2963
spec 18226 5 18227
refl 16410
law 20673
subst 20671 135 8212 20672 20674
subst 20658 16426 16590 20670 20675
subst 20657 16410 16590 20676 20674
+ 19721 17
= 20678 1
+ 5 911
+ 112 20680
+ 127 25
+ 17 128
= 20682 20683
spec 17616 5 17617
spec 20684 911 20685
+ 127 20501
= 20687 128
spec 19735 5 19736
refl 16477
law 20690
subst 20688 16476 20680 20689 20691
spec 19743 5 19744
subst 20679 16477 20681 20692 20693
subst 20679 20681 16590 20686 20694
= 2042 42
refl 16406
law 20697
subst 20696 1021 16460 19749 20698
subst 20656 16461 16590 20695 20699
subst 20656 16590 16410 20677 20700
subst 20653 112 17 20655 20701
subst 104 905 16410 20702 19099
mp 953 2647 2647
intro 20704
intro 20705
mp 964 2647 20706
intro 20707
dne 20708
mp 950 20709 2647
subst 18932 1 951 20710 18946
subst 20651 1 16410 20703 20711
mp 20639 20650 20712
mp 20613 20638 20713
intro 20714
= 19766 17
imp 20716 89
all 20717
imp 20718 89
= 169 20383
imp 20720 89
all 20721
imp 20722 89
imp 20723 89
imp 20719 20724
imp 20725 89
imp 321 2750
imp 20726 20727
spec 264 112 20406
spec 20728 17 20729
imp 1236 20390
imp 2679 20731
imp 19971 940
imp 20434 20733
all 20734
spec 944 127 2647
spec 20735 112 20736
spec 20732 1 20737
mp 965 20738 2647
mp 950 20739 2647
mp 20467 20730 20740
mp 924 20741 20477
mp 2555 20715 20742
intro 20743
mp 530 20744 18943
mp 970 2647 20745
intro 20746
= 951 16412
= 17019 16450
imp 20749 2984
spec 20647 17 20648
spec 20750 911 20751
= 15443 19731
refl 16412
law 20754
subst 20753 112 5 19717 20755
subst 104 901 16412 20756 19012
subst 20651 1 16412 20757 20711
mp 20748 20752 20758
mp 966 2647 20759
mp 967 20760 2647
intro 20761
intro 20762
spec 20728 5 20729
mp 20467 20764 20740
mp 940 20765 20592
mp 967 20763 20766
mp 970 2647 20767
intro 20768
mp 18931 20747 20769
intro 20770
dne 20771
mp 970 2647 20772
intro 20773
mp 20344 20612 20774
intro 20775
dne 20776
intro 20777
intro 20778
gen 20779
gen 20780
gen 20781
gen 20782
gen 20783
mp 977 20343 20784
intro 20785
subst 916 901 1 19013 19055
mp 933 2647 20787
+ 227 17079
s 20789
+ 20790 1
= 20791 254
imp 20792 89
all 20793
imp 20794 89
s 1014
+ 20796 1
= 20797 20790
imp 20798 89
all 20799
imp 20800 89
s 951
+ 20802 1
+ 911 17081
s 20804
= 20803 20805
imp 20806 89
all 20807
imp 20808 89
+ 20805 1
= 20810 5
imp 20811 89
all 20812
imp 20813 89
= 20803 5
imp 20815 89
all 20816
imp 20817 89
imp 20814 20818
imp 20809 20819
s 1237
+ 20821 1
= 20822 17
imp 20823 89
all 20824
imp 20825 89
= 20822 5
imp 20827 89
all 20828
imp 20829 89
imp 108 20830
imp 20826 20831
all 20832
+ 233 19823
s 20834
s 901
spec 125 20836 2647
spec 20833 20835 20837
spec 20820 241 20838
= 19313 20789
imp 20840 89
all 20841
imp 20842 89
= 20803 6
imp 20844 89
all 20845
imp 20846 89
imp 19326 20847
spec 175 901 2647
spec 20848 20834 20849
= 113 17079
imp 20851 89
all 20852
imp 20853 89
= 228 227
imp 20855 89
all 20856
imp 20857 89
= 912 911
imp 20859 89
all 20860
imp 20861 89
= 19322 16476
imp 20863 89
all 20864
imp 20865 89
imp 779 20866
imp 20862 20867
= 2963 958
imp 20869 89
all 20870
imp 20871 89
+ 20501 1
= 20873 19177
imp 20874 89
all 20875
imp 20876 89
imp 108 20877
imp 20872 20878
all 20879
= 19766 112
imp 20881 89
all 20882
imp 20883 89
+ 1245 17
+ 20885 1
= 20886 135
imp 20887 89
all 20888
imp 20889 89
imp 108 20890
imp 20884 20891
all 20892
all 20893
spec 144 233 2647
spec 20894 233 20895
spec 20880 17 20896
spec 20868 19823 20897
spec 92 233 2647
mp 20858 20898 20899
= 25 17079
imp 20901 89
all 20902
imp 20903 89
imp 121 779
imp 132 20905
spec 19608 5 19609
spec 20906 19823 20907
= 113 239
imp 20909 89
all 20910
imp 20911 89
= 128 705
imp 20913 89
all 20914
imp 20915 89
imp 13693 779
imp 20916 20917
spec 19608 168 19609
spec 20918 5 20919
spec 102 17 2647
mp 20912 20920 20921
mp 354 20922 2647
mp 117 20908 20923
spec 20902 5 2647
mp 20207 20925 20213
intro 20926
mp 20904 20924 20927
mp 20854 20900 20928
mp 20843 20850 20929
mp 20801 20839 20930
= 19990 254
imp 20932 89
all 20933
imp 20934 89
= 20810 917
imp 20936 89
all 20937
imp 20938 89
imp 19998 20814
imp 20939 20940
+ 958 16957
s 20942
+ 20943 1
= 20944 17
imp 20945 89
all 20946
imp 20947 89
= 20944 5
imp 20949 89
all 20950
imp 20951 89
imp 108 20952
imp 20948 20953
all 20954
spec 125 20835 2647
spec 20955 241 20956
spec 20941 241 20957
= 20835 241
= 20790 1
imp 20960 20814
spec 110 20835 2647
spec 20961 241 20962
= 1 254
subst 20964 241 20017 20188 20185
= 20790 193
= 20789 1
+ 5 1085
+ 17 904
= 20969 25
spec 19907 5 19908
refl 20968
law 20972
subst 20970 1085 20015 20971 20973
= 16409 16475
all 16440
spec 34 233 2647
spec 20976 5 20977
spec 20975 5 20978
subst 20967 20968 20016 20974 20979
refl 20835
law 20981
subst 20966 20834 20016 20980 20982
subst 20960 20062 20020 20079 20983
subst 20960 20020 20017 20061 20984
subst 20960 20017 241 20965 20985
mp 20959 20963 20986
mp 20795 20958 20987
= 16668 917
imp 20989 89
all 20990
imp 20991 89
imp 19998 19998
imp 20992 20993
= 16681 17
imp 20995 89
all 20996
imp 20997 89
imp 108 16685
imp 20998 20999
all 21000
spec 125 241 2647
spec 21001 241 21002
spec 20994 241 21003
spec 92 241 2647
mp 20935 21004 21005
= 241 241
spec 20012 241 20013
mp 21007 21008 20185
mp 20935 21006 21009
mp 20935 20988 21010
mp 20795 20931 21011
subst 921 901 1 19013 21012
mp 937 20788 21013
intro 21014
intro 21015
intro 21016
gen 21017
gen 21018
gen 21019
mp 945 20786 21020
intro 21021
= 912 1021
imp 21023 89
all 21024
imp 21025 89
= 2963 959
imp 21027 89
all 21028
imp 21029 89
imp 19599 20460
imp 21030 21031
imp 108 20382
imp 20719 21033
all 21034
spec 125 227 2647
spec 21035 904 21036
spec 21032 905 21037
= 904 904
spec 21024 17 2647
mp 21039 21040 19616
intro 21041
mp 21026 21038 21042
mp 19587 21043 19624
subst 20460 905 1 19100 21044
mp 916 2647 21045
s 1022
+ 21047 1
= 21048 20805
imp 21049 89
all 21050
imp 21051 89
s 960
+ 21053 1
= 21054 20943
imp 21055 89
all 21056
imp 21057 89
= 21054 5
imp 21059 89
all 21060
imp 21061 89
imp 20952 21062
imp 21058 21063
s 1247
+ 21065 1
= 21066 17
imp 21067 89
all 21068
imp 21069 89
= 21066 5
imp 21071 89
all 21072
imp 21073 89
imp 108 21074
imp 21070 21075
all 21076
s 905
spec 125 21078 2647
spec 21077 20790 21079
spec 21064 254 21080
+ 1022 1
= 21082 20804
imp 21083 89
all 21084
imp 21085 89
+ 960 1
= 21087 5
imp 21088 89
all 21089
imp 21090 89
= 21054 6
imp 21092 89
all 21093
imp 21094 89
imp 21091 21095
spec 175 905 2647
spec 21096 20789 21097
= 21082 1022
imp 21099 89
all 21100
imp 21101 89
= 21087 960
imp 21103 89
all 21104
imp 21105 89
imp 21091 21091
imp 21106 21107
+ 1247 1
= 21109 17
imp 21110 89
all 21111
imp 21112 89
= 21109 5
imp 21114 89
all 21115
imp 21116 89
imp 108 21117
imp 21113 21118
all 21119
spec 125 905 2647
spec 21120 905 21121
spec 21108 20789 21122
imp 18956 21091
spec 110 905 2647
spec 21124 905 21125
mp 19621 21126 18977
mp 21102 21123 21127
+ 1021 112
+ 21129 1
= 21130 20804
imp 21131 89
all 21132
imp 21133 89
= 21082 21129
imp 21135 89
all 21136
imp 21137 89
+ 959 127
= 21087 21139
imp 21140 89
all 21141
imp 21142 89
+ 21139 1
= 21144 5
imp 21145 89
all 21146
imp 21147 89
imp 21148 21091
imp 21143 21149
+ 904 17
spec 21120 21151 21121
spec 21150 20789 21152
= 15446 1021
imp 21154 89
all 21155
imp 21156 89
= 3177 959
imp 21158 89
all 21159
imp 21160 89
= 21087 3220
imp 21162 89
all 21163
imp 21164 89
imp 121 21165
imp 21161 21166
+ 1246 1
= 21168 1246
imp 21169 89
all 21170
imp 21171 89
+ 20356 1
= 21173 2059
imp 21174 89
all 21175
imp 21176 89
imp 108 21177
imp 21172 21178
all 21179
+ 2520 1
= 21181 112
imp 21182 89
all 21183
imp 21184 89
+ 2856 1
= 21186 135
imp 21187 89
all 21188
imp 21189 89
imp 108 21190
imp 21185 21191
all 21192
all 21193
spec 144 904 2647
spec 21194 904 21195
spec 21180 5 21196
spec 21167 17 21197
spec 92 904 2647
mp 21157 21198 21199
mp 530 21200 2647
mp 21138 21153 21201
= 21151 20789
= 21129 1
imp 21204 21148
spec 110 21151 2647
spec 21205 20789 21206
= 1 20804
= 20804 1
+ 112 1021
= 21210 113
refl 20969
law 21212
subst 21211 904 16422 16434 21213
+ 911 113
= 21215 16484
spec 16444 17 16445
spec 21216 17 21217
subst 21209 20969 16712 21214 21218
refl 20789
law 21220
subst 21208 20789 16712 21219 21221
+ 16422 17
+ 16460 112
= 21224 1
spec 16485 17 16491
subst 21225 20969 16712 21214 21226
= 21129 16450
refl 21151
law 21229
subst 21228 904 16422 16434 21230
subst 21204 21223 16712 21227 21231
subst 21204 16712 20789 21222 21232
mp 21203 21207 21233
mp 21134 21202 21234
mp 21086 21128 21235
mp 21086 21098 21236
mp 21052 21081 21237
= 20944 1928
imp 21239 89
all 21240
imp 21241 89
imp 16685 20952
imp 21242 21243
+ 1245 16968
s 21245
+ 21246 1
= 21247 17
imp 21248 89
all 21249
imp 21250 89
= 21247 5
imp 21252 89
all 21253
imp 21254 89
imp 108 21255
imp 21251 21256
all 21257
spec 125 20790 2647
spec 21258 254 21259
spec 21244 254 21260
= 20790 254
= 20805 1
imp 21263 20952
spec 110 20790 2647
spec 21264 254 21265
= 1 917
subst 21267 254 16713 16859 16856
+ 112 16460
+ 21269 51
= 21270 1
+ 17 16593
spec 16610 16422 16611
+ 112 16602
= 21274 113
refl 20034
law 21276
subst 21275 16600 16593 16624 21277
+ 21269 1
+ 112 16483
= 21279 21280
spec 16489 16422 16490
spec 21281 51 21282
subst 21271 20034 21272 21278 21283
subst 21271 21272 16713 21273 21284
s 16712
= 1 21270
+ 21269 0
s 21288
= 21289 193
add0 16712
law 21291
refl 20067
law 21293
subst 21290 20066 16712 21292 21294
addS 16712 0
law 21296
subst 21271 20067 21286 21295 21297
refl 20021
law 21299
subst 21287 20021 21286 21298 21300
= 20805 193
refl 20790
law 21303
subst 21302 20789 16712 21219 21304
subst 21263 21286 20021 21301 21305
subst 21263 20021 16713 21285 21306
subst 21263 16713 254 21268 21307
mp 21262 21266 21308
mp 20939 21261 21309
= 16681 1928
imp 21311 89
all 21312
imp 21313 89
imp 16685 16685
imp 21314 21315
+ 20383 1
= 21317 17
imp 21318 89
all 21319
imp 21320 89
= 21317 5
imp 21322 89
all 21323
imp 21324 89
imp 108 21325
imp 21321 21326
all 21327
spec 125 254 2647
spec 21328 254 21329
spec 21316 254 21330
spec 92 254 2647
mp 20992 21331 21332
= 254 254
spec 16709 254 16710
mp 21334 21335 16856
mp 20992 21333 21336
mp 20992 21310 21337
mp 20939 21238 21338
subst 20464 905 1 19100 21339
mp 921 21046 21340
intro 21341
intro 21342
intro 21343
gen 21344
gen 21345
gen 21346
mp 929 21022 21347
intro 21348
imp 14014 89
all 21350
imp 875 89
all 21352
imp 21353 89
= 1379 476
imp 21355 89
all 21356
imp 21357 89
imp 21358 89
imp 465 21359
imp 21360 89
imp 21361 89
all 21362
imp 21363 89
all 21364
spec 493 659 2647
spec 21365 519 21366
spec 21354 5 21367
= 169 14001
imp 21369 89
all 21370
imp 21371 89
+ 14006 17
= 833 21373
imp 21374 89
all 21375
imp 21376 89
imp 21377 89
imp 21372 21378
imp 21379 89
* 705 833
s 21381
= 7 21382
imp 21383 89
all 21384
imp 21385 89
* 1 21382
+ 21387 5
= 866 21388
imp 21389 89
all 21390
imp 21391 89
imp 21392 89
imp 21386 21393
imp 21394 89
= 169 535
imp 21396 89
all 21397
imp 21398 89
* 1 535
+ 21400 17
= 659 21401
imp 21402 89
all 21403
imp 21404 89
imp 21405 89
imp 21399 21406
imp 21407 89
= 7 535
imp 21409 89
all 21410
imp 21411 89
+ 21400 5
= 659 21413
imp 21414 89
all 21415
imp 21416 89
imp 21417 89
imp 21412 21418
imp 21419 89
* 705 659
s 21421
= 169 21422
imp 21423 89
all 21424
imp 21425 89
* 1 21422
+ 21427 17
= 666 21428
imp 21429 89
all 21430
imp 21431 89
imp 21432 89
imp 21426 21433
imp 21434 89
= 7 21422
imp 21436 89
all 21437
imp 21438 89
+ 21427 5
= 666 21440
imp 21441 89
all 21442
imp 21443 89
imp 21444 89
imp 21439 21445
imp 21446 89
imp 21447 104
imp 21435 21448
= 169 1454
imp 21450 89
all 21451
imp 21452 89
+ 1459 17
= 833 21454
imp 21455 89
all 21456
imp 21457 89
imp 21458 89
imp 21453 21459
imp 21460 89
imp 1467 104
imp 21461 21462
all 21463
= 169 12007
imp 21465 89
all 21466
imp 21467 89
+ 12012 17
= 866 21469
imp 21470 89
all 21471
imp 21472 89
imp 21473 89
imp 21468 21474
imp 21475 89
= 7 12007
imp 21477 89
all 21478
imp 21479 89
+ 12012 5
= 866 21481
imp 21482 89
all 21483
imp 21484 89
imp 21485 89
imp 21480 21486
imp 21487 89
imp 21488 104
imp 21476 21489
all 21490
all 21491
= 1379 609
imp 21493 89
all 21494
imp 21495 89
imp 21496 89
imp 607 21497
imp 21498 89
= 1379 761
imp 21500 89
all 21501
imp 21502 89
imp 21503 89
imp 760 21504
imp 21505 89
imp 21506 104
imp 21499 21507
all 21508
all 21509
all 21510
spec 774 519 2647
spec 21511 127 21512
spec 21492 17 21513
spec 21464 1 21514
spec 21449 5 21515
imp 21395 21447
imp 2595 21517
imp 14114 842
imp 826 21519
all 21520
spec 21521 17 2647
spec 21518 1 21522
mp 2287 21523 2647
mp 14014 21524 2647
mp 21420 21516 21525
mp 21408 21526 2647
subst 21395 1 5 21527 2647
mp 21380 2647 21528
intro 21529
gen 21530
mp 21351 21368 21531
intro 21532
dne 21533
intro 21534
intro 21535
intro 21536
gen 21537
gen 21538
gen 21539
gen 21540
gen 21541
gen 21542
gen 21543
mp 900 21349 21544
intro 21545
imp 518 445
imp 362 21547
all 21548
imp 3251 89
imp 21549 21550
imp 21551 89
imp 21552 89
imp 362 21553
imp 21554 89
imp 21555 89
all 21556
+ 659 112
+ 21558 1
= 21559 5
imp 21560 89
all 21561
imp 21562 89
imp 21563 89
imp 448 21564
imp 21565 89
imp 21566 89
imp 362 21567
imp 21568 89
imp 21569 89
all 21570
imp 21571 89
spec 458 113 2647
spec 21572 5 21573
* 707 5
s 21575
= 706 21576
imp 21577 89
all 21578
imp 21579 89
* 1 21576
+ 21581 127
= 17 21582
imp 21583 89
all 21584
imp 21585 89
imp 21586 89
imp 21580 21587
imp 21588 89
= 169 666
imp 21590 89
all 21591
imp 21592 89
imp 21593 13912
all 21594
all 21595
imp 21596 89
imp 21589 21597
imp 21598 89
imp 21599 89
all 21600
imp 21601 89
imp 21602 89
all 21603
imp 21604 89
imp 842 794
imp 826 21606
all 21607
all 21608
imp 21609 89
all 21610
imp 3176 445
imp 362 21612
all 21613
imp 875 794
imp 21593 21615
all 21616
all 21617
imp 21618 89
all 21619
imp 21620 89
imp 3107 21621
imp 21614 21622
imp 362 21623
imp 14114 794
imp 658 21625
all 21626
all 21627
imp 21628 89
all 21629
imp 21630 89
imp 19938 21631
imp 448 21632
imp 362 21633
all 21634
= 1906 5
imp 21636 89
all 21637
imp 21638 89
= 1363 668
imp 21640 89
all 21641
imp 21642 89
imp 21643 89
imp 665 21644
imp 21645 89
imp 21646 794
imp 658 21647
all 21648
all 21649
imp 21650 89
all 21651
imp 21652 89
imp 21639 21653
imp 448 21654
imp 362 21655
all 21656
all 21657
spec 807 127 2647
spec 21658 112 21659
spec 21635 17 21660
spec 21624 1 21661
mp 362 21662 2647
mp 21549 21663 2647
= 1240 3246
imp 21665 89
all 21666
imp 21667 89
= 2514 21558
imp 21669 89
all 21670
imp 21671 89
imp 21563 3107
imp 21672 21673
spec 19941 16486 19942
spec 21674 1 21675
= 16486 16486
spec 21666 5 2647
refl 16486
law 21679
mp 21677 21678 21680
intro 21681
mp 21668 21676 21682
mp 3251 21683 2647
mp 3102 21664 21684
= 946 13855
imp 21686 89
all 21687
imp 21688 89
+ 13860 519
= 17 21690
imp 21691 89
all 21692
imp 21693 89
imp 21694 89
imp 21689 21695
imp 21696 89
imp 14114 483
imp 13872 21698
all 21699
all 21700
imp 21701 89
imp 21697 21702
imp 21703 89
imp 21704 89
all 21705
imp 21706 89
imp 21707 89
all 21708
imp 21709 89
* 707 112
s 21711
= 706 21712
imp 21713 89
all 21714
imp 21715 89
* 1 21712
+ 21717 127
= 5 21718
imp 21719 89
all 21720
imp 21721 89
imp 21722 89
imp 21716 21723
imp 21724 89
= 127 14091
imp 21726 89
all 21727
imp 21728 89
imp 21729 89
imp 14090 21730
imp 21731 89
= 112 14091
imp 21733 89
all 21734
imp 21735 89
imp 21736 89
imp 14090 21737
imp 21738 89
imp 21732 21739
imp 21593 21740
all 21741
all 21742
imp 21743 89
imp 21725 21744
imp 21745 89
imp 21746 89
all 21747
imp 3176 567
imp 362 21749
all 21750
imp 20605 644
imp 362 21752
all 21753
* 1231 127
s 21755
= 169 21756
imp 21757 89
all 21758
imp 21759 89
* 1 21756
+ 21761 17
= 5 21762
imp 21763 89
all 21764
imp 21765 89
imp 21766 89
imp 21760 21767
imp 21768 89
= 519 668
imp 21770 89
all 21771
imp 21772 89
imp 21773 89
imp 665 21774
imp 21775 89
imp 21776 682
imp 13872 21777
all 21778
all 21779
imp 21780 89
imp 21769 21781
imp 21782 89
imp 21783 89
all 21784
imp 21785 89
imp 441 21786
imp 21754 21787
imp 640 21788
imp 441 523
imp 362 21790
all 21791
= 5 21401
imp 21793 89
all 21794
imp 21795 89
imp 21796 89
imp 21399 21797
imp 21798 89
= 659 835
imp 21800 89
all 21801
imp 21802 89
imp 21803 89
imp 832 21804
imp 21805 89
= 112 835
imp 21807 89
all 21808
imp 21809 89
imp 21810 89
imp 832 21811
imp 21812 89
imp 21806 21813
imp 658 21814
all 21815
all 21816
imp 21817 89
imp 21799 21818
imp 21819 89
imp 21820 89
all 21821
imp 21822 89
imp 518 21823
imp 21792 21824
imp 514 21825
all 21826
spec 698 1 2647
spec 697 5 21828
spec 21827 112 21829
spec 21789 17 21830
mp 409 21831 2647
mp 21751 21832 2647
= 21559 17
imp 21834 89
all 21835
imp 21836 89
= 113 21558
imp 21838 89
all 21839
imp 21840 89
+ 666 127
= 128 21842
imp 21843 89
all 21844
imp 21845 89
+ 21842 1
= 21847 5
imp 21848 89
all 21849
imp 21850 89
imp 21851 779
imp 21846 21852
spec 19608 3246 19609
spec 21853 5 21854
+ 17 519
= 21856 3246
spec 21839 519 2647
spec 16451 519 16452
mp 21857 21858 21859
intro 21860
mp 21841 21855 21861
mp 21837 21862 2647
mp 117 21833 21863
= 1232 13886
imp 21865 89
all 21866
imp 21867 89
+ 13891 659
= 17 21869
imp 21870 89
all 21871
imp 21872 89
imp 21873 89
imp 21868 21874
imp 21875 89
imp 14140 483
imp 1260 21877
all 21878
all 21879
imp 21880 89
imp 21876 21881
imp 21882 89
imp 21883 89
all 21884
imp 21885 89
imp 21886 89
all 21887
imp 21888 89
spec 21887 1 2647
imp 875 21739
imp 21593 21891
all 21892
all 21893
imp 21894 89
imp 21725 21895
imp 21896 89
spec 21705 17 2647
mp 21725 2647 2647
= 240 833
imp 21900 89
all 21901
imp 21902 89
= 519 14522
imp 21904 89
all 21905
imp 21906 89
imp 21907 89
imp 14521 21908
imp 21909 89
= 127 14522
imp 21911 89
all 21912
imp 21913 89
imp 21914 89
imp 14521 21915
imp 21916 89
imp 21910 21917
imp 21903 21918
= 519 835
imp 21920 89
all 21921
imp 21922 89
imp 21923 89
imp 832 21924
imp 21925 89
imp 21806 21926
imp 1260 21927
all 21928
spec 21929 5 2647
spec 21919 1 21930
mp 21593 21931 2647
* 239 866
s 21933
= 7 21934
imp 21935 89
all 21936
imp 21937 89
* 1 21934
+ 21939 5
= 1379 21940
imp 21941 89
all 21942
imp 21943 89
imp 21944 89
imp 21938 21945
imp 21946 89
imp 21947 21910
imp 21903 21948
imp 14140 21806
imp 1260 21950
all 21951
spec 21952 5 2647
spec 21949 1 21953
mp 21593 21954 2647
mp 875 21955 2647
mp 21732 21932 21956
intro 21957
intro 21958
gen 21959
gen 21960
mp 21894 21899 21961
intro 21962
mp 21897 21898 21963
intro 21964
mp 21707 21890 21965
intro 21966
intro 21967
mp 21743 2647 2647
intro 21969
intro 21970
mp 21745 2647 21971
intro 21972
dne 21973
mp 21743 21968 21974
intro 21975
intro 21899
intro 21977
mp 21745 2647 21978
intro 21979
dne 21980
mp 21725 21976 21981
intro 21982
mp 21746 21983 2647
mp 21889 2647 21984
intro 21985
gen 21986
mp 21748 21864 21987
intro 21988
dne 21989
mp 21710 2647 21990
intro 21991
gen 21992
mp 21611 21685 21993
intro 21994
dne 21995
intro 21996
mp 3251 2647 2647
intro 21998
intro 21999
mp 21551 2647 22000
intro 22001
dne 22002
mp 3251 21997 22003
intro 22004
mp 21549 2647 2647
intro 22006
intro 22007
mp 21551 2647 22008
intro 22009
dne 22010
mp 21549 22005 22011
intro 22012
mp 21552 2647 2647
intro 22014
intro 22015
mp 21554 2647 22016
intro 22017
dne 22018
mp 21552 22013 22019
intro 22020
mp 362 2647 2647
intro 22022
intro 22023
mp 21554 2647 22024
intro 22025
dne 22026
mp 362 22021 22027
intro 22028
mp 21555 22029 2647
mp 21605 2647 22030
intro 22031
gen 22032
mp 21557 21574 22033
intro 22034
dne 22035
gen 22036
gen 22037
gen 22038
gen 22039
mp 859 21546 22040
intro 22041
imp 842 21739
imp 2441 22043
all 22044
all 22045
imp 22046 89
all 22047
imp 22048 89
imp 441 22049
all 22050
spec 22050 5 2647
spec 92 5 2647
mp 11385 22052 22053
intro 22054
imp 16530 22043
all 22056
all 22057
imp 22058 89
all 22059
imp 22060 89
imp 391 22061
imp 22050 22062
all 22063
imp 13624 795
all 22065
all 22066
imp 22067 89
all 22068
imp 22069 89
imp 13679 22070
ind 22050
imp 14098 13642
imp 13624 22073
all 22074
all 22075
spec 22068 0 2647
mp 22076 22077 13709
intro 22078
intro 22079
mp 22071 22072 22080
mp 441 2647 2647
imp 875 682
imp 13606 22083
all 22084
all 22085
imp 22086 89
all 22087
imp 22088 89
imp 14529 89
all 22090
imp 842 89
all 22092
imp 22093 89
= 866 476
imp 22095 89
all 22096
imp 22097 89
imp 22098 89
imp 465 22099
imp 22100 89
imp 22101 89
all 22102
imp 22103 89
all 22104
spec 493 519 2647
spec 22105 127 22106
spec 22094 5 22107
imp 14114 21813
imp 13740 22109
all 22110
all 22111
imp 22112 89
all 22113
imp 22114 89
= 169 12595
imp 22116 89
all 22117
imp 22118 89
+ 12600 17
= 5 22120
imp 22121 89
all 22122
imp 22123 89
imp 22124 89
imp 22119 22125
imp 22126 89
imp 21926 21813
imp 826 22128
all 22129
all 22130
imp 22131 89
imp 22127 22132
imp 22133 89
imp 22134 89
all 22135
= 287 519
imp 22137 89
all 22138
imp 22139 89
= 59 659
imp 22141 89
all 22142
imp 22143 89
imp 3176 22144
imp 362 22145
all 22146
= 169 13097
imp 22148 89
all 22149
imp 22150 89
+ 13102 17
= 5 22152
imp 22153 89
all 22154
imp 22155 89
imp 22156 89
imp 22151 22157
imp 22158 89
= 659 868
imp 22160 89
all 22161
imp 22162 89
imp 22163 89
imp 865 22164
imp 22165 89
= 112 868
imp 22167 89
all 22168
imp 22169 89
imp 22170 89
imp 865 22171
imp 22172 89
imp 22166 22173
imp 21593 22174
all 22175
all 22176
imp 22177 89
imp 22159 22178
imp 22179 89
imp 22180 89
all 22181
imp 22182 89
imp 3176 22183
imp 22147 22184
imp 22140 22185
= 287 659
imp 22187 89
all 22188
imp 22189 89
= 59 666
imp 22191 89
all 22192
imp 22193 89
imp 441 22194
imp 362 22195
all 22196
= 5 21373
imp 22198 89
all 22199
imp 22200 89
imp 22201 89
imp 21372 22202
imp 22203 89
= 666 14107
imp 22205 89
all 22206
imp 22207 89
imp 22208 89
imp 14106 22209
imp 22210 89
= 112 14107
imp 22212 89
all 22213
imp 22214 89
imp 22215 89
imp 14106 22216
imp 22217 89
imp 22211 22218
imp 658 22219
all 22220
all 22221
imp 22222 89
imp 22204 22223
imp 22224 89
imp 22225 89
all 22226
imp 22227 89
imp 20605 22228
imp 22197 22229
imp 22190 22230
all 22231
= 833 668
imp 22233 89
all 22234
imp 22235 89
imp 22236 89
imp 665 22237
imp 22238 89
imp 22239 682
imp 658 22240
all 22241
all 22242
imp 22243 89
imp 654 22244
imp 22245 89
imp 22246 89
all 22247
imp 22248 89
imp 441 22249
imp 647 22250
imp 640 22251
all 22252
all 22253
spec 698 5 2647
spec 22254 112 22255
spec 22232 17 22256
spec 22186 1 22257
mp 514 22258 2647
= 8 666
imp 22260 89
all 22261
imp 22262 89
imp 22263 22144
imp 362 22264
spec 22265 1 2647
mp 362 22266 2647
= 128 659
imp 22268 89
all 22269
imp 22270 89
imp 3102 108
imp 3219 22272
spec 124 112 19847
spec 22273 519 22274
mp 518 22275 2647
mp 22271 22276 2647
mp 20605 22267 22277
intro 22278
intro 22279
gen 22280
mp 526 22259 22281
= 2655 127
imp 22283 89
all 22284
imp 22285 89
imp 21639 108
imp 14279 22287
spec 124 659 19847
spec 22288 112 22289
= 7 12580
imp 22291 89
all 22292
imp 22293 89
+ 12585 5
= 833 22295
imp 22296 89
all 22297
imp 22298 89
imp 22299 89
imp 22294 22300
imp 22301 89
= 8 833
imp 22303 89
all 22304
imp 22305 89
imp 22302 22306
= 8 866
imp 22308 89
all 22309
imp 22310 89
imp 875 22311
all 22312
= 8 1379
imp 22314 89
all 22315
imp 22316 89
imp 21361 22317
all 22318
all 22319
spec 703 659 2647
spec 22320 519 22321
spec 22313 17 22322
spec 22307 1 22323
mp 14529 22324 2647
mp 22263 22290 22325
mp 22286 22326 2647
mp 518 22282 22327
imp 14140 22173
imp 13753 22329
all 22330
all 22331
imp 22332 89
all 22333
imp 22334 89
spec 22333 1 2647
= 5 519
imp 22337 89
= 240 666
imp 22339 89
all 22340
imp 22341 89
= 659 21481
imp 22343 89
all 22344
imp 22345 89
imp 22346 89
imp 21480 22347
imp 22348 89
= 127 21481
imp 22350 89
all 22351
imp 22352 89
imp 22353 89
imp 21480 22354
imp 22355 89
imp 22349 22356
imp 22342 22357
= 519 14107
imp 22359 89
all 22360
imp 22361 89
imp 22362 89
imp 14106 22363
imp 22364 89
imp 22211 22365
imp 13872 22366
all 22367
spec 22368 5 2647
spec 22358 1 22369
mp 826 22370 2647
= 7 11992
imp 22372 89
all 22373
imp 22374 89
+ 11997 5
= 1363 22376
imp 22377 89
all 22378
imp 22379 89
imp 22380 89
imp 22375 22381
imp 22382 89
imp 22383 22349
imp 22342 22384
imp 14163 22211
imp 13872 22386
all 22387
spec 22388 5 2647
spec 22385 1 22389
mp 826 22390 2647
mp 14114 22391 2647
mp 21926 22371 22392
intro 22393
spec 14281 519 14282
spec 14288 519 14289
mp 13740 22396 2647
mp 2058 22395 22397
mp 22338 22398 2647
mp 826 22394 22399
mp 21813 2647 22400
intro 22401
= 127 10809
imp 22403 89
all 22404
imp 22405 89
imp 22406 89
imp 10808 22407
imp 22408 89
subst 14364 5 519 2647 14366
* 1231 866
s 22411
= 7 22412
imp 22413 89
all 22414
imp 22415 89
* 1 22412
+ 22417 5
= 1379 22418
imp 22419 89
all 22420
imp 22421 89
imp 22422 89
imp 22416 22423
imp 22424 89
* 1740 833
s 22426
= 7 22427
imp 22428 89
all 22429
imp 22430 89
* 1 22427
+ 22432 5
= 127 22433
imp 22434 89
all 22435
imp 22436 89
imp 22437 89
imp 22431 22438
imp 22439 89
= 706 22412
imp 22441 89
all 22442
imp 22443 89
+ 22417 127
= 1379 22445
imp 22446 89
all 22447
imp 22448 89
imp 22449 89
imp 22444 22450
imp 22451 89
* 1740 1379
s 22453
= 946 22454
imp 22455 89
all 22456
imp 22457 89
* 1 22454
+ 22459 519
= 1363 22460
imp 22461 89
all 22462
imp 22463 89
imp 22464 89
imp 22458 22465
imp 22466 89
= 7 22454
imp 22468 89
all 22469
imp 22470 89
+ 22459 5
= 1363 22472
imp 22473 89
all 22474
imp 22475 89
imp 22476 89
imp 22471 22477
imp 22478 89
imp 22479 2750
imp 22467 22480
* 1576 1363
s 22482
= 169 22483
imp 22484 89
all 22485
imp 22486 89
* 1 22483
+ 22488 17
= 1345 22489
imp 22490 89
all 22491
imp 22492 89
imp 22493 89
imp 22487 22494
imp 22495 89
= 7 22483
imp 22497 89
all 22498
imp 22499 89
+ 22488 5
= 1345 22501
imp 22502 89
all 22503
imp 22504 89
imp 22505 89
imp 22500 22506
imp 22507 89
imp 22508 104
imp 22496 22509
all 22510
* 239 1345
s 22512
= 169 22513
imp 22514 89
all 22515
imp 22516 89
* 1 22513
+ 22518 17
= 1406 22519
imp 22520 89
all 22521
imp 22522 89
imp 22523 89
imp 22517 22524
imp 22525 89
= 7 22513
imp 22527 89
all 22528
imp 22529 89
+ 22518 5
= 1406 22531
imp 22532 89
all 22533
imp 22534 89
imp 22535 89
imp 22530 22536
imp 22537 89
imp 22538 104
imp 22526 22539
all 22540
all 22541
= 1413 609
imp 22543 89
all 22544
imp 22545 89
imp 22546 89
imp 607 22547
imp 22548 89
= 1413 761
imp 22550 89
all 22551
imp 22552 89
imp 22553 89
imp 760 22554
imp 22555 89
imp 22556 104
imp 22549 22557
all 22558
all 22559
all 22560
spec 774 866 2647
spec 22561 833 22562
spec 22542 519 22563
spec 22511 112 22564
spec 22481 1 22565
mp 22452 22566 2647
mp 22425 22567 2647
subst 22440 112 1 22568 2647
intro 22569
subst 16940 519 5 22410 16952
subst 11313 5 519 22571 2647
mp 22425 22570 22572
subst 22409 519 5 22410 22573
mp 21813 2647 22574
intro 22575
mp 22338 22402 22576
intro 22577
dne 22578
intro 22579
intro 22580
gen 22581
gen 22582
mp 22112 22336 22583
intro 22584
intro 22585
mp 22131 2647 2647
intro 22587
intro 22588
mp 22133 2647 22589
intro 22590
dne 22591
mp 22131 22586 22592
intro 22593
mp 22127 2647 2647
intro 22595
intro 22596
mp 22133 2647 22597
intro 22598
dne 22599
mp 22127 22594 22600
intro 22601
mp 22134 22602 2647
mp 22335 2647 22603
intro 22604
gen 22605
mp 22136 22328 22606
intro 22607
dne 22608
mp 22115 2647 22609
intro 22610
gen 22611
mp 22091 22108 22612
intro 22613
dne 22614
mp 22089 2647 22615
intro 22616
gen 22617
mp 22048 22082 22618
intro 22619
dne 22620
intro 22621
imp 186 108
imp 13721 22623
spec 124 193 19847
spec 22624 17 22625
spec 102 1 2647
mp 102 22626 22627
mp 391 22628 2647
mp 441 22622 22629
intro 22630
intro 22631
gen 22632
mp 22064 22081 22633
mp 22051 22055 22634
intro 22635
intro 22636
intro 22637
gen 22638
gen 22639
gen 22640
gen 22641
mp 808 22042 22642
intro 22643
+ 617 5
= 22645 519
imp 22646 89
all 22647
imp 22648 89
imp 22649 89
imp 760 22650
imp 22651 89
+ 617 17
= 22653 519
imp 22654 89
all 22655
imp 22656 89
imp 22657 89
imp 607 22658
imp 22659 89
= 240 12595
imp 22661 89
all 22662
imp 22663 89
* 12595 1
+ 22665 112
= 22666 659
imp 22667 89
all 22668
imp 22669 89
imp 22670 89
imp 22664 22671
imp 22672 89
+ 22665 5
= 22674 659
imp 22675 89
all 22676
imp 22677 89
imp 22678 89
imp 12599 22679
imp 22680 89
imp 22681 1514
imp 22673 22682
* 13097 1
+ 22684 17
= 22685 666
imp 22686 89
all 22687
imp 22688 89
imp 22689 89
imp 22151 22690
imp 22691 89
+ 22684 5
= 22693 666
imp 22694 89
all 22695
imp 22696 89
imp 22697 89
imp 13101 22698
imp 22699 89
imp 22700 104
imp 22692 22701
all 22702
= 731 833
imp 22704 89
all 22705
imp 22706 89
imp 22707 89
imp 730 22708
imp 22709 89
= 375 833
imp 22711 89
all 22712
imp 22713 89
imp 22714 89
imp 373 22715
imp 22716 89
imp 22717 104
imp 22710 22718
all 22719
all 22720
spec 750 127 2647
spec 22721 460 22722
spec 22703 5 22723
spec 22683 1 22724
imp 12608 22681
* 661 1
+ 22727 5
= 22728 666
imp 22729 89
all 22730
imp 22731 89
imp 22732 89
imp 665 22733
imp 22734 89
imp 675 22735
all 22736
= 833 476
imp 22738 89
all 22739
imp 22740 89
imp 22741 89
imp 465 22742
imp 22743 89
= 467 833
imp 22745 89
all 22746
imp 22747 89
imp 22748 89
imp 465 22749
imp 22750 89
imp 22744 22751
all 22752
all 22753
spec 755 127 2647
spec 22754 112 22755
spec 22737 17 22756
spec 22726 5 22757
mp 616 22758 2647
mp 22660 22725 22759
spec 22726 1 22757
mp 768 22761 2647
mp 22652 22760 22762
intro 22763
intro 22764
gen 22765
gen 22766
gen 22767
gen 22768
gen 22769
mp 775 22644 22770
intro 22771
mp 465 2647 2647
intro 22773
intro 22774
mp 482 2647 22775
intro 22776
dne 22777
mp 465 2647 22778
mp 480 2647 2647
intro 22780
intro 22781
mp 482 2647 22782
intro 22783
dne 22784
spec 22655 1 2647
* 575 5
+ 22787 17
= 22788 1
subst 2575 127 476 2647 20359
= 22788 42
= 617 608
spec 66 461 2647
spec 22792 1 22793
refl 467
law 22795
subst 22791 466 475 22794 22796
subst 22789 476 127 22790 22797
mp 468 22786 22798
intro 22799
mp 22657 2647 22800
intro 22801
gen 22802
mp 479 22785 22803
intro 22804
dne 22805
mp 471 22779 22806
intro 22807
intro 22808
gen 22809
gen 22810
gen 22811
gen 22812
mp 756 22772 22813
intro 22814
imp 717 89
all 22816
+ 712 17
= 713 22818
= 17076 16450
imp 22820 2979
spec 20351 17 20352
spec 22821 712 22822
* 707 17
+ 22824 127
= 22825 1
* 707 1
+ 22827 112
+ 22824 112
= 22828 22829
imp 441 1514
imp 121 22831
spec 214 5 2647
spec 22832 1 22833
= 240 707
imp 22835 89
all 22836
imp 22837 89
= 706 1231
imp 22839 89
all 22840
imp 22841 89
+ 21575 112
= 22843 659
+ 22827 127
= 22845 659
imp 22846 204
imp 22844 22847
imp 22842 22848
= 946 1740
imp 22850 89
all 22851
imp 22852 89
+ 13854 127
= 22854 666
* 1231 1
+ 22856 519
= 22857 666
imp 22858 204
imp 22855 22859
imp 22853 22860
all 22861
= 1232 1576
imp 22863 89
all 22864
imp 22865 89
+ 13885 519
= 22867 833
* 1740 1
+ 22869 17
= 22870 833
imp 22871 204
imp 22868 22872
imp 22866 22873
all 22874
all 22875
= 706 1708
imp 22877 89
all 22878
imp 22879 89
* 1576 5
+ 22881 112
= 22882 866
* 1576 1
+ 22884 17
= 22885 866
imp 22886 204
imp 22883 22887
imp 22880 22888
all 22889
all 22890
all 22891
= 713 1379
= 716 1379
imp 22894 204
imp 22893 22895
imp 711 22896
all 22897
all 22898
all 22899
all 22900
spec 725 519 2647
spec 22901 127 22902
spec 22892 17 22903
spec 22876 112 22904
spec 22862 1 22905
spec 22849 5 22906
mp 22838 22907 2647
mp 717 22908 2647
mp 714 22909 2647
mp 108 22834 22910
= 946 1231
imp 22912 89
all 22913
imp 22914 89
= 22825 659
= 22828 659
imp 22917 441
imp 22916 22918
imp 22915 22919
= 1232 1740
imp 22921 89
all 22922
imp 22923 89
+ 13854 519
= 22925 666
+ 22856 127
= 22927 666
imp 22928 204
imp 22926 22929
imp 22924 22930
all 22931
= 1741 1576
imp 22933 89
all 22934
imp 22935 89
+ 13885 659
= 22937 833
imp 22938 22872
imp 22936 22939
all 22940
all 22941
spec 22892 112 22903
spec 22942 17 22943
spec 22932 5 22944
spec 22920 1 22945
mp 711 22946 2647
mp 714 22947 2647
mp 717 22948 2647
mp 204 22911 22949
subst 14364 5 1 22950 14366
subst 18932 1 5 22951 18946
refl 22818
law 22953
subst 22830 5 1 22952 22954
= 1 22843
refl 716
law 22957
subst 22956 716 519 2647 22958
subst 2828 716 22818 22955 22959
subst 22826 519 22818 22960 2647
mp 22819 22823 22961
mp 2555 2647 22962
intro 22963
gen 22964
mp 22817 2647 22965
intro 22966
dne 22967
mp 37 2647 22968
intro 22969
gen 22970
mp 734 2647 22971
intro 22972
dne 22973
intro 22974
mp 742 2647 2647
intro 22976
intro 22977
mp 744 2647 22978
intro 22979
dne 22980
mp 742 22975 22981
intro 22982
mp 373 2647 2647
intro 22984
intro 22985
mp 744 2647 22986
intro 22987
dne 22988
mp 373 22983 22989
intro 22990
mp 745 22991 2647
intro 22992
mp 735 2647 2647
intro 22994
intro 22995
mp 737 2647 22996
intro 22997
dne 22998
mp 735 22993 22999
intro 23000
mp 730 2647 2647
intro 23002
intro 23003
mp 737 2647 23004
intro 23005
dne 23006
mp 730 23001 23007
intro 23008
mp 738 23009 2647
intro 23010
intro 23011
gen 23012
gen 23013
gen 23014
gen 23015
mp 751 22815 23016
intro 23017
s 22825
+ 23019 1
= 23020 22825
imp 23021 89
all 23022
imp 23023 89
spec 181 713 2647
+ 22843 1
= 23026 22825
imp 23027 89
all 23028
imp 23029 89
= 23020 22843
imp 23031 89
all 23032
imp 23033 89
* 1231 112
+ 23035 519
s 23036
+ 23037 1
* 1231 17
+ 23039 127
= 23038 23040
imp 23041 89
all 23042
imp 23043 89
+ 23040 1
= 23045 5
imp 23046 89
all 23047
imp 23048 89
= 23038 5
imp 23050 89
all 23051
imp 23052 89
imp 23049 23053
imp 23044 23054
* 1740 127
+ 23056 659
s 23057
+ 23058 1
= 23059 17
imp 23060 89
all 23061
imp 23062 89
= 23059 5
imp 23064 89
all 23065
imp 23066 89
imp 108 23067
imp 23063 23068
all 23069
s 713
spec 125 23071 2647
spec 23070 716 23072
spec 23055 713 23073
+ 22824 707
+ 23075 1
= 23076 22843
imp 23077 89
all 23078
imp 23079 89
= 23020 23075
imp 23081 89
all 23082
imp 23083 89
+ 23035 1231
= 23038 23085
imp 23086 89
all 23087
imp 23088 89
+ 23085 1
= 23090 5
imp 23091 89
all 23092
imp 23093 89
imp 23094 23053
imp 23089 23095
+ 712 705
spec 23070 23097 23072
spec 23096 716 23098
+ 22824 705
+ 23100 1
= 23101 23075
imp 23102 89
all 23103
imp 23104 89
= 23020 23100
imp 23106 89
all 23107
imp 23108 89
+ 23035 707
= 23038 23110
imp 23111 89
all 23112
imp 23113 89
+ 23110 1
= 23115 5
imp 23116 89
all 23117
imp 23118 89
imp 23119 23053
imp 23114 23120
+ 712 239
spec 23070 23122 23072
spec 23121 23097 23123
= 23071 23122
= 23019 1
imp 23126 23053
spec 110 23071 2647
spec 23127 23122 23128
= 1 23100
addS 712 112
law 23131
refl 23122
law 23133
subst 23130 23122 23071 23132 23134
mp 23125 23129 23135
mp 23109 23124 23136
+ 22824 1
= 23138 22824
imp 23139 89
all 23140
imp 23141 89
+ 23035 1
= 23143 23035
imp 23144 89
all 23145
imp 23146 89
+ 23035 5
= 23115 23148
imp 23149 89
all 23150
imp 23151 89
imp 3146 23152
imp 23147 23153
+ 23056 1
= 23155 23056
imp 23156 89
all 23157
imp 23158 89
+ 23056 17
+ 23160 1
+ 23056 5
= 23161 23162
imp 23163 89
all 23164
imp 23165 89
imp 108 23166
imp 23159 23167
all 23168
* 1576 519
+ 23170 1
= 23171 112
imp 23172 89
all 23173
imp 23174 89
+ 23170 17
+ 23176 1
= 23177 135
imp 23178 89
all 23179
imp 23180 89
imp 108 23181
imp 23175 23182
all 23183
all 23184
spec 144 712 2647
spec 23185 712 23186
spec 23169 239 23187
spec 23154 705 23188
spec 92 712 2647
mp 23142 23189 23190
mp 711 23191 2647
mp 23105 23137 23192
mp 23084 23099 23193
+ 21575 1
= 23195 22843
imp 23196 89
all 23197
imp 23198 89
= 23076 21575
imp 23200 89
all 23201
imp 23202 89
= 23090 23039
imp 23204 89
all 23205
imp 23206 89
+ 23039 1
= 23208 5
imp 23209 89
all 23210
imp 23211 89
imp 23212 23094
imp 23207 23213
+ 23056 1740
+ 23215 1
= 23216 17
imp 23217 89
all 23218
imp 23219 89
= 23216 5
imp 23221 89
all 23222
imp 23223 89
imp 108 23224
imp 23220 23225
all 23226
spec 125 23097 2647
spec 23227 715 23228
spec 23214 716 23229
* 707 168
+ 23231 1
= 23232 21575
imp 23233 89
all 23234
imp 23235 89
= 23076 23231
imp 23237 89
all 23238
imp 23239 89
* 1231 239
= 23090 23241
imp 23242 89
all 23243
imp 23244 89
+ 23241 1
= 23246 5
imp 23247 89
all 23248
imp 23249 89
imp 23250 23094
imp 23245 23251
* 705 6
spec 23227 23253 23228
spec 23252 715 23254
= 23097 23253
= 23075 1
imp 23257 23094
spec 110 23097 2647
spec 23258 23253 23259
= 1 23231
mulS 705 5
law 23262
refl 23253
law 23264
subst 23261 23253 23097 23263 23265
mp 23256 23260 23266
mp 23240 23255 23267
= 23246 13854
imp 23269 89
all 23270
imp 23271 89
imp 1075 23272
imp 19964 23273
= 1741 1740
imp 23275 89
all 23276
imp 23277 89
* 1740 17
+ 23279 1
= 23280 13885
imp 23281 89
all 23282
imp 23283 89
imp 108 23284
imp 23278 23285
all 23286
* 1576 17
+ 23288 1
= 23289 148
imp 23290 89
all 23291
imp 23292 89
imp 108 23293
imp 2933 23294
all 23295
all 23296
spec 157 705 2647
spec 23297 705 23298
spec 23287 6 23299
spec 23274 1 23300
spec 92 705 2647
mp 19960 23301 23302
mp 186 23303 2647
mp 23236 23268 23304
mp 23203 23230 23305
= 716 716
spec 23197 17 2647
mp 23307 23308 22958
intro 23309
mp 23199 23306 23310
mp 23080 23194 23311
mp 23034 23074 23312
= 716 713
= 22843 1
imp 23315 23049
spec 110 716 2647
spec 23316 713 23317
= 1 22825
refl 713
law 23320
subst 23319 713 519 2647 23321
subst 23315 519 713 23322 2647
mp 23314 23318 23323
mp 23030 23313 23324
mp 23024 23025 23325
intro 23326
imp 204 89
spec 221 1 2647
spec 220 5 23329
mp 23328 23330 2647
mp 186 23327 23331
intro 23332
dne 23333
intro 23334
intro 23335
intro 23336
gen 23337
gen 23338
gen 23339
gen 23340
gen 23341
gen 23342
mp 726 23018 23343
intro 23344
+ 5 475
= 23346 127
spec 3217 475 2647
* 5 575
+ 17 23349
= 23350 1
spec 20159 475 20160
subst 23351 476 127 22790 23352
mp 23347 23348 23353
intro 23354
mp 3219 2647 23355
intro 23356
gen 23357
mp 479 22785 23358
intro 23359
dne 23360
intro 23361
gen 23362
gen 23363
gen 23364
gen 23365
mp 704 23345 23366
intro 23367
* 7616 1
* 12595 17
s 23370
= 23369 23371
imp 23372 89
all 23373
imp 23374 89
imp 2978 23375
all 23376
imp 23377 89
all 23378
imp 204 523
imp 362 23380
all 23381
* 1349 1
* 12022 17
s 23384
= 23383 23385
imp 23386 89
all 23387
imp 23388 89
imp 391 23389
all 23390
imp 23391 89
all 23392
imp 23393 89
imp 23382 23394
imp 514 23395
spec 589 17 2647
spec 23396 5 23397
mp 640 23398 2647
mp 647 23399 2647
+ 12600 112
= 5 23401
imp 23402 89
all 23403
imp 23404 89
imp 23405 89
imp 22664 23406
imp 23407 89
imp 842 21813
imp 826 23409
all 23410
all 23411
imp 23412 89
imp 23408 23413
imp 23414 89
imp 23415 89
all 23416
imp 23417 89
s 22787
* 574 519
+ 23420 17
* 23419 23421
+ 519 23422
= 23423 609
imp 23424 89
all 23425
imp 23426 89
imp 23427 89
imp 607 23428
imp 23429 89
* 13097 112
s 23431
* 13096 666
+ 23433 127
* 23432 23434
+ 666 23435
= 23436 668
imp 23437 89
all 23438
imp 23439 89
imp 23440 89
imp 665 23441
imp 23442 89
imp 675 23443
imp 658 23444
all 23445
all 23446
imp 23447 89
imp 23430 23448
imp 23449 89
s 466
* 460 127
+ 23452 5
* 23451 23453
+ 127 23454
spec 23416 23455 2647
= 25 574
imp 23457 89
all 23458
imp 23459 89
spec 18316 460 18317
= 128 574
imp 23462 89
all 23463
imp 23464 89
imp 3102 121
imp 2041 23466
spec 19044 112 19045
spec 23467 460 23468
mp 18327 23469 2647
+ 17228 1
= 23471 574
imp 23472 89
all 23473
imp 23474 89
= 128 17228
imp 23476 89
all 23477
imp 23478 89
= 1240 17231
imp 23480 89
all 23481
imp 23482 89
+ 17231 1
= 23484 5
imp 23485 89
all 23486
imp 23487 89
imp 23488 3102
imp 23483 23489
= 2514 17
imp 23491 89
all 23492
imp 23493 89
imp 108 3107
imp 23494 23495
all 23496
spec 125 112 2647
spec 23497 16802 23498
spec 23490 460 23499
= 112 16802
imp 2750 3102
spec 110 112 2647
spec 23502 16802 23503
= 1 17228
spec 56 112 2647
refl 16802
law 23507
subst 23505 16802 112 23506 23508
mp 23501 23504 23509
mp 23479 23500 23510
= 287 239
imp 23512 89
all 23513
imp 23514 89
= 287 705
imp 23516 89
all 23517
imp 23518 89
= 23484 712
imp 23520 89
all 23521
imp 23522 89
imp 3102 23523
imp 23519 23524
= 287 707
imp 23526 89
all 23527
imp 23528 89
+ 16800 1
= 23530 21575
imp 23531 89
all 23532
imp 23533 89
imp 108 23534
imp 23529 23535
all 23536
= 23530 148
imp 23538 89
all 23539
imp 23540 89
imp 108 23541
imp 640 23542
all 23543
all 23544
spec 157 51 2647
spec 23545 168 23546
spec 23537 112 23547
spec 23525 112 23548
spec 368 17 2647
mp 23515 23549 23550
spec 92 112 2647
mp 12548 23551 23552
mp 23475 23511 23553
mp 23465 23470 23554
mp 23460 23461 23555
mp 607 2647 23556
* 1 23453
+ 23558 127
* 23559 461
+ 23560 5
= 23455 23561
spec 23425 23559 2647
s 617
* 23564 23421
+ 519 23565
* 1 23421
+ 23567 519
* 23568 575
+ 23569 17
= 23566 23570
s 22665
* 12594 659
+ 23573 5
* 23572 23574
+ 659 23575
* 1 23574
+ 23577 659
* 23578 12595
+ 23579 5
= 23576 23580
all 23581
s 22684
* 13096 17
+ 23584 5
* 23583 23585
+ 17 23586
* 1 23585
+ 23588 17
* 23589 13097
+ 23590 5
= 23587 23591
all 23592
all 23593
spec 602 460 2647
spec 23594 127 23595
spec 23582 5 23596
spec 23571 1 23597
mp 23562 23563 23598
intro 23599
mp 23427 23557 23600
intro 23601
mp 23430 2647 23602
= 22727 23435
imp 23604 89
all 23605
imp 23606 89
* 14001 1
= 23608 5
imp 23609 89
all 23610
imp 23611 89
+ 833 5
= 23613 21373
imp 23614 89
all 23615
imp 23616 89
imp 23617 89
imp 21372 23618
imp 23619 89
imp 23612 23620
imp 21380 23621
+ 23573 112
* 23371 23623
= 169 21382
imp 23625 89
all 23626
imp 23627 89
+ 21387 17
= 866 23629
imp 23630 89
all 23631
imp 23632 89
imp 23633 89
imp 23628 23634
imp 23635 89
* 21382 1
= 23637 5
imp 23638 89
all 23639
imp 23640 89
+ 866 5
= 23642 23629
imp 23643 89
all 23644
imp 23645 89
imp 23646 89
imp 23628 23647
imp 23648 89
imp 23641 23649
imp 23636 23650
all 23651
= 169 21934
imp 23653 89
all 23654
imp 23655 89
+ 21939 17
= 1379 23657
imp 23658 89
all 23659
imp 23660 89
imp 23661 89
imp 23656 23662
imp 23663 89
* 21934 1
= 23665 5
imp 23666 89
all 23667
imp 23668 89
+ 1379 5
= 23670 23657
imp 23671 89
all 23672
imp 23673 89
imp 23674 89
imp 23656 23675
imp 23676 89
imp 23669 23677
imp 23664 23678
all 23679
all 23680
= 1363 609
imp 23682 89
all 23683
imp 23684 89
imp 23685 89
imp 607 23686
imp 23687 89
+ 1363 5
= 23689 609
imp 23690 89
all 23691
imp 23692 89
imp 23693 89
imp 607 23694
imp 23695 89
imp 621 23696
imp 23688 23697
all 23698
all 23699
all 23700
spec 635 659 2647
spec 23701 519 23702
spec 23681 5 23703
spec 23652 1 23704
spec 23622 23624 23705
mp 675 23706 2647
= 22727 23432
imp 23708 89
all 23709
imp 23710 89
* 1231 666
s 23712
* 23713 127
s 23714
= 23608 23715
imp 23716 89
all 23717
imp 23718 89
* 23715 5
= 23608 23720
imp 23721 89
all 23722
imp 23723 89
imp 23719 23724
= 23637 17
imp 23726 89
all 23727
imp 23728 89
= 23637 69
imp 23730 89
all 23731
imp 23732 89
imp 23729 23733
all 23734
spec 429 7616 2647
spec 23735 23371 23736
spec 23725 23623 23737
* 6408 1
= 23739 23715
imp 23740 89
all 23741
imp 23742 89
imp 10871 23743
spec 23744 5 2647
mp 658 23745 2647
mp 23711 23738 23746
mp 23607 23707 23747
intro 23748
intro 23749
gen 23750
gen 23751
mp 23447 23603 23752
intro 23753
mp 23450 23456 23754
intro 23755
mp 23418 2647 23756
intro 23757
gen 23758
mp 23379 23400 23759
intro 23760
dne 23761
intro 23762
intro 23763
intro 23764
gen 23765
gen 23766
gen 23767
gen 23768
mp 699 23368 23769
intro 23770
mp 607 2647 2647
intro 23772
intro 23773
mp 615 2647 23774
intro 23775
dne 23776
mp 607 2647 23777
mp 613 2647 2647
intro 23779
intro 23780
mp 615 2647 23781
intro 23782
dne 23783
= 3130 23401
imp 23785 89
all 23786
imp 23787 89
= 22665 17
imp 23789 89
all 23790
+ 666 112
+ 13102 127
= 23792 23793
imp 23794 89
all 23795
imp 23796 89
* 8 12595
+ 23798 112
= 3130 23799
spec 23795 8 2647
* 18 13097
+ 23802 127
= 16450 23803
* 5 12595
+ 23805 112
subst 16932 659 23806 2647 17451
* 17 13097
+ 23808 127
+ 23809 1
= 23810 23803
* 13097 5
= 1 23812
refl 22665
law 23814
subst 23813 22665 17 2647 23815
subst 18382 17 22665 23816 18384
+ 23809 23812
= 23818 1
* 127 519
* 1 23820
* 5 23820
* 5 519
+ 23823 112
+ 23822 23824
+ 5 23825
+ 17296 23826
+ 23821 23827
+ 1 23828
= 1 23803
= 23803 1
+ 23822 23823
+ 5 23832
+ 17296 23833
+ 23821 23834
+ 1 23835
+ 23836 112
* 519 659
* 5 23838
* 5 659
* 17 23838
* 17 659
+ 23841 23842
+ 17 23843
+ 23840 23844
+ 23839 23845
+ 5 23846
+ 23847 127
= 23848 1
+ 23835 112
+ 1 23850
+ 23846 127
+ 5 23852
= 23853 8
= 23852 1
+ 23834 112
+ 23821 23856
+ 23845 127
+ 23839 23858
+ 23839 1
= 23859 23860
= 23858 1
+ 23833 112
+ 17296 23863
+ 23844 127
+ 23840 23865
+ 23840 1
= 23866 23867
= 23865 1
+ 23832 112
+ 5 23870
+ 23843 127
+ 17 23872
= 23873 25
+ 23843 1
+ 23842 1
+ 23841 23876
= 23875 23877
* 659 666
* 112 23879
+ 23880 5
+ 23881 1
+ 23880 8
= 23882 23883
all 23884
spec 23 23822 2647
spec 23885 23823 23886
spec 23878 112 23887
refl 23871
law 23889
subst 23874 23870 23825 23888 23890
+ 23844 1
+ 17 23875
= 23892 23893
spec 19452 23832 19453
spec 23894 112 23895
subst 23869 23871 23826 23891 23896
refl 23864
law 23898
subst 23868 23863 23826 23897 23899
+ 23845 1
+ 23840 23892
= 23901 23902
* 17 666
+ 23904 5
+ 23905 1
+ 23904 8
= 23906 23907
all 23908
spec 23 17296 2647
spec 23909 23833 23910
spec 23903 112 23911
subst 23862 23864 23827 23900 23912
refl 23857
law 23914
subst 23861 23856 23827 23913 23915
+ 23846 1
+ 23839 23901
= 23917 23918
* 17 23879
+ 23920 5
+ 23921 1
+ 23920 8
= 23922 23923
all 23924
spec 23 23821 2647
spec 23925 23834 23926
spec 23919 112 23927
subst 23855 23857 23828 23916 23928
refl 23851
law 23930
subst 23854 23850 23828 23929 23931
+ 23847 1
+ 5 23917
= 23933 23934
spec 22 23835 16631
spec 23935 112 23936
subst 23849 23851 23829 23932 23937
= 23803 17076
= 23802 1
+ 23820 519
+ 51 23941
* 13 23942
+ 23838 659
+ 51 23944
* 995 23945
= 23946 1
+ 23821 17296
+ 1 23948
+ 23949 23833
+ 23839 23840
+ 5 23951
+ 23952 23844
= 23953 1
+ 23948 23833
+ 1 23955
+ 23951 23844
+ 5 23957
= 23958 8
+ 23951 1
+ 23839 23867
= 23960 23961
spec 23925 17296 23926
spec 23962 23833 23963
refl 23956
law 23965
subst 23959 23955 23835 23964 23966
+ 23952 1
+ 5 23960
= 23968 23969
spec 22 23948 16631
spec 23970 23833 23971
subst 23954 23956 23836 23967 23972
* 1 23942
* 5 23942
+ 23974 23975
* 5 23945
* 17 23945
+ 23977 23978
= 23979 1
+ 23949 23975
+ 23952 23978
= 23982 23968
= 23978 1
* 5 23941
+ 20104 23985
* 17 23944
+ 16772 23987
= 23988 1
+ 5 23985
+ 17 23987
= 23991 25
+ 23838 1
* 17 23993
+ 23841 70
= 23994 23995
spec 20117 23820 20118
spec 23996 519 23997
refl 23990
law 23999
subst 23992 23985 23832 23998 24000
+ 1 23987
= 23988 24002
refl 23986
law 24004
subst 24003 20104 5 20107 24005
subst 23989 23990 23833 24001 24006
spec 20113 23941 20119
subst 23984 23986 23833 24007 24008
refl 23981
law 24010
subst 23983 23975 23833 24009 24011
+ 1 23978
= 23979 24013
= 23977 1
* 1 23941
+ 52 24016
* 5 23944
+ 20104 24018
= 24019 1
+ 1 24016
+ 5 24018
= 24022 8
* 5 23993
+ 23839 59
= 24024 24025
spec 74 1 2647
spec 73 23820 24027
spec 24026 519 24028
refl 24021
law 24030
subst 24023 24016 23948 24029 24031
+ 1 24018
= 24019 24033
spec 53 1 2647
refl 24017
law 24036
subst 24034 52 1 24035 24037
subst 24020 24021 23949 24032 24038
* 5 287
+ 20104 59
= 24040 24041
spec 73 51 24027
spec 24042 23941 24043
subst 24015 24017 23949 24039 24044
refl 23976
law 24046
subst 24014 23974 23949 24045 24047
subst 23980 23981 23950 24012 24048
* 995 1
+ 59 70
= 24050 24051
spec 80 1 2647
spec 79 5 24053
spec 24052 23942 24054
subst 23947 23976 23950 24049 24055
subst 23947 23950 23836 23973 24056
* 13 12595
* 995 13097
= 24059 24050
= 13097 1
+ 23941 51
+ 23944 51
= 24063 1
+ 23820 17750
+ 23838 287
+ 51 23993
= 24066 24067
+ 23879 8
+ 23879 1
+ 5 24070
= 24069 24071
all 24072
spec 34 23820 2647
spec 24073 51 24074
spec 24068 519 24075
+ 23820 17809
+ 659 51
+ 23838 24078
= 24079 23993
= 2514 20644
spec 15 519 2647
spec 24081 51 24082
refl 24077
law 24084
subst 24080 17809 17750 24083 24085
+ 23944 1
+ 23838 2514
= 24087 24088
+ 23879 5
+ 24090 1
= 24091 24069
all 24092
spec 23 23820 2647
spec 24093 519 24094
spec 24089 51 24095
subst 24064 24077 24065 24086 24096
subst 24064 24065 23942 24076 24097
s 23941
= 1 24063
+ 23941 0
s 24101
+ 23944 0
s 24103
= 24104 193
add0 23941
law 24106
refl 24102
law 24108
subst 24105 24101 23941 24107 24109
addS 23941 0
law 24111
subst 24064 24102 24099 24110 24112
refl 24062
law 24114
subst 24100 24062 24099 24113 24115
= 13097 193
= 13096 1
* 17745 519
* 17750 659
= 24120 1
+ 519 23820
spec 24081 23820 24082
+ 17231 23820
* 51 659
+ 24125 23838
+ 1 23838
= 24126 24127
spec 56 519 2647
refl 24124
law 24130
subst 24128 17231 519 24129 24131
* 17750 1
* 519 1
+ 55 24134
= 24133 24135
spec 16841 127 16842
spec 24136 519 24137
subst 24121 24124 24122 24132 24138
subst 24121 24122 23941 24123 24139
* 1 659
= 13096 24141
refl 12594
law 24143
subst 24142 705 17745 18297 24144
subst 24118 24119 23941 24140 24145
refl 12595
law 24147
subst 24117 12594 23941 24146 24148
subst 24061 24099 24062 24116 24149
subst 24061 24062 23942 24098 24150
refl 24058
law 24152
subst 24060 12595 23942 24151 24153
= 23802 13102
spec 20159 1 20160
refl 23798
law 24157
subst 24155 8 13 24156 24158
subst 23940 24058 23943 24154 24159
subst 23940 23943 23836 24057 24160
refl 23799
law 24162
subst 23939 23798 23836 24161 24163
subst 23831 23837 23829 23938 24164
subst 23830 23799 23829 24165 24163
+ 23826 23949
+ 23842 127
+ 23841 24168
+ 17 24169
+ 24170 23952
= 24171 1
+ 17296 23825
+ 23821 24173
+ 1 24174
+ 5 24175
+ 23840 24169
+ 23839 24177
+ 5 24178
+ 17 24179
= 24180 1
+ 5 24174
+ 1 24182
+ 17 24178
+ 5 24184
= 24185 8
= 24184 1
+ 5 24173
+ 23821 24188
+ 17 24177
+ 23839 24190
= 24191 23860
+ 17 23867
+ 23840 25
= 24193 24194
spec 20028 17296 20029
spec 24195 23825 24196
refl 24189
law 24198
subst 24192 24188 23827 24197 24199
+ 17 23860
+ 23839 25
= 24201 24202
spec 20028 23821 20029
spec 24203 24173 24204
subst 24187 24189 23828 24200 24205
refl 24183
law 24207
subst 24186 24182 23828 24206 24208
spec 20028 1 20029
spec 32 24174 24210
subst 24181 24183 23829 24209 24211
+ 23825 23949
+ 5 24213
+ 24169 23952
+ 17 24215
= 24216 25
= 24215 1
+ 17296 23824
+ 23821 24219
+ 1 24220
+ 23822 24221
+ 23840 24168
+ 23839 24223
+ 5 24224
+ 23841 24225
= 24226 1
+ 23822 24220
+ 1 24228
+ 23841 24224
+ 5 24230
= 24231 8
= 24230 1
+ 23822 24219
+ 23821 24234
+ 23841 24223
+ 23839 24236
= 24237 23860
+ 23841 23867
+ 23841 1
+ 23840 24240
= 24239 24241
+ 23880 1
+ 5 24243
= 23883 24244
all 24245
spec 34 23822 2647
spec 24246 17296 24247
spec 24242 23824 24248
refl 24235
law 24250
subst 24238 24234 24173 24249 24251
+ 23841 23860
+ 23839 24240
= 24253 24254
spec 24246 23821 24247
spec 24255 24219 24256
subst 24233 24235 24174 24252 24257
refl 24229
law 24259
subst 24232 24228 24174 24258 24260
+ 23841 8
+ 5 24240
= 24262 24263
spec 24246 1 24247
spec 24264 24220 24265
subst 24227 24229 24175 24261 24266
+ 23824 23949
+ 23822 24268
+ 24168 23952
+ 23841 24270
= 24271 24240
= 24270 1
+ 17296 112
+ 23821 24274
+ 1 24275
+ 23823 24276
+ 23840 127
+ 23839 24278
+ 5 24279
+ 23842 24280
= 24281 1
+ 23823 24275
+ 1 24283
+ 23842 24279
+ 5 24285
= 24286 8
= 24285 1
+ 23823 24274
+ 23821 24289
+ 23842 24278
+ 23839 24291
= 24292 23860
+ 23842 23867
+ 23840 23876
= 24294 24295
* 112 666
+ 24297 8
+ 24297 1
+ 5 24299
= 24298 24300
all 24301
spec 34 23823 2647
spec 24302 17296 24303
spec 24296 112 24304
refl 24290
law 24306
subst 24293 24289 24219 24305 24307
+ 23842 23860
+ 23839 23876
= 24309 24310
spec 24302 23821 24303
spec 24311 24274 24312
subst 24288 24290 24220 24308 24313
refl 24284
law 24315
subst 24287 24283 24220 24314 24316
+ 23842 8
+ 5 23876
= 24318 24319
spec 24302 1 24303
spec 24320 24275 24321
subst 24282 24284 24221 24317 24322
+ 112 23949
+ 23823 24324
+ 127 23952
+ 23842 24326
= 24327 23876
= 24326 1
+ 112 23948
+ 1 24330
+ 127 23951
+ 5 24332
= 24333 8
= 24332 1
+ 112 17296
+ 23821 24336
+ 127 23840
+ 23839 24338
= 24339 23860
spec 18226 17296 18227
refl 24337
law 24342
subst 24340 24336 24274 24341 24343
+ 127 23860
+ 23839 128
= 24345 24346
spec 17616 23821 17617
spec 24347 17296 24348
subst 24335 24337 24275 24344 24349
refl 24331
law 24351
subst 24334 24330 24275 24350 24352
spec 17616 1 17617
spec 16470 23948 24354
subst 24329 24331 24276 24353 24355
refl 24325
law 24357
subst 24328 24324 24276 24356 24358
+ 24168 1
+ 23842 128
= 24360 24361
+ 24297 5
+ 24363 1
= 24364 24298
all 24365
spec 23 23823 2647
spec 24366 112 24367
spec 24362 23949 24368
subst 24273 24325 24277 24359 24369
subst 24273 24277 24221 24323 24370
refl 24269
law 24372
subst 24272 24268 24221 24371 24373
+ 24169 1
+ 23841 24360
= 24375 24376
spec 23885 23824 23886
spec 24377 23949 24378
subst 24218 24269 24222 24374 24379
subst 24218 24222 24175 24267 24380
refl 24214
law 24382
subst 24217 24213 24175 24381 24383
+ 24170 1
+ 17 24375
= 24385 24386
spec 19452 23825 19453
spec 24387 23949 24388
subst 24172 24214 24176 24384 24389
subst 24172 24176 23829 24212 24390
+ 23826 22665
+ 24170 23812
= 24393 24385
= 23812 1
* 23942 1
* 23945 5
= 24397 1
* 23941 1
+ 55 24399
* 23944 5
+ 16823 24401
= 24402 1
+ 1 24399
+ 5 24401
= 24405 8
= 24401 1
* 23820 1
+ 24408 24134
* 23838 5
* 659 5
+ 24410 24411
= 24412 1
+ 23821 24134
+ 23839 24411
= 24415 23860
* 659 1
= 24417 24141
spec 66 519 2647
spec 24418 1 24419
refl 24414
law 24421
subst 24416 24134 17296 24420 24422
+ 1 24411
= 24412 24424
= 24410 1
* 127 17296
* 519 23840
= 24428 1
* 1 127
* 24430 519
* 23823 1
* 5 24134
= 24432 24433
spec 86 1 2647
spec 85 127 24435
spec 24434 519 24436
* 16786 519
* 519 5
* 24439 659
= 24440 24141
= 24134 17296
spec 66 127 2647
spec 24442 1 24443
refl 24438
law 24445
subst 24441 16786 24430 24444 24446
= 1 24440
* 24439 1
* 519 59
= 24449 24450
* 24411 1
* 659 59
= 24452 24453
all 24454
spec 86 127 2647
spec 24455 1 24456
spec 24451 519 24457
subst 24448 24438 24427 24458 24446
subst 24429 24438 24431 24447 24459
subst 24429 24431 23821 24437 24460
* 127 24134
* 519 24411
= 24463 24134
refl 24462
law 24465
subst 24464 24134 17296 24420 24466
* 23838 1
* 519 24417
= 24468 24469
spec 24455 519 24456
spec 24470 1 24471
subst 24426 24462 24427 24467 24472
subst 24426 24427 23821 24461 24473
refl 24409
law 24475
subst 24425 24408 23821 24474 24476
subst 24413 24414 23948 24423 24477
* 23944 1
+ 24468 24417
= 24479 24480
* 24090 1
* 23879 1
+ 24483 59
= 24482 24484
all 24485
spec 80 23820 2647
spec 24486 519 24487
spec 24481 1 24488
subst 24407 24409 23948 24478 24489
refl 24404
law 24491
subst 24406 24399 23948 24490 24492
+ 1 24401
= 24402 24494
spec 56 1 2647
refl 24400
law 24497
subst 24495 55 1 24496 24498
subst 24403 24404 23949 24493 24499
* 23945 1
+ 55 24479
= 24501 24502
spec 16841 23941 16842
spec 24503 1 24504
subst 24398 24400 23949 24500 24505
= 23812 64
subst 24507 12595 23942 24151 23815
subst 24395 24396 23949 24506 24508
refl 24392
law 24510
subst 24394 22665 23949 24509 24511
+ 1 23812
= 23818 24513
= 23809 1
= 23809 17076
= 23808 1
= 23808 70
refl 23805
law 24519
subst 24518 12595 23942 24151 24520
subst 24517 23975 23833 24009 24521
refl 23806
law 24523
subst 24516 23805 23833 24522 24524
subst 24515 23863 23826 23897 24525
+ 23806 22665
refl 24527
law 24528
subst 24514 23806 23826 24526 24529
subst 23819 24392 24167 24512 24530
subst 23819 24167 23829 24391 24531
subst 23819 23829 23799 24166 24532
subst 23811 22665 17 23817 24533
subst 23804 23806 659 23807 24534
mp 23800 23801 24535
intro 24536
mp 23797 2647 24537
intro 24538
gen 24539
mp 23791 2647 24540
intro 24541
dne 24542
mp 23788 2647 24543
intro 24544
gen 24545
mp 612 23784 24546
intro 24547
dne 24548
mp 626 23778 24549
intro 24550
intro 24551
intro 24552
gen 24553
gen 24554
gen 24555
gen 24556
gen 24557
mp 636 23771 24558
intro 24559
* 127 112
+ 24561 17
* 809 24562
+ 112 24563
= 24564 1
* 5 112
* 1 24566
* 17 112
* 1 24568
* 17 911
* 1 24570
+ 17 24568
+ 5 24572
+ 24571 24573
+ 24569 24574
+ 24567 24575
+ 64 24576
* 5 24562
+ 24578 112
* 24579 705
+ 24580 17
= 1 24581
= 24581 1
+ 24571 24572
+ 24569 24584
+ 24567 24585
+ 64 24586
+ 24587 5
* 5 17
* 17 127
* 5 24590
* 112 127
* 5 24592
* 112 958
* 5 24594
+ 112 24592
+ 24595 24596
+ 24593 24597
+ 24591 24598
+ 24589 24599
+ 24600 17
= 24601 1
+ 24586 5
+ 64 24603
+ 24599 17
+ 24589 24605
+ 24589 1
= 24606 24607
= 24605 1
+ 24585 5
+ 24567 24610
+ 24598 17
+ 24591 24612
+ 24591 1
= 24613 24614
= 24612 1
+ 24584 5
+ 24569 24617
+ 24597 17
+ 24593 24619
+ 24593 1
= 24620 24621
= 24619 1
+ 24572 5
+ 24571 24624
+ 24596 17
+ 24595 24626
+ 24595 1
= 24627 24628
= 24626 1
+ 5 24568
+ 17 24631
spec 18964 24568 18965
+ 24568 5
+ 17 24634
+ 24592 17
+ 112 24636
= 24637 113
+ 24592 1
+ 1 24592
= 24639 24640
spec 15 24568 2647
spec 24641 5 24642
refl 24635
law 24644
subst 24638 24634 24631 24643 24645
+ 24596 1
+ 112 24639
= 24647 24648
spec 16489 24568 16490
spec 24649 5 24650
subst 24630 24635 24632 24646 24651
subst 24630 24632 24573 24633 24652
refl 24625
law 24654
subst 24629 24624 24573 24653 24655
+ 24597 1
+ 24595 24647
= 24657 24658
* 127 1245
* 17 24660
+ 24661 5
+ 24662 1
+ 24661 8
= 24663 24664
all 24665
spec 23 24571 2647
spec 24666 24572 24667
spec 24659 5 24668
subst 24623 24625 24574 24656 24669
refl 24618
law 24671
subst 24622 24617 24574 24670 24672
+ 24598 1
+ 24593 24657
= 24674 24675
* 17 23820
+ 24677 5
+ 24678 1
+ 24677 8
= 24679 24680
all 24681
spec 23 24569 2647
spec 24682 24584 24683
spec 24676 5 24684
subst 24616 24618 24575 24673 24685
refl 24611
law 24687
subst 24615 24610 24575 24686 24688
+ 24599 1
+ 24591 24674
= 24690 24691
* 112 519
* 17 24693
+ 24694 5
+ 24695 1
+ 24694 8
= 24696 24697
all 24698
spec 23 24567 2647
spec 24699 24585 24700
spec 24692 5 24701
subst 24609 24611 24576 24689 24702
refl 24604
law 24704
subst 24608 24603 24576 24703 24705
+ 24600 1
+ 24589 24690
= 24707 24708
+ 24634 1
+ 24568 8
= 24710 24711
all 24712
spec 23 64 2647
spec 24713 24586 24714
spec 24709 5 24715
subst 24602 24604 24577 24706 24716
= 24581 42
= 24580 1
+ 24569 17
+ 64 24720
* 24721 16718
+ 24593 112
+ 24589 24723
* 24724 17745
= 24725 1
+ 64 24567
+ 24727 24585
+ 24589 24591
+ 24729 1
+ 24589 24614
= 24730 24731
spec 24713 24567 24714
spec 24732 24585 24733
* 64 16718
* 24720 16718
+ 24735 24736
* 24589 17745
* 24723 17745
+ 24738 24739
= 24740 1
+ 24727 24736
+ 24729 24739
= 24743 24730
= 24739 1
+ 24569 24571
+ 24746 24572
+ 24593 24595
+ 24748 1
+ 24593 24628
= 24749 24750
spec 24682 24571 24683
spec 24751 24572 24752
* 24569 16718
* 17 16718
+ 24754 24755
* 24593 17745
* 112 17745
+ 24757 24758
= 24759 1
+ 24746 24755
+ 24748 24758
= 24762 24749
= 24758 1
+ 16772 24568
+ 16774 24592
= 24766 24640
refl 24765
law 24768
subst 24767 16772 17 16777 24769
spec 16783 112 16791
subst 24764 24765 24572 24770 24771
refl 24761
law 24773
subst 24763 24755 24572 24772 24774
+ 1 24758
= 24759 24776
= 24757 1
* 24569 51
* 24569 112
+ 24779 24780
* 24593 51
* 24593 127
+ 24782 24783
= 24784 1
+ 24569 24780
+ 24593 24783
= 24787 24621
= 24783 1
* 24568 112
* 1 24790
* 24592 127
* 5 24792
= 24793 59
* 24592 1
* 112 16786
= 24795 24796
* 16785 1
* 127 59
= 24798 24799
all 24800
spec 86 17 2647
spec 24801 112 24802
spec 24797 112 24803
refl 24791
law 24805
subst 24794 24790 24570 24804 24806
* 24593 1
* 5 24795
= 24808 24809
spec 85 24568 24435
spec 24810 112 24811
subst 24789 24791 24571 24807 24812
refl 24786
law 24814
subst 24788 24780 24571 24813 24815
+ 1 24783
= 24784 24817
spec 53 24569 2647
refl 24781
law 24820
subst 24818 24779 24569 24819 24821
subst 24785 24786 24746 24816 24822
* 24593 287
+ 24782 24808
= 24824 24825
* 24677 8
* 24677 5
* 24677 1
+ 24828 24829
= 24827 24830
all 24831
spec 74 24569 2647
spec 24832 51 24833
spec 24826 112 24834
subst 24778 24781 24746 24823 24835
refl 24756
law 24837
subst 24777 24754 24746 24836 24838
subst 24760 24761 24747 24775 24839
* 24723 1
+ 24808 418
= 24841 24842
* 24678 1
+ 24829 59
= 24844 24845
all 24846
spec 80 24569 2647
spec 24847 17 24848
spec 24843 16718 24849
subst 24745 24756 24747 24840 24850
subst 24745 24747 24585 24753 24851
refl 24742
law 24853
subst 24744 24736 24585 24852 24854
+ 1 24739
= 24740 24856
= 24738 1
* 64 51
* 64 112
+ 24859 24860
* 24589 51
* 24589 127
+ 24862 24863
= 24864 1
+ 64 24860
+ 24589 24863
= 24867 24607
* 24589 1
* 5 70
= 24869 24870
spec 85 5 24435
spec 24871 112 24872
refl 24866
law 24874
subst 24868 24860 24567 24873 24875
+ 1 24863
= 24864 24877
spec 53 64 2647
refl 24861
law 24880
subst 24878 24859 64 24879 24881
subst 24865 24866 24727 24876 24882
* 24589 287
+ 24862 24869
= 24884 24885
* 24568 8
* 24568 5
* 24568 1
+ 24888 24889
= 24887 24890
all 24891
spec 74 64 2647
spec 24892 51 24893
spec 24886 112 24894
subst 24858 24861 24727 24883 24895
refl 24737
law 24897
subst 24857 24735 24727 24896 24898
subst 24741 24742 24728 24855 24899
* 24724 1
+ 24869 24841
= 24901 24902
* 24634 1
+ 24889 59
= 24904 24905
all 24906
spec 80 64 2647
spec 24907 24720 24908
spec 24903 16718 24909
subst 24726 24737 24728 24900 24910
subst 24726 24728 24587 24734 24911
* 24721 239
* 24724 705
= 24914 24901
= 705 1
= 1 17807
= 17807 1
= 18282 193
add0 112
law 24920
refl 16738
law 24922
subst 24919 16737 112 24921 24923
addS 112 0
law 24925
subst 24918 16738 239 24924 24926
refl 16734
law 24928
subst 24917 16734 239 24927 24929
subst 24916 16734 16718 18228 24930
refl 24913
law 24932
subst 24915 239 16718 24931 24933
* 1 705
= 24580 24935
= 24579 1
+ 64 24569
+ 24938 17
+ 24589 24593
+ 24940 1
+ 24589 24621
= 24941 24942
spec 24713 24569 24714
spec 24943 17 24944
= 24579 16450
= 24578 1
* 1 24631
* 5 25
+ 24589 59
= 24949 24950
spec 73 5 24027
spec 24951 24568 24952
= 24578 59
= 24562 1
= 24562 42
= 16786 24430
spec 66 112 2647
spec 24957 17 24958
refl 592
law 24960
subst 24956 503 24568 24959 24961
subst 24955 24634 24631 24643 24962
refl 595
law 24964
subst 24954 592 24631 24963 24965
subst 24947 24948 24938 24953 24966
refl 596
law 24968
subst 24946 595 24938 24967 24969
subst 24937 24939 24721 24945 24970
refl 597
law 24972
subst 24936 596 24721 24971 24973
subst 24719 24913 24722 24934 24974
subst 24719 24722 24587 24912 24975
refl 598
law 24977
subst 24718 597 24587 24976 24978
subst 24583 24588 24577 24717 24979
subst 24582 598 24577 24980 24978
+ 24571 24631
+ 24569 24982
+ 24567 24983
+ 64 24984
+ 17 24985
+ 17 24592
+ 24595 24987
+ 24593 24988
+ 24591 24989
+ 24589 24990
+ 112 24991
= 24992 1
+ 17 24984
+ 64 24994
+ 112 24990
+ 24589 24996
= 24997 24607
= 24996 1
+ 17 24983
+ 24567 25000
+ 112 24989
+ 24591 25002
= 25003 24614
= 25002 1
+ 17 24982
+ 24569 25006
+ 112 24988
+ 24593 25008
= 25009 24621
= 25008 1
+ 24571 24632
+ 112 24987
+ 24595 25013
= 25014 24628
refl 25012
law 25016
subst 25015 24632 24573 24633 25017
+ 112 24628
+ 24595 113
= 25019 25020
spec 16471 24571 16472
spec 25021 24631 25022
subst 25011 25012 24574 25018 25023
refl 25007
law 25025
subst 25010 25006 24574 25024 25026
+ 112 24621
+ 24593 113
= 25028 25029
spec 16471 24569 16472
spec 25030 24982 25031
subst 25005 25007 24575 25027 25032
refl 25001
law 25034
subst 25004 25000 24575 25033 25035
+ 112 24614
+ 24591 113
= 25037 25038
spec 16471 24567 16472
spec 25039 24983 25040
subst 24999 25001 24576 25036 25041
refl 24995
law 25043
subst 24998 24994 24576 25042 25044
+ 112 24607
+ 24589 113
= 25046 25047
spec 16471 64 16472
spec 25048 24984 25049
subst 24993 24995 24577 25045 25050
= 24564 113
= 24563 1
+ 1 17213
+ 51 25054
* 25055 24631
* 5 127
+ 5 25057
+ 51 25058
* 25059 24987
= 25060 1
+ 24567 24746
+ 64 25062
+ 24631 25063
+ 24591 24748
+ 24589 25065
+ 24987 25066
= 25067 1
+ 24571 24568
+ 24569 25069
+ 24567 25070
+ 64 25071
+ 5 25072
+ 24595 24592
+ 24593 25074
+ 24591 25075
+ 24589 25076
+ 17 25077
= 25078 1
+ 5 25071
+ 64 25080
+ 17 25076
+ 24589 25082
= 25083 24607
= 25082 1
+ 5 25070
+ 24567 25086
+ 17 25075
+ 24591 25088
= 25089 24614
= 25088 1
+ 5 25069
+ 24569 25092
+ 17 25074
+ 24593 25094
= 25095 24621
+ 17 24628
+ 24595 25
= 25097 25098
spec 20028 24571 20029
spec 25099 24568 25100
refl 25093
law 25102
subst 25096 25092 24982 25101 25103
+ 17 24621
+ 24593 25
= 25105 25106
spec 20028 24569 20029
spec 25107 25069 25108
subst 25091 25093 24983 25104 25109
refl 25087
law 25111
subst 25090 25086 24983 25110 25112
+ 17 24614
+ 24591 25
= 25114 25115
spec 20028 24567 20029
spec 25116 25070 25117
subst 25085 25087 24984 25113 25118
refl 25081
law 25120
subst 25084 25080 24984 25119 25121
+ 17 24607
+ 24589 25
= 25123 25124
spec 20028 64 20029
spec 25125 25071 25126
subst 25079 25081 24985 25122 25127
+ 24568 25063
+ 5 25129
+ 24592 25066
+ 17 25131
= 25132 25
= 25131 1
+ 24568 25062
+ 64 25135
+ 24592 25065
+ 24589 25137
= 25138 24607
= 25137 1
+ 24568 24746
+ 24567 25141
+ 24592 24748
+ 24591 25143
= 25144 24614
= 25143 1
+ 24568 24571
+ 24569 25147
+ 24592 24595
+ 24593 25149
= 25150 24621
spec 24641 24571 24642
refl 25148
law 25153
subst 25151 25147 25069 25152 25154
+ 24592 24621
+ 24593 24639
= 25156 25157
+ 23820 8
+ 23820 1
+ 5 25160
= 25159 25161
all 25162
spec 34 24568 2647
spec 25163 24569 25164
spec 25158 24571 25165
subst 25146 25148 25070 25155 25166
refl 25142
law 25168
subst 25145 25141 25070 25167 25169
+ 24592 24614
+ 24591 24639
= 25171 25172
spec 25163 24567 25164
spec 25173 24746 25174
subst 25140 25142 25071 25170 25175
refl 25136
law 25177
subst 25139 25135 25071 25176 25178
+ 24592 24607
+ 24589 24639
= 25180 25181
spec 25163 64 25164
spec 25182 25062 25183
subst 25134 25136 25072 25179 25184
refl 25130
law 25186
subst 25133 25129 25072 25185 25187
+ 24987 1
+ 17 24639
= 25189 25190
spec 19452 24568 19453
spec 25191 25063 25192
subst 25068 25130 25073 25188 25193
subst 25068 25073 24985 25128 25194
* 51 24631
* 25054 24631
+ 25196 25197
* 51 24987
* 25058 24987
+ 25199 25200
= 25201 1
+ 24631 25197
+ 24987 25200
= 25204 25189
= 25200 1
+ 24567 24571
+ 24938 25207
+ 24591 24595
+ 24940 25209
= 25210 1
+ 24569 25207
+ 64 25212
+ 24593 25209
+ 24589 25214
= 25215 24607
+ 24593 24614
+ 24591 24621
= 25217 25218
+ 24677 1
+ 5 25220
= 24680 25221
all 25222
spec 34 24569 2647
spec 25223 24567 25224
spec 25219 24571 25225
refl 25213
law 25227
subst 25216 25212 25062 25226 25228
spec 24943 25207 24944
subst 25211 25213 25063 25229 25230
* 17213 24631
+ 24948 25232
* 5 24987
* 25057 24987
+ 25234 25235
= 25236 1
+ 24938 25232
+ 24940 25235
= 25239 24941
= 25235 1
* 17213 5
* 17213 24568
+ 25242 25243
* 25057 17
* 25057 24592
+ 25245 25246
= 25247 1
+ 24567 25243
+ 24591 25246
= 25250 24614
= 25246 1
* 112 24568
* 1 25253
* 127 24592
* 5 25255
= 25256 59
= 25255 1
* 503 112
* 24561 127
= 25260 24430
refl 25259
law 25262
subst 25261 503 24568 24959 25263
= 1 25260
* 24561 1
* 127 418
= 25266 25267
all 24451
spec 86 112 2647
spec 25269 17 25270
spec 25268 112 25271
subst 25265 25259 25253 25272 25263
subst 25258 25259 24790 25264 25273
subst 25258 24790 24570 24804 25274
refl 25254
law 25276
subst 25257 25253 24570 25275 25277
* 25057 1
* 5 16786
= 25279 25280
spec 85 112 24435
spec 25281 24568 25282
subst 25252 25254 24571 25278 25283
refl 25249
law 25285
subst 25251 25243 24571 25284 25286
+ 1 25246
= 25247 25288
= 25245 1
* 1 148
* 5 146
= 25292 59
spec 24957 5 24958
refl 25291
law 25295
subst 25293 148 24566 25294 25296
spec 25281 5 25282
subst 25290 25291 24567 25297 25298
refl 25244
law 25300
subst 25289 25242 24567 25299 25301
subst 25248 25249 25207 25287 25302
* 25057 25
+ 25245 25279
= 25304 25305
* 17 519
* 25307 8
* 25307 5
* 25307 1
+ 25309 25310
= 25308 25311
all 25312
spec 74 17213 2647
spec 25313 5 25314
spec 25306 24568 25315
subst 25241 25244 25207 25303 25316
refl 25238
law 25318
subst 25240 25232 25207 25317 25319
+ 1 25235
= 25236 25321
refl 25233
law 25323
subst 25322 24948 24938 24953 25324
subst 25237 25238 25208 25320 25325
* 25058 1
+ 59 25279
= 25327 25328
spec 79 17213 24053
spec 25329 24631 25330
subst 25206 25233 25208 25326 25331
subst 25206 25208 25063 25231 25332
refl 25203
law 25334
subst 25205 25197 25063 25333 25335
+ 1 25200
= 25201 25337
= 25199 1
* 51 24568
+ 16823 25340
* 51 24592
+ 16800 25342
= 25343 1
+ 5 25340
+ 17 25342
= 25346 25
spec 56 24568 2647
refl 25345
law 25349
subst 25347 25340 24568 25348 25350
+ 1 25342
= 25343 25352
refl 25341
law 25354
subst 25353 16823 5 20132 25355
subst 25344 25345 24631 25351 25356
* 51 25
+ 16800 55
= 25358 25359
spec 16826 5 16827
spec 25360 24568 25361
subst 25339 25341 24631 25357 25362
refl 25198
law 25364
subst 25338 25196 24631 25363 25365
subst 25202 25203 25064 25336 25366
* 25059 1
+ 55 25327
= 25368 25369
spec 16841 25054 16842
spec 25370 24631 25371
subst 25061 25198 25064 25367 25372
subst 25061 25064 24985 25195 25373
* 25055 592
* 25059 24562
= 25376 25368
refl 25375
law 25378
subst 25377 592 24631 24963 25379
* 1 24562
= 24563 25381
= 809 1
+ 25054 51
+ 25058 51
= 25385 1
+ 51 17213
+ 1 25387
spec 16596 17213 16598
+ 17213 51
+ 1 25390
+ 25057 51
+ 5 25392
= 25393 8
+ 25057 1
+ 1 25057
= 25395 25396
spec 15 17213 2647
spec 25397 51 25398
refl 25391
law 25400
subst 25394 25390 25387 25399 25401
+ 25058 1
+ 5 25395
= 25403 25404
spec 22 17213 16631
spec 25405 51 25406
subst 25386 25391 25388 25402 25407
subst 25386 25388 25055 25389 25408
s 25054
= 1 25385
+ 25054 0
s 25412
+ 25058 0
s 25414
= 25415 193
add0 25054
law 25417
refl 25413
law 25419
subst 25416 25412 25054 25418 25420
addS 25054 0
law 25422
subst 25386 25413 25410 25421 25423
refl 25384
law 25425
subst 25411 25384 25410 25424 25426
= 809 193
= 712 1
* 17745 5
= 25430 1
+ 16823 16785
= 25432 1
+ 1 418
+ 5 16785
= 25435 8
spec 24957 1 24958
refl 25434
law 25438
subst 25436 418 17213 25437 25439
+ 1 16785
= 25432 25441
refl 16836
law 25443
subst 25442 55 1 24496 25444
subst 25433 25434 25054 25440 25445
* 17745 1
+ 55 16786
= 25447 25448
spec 16841 112 16842
spec 25449 1 25450
subst 25431 16836 25054 25446 25451
= 712 64
refl 374
law 25454
subst 25453 239 16718 24931 25455
subst 25429 16835 25054 25452 25456
refl 591
law 25458
subst 25428 374 25054 25457 25459
subst 25383 25410 25384 25427 25460
subst 25383 25384 25055 25409 25461
refl 593
law 25463
subst 25382 591 25055 25462 25464
subst 25053 25375 25056 25380 25465
subst 25053 25056 24985 25374 25466
refl 594
law 25468
subst 25052 593 24985 25467 25469
subst 24565 24986 24577 25051 25470
subst 24565 24577 598 24981 25471
gen 25472
gen 25473
gen 25474
gen 25475
mp 603 24560 25476
intro 25477
imp 391 23375
all 25479
imp 25480 89
all 25481
imp 25482 89
imp 204 25483
all 25484
spec 25484 1 2647
mp 92 25486 13503
intro 25487
imp 373 23375
all 25489
imp 25490 89
all 25491
imp 25492 89
imp 219 25493
imp 25484 25494
all 25495
imp 1867 581
all 25497
imp 25498 89
all 25499
imp 25500 89
imp 97 25501
ind 25484
* 7631 1
* 461 0
s 25505
= 25504 25506
imp 25507 89
all 25508
imp 25509 89
imp 1867 25510
all 25511
spec 25499 0 2647
imp 97 186
imp 13624 25514
spec 13726 0 13727
spec 25515 1 25516
mp 1867 25517 2647
spec 97 1 2647
mp 97 25518 25519
mp 180 16267 25520
intro 25521
dne 25522
intro 25523
gen 25524
mp 25512 25513 25525
intro 25526
intro 25527
mp 25502 25503 25528
spec 22624 5 22625
mp 102 25530 22627
mp 219 25531 2647
mp 204 2647 25532
* 13097 17
s 25534
= 23383 25535
imp 25536 89
all 25537
imp 25538 89
imp 13836 25539
all 25540
imp 25541 89
all 25542
imp 25543 89
* 535 5
= 25545 23572
imp 25546 89
all 25547
imp 25548 89
imp 25549 89
all 25550
* 661 5
= 25552 23583
imp 25553 89
all 25554
imp 25555 89
imp 25556 89
all 25557
imp 25558 89
imp 2978 25559
imp 12548 25560
imp 22147 25561
imp 22140 25562
imp 20605 22194
imp 362 25564
all 25565
* 828 5
s 23608
= 25567 25568
imp 25569 89
all 25570
imp 25571 89
imp 25572 89
all 25573
imp 25574 89
imp 219 25575
imp 3219 25576
imp 25566 25577
imp 22190 25578
all 25579
= 287 666
imp 25581 89
all 25582
imp 25583 89
= 59 833
imp 25585 89
all 25586
imp 25587 89
imp 518 25588
imp 362 25589
all 25590
* 861 5
* 12007 1
s 25593
= 25592 25594
imp 25595 89
all 25596
imp 25597 89
imp 25598 89
all 25599
imp 25600 89
imp 219 25601
imp 530 25602
imp 25591 25603
imp 25584 25604
all 25605
all 25606
spec 551 112 2647
spec 25607 17 25608
spec 25580 17 25609
spec 25563 5 25610
mp 514 25611 2647
mp 526 25612 2647
mp 11990 25613 19376
mp 883 25614 2647
* 23713 17
s 25616
= 23739 25617
imp 25618 89
all 25619
imp 25620 89
imp 18353 25621
all 25622
imp 25623 89
all 25624
imp 25625 89
= 7 1231
imp 25627 89
all 25628
imp 25629 89
* 1331 1
* 22427 17
s 25632
= 25631 25633
imp 25634 89
all 25635
imp 25636 89
imp 25630 25637
all 25638
imp 25639 89
all 25640
imp 25641 89
* 127 25617
+ 25643 17
* 23713 25644
s 25645
= 23739 25646
imp 25647 89
all 25648
imp 25649 89
imp 18353 25650
all 25651
* 17 23572
+ 25653 1
spec 25640 25654 2647
* 861 1
= 25656 5
imp 25657 89
all 25658
imp 25659 89
s 23812
* 23432 25661
* 112 25661
+ 25663 5
* 13097 25664
s 25665
= 1 25646
* 23713 1
s 25668
* 127 25669
+ 25670 1
* 23713 25671
s 25672
* 23715 25669
= 25673 25674
* 22427 1
s 25676
* 5 25677
+ 25678 1
* 22427 25679
s 25680
* 22427 5
s 25682
* 25683 25677
= 25681 25684
all 25685
spec 562 13097 2647
spec 25686 112 25687
spec 25675 5 25688
refl 25666
law 25690
subst 25667 25666 25662 25689 25691
imp 18374 89
* 23715 25617
= 23739 25694
imp 25695 89
all 25696
imp 25697 89
* 22427 519
s 25699
= 25656 25700
imp 25701 89
all 25702
imp 25703 89
* 25700 5
= 25656 25705
imp 25706 89
all 25707
imp 25708 89
imp 25704 25709
= 23665 17
imp 25711 89
all 25712
imp 25713 89
= 23665 69
imp 25715 89
all 25716
imp 25717 89
imp 25714 25718
all 25719
* 193 659
s 25721
spec 429 25722 2647
spec 25720 23432 25723
spec 25710 25661 25724
= 25631 25700
imp 25726 89
all 25727
imp 25728 89
imp 10871 25729
spec 25730 1 2647
spec 210 1 2647
spec 209 127 25732
spec 267 127 16511
mp 18353 25734 2647
mp 3176 25733 25735
mp 25693 25736 2647
mp 11198 25731 25737
mp 23743 25725 25738
mp 25698 2647 25739
intro 25740
* 22427 112
s 25742
* 25700 25743
= 25631 25744
imp 25745 89
all 25746
imp 25747 89
subst 18932 1 127 2647 18946
* 8263 1
= 25750 5
imp 25751 89
all 25752
imp 25753 89
* 25661 23432
= 1 25694
* 23715 1
* 1 23715
= 25757 25758
spec 66 23432 2647
spec 25759 25661 25760
refl 25662
law 25762
subst 25756 25662 25755 25761 25763
* 1454 1
= 25765 25617
imp 25766 89
all 25767
imp 25768 89
= 25750 25743
imp 25770 89
all 25771
imp 25772 89
* 25743 5
= 25750 25774
imp 25775 89
all 25776
imp 25777 89
imp 25773 25778
* 8761 1
= 25780 17
imp 25781 89
all 25782
imp 25783 89
= 25780 69
imp 25785 89
all 25786
imp 25787 89
imp 25784 25788
all 25789
spec 429 21422 2647
spec 25790 25661 25791
spec 25779 23432 25792
* 21422 17
= 25794 25661
spec 25767 17 2647
mp 25795 25796 2647
intro 25797
mp 25769 25793 25798
subst 25754 25755 25662 25764 25799
subst 25748 127 1 25749 25800
mp 25698 2647 25801
intro 25802
mp 25693 25741 25803
intro 25804
dne 25805
subst 25660 25662 25666 25692 25806
intro 25807
gen 25808
mp 25652 25655 25809
intro 25810
mp 25642 2647 25811
intro 25812
gen 25813
mp 25548 2647 25814
intro 25815
dne 25816
mp 25626 2647 25817
intro 25818
gen 25819
mp 25551 25615 25820
intro 25821
dne 25822
mp 25544 2647 25823
intro 25824
gen 25825
mp 25482 25533 25826
intro 25827
dne 25828
intro 25829
intro 25830
gen 25831
mp 25496 25529 25832
mp 25485 25488 25833
intro 25834
intro 25835
gen 25836
gen 25837
mp 590 25478 25838
intro 25839
s 148
* 17 25841
+ 25842 5
* 112 25843
s 25844
= 25845 1
* 5 227
* 1 25847
* 1 17
+ 25849 24589
+ 25848 25850
+ 51 25851
s 503
* 25853 25841
= 1 25854
= 25854 1
+ 51 24589
+ 51 25849
* 25857 25858
+ 51 24568
+ 51 24566
* 25860 25861
= 25862 1
+ 25848 24589
+ 25858 25864
* 5 24570
+ 25866 24568
+ 25861 25867
= 25868 1
+ 25849 25864
+ 51 25870
+ 24566 25867
+ 51 25872
= 25873 287
+ 25866 1
+ 24566 25875
+ 24566 1
+ 25866 25877
= 25876 25878
+ 24590 8
+ 24590 1
+ 5 25881
= 25880 25882
all 25883
spec 34 25849 2647
spec 25884 25848 25885
spec 25879 24589 25886
refl 25871
law 25888
subst 25874 25870 25851 25887 25889
+ 25861 1
+ 51 25877
= 25891 25892
spec 15572 25849 15573
spec 25893 25864 25894
subst 25869 25871 25852 25890 25895
* 51 25858
* 24589 25858
+ 25897 25898
* 51 25861
* 24568 25861
+ 25900 25901
= 25902 1
+ 25858 25898
+ 25861 25901
= 25905 25891
= 25901 1
+ 24589 25848
+ 24568 1
+ 1 24568
= 25909 25910
spec 15 24589 2647
spec 25911 25848 25912
* 24589 25849
+ 24862 25914
* 24568 51
* 24568 24566
+ 25916 25917
= 25918 1
+ 24589 25914
+ 24568 25917
= 25921 25909
= 25917 1
* 1 227
* 5 25924
* 5 911
* 17 25926
= 25927 1
* 64 227
spec 24871 227 24872
* 59 227
* 69 911
* 1 911
= 25932 25933
= 70 25849
spec 66 5 2647
spec 25935 1 25936
refl 25931
law 25938
subst 25934 59 64 25937 25939
= 1 25932
* 148 1
* 112 59
= 25942 25943
all 25944
spec 86 5 2647
spec 25945 1 25946
spec 84 227 25947
subst 25941 25931 25925 25948 25939
subst 25928 25931 25929 25940 25949
subst 25928 25929 25848 25930 25950
* 17 25849
* 5 25952
* 112 24566
* 17 25954
= 25955 70
= 25954 1
* 25849 17
* 24566 1
* 5 418
= 25959 25960
spec 85 17 24435
spec 25961 17 25962
* 70 17
* 148 112
= 25965 17213
= 418 17213
spec 66 17 2647
spec 25967 1 25968
refl 25964
law 25970
subst 25966 70 25849 25969 25971
= 1 25965
spec 24801 1 24802
spec 25944 17 25974
subst 25973 25964 25952 25975 25971
subst 25957 25964 25958 25972 25976
subst 25957 25958 25924 25963 25977
refl 25953
law 25979
subst 25956 25952 25924 25978 25980
* 17 418
= 24889 25982
spec 25945 17 25946
spec 25983 25849 25984
subst 25923 25953 25925 25981 25985
subst 25923 25925 25848 25951 25986
refl 25920
law 25988
subst 25922 25914 25848 25987 25989
+ 1 25917
= 25918 25991
spec 53 24589 2647
refl 25915
law 25994
subst 25992 24862 24589 25993 25995
subst 25919 25920 25908 25990 25996
* 24568 287
+ 25916 24889
= 25998 25999
* 24592 8
* 24592 5
+ 26002 24795
= 26001 26003
all 26004
spec 74 24589 2647
spec 26005 51 26006
spec 26000 25849 26007
subst 25907 25915 25908 25997 26008
subst 25907 25908 25864 25913 26009
refl 25904
law 26011
subst 25906 25898 25864 26010 26012
+ 1 25901
= 25902 26014
= 25900 1
* 51 25849
+ 288 26017
* 51 24566
+ 288 26019
= 26020 1
+ 51 26017
+ 51 26019
= 26023 287
spec 56 25849 2647
refl 26022
law 26026
subst 26024 26017 25849 26025 26027
+ 1 26019
= 26020 26029
refl 26018
law 26031
subst 26030 288 51 16814 26032
subst 26021 26022 25858 26028 26033
spec 16821 25849 16828
subst 26016 26018 25858 26034 26035
refl 25899
law 26037
subst 26015 25897 25858 26036 26038
subst 25903 25904 25865 26013 26039
* 25860 1
+ 55 24889
= 26041 26042
spec 16841 24589 16842
spec 26043 25858 26044
subst 25863 25899 25865 26040 26045
subst 25863 25865 25852 25896 26046
* 25857 553
* 25860 25841
= 26049 26041
= 25841 1
+ 25849 51
+ 1 24566
= 25877 26053
spec 15 25849 2647
spec 26054 51 26055
s 25849
+ 24566 51
= 1 26058
= 26058 1
+ 25849 0
s 26061
+ 24566 0
s 26063
= 26064 193
add0 25849
law 26066
refl 26062
law 26068
subst 26065 26061 25849 26067 26069
addS 25849 0
law 26071
subst 26060 26062 26057 26070 26072
refl 26052
law 26074
subst 26059 26052 26057 26073 26075
= 25841 193
refl 553
law 26078
subst 26077 70 25849 25969 26079
subst 26051 26057 26052 26076 26080
subst 26051 26052 25858 26056 26081
refl 26048
law 26083
subst 26050 553 25858 26082 26084
* 1 25841
= 25854 26086
= 25853 1
+ 24589 51
spec 25911 51 25912
s 24589
+ 24568 51
= 1 26092
= 26092 1
+ 24589 0
s 26095
+ 24568 0
s 26097
= 26098 193
add0 24589
law 26100
refl 26096
law 26102
subst 26099 26095 24589 26101 26103
addS 24589 0
law 26105
subst 26094 26096 26091 26104 26106
refl 26089
law 26108
subst 26093 26089 26091 26107 26109
= 25853 193
spec 25967 5 25968
refl 558
law 26113
subst 26111 69 24589 26112 26114
subst 26088 26091 26089 26110 26115
subst 26088 26089 25857 26090 26116
refl 559
law 26118
subst 26087 558 25857 26117 26119
subst 25856 26048 25859 26085 26120
subst 25856 25859 25852 26047 26121
subst 25855 559 25852 26122 26119
+ 25851 51
+ 24566 24568
+ 25866 26125
+ 26126 51
= 26127 1
+ 51 25850
+ 25848 26129
+ 25866 287
+ 51 25875
= 26131 26132
* 17 24594
+ 26134 8
+ 26134 1
+ 5 26136
= 26135 26137
all 26138
spec 34 25848 2647
spec 26139 51 26140
spec 26133 25850 26141
+ 25850 51
+ 25848 26143
+ 26125 51
+ 25866 26145
= 26146 25875
= 26145 1
+ 25849 25857
+ 24566 287
= 26150 25892
spec 25884 51 25885
spec 26151 24589 26152
+ 25849 26089
+ 24566 26092
= 26155 25877
refl 26154
law 26157
subst 26156 26089 25857 26090 26158
+ 26125 1
+ 24566 25909
= 26160 26161
+ 24590 5
+ 26163 1
= 26164 25880
all 26165
spec 23 25849 2647
spec 26166 24589 26167
spec 26162 51 26168
subst 26148 26154 26149 26159 26169
subst 26148 26149 26129 26153 26170
refl 26144
law 26172
subst 26147 26143 26129 26171 26173
+ 26126 1
+ 25866 26160
= 26175 26176
+ 26134 5
+ 26178 1
= 26179 26135
all 26180
spec 23 25848 2647
spec 26181 25850 26182
spec 26177 51 26183
subst 26128 26144 26130 26174 26184
subst 26128 26130 25852 26142 26185
s 25851
= 1 26127
+ 25851 0
s 26189
+ 26126 0
s 26191
= 26192 193
add0 25851
law 26194
refl 26190
law 26196
subst 26193 26189 25851 26195 26197
addS 25851 0
law 26199
subst 26128 26190 26187 26198 26200
refl 26124
law 26202
subst 26188 26124 26187 26201 26203
= 25845 193
= 25844 1
* 1 24589
+ 26207 5
+ 1 26208
* 17 26209
* 5 24568
+ 26211 17
+ 5 26212
* 112 26213
= 26214 1
* 17 26208
+ 70 26216
* 112 26212
+ 148 26218
= 26219 1
+ 25849 26216
+ 24566 26218
= 26222 25877
= 26218 1
* 17 26207
+ 26225 69
* 112 26211
+ 26227 503
= 26228 1
+ 25848 69
+ 25866 503
= 26231 25875
refl 26230
law 26233
subst 26232 69 24589 26112 26234
+ 1 503
= 26228 26236
= 26227 1
* 17 24589
* 1 26239
* 5 25253
= 26241 59
= 25253 1
* 24589 17
spec 25983 17 25984
* 69 17
= 25259 17213
refl 26246
law 26248
subst 26247 69 24589 26112 26249
= 1 25259
* 503 1
* 112 70
= 26252 26253
spec 24801 5 24802
spec 26254 17 26255
subst 26251 26246 26239 26256 26249
subst 26243 26246 26244 26250 26257
subst 26243 26244 25847 26245 26258
refl 26240
law 26260
subst 26242 26239 25847 26259 26261
* 25849 24589
spec 25961 24589 25962
* 70 24589
* 148 24568
= 26266 24569
refl 26265
law 26268
subst 26267 70 25849 25969 26269
= 1 26266
spec 25944 24589 25974
subst 26271 26265 26225 26272 26269
subst 26238 26265 26263 26270 26273
subst 26238 26263 26240 26264 26274
subst 26238 26240 25848 26262 26275
refl 26226
law 26277
subst 26237 26225 25848 26276 26278
subst 26229 26230 25864 26235 26279
+ 26211 1
* 112 26281
+ 26227 418
= 26282 26283
spec 16789 26207 16790
spec 26284 5 26285
subst 26224 26226 25864 26280 26286
refl 26221
law 26288
subst 26223 26216 25864 26287 26289
+ 1 26218
= 26219 26291
refl 26217
law 26293
subst 26292 70 25849 25969 26294
subst 26220 26221 25870 26290 26295
spec 16789 1 16790
spec 20116 26208 26297
subst 26215 26217 25870 26296 26298
subst 26215 25870 25851 25887 26299
= 25844 418
= 25843 1
+ 26208 1
+ 26212 5
= 26304 1
+ 26207 13
+ 26211 8
+ 5 26281
= 26307 26308
* 17 24592
+ 26310 8
+ 26310 1
+ 5 26312
= 26311 26313
all 26314
spec 34 26207 2647
spec 26315 1 26316
spec 26309 5 26317
+ 26207 8
+ 26211 18
= 26320 26281
refl 26319
law 26322
subst 26321 8 13 24156 26323
+ 26212 1
+ 26211 25
= 26325 26326
+ 26310 5
+ 26328 1
= 26329 26311
all 26330
spec 23 26207 2647
spec 26331 5 26332
spec 26327 1 26333
subst 26305 26319 26306 26324 26334
subst 26305 26306 26209 26318 26335
= 25843 13
= 25842 1
* 5 25858
* 17 25861
= 26340 1
+ 5 26207
spec 20159 26207 20160
* 5 25849
+ 20104 26344
* 17 24566
+ 16772 26346
= 26347 1
+ 5 26344
+ 17 26346
= 26350 25
= 26346 1
* 64 17
spec 24871 17 24872
* 59 17
* 69 112
= 26356 17213
refl 26355
law 26358
subst 26357 59 64 25937 26359
= 1 26356
spec 84 17 25947
subst 26361 26355 26344 26362 26359
subst 26352 26355 26353 26360 26363
subst 26352 26353 26207 26354 26364
refl 26349
law 26366
subst 26351 26344 26207 26365 26367
+ 1 26346
= 26347 26369
refl 26345
law 26371
subst 26370 20104 5 20107 26372
subst 26348 26349 26342 26368 26373
spec 20113 25849 20119
subst 26341 26345 26342 26374 26375
subst 26341 26342 26208 26343 26376
= 25842 70
refl 554
law 26379
subst 26378 553 25858 26082 26380
subst 26338 26339 26208 26377 26381
refl 555
law 26383
subst 26337 554 26208 26382 26384
subst 26302 26303 26209 26336 26385
refl 556
law 26387
subst 26301 555 26209 26386 26388
subst 26206 26210 25851 26300 26389
refl 557
law 26391
subst 26205 556 25851 26390 26392
subst 25846 26187 26124 26204 26393
subst 25846 26124 25852 26186 26394
subst 25846 25852 559 26123 26395
gen 26396
gen 26397
gen 26398
mp 563 25840 26399
intro 26400
* 12022 5
* 21422 1
s 26403
= 26402 26404
imp 26405 89
all 26406
imp 26407 89
imp 26408 89
all 26409
imp 26410 89
= 58 519
imp 26412 89
all 26413
spec 22146 193 2647
spec 368 1 2647
mp 368 26415 26416
imp 779 186
imp 2441 26418
spec 13726 17 13727
spec 26419 112 26420
+ 193 5
= 26422 17
spec 389 5 2647
+ 6 17
= 26425 1
+ 51 13
+ 168 5
= 1 26428
= 26428 1
+ 16716 5
= 26431 1
+ 51 18
= 26433 287
refl 15570
law 26435
subst 26434 8 13 24156 26436
spec 20094 1 20095
subst 26432 15570 26427 26437 26438
= 26428 13
refl 7
law 26441
subst 26440 6 15568 20178 26442
subst 26430 15569 26427 26439 26443
subst 26429 7 26427 26444 26442
+ 287 5
spec 15572 1 15573
spec 15571 5 26447
= 26425 42
= 6 1
spec 15 1 2647
spec 14 51 26451
= 1 20158
= 20158 1
s 18449
= 20165 193
add0 1
law 26457
refl 26455
law 26459
subst 26456 18449 1 26458 26460
addS 1 0
law 26462
subst 26454 26455 193 26461 26463
refl 18629
law 26465
subst 26453 18629 193 26464 26466
subst 26450 18629 287 26452 26467
refl 26422
law 26469
subst 26449 193 287 26468 26470
subst 26426 26446 26427 26448 26471
subst 26426 26427 7 26445 26472
subst 26426 7 17 2647 26473
mp 26423 26424 26474
intro 26475
mp 391 26421 26476
mp 1020 26477 2647
mp 2978 26417 26478
* 12580 5
s 25765
= 26480 26481
imp 26482 89
all 26483
imp 26484 89
imp 26485 89
all 26486
imp 26487 89
* 12022 1
* 12021 12021
* 12021 26490
s 26491
= 26489 26492
imp 26493 89
all 26494
= 287 12021
imp 26496 89
all 26497
imp 26498 89
spec 501 531 2647
= 287 712
imp 26501 89
all 26502
imp 26503 89
imp 362 26504
imp 23519 26505
spec 416 168 2647
spec 26506 519 26507
mp 23515 26508 23550
mp 22190 26509 2647
mp 26499 26500 26510
* 7694 5
s 25750
= 26512 26513
imp 26514 89
all 26515
imp 26516 89
imp 26517 89
all 26518
imp 26519 89
* 705 17
* 705 12579
* 26521 26522
+ 26523 5
* 12580 26524
= 26525 26481
imp 26526 89
all 26527
imp 26528 89
* 239 5
* 239 12021
* 26530 26531
+ 26532 1
spec 26518 26533 2647
* 12022 26533
* 21422 26532
s 26536
= 26535 26537
spec 26527 26532 2647
= 26525 1
* 12022 26532
+ 26541 26489
* 12580 26523
+ 26543 26480
= 26544 1
+ 26541 26492
* 12579 12579
* 12579 26547
s 26548
+ 26543 26549
= 26550 1
* 660 26532
s 26552
+ 26541 26553
* 14000 26523
s 26555
+ 26543 26556
= 26557 1
+ 12022 660
* 26559 26532
s 26560
+ 12580 14000
* 26562 26523
s 26563
* 1 26523
s 26565
= 26564 26566
= 1 1454
= 1454 1
+ 239 168
* 26570 659
s 26571
+ 705 239
* 26573 666
s 26574
= 26575 1
+ 12021 660
s 26577
= 1 26562
+ 12580 1
+ 12579 1
s 26581
= 26580 26582
spec 11 12021 2647
spec 26583 660 26584
refl 26559
law 26586
subst 26579 26559 26578 26585 26587
= 26575 193
* 26573 1
+ 715 374
= 26590 26591
+ 707 5
* 26593 1
+ 22827 59
= 26594 26595
all 26596
spec 80 239 2647
spec 26597 168 26598
spec 26592 659 26599
refl 26572
law 26601
subst 26589 26571 26577 26600 26602
subst 26576 26578 26559 26588 26603
* 1 666
s 26605
= 1454 26606
+ 239 17
s 26608
= 1 26573
addS 239 17
law 26611
refl 26570
law 26613
subst 26610 26570 26609 26612 26614
= 707 193
+ 705 112
= 1 26617
refl 26608
law 26619
subst 26618 26608 127 2647 26620
subst 26616 127 26608 26621 19987
subst 18278 26609 26570 26615 26622
refl 21422
law 26624
subst 26607 705 26570 26623 26625
subst 26569 26572 26559 26604 26626
subst 26568 21422 26559 26627 26625
refl 26561
law 26629
subst 26567 26559 21422 26628 26630
+ 26541 26552
s 26632
+ 26543 26555
s 26634
= 26635 193
= 1 26563
* 26562 1
* 12580 1
* 14000 1
+ 26639 26640
= 26638 26641
+ 7694 5
* 26643 1
* 7694 1
+ 26645 59
= 26644 26646
all 26647
spec 80 12022 2647
spec 26648 660 26649
spec 26642 26532 26650
refl 26560
law 26652
subst 26637 26560 26632 26651 26653
refl 26633
law 26655
subst 26636 26632 26560 26654 26656
addS 26541 26552
law 26658
subst 26558 26633 26561 26657 26659
subst 26558 26561 26537 26631 26660
+ 26543 193
= 26550 26662
= 1 26555
= 26555 1
* 168 26530
* 659 26531
* 26666 26667
* 666 26522
* 1 26669
= 26670 26548
* 239 26521
= 1 26672
= 26672 1
* 168 5
* 239 26675
* 239 17
* 705 26677
= 26678 715
refl 26676
law 26680
subst 26679 26675 659 2647 26681
+ 26211 24566
+ 24589 26683
+ 5 26684
= 1 26678
= 26678 1
+ 5 24589
* 16718 26688
* 17745 24572
= 26690 1
+ 26688 26683
+ 24572 1
+ 17 25909
= 26693 26694
spec 19452 24589 19453
spec 26695 26683 26696
* 51 26688
* 112 26688
+ 26698 26699
* 51 24572
* 127 24572
+ 26701 26702
= 26703 1
+ 26688 26699
+ 24572 26702
= 26706 26693
= 26702 1
+ 24566 26211
+ 1 24590
= 25881 26710
spec 15 24566 2647
spec 26711 26211 26712
* 112 24589
+ 148 26714
* 127 24568
+ 146 26716
= 26717 1
+ 24566 26714
+ 24590 26716
= 26720 25881
= 26716 1
* 5 503
* 17 24561
= 26724 70
refl 26723
law 26726
subst 26725 503 24568 24959 26727
* 24566 17
* 24590 1
* 17 16786
= 26730 26731
spec 25945 112 25946
spec 26732 17 26733
* 148 17
* 146 112
= 26736 17213
refl 26735
law 26738
subst 26737 148 24566 25294 26739
= 1 26736
* 146 1
* 127 70
= 26742 26743
spec 25269 5 25270
spec 26744 17 26745
subst 26741 26735 26714 26746 26739
subst 26722 26735 26729 26740 26747
subst 26722 26729 26723 26734 26748
subst 26722 26723 26211 26728 26749
refl 26719
law 26751
subst 26721 26714 26211 26750 26752
+ 1 26716
= 26717 26754
refl 26715
law 26756
subst 26755 148 24566 25294 26757
subst 26718 26719 26709 26753 26758
* 127 25
+ 146 16786
= 26760 26761
* 519 8
+ 24439 24134
= 26763 26764
all 26765
spec 74 112 2647
spec 26766 5 26767
spec 26762 24589 26768
subst 26708 26715 26709 26759 26769
subst 26708 26709 26683 26713 26770
refl 26705
law 26772
subst 26707 26699 26683 26771 26773
+ 1 26702
= 26703 26775
= 26701 1
* 51 24589
+ 16823 26778
+ 16800 25340
= 26780 1
+ 5 26778
+ 17 25340
= 26783 25
spec 56 24589 2647
refl 26782
law 26786
subst 26784 26778 24589 26785 26787
+ 1 25340
= 26780 26789
refl 26779
law 26791
subst 26790 16823 5 20132 26792
subst 26781 26782 26688 26788 26793
spec 25360 24589 25361
subst 26777 26779 26688 26794 26795
refl 26700
law 26797
subst 26776 26698 26688 26796 26798
subst 26704 26705 26692 26774 26799
spec 25449 26688 25450
subst 26691 26700 26692 26800 26801
subst 26691 26692 26685 26697 26802
* 16718 26675
* 17745 26677
= 26805 25447
= 26677 1
* 16716 5
* 16718 17
= 26809 1
+ 16823 69
+ 16800 503
= 26812 1
+ 5 69
+ 17 503
= 26815 25
refl 26814
law 26817
subst 26816 69 24589 26112 26818
= 26812 26236
refl 26811
law 26821
subst 26820 16823 5 20132 26822
subst 26813 26814 26688 26819 26823
spec 16837 5 16843
subst 26810 26811 26688 26824 26825
= 26677 25849
refl 26675
law 26828
subst 26827 168 16716 16751 26829
subst 26807 26808 26688 26826 26830
refl 26804
law 26832
subst 26806 26675 26688 26831 26833
* 1 26677
= 26678 26835
subst 26836 239 16718 24931 26681
subst 26687 26804 26689 26834 26837
subst 26687 26689 26685 26803 26838
subst 26686 26676 26685 26839 26681
+ 5 24566
* 16716 26841
+ 17 24590
* 16718 26843
= 26844 1
+ 24589 26211
+ 26841 26846
+ 24568 26310
+ 26843 26848
= 26849 1
+ 24566 26846
+ 5 26851
+ 24590 26848
+ 17 26853
= 26854 25
= 26853 1
+ 24589 26709
+ 24590 26310
+ 24568 26858
= 26859 25909
refl 26857
law 26861
subst 26860 26709 26683 26713 26862
+ 24590 25909
+ 24568 25881
= 26864 26865
+ 24693 8
+ 24693 1
+ 5 26868
= 26867 26869
all 26870
spec 34 24566 2647
spec 26871 24589 26872
spec 26866 26211 26873
subst 26856 26857 26684 26863 26874
refl 26852
law 26876
subst 26855 26851 26684 26875 26877
+ 26843 1
+ 17 25881
= 26879 26880
spec 19452 24566 19453
spec 26881 26846 26882
subst 26850 26852 26685 26878 26883
* 51 26841
* 17 26841
+ 26885 26886
* 51 26843
* 112 26843
+ 26888 26889
= 26890 1
+ 26841 26886
+ 26843 26889
= 26893 26879
= 26889 1
+ 69 26346
* 112 24590
+ 503 26897
= 26898 1
+ 24589 26346
+ 24568 26897
= 26901 25909
= 26897 1
* 24589 112
spec 25983 112 25984
* 503 127
= 26906 24430
refl 26356
law 26908
subst 26907 69 24589 26112 26909
= 1 26906
spec 26254 112 26255
subst 26911 26356 26346 26912 26909
subst 26903 26356 26904 26910 26913
subst 26903 26904 26211 26905 26914
refl 26900
law 26916
subst 26902 26346 26211 26915 26917
+ 1 26897
= 26898 26919
refl 26896
law 26921
subst 26920 69 24589 26112 26922
subst 26899 26900 26846 26918 26923
* 112 25
+ 503 418
= 26925 26926
spec 16789 5 16790
spec 26927 24566 26928
subst 26895 26896 26846 26924 26929
refl 26892
law 26931
subst 26894 26886 26846 26930 26932
+ 1 26889
= 26890 26934
= 26888 1
+ 16823 26019
* 51 24590
+ 16800 26938
= 26939 1
+ 5 26019
+ 17 26938
= 26942 25
spec 56 24566 2647
refl 26941
law 26945
subst 26943 26019 24566 26944 26946
+ 1 26938
= 26939 26948
refl 26937
law 26950
subst 26949 16823 5 20132 26951
subst 26940 26941 26841 26947 26952
spec 25360 24566 25361
subst 26936 26937 26841 26953 26954
refl 26887
law 26956
subst 26935 26885 26841 26955 26957
subst 26891 26892 26847 26933 26958
spec 16837 26841 16843
subst 26845 26887 26847 26959 26960
subst 26845 26847 26685 26884 26961
* 16716 26530
* 16718 26521
= 26964 16835
= 26521 1
* 16718 5
* 17745 17
= 26968 1
+ 16823 148
+ 16800 146
= 26971 1
+ 5 148
+ 17 146
= 26974 25
refl 26973
law 26976
subst 26975 148 24566 25294 26977
+ 1 146
= 26971 26979
refl 26970
law 26981
subst 26980 16823 5 20132 26982
subst 26972 26973 26841 26978 26983
spec 25449 5 25450
subst 26969 26970 26841 26984 26985
= 26521 25849
refl 26530
law 26988
subst 26987 239 16718 24931 26989
subst 26966 26967 26841 26986 26990
refl 26963
law 26992
subst 26965 26530 26841 26991 26993
* 1 26521
= 26672 26995
refl 26666
law 26997
subst 26996 168 16716 16751 26998
subst 26674 26963 26842 26994 26999
subst 26674 26842 26685 26962 27000
subst 26674 26685 26676 26840 27001
subst 26674 26676 12021 26682 27002
subst 26673 26666 12021 27003 26998
* 12579 1
= 27005 26548
= 1 26669
= 26669 1
* 659 239
* 27009 12021
* 666 705
* 27011 12579
* 1 12579
= 27012 27013
* 666 1
= 27015 26605
spec 66 659 2647
spec 27016 239 27017
refl 27010
law 27019
subst 27014 27009 12021 27018 27020
= 1 27012
* 27011 1
* 666 715
= 27023 27024
* 833 5
* 27026 1
* 833 59
= 27027 27028
all 27029
spec 86 659 2647
spec 27030 239 27031
spec 27025 12021 27032
subst 27022 27010 26667 27033 27020
subst 27008 27010 26490 27021 27034
refl 26667
law 27036
subst 27007 26667 26490 27035 27037
refl 26491
law 27039
subst 27006 26490 26667 27038 27040
subst 26671 12021 26666 27004 27041
* 26521 1
* 14000 27043
* 26672 27015
= 27044 27045
* 21381 59
* 833 1
* 712 27048
= 27047 27049
all 27050
* 22824 59
* 21575 70
= 27052 27053
all 27054
all 27055
spec 509 168 2647
spec 27056 659 27057
spec 27051 26530 27058
spec 27046 26531 27059
subst 26665 26668 26491 27042 27060
refl 26552
law 27062
subst 26664 26552 26491 27061 27063
refl 26546
law 27065
subst 26663 26491 26552 27064 27066
subst 26551 26554 26537 26661 27067
+ 26543 1
= 26544 27069
refl 26542
law 27071
subst 27070 26489 26492 2647 27072
subst 26545 26546 26537 27068 27073
+ 26523 1
* 12580 27075
+ 26543 26639
= 27076 27077
* 7694 8
+ 26512 26645
= 27079 27080
all 27081
spec 74 12022 2647
spec 27082 26532 27083
spec 27078 1 27084
subst 26540 26542 26537 27074 27085
mp 26538 26539 27086
intro 27087
mp 26529 26534 27088
intro 27089
mp 26520 2647 27090
intro 27091
gen 27092
mp 26495 26511 27093
intro 27094
dne 27095
mp 26488 2647 27096
intro 27097
gen 27098
mp 26414 26479 27099
intro 27100
dne 27101
mp 26411 2647 27102
intro 27103
gen 27104
mp 218 2647 27105
intro 27106
dne 27107
intro 27108
intro 27109
intro 27110
intro 27111
gen 27112
gen 27113
gen 27114
gen 27115
mp 552 26401 27116
intro 27117
* 24561 69
= 27119 1
* 112 83
* 112 69
* 127 27122
= 27123 1
* 112 24870
* 146 148
= 1 27126
spec 26744 70 26745
refl 505
law 27129
subst 27127 505 27125 27128 27130
= 27123 16786
= 27122 1
* 17 148
= 1 27134
= 27134 1
= 27134 70
refl 24870
law 27138
subst 27137 70 25849 25969 27139
subst 27136 26344 26207 26365 27140
subst 27135 24870 26207 27141 27139
* 17 64
= 26714 1
* 1 69
= 26723 59
refl 27145
law 27147
subst 27146 69 24589 26112 27148
* 25849 5
spec 25961 5 25962
* 70 5
= 26735 25849
refl 27152
law 27154
subst 27153 70 25849 25969 27155
= 1 26735
spec 25944 5 25974
subst 27157 27152 27143 27158 27155
subst 27144 27152 27150 27156 27159
subst 27144 27150 27145 27151 27160
subst 27144 27145 26207 27149 27161
= 27122 418
refl 83
law 27164
subst 27163 59 64 25937 27165
subst 27133 27143 26207 27162 27166
subst 27133 26207 24870 27142 27167
refl 27121
law 27169
subst 27132 83 24870 27168 27170
subst 27124 27125 505 27131 27171
spec 25268 59 25271
subst 27120 27121 505 27172 27173
gen 27174
gen 27175
gen 27176
gen 27177
mp 510 27118 27178
intro 27179
spec 363 1 2647
mp 362 27181 2647
* 168 1
* 17 227
s 27184
= 27183 27185
imp 27186 89
all 27187
imp 27188 89
s 59
* 6 27190
= 27191 496
spec 27187 27190 2647
s 64
* 193 27194
* 1 1081
s 27196
= 27195 27197
subst 14364 5 193 2647 14366
s 6
* 6 5
s 27201
* 27200 27202
= 27203 1
+ 1081 27196
+ 1081 27205
+ 1081 27206
+ 1 27207
+ 1 27208
+ 1 27209
+ 51 27210
+ 51 27211
* 193 193
* 193 27213
s 27214
* 6 241
s 27216
= 1 27217
= 27217 1
+ 27211 51
+ 233 495
+ 233 27221
+ 233 27222
+ 5 27223
+ 5 27224
+ 5 27225
+ 51 27226
+ 27227 51
= 27228 1
+ 27210 51
+ 51 27230
+ 27226 51
+ 51 27232
= 27233 287
= 27232 1
+ 51 27209
+ 1 27236
spec 16596 27209 16598
+ 27209 51
+ 1 27239
+ 27225 51
+ 5 27241
= 27242 8
= 27241 1
+ 51 27208
+ 1 27245
spec 16596 27208 16598
+ 27208 51
+ 1 27248
+ 27224 51
+ 5 27250
= 27251 8
= 27250 1
+ 51 27207
+ 1 27254
spec 16596 27207 16598
+ 27207 51
+ 1 27257
+ 27223 51
+ 5 27259
= 27260 8
= 27259 1
+ 51 27206
+ 1081 27263
+ 233 287
+ 51 234
= 27265 27266
+ 227 8
+ 5 228
= 27268 27269
all 27270
spec 34 1081 2647
spec 27271 51 27272
spec 27267 27206 27273
+ 27206 51
+ 1081 27275
+ 27222 51
+ 233 27277
= 27278 234
= 27277 1
+ 51 27205
+ 1081 27281
spec 27267 27205 27273
+ 27205 51
+ 1081 27284
+ 27221 51
+ 233 27286
= 27287 234
= 27286 1
+ 51 27196
+ 1081 27290
spec 27267 27196 27273
+ 27196 51
+ 1081 27293
+ 495 51
+ 233 27295
= 27296 234
+ 495 1
+ 1 495
= 27298 27299
spec 15 27196 2647
spec 27300 51 27301
refl 27294
law 27303
subst 27297 27293 27290 27302 27304
+ 27221 1
+ 233 27298
= 27306 27307
+ 2552 1
= 27309 27268
all 27310
spec 23 1081 2647
spec 27311 27196 27312
spec 27308 51 27313
subst 27289 27294 27291 27305 27314
subst 27289 27291 27281 27292 27315
refl 27285
law 27317
subst 27288 27284 27281 27316 27318
+ 27222 1
+ 233 27306
= 27320 27321
spec 27311 27205 27312
spec 27322 51 27323
subst 27280 27285 27282 27319 27324
subst 27280 27282 27263 27283 27325
refl 27276
law 27327
subst 27279 27275 27263 27326 27328
+ 27223 1
+ 233 27320
= 27330 27331
spec 27311 27206 27312
spec 27332 51 27333
subst 27262 27276 27264 27329 27334
subst 27262 27264 27254 27274 27335
refl 27258
law 27337
subst 27261 27257 27254 27336 27338
+ 27224 1
+ 5 27330
= 27340 27341
spec 22 27207 16631
spec 27342 51 27343
subst 27253 27258 27255 27339 27344
subst 27253 27255 27245 27256 27345
refl 27249
law 27347
subst 27252 27248 27245 27346 27348
+ 27225 1
+ 5 27340
= 27350 27351
spec 22 27208 16631
spec 27352 51 27353
subst 27244 27249 27246 27349 27354
subst 27244 27246 27236 27247 27355
refl 27240
law 27357
subst 27243 27239 27236 27356 27358
+ 27226 1
+ 5 27350
= 27360 27361
spec 22 27209 16631
spec 27362 51 27363
subst 27235 27240 27237 27359 27364
subst 27235 27237 27211 27238 27365
refl 27231
law 27367
subst 27234 27230 27211 27366 27368
+ 27227 1
+ 51 27360
= 27370 27371
spec 15572 27210 15573
spec 27372 51 27373
subst 27229 27231 27212 27369 27374
s 27211
= 1 27228
+ 27211 0
s 27378
+ 27227 0
s 27380
= 27381 193
add0 27211
law 27383
refl 27379
law 27385
subst 27382 27378 27211 27384 27386
addS 27211 0
law 27388
subst 27229 27379 27376 27387 27389
refl 27220
law 27391
subst 27377 27220 27376 27390 27392
= 27217 193
= 27216 1
+ 1 1081
+ 1 27396
+ 51 27397
* 287 27398
* 15568 20017
= 27400 1
+ 1 27206
+ 27398 27402
+ 5 27222
+ 20017 27404
= 27405 1
+ 27397 27402
+ 51 27407
+ 20016 27404
+ 51 27409
= 27410 287
= 27409 1
+ 27396 27402
+ 1 27413
+ 20015 27404
+ 5 27415
= 27416 8
= 27415 1
+ 1081 27402
+ 1 27419
+ 233 27404
+ 5 27421
= 27422 8
+ 233 8
+ 5 234
= 27424 27425
spec 27271 1 27272
spec 27426 27206 27427
refl 27420
law 27429
subst 27423 27419 27208 27428 27430
+ 20015 1
= 27432 27425
spec 22 1081 16631
spec 27433 27402 27434
subst 27418 27420 27209 27431 27435
refl 27414
law 27437
subst 27417 27413 27209 27436 27438
+ 20016 1
+ 5 27432
= 27440 27441
spec 22 27396 16631
spec 27442 27402 27443
subst 27412 27414 27210 27439 27444
refl 27408
law 27446
subst 27411 27407 27210 27445 27447
+ 20017 1
+ 51 27440
= 27449 27450
spec 15572 27397 15573
spec 27451 27402 27452
subst 27406 27408 27211 27448 27453
* 51 27398
* 1 27398
+ 27455 27456
* 51 20017
* 5 20017
+ 27458 27459
= 27460 1
+ 27398 27456
+ 20017 27459
= 27463 27449
= 27459 1
* 1 27397
+ 52 27466
* 5 20016
+ 20104 27468
= 27469 1
+ 1 27466
+ 5 27468
= 27472 8
= 27468 1
* 1 27396
+ 1081 27475
* 5 20015
+ 233 27477
= 27478 234
* 5 8
+ 233 59
= 27480 27481
spec 73 1 24027
spec 27482 1081 27483
refl 27476
law 27485
subst 27479 27475 27205 27484 27486
spec 27482 27396 27483
subst 27474 27476 27206 27487 27488
refl 27471
law 27490
subst 27473 27466 27206 27489 27491
+ 1 27468
= 27469 27493
refl 27467
law 27495
subst 27494 52 1 24035 27496
subst 27470 27471 27402 27492 27497
spec 24042 27397 24043
subst 27465 27467 27402 27498 27499
refl 27462
law 27501
subst 27464 27456 27402 27500 27502
+ 1 27459
= 27460 27504
= 27458 1
* 51 27397
+ 288 27507
* 51 20016
+ 288 27509
= 27510 1
+ 51 27507
+ 51 27509
= 27513 287
= 27509 1
* 51 27396
+ 55 27516
* 51 20015
+ 16823 27518
= 27519 1
+ 1 27516
+ 5 27518
= 27522 8
= 27518 1
* 51 1081
+ 55 27525
* 51 233
+ 16823 27527
= 27528 1
+ 1 27525
+ 5 27527
= 27531 8
spec 56 1081 2647
refl 27530
law 27534
subst 27532 27525 1081 27533 27535
+ 1 27527
= 27528 27537
refl 27526
law 27539
subst 27538 55 1 24496 27540
subst 27529 27530 27396 27536 27541
spec 16826 1 16827
spec 16825 1081 27543
subst 27524 27526 27396 27542 27544
refl 27521
law 27546
subst 27523 27516 27396 27545 27547
+ 1 27518
= 27519 27549
refl 27517
law 27551
subst 27550 55 1 24496 27552
subst 27520 27521 27397 27548 27553
spec 16825 27396 27543
subst 27515 27517 27397 27554 27555
refl 27512
law 27557
subst 27514 27507 27397 27556 27558
+ 1 27509
= 27510 27560
refl 27508
law 27562
subst 27561 288 51 16814 27563
subst 27511 27512 27398 27559 27564
spec 16821 27397 16828
subst 27506 27508 27398 27565 27566
refl 27457
law 27568
subst 27505 27455 27398 27567 27569
subst 27461 27462 27403 27503 27570
spec 16841 1 16842
spec 16840 27398 27572
subst 27401 27457 27403 27571 27573
subst 27401 27403 27211 27454 27574
* 287 27213
* 15568 241
= 27577 16838
= 241 1
* 287 287
= 20091 1
+ 287 27396
spec 15571 27396 26447
* 1 287
+ 16819 27584
= 20099 1
+ 287 27584
= 20101 15569
= 20098 1
+ 52 1081
= 20105 19898
refl 27590
law 27592
subst 27591 52 1 24035 27593
spec 24042 1 24043
subst 27589 27590 27396 27594 27595
refl 27587
law 27597
subst 27588 27584 27396 27596 27598
+ 1 20098
= 20099 27600
= 20097 1
= 20128 1
+ 51 55
= 20130 287
refl 27604
law 27606
subst 27605 55 1 24496 27607
+ 1 16823
= 20128 27609
refl 16820
law 27611
subst 27610 288 51 16814 27612
subst 27603 27604 287 27608 27613
spec 16821 1 16828
subst 27602 16820 287 27614 27615
refl 27585
law 27617
subst 27601 16819 287 27616 27618
subst 27586 27587 27582 27599 27619
spec 16840 287 27572
subst 27581 27585 27582 27620 27621
subst 27581 27582 27398 27583 27622
* 287 193
= 20155 16838
refl 27624
law 27626
subst 27625 193 287 26468 27627
* 1 6
= 241 27629
refl 27213
law 27631
subst 27630 193 287 26468 27632
subst 27579 27624 27580 27628 27633
subst 27579 27580 27398 27623 27634
refl 27576
law 27636
subst 27578 27213 27398 27635 27637
* 1 241
= 27216 27639
refl 27214
law 27641
subst 27640 193 287 26468 27642
subst 27395 27576 27399 27638 27643
subst 27395 27399 27211 27575 27644
refl 27215
law 27646
subst 27394 27214 27211 27645 27647
subst 27219 27376 27220 27393 27648
subst 27219 27220 27212 27375 27649
subst 27218 27215 27212 27650 27647
+ 51 27396
* 15566 27652
+ 51 15568
* 27654 20023
= 27655 1
+ 1 27402
+ 51 27657
+ 27652 27658
+ 5 27404
+ 51 27660
+ 20023 27661
= 27662 1
+ 27396 27658
+ 51 27664
+ 20015 27661
+ 51 27666
= 27667 287
= 27666 1
+ 1081 27658
+ 1 27670
+ 233 27661
+ 5 27672
= 27673 8
= 27672 1
+ 1081 27657
+ 51 27676
+ 233 27660
+ 51 27678
= 27679 287
= 27678 1
spec 27426 27402 27427
subst 27681 27420 27209 27431 27682
refl 27677
law 27684
subst 27680 27676 27209 27683 27685
spec 27267 27657 27273
subst 27675 27677 27236 27686 27687
refl 27671
law 27689
subst 27674 27670 27236 27688 27690
spec 27433 27658 27434
subst 27669 27671 27237 27691 27692
subst 27669 27237 27211 27238 27693
refl 27665
law 27695
subst 27668 27664 27211 27694 27696
+ 20023 1
+ 51 27432
= 27698 27699
spec 15572 27396 15573
spec 27700 27658 27701
subst 27663 27665 27212 27697 27702
* 51 27652
* 287 27652
+ 27704 27705
* 51 20023
* 15568 20023
+ 27707 27708
= 27709 1
+ 27652 27705
+ 20023 27708
= 27712 27698
= 27708 1
+ 1 27205
+ 27652 27715
+ 5 27221
+ 20023 27717
= 27718 1
+ 27396 27715
+ 51 27720
+ 20015 27717
+ 51 27722
= 27723 287
= 27722 1
+ 1081 27715
+ 1 27726
+ 233 27717
+ 5 27728
= 27729 8
spec 27426 27205 27427
refl 27727
law 27732
subst 27730 27726 27402 27731 27733
spec 27433 27715 27434
subst 27725 27727 27657 27734 27735
refl 27721
law 27737
subst 27724 27720 27657 27736 27738
spec 27700 27715 27701
subst 27719 27721 27658 27739 27740
* 1 27652
+ 27704 27742
* 5 20023
+ 27707 27744
= 27745 1
+ 27652 27742
+ 20023 27744
= 27748 27698
= 27744 1
+ 52 27475
+ 20104 27477
= 27752 1
+ 1 27475
+ 5 27477
= 27755 8
refl 27754
law 27757
subst 27756 27475 27205 27484 27758
+ 1 27477
= 27752 27760
refl 27751
law 27762
subst 27761 52 1 24035 27763
subst 27753 27754 27715 27759 27764
spec 24042 27396 24043
subst 27750 27751 27715 27765 27766
refl 27747
law 27768
subst 27749 27742 27715 27767 27769
+ 1 27744
= 27745 27771
= 27707 1
+ 288 27516
+ 288 27518
= 27775 1
+ 51 27516
+ 51 27518
= 27778 287
refl 27777
law 27780
subst 27779 27516 27396 27545 27781
= 27775 27549
refl 27774
law 27784
subst 27783 288 51 16814 27785
subst 27776 27777 27652 27782 27786
spec 16821 27396 16828
subst 27773 27774 27652 27787 27788
refl 27743
law 27790
subst 27772 27704 27652 27789 27791
subst 27746 27747 27716 27770 27792
spec 16840 27652 27572
subst 27714 27743 27716 27793 27794
subst 27714 27716 27658 27741 27795
refl 27711
law 27797
subst 27713 27705 27658 27796 27798
+ 1 27708
= 27709 27800
refl 27706
law 27802
subst 27801 27704 27652 27789 27803
subst 27710 27711 27659 27799 27804
* 27654 1
+ 55 16838
= 27806 27807
spec 16841 287 16842
spec 27808 27652 27809
subst 27656 27706 27659 27805 27810
subst 27656 27659 27212 27703 27811
* 193 1
s 27813
* 15566 27814
* 27654 27202
= 27816 27806
= 27202 1
+ 27396 51
= 20032 1
+ 51 1081
+ 1 27821
spec 16596 1081 16598
+ 1081 51
+ 1 27824
= 20041 8
= 234 19898
spec 15 1081 2647
spec 27827 51 27828
refl 27825
law 27830
subst 27826 27824 27821 27829 27831
spec 27433 51 27434
subst 27820 27825 27822 27832 27833
subst 27820 27822 27652 27823 27834
s 27396
= 1 20032
+ 27396 0
s 27838
+ 20015 0
s 27840
= 27841 193
add0 27396
law 27843
refl 27839
law 27845
subst 27842 27838 27396 27844 27846
addS 27396 0
law 27848
subst 27820 27839 27836 27847 27849
refl 27819
law 27851
subst 27837 27819 27836 27850 27852
= 27202 193
= 27201 1
* 287 1
* 15568 5
= 27857 1
+ 55 1081
+ 16823 233
= 27860 19898
refl 27859
law 27862
subst 27861 55 1 24496 27863
spec 16840 1 27572
subst 27858 27859 27396 27864 27865
= 27201 64
refl 27813
law 27868
subst 27867 193 287 26468 27869
subst 27855 27856 27396 27866 27870
refl 27814
law 27872
subst 27854 27813 27396 27871 27873
subst 27818 27836 27819 27853 27874
subst 27818 27819 27652 27835 27875
refl 27815
law 27877
subst 27817 27814 27652 27876 27878
* 1 27202
= 27203 27880
s 193
= 27200 1
+ 287 51
+ 15568 51
= 27885 1
+ 51 18629
+ 51 20158
= 27888 287
refl 27887
law 27890
subst 27889 18629 287 26452 27891
spec 15571 51 26447
subst 27886 27887 15566 27892 27893
s 287
= 1 27885
+ 287 0
s 27897
+ 15568 0
s 27899
= 27900 193
add0 287
law 27902
refl 27898
law 27904
subst 27901 27897 287 27903 27905
addS 287 0
law 27907
subst 27886 27898 27895 27906 27908
refl 27884
law 27910
subst 27896 27884 27895 27909 27911
= 27200 193
refl 27882
law 27914
subst 27913 193 287 26468 27915
subst 27883 27895 27884 27912 27916
subst 27883 27884 15566 27894 27917
* 27882 27814
refl 27919
law 27920
subst 27881 27882 15566 27918 27921
subst 27204 27815 27653 27879 27922
subst 27204 27653 27212 27812 27923
subst 27204 27212 27215 27651 27924
subst 27198 193 5 27199 27925
mp 27192 27193 27926
intro 27927
mp 27189 2647 27928
intro 27929
gen 27930
mp 196 27182 27931
intro 27932
dne 27933
intro 27934
gen 27935
mp 502 27180 27936
intro 27937
imp 474 89
all 27939
= 22645 17
imp 27941 89
all 27942
imp 27943 89
imp 27944 89
imp 760 27945
imp 27946 89
imp 27947 89
all 27948
imp 27949 89
* 193 5
spec 386 27951 2647
spec 27950 17 27952
all 12036
imp 27954 89
spec 12036 1 2647
imp 22652 768
* 532 1
+ 27958 5
= 27959 659
imp 27960 89
all 27961
imp 27962 89
imp 27963 89
imp 14090 27964
imp 27965 89
imp 27966 14098
all 27967
= 467 666
imp 27969 89
all 27970
imp 27971 89
imp 27972 89
imp 465 27973
imp 27974 89
= 666 476
imp 27976 89
all 27977
imp 27978 89
imp 27979 89
imp 465 27980
imp 27981 89
imp 27975 27982
all 27983
all 27984
spec 487 112 2647
spec 27985 17 27986
spec 27968 5 27987
spec 27957 1 27988
mp 474 27989 2647
mp 483 27956 27990
intro 27991
mp 27955 2647 27992
intro 27993
gen 27994
mp 27940 27953 27995
intro 27996
dne 27997
gen 27998
gen 27999
gen 28000
mp 494 27938 28001
intro 28002
mp 473 2647 22775
intro 28004
dne 28005
mp 465 2647 28006
mp 471 2647 2647
intro 28008
intro 28009
mp 473 2647 28010
intro 28011
dne 28012
spec 611 1 2647
= 1 22788
subst 28015 467 127 2647 22796
subst 2788 467 476 22797 28016
mp 477 28014 28017
intro 28018
mp 613 2647 28019
intro 28020
gen 28021
mp 470 28013 28022
intro 28023
dne 28024
mp 480 28007 28025
intro 28026
intro 28027
gen 28028
gen 28029
gen 28030
gen 28031
mp 488 28003 28032
intro 28033
= 8 239
imp 28035 89
all 28036
imp 28037 89
imp 28038 445
imp 362 28039
all 28040
imp 28041 449
imp 28042 89
imp 28043 89
imp 362 28044
imp 28045 89
imp 28046 89
all 28047
imp 28048 89
imp 457 28049
all 28050
imp 278 445
imp 362 28052
all 28053
imp 28054 200
imp 28055 89
imp 28056 89
imp 362 28057
imp 28058 89
imp 28059 89
all 28060
imp 28061 89
ind 457
= 59 168
imp 28064 89
all 28065
imp 28066 89
imp 278 28067
imp 362 28068
all 28069
imp 102 89
imp 28070 28071
imp 28072 89
imp 28073 89
imp 368 28074
imp 28075 89
spec 28060 193 2647
mp 368 2647 26416
= 287 0
imp 28079 89
all 28080
imp 28081 89
spec 181 0 2647
spec 19213 1 19214
spec 19212 0 28084
mp 362 28085 2647
mp 278 28086 2647
mp 28082 28083 28087
intro 28088
dne 28089
intro 28090
intro 28091
gen 28092
mp 28070 2647 28093
mp 102 28094 22627
intro 28095
mp 28073 28078 28096
intro 28097
mp 28076 28077 28098
intro 28099
mp 28062 28063 28100
= 8 705
imp 28102 89
all 28103
imp 28104 89
imp 28105 445
imp 362 28106
all 28107
imp 779 89
imp 28108 28109
imp 28110 89
imp 28111 89
imp 362 28112
imp 28113 89
imp 28114 89
all 28115
imp 28116 89
* 5 168
= 287 28118
imp 28119 89
all 28120
imp 28121 89
* 17 239
= 59 28123
imp 28124 89
all 28125
imp 28126 89
imp 28038 28127
imp 362 28128
all 28129
= 113 28118
imp 28131 89
all 28132
imp 28133 89
imp 28134 89
imp 28130 28135
imp 28136 89
imp 28137 89
imp 28122 28138
imp 28139 89
spec 28115 27629 2647
= 287 168
imp 28142 89
all 28143
imp 28144 89
spec 416 1 2647
spec 415 6 28146
mp 362 28147 2647
spec 368 5 2647
mp 28145 28148 28149
mp 28122 2647 28150
= 70 112
imp 28152 89
all 28153
imp 28154 89
= 70 148
imp 28156 89
all 28157
imp 28158 89
imp 28155 28159
spec 429 1 2647
spec 428 5 28161
spec 28160 168 28162
imp 518 567
imp 362 28164
spec 28165 1 2647
mp 362 28166 2647
spec 209 168 25732
mp 28038 28168 2647
mp 8290 28169 2647
mp 373 16512 28170
mp 441 28167 28171
mp 445 28163 28172
mp 28127 2647 28173
intro 28174
= 64 28118
spec 28125 5 2647
= 25849 28123
subst 18932 1 168 2647 18946
= 374 16853
spec 66 168 2647
spec 28180 5 28181
subst 28178 168 1 28179 28182
mp 28176 28177 28183
intro 28184
mp 28127 2647 28185
intro 28186
mp 8290 28175 28187
intro 28188
dne 28189
intro 28190
intro 28191
gen 28192
mp 28130 2647 28193
= 8 28118
imp 28195 89
all 28196
imp 28197 89
spec 19608 1 19609
spec 19043 27629 28199
mp 121 28200 2647
spec 436 1 2647
spec 435 6 28202
mp 28145 28203 28149
mp 28198 28201 28204
mp 28134 28194 28205
intro 28206
mp 28137 28151 28207
intro 28208
mp 28140 28141 28209
intro 28210
intro 28211
mp 121 2647 2647
intro 28213
intro 28214
mp 450 2647 28215
intro 28216
dne 28217
mp 121 28212 28218
intro 28219
mp 448 2647 2647
intro 28221
intro 28222
mp 450 2647 28223
intro 28224
dne 28225
mp 448 28220 28226
intro 28227
mp 451 2647 2647
intro 28229
intro 28230
mp 453 2647 28231
intro 28232
dne 28233
mp 451 28228 28234
intro 28235
mp 453 2647 22024
intro 28237
dne 28238
mp 362 28236 28239
intro 28240
mp 454 28241 2647
mp 28117 2647 28242
intro 28243
gen 28244
mp 456 2647 28245
intro 28246
dne 28247
intro 28248
gen 28249
mp 28051 28101 28250
gen 28251
mp 459 28034 28252
intro 28253
+ 16772 1
= 28255 69
imp 28256 89
all 28257
imp 28258 89
= 25 16772
imp 28260 89
all 28261
imp 28262 89
= 113 16774
imp 28264 89
all 28265
imp 28266 89
+ 16774 1
= 28268 5
imp 28269 89
all 28270
imp 28271 89
imp 28272 121
imp 28267 28273
spec 19044 20104 19045
spec 28274 59 28275
= 5 20104
imp 1514 121
spec 110 5 2647
spec 28278 20104 28279
= 1 16772
refl 20104
law 28282
subst 28281 20104 5 20107 28283
mp 28277 28280 28284
mp 28263 28276 28285
= 28268 148
imp 28287 89
all 28288
imp 28289 89
imp 362 28290
imp 11990 28291
= 147 16785
imp 28293 89
all 28294
imp 28295 89
imp 108 28296
imp 12548 28297
all 28298
* 519 17
+ 28300 1
= 28301 148
imp 28302 89
all 28303
imp 28304 89
imp 108 28305
imp 19538 28306
all 28307
all 28308
spec 157 5 2647
spec 28309 5 28310
spec 28299 51 28311
spec 28292 1 28312
mp 11385 28313 22053
mp 362 28314 2647
mp 28259 28286 28315
intro 28316
gen 28317
gen 28318
mp 437 28254 28319
intro 28320
= 16786 503
imp 28322 89
all 28323
imp 28324 89
* 112 64
= 28326 69
spec 28323 64 2647
* 127 24589
= 28329 1
* 418 5
* 16785 17
= 28332 25849
refl 28331
law 28334
subst 28333 418 17 2647 28335
= 1 28332
spec 25269 1 25270
spec 24800 5 28338
subst 28337 28331 28326 28339 28335
subst 28330 28331 69 28336 28340
mp 28327 28328 28341
intro 28342
mp 28325 2647 28343
intro 28344
gen 28345
mp 421 2647 28346
intro 28347
dne 28348
intro 28349
gen 28350
gen 28351
gen 28352
mp 430 28321 28353
intro 28354
+ 288 1
= 28356 69
imp 28357 89
all 28358
imp 28359 89
= 28356 5
imp 28361 89
all 28362
imp 28363 89
imp 28364 362
imp 292 28365
spec 19213 288 19214
spec 28366 59 28367
= 51 288
= 51 1
imp 28370 362
spec 110 51 2647
spec 28371 288 28372
= 1 288
refl 288
law 28375
subst 28374 288 51 16814 28376
mp 28369 28373 28377
mp 292 28368 28378
= 28356 148
imp 28380 89
all 28381
imp 28382 89
imp 362 28383
imp 640 28384
= 23530 16785
imp 28386 89
all 28387
imp 28388 89
imp 108 28389
imp 514 28390
all 28391
spec 23545 5 23546
spec 28392 51 28393
spec 28385 1 28394
mp 409 28395 2647
mp 362 28396 2647
mp 28360 28379 28397
intro 28398
intro 28399
gen 28400
gen 28401
mp 417 28355 28402
intro 28403
+ 148 1
= 28405 127
imp 28406 89
imp 2978 28407
imp 28408 89
imp 28409 89
all 28410
imp 28411 89
imp 28412 89
all 28413
imp 28414 89
= 392 519
imp 28416 89
imp 391 28417
imp 28418 89
imp 28419 89
all 28420
imp 28421 89
imp 28422 89
all 28423
imp 28424 89
+ 27183 5
= 28426 127
imp 28427 89
all 28428
imp 28429 89
imp 28430 89
imp 13600 28431
imp 28432 89
imp 28433 89
all 28434
spec 386 1 2647
spec 385 17 28436
+ 26530 1
= 28438 519
imp 28439 89
imp 13836 28440
imp 28441 89
imp 28442 89
all 28443
imp 28444 89
imp 28445 89
all 28446
imp 28447 89
+ 712 1
= 28449 659
imp 28450 89
imp 18353 28451
imp 28452 89
imp 28453 89
all 28454
imp 28455 89
imp 28456 89
all 28457
imp 28458 89
spec 28457 1 2647
imp 730 28428
imp 28461 89
spec 28443 5 2647
mp 28427 23002 2647
intro 28464
mp 28462 28463 28465
intro 28466
mp 28445 28460 28467
intro 28468
mp 28459 2647 28469
intro 28470
gen 28471
mp 28429 2647 28472
intro 28473
dne 28474
intro 28475
mp 28430 2647 2647
intro 28477
intro 28478
mp 28432 2647 28479
intro 28480
dne 28481
mp 28430 28476 28482
intro 28483
mp 13600 2647 2647
intro 28485
intro 28486
mp 28432 2647 28487
intro 28488
dne 28489
mp 13600 28484 28490
intro 28491
mp 28433 28492 2647
mp 28448 2647 28493
intro 28494
gen 28495
mp 28435 28437 28496
intro 28497
dne 28498
subst 28425 193 5 27199 28499
mp 28415 2647 28500
intro 28501
gen 28502
mp 196 27182 28503
intro 28504
dne 28505
intro 28506
gen 28507
gen 28508
mp 405 28404 28509
intro 28510
= 375 168
imp 28512 89
all 28513
imp 28514 89
imp 28515 89
imp 373 28516
imp 28517 89
imp 28518 89
all 28519
imp 28520 89
imp 385 28521
all 28522
= 28426 0
imp 28524 89
all 28525
imp 28526 89
imp 28527 89
imp 13600 28528
imp 28529 89
imp 28530 89
all 28531
imp 28532 89
ind 385
+ 58 0
= 28535 0
imp 28536 89
all 28537
imp 28538 89
imp 28539 89
imp 368 28540
imp 28541 89
spec 28531 0 2647
* 193 0
+ 28544 0
= 28545 0
spec 28537 0 2647
* 6 0
+ 28548 0
= 28549 1
mul0 193
law 28551
add0 28544
law 28553
subst 28550 28544 0 28552 28554
mp 28546 28547 28555
intro 28556
mp 28539 28078 28557
intro 28558
mp 28542 28543 28559
intro 28560
mp 28533 28534 28561
+ 715 5
= 28563 239
imp 28564 89
all 28565
imp 28566 89
imp 28567 89
imp 13836 28568
imp 28569 89
imp 28570 89
all 28571
imp 28572 89
mp 379 2647 2647
intro 28574
intro 28575
mp 381 2647 28576
intro 28577
dne 28578
+ 22827 5
= 28580 705
imp 28581 89
all 28582
imp 28583 89
imp 28584 89
imp 18353 28585
imp 28586 89
imp 28587 89
all 28588
imp 28589 89
= 6 239
imp 28591 89
s 168
+ 28593 1
= 28594 705
imp 28595 89
all 28596
imp 28597 89
+ 715 168
= 28599 239
imp 28600 89
all 28601
imp 28602 89
imp 28603 89
imp 28598 28604
imp 28605 89
spec 28588 6 2647
imp 20157 89
= 327 5
imp 28609 89
all 28610
imp 28611 89
imp 28608 28612
imp 1075 28613
spec 210 6 2647
spec 28614 239 28615
mp 16530 28616 2647
mp 28592 28617 2647
mp 28598 2647 28618
+ 374 6
= 28620 168
spec 28601 1 2647
+ 712 168
= 28623 1
s 375
s 22818
= 28626 193
refl 28625
law 28628
subst 28627 375 17 2647 28629
addS 374 5
law 28631
subst 28624 28625 168 28630 28632
mp 28621 28622 28633
intro 28634
mp 28603 28619 28635
intro 28636
mp 28606 28607 28637
intro 28638
mp 28590 2647 28639
intro 28640
+ 715 0
= 28642 239
imp 28643 89
all 28644
imp 28645 89
imp 28646 89
imp 23519 28647
imp 28648 89
spec 28588 0 2647
spec 368 112 2647
mp 23519 2647 28651
* 239 193
+ 28653 0
= 28654 168
spec 28644 193 2647
+ 23253 0
= 28657 1
+ 374 239
= 23097 1
+ 64 1
+ 64 168
= 28661 28662
= 1 705
refl 6
law 28665
subst 8289 6 239 2647 28666
refl 239
law 28668
subst 28664 239 6 28667 28669
+ 58 6
refl 28671
law 28672
subst 28663 6 239 28670 28673
subst 28660 28620 168 28633 28674
mulS 239 1
law 28676
add0 28653
law 28678
subst 28658 28653 28659 28677 28679
subst 28658 28659 168 28675 28680
mp 28655 28656 28681
intro 28682
mp 28646 28652 28683
intro 28684
mp 28649 28650 28685
intro 28686
mp 28590 2647 28687
intro 28688
mp 28592 28641 28689
intro 28690
dne 28691
mp 28590 2647 28692
intro 28693
gen 28694
mp 378 28579 28695
intro 28696
dne 28697
intro 28698
mp 381 2647 22986
intro 28700
dne 28701
mp 373 28699 28702
mp 28573 2647 28703
intro 28704
gen 28705
mp 384 2647 28706
intro 28707
dne 28708
intro 28709
gen 28710
mp 28523 28562 28711
gen 28712
mp 387 28511 28713
intro 28714
imp 97 368
spec 175 0 2647
spec 28716 1 28717
mp 97 28718 25519
gen 28719
mp 369 28715 28720
intro 28721
spec 198 1 2647
imp 362 19224
spec 189 0 2647
spec 28724 1 28725
mp 362 28726 2647
subst 18932 1 0 2647 18946
mp 19223 28727 28728
intro 28729
mp 192 28723 28730
intro 28731
gen 28732
mp 364 28722 28733
intro 28734
+ 239 5
+ 28736 1
= 28737 18
imp 28738 89
all 28739
imp 28740 89
+ 16522 1
= 28742 135
imp 28743 89
all 28744
imp 28745 89
imp 28746 1013
+ 26593 1
= 28748 18
imp 28749 89
all 28750
imp 28751 89
imp 28752 3212
all 28753
spec 166 168 2647
spec 28754 5 28755
spec 28747 1 28756
= 28737 345
imp 28758 89
all 28759
imp 28760 89
+ 705 17
+ 28762 1
s 133
= 28763 28764
imp 28765 89
all 28766
imp 28767 89
+ 28764 1
= 28769 5
imp 28770 89
all 28771
imp 28772 89
= 28763 5
imp 28774 89
all 28775
imp 28776 89
imp 28773 28777
imp 28768 28778
+ 707 112
+ 28780 1
= 28781 17
imp 28782 89
all 28783
imp 28784 89
= 28781 5
imp 28786 89
all 28787
imp 28788 89
imp 108 28789
imp 28785 28790
all 28791
s 25
spec 125 169 2647
spec 28792 28793 28794
spec 28779 8 28795
= 169 28793
= 28736 1
imp 28798 28777
spec 110 169 2647
spec 28799 28793 28800
s 113
= 240 28802
spec 11 17 2647
spec 28803 1 28804
mp 28797 28801 28805
mp 28761 28796 28806
mp 350 28807 2647
mp 28741 28757 28808
intro 28809
gen 28810
gen 28811
gen 28812
mp 358 28735 28813
intro 28814
= 234 168
imp 28816 89
all 28817
imp 28818 89
= 28594 241
imp 28820 89
all 28821
imp 28822 89
imp 28823 89
imp 28819 28824
imp 28825 89
imp 28826 89
all 28827
imp 28828 89
imp 343 28829
all 28830
= 234 0
imp 28832 89
all 28833
imp 28834 89
= 287 241
imp 28836 89
all 28837
imp 28838 89
imp 28839 89
imp 28835 28840
imp 28841 89
imp 28842 89
all 28843
imp 28844 89
ind 343
spec 28843 0 2647
mp 295 28847 2647
intro 28848
mp 28845 28846 28849
= 234 705
imp 28851 89
all 28852
imp 28853 89
s 705
+ 28855 1
= 28856 241
imp 28857 89
all 28858
imp 28859 89
imp 28860 89
imp 28854 28861
imp 28862 89
imp 28863 89
all 28864
imp 28865 89
imp 248 28866
spec 339 5 2647
spec 28867 1 28868
mp 321 28869 2647
mp 337 2647 28870
intro 28871
gen 28872
mp 342 2647 28873
intro 28874
dne 28875
intro 28876
gen 28877
mp 28831 28850 28878
mp 344 28815 28879
intro 28880
+ 241 1
= 28882 168
imp 28883 89
all 28884
imp 28885 89
* 27200 27200
= 28594 28887
imp 28888 89
all 28889
imp 28890 89
imp 28891 89
imp 28886 28892
imp 28893 89
spec 335 193 2647
= 19990 5
imp 28896 89
all 28897
imp 28898 89
* 28593 28593
= 7 28900
imp 28901 89
all 28902
imp 28903 89
imp 28904 89
imp 28899 28905
imp 28906 89
= 8 254
imp 28908 89
all 28909
imp 28910 89
imp 28911 27579
imp 28899 28912
spec 214 27213 2647
spec 28913 6 28914
imp 28612 89
imp 28916 28038
spec 225 6 2647
spec 28917 27213 28918
mp 28824 28919 2647
mp 28886 28915 28920
mp 318 2647 2647
intro 28922
intro 28923
mp 320 2647 28924
intro 28925
dne 28926
mp 318 28921 28927
spec 309 193 2647
subst 28907 27213 6 28928 28929
mp 28894 28895 28930
intro 28931
mp 337 2647 28932
intro 28933
spec 335 1 2647
imp 121 933
imp 232 28936
= 912 17
imp 28938 89
all 28939
imp 28940 89
imp 108 916
imp 28941 28942
all 28943
spec 125 1081 2647
spec 28944 5 28945
spec 28937 6 28946
mp 314 28947 16352
mp 13721 28948 13731
mp 28819 2647 28949
mp 28823 28950 2647
intro 28951
mp 28826 28935 28952
intro 28953
mp 337 2647 28954
intro 28955
mp 28824 28934 28956
intro 28957
dne 28958
intro 28959
gen 28960
gen 28961
mp 340 28881 28962
intro 28963
spec 92 1081 2647
mp 306 2647 28965
spec 301 1 2647
mp 301 28966 28967
intro 28968
gen 28969
mp 310 28964 28970
intro 28971
s 1081
+ 1 1
+ 28973 28974
= 28975 27213
spec 299 28974 2647
+ 296 19823
= 28978 1
= 1 241
subst 28980 27213 27398 27635 27632
+ 27821 28974
+ 20037 19823
= 28983 1
+ 1081 28974
+ 51 28985
+ 51 20834
= 28987 287
= 20834 1
+ 1 1870
= 20968 8
spec 27827 1 27828
refl 28990
law 28993
subst 28991 1870 27396 28992 28994
spec 27426 1 27427
subst 28989 28990 27397 28995 28996
refl 28986
law 28998
subst 28988 28985 27397 28997 28999
+ 20037 1
= 29001 27266
spec 15572 1081 15573
spec 29002 28974 29003
subst 28984 28986 27398 29000 29004
+ 1 19823
= 28978 29006
= 296 1
= 1 20040
= 20040 1
+ 1081 0
s 29011
+ 233 0
s 29013
= 29014 193
add0 1081
law 29016
refl 29012
law 29018
subst 29015 29011 1081 29017 29019
addS 1081 0
law 29021
subst 29010 29012 28973 29020 29022
refl 27824
law 29024
subst 29009 27824 28973 29023 29025
subst 29008 27824 27821 27829 29026
refl 28975
law 29028
subst 29007 28973 27821 29027 29029
subst 28979 28982 27398 29005 29030
subst 28979 27398 27213 28981 29031
mp 28976 28977 29032
intro 29033
gen 29034
mp 302 28972 29035
intro 29036
= 19233 0
spec 284 0 2647
mp 29038 29039 19252
intro 29040
mp 286 2647 29041
= 14675 288
spec 290 0 2647
= 14675 1
subst 29045 51 288 28377 14679
mp 29043 29044 29046
intro 29047
mp 292 29042 29048
intro 29049
mp 295 29037 29050
intro 29051
spec 214 1 2647
spec 213 0 29053
mp 278 29054 2647
mp 97 29055 25519
intro 29056
gen 29057
mp 280 29052 29058
intro 29059
+ 20104 1
= 29061 233
imp 29062 89
all 29063
imp 29064 89
= 8 20104
imp 29066 89
all 29067
imp 29068 89
= 28255 5
imp 29070 89
all 29071
imp 29072 89
imp 29073 108
imp 28263 29074
spec 124 52 19847
spec 29075 1081 29076
= 1 52
spec 110 1 2647
spec 109 52 29079
= 1 20104
refl 52
law 29082
subst 29081 52 1 24035 29083
mp 29078 29080 29084
mp 29069 29077 29085
= 28255 227
imp 29087 89
all 29088
imp 29089 89
imp 933 29073
imp 29090 29091
= 28268 17
imp 29093 89
all 29094
imp 29095 89
imp 108 28272
imp 29096 29097
all 29098
spec 125 52 2647
spec 29099 1081 29100
spec 29092 1081 29101
imp 362 28259
imp 11385 29103
+ 503 1
= 29105 148
imp 29106 89
all 29107
imp 29108 89
imp 108 29109
imp 11990 29110
all 29111
spec 157 1 2647
spec 156 1 29113
spec 29112 51 29114
spec 29104 1 29115
mp 92 29116 13503
spec 19226 1 19227
mp 97 29118 25519
subst 191 0 1 2647 16264
mp 191 2647 29120
intro 29121
mp 19224 29119 29122
mp 362 29117 29123
mp 29065 29102 29124
= 1081 1081
= 233 1
imp 29127 933
spec 110 1081 2647
spec 29128 1081 29129
refl 1081
law 29131
mp 29126 29130 29132
mp 306 29125 29133
mp 29065 29086 29134
mp 273 2647 29135
intro 29136
= 1 1081
spec 109 1081 29079
= 1 281
refl 281
law 29141
subst 29140 281 0 19248 29142
subst 29138 0 1 28728 29143
mp 29138 29139 29144
mp 273 2647 29145
intro 29146
mp 192 29137 29147
intro 29148
dne 29149
gen 29150
mp 274 29060 29151
intro 29152
+ 16732 1
= 29154 20158
imp 29155 89
all 29156
imp 29157 89
= 16487 18
imp 29159 89
all 29160
imp 29161 89
imp 29162 19041
all 29163
spec 166 5 2647
spec 29164 1 29165
spec 164 51 29166
= 169 20158
imp 29168 89
all 29169
imp 29170 89
= 29154 168
imp 29172 89
all 29173
imp 29174 89
+ 16734 1
= 29176 239
imp 29177 89
all 29178
imp 29179 89
= 29176 5
imp 29181 89
all 29182
imp 29183 89
imp 1075 29184
imp 29180 29185
+ 17807 1
= 29187 17
imp 29188 89
all 29189
imp 29190 89
= 29187 5
imp 29192 89
all 29193
imp 29194 89
imp 108 29195
imp 29191 29196
all 29197
spec 125 20158 2647
spec 29198 6 29199
spec 29186 18629 29200
= 20158 6
imp 20163 29184
spec 110 20158 2647
spec 29203 6 29204
subst 8289 6 15568 20178 28666
subst 20163 15568 6 29206 20161
mp 29202 29205 29207
mp 29175 29201 29208
= 7 20158
imp 29210 89
all 29211
imp 29212 89
= 240 168
imp 29214 89
all 29215
imp 29216 89
imp 186 1075
imp 29217 29218
spec 13696 193 13697
spec 29219 18629 29220
mp 173 29221 2647
= 193 18629
imp 26450 186
spec 110 193 2647
spec 29224 18629 29225
subst 26453 18629 287 26452 26466
subst 26450 287 18629 29227 26468
mp 29223 29226 29228
mp 29213 29222 29229
mp 29171 29209 29230
mp 29158 29167 29231
intro 29232
gen 29233
gen 29234
mp 269 29153 29235
intro 29236
imp 989 89
all 29238
imp 29239 89
= 706 241
imp 29241 89
all 29242
imp 29243 89
imp 29244 89
imp 29240 29245
imp 29246 89
imp 29247 121
imp 16697 29248
= 234 519
imp 29250 89
all 29251
imp 29252 89
= 946 241
imp 29254 89
all 29255
imp 29256 89
imp 29257 89
imp 29253 29258
imp 29259 89
imp 29260 108
imp 981 29261
all 29262
spec 252 17 2647
spec 29263 5 29264
spec 29249 1 29265
mp 232 2647 2647
intro 29267
intro 29268
mp 260 2647 29269
intro 29270
dne 29271
mp 232 29266 29272
mp 248 29273 2647
mp 108 22834 29274
= 228 127
imp 29276 89
all 29277
imp 29278 89
imp 29247 108
imp 29279 29280
spec 29263 1 29264
spec 29281 5 29282
mp 238 2647 2647
intro 29284
intro 29285
mp 247 2647 29286
intro 29287
dne 29288
mp 238 29283 29289
mp 261 29290 2647
mp 204 29275 29291
intro 29292
intro 29293
gen 29294
gen 29295
gen 29296
mp 266 29237 29297
intro 29298
= 28882 112
imp 29300 89
all 29301
imp 29302 89
= 706 254
imp 29304 89
all 29305
imp 29306 89
imp 28899 13693
imp 29307 29308
spec 16395 27213 16396
spec 29309 17 29310
mp 245 2647 2647
intro 29312
intro 29313
mp 247 2647 29314
intro 29315
dne 29316
mp 245 29311 29317
= 28882 227
imp 29319 89
all 29320
imp 29321 89
= 19990 911
imp 29323 89
all 29324
imp 29325 89
imp 916 28899
imp 29326 29327
= 16668 17
imp 29329 89
all 29330
imp 29331 89
imp 108 19998
imp 29332 29333
all 29334
spec 125 27213 2647
spec 29335 233 29336
spec 29328 17 29337
= 19990 148
imp 29339 89
all 29340
imp 29341 89
imp 186 29342
imp 883 29343
+ 26677 1
= 29345 16785
imp 29346 89
all 29347
imp 29348 89
imp 108 29349
imp 2287 29350
all 29351
+ 26521 1
= 29353 148
imp 29354 89
all 29355
imp 29356 89
imp 108 29357
imp 1013 29358
all 29359
all 29360
spec 157 193 2647
spec 29361 5 29362
spec 29352 193 29363
spec 29344 5 29364
mp 219 29365 2647
mp 219 29366 2647
mp 29322 29338 29367
mp 232 29368 2647
mp 29303 29318 29369
mp 16391 16392 29370
intro 29371
mp 16359 16360 29372
intro 29373
intro 29374
gen 29375
gen 29376
gen 29377
mp 253 29299 29378
intro 29379
mp 186 2647 23331
intro 29381
dne 29382
intro 29383
gen 29384
gen 29385
mp 226 29380 29386
intro 29387
imp 18932 89
spec 209 5 25732
imp 449 441
spec 206 5 2647
spec 29391 1 29392
mp 200 29393 2647
mp 204 29390 29394
spec 28278 1 28279
subst 18932 1 5 2647 18946
mp 104 29396 29397
mp 108 2647 29398
intro 29399
mp 29389 29395 29400
intro 29401
gen 29402
gen 29403
mp 222 29388 29404
intro 29405
spec 14281 1 14282
mp 108 29407 2647
mp 187 29408 2647
mp 186 16325 29409
mp 204 29410 2647
mp 13674 13675 29411
intro 29412
dne 29413
intro 29414
intro 29415
gen 29416
gen 29417
mp 215 29406 29418
intro 29419
mp 192 28723 2647
spec 1011 1 2647
= 16522 1
= 1 133
subst 29424 135 17 2647 20630
subst 18382 17 135 29425 18384
= 16522 128
+ 51 16450
+ 112 193
+ 127 6
= 1 29430
= 29430 1
+ 127 15568
= 29433 1
+ 51 16486
= 29435 287
spec 18226 1 18227
refl 16609
law 29438
subst 29436 113 16450 29437 29439
spec 17612 1 17618
subst 29434 16609 29428 29440 29441
= 29430 128
refl 29429
law 29444
subst 29443 193 287 26468 29445
subst 29432 16608 29428 29442 29446
subst 29431 29429 29428 29447 29445
+ 17745 5
= 29449 1
= 19113 17611
spec 15572 112 15573
spec 29451 1 29452
subst 29450 16609 29428 29440 29453
= 16522 13
refl 240
law 29456
subst 29455 239 16718 24931 29457
subst 29423 16719 29428 29454 29458
subst 29423 29428 29429 29448 29459
subst 29427 193 5 27199 29460
subst 29423 135 17 29426 29461
mp 351 29422 29462
intro 29463
mp 1013 2647 29464
intro 29465
gen 29466
mp 196 29421 29467
intro 29468
dne 29469
mp 354 2647 29470
intro 29471
= 112 113
= 1 16737
refl 12045
law 29475
subst 29474 12045 17 16741 29476
subst 29473 0 1 28728 29477
subst 990 25 5 2647 29478
mp 37 2647 29479
intro 29480
dne 29481
mp 354 2647 29482
intro 29483
mp 192 29472 29484
intro 29485
dne 29486
mp 354 2647 29487
intro 29488
gen 29489
mp 107 2647 29490
intro 29491
dne 29492
intro 29493
intro 29494
gen 29495
gen 29496
mp 211 29420 29497
intro 29498
= 8 168
imp 29500 89
all 29501
imp 29502 89
imp 223 29503
all 29504
imp 206 29505
all 29506
imp 97 89
imp 29508 278
all 29509
ind 206
mp 97 2647 25519
intro 29512
dne 29513
intro 29514
gen 29515
mp 29510 29511 29516
= 25 239
imp 29518 89
all 29519
imp 29520 89
spec 174 17 18358
imp 28109 518
spec 29523 1 2647
= 706 6
imp 29525 89
all 29526
imp 29527 89
imp 779 29528
spec 175 17 2647
spec 29529 1 29530
mp 121 29531 2647
subst 13693 193 5 27199 29532
mp 354 2647 29533
intro 29534
mp 449 29524 29535
mp 441 29522 29536
subst 28105 193 5 27199 29537
mp 29521 2647 29538
intro 29539
gen 29540
mp 196 29421 29541
intro 29542
dne 29543
mp 29503 2647 29544
intro 29545
spec 97 6 2647
subst 28038 0 1 28728 29547
mp 29503 2647 29548
intro 29549
mp 192 29546 29550
intro 29551
dne 29552
intro 29553
gen 29554
intro 29555
gen 29556
mp 29507 29517 29557
mp 207 29499 29558
intro 29559
= 193 0
imp 29561 89
= 6 193
imp 29563 89
all 29564
imp 29565 89
imp 29562 29566
imp 198 29567
all 29568
imp 16214 89
= 0 193
imp 29571 89
all 29572
imp 29573 89
imp 29570 29574
ind 198
mp 16214 2647 16264
intro 29577
dne 29578
intro 29579
mp 29575 29576 29580
= 193 193
spec 29564 1 2647
refl 193
law 29584
mp 29582 29583 29585
intro 29586
intro 29587
intro 29588
gen 29589
mp 29569 29581 29590
mp 199 29560 29591
intro 29592
spec 109 5 29079
subst 14364 5 1 2647 14366
mp 18932 29594 29595
mp 204 16326 29596
mp 13674 13675 29597
intro 29598
intro 29599
gen 29600
gen 29601
mp 190 29593 29602
intro 29603
nz 1
law 29605
+ 5 193
= 29607 20164
+ 1 6
= 29609 18449
= 6 0
imp 29610 29611
+ 1 168
= 29613 13
= 168 5
imp 29614 29615
all 29616
spec 46 193 2647
spec 29617 0 29618
spec 29612 5 29619
+ 17 6
= 29621 1
= 1 12045
refl 20164
law 29624
subst 29623 20164 5 20168 29625
subst 26430 5 20164 29626 2647
+ 17 15568
= 29628 1
spec 20027 1 20030
subst 29629 15570 26427 26437 29630
= 29621 25
refl 29607
law 29633
subst 29632 193 287 26468 29634
subst 29622 16595 26427 29631 29635
subst 29622 26427 7 26445 29636
subst 29622 7 20164 29627 29637
mp 29608 29620 29638
mp 29561 29606 29639
mp 89 2647 29640
intro 29641
gen 29642
mp 179 2647 29643
intro 29644
dne 29645
intro 29646
gen 29647
mp 182 29604 29648
intro 29649
spec 29215 1 2647
= 28736 193
subst 14364 5 25 16417 14366
+ 51 42
= 1 345
= 345 1
+ 42 51
+ 8212 51
= 29658 1
+ 1 16716
spec 16596 17 16598
+ 1 16732
+ 5 16734
= 29663 8
refl 29662
law 29665
subst 29664 16732 16716 16733 29666
+ 8212 1
= 29668 16466
spec 22 17 16631
spec 29669 51 29670
subst 29659 29662 29660 29667 29671
subst 29659 29660 29654 29661 29672
s 42
= 1 29658
+ 42 0
s 29676
+ 8212 0
s 29678
= 29679 193
add0 42
law 29681
refl 29677
law 29683
subst 29680 29676 42 29682 29684
addS 42 0
law 29686
subst 29659 29677 29674 29685 29687
refl 29657
law 29689
subst 29675 29657 29674 29688 29690
= 345 193
refl 28793
law 29693
subst 29692 25 42 16453 29694
subst 29656 29674 29657 29691 29695
subst 29656 29657 29654 29673 29696
subst 29655 28793 29654 29697 29694
+ 16718 5
= 29699 1
+ 51 135
= 29701 287
refl 20026
law 29703
subst 29702 25 42 16453 29704
spec 16720 1 16721
subst 29700 20026 29654 29705 29706
= 28736 13
refl 169
law 29709
subst 29708 168 16716 16751 29710
subst 28798 19188 29654 29707 29711
subst 28798 29654 28793 29698 29712
subst 29652 25 5 29653 29713
mp 170 29651 29714
intro 29715
mp 29217 2647 29716
intro 29717
gen 29718
mp 107 2647 29719
intro 29720
dne 29721
intro 29722
gen 29723
gen 29724
mp 176 29650 29725
intro 29726
spec 130 1 2647
+ 113 5
= 29729 18
= 16487 113
= 16486 112
imp 29731 29732
= 3247 8
= 3246 5
imp 29734 29735
all 29736
spec 40 113 2647
spec 29737 17 29738
spec 29733 5 29739
+ 16486 17
= 29741 1
+ 1 8212
+ 133 5
= 1 29744
= 29744 1
+ 1477 5
= 29747 1
+ 5 16450
spec 32 112 24210
+ 17 16486
= 29751 25
refl 16466
law 29753
subst 29752 113 16450 29437 29754
+ 1477 1
= 29756 20683
spec 19452 112 19453
spec 29757 1 29758
subst 29748 16466 29749 29755 29759
subst 29748 29749 29743 29750 29760
= 29744 13
refl 159
law 29763
subst 29762 135 8212 20672 29764
subst 29746 29668 29743 29761 29765
subst 29745 159 29743 29766 29764
+ 16450 5
+ 2792 17
= 29769 1
+ 1 135
+ 5 133
= 29772 8
refl 29771
law 29774
subst 29773 135 8212 20672 29775
+ 2792 1
= 29777 16469
spec 22 112 16631
spec 29778 5 29779
subst 29770 29771 29743 29776 29780
= 29741 42
refl 29729
law 29783
subst 29782 113 16450 29437 29784
subst 29742 29768 29743 29781 29785
subst 29742 29743 159 29767 29786
subst 29742 159 18 2647 29787
mp 29730 29740 29788
mp 114 29728 29789
intro 29790
mp 132 2647 29791
intro 29792
gen 29793
mp 162 2647 29794
intro 29795
dne 29796
intro 29797
gen 29798
gen 29799
gen 29800
mp 167 29727 29801
intro 29802
* 519 112
+ 29804 1
= 29805 146
imp 29806 89
all 29807
imp 29808 89
* 659 127
+ 29810 1
= 29811 29804
imp 29812 89
all 29813
imp 29814 89
+ 24566 16786
+ 29804 29816
= 29817 146
spec 29813 29816 2647
+ 24590 64
+ 29810 29820
= 29821 17213
= 1 3130
refl 622
law 29824
subst 29823 622 127 2647 29825
subst 2575 127 622 29826 20359
* 3130 5
+ 24590 29828
+ 29810 29829
* 3130 1
= 29830 29831
= 1 16486
refl 113
law 29834
subst 29833 113 17 2647 29835
subst 18382 17 113 29836 18384
= 29830 1
+ 24566 24693
+ 17296 29839
+ 64 29840
* 622 113
* 3130 16486
= 1 29843
= 29843 1
* 3004 16450
* 8784 2792
= 29847 1
+ 64 24566
+ 17296 24693
+ 29849 29850
+ 24589 24590
* 127 659
+ 23840 29853
+ 29852 29854
= 29855 1
+ 24566 29850
+ 64 29857
+ 24590 29854
+ 24589 29859
= 29860 24607
+ 24590 23867
+ 23840 25881
= 29862 29863
spec 26871 17296 26872
spec 29864 24693 29865
refl 29858
law 29867
subst 29861 29857 29840 29866 29868
+ 29852 1
+ 24589 25881
= 29870 29871
spec 24713 24566 24714
spec 29872 29850 29873
subst 29856 29858 29841 29869 29874
* 5 16450
* 519 16450
+ 29876 29877
* 17 2792
* 659 2792
+ 29879 29880
= 29881 1
+ 29849 29877
+ 29852 29880
= 29884 29870
= 29880 1
+ 24134 29804
+ 24411 29810
= 29888 1
+ 17296 29804
+ 23840 29810
= 29891 23867
spec 24418 112 24419
refl 29890
law 29894
subst 29892 29804 24693 29893 29895
+ 1 29810
= 29888 29897
refl 29887
law 29899
subst 29898 24134 17296 24420 29900
subst 29889 29890 29850 29896 29901
* 659 8
+ 24411 24417
= 29903 29904
* 666 8
* 666 5
+ 29907 27015
= 29906 29908
all 29909
spec 74 519 2647
spec 29910 1 29911
spec 29905 112 29912
subst 29886 29887 29850 29902 29913
refl 29883
law 29915
subst 29885 29877 29850 29914 29916
+ 1 29880
= 29881 29918
= 29879 1
+ 59 24566
+ 69 24590
= 29922 26710
refl 29921
law 29924
subst 29923 59 64 25937 29925
spec 20117 1 20118
spec 72 112 29927
subst 29920 29921 29849 29926 29928
refl 29878
law 29930
subst 29919 29876 29849 29929 29931
subst 29882 29883 29851 29917 29932
* 8784 1
+ 70 24417
= 29934 29935
* 135 1
+ 418 59
= 29937 29938
all 29939
spec 80 5 2647
spec 29940 519 29941
spec 29936 16450 29942
subst 29848 29878 29851 29933 29943
subst 29848 29851 29841 29875 29944
* 3004 113
* 8784 16486
= 29947 29934
refl 29946
law 29949
subst 29948 113 16450 29437 29950
* 1 16486
= 29843 29952
spec 24081 5 24082
refl 29842
law 29955
subst 29953 622 3004 29954 29956
subst 29845 29946 29846 29951 29957
subst 29845 29846 29841 29945 29958
subst 29844 29842 29841 29959 29956
+ 17296 24566
+ 64 29961
+ 24693 29962
+ 23840 24590
+ 24589 29964
+ 29853 29965
= 29966 1
+ 24693 29961
+ 64 29968
+ 29853 29964
+ 24589 29970
= 29971 24607
= 29970 1
+ 24693 24566
+ 17296 29974
+ 29853 24590
+ 23840 29976
= 29977 23867
+ 29853 1
+ 1 29853
= 29979 29980
spec 15 24693 2647
spec 29981 24566 29982
refl 29975
law 29984
subst 29978 29974 29839 29983 29985
+ 29853 23867
+ 23840 29979
= 29987 29988
* 519 666
+ 29990 8
+ 29990 1
+ 5 29992
= 29991 29993
all 29994
spec 34 24693 2647
spec 29995 17296 29996
spec 29989 24566 29997
subst 29973 29975 29840 29986 29998
refl 29969
law 30000
subst 29972 29968 29840 29999 30001
+ 29853 24607
+ 24589 29979
= 30003 30004
spec 29995 64 29996
spec 30005 29961 30006
subst 29967 29969 29841 30002 30007
* 622 1
+ 24566 30009
+ 24693 30010
+ 29853 29829
= 30012 29979
= 29829 1
+ 64 17296
+ 24566 30015
+ 24589 23840
+ 24590 30017
= 30018 1
+ 24566 17296
+ 64 30020
+ 24590 23840
+ 24589 30022
= 30023 24607
spec 26711 17296 26712
refl 30021
law 30026
subst 30024 30020 29961 30025 30027
+ 24590 24607
= 30029 29871
spec 26871 64 26872
spec 30030 17296 30031
subst 30019 30021 29962 30028 30032
= 29829 25881
= 29828 1
* 3004 1
* 8784 5
= 30037 1
+ 59 24134
+ 69 24411
= 30040 1
+ 64 24134
+ 24589 24411
= 30043 24607
refl 30042
law 30045
subst 30044 24134 17296 24420 30046
= 30040 24424
refl 30039
law 30049
subst 30048 59 64 25937 30050
subst 30041 30042 30015 30047 30051
spec 29936 1 29942
subst 30038 30039 30015 30052 30053
= 29828 64
refl 30009
law 30056
subst 30055 622 3004 29954 30057
subst 30035 30036 30015 30054 30058
refl 30010
law 30060
subst 30034 30009 30015 30059 30061
subst 30014 30016 29962 30033 30062
refl 30011
law 30064
subst 30013 30010 29962 30063 30065
+ 1 29829
= 29830 30067
+ 29804 30010
refl 30069
law 30070
subst 30068 29804 24693 29893 30071
subst 29838 30011 29963 30066 30072
subst 29838 29963 29841 30008 30073
subst 29838 29841 29842 29960 30074
subst 29832 113 17 29837 30075
subst 29822 622 127 29827 30076
mp 29818 29819 30077
intro 30078
mp 29815 2647 30079
intro 30080
gen 30081
mp 116 2647 30082
intro 30083
dne 30084
mp 29809 2647 30085
intro 30086
gen 30087
mp 131 2647 30088
intro 30089
dne 30090
intro 30091
intro 30092
gen 30093
gen 30094
gen 30095
gen 30096
mp 158 29803 30097
intro 30098
+ 17159 1
= 30100 133
imp 30101 89
all 30102
imp 30103 89
+ 659 127
+ 30105 1
= 30106 17159
imp 30107 89
all 30108
imp 30109 89
+ 17159 8
= 30111 133
spec 30108 8 2647
+ 30105 18
= 30114 16450
= 30114 3131
= 30114 1
+ 5 8180
+ 1 30118
+ 622 113
+ 3130 16486
= 1 30121
= 30121 1
+ 3004 16450
+ 8784 2792
= 30125 1
+ 1 8180
+ 5 30127
spec 32 8180 24210
+ 519 16450
+ 5 30130
+ 659 2792
+ 17 30132
= 30133 25
= 30132 1
+ 1 17159
+ 5 30105
= 30137 8
spec 24081 112 24082
refl 30136
law 30140
subst 30138 17159 8180 30139 30141
+ 666 8
+ 5 2655
= 30143 30144
all 30145
spec 34 519 2647
spec 30146 1 30147
spec 16994 112 30148
subst 30135 30136 30127 30142 30149
refl 30131
law 30151
subst 30134 30130 30127 30150 30152
+ 8784 1
+ 17 2514
= 30154 30155
spec 19452 519 19453
spec 30156 16450 30157
subst 30126 30131 30128 30153 30158
subst 30126 30128 30119 30129 30159
+ 3004 113
+ 8784 16486
= 30162 30154
refl 30161
law 30164
subst 30163 113 16450 29437 30165
+ 1 16486
= 30121 30167
refl 30120
law 30169
subst 30168 622 3004 29954 30170
subst 30123 30161 30124 30166 30171
subst 30123 30124 30119 30160 30172
subst 30122 30120 30119 30173 30170
+ 8180 13
+ 8198 995
= 30176 1
+ 1 3004
+ 112 30178
+ 5 8784
+ 127 30180
= 30181 1
+ 112 3004
+ 1 30183
+ 127 8784
+ 5 30185
= 30186 8
spec 20684 519 20685
refl 30184
law 30189
subst 30187 30183 30118 30188 30190
spec 16470 3004 24354
subst 30182 30184 30119 30191 30192
+ 519 13
+ 112 30194
+ 659 995
+ 127 30196
= 30197 128
= 30196 1
+ 1 622
+ 5 3130
= 30201 8
refl 30200
law 30203
subst 30202 622 3004 29954 30204
spec 16994 5 30148
subst 30199 30200 30178 30205 30206
refl 30195
law 30208
subst 30198 30194 30178 30207 30209
+ 8198 1
+ 127 2514
= 30211 30212
spec 17854 519 17855
spec 30213 13 30214
subst 30177 30195 30179 30210 30215
subst 30177 30179 30119 30193 30216
+ 8180 8
+ 8198 18
= 30219 30211
refl 30218
law 30221
subst 30220 8 13 24156 30222
+ 1 18
= 30114 30224
refl 30111
law 30226
subst 30225 17159 8180 30139 30227
subst 30117 30218 30175 30223 30228
subst 30117 30175 30119 30217 30229
subst 30117 30119 30120 30174 30230
subst 30116 113 17 29837 30231
subst 30115 622 127 29827 30232
mp 30112 30113 30233
intro 30234
mp 30110 2647 30235
intro 30236
gen 30237
mp 116 2647 30238
intro 30239
dne 30240
mp 30104 2647 30241
intro 30242
gen 30243
mp 131 2647 30244
intro 30245
dne 30246
intro 30247
intro 30248
gen 30249
gen 30250
gen 30251
gen 30252
mp 145 30099 30253
intro 30254
= 16468 17
spec 19536 8 2647
+ 519 18
= 30258 1
= 30258 13
= 1 3246
subst 30261 16486 112 2647 21680
subst 18374 112 16486 30262 18376
+ 1 2792
+ 3246 5
= 1 30265
= 30265 1
+ 21856 5
= 30268 1
+ 5 17076
spec 32 127 24210
+ 17 622
= 30272 25
spec 17020 1 17021
refl 16469
law 30275
subst 30273 128 17076 30274 30276
+ 21856 1
+ 17 1240
= 30278 30279
spec 19452 127 19453
spec 30280 1 30281
subst 30269 16469 30270 30277 30282
subst 30269 30270 30264 30271 30283
= 30265 13
spec 17020 5 17021
refl 16487
law 30287
subst 30285 16486 2792 30286 30288
subst 30267 29777 30264 30284 30289
subst 30266 16487 30264 30290 30288
+ 127 13
+ 519 995
= 30293 1
+ 5 3246
= 30295 8
refl 30167
law 30297
subst 30296 16486 2792 30286 30298
spec 16995 1 16996
spec 17615 5 30300
subst 30294 30167 30264 30299 30301
= 30258 1240
refl 16468
law 30304
subst 30303 8 13 24156 30305
subst 30259 30292 30264 30302 30306
subst 30259 30264 16487 30291 30307
subst 30260 16486 112 30263 30308
subst 30259 113 17 29837 30309
mp 30256 30257 30310
intro 30311
mp 19538 2647 30312
intro 30313
gen 30314
mp 116 2647 30315
intro 30316
dne 30317
mp 19041 2647 30318
intro 30319
gen 30320
mp 116 2647 30321
intro 30322
dne 30323
intro 30324
intro 30325
gen 30326
gen 30327
gen 30328
mp 126 30255 30329
intro 30330
= 20164 1
spec 106 0 2647
= 12045 1
subst 30334 5 1 2647 20168
mp 30332 30333 30335
intro 30336
intro 30337
gen 30338
gen 30339
mp 111 30331 30340
intro 30341
= 18629 193
spec 100 51 2647
subst 1488 193 287 26468 29585
subst 26454 287 193 30345 26452
mp 30343 30344 30346
intro 30347
gen 30348
mp 103 30342 30349
intro 30350
spec 95 1 2647
spec 3 1 2647
mp 3 30352 30353
intro 30354
gen 30355
mp 98 30351 30356
intro 30357
= 18449 1
spec 90 0 2647
mp 30359 30360 26458
intro 30361
gen 30362
mp 93 30358 30363
intro 30364
* 69 193
* 5 193
* 17 30367
= 30366 30368
imp 84 30369
all 30370
* 59 0
* 5 18459
= 30372 30373
ind 84
* 69 0
= 30376 1
* 5 0
* 17 0
= 30379 70
= 1 30378
mul0 1
law 30382
refl 18459
law 30384
subst 30381 18459 0 30383 30385
refl 30378
law 30387
subst 30380 0 18459 30386 30388
= 1 30379
mul0 5
law 30391
subst 30390 30378 0 30392 30388
subst 19223 30378 30373 30389 30393
mul0 59
law 30395
subst 30377 0 30373 30394 30396
mp 30374 30375 30397
* 503 6
= 30399 1
+ 82 69
* 503 5
+ 30402 503
= 30403 1
+ 83 69
+ 27122 503
= 30406 1
+ 59 5
* 17 30408
+ 69 17
* 112 30410
= 30411 418
* 17 6
= 1 30413
mulS 5 1
law 30415
refl 30367
law 30417
subst 30414 30367 30408 30416 30418
refl 30409
law 30420
subst 30412 30408 30367 30419 30421
= 1 30411
* 112 392
+ 27122 418
= 30424 30425
spec 16789 59 16790
spec 30426 5 30427
subst 30423 30409 30405 30428 30421
subst 30407 30409 30368 30422 30429
= 30403 26236
refl 30401
law 30432
subst 30431 82 83 2647 30433
subst 30404 30405 30368 30430 30434
mulS 69 1
law 30436
subst 30400 30401 30368 30435 30437
intro 30438
gen 30439
mp 30371 30398 30440
gen 30441
gen 30442
mp 87 30365 30443
intro 30444
* 1062 5
= 30446 1
* 1 18
* 5 1062
= 30449 1
+ 25849 64
+ 24566 24589
= 30452 1
+ 70 64
+ 148 24589
= 30455 28405
spec 66 1 2647
spec 65 5 30457
refl 30454
law 30459
subst 30456 64 59 30458 30460
+ 1 24589
= 30452 30462
spec 65 17 30457
refl 30451
law 30465
subst 30463 25849 70 30464 30466
subst 30453 30454 77 30461 30467
* 5 113
+ 24566 59
= 30469 30470
spec 73 17 24027
spec 30471 5 30472
subst 30450 30451 77 30468 30473
* 1062 1
* 1 1062
= 30475 30476
spec 66 18 2647
spec 30477 1 30478
subst 30447 30448 77 30474 30479
gen 30480
gen 30481
gen 30482
mp 81 30445 30483
intro 30484
* 17 29607
* 17 193
+ 69 30487
= 30486 30488
imp 72 30489
all 30490
* 5 18449
+ 59 30378
= 30492 30493
ind 72
* 17 20164
= 30496 1
= 69 1
+ 59 0
+ 69 0
= 30500 392
refl 30499
law 30502
subst 30501 0 30378 30393 30503
= 1 30500
add0 59
law 30506
subst 30505 30499 59 30507 30503
subst 30498 30499 30493 30504 30508
= 30496 70
refl 30492
law 30511
subst 30510 18449 1 26458 30512
subst 30497 59 30493 30509 30513
mp 30494 30495 30514
* 112 29621
= 30516 1
* 17 9
* 112 16520
= 30519 1
+ 68 17
* 112 18
+ 30522 112
= 30523 1
+ 71 17
+ 503 148
+ 30526 112
= 30527 1
+ 70 17
+ 69 30529
+ 148 112
+ 503 30531
= 30532 29105
* 112 6
= 1 30534
mulS 17 1
law 30536
refl 30487
law 30538
subst 30535 30487 30529 30537 30539
refl 30530
law 30541
subst 30533 30529 30487 30540 30542
+ 30526 1
+ 503 28405
= 30544 30545
+ 24561 5
+ 30547 1
+ 24561 8
= 30548 30549
all 30550
spec 23 69 2647
spec 30551 70 30552
spec 30546 17 30553
subst 30528 30530 30488 30543 30554
= 30523 16450
refl 30521
law 30557
subst 30556 68 71 2647 30558
subst 30524 30525 30488 30555 30559
mulS 17 8
law 30561
subst 30520 30521 30488 30560 30562
= 30516 418
addS 5 1
law 30565
refl 30486
law 30567
subst 30564 29607 9 30566 30568
subst 30517 30518 30488 30563 30569
intro 30570
gen 30571
mp 30491 30515 30572
gen 30573
gen 30574
mp 75 30485 30575
intro 30576
= 30367 27951
imp 65 30578
all 30579
= 18459 48
ind 65
= 30378 1
* 0 5
= 1 30584
spec 49 1 2647
refl 48
law 30587
subst 30585 48 0 30586 30588
subst 30583 0 48 30589 30383
mp 30581 30582 30590
= 30413 1
= 30410 1
+ 64 5
= 1 1382
spec 62 1 2647
spec 61 5 30596
refl 27951
law 30598
subst 30595 27951 30594 30597 30599
= 30410 42
refl 30408
law 30602
subst 30601 59 64 2647 30603
subst 30593 30594 27951 30600 30604
subst 30592 30408 27951 30605 30416
intro 30606
gen 30607
mp 30580 30591 30608
gen 30609
mp 67 30577 30610
intro 30611
* 6 193
+ 30367 193
= 30613 30614
imp 61 30615
all 30616
+ 18459 0
= 28544 30618
ind 61
= 28548 1
+ 30378 0
= 1 30622
add0 18459
law 30624
refl 30618
law 30626
subst 30623 30618 18459 30625 30627
subst 19223 18459 30618 30628 30386
subst 30621 0 30618 30629 28552
mp 30619 30620 30630
* 168 6
= 30632 1
+ 26675 168
= 30634 1
+ 60 6
+ 69 5
+ 30637 168
= 30638 1
+ 60 5
s 30640
+ 30637 17
s 30642
= 30643 1
+ 30408 1
s 30645
+ 30410 5
s 30647
= 30648 1
+ 30408 193
+ 30410 6
= 30651 29609
refl 30650
law 30653
subst 30652 30408 30367 30419 30654
= 1 30651
addS 30408 1
law 30657
subst 30656 30650 30646 30658 30654
subst 30649 30650 30614 30655 30659
= 30643 193
+ 30637 1
+ 392 5
= 30662 30663
+ 592 1
+ 29105 5
= 30665 30666
all 30667
spec 29 59 2647
spec 30668 1 30669
spec 30664 5 30670
refl 30641
law 30672
subst 30661 30640 30645 30671 30673
subst 30644 30646 30614 30660 30674
addS 60 5
law 30676
subst 30639 30641 30614 30675 30677
= 30634 29613
subst 30679 58 60 2647 28673
subst 30635 30636 30614 30678 30680
mulS 6 1
law 30682
subst 30633 28671 30614 30681 30683
intro 30684
gen 30685
mp 30617 30631 30686
gen 30687
mp 63 30612 30688
intro 30689
* 51 193
= 30691 193
imp 56 30692
all 30693
* 51 0
= 30695 0
ind 56
mul0 51
law 30698
mp 30696 30697 30699
* 51 6
= 30701 1
+ 55 51
+ 16823 51
= 30704 1
+ 55 0
s 30706
+ 16823 0
s 30708
= 30709 1
s 55
s 16823
= 30712 193
refl 30711
law 30714
subst 30713 55 1 2647 30715
= 30709 193
add0 55
law 30718
refl 30707
law 30720
subst 30717 30706 55 30719 30721
subst 30710 30711 193 30716 30722
addS 55 0
law 30724
subst 30705 30707 193 30723 30725
mulS 51 1
law 30727
subst 30702 30703 193 30726 30728
intro 30729
gen 30730
mp 30694 30700 30731
mp 57 30690 30732
intro 30733
= 20104 1
+ 18459 1
+ 30378 5
= 30737 1
= 30737 13
refl 30736
law 30740
subst 30739 18459 0 30383 30741
subst 30738 2 1 30353 30742
mulS 1 0
law 30744
subst 30735 30736 1 30743 30745
gen 30746
mp 54 30734 30747
intro 30748
* 0 193
= 30750 0
imp 49 30751
all 30752
= 281 0
ind 49
mp 30754 30755 19248
* 0 6
= 30757 1
+ 48 0
+ 30584 0
= 30760 1
add0 48
law 30762
subst 30761 48 0 2647 30763
mulS 0 1
law 30765
subst 30758 30759 0 30764 30766
intro 30767
gen 30768
mp 30753 30756 30769
mp 50 30749 30770
intro 30771
= 113 25
imp 30773 2555
= 128 8
imp 30775 2554
all 30776
spec 40 17 2647
spec 30777 5 30778
spec 30774 1 30779
= 135 1
= 8212 1
spec 14 5 26451
subst 30782 13 8 30783 2647
subst 30781 42 8 30784 16453
mp 36 30780 30785
intro 30786
gen 30787
gen 30788
gen 30789
mp 47 30772 30790
intro 30791
+ 17 193
= 30793 29607
imp 30794 37
imp 38 30795
all 30796
= 20164 18449
imp 30798 104
ind 38
subst 30334 18449 1 26458 2647
subst 1514 20164 1 30801 29626
intro 30802
mp 30799 30800 30803
= 28793 9
inj 25 8
law 30806
+ 112 6
= 30808 1
subst 30809 29607 9 30566 2647
= 1 30808
addS 17 1
law 30812
refl 30793
law 30814
subst 30811 30793 28793 30813 30815
subst 29656 30793 9 30810 30816
mp 30805 30807 30817
mp 36 2647 30818
intro 30819
intro 30820
gen 30821
mp 30797 30804 30822
gen 30823
gen 30824
mp 41 30792 30825
intro 30826
+ 112 18
= 30828 1
+ 1062 5
= 30830 1
+ 995 1
spec 19450 1 19454
= 30830 13
refl 19
law 30835
subst 30834 18 995 19293 30836
subst 30831 30832 31 30833 30837
= 1 30830
= 1063 18962
spec 16489 5 16490
spec 30840 1 30841
subst 30839 19 20 30842 30836
subst 30829 19 31 30838 30843
gen 30844
gen 30845
gen 30846
mp 35 30827 30847
intro 30848
+ 17 13
+ 135 17
= 1 30851
spec 16489 1 16490
spec 19451 5 30853
refl 26
law 30855
subst 30852 26 30850 30854 30856
= 30828 113
refl 20
law 30859
subst 30858 8 13 24156 30860
subst 30829 30850 26 30857 30861
subst 30831 20 26 30862 30842
gen 30863
gen 30864
gen 30865
mp 30 30849 30866
intro 30867
+ 18 193
+ 17 29607
= 30869 30870
imp 21 30871
all 30872
+ 8 0
+ 5 18449
= 30874 30875
ind 21
+ 18 0
= 30878 1
= 18 25
= 1 20164
refl 18449
law 30882
subst 30881 18449 1 26458 30883
refl 8
law 30885
subst 30880 1 18449 30884 30886
add0 8
law 30888
subst 30879 8 30875 30887 30889
mp 30876 30877 30890
+ 1062 6
= 30892 1
s 19
s 30830
= 30895 1
s 20
s 30828
= 30898 1
+ 17 9
+ 112 16520
= 30901 113
= 1 29621
subst 30903 29607 9 30566 29634
refl 30900
law 30905
subst 30902 9 29607 30904 30906
= 1 30901
addS 17 8
law 30909
subst 30908 30900 30897 30910 30906
subst 30899 30900 30870 30907 30911
= 30895 193
refl 30894
law 30914
subst 30913 19 20 2647 30915
subst 30896 30897 30870 30912 30916
addS 18 1
law 30918
subst 30893 30894 30870 30917 30919
intro 30920
gen 30921
mp 30873 30891 30922
gen 30923
gen 30924
mp 24 30868 30925
intro 30926
= 29607 26422
imp 14 30928
all 30929
= 18449 2
ind 14
+ 0 5
= 1 30933
refl 2
law 30935
subst 30934 2 1 30353 30936
subst 30332 1 2 30937 26458
mp 30931 30932 30938
= 16520 1
s 13
= 1 26425
spec 11 1 2647
spec 10 5 30943
subst 30942 26422 30941 30944 26470
= 16520 193
refl 9
law 30947
subst 30946 8 13 2647 30948
subst 30940 30941 26422 30945 30949
subst 29622 9 26422 30950 30566
intro 30951
gen 30952
mp 30930 30939 30953
gen 30954
mp 16 30927 30955
intro 30956
+ 6 193
s 29607
= 30958 30959
imp 10 30960
all 30961
+ 193 0
= 30963 26455
ind 10
+ 6 0
= 30966 1
subst 29563 1 18449 30884 29585
add0 193
law 30969
subst 30967 193 26455 30968 30970
mp 30964 30965 30971
+ 168 6
= 30973 1
s 7
s 26428
= 30976 1
s 9
s 16520
= 30979 193
refl 30978
law 30981
subst 30980 9 29607 30904 30982
= 30976 193
refl 30975
law 30985
subst 30984 7 9 2647 30986
subst 30977 30978 30959 30983 30987
addS 6 1
law 30989
subst 30974 30975 30959 30988 30990
intro 30991
gen 30992
mp 30962 30972 30993
gen 30994
mp 12 30957 30995
intro 30996
+ 0 193
= 30998 193
imp 3 30999
all 31000
= 19241 0
ind 3
mp 31002 31003 19243
+ 0 6
= 31005 1
s 2
s 30933
= 31008 193
refl 31007
law 31010
subst 31009 2 1 2647 31011
addS 0 1
law 31013
subst 31006 31007 193 31012 31014
intro 31015
gen 31016
mp 31001 31004 31017
mp 4 30997 31018"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 16
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 15
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 4
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 2
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 4
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 4
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 1
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 2
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 1
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 4
theorem result15 : part15.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part15.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 16 result1
    (link Peanis.Theory.pa target part1.rest 15 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 2 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 4 result10
    (link Peanis.Theory.pa target part10.rest 4 result11
    (link Peanis.Theory.pa target part11.rest 1 result12
    (link Peanis.Theory.pa target part12.rest 2 result13
    (link Peanis.Theory.pa target part13.rest 1 result14
    (link Peanis.Theory.pa target part14.rest 4 result15 bodyOk))))))))))))))))
theorem exportedNegative :
    (Peanis.negative target).denote Peanis.emptyEnv :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (Peanis.translate target).denote Peanis.emptyEnv :=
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
