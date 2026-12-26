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
v n2
s 14
s 6
* 16 14
+ 17 6
* 15 18
= 13 19
imp 20 8
imp 11 21
imp 22 8
= 12 19
imp 23 24
all 25
all 26
all 27
s 16
+ 17 29
* 15 30
= 13 31
imp 32 8
imp 11 33
imp 34 8
= 12 31
imp 35 36
all 37
all 38
all 39
v n4
s 41
+ 42 2
v n3
= 43 44
imp 45 8
all 46
imp 47 8
s 44
* 16 44
+ 50 6
* 49 51
= 12 52
* 6 2
= 54 19
+ 15 2
= 56 0
imp 57 8
all 58
imp 59 8
imp 55 60
imp 53 61
imp 48 62
all 63
all 64
all 65
all 66
+ 50 29
* 49 68
= 12 69
= 54 31
imp 71 60
imp 70 72
imp 48 73
all 74
all 75
all 76
all 77
* 16 0
+ 79 6
* 1 80
= 54 81
+ 5 2
= 83 0
imp 84 8
all 85
imp 86 8
imp 82 87
all 88
all 89
+ 79 29
* 1 91
= 54 92
imp 93 87
all 94
all 95
imp 24 72
all 97
all 98
all 99
s 15
* 16 15
+ 102 6
* 101 103
= 54 104
imp 105 60
imp 36 106
all 107
all 108
all 109
= 0 2
imp 111 8
imp 71 112
imp 53 113
all 114
all 115
all 116
all 117
imp 118 8
imp 110 119
imp 120 8
imp 121 8
imp 100 122
imp 123 8
imp 124 8
imp 96 125
imp 126 8
imp 127 8
imp 90 128
imp 129 8
imp 130 8
imp 78 131
imp 132 8
imp 133 8
imp 67 134
imp 135 8
imp 136 8
imp 40 137
imp 138 8
imp 139 8
imp 28 140
imp 141 8"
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
= 8 5
bot
imp 82 83
all 84
imp 85 83
all 86
= 2 5
imp 88 83
all 89
imp 90 83
all 91
= 8 6
imp 93 83
all 94
imp 95 83
all 96
= 5 1
= 25 5
imp 99 83
all 100
imp 101 83
imp 98 102
all 103
all 104
v n3
+ 106 1
= 107 17
imp 108 83
all 109
imp 110 83
= 107 5
imp 112 83
all 113
imp 114 83
imp 102 115
imp 111 116
all 117
all 118
all 119
v n4
+ 121 1
= 122 106
imp 123 83
all 124
imp 125 83
+ 121 17
+ 127 1
+ 106 5
= 128 129
imp 130 83
all 131
imp 132 83
imp 102 133
imp 126 134
all 135
all 136
all 137
all 138
* 121 17
+ 140 1
* 106 5
= 141 142
imp 143 83
all 144
imp 145 83
imp 102 146
imp 126 147
all 148
all 149
all 150
all 151
s 17
+ 153 1
= 154 6
imp 155 83
all 156
imp 157 83
imp 102 158
all 159
all 160
= 7 5
imp 162 83
all 163
imp 164 83
imp 165 83
all 166
= 154 5
imp 168 83
all 169
imp 170 83
imp 98 83
imp 171 172
all 173
all 174
= 1 0
imp 176 83
s 1
= 5 178
imp 179 83
all 180
imp 181 83
imp 177 182
all 183
imp 102 83
= 8 17
imp 186 83
all 187
imp 188 83
imp 185 189
all 190
all 191
imp 172 171
imp 102 193
all 194
all 195
imp 189 98
imp 102 197
all 198
all 199
s 51
* 201 1
s 201
* 203 5
+ 204 201
* 6 205
= 202 206
imp 207 83
all 208
imp 209 83
all 210
+ 51 1
= 212 5
imp 213 83
all 214
imp 215 83
imp 216 182
all 217
= 7 17
imp 219 83
all 220
imp 221 83
imp 185 222
all 223
all 224
s 121
+ 226 1
v n5
s 228
= 227 229
imp 230 83
all 231
imp 232 83
* 226 5
+ 234 106
= 235 228
* 226 1
+ 237 17
= 238 228
imp 239 189
imp 236 240
imp 233 241
all 242
all 243
all 244
all 245
all 246
all 247
s 106
+ 249 1
= 250 228
imp 251 83
all 252
imp 253 83
* 121 106
+ 255 17
= 256 228
imp 257 83
imp 254 258
imp 259 83
= 7 228
imp 261 83
all 262
imp 263 83
* 121 5
+ 265 1
= 266 228
imp 267 83
imp 264 268
imp 269 83
= 106 5
= 17 1
imp 272 83
imp 271 273
imp 274 83
imp 270 275
imp 260 276
all 277
all 278
all 279
all 280
all 281
all 282
= 212 6
imp 284 83
all 285
imp 286 83
all 287
= 7 201
imp 289 83
all 290
imp 291 83
* 201 5
+ 293 1
* 203 17
+ 295 201
* 153 296
= 294 297
imp 298 83
imp 292 299
imp 300 83
= 293 297
imp 301 302
all 303
all 304
all 305
s 203
+ 204 307
* 6 308
= 202 309
imp 310 83
all 311
imp 312 83
all 313
+ 295 307
* 153 315
= 294 316
imp 317 83
imp 292 318
imp 319 83
= 293 316
imp 320 321
all 322
all 323
all 324
s 142
+ 326 1
= 327 69
imp 328 83
all 329
imp 330 83
= 250 17
imp 332 83
all 333
imp 334 83
imp 331 335
all 336
all 337
all 338
= 227 106
imp 340 83
all 341
imp 342 83
* 203 106
+ 344 201
* 249 345
= 293 346
= 202 297
imp 348 171
imp 347 349
imp 343 350
all 351
all 352
all 353
all 354
+ 344 307
* 249 356
= 293 357
= 202 316
imp 359 171
imp 358 360
imp 343 361
all 362
all 363
all 364
all 365
imp 207 216
all 367
all 368
imp 310 216
all 370
all 371
imp 302 360
all 373
all 374
all 375
s 153
* 203 153
+ 378 201
* 377 379
= 202 380
imp 381 171
imp 321 382
all 383
all 384
all 385
imp 359 172
imp 347 387
all 388
all 389
all 390
all 391
imp 392 83
imp 386 393
imp 394 83
imp 395 83
imp 376 396
imp 397 83
imp 398 83
imp 372 399
imp 400 83
imp 401 83
imp 369 402
imp 403 83
imp 404 83
imp 366 405
imp 406 83
imp 407 83
imp 355 408
imp 409 83
imp 410 83
imp 325 411
imp 412 83
hyp
mp 306 414 414
mp 325 414 414
mp 355 414 414
mp 366 414 414
mp 369 414 414
mp 372 414 414
mp 376 414 414
mp 386 414 414
mp 392 422 414
intro 423
mp 395 421 424
intro 425
mp 398 420 426
intro 427
mp 401 419 428
intro 429
mp 404 418 430
intro 431
mp 407 417 432
intro 433
mp 410 416 434
intro 435
mp 413 415 436
intro 437
intro 438
imp 126 83
= 106 153
imp 441 83
= 1 5
spec 174 1 414
spec 173 5 444
s 249
* 203 249
+ 447 201
* 446 448
= 202 449
imp 450 83
all 451
spec 210 153 414
= 154 106
imp 454 83
all 455
imp 456 83
= 8 106
imp 458 83
all 459
imp 460 83
= 250 5
imp 462 83
all 463
imp 464 83
imp 102 465
imp 335 466
= 227 17
imp 468 83
all 469
imp 470 83
= 227 5
imp 472 83
all 473
imp 474 83
imp 102 475
imp 471 476
all 477
spec 119 6 414
spec 478 1 479
spec 467 17 480
* 201 17
* 203 121
+ 483 307
* 226 484
= 482 485
s 226
* 203 226
+ 488 201
* 487 489
= 202 490
imp 491 465
imp 486 492
* 203 228
+ 494 307
* 229 495
= 293 496
s 229
* 203 229
+ 499 201
* 498 500
= 202 501
imp 502 171
imp 497 503
all 504
spec 385 106 414
spec 505 5 506
spec 493 1 507
mp 358 508 414
mp 450 509 414
mp 171 481 510
= 7 106
imp 512 83
all 513
imp 514 83
= 25 153
imp 516 83
all 517
imp 518 83
imp 171 102
imp 519 520
spec 119 1 414
spec 118 178 522
spec 521 17 523
spec 96 1 414
mp 96 524 525
+ 483 201
* 226 527
= 482 528
+ 487 1
= 530 228
imp 531 83
all 532
imp 533 83
+ 498 1
v n6
= 535 536
imp 537 83
all 538
imp 539 83
= 293 490
+ 494 201
* 229 542
= 202 543
imp 544 171
imp 541 545
imp 540 546
s 536
s 548
+ 549 1
v n7
= 550 551
imp 552 83
all 553
imp 554 83
= 293 501
* 203 536
+ 557 201
* 548 558
= 202 559
imp 560 171
imp 556 561
imp 555 562
all 563
s 551
s 565
+ 566 1
= 567 106
imp 568 83
all 569
imp 570 83
* 203 548
+ 572 201
* 549 573
= 293 574
imp 575 349
imp 571 576
all 577
all 578
spec 354 249 414
spec 579 121 580
spec 564 1 581
spec 547 17 582
= 249 121
imp 584 83
= 227 228
imp 586 83
all 587
imp 588 83
+ 229 1
= 590 5
imp 591 83
all 592
imp 593 83
= 226 1
imp 595 83
= 535 5
imp 597 83
all 598
imp 599 83
imp 596 600
imp 594 601
spec 195 249 414
spec 602 121 603
+ 228 1
= 605 121
imp 606 83
all 607
imp 608 83
imp 609 83
+ 536 1
= 611 5
imp 612 83
all 613
imp 614 83
imp 615 83
= 7 536
imp 617 83
all 618
imp 619 83
imp 616 620
spec 224 121 414
spec 621 106 622
mp 610 623 414
mp 589 604 624
= 121 249
= 1 226
refl 249
law 628
subst 627 249 121 414 629
mp 626 414 630
intro 631
mp 585 625 632
mp 534 583 633
mp 450 634 414
mp 529 635 414
mp 515 526 636
mp 461 511 637
mp 457 414 638
intro 639
gen 640
mp 452 453 641
intro 642
dne 643
mp 222 445 644
= 1 17
refl 5
law 647
subst 646 5 1 414 648
mp 443 645 649
intro 650
mp 172 414 651
intro 652
= 293 380
imp 450 171
imp 358 655
= 293 485
imp 491 171
imp 657 658
all 659
spec 385 17 414
spec 660 1 661
spec 656 5 662
mp 359 663 414
* 203 1
+ 665 201
* 178 666
= 482 667
subst 668 106 153 414 414
mp 654 664 669
mp 222 445 670
mp 443 671 649
intro 672
mp 172 414 673
intro 674
mp 442 653 675
intro 676
dne 677
mp 172 414 678
intro 679
= 106 17
imp 681 83
imp 465 273
spec 174 5 414
spec 683 1 684
= 202 346
imp 686 83
all 687
spec 210 17 414
= 590 17
imp 690 83
all 691
imp 692 83
imp 102 594
imp 693 694
all 695
spec 119 153 414
spec 696 1 697
spec 477 5 698
= 590 121
imp 700 83
all 701
imp 702 83
+ 548 1
= 704 228
imp 705 83
all 706
imp 707 83
* 201 106
= 709 543
= 202 528
imp 711 475
imp 710 712
imp 708 713
+ 565 1
= 715 536
imp 716 83
all 717
imp 718 83
= 293 559
imp 720 545
imp 719 721
all 722
v n8
s 724
+ 725 1
= 726 106
imp 727 83
all 728
imp 729 83
* 203 551
+ 731 201
* 565 732
= 293 733
imp 734 349
imp 730 735
all 736
all 737
spec 354 121 414
spec 738 106 739
spec 723 17 740
spec 714 1 741
= 121 106
imp 743 83
= 228 1
imp 745 83
= 704 5
imp 747 83
all 748
imp 749 83
imp 746 750
imp 615 751
spec 195 121 414
spec 752 106 753
mp 609 754 414
mp 744 755 414
mp 703 742 756
mp 529 757 414
mp 686 758 414
mp 465 699 759
spec 521 5 523
mp 96 761 525
= 293 528
= 202 485
imp 764 171
imp 763 765
= 293 543
= 202 496
imp 768 171
imp 767 769
all 770
spec 375 106 414
spec 771 1 772
spec 766 5 773
mp 686 774 414
mp 358 775 414
mp 222 762 776
mp 189 760 777
mp 335 414 778
intro 779
gen 780
mp 688 689 781
intro 782
dne 783
mp 171 685 784
mp 172 414 785
intro 786
= 202 357
imp 764 465
imp 529 789
spec 771 5 772
spec 790 1 791
mp 347 792 414
+ 665 307
* 178 794
= 293 795
= 1 121
refl 106
law 798
subst 797 106 17 414 799
subst 796 17 106 800 414
mp 788 793 801
mp 171 685 802
mp 172 414 803
intro 804
mp 682 787 805
intro 806
dne 807
mp 172 414 808
intro 809
mp 440 680 810
intro 811
dne 812
intro 813
intro 814
gen 815
gen 816
gen 817
gen 818
mp 392 439 819
intro 820
* 17 201
s 822
+ 823 1
* 5 201
= 824 825
imp 826 83
all 827
imp 828 83
s 265
+ 830 1
= 831 69
imp 832 83
all 833
imp 834 83
imp 835 471
all 836
spec 338 5 414
spec 837 1 838
spec 336 201 839
= 7 822
imp 841 83
all 842
imp 843 83
= 482 1
+ 5 5
= 1 822
= 822 1
+ 51 51
* 5 849
* 17 849
= 851 1
* 5 51
+ 853 853
* 17 51
+ 855 855
= 856 1
+ 5 853
+ 17 855
= 859 25
spec 53 5 414
refl 858
law 862
subst 860 853 5 861 863
+ 1 855
= 856 865
refl 854
law 867
subst 866 853 5 861 868
subst 857 858 846 864 869
* 17 212
+ 855 70
= 871 872
* 106 8
* 106 1
+ 142 875
= 874 876
all 877
spec 74 5 414
spec 878 51 879
spec 873 51 880
subst 852 854 846 870 881
= 822 70
= 1 849
= 849 1
+ 51 0
s 886
= 887 178
add0 51
law 889
refl 887
law 891
subst 888 886 51 890 892
addS 51 0
law 894
subst 885 887 201 893 895
refl 849
law 897
subst 884 849 201 896 898
refl 825
law 900
subst 883 201 849 899 901
subst 848 850 846 882 902
subst 847 825 846 903 901
* 849 5
* 849 17
= 906 1
* 51 5
+ 908 908
* 51 17
+ 910 910
= 911 1
+ 5 908
+ 17 910
= 914 25
spec 56 5 414
refl 913
law 917
subst 915 908 5 916 918
+ 1 910
= 911 920
refl 909
law 922
subst 921 908 5 916 923
subst 912 913 846 919 924
* 849 1
+ 55 55
= 926 927
+ 51 5
* 929 1
+ 55 59
= 930 931
all 932
spec 80 51 414
spec 933 51 934
spec 928 5 935
subst 907 909 846 925 936
* 1 17
= 482 938
refl 293
law 940
subst 939 201 849 899 941
subst 845 905 846 937 942
subst 845 846 825 904 943
s 709
+ 945 1
= 946 5
imp 947 83
all 948
imp 949 83
* 1 201
= 293 1
+ 1 1
= 1 825
= 825 1
* 1 849
= 850 1
+ 52 52
= 854 1
+ 1 52
= 858 8
spec 53 1 414
refl 960
law 963
subst 961 52 1 962 964
+ 1 853
= 854 966
refl 958
law 968
subst 967 52 1 962 969
subst 959 960 953 965 970
* 5 212
+ 853 59
= 972 973
spec 74 1 414
spec 73 51 975
spec 974 51 976
subst 957 958 953 971 977
= 825 59
refl 951
law 980
subst 979 201 849 899 981
subst 955 956 953 978 982
subst 954 951 953 983 981
= 905 1
= 909 1
+ 1 55
= 913 8
spec 56 1 414
refl 987
law 990
subst 988 55 1 989 991
+ 1 908
= 909 993
refl 927
law 995
subst 994 55 1 989 996
subst 986 987 953 992 997
spec 928 1 935
subst 985 927 953 998 999
= 293 64
refl 202
law 1002
subst 1001 201 849 899 1003
subst 952 926 953 1000 1004
subst 952 953 951 984 1005
= 7 482
imp 1007 83
all 1008
imp 1009 83
= 1 482
subst 1011 293 316 414 941
s 485
+ 1013 1
= 1014 5
imp 1015 83
all 1016
imp 1017 83
= 1 293
subst 1019 202 380 414 1003
s 316
* 307 17
s 307
+ 1022 1023
+ 1021 1024
= 1025 380
s 357
+ 1027 1
= 1028 449
imp 1029 83
spec 1030 1024 414
* 307 106
+ 1032 1023
+ 1027 1033
= 1034 1
* 17 17
+ 1036 1036
+ 1036 1037
+ 17 1038
+ 17 1039
+ 17 1040
+ 17 1041
+ 17 1042
+ 17 1043
+ 17 1044
+ 17 1045
+ 17 1046
+ 17 1047
+ 17 1048
+ 51 1049
+ 51 1050
+ 51 1051
+ 51 1052
+ 51 1053
+ 51 1054
+ 51 1055
+ 51 1056
+ 51 1057
+ 51 1058
= 1 449
= 449 1
+ 51 17
+ 51 1062
+ 17 17
+ 17 1064
+ 51 1065
+ 51 1066
+ 51 1067
+ 51 1068
+ 51 1069
* 1063 1070
+ 51 106
+ 51 1072
+ 106 106
+ 106 1074
+ 51 1075
+ 51 1076
+ 51 1077
+ 51 1078
+ 51 1079
* 1073 1080
= 1081 1
+ 51 1046
+ 51 1083
+ 51 1084
+ 51 1085
+ 51 1086
+ 1070 1087
* 106 106
+ 1089 1089
+ 1089 1090
+ 106 1091
+ 106 1092
+ 106 1093
+ 106 1094
+ 106 1095
+ 106 1096
+ 106 1097
+ 106 1098
+ 51 1099
+ 51 1100
+ 51 1101
+ 51 1102
+ 51 1103
+ 1080 1104
= 1105 1
+ 1069 1087
+ 51 1107
+ 1079 1104
+ 51 1109
= 1110 212
= 1109 1
+ 1068 1087
+ 51 1113
+ 1078 1104
+ 51 1115
= 1116 212
= 1115 1
+ 1067 1087
+ 51 1119
+ 1077 1104
+ 51 1121
= 1122 212
= 1121 1
+ 1066 1087
+ 51 1125
+ 1076 1104
+ 51 1127
= 1128 212
= 1127 1
+ 1065 1087
+ 51 1131
+ 1075 1104
+ 51 1133
= 1134 212
= 1133 1
+ 51 1048
+ 51 1137
+ 51 1138
+ 51 1139
+ 51 1140
+ 17 1141
+ 106 1099
+ 106 1143
+ 51 1144
+ 51 1145
+ 51 1146
+ 51 1147
+ 51 1148
+ 106 1149
= 1150 1
+ 17 1140
+ 51 1152
+ 106 1148
+ 51 1154
= 1155 212
= 1154 1
+ 17 1139
+ 51 1158
+ 106 1147
+ 51 1160
= 1161 212
= 1160 1
+ 17 1138
+ 51 1164
+ 106 1146
+ 51 1166
= 1167 212
= 1166 1
+ 17 1137
+ 51 1170
+ 106 1145
+ 51 1172
= 1173 212
+ 106 212
+ 51 107
= 1175 1176
+ 121 8
+ 5 122
= 1178 1179
all 1180
spec 34 17 414
spec 1181 51 1182
spec 1177 1048 1183
refl 1171
law 1185
subst 1174 1170 1050 1184 1186
spec 1177 1137 1183
subst 1169 1171 1051 1187 1188
refl 1165
law 1190
subst 1168 1164 1051 1189 1191
spec 1177 1138 1183
subst 1163 1165 1052 1192 1193
refl 1159
law 1195
subst 1162 1158 1052 1194 1196
spec 1177 1139 1183
subst 1157 1159 1053 1197 1198
refl 1153
law 1200
subst 1156 1152 1053 1199 1201
spec 1177 1140 1183
subst 1151 1153 1054 1202 1203
+ 1064 1087
+ 17 1205
+ 1074 1104
+ 106 1207
= 1208 107
= 1207 1
+ 51 1047
+ 51 1211
+ 51 1212
+ 51 1213
+ 51 1214
+ 17 1215
+ 51 1143
+ 51 1217
+ 51 1218
+ 51 1219
+ 51 1220
+ 106 1221
= 1222 1
+ 17 1214
+ 51 1224
+ 106 1220
+ 51 1226
= 1227 212
= 1226 1
+ 17 1213
+ 51 1230
+ 106 1219
+ 51 1232
= 1233 212
= 1232 1
+ 17 1212
+ 51 1236
+ 106 1218
+ 51 1238
= 1239 212
= 1238 1
+ 17 1211
+ 51 1242
+ 106 1217
+ 51 1244
= 1245 212
spec 1177 1047 1183
refl 1243
law 1248
subst 1246 1242 1137 1247 1249
spec 1177 1211 1183
subst 1241 1243 1138 1250 1251
refl 1237
law 1253
subst 1240 1236 1138 1252 1254
spec 1177 1212 1183
subst 1235 1237 1139 1255 1256
refl 1231
law 1258
subst 1234 1230 1139 1257 1259
spec 1177 1213 1183
subst 1229 1231 1140 1260 1261
refl 1225
law 1263
subst 1228 1224 1140 1262 1264
spec 1177 1214 1183
subst 1223 1225 1141 1265 1266
+ 17 1087
+ 17 1268
+ 106 1104
+ 106 1270
= 1271 107
= 1270 1
+ 17 1086
+ 51 1274
+ 106 1103
+ 51 1276
= 1277 212
= 1276 1
+ 17 1085
+ 51 1280
+ 106 1102
+ 51 1282
= 1283 212
= 1282 1
+ 17 1084
+ 51 1286
+ 106 1101
+ 51 1288
= 1289 212
= 1288 1
+ 17 1083
+ 51 1292
+ 106 1100
+ 51 1294
= 1295 212
spec 1177 1046 1183
refl 1293
law 1298
subst 1296 1292 1211 1297 1299
spec 1177 1083 1183
subst 1291 1293 1212 1300 1301
refl 1287
law 1303
subst 1290 1286 1212 1302 1304
spec 1177 1084 1183
subst 1285 1287 1213 1305 1306
refl 1281
law 1308
subst 1284 1280 1213 1307 1309
spec 1177 1085 1183
subst 1279 1281 1214 1310 1311
refl 1275
law 1313
subst 1278 1274 1214 1312 1314
spec 1177 1086 1183
subst 1273 1275 1215 1315 1316
refl 1269
law 1318
subst 1272 1268 1215 1317 1319
+ 1074 1
+ 106 107
= 1321 1322
+ 121 5
+ 1324 1
= 1325 1178
all 1326
spec 23 17 414
spec 1327 17 1328
spec 1323 1087 1329
subst 1210 1269 1216 1320 1330
subst 1210 1216 1141 1267 1331
refl 1206
law 1333
subst 1209 1205 1141 1332 1334
+ 1075 1
+ 106 1321
= 1336 1337
spec 1327 1064 1328
spec 1338 1087 1339
subst 1136 1206 1142 1335 1340
subst 1136 1142 1054 1204 1341
refl 1132
law 1343
subst 1135 1131 1054 1342 1344
+ 1076 1
+ 51 1336
= 1346 1347
+ 929 1
+ 51 8
= 1349 1350
all 1351
spec 23 51 414
spec 1352 1065 1353
spec 1348 1087 1354
subst 1130 1132 1055 1345 1355
refl 1126
law 1357
subst 1129 1125 1055 1356 1358
+ 1077 1
+ 51 1346
= 1360 1361
spec 1352 1066 1353
spec 1362 1087 1363
subst 1124 1126 1056 1359 1364
refl 1120
law 1366
subst 1123 1119 1056 1365 1367
+ 1078 1
+ 51 1360
= 1369 1370
spec 1352 1067 1353
spec 1371 1087 1372
subst 1118 1120 1057 1368 1373
refl 1114
law 1375
subst 1117 1113 1057 1374 1376
+ 1079 1
+ 51 1369
= 1378 1379
spec 1352 1068 1353
spec 1380 1087 1381
subst 1112 1114 1058 1377 1382
refl 1108
law 1384
subst 1111 1107 1058 1383 1385
+ 1080 1
+ 51 1378
= 1387 1388
spec 1352 1069 1353
spec 1389 1087 1390
subst 1106 1108 1059 1386 1391
* 51 1070
* 1062 1070
+ 1393 1394
* 51 1080
* 1072 1080
+ 1396 1397
= 1398 1
+ 1070 1394
+ 1080 1397
= 1401 1387
= 1397 1
+ 1070 1043
+ 1080 1096
= 1405 1
+ 1069 1043
+ 51 1407
+ 1079 1096
+ 51 1409
= 1410 212
= 1409 1
+ 1068 1043
+ 51 1413
+ 1078 1096
+ 51 1415
= 1416 212
= 1415 1
+ 1067 1043
+ 51 1419
+ 1077 1096
+ 51 1421
= 1422 212
= 1421 1
+ 1066 1043
+ 51 1425
+ 1076 1096
+ 51 1427
= 1428 212
= 1427 1
+ 1065 1043
+ 51 1431
+ 1075 1096
+ 51 1433
= 1434 212
= 1433 1
+ 1064 1043
+ 17 1437
+ 1074 1096
+ 106 1439
= 1440 107
spec 1323 1043 1329
refl 1438
law 1443
subst 1441 1437 1045 1442 1444
spec 1338 1043 1339
subst 1436 1438 1046 1445 1446
refl 1432
law 1448
subst 1435 1431 1046 1447 1449
spec 1348 1043 1354
subst 1430 1432 1083 1450 1451
refl 1426
law 1453
subst 1429 1425 1083 1452 1454
spec 1362 1043 1363
subst 1424 1426 1084 1455 1456
refl 1420
law 1458
subst 1423 1419 1084 1457 1459
spec 1371 1043 1372
subst 1418 1420 1085 1460 1461
refl 1414
law 1463
subst 1417 1413 1085 1462 1464
spec 1380 1043 1381
subst 1412 1414 1086 1465 1466
refl 1408
law 1468
subst 1411 1407 1086 1467 1469
spec 1389 1043 1390
subst 1406 1408 1087 1470 1471
* 17 1070
+ 1393 1473
* 106 1080
+ 1396 1475
= 1476 1
+ 1070 1473
+ 1080 1475
= 1479 1387
= 1475 1
* 17 1069
+ 855 1482
* 106 51
* 106 1079
+ 1484 1485
= 1486 1
+ 17 1482
+ 106 1485
= 1489 107
= 1485 1
* 17 1068
+ 855 1492
* 106 1078
+ 1484 1494
= 1495 1
+ 17 1492
+ 106 1494
= 1498 107
= 1494 1
* 17 1067
+ 855 1501
* 106 1077
+ 1484 1503
= 1504 1
+ 17 1501
+ 106 1503
= 1507 107
= 1503 1
* 17 1066
+ 855 1510
* 106 1076
+ 1484 1512
= 1513 1
+ 17 1510
+ 106 1512
= 1516 107
= 1512 1
* 17 1065
+ 855 1519
* 106 1075
+ 1484 1521
= 1522 1
+ 17 1519
+ 106 1521
= 1525 107
= 1521 1
* 17 1064
+ 1036 1528
* 106 1074
+ 1089 1530
+ 1089 1
= 1531 1532
* 106 107
+ 1089 875
= 1534 1535
* 121 8
* 121 1
+ 265 1538
= 1537 1539
all 1540
spec 74 17 414
spec 1541 17 1542
spec 1536 17 1543
refl 1529
law 1545
subst 1533 1528 1037 1544 1546
spec 1536 1064 1543
subst 1527 1529 1038 1547 1548
refl 1524
law 1550
subst 1526 1519 1038 1549 1551
+ 1 1521
= 1522 1553
spec 53 17 414
refl 1520
law 1556
subst 1554 855 17 1555 1557
subst 1523 1524 1039 1552 1558
* 106 212
+ 1484 875
= 1560 1561
spec 1541 51 1542
spec 1562 1065 1563
subst 1518 1520 1039 1559 1564
refl 1515
law 1566
subst 1517 1510 1039 1565 1567
+ 1 1512
= 1513 1569
refl 1511
law 1571
subst 1570 855 17 1555 1572
subst 1514 1515 1040 1568 1573
spec 1562 1066 1563
subst 1509 1511 1040 1574 1575
refl 1506
law 1577
subst 1508 1501 1040 1576 1578
+ 1 1503
= 1504 1580
refl 1502
law 1582
subst 1581 855 17 1555 1583
subst 1505 1506 1041 1579 1584
spec 1562 1067 1563
subst 1500 1502 1041 1585 1586
refl 1497
law 1588
subst 1499 1492 1041 1587 1589
+ 1 1494
= 1495 1591
refl 1493
law 1593
subst 1592 855 17 1555 1594
subst 1496 1497 1042 1590 1595
spec 1562 1068 1563
subst 1491 1493 1042 1596 1597
refl 1488
law 1599
subst 1490 1482 1042 1598 1600
+ 1 1485
= 1486 1602
refl 1483
law 1604
subst 1603 855 17 1555 1605
subst 1487 1488 1043 1601 1606
spec 1562 1069 1563
subst 1481 1483 1043 1607 1608
refl 1478
law 1610
subst 1480 1473 1043 1609 1611
+ 1 1475
= 1476 1613
= 1396 1
* 51 51
* 51 1069
+ 1616 1617
* 51 1079
+ 1616 1619
= 1620 1
+ 51 1617
+ 51 1619
= 1623 212
= 1619 1
* 51 1068
+ 1616 1626
* 51 1078
+ 1616 1628
= 1629 1
+ 51 1626
+ 51 1628
= 1632 212
= 1628 1
* 51 1067
+ 1616 1635
* 51 1077
+ 1616 1637
= 1638 1
+ 51 1635
+ 51 1637
= 1641 212
= 1637 1
* 51 1066
+ 1616 1644
* 51 1076
+ 1616 1646
= 1647 1
+ 51 1644
+ 51 1646
= 1650 212
= 1646 1
* 51 1065
+ 1616 1653
* 51 1075
+ 1616 1655
= 1656 1
+ 51 1653
+ 51 1655
= 1659 212
= 1655 1
* 51 1064
+ 910 1662
* 51 106
* 51 1074
+ 1664 1665
= 1666 1
+ 17 1662
+ 106 1665
= 1669 107
= 1665 1
+ 1664 1664
= 1672 1
+ 106 1664
= 1674 107
spec 56 17 414
refl 914
law 1677
subst 1675 910 17 1676 1678
+ 1 1664
= 1672 1680
refl 911
law 1682
subst 1681 910 17 1676 1683
subst 1673 914 1064 1679 1684
* 51 107
+ 1664 55
= 1686 1687
* 51 8
+ 908 55
= 1689 1690
all 1691
spec 74 51 414
spec 1692 17 1693
spec 1688 17 1694
subst 1671 911 1064 1685 1695
refl 1668
law 1697
subst 1670 1662 1064 1696 1698
+ 1 1665
= 1666 1700
refl 1663
law 1702
subst 1701 910 17 1676 1703
subst 1667 1668 1065 1699 1704
spec 1688 1064 1694
subst 1661 1663 1065 1705 1706
refl 1658
law 1708
subst 1660 1653 1065 1707 1709
+ 1 1655
= 1656 1711
spec 56 51 414
refl 1654
law 1714
subst 1712 1616 51 1713 1715
subst 1657 1658 1066 1710 1716
* 51 212
+ 1616 55
= 1718 1719
spec 1692 51 1693
spec 1720 1065 1721
subst 1652 1654 1066 1717 1722
refl 1649
law 1724
subst 1651 1644 1066 1723 1725
+ 1 1646
= 1647 1727
refl 1645
law 1729
subst 1728 1616 51 1713 1730
subst 1648 1649 1067 1726 1731
spec 1720 1066 1721
subst 1643 1645 1067 1732 1733
refl 1640
law 1735
subst 1642 1635 1067 1734 1736
+ 1 1637
= 1638 1738
refl 1636
law 1740
subst 1739 1616 51 1713 1741
subst 1639 1640 1068 1737 1742
spec 1720 1067 1721
subst 1634 1636 1068 1743 1744
refl 1631
law 1746
subst 1633 1626 1068 1745 1747
+ 1 1628
= 1629 1749
refl 1627
law 1751
subst 1750 1616 51 1713 1752
subst 1630 1631 1069 1748 1753
spec 1720 1068 1721
subst 1625 1627 1069 1754 1755
refl 1622
law 1757
subst 1624 1617 1069 1756 1758
+ 1 1619
= 1620 1760
refl 1618
law 1762
subst 1761 1616 51 1713 1763
subst 1621 1622 1070 1759 1764
spec 1720 1069 1721
subst 1615 1618 1070 1765 1766
refl 1474
law 1768
subst 1614 1393 1070 1767 1769
subst 1477 1478 1404 1612 1770
* 1072 1
+ 55 875
= 1772 1773
spec 933 17 934
spec 1774 1070 1775
subst 1403 1474 1404 1771 1776
subst 1403 1404 1087 1472 1777
refl 1400
law 1779
subst 1402 1394 1087 1778 1780
+ 1 1397
= 1398 1782
refl 1395
law 1784
subst 1783 1393 1070 1767 1785
subst 1399 1400 1088 1781 1786
* 1073 1
+ 55 1772
= 1788 1789
spec 933 1062 934
spec 1790 1070 1791
subst 1082 1395 1088 1787 1792
subst 1082 1088 1059 1392 1793
* 1063 379
* 1073 448
= 1796 1788
= 448 1
+ 1068 849
+ 1078 849
= 1800 1
+ 1067 849
+ 51 1802
+ 1077 849
+ 51 1804
= 1805 212
= 1804 1
+ 1066 849
+ 51 1808
+ 1076 849
+ 51 1810
= 1811 212
= 1810 1
+ 1065 849
+ 51 1814
+ 1075 849
+ 51 1816
= 1817 212
= 1816 1
+ 51 1064
+ 51 1820
+ 17 1821
+ 51 1074
+ 51 1823
+ 106 1824
= 1825 1
+ 17 1820
+ 51 1827
+ 106 1823
+ 51 1829
= 1830 212
spec 1177 1064 1183
refl 1828
law 1833
subst 1831 1827 1066 1832 1834
spec 1177 1820 1183
subst 1826 1828 1067 1835 1836
+ 1064 849
+ 17 1838
+ 1074 849
+ 106 1840
= 1841 107
= 1840 1
+ 17 1063
+ 106 1073
= 1845 1
+ 17 1062
+ 51 1847
+ 106 1072
+ 51 1849
= 1850 212
spec 1177 17 1183
refl 1848
law 1853
subst 1851 1847 1820 1852 1854
spec 1177 1062 1183
subst 1846 1848 1821 1855 1856
+ 17 849
+ 17 1858
+ 106 849
+ 106 1860
= 1861 107
= 1860 1
+ 17 51
+ 51 1864
+ 106 51
+ 51 1866
= 1867 212
+ 1 106
= 107 1869
spec 15 17 414
spec 1870 51 1871
refl 1865
law 1873
subst 1868 1864 1062 1872 1874
spec 1177 51 1183
subst 1863 1865 1063 1875 1876
refl 1859
law 1878
subst 1862 1858 1063 1877 1879
spec 1323 849 1329
subst 1843 1859 1844 1880 1881
subst 1843 1844 1821 1857 1882
refl 1839
law 1884
subst 1842 1838 1821 1883 1885
spec 1338 849 1339
subst 1819 1839 1822 1886 1887
subst 1819 1822 1067 1837 1888
refl 1815
law 1890
subst 1818 1814 1067 1889 1891
spec 1348 849 1354
subst 1813 1815 1068 1892 1893
refl 1809
law 1895
subst 1812 1808 1068 1894 1896
spec 1362 849 1363
subst 1807 1809 1069 1897 1898
refl 1803
law 1900
subst 1806 1802 1069 1899 1901
spec 1371 849 1372
subst 1801 1803 1070 1902 1903
+ 1068 201
+ 1078 201
= 1906 1369
refl 1905
law 1908
subst 1907 201 849 899 1909
+ 1 201
= 448 1911
= 447 1
+ 51 849
* 1914 1062
* 1914 1072
= 1916 1
+ 1062 1821
+ 1072 1824
= 1919 1
+ 51 1822
+ 51 1825
= 1922 212
refl 1921
law 1924
subst 1923 1822 1067 1837 1925
+ 1072 1
= 1927 1176
spec 1352 17 1353
spec 1928 1821 1929
subst 1920 1921 1068 1926 1930
* 51 1062
* 849 1062
+ 1932 1933
* 51 1072
* 849 1072
+ 1935 1936
= 1937 1
+ 1062 1933
+ 1072 1936
= 1940 1927
= 1936 1
+ 1062 1062
+ 1072 1072
= 1944 1
spec 1928 1062 1929
subst 1945 1848 1821 1855 1946
+ 1932 1932
+ 1935 1935
= 1949 1
+ 1062 1932
+ 1072 1935
= 1952 1927
= 1935 1
+ 1616 910
+ 1616 1664
= 1956 1
+ 51 910
+ 51 1664
= 1959 212
refl 1958
law 1961
subst 1960 910 17 1676 1962
= 1956 1680
refl 1955
law 1965
subst 1964 1616 51 1713 1966
subst 1957 1958 1062 1963 1967
spec 1720 17 1721
subst 1954 1955 1062 1968 1969
refl 1951
law 1971
subst 1953 1932 1062 1970 1972
+ 1 1935
= 1949 1974
refl 1948
law 1976
subst 1975 1932 1062 1970 1977
subst 1950 1951 1943 1973 1978
spec 928 1062 935
subst 1942 1948 1943 1979 1980
subst 1942 1943 1821 1947 1981
refl 1939
law 1983
subst 1941 1933 1821 1982 1984
+ 1 1936
= 1937 1986
refl 1934
law 1988
subst 1987 1932 1062 1970 1989
subst 1938 1939 1918 1985 1990
* 1914 1
+ 55 926
= 1992 1993
spec 933 849 934
spec 1994 1062 1995
subst 1917 1934 1918 1991 1996
subst 1917 1918 1068 1931 1997
* 1914 153
* 1914 249
= 2000 1992
= 249 1
= 1 1866
= 1866 1
+ 17 0
s 2005
+ 106 0
s 2007
= 2008 178
add0 17
law 2010
refl 2006
law 2012
subst 2009 2005 17 2011 2013
addS 17 0
law 2015
subst 2004 2006 153 2014 2016
refl 1864
law 2018
subst 2003 1864 153 2017 2019
subst 2002 1864 1062 1872 2020
refl 1999
law 2022
subst 2001 153 1062 2021 2023
* 1 249
= 447 2025
= 203 1
+ 849 51
+ 849 1
+ 51 212
= 2029 2030
spec 1352 51 1353
spec 2031 51 2032
s 849
= 1 2028
= 2028 1
+ 849 0
s 2037
= 2038 178
add0 849
law 2040
refl 2038
law 2042
subst 2039 2037 849 2041 2043
addS 849 0
law 2045
subst 2036 2038 2034 2044 2046
refl 2028
law 2048
subst 2035 2028 2034 2047 2049
= 203 178
refl 203
law 2052
subst 2051 201 849 899 2053
subst 2027 2034 2028 2050 2054
subst 2027 2028 1914 2033 2055
refl 378
law 2057
subst 2026 203 1914 2056 2058
subst 1913 1999 1915 2024 2059
subst 1913 1915 1068 1998 2060
refl 379
law 2062
subst 1912 378 1068 2061 2063
subst 1798 1905 1799 1910 2064
subst 1798 1799 1070 1904 2065
refl 1795
law 2067
subst 1797 379 1070 2066 2068
* 1 448
= 449 2070
= 446 1
+ 1062 51
+ 1072 51
= 2074 1
spec 1928 51 1929
subst 2075 1865 1063 1875 2076
s 1062
= 1 2074
+ 1062 0
s 2080
+ 1072 0
s 2082
= 2083 178
add0 1062
law 2085
refl 2081
law 2087
subst 2084 2080 1062 2086 2088
addS 1062 0
law 2090
subst 2075 2081 2078 2089 2091
refl 2073
law 2093
subst 2079 2073 2078 2092 2094
= 446 178
refl 377
law 2097
subst 2096 153 1062 2021 2098
subst 2072 2078 2073 2095 2099
subst 2072 2073 1063 2077 2100
refl 380
law 2102
subst 2071 377 1063 2101 2103
subst 1061 1795 1071 2069 2104
subst 1061 1071 1059 1794 2105
subst 1060 380 1059 2106 2103
+ 51 1045
+ 51 2108
+ 51 2109
+ 51 2110
+ 51 2111
+ 17 1065
+ 51 2113
+ 51 2114
+ 51 2115
+ 51 2116
+ 51 2117
+ 2112 2118
+ 51 1098
+ 51 2120
+ 51 2121
+ 51 2122
+ 51 2123
+ 106 1075
+ 51 2125
+ 51 2126
+ 51 2127
+ 51 2128
+ 51 2129
+ 2124 2130
= 2131 1
+ 2111 2118
+ 51 2133
+ 2123 2130
+ 51 2135
= 2136 212
= 2135 1
+ 2110 2118
+ 51 2139
+ 2122 2130
+ 51 2141
= 2142 212
= 2141 1
+ 2109 2118
+ 51 2145
+ 2121 2130
+ 51 2147
= 2148 212
= 2147 1
+ 2108 2118
+ 51 2151
+ 2120 2130
+ 51 2153
= 2154 212
= 2153 1
+ 1045 2118
+ 51 2157
+ 1098 2130
+ 51 2159
= 2160 212
= 2159 1
+ 1044 2118
+ 17 2163
+ 1097 2130
+ 106 2165
= 2166 107
= 2165 1
+ 1043 2118
+ 17 2169
+ 1096 2130
+ 106 2171
= 2172 107
= 2171 1
+ 1042 2118
+ 17 2175
+ 1095 2130
+ 106 2177
= 2178 107
= 2177 1
+ 17 2112
+ 106 2124
= 2182 1
+ 17 2111
+ 51 2184
+ 106 2123
+ 51 2186
= 2187 212
= 2186 1
+ 17 2110
+ 51 2190
+ 106 2122
+ 51 2192
= 2193 212
= 2192 1
+ 17 2109
+ 51 2196
+ 106 2121
+ 51 2198
= 2199 212
= 2198 1
+ 17 2108
+ 51 2202
+ 106 2120
+ 51 2204
= 2205 212
spec 1177 1045 1183
refl 2203
law 2208
subst 2206 2202 1083 2207 2209
spec 1177 2108 1183
subst 2201 2203 1084 2210 2211
refl 2197
law 2213
subst 2200 2196 1084 2212 2214
spec 1177 2109 1183
subst 2195 2197 1085 2215 2216
refl 2191
law 2218
subst 2194 2190 1085 2217 2219
spec 1177 2110 1183
subst 2189 2191 1086 2220 2221
refl 2185
law 2223
subst 2188 2184 1086 2222 2224
spec 1177 2111 1183
subst 2183 2185 1087 2225 2226
+ 1041 2118
+ 17 2228
+ 1094 2130
+ 106 2230
= 2231 107
= 2230 1
+ 51 1044
+ 51 2234
+ 51 2235
+ 51 2236
+ 51 2237
+ 17 2238
+ 51 1097
+ 51 2240
+ 51 2241
+ 51 2242
+ 51 2243
+ 106 2244
= 2245 1
+ 17 2237
+ 51 2247
+ 106 2243
+ 51 2249
= 2250 212
= 2249 1
+ 17 2236
+ 51 2253
+ 106 2242
+ 51 2255
= 2256 212
= 2255 1
+ 17 2235
+ 51 2259
+ 106 2241
+ 51 2261
= 2262 212
= 2261 1
+ 17 2234
+ 51 2265
+ 106 2240
+ 51 2267
= 2268 212
spec 1177 1044 1183
refl 2266
law 2271
subst 2269 2265 2108 2270 2272
spec 1177 2234 1183
subst 2264 2266 2109 2273 2274
refl 2260
law 2276
subst 2263 2259 2109 2275 2277
spec 1177 2235 1183
subst 2258 2260 2110 2278 2279
refl 2254
law 2281
subst 2257 2253 2110 2280 2282
spec 1177 2236 1183
subst 2252 2254 2111 2283 2284
refl 2248
law 2286
subst 2251 2247 2111 2285 2287
spec 1177 2237 1183
subst 2246 2248 2112 2288 2289
+ 1040 2118
+ 17 2291
+ 1093 2130
+ 106 2293
= 2294 107
= 2293 1
+ 51 1043
+ 51 2297
+ 51 2298
+ 51 2299
+ 51 2300
+ 17 2301
+ 51 1096
+ 51 2303
+ 51 2304
+ 51 2305
+ 51 2306
+ 106 2307
= 2308 1
+ 17 2300
+ 51 2310
+ 106 2306
+ 51 2312
= 2313 212
= 2312 1
+ 17 2299
+ 51 2316
+ 106 2305
+ 51 2318
= 2319 212
= 2318 1
+ 17 2298
+ 51 2322
+ 106 2304
+ 51 2324
= 2325 212
= 2324 1
+ 17 2297
+ 51 2328
+ 106 2303
+ 51 2330
= 2331 212
spec 1177 1043 1183
refl 2329
law 2334
subst 2332 2328 2234 2333 2335
spec 1177 2297 1183
subst 2327 2329 2235 2336 2337
refl 2323
law 2339
subst 2326 2322 2235 2338 2340
spec 1177 2298 1183
subst 2321 2323 2236 2341 2342
refl 2317
law 2344
subst 2320 2316 2236 2343 2345
spec 1177 2299 1183
subst 2315 2317 2237 2346 2347
refl 2311
law 2349
subst 2314 2310 2237 2348 2350
spec 1177 2300 1183
subst 2309 2311 2238 2351 2352
+ 1039 2118
+ 17 2354
+ 1092 2130
+ 106 2356
= 2357 107
= 2356 1
+ 51 1042
+ 51 2360
+ 51 2361
+ 51 2362
+ 51 2363
+ 17 2364
+ 51 1095
+ 51 2366
+ 51 2367
+ 51 2368
+ 51 2369
+ 106 2370
= 2371 1
+ 17 2363
+ 51 2373
+ 106 2369
+ 51 2375
= 2376 212
= 2375 1
+ 17 2362
+ 51 2379
+ 106 2368
+ 51 2381
= 2382 212
= 2381 1
+ 17 2361
+ 51 2385
+ 106 2367
+ 51 2387
= 2388 212
= 2387 1
+ 17 2360
+ 51 2391
+ 106 2366
+ 51 2393
= 2394 212
spec 1177 1042 1183
refl 2392
law 2397
subst 2395 2391 2297 2396 2398
spec 1177 2360 1183
subst 2390 2392 2298 2399 2400
refl 2386
law 2402
subst 2389 2385 2298 2401 2403
spec 1177 2361 1183
subst 2384 2386 2299 2404 2405
refl 2380
law 2407
subst 2383 2379 2299 2406 2408
spec 1177 2362 1183
subst 2378 2380 2300 2409 2410
refl 2374
law 2412
subst 2377 2373 2300 2411 2413
spec 1177 2363 1183
subst 2372 2374 2301 2414 2415
+ 1038 2118
+ 17 2417
+ 1091 2130
+ 106 2419
= 2420 107
= 2419 1
+ 17 1037
+ 17 2423
+ 17 2424
+ 17 2425
+ 51 2426
+ 51 2427
+ 51 2428
+ 51 2429
+ 51 2430
+ 1036 2431
+ 106 1090
+ 106 2433
+ 106 2434
+ 106 2435
+ 51 2436
+ 51 2437
+ 51 2438
+ 51 2439
+ 51 2440
+ 1089 2441
= 2442 1
+ 1036 2430
+ 51 2444
+ 1089 2440
+ 51 2446
= 2447 212
= 2446 1
+ 1036 2429
+ 51 2450
+ 1089 2439
+ 51 2452
= 2453 212
= 2452 1
+ 1036 2428
+ 51 2456
+ 1089 2438
+ 51 2458
= 2459 212
= 2458 1
+ 1036 2427
+ 51 2462
+ 1089 2437
+ 51 2464
= 2465 212
= 2464 1
+ 1036 2426
+ 51 2468
+ 1089 2436
+ 51 2470
= 2471 212
= 2470 1
+ 1036 2425
+ 17 2474
+ 1089 2435
+ 106 2476
= 2477 107
= 2476 1
+ 1036 2424
+ 17 2480
+ 1089 2434
+ 106 2482
= 2483 107
= 2482 1
+ 1036 2423
+ 17 2486
+ 1089 2433
+ 106 2488
= 2489 107
+ 1089 107
+ 106 1532
= 2491 2492
* 121 121
+ 2494 8
+ 2494 1
+ 5 2496
= 2495 2497
all 2498
spec 34 1036 414
spec 2499 17 2500
spec 2493 1037 2501
refl 2487
law 2503
subst 2490 2486 1039 2502 2504
spec 2493 2423 2501
subst 2485 2487 1040 2505 2506
refl 2481
law 2508
subst 2484 2480 1040 2507 2509
spec 2493 2424 2501
subst 2479 2481 1041 2510 2511
refl 2475
law 2513
subst 2478 2474 1041 2512 2514
spec 2493 2425 2501
subst 2473 2475 1042 2515 2516
refl 2469
law 2518
subst 2472 2468 1042 2517 2519
+ 1089 212
+ 51 1532
= 2521 2522
spec 2499 51 2500
spec 2523 2426 2524
subst 2467 2469 2360 2520 2525
refl 2463
law 2527
subst 2466 2462 2360 2526 2528
spec 2523 2427 2524
subst 2461 2463 2361 2529 2530
refl 2457
law 2532
subst 2460 2456 2361 2531 2533
spec 2523 2428 2524
subst 2455 2457 2362 2534 2535
refl 2451
law 2537
subst 2454 2450 2362 2536 2538
spec 2523 2429 2524
subst 2449 2451 2363 2539 2540
refl 2445
law 2542
subst 2448 2444 2363 2541 2543
spec 2523 2430 2524
subst 2443 2445 2364 2544 2545
+ 1037 2118
+ 1036 2547
+ 1090 2130
+ 1089 2549
= 2550 1532
= 2549 1
+ 17 1036
+ 17 2553
+ 17 2554
+ 17 2555
+ 51 2556
+ 51 2557
+ 51 2558
+ 51 2559
+ 51 2560
+ 1036 2561
+ 106 1089
+ 106 2563
+ 106 2564
+ 106 2565
+ 51 2566
+ 51 2567
+ 51 2568
+ 51 2569
+ 51 2570
+ 1089 2571
= 2572 1
+ 1036 2560
+ 51 2574
+ 1089 2570
+ 51 2576
= 2577 212
= 2576 1
+ 1036 2559
+ 51 2580
+ 1089 2569
+ 51 2582
= 2583 212
= 2582 1
+ 1036 2558
+ 51 2586
+ 1089 2568
+ 51 2588
= 2589 212
= 2588 1
+ 1036 2557
+ 51 2592
+ 1089 2567
+ 51 2594
= 2595 212
= 2594 1
+ 1036 2556
+ 51 2598
+ 1089 2566
+ 51 2600
= 2601 212
= 2600 1
+ 1036 2555
+ 17 2604
+ 1089 2565
+ 106 2606
= 2607 107
= 2606 1
+ 1036 2554
+ 17 2610
+ 1089 2564
+ 106 2612
= 2613 107
= 2612 1
+ 1036 2553
+ 17 2616
+ 1089 2563
+ 106 2618
= 2619 107
spec 2493 1036 2501
refl 2617
law 2622
subst 2620 2616 2423 2621 2623
spec 2493 2553 2501
subst 2615 2617 2424 2624 2625
refl 2611
law 2627
subst 2614 2610 2424 2626 2628
spec 2493 2554 2501
subst 2609 2611 2425 2629 2630
refl 2605
law 2632
subst 2608 2604 2425 2631 2633
spec 2493 2555 2501
subst 2603 2605 2426 2634 2635
refl 2599
law 2637
subst 2602 2598 2426 2636 2638
spec 2523 2556 2524
subst 2597 2599 2427 2639 2640
refl 2593
law 2642
subst 2596 2592 2427 2641 2643
spec 2523 2557 2524
subst 2591 2593 2428 2644 2645
refl 2587
law 2647
subst 2590 2586 2428 2646 2648
spec 2523 2558 2524
subst 2585 2587 2429 2649 2650
refl 2581
law 2652
subst 2584 2580 2429 2651 2653
spec 2523 2559 2524
subst 2579 2581 2430 2654 2655
refl 2575
law 2657
subst 2578 2574 2430 2656 2658
spec 2523 2560 2524
subst 2573 2575 2431 2659 2660
+ 1036 2118
+ 1036 2662
+ 1089 2130
+ 1089 2664
= 2665 1532
= 2664 1
+ 1036 2117
+ 51 2668
+ 1089 2129
+ 51 2670
= 2671 212
= 2670 1
+ 1036 2116
+ 51 2674
+ 1089 2128
+ 51 2676
= 2677 212
= 2676 1
+ 1036 2115
+ 51 2680
+ 1089 2127
+ 51 2682
= 2683 212
= 2682 1
+ 1036 2114
+ 51 2686
+ 1089 2126
+ 51 2688
= 2689 212
= 2688 1
+ 1036 2113
+ 51 2692
+ 1089 2125
+ 51 2694
= 2695 212
= 2694 1
+ 1036 1065
+ 17 2698
+ 1089 1075
+ 106 2700
= 2701 107
= 2700 1
+ 1036 1064
+ 17 2704
+ 1089 1074
+ 106 2706
= 2707 107
= 2706 1
+ 1036 17
+ 17 2710
+ 1089 106
+ 106 2712
= 2713 107
+ 1 1089
= 1532 2715
spec 15 1036 414
spec 2716 17 2717
refl 2711
law 2719
subst 2714 2710 2553 2718 2720
spec 2493 17 2501
subst 2709 2711 2554 2721 2722
refl 2705
law 2724
subst 2708 2704 2554 2723 2725
spec 2493 1064 2501
subst 2703 2705 2555 2726 2727
refl 2699
law 2729
subst 2702 2698 2555 2728 2730
spec 2493 1065 2501
subst 2697 2699 2556 2731 2732
refl 2693
law 2734
subst 2696 2692 2556 2733 2735
spec 2523 2113 2524
subst 2691 2693 2557 2736 2737
refl 2687
law 2739
subst 2690 2686 2557 2738 2740
spec 2523 2114 2524
subst 2685 2687 2558 2741 2742
refl 2681
law 2744
subst 2684 2680 2558 2743 2745
spec 2523 2115 2524
subst 2679 2681 2559 2746 2747
refl 2675
law 2749
subst 2678 2674 2559 2748 2750
spec 2523 2116 2524
subst 2673 2675 2560 2751 2752
refl 2669
law 2754
subst 2672 2668 2560 2753 2755
spec 2523 2117 2524
subst 2667 2669 2561 2756 2757
refl 2663
law 2759
subst 2666 2662 2561 2758 2760
+ 1090 1
+ 1089 1532
= 2762 2763
+ 2494 5
+ 2765 1
= 2766 2495
all 2767
spec 23 1036 414
spec 2768 1036 2769
spec 2764 2118 2770
subst 2552 2663 2562 2761 2771
subst 2552 2562 2431 2661 2772
refl 2548
law 2774
subst 2551 2547 2431 2773 2775
+ 1091 1
+ 1089 2762
= 2777 2778
spec 2768 1037 2769
spec 2779 2118 2780
subst 2422 2548 2432 2776 2781
subst 2422 2432 2364 2546 2782
refl 2418
law 2784
subst 2421 2417 2364 2783 2785
+ 1092 1
+ 106 2777
= 2787 2788
spec 1327 1038 1328
spec 2789 2118 2790
subst 2359 2418 2365 2786 2791
subst 2359 2365 2301 2416 2792
refl 2355
law 2794
subst 2358 2354 2301 2793 2795
+ 1093 1
+ 106 2787
= 2797 2798
spec 1327 1039 1328
spec 2799 2118 2800
subst 2296 2355 2302 2796 2801
subst 2296 2302 2238 2353 2802
refl 2292
law 2804
subst 2295 2291 2238 2803 2805
+ 1094 1
+ 106 2797
= 2807 2808
spec 1327 1040 1328
spec 2809 2118 2810
subst 2233 2292 2239 2806 2811
subst 2233 2239 2112 2290 2812
refl 2229
law 2814
subst 2232 2228 2112 2813 2815
+ 1095 1
+ 106 2807
= 2817 2818
spec 1327 1041 1328
spec 2819 2118 2820
subst 2180 2229 2181 2816 2821
subst 2180 2181 1087 2227 2822
refl 2176
law 2824
subst 2179 2175 1087 2823 2825
+ 1096 1
+ 106 2817
= 2827 2828
spec 1327 1042 1328
spec 2829 2118 2830
subst 2174 2176 1268 2826 2831
subst 2174 1268 1215 1317 2832
refl 2170
law 2834
subst 2173 2169 1215 2833 2835
+ 1097 1
+ 106 2827
= 2837 2838
spec 1327 1043 1328
spec 2839 2118 2840
subst 2168 2170 1216 2836 2841
subst 2168 1216 1141 1267 2842
refl 2164
law 2844
subst 2167 2163 1141 2843 2845
+ 1098 1
+ 106 2837
= 2847 2848
spec 1327 1044 1328
spec 2849 2118 2850
subst 2162 2164 1142 2846 2851
subst 2162 1142 1054 1204 2852
refl 2158
law 2854
subst 2161 2157 1054 2853 2855
+ 2120 1
+ 51 2847
= 2857 2858
spec 1352 1045 1353
spec 2859 2118 2860
subst 2156 2158 1055 2856 2861
refl 2152
law 2863
subst 2155 2151 1055 2862 2864
+ 2121 1
+ 51 2857
= 2866 2867
spec 1352 2108 1353
spec 2868 2118 2869
subst 2150 2152 1056 2865 2870
refl 2146
law 2872
subst 2149 2145 1056 2871 2873
+ 2122 1
+ 51 2866
= 2875 2876
spec 1352 2109 1353
spec 2877 2118 2878
subst 2144 2146 1057 2874 2879
refl 2140
law 2881
subst 2143 2139 1057 2880 2882
+ 2123 1
+ 51 2875
= 2884 2885
spec 1352 2110 1353
spec 2886 2118 2887
subst 2138 2140 1058 2883 2888
refl 2134
law 2890
subst 2137 2133 1058 2889 2891
+ 2124 1
+ 51 2884
= 2893 2894
spec 1352 2111 1353
spec 2895 2118 2896
subst 2132 2134 1059 2892 2897
+ 2112 1024
+ 2124 1033
= 2900 2893
= 1033 1
+ 51 1914
+ 51 2903
+ 2113 2904
+ 2125 2904
= 2906 1
+ 17 1070
+ 106 1080
= 2909 1
+ 17 1069
+ 51 2911
+ 106 1079
+ 51 2913
= 2914 212
= 2913 1
+ 17 1068
+ 51 2917
+ 106 1078
+ 51 2919
= 2920 212
= 2919 1
+ 17 1067
+ 51 2923
+ 106 1077
+ 51 2925
= 2926 212
= 2925 1
+ 17 1066
+ 51 2929
+ 106 1076
+ 51 2931
= 2932 212
spec 1177 1065 1183
refl 2930
law 2935
subst 2933 2929 2114 2934 2936
spec 1177 1066 1183
subst 2928 2930 2115 2937 2938
refl 2924
law 2940
subst 2927 2923 2115 2939 2941
spec 1177 1067 1183
subst 2922 2924 2116 2942 2943
refl 2918
law 2945
subst 2921 2917 2116 2944 2946
spec 1177 1068 1183
subst 2916 2918 2117 2947 2948
refl 2912
law 2950
subst 2915 2911 2117 2949 2951
spec 1177 1069 1183
subst 2910 2912 2118 2952 2953
+ 1065 2904
+ 17 2955
+ 1075 2904
+ 106 2957
= 2958 107
= 2957 1
+ 51 1821
+ 51 2961
+ 51 2962
+ 17 2963
+ 51 1824
+ 51 2965
+ 51 2966
+ 106 2967
= 2968 1
+ 17 2962
+ 51 2970
+ 106 2966
+ 51 2972
= 2973 212
= 2972 1
+ 17 2961
+ 51 2976
+ 106 2965
+ 51 2978
= 2979 212
= 2978 1
spec 1177 1821 1183
subst 2981 1921 1068 1926 2982
refl 2977
law 2984
subst 2980 2976 1068 2983 2985
spec 1177 2961 1183
subst 2975 2977 1069 2986 2987
refl 2971
law 2989
subst 2974 2970 1069 2988 2990
spec 1177 2962 1183
subst 2969 2971 1070 2991 2992
+ 1064 2904
+ 17 2994
+ 1074 2904
+ 106 2996
= 2997 107
= 2996 1
+ 51 1063
+ 51 3000
+ 51 3001
+ 17 3002
+ 51 1073
+ 51 3004
+ 51 3005
+ 106 3006
= 3007 1
+ 17 3001
+ 51 3009
+ 106 3005
+ 51 3011
= 3012 212
= 3011 1
+ 17 3000
+ 51 3015
+ 106 3004
+ 51 3017
= 3018 212
= 3017 1
+ 51 1844
+ 51 1845
= 3022 212
refl 3021
law 3024
subst 3023 1844 1821 1857 3025
spec 1177 1063 1183
subst 3020 3021 2961 3026 3027
refl 3016
law 3029
subst 3019 3015 2961 3028 3030
spec 1177 3000 1183
subst 3014 3016 2962 3031 3032
refl 3010
law 3034
subst 3013 3009 2962 3033 3035
spec 1177 3001 1183
subst 3008 3010 2963 3036 3037
+ 17 2904
+ 17 3039
+ 106 2904
+ 106 3041
= 3042 107
= 3041 1
+ 17 2903
+ 51 3045
+ 106 2903
+ 51 3047
= 3048 212
= 3047 1
+ 17 1914
+ 51 3051
+ 106 1914
+ 51 3053
= 3054 212
= 3053 1
+ 51 1858
+ 51 1860
= 3058 212
refl 3057
law 3060
subst 3059 1858 1063 1877 3061
spec 1177 849 1183
subst 3056 3057 3000 3062 3063
refl 3052
law 3065
subst 3055 3051 3000 3064 3066
spec 1177 1914 1183
subst 3050 3052 3001 3067 3068
refl 3046
law 3070
subst 3049 3045 3001 3069 3071
spec 1177 2903 1183
subst 3044 3046 3002 3072 3073
refl 3040
law 3075
subst 3043 3039 3002 3074 3076
spec 1323 2904 1329
subst 2999 3040 3003 3077 3078
subst 2999 3003 2963 3038 3079
refl 2995
law 3081
subst 2998 2994 2963 3080 3082
spec 1338 2904 1339
subst 2960 2995 2964 3083 3084
subst 2960 2964 1070 2993 3085
refl 2956
law 3087
subst 2959 2955 1070 3086 3088
+ 2125 1
+ 106 1336
= 3090 3091
spec 1327 1065 1328
spec 3092 2904 3093
subst 2907 2956 2908 3089 3094
subst 2907 2908 2118 2954 3095
+ 2113 1023
+ 2125 1023
= 3098 3090
= 1023 1
+ 2903 51
= 3101 1
+ 1914 51
+ 51 3103
= 3104 212
= 3103 1
+ 51 2028
= 3107 212
refl 3107
law 3109
subst 3108 2028 1914 2033 3110
+ 1914 1
+ 51 2029
= 3112 3113
spec 1352 849 1353
spec 3114 51 3115
subst 3106 3107 2903 3111 3116
refl 3104
law 3118
subst 3105 3103 2903 3117 3119
+ 2903 1
+ 51 3112
= 3121 3122
spec 1352 1914 1353
spec 3123 51 3124
subst 3102 3104 2904 3120 3125
s 2903
= 1 3101
+ 2903 0
s 3129
= 3130 178
add0 2903
law 3132
refl 3130
law 3134
subst 3131 3129 2903 3133 3135
addS 2903 0
law 3137
subst 3102 3130 3127 3136 3138
refl 3101
law 3140
subst 3128 3101 3127 3139 3141
= 1023 178
= 307 1
s 1914
= 1 3103
+ 1914 0
s 3147
= 3148 178
add0 1914
law 3150
refl 3148
law 3152
subst 3149 3147 1914 3151 3153
addS 1914 0
law 3155
subst 3106 3148 3145 3154 3156
refl 3103
law 3158
subst 3146 3103 3145 3157 3159
= 307 178
refl 307
law 3162
subst 3161 203 1914 2056 3163
subst 3144 3145 3103 3160 3164
subst 3144 3103 2903 3117 3165
refl 1023
law 3167
subst 3143 307 2903 3166 3168
subst 3100 3127 3101 3142 3169
subst 3100 3101 2904 3126 3170
refl 3097
law 3172
subst 3099 1023 2904 3171 3173
+ 1 1023
= 1033 3175
= 1032 1
* 2903 17
* 2903 106
= 3179 1
* 1914 17
+ 910 3181
* 1914 106
+ 1664 3183
= 3184 1
+ 17 3181
+ 106 3183
= 3187 107
= 3183 1
+ 910 906
* 849 106
+ 1664 3191
= 3192 1
+ 17 906
+ 106 3191
= 3195 107
= 3191 1
spec 928 17 935
subst 3197 911 1064 1685 3198
refl 3194
law 3200
subst 3196 906 1064 3199 3201
+ 1 3191
= 3192 3203
refl 3190
law 3205
subst 3204 910 17 1676 3206
subst 3193 3194 1065 3202 3207
spec 1994 17 1995
subst 3189 3190 1065 3208 3209
refl 3186
law 3211
subst 3188 3181 1065 3210 3212
+ 1 3183
= 3184 3214
refl 3182
law 3216
subst 3215 910 17 1676 3217
subst 3185 3186 2113 3213 3218
* 2903 1
+ 55 1992
= 3220 3221
spec 933 1914 934
spec 3222 17 3223
subst 3180 3182 2113 3219 3224
* 1 106
= 1032 3226
refl 1022
law 3228
subst 3227 307 2903 3166 3229
subst 3177 3178 2113 3225 3230
refl 1024
law 3232
subst 3176 1022 2113 3231 3233
subst 2902 3097 2905 3174 3234
subst 2902 2905 2118 3096 3235
refl 2899
law 3237
subst 2901 1024 2118 3236 3238
+ 1 1033
= 1034 3240
= 1027 1
+ 2111 51
+ 2123 51
= 3244 1
+ 2110 51
+ 51 3246
+ 2122 51
+ 51 3248
= 3249 212
= 3248 1
+ 2109 51
+ 51 3252
+ 2121 51
+ 51 3254
= 3255 212
= 3254 1
+ 2108 51
+ 51 3258
+ 2120 51
+ 51 3260
= 3261 212
= 3260 1
+ 1045 51
+ 51 3264
+ 1098 51
+ 51 3266
= 3267 212
= 3266 1
+ 1044 51
+ 17 3270
+ 1097 51
+ 106 3272
= 3273 107
= 3272 1
+ 1043 51
+ 17 3276
+ 1096 51
+ 106 3278
= 3279 107
= 3278 1
+ 1042 51
+ 17 3282
+ 1095 51
+ 106 3284
= 3285 107
= 3284 1
+ 51 1041
+ 17 3288
spec 1177 1041 1183
+ 1041 51
+ 17 3291
+ 1094 51
+ 106 3293
= 3294 107
= 3293 1
+ 51 1040
+ 17 3297
spec 1177 1040 1183
+ 1040 51
+ 17 3300
+ 1093 51
+ 106 3302
= 3303 107
= 3302 1
+ 51 1039
+ 17 3306
spec 1177 1039 1183
+ 1039 51
+ 17 3309
+ 1092 51
+ 106 3311
= 3312 107
= 3311 1
+ 51 1038
+ 17 3315
spec 1177 1038 1183
+ 1038 51
+ 17 3318
+ 1091 51
+ 106 3320
= 3321 107
= 3320 1
+ 51 1037
+ 1036 3324
spec 2523 1037 2524
+ 1037 51
+ 1036 3327
+ 1090 51
+ 1089 3329
= 3330 1532
= 3329 1
+ 51 1036
+ 1036 3333
spec 2523 1036 2524
+ 1036 51
+ 1036 3336
+ 1089 51
+ 1089 3338
= 3339 1532
spec 2716 51 2717
refl 3337
law 3342
subst 3340 3336 3333 3341 3343
spec 2764 51 2770
subst 3332 3337 3334 3344 3345
subst 3332 3334 3324 3335 3346
refl 3328
law 3348
subst 3331 3327 3324 3347 3349
spec 2779 51 2780
subst 3323 3328 3325 3350 3351
subst 3323 3325 3315 3326 3352
refl 3319
law 3354
subst 3322 3318 3315 3353 3355
spec 2789 51 2790
subst 3314 3319 3316 3356 3357
subst 3314 3316 3306 3317 3358
refl 3310
law 3360
subst 3313 3309 3306 3359 3361
spec 2799 51 2800
subst 3305 3310 3307 3362 3363
subst 3305 3307 3297 3308 3364
refl 3301
law 3366
subst 3304 3300 3297 3365 3367
spec 2809 51 2810
subst 3296 3301 3298 3368 3369
subst 3296 3298 3288 3299 3370
refl 3292
law 3372
subst 3295 3291 3288 3371 3373
spec 2819 51 2820
subst 3287 3292 3289 3374 3375
subst 3287 3289 2360 3290 3376
refl 3283
law 3378
subst 3286 3282 2360 3377 3379
spec 2829 51 2830
subst 3281 3283 2391 3380 3381
subst 3281 2391 2297 2396 3382
refl 3277
law 3384
subst 3280 3276 2297 3383 3385
spec 2839 51 2840
subst 3275 3277 2328 3386 3387
subst 3275 2328 2234 2333 3388
refl 3271
law 3390
subst 3274 3270 2234 3389 3391
spec 2849 51 2850
subst 3269 3271 2265 3392 3393
subst 3269 2265 2108 2270 3394
refl 3265
law 3396
subst 3268 3264 2108 3395 3397
spec 2859 51 2860
subst 3263 3265 2109 3398 3399
refl 3259
law 3401
subst 3262 3258 2109 3400 3402
spec 2868 51 2869
subst 3257 3259 2110 3403 3404
refl 3253
law 3406
subst 3256 3252 2110 3405 3407
spec 2877 51 2878
subst 3251 3253 2111 3408 3409
refl 3247
law 3411
subst 3250 3246 2111 3410 3412
spec 2886 51 2887
subst 3245 3247 2112 3413 3414
s 2111
= 1 3244
+ 2111 0
s 3418
+ 2123 0
s 3420
= 3421 178
add0 2111
law 3423
refl 3419
law 3425
subst 3422 3418 2111 3424 3426
addS 2111 0
law 3428
subst 3245 3419 3416 3427 3429
refl 3243
law 3431
subst 3417 3243 3416 3430 3432
= 1027 178
= 357 1
* 1062 1069
* 1072 1079
= 3437 1
+ 1069 1042
+ 1079 1095
= 3440 1
+ 1068 1042
+ 51 3442
+ 1078 1095
+ 51 3444
= 3445 212
= 3444 1
+ 1067 1042
+ 51 3448
+ 1077 1095
+ 51 3450
= 3451 212
= 3450 1
+ 1066 1042
+ 51 3454
+ 1076 1095
+ 51 3456
= 3457 212
= 3456 1
+ 1065 1042
+ 51 3460
+ 1075 1095
+ 51 3462
= 3463 212
= 3462 1
+ 1064 1042
+ 17 3466
+ 1074 1095
+ 106 3468
= 3469 107
spec 1323 1042 1329
refl 3467
law 3472
subst 3470 3466 1044 3471 3473
spec 1338 1042 1339
subst 3465 3467 1045 3474 3475
refl 3461
law 3477
subst 3464 3460 1045 3476 3478
spec 1348 1042 1354
subst 3459 3461 2108 3479 3480
refl 3455
law 3482
subst 3458 3454 2108 3481 3483
spec 1362 1042 1363
subst 3453 3455 2109 3484 3485
refl 3449
law 3487
subst 3452 3448 2109 3486 3488
spec 1371 1042 1372
subst 3447 3449 2110 3489 3490
refl 3443
law 3492
subst 3446 3442 2110 3491 3493
spec 1380 1042 1381
subst 3441 3443 2111 3494 3495
+ 1617 1482
+ 1619 1485
= 3498 1
+ 1069 1482
+ 1079 1485
= 3501 1378
refl 3500
law 3503
subst 3502 1482 1042 1598 3504
= 3498 1602
refl 3497
law 3507
subst 3506 1617 1069 1756 3508
subst 3499 3500 3439 3505 3509
spec 1774 1069 1775
subst 3438 3497 3439 3510 3511
subst 3438 3439 2111 3496 3512
* 1062 315
* 1072 356
= 3515 1772
= 356 1
+ 1065 2903
+ 1075 2903
= 3519 1
+ 1064 2903
+ 17 3521
+ 1074 2903
+ 106 3523
= 3524 107
= 3523 1
+ 17 3045
+ 106 3047
= 3528 107
refl 3527
law 3530
subst 3529 3045 3001 3069 3531
spec 1323 2903 1329
subst 3526 3527 3009 3532 3533
subst 3526 3009 2962 3033 3534
refl 3522
law 3536
subst 3525 3521 2962 3535 3537
spec 1338 2903 1339
subst 3520 3522 2970 3538 3539
subst 3520 2970 1069 2988 3540
+ 1065 307
+ 1075 307
= 3543 1336
refl 3542
law 3545
subst 3544 307 2903 3166 3546
+ 1 307
= 356 3548
= 344 1
= 344 3226
refl 295
law 3552
subst 3551 203 1914 2056 3553
subst 3550 3181 1065 3210 3554
refl 315
law 3556
subst 3549 295 1065 3555 3557
subst 3517 3542 3518 3547 3558
subst 3517 3518 1069 3541 3559
refl 3514
law 3561
subst 3516 315 1069 3560 3562
* 1 356
= 357 3564
refl 316
law 3566
subst 3565 153 1062 2021 3567
subst 3435 3514 3436 3563 3568
subst 3435 3436 2111 3513 3569
refl 1021
law 3571
subst 3434 316 2111 3570 3572
subst 3242 3416 3243 3433 3573
subst 3242 3243 2112 3415 3574
refl 1025
law 3576
subst 3241 1021 2112 3575 3577
subst 1035 2899 2119 3239 3578
subst 1035 2119 1059 2898 3579
subst 1035 1059 380 2107 3580
mp 1026 1031 3581
intro 3582
subst 1018 380 202 1020 3583
subst 1010 316 293 1012 3584
subst 950 202 951 1006 3585
subst 844 293 825 944 3586
mp 829 840 3587
intro 3588
intro 3589
gen 3590
gen 3591
gen 3592
mp 386 821 3593
intro 3594
subst 1011 293 297 414 941
s 528
+ 3597 1
= 3598 5
imp 3599 83
all 3600
imp 3601 83
subst 1019 202 316 414 1003
s 297
+ 482 51
+ 3604 3605
= 3606 316
s 346
+ 3608 1
= 3609 357
imp 3610 83
spec 3611 3605 414
+ 709 51
+ 3608 3613
= 3614 1
= 1 357
subst 3616 316 2111 3570 3567
+ 2299 1820
+ 2305 1823
= 3619 1
+ 2298 1820
+ 51 3621
+ 2304 1823
+ 51 3623
= 3624 212
= 3623 1
+ 2297 1820
+ 51 3627
+ 2303 1823
+ 51 3629
= 3630 212
= 3629 1
+ 1043 1820
+ 51 3633
+ 1096 1823
+ 51 3635
= 3636 212
= 3635 1
+ 1042 1820
+ 17 3639
+ 1095 1823
+ 106 3641
= 3642 107
= 3641 1
+ 1041 1820
+ 17 3645
+ 1094 1823
+ 106 3647
= 3648 107
= 3647 1
+ 1040 1820
+ 17 3651
+ 1093 1823
+ 106 3653
= 3654 107
= 3653 1
+ 1039 1820
+ 17 3657
+ 1092 1823
+ 106 3659
= 3660 107
= 3659 1
+ 1038 1820
+ 17 3663
+ 1091 1823
+ 106 3665
= 3666 107
= 3665 1
+ 51 2424
+ 1036 3669
+ 51 2434
+ 1089 3671
= 3672 1
+ 51 2480
+ 51 2482
= 3675 212
refl 3674
law 3677
subst 3676 2480 1040 2507 3678
spec 2523 2424 2524
subst 3673 3674 3297 3679 3680
+ 1037 1820
+ 1036 3682
+ 1090 1823
+ 1089 3684
= 3685 1532
= 3684 1
+ 51 2554
+ 1036 3688
+ 51 2564
+ 1089 3690
= 3691 1
+ 51 2610
+ 51 2612
= 3694 212
refl 3693
law 3696
subst 3695 2610 2424 2626 3697
spec 2523 2554 2524
subst 3692 3693 3669 3698 3699
+ 1036 1820
+ 1036 3701
+ 1089 1823
+ 1089 3703
= 3704 1532
= 3703 1
+ 51 2704
+ 51 2706
= 3708 212
refl 3707
law 3710
subst 3709 2704 2554 2723 3711
spec 2523 1064 2524
subst 3706 3707 3688 3712 3713
refl 3702
law 3715
subst 3705 3701 3688 3714 3716
spec 2764 1820 2770
subst 3687 3702 3689 3717 3718
subst 3687 3689 3669 3700 3719
refl 3683
law 3721
subst 3686 3682 3669 3720 3722
spec 2779 1820 2780
subst 3668 3683 3670 3723 3724
subst 3668 3670 3297 3681 3725
refl 3664
law 3727
subst 3667 3663 3297 3726 3728
spec 2789 1820 2790
subst 3662 3664 3298 3729 3730
subst 3662 3298 3288 3299 3731
refl 3658
law 3733
subst 3661 3657 3288 3732 3734
spec 2799 1820 2800
subst 3656 3658 3289 3735 3736
subst 3656 3289 2360 3290 3737
refl 3652
law 3739
subst 3655 3651 2360 3738 3740
spec 2809 1820 2810
subst 3650 3652 2391 3741 3742
subst 3650 2391 2297 2396 3743
refl 3646
law 3745
subst 3649 3645 2297 3744 3746
spec 2819 1820 2820
subst 3644 3646 2328 3747 3748
subst 3644 2328 2234 2333 3749
refl 3640
law 3751
subst 3643 3639 2234 3750 3752
spec 2829 1820 2830
subst 3638 3640 2265 3753 3754
subst 3638 2265 2108 2270 3755
refl 3634
law 3757
subst 3637 3633 2108 3756 3758
+ 2303 1
+ 51 2827
= 3760 3761
spec 1352 1043 1353
spec 3762 1820 3763
subst 3632 3634 2109 3759 3764
refl 3628
law 3766
subst 3631 3627 2109 3765 3767
+ 2304 1
+ 51 3760
= 3769 3770
spec 1352 2297 1353
spec 3771 1820 3772
subst 3626 3628 2110 3768 3773
refl 3622
law 3775
subst 3625 3621 2110 3774 3776
+ 2305 1
+ 51 3769
= 3778 3779
spec 1352 2298 1353
spec 3780 1820 3781
subst 3620 3622 2111 3777 3782
+ 2299 3605
+ 2305 3613
= 3785 3778
= 3613 1
+ 1064 51
+ 1074 51
= 3789 1
+ 17 1864
+ 106 1866
= 3792 107
refl 3791
law 3794
subst 3793 1864 1062 1872 3795
spec 1323 51 1329
subst 3790 3791 1847 3796 3797
subst 3790 1847 1820 1852 3798
+ 1 51
= 3613 3800
= 709 1
= 709 3226
refl 482
law 3804
subst 3803 201 849 899 3805
subst 3802 906 1064 3199 3806
refl 3605
law 3808
subst 3801 482 1064 3807 3809
subst 3787 3788 1820 3799 3810
refl 3784
law 3812
subst 3786 3605 1820 3811 3813
+ 1 3613
= 3614 3815
= 3608 1
+ 2298 51
+ 2304 51
= 3819 1
+ 2297 51
+ 51 3821
+ 2303 51
+ 51 3823
= 3824 212
= 3823 1
+ 51 3276
+ 51 3278
= 3828 212
refl 3827
law 3830
subst 3829 3276 2297 3383 3831
spec 3762 51 3763
subst 3826 3827 2298 3832 3833
refl 3822
law 3835
subst 3825 3821 2298 3834 3836
spec 3771 51 3772
subst 3820 3822 2299 3837 3838
s 2298
= 1 3819
+ 2298 0
s 3842
+ 2304 0
s 3844
= 3845 178
add0 2298
law 3847
refl 3843
law 3849
subst 3846 3842 2298 3848 3850
addS 2298 0
law 3852
subst 3820 3843 3840 3851 3853
refl 3818
law 3855
subst 3841 3818 3840 3854 3856
= 3608 178
= 346 1
* 1062 1067
* 1072 1077
= 3861 1
+ 1067 1040
+ 1077 1093
= 3864 1
+ 1066 1040
+ 51 3866
+ 1076 1093
+ 51 3868
= 3869 212
= 3868 1
+ 1065 1040
+ 51 3872
+ 1075 1093
+ 51 3874
= 3875 212
= 3874 1
+ 1064 1040
+ 17 3878
+ 1074 1093
+ 106 3880
= 3881 107
spec 1323 1040 1329
refl 3879
law 3884
subst 3882 3878 1042 3883 3885
spec 1338 1040 1339
subst 3877 3879 1043 3886 3887
refl 3873
law 3889
subst 3876 3872 1043 3888 3890
spec 1348 1040 1354
subst 3871 3873 2297 3891 3892
refl 3867
law 3894
subst 3870 3866 2297 3893 3895
spec 1362 1040 1363
subst 3865 3867 2298 3896 3897
+ 1635 1501
+ 1637 1503
= 3900 1
+ 1067 1501
+ 1077 1503
= 3903 1360
refl 3902
law 3905
subst 3904 1501 1040 1576 3906
= 3900 1580
refl 3899
law 3909
subst 3908 1635 1067 1734 3910
subst 3901 3902 3863 3907 3911
spec 1774 1067 1775
subst 3862 3899 3863 3912 3913
subst 3862 3863 2298 3898 3914
* 1062 296
* 1072 345
= 3917 1772
= 345 1
+ 1065 201
+ 1075 201
= 3921 1336
refl 3920
law 3923
subst 3922 201 849 899 3924
= 345 1911
refl 296
law 3927
subst 3926 295 1065 3555 3928
subst 3919 3920 1814 3925 3929
subst 3919 1814 1067 1889 3930
refl 3916
law 3932
subst 3918 296 1067 3931 3933
* 1 345
= 346 3935
refl 297
law 3937
subst 3936 153 1062 2021 3938
subst 3859 3916 3860 3934 3939
subst 3859 3860 2298 3915 3940
refl 3604
law 3942
subst 3858 297 2298 3941 3943
subst 3817 3840 3818 3857 3944
subst 3817 3818 2299 3839 3945
refl 3606
law 3947
subst 3816 3604 2299 3946 3948
subst 3615 3784 3618 3814 3949
subst 3615 3618 2111 3783 3950
subst 3615 2111 316 3617 3951
mp 3607 3612 3952
intro 3953
subst 3602 316 202 3603 3954
subst 1010 297 293 3596 3955
subst 950 202 951 1006 3956
subst 844 293 825 944 3957
mp 829 840 3958
intro 3959
intro 3960
gen 3961
gen 3962
gen 3963
mp 376 3595 3964
intro 3965
* 0 201
s 3967
+ 3968 1
= 3969 825
imp 3970 83
all 3971
imp 3972 83
* 0 5
s 3974
+ 3975 1
= 3976 69
imp 3977 83
all 3978
imp 3979 83
= 212 17
imp 3981 83
all 3982
imp 3983 83
imp 3980 3984
all 3985
spec 338 0 414
spec 3986 1 3987
spec 3985 201 3988
= 1 3967
= 3967 1
* 0 849
spec 49 849 414
= 3967 48
refl 3967
law 3995
subst 3994 201 849 899 3996
subst 3991 3992 0 3993 3997
subst 3990 3967 0 3998 3996
subst 1019 202 309 414 1003
* 5 5
* 203 4001
s 1023
s 4003
* 4004 5
+ 4002 4005
+ 4006 203
+ 51 4007
= 4008 309
= 212 316
imp 4010 83
spec 4011 4007 414
* 203 1036
* 4004 17
+ 4013 4014
+ 4015 203
+ 51 4016
= 4017 1
+ 4001 4001
+ 4001 4019
+ 5 4020
+ 5 4021
+ 5 4022
+ 5 4023
+ 5 4024
+ 5 4025
+ 5 4026
+ 51 4027
+ 51 4028
+ 51 4029
+ 51 4030
= 1 316
= 316 1
+ 5 846
+ 51 4034
+ 51 4035
+ 51 4036
+ 51 4037
* 929 4038
= 3436 1
+ 4038 4024
= 3439 1
+ 4037 4024
+ 51 4043
= 3443 212
= 3442 1
+ 4036 4024
+ 51 4047
= 3449 212
= 3448 1
+ 4035 4024
+ 51 4051
= 3455 212
= 3454 1
+ 4034 4024
+ 51 4055
= 3461 212
= 3460 1
+ 846 4024
+ 5 4059
= 3467 25
+ 1064 1
+ 17 25
= 4062 4063
+ 129 1
+ 106 8
= 4065 4066
all 4067
spec 23 5 414
spec 4068 5 4069
spec 4064 4024 4070
refl 4060
law 4072
subst 4061 4059 4026 4071 4073
+ 1065 1
+ 17 4062
= 4075 4076
spec 4068 846 4069
spec 4077 4024 4078
subst 4058 4060 4027 4074 4079
refl 4056
law 4081
subst 4057 4055 4027 4080 4082
+ 1066 1
+ 51 4075
= 4084 4085
spec 1352 4034 1353
spec 4086 4024 4087
subst 4054 4056 4028 4083 4088
refl 4052
law 4090
subst 4053 4051 4028 4089 4091
+ 1067 1
+ 51 4084
= 4093 4094
spec 1352 4035 1353
spec 4095 4024 4096
subst 4050 4052 4029 4092 4097
refl 4048
law 4099
subst 4049 4047 4029 4098 4100
+ 1068 1
+ 51 4093
= 4102 4103
spec 1352 4036 1353
spec 4104 4024 4105
subst 4046 4048 4030 4101 4106
refl 4044
law 4108
subst 4045 4043 4030 4107 4109
+ 1069 1
+ 51 4102
= 4111 4112
spec 1352 4037 1353
spec 4113 4024 4114
subst 4042 4044 4031 4110 4115
* 51 4038
* 5 4038
+ 4117 4118
= 3497 1
+ 4038 4118
= 3500 4111
= 1482 1
* 5 4037
+ 853 4124
= 1493 1
+ 5 4124
= 1497 25
= 1492 1
* 5 4036
+ 853 4130
= 1502 1
+ 5 4130
= 1506 25
= 1501 1
* 5 4035
+ 853 4136
= 1511 1
+ 5 4136
= 1515 25
= 1510 1
* 5 4034
+ 853 4142
= 1520 1
+ 5 4142
= 1524 25
= 1519 1
* 5 846
+ 4001 4148
+ 1036 1
= 1529 4150
* 17 25
+ 1036 70
= 4152 4153
spec 878 5 879
spec 4154 5 4155
refl 4149
law 4157
subst 4151 4148 4019 4156 4158
spec 4154 846 4155
subst 4147 4149 4020 4159 4160
refl 4145
law 4162
subst 4146 4142 4020 4161 4163
+ 1 1519
= 1520 4165
refl 4143
law 4167
subst 4166 853 5 861 4168
subst 4144 4145 4021 4164 4169
spec 873 4034 880
subst 4141 4143 4021 4170 4171
refl 4139
law 4173
subst 4140 4136 4021 4172 4174
+ 1 1510
= 1511 4176
refl 4137
law 4178
subst 4177 853 5 861 4179
subst 4138 4139 4022 4175 4180
spec 873 4035 880
subst 4135 4137 4022 4181 4182
refl 4133
law 4184
subst 4134 4130 4022 4183 4185
+ 1 1501
= 1502 4187
refl 4131
law 4189
subst 4188 853 5 861 4190
subst 4132 4133 4023 4186 4191
spec 873 4036 880
subst 4129 4131 4023 4192 4193
refl 4127
law 4195
subst 4128 4124 4023 4194 4196
+ 1 1492
= 1493 4198
refl 4125
law 4200
subst 4199 853 5 861 4201
subst 4126 4127 4024 4197 4202
spec 873 4037 880
subst 4123 4125 4024 4203 4204
refl 4121
law 4206
subst 4122 4118 4024 4205 4207
+ 1 1482
= 3497 4209
= 1617 1
* 51 4037
+ 1616 4212
= 1627 1
+ 51 4212
= 1631 212
= 1626 1
* 51 4036
+ 1616 4218
= 1636 1
+ 51 4218
= 1640 212
= 1635 1
* 51 4035
+ 1616 4224
= 1645 1
+ 51 4224
= 1649 212
= 1644 1
* 51 4034
+ 1616 4230
= 1654 1
+ 51 4230
= 1658 212
= 1653 1
* 51 846
+ 908 4236
= 1663 1
+ 5 4236
= 1668 25
= 1662 1
* 51 25
+ 910 55
= 4242 4243
spec 1692 5 1693
spec 4244 5 4245
subst 4241 909 846 925 4246
refl 4239
law 4248
subst 4240 4236 846 4247 4249
+ 1 1662
= 1663 4251
refl 4237
law 4253
subst 4252 908 5 916 4254
subst 4238 4239 4034 4250 4255
spec 4244 846 4245
subst 4235 4237 4034 4256 4257
refl 4233
law 4259
subst 4234 4230 4034 4258 4260
+ 1 1653
= 1654 4262
refl 4231
law 4264
subst 4263 1616 51 1713 4265
subst 4232 4233 4035 4261 4266
spec 1720 4034 1721
subst 4229 4231 4035 4267 4268
refl 4227
law 4270
subst 4228 4224 4035 4269 4271
+ 1 1644
= 1645 4273
refl 4225
law 4275
subst 4274 1616 51 1713 4276
subst 4226 4227 4036 4272 4277
spec 1720 4035 1721
subst 4223 4225 4036 4278 4279
refl 4221
law 4281
subst 4222 4218 4036 4280 4282
+ 1 1635
= 1636 4284
refl 4219
law 4286
subst 4285 1616 51 1713 4287
subst 4220 4221 4037 4283 4288
spec 1720 4036 1721
subst 4217 4219 4037 4289 4290
refl 4215
law 4292
subst 4216 4212 4037 4291 4293
+ 1 1626
= 1627 4295
refl 4213
law 4297
subst 4296 1616 51 1713 4298
subst 4214 4215 4038 4294 4299
spec 1720 4037 1721
subst 4211 4213 4038 4300 4301
refl 4119
law 4303
subst 4210 4117 4038 4302 4304
subst 4120 4121 4041 4208 4305
* 1062 1
+ 55 70
= 4307 4308
spec 933 5 934
spec 4309 4038 4310
subst 4040 4119 4041 4306 4311
subst 4040 4041 4031 4116 4312
* 929 308
= 3514 4307
= 315 1
+ 4034 2903
= 3518 1
+ 51 846
+ 51 4319
+ 51 4320
+ 51 4321
+ 5 4322
= 2970 1
+ 5 4321
+ 51 4325
= 2977 212
= 2976 1
+ 5 4320
+ 51 4329
= 1921 212
= 1822 1
+ 5 4319
+ 51 4333
= 1828 212
+ 17 212
+ 51 25
= 4336 4337
+ 5 107
= 4066 4339
all 4340
spec 34 5 414
spec 4341 51 4342
spec 4338 846 4343
refl 4334
law 4345
subst 4335 4333 4035 4344 4346
spec 4338 4319 4343
subst 4332 4334 4036 4347 4348
refl 4330
law 4350
subst 4331 4329 4036 4349 4351
spec 4338 4320 4343
subst 4328 4330 4037 4352 4353
refl 4326
law 4355
subst 4327 4325 4037 4354 4356
spec 4338 4321 4343
subst 4324 4326 4038 4357 4358
+ 846 2903
+ 5 4360
= 3522 25
= 3521 1
+ 51 929
+ 51 4364
+ 51 4365
+ 5 4366
= 3009 1
+ 5 4365
+ 51 4369
= 3016 212
= 3015 1
+ 5 4364
+ 51 4373
= 3021 212
= 1844 1
+ 5 929
+ 51 4377
= 1848 212
spec 4338 5 4343
refl 4378
law 4381
subst 4379 4377 4319 4380 4382
spec 4338 929 4343
subst 4376 4378 4320 4383 4384
refl 4374
law 4386
subst 4375 4373 4320 4385 4387
spec 4338 4364 4343
subst 4372 4374 4321 4388 4389
refl 4370
law 4391
subst 4371 4369 4321 4390 4392
spec 4338 4365 4343
subst 4368 4370 4322 4393 4394
+ 5 2903
+ 5 4396
= 3527 25
= 3045 1
+ 5 1914
+ 51 4400
= 3052 212
= 3051 1
+ 5 849
+ 51 4404
= 3057 212
= 1858 1
+ 5 51
+ 51 4408
= 1865 212
= 25 42
spec 15 5 414
spec 4411 51 4412
refl 4409
law 4414
subst 4410 4408 929 4413 4415
spec 4338 51 4343
subst 4407 4409 4364 4416 4417
refl 4405
law 4419
subst 4406 4404 4364 4418 4420
spec 4338 849 4343
subst 4403 4405 4365 4421 4422
refl 4401
law 4424
subst 4402 4400 4365 4423 4425
spec 4338 1914 4343
subst 4399 4401 4366 4426 4427
refl 4397
law 4429
subst 4398 4396 4366 4428 4430
spec 4064 2903 4070
subst 4363 4397 4367 4431 4432
subst 4363 4367 4322 4395 4433
refl 4361
law 4435
subst 4362 4360 4322 4434 4436
spec 4077 2903 4078
subst 4318 4361 4323 4437 4438
subst 4318 4323 4038 4359 4439
+ 4034 307
= 3542 4075
refl 4441
law 4443
subst 4442 307 2903 3166 4444
= 315 3548
= 295 1
* 1914 5
= 3181 1
+ 908 905
= 3190 1
+ 5 905
= 3194 25
refl 4452
law 4454
subst 4453 905 846 937 4455
+ 1 906
= 3190 4457
refl 4450
law 4459
subst 4458 908 5 916 4460
subst 4451 4452 4034 4456 4461
spec 1994 5 1995
subst 4449 4450 4034 4462 4463
= 295 938
refl 204
law 4466
subst 4465 203 1914 2056 4467
subst 4447 4448 4034 4464 4468
refl 308
law 4470
subst 4446 204 4034 4469 4471
subst 4316 4441 4317 4445 4472
subst 4316 4317 4038 4440 4473
refl 4314
law 4475
subst 4315 308 4038 4474 4476
* 1 315
= 316 4478
= 153 1
= 1 1864
= 1864 1
+ 5 0
s 4483
= 2006 178
add0 5
law 4486
refl 4484
law 4488
subst 4485 4483 5 4487 4489
addS 5 0
law 4491
subst 4482 4484 6 4490 4492
refl 4408
law 4494
subst 4481 4408 6 4493 4495
subst 4480 4408 929 4413 4496
refl 309
law 4498
subst 4479 6 929 4497 4499
subst 4033 4314 4039 4477 4500
subst 4033 4039 4031 4313 4501
subst 4032 309 4031 4502 4499
= 4017 212
= 4016 1
+ 4027 1914
+ 1045 1914
= 4507 1
+ 51 4026
+ 51 4509
+ 51 4510
+ 5 4511
= 2253 1
+ 5 4510
+ 51 4514
= 2260 212
= 2259 1
+ 5 4509
+ 51 4518
= 2266 212
spec 4338 4026 4343
refl 4519
law 4522
subst 4520 4518 4028 4521 4523
spec 4338 4509 4343
subst 4517 4519 4029 4524 4525
refl 4515
law 4527
subst 4516 4514 4029 4526 4528
spec 4338 4510 4343
subst 4513 4515 4030 4529 4530
+ 4026 1914
+ 5 4532
+ 1044 1914
+ 17 4534
= 4535 25
= 4534 1
+ 51 4025
+ 51 4538
+ 51 4539
+ 5 4540
= 2316 1
+ 5 4539
+ 51 4543
= 2323 212
= 2322 1
+ 5 4538
+ 51 4547
= 2329 212
spec 4338 4025 4343
refl 4548
law 4551
subst 4549 4547 4509 4550 4552
spec 4338 4538 4343
subst 4546 4548 4510 4553 4554
refl 4544
law 4556
subst 4545 4543 4510 4555 4557
spec 4338 4539 4343
subst 4542 4544 4511 4558 4559
+ 4025 1914
+ 5 4561
+ 1043 1914
+ 17 4563
= 4564 25
= 4563 1
+ 51 4024
+ 51 4567
+ 51 4568
+ 5 4569
= 2379 1
+ 5 4568
+ 51 4572
= 2386 212
= 2385 1
+ 5 4567
+ 51 4576
= 2392 212
spec 4338 4024 4343
refl 4577
law 4580
subst 4578 4576 4538 4579 4581
spec 4338 4567 4343
subst 4575 4577 4539 4582 4583
refl 4573
law 4585
subst 4574 4572 4539 4584 4586
spec 4338 4568 4343
subst 4571 4573 4540 4587 4588
+ 4024 1914
+ 5 4590
+ 1042 1914
+ 17 4592
= 4593 25
= 4592 1
+ 51 4023
+ 51 4596
+ 51 4597
+ 5 4598
+ 51 3288
+ 51 4600
+ 17 4601
= 4602 1
+ 5 4597
+ 51 4604
+ 17 4600
+ 51 4606
= 4607 212
= 4606 1
+ 5 4596
+ 51 4610
+ 51 3289
= 4612 212
spec 4338 4023 4343
refl 4611
law 4615
subst 4613 4610 4567 4614 4616
spec 4338 4596 4343
subst 4609 4611 4568 4617 4618
refl 4605
law 4620
subst 4608 4604 4568 4619 4621
spec 4338 4597 4343
subst 4603 4605 4569 4622 4623
+ 4023 1914
+ 5 4625
+ 1041 1914
+ 17 4627
= 4628 25
= 4627 1
+ 51 4022
+ 51 4631
+ 51 4632
+ 5 4633
+ 51 3297
+ 51 4635
+ 17 4636
= 4637 1
+ 5 4632
+ 51 4639
+ 17 4635
+ 51 4641
= 4642 212
= 4641 1
+ 5 4631
+ 51 4645
+ 51 3298
= 4647 212
spec 4338 4022 4343
refl 4646
law 4650
subst 4648 4645 4596 4649 4651
spec 4338 4631 4343
subst 4644 4646 4597 4652 4653
refl 4640
law 4655
subst 4643 4639 4597 4654 4656
spec 4338 4632 4343
subst 4638 4640 4598 4657 4658
+ 4022 1914
+ 5 4660
+ 1040 1914
+ 17 4662
= 4663 25
= 4662 1
+ 51 4021
+ 51 4666
+ 51 4667
+ 5 4668
+ 51 3306
+ 51 4670
+ 17 4671
= 4672 1
+ 5 4667
+ 51 4674
+ 17 4670
+ 51 4676
= 4677 212
= 4676 1
+ 5 4666
+ 51 4680
+ 51 3307
= 4682 212
spec 4338 4021 4343
refl 4681
law 4685
subst 4683 4680 4631 4684 4686
spec 4338 4666 4343
subst 4679 4681 4632 4687 4688
refl 4675
law 4690
subst 4678 4674 4632 4689 4691
spec 4338 4667 4343
subst 4673 4675 4633 4692 4693
+ 4021 1914
+ 5 4695
+ 1039 1914
+ 17 4697
= 4698 25
= 4697 1
+ 51 4020
+ 51 4701
+ 51 4702
+ 5 4703
+ 51 3315
+ 51 4705
+ 17 4706
= 4707 1
+ 5 4702
+ 51 4709
+ 17 4705
+ 51 4711
= 4712 212
= 4711 1
+ 5 4701
+ 51 4715
+ 51 3316
= 4717 212
spec 4338 4020 4343
refl 4716
law 4720
subst 4718 4715 4666 4719 4721
spec 4338 4701 4343
subst 4714 4716 4667 4722 4723
refl 4710
law 4725
subst 4713 4709 4667 4724 4726
spec 4338 4702 4343
subst 4708 4710 4668 4727 4728
+ 4020 1914
+ 5 4730
+ 1038 1914
+ 17 4732
= 4733 25
= 4732 1
+ 51 4019
+ 51 4736
+ 51 4737
+ 4001 4738
+ 51 3324
+ 51 4740
+ 1036 4741
= 4742 1
+ 4001 4737
+ 51 4744
+ 1036 4740
+ 51 4746
= 4747 212
= 4746 1
+ 4001 4736
+ 51 4750
+ 51 3325
= 4752 212
+ 1036 212
+ 51 4150
= 4754 4755
+ 1089 8
+ 5 1532
= 4757 4758
all 4759
spec 34 4001 414
spec 4760 51 4761
spec 4756 4019 4762
refl 4751
law 4764
subst 4753 4750 4701 4763 4765
spec 4756 4736 4762
subst 4749 4751 4702 4766 4767
refl 4745
law 4769
subst 4748 4744 4702 4768 4770
spec 4756 4737 4762
subst 4743 4745 4703 4771 4772
+ 4019 1914
+ 4001 4774
+ 1037 1914
+ 1036 4776
= 4777 4150
= 4776 1
+ 51 4001
+ 51 4780
+ 51 4781
+ 4001 4782
+ 51 3333
+ 51 4784
+ 1036 4785
= 4786 1
+ 4001 4781
+ 51 4788
+ 1036 4784
+ 51 4790
= 4791 212
= 4790 1
+ 4001 4780
+ 51 4794
+ 51 3334
= 4796 212
spec 4756 4001 4762
refl 4795
law 4799
subst 4797 4794 4736 4798 4800
spec 4756 4780 4762
subst 4793 4795 4737 4801 4802
refl 4789
law 4804
subst 4792 4788 4737 4803 4805
spec 4756 4781 4762
subst 4787 4789 4738 4806 4807
+ 4001 1914
+ 4001 4809
+ 1036 1914
+ 1036 4811
= 4812 4150
= 4811 1
+ 4001 849
+ 51 4815
+ 1036 849
+ 51 4817
= 4818 212
= 4817 1
+ 4001 51
+ 51 4821
+ 51 3336
= 4823 212
+ 1 1036
= 4150 4825
spec 15 4001 414
spec 4826 51 4827
refl 4822
law 4829
subst 4824 4821 4780 4828 4830
spec 4756 51 4762
subst 4820 4822 4781 4831 4832
refl 4816
law 4834
subst 4819 4815 4781 4833 4835
spec 4756 849 4762
subst 4814 4816 4782 4836 4837
refl 4810
law 4839
subst 4813 4809 4782 4838 4840
+ 1037 1
+ 1036 4150
= 4842 4843
+ 1089 5
+ 4845 1
= 4846 4757
all 4847
spec 23 4001 414
spec 4848 4001 4849
spec 4844 1914 4850
subst 4779 4810 4783 4841 4851
subst 4779 4783 4738 4808 4852
refl 4775
law 4854
subst 4778 4774 4738 4853 4855
+ 1038 1
+ 1036 4842
= 4857 4858
spec 4848 4019 4849
spec 4859 1914 4860
subst 4735 4775 4739 4856 4861
subst 4735 4739 4703 4773 4862
refl 4731
law 4864
subst 4734 4730 4703 4863 4865
+ 1039 1
+ 17 4857
= 4867 4868
spec 4068 4020 4069
spec 4869 1914 4870
subst 4700 4731 4704 4866 4871
subst 4700 4704 4668 4729 4872
refl 4696
law 4874
subst 4699 4695 4668 4873 4875
+ 1040 1
+ 17 4867
= 4877 4878
spec 4068 4021 4069
spec 4879 1914 4880
subst 4665 4696 4669 4876 4881
subst 4665 4669 4633 4694 4882
refl 4661
law 4884
subst 4664 4660 4633 4883 4885
+ 1041 1
+ 17 4877
= 4887 4888
spec 4068 4022 4069
spec 4889 1914 4890
subst 4630 4661 4634 4886 4891
subst 4630 4634 4598 4659 4892
refl 4626
law 4894
subst 4629 4625 4598 4893 4895
+ 1042 1
+ 17 4887
= 4897 4898
spec 4068 4023 4069
spec 4899 1914 4900
subst 4595 4626 4599 4896 4901
subst 4595 4599 4569 4624 4902
refl 4591
law 4904
subst 4594 4590 4569 4903 4905
+ 1043 1
+ 17 4897
= 4907 4908
spec 4068 4024 4069
spec 4909 1914 4910
subst 4566 4591 4570 4906 4911
subst 4566 4570 4540 4589 4912
refl 4562
law 4914
subst 4565 4561 4540 4913 4915
+ 1044 1
+ 17 4907
= 4917 4918
spec 4068 4025 4069
spec 4919 1914 4920
subst 4537 4562 4541 4916 4921
subst 4537 4541 4511 4560 4922
refl 4533
law 4924
subst 4536 4532 4511 4923 4925
+ 1045 1
+ 17 4917
= 4927 4928
spec 4068 4026 4069
spec 4929 1914 4930
subst 4508 4533 4512 4926 4931
subst 4508 4512 4030 4531 4932
+ 4027 203
+ 1045 203
= 4935 4927
refl 4934
law 4937
subst 4936 203 1914 2056 4938
+ 1 203
= 4016 4940
= 4015 1
+ 5 4034
+ 5 4943
+ 5 4944
+ 5 4945
+ 4020 4946
+ 17 2113
+ 17 4948
+ 17 4949
+ 1038 4950
= 4951 1
+ 5 4019
+ 5 4953
+ 5 4954
+ 5 4955
+ 5 4956
+ 5 4957
+ 5 4958
+ 4001 4959
+ 17 2426
+ 17 4961
+ 17 4962
+ 1036 4963
= 4964 1
+ 4001 4958
+ 5 4966
+ 1036 4962
+ 17 4968
= 4969 25
= 4968 1
+ 4001 4957
+ 5 4972
+ 1036 4961
+ 17 4974
= 4975 25
= 4974 1
+ 4001 4956
+ 5 4978
+ 17 2468
= 4980 25
= 2468 1
+ 4001 4955
+ 5 4983
= 2475 25
= 2474 1
+ 4001 4954
+ 5 4987
= 2481 25
= 2480 1
+ 4001 4953
+ 5 4991
= 2487 25
+ 1036 25
+ 17 4150
= 4994 4995
spec 4760 5 4761
spec 4996 4019 4997
refl 4992
law 4999
subst 4993 4991 4021 4998 5000
spec 4996 4953 4997
subst 4990 4992 4022 5001 5002
refl 4988
law 5004
subst 4989 4987 4022 5003 5005
spec 4996 4954 4997
subst 4986 4988 4023 5006 5007
refl 4984
law 5009
subst 4985 4983 4023 5008 5010
spec 4996 4955 4997
subst 4982 4984 4024 5011 5012
refl 4979
law 5014
subst 4981 4978 4024 5013 5015
spec 4996 4956 4997
subst 4977 4979 4025 5016 5017
refl 4973
law 5019
subst 4976 4972 4025 5018 5020
spec 4996 4957 4997
subst 4971 4973 4026 5021 5022
refl 4967
law 5024
subst 4970 4966 4026 5023 5025
spec 4996 4958 4997
subst 4965 4967 4027 5026 5027
+ 4019 4946
+ 4001 5029
+ 1037 4950
+ 1036 5031
= 5032 4150
= 5031 1
+ 5 4001
+ 5 5035
+ 5 5036
+ 5 5037
+ 5 5038
+ 5 5039
+ 5 5040
+ 4001 5041
+ 17 2556
+ 17 5043
+ 17 5044
+ 1036 5045
= 5046 1
+ 4001 5040
+ 5 5048
+ 1036 5044
+ 17 5050
= 5051 25
= 5050 1
+ 4001 5039
+ 5 5054
+ 1036 5043
+ 17 5056
= 5057 25
= 5056 1
+ 4001 5038
+ 5 5060
+ 17 2598
= 5062 25
= 2598 1
+ 4001 5037
+ 5 5065
= 2605 25
= 2604 1
+ 4001 5036
+ 5 5069
= 2611 25
= 2610 1
+ 4001 5035
+ 5 5073
= 2617 25
spec 4996 4001 4997
refl 5074
law 5077
subst 5075 5073 4953 5076 5078
spec 4996 5035 4997
subst 5072 5074 4954 5079 5080
refl 5070
law 5082
subst 5071 5069 4954 5081 5083
spec 4996 5036 4997
subst 5068 5070 4955 5084 5085
refl 5066
law 5087
subst 5067 5065 4955 5086 5088
spec 4996 5037 4997
subst 5064 5066 4956 5089 5090
refl 5061
law 5092
subst 5063 5060 4956 5091 5093
spec 4996 5038 4997
subst 5059 5061 4957 5094 5095
refl 5055
law 5097
subst 5058 5054 4957 5096 5098
spec 4996 5039 4997
subst 5053 5055 4958 5099 5100
refl 5049
law 5102
subst 5052 5048 4958 5101 5103
spec 4996 5040 4997
subst 5047 5049 4959 5104 5105
+ 4001 4946
+ 4001 5107
+ 1036 4950
+ 1036 5109
= 5110 4150
= 5109 1
+ 4001 4945
+ 5 5113
+ 1036 4949
+ 17 5115
= 5116 25
= 5115 1
+ 4001 4944
+ 5 5119
+ 1036 4948
+ 17 5121
= 5122 25
= 5121 1
+ 4001 4943
+ 5 5125
+ 17 2692
= 5127 25
= 2692 1
+ 4001 4034
+ 5 5130
= 2699 25
= 2698 1
+ 4001 846
+ 5 5134
= 2705 25
= 2704 1
+ 4001 5
+ 5 5138
= 2711 25
spec 4826 5 4827
refl 5139
law 5142
subst 5140 5138 5035 5141 5143
spec 4996 5 4997
subst 5137 5139 5036 5144 5145
refl 5135
law 5147
subst 5136 5134 5036 5146 5148
spec 4996 846 4997
subst 5133 5135 5037 5149 5150
refl 5131
law 5152
subst 5132 5130 5037 5151 5153
spec 4996 4034 4997
subst 5129 5131 5038 5154 5155
refl 5126
law 5157
subst 5128 5125 5038 5156 5158
spec 4996 4943 4997
subst 5124 5126 5039 5159 5160
refl 5120
law 5162
subst 5123 5119 5039 5161 5163
spec 4996 4944 4997
subst 5118 5120 5040 5164 5165
refl 5114
law 5167
subst 5117 5113 5040 5166 5168
spec 4996 4945 4997
subst 5112 5114 5041 5169 5170
refl 5108
law 5172
subst 5111 5107 5041 5171 5173
spec 4844 4946 4850
subst 5034 5108 5042 5174 5175
subst 5034 5042 4959 5106 5176
refl 5030
law 5178
subst 5033 5029 4959 5177 5179
spec 4859 4946 4860
subst 4952 5030 4960 5180 5181
subst 4952 4960 4027 5028 5182
+ 4020 4005
+ 1038 4014
= 5185 4857
= 4014 1
+ 51 2904
+ 51 5188
* 5189 5
* 5189 17
= 5191 1
* 5188 5
+ 908 5193
* 5188 17
+ 910 5195
= 5196 1
+ 5 5193
+ 17 5195
= 5199 25
= 5195 1
* 2904 5
+ 908 5202
* 2904 17
+ 910 5204
= 5205 1
+ 5 5202
+ 17 5204
= 5208 25
= 5204 1
* 2903 5
+ 908 5211
+ 910 3178
= 5213 1
+ 5 5211
+ 17 3178
= 5216 25
= 3178 1
+ 908 4448
= 3182 1
+ 5 4448
= 3186 25
refl 5221
law 5223
subst 5222 4448 4034 4464 5224
+ 1 3181
= 3182 5226
refl 5219
law 5228
subst 5227 908 5 916 5229
subst 5220 5221 4943 5225 5230
spec 3222 5 3223
subst 5218 5219 4943 5231 5232
refl 5215
law 5234
subst 5217 5211 4943 5233 5235
+ 1 3178
= 5213 5237
refl 5212
law 5239
subst 5238 908 5 916 5240
subst 5214 5215 4944 5236 5241
* 2904 1
+ 55 3220
= 5243 5244
spec 933 2903 934
spec 5245 5 5246
subst 5210 5212 4944 5242 5247
refl 5207
law 5249
subst 5209 5202 4944 5248 5250
+ 1 5204
= 5205 5252
refl 5203
law 5254
subst 5253 908 5 916 5255
subst 5206 5207 4945 5251 5256
* 5188 1
+ 55 5243
= 5258 5259
spec 933 2904 934
spec 5260 5 5261
subst 5201 5203 4945 5257 5262
refl 5198
law 5264
subst 5200 5193 4945 5263 5265
+ 1 5195
= 5196 5267
refl 5194
law 5269
subst 5268 908 5 916 5270
subst 5197 5198 4946 5266 5271
* 5189 1
+ 55 5258
= 5273 5274
spec 933 5188 934
spec 5275 5 5276
subst 5192 5194 4946 5272 5277
= 4014 938
= 4004 1
+ 5188 51
= 5281 1
+ 2904 51
+ 51 5283
= 5284 212
= 5283 1
+ 51 3101
= 5287 212
refl 5287
law 5289
subst 5288 3101 2904 3126 5290
+ 2904 1
+ 51 3121
= 5292 5293
spec 1352 2903 1353
spec 5294 51 5295
subst 5286 5287 5188 5291 5296
refl 5284
law 5298
subst 5285 5283 5188 5297 5299
+ 5188 1
+ 51 5292
= 5301 5302
spec 1352 2904 1353
spec 5303 51 5304
subst 5282 5284 5189 5300 5305
s 5188
= 1 5281
+ 5188 0
s 5309
= 5310 178
add0 5188
law 5312
refl 5310
law 5314
subst 5311 5309 5188 5313 5315
addS 5188 0
law 5317
subst 5282 5310 5307 5316 5318
refl 5281
law 5320
subst 5308 5281 5307 5319 5321
= 4004 178
= 4003 1
s 2904
= 1 5283
+ 2904 0
s 5327
= 5328 178
add0 2904
law 5330
refl 5328
law 5332
subst 5329 5327 2904 5331 5333
addS 2904 0
law 5335
subst 5286 5328 5325 5334 5336
refl 5283
law 5338
subst 5326 5283 5325 5337 5339
= 4003 178
refl 4003
law 5342
subst 5341 1023 2904 3171 5343
subst 5324 5325 5283 5340 5344
subst 5324 5283 5188 5297 5345
refl 4004
law 5347
subst 5323 4003 5188 5346 5348
subst 5280 5307 5281 5322 5349
subst 5280 5281 5189 5306 5350
refl 4005
law 5352
subst 5279 4004 5189 5351 5353
subst 5187 5190 4946 5278 5354
refl 5184
law 5356
subst 5186 4005 4946 5355 5357
+ 1 4014
= 4015 5359
= 4013 1
* 1914 4001
* 1914 1036
= 5363 1
* 51 4001
* 849 4001
+ 5365 5366
* 51 1036
* 849 1036
+ 5368 5369
= 5370 1
+ 4001 5366
+ 1036 5369
= 5373 4150
= 5369 1
+ 5365 5365
+ 5368 5368
= 5377 1
+ 4001 5365
+ 1036 5368
= 5380 4150
spec 56 4001 414
refl 5379
law 5383
subst 5381 5365 4001 5382 5384
+ 1 5368
= 5377 5386
refl 5376
law 5388
subst 5387 5365 4001 5382 5389
subst 5378 5379 4019 5385 5390
spec 928 4001 935
subst 5375 5376 4019 5391 5392
refl 5372
law 5394
subst 5374 5366 4019 5393 5395
+ 1 5369
= 5370 5397
refl 5367
law 5399
subst 5398 5365 4001 5382 5400
subst 5371 5372 4020 5396 5401
spec 1994 4001 1995
subst 5364 5367 4020 5402 5403
* 1 1036
= 4013 5405
refl 4002
law 5407
subst 5406 203 1914 2056 5408
subst 5361 5362 4020 5404 5409
refl 4006
law 5411
subst 5360 4002 4020 5410 5412
subst 4942 5184 4947 5358 5413
subst 4942 4947 4027 5183 5414
refl 4007
law 5416
subst 4941 4006 4027 5415 5417
subst 4505 4934 4506 4939 5418
subst 4505 4506 4030 4933 5419
refl 4008
law 5421
subst 4504 4007 4030 5420 5422
subst 4018 4031 309 4503 5423
mp 4009 4012 5424
intro 5425
subst 216 309 202 4000 5426
subst 216 202 951 1006 5427
subst 844 0 3967 3999 5428
mp 3973 3989 5429
intro 5430
gen 5431
gen 5432
mp 372 3966 5433
intro 5434
subst 1019 202 206 414 1003
* 1023 5
+ 4002 5437
+ 5438 51
+ 51 5439
= 5440 206
= 212 297
imp 5442 83
spec 5443 5439 414
* 1023 17
+ 4013 5445
+ 5446 51
+ 51 5447
= 5448 1
= 1 297
= 297 1
* 929 4036
= 3860 1
+ 4036 4022
= 3863 1
+ 4035 4022
+ 51 5456
= 3867 212
= 3866 1
+ 4034 4022
+ 51 5460
= 3873 212
= 3872 1
+ 846 4022
+ 5 5464
= 3879 25
spec 4064 4022 4070
refl 5465
law 5468
subst 5466 5464 4024 5467 5469
spec 4077 4022 4078
subst 5463 5465 4025 5470 5471
refl 5461
law 5473
subst 5462 5460 4025 5472 5474
spec 4086 4022 4087
subst 5459 5461 4538 5475 5476
refl 5457
law 5478
subst 5458 5456 4538 5477 5479
spec 4095 4022 4096
subst 5455 5457 4539 5480 5481
+ 4218 4130
= 3899 1
+ 4036 4130
= 3902 4093
refl 5485
law 5487
subst 5486 4130 4022 4183 5488
= 3899 4187
refl 5483
law 5491
subst 5490 4218 4036 4280 5492
subst 5484 5485 5454 5489 5493
spec 4309 4036 4310
subst 5453 5483 5454 5494 5495
subst 5453 5454 4539 5482 5496
* 929 205
= 3916 4307
= 296 1
+ 4034 849
= 1814 1
+ 846 849
+ 5 5503
= 1839 25
= 1838 1
+ 5 4404
= 1859 25
refl 5507
law 5509
subst 5508 4404 4364 4418 5510
spec 4064 849 4070
subst 5506 5507 4373 5511 5512
subst 5506 4373 4320 4385 5513
refl 5504
law 5515
subst 5505 5503 4320 5514 5516
spec 4077 849 4078
subst 5502 5504 4329 5517 5518
subst 5502 4329 4036 4349 5519
+ 4034 201
= 3920 4075
refl 5521
law 5523
subst 5522 201 849 899 5524
= 296 1911
refl 205
law 5527
subst 5526 204 4034 4469 5528
subst 5500 5521 5501 5525 5529
subst 5500 5501 4036 5520 5530
refl 5498
law 5532
subst 5499 205 4036 5531 5533
* 1 296
= 297 5535
refl 206
law 5537
subst 5536 6 929 4497 5538
subst 5451 5498 5452 5534 5539
subst 5451 5452 4539 5497 5540
subst 5450 206 4539 5541 5538
= 5448 212
= 5447 1
+ 4025 51
= 3276 1
+ 4024 51
+ 5 5547
= 3283 25
= 3282 1
+ 4023 51
+ 5 5551
= 3292 25
= 3291 1
+ 4022 51
+ 5 5555
= 3301 25
= 3300 1
+ 4021 51
+ 5 5559
= 3310 25
= 3309 1
+ 4020 51
+ 5 5563
= 3319 25
= 3318 1
+ 4019 51
+ 4001 5567
= 3328 4150
= 3327 1
+ 4001 4821
= 3337 4150
refl 5571
law 5573
subst 5572 4821 4780 4828 5574
spec 4844 51 4850
subst 5570 5571 4794 5575 5576
subst 5570 4794 4736 4798 5577
refl 5568
law 5579
subst 5569 5567 4736 5578 5580
spec 4859 51 4860
subst 5566 5568 4750 5581 5582
subst 5566 4750 4701 4763 5583
refl 5564
law 5585
subst 5565 5563 4701 5584 5586
spec 4869 51 4870
subst 5562 5564 4715 5587 5588
subst 5562 4715 4666 4719 5589
refl 5560
law 5591
subst 5561 5559 4666 5590 5592
spec 4879 51 4880
subst 5558 5560 4680 5593 5594
subst 5558 4680 4631 4684 5595
refl 5556
law 5597
subst 5557 5555 4631 5596 5598
spec 4889 51 4890
subst 5554 5556 4645 5599 5600
subst 5554 4645 4596 4649 5601
refl 5552
law 5603
subst 5553 5551 4596 5602 5604
spec 4899 51 4900
subst 5550 5552 4610 5605 5606
subst 5550 4610 4567 4614 5607
refl 5548
law 5609
subst 5549 5547 4567 5608 5610
spec 4909 51 4910
subst 5546 5548 4576 5611 5612
subst 5546 4576 4538 4579 5613
= 5447 3800
= 5446 1
+ 4020 4944
+ 1038 4948
= 5618 1
+ 4019 4944
+ 4001 5620
+ 1037 4948
+ 1036 5622
= 5623 4150
= 5622 1
+ 4001 5119
+ 1036 5121
= 5627 4150
refl 5626
law 5629
subst 5628 5119 5039 5161 5630
spec 4844 4944 4850
subst 5625 5626 5054 5631 5632
subst 5625 5054 4957 5096 5633
refl 5621
law 5635
subst 5624 5620 4957 5634 5636
spec 4859 4944 4860
subst 5619 5621 4972 5637 5638
subst 5619 4972 4025 5018 5639
+ 4020 5437
+ 1038 5445
= 5642 4857
= 5445 1
= 5445 938
refl 5437
law 5646
subst 5645 1023 2904 3171 5647
subst 5644 5202 4944 5248 5648
refl 5641
law 5650
subst 5643 5437 4944 5649 5651
+ 1 5445
= 5446 5653
refl 5438
law 5655
subst 5654 4002 4020 5410 5656
subst 5616 5641 5617 5652 5657
subst 5616 5617 4025 5640 5658
refl 5439
law 5660
subst 5615 5438 4025 5659 5661
subst 5544 5545 4538 5614 5662
refl 5440
law 5664
subst 5543 5439 4538 5663 5665
subst 5449 4539 206 5542 5666
mp 5441 5444 5667
intro 5668
subst 216 206 202 5436 5669
subst 216 202 951 1006 5670
subst 844 0 3967 3999 5671
mp 3973 3989 5672
intro 5673
gen 5674
gen 5675
mp 369 5435 5676
intro 5677
subst 1011 293 357 414 941
s 496
+ 5680 1
= 5681 5
imp 5682 83
all 5683
imp 5684 83
= 5681 485
imp 5686 83
all 5687
imp 5688 83
+ 557 307
* 548 5690
s 5691
+ 5692 1
= 5693 309
imp 5694 83
all 5695
imp 5696 83
* 121 178
* 4003 5698
* 1 178
* 203 5700
+ 5699 5701
s 4004
s 5703
s 5704
* 5705 1
+ 5706 5704
+ 5702 5707
+ 1013 5708
s 227
* 203 227
+ 5711 307
* 5710 5712
= 5709 5713
+ 229 5
s 5715
* 203 5715
+ 5717 307
* 5716 5718
= 5681 5719
imp 5720 83
spec 5721 5708 414
* 228 6
* 4003 5723
* 5 6
* 203 5725
+ 5724 5726
* 5705 5
+ 5728 5704
+ 5727 5729
+ 5680 5730
= 5731 1
* 1 1
* 1 121
+ 2494 2494
+ 2494 5735
+ 121 5736
+ 121 5737
+ 121 5738
+ 121 5739
+ 121 5740
+ 121 5741
+ 121 5742
+ 121 5743
+ 121 5744
+ 121 5745
+ 121 5746
+ 121 5747
+ 121 5748
+ 5734 5749
+ 5734 5750
+ 5734 5751
+ 5734 5752
+ 5734 5753
+ 5734 5754
+ 5733 5755
+ 5733 5756
+ 5733 5757
+ 1 5758
+ 1 5759
+ 1 5760
+ 1 5761
+ 1 5762
+ 1 5763
+ 1 5764
+ 1 5765
+ 1 5766
+ 1 5767
+ 1 5768
+ 1 5769
+ 1 5770
+ 51 5771
+ 51 5772
+ 51 5773
+ 51 5774
+ 51 5775
+ 51 5776
+ 51 5777
+ 51 5778
+ 51 5779
+ 51 5780
+ 51 5781
+ 51 5782
+ 51 5783
+ 51 5784
= 1 5719
= 5719 1
+ 1 121
+ 51 5788
+ 51 5789
+ 121 121
+ 121 5791
+ 1 5792
+ 1 5793
+ 1 5794
+ 51 5795
+ 51 5796
+ 51 5797
+ 51 5798
+ 51 5799
+ 51 5800
+ 51 5801
* 5790 5802
+ 5 228
+ 51 5804
+ 51 5805
+ 228 228
+ 228 5807
+ 5 5808
+ 5 5809
+ 5 5810
+ 51 5811
+ 51 5812
+ 51 5813
+ 51 5814
+ 51 5815
+ 51 5816
+ 51 5817
* 5806 5818
= 5819 1
+ 5734 5746
+ 5734 5821
+ 5734 5822
+ 5734 5823
+ 5734 5824
+ 5734 5825
+ 5733 5826
+ 5733 5827
+ 5733 5828
+ 1 5829
+ 1 5830
+ 1 5831
+ 1 5832
+ 1 5833
+ 1 5834
+ 1 5835
+ 1 5836
+ 1 5837
+ 1 5838
+ 51 5839
+ 51 5840
+ 51 5841
+ 51 5842
+ 51 5843
+ 51 5844
+ 51 5845
+ 5802 5846
* 5 228
* 228 228
+ 5849 5849
+ 5849 5850
+ 228 5851
+ 228 5852
+ 228 5853
+ 228 5854
+ 228 5855
+ 228 5856
+ 228 5857
+ 228 5858
+ 228 5859
+ 228 5860
+ 5848 5861
+ 5848 5862
+ 5848 5863
+ 5848 5864
+ 5848 5865
+ 5848 5866
+ 4001 5867
+ 4001 5868
+ 4001 5869
+ 5 5870
+ 5 5871
+ 5 5872
+ 5 5873
+ 5 5874
+ 5 5875
+ 5 5876
+ 5 5877
+ 5 5878
+ 5 5879
+ 51 5880
+ 51 5881
+ 51 5882
+ 51 5883
+ 51 5884
+ 51 5885
+ 51 5886
+ 5818 5887
= 5888 1
+ 5801 5846
+ 51 5890
+ 5817 5887
+ 51 5892
= 5893 212
= 5892 1
+ 5800 5846
+ 51 5896
+ 5816 5887
+ 51 5898
= 5899 212
= 5898 1
+ 5799 5846
+ 51 5902
+ 5815 5887
+ 51 5904
= 5905 212
= 5904 1
+ 5798 5846
+ 51 5908
+ 5814 5887
+ 51 5910
= 5911 212
= 5910 1
+ 5797 5846
+ 51 5914
+ 5813 5887
+ 51 5916
= 5917 212
= 5916 1
+ 5796 5846
+ 51 5920
+ 5812 5887
+ 51 5922
= 5923 212
= 5922 1
+ 5795 5846
+ 51 5926
+ 5811 5887
+ 51 5928
= 5929 212
= 5928 1
+ 51 5770
+ 51 5932
+ 51 5933
+ 51 5934
+ 51 5935
+ 51 5936
+ 51 5937
+ 1 5938
+ 228 5861
+ 228 5940
+ 228 5941
+ 5848 5942
+ 5848 5943
+ 5848 5944
+ 5848 5945
+ 5848 5946
+ 5848 5947
+ 4001 5948
+ 4001 5949
+ 4001 5950
+ 5 5951
+ 5 5952
+ 5 5953
+ 5 5954
+ 5 5955
+ 5 5956
+ 5 5957
+ 5 5958
+ 5 5959
+ 5 5960
+ 5 5961
+ 5 5962
+ 51 5963
+ 51 5964
+ 51 5965
+ 51 5966
+ 51 5967
+ 51 5968
+ 51 5969
+ 5 5970
= 5971 1
+ 1 5937
+ 51 5973
+ 5 5969
+ 51 5975
= 5976 212
= 5975 1
+ 1 5936
+ 51 5979
+ 5 5968
+ 51 5981
= 5982 212
= 5981 1
+ 1 5935
+ 51 5985
+ 5 5967
+ 51 5987
= 5988 212
= 5987 1
+ 1 5934
+ 51 5991
+ 5 5966
+ 51 5993
= 5994 212
= 5993 1
+ 1 5933
+ 51 5997
+ 5 5965
+ 51 5999
= 6000 212
= 5999 1
+ 1 5932
+ 51 6003
+ 5 5964
+ 51 6005
= 6006 212
+ 5 212
= 6008 1350
spec 34 1 414
spec 33 51 6010
spec 6009 5770 6011
refl 6004
law 6013
subst 6007 6003 5772 6012 6014
spec 6009 5932 6011
subst 6002 6004 5773 6015 6016
refl 5998
law 6018
subst 6001 5997 5773 6017 6019
spec 6009 5933 6011
subst 5996 5998 5774 6020 6021
refl 5992
law 6023
subst 5995 5991 5774 6022 6024
spec 6009 5934 6011
subst 5990 5992 5775 6025 6026
refl 5986
law 6028
subst 5989 5985 5775 6027 6029
spec 6009 5935 6011
subst 5984 5986 5776 6030 6031
refl 5980
law 6033
subst 5983 5979 5776 6032 6034
spec 6009 5936 6011
subst 5978 5980 5777 6035 6036
refl 5974
law 6038
subst 5977 5973 5777 6037 6039
spec 6009 5937 6011
subst 5972 5974 5778 6040 6041
+ 5794 5846
+ 1 6043
+ 5810 5887
+ 5 6045
= 6046 8
= 6045 1
+ 51 5769
+ 51 6049
+ 51 6050
+ 51 6051
+ 51 6052
+ 51 6053
+ 51 6054
+ 1 6055
+ 51 5962
+ 51 6057
+ 51 6058
+ 51 6059
+ 51 6060
+ 51 6061
+ 51 6062
+ 5 6063
= 6064 1
+ 1 6054
+ 51 6066
+ 5 6062
+ 51 6068
= 6069 212
= 6068 1
+ 1 6053
+ 51 6072
+ 5 6061
+ 51 6074
= 6075 212
= 6074 1
+ 1 6052
+ 51 6078
+ 5 6060
+ 51 6080
= 6081 212
= 6080 1
+ 1 6051
+ 51 6084
+ 5 6059
+ 51 6086
= 6087 212
= 6086 1
+ 1 6050
+ 51 6090
+ 5 6058
+ 51 6092
= 6093 212
= 6092 1
+ 1 6049
+ 51 6096
+ 5 6057
+ 51 6098
= 6099 212
spec 6009 5769 6011
refl 6097
law 6102
subst 6100 6096 5932 6101 6103
spec 6009 6049 6011
subst 6095 6097 5933 6104 6105
refl 6091
law 6107
subst 6094 6090 5933 6106 6108
spec 6009 6050 6011
subst 6089 6091 5934 6109 6110
refl 6085
law 6112
subst 6088 6084 5934 6111 6113
spec 6009 6051 6011
subst 6083 6085 5935 6114 6115
refl 6079
law 6117
subst 6082 6078 5935 6116 6118
spec 6009 6052 6011
subst 6077 6079 5936 6119 6120
refl 6073
law 6122
subst 6076 6072 5936 6121 6123
spec 6009 6053 6011
subst 6071 6073 5937 6124 6125
refl 6067
law 6127
subst 6070 6066 5937 6126 6128
spec 6009 6054 6011
subst 6065 6067 5938 6129 6130
+ 5793 5846
+ 1 6132
+ 5809 5887
+ 5 6134
= 6135 8
= 6134 1
+ 51 5768
+ 51 6138
+ 51 6139
+ 51 6140
+ 51 6141
+ 51 6142
+ 51 6143
+ 1 6144
+ 51 5961
+ 51 6146
+ 51 6147
+ 51 6148
+ 51 6149
+ 51 6150
+ 51 6151
+ 5 6152
= 6153 1
+ 1 6143
+ 51 6155
+ 5 6151
+ 51 6157
= 6158 212
= 6157 1
+ 1 6142
+ 51 6161
+ 5 6150
+ 51 6163
= 6164 212
= 6163 1
+ 1 6141
+ 51 6167
+ 5 6149
+ 51 6169
= 6170 212
= 6169 1
+ 1 6140
+ 51 6173
+ 5 6148
+ 51 6175
= 6176 212
= 6175 1
+ 1 6139
+ 51 6179
+ 5 6147
+ 51 6181
= 6182 212
= 6181 1
+ 1 6138
+ 51 6185
+ 5 6146
+ 51 6187
= 6188 212
spec 6009 5768 6011
refl 6186
law 6191
subst 6189 6185 6049 6190 6192
spec 6009 6138 6011
subst 6184 6186 6050 6193 6194
refl 6180
law 6196
subst 6183 6179 6050 6195 6197
spec 6009 6139 6011
subst 6178 6180 6051 6198 6199
refl 6174
law 6201
subst 6177 6173 6051 6200 6202
spec 6009 6140 6011
subst 6172 6174 6052 6203 6204
refl 6168
law 6206
subst 6171 6167 6052 6205 6207
spec 6009 6141 6011
subst 6166 6168 6053 6208 6209
refl 6162
law 6211
subst 6165 6161 6053 6210 6212
spec 6009 6142 6011
subst 6160 6162 6054 6213 6214
refl 6156
law 6216
subst 6159 6155 6054 6215 6217
spec 6009 6143 6011
subst 6154 6156 6055 6218 6219
+ 5792 5846
+ 1 6221
+ 5808 5887
+ 5 6223
= 6224 8
= 6223 1
+ 5734 5748
+ 5734 6227
+ 5734 6228
+ 5734 6229
+ 5734 6230
+ 5734 6231
+ 5733 6232
+ 5733 6233
+ 5733 6234
+ 1 6235
+ 1 6236
+ 1 6237
+ 1 6238
+ 1 6239
+ 1 6240
+ 1 6241
+ 1 6242
+ 1 6243
+ 1 6244
+ 51 6245
+ 51 6246
+ 51 6247
+ 51 6248
+ 51 6249
+ 51 6250
+ 51 6251
+ 121 6252
+ 5848 5941
+ 5848 6254
+ 5848 6255
+ 5848 6256
+ 5848 6257
+ 5848 6258
+ 4001 6259
+ 4001 6260
+ 4001 6261
+ 5 6262
+ 5 6263
+ 5 6264
+ 5 6265
+ 5 6266
+ 5 6267
+ 5 6268
+ 5 6269
+ 5 6270
+ 5 6271
+ 51 6272
+ 51 6273
+ 51 6274
+ 51 6275
+ 51 6276
+ 51 6277
+ 51 6278
+ 228 6279
= 6280 1
+ 121 6251
+ 51 6282
+ 228 6278
+ 51 6284
= 6285 212
= 6284 1
+ 121 6250
+ 51 6288
+ 228 6277
+ 51 6290
= 6291 212
= 6290 1
+ 121 6249
+ 51 6294
+ 228 6276
+ 51 6296
= 6297 212
= 6296 1
+ 121 6248
+ 51 6300
+ 228 6275
+ 51 6302
= 6303 212
= 6302 1
+ 121 6247
+ 51 6306
+ 228 6274
+ 51 6308
= 6309 212
= 6308 1
+ 121 6246
+ 51 6312
+ 228 6273
+ 51 6314
= 6315 212
= 6314 1
+ 121 6245
+ 51 6318
+ 228 6272
+ 51 6320
= 6321 212
= 6320 1
+ 121 6244
+ 1 6324
+ 228 6271
+ 5 6326
= 6327 8
= 6326 1
+ 121 6243
+ 1 6330
+ 228 6270
+ 5 6332
= 6333 8
= 6332 1
+ 121 6242
+ 1 6336
+ 228 6269
+ 5 6338
= 6339 8
= 6338 1
+ 121 6241
+ 1 6342
+ 228 6268
+ 5 6344
= 6345 8
= 6344 1
+ 121 6240
+ 1 6348
+ 228 6267
+ 5 6350
= 6351 8
= 6350 1
+ 121 6239
+ 1 6354
+ 228 6266
+ 5 6356
= 6357 8
= 6356 1
+ 121 6238
+ 1 6360
+ 228 6265
+ 5 6362
= 6363 8
= 6362 1
+ 121 6237
+ 1 6366
+ 228 6264
+ 5 6368
= 6369 8
= 6368 1
+ 121 6236
+ 1 6372
+ 228 6263
+ 5 6374
= 6375 8
= 6374 1
+ 121 6235
+ 1 6378
+ 228 6262
+ 5 6380
= 6381 8
= 6380 1
+ 121 6234
+ 5733 6384
+ 228 6261
+ 4001 6386
+ 4001 1
= 6387 6388
= 6386 1
+ 121 6233
+ 5733 6391
+ 228 6260
+ 4001 6393
= 6394 6388
= 6393 1
+ 121 6232
+ 5733 6397
+ 228 6259
+ 4001 6399
= 6400 6388
= 6399 1
+ 121 6231
+ 5734 6403
+ 228 6258
+ 5848 6405
+ 5848 1
= 6406 6407
= 6405 1
+ 121 6230
+ 5734 6410
+ 228 6257
+ 5848 6412
= 6413 6407
= 6412 1
+ 121 6229
+ 5734 6416
+ 228 6256
+ 5848 6418
= 6419 6407
= 6418 1
+ 121 6228
+ 5734 6422
+ 228 6255
+ 5848 6424
= 6425 6407
= 6424 1
+ 121 6227
+ 5734 6428
+ 228 6254
+ 5848 6430
= 6431 6407
+ 228 6407
+ 5848 605
= 6433 6434
+ 536 8
+ 5 611
= 6436 6437
all 6438
spec 34 121 414
spec 6439 5734 6440
spec 6435 5748 6441
refl 6429
law 6443
subst 6432 6428 5750 6442 6444
spec 6435 6227 6441
subst 6427 6429 5751 6445 6446
refl 6423
law 6448
subst 6426 6422 5751 6447 6449
spec 6435 6228 6441
subst 6421 6423 5752 6450 6451
refl 6417
law 6453
subst 6420 6416 5752 6452 6454
spec 6435 6229 6441
subst 6415 6417 5753 6455 6456
refl 6411
law 6458
subst 6414 6410 5753 6457 6459
spec 6435 6230 6441
subst 6409 6411 5754 6460 6461
refl 6404
law 6463
subst 6408 6403 5754 6462 6464
spec 6435 6231 6441
subst 6402 6404 5755 6465 6466
refl 6398
law 6468
subst 6401 6397 5755 6467 6469
+ 228 6388
+ 4001 605
= 6471 6472
spec 6439 5733 6440
spec 6473 6232 6474
subst 6396 6398 5756 6470 6475
refl 6392
law 6477
subst 6395 6391 5756 6476 6478
spec 6473 6233 6474
subst 6390 6392 5757 6479 6480
refl 6385
law 6482
subst 6389 6384 5757 6481 6483
spec 6473 6234 6474
subst 6383 6385 5758 6484 6485
refl 6379
law 6487
subst 6382 6378 5758 6486 6488
+ 228 8
+ 5 605
= 6490 6491
spec 6439 1 6440
spec 6492 6235 6493
subst 6377 6379 5759 6489 6494
refl 6373
law 6496
subst 6376 6372 5759 6495 6497
spec 6492 6236 6493
subst 6371 6373 5760 6498 6499
refl 6367
law 6501
subst 6370 6366 5760 6500 6502
spec 6492 6237 6493
subst 6365 6367 5761 6503 6504
refl 6361
law 6506
subst 6364 6360 5761 6505 6507
spec 6492 6238 6493
subst 6359 6361 5762 6508 6509
refl 6355
law 6511
subst 6358 6354 5762 6510 6512
spec 6492 6239 6493
subst 6353 6355 5763 6513 6514
refl 6349
law 6516
subst 6352 6348 5763 6515 6517
spec 6492 6240 6493
subst 6347 6349 5764 6518 6519
refl 6343
law 6521
subst 6346 6342 5764 6520 6522
spec 6492 6241 6493
subst 6341 6343 5765 6523 6524
refl 6337
law 6526
subst 6340 6336 5765 6525 6527
spec 6492 6242 6493
subst 6335 6337 5766 6528 6529
refl 6331
law 6531
subst 6334 6330 5766 6530 6532
spec 6492 6243 6493
subst 6329 6331 5767 6533 6534
refl 6325
law 6536
subst 6328 6324 5767 6535 6537
spec 6492 6244 6493
subst 6323 6325 5768 6538 6539
refl 6319
law 6541
subst 6322 6318 5768 6540 6542
+ 228 212
+ 51 605
= 6544 6545
spec 6439 51 6440
spec 6546 6245 6547
subst 6317 6319 6138 6543 6548
refl 6313
law 6550
subst 6316 6312 6138 6549 6551
spec 6546 6246 6547
subst 6311 6313 6139 6552 6553
refl 6307
law 6555
subst 6310 6306 6139 6554 6556
spec 6546 6247 6547
subst 6305 6307 6140 6557 6558
refl 6301
law 6560
subst 6304 6300 6140 6559 6561
spec 6546 6248 6547
subst 6299 6301 6141 6562 6563
refl 6295
law 6565
subst 6298 6294 6141 6564 6566
spec 6546 6249 6547
subst 6293 6295 6142 6567 6568
refl 6289
law 6570
subst 6292 6288 6142 6569 6571
spec 6546 6250 6547
subst 6287 6289 6143 6572 6573
refl 6283
law 6575
subst 6286 6282 6143 6574 6576
spec 6546 6251 6547
subst 6281 6283 6144 6577 6578
+ 5791 5846
+ 121 6580
+ 5807 5887
+ 228 6582
= 6583 605
= 6582 1
+ 5734 5747
+ 5734 6586
+ 5734 6587
+ 5734 6588
+ 5734 6589
+ 5734 6590
+ 5733 6591
+ 5733 6592
+ 5733 6593
+ 1 6594
+ 1 6595
+ 1 6596
+ 1 6597
+ 1 6598
+ 1 6599
+ 1 6600
+ 1 6601
+ 1 6602
+ 1 6603
+ 51 6604
+ 51 6605
+ 51 6606
+ 51 6607
+ 51 6608
+ 51 6609
+ 51 6610
+ 121 6611
+ 5848 5940
+ 5848 6613
+ 5848 6614
+ 5848 6615
+ 5848 6616
+ 5848 6617
+ 4001 6618
+ 4001 6619
+ 4001 6620
+ 5 6621
+ 5 6622
+ 5 6623
+ 5 6624
+ 5 6625
+ 5 6626
+ 5 6627
+ 5 6628
+ 5 6629
+ 5 6630
+ 51 6631
+ 51 6632
+ 51 6633
+ 51 6634
+ 51 6635
+ 51 6636
+ 51 6637
+ 228 6638
= 6639 1
+ 121 6610
+ 51 6641
+ 228 6637
+ 51 6643
= 6644 212
= 6643 1
+ 121 6609
+ 51 6647
+ 228 6636
+ 51 6649
= 6650 212
= 6649 1
+ 121 6608
+ 51 6653
+ 228 6635
+ 51 6655
= 6656 212
= 6655 1
+ 121 6607
+ 51 6659
+ 228 6634
+ 51 6661
= 6662 212
= 6661 1
+ 121 6606
+ 51 6665
+ 228 6633
+ 51 6667
= 6668 212
= 6667 1
+ 121 6605
+ 51 6671
+ 228 6632
+ 51 6673
= 6674 212
= 6673 1
+ 121 6604
+ 51 6677
+ 228 6631
+ 51 6679
= 6680 212
= 6679 1
+ 121 6603
+ 1 6683
+ 228 6630
+ 5 6685
= 6686 8
= 6685 1
+ 121 6602
+ 1 6689
+ 228 6629
+ 5 6691
= 6692 8
= 6691 1
+ 121 6601
+ 1 6695
+ 228 6628
+ 5 6697
= 6698 8
= 6697 1
+ 121 6600
+ 1 6701
+ 228 6627
+ 5 6703
= 6704 8
= 6703 1
+ 121 6599
+ 1 6707
+ 228 6626
+ 5 6709
= 6710 8
= 6709 1
+ 121 6598
+ 1 6713
+ 228 6625
+ 5 6715
= 6716 8
= 6715 1
+ 121 6597
+ 1 6719
+ 228 6624
+ 5 6721
= 6722 8
= 6721 1
+ 121 6596
+ 1 6725
+ 228 6623
+ 5 6727
= 6728 8
= 6727 1
+ 121 6595
+ 1 6731
+ 228 6622
+ 5 6733
= 6734 8
= 6733 1
+ 121 6594
+ 1 6737
+ 228 6621
+ 5 6739
= 6740 8
= 6739 1
+ 121 6593
+ 5733 6743
+ 228 6620
+ 4001 6745
= 6746 6388
= 6745 1
+ 121 6592
+ 5733 6749
+ 228 6619
+ 4001 6751
= 6752 6388
= 6751 1
+ 121 6591
+ 5733 6755
+ 228 6618
+ 4001 6757
= 6758 6388
= 6757 1
+ 121 6590
+ 5734 6761
+ 228 6617
+ 5848 6763
= 6764 6407
= 6763 1
+ 121 6589
+ 5734 6767
+ 228 6616
+ 5848 6769
= 6770 6407
= 6769 1
+ 121 6588
+ 5734 6773
+ 228 6615
+ 5848 6775
= 6776 6407
= 6775 1
+ 121 6587
+ 5734 6779
+ 228 6614
+ 5848 6781
= 6782 6407
= 6781 1
+ 121 6586
+ 5734 6785
+ 228 6613
+ 5848 6787
= 6788 6407
spec 6435 5747 6441
refl 6786
law 6791
subst 6789 6785 6227 6790 6792
spec 6435 6586 6441
subst 6784 6786 6228 6793 6794
refl 6780
law 6796
subst 6783 6779 6228 6795 6797
spec 6435 6587 6441
subst 6778 6780 6229 6798 6799
refl 6774
law 6801
subst 6777 6773 6229 6800 6802
spec 6435 6588 6441
subst 6772 6774 6230 6803 6804
refl 6768
law 6806
subst 6771 6767 6230 6805 6807
spec 6435 6589 6441
subst 6766 6768 6231 6808 6809
refl 6762
law 6811
subst 6765 6761 6231 6810 6812
spec 6435 6590 6441
subst 6760 6762 6232 6813 6814
refl 6756
law 6816
subst 6759 6755 6232 6815 6817
spec 6473 6591 6474
subst 6754 6756 6233 6818 6819
refl 6750
law 6821
subst 6753 6749 6233 6820 6822
spec 6473 6592 6474
subst 6748 6750 6234 6823 6824
refl 6744
law 6826
subst 6747 6743 6234 6825 6827
spec 6473 6593 6474
subst 6742 6744 6235 6828 6829
refl 6738
law 6831
subst 6741 6737 6235 6830 6832
spec 6492 6594 6493
subst 6736 6738 6236 6833 6834
refl 6732
law 6836
subst 6735 6731 6236 6835 6837
spec 6492 6595 6493
subst 6730 6732 6237 6838 6839
refl 6726
law 6841
subst 6729 6725 6237 6840 6842
spec 6492 6596 6493
subst 6724 6726 6238 6843 6844
refl 6720
law 6846
subst 6723 6719 6238 6845 6847
spec 6492 6597 6493
subst 6718 6720 6239 6848 6849
refl 6714
law 6851
subst 6717 6713 6239 6850 6852
spec 6492 6598 6493
subst 6712 6714 6240 6853 6854
refl 6708
law 6856
subst 6711 6707 6240 6855 6857
spec 6492 6599 6493
subst 6706 6708 6241 6858 6859
refl 6702
law 6861
subst 6705 6701 6241 6860 6862
spec 6492 6600 6493
subst 6700 6702 6242 6863 6864
refl 6696
law 6866
subst 6699 6695 6242 6865 6867
spec 6492 6601 6493
subst 6694 6696 6243 6868 6869
refl 6690
law 6871
subst 6693 6689 6243 6870 6872
spec 6492 6602 6493
subst 6688 6690 6244 6873 6874
refl 6684
law 6876
subst 6687 6683 6244 6875 6877
spec 6492 6603 6493
subst 6682 6684 6245 6878 6879
refl 6678
law 6881
subst 6681 6677 6245 6880 6882
spec 6546 6604 6547
subst 6676 6678 6246 6883 6884
refl 6672
law 6886
subst 6675 6671 6246 6885 6887
spec 6546 6605 6547
subst 6670 6672 6247 6888 6889
refl 6666
law 6891
subst 6669 6665 6247 6890 6892
spec 6546 6606 6547
subst 6664 6666 6248 6893 6894
refl 6660
law 6896
subst 6663 6659 6248 6895 6897
spec 6546 6607 6547
subst 6658 6660 6249 6898 6899
refl 6654
law 6901
subst 6657 6653 6249 6900 6902
spec 6546 6608 6547
subst 6652 6654 6250 6903 6904
refl 6648
law 6906
subst 6651 6647 6250 6905 6907
spec 6546 6609 6547
subst 6646 6648 6251 6908 6909
refl 6642
law 6911
subst 6645 6641 6251 6910 6912
spec 6546 6610 6547
subst 6640 6642 6252 6913 6914
+ 121 5846
+ 121 6916
+ 228 5887
+ 228 6918
= 6919 605
= 6918 1
+ 121 5845
+ 51 6922
+ 228 5886
+ 51 6924
= 6925 212
= 6924 1
+ 121 5844
+ 51 6928
+ 228 5885
+ 51 6930
= 6931 212
= 6930 1
+ 121 5843
+ 51 6934
+ 228 5884
+ 51 6936
= 6937 212
= 6936 1
+ 121 5842
+ 51 6940
+ 228 5883
+ 51 6942
= 6943 212
= 6942 1
+ 121 5841
+ 51 6946
+ 228 5882
+ 51 6948
= 6949 212
= 6948 1
+ 121 5840
+ 51 6952
+ 228 5881
+ 51 6954
= 6955 212
= 6954 1
+ 121 5839
+ 51 6958
+ 228 5880
+ 51 6960
= 6961 212
= 6960 1
+ 121 5838
+ 1 6964
+ 228 5879
+ 5 6966
= 6967 8
= 6966 1
+ 121 5837
+ 1 6970
+ 228 5878
+ 5 6972
= 6973 8
= 6972 1
+ 121 5836
+ 1 6976
+ 228 5877
+ 5 6978
= 6979 8
= 6978 1
+ 121 5835
+ 1 6982
+ 228 5876
+ 5 6984
= 6985 8
= 6984 1
+ 121 5834
+ 1 6988
+ 228 5875
+ 5 6990
= 6991 8
= 6990 1
+ 121 5833
+ 1 6994
+ 228 5874
+ 5 6996
= 6997 8
= 6996 1
+ 121 5832
+ 1 7000
+ 228 5873
+ 5 7002
= 7003 8
= 7002 1
+ 121 5831
+ 1 7006
+ 228 5872
+ 5 7008
= 7009 8
= 7008 1
+ 121 5830
+ 1 7012
+ 228 5871
+ 5 7014
= 7015 8
= 7014 1
+ 121 5829
+ 1 7018
+ 228 5870
+ 5 7020
= 7021 8
= 7020 1
+ 121 5828
+ 5733 7024
+ 228 5869
+ 4001 7026
= 7027 6388
= 7026 1
+ 121 5827
+ 5733 7030
+ 228 5868
+ 4001 7032
= 7033 6388
= 7032 1
+ 121 5826
+ 5733 7036
+ 228 5867
+ 4001 7038
= 7039 6388
= 7038 1
+ 121 5825
+ 5734 7042
+ 228 5866
+ 5848 7044
= 7045 6407
= 7044 1
+ 121 5824
+ 5734 7048
+ 228 5865
+ 5848 7050
= 7051 6407
= 7050 1
+ 121 5823
+ 5734 7054
+ 228 5864
+ 5848 7056
= 7057 6407
= 7056 1
+ 121 5822
+ 5734 7060
+ 228 5863
+ 5848 7062
= 7063 6407
= 7062 1
+ 121 5821
+ 5734 7066
+ 228 5862
+ 5848 7068
= 7069 6407
spec 6435 5746 6441
refl 7067
law 7072
subst 7070 7066 6586 7071 7073
spec 6435 5821 6441
subst 7065 7067 6587 7074 7075
refl 7061
law 7077
subst 7064 7060 6587 7076 7078
spec 6435 5822 6441
subst 7059 7061 6588 7079 7080
refl 7055
law 7082
subst 7058 7054 6588 7081 7083
spec 6435 5823 6441
subst 7053 7055 6589 7084 7085
refl 7049
law 7087
subst 7052 7048 6589 7086 7088
spec 6435 5824 6441
subst 7047 7049 6590 7089 7090
refl 7043
law 7092
subst 7046 7042 6590 7091 7093
spec 6435 5825 6441
subst 7041 7043 6591 7094 7095
refl 7037
law 7097
subst 7040 7036 6591 7096 7098
spec 6473 5826 6474
subst 7035 7037 6592 7099 7100
refl 7031
law 7102
subst 7034 7030 6592 7101 7103
spec 6473 5827 6474
subst 7029 7031 6593 7104 7105
refl 7025
law 7107
subst 7028 7024 6593 7106 7108
spec 6473 5828 6474
subst 7023 7025 6594 7109 7110
refl 7019
law 7112
subst 7022 7018 6594 7111 7113
spec 6492 5829 6493
subst 7017 7019 6595 7114 7115
refl 7013
law 7117
subst 7016 7012 6595 7116 7118
spec 6492 5830 6493
subst 7011 7013 6596 7119 7120
refl 7007
law 7122
subst 7010 7006 6596 7121 7123
spec 6492 5831 6493
subst 7005 7007 6597 7124 7125
refl 7001
law 7127
subst 7004 7000 6597 7126 7128
spec 6492 5832 6493
subst 6999 7001 6598 7129 7130
refl 6995
law 7132
subst 6998 6994 6598 7131 7133
spec 6492 5833 6493
subst 6993 6995 6599 7134 7135
refl 6989
law 7137
subst 6992 6988 6599 7136 7138
spec 6492 5834 6493
subst 6987 6989 6600 7139 7140
refl 6983
law 7142
subst 6986 6982 6600 7141 7143
spec 6492 5835 6493
subst 6981 6983 6601 7144 7145
refl 6977
law 7147
subst 6980 6976 6601 7146 7148
spec 6492 5836 6493
subst 6975 6977 6602 7149 7150
refl 6971
law 7152
subst 6974 6970 6602 7151 7153
spec 6492 5837 6493
subst 6969 6971 6603 7154 7155
refl 6965
law 7157
subst 6968 6964 6603 7156 7158
spec 6492 5838 6493
subst 6963 6965 6604 7159 7160
refl 6959
law 7162
subst 6962 6958 6604 7161 7163
spec 6546 5839 6547
subst 6957 6959 6605 7164 7165
refl 6953
law 7167
subst 6956 6952 6605 7166 7168
spec 6546 5840 6547
subst 6951 6953 6606 7169 7170
refl 6947
law 7172
subst 6950 6946 6606 7171 7173
spec 6546 5841 6547
subst 6945 6947 6607 7174 7175
refl 6941
law 7177
subst 6944 6940 6607 7176 7178
spec 6546 5842 6547
subst 6939 6941 6608 7179 7180
refl 6935
law 7182
subst 6938 6934 6608 7181 7183
spec 6546 5843 6547
subst 6933 6935 6609 7184 7185
refl 6929
law 7187
subst 6932 6928 6609 7186 7188
spec 6546 5844 6547
subst 6927 6929 6610 7189 7190
refl 6923
law 7192
subst 6926 6922 6610 7191 7193
spec 6546 5845 6547
subst 6921 6923 6611 7194 7195
refl 6917
law 7197
subst 6920 6916 6611 7196 7198
+ 5807 1
+ 228 605
= 7200 7201
+ 536 5
+ 7203 1
= 7204 6436
all 7205
spec 23 121 414
spec 7206 121 7207
spec 7202 5846 7208
subst 6585 6917 6612 7199 7209
subst 6585 6612 6252 6915 7210
refl 6581
law 7212
subst 6584 6580 6252 7211 7213
+ 5808 1
+ 228 7200
= 7215 7216
spec 7206 5791 7207
spec 7217 5846 7218
subst 6226 6581 6253 7214 7219
subst 6226 6253 6144 6579 7220
refl 6222
law 7222
subst 6225 6221 6144 7221 7223
+ 5809 1
+ 5 7215
= 7225 7226
spec 23 1 414
spec 22 5792 7228
spec 7227 5846 7229
subst 6137 6222 6145 7224 7230
subst 6137 6145 6055 6220 7231
refl 6133
law 7233
subst 6136 6132 6055 7232 7234
+ 5810 1
+ 5 7225
= 7236 7237
spec 22 5793 7228
spec 7238 5846 7239
subst 6048 6133 6056 7235 7240
subst 6048 6056 5938 6131 7241
refl 6044
law 7243
subst 6047 6043 5938 7242 7244
+ 5811 1
+ 5 7236
= 7246 7247
spec 22 5794 7228
spec 7248 5846 7249
subst 5931 6044 5939 7245 7250
subst 5931 5939 5778 6042 7251
refl 5927
law 7253
subst 5930 5926 5778 7252 7254
+ 5812 1
+ 51 7246
= 7256 7257
spec 1352 5795 1353
spec 7258 5846 7259
subst 5925 5927 5779 7255 7260
refl 5921
law 7262
subst 5924 5920 5779 7261 7263
+ 5813 1
+ 51 7256
= 7265 7266
spec 1352 5796 1353
spec 7267 5846 7268
subst 5919 5921 5780 7264 7269
refl 5915
law 7271
subst 5918 5914 5780 7270 7272
+ 5814 1
+ 51 7265
= 7274 7275
spec 1352 5797 1353
spec 7276 5846 7277
subst 5913 5915 5781 7273 7278
refl 5909
law 7280
subst 5912 5908 5781 7279 7281
+ 5815 1
+ 51 7274
= 7283 7284
spec 1352 5798 1353
spec 7285 5846 7286
subst 5907 5909 5782 7282 7287
refl 5903
law 7289
subst 5906 5902 5782 7288 7290
+ 5816 1
+ 51 7283
= 7292 7293
spec 1352 5799 1353
spec 7294 5846 7295
subst 5901 5903 5783 7291 7296
refl 5897
law 7298
subst 5900 5896 5783 7297 7299
+ 5817 1
+ 51 7292
= 7301 7302
spec 1352 5800 1353
spec 7303 5846 7304
subst 5895 5897 5784 7300 7305
refl 5891
law 7307
subst 5894 5890 5784 7306 7308
+ 5818 1
+ 51 7301
= 7310 7311
spec 1352 5801 1353
spec 7312 5846 7313
subst 5889 5891 5785 7309 7314
* 51 5802
* 5789 5802
+ 7316 7317
* 51 5818
* 5805 5818
+ 7319 7320
= 7321 1
+ 5802 7317
+ 5818 7320
= 7324 7310
= 7320 1
+ 5734 5743
+ 5734 7327
+ 5734 7328
+ 5734 7329
+ 5734 7330
+ 5734 7331
+ 5733 7332
+ 5733 7333
+ 5733 7334
+ 1 7335
+ 1 7336
+ 1 7337
+ 1 7338
+ 1 7339
+ 1 7340
+ 1 7341
+ 5802 7342
+ 5848 5858
+ 5848 7344
+ 5848 7345
+ 5848 7346
+ 5848 7347
+ 5848 7348
+ 4001 7349
+ 4001 7350
+ 4001 7351
+ 5 7352
+ 5 7353
+ 5 7354
+ 5 7355
+ 5 7356
+ 5 7357
+ 5 7358
+ 5818 7359
= 7360 1
+ 5801 7342
+ 51 7362
+ 5817 7359
+ 51 7364
= 7365 212
= 7364 1
+ 5800 7342
+ 51 7368
+ 5816 7359
+ 51 7370
= 7371 212
= 7370 1
+ 5799 7342
+ 51 7374
+ 5815 7359
+ 51 7376
= 7377 212
= 7376 1
+ 5798 7342
+ 51 7380
+ 5814 7359
+ 51 7382
= 7383 212
= 7382 1
+ 5797 7342
+ 51 7386
+ 5813 7359
+ 51 7388
= 7389 212
= 7388 1
+ 5796 7342
+ 51 7392
+ 5812 7359
+ 51 7394
= 7395 212
= 7394 1
+ 5795 7342
+ 51 7398
+ 5811 7359
+ 51 7400
= 7401 212
= 7400 1
+ 5794 7342
+ 1 7404
+ 5810 7359
+ 5 7406
= 7407 8
= 7406 1
+ 5793 7342
+ 1 7410
+ 5809 7359
+ 5 7412
= 7413 8
= 7412 1
+ 5792 7342
+ 1 7416
+ 5808 7359
+ 5 7418
= 7419 8
= 7418 1
+ 5734 5745
+ 5734 7422
+ 5734 7423
+ 5734 7424
+ 5734 7425
+ 5734 7426
+ 5733 7427
+ 5733 7428
+ 5733 7429
+ 1 7430
+ 1 7431
+ 1 7432
+ 1 7433
+ 1 7434
+ 1 7435
+ 1 7436
+ 121 7437
+ 5848 5860
+ 5848 7439
+ 5848 7440
+ 5848 7441
+ 5848 7442
+ 5848 7443
+ 4001 7444
+ 4001 7445
+ 4001 7446
+ 5 7447
+ 5 7448
+ 5 7449
+ 5 7450
+ 5 7451
+ 5 7452
+ 5 7453
+ 228 7454
= 7455 1
+ 121 7436
+ 1 7457
+ 228 7453
+ 5 7459
= 7460 8
= 7459 1
+ 121 7435
+ 1 7463
+ 228 7452
+ 5 7465
= 7466 8
= 7465 1
+ 121 7434
+ 1 7469
+ 228 7451
+ 5 7471
= 7472 8
= 7471 1
+ 121 7433
+ 1 7475
+ 228 7450
+ 5 7477
= 7478 8
= 7477 1
+ 121 7432
+ 1 7481
+ 228 7449
+ 5 7483
= 7484 8
= 7483 1
+ 121 7431
+ 1 7487
+ 228 7448
+ 5 7489
= 7490 8
= 7489 1
+ 121 7430
+ 1 7493
+ 228 7447
+ 5 7495
= 7496 8
= 7495 1
+ 121 7429
+ 5733 7499
+ 228 7446
+ 4001 7501
= 7502 6388
= 7501 1
+ 121 7428
+ 5733 7505
+ 228 7445
+ 4001 7507
= 7508 6388
= 7507 1
+ 121 7427
+ 5733 7511
+ 228 7444
+ 4001 7513
= 7514 6388
= 7513 1
+ 121 7426
+ 5734 7517
+ 228 7443
+ 5848 7519
= 7520 6407
= 7519 1
+ 121 7425
+ 5734 7523
+ 228 7442
+ 5848 7525
= 7526 6407
= 7525 1
+ 121 7424
+ 5734 7529
+ 228 7441
+ 5848 7531
= 7532 6407
= 7531 1
+ 121 7423
+ 5734 7535
+ 228 7440
+ 5848 7537
= 7538 6407
= 7537 1
+ 121 7422
+ 5734 7541
+ 228 7439
+ 5848 7543
= 7544 6407
spec 6435 5745 6441
refl 7542
law 7547
subst 7545 7541 5821 7546 7548
spec 6435 7422 6441
subst 7540 7542 5822 7549 7550
refl 7536
law 7552
subst 7539 7535 5822 7551 7553
spec 6435 7423 6441
subst 7534 7536 5823 7554 7555
refl 7530
law 7557
subst 7533 7529 5823 7556 7558
spec 6435 7424 6441
subst 7528 7530 5824 7559 7560
refl 7524
law 7562
subst 7527 7523 5824 7561 7563
spec 6435 7425 6441
subst 7522 7524 5825 7564 7565
refl 7518
law 7567
subst 7521 7517 5825 7566 7568
spec 6435 7426 6441
subst 7516 7518 5826 7569 7570
refl 7512
law 7572
subst 7515 7511 5826 7571 7573
spec 6473 7427 6474
subst 7510 7512 5827 7574 7575
refl 7506
law 7577
subst 7509 7505 5827 7576 7578
spec 6473 7428 6474
subst 7504 7506 5828 7579 7580
refl 7500
law 7582
subst 7503 7499 5828 7581 7583
spec 6473 7429 6474
subst 7498 7500 5829 7584 7585
refl 7494
law 7587
subst 7497 7493 5829 7586 7588
spec 6492 7430 6493
subst 7492 7494 5830 7589 7590
refl 7488
law 7592
subst 7491 7487 5830 7591 7593
spec 6492 7431 6493
subst 7486 7488 5831 7594 7595
refl 7482
law 7597
subst 7485 7481 5831 7596 7598
spec 6492 7432 6493
subst 7480 7482 5832 7599 7600
refl 7476
law 7602
subst 7479 7475 5832 7601 7603
spec 6492 7433 6493
subst 7474 7476 5833 7604 7605
refl 7470
law 7607
subst 7473 7469 5833 7606 7608
spec 6492 7434 6493
subst 7468 7470 5834 7609 7610
refl 7464
law 7612
subst 7467 7463 5834 7611 7613
spec 6492 7435 6493
subst 7462 7464 5835 7614 7615
refl 7458
law 7617
subst 7461 7457 5835 7616 7618
spec 6492 7436 6493
subst 7456 7458 5836 7619 7620
+ 5791 7342
+ 121 7622
+ 5807 7359
+ 228 7624
= 7625 605
= 7624 1
+ 5734 5744
+ 5734 7628
+ 5734 7629
+ 5734 7630
+ 5734 7631
+ 5734 7632
+ 5733 7633
+ 5733 7634
+ 5733 7635
+ 1 7636
+ 1 7637
+ 1 7638
+ 1 7639
+ 1 7640
+ 1 7641
+ 1 7642
+ 121 7643
+ 5848 5859
+ 5848 7645
+ 5848 7646
+ 5848 7647
+ 5848 7648
+ 5848 7649
+ 4001 7650
+ 4001 7651
+ 4001 7652
+ 5 7653
+ 5 7654
+ 5 7655
+ 5 7656
+ 5 7657
+ 5 7658
+ 5 7659
+ 228 7660
= 7661 1
+ 121 7642
+ 1 7663
+ 228 7659
+ 5 7665
= 7666 8
= 7665 1
+ 121 7641
+ 1 7669
+ 228 7658
+ 5 7671
= 7672 8
= 7671 1
+ 121 7640
+ 1 7675
+ 228 7657
+ 5 7677
= 7678 8
= 7677 1
+ 121 7639
+ 1 7681
+ 228 7656
+ 5 7683
= 7684 8
= 7683 1
+ 121 7638
+ 1 7687
+ 228 7655
+ 5 7689
= 7690 8
= 7689 1
+ 121 7637
+ 1 7693
+ 228 7654
+ 5 7695
= 7696 8
= 7695 1
+ 121 7636
+ 1 7699
+ 228 7653
+ 5 7701
= 7702 8
= 7701 1
+ 121 7635
+ 5733 7705
+ 228 7652
+ 4001 7707
= 7708 6388
= 7707 1
+ 121 7634
+ 5733 7711
+ 228 7651
+ 4001 7713
= 7714 6388
= 7713 1
+ 121 7633
+ 5733 7717
+ 228 7650
+ 4001 7719
= 7720 6388
= 7719 1
+ 121 7632
+ 5734 7723
+ 228 7649
+ 5848 7725
= 7726 6407
= 7725 1
+ 121 7631
+ 5734 7729
+ 228 7648
+ 5848 7731
= 7732 6407
= 7731 1
+ 121 7630
+ 5734 7735
+ 228 7647
+ 5848 7737
= 7738 6407
= 7737 1
+ 121 7629
+ 5734 7741
+ 228 7646
+ 5848 7743
= 7744 6407
= 7743 1
+ 121 7628
+ 5734 7747
+ 228 7645
+ 5848 7749
= 7750 6407
spec 6435 5744 6441
refl 7748
law 7753
subst 7751 7747 7422 7752 7754
spec 6435 7628 6441
subst 7746 7748 7423 7755 7756
refl 7742
law 7758
subst 7745 7741 7423 7757 7759
spec 6435 7629 6441
subst 7740 7742 7424 7760 7761
refl 7736
law 7763
subst 7739 7735 7424 7762 7764
spec 6435 7630 6441
subst 7734 7736 7425 7765 7766
refl 7730
law 7768
subst 7733 7729 7425 7767 7769
spec 6435 7631 6441
subst 7728 7730 7426 7770 7771
refl 7724
law 7773
subst 7727 7723 7426 7772 7774
spec 6435 7632 6441
subst 7722 7724 7427 7775 7776
refl 7718
law 7778
subst 7721 7717 7427 7777 7779
spec 6473 7633 6474
subst 7716 7718 7428 7780 7781
refl 7712
law 7783
subst 7715 7711 7428 7782 7784
spec 6473 7634 6474
subst 7710 7712 7429 7785 7786
refl 7706
law 7788
subst 7709 7705 7429 7787 7789
spec 6473 7635 6474
subst 7704 7706 7430 7790 7791
refl 7700
law 7793
subst 7703 7699 7430 7792 7794
spec 6492 7636 6493
subst 7698 7700 7431 7795 7796
refl 7694
law 7798
subst 7697 7693 7431 7797 7799
spec 6492 7637 6493
subst 7692 7694 7432 7800 7801
refl 7688
law 7803
subst 7691 7687 7432 7802 7804
spec 6492 7638 6493
subst 7686 7688 7433 7805 7806
refl 7682
law 7808
subst 7685 7681 7433 7807 7809
spec 6492 7639 6493
subst 7680 7682 7434 7810 7811
refl 7676
law 7813
subst 7679 7675 7434 7812 7814
spec 6492 7640 6493
subst 7674 7676 7435 7815 7816
refl 7670
law 7818
subst 7673 7669 7435 7817 7819
spec 6492 7641 6493
subst 7668 7670 7436 7820 7821
refl 7664
law 7823
subst 7667 7663 7436 7822 7824
spec 6492 7642 6493
subst 7662 7664 7437 7825 7826
+ 121 7342
+ 121 7828
+ 228 7359
+ 228 7830
= 7831 605
= 7830 1
+ 121 7341
+ 1 7834
+ 228 7358
+ 5 7836
= 7837 8
= 7836 1
+ 121 7340
+ 1 7840
+ 228 7357
+ 5 7842
= 7843 8
= 7842 1
+ 121 7339
+ 1 7846
+ 228 7356
+ 5 7848
= 7849 8
= 7848 1
+ 121 7338
+ 1 7852
+ 228 7355
+ 5 7854
= 7855 8
= 7854 1
+ 121 7337
+ 1 7858
+ 228 7354
+ 5 7860
= 7861 8
= 7860 1
+ 121 7336
+ 1 7864
+ 228 7353
+ 5 7866
= 7867 8
= 7866 1
+ 121 7335
+ 1 7870
+ 228 7352
+ 5 7872
= 7873 8
= 7872 1
+ 121 7334
+ 5733 7876
+ 228 7351
+ 4001 7878
= 7879 6388
= 7878 1
+ 121 7333
+ 5733 7882
+ 228 7350
+ 4001 7884
= 7885 6388
= 7884 1
+ 121 7332
+ 5733 7888
+ 228 7349
+ 4001 7890
= 7891 6388
= 7890 1
+ 121 7331
+ 5734 7894
+ 228 7348
+ 5848 7896
= 7897 6407
= 7896 1
+ 121 7330
+ 5734 7900
+ 228 7347
+ 5848 7902
= 7903 6407
= 7902 1
+ 121 7329
+ 5734 7906
+ 228 7346
+ 5848 7908
= 7909 6407
= 7908 1
+ 121 7328
+ 5734 7912
+ 228 7345
+ 5848 7914
= 7915 6407
= 7914 1
+ 121 7327
+ 5734 7918
+ 228 7344
+ 5848 7920
= 7921 6407
spec 6435 5743 6441
refl 7919
law 7924
subst 7922 7918 7628 7923 7925
spec 6435 7327 6441
subst 7917 7919 7629 7926 7927
refl 7913
law 7929
subst 7916 7912 7629 7928 7930
spec 6435 7328 6441
subst 7911 7913 7630 7931 7932
refl 7907
law 7934
subst 7910 7906 7630 7933 7935
spec 6435 7329 6441
subst 7905 7907 7631 7936 7937
refl 7901
law 7939
subst 7904 7900 7631 7938 7940
spec 6435 7330 6441
subst 7899 7901 7632 7941 7942
refl 7895
law 7944
subst 7898 7894 7632 7943 7945
spec 6435 7331 6441
subst 7893 7895 7633 7946 7947
refl 7889
law 7949
subst 7892 7888 7633 7948 7950
spec 6473 7332 6474
subst 7887 7889 7634 7951 7952
refl 7883
law 7954
subst 7886 7882 7634 7953 7955
spec 6473 7333 6474
subst 7881 7883 7635 7956 7957
refl 7877
law 7959
subst 7880 7876 7635 7958 7960
spec 6473 7334 6474
subst 7875 7877 7636 7961 7962
refl 7871
law 7964
subst 7874 7870 7636 7963 7965
spec 6492 7335 6493
subst 7869 7871 7637 7966 7967
refl 7865
law 7969
subst 7868 7864 7637 7968 7970
spec 6492 7336 6493
subst 7863 7865 7638 7971 7972
refl 7859
law 7974
subst 7862 7858 7638 7973 7975
spec 6492 7337 6493
subst 7857 7859 7639 7976 7977
refl 7853
law 7979
subst 7856 7852 7639 7978 7980
spec 6492 7338 6493
subst 7851 7853 7640 7981 7982
refl 7847
law 7984
subst 7850 7846 7640 7983 7985
spec 6492 7339 6493
subst 7845 7847 7641 7986 7987
refl 7841
law 7989
subst 7844 7840 7641 7988 7990
spec 6492 7340 6493
subst 7839 7841 7642 7991 7992
refl 7835
law 7994
subst 7838 7834 7642 7993 7995
spec 6492 7341 6493
subst 7833 7835 7643 7996 7997
refl 7829
law 7999
subst 7832 7828 7643 7998 8000
spec 7202 7342 7208
subst 7627 7829 7644 8001 8002
subst 7627 7644 7437 7827 8003
refl 7623
law 8005
subst 7626 7622 7437 8004 8006
spec 7217 7342 7218
subst 7421 7623 7438 8007 8008
subst 7421 7438 5836 7621 8009
refl 7417
law 8011
subst 7420 7416 5836 8010 8012
spec 7227 7342 7229
subst 7415 7417 5837 8013 8014
refl 7411
law 8016
subst 7414 7410 5837 8015 8017
spec 7238 7342 7239
subst 7409 7411 5838 8018 8019
refl 7405
law 8021
subst 7408 7404 5838 8020 8022
spec 7248 7342 7249
subst 7403 7405 5839 8023 8024
refl 7399
law 8026
subst 7402 7398 5839 8025 8027
spec 7258 7342 7259
subst 7397 7399 5840 8028 8029
refl 7393
law 8031
subst 7396 7392 5840 8030 8032
spec 7267 7342 7268
subst 7391 7393 5841 8033 8034
refl 7387
law 8036
subst 7390 7386 5841 8035 8037
spec 7276 7342 7277
subst 7385 7387 5842 8038 8039
refl 7381
law 8041
subst 7384 7380 5842 8040 8042
spec 7285 7342 7286
subst 7379 7381 5843 8043 8044
refl 7375
law 8046
subst 7378 7374 5843 8045 8047
spec 7294 7342 7295
subst 7373 7375 5844 8048 8049
refl 7369
law 8051
subst 7372 7368 5844 8050 8052
spec 7303 7342 7304
subst 7367 7369 5845 8053 8054
refl 7363
law 8056
subst 7366 7362 5845 8055 8057
spec 7312 7342 7313
subst 7361 7363 5846 8058 8059
* 5788 5802
+ 7316 8061
* 5804 5818
+ 7319 8063
= 8064 1
+ 5802 8061
+ 5818 8063
= 8067 7310
= 8063 1
+ 5734 5734
+ 5734 8070
+ 5733 8071
+ 5733 8072
+ 5733 8073
+ 1 8074
+ 1 8075
+ 1 8076
+ 1 8077
+ 1 8078
+ 1 8079
+ 1 8080
+ 8081 7329
+ 5848 5848
+ 5848 8083
+ 4001 8084
+ 4001 8085
+ 4001 8086
+ 5 8087
+ 5 8088
+ 5 8089
+ 5 8090
+ 5 8091
+ 5 8092
+ 5 8093
+ 8094 7346
= 8095 1
+ 8080 7329
+ 1 8097
+ 8093 7346
+ 5 8099
= 8100 8
= 8099 1
+ 8079 7329
+ 1 8103
+ 8092 7346
+ 5 8105
= 8106 8
= 8105 1
+ 8078 7329
+ 1 8109
+ 8091 7346
+ 5 8111
= 8112 8
= 8111 1
+ 8077 7329
+ 1 8115
+ 8090 7346
+ 5 8117
= 8118 8
= 8117 1
+ 8076 7329
+ 1 8121
+ 8089 7346
+ 5 8123
= 8124 8
= 8123 1
+ 8075 7329
+ 1 8127
+ 8088 7346
+ 5 8129
= 8130 8
= 8129 1
+ 8074 7329
+ 1 8133
+ 8087 7346
+ 5 8135
= 8136 8
= 8135 1
+ 8073 7329
+ 5733 8139
+ 8086 7346
+ 4001 8141
= 8142 6388
= 8141 1
+ 8072 7329
+ 5733 8145
+ 8085 7346
+ 4001 8147
= 8148 6388
= 8147 1
+ 8071 7329
+ 5733 8151
+ 8084 7346
+ 4001 8153
= 8154 6388
= 8153 1
+ 8070 7329
+ 5734 8157
+ 8083 7346
+ 5848 8159
= 8160 6407
+ 8083 1
+ 5848 6407
= 8162 8163
* 17 536
+ 8165 5
+ 8166 1
+ 8165 8
= 8167 8168
all 8169
spec 23 5734 414
spec 8170 5734 8171
spec 8164 7329 8172
refl 8158
law 8174
subst 8161 8157 7331 8173 8175
+ 8084 1
+ 5848 8162
= 8177 8178
spec 8170 8070 8171
spec 8179 7329 8180
subst 8156 8158 7332 8176 8181
refl 8152
law 8183
subst 8155 8151 7332 8182 8184
+ 8085 1
+ 4001 8177
= 8186 8187
+ 1036 5
+ 8189 1
+ 1036 8
= 8190 8191
all 8192
spec 23 5733 414
spec 8193 8071 8194
spec 8188 7329 8195
subst 8150 8152 7333 8185 8196
refl 8146
law 8198
subst 8149 8145 7333 8197 8199
+ 8086 1
+ 4001 8186
= 8201 8202
spec 8193 8072 8194
spec 8203 7329 8204
subst 8144 8146 7334 8200 8205
refl 8140
law 8207
subst 8143 8139 7334 8206 8208
+ 8087 1
+ 4001 8201
= 8210 8211
spec 8193 8073 8194
spec 8212 7329 8213
subst 8138 8140 7335 8209 8214
refl 8134
law 8216
subst 8137 8133 7335 8215 8217
+ 8088 1
+ 5 8210
= 8219 8220
spec 22 8074 7228
spec 8221 7329 8222
subst 8132 8134 7336 8218 8223
refl 8128
law 8225
subst 8131 8127 7336 8224 8226
+ 8089 1
+ 5 8219
= 8228 8229
spec 22 8075 7228
spec 8230 7329 8231
subst 8126 8128 7337 8227 8232
refl 8122
law 8234
subst 8125 8121 7337 8233 8235
+ 8090 1
+ 5 8228
= 8237 8238
spec 22 8076 7228
spec 8239 7329 8240
subst 8120 8122 7338 8236 8241
refl 8116
law 8243
subst 8119 8115 7338 8242 8244
+ 8091 1
+ 5 8237
= 8246 8247
spec 22 8077 7228
spec 8248 7329 8249
subst 8114 8116 7339 8245 8250
refl 8110
law 8252
subst 8113 8109 7339 8251 8253
+ 8092 1
+ 5 8246
= 8255 8256
spec 22 8078 7228
spec 8257 7329 8258
subst 8108 8110 7340 8254 8259
refl 8104
law 8261
subst 8107 8103 7340 8260 8262
+ 8093 1
+ 5 8255
= 8264 8265
spec 22 8079 7228
spec 8266 7329 8267
subst 8102 8104 7341 8263 8268
refl 8098
law 8270
subst 8101 8097 7341 8269 8271
+ 8094 1
+ 5 8264
= 8273 8274
spec 22 8080 7228
spec 8275 7329 8276
subst 8096 8098 7342 8272 8277
* 1 5802
* 121 5802
+ 8279 8280
* 5 5818
* 228 5818
+ 8282 8283
= 8284 1
+ 8081 8280
+ 8094 8283
= 8287 8273
= 8283 1
+ 5734 5742
+ 5734 8290
+ 5734 8291
+ 121 8292
+ 5848 5857
+ 5848 8294
+ 5848 8295
+ 228 8296
= 8297 1
+ 121 8291
+ 5734 8299
+ 228 8295
+ 5848 8301
= 8302 6407
= 8301 1
+ 121 8290
+ 5734 8305
+ 228 8294
+ 5848 8307
= 8308 6407
spec 6435 5742 6441
refl 8306
law 8311
subst 8309 8305 7327 8310 8312
spec 6435 8290 6441
subst 8304 8306 7328 8313 8314
refl 8300
law 8316
subst 8303 8299 7328 8315 8317
spec 6435 8291 6441
subst 8298 8300 7329 8318 8319
* 121 51
* 121 5801
+ 8321 8322
* 228 51
* 228 5817
+ 8324 8325
= 8326 1
+ 121 8322
+ 228 8325
= 8329 605
= 8325 1
+ 5734 5741
+ 5734 8332
+ 5734 8333
+ 121 8334
+ 5848 5856
+ 5848 8336
+ 5848 8337
+ 228 8338
= 8339 1
+ 121 8333
+ 5734 8341
+ 228 8337
+ 5848 8343
= 8344 6407
= 8343 1
+ 121 8332
+ 5734 8347
+ 228 8336
+ 5848 8349
= 8350 6407
spec 6435 5741 6441
refl 8348
law 8353
subst 8351 8347 8290 8352 8354
spec 6435 8332 6441
subst 8346 8348 8291 8355 8356
refl 8342
law 8358
subst 8345 8341 8291 8357 8359
spec 6435 8333 6441
subst 8340 8342 8292 8360 8361
* 121 5800
+ 8321 8363
* 228 5816
+ 8324 8365
= 8366 1
+ 121 8363
+ 228 8365
= 8369 605
= 8365 1
+ 5734 5740
+ 5734 8372
+ 5734 8373
+ 121 8374
+ 5848 5855
+ 5848 8376
+ 5848 8377
+ 228 8378
= 8379 1
+ 121 8373
+ 5734 8381
+ 228 8377
+ 5848 8383
= 8384 6407
= 8383 1
+ 121 8372
+ 5734 8387
+ 228 8376
+ 5848 8389
= 8390 6407
spec 6435 5740 6441
refl 8388
law 8393
subst 8391 8387 8332 8392 8394
spec 6435 8372 6441
subst 8386 8388 8333 8395 8396
refl 8382
law 8398
subst 8385 8381 8333 8397 8399
spec 6435 8373 6441
subst 8380 8382 8334 8400 8401
* 121 5799
+ 8321 8403
* 228 5815
+ 8324 8405
= 8406 1
+ 121 8403
+ 228 8405
= 8409 605
= 8405 1
+ 5734 5739
+ 5734 8412
+ 5734 8413
+ 121 8414
+ 5848 5854
+ 5848 8416
+ 5848 8417
+ 228 8418
= 8419 1
+ 121 8413
+ 5734 8421
+ 228 8417
+ 5848 8423
= 8424 6407
= 8423 1
+ 121 8412
+ 5734 8427
+ 228 8416
+ 5848 8429
= 8430 6407
spec 6435 5739 6441
refl 8428
law 8433
subst 8431 8427 8372 8432 8434
spec 6435 8412 6441
subst 8426 8428 8373 8435 8436
refl 8422
law 8438
subst 8425 8421 8373 8437 8439
spec 6435 8413 6441
subst 8420 8422 8374 8440 8441
* 121 5798
+ 8321 8443
* 228 5814
+ 8324 8445
= 8446 1
+ 121 8443
+ 228 8445
= 8449 605
= 8445 1
+ 5734 5738
+ 5734 8452
+ 5734 8453
+ 121 8454
+ 5848 5853
+ 5848 8456
+ 5848 8457
+ 228 8458
= 8459 1
+ 121 8453
+ 5734 8461
+ 228 8457
+ 5848 8463
= 8464 6407
= 8463 1
+ 121 8452
+ 5734 8467
+ 228 8456
+ 5848 8469
= 8470 6407
spec 6435 5738 6441
refl 8468
law 8473
subst 8471 8467 8412 8472 8474
spec 6435 8452 6441
subst 8466 8468 8413 8475 8476
refl 8462
law 8478
subst 8465 8461 8413 8477 8479
spec 6435 8453 6441
subst 8460 8462 8414 8480 8481
* 121 5797
+ 8321 8483
* 228 5813
+ 8324 8485
= 8486 1
+ 121 8483
+ 228 8485
= 8489 605
= 8485 1
+ 5734 5737
+ 5734 8492
+ 5734 8493
+ 121 8494
+ 5848 5852
+ 5848 8496
+ 5848 8497
+ 228 8498
= 8499 1
+ 121 8493
+ 5734 8501
+ 228 8497
+ 5848 8503
= 8504 6407
= 8503 1
+ 121 8492
+ 5734 8507
+ 228 8496
+ 5848 8509
= 8510 6407
spec 6435 5737 6441
refl 8508
law 8513
subst 8511 8507 8452 8512 8514
spec 6435 8492 6441
subst 8506 8508 8453 8515 8516
refl 8502
law 8518
subst 8505 8501 8453 8517 8519
spec 6435 8493 6441
subst 8500 8502 8454 8520 8521
* 121 5796
+ 8321 8523
* 228 5812
+ 8324 8525
= 8526 1
+ 121 8523
+ 228 8525
= 8529 605
= 8525 1
+ 5734 5736
+ 5734 8532
+ 5734 8533
+ 121 8534
+ 5848 5851
+ 5848 8536
+ 5848 8537
+ 228 8538
= 8539 1
+ 121 8533
+ 5734 8541
+ 228 8537
+ 5848 8543
= 8544 6407
= 8543 1
+ 121 8532
+ 5734 8547
+ 228 8536
+ 5848 8549
= 8550 6407
spec 6435 5736 6441
refl 8548
law 8553
subst 8551 8547 8492 8552 8554
spec 6435 8532 6441
subst 8546 8548 8493 8555 8556
refl 8542
law 8558
subst 8545 8541 8493 8557 8559
spec 6435 8533 6441
subst 8540 8542 8494 8560 8561
* 121 5795
+ 8321 8563
* 228 5811
+ 8324 8565
= 8566 1
+ 121 8563
+ 228 8565
= 8569 605
= 8565 1
* 121 5794
+ 1538 8572
* 228 5
* 228 5810
+ 8574 8575
= 8576 1
+ 5734 8572
+ 5848 8575
= 8579 6407
= 8575 1
* 121 5793
+ 1538 8582
* 228 5809
+ 8574 8584
= 8585 1
+ 5734 8582
+ 5848 8584
= 8588 6407
= 8584 1
* 121 5792
+ 1538 8591
* 228 5808
+ 8574 8593
= 8594 1
+ 5734 8591
+ 5848 8593
= 8597 6407
= 8593 1
* 121 5791
+ 2494 8600
* 228 5807
+ 5849 8602
+ 5849 1
= 8603 8604
* 228 605
* 228 1
+ 5849 8607
= 8606 8608
* 536 8
* 536 5
* 536 1
+ 8611 8612
= 8610 8613
all 8614
spec 74 121 414
spec 8615 121 8616
spec 8609 121 8617
refl 8601
law 8619
subst 8605 8600 5735 8618 8620
spec 8609 5791 8617
subst 8599 8601 5736 8621 8622
refl 8596
law 8624
subst 8598 8591 5736 8623 8625
+ 1 8593
= 8594 8627
* 1 228
= 8607 8629
spec 66 121 414
spec 8630 1 8631
refl 8592
law 8633
subst 8628 1538 5734 8632 8634
subst 8595 8596 8532 8626 8635
* 228 8
+ 8574 8607
= 8637 8638
spec 8615 1 8616
spec 8639 5792 8640
subst 8590 8592 8532 8636 8641
refl 8587
law 8643
subst 8589 8582 8532 8642 8644
+ 1 8584
= 8585 8646
refl 8583
law 8648
subst 8647 1538 5734 8632 8649
subst 8586 8587 8533 8645 8650
spec 8639 5793 8640
subst 8581 8583 8533 8651 8652
refl 8578
law 8654
subst 8580 8572 8533 8653 8655
+ 1 8575
= 8576 8657
refl 8573
law 8659
subst 8658 1538 5734 8632 8660
subst 8577 8578 8534 8656 8661
spec 8639 5794 8640
subst 8571 8573 8534 8662 8663
refl 8568
law 8665
subst 8570 8563 8534 8664 8666
+ 1 8565
= 8566 8668
spec 53 121 414
refl 8564
law 8671
subst 8669 8321 121 8670 8672
subst 8567 8568 8535 8667 8673
* 228 212
+ 8324 8607
= 8675 8676
spec 8615 51 8616
spec 8677 5795 8678
subst 8531 8564 8535 8674 8679
subst 8531 8535 8494 8562 8680
refl 8528
law 8682
subst 8530 8523 8494 8681 8683
+ 1 8525
= 8526 8685
refl 8524
law 8687
subst 8686 8321 121 8670 8688
subst 8527 8528 8495 8684 8689
spec 8677 5796 8678
subst 8491 8524 8495 8690 8691
subst 8491 8495 8454 8522 8692
refl 8488
law 8694
subst 8490 8483 8454 8693 8695
+ 1 8485
= 8486 8697
refl 8484
law 8699
subst 8698 8321 121 8670 8700
subst 8487 8488 8455 8696 8701
spec 8677 5797 8678
subst 8451 8484 8455 8702 8703
subst 8451 8455 8414 8482 8704
refl 8448
law 8706
subst 8450 8443 8414 8705 8707
+ 1 8445
= 8446 8709
refl 8444
law 8711
subst 8710 8321 121 8670 8712
subst 8447 8448 8415 8708 8713
spec 8677 5798 8678
subst 8411 8444 8415 8714 8715
subst 8411 8415 8374 8442 8716
refl 8408
law 8718
subst 8410 8403 8374 8717 8719
+ 1 8405
= 8406 8721
refl 8404
law 8723
subst 8722 8321 121 8670 8724
subst 8407 8408 8375 8720 8725
spec 8677 5799 8678
subst 8371 8404 8375 8726 8727
subst 8371 8375 8334 8402 8728
refl 8368
law 8730
subst 8370 8363 8334 8729 8731
+ 1 8365
= 8366 8733
refl 8364
law 8735
subst 8734 8321 121 8670 8736
subst 8367 8368 8335 8732 8737
spec 8677 5800 8678
subst 8331 8364 8335 8738 8739
subst 8331 8335 8292 8362 8740
refl 8328
law 8742
subst 8330 8322 8292 8741 8743
+ 1 8325
= 8326 8745
refl 8323
law 8747
subst 8746 8321 121 8670 8748
subst 8327 8328 8293 8744 8749
spec 8677 5801 8678
subst 8289 8323 8293 8750 8751
subst 8289 8293 7329 8320 8752
refl 8286
law 8754
subst 8288 8280 7329 8753 8755
+ 1 8283
= 8284 8757
= 8282 1
* 1 5801
+ 52 8760
* 5 5817
+ 853 8762
= 8763 1
+ 1 8760
+ 5 8762
= 8766 8
= 8762 1
* 1 5800
+ 52 8769
* 5 5816
+ 853 8771
= 8772 1
+ 1 8769
+ 5 8771
= 8775 8
= 8771 1
* 1 5799
+ 52 8778
* 5 5815
+ 853 8780
= 8781 1
+ 1 8778
+ 5 8780
= 8784 8
= 8780 1
* 1 5798
+ 52 8787
* 5 5814
+ 853 8789
= 8790 1
+ 1 8787
+ 5 8789
= 8793 8
= 8789 1
* 1 5797
+ 52 8796
* 5 5813
+ 853 8798
= 8799 1
+ 1 8796
+ 5 8798
= 8802 8
= 8798 1
* 1 5796
+ 52 8805
* 5 5812
+ 853 8807
= 8808 1
+ 1 8805
+ 5 8807
= 8811 8
= 8807 1
* 1 5795
+ 52 8814
* 5 5811
+ 853 8816
= 8817 1
+ 1 8814
+ 5 8816
= 8820 8
= 8816 1
* 1 5794
+ 5733 8823
* 5 5810
+ 4001 8825
= 8826 6388
= 8825 1
* 1 5793
+ 5733 8829
* 5 5809
+ 4001 8831
= 8832 6388
= 8831 1
* 1 5792
+ 5733 8835
* 5 5808
+ 4001 8837
= 8838 6388
= 8837 1
* 1 5791
+ 5734 8841
* 5 5807
+ 5848 8843
= 8844 6407
* 5 605
+ 5848 59
= 8846 8847
spec 73 121 975
spec 8848 121 8849
refl 8842
law 8851
subst 8845 8841 8070 8850 8852
spec 8848 5791 8849
subst 8840 8842 8071 8853 8854
refl 8836
law 8856
subst 8839 8835 8071 8855 8857
* 5 8
+ 4001 59
= 8859 8860
spec 73 1 975
spec 8861 5792 8862
subst 8834 8836 8072 8858 8863
refl 8830
law 8865
subst 8833 8829 8072 8864 8866
spec 8861 5793 8862
subst 8828 8830 8073 8867 8868
refl 8824
law 8870
subst 8827 8823 8073 8869 8871
spec 8861 5794 8862
subst 8822 8824 8074 8872 8873
refl 8819
law 8875
subst 8821 8814 8074 8874 8876
+ 1 8816
= 8817 8878
refl 8815
law 8880
subst 8879 52 1 962 8881
subst 8818 8819 8075 8877 8882
spec 974 5795 976
subst 8813 8815 8075 8883 8884
refl 8810
law 8886
subst 8812 8805 8075 8885 8887
+ 1 8807
= 8808 8889
refl 8806
law 8891
subst 8890 52 1 962 8892
subst 8809 8810 8076 8888 8893
spec 974 5796 976
subst 8804 8806 8076 8894 8895
refl 8801
law 8897
subst 8803 8796 8076 8896 8898
+ 1 8798
= 8799 8900
refl 8797
law 8902
subst 8901 52 1 962 8903
subst 8800 8801 8077 8899 8904
spec 974 5797 976
subst 8795 8797 8077 8905 8906
refl 8792
law 8908
subst 8794 8787 8077 8907 8909
+ 1 8789
= 8790 8911
refl 8788
law 8913
subst 8912 52 1 962 8914
subst 8791 8792 8078 8910 8915
spec 974 5798 976
subst 8786 8788 8078 8916 8917
refl 8783
law 8919
subst 8785 8778 8078 8918 8920
+ 1 8780
= 8781 8922
refl 8779
law 8924
subst 8923 52 1 962 8925
subst 8782 8783 8079 8921 8926
spec 974 5799 976
subst 8777 8779 8079 8927 8928
refl 8774
law 8930
subst 8776 8769 8079 8929 8931
+ 1 8771
= 8772 8933
refl 8770
law 8935
subst 8934 52 1 962 8936
subst 8773 8774 8080 8932 8937
spec 974 5800 976
subst 8768 8770 8080 8938 8939
refl 8765
law 8941
subst 8767 8760 8080 8940 8942
+ 1 8762
= 8763 8944
refl 8761
law 8946
subst 8945 52 1 962 8947
subst 8764 8765 8081 8943 8948
spec 974 5801 976
subst 8759 8761 8081 8949 8950
refl 8281
law 8952
subst 8758 8279 8081 8951 8953
subst 8285 8286 8082 8756 8954
* 5804 1
+ 59 8607
= 8956 8957
spec 80 1 414
spec 79 121 8959
spec 8958 5802 8960
subst 8069 8281 8082 8955 8961
subst 8069 8082 7342 8278 8962
refl 8066
law 8964
subst 8068 8061 7342 8963 8965
+ 1 8063
= 8064 8967
= 7319 1
* 51 5801
+ 1616 8970
* 51 5817
+ 1616 8972
= 8973 1
+ 51 8970
+ 51 8972
= 8976 212
= 8972 1
* 51 5800
+ 1616 8979
* 51 5816
+ 1616 8981
= 8982 1
+ 51 8979
+ 51 8981
= 8985 212
= 8981 1
* 51 5799
+ 1616 8988
* 51 5815
+ 1616 8990
= 8991 1
+ 51 8988
+ 51 8990
= 8994 212
= 8990 1
* 51 5798
+ 1616 8997
* 51 5814
+ 1616 8999
= 9000 1
+ 51 8997
+ 51 8999
= 9003 212
= 8999 1
* 51 5797
+ 1616 9006
* 51 5813
+ 1616 9008
= 9009 1
+ 51 9006
+ 51 9008
= 9012 212
= 9008 1
* 51 5796
+ 1616 9015
* 51 5812
+ 1616 9017
= 9018 1
+ 51 9015
+ 51 9017
= 9021 212
= 9017 1
* 51 5795
+ 1616 9024
* 51 5811
+ 1616 9026
= 9027 1
+ 51 9024
+ 51 9026
= 9030 212
= 9026 1
* 51 5794
+ 55 9033
* 51 5810
+ 908 9035
= 9036 1
+ 1 9033
+ 5 9035
= 9039 8
= 9035 1
* 51 5793
+ 55 9042
* 51 5809
+ 908 9044
= 9045 1
+ 1 9042
+ 5 9044
= 9048 8
= 9044 1
* 51 5792
+ 55 9051
* 51 5808
+ 908 9053
= 9054 1
+ 1 9051
+ 5 9053
= 9057 8
= 9053 1
* 51 121
* 51 5791
+ 9060 9061
* 51 228
* 51 5807
+ 9063 9064
= 9065 1
+ 121 9061
+ 228 9064
= 9068 605
= 9064 1
+ 9060 9060
+ 9063 9063
= 9072 1
+ 121 9060
+ 228 9063
= 9075 605
spec 56 121 414
refl 9074
law 9078
subst 9076 9060 121 9077 9079
+ 1 9063
= 9072 9081
refl 9071
law 9083
subst 9082 9060 121 9077 9084
subst 9073 9074 5791 9080 9085
* 51 605
+ 9063 55
= 9087 9088
spec 1692 121 1693
spec 9089 121 9090
subst 9070 9071 5791 9086 9091
refl 9067
law 9093
subst 9069 9061 5791 9092 9094
+ 1 9064
= 9065 9096
refl 9062
law 9098
subst 9097 9060 121 9077 9099
subst 9066 9067 5792 9095 9100
spec 9089 5791 9090
subst 9059 9062 5792 9101 9102
refl 9056
law 9104
subst 9058 9051 5792 9103 9105
+ 1 9053
= 9054 9107
refl 9052
law 9109
subst 9108 55 1 989 9110
subst 9055 9056 5793 9106 9111
spec 1692 1 1693
spec 1691 5792 9113
subst 9050 9052 5793 9112 9114
refl 9047
law 9116
subst 9049 9042 5793 9115 9117
+ 1 9044
= 9045 9119
refl 9043
law 9121
subst 9120 55 1 989 9122
subst 9046 9047 5794 9118 9123
spec 1691 5793 9113
subst 9041 9043 5794 9124 9125
refl 9038
law 9127
subst 9040 9033 5794 9126 9128
+ 1 9035
= 9036 9130
refl 9034
law 9132
subst 9131 55 1 989 9133
subst 9037 9038 5795 9129 9134
spec 1691 5794 9113
subst 9032 9034 5795 9135 9136
refl 9029
law 9138
subst 9031 9024 5795 9137 9139
+ 1 9026
= 9027 9141
refl 9025
law 9143
subst 9142 1616 51 1713 9144
subst 9028 9029 5796 9140 9145
spec 1720 5795 1721
subst 9023 9025 5796 9146 9147
refl 9020
law 9149
subst 9022 9015 5796 9148 9150
+ 1 9017
= 9018 9152
refl 9016
law 9154
subst 9153 1616 51 1713 9155
subst 9019 9020 5797 9151 9156
spec 1720 5796 1721
subst 9014 9016 5797 9157 9158
refl 9011
law 9160
subst 9013 9006 5797 9159 9161
+ 1 9008
= 9009 9163
refl 9007
law 9165
subst 9164 1616 51 1713 9166
subst 9010 9011 5798 9162 9167
spec 1720 5797 1721
subst 9005 9007 5798 9168 9169
refl 9002
law 9171
subst 9004 8997 5798 9170 9172
+ 1 8999
= 9000 9174
refl 8998
law 9176
subst 9175 1616 51 1713 9177
subst 9001 9002 5799 9173 9178
spec 1720 5798 1721
subst 8996 8998 5799 9179 9180
refl 8993
law 9182
subst 8995 8988 5799 9181 9183
+ 1 8990
= 8991 9185
refl 8989
law 9187
subst 9186 1616 51 1713 9188
subst 8992 8993 5800 9184 9189
spec 1720 5799 1721
subst 8987 8989 5800 9190 9191
refl 8984
law 9193
subst 8986 8979 5800 9192 9194
+ 1 8981
= 8982 9196
refl 8980
law 9198
subst 9197 1616 51 1713 9199
subst 8983 8984 5801 9195 9200
spec 1720 5800 1721
subst 8978 8980 5801 9201 9202
refl 8975
law 9204
subst 8977 8970 5801 9203 9205
+ 1 8972
= 8973 9207
refl 8971
law 9209
subst 9208 1616 51 1713 9210
subst 8974 8975 5802 9206 9211
spec 1720 5801 1721
subst 8969 8971 5802 9212 9213
refl 8062
law 9215
subst 8968 7316 5802 9214 9216
subst 8065 8066 7343 8966 9217
* 5805 1
+ 55 8956
= 9219 9220
spec 933 5788 934
spec 9221 5802 9222
subst 7326 8062 7343 9218 9223
subst 7326 7343 5846 8060 9224
refl 7323
law 9226
subst 7325 7317 5846 9225 9227
+ 1 7320
= 7321 9229
refl 7318
law 9231
subst 9230 7316 5802 9214 9232
subst 7322 7323 5847 9228 9233
* 5806 1
+ 55 9219
= 9235 9236
spec 933 5789 934
spec 9237 5802 9238
subst 5820 7318 5847 9234 9239
subst 5820 5847 5785 7315 9240
* 5790 5712
* 5806 5718
= 9243 9235
= 5718 1
+ 5798 2903
+ 5814 2903
= 9247 1
+ 5797 2903
+ 51 9249
+ 5813 2903
+ 51 9251
= 9252 212
= 9251 1
+ 5796 2903
+ 51 9255
+ 5812 2903
+ 51 9257
= 9258 212
= 9257 1
+ 5795 2903
+ 51 9261
+ 5811 2903
+ 51 9263
= 9264 212
= 9263 1
+ 51 5794
+ 51 9267
+ 51 9268
+ 51 9269
+ 1 9270
+ 51 5810
+ 51 9272
+ 51 9273
+ 51 9274
+ 5 9275
= 9276 1
+ 1 9269
+ 51 9278
+ 5 9274
+ 51 9280
= 9281 212
= 9280 1
+ 1 9268
+ 51 9284
+ 5 9273
+ 51 9286
= 9287 212
= 9286 1
+ 1 9267
+ 51 9290
+ 5 9272
+ 51 9292
= 9293 212
spec 6009 5794 6011
refl 9291
law 9296
subst 9294 9290 5796 9295 9297
spec 6009 9267 6011
subst 9289 9291 5797 9298 9299
refl 9285
law 9301
subst 9288 9284 5797 9300 9302
spec 6009 9268 6011
subst 9283 9285 5798 9303 9304
refl 9279
law 9306
subst 9282 9278 5798 9305 9307
spec 6009 9269 6011
subst 9277 9279 5799 9308 9309
+ 5794 2903
+ 1 9311
+ 5810 2903
+ 5 9313
= 9314 8
= 9313 1
+ 51 5793
+ 51 9317
+ 51 9318
+ 51 9319
+ 1 9320
+ 51 5809
+ 51 9322
+ 51 9323
+ 51 9324
+ 5 9325
= 9326 1
+ 1 9319
+ 51 9328
+ 5 9324
+ 51 9330
= 9331 212
= 9330 1
+ 1 9318
+ 51 9334
+ 5 9323
+ 51 9336
= 9337 212
= 9336 1
+ 1 9317
+ 51 9340
+ 5 9322
+ 51 9342
= 9343 212
spec 6009 5793 6011
refl 9341
law 9346
subst 9344 9340 9267 9345 9347
spec 6009 9317 6011
subst 9339 9341 9268 9348 9349
refl 9335
law 9351
subst 9338 9334 9268 9350 9352
spec 6009 9318 6011
subst 9333 9335 9269 9353 9354
refl 9329
law 9356
subst 9332 9328 9269 9355 9357
spec 6009 9319 6011
subst 9327 9329 9270 9358 9359
+ 5793 2903
+ 1 9361
+ 5809 2903
+ 5 9363
= 9364 8
= 9363 1
+ 51 5792
+ 51 9367
+ 51 9368
+ 51 9369
+ 1 9370
+ 51 5808
+ 51 9372
+ 51 9373
+ 51 9374
+ 5 9375
= 9376 1
+ 1 9369
+ 51 9378
+ 5 9374
+ 51 9380
= 9381 212
= 9380 1
+ 1 9368
+ 51 9384
+ 5 9373
+ 51 9386
= 9387 212
= 9386 1
+ 1 9367
+ 51 9390
+ 5 9372
+ 51 9392
= 9393 212
spec 6009 5792 6011
refl 9391
law 9396
subst 9394 9390 9317 9395 9397
spec 6009 9367 6011
subst 9389 9391 9318 9398 9399
refl 9385
law 9401
subst 9388 9384 9318 9400 9402
spec 6009 9368 6011
subst 9383 9385 9319 9403 9404
refl 9379
law 9406
subst 9382 9378 9319 9405 9407
spec 6009 9369 6011
subst 9377 9379 9320 9408 9409
+ 5792 2903
+ 1 9411
+ 5808 2903
+ 5 9413
= 9414 8
= 9413 1
+ 51 5791
+ 51 9417
+ 51 9418
+ 51 9419
+ 121 9420
+ 51 5807
+ 51 9422
+ 51 9423
+ 51 9424
+ 228 9425
= 9426 1
+ 121 9419
+ 51 9428
+ 228 9424
+ 51 9430
= 9431 212
= 9430 1
+ 121 9418
+ 51 9434
+ 228 9423
+ 51 9436
= 9437 212
= 9436 1
+ 121 9417
+ 51 9440
+ 228 9422
+ 51 9442
= 9443 212
spec 6546 5791 6547
refl 9441
law 9446
subst 9444 9440 9367 9445 9447
spec 6546 9417 6547
subst 9439 9441 9368 9448 9449
refl 9435
law 9451
subst 9438 9434 9368 9450 9452
spec 6546 9418 6547
subst 9433 9435 9369 9453 9454
refl 9429
law 9456
subst 9432 9428 9369 9455 9457
spec 6546 9419 6547
subst 9427 9429 9370 9458 9459
+ 5791 2903
+ 121 9461
+ 5807 2903
+ 228 9463
= 9464 605
= 9463 1
+ 51 121
+ 51 9467
+ 51 9468
+ 51 9469
+ 121 9470
+ 51 228
+ 51 9472
+ 51 9473
+ 51 9474
+ 228 9475
= 9476 1
+ 121 9469
+ 51 9478
+ 228 9474
+ 51 9480
= 9481 212
= 9480 1
+ 121 9468
+ 51 9484
+ 228 9473
+ 51 9486
= 9487 212
= 9486 1
+ 121 9467
+ 51 9490
+ 228 9472
+ 51 9492
= 9493 212
spec 6546 121 6547
refl 9491
law 9496
subst 9494 9490 9417 9495 9497
spec 6546 9467 6547
subst 9489 9491 9418 9498 9499
refl 9485
law 9501
subst 9488 9484 9418 9500 9502
spec 6546 9468 6547
subst 9483 9485 9419 9503 9504
refl 9479
law 9506
subst 9482 9478 9419 9505 9507
spec 6546 9469 6547
subst 9477 9479 9420 9508 9509
+ 121 2903
+ 121 9511
+ 228 2903
+ 228 9513
= 9514 605
= 9513 1
+ 121 1914
+ 51 9517
+ 228 1914
+ 51 9519
= 9520 212
= 9519 1
+ 121 849
+ 51 9523
+ 228 849
+ 51 9525
= 9526 212
= 9525 1
+ 121 51
+ 51 9529
+ 228 51
+ 51 9531
= 9532 212
+ 1 228
= 605 9534
spec 15 121 414
spec 9535 51 9536
refl 9530
law 9538
subst 9533 9529 9467 9537 9539
spec 6546 51 6547
subst 9528 9530 9468 9540 9541
refl 9524
law 9543
subst 9527 9523 9468 9542 9544
spec 6546 849 6547
subst 9522 9524 9469 9545 9546
refl 9518
law 9548
subst 9521 9517 9469 9547 9549
spec 6546 1914 6547
subst 9516 9518 9470 9550 9551
refl 9512
law 9553
subst 9515 9511 9470 9552 9554
spec 7202 2903 7208
subst 9466 9512 9471 9555 9556
subst 9466 9471 9420 9510 9557
refl 9462
law 9559
subst 9465 9461 9420 9558 9560
spec 7217 2903 7218
subst 9416 9462 9421 9561 9562
subst 9416 9421 9370 9460 9563
refl 9412
law 9565
subst 9415 9411 9370 9564 9566
spec 7227 2903 7229
subst 9366 9412 9371 9567 9568
subst 9366 9371 9320 9410 9569
refl 9362
law 9571
subst 9365 9361 9320 9570 9572
spec 7238 2903 7239
subst 9316 9362 9321 9573 9574
subst 9316 9321 9270 9360 9575
refl 9312
law 9577
subst 9315 9311 9270 9576 9578
spec 7248 2903 7249
subst 9266 9312 9271 9579 9580
subst 9266 9271 5799 9310 9581
refl 9262
law 9583
subst 9265 9261 5799 9582 9584
spec 7258 2903 7259
subst 9260 9262 5800 9585 9586
refl 9256
law 9588
subst 9259 9255 5800 9587 9589
spec 7267 2903 7268
subst 9254 9256 5801 9590 9591
refl 9250
law 9593
subst 9253 9249 5801 9592 9594
spec 7276 2903 7277
subst 9248 9250 5802 9595 9596
+ 5798 307
+ 5814 307
= 9599 7274
refl 9598
law 9601
subst 9600 307 2903 3166 9602
= 5718 3548
= 5717 1
* 1914 5789
* 1914 5805
= 9607 1
+ 1 5791
+ 1 9609
+ 51 9610
+ 51 9611
+ 5789 9612
+ 5 5807
+ 5 9614
+ 51 9615
+ 51 9616
+ 5805 9617
= 9618 1
+ 5788 9612
+ 51 9620
+ 5804 9617
+ 51 9622
= 9623 212
= 9622 1
+ 121 9612
+ 1 9626
+ 228 9617
+ 5 9628
= 9629 8
= 9628 1
+ 121 9611
+ 51 9632
+ 228 9616
+ 51 9634
= 9635 212
= 9634 1
+ 121 9610
+ 51 9638
+ 228 9615
+ 51 9640
= 9641 212
= 9640 1
+ 121 9609
+ 1 9644
+ 228 9614
+ 5 9646
= 9647 8
spec 6492 5791 6493
refl 9645
law 9650
subst 9648 9644 5793 9649 9651
spec 6492 9609 6493
subst 9643 9645 5794 9652 9653
refl 9639
law 9655
subst 9642 9638 5794 9654 9656
spec 6546 9610 6547
subst 9637 9639 9267 9657 9658
refl 9633
law 9660
subst 9636 9632 9267 9659 9661
spec 6546 9611 6547
subst 9631 9633 9268 9662 9663
refl 9627
law 9665
subst 9630 9626 9268 9664 9666
+ 5804 1
= 9668 6491
spec 22 121 7228
spec 9669 9612 9670
subst 9625 9627 9284 9667 9671
subst 9625 9284 5797 9300 9672
refl 9621
law 9674
subst 9624 9620 5797 9673 9675
+ 5805 1
+ 51 9668
= 9677 9678
spec 1352 5788 1353
spec 9679 9612 9680
subst 9619 9621 5798 9676 9681
* 51 5789
* 849 5789
+ 9683 9684
* 51 5805
* 849 5805
+ 9686 9687
= 9688 1
+ 5789 9684
+ 5805 9687
= 9691 9677
= 9687 1
+ 5789 5789
+ 5805 5805
= 9695 1
+ 5788 5789
+ 51 9697
+ 5804 5805
+ 51 9699
= 9700 212
= 9699 1
+ 51 9609
+ 1 9703
spec 6009 9609 6011
+ 121 5789
+ 1 9706
+ 228 5805
+ 5 9708
= 9709 8
= 9708 1
+ 121 5788
+ 51 9712
+ 228 5804
+ 51 9714
= 9715 212
spec 6492 121 6493
refl 9713
law 9718
subst 9716 9712 9609 9717 9719
spec 6546 5788 6547
subst 9711 9713 9703 9720 9721
refl 9707
law 9723
subst 9710 9706 9703 9722 9724
spec 9669 5789 9670
subst 9702 9707 9704 9725 9726
subst 9702 9704 9611 9705 9727
refl 9698
law 9729
subst 9701 9697 9611 9728 9730
spec 9679 5789 9680
subst 9696 9698 9612 9731 9732
+ 9683 9683
+ 9686 9686
= 9735 1
+ 5789 9683
+ 5805 9686
= 9738 9677
= 9686 1
* 51 5788
+ 1616 9741
* 51 5804
+ 1616 9743
= 9744 1
+ 51 9741
+ 51 9743
= 9747 212
= 9743 1
+ 55 9060
+ 908 9063
= 9751 1
+ 1 9060
+ 5 9063
= 9754 8
refl 9753
law 9756
subst 9755 9060 121 9077 9757
= 9751 9081
refl 9750
law 9760
subst 9759 55 1 989 9761
subst 9752 9753 5788 9758 9762
spec 1691 121 9113
subst 9749 9750 5788 9763 9764
refl 9746
law 9766
subst 9748 9741 5788 9765 9767
+ 1 9743
= 9744 9769
refl 9742
law 9771
subst 9770 1616 51 1713 9772
subst 9745 9746 5789 9768 9773
spec 1720 5788 1721
subst 9740 9742 5789 9774 9775
refl 9737
law 9777
subst 9739 9683 5789 9776 9778
+ 1 9686
= 9735 9780
refl 9734
law 9782
subst 9781 9683 5789 9776 9783
subst 9736 9737 9694 9779 9784
spec 928 5789 935
subst 9693 9734 9694 9785 9786
subst 9693 9694 9612 9733 9787
refl 9690
law 9789
subst 9692 9684 9612 9788 9790
+ 1 9687
= 9688 9792
refl 9685
law 9794
subst 9793 9683 5789 9776 9795
subst 9689 9690 9613 9791 9796
spec 1994 5789 1995
subst 9608 9685 9613 9797 9798
subst 9608 9613 5798 9682 9799
* 1914 227
* 1914 5715
= 9802 1992
= 5715 1
+ 9467 1
+ 9472 5
= 9806 1
+ 51 122
+ 228 5
+ 51 9809
= 9810 212
spec 9535 1 9536
refl 9808
law 9813
subst 9811 122 5788 9812 9814
+ 9472 1
= 9816 6545
spec 1352 121 1353
spec 9817 1 9818
subst 9807 9808 5789 9815 9819
= 5715 13
= 229 1
= 1 9531
= 9531 1
+ 121 0
s 9825
+ 228 0
s 9827
= 9828 178
add0 121
law 9830
refl 9826
law 9832
subst 9829 9825 121 9831 9833
addS 121 0
law 9835
subst 9824 9826 226 9834 9836
refl 9529
law 9838
subst 9823 9529 226 9837 9839
subst 9822 9529 9467 9537 9840
refl 227
law 9842
subst 9821 226 9467 9841 9843
subst 9804 9805 5789 9820 9844
refl 9801
law 9846
subst 9803 227 5789 9845 9847
* 1 5715
= 5717 9849
refl 5711
law 9851
subst 9850 203 1914 2056 9852
subst 9605 9801 9606 9848 9853
subst 9605 9606 5798 9800 9854
refl 5712
law 9856
subst 9604 5711 5798 9855 9857
subst 9245 9598 9246 9603 9858
subst 9245 9246 5802 9597 9859
refl 9242
law 9861
subst 9244 5712 5802 9860 9862
* 1 5718
= 5719 9864
= 5716 1
+ 5789 51
+ 5805 51
= 9868 1
+ 5788 51
+ 51 9870
+ 5804 51
+ 51 9872
= 9873 212
= 9872 1
+ 1 9467
spec 6009 121 6011
+ 1 9529
+ 5 9531
= 9879 8
refl 9878
law 9881
subst 9880 9529 9467 9537 9882
spec 9669 51 9670
subst 9875 9878 9876 9883 9884
subst 9875 9876 5789 9877 9885
refl 9871
law 9887
subst 9874 9870 5789 9886 9888
spec 9679 51 9680
subst 9869 9871 5790 9889 9890
s 5789
= 1 9868
+ 5789 0
s 9894
+ 5805 0
s 9896
= 9897 178
add0 5789
law 9899
refl 9895
law 9901
subst 9898 9894 5789 9900 9902
addS 5789 0
law 9904
subst 9869 9895 9892 9903 9905
refl 9867
law 9907
subst 9893 9867 9892 9906 9908
= 5716 178
refl 5710
law 9911
subst 9910 227 5789 9845 9912
subst 9866 9892 9867 9909 9913
subst 9866 9867 5790 9891 9914
refl 5713
law 9916
subst 9865 5710 5790 9915 9917
subst 5787 9242 5803 9863 9918
subst 5787 5803 5785 9241 9919
subst 5786 5713 5785 9920 9917
+ 51 5743
+ 51 9922
+ 51 9923
+ 51 9924
+ 51 9925
+ 121 5792
+ 121 9927
+ 121 9928
+ 5734 9929
+ 5734 9930
+ 5734 9931
+ 5734 9932
+ 5734 9933
+ 5734 9934
+ 5733 9935
+ 5733 9936
+ 5733 9937
+ 1 9938
+ 1 9939
+ 1 9940
+ 1 9941
+ 1 9942
+ 1 9943
+ 1 9944
+ 1 9945
+ 1 9946
+ 1 9947
+ 1 9948
+ 1 9949
+ 1 9950
+ 51 9951
+ 51 9952
+ 51 9953
+ 51 9954
+ 51 9955
+ 51 9956
+ 51 9957
+ 51 9958
+ 51 9959
+ 9926 9960
+ 51 5858
+ 51 9962
+ 51 9963
+ 51 9964
+ 51 9965
+ 228 5808
+ 228 9967
+ 228 9968
+ 5848 9969
+ 5848 9970
+ 5848 9971
+ 5848 9972
+ 5848 9973
+ 5848 9974
+ 4001 9975
+ 4001 9976
+ 4001 9977
+ 5 9978
+ 5 9979
+ 5 9980
+ 5 9981
+ 5 9982
+ 5 9983
+ 5 9984
+ 5 9985
+ 5 9986
+ 5 9987
+ 5 9988
+ 5 9989
+ 5 9990
+ 51 9991
+ 51 9992
+ 51 9993
+ 51 9994
+ 51 9995
+ 51 9996
+ 51 9997
+ 51 9998
+ 51 9999
+ 9966 10000
= 10001 1
+ 9925 9960
+ 51 10003
+ 9965 10000
+ 51 10005
= 10006 212
= 10005 1
+ 9924 9960
+ 51 10009
+ 9964 10000
+ 51 10011
= 10012 212
= 10011 1
+ 9923 9960
+ 51 10015
+ 9963 10000
+ 51 10017
= 10018 212
= 10017 1
+ 9922 9960
+ 51 10021
+ 9962 10000
+ 51 10023
= 10024 212
= 10023 1
+ 5743 9960
+ 51 10027
+ 5858 10000
+ 51 10029
= 10030 212
= 10029 1
+ 1 6245
+ 1 10033
+ 1 10034
+ 51 10035
+ 51 10036
+ 51 10037
+ 51 10038
+ 51 10039
+ 51 10040
+ 51 10041
+ 51 10042
+ 51 10043
+ 121 10044
+ 5 6272
+ 5 10046
+ 5 10047
+ 51 10048
+ 51 10049
+ 51 10050
+ 51 10051
+ 51 10052
+ 51 10053
+ 51 10054
+ 51 10055
+ 51 10056
+ 228 10057
= 10058 1
+ 121 10043
+ 51 10060
+ 228 10056
+ 51 10062
= 10063 212
= 10062 1
+ 121 10042
+ 51 10066
+ 228 10055
+ 51 10068
= 10069 212
= 10068 1
+ 121 10041
+ 51 10072
+ 228 10054
+ 51 10074
= 10075 212
= 10074 1
+ 121 10040
+ 51 10078
+ 228 10053
+ 51 10080
= 10081 212
= 10080 1
+ 121 10039
+ 51 10084
+ 228 10052
+ 51 10086
= 10087 212
= 10086 1
+ 121 10038
+ 51 10090
+ 228 10051
+ 51 10092
= 10093 212
= 10092 1
+ 121 10037
+ 51 10096
+ 228 10050
+ 51 10098
= 10099 212
= 10098 1
+ 121 10036
+ 51 10102
+ 228 10049
+ 51 10104
= 10105 212
= 10104 1
+ 121 10035
+ 51 10108
+ 228 10048
+ 51 10110
= 10111 212
= 10110 1
+ 121 10034
+ 1 10114
+ 228 10047
+ 5 10116
= 10117 8
= 10116 1
+ 121 10033
+ 1 10120
+ 228 10046
+ 5 10122
= 10123 8
= 10122 1
+ 1 6318
+ 5 6320
= 10127 8
refl 10126
law 10129
subst 10128 6318 5768 6540 10130
spec 6492 6245 6493
subst 10125 10126 5769 10131 10132
refl 10121
law 10134
subst 10124 10120 5769 10133 10135
spec 6492 10033 6493
subst 10119 10121 5770 10136 10137
refl 10115
law 10139
subst 10118 10114 5770 10138 10140
spec 6492 10034 6493
subst 10113 10115 5771 10141 10142
refl 10109
law 10144
subst 10112 10108 5771 10143 10145
spec 6546 10035 6547
subst 10107 10109 5772 10146 10147
refl 10103
law 10149
subst 10106 10102 5772 10148 10150
spec 6546 10036 6547
subst 10101 10103 5773 10151 10152
refl 10097
law 10154
subst 10100 10096 5773 10153 10155
spec 6546 10037 6547
subst 10095 10097 5774 10156 10157
refl 10091
law 10159
subst 10094 10090 5774 10158 10160
spec 6546 10038 6547
subst 10089 10091 5775 10161 10162
refl 10085
law 10164
subst 10088 10084 5775 10163 10165
spec 6546 10039 6547
subst 10083 10085 5776 10166 10167
refl 10079
law 10169
subst 10082 10078 5776 10168 10170
spec 6546 10040 6547
subst 10077 10079 5777 10171 10172
refl 10073
law 10174
subst 10076 10072 5777 10173 10175
spec 6546 10041 6547
subst 10071 10073 5778 10176 10177
refl 10067
law 10179
subst 10070 10066 5778 10178 10180
spec 6546 10042 6547
subst 10065 10067 5779 10181 10182
refl 10061
law 10184
subst 10064 10060 5779 10183 10185
spec 6546 10043 6547
subst 10059 10061 5780 10186 10187
+ 5742 9960
+ 121 10189
+ 5857 10000
+ 228 10191
= 10192 605
= 10191 1
+ 1 6604
+ 1 10195
+ 1 10196
+ 51 10197
+ 51 10198
+ 51 10199
+ 51 10200
+ 51 10201
+ 51 10202
+ 51 10203
+ 51 10204
+ 51 10205
+ 121 10206
+ 5 6631
+ 5 10208
+ 5 10209
+ 51 10210
+ 51 10211
+ 51 10212
+ 51 10213
+ 51 10214
+ 51 10215
+ 51 10216
+ 51 10217
+ 51 10218
+ 228 10219
= 10220 1
+ 121 10205
+ 51 10222
+ 228 10218
+ 51 10224
= 10225 212
= 10224 1
+ 121 10204
+ 51 10228
+ 228 10217
+ 51 10230
= 10231 212
= 10230 1
+ 121 10203
+ 51 10234
+ 228 10216
+ 51 10236
= 10237 212
= 10236 1
+ 121 10202
+ 51 10240
+ 228 10215
+ 51 10242
= 10243 212
= 10242 1
+ 121 10201
+ 51 10246
+ 228 10214
+ 51 10248
= 10249 212
= 10248 1
+ 121 10200
+ 51 10252
+ 228 10213
+ 51 10254
= 10255 212
= 10254 1
+ 121 10199
+ 51 10258
+ 228 10212
+ 51 10260
= 10261 212
= 10260 1
+ 121 10198
+ 51 10264
+ 228 10211
+ 51 10266
= 10267 212
= 10266 1
+ 121 10197
+ 51 10270
+ 228 10210
+ 51 10272
= 10273 212
= 10272 1
+ 121 10196
+ 1 10276
+ 228 10209
+ 5 10278
= 10279 8
= 10278 1
+ 121 10195
+ 1 10282
+ 228 10208
+ 5 10284
= 10285 8
= 10284 1
+ 1 6677
+ 5 6679
= 10289 8
refl 10288
law 10291
subst 10290 6677 6245 6880 10292
spec 6492 6604 6493
subst 10287 10288 10033 10293 10294
refl 10283
law 10296
subst 10286 10282 10033 10295 10297
spec 6492 10195 6493
subst 10281 10283 10034 10298 10299
refl 10277
law 10301
subst 10280 10276 10034 10300 10302
spec 6492 10196 6493
subst 10275 10277 10035 10303 10304
refl 10271
law 10306
subst 10274 10270 10035 10305 10307
spec 6546 10197 6547
subst 10269 10271 10036 10308 10309
refl 10265
law 10311
subst 10268 10264 10036 10310 10312
spec 6546 10198 6547
subst 10263 10265 10037 10313 10314
refl 10259
law 10316
subst 10262 10258 10037 10315 10317
spec 6546 10199 6547
subst 10257 10259 10038 10318 10319
refl 10253
law 10321
subst 10256 10252 10038 10320 10322
spec 6546 10200 6547
subst 10251 10253 10039 10323 10324
refl 10247
law 10326
subst 10250 10246 10039 10325 10327
spec 6546 10201 6547
subst 10245 10247 10040 10328 10329
refl 10241
law 10331
subst 10244 10240 10040 10330 10332
spec 6546 10202 6547
subst 10239 10241 10041 10333 10334
refl 10235
law 10336
subst 10238 10234 10041 10335 10337
spec 6546 10203 6547
subst 10233 10235 10042 10338 10339
refl 10229
law 10341
subst 10232 10228 10042 10340 10342
spec 6546 10204 6547
subst 10227 10229 10043 10343 10344
refl 10223
law 10346
subst 10226 10222 10043 10345 10347
spec 6546 10205 6547
subst 10221 10223 10044 10348 10349
+ 5741 9960
+ 121 10351
+ 5856 10000
+ 228 10353
= 10354 605
= 10353 1
+ 1 5839
+ 1 10357
+ 1 10358
+ 51 10359
+ 51 10360
+ 51 10361
+ 51 10362
+ 51 10363
+ 51 10364
+ 51 10365
+ 51 10366
+ 51 10367
+ 121 10368
+ 5 5880
+ 5 10370
+ 5 10371
+ 51 10372
+ 51 10373
+ 51 10374
+ 51 10375
+ 51 10376
+ 51 10377
+ 51 10378
+ 51 10379
+ 51 10380
+ 228 10381
= 10382 1
+ 121 10367
+ 51 10384
+ 228 10380
+ 51 10386
= 10387 212
= 10386 1
+ 121 10366
+ 51 10390
+ 228 10379
+ 51 10392
= 10393 212
= 10392 1
+ 121 10365
+ 51 10396
+ 228 10378
+ 51 10398
= 10399 212
= 10398 1
+ 121 10364
+ 51 10402
+ 228 10377
+ 51 10404
= 10405 212
= 10404 1
+ 121 10363
+ 51 10408
+ 228 10376
+ 51 10410
= 10411 212
= 10410 1
+ 121 10362
+ 51 10414
+ 228 10375
+ 51 10416
= 10417 212
= 10416 1
+ 121 10361
+ 51 10420
+ 228 10374
+ 51 10422
= 10423 212
= 10422 1
+ 121 10360
+ 51 10426
+ 228 10373
+ 51 10428
= 10429 212
= 10428 1
+ 121 10359
+ 51 10432
+ 228 10372
+ 51 10434
= 10435 212
= 10434 1
+ 121 10358
+ 1 10438
+ 228 10371
+ 5 10440
= 10441 8
= 10440 1
+ 121 10357
+ 1 10444
+ 228 10370
+ 5 10446
= 10447 8
= 10446 1
+ 1 6958
+ 5 6960
= 10451 8
refl 10450
law 10453
subst 10452 6958 6604 7161 10454
spec 6492 5839 6493
subst 10449 10450 10195 10455 10456
refl 10445
law 10458
subst 10448 10444 10195 10457 10459
spec 6492 10357 6493
subst 10443 10445 10196 10460 10461
refl 10439
law 10463
subst 10442 10438 10196 10462 10464
spec 6492 10358 6493
subst 10437 10439 10197 10465 10466
refl 10433
law 10468
subst 10436 10432 10197 10467 10469
spec 6546 10359 6547
subst 10431 10433 10198 10470 10471
refl 10427
law 10473
subst 10430 10426 10198 10472 10474
spec 6546 10360 6547
subst 10425 10427 10199 10475 10476
refl 10421
law 10478
subst 10424 10420 10199 10477 10479
spec 6546 10361 6547
subst 10419 10421 10200 10480 10481
refl 10415
law 10483
subst 10418 10414 10200 10482 10484
spec 6546 10362 6547
subst 10413 10415 10201 10485 10486
refl 10409
law 10488
subst 10412 10408 10201 10487 10489
spec 6546 10363 6547
subst 10407 10409 10202 10490 10491
refl 10403
law 10493
subst 10406 10402 10202 10492 10494
spec 6546 10364 6547
subst 10401 10403 10203 10495 10496
refl 10397
law 10498
subst 10400 10396 10203 10497 10499
spec 6546 10365 6547
subst 10395 10397 10204 10500 10501
refl 10391
law 10503
subst 10394 10390 10204 10502 10504
spec 6546 10366 6547
subst 10389 10391 10205 10505 10506
refl 10385
law 10508
subst 10388 10384 10205 10507 10509
spec 6546 10367 6547
subst 10383 10385 10206 10510 10511
+ 5740 9960
+ 121 10513
+ 5855 10000
+ 228 10515
= 10516 605
= 10515 1
+ 1 7437
+ 1 10519
+ 1 10520
+ 1 10521
+ 1 10522
+ 1 10523
+ 51 10524
+ 51 10525
+ 51 10526
+ 51 10527
+ 51 10528
+ 51 10529
+ 51 10530
+ 51 10531
+ 51 10532
+ 121 10533
+ 5 7454
+ 5 10535
+ 5 10536
+ 5 10537
+ 5 10538
+ 5 10539
+ 51 10540
+ 51 10541
+ 51 10542
+ 51 10543
+ 51 10544
+ 51 10545
+ 51 10546
+ 51 10547
+ 51 10548
+ 228 10549
= 10550 1
+ 121 10532
+ 51 10552
+ 228 10548
+ 51 10554
= 10555 212
= 10554 1
+ 121 10531
+ 51 10558
+ 228 10547
+ 51 10560
= 10561 212
= 10560 1
+ 121 10530
+ 51 10564
+ 228 10546
+ 51 10566
= 10567 212
= 10566 1
+ 121 10529
+ 51 10570
+ 228 10545
+ 51 10572
= 10573 212
= 10572 1
+ 121 10528
+ 51 10576
+ 228 10544
+ 51 10578
= 10579 212
= 10578 1
+ 121 10527
+ 51 10582
+ 228 10543
+ 51 10584
= 10585 212
= 10584 1
+ 121 10526
+ 51 10588
+ 228 10542
+ 51 10590
= 10591 212
= 10590 1
+ 121 10525
+ 51 10594
+ 228 10541
+ 51 10596
= 10597 212
= 10596 1
+ 121 10524
+ 51 10600
+ 228 10540
+ 51 10602
= 10603 212
= 10602 1
+ 121 10523
+ 1 10606
+ 228 10539
+ 5 10608
= 10609 8
= 10608 1
+ 121 10522
+ 1 10612
+ 228 10538
+ 5 10614
= 10615 8
= 10614 1
+ 121 10521
+ 1 10618
+ 228 10537
+ 5 10620
= 10621 8
= 10620 1
+ 121 10520
+ 1 10624
+ 228 10536
+ 5 10626
= 10627 8
= 10626 1
+ 121 10519
+ 1 10630
+ 228 10535
+ 5 10632
= 10633 8
= 10632 1
+ 1 7438
+ 5 7455
= 10637 8
refl 10636
law 10639
subst 10638 7438 5836 7621 10640
spec 6492 7437 6493
subst 10635 10636 5837 10641 10642
refl 10631
law 10644
subst 10634 10630 5837 10643 10645
spec 6492 10519 6493
subst 10629 10631 5838 10646 10647
refl 10625
law 10649
subst 10628 10624 5838 10648 10650
spec 6492 10520 6493
subst 10623 10625 5839 10651 10652
refl 10619
law 10654
subst 10622 10618 5839 10653 10655
spec 6492 10521 6493
subst 10617 10619 10357 10656 10657
refl 10613
law 10659
subst 10616 10612 10357 10658 10660
spec 6492 10522 6493
subst 10611 10613 10358 10661 10662
refl 10607
law 10664
subst 10610 10606 10358 10663 10665
spec 6492 10523 6493
subst 10605 10607 10359 10666 10667
refl 10601
law 10669
subst 10604 10600 10359 10668 10670
spec 6546 10524 6547
subst 10599 10601 10360 10671 10672
refl 10595
law 10674
subst 10598 10594 10360 10673 10675
spec 6546 10525 6547
subst 10593 10595 10361 10676 10677
refl 10589
law 10679
subst 10592 10588 10361 10678 10680
spec 6546 10526 6547
subst 10587 10589 10362 10681 10682
refl 10583
law 10684
subst 10586 10582 10362 10683 10685
spec 6546 10527 6547
subst 10581 10583 10363 10686 10687
refl 10577
law 10689
subst 10580 10576 10363 10688 10690
spec 6546 10528 6547
subst 10575 10577 10364 10691 10692
refl 10571
law 10694
subst 10574 10570 10364 10693 10695
spec 6546 10529 6547
subst 10569 10571 10365 10696 10697
refl 10565
law 10699
subst 10568 10564 10365 10698 10700
spec 6546 10530 6547
subst 10563 10565 10366 10701 10702
refl 10559
law 10704
subst 10562 10558 10366 10703 10705
spec 6546 10531 6547
subst 10557 10559 10367 10706 10707
refl 10553
law 10709
subst 10556 10552 10367 10708 10710
spec 6546 10532 6547
subst 10551 10553 10368 10711 10712
+ 5739 9960
+ 121 10714
+ 5854 10000
+ 228 10716
= 10717 605
= 10716 1
+ 1 7643
+ 1 10720
+ 1 10721
+ 1 10722
+ 1 10723
+ 1 10724
+ 51 10725
+ 51 10726
+ 51 10727
+ 51 10728
+ 51 10729
+ 51 10730
+ 51 10731
+ 51 10732
+ 51 10733
+ 121 10734
+ 5 7660
+ 5 10736
+ 5 10737
+ 5 10738
+ 5 10739
+ 5 10740
+ 51 10741
+ 51 10742
+ 51 10743
+ 51 10744
+ 51 10745
+ 51 10746
+ 51 10747
+ 51 10748
+ 51 10749
+ 228 10750
= 10751 1
+ 121 10733
+ 51 10753
+ 228 10749
+ 51 10755
= 10756 212
= 10755 1
+ 121 10732
+ 51 10759
+ 228 10748
+ 51 10761
= 10762 212
= 10761 1
+ 121 10731
+ 51 10765
+ 228 10747
+ 51 10767
= 10768 212
= 10767 1
+ 121 10730
+ 51 10771
+ 228 10746
+ 51 10773
= 10774 212
= 10773 1
+ 121 10729
+ 51 10777
+ 228 10745
+ 51 10779
= 10780 212
= 10779 1
+ 121 10728
+ 51 10783
+ 228 10744
+ 51 10785
= 10786 212
= 10785 1
+ 121 10727
+ 51 10789
+ 228 10743
+ 51 10791
= 10792 212
= 10791 1
+ 121 10726
+ 51 10795
+ 228 10742
+ 51 10797
= 10798 212
= 10797 1
+ 121 10725
+ 51 10801
+ 228 10741
+ 51 10803
= 10804 212
= 10803 1
+ 121 10724
+ 1 10807
+ 228 10740
+ 5 10809
= 10810 8
= 10809 1
+ 121 10723
+ 1 10813
+ 228 10739
+ 5 10815
= 10816 8
= 10815 1
+ 121 10722
+ 1 10819
+ 228 10738
+ 5 10821
= 10822 8
= 10821 1
+ 121 10721
+ 1 10825
+ 228 10737
+ 5 10827
= 10828 8
= 10827 1
+ 121 10720
+ 1 10831
+ 228 10736
+ 5 10833
= 10834 8
= 10833 1
+ 1 7644
+ 5 7661
= 10838 8
refl 10837
law 10840
subst 10839 7644 7437 7827 10841
spec 6492 7643 6493
subst 10836 10837 10519 10842 10843
refl 10832
law 10845
subst 10835 10831 10519 10844 10846
spec 6492 10720 6493
subst 10830 10832 10520 10847 10848
refl 10826
law 10850
subst 10829 10825 10520 10849 10851
spec 6492 10721 6493
subst 10824 10826 10521 10852 10853
refl 10820
law 10855
subst 10823 10819 10521 10854 10856
spec 6492 10722 6493
subst 10818 10820 10522 10857 10858
refl 10814
law 10860
subst 10817 10813 10522 10859 10861
spec 6492 10723 6493
subst 10812 10814 10523 10862 10863
refl 10808
law 10865
subst 10811 10807 10523 10864 10866
spec 6492 10724 6493
subst 10806 10808 10524 10867 10868
refl 10802
law 10870
subst 10805 10801 10524 10869 10871
spec 6546 10725 6547
subst 10800 10802 10525 10872 10873
refl 10796
law 10875
subst 10799 10795 10525 10874 10876
spec 6546 10726 6547
subst 10794 10796 10526 10877 10878
refl 10790
law 10880
subst 10793 10789 10526 10879 10881
spec 6546 10727 6547
subst 10788 10790 10527 10882 10883
refl 10784
law 10885
subst 10787 10783 10527 10884 10886
spec 6546 10728 6547
subst 10782 10784 10528 10887 10888
refl 10778
law 10890
subst 10781 10777 10528 10889 10891
spec 6546 10729 6547
subst 10776 10778 10529 10892 10893
refl 10772
law 10895
subst 10775 10771 10529 10894 10896
spec 6546 10730 6547
subst 10770 10772 10530 10897 10898
refl 10766
law 10900
subst 10769 10765 10530 10899 10901
spec 6546 10731 6547
subst 10764 10766 10531 10902 10903
refl 10760
law 10905
subst 10763 10759 10531 10904 10906
spec 6546 10732 6547
subst 10758 10760 10532 10907 10908
refl 10754
law 10910
subst 10757 10753 10532 10909 10911
spec 6546 10733 6547
subst 10752 10754 10533 10912 10913
+ 5738 9960
+ 121 10915
+ 5853 10000
+ 228 10917
= 10918 605
= 10917 1
+ 1 7342
+ 1 10921
+ 1 10922
+ 1 10923
+ 1 10924
+ 1 10925
+ 51 10926
+ 51 10927
+ 51 10928
+ 51 10929
+ 51 10930
+ 51 10931
+ 51 10932
+ 51 10933
+ 51 10934
+ 121 10935
+ 5 7359
+ 5 10937
+ 5 10938
+ 5 10939
+ 5 10940
+ 5 10941
+ 51 10942
+ 51 10943
+ 51 10944
+ 51 10945
+ 51 10946
+ 51 10947
+ 51 10948
+ 51 10949
+ 51 10950
+ 228 10951
= 10952 1
+ 121 10934
+ 51 10954
+ 228 10950
+ 51 10956
= 10957 212
= 10956 1
+ 121 10933
+ 51 10960
+ 228 10949
+ 51 10962
= 10963 212
= 10962 1
+ 121 10932
+ 51 10966
+ 228 10948
+ 51 10968
= 10969 212
= 10968 1
+ 121 10931
+ 51 10972
+ 228 10947
+ 51 10974
= 10975 212
= 10974 1
+ 121 10930
+ 51 10978
+ 228 10946
+ 51 10980
= 10981 212
= 10980 1
+ 121 10929
+ 51 10984
+ 228 10945
+ 51 10986
= 10987 212
= 10986 1
+ 121 10928
+ 51 10990
+ 228 10944
+ 51 10992
= 10993 212
= 10992 1
+ 121 10927
+ 51 10996
+ 228 10943
+ 51 10998
= 10999 212
= 10998 1
+ 121 10926
+ 51 11002
+ 228 10942
+ 51 11004
= 11005 212
= 11004 1
+ 121 10925
+ 1 11008
+ 228 10941
+ 5 11010
= 11011 8
= 11010 1
+ 121 10924
+ 1 11014
+ 228 10940
+ 5 11016
= 11017 8
= 11016 1
+ 121 10923
+ 1 11020
+ 228 10939
+ 5 11022
= 11023 8
= 11022 1
+ 121 10922
+ 1 11026
+ 228 10938
+ 5 11028
= 11029 8
= 11028 1
+ 121 10921
+ 1 11032
+ 228 10937
+ 5 11034
= 11035 8
= 11034 1
+ 1 7828
+ 5 7830
= 11039 8
refl 11038
law 11041
subst 11040 7828 7643 7998 11042
spec 6492 7342 6493
subst 11037 11038 10720 11043 11044
refl 11033
law 11046
subst 11036 11032 10720 11045 11047
spec 6492 10921 6493
subst 11031 11033 10721 11048 11049
refl 11027
law 11051
subst 11030 11026 10721 11050 11052
spec 6492 10922 6493
subst 11025 11027 10722 11053 11054
refl 11021
law 11056
subst 11024 11020 10722 11055 11057
spec 6492 10923 6493
subst 11019 11021 10723 11058 11059
refl 11015
law 11061
subst 11018 11014 10723 11060 11062
spec 6492 10924 6493
subst 11013 11015 10724 11063 11064
refl 11009
law 11066
subst 11012 11008 10724 11065 11067
spec 6492 10925 6493
subst 11007 11009 10725 11068 11069
refl 11003
law 11071
subst 11006 11002 10725 11070 11072
spec 6546 10926 6547
subst 11001 11003 10726 11073 11074
refl 10997
law 11076
subst 11000 10996 10726 11075 11077
spec 6546 10927 6547
subst 10995 10997 10727 11078 11079
refl 10991
law 11081
subst 10994 10990 10727 11080 11082
spec 6546 10928 6547
subst 10989 10991 10728 11083 11084
refl 10985
law 11086
subst 10988 10984 10728 11085 11087
spec 6546 10929 6547
subst 10983 10985 10729 11088 11089
refl 10979
law 11091
subst 10982 10978 10729 11090 11092
spec 6546 10930 6547
subst 10977 10979 10730 11093 11094
refl 10973
law 11096
subst 10976 10972 10730 11095 11097
spec 6546 10931 6547
subst 10971 10973 10731 11098 11099
refl 10967
law 11101
subst 10970 10966 10731 11100 11102
spec 6546 10932 6547
subst 10965 10967 10732 11103 11104
refl 10961
law 11106
subst 10964 10960 10732 11105 11107
spec 6546 10933 6547
subst 10959 10961 10733 11108 11109
refl 10955
law 11111
subst 10958 10954 10733 11110 11112
spec 6546 10934 6547
subst 10953 10955 10734 11113 11114
+ 5737 9960
+ 121 11116
+ 5852 10000
+ 228 11118
= 11119 605
= 11118 1
+ 5734 8292
+ 5734 11122
+ 5734 11123
+ 5733 11124
+ 5733 11125
+ 5733 11126
+ 1 11127
+ 1 11128
+ 1 11129
+ 1 11130
+ 1 11131
+ 1 11132
+ 1 11133
+ 1 11134
+ 1 11135
+ 1 11136
+ 1 11137
+ 1 11138
+ 1 11139
+ 51 11140
+ 51 11141
+ 51 11142
+ 51 11143
+ 51 11144
+ 51 11145
+ 51 11146
+ 51 11147
+ 51 11148
+ 121 11149
+ 5848 8296
+ 5848 11151
+ 5848 11152
+ 4001 11153
+ 4001 11154
+ 4001 11155
+ 5 11156
+ 5 11157
+ 5 11158
+ 5 11159
+ 5 11160
+ 5 11161
+ 5 11162
+ 5 11163
+ 5 11164
+ 5 11165
+ 5 11166
+ 5 11167
+ 5 11168
+ 51 11169
+ 51 11170
+ 51 11171
+ 51 11172
+ 51 11173
+ 51 11174
+ 51 11175
+ 51 11176
+ 51 11177
+ 228 11178
= 11179 1
+ 121 11148
+ 51 11181
+ 228 11177
+ 51 11183
= 11184 212
= 11183 1
+ 121 11147
+ 51 11187
+ 228 11176
+ 51 11189
= 11190 212
= 11189 1
+ 121 11146
+ 51 11193
+ 228 11175
+ 51 11195
= 11196 212
= 11195 1
+ 121 11145
+ 51 11199
+ 228 11174
+ 51 11201
= 11202 212
= 11201 1
+ 121 11144
+ 51 11205
+ 228 11173
+ 51 11207
= 11208 212
= 11207 1
+ 121 11143
+ 51 11211
+ 228 11172
+ 51 11213
= 11214 212
= 11213 1
+ 121 11142
+ 51 11217
+ 228 11171
+ 51 11219
= 11220 212
= 11219 1
+ 121 11141
+ 51 11223
+ 228 11170
+ 51 11225
= 11226 212
= 11225 1
+ 121 11140
+ 51 11229
+ 228 11169
+ 51 11231
= 11232 212
= 11231 1
+ 121 11139
+ 1 11235
+ 228 11168
+ 5 11237
= 11238 8
= 11237 1
+ 121 11138
+ 1 11241
+ 228 11167
+ 5 11243
= 11244 8
= 11243 1
+ 121 11137
+ 1 11247
+ 228 11166
+ 5 11249
= 11250 8
= 11249 1
+ 121 11136
+ 1 11253
+ 228 11165
+ 5 11255
= 11256 8
= 11255 1
+ 121 11135
+ 1 11259
+ 228 11164
+ 5 11261
= 11262 8
= 11261 1
+ 121 11134
+ 1 11265
+ 228 11163
+ 5 11267
= 11268 8
= 11267 1
+ 121 11133
+ 1 11271
+ 228 11162
+ 5 11273
= 11274 8
= 11273 1
+ 121 11132
+ 1 11277
+ 228 11161
+ 5 11279
= 11280 8
= 11279 1
+ 121 11131
+ 1 11283
+ 228 11160
+ 5 11285
= 11286 8
= 11285 1
+ 121 11130
+ 1 11289
+ 228 11159
+ 5 11291
= 11292 8
= 11291 1
+ 121 11129
+ 1 11295
+ 228 11158
+ 5 11297
= 11298 8
= 11297 1
+ 121 11128
+ 1 11301
+ 228 11157
+ 5 11303
= 11304 8
= 11303 1
+ 121 11127
+ 1 11307
+ 228 11156
+ 5 11309
= 11310 8
= 11309 1
+ 121 11126
+ 5733 11313
+ 228 11155
+ 4001 11315
= 11316 6388
= 11315 1
+ 121 11125
+ 5733 11319
+ 228 11154
+ 4001 11321
= 11322 6388
= 11321 1
+ 121 11124
+ 5733 11325
+ 228 11153
+ 4001 11327
= 11328 6388
= 11327 1
+ 121 11123
+ 5734 11331
+ 228 11152
+ 5848 11333
= 11334 6407
= 11333 1
+ 121 11122
+ 5734 11337
+ 228 11151
+ 5848 11339
= 11340 6407
= 11339 1
+ 5734 8293
+ 5848 8297
= 11344 6407
refl 11343
law 11346
subst 11345 8293 7329 8320 11347
spec 6435 8292 6441
subst 11342 11343 7330 11348 11349
refl 11338
law 11351
subst 11341 11337 7330 11350 11352
spec 6435 11122 6441
subst 11336 11338 7331 11353 11354
refl 11332
law 11356
subst 11335 11331 7331 11355 11357
spec 6435 11123 6441
subst 11330 11332 7332 11358 11359
refl 11326
law 11361
subst 11329 11325 7332 11360 11362
spec 6473 11124 6474
subst 11324 11326 7333 11363 11364
refl 11320
law 11366
subst 11323 11319 7333 11365 11367
spec 6473 11125 6474
subst 11318 11320 7334 11368 11369
refl 11314
law 11371
subst 11317 11313 7334 11370 11372
spec 6473 11126 6474
subst 11312 11314 7335 11373 11374
refl 11308
law 11376
subst 11311 11307 7335 11375 11377
spec 6492 11127 6493
subst 11306 11308 7336 11378 11379
refl 11302
law 11381
subst 11305 11301 7336 11380 11382
spec 6492 11128 6493
subst 11300 11302 7337 11383 11384
refl 11296
law 11386
subst 11299 11295 7337 11385 11387
spec 6492 11129 6493
subst 11294 11296 7338 11388 11389
refl 11290
law 11391
subst 11293 11289 7338 11390 11392
spec 6492 11130 6493
subst 11288 11290 7339 11393 11394
refl 11284
law 11396
subst 11287 11283 7339 11395 11397
spec 6492 11131 6493
subst 11282 11284 7340 11398 11399
refl 11278
law 11401
subst 11281 11277 7340 11400 11402
spec 6492 11132 6493
subst 11276 11278 7341 11403 11404
refl 11272
law 11406
subst 11275 11271 7341 11405 11407
spec 6492 11133 6493
subst 11270 11272 7342 11408 11409
refl 11266
law 11411
subst 11269 11265 7342 11410 11412
spec 6492 11134 6493
subst 11264 11266 10921 11413 11414
refl 11260
law 11416
subst 11263 11259 10921 11415 11417
spec 6492 11135 6493
subst 11258 11260 10922 11418 11419
refl 11254
law 11421
subst 11257 11253 10922 11420 11422
spec 6492 11136 6493
subst 11252 11254 10923 11423 11424
refl 11248
law 11426
subst 11251 11247 10923 11425 11427
spec 6492 11137 6493
subst 11246 11248 10924 11428 11429
refl 11242
law 11431
subst 11245 11241 10924 11430 11432
spec 6492 11138 6493
subst 11240 11242 10925 11433 11434
refl 11236
law 11436
subst 11239 11235 10925 11435 11437
spec 6492 11139 6493
subst 11234 11236 10926 11438 11439
refl 11230
law 11441
subst 11233 11229 10926 11440 11442
spec 6546 11140 6547
subst 11228 11230 10927 11443 11444
refl 11224
law 11446
subst 11227 11223 10927 11445 11447
spec 6546 11141 6547
subst 11222 11224 10928 11448 11449
refl 11218
law 11451
subst 11221 11217 10928 11450 11452
spec 6546 11142 6547
subst 11216 11218 10929 11453 11454
refl 11212
law 11456
subst 11215 11211 10929 11455 11457
spec 6546 11143 6547
subst 11210 11212 10930 11458 11459
refl 11206
law 11461
subst 11209 11205 10930 11460 11462
spec 6546 11144 6547
subst 11204 11206 10931 11463 11464
refl 11200
law 11466
subst 11203 11199 10931 11465 11467
spec 6546 11145 6547
subst 11198 11200 10932 11468 11469
refl 11194
law 11471
subst 11197 11193 10932 11470 11472
spec 6546 11146 6547
subst 11192 11194 10933 11473 11474
refl 11188
law 11476
subst 11191 11187 10933 11475 11477
spec 6546 11147 6547
subst 11186 11188 10934 11478 11479
refl 11182
law 11481
subst 11185 11181 10934 11480 11482
spec 6546 11148 6547
subst 11180 11182 10935 11483 11484
+ 5736 9960
+ 121 11486
+ 5851 10000
+ 228 11488
= 11489 605
= 11488 1
+ 121 5735
+ 121 11492
+ 121 11493
+ 121 11494
+ 121 11495
+ 121 11496
+ 5734 11497
+ 5734 11498
+ 5734 11499
+ 5734 11500
+ 5734 11501
+ 5734 11502
+ 5733 11503
+ 5733 11504
+ 5733 11505
+ 1 11506
+ 1 11507
+ 1 11508
+ 1 11509
+ 1 11510
+ 1 11511
+ 1 11512
+ 1 11513
+ 1 11514
+ 1 11515
+ 1 11516
+ 1 11517
+ 1 11518
+ 51 11519
+ 51 11520
+ 51 11521
+ 51 11522
+ 51 11523
+ 51 11524
+ 51 11525
+ 51 11526
+ 51 11527
+ 2494 11528
+ 228 5850
+ 228 11530
+ 228 11531
+ 228 11532
+ 228 11533
+ 228 11534
+ 5848 11535
+ 5848 11536
+ 5848 11537
+ 5848 11538
+ 5848 11539
+ 5848 11540
+ 4001 11541
+ 4001 11542
+ 4001 11543
+ 5 11544
+ 5 11545
+ 5 11546
+ 5 11547
+ 5 11548
+ 5 11549
+ 5 11550
+ 5 11551
+ 5 11552
+ 5 11553
+ 5 11554
+ 5 11555
+ 5 11556
+ 51 11557
+ 51 11558
+ 51 11559
+ 51 11560
+ 51 11561
+ 51 11562
+ 51 11563
+ 51 11564
+ 51 11565
+ 5849 11566
= 11567 1
+ 2494 11527
+ 51 11569
+ 5849 11565
+ 51 11571
= 11572 212
= 11571 1
+ 2494 11526
+ 51 11575
+ 5849 11564
+ 51 11577
= 11578 212
= 11577 1
+ 2494 11525
+ 51 11581
+ 5849 11563
+ 51 11583
= 11584 212
= 11583 1
+ 2494 11524
+ 51 11587
+ 5849 11562
+ 51 11589
= 11590 212
= 11589 1
+ 2494 11523
+ 51 11593
+ 5849 11561
+ 51 11595
= 11596 212
= 11595 1
+ 2494 11522
+ 51 11599
+ 5849 11560
+ 51 11601
= 11602 212
= 11601 1
+ 2494 11521
+ 51 11605
+ 5849 11559
+ 51 11607
= 11608 212
= 11607 1
+ 2494 11520
+ 51 11611
+ 5849 11558
+ 51 11613
= 11614 212
= 11613 1
+ 2494 11519
+ 51 11617
+ 5849 11557
+ 51 11619
= 11620 212
= 11619 1
+ 2494 11518
+ 1 11623
+ 5849 11556
+ 5 11625
= 11626 8
= 11625 1
+ 2494 11517
+ 1 11629
+ 5849 11555
+ 5 11631
= 11632 8
= 11631 1
+ 2494 11516
+ 1 11635
+ 5849 11554
+ 5 11637
= 11638 8
= 11637 1
+ 2494 11515
+ 1 11641
+ 5849 11553
+ 5 11643
= 11644 8
= 11643 1
+ 2494 11514
+ 1 11647
+ 5849 11552
+ 5 11649
= 11650 8
= 11649 1
+ 2494 11513
+ 1 11653
+ 5849 11551
+ 5 11655
= 11656 8
= 11655 1
+ 2494 11512
+ 1 11659
+ 5849 11550
+ 5 11661
= 11662 8
= 11661 1
+ 2494 11511
+ 1 11665
+ 5849 11549
+ 5 11667
= 11668 8
= 11667 1
+ 2494 11510
+ 1 11671
+ 5849 11548
+ 5 11673
= 11674 8
= 11673 1
+ 2494 11509
+ 1 11677
+ 5849 11547
+ 5 11679
= 11680 8
= 11679 1
+ 2494 11508
+ 1 11683
+ 5849 11546
+ 5 11685
= 11686 8
= 11685 1
+ 2494 11507
+ 1 11689
+ 5849 11545
+ 5 11691
= 11692 8
= 11691 1
+ 2494 11506
+ 1 11695
+ 5849 11544
+ 5 11697
= 11698 8
= 11697 1
+ 2494 11505
+ 5733 11701
+ 5849 11543
+ 4001 11703
= 11704 6388
= 11703 1
+ 2494 11504
+ 5733 11707
+ 5849 11542
+ 4001 11709
= 11710 6388
= 11709 1
+ 2494 11503
+ 5733 11713
+ 5849 11541
+ 4001 11715
= 11716 6388
= 11715 1
+ 2494 11502
+ 5734 11719
+ 5849 11540
+ 5848 11721
= 11722 6407
= 11721 1
+ 2494 11501
+ 5734 11725
+ 5849 11539
+ 5848 11727
= 11728 6407
= 11727 1
+ 2494 11500
+ 5734 11731
+ 5849 11538
+ 5848 11733
= 11734 6407
= 11733 1
+ 2494 11499
+ 5734 11737
+ 5849 11537
+ 5848 11739
= 11740 6407
= 11739 1
+ 2494 11498
+ 5734 11743
+ 5849 11536
+ 5848 11745
= 11746 6407
= 11745 1
+ 2494 11497
+ 5734 11749
+ 5849 11535
+ 5848 11751
= 11752 6407
= 11751 1
+ 2494 11496
+ 121 11755
+ 5849 11534
+ 228 11757
= 11758 605
= 11757 1
+ 2494 11495
+ 121 11761
+ 5849 11533
+ 228 11763
= 11764 605
= 11763 1
+ 2494 11494
+ 121 11767
+ 5849 11532
+ 228 11769
= 11770 605
= 11769 1
+ 2494 11493
+ 121 11773
+ 5849 11531
+ 228 11775
= 11776 605
= 11775 1
+ 2494 11492
+ 121 11779
+ 5849 11530
+ 228 11781
= 11782 605
+ 5849 605
+ 228 8604
= 11784 11785
* 536 536
+ 11787 8
+ 11787 1
+ 5 11789
= 11788 11790
all 11791
spec 34 2494 414
spec 11792 121 11793
spec 11786 5735 11794
refl 11780
law 11796
subst 11783 11779 5737 11795 11797
spec 11786 11492 11794
subst 11778 11780 5738 11798 11799
refl 11774
law 11801
subst 11777 11773 5738 11800 11802
spec 11786 11493 11794
subst 11772 11774 5739 11803 11804
refl 11768
law 11806
subst 11771 11767 5739 11805 11807
spec 11786 11494 11794
subst 11766 11768 5740 11808 11809
refl 11762
law 11811
subst 11765 11761 5740 11810 11812
spec 11786 11495 11794
subst 11760 11762 5741 11813 11814
refl 11756
law 11816
subst 11759 11755 5741 11815 11817
spec 11786 11496 11794
subst 11754 11756 5742 11818 11819
refl 11750
law 11821
subst 11753 11749 5742 11820 11822
+ 5849 6407
+ 5848 8604
= 11824 11825
spec 11792 5734 11793
spec 11826 11497 11827
subst 11748 11750 8290 11823 11828
refl 11744
law 11830
subst 11747 11743 8290 11829 11831
spec 11826 11498 11827
subst 11742 11744 8291 11832 11833
refl 11738
law 11835
subst 11741 11737 8291 11834 11836
spec 11826 11499 11827
subst 11736 11738 8292 11837 11838
refl 11732
law 11840
subst 11735 11731 8292 11839 11841
spec 11826 11500 11827
subst 11730 11732 11122 11842 11843
refl 11726
law 11845
subst 11729 11725 11122 11844 11846
spec 11826 11501 11827
subst 11724 11726 11123 11847 11848
refl 11720
law 11850
subst 11723 11719 11123 11849 11851
spec 11826 11502 11827
subst 11718 11720 11124 11852 11853
refl 11714
law 11855
subst 11717 11713 11124 11854 11856
+ 5849 6388
+ 4001 8604
= 11858 11859
spec 11792 5733 11793
spec 11860 11503 11861
subst 11712 11714 11125 11857 11862
refl 11708
law 11864
subst 11711 11707 11125 11863 11865
spec 11860 11504 11861
subst 11706 11708 11126 11866 11867
refl 11702
law 11869
subst 11705 11701 11126 11868 11870
spec 11860 11505 11861
subst 11700 11702 11127 11871 11872
refl 11696
law 11874
subst 11699 11695 11127 11873 11875
+ 5849 8
+ 5 8604
= 11877 11878
spec 11792 1 11793
spec 11879 11506 11880
subst 11694 11696 11128 11876 11881
refl 11690
law 11883
subst 11693 11689 11128 11882 11884
spec 11879 11507 11880
subst 11688 11690 11129 11885 11886
refl 11684
law 11888
subst 11687 11683 11129 11887 11889
spec 11879 11508 11880
subst 11682 11684 11130 11890 11891
refl 11678
law 11893
subst 11681 11677 11130 11892 11894
spec 11879 11509 11880
subst 11676 11678 11131 11895 11896
refl 11672
law 11898
subst 11675 11671 11131 11897 11899
spec 11879 11510 11880
subst 11670 11672 11132 11900 11901
refl 11666
law 11903
subst 11669 11665 11132 11902 11904
spec 11879 11511 11880
subst 11664 11666 11133 11905 11906
refl 11660
law 11908
subst 11663 11659 11133 11907 11909
spec 11879 11512 11880
subst 11658 11660 11134 11910 11911
refl 11654
law 11913
subst 11657 11653 11134 11912 11914
spec 11879 11513 11880
subst 11652 11654 11135 11915 11916
refl 11648
law 11918
subst 11651 11647 11135 11917 11919
spec 11879 11514 11880
subst 11646 11648 11136 11920 11921
refl 11642
law 11923
subst 11645 11641 11136 11922 11924
spec 11879 11515 11880
subst 11640 11642 11137 11925 11926
refl 11636
law 11928
subst 11639 11635 11137 11927 11929
spec 11879 11516 11880
subst 11634 11636 11138 11930 11931
refl 11630
law 11933
subst 11633 11629 11138 11932 11934
spec 11879 11517 11880
subst 11628 11630 11139 11935 11936
refl 11624
law 11938
subst 11627 11623 11139 11937 11939
spec 11879 11518 11880
subst 11622 11624 11140 11940 11941
refl 11618
law 11943
subst 11621 11617 11140 11942 11944
+ 5849 212
+ 51 8604
= 11946 11947
spec 11792 51 11793
spec 11948 11519 11949
subst 11616 11618 11141 11945 11950
refl 11612
law 11952
subst 11615 11611 11141 11951 11953
spec 11948 11520 11949
subst 11610 11612 11142 11954 11955
refl 11606
law 11957
subst 11609 11605 11142 11956 11958
spec 11948 11521 11949
subst 11604 11606 11143 11959 11960
refl 11600
law 11962
subst 11603 11599 11143 11961 11963
spec 11948 11522 11949
subst 11598 11600 11144 11964 11965
refl 11594
law 11967
subst 11597 11593 11144 11966 11968
spec 11948 11523 11949
subst 11592 11594 11145 11969 11970
refl 11588
law 11972
subst 11591 11587 11145 11971 11973
spec 11948 11524 11949
subst 11586 11588 11146 11974 11975
refl 11582
law 11977
subst 11585 11581 11146 11976 11978
spec 11948 11525 11949
subst 11580 11582 11147 11979 11980
refl 11576
law 11982
subst 11579 11575 11147 11981 11983
spec 11948 11526 11949
subst 11574 11576 11148 11984 11985
refl 11570
law 11987
subst 11573 11569 11148 11986 11988
spec 11948 11527 11949
subst 11568 11570 11149 11989 11990
+ 5735 9960
+ 2494 11992
+ 5850 10000
+ 5849 11994
= 11995 8604
= 11994 1
+ 121 2494
+ 121 11998
+ 121 11999
+ 121 12000
+ 121 12001
+ 121 12002
+ 5734 12003
+ 5734 12004
+ 5734 12005
+ 5734 12006
+ 5734 12007
+ 5734 12008
+ 5733 12009
+ 5733 12010
+ 5733 12011
+ 1 12012
+ 1 12013
+ 1 12014
+ 1 12015
+ 1 12016
+ 1 12017
+ 1 12018
+ 1 12019
+ 1 12020
+ 1 12021
+ 1 12022
+ 1 12023
+ 1 12024
+ 51 12025
+ 51 12026
+ 51 12027
+ 51 12028
+ 51 12029
+ 51 12030
+ 51 12031
+ 51 12032
+ 51 12033
+ 2494 12034
+ 228 5849
+ 228 12036
+ 228 12037
+ 228 12038
+ 228 12039
+ 228 12040
+ 5848 12041
+ 5848 12042
+ 5848 12043
+ 5848 12044
+ 5848 12045
+ 5848 12046
+ 4001 12047
+ 4001 12048
+ 4001 12049
+ 5 12050
+ 5 12051
+ 5 12052
+ 5 12053
+ 5 12054
+ 5 12055
+ 5 12056
+ 5 12057
+ 5 12058
+ 5 12059
+ 5 12060
+ 5 12061
+ 5 12062
+ 51 12063
+ 51 12064
+ 51 12065
+ 51 12066
+ 51 12067
+ 51 12068
+ 51 12069
+ 51 12070
+ 51 12071
+ 5849 12072
= 12073 1
+ 2494 12033
+ 51 12075
+ 5849 12071
+ 51 12077
= 12078 212
= 12077 1
+ 2494 12032
+ 51 12081
+ 5849 12070
+ 51 12083
= 12084 212
= 12083 1
+ 2494 12031
+ 51 12087
+ 5849 12069
+ 51 12089
= 12090 212
= 12089 1
+ 2494 12030
+ 51 12093
+ 5849 12068
+ 51 12095
= 12096 212
= 12095 1
+ 2494 12029
+ 51 12099
+ 5849 12067
+ 51 12101
= 12102 212
= 12101 1
+ 2494 12028
+ 51 12105
+ 5849 12066
+ 51 12107
= 12108 212
= 12107 1
+ 2494 12027
+ 51 12111
+ 5849 12065
+ 51 12113
= 12114 212
= 12113 1
+ 2494 12026
+ 51 12117
+ 5849 12064
+ 51 12119
= 12120 212
= 12119 1
+ 2494 12025
+ 51 12123
+ 5849 12063
+ 51 12125
= 12126 212
= 12125 1
+ 2494 12024
+ 1 12129
+ 5849 12062
+ 5 12131
= 12132 8
= 12131 1
+ 2494 12023
+ 1 12135
+ 5849 12061
+ 5 12137
= 12138 8
= 12137 1
+ 2494 12022
+ 1 12141
+ 5849 12060
+ 5 12143
= 12144 8
= 12143 1
+ 2494 12021
+ 1 12147
+ 5849 12059
+ 5 12149
= 12150 8
= 12149 1
+ 2494 12020
+ 1 12153
+ 5849 12058
+ 5 12155
= 12156 8
= 12155 1
+ 2494 12019
+ 1 12159
+ 5849 12057
+ 5 12161
= 12162 8
= 12161 1
+ 2494 12018
+ 1 12165
+ 5849 12056
+ 5 12167
= 12168 8
= 12167 1
+ 2494 12017
+ 1 12171
+ 5849 12055
+ 5 12173
= 12174 8
= 12173 1
+ 2494 12016
+ 1 12177
+ 5849 12054
+ 5 12179
= 12180 8
= 12179 1
+ 2494 12015
+ 1 12183
+ 5849 12053
+ 5 12185
= 12186 8
= 12185 1
+ 2494 12014
+ 1 12189
+ 5849 12052
+ 5 12191
= 12192 8
= 12191 1
+ 2494 12013
+ 1 12195
+ 5849 12051
+ 5 12197
= 12198 8
= 12197 1
+ 2494 12012
+ 1 12201
+ 5849 12050
+ 5 12203
= 12204 8
= 12203 1
+ 2494 12011
+ 5733 12207
+ 5849 12049
+ 4001 12209
= 12210 6388
= 12209 1
+ 2494 12010
+ 5733 12213
+ 5849 12048
+ 4001 12215
= 12216 6388
= 12215 1
+ 2494 12009
+ 5733 12219
+ 5849 12047
+ 4001 12221
= 12222 6388
= 12221 1
+ 2494 12008
+ 5734 12225
+ 5849 12046
+ 5848 12227
= 12228 6407
= 12227 1
+ 2494 12007
+ 5734 12231
+ 5849 12045
+ 5848 12233
= 12234 6407
= 12233 1
+ 2494 12006
+ 5734 12237
+ 5849 12044
+ 5848 12239
= 12240 6407
= 12239 1
+ 2494 12005
+ 5734 12243
+ 5849 12043
+ 5848 12245
= 12246 6407
= 12245 1
+ 2494 12004
+ 5734 12249
+ 5849 12042
+ 5848 12251
= 12252 6407
= 12251 1
+ 2494 12003
+ 5734 12255
+ 5849 12041
+ 5848 12257
= 12258 6407
= 12257 1
+ 2494 12002
+ 121 12261
+ 5849 12040
+ 228 12263
= 12264 605
= 12263 1
+ 2494 12001
+ 121 12267
+ 5849 12039
+ 228 12269
= 12270 605
= 12269 1
+ 2494 12000
+ 121 12273
+ 5849 12038
+ 228 12275
= 12276 605
= 12275 1
+ 2494 11999
+ 121 12279
+ 5849 12037
+ 228 12281
= 12282 605
= 12281 1
+ 2494 11998
+ 121 12285
+ 5849 12036
+ 228 12287
= 12288 605
spec 11786 2494 11794
refl 12286
law 12291
subst 12289 12285 11492 12290 12292
spec 11786 11998 11794
subst 12284 12286 11493 12293 12294
refl 12280
law 12296
subst 12283 12279 11493 12295 12297
spec 11786 11999 11794
subst 12278 12280 11494 12298 12299
refl 12274
law 12301
subst 12277 12273 11494 12300 12302
spec 11786 12000 11794
subst 12272 12274 11495 12303 12304
refl 12268
law 12306
subst 12271 12267 11495 12305 12307
spec 11786 12001 11794
subst 12266 12268 11496 12308 12309
refl 12262
law 12311
subst 12265 12261 11496 12310 12312
spec 11786 12002 11794
subst 12260 12262 11497 12313 12314
refl 12256
law 12316
subst 12259 12255 11497 12315 12317
spec 11826 12003 11827
subst 12254 12256 11498 12318 12319
refl 12250
law 12321
subst 12253 12249 11498 12320 12322
spec 11826 12004 11827
subst 12248 12250 11499 12323 12324
refl 12244
law 12326
subst 12247 12243 11499 12325 12327
spec 11826 12005 11827
subst 12242 12244 11500 12328 12329
refl 12238
law 12331
subst 12241 12237 11500 12330 12332
spec 11826 12006 11827
subst 12236 12238 11501 12333 12334
refl 12232
law 12336
subst 12235 12231 11501 12335 12337
spec 11826 12007 11827
subst 12230 12232 11502 12338 12339
refl 12226
law 12341
subst 12229 12225 11502 12340 12342
spec 11826 12008 11827
subst 12224 12226 11503 12343 12344
refl 12220
law 12346
subst 12223 12219 11503 12345 12347
spec 11860 12009 11861
subst 12218 12220 11504 12348 12349
refl 12214
law 12351
subst 12217 12213 11504 12350 12352
spec 11860 12010 11861
subst 12212 12214 11505 12353 12354
refl 12208
law 12356
subst 12211 12207 11505 12355 12357
spec 11860 12011 11861
subst 12206 12208 11506 12358 12359
refl 12202
law 12361
subst 12205 12201 11506 12360 12362
spec 11879 12012 11880
subst 12200 12202 11507 12363 12364
refl 12196
law 12366
subst 12199 12195 11507 12365 12367
spec 11879 12013 11880
subst 12194 12196 11508 12368 12369
refl 12190
law 12371
subst 12193 12189 11508 12370 12372
spec 11879 12014 11880
subst 12188 12190 11509 12373 12374
refl 12184
law 12376
subst 12187 12183 11509 12375 12377
spec 11879 12015 11880
subst 12182 12184 11510 12378 12379
refl 12178
law 12381
subst 12181 12177 11510 12380 12382
spec 11879 12016 11880
subst 12176 12178 11511 12383 12384
refl 12172
law 12386
subst 12175 12171 11511 12385 12387
spec 11879 12017 11880
subst 12170 12172 11512 12388 12389
refl 12166
law 12391
subst 12169 12165 11512 12390 12392
spec 11879 12018 11880
subst 12164 12166 11513 12393 12394
refl 12160
law 12396
subst 12163 12159 11513 12395 12397
spec 11879 12019 11880
subst 12158 12160 11514 12398 12399
refl 12154
law 12401
subst 12157 12153 11514 12400 12402
spec 11879 12020 11880
subst 12152 12154 11515 12403 12404
refl 12148
law 12406
subst 12151 12147 11515 12405 12407
spec 11879 12021 11880
subst 12146 12148 11516 12408 12409
refl 12142
law 12411
subst 12145 12141 11516 12410 12412
spec 11879 12022 11880
subst 12140 12142 11517 12413 12414
refl 12136
law 12416
subst 12139 12135 11517 12415 12417
spec 11879 12023 11880
subst 12134 12136 11518 12418 12419
refl 12130
law 12421
subst 12133 12129 11518 12420 12422
spec 11879 12024 11880
subst 12128 12130 11519 12423 12424
refl 12124
law 12426
subst 12127 12123 11519 12425 12427
spec 11948 12025 11949
subst 12122 12124 11520 12428 12429
refl 12118
law 12431
subst 12121 12117 11520 12430 12432
spec 11948 12026 11949
subst 12116 12118 11521 12433 12434
refl 12112
law 12436
subst 12115 12111 11521 12435 12437
spec 11948 12027 11949
subst 12110 12112 11522 12438 12439
refl 12106
law 12441
subst 12109 12105 11522 12440 12442
spec 11948 12028 11949
subst 12104 12106 11523 12443 12444
refl 12100
law 12446
subst 12103 12099 11523 12445 12447
spec 11948 12029 11949
subst 12098 12100 11524 12448 12449
refl 12094
law 12451
subst 12097 12093 11524 12450 12452
spec 11948 12030 11949
subst 12092 12094 11525 12453 12454
refl 12088
law 12456
subst 12091 12087 11525 12455 12457
spec 11948 12031 11949
subst 12086 12088 11526 12458 12459
refl 12082
law 12461
subst 12085 12081 11526 12460 12462
spec 11948 12032 11949
subst 12080 12082 11527 12463 12464
refl 12076
law 12466
subst 12079 12075 11527 12465 12467
spec 11948 12033 11949
subst 12074 12076 11528 12468 12469
+ 2494 9960
+ 2494 12471
+ 5849 10000
+ 5849 12473
= 12474 8604
= 12473 1
+ 2494 9959
+ 51 12477
+ 5849 9999
+ 51 12479
= 12480 212
= 12479 1
+ 2494 9958
+ 51 12483
+ 5849 9998
+ 51 12485
= 12486 212
= 12485 1
+ 2494 9957
+ 51 12489
+ 5849 9997
+ 51 12491
= 12492 212
= 12491 1
+ 2494 9956
+ 51 12495
+ 5849 9996
+ 51 12497
= 12498 212
= 12497 1
+ 2494 9955
+ 51 12501
+ 5849 9995
+ 51 12503
= 12504 212
= 12503 1
+ 2494 9954
+ 51 12507
+ 5849 9994
+ 51 12509
= 12510 212
= 12509 1
+ 2494 9953
+ 51 12513
+ 5849 9993
+ 51 12515
= 12516 212
= 12515 1
+ 2494 9952
+ 51 12519
+ 5849 9992
+ 51 12521
= 12522 212
= 12521 1
+ 2494 9951
+ 51 12525
+ 5849 9991
+ 51 12527
= 12528 212
= 12527 1
+ 2494 9950
+ 1 12531
+ 5849 9990
+ 5 12533
= 12534 8
= 12533 1
+ 2494 9949
+ 1 12537
+ 5849 9989
+ 5 12539
= 12540 8
= 12539 1
+ 2494 9948
+ 1 12543
+ 5849 9988
+ 5 12545
= 12546 8
= 12545 1
+ 2494 9947
+ 1 12549
+ 5849 9987
+ 5 12551
= 12552 8
= 12551 1
+ 2494 9946
+ 1 12555
+ 5849 9986
+ 5 12557
= 12558 8
= 12557 1
+ 2494 9945
+ 1 12561
+ 5849 9985
+ 5 12563
= 12564 8
= 12563 1
+ 2494 9944
+ 1 12567
+ 5849 9984
+ 5 12569
= 12570 8
= 12569 1
+ 2494 9943
+ 1 12573
+ 5849 9983
+ 5 12575
= 12576 8
= 12575 1
+ 2494 9942
+ 1 12579
+ 5849 9982
+ 5 12581
= 12582 8
= 12581 1
+ 2494 9941
+ 1 12585
+ 5849 9981
+ 5 12587
= 12588 8
= 12587 1
+ 2494 9940
+ 1 12591
+ 5849 9980
+ 5 12593
= 12594 8
= 12593 1
+ 2494 9939
+ 1 12597
+ 5849 9979
+ 5 12599
= 12600 8
= 12599 1
+ 2494 9938
+ 1 12603
+ 5849 9978
+ 5 12605
= 12606 8
= 12605 1
+ 2494 9937
+ 5733 12609
+ 5849 9977
+ 4001 12611
= 12612 6388
= 12611 1
+ 2494 9936
+ 5733 12615
+ 5849 9976
+ 4001 12617
= 12618 6388
= 12617 1
+ 2494 9935
+ 5733 12621
+ 5849 9975
+ 4001 12623
= 12624 6388
= 12623 1
+ 2494 9934
+ 5734 12627
+ 5849 9974
+ 5848 12629
= 12630 6407
= 12629 1
+ 2494 9933
+ 5734 12633
+ 5849 9973
+ 5848 12635
= 12636 6407
= 12635 1
+ 2494 9932
+ 5734 12639
+ 5849 9972
+ 5848 12641
= 12642 6407
= 12641 1
+ 2494 9931
+ 5734 12645
+ 5849 9971
+ 5848 12647
= 12648 6407
= 12647 1
+ 2494 9930
+ 5734 12651
+ 5849 9970
+ 5848 12653
= 12654 6407
= 12653 1
+ 2494 9929
+ 5734 12657
+ 5849 9969
+ 5848 12659
= 12660 6407
= 12659 1
+ 2494 9928
+ 121 12663
+ 5849 9968
+ 228 12665
= 12666 605
= 12665 1
+ 2494 9927
+ 121 12669
+ 5849 9967
+ 228 12671
= 12672 605
= 12671 1
+ 2494 5792
+ 121 12675
+ 5849 5808
+ 228 12677
= 12678 605
= 12677 1
+ 2494 5791
+ 121 12681
+ 5849 5807
+ 228 12683
= 12684 605
= 12683 1
+ 2494 121
+ 121 12687
+ 5849 228
+ 228 12689
= 12690 605
+ 1 5849
= 8604 12692
spec 15 2494 414
spec 12693 121 12694
refl 12688
law 12696
subst 12691 12687 11998 12695 12697
spec 11786 121 11794
subst 12686 12688 11999 12698 12699
refl 12682
law 12701
subst 12685 12681 11999 12700 12702
spec 11786 5791 11794
subst 12680 12682 12000 12703 12704
refl 12676
law 12706
subst 12679 12675 12000 12705 12707
spec 11786 5792 11794
subst 12674 12676 12001 12708 12709
refl 12670
law 12711
subst 12673 12669 12001 12710 12712
spec 11786 9927 11794
subst 12668 12670 12002 12713 12714
refl 12664
law 12716
subst 12667 12663 12002 12715 12717
spec 11786 9928 11794
subst 12662 12664 12003 12718 12719
refl 12658
law 12721
subst 12661 12657 12003 12720 12722
spec 11826 9929 11827
subst 12656 12658 12004 12723 12724
refl 12652
law 12726
subst 12655 12651 12004 12725 12727
spec 11826 9930 11827
subst 12650 12652 12005 12728 12729
refl 12646
law 12731
subst 12649 12645 12005 12730 12732
spec 11826 9931 11827
subst 12644 12646 12006 12733 12734
refl 12640
law 12736
subst 12643 12639 12006 12735 12737
spec 11826 9932 11827
subst 12638 12640 12007 12738 12739
refl 12634
law 12741
subst 12637 12633 12007 12740 12742
spec 11826 9933 11827
subst 12632 12634 12008 12743 12744
refl 12628
law 12746
subst 12631 12627 12008 12745 12747
spec 11826 9934 11827
subst 12626 12628 12009 12748 12749
refl 12622
law 12751
subst 12625 12621 12009 12750 12752
spec 11860 9935 11861
subst 12620 12622 12010 12753 12754
refl 12616
law 12756
subst 12619 12615 12010 12755 12757
spec 11860 9936 11861
subst 12614 12616 12011 12758 12759
refl 12610
law 12761
subst 12613 12609 12011 12760 12762
spec 11860 9937 11861
subst 12608 12610 12012 12763 12764
refl 12604
law 12766
subst 12607 12603 12012 12765 12767
spec 11879 9938 11880
subst 12602 12604 12013 12768 12769
refl 12598
law 12771
subst 12601 12597 12013 12770 12772
spec 11879 9939 11880
subst 12596 12598 12014 12773 12774
refl 12592
law 12776
subst 12595 12591 12014 12775 12777
spec 11879 9940 11880
subst 12590 12592 12015 12778 12779
refl 12586
law 12781
subst 12589 12585 12015 12780 12782
spec 11879 9941 11880
subst 12584 12586 12016 12783 12784
refl 12580
law 12786
subst 12583 12579 12016 12785 12787
spec 11879 9942 11880
subst 12578 12580 12017 12788 12789
refl 12574
law 12791
subst 12577 12573 12017 12790 12792
spec 11879 9943 11880
subst 12572 12574 12018 12793 12794
refl 12568
law 12796
subst 12571 12567 12018 12795 12797
spec 11879 9944 11880
subst 12566 12568 12019 12798 12799
refl 12562
law 12801
subst 12565 12561 12019 12800 12802
spec 11879 9945 11880
subst 12560 12562 12020 12803 12804
refl 12556
law 12806
subst 12559 12555 12020 12805 12807
spec 11879 9946 11880
subst 12554 12556 12021 12808 12809
refl 12550
law 12811
subst 12553 12549 12021 12810 12812
spec 11879 9947 11880
subst 12548 12550 12022 12813 12814
refl 12544
law 12816
subst 12547 12543 12022 12815 12817
spec 11879 9948 11880
subst 12542 12544 12023 12818 12819
refl 12538
law 12821
subst 12541 12537 12023 12820 12822
spec 11879 9949 11880
subst 12536 12538 12024 12823 12824
refl 12532
law 12826
subst 12535 12531 12024 12825 12827
spec 11879 9950 11880
subst 12530 12532 12025 12828 12829
refl 12526
law 12831
subst 12529 12525 12025 12830 12832
spec 11948 9951 11949
subst 12524 12526 12026 12833 12834
refl 12520
law 12836
subst 12523 12519 12026 12835 12837
spec 11948 9952 11949
subst 12518 12520 12027 12838 12839
refl 12514
law 12841
subst 12517 12513 12027 12840 12842
spec 11948 9953 11949
subst 12512 12514 12028 12843 12844
refl 12508
law 12846
subst 12511 12507 12028 12845 12847
spec 11948 9954 11949
subst 12506 12508 12029 12848 12849
refl 12502
law 12851
subst 12505 12501 12029 12850 12852
spec 11948 9955 11949
subst 12500 12502 12030 12853 12854
refl 12496
law 12856
subst 12499 12495 12030 12855 12857
spec 11948 9956 11949
subst 12494 12496 12031 12858 12859
refl 12490
law 12861
subst 12493 12489 12031 12860 12862
spec 11948 9957 11949
subst 12488 12490 12032 12863 12864
refl 12484
law 12866
subst 12487 12483 12032 12865 12867
spec 11948 9958 11949
subst 12482 12484 12033 12868 12869
refl 12478
law 12871
subst 12481 12477 12033 12870 12872
spec 11948 9959 11949
subst 12476 12478 12034 12873 12874
refl 12472
law 12876
subst 12475 12471 12034 12875 12877
+ 5850 1
+ 5849 8604
= 12879 12880
+ 11787 5
+ 12882 1
= 12883 11788
all 12884
spec 23 2494 414
spec 12885 2494 12886
spec 12881 9960 12887
subst 11997 12472 12035 12878 12888
subst 11997 12035 11528 12470 12889
refl 11993
law 12891
subst 11996 11992 11528 12890 12892
+ 5851 1
+ 5849 12879
= 12894 12895
spec 12885 5735 12886
spec 12896 9960 12897
subst 11491 11993 11529 12893 12898
subst 11491 11529 11149 11991 12899
refl 11487
law 12901
subst 11490 11486 11149 12900 12902
+ 5852 1
+ 228 12894
= 12904 12905
spec 7206 5736 7207
spec 12906 9960 12907
subst 11121 11487 11150 12903 12908
subst 11121 11150 10935 11485 12909
refl 11117
law 12911
subst 11120 11116 10935 12910 12912
+ 5853 1
+ 228 12904
= 12914 12915
spec 7206 5737 7207
spec 12916 9960 12917
subst 10920 11117 10936 12913 12918
subst 10920 10936 10734 11115 12919
refl 10916
law 12921
subst 10919 10915 10734 12920 12922
+ 5854 1
+ 228 12914
= 12924 12925
spec 7206 5738 7207
spec 12926 9960 12927
subst 10719 10916 10735 12923 12928
subst 10719 10735 10533 10914 12929
refl 10715
law 12931
subst 10718 10714 10533 12930 12932
+ 5855 1
+ 228 12924
= 12934 12935
spec 7206 5739 7207
spec 12936 9960 12937
subst 10518 10715 10534 12933 12938
subst 10518 10534 10368 10713 12939
refl 10514
law 12941
subst 10517 10513 10368 12940 12942
+ 5856 1
+ 228 12934
= 12944 12945
spec 7206 5740 7207
spec 12946 9960 12947
subst 10356 10514 10369 12943 12948
subst 10356 10369 10206 10512 12949
refl 10352
law 12951
subst 10355 10351 10206 12950 12952
+ 5857 1
+ 228 12944
= 12954 12955
spec 7206 5741 7207
spec 12956 9960 12957
subst 10194 10352 10207 12953 12958
subst 10194 10207 10044 10350 12959
refl 10190
law 12961
subst 10193 10189 10044 12960 12962
+ 5858 1
+ 228 12954
= 12964 12965
spec 7206 5742 7207
spec 12966 9960 12967
subst 10032 10190 10045 12963 12968
subst 10032 10045 5780 10188 12969
refl 10028
law 12971
subst 10031 10027 5780 12970 12972
+ 9962 1
+ 51 12964
= 12974 12975
spec 1352 5743 1353
spec 12976 9960 12977
subst 10026 10028 5781 12973 12978
refl 10022
law 12980
subst 10025 10021 5781 12979 12981
+ 9963 1
+ 51 12974
= 12983 12984
spec 1352 9922 1353
spec 12985 9960 12986
subst 10020 10022 5782 12982 12987
refl 10016
law 12989
subst 10019 10015 5782 12988 12990
+ 9964 1
+ 51 12983
= 12992 12993
spec 1352 9923 1353
spec 12994 9960 12995
subst 10014 10016 5783 12991 12996
refl 10010
law 12998
subst 10013 10009 5783 12997 12999
+ 9965 1
+ 51 12992
= 13001 13002
spec 1352 9924 1353
spec 13003 9960 13004
subst 10008 10010 5784 13000 13005
refl 10004
law 13007
subst 10007 10003 5784 13006 13008
+ 9966 1
+ 51 13001
= 13010 13011
spec 1352 9925 1353
spec 13012 9960 13013
subst 10002 10004 5785 13009 13014
+ 9926 5708
+ 9966 5730
= 13017 13010
= 5730 1
+ 1 953
+ 1 13020
+ 1 13021
+ 1 13022
+ 1 13023
+ 1 13024
+ 1 13025
+ 1 13026
+ 51 13027
+ 51 13028
+ 51 13029
+ 51 13030
+ 51 13031
+ 51 13032
+ 51 13033
+ 51 13034
+ 51 13035
+ 9941 13036
+ 5 4946
+ 5 13038
+ 5 13039
+ 51 13040
+ 51 13041
+ 51 13042
+ 51 13043
+ 51 13044
+ 51 13045
+ 51 13046
+ 51 13047
+ 51 13048
+ 9981 13049
= 13050 1
+ 51 9950
+ 51 13052
+ 51 13053
+ 51 13054
+ 51 13055
+ 51 13056
+ 51 13057
+ 51 13058
+ 51 13059
+ 1 13060
+ 51 9990
+ 51 13062
+ 51 13063
+ 51 13064
+ 51 13065
+ 51 13066
+ 51 13067
+ 51 13068
+ 51 13069
+ 5 13070
= 13071 1
+ 1 13059
+ 51 13073
+ 5 13069
+ 51 13075
= 13076 212
= 13075 1
+ 1 13058
+ 51 13079
+ 5 13068
+ 51 13081
= 13082 212
= 13081 1
+ 1 13057
+ 51 13085
+ 5 13067
+ 51 13087
= 13088 212
= 13087 1
+ 1 13056
+ 51 13091
+ 5 13066
+ 51 13093
= 13094 212
= 13093 1
+ 1 13055
+ 51 13097
+ 5 13065
+ 51 13099
= 13100 212
= 13099 1
+ 1 13054
+ 51 13103
+ 5 13064
+ 51 13105
= 13106 212
= 13105 1
+ 1 13053
+ 51 13109
+ 5 13063
+ 51 13111
= 13112 212
= 13111 1
+ 1 13052
+ 51 13115
+ 5 13062
+ 51 13117
= 13118 212
spec 6009 9950 6011
refl 13116
law 13121
subst 13119 13115 9952 13120 13122
spec 6009 13052 6011
subst 13114 13116 9953 13123 13124
refl 13110
law 13126
subst 13113 13109 9953 13125 13127
spec 6009 13053 6011
subst 13108 13110 9954 13128 13129
refl 13104
law 13131
subst 13107 13103 9954 13130 13132
spec 6009 13054 6011
subst 13102 13104 9955 13133 13134
refl 13098
law 13136
subst 13101 13097 9955 13135 13137
spec 6009 13055 6011
subst 13096 13098 9956 13138 13139
refl 13092
law 13141
subst 13095 13091 9956 13140 13142
spec 6009 13056 6011
subst 13090 13092 9957 13143 13144
refl 13086
law 13146
subst 13089 13085 9957 13145 13147
spec 6009 13057 6011
subst 13084 13086 9958 13148 13149
refl 13080
law 13151
subst 13083 13079 9958 13150 13152
spec 6009 13058 6011
subst 13078 13080 9959 13153 13154
refl 13074
law 13156
subst 13077 13073 9959 13155 13157
spec 6009 13059 6011
subst 13072 13074 9960 13158 13159
+ 9940 13036
+ 1 13161
+ 9980 13049
+ 5 13163
= 13164 8
= 13163 1
+ 51 9949
+ 51 13167
+ 51 13168
+ 51 13169
+ 51 13170
+ 51 13171
+ 51 13172
+ 51 13173
+ 51 13174
+ 1 13175
+ 51 9989
+ 51 13177
+ 51 13178
+ 51 13179
+ 51 13180
+ 51 13181
+ 51 13182
+ 51 13183
+ 51 13184
+ 5 13185
= 13186 1
+ 1 13174
+ 51 13188
+ 5 13184
+ 51 13190
= 13191 212
= 13190 1
+ 1 13173
+ 51 13194
+ 5 13183
+ 51 13196
= 13197 212
= 13196 1
+ 1 13172
+ 51 13200
+ 5 13182
+ 51 13202
= 13203 212
= 13202 1
+ 1 13171
+ 51 13206
+ 5 13181
+ 51 13208
= 13209 212
= 13208 1
+ 1 13170
+ 51 13212
+ 5 13180
+ 51 13214
= 13215 212
= 13214 1
+ 1 13169
+ 51 13218
+ 5 13179
+ 51 13220
= 13221 212
= 13220 1
+ 1 13168
+ 51 13224
+ 5 13178
+ 51 13226
= 13227 212
= 13226 1
+ 1 13167
+ 51 13230
+ 5 13177
+ 51 13232
= 13233 212
spec 6009 9949 6011
refl 13231
law 13236
subst 13234 13230 13052 13235 13237
spec 6009 13167 6011
subst 13229 13231 13053 13238 13239
refl 13225
law 13241
subst 13228 13224 13053 13240 13242
spec 6009 13168 6011
subst 13223 13225 13054 13243 13244
refl 13219
law 13246
subst 13222 13218 13054 13245 13247
spec 6009 13169 6011
subst 13217 13219 13055 13248 13249
refl 13213
law 13251
subst 13216 13212 13055 13250 13252
spec 6009 13170 6011
subst 13211 13213 13056 13253 13254
refl 13207
law 13256
subst 13210 13206 13056 13255 13257
spec 6009 13171 6011
subst 13205 13207 13057 13258 13259
refl 13201
law 13261
subst 13204 13200 13057 13260 13262
spec 6009 13172 6011
subst 13199 13201 13058 13263 13264
refl 13195
law 13266
subst 13198 13194 13058 13265 13267
spec 6009 13173 6011
subst 13193 13195 13059 13268 13269
refl 13189
law 13271
subst 13192 13188 13059 13270 13272
spec 6009 13174 6011
subst 13187 13189 13060 13273 13274
+ 9939 13036
+ 1 13276
+ 9979 13049
+ 5 13278
= 13279 8
= 13278 1
+ 51 9948
+ 51 13282
+ 51 13283
+ 51 13284
+ 51 13285
+ 51 13286
+ 51 13287
+ 51 13288
+ 51 13289
+ 1 13290
+ 51 9988
+ 51 13292
+ 51 13293
+ 51 13294
+ 51 13295
+ 51 13296
+ 51 13297
+ 51 13298
+ 51 13299
+ 5 13300
= 13301 1
+ 1 13289
+ 51 13303
+ 5 13299
+ 51 13305
= 13306 212
= 13305 1
+ 1 13288
+ 51 13309
+ 5 13298
+ 51 13311
= 13312 212
= 13311 1
+ 1 13287
+ 51 13315
+ 5 13297
+ 51 13317
= 13318 212
= 13317 1
+ 1 13286
+ 51 13321
+ 5 13296
+ 51 13323
= 13324 212
= 13323 1
+ 1 13285
+ 51 13327
+ 5 13295
+ 51 13329
= 13330 212
= 13329 1
+ 1 13284
+ 51 13333
+ 5 13294
+ 51 13335
= 13336 212
= 13335 1
+ 1 13283
+ 51 13339
+ 5 13293
+ 51 13341
= 13342 212
= 13341 1
+ 1 13282
+ 51 13345
+ 5 13292
+ 51 13347
= 13348 212
spec 6009 9948 6011
refl 13346
law 13351
subst 13349 13345 13167 13350 13352
spec 6009 13282 6011
subst 13344 13346 13168 13353 13354
refl 13340
law 13356
subst 13343 13339 13168 13355 13357
spec 6009 13283 6011
subst 13338 13340 13169 13358 13359
refl 13334
law 13361
subst 13337 13333 13169 13360 13362
spec 6009 13284 6011
subst 13332 13334 13170 13363 13364
refl 13328
law 13366
subst 13331 13327 13170 13365 13367
spec 6009 13285 6011
subst 13326 13328 13171 13368 13369
refl 13322
law 13371
subst 13325 13321 13171 13370 13372
spec 6009 13286 6011
subst 13320 13322 13172 13373 13374
refl 13316
law 13376
subst 13319 13315 13172 13375 13377
spec 6009 13287 6011
subst 13314 13316 13173 13378 13379
refl 13310
law 13381
subst 13313 13309 13173 13380 13382
spec 6009 13288 6011
subst 13308 13310 13174 13383 13384
refl 13304
law 13386
subst 13307 13303 13174 13385 13387
spec 6009 13289 6011
subst 13302 13304 13175 13388 13389
+ 9938 13036
+ 1 13391
+ 9978 13049
+ 5 13393
= 13394 8
= 13393 1
+ 1 9937
+ 1 13397
+ 1 13398
+ 1 13399
+ 1 13400
+ 1 13401
+ 1 13402
+ 1 13403
+ 1 13404
+ 1 13405
+ 51 13406
+ 51 13407
+ 51 13408
+ 51 13409
+ 51 13410
+ 51 13411
+ 51 13412
+ 51 13413
+ 51 13414
+ 5733 13415
+ 5 9977
+ 5 13417
+ 5 13418
+ 5 13419
+ 5 13420
+ 5 13421
+ 5 13422
+ 5 13423
+ 5 13424
+ 5 13425
+ 51 13426
+ 51 13427
+ 51 13428
+ 51 13429
+ 51 13430
+ 51 13431
+ 51 13432
+ 51 13433
+ 51 13434
+ 4001 13435
= 13436 1
+ 5733 13414
+ 51 13438
+ 4001 13434
+ 51 13440
= 13441 212
= 13440 1
+ 5733 13413
+ 51 13444
+ 4001 13433
+ 51 13446
= 13447 212
= 13446 1
+ 5733 13412
+ 51 13450
+ 4001 13432
+ 51 13452
= 13453 212
= 13452 1
+ 5733 13411
+ 51 13456
+ 4001 13431
+ 51 13458
= 13459 212
= 13458 1
+ 5733 13410
+ 51 13462
+ 4001 13430
+ 51 13464
= 13465 212
= 13464 1
+ 5733 13409
+ 51 13468
+ 4001 13429
+ 51 13470
= 13471 212
= 13470 1
+ 5733 13408
+ 51 13474
+ 4001 13428
+ 51 13476
= 13477 212
= 13476 1
+ 5733 13407
+ 51 13480
+ 4001 13427
+ 51 13482
= 13483 212
= 13482 1
+ 5733 13406
+ 51 13486
+ 4001 13426
+ 51 13488
= 13489 212
= 13488 1
+ 5733 13405
+ 1 13492
+ 4001 13425
+ 5 13494
= 13495 8
= 13494 1
+ 5733 13404
+ 1 13498
+ 4001 13424
+ 5 13500
= 13501 8
= 13500 1
+ 5733 13403
+ 1 13504
+ 4001 13423
+ 5 13506
= 13507 8
= 13506 1
+ 5733 13402
+ 1 13510
+ 4001 13422
+ 5 13512
= 13513 8
= 13512 1
+ 5733 13401
+ 1 13516
+ 4001 13421
+ 5 13518
= 13519 8
= 13518 1
+ 5733 13400
+ 1 13522
+ 4001 13420
+ 5 13524
= 13525 8
= 13524 1
+ 5733 13399
+ 1 13528
+ 4001 13419
+ 5 13530
= 13531 8
= 13530 1
+ 5733 13398
+ 1 13534
+ 4001 13418
+ 5 13536
= 13537 8
= 13536 1
+ 5733 13397
+ 1 13540
+ 4001 13417
+ 5 13542
= 13543 8
+ 4001 8
+ 5 6388
= 13545 13546
+ 5 4150
= 8191 13548
all 13549
spec 34 5733 414
spec 13550 1 13551
spec 13547 9937 13552
refl 13541
law 13554
subst 13544 13540 9939 13553 13555
spec 13547 13397 13552
subst 13539 13541 9940 13556 13557
refl 13535
law 13559
subst 13538 13534 9940 13558 13560
spec 13547 13398 13552
subst 13533 13535 9941 13561 13562
refl 13529
law 13564
subst 13532 13528 9941 13563 13565
spec 13547 13399 13552
subst 13527 13529 9942 13566 13567
refl 13523
law 13569
subst 13526 13522 9942 13568 13570
spec 13547 13400 13552
subst 13521 13523 9943 13571 13572
refl 13517
law 13574
subst 13520 13516 9943 13573 13575
spec 13547 13401 13552
subst 13515 13517 9944 13576 13577
refl 13511
law 13579
subst 13514 13510 9944 13578 13580
spec 13547 13402 13552
subst 13509 13511 9945 13581 13582
refl 13505
law 13584
subst 13508 13504 9945 13583 13585
spec 13547 13403 13552
subst 13503 13505 9946 13586 13587
refl 13499
law 13589
subst 13502 13498 9946 13588 13590
spec 13547 13404 13552
subst 13497 13499 9947 13591 13592
refl 13493
law 13594
subst 13496 13492 9947 13593 13595
spec 13547 13405 13552
subst 13491 13493 9948 13596 13597
refl 13487
law 13599
subst 13490 13486 9948 13598 13600
+ 4001 212
+ 51 6388
= 13602 13603
spec 13550 51 13551
spec 13604 13406 13605
subst 13485 13487 13282 13601 13606
refl 13481
law 13608
subst 13484 13480 13282 13607 13609
spec 13604 13407 13605
subst 13479 13481 13283 13610 13611
refl 13475
law 13613
subst 13478 13474 13283 13612 13614
spec 13604 13408 13605
subst 13473 13475 13284 13615 13616
refl 13469
law 13618
subst 13472 13468 13284 13617 13619
spec 13604 13409 13605
subst 13467 13469 13285 13620 13621
refl 13463
law 13623
subst 13466 13462 13285 13622 13624
spec 13604 13410 13605
subst 13461 13463 13286 13625 13626
refl 13457
law 13628
subst 13460 13456 13286 13627 13629
spec 13604 13411 13605
subst 13455 13457 13287 13630 13631
refl 13451
law 13633
subst 13454 13450 13287 13632 13634
spec 13604 13412 13605
subst 13449 13451 13288 13635 13636
refl 13445
law 13638
subst 13448 13444 13288 13637 13639
spec 13604 13413 13605
subst 13443 13445 13289 13640 13641
refl 13439
law 13643
subst 13442 13438 13289 13642 13644
spec 13604 13414 13605
subst 13437 13439 13290 13645 13646
+ 9937 13036
+ 5733 13648
+ 9977 13049
+ 4001 13650
= 13651 6388
= 13650 1
+ 1 9936
+ 1 13654
+ 1 13655
+ 1 13656
+ 1 13657
+ 1 13658
+ 1 13659
+ 1 13660
+ 1 13661
+ 1 13662
+ 51 13663
+ 51 13664
+ 51 13665
+ 51 13666
+ 51 13667
+ 51 13668
+ 51 13669
+ 51 13670
+ 51 13671
+ 5733 13672
+ 5 9976
+ 5 13674
+ 5 13675
+ 5 13676
+ 5 13677
+ 5 13678
+ 5 13679
+ 5 13680
+ 5 13681
+ 5 13682
+ 51 13683
+ 51 13684
+ 51 13685
+ 51 13686
+ 51 13687
+ 51 13688
+ 51 13689
+ 51 13690
+ 51 13691
+ 4001 13692
= 13693 1
+ 5733 13671
+ 51 13695
+ 4001 13691
+ 51 13697
= 13698 212
= 13697 1
+ 5733 13670
+ 51 13701
+ 4001 13690
+ 51 13703
= 13704 212
= 13703 1
+ 5733 13669
+ 51 13707
+ 4001 13689
+ 51 13709
= 13710 212
= 13709 1
+ 5733 13668
+ 51 13713
+ 4001 13688
+ 51 13715
= 13716 212
= 13715 1
+ 5733 13667
+ 51 13719
+ 4001 13687
+ 51 13721
= 13722 212
= 13721 1
+ 5733 13666
+ 51 13725
+ 4001 13686
+ 51 13727
= 13728 212
= 13727 1
+ 5733 13665
+ 51 13731
+ 4001 13685
+ 51 13733
= 13734 212
= 13733 1
+ 5733 13664
+ 51 13737
+ 4001 13684
+ 51 13739
= 13740 212
= 13739 1
+ 5733 13663
+ 51 13743
+ 4001 13683
+ 51 13745
= 13746 212
= 13745 1
+ 5733 13662
+ 1 13749
+ 4001 13682
+ 5 13751
= 13752 8
= 13751 1
+ 5733 13661
+ 1 13755
+ 4001 13681
+ 5 13757
= 13758 8
= 13757 1
+ 5733 13660
+ 1 13761
+ 4001 13680
+ 5 13763
= 13764 8
= 13763 1
+ 5733 13659
+ 1 13767
+ 4001 13679
+ 5 13769
= 13770 8
= 13769 1
+ 5733 13658
+ 1 13773
+ 4001 13678
+ 5 13775
= 13776 8
= 13775 1
+ 5733 13657
+ 1 13779
+ 4001 13677
+ 5 13781
= 13782 8
= 13781 1
+ 5733 13656
+ 1 13785
+ 4001 13676
+ 5 13787
= 13788 8
= 13787 1
+ 5733 13655
+ 1 13791
+ 4001 13675
+ 5 13793
= 13794 8
= 13793 1
+ 5733 13654
+ 1 13797
+ 4001 13674
+ 5 13799
= 13800 8
spec 13547 9936 13552
refl 13798
law 13803
subst 13801 13797 13397 13802 13804
spec 13547 13654 13552
subst 13796 13798 13398 13805 13806
refl 13792
law 13808
subst 13795 13791 13398 13807 13809
spec 13547 13655 13552
subst 13790 13792 13399 13810 13811
refl 13786
law 13813
subst 13789 13785 13399 13812 13814
spec 13547 13656 13552
subst 13784 13786 13400 13815 13816
refl 13780
law 13818
subst 13783 13779 13400 13817 13819
spec 13547 13657 13552
subst 13778 13780 13401 13820 13821
refl 13774
law 13823
subst 13777 13773 13401 13822 13824
spec 13547 13658 13552
subst 13772 13774 13402 13825 13826
refl 13768
law 13828
subst 13771 13767 13402 13827 13829
spec 13547 13659 13552
subst 13766 13768 13403 13830 13831
refl 13762
law 13833
subst 13765 13761 13403 13832 13834
spec 13547 13660 13552
subst 13760 13762 13404 13835 13836
refl 13756
law 13838
subst 13759 13755 13404 13837 13839
spec 13547 13661 13552
subst 13754 13756 13405 13840 13841
refl 13750
law 13843
subst 13753 13749 13405 13842 13844
spec 13547 13662 13552
subst 13748 13750 13406 13845 13846
refl 13744
law 13848
subst 13747 13743 13406 13847 13849
spec 13604 13663 13605
subst 13742 13744 13407 13850 13851
refl 13738
law 13853
subst 13741 13737 13407 13852 13854
spec 13604 13664 13605
subst 13736 13738 13408 13855 13856
refl 13732
law 13858
subst 13735 13731 13408 13857 13859
spec 13604 13665 13605
subst 13730 13732 13409 13860 13861
refl 13726
law 13863
subst 13729 13725 13409 13862 13864
spec 13604 13666 13605
subst 13724 13726 13410 13865 13866
refl 13720
law 13868
subst 13723 13719 13410 13867 13869
spec 13604 13667 13605
subst 13718 13720 13411 13870 13871
refl 13714
law 13873
subst 13717 13713 13411 13872 13874
spec 13604 13668 13605
subst 13712 13714 13412 13875 13876
refl 13708
law 13878
subst 13711 13707 13412 13877 13879
spec 13604 13669 13605
subst 13706 13708 13413 13880 13881
refl 13702
law 13883
subst 13705 13701 13413 13882 13884
spec 13604 13670 13605
subst 13700 13702 13414 13885 13886
refl 13696
law 13888
subst 13699 13695 13414 13887 13889
spec 13604 13671 13605
subst 13694 13696 13415 13890 13891
+ 9936 13036
+ 5733 13893
+ 9976 13049
+ 4001 13895
= 13896 6388
= 13895 1
+ 1 9935
+ 1 13899
+ 1 13900
+ 1 13901
+ 1 13902
+ 1 13903
+ 1 13904
+ 1 13905
+ 1 13906
+ 1 13907
+ 51 13908
+ 51 13909
+ 51 13910
+ 51 13911
+ 51 13912
+ 51 13913
+ 51 13914
+ 51 13915
+ 51 13916
+ 5733 13917
+ 5 9975
+ 5 13919
+ 5 13920
+ 5 13921
+ 5 13922
+ 5 13923
+ 5 13924
+ 5 13925
+ 5 13926
+ 5 13927
+ 51 13928
+ 51 13929
+ 51 13930
+ 51 13931
+ 51 13932
+ 51 13933
+ 51 13934
+ 51 13935
+ 51 13936
+ 4001 13937
= 13938 1
+ 5733 13916
+ 51 13940
+ 4001 13936
+ 51 13942
= 13943 212
= 13942 1
+ 5733 13915
+ 51 13946
+ 4001 13935
+ 51 13948
= 13949 212
= 13948 1
+ 5733 13914
+ 51 13952
+ 4001 13934
+ 51 13954
= 13955 212
= 13954 1
+ 5733 13913
+ 51 13958
+ 4001 13933
+ 51 13960
= 13961 212
= 13960 1
+ 5733 13912
+ 51 13964
+ 4001 13932
+ 51 13966
= 13967 212
= 13966 1
+ 5733 13911
+ 51 13970
+ 4001 13931
+ 51 13972
= 13973 212
= 13972 1
+ 5733 13910
+ 51 13976
+ 4001 13930
+ 51 13978
= 13979 212
= 13978 1
+ 5733 13909
+ 51 13982
+ 4001 13929
+ 51 13984
= 13985 212
= 13984 1
+ 5733 13908
+ 51 13988
+ 4001 13928
+ 51 13990
= 13991 212
= 13990 1
+ 5733 13907
+ 1 13994
+ 4001 13927
+ 5 13996
= 13997 8
= 13996 1
+ 5733 13906
+ 1 14000
+ 4001 13926
+ 5 14002
= 14003 8
= 14002 1
+ 5733 13905
+ 1 14006
+ 4001 13925
+ 5 14008
= 14009 8
= 14008 1
+ 5733 13904
+ 1 14012
+ 4001 13924
+ 5 14014
= 14015 8
= 14014 1
+ 5733 13903
+ 1 14018
+ 4001 13923
+ 5 14020
= 14021 8
= 14020 1
+ 5733 13902
+ 1 14024
+ 4001 13922
+ 5 14026
= 14027 8
= 14026 1
+ 5733 13901
+ 1 14030
+ 4001 13921
+ 5 14032
= 14033 8
= 14032 1
+ 5733 13900
+ 1 14036
+ 4001 13920
+ 5 14038
= 14039 8
= 14038 1
+ 5733 13899
+ 1 14042
+ 4001 13919
+ 5 14044
= 14045 8
spec 13547 9935 13552
refl 14043
law 14048
subst 14046 14042 13654 14047 14049
spec 13547 13899 13552
subst 14041 14043 13655 14050 14051
refl 14037
law 14053
subst 14040 14036 13655 14052 14054
spec 13547 13900 13552
subst 14035 14037 13656 14055 14056
refl 14031
law 14058
subst 14034 14030 13656 14057 14059
spec 13547 13901 13552
subst 14029 14031 13657 14060 14061
refl 14025
law 14063
subst 14028 14024 13657 14062 14064
spec 13547 13902 13552
subst 14023 14025 13658 14065 14066
refl 14019
law 14068
subst 14022 14018 13658 14067 14069
spec 13547 13903 13552
subst 14017 14019 13659 14070 14071
refl 14013
law 14073
subst 14016 14012 13659 14072 14074
spec 13547 13904 13552
subst 14011 14013 13660 14075 14076
refl 14007
law 14078
subst 14010 14006 13660 14077 14079
spec 13547 13905 13552
subst 14005 14007 13661 14080 14081
refl 14001
law 14083
subst 14004 14000 13661 14082 14084
spec 13547 13906 13552
subst 13999 14001 13662 14085 14086
refl 13995
law 14088
subst 13998 13994 13662 14087 14089
spec 13547 13907 13552
subst 13993 13995 13663 14090 14091
refl 13989
law 14093
subst 13992 13988 13663 14092 14094
spec 13604 13908 13605
subst 13987 13989 13664 14095 14096
refl 13983
law 14098
subst 13986 13982 13664 14097 14099
spec 13604 13909 13605
subst 13981 13983 13665 14100 14101
refl 13977
law 14103
subst 13980 13976 13665 14102 14104
spec 13604 13910 13605
subst 13975 13977 13666 14105 14106
refl 13971
law 14108
subst 13974 13970 13666 14107 14109
spec 13604 13911 13605
subst 13969 13971 13667 14110 14111
refl 13965
law 14113
subst 13968 13964 13667 14112 14114
spec 13604 13912 13605
subst 13963 13965 13668 14115 14116
refl 13959
law 14118
subst 13962 13958 13668 14117 14119
spec 13604 13913 13605
subst 13957 13959 13669 14120 14121
refl 13953
law 14123
subst 13956 13952 13669 14122 14124
spec 13604 13914 13605
subst 13951 13953 13670 14125 14126
refl 13947
law 14128
subst 13950 13946 13670 14127 14129
spec 13604 13915 13605
subst 13945 13947 13671 14130 14131
refl 13941
law 14133
subst 13944 13940 13671 14132 14134
spec 13604 13916 13605
subst 13939 13941 13672 14135 14136
+ 9935 13036
+ 5733 14138
+ 9975 13049
+ 4001 14140
= 14141 6388
= 14140 1
+ 1 9934
+ 1 14144
+ 1 14145
+ 1 14146
+ 1 14147
+ 1 14148
+ 1 14149
+ 1 14150
+ 1 14151
+ 1 14152
+ 51 14153
+ 51 14154
+ 51 14155
+ 51 14156
+ 51 14157
+ 51 14158
+ 51 14159
+ 51 14160
+ 51 14161
+ 5734 14162
+ 5 9974
+ 5 14164
+ 5 14165
+ 5 14166
+ 5 14167
+ 5 14168
+ 5 14169
+ 5 14170
+ 5 14171
+ 5 14172
+ 51 14173
+ 51 14174
+ 51 14175
+ 51 14176
+ 51 14177
+ 51 14178
+ 51 14179
+ 51 14180
+ 51 14181
+ 5848 14182
= 14183 1
+ 5734 14161
+ 51 14185
+ 5848 14181
+ 51 14187
= 14188 212
= 14187 1
+ 5734 14160
+ 51 14191
+ 5848 14180
+ 51 14193
= 14194 212
= 14193 1
+ 5734 14159
+ 51 14197
+ 5848 14179
+ 51 14199
= 14200 212
= 14199 1
+ 5734 14158
+ 51 14203
+ 5848 14178
+ 51 14205
= 14206 212
= 14205 1
+ 5734 14157
+ 51 14209
+ 5848 14177
+ 51 14211
= 14212 212
= 14211 1
+ 5734 14156
+ 51 14215
+ 5848 14176
+ 51 14217
= 14218 212
= 14217 1
+ 5734 14155
+ 51 14221
+ 5848 14175
+ 51 14223
= 14224 212
= 14223 1
+ 5734 14154
+ 51 14227
+ 5848 14174
+ 51 14229
= 14230 212
= 14229 1
+ 5734 14153
+ 51 14233
+ 5848 14173
+ 51 14235
= 14236 212
= 14235 1
+ 5734 14152
+ 1 14239
+ 5848 14172
+ 5 14241
= 14242 8
= 14241 1
+ 5734 14151
+ 1 14245
+ 5848 14171
+ 5 14247
= 14248 8
= 14247 1
+ 5734 14150
+ 1 14251
+ 5848 14170
+ 5 14253
= 14254 8
= 14253 1
+ 5734 14149
+ 1 14257
+ 5848 14169
+ 5 14259
= 14260 8
= 14259 1
+ 5734 14148
+ 1 14263
+ 5848 14168
+ 5 14265
= 14266 8
= 14265 1
+ 5734 14147
+ 1 14269
+ 5848 14167
+ 5 14271
= 14272 8
= 14271 1
+ 5734 14146
+ 1 14275
+ 5848 14166
+ 5 14277
= 14278 8
= 14277 1
+ 5734 14145
+ 1 14281
+ 5848 14165
+ 5 14283
= 14284 8
= 14283 1
+ 5734 14144
+ 1 14287
+ 5848 14164
+ 5 14289
= 14290 8
+ 5848 8
+ 5 6407
= 14292 14293
+ 8165 1
+ 5 14295
= 8168 14296
all 14297
spec 34 5734 414
spec 14298 1 14299
spec 14294 9934 14300
refl 14288
law 14302
subst 14291 14287 13899 14301 14303
spec 14294 14144 14300
subst 14286 14288 13900 14304 14305
refl 14282
law 14307
subst 14285 14281 13900 14306 14308
spec 14294 14145 14300
subst 14280 14282 13901 14309 14310
refl 14276
law 14312
subst 14279 14275 13901 14311 14313
spec 14294 14146 14300
subst 14274 14276 13902 14314 14315
refl 14270
law 14317
subst 14273 14269 13902 14316 14318
spec 14294 14147 14300
subst 14268 14270 13903 14319 14320
refl 14264
law 14322
subst 14267 14263 13903 14321 14323
spec 14294 14148 14300
subst 14262 14264 13904 14324 14325
refl 14258
law 14327
subst 14261 14257 13904 14326 14328
spec 14294 14149 14300
subst 14256 14258 13905 14329 14330
refl 14252
law 14332
subst 14255 14251 13905 14331 14333
spec 14294 14150 14300
subst 14250 14252 13906 14334 14335
refl 14246
law 14337
subst 14249 14245 13906 14336 14338
spec 14294 14151 14300
subst 14244 14246 13907 14339 14340
refl 14240
law 14342
subst 14243 14239 13907 14341 14343
spec 14294 14152 14300
subst 14238 14240 13908 14344 14345
refl 14234
law 14347
subst 14237 14233 13908 14346 14348
+ 5848 212
+ 51 6407
= 14350 14351
spec 14298 51 14299
spec 14352 14153 14353
subst 14232 14234 13909 14349 14354
refl 14228
law 14356
subst 14231 14227 13909 14355 14357
spec 14352 14154 14353
subst 14226 14228 13910 14358 14359
refl 14222
law 14361
subst 14225 14221 13910 14360 14362
spec 14352 14155 14353
subst 14220 14222 13911 14363 14364
refl 14216
law 14366
subst 14219 14215 13911 14365 14367
spec 14352 14156 14353
subst 14214 14216 13912 14368 14369
refl 14210
law 14371
subst 14213 14209 13912 14370 14372
spec 14352 14157 14353
subst 14208 14210 13913 14373 14374
refl 14204
law 14376
subst 14207 14203 13913 14375 14377
spec 14352 14158 14353
subst 14202 14204 13914 14378 14379
refl 14198
law 14381
subst 14201 14197 13914 14380 14382
spec 14352 14159 14353
subst 14196 14198 13915 14383 14384
refl 14192
law 14386
subst 14195 14191 13915 14385 14387
spec 14352 14160 14353
subst 14190 14192 13916 14388 14389
refl 14186
law 14391
subst 14189 14185 13916 14390 14392
spec 14352 14161 14353
subst 14184 14186 13917 14393 14394
+ 9934 13036
+ 5734 14396
+ 9974 13049
+ 5848 14398
= 14399 6407
= 14398 1
+ 1 9933
+ 1 14402
+ 1 14403
+ 1 14404
+ 1 14405
+ 1 14406
+ 1 14407
+ 1 14408
+ 1 14409
+ 1 14410
+ 51 14411
+ 51 14412
+ 51 14413
+ 51 14414
+ 51 14415
+ 51 14416
+ 51 14417
+ 51 14418
+ 51 14419
+ 5734 14420
+ 5 9973
+ 5 14422
+ 5 14423
+ 5 14424
+ 5 14425
+ 5 14426
+ 5 14427
+ 5 14428
+ 5 14429
+ 5 14430
+ 51 14431
+ 51 14432
+ 51 14433
+ 51 14434
+ 51 14435
+ 51 14436
+ 51 14437
+ 51 14438
+ 51 14439
+ 5848 14440
= 14441 1
+ 5734 14419
+ 51 14443
+ 5848 14439
+ 51 14445
= 14446 212
= 14445 1
+ 5734 14418
+ 51 14449
+ 5848 14438
+ 51 14451
= 14452 212
= 14451 1
+ 5734 14417
+ 51 14455
+ 5848 14437
+ 51 14457
= 14458 212
= 14457 1
+ 5734 14416
+ 51 14461
+ 5848 14436
+ 51 14463
= 14464 212
= 14463 1
+ 5734 14415
+ 51 14467
+ 5848 14435
+ 51 14469
= 14470 212
= 14469 1
+ 5734 14414
+ 51 14473
+ 5848 14434
+ 51 14475
= 14476 212
= 14475 1
+ 5734 14413
+ 51 14479
+ 5848 14433
+ 51 14481
= 14482 212
= 14481 1
+ 5734 14412
+ 51 14485
+ 5848 14432
+ 51 14487
= 14488 212
= 14487 1
+ 5734 14411
+ 51 14491
+ 5848 14431
+ 51 14493
= 14494 212
= 14493 1
+ 5734 14410
+ 1 14497
+ 5848 14430
+ 5 14499
= 14500 8
= 14499 1
+ 5734 14409
+ 1 14503
+ 5848 14429
+ 5 14505
= 14506 8
= 14505 1
+ 5734 14408
+ 1 14509
+ 5848 14428
+ 5 14511
= 14512 8
= 14511 1
+ 5734 14407
+ 1 14515
+ 5848 14427
+ 5 14517
= 14518 8
= 14517 1
+ 5734 14406
+ 1 14521
+ 5848 14426
+ 5 14523
= 14524 8
= 14523 1
+ 5734 14405
+ 1 14527
+ 5848 14425
+ 5 14529
= 14530 8
= 14529 1
+ 5734 14404
+ 1 14533
+ 5848 14424
+ 5 14535
= 14536 8
= 14535 1
+ 5734 14403
+ 1 14539
+ 5848 14423
+ 5 14541
= 14542 8
= 14541 1
+ 5734 14402
+ 1 14545
+ 5848 14422
+ 5 14547
= 14548 8
spec 14294 9933 14300
refl 14546
law 14551
subst 14549 14545 14144 14550 14552
spec 14294 14402 14300
subst 14544 14546 14145 14553 14554
refl 14540
law 14556
subst 14543 14539 14145 14555 14557
spec 14294 14403 14300
subst 14538 14540 14146 14558 14559
refl 14534
law 14561
subst 14537 14533 14146 14560 14562
spec 14294 14404 14300
subst 14532 14534 14147 14563 14564
refl 14528
law 14566
subst 14531 14527 14147 14565 14567
spec 14294 14405 14300
subst 14526 14528 14148 14568 14569
refl 14522
law 14571
subst 14525 14521 14148 14570 14572
spec 14294 14406 14300
subst 14520 14522 14149 14573 14574
refl 14516
law 14576
subst 14519 14515 14149 14575 14577
spec 14294 14407 14300
subst 14514 14516 14150 14578 14579
refl 14510
law 14581
subst 14513 14509 14150 14580 14582
spec 14294 14408 14300
subst 14508 14510 14151 14583 14584
refl 14504
law 14586
subst 14507 14503 14151 14585 14587
spec 14294 14409 14300
subst 14502 14504 14152 14588 14589
refl 14498
law 14591
subst 14501 14497 14152 14590 14592
spec 14294 14410 14300
subst 14496 14498 14153 14593 14594
refl 14492
law 14596
subst 14495 14491 14153 14595 14597
spec 14352 14411 14353
subst 14490 14492 14154 14598 14599
refl 14486
law 14601
subst 14489 14485 14154 14600 14602
spec 14352 14412 14353
subst 14484 14486 14155 14603 14604
refl 14480
law 14606
subst 14483 14479 14155 14605 14607
spec 14352 14413 14353
subst 14478 14480 14156 14608 14609
refl 14474
law 14611
subst 14477 14473 14156 14610 14612
spec 14352 14414 14353
subst 14472 14474 14157 14613 14614
refl 14468
law 14616
subst 14471 14467 14157 14615 14617
spec 14352 14415 14353
subst 14466 14468 14158 14618 14619
refl 14462
law 14621
subst 14465 14461 14158 14620 14622
spec 14352 14416 14353
subst 14460 14462 14159 14623 14624
refl 14456
law 14626
subst 14459 14455 14159 14625 14627
spec 14352 14417 14353
subst 14454 14456 14160 14628 14629
refl 14450
law 14631
subst 14453 14449 14160 14630 14632
spec 14352 14418 14353
subst 14448 14450 14161 14633 14634
refl 14444
law 14636
subst 14447 14443 14161 14635 14637
spec 14352 14419 14353
subst 14442 14444 14162 14638 14639
+ 9933 13036
+ 5734 14641
+ 9973 13049
+ 5848 14643
= 14644 6407
= 14643 1
+ 1 9932
+ 1 14647
+ 1 14648
+ 1 14649
+ 1 14650
+ 1 14651
+ 1 14652
+ 1 14653
+ 1 14654
+ 1 14655
+ 51 14656
+ 51 14657
+ 51 14658
+ 51 14659
+ 51 14660
+ 51 14661
+ 51 14662
+ 51 14663
+ 51 14664
+ 5734 14665
+ 5 9972
+ 5 14667
+ 5 14668
+ 5 14669
+ 5 14670
+ 5 14671
+ 5 14672
+ 5 14673
+ 5 14674
+ 5 14675
+ 51 14676
+ 51 14677
+ 51 14678
+ 51 14679
+ 51 14680
+ 51 14681
+ 51 14682
+ 51 14683
+ 51 14684
+ 5848 14685
= 14686 1
+ 5734 14664
+ 51 14688
+ 5848 14684
+ 51 14690
= 14691 212
= 14690 1
+ 5734 14663
+ 51 14694
+ 5848 14683
+ 51 14696
= 14697 212
= 14696 1
+ 5734 14662
+ 51 14700
+ 5848 14682
+ 51 14702
= 14703 212
= 14702 1
+ 5734 14661
+ 51 14706
+ 5848 14681
+ 51 14708
= 14709 212
= 14708 1
+ 5734 14660
+ 51 14712
+ 5848 14680
+ 51 14714
= 14715 212
= 14714 1
+ 5734 14659
+ 51 14718
+ 5848 14679
+ 51 14720
= 14721 212
= 14720 1
+ 5734 14658
+ 51 14724
+ 5848 14678
+ 51 14726
= 14727 212
= 14726 1
+ 5734 14657
+ 51 14730
+ 5848 14677
+ 51 14732
= 14733 212
= 14732 1
+ 5734 14656
+ 51 14736
+ 5848 14676
+ 51 14738
= 14739 212
= 14738 1
+ 5734 14655
+ 1 14742
+ 5848 14675
+ 5 14744
= 14745 8
= 14744 1
+ 5734 14654
+ 1 14748
+ 5848 14674
+ 5 14750
= 14751 8
= 14750 1
+ 5734 14653
+ 1 14754
+ 5848 14673
+ 5 14756
= 14757 8
= 14756 1
+ 5734 14652
+ 1 14760
+ 5848 14672
+ 5 14762
= 14763 8
= 14762 1
+ 5734 14651
+ 1 14766
+ 5848 14671
+ 5 14768
= 14769 8
= 14768 1
+ 5734 14650
+ 1 14772
+ 5848 14670
+ 5 14774
= 14775 8
= 14774 1
+ 5734 14649
+ 1 14778
+ 5848 14669
+ 5 14780
= 14781 8
= 14780 1
+ 5734 14648
+ 1 14784
+ 5848 14668
+ 5 14786
= 14787 8
= 14786 1
+ 5734 14647
+ 1 14790
+ 5848 14667
+ 5 14792
= 14793 8
spec 14294 9932 14300
refl 14791
law 14796
subst 14794 14790 14402 14795 14797
spec 14294 14647 14300
subst 14789 14791 14403 14798 14799
refl 14785
law 14801
subst 14788 14784 14403 14800 14802
spec 14294 14648 14300
subst 14783 14785 14404 14803 14804
refl 14779
law 14806
subst 14782 14778 14404 14805 14807
spec 14294 14649 14300
subst 14777 14779 14405 14808 14809
refl 14773
law 14811
subst 14776 14772 14405 14810 14812
spec 14294 14650 14300
subst 14771 14773 14406 14813 14814
refl 14767
law 14816
subst 14770 14766 14406 14815 14817
spec 14294 14651 14300
subst 14765 14767 14407 14818 14819
refl 14761
law 14821
subst 14764 14760 14407 14820 14822
spec 14294 14652 14300
subst 14759 14761 14408 14823 14824
refl 14755
law 14826
subst 14758 14754 14408 14825 14827
spec 14294 14653 14300
subst 14753 14755 14409 14828 14829
refl 14749
law 14831
subst 14752 14748 14409 14830 14832
spec 14294 14654 14300
subst 14747 14749 14410 14833 14834
refl 14743
law 14836
subst 14746 14742 14410 14835 14837
spec 14294 14655 14300
subst 14741 14743 14411 14838 14839
refl 14737
law 14841
subst 14740 14736 14411 14840 14842
spec 14352 14656 14353
subst 14735 14737 14412 14843 14844
refl 14731
law 14846
subst 14734 14730 14412 14845 14847
spec 14352 14657 14353
subst 14729 14731 14413 14848 14849
refl 14725
law 14851
subst 14728 14724 14413 14850 14852
spec 14352 14658 14353
subst 14723 14725 14414 14853 14854
refl 14719
law 14856
subst 14722 14718 14414 14855 14857
spec 14352 14659 14353
subst 14717 14719 14415 14858 14859
refl 14713
law 14861
subst 14716 14712 14415 14860 14862
spec 14352 14660 14353
subst 14711 14713 14416 14863 14864
refl 14707
law 14866
subst 14710 14706 14416 14865 14867
spec 14352 14661 14353
subst 14705 14707 14417 14868 14869
refl 14701
law 14871
subst 14704 14700 14417 14870 14872
spec 14352 14662 14353
subst 14699 14701 14418 14873 14874
refl 14695
law 14876
subst 14698 14694 14418 14875 14877
spec 14352 14663 14353
subst 14693 14695 14419 14878 14879
refl 14689
law 14881
subst 14692 14688 14419 14880 14882
spec 14352 14664 14353
subst 14687 14689 14420 14883 14884
+ 9932 13036
+ 5734 14886
+ 9972 13049
+ 5848 14888
= 14889 6407
= 14888 1
+ 1 9931
+ 1 14892
+ 1 14893
+ 1 14894
+ 1 14895
+ 1 14896
+ 1 14897
+ 1 14898
+ 1 14899
+ 1 14900
+ 51 14901
+ 51 14902
+ 51 14903
+ 51 14904
+ 51 14905
+ 51 14906
+ 51 14907
+ 51 14908
+ 51 14909
+ 5734 14910
+ 5 9971
+ 5 14912
+ 5 14913
+ 5 14914
+ 5 14915
+ 5 14916
+ 5 14917
+ 5 14918
+ 5 14919
+ 5 14920
+ 51 14921
+ 51 14922
+ 51 14923
+ 51 14924
+ 51 14925
+ 51 14926
+ 51 14927
+ 51 14928
+ 51 14929
+ 5848 14930
= 14931 1
+ 5734 14909
+ 51 14933
+ 5848 14929
+ 51 14935
= 14936 212
= 14935 1
+ 5734 14908
+ 51 14939
+ 5848 14928
+ 51 14941
= 14942 212
= 14941 1
+ 5734 14907
+ 51 14945
+ 5848 14927
+ 51 14947
= 14948 212
= 14947 1
+ 5734 14906
+ 51 14951
+ 5848 14926
+ 51 14953
= 14954 212
= 14953 1
+ 5734 14905
+ 51 14957
+ 5848 14925
+ 51 14959
= 14960 212
= 14959 1
+ 5734 14904
+ 51 14963
+ 5848 14924
+ 51 14965
= 14966 212
= 14965 1
+ 5734 14903
+ 51 14969
+ 5848 14923
+ 51 14971
= 14972 212
= 14971 1
+ 5734 14902
+ 51 14975
+ 5848 14922
+ 51 14977
= 14978 212
= 14977 1
+ 5734 14901
+ 51 14981
+ 5848 14921
+ 51 14983
= 14984 212
= 14983 1
+ 5734 14900
+ 1 14987
+ 5848 14920
+ 5 14989
= 14990 8
= 14989 1
+ 5734 14899
+ 1 14993
+ 5848 14919
+ 5 14995
= 14996 8
= 14995 1
+ 5734 14898
+ 1 14999
+ 5848 14918
+ 5 15001
= 15002 8
= 15001 1
+ 5734 14897
+ 1 15005
+ 5848 14917
+ 5 15007
= 15008 8
= 15007 1
+ 5734 14896
+ 1 15011
+ 5848 14916
+ 5 15013
= 15014 8
= 15013 1
+ 5734 14895
+ 1 15017
+ 5848 14915
+ 5 15019
= 15020 8
= 15019 1
+ 5734 14894
+ 1 15023
+ 5848 14914
+ 5 15025
= 15026 8
= 15025 1
+ 5734 14893
+ 1 15029
+ 5848 14913
+ 5 15031
= 15032 8
= 15031 1
+ 5734 14892
+ 1 15035
+ 5848 14912
+ 5 15037
= 15038 8
spec 14294 9931 14300
refl 15036
law 15041
subst 15039 15035 14647 15040 15042
spec 14294 14892 14300
subst 15034 15036 14648 15043 15044
refl 15030
law 15046
subst 15033 15029 14648 15045 15047
spec 14294 14893 14300
subst 15028 15030 14649 15048 15049
refl 15024
law 15051
subst 15027 15023 14649 15050 15052
spec 14294 14894 14300
subst 15022 15024 14650 15053 15054
refl 15018
law 15056
subst 15021 15017 14650 15055 15057
spec 14294 14895 14300
subst 15016 15018 14651 15058 15059
refl 15012
law 15061
subst 15015 15011 14651 15060 15062
spec 14294 14896 14300
subst 15010 15012 14652 15063 15064
refl 15006
law 15066
subst 15009 15005 14652 15065 15067
spec 14294 14897 14300
subst 15004 15006 14653 15068 15069
refl 15000
law 15071
subst 15003 14999 14653 15070 15072
spec 14294 14898 14300
subst 14998 15000 14654 15073 15074
refl 14994
law 15076
subst 14997 14993 14654 15075 15077
spec 14294 14899 14300
subst 14992 14994 14655 15078 15079
refl 14988
law 15081
subst 14991 14987 14655 15080 15082
spec 14294 14900 14300
subst 14986 14988 14656 15083 15084
refl 14982
law 15086
subst 14985 14981 14656 15085 15087
spec 14352 14901 14353
subst 14980 14982 14657 15088 15089
refl 14976
law 15091
subst 14979 14975 14657 15090 15092
spec 14352 14902 14353
subst 14974 14976 14658 15093 15094
refl 14970
law 15096
subst 14973 14969 14658 15095 15097
spec 14352 14903 14353
subst 14968 14970 14659 15098 15099
refl 14964
law 15101
subst 14967 14963 14659 15100 15102
spec 14352 14904 14353
subst 14962 14964 14660 15103 15104
refl 14958
law 15106
subst 14961 14957 14660 15105 15107
spec 14352 14905 14353
subst 14956 14958 14661 15108 15109
refl 14952
law 15111
subst 14955 14951 14661 15110 15112
spec 14352 14906 14353
subst 14950 14952 14662 15113 15114
refl 14946
law 15116
subst 14949 14945 14662 15115 15117
spec 14352 14907 14353
subst 14944 14946 14663 15118 15119
refl 14940
law 15121
subst 14943 14939 14663 15120 15122
spec 14352 14908 14353
subst 14938 14940 14664 15123 15124
refl 14934
law 15126
subst 14937 14933 14664 15125 15127
spec 14352 14909 14353
subst 14932 14934 14665 15128 15129
+ 9931 13036
+ 5734 15131
+ 9971 13049
+ 5848 15133
= 15134 6407
= 15133 1
+ 1 9930
+ 1 15137
+ 1 15138
+ 1 15139
+ 1 15140
+ 1 15141
+ 1 15142
+ 1 15143
+ 1 15144
+ 1 15145
+ 51 15146
+ 51 15147
+ 51 15148
+ 51 15149
+ 51 15150
+ 51 15151
+ 51 15152
+ 51 15153
+ 51 15154
+ 5734 15155
+ 5 9970
+ 5 15157
+ 5 15158
+ 5 15159
+ 5 15160
+ 5 15161
+ 5 15162
+ 5 15163
+ 5 15164
+ 5 15165
+ 51 15166
+ 51 15167
+ 51 15168
+ 51 15169
+ 51 15170
+ 51 15171
+ 51 15172
+ 51 15173
+ 51 15174
+ 5848 15175
= 15176 1
+ 5734 15154
+ 51 15178
+ 5848 15174
+ 51 15180
= 15181 212
= 15180 1
+ 5734 15153
+ 51 15184
+ 5848 15173
+ 51 15186
= 15187 212
= 15186 1
+ 5734 15152
+ 51 15190
+ 5848 15172
+ 51 15192
= 15193 212
= 15192 1
+ 5734 15151
+ 51 15196
+ 5848 15171
+ 51 15198
= 15199 212
= 15198 1
+ 5734 15150
+ 51 15202
+ 5848 15170
+ 51 15204
= 15205 212
= 15204 1
+ 5734 15149
+ 51 15208
+ 5848 15169
+ 51 15210
= 15211 212
= 15210 1
+ 5734 15148
+ 51 15214
+ 5848 15168
+ 51 15216
= 15217 212
= 15216 1
+ 5734 15147
+ 51 15220
+ 5848 15167
+ 51 15222
= 15223 212
= 15222 1
+ 5734 15146
+ 51 15226
+ 5848 15166
+ 51 15228
= 15229 212
= 15228 1
+ 5734 15145
+ 1 15232
+ 5848 15165
+ 5 15234
= 15235 8
= 15234 1
+ 5734 15144
+ 1 15238
+ 5848 15164
+ 5 15240
= 15241 8
= 15240 1
+ 5734 15143
+ 1 15244
+ 5848 15163
+ 5 15246
= 15247 8
= 15246 1
+ 5734 15142
+ 1 15250
+ 5848 15162
+ 5 15252
= 15253 8
= 15252 1
+ 5734 15141
+ 1 15256
+ 5848 15161
+ 5 15258
= 15259 8
= 15258 1
+ 5734 15140
+ 1 15262
+ 5848 15160
+ 5 15264
= 15265 8
= 15264 1
+ 5734 15139
+ 1 15268
+ 5848 15159
+ 5 15270
= 15271 8
= 15270 1
+ 5734 15138
+ 1 15274
+ 5848 15158
+ 5 15276
= 15277 8
= 15276 1
+ 5734 15137
+ 1 15280
+ 5848 15157
+ 5 15282
= 15283 8
spec 14294 9930 14300
refl 15281
law 15286
subst 15284 15280 14892 15285 15287
spec 14294 15137 14300
subst 15279 15281 14893 15288 15289
refl 15275
law 15291
subst 15278 15274 14893 15290 15292
spec 14294 15138 14300
subst 15273 15275 14894 15293 15294
refl 15269
law 15296
subst 15272 15268 14894 15295 15297
spec 14294 15139 14300
subst 15267 15269 14895 15298 15299
refl 15263
law 15301
subst 15266 15262 14895 15300 15302
spec 14294 15140 14300
subst 15261 15263 14896 15303 15304
refl 15257
law 15306
subst 15260 15256 14896 15305 15307
spec 14294 15141 14300
subst 15255 15257 14897 15308 15309
refl 15251
law 15311
subst 15254 15250 14897 15310 15312
spec 14294 15142 14300
subst 15249 15251 14898 15313 15314
refl 15245
law 15316
subst 15248 15244 14898 15315 15317
spec 14294 15143 14300
subst 15243 15245 14899 15318 15319
refl 15239
law 15321
subst 15242 15238 14899 15320 15322
spec 14294 15144 14300
subst 15237 15239 14900 15323 15324
refl 15233
law 15326
subst 15236 15232 14900 15325 15327
spec 14294 15145 14300
subst 15231 15233 14901 15328 15329
refl 15227
law 15331
subst 15230 15226 14901 15330 15332
spec 14352 15146 14353
subst 15225 15227 14902 15333 15334
refl 15221
law 15336
subst 15224 15220 14902 15335 15337
spec 14352 15147 14353
subst 15219 15221 14903 15338 15339
refl 15215
law 15341
subst 15218 15214 14903 15340 15342
spec 14352 15148 14353
subst 15213 15215 14904 15343 15344
refl 15209
law 15346
subst 15212 15208 14904 15345 15347
spec 14352 15149 14353
subst 15207 15209 14905 15348 15349
refl 15203
law 15351
subst 15206 15202 14905 15350 15352
spec 14352 15150 14353
subst 15201 15203 14906 15353 15354
refl 15197
law 15356
subst 15200 15196 14906 15355 15357
spec 14352 15151 14353
subst 15195 15197 14907 15358 15359
refl 15191
law 15361
subst 15194 15190 14907 15360 15362
spec 14352 15152 14353
subst 15189 15191 14908 15363 15364
refl 15185
law 15366
subst 15188 15184 14908 15365 15367
spec 14352 15153 14353
subst 15183 15185 14909 15368 15369
refl 15179
law 15371
subst 15182 15178 14909 15370 15372
spec 14352 15154 14353
subst 15177 15179 14910 15373 15374
+ 9930 13036
+ 5734 15376
+ 9970 13049
+ 5848 15378
= 15379 6407
= 15378 1
+ 1 9929
+ 1 15382
+ 1 15383
+ 1 15384
+ 1 15385
+ 1 15386
+ 1 15387
+ 1 15388
+ 1 15389
+ 1 15390
+ 51 15391
+ 51 15392
+ 51 15393
+ 51 15394
+ 51 15395
+ 51 15396
+ 51 15397
+ 51 15398
+ 51 15399
+ 5734 15400
+ 5 9969
+ 5 15402
+ 5 15403
+ 5 15404
+ 5 15405
+ 5 15406
+ 5 15407
+ 5 15408
+ 5 15409
+ 5 15410
+ 51 15411
+ 51 15412
+ 51 15413
+ 51 15414
+ 51 15415
+ 51 15416
+ 51 15417
+ 51 15418
+ 51 15419
+ 5848 15420
= 15421 1
+ 5734 15399
+ 51 15423
+ 5848 15419
+ 51 15425
= 15426 212
= 15425 1
+ 5734 15398
+ 51 15429
+ 5848 15418
+ 51 15431
= 15432 212
= 15431 1
+ 5734 15397
+ 51 15435
+ 5848 15417
+ 51 15437
= 15438 212
= 15437 1
+ 5734 15396
+ 51 15441
+ 5848 15416
+ 51 15443
= 15444 212
= 15443 1
+ 5734 15395
+ 51 15447
+ 5848 15415
+ 51 15449
= 15450 212
= 15449 1
+ 5734 15394
+ 51 15453
+ 5848 15414
+ 51 15455
= 15456 212
= 15455 1
+ 5734 15393
+ 51 15459
+ 5848 15413
+ 51 15461
= 15462 212
= 15461 1
+ 5734 15392
+ 51 15465
+ 5848 15412
+ 51 15467
= 15468 212
= 15467 1
+ 5734 15391
+ 51 15471
+ 5848 15411
+ 51 15473
= 15474 212
= 15473 1
+ 5734 15390
+ 1 15477
+ 5848 15410
+ 5 15479
= 15480 8
= 15479 1
+ 5734 15389
+ 1 15483
+ 5848 15409
+ 5 15485
= 15486 8
= 15485 1
+ 5734 15388
+ 1 15489
+ 5848 15408
+ 5 15491
= 15492 8
= 15491 1
+ 5734 15387
+ 1 15495
+ 5848 15407
+ 5 15497
= 15498 8
= 15497 1
+ 5734 15386
+ 1 15501
+ 5848 15406
+ 5 15503
= 15504 8
= 15503 1
+ 5734 15385
+ 1 15507
+ 5848 15405
+ 5 15509
= 15510 8
= 15509 1
+ 5734 15384
+ 1 15513
+ 5848 15404
+ 5 15515
= 15516 8
= 15515 1
+ 5734 15383
+ 1 15519
+ 5848 15403
+ 5 15521
= 15522 8
= 15521 1
+ 5734 15382
+ 1 15525
+ 5848 15402
+ 5 15527
= 15528 8
spec 14294 9929 14300
refl 15526
law 15531
subst 15529 15525 15137 15530 15532
spec 14294 15382 14300
subst 15524 15526 15138 15533 15534
refl 15520
law 15536
subst 15523 15519 15138 15535 15537
spec 14294 15383 14300
subst 15518 15520 15139 15538 15539
refl 15514
law 15541
subst 15517 15513 15139 15540 15542
spec 14294 15384 14300
subst 15512 15514 15140 15543 15544
refl 15508
law 15546
subst 15511 15507 15140 15545 15547
spec 14294 15385 14300
subst 15506 15508 15141 15548 15549
refl 15502
law 15551
subst 15505 15501 15141 15550 15552
spec 14294 15386 14300
subst 15500 15502 15142 15553 15554
refl 15496
law 15556
subst 15499 15495 15142 15555 15557
spec 14294 15387 14300
subst 15494 15496 15143 15558 15559
refl 15490
law 15561
subst 15493 15489 15143 15560 15562
spec 14294 15388 14300
subst 15488 15490 15144 15563 15564
refl 15484
law 15566
subst 15487 15483 15144 15565 15567
spec 14294 15389 14300
subst 15482 15484 15145 15568 15569
refl 15478
law 15571
subst 15481 15477 15145 15570 15572
spec 14294 15390 14300
subst 15476 15478 15146 15573 15574
refl 15472
law 15576
subst 15475 15471 15146 15575 15577
spec 14352 15391 14353
subst 15470 15472 15147 15578 15579
refl 15466
law 15581
subst 15469 15465 15147 15580 15582
spec 14352 15392 14353
subst 15464 15466 15148 15583 15584
refl 15460
law 15586
subst 15463 15459 15148 15585 15587
spec 14352 15393 14353
subst 15458 15460 15149 15588 15589
refl 15454
law 15591
subst 15457 15453 15149 15590 15592
spec 14352 15394 14353
subst 15452 15454 15150 15593 15594
refl 15448
law 15596
subst 15451 15447 15150 15595 15597
spec 14352 15395 14353
subst 15446 15448 15151 15598 15599
refl 15442
law 15601
subst 15445 15441 15151 15600 15602
spec 14352 15396 14353
subst 15440 15442 15152 15603 15604
refl 15436
law 15606
subst 15439 15435 15152 15605 15607
spec 14352 15397 14353
subst 15434 15436 15153 15608 15609
refl 15430
law 15611
subst 15433 15429 15153 15610 15612
spec 14352 15398 14353
subst 15428 15430 15154 15613 15614
refl 15424
law 15616
subst 15427 15423 15154 15615 15617
spec 14352 15399 14353
subst 15422 15424 15155 15618 15619
+ 9929 13036
+ 5734 15621
+ 9969 13049
+ 5848 15623
= 15624 6407
= 15623 1
+ 1 9928
+ 1 15627
+ 1 15628
+ 1 15629
+ 1 15630
+ 1 15631
+ 1 15632
+ 1 15633
+ 1 15634
+ 1 15635
+ 51 15636
+ 51 15637
+ 51 15638
+ 51 15639
+ 51 15640
+ 51 15641
+ 51 15642
+ 51 15643
+ 51 15644
+ 121 15645
+ 5 9968
+ 5 15647
+ 5 15648
+ 5 15649
+ 5 15650
+ 5 15651
+ 5 15652
+ 5 15653
+ 5 15654
+ 5 15655
+ 51 15656
+ 51 15657
+ 51 15658
+ 51 15659
+ 51 15660
+ 51 15661
+ 51 15662
+ 51 15663
+ 51 15664
+ 228 15665
= 15666 1
+ 121 15644
+ 51 15668
+ 228 15664
+ 51 15670
= 15671 212
= 15670 1
+ 121 15643
+ 51 15674
+ 228 15663
+ 51 15676
= 15677 212
= 15676 1
+ 121 15642
+ 51 15680
+ 228 15662
+ 51 15682
= 15683 212
= 15682 1
+ 121 15641
+ 51 15686
+ 228 15661
+ 51 15688
= 15689 212
= 15688 1
+ 121 15640
+ 51 15692
+ 228 15660
+ 51 15694
= 15695 212
= 15694 1
+ 121 15639
+ 51 15698
+ 228 15659
+ 51 15700
= 15701 212
= 15700 1
+ 121 15638
+ 51 15704
+ 228 15658
+ 51 15706
= 15707 212
= 15706 1
+ 121 15637
+ 51 15710
+ 228 15657
+ 51 15712
= 15713 212
= 15712 1
+ 121 15636
+ 51 15716
+ 228 15656
+ 51 15718
= 15719 212
= 15718 1
+ 121 15635
+ 1 15722
+ 228 15655
+ 5 15724
= 15725 8
= 15724 1
+ 121 15634
+ 1 15728
+ 228 15654
+ 5 15730
= 15731 8
= 15730 1
+ 121 15633
+ 1 15734
+ 228 15653
+ 5 15736
= 15737 8
= 15736 1
+ 121 15632
+ 1 15740
+ 228 15652
+ 5 15742
= 15743 8
= 15742 1
+ 121 15631
+ 1 15746
+ 228 15651
+ 5 15748
= 15749 8
= 15748 1
+ 121 15630
+ 1 15752
+ 228 15650
+ 5 15754
= 15755 8
= 15754 1
+ 121 15629
+ 1 15758
+ 228 15649
+ 5 15760
= 15761 8
= 15760 1
+ 121 15628
+ 1 15764
+ 228 15648
+ 5 15766
= 15767 8
= 15766 1
+ 121 15627
+ 1 15770
+ 228 15647
+ 5 15772
= 15773 8
spec 6492 9928 6493
refl 15771
law 15776
subst 15774 15770 15382 15775 15777
spec 6492 15627 6493
subst 15769 15771 15383 15778 15779
refl 15765
law 15781
subst 15768 15764 15383 15780 15782
spec 6492 15628 6493
subst 15763 15765 15384 15783 15784
refl 15759
law 15786
subst 15762 15758 15384 15785 15787
spec 6492 15629 6493
subst 15757 15759 15385 15788 15789
refl 15753
law 15791
subst 15756 15752 15385 15790 15792
spec 6492 15630 6493
subst 15751 15753 15386 15793 15794
refl 15747
law 15796
subst 15750 15746 15386 15795 15797
spec 6492 15631 6493
subst 15745 15747 15387 15798 15799
refl 15741
law 15801
subst 15744 15740 15387 15800 15802
spec 6492 15632 6493
subst 15739 15741 15388 15803 15804
refl 15735
law 15806
subst 15738 15734 15388 15805 15807
spec 6492 15633 6493
subst 15733 15735 15389 15808 15809
refl 15729
law 15811
subst 15732 15728 15389 15810 15812
spec 6492 15634 6493
subst 15727 15729 15390 15813 15814
refl 15723
law 15816
subst 15726 15722 15390 15815 15817
spec 6492 15635 6493
subst 15721 15723 15391 15818 15819
refl 15717
law 15821
subst 15720 15716 15391 15820 15822
spec 6546 15636 6547
subst 15715 15717 15392 15823 15824
refl 15711
law 15826
subst 15714 15710 15392 15825 15827
spec 6546 15637 6547
subst 15709 15711 15393 15828 15829
refl 15705
law 15831
subst 15708 15704 15393 15830 15832
spec 6546 15638 6547
subst 15703 15705 15394 15833 15834
refl 15699
law 15836
subst 15702 15698 15394 15835 15837
spec 6546 15639 6547
subst 15697 15699 15395 15838 15839
refl 15693
law 15841
subst 15696 15692 15395 15840 15842
spec 6546 15640 6547
subst 15691 15693 15396 15843 15844
refl 15687
law 15846
subst 15690 15686 15396 15845 15847
spec 6546 15641 6547
subst 15685 15687 15397 15848 15849
refl 15681
law 15851
subst 15684 15680 15397 15850 15852
spec 6546 15642 6547
subst 15679 15681 15398 15853 15854
refl 15675
law 15856
subst 15678 15674 15398 15855 15857
spec 6546 15643 6547
subst 15673 15675 15399 15858 15859
refl 15669
law 15861
subst 15672 15668 15399 15860 15862
spec 6546 15644 6547
subst 15667 15669 15400 15863 15864
+ 9928 13036
+ 121 15866
+ 9968 13049
+ 228 15868
= 15869 605
= 15868 1
+ 1 9927
+ 1 15872
+ 1 15873
+ 1 15874
+ 1 15875
+ 1 15876
+ 1 15877
+ 1 15878
+ 1 15879
+ 1 15880
+ 51 15881
+ 51 15882
+ 51 15883
+ 51 15884
+ 51 15885
+ 51 15886
+ 51 15887
+ 51 15888
+ 51 15889
+ 121 15890
+ 5 9967
+ 5 15892
+ 5 15893
+ 5 15894
+ 5 15895
+ 5 15896
+ 5 15897
+ 5 15898
+ 5 15899
+ 5 15900
+ 51 15901
+ 51 15902
+ 51 15903
+ 51 15904
+ 51 15905
+ 51 15906
+ 51 15907
+ 51 15908
+ 51 15909
+ 228 15910
= 15911 1
+ 121 15889
+ 51 15913
+ 228 15909
+ 51 15915
= 15916 212
= 15915 1
+ 121 15888
+ 51 15919
+ 228 15908
+ 51 15921
= 15922 212
= 15921 1
+ 121 15887
+ 51 15925
+ 228 15907
+ 51 15927
= 15928 212
= 15927 1
+ 121 15886
+ 51 15931
+ 228 15906
+ 51 15933
= 15934 212
= 15933 1
+ 121 15885
+ 51 15937
+ 228 15905
+ 51 15939
= 15940 212
= 15939 1
+ 121 15884
+ 51 15943
+ 228 15904
+ 51 15945
= 15946 212
= 15945 1
+ 121 15883
+ 51 15949
+ 228 15903
+ 51 15951
= 15952 212
= 15951 1
+ 121 15882
+ 51 15955
+ 228 15902
+ 51 15957
= 15958 212
= 15957 1
+ 121 15881
+ 51 15961
+ 228 15901
+ 51 15963
= 15964 212
= 15963 1
+ 121 15880
+ 1 15967
+ 228 15900
+ 5 15969
= 15970 8
= 15969 1
+ 121 15879
+ 1 15973
+ 228 15899
+ 5 15975
= 15976 8
= 15975 1
+ 121 15878
+ 1 15979
+ 228 15898
+ 5 15981
= 15982 8
= 15981 1
+ 121 15877
+ 1 15985
+ 228 15897
+ 5 15987
= 15988 8
= 15987 1
+ 121 15876
+ 1 15991
+ 228 15896
+ 5 15993
= 15994 8
= 15993 1
+ 121 15875
+ 1 15997
+ 228 15895
+ 5 15999
= 16000 8
= 15999 1
+ 121 15874
+ 1 16003
+ 228 15894
+ 5 16005
= 16006 8
= 16005 1
+ 121 15873
+ 1 16009
+ 228 15893
+ 5 16011
= 16012 8
= 16011 1
+ 121 15872
+ 1 16015
+ 228 15892
+ 5 16017
= 16018 8
spec 6492 9927 6493
refl 16016
law 16021
subst 16019 16015 15627 16020 16022
spec 6492 15872 6493
subst 16014 16016 15628 16023 16024
refl 16010
law 16026
subst 16013 16009 15628 16025 16027
spec 6492 15873 6493
subst 16008 16010 15629 16028 16029
refl 16004
law 16031
subst 16007 16003 15629 16030 16032
spec 6492 15874 6493
subst 16002 16004 15630 16033 16034
refl 15998
law 16036
subst 16001 15997 15630 16035 16037
spec 6492 15875 6493
subst 15996 15998 15631 16038 16039
refl 15992
law 16041
subst 15995 15991 15631 16040 16042
spec 6492 15876 6493
subst 15990 15992 15632 16043 16044
refl 15986
law 16046
subst 15989 15985 15632 16045 16047
spec 6492 15877 6493
subst 15984 15986 15633 16048 16049
refl 15980
law 16051
subst 15983 15979 15633 16050 16052
spec 6492 15878 6493
subst 15978 15980 15634 16053 16054
refl 15974
law 16056
subst 15977 15973 15634 16055 16057
spec 6492 15879 6493
subst 15972 15974 15635 16058 16059
refl 15968
law 16061
subst 15971 15967 15635 16060 16062
spec 6492 15880 6493
subst 15966 15968 15636 16063 16064
refl 15962
law 16066
subst 15965 15961 15636 16065 16067
spec 6546 15881 6547
subst 15960 15962 15637 16068 16069
refl 15956
law 16071
subst 15959 15955 15637 16070 16072
spec 6546 15882 6547
subst 15954 15956 15638 16073 16074
refl 15950
law 16076
subst 15953 15949 15638 16075 16077
spec 6546 15883 6547
subst 15948 15950 15639 16078 16079
refl 15944
law 16081
subst 15947 15943 15639 16080 16082
spec 6546 15884 6547
subst 15942 15944 15640 16083 16084
refl 15938
law 16086
subst 15941 15937 15640 16085 16087
spec 6546 15885 6547
subst 15936 15938 15641 16088 16089
refl 15932
law 16091
subst 15935 15931 15641 16090 16092
spec 6546 15886 6547
subst 15930 15932 15642 16093 16094
refl 15926
law 16096
subst 15929 15925 15642 16095 16097
spec 6546 15887 6547
subst 15924 15926 15643 16098 16099
refl 15920
law 16101
subst 15923 15919 15643 16100 16102
spec 6546 15888 6547
subst 15918 15920 15644 16103 16104
refl 15914
law 16106
subst 15917 15913 15644 16105 16107
spec 6546 15889 6547
subst 15912 15914 15645 16108 16109
+ 9927 13036
+ 121 16111
+ 9967 13049
+ 228 16113
= 16114 605
= 16113 1
+ 1 5795
+ 1 16117
+ 1 16118
+ 1 16119
+ 1 16120
+ 1 16121
+ 1 16122
+ 51 16123
+ 51 16124
+ 51 16125
+ 51 16126
+ 51 16127
+ 51 16128
+ 51 16129
+ 51 16130
+ 51 16131
+ 121 16132
+ 5 5811
+ 5 16134
+ 5 16135
+ 5 16136
+ 5 16137
+ 5 16138
+ 5 16139
+ 51 16140
+ 51 16141
+ 51 16142
+ 51 16143
+ 51 16144
+ 51 16145
+ 51 16146
+ 51 16147
+ 51 16148
+ 228 16149
= 16150 1
+ 121 16131
+ 51 16152
+ 228 16148
+ 51 16154
= 16155 212
= 16154 1
+ 121 16130
+ 51 16158
+ 228 16147
+ 51 16160
= 16161 212
= 16160 1
+ 121 16129
+ 51 16164
+ 228 16146
+ 51 16166
= 16167 212
= 16166 1
+ 121 16128
+ 51 16170
+ 228 16145
+ 51 16172
= 16173 212
= 16172 1
+ 121 16127
+ 51 16176
+ 228 16144
+ 51 16178
= 16179 212
= 16178 1
+ 121 16126
+ 51 16182
+ 228 16143
+ 51 16184
= 16185 212
= 16184 1
+ 121 16125
+ 51 16188
+ 228 16142
+ 51 16190
= 16191 212
= 16190 1
+ 121 16124
+ 51 16194
+ 228 16141
+ 51 16196
= 16197 212
= 16196 1
+ 121 16123
+ 51 16200
+ 228 16140
+ 51 16202
= 16203 212
= 16202 1
+ 121 16122
+ 1 16206
+ 228 16139
+ 5 16208
= 16209 8
= 16208 1
+ 121 16121
+ 1 16212
+ 228 16138
+ 5 16214
= 16215 8
= 16214 1
+ 121 16120
+ 1 16218
+ 228 16137
+ 5 16220
= 16221 8
= 16220 1
+ 121 16119
+ 1 16224
+ 228 16136
+ 5 16226
= 16227 8
= 16226 1
+ 121 16118
+ 1 16230
+ 228 16135
+ 5 16232
= 16233 8
= 16232 1
+ 121 16117
+ 1 16236
+ 228 16134
+ 5 16238
= 16239 8
= 16238 1
+ 121 5795
+ 1 16242
+ 228 5811
+ 5 16244
= 16245 8
= 16244 1
+ 121 5794
+ 1 16248
+ 228 5810
+ 5 16250
= 16251 8
= 16250 1
+ 121 5793
+ 1 16254
+ 228 5809
+ 5 16256
= 16257 8
spec 6492 5792 6493
refl 16255
law 16260
subst 16258 16254 15872 16259 16261
spec 6492 5793 6493
subst 16253 16255 15873 16262 16263
refl 16249
law 16265
subst 16252 16248 15873 16264 16266
spec 6492 5794 6493
subst 16247 16249 15874 16267 16268
refl 16243
law 16270
subst 16246 16242 15874 16269 16271
spec 6492 5795 6493
subst 16241 16243 15875 16272 16273
refl 16237
law 16275
subst 16240 16236 15875 16274 16276
spec 6492 16117 6493
subst 16235 16237 15876 16277 16278
refl 16231
law 16280
subst 16234 16230 15876 16279 16281
spec 6492 16118 6493
subst 16229 16231 15877 16282 16283
refl 16225
law 16285
subst 16228 16224 15877 16284 16286
spec 6492 16119 6493
subst 16223 16225 15878 16287 16288
refl 16219
law 16290
subst 16222 16218 15878 16289 16291
spec 6492 16120 6493
subst 16217 16219 15879 16292 16293
refl 16213
law 16295
subst 16216 16212 15879 16294 16296
spec 6492 16121 6493
subst 16211 16213 15880 16297 16298
refl 16207
law 16300
subst 16210 16206 15880 16299 16301
spec 6492 16122 6493
subst 16205 16207 15881 16302 16303
refl 16201
law 16305
subst 16204 16200 15881 16304 16306
spec 6546 16123 6547
subst 16199 16201 15882 16307 16308
refl 16195
law 16310
subst 16198 16194 15882 16309 16311
spec 6546 16124 6547
subst 16193 16195 15883 16312 16313
refl 16189
law 16315
subst 16192 16188 15883 16314 16316
spec 6546 16125 6547
subst 16187 16189 15884 16317 16318
refl 16183
law 16320
subst 16186 16182 15884 16319 16321
spec 6546 16126 6547
subst 16181 16183 15885 16322 16323
refl 16177
law 16325
subst 16180 16176 15885 16324 16326
spec 6546 16127 6547
subst 16175 16177 15886 16327 16328
refl 16171
law 16330
subst 16174 16170 15886 16329 16331
spec 6546 16128 6547
subst 16169 16171 15887 16332 16333
refl 16165
law 16335
subst 16168 16164 15887 16334 16336
spec 6546 16129 6547
subst 16163 16165 15888 16337 16338
refl 16159
law 16340
subst 16162 16158 15888 16339 16341
spec 6546 16130 6547
subst 16157 16159 15889 16342 16343
refl 16153
law 16345
subst 16156 16152 15889 16344 16346
spec 6546 16131 6547
subst 16151 16153 15890 16347 16348
+ 5792 13036
+ 121 16350
+ 5808 13049
+ 228 16352
= 16353 605
= 16352 1
+ 1 9610
+ 1 16356
+ 1 16357
+ 1 16358
+ 1 16359
+ 1 16360
+ 1 16361
+ 1 16362
+ 51 16363
+ 51 16364
+ 51 16365
+ 51 16366
+ 51 16367
+ 51 16368
+ 51 16369
+ 51 16370
+ 51 16371
+ 121 16372
+ 5 9615
+ 5 16374
+ 5 16375
+ 5 16376
+ 5 16377
+ 5 16378
+ 5 16379
+ 5 16380
+ 51 16381
+ 51 16382
+ 51 16383
+ 51 16384
+ 51 16385
+ 51 16386
+ 51 16387
+ 51 16388
+ 51 16389
+ 228 16390
= 16391 1
+ 121 16371
+ 51 16393
+ 228 16389
+ 51 16395
= 16396 212
= 16395 1
+ 121 16370
+ 51 16399
+ 228 16388
+ 51 16401
= 16402 212
= 16401 1
+ 121 16369
+ 51 16405
+ 228 16387
+ 51 16407
= 16408 212
= 16407 1
+ 121 16368
+ 51 16411
+ 228 16386
+ 51 16413
= 16414 212
= 16413 1
+ 121 16367
+ 51 16417
+ 228 16385
+ 51 16419
= 16420 212
= 16419 1
+ 121 16366
+ 51 16423
+ 228 16384
+ 51 16425
= 16426 212
= 16425 1
+ 121 16365
+ 51 16429
+ 228 16383
+ 51 16431
= 16432 212
= 16431 1
+ 121 16364
+ 51 16435
+ 228 16382
+ 51 16437
= 16438 212
= 16437 1
+ 121 16363
+ 51 16441
+ 228 16381
+ 51 16443
= 16444 212
= 16443 1
+ 121 16362
+ 1 16447
+ 228 16380
+ 5 16449
= 16450 8
= 16449 1
+ 121 16361
+ 1 16453
+ 228 16379
+ 5 16455
= 16456 8
= 16455 1
+ 121 16360
+ 1 16459
+ 228 16378
+ 5 16461
= 16462 8
= 16461 1
+ 121 16359
+ 1 16465
+ 228 16377
+ 5 16467
= 16468 8
= 16467 1
+ 121 16358
+ 1 16471
+ 228 16376
+ 5 16473
= 16474 8
= 16473 1
+ 121 16357
+ 1 16477
+ 228 16375
+ 5 16479
= 16480 8
= 16479 1
+ 121 16356
+ 1 16483
+ 228 16374
+ 5 16485
= 16486 8
= 16485 1
+ 1 9638
+ 5 9640
= 16490 8
refl 16489
law 16492
subst 16491 9638 5794 9654 16493
spec 6492 9610 6493
subst 16488 16489 5795 16494 16495
refl 16484
law 16497
subst 16487 16483 5795 16496 16498
spec 6492 16356 6493
subst 16482 16484 16117 16499 16500
refl 16478
law 16502
subst 16481 16477 16117 16501 16503
spec 6492 16357 6493
subst 16476 16478 16118 16504 16505
refl 16472
law 16507
subst 16475 16471 16118 16506 16508
spec 6492 16358 6493
subst 16470 16472 16119 16509 16510
refl 16466
law 16512
subst 16469 16465 16119 16511 16513
spec 6492 16359 6493
subst 16464 16466 16120 16514 16515
refl 16460
law 16517
subst 16463 16459 16120 16516 16518
spec 6492 16360 6493
subst 16458 16460 16121 16519 16520
refl 16454
law 16522
subst 16457 16453 16121 16521 16523
spec 6492 16361 6493
subst 16452 16454 16122 16524 16525
refl 16448
law 16527
subst 16451 16447 16122 16526 16528
spec 6492 16362 6493
subst 16446 16448 16123 16529 16530
refl 16442
law 16532
subst 16445 16441 16123 16531 16533
spec 6546 16363 6547
subst 16440 16442 16124 16534 16535
refl 16436
law 16537
subst 16439 16435 16124 16536 16538
spec 6546 16364 6547
subst 16434 16436 16125 16539 16540
refl 16430
law 16542
subst 16433 16429 16125 16541 16543
spec 6546 16365 6547
subst 16428 16430 16126 16544 16545
refl 16424
law 16547
subst 16427 16423 16126 16546 16548
spec 6546 16366 6547
subst 16422 16424 16127 16549 16550
refl 16418
law 16552
subst 16421 16417 16127 16551 16553
spec 6546 16367 6547
subst 16416 16418 16128 16554 16555
refl 16412
law 16557
subst 16415 16411 16128 16556 16558
spec 6546 16368 6547
subst 16410 16412 16129 16559 16560
refl 16406
law 16562
subst 16409 16405 16129 16561 16563
spec 6546 16369 6547
subst 16404 16406 16130 16564 16565
refl 16400
law 16567
subst 16403 16399 16130 16566 16568
spec 6546 16370 6547
subst 16398 16400 16131 16569 16570
refl 16394
law 16572
subst 16397 16393 16131 16571 16573
spec 6546 16371 6547
subst 16392 16394 16132 16574 16575
+ 5791 13036
+ 121 16577
+ 5807 13049
+ 228 16579
= 16580 605
= 16579 1
+ 1 5788
+ 1 16583
+ 1 16584
+ 1 16585
+ 1 16586
+ 1 16587
+ 1 16588
+ 1 16589
+ 1 16590
+ 51 16591
+ 51 16592
+ 51 16593
+ 51 16594
+ 51 16595
+ 51 16596
+ 51 16597
+ 51 16598
+ 51 16599
+ 121 16600
+ 5 5804
+ 5 16602
+ 5 16603
+ 5 16604
+ 5 16605
+ 5 16606
+ 5 16607
+ 5 16608
+ 5 16609
+ 51 16610
+ 51 16611
+ 51 16612
+ 51 16613
+ 51 16614
+ 51 16615
+ 51 16616
+ 51 16617
+ 51 16618
+ 228 16619
= 16620 1
+ 121 16599
+ 51 16622
+ 228 16618
+ 51 16624
= 16625 212
= 16624 1
+ 121 16598
+ 51 16628
+ 228 16617
+ 51 16630
= 16631 212
= 16630 1
+ 121 16597
+ 51 16634
+ 228 16616
+ 51 16636
= 16637 212
= 16636 1
+ 121 16596
+ 51 16640
+ 228 16615
+ 51 16642
= 16643 212
= 16642 1
+ 121 16595
+ 51 16646
+ 228 16614
+ 51 16648
= 16649 212
= 16648 1
+ 121 16594
+ 51 16652
+ 228 16613
+ 51 16654
= 16655 212
= 16654 1
+ 121 16593
+ 51 16658
+ 228 16612
+ 51 16660
= 16661 212
= 16660 1
+ 121 16592
+ 51 16664
+ 228 16611
+ 51 16666
= 16667 212
= 16666 1
+ 121 16591
+ 51 16670
+ 228 16610
+ 51 16672
= 16673 212
= 16672 1
+ 121 16590
+ 1 16676
+ 228 16609
+ 5 16678
= 16679 8
= 16678 1
+ 121 16589
+ 1 16682
+ 228 16608
+ 5 16684
= 16685 8
= 16684 1
+ 121 16588
+ 1 16688
+ 228 16607
+ 5 16690
= 16691 8
= 16690 1
+ 121 16587
+ 1 16694
+ 228 16606
+ 5 16696
= 16697 8
= 16696 1
+ 121 16586
+ 1 16700
+ 228 16605
+ 5 16702
= 16703 8
= 16702 1
+ 121 16585
+ 1 16706
+ 228 16604
+ 5 16708
= 16709 8
= 16708 1
+ 121 16584
+ 1 16712
+ 228 16603
+ 5 16714
= 16715 8
= 16714 1
+ 121 16583
+ 1 16718
+ 228 16602
+ 5 16720
= 16721 8
= 16720 1
+ 1 9712
+ 5 9714
= 16725 8
refl 16724
law 16727
subst 16726 9712 9609 9717 16728
spec 6492 5788 6493
subst 16723 16724 9610 16729 16730
refl 16719
law 16732
subst 16722 16718 9610 16731 16733
spec 6492 16583 6493
subst 16717 16719 16356 16734 16735
refl 16713
law 16737
subst 16716 16712 16356 16736 16738
spec 6492 16584 6493
subst 16711 16713 16357 16739 16740
refl 16707
law 16742
subst 16710 16706 16357 16741 16743
spec 6492 16585 6493
subst 16705 16707 16358 16744 16745
refl 16701
law 16747
subst 16704 16700 16358 16746 16748
spec 6492 16586 6493
subst 16699 16701 16359 16749 16750
refl 16695
law 16752
subst 16698 16694 16359 16751 16753
spec 6492 16587 6493
subst 16693 16695 16360 16754 16755
refl 16689
law 16757
subst 16692 16688 16360 16756 16758
spec 6492 16588 6493
subst 16687 16689 16361 16759 16760
refl 16683
law 16762
subst 16686 16682 16361 16761 16763
spec 6492 16589 6493
subst 16681 16683 16362 16764 16765
refl 16677
law 16767
subst 16680 16676 16362 16766 16768
spec 6492 16590 6493
subst 16675 16677 16363 16769 16770
refl 16671
law 16772
subst 16674 16670 16363 16771 16773
spec 6546 16591 6547
subst 16669 16671 16364 16774 16775
refl 16665
law 16777
subst 16668 16664 16364 16776 16778
spec 6546 16592 6547
subst 16663 16665 16365 16779 16780
refl 16659
law 16782
subst 16662 16658 16365 16781 16783
spec 6546 16593 6547
subst 16657 16659 16366 16784 16785
refl 16653
law 16787
subst 16656 16652 16366 16786 16788
spec 6546 16594 6547
subst 16651 16653 16367 16789 16790
refl 16647
law 16792
subst 16650 16646 16367 16791 16793
spec 6546 16595 6547
subst 16645 16647 16368 16794 16795
refl 16641
law 16797
subst 16644 16640 16368 16796 16798
spec 6546 16596 6547
subst 16639 16641 16369 16799 16800
refl 16635
law 16802
subst 16638 16634 16369 16801 16803
spec 6546 16597 6547
subst 16633 16635 16370 16804 16805
refl 16629
law 16807
subst 16632 16628 16370 16806 16808
spec 6546 16598 6547
subst 16627 16629 16371 16809 16810
refl 16623
law 16812
subst 16626 16622 16371 16811 16813
spec 6546 16599 6547
subst 16621 16623 16372 16814 16815
+ 121 13036
+ 121 16817
+ 228 13049
+ 228 16819
= 16820 605
= 16819 1
+ 121 13035
+ 51 16823
+ 228 13048
+ 51 16825
= 16826 212
= 16825 1
+ 121 13034
+ 51 16829
+ 228 13047
+ 51 16831
= 16832 212
= 16831 1
+ 121 13033
+ 51 16835
+ 228 13046
+ 51 16837
= 16838 212
= 16837 1
+ 121 13032
+ 51 16841
+ 228 13045
+ 51 16843
= 16844 212
= 16843 1
+ 121 13031
+ 51 16847
+ 228 13044
+ 51 16849
= 16850 212
= 16849 1
+ 121 13030
+ 51 16853
+ 228 13043
+ 51 16855
= 16856 212
= 16855 1
+ 121 13029
+ 51 16859
+ 228 13042
+ 51 16861
= 16862 212
= 16861 1
+ 121 13028
+ 51 16865
+ 228 13041
+ 51 16867
= 16868 212
= 16867 1
+ 121 13027
+ 51 16871
+ 228 13040
+ 51 16873
= 16874 212
= 16873 1
+ 121 13026
+ 1 16877
+ 228 13039
+ 5 16879
= 16880 8
= 16879 1
+ 121 13025
+ 1 16883
+ 228 13038
+ 5 16885
= 16886 8
= 16885 1
+ 121 13024
+ 1 16889
+ 228 4946
+ 5 16891
= 16892 8
= 16891 1
+ 121 13023
+ 1 16895
+ 228 4945
+ 5 16897
= 16898 8
= 16897 1
+ 121 13022
+ 1 16901
+ 228 4944
+ 5 16903
= 16904 8
= 16903 1
+ 121 13021
+ 1 16907
+ 228 4943
+ 5 16909
= 16910 8
= 16909 1
+ 121 13020
+ 1 16913
+ 228 4034
+ 5 16915
= 16916 8
= 16915 1
+ 121 953
+ 1 16919
+ 228 846
+ 5 16921
= 16922 8
= 16921 1
+ 1 122
+ 5 9809
= 16926 8
refl 16925
law 16928
subst 16927 122 5788 9812 16929
spec 6492 1 6493
subst 16924 16925 16583 16930 16931
refl 16920
law 16933
subst 16923 16919 16583 16932 16934
spec 6492 953 6493
subst 16918 16920 16584 16935 16936
refl 16914
law 16938
subst 16917 16913 16584 16937 16939
spec 6492 13020 6493
subst 16912 16914 16585 16940 16941
refl 16908
law 16943
subst 16911 16907 16585 16942 16944
spec 6492 13021 6493
subst 16906 16908 16586 16945 16946
refl 16902
law 16948
subst 16905 16901 16586 16947 16949
spec 6492 13022 6493
subst 16900 16902 16587 16950 16951
refl 16896
law 16953
subst 16899 16895 16587 16952 16954
spec 6492 13023 6493
subst 16894 16896 16588 16955 16956
refl 16890
law 16958
subst 16893 16889 16588 16957 16959
spec 6492 13024 6493
subst 16888 16890 16589 16960 16961
refl 16884
law 16963
subst 16887 16883 16589 16962 16964
spec 6492 13025 6493
subst 16882 16884 16590 16965 16966
refl 16878
law 16968
subst 16881 16877 16590 16967 16969
spec 6492 13026 6493
subst 16876 16878 16591 16970 16971
refl 16872
law 16973
subst 16875 16871 16591 16972 16974
spec 6546 13027 6547
subst 16870 16872 16592 16975 16976
refl 16866
law 16978
subst 16869 16865 16592 16977 16979
spec 6546 13028 6547
subst 16864 16866 16593 16980 16981
refl 16860
law 16983
subst 16863 16859 16593 16982 16984
spec 6546 13029 6547
subst 16858 16860 16594 16985 16986
refl 16854
law 16988
subst 16857 16853 16594 16987 16989
spec 6546 13030 6547
subst 16852 16854 16595 16990 16991
refl 16848
law 16993
subst 16851 16847 16595 16992 16994
spec 6546 13031 6547
subst 16846 16848 16596 16995 16996
refl 16842
law 16998
subst 16845 16841 16596 16997 16999
spec 6546 13032 6547
subst 16840 16842 16597 17000 17001
refl 16836
law 17003
subst 16839 16835 16597 17002 17004
spec 6546 13033 6547
subst 16834 16836 16598 17005 17006
refl 16830
law 17008
subst 16833 16829 16598 17007 17009
spec 6546 13034 6547
subst 16828 16830 16599 17010 17011
refl 16824
law 17013
subst 16827 16823 16599 17012 17014
spec 6546 13035 6547
subst 16822 16824 16600 17015 17016
refl 16818
law 17018
subst 16821 16817 16600 17017 17019
spec 7202 13036 7208
subst 16582 16818 16601 17020 17021
subst 16582 16601 16372 16816 17022
refl 16578
law 17024
subst 16581 16577 16372 17023 17025
spec 7217 13036 7218
subst 16355 16578 16373 17026 17027
subst 16355 16373 16132 16576 17028
refl 16351
law 17030
subst 16354 16350 16132 17029 17031
+ 9967 1
+ 228 7215
= 17033 17034
spec 7206 5792 7207
spec 17035 13036 17036
subst 16116 16351 16133 17032 17037
subst 16116 16133 15890 16349 17038
refl 16112
law 17040
subst 16115 16111 15890 17039 17041
+ 9968 1
+ 228 17033
= 17043 17044
spec 7206 9927 7207
spec 17045 13036 17046
subst 15871 16112 15891 17042 17047
subst 15871 15891 15645 16110 17048
refl 15867
law 17050
subst 15870 15866 15645 17049 17051
+ 9969 1
+ 228 17043
= 17053 17054
spec 7206 9928 7207
spec 17055 13036 17056
subst 15626 15867 15646 17052 17057
subst 15626 15646 15400 15865 17058
refl 15622
law 17060
subst 15625 15621 15400 17059 17061
+ 9970 1
+ 5848 17053
= 17063 17064
spec 8170 9929 8171
spec 17065 13036 17066
subst 15381 15622 15401 17062 17067
subst 15381 15401 15155 15620 17068
refl 15377
law 17070
subst 15380 15376 15155 17069 17071
+ 9971 1
+ 5848 17063
= 17073 17074
spec 8170 9930 8171
spec 17075 13036 17076
subst 15136 15377 15156 17072 17077
subst 15136 15156 14910 15375 17078
refl 15132
law 17080
subst 15135 15131 14910 17079 17081
+ 9972 1
+ 5848 17073
= 17083 17084
spec 8170 9931 8171
spec 17085 13036 17086
subst 14891 15132 14911 17082 17087
subst 14891 14911 14665 15130 17088
refl 14887
law 17090
subst 14890 14886 14665 17089 17091
+ 9973 1
+ 5848 17083
= 17093 17094
spec 8170 9932 8171
spec 17095 13036 17096
subst 14646 14887 14666 17092 17097
subst 14646 14666 14420 14885 17098
refl 14642
law 17100
subst 14645 14641 14420 17099 17101
+ 9974 1
+ 5848 17093
= 17103 17104
spec 8170 9933 8171
spec 17105 13036 17106
subst 14401 14642 14421 17102 17107
subst 14401 14421 14162 14640 17108
refl 14397
law 17110
subst 14400 14396 14162 17109 17111
+ 9975 1
+ 5848 17103
= 17113 17114
spec 8170 9934 8171
spec 17115 13036 17116
subst 14143 14397 14163 17112 17117
subst 14143 14163 13917 14395 17118
refl 14139
law 17120
subst 14142 14138 13917 17119 17121
+ 9976 1
+ 4001 17113
= 17123 17124
spec 8193 9935 8194
spec 17125 13036 17126
subst 13898 14139 13918 17122 17127
subst 13898 13918 13672 14137 17128
refl 13894
law 17130
subst 13897 13893 13672 17129 17131
+ 9977 1
+ 4001 17123
= 17133 17134
spec 8193 9936 8194
spec 17135 13036 17136
subst 13653 13894 13673 17132 17137
subst 13653 13673 13415 13892 17138
refl 13649
law 17140
subst 13652 13648 13415 17139 17141
+ 9978 1
+ 4001 17133
= 17143 17144
spec 8193 9937 8194
spec 17145 13036 17146
subst 13396 13649 13416 17142 17147
subst 13396 13416 13290 13647 17148
refl 13392
law 17150
subst 13395 13391 13290 17149 17151
+ 9979 1
+ 5 17143
= 17153 17154
spec 22 9938 7228
spec 17155 13036 17156
subst 13281 13392 13291 17152 17157
subst 13281 13291 13175 13390 17158
refl 13277
law 17160
subst 13280 13276 13175 17159 17161
+ 9980 1
+ 5 17153
= 17163 17164
spec 22 9939 7228
spec 17165 13036 17166
subst 13166 13277 13176 17162 17167
subst 13166 13176 13060 13275 17168
refl 13162
law 17170
subst 13165 13161 13060 17169 17171
+ 9981 1
+ 5 17163
= 17173 17174
spec 22 9940 7228
spec 17175 13036 17176
subst 13051 13162 13061 17172 17177
subst 13051 13061 9960 13160 17178
+ 9941 5707
+ 9981 5729
= 17181 17173
= 5729 1
+ 51 5189
+ 51 17184
+ 13027 17185
+ 13040 17185
= 17187 1
+ 51 13026
+ 51 17189
+ 51 17190
+ 51 17191
+ 51 17192
+ 51 17193
+ 51 17194
+ 51 17195
+ 51 17196
+ 1 17197
+ 51 13039
+ 51 17199
+ 51 17200
+ 51 17201
+ 51 17202
+ 51 17203
+ 51 17204
+ 51 17205
+ 51 17206
+ 5 17207
= 17208 1
+ 1 17196
+ 51 17210
+ 5 17206
+ 51 17212
= 17213 212
= 17212 1
+ 1 17195
+ 51 17216
+ 5 17205
+ 51 17218
= 17219 212
= 17218 1
+ 1 17194
+ 51 17222
+ 5 17204
+ 51 17224
= 17225 212
= 17224 1
+ 1 17193
+ 51 17228
+ 5 17203
+ 51 17230
= 17231 212
= 17230 1
+ 1 17192
+ 51 17234
+ 5 17202
+ 51 17236
= 17237 212
= 17236 1
+ 1 17191
+ 51 17240
+ 5 17201
+ 51 17242
= 17243 212
= 17242 1
+ 1 17190
+ 51 17246
+ 5 17200
+ 51 17248
= 17249 212
= 17248 1
+ 1 17189
+ 51 17252
+ 5 17199
+ 51 17254
= 17255 212
spec 6009 13026 6011
refl 17253
law 17258
subst 17256 17252 13028 17257 17259
spec 6009 17189 6011
subst 17251 17253 13029 17260 17261
refl 17247
law 17263
subst 17250 17246 13029 17262 17264
spec 6009 17190 6011
subst 17245 17247 13030 17265 17266
refl 17241
law 17268
subst 17244 17240 13030 17267 17269
spec 6009 17191 6011
subst 17239 17241 13031 17270 17271
refl 17235
law 17273
subst 17238 17234 13031 17272 17274
spec 6009 17192 6011
subst 17233 17235 13032 17275 17276
refl 17229
law 17278
subst 17232 17228 13032 17277 17279
spec 6009 17193 6011
subst 17227 17229 13033 17280 17281
refl 17223
law 17283
subst 17226 17222 13033 17282 17284
spec 6009 17194 6011
subst 17221 17223 13034 17285 17286
refl 17217
law 17288
subst 17220 17216 13034 17287 17289
spec 6009 17195 6011
subst 17215 17217 13035 17290 17291
refl 17211
law 17293
subst 17214 17210 13035 17292 17294
spec 6009 17196 6011
subst 17209 17211 13036 17295 17296
+ 13026 17185
+ 1 17298
+ 13039 17185
+ 5 17300
= 17301 8
= 17300 1
+ 51 13025
+ 51 17304
+ 51 17305
+ 51 17306
+ 51 17307
+ 51 17308
+ 51 17309
+ 51 17310
+ 51 17311
+ 1 17312
+ 51 13038
+ 51 17314
+ 51 17315
+ 51 17316
+ 51 17317
+ 51 17318
+ 51 17319
+ 51 17320
+ 51 17321
+ 5 17322
= 17323 1
+ 1 17311
+ 51 17325
+ 5 17321
+ 51 17327
= 17328 212
= 17327 1
+ 1 17310
+ 51 17331
+ 5 17320
+ 51 17333
= 17334 212
= 17333 1
+ 1 17309
+ 51 17337
+ 5 17319
+ 51 17339
= 17340 212
= 17339 1
+ 1 17308
+ 51 17343
+ 5 17318
+ 51 17345
= 17346 212
= 17345 1
+ 1 17307
+ 51 17349
+ 5 17317
+ 51 17351
= 17352 212
= 17351 1
+ 1 17306
+ 51 17355
+ 5 17316
+ 51 17357
= 17358 212
= 17357 1
+ 1 17305
+ 51 17361
+ 5 17315
+ 51 17363
= 17364 212
= 17363 1
+ 1 17304
+ 51 17367
+ 5 17314
+ 51 17369
= 17370 212
spec 6009 13025 6011
refl 17368
law 17373
subst 17371 17367 17189 17372 17374
spec 6009 17304 6011
subst 17366 17368 17190 17375 17376
refl 17362
law 17378
subst 17365 17361 17190 17377 17379
spec 6009 17305 6011
subst 17360 17362 17191 17380 17381
refl 17356
law 17383
subst 17359 17355 17191 17382 17384
spec 6009 17306 6011
subst 17354 17356 17192 17385 17386
refl 17350
law 17388
subst 17353 17349 17192 17387 17389
spec 6009 17307 6011
subst 17348 17350 17193 17390 17391
refl 17344
law 17393
subst 17347 17343 17193 17392 17394
spec 6009 17308 6011
subst 17342 17344 17194 17395 17396
refl 17338
law 17398
subst 17341 17337 17194 17397 17399
spec 6009 17309 6011
subst 17336 17338 17195 17400 17401
refl 17332
law 17403
subst 17335 17331 17195 17402 17404
spec 6009 17310 6011
subst 17330 17332 17196 17405 17406
refl 17326
law 17408
subst 17329 17325 17196 17407 17409
spec 6009 17311 6011
subst 17324 17326 17197 17410 17411
+ 13025 17185
+ 1 17413
+ 13038 17185
+ 5 17415
= 17416 8
= 17415 1
+ 51 13024
+ 51 17419
+ 51 17420
+ 51 17421
+ 51 17422
+ 51 17423
+ 51 17424
+ 51 17425
+ 51 17426
+ 1 17427
+ 51 4946
+ 51 17429
+ 51 17430
+ 51 17431
+ 51 17432
+ 51 17433
+ 51 17434
+ 51 17435
+ 51 17436
+ 5 17437
= 17438 1
+ 1 17426
+ 51 17440
+ 5 17436
+ 51 17442
= 17443 212
= 17442 1
+ 1 17425
+ 51 17446
+ 5 17435
+ 51 17448
= 17449 212
= 17448 1
+ 1 17424
+ 51 17452
+ 5 17434
+ 51 17454
= 17455 212
= 17454 1
+ 1 17423
+ 51 17458
+ 5 17433
+ 51 17460
= 17461 212
= 17460 1
+ 1 17422
+ 51 17464
+ 5 17432
+ 51 17466
= 17467 212
= 17466 1
+ 1 17421
+ 51 17470
+ 5 17431
+ 51 17472
= 17473 212
= 17472 1
+ 1 17420
+ 51 17476
+ 5 17430
+ 51 17478
= 17479 212
= 17478 1
+ 1 17419
+ 51 17482
+ 5 17429
+ 51 17484
= 17485 212
spec 6009 13024 6011
refl 17483
law 17488
subst 17486 17482 17304 17487 17489
spec 6009 17419 6011
subst 17481 17483 17305 17490 17491
refl 17477
law 17493
subst 17480 17476 17305 17492 17494
spec 6009 17420 6011
subst 17475 17477 17306 17495 17496
refl 17471
law 17498
subst 17474 17470 17306 17497 17499
spec 6009 17421 6011
subst 17469 17471 17307 17500 17501
refl 17465
law 17503
subst 17468 17464 17307 17502 17504
spec 6009 17422 6011
subst 17463 17465 17308 17505 17506
refl 17459
law 17508
subst 17462 17458 17308 17507 17509
spec 6009 17423 6011
subst 17457 17459 17309 17510 17511
refl 17453
law 17513
subst 17456 17452 17309 17512 17514
spec 6009 17424 6011
subst 17451 17453 17310 17515 17516
refl 17447
law 17518
subst 17450 17446 17310 17517 17519
spec 6009 17425 6011
subst 17445 17447 17311 17520 17521
refl 17441
law 17523
subst 17444 17440 17311 17522 17524
spec 6009 17426 6011
subst 17439 17441 17312 17525 17526
+ 13024 17185
+ 1 17528
+ 4946 17185
+ 5 17530
= 17531 8
= 17530 1
+ 51 13023
+ 51 17534
+ 51 17535
+ 51 17536
+ 51 17537
+ 51 17538
+ 51 17539
+ 51 17540
+ 51 17541
+ 1 17542
+ 51 4945
+ 51 17544
+ 51 17545
+ 51 17546
+ 51 17547
+ 51 17548
+ 51 17549
+ 51 17550
+ 51 17551
+ 5 17552
= 17553 1
+ 1 17541
+ 51 17555
+ 5 17551
+ 51 17557
= 17558 212
= 17557 1
+ 1 17540
+ 51 17561
+ 5 17550
+ 51 17563
= 17564 212
= 17563 1
+ 1 17539
+ 51 17567
+ 5 17549
+ 51 17569
= 17570 212
= 17569 1
+ 1 17538
+ 51 17573
+ 5 17548
+ 51 17575
= 17576 212
= 17575 1
+ 1 17537
+ 51 17579
+ 5 17547
+ 51 17581
= 17582 212
= 17581 1
+ 1 17536
+ 51 17585
+ 5 17546
+ 51 17587
= 17588 212
= 17587 1
+ 1 17535
+ 51 17591
+ 5 17545
+ 51 17593
= 17594 212
= 17593 1
+ 1 17534
+ 51 17597
+ 5 17544
+ 51 17599
= 17600 212
spec 6009 13023 6011
refl 17598
law 17603
subst 17601 17597 17419 17602 17604
spec 6009 17534 6011
subst 17596 17598 17420 17605 17606
refl 17592
law 17608
subst 17595 17591 17420 17607 17609
spec 6009 17535 6011
subst 17590 17592 17421 17610 17611
refl 17586
law 17613
subst 17589 17585 17421 17612 17614
spec 6009 17536 6011
subst 17584 17586 17422 17615 17616
refl 17580
law 17618
subst 17583 17579 17422 17617 17619
spec 6009 17537 6011
subst 17578 17580 17423 17620 17621
refl 17574
law 17623
subst 17577 17573 17423 17622 17624
spec 6009 17538 6011
subst 17572 17574 17424 17625 17626
refl 17568
law 17628
subst 17571 17567 17424 17627 17629
spec 6009 17539 6011
subst 17566 17568 17425 17630 17631
refl 17562
law 17633
subst 17565 17561 17425 17632 17634
spec 6009 17540 6011
subst 17560 17562 17426 17635 17636
refl 17556
law 17638
subst 17559 17555 17426 17637 17639
spec 6009 17541 6011
subst 17554 17556 17427 17640 17641
+ 13023 17185
+ 1 17643
+ 4945 17185
+ 5 17645
= 17646 8
= 17645 1
+ 51 13022
+ 51 17649
+ 51 17650
+ 51 17651
+ 51 17652
+ 51 17653
+ 51 17654
+ 51 17655
+ 51 17656
+ 1 17657
+ 51 4944
+ 51 17659
+ 51 17660
+ 51 17661
+ 51 17662
+ 51 17663
+ 51 17664
+ 51 17665
+ 51 17666
+ 5 17667
= 17668 1
+ 1 17656
+ 51 17670
+ 5 17666
+ 51 17672
= 17673 212
= 17672 1
+ 1 17655
+ 51 17676
+ 5 17665
+ 51 17678
= 17679 212
= 17678 1
+ 1 17654
+ 51 17682
+ 5 17664
+ 51 17684
= 17685 212
= 17684 1
+ 1 17653
+ 51 17688
+ 5 17663
+ 51 17690
= 17691 212
= 17690 1
+ 1 17652
+ 51 17694
+ 5 17662
+ 51 17696
= 17697 212
= 17696 1
+ 1 17651
+ 51 17700
+ 5 17661
+ 51 17702
= 17703 212
= 17702 1
+ 1 17650
+ 51 17706
+ 5 17660
+ 51 17708
= 17709 212
= 17708 1
+ 1 17649
+ 51 17712
+ 5 17659
+ 51 17714
= 17715 212
spec 6009 13022 6011
refl 17713
law 17718
subst 17716 17712 17534 17717 17719
spec 6009 17649 6011
subst 17711 17713 17535 17720 17721
refl 17707
law 17723
subst 17710 17706 17535 17722 17724
spec 6009 17650 6011
subst 17705 17707 17536 17725 17726
refl 17701
law 17728
subst 17704 17700 17536 17727 17729
spec 6009 17651 6011
subst 17699 17701 17537 17730 17731
refl 17695
law 17733
subst 17698 17694 17537 17732 17734
spec 6009 17652 6011
subst 17693 17695 17538 17735 17736
refl 17689
law 17738
subst 17692 17688 17538 17737 17739
spec 6009 17653 6011
subst 17687 17689 17539 17740 17741
refl 17683
law 17743
subst 17686 17682 17539 17742 17744
spec 6009 17654 6011
subst 17681 17683 17540 17745 17746
refl 17677
law 17748
subst 17680 17676 17540 17747 17749
spec 6009 17655 6011
subst 17675 17677 17541 17750 17751
refl 17671
law 17753
subst 17674 17670 17541 17752 17754
spec 6009 17656 6011
subst 17669 17671 17542 17755 17756
+ 13022 17185
+ 1 17758
+ 4944 17185
+ 5 17760
= 17761 8
= 17760 1
+ 51 13021
+ 51 17764
+ 51 17765
+ 51 17766
+ 51 17767
+ 51 17768
+ 51 17769
+ 51 17770
+ 51 17771
+ 1 17772
+ 51 4943
+ 51 17774
+ 51 17775
+ 51 17776
+ 51 17777
+ 51 17778
+ 51 17779
+ 51 17780
+ 51 17781
+ 5 17782
= 17783 1
+ 1 17771
+ 51 17785
+ 5 17781
+ 51 17787
= 17788 212
= 17787 1
+ 1 17770
+ 51 17791
+ 5 17780
+ 51 17793
= 17794 212
= 17793 1
+ 1 17769
+ 51 17797
+ 5 17779
+ 51 17799
= 17800 212
= 17799 1
+ 1 17768
+ 51 17803
+ 5 17778
+ 51 17805
= 17806 212
= 17805 1
+ 1 17767
+ 51 17809
+ 5 17777
+ 51 17811
= 17812 212
= 17811 1
+ 1 17766
+ 51 17815
+ 5 17776
+ 51 17817
= 17818 212
= 17817 1
+ 1 17765
+ 51 17821
+ 5 17775
+ 51 17823
= 17824 212
= 17823 1
+ 1 17764
+ 51 17827
+ 5 17774
+ 51 17829
= 17830 212
spec 6009 13021 6011
refl 17828
law 17833
subst 17831 17827 17649 17832 17834
spec 6009 17764 6011
subst 17826 17828 17650 17835 17836
refl 17822
law 17838
subst 17825 17821 17650 17837 17839
spec 6009 17765 6011
subst 17820 17822 17651 17840 17841
refl 17816
law 17843
subst 17819 17815 17651 17842 17844
spec 6009 17766 6011
subst 17814 17816 17652 17845 17846
refl 17810
law 17848
subst 17813 17809 17652 17847 17849
spec 6009 17767 6011
subst 17808 17810 17653 17850 17851
refl 17804
law 17853
subst 17807 17803 17653 17852 17854
spec 6009 17768 6011
subst 17802 17804 17654 17855 17856
refl 17798
law 17858
subst 17801 17797 17654 17857 17859
spec 6009 17769 6011
subst 17796 17798 17655 17860 17861
refl 17792
law 17863
subst 17795 17791 17655 17862 17864
spec 6009 17770 6011
subst 17790 17792 17656 17865 17866
refl 17786
law 17868
subst 17789 17785 17656 17867 17869
spec 6009 17771 6011
subst 17784 17786 17657 17870 17871
+ 13021 17185
+ 1 17873
+ 4943 17185
+ 5 17875
= 17876 8
= 17875 1
+ 51 13020
+ 51 17879
+ 51 17880
+ 51 17881
+ 51 17882
+ 51 17883
+ 51 17884
+ 51 17885
+ 51 17886
+ 1 17887
+ 51 4038
+ 51 17889
+ 51 17890
+ 51 17891
+ 51 17892
+ 5 17893
= 17894 1
+ 1 17886
+ 51 17896
+ 5 17892
+ 51 17898
= 17899 212
= 17898 1
+ 1 17885
+ 51 17902
+ 5 17891
+ 51 17904
= 17905 212
= 17904 1
+ 1 17884
+ 51 17908
+ 5 17890
+ 51 17910
= 17911 212
= 17910 1
+ 1 17883
+ 51 17914
+ 5 17889
+ 51 17916
= 17917 212
= 17916 1
+ 1 17882
+ 51 17920
+ 5 4038
+ 51 17922
= 17923 212
= 17922 1
+ 1 17881
+ 51 17926
+ 5 4037
+ 51 17928
= 17929 212
= 17928 1
+ 1 17880
+ 51 17932
+ 5 4036
+ 51 17934
= 17935 212
= 17934 1
+ 1 17879
+ 51 17938
+ 5 4035
+ 51 17940
= 17941 212
spec 6009 13020 6011
refl 17939
law 17944
subst 17942 17938 17764 17943 17945
spec 6009 17879 6011
subst 17937 17939 17765 17946 17947
refl 17933
law 17949
subst 17936 17932 17765 17948 17950
spec 6009 17880 6011
subst 17931 17933 17766 17951 17952
refl 17927
law 17954
subst 17930 17926 17766 17953 17955
spec 6009 17881 6011
subst 17925 17927 17767 17956 17957
refl 17921
law 17959
subst 17924 17920 17767 17958 17960
spec 6009 17882 6011
subst 17919 17921 17768 17961 17962
refl 17915
law 17964
subst 17918 17914 17768 17963 17965
spec 6009 17883 6011
subst 17913 17915 17769 17966 17967
refl 17909
law 17969
subst 17912 17908 17769 17968 17970
spec 6009 17884 6011
subst 17907 17909 17770 17971 17972
refl 17903
law 17974
subst 17906 17902 17770 17973 17975
spec 6009 17885 6011
subst 17901 17903 17771 17976 17977
refl 17897
law 17979
subst 17900 17896 17771 17978 17980
spec 6009 17886 6011
subst 17895 17897 17772 17981 17982
+ 13020 17185
+ 1 17984
+ 4034 17185
+ 5 17986
= 17987 8
= 17986 1
+ 51 953
+ 51 17990
+ 51 17991
+ 51 17992
+ 51 17993
+ 51 17994
+ 51 17995
+ 51 17996
+ 51 17997
+ 1 17998
+ 51 4322
+ 51 18000
+ 51 18001
+ 51 18002
+ 51 18003
+ 5 18004
= 18005 1
+ 1 17997
+ 51 18007
+ 5 18003
+ 51 18009
= 18010 212
= 18009 1
+ 1 17996
+ 51 18013
+ 5 18002
+ 51 18015
= 18016 212
= 18015 1
+ 1 17995
+ 51 18019
+ 5 18001
+ 51 18021
= 18022 212
= 18021 1
+ 1 17994
+ 51 18025
+ 5 18000
+ 51 18027
= 18028 212
= 18027 1
+ 1 17993
+ 51 18031
+ 51 4323
= 18033 212
= 4323 1
+ 1 17992
+ 51 18036
= 4326 212
= 4325 1
+ 1 17991
+ 51 18040
= 4330 212
= 4329 1
+ 1 17990
+ 51 18044
= 4334 212
spec 6009 953 6011
refl 18045
law 18048
subst 18046 18044 17879 18047 18049
spec 6009 17990 6011
subst 18043 18045 17880 18050 18051
refl 18041
law 18053
subst 18042 18040 17880 18052 18054
spec 6009 17991 6011
subst 18039 18041 17881 18055 18056
refl 18037
law 18058
subst 18038 18036 17881 18057 18059
spec 6009 17992 6011
subst 18035 18037 17882 18060 18061
refl 18032
law 18063
subst 18034 18031 17882 18062 18064
spec 6009 17993 6011
subst 18030 18032 17883 18065 18066
refl 18026
law 18068
subst 18029 18025 17883 18067 18069
spec 6009 17994 6011
subst 18024 18026 17884 18070 18071
refl 18020
law 18073
subst 18023 18019 17884 18072 18074
spec 6009 17995 6011
subst 18018 18020 17885 18075 18076
refl 18014
law 18078
subst 18017 18013 17885 18077 18079
spec 6009 17996 6011
subst 18012 18014 17886 18080 18081
refl 18008
law 18083
subst 18011 18007 17886 18082 18084
spec 6009 17997 6011
subst 18006 18008 17887 18085 18086
+ 953 17185
+ 1 18088
+ 846 17185
+ 5 18090
= 18091 8
= 18090 1
+ 51 2030
+ 51 18094
+ 51 18095
+ 51 18096
+ 51 18097
+ 51 18098
+ 51 18099
+ 1 18100
+ 51 4366
+ 51 18102
+ 51 18103
+ 51 18104
+ 51 18105
+ 5 18106
= 18107 1
+ 1 18099
+ 51 18109
+ 5 18105
+ 51 18111
= 18112 212
= 18111 1
+ 1 18098
+ 51 18115
+ 5 18104
+ 51 18117
= 18118 212
= 18117 1
+ 1 18097
+ 51 18121
+ 5 18103
+ 51 18123
= 18124 212
= 18123 1
+ 1 18096
+ 51 18127
+ 5 18102
+ 51 18129
= 18130 212
= 18129 1
+ 1 18095
+ 51 18133
+ 51 4367
= 18135 212
= 4367 1
+ 1 18094
+ 51 18138
= 4370 212
= 4369 1
+ 1 2030
+ 51 18142
= 4374 212
= 4373 1
+ 1 212
+ 51 18146
= 4378 212
spec 6009 1 6011
refl 18147
law 18150
subst 18148 18146 17990 18149 18151
spec 6009 212 6011
subst 18145 18147 17991 18152 18153
refl 18143
law 18155
subst 18144 18142 17991 18154 18156
spec 6009 2030 6011
subst 18141 18143 17992 18157 18158
refl 18139
law 18160
subst 18140 18138 17992 18159 18161
spec 6009 18094 6011
subst 18137 18139 17993 18162 18163
refl 18134
law 18165
subst 18136 18133 17993 18164 18166
spec 6009 18095 6011
subst 18132 18134 17994 18167 18168
refl 18128
law 18170
subst 18131 18127 17994 18169 18171
spec 6009 18096 6011
subst 18126 18128 17995 18172 18173
refl 18122
law 18175
subst 18125 18121 17995 18174 18176
spec 6009 18097 6011
subst 18120 18122 17996 18177 18178
refl 18116
law 18180
subst 18119 18115 17996 18179 18181
spec 6009 18098 6011
subst 18114 18116 17997 18182 18183
refl 18110
law 18185
subst 18113 18109 17997 18184 18186
spec 6009 18099 6011
subst 18108 18110 17998 18187 18188
+ 1 17185
+ 1 18190
+ 5 17185
+ 5 18192
= 18193 8
= 18192 1
+ 1 17184
+ 51 18196
+ 5 17184
+ 51 18198
= 18199 212
= 18198 1
+ 1 5189
+ 51 18202
+ 5 5189
+ 51 18204
= 18205 212
= 18204 1
+ 1 5188
+ 51 18208
+ 5 5188
+ 51 18210
= 18211 212
= 18210 1
+ 1 2904
+ 51 18214
+ 5 2904
+ 51 18216
= 18217 212
= 18216 1
+ 1 2903
+ 51 18220
+ 51 4396
= 18222 212
= 4396 1
+ 1 1914
+ 51 18225
= 4401 212
= 4400 1
+ 1 849
+ 51 18229
= 4405 212
= 4404 1
+ 51 3800
= 4409 212
spec 15 1 414
spec 14 51 18235
refl 18233
law 18237
subst 18234 3800 212 18236 18238
spec 6009 51 6011
subst 18232 18233 2030 18239 18240
refl 18230
law 18242
subst 18231 18229 2030 18241 18243
spec 6009 849 6011
subst 18228 18230 18094 18244 18245
refl 18226
law 18247
subst 18227 18225 18094 18246 18248
spec 6009 1914 6011
subst 18224 18226 18095 18249 18250
refl 18221
law 18252
subst 18223 18220 18095 18251 18253
spec 6009 2903 6011
subst 18219 18221 18096 18254 18255
refl 18215
law 18257
subst 18218 18214 18096 18256 18258
spec 6009 2904 6011
subst 18213 18215 18097 18259 18260
refl 18209
law 18262
subst 18212 18208 18097 18261 18263
spec 6009 5188 6011
subst 18207 18209 18098 18264 18265
refl 18203
law 18267
subst 18206 18202 18098 18266 18268
spec 6009 5189 6011
subst 18201 18203 18099 18269 18270
refl 18197
law 18272
subst 18200 18196 18099 18271 18273
spec 6009 17184 6011
subst 18195 18197 18100 18274 18275
refl 18191
law 18277
subst 18194 18190 18100 18276 18278
+ 846 1
+ 5 8
= 18280 18281
spec 22 1 7228
spec 18282 17185 18283
subst 18093 18191 18101 18279 18284
subst 18093 18101 17998 18189 18285
refl 18089
law 18287
subst 18092 18088 17998 18286 18288
+ 4034 1
+ 5 18280
= 18290 18291
spec 22 953 7228
spec 18292 17185 18293
subst 17989 18089 17999 18289 18294
subst 17989 17999 17887 18087 18295
refl 17985
law 18297
subst 17988 17984 17887 18296 18298
+ 4943 1
+ 5 18290
= 18300 18301
spec 22 13020 7228
spec 18302 17185 18303
subst 17878 17985 17888 18299 18304
subst 17878 17888 17772 17983 18305
refl 17874
law 18307
subst 17877 17873 17772 18306 18308
+ 4944 1
+ 5 18300
= 18310 18311
spec 22 13021 7228
spec 18312 17185 18313
subst 17763 17874 17773 18309 18314
subst 17763 17773 17657 17872 18315
refl 17759
law 18317
subst 17762 17758 17657 18316 18318
+ 4945 1
+ 5 18310
= 18320 18321
spec 22 13022 7228
spec 18322 17185 18323
subst 17648 17759 17658 18319 18324
subst 17648 17658 17542 17757 18325
refl 17644
law 18327
subst 17647 17643 17542 18326 18328
+ 4946 1
+ 5 18320
= 18330 18331
spec 22 13023 7228
spec 18332 17185 18333
subst 17533 17644 17543 18329 18334
subst 17533 17543 17427 17642 18335
refl 17529
law 18337
subst 17532 17528 17427 18336 18338
+ 13038 1
+ 5 18330
= 18340 18341
spec 22 13024 7228
spec 18342 17185 18343
subst 17418 17529 17428 18339 18344
subst 17418 17428 17312 17527 18345
refl 17414
law 18347
subst 17417 17413 17312 18346 18348
+ 13039 1
+ 5 18340
= 18350 18351
spec 22 13025 7228
spec 18352 17185 18353
subst 17303 17414 17313 18349 18354
subst 17303 17313 17197 17412 18355
refl 17299
law 18357
subst 17302 17298 17197 18356 18358
+ 13040 1
+ 5 18350
= 18360 18361
spec 22 13026 7228
spec 18362 17185 18363
subst 17188 17299 17198 18359 18364
subst 17188 17198 13036 17297 18365
+ 13027 5704
+ 13040 5704
= 18368 18360
= 5704 1
+ 17184 51
= 18371 1
+ 5189 51
+ 51 18373
= 18374 212
= 18373 1
+ 51 5281
= 18377 212
refl 18377
law 18379
subst 18378 5281 5189 5306 18380
+ 5189 1
+ 51 5301
= 18382 18383
spec 1352 5188 1353
spec 18384 51 18385
subst 18376 18377 17184 18381 18386
refl 18374
law 18388
subst 18375 18373 17184 18387 18389
+ 17184 1
+ 51 18382
= 18391 18392
spec 1352 5189 1353
spec 18393 51 18394
subst 18372 18374 17185 18390 18395
s 17184
= 1 18371
+ 17184 0
s 18399
= 18400 178
add0 17184
law 18402
refl 18400
law 18404
subst 18401 18399 17184 18403 18405
addS 17184 0
law 18407
subst 18372 18400 18397 18406 18408
refl 18371
law 18410
subst 18398 18371 18397 18409 18411
= 5704 178
= 5703 1
s 5189
= 1 18373
+ 5189 0
s 18417
= 18418 178
add0 5189
law 18420
refl 18418
law 18422
subst 18419 18417 5189 18421 18423
addS 5189 0
law 18425
subst 18376 18418 18415 18424 18426
refl 18373
law 18428
subst 18416 18373 18415 18427 18429
= 5703 178
refl 5703
law 18432
subst 18431 4004 5189 5351 18433
subst 18414 18415 18373 18430 18434
subst 18414 18373 17184 18387 18435
refl 5704
law 18437
subst 18413 5703 17184 18436 18438
subst 18370 18397 18371 18412 18439
subst 18370 18371 17185 18396 18440
refl 18367
law 18442
subst 18369 5704 17185 18441 18443
+ 1 5704
= 5729 18445
= 5728 1
+ 51 17185
* 18448 1
* 18448 5
= 18450 1
* 17185 1
+ 55 18452
* 17185 5
+ 908 18454
= 18455 1
+ 1 18452
+ 5 18454
= 18458 8
= 18454 1
* 17184 1
+ 55 18461
* 17184 5
+ 908 18463
= 18464 1
+ 1 18461
+ 5 18463
= 18467 8
= 18463 1
+ 55 5273
+ 908 5190
= 18471 1
+ 1 5273
+ 5 5190
= 18474 8
= 5190 1
= 5194 1
+ 1 5258
= 5198 8
= 5193 1
= 5203 1
+ 1 5243
= 5207 8
= 5202 1
= 5212 1
+ 1 3220
= 5215 8
= 5211 1
= 5219 1
+ 1 1992
= 5221 8
= 4448 1
= 4450 1
+ 1 926
= 4452 8
refl 18494
law 18496
subst 18495 926 953 1000 18497
+ 1 905
= 4450 18499
refl 1993
law 18501
subst 18500 55 1 989 18502
subst 18493 18494 13020 18498 18503
spec 1994 1 1995
subst 18492 1993 13020 18504 18505
refl 18490
law 18507
subst 18491 1992 13020 18506 18508
+ 1 4448
= 5219 18510
refl 3221
law 18512
subst 18511 55 1 989 18513
subst 18489 18490 13021 18509 18514
spec 3222 1 3223
subst 18488 3221 13021 18515 18516
refl 18486
law 18518
subst 18487 3220 13021 18517 18519
+ 1 5211
= 5212 18521
refl 5244
law 18523
subst 18522 55 1 989 18524
subst 18485 18486 13022 18520 18525
spec 5245 1 5246
subst 18484 5244 13022 18526 18527
refl 18482
law 18529
subst 18483 5243 13022 18528 18530
+ 1 5202
= 5203 18532
refl 5259
law 18534
subst 18533 55 1 989 18535
subst 18481 18482 13023 18531 18536
spec 5260 1 5261
subst 18480 5259 13023 18537 18538
refl 18478
law 18540
subst 18479 5258 13023 18539 18541
+ 1 5193
= 5194 18543
refl 5274
law 18545
subst 18544 55 1 989 18546
subst 18477 18478 13024 18542 18547
spec 5275 1 5276
subst 18476 5274 13024 18548 18549
refl 18473
law 18551
subst 18475 5273 13024 18550 18552
+ 1 5190
= 18471 18554
refl 18470
law 18556
subst 18555 55 1 989 18557
subst 18472 18473 13025 18553 18558
= 18461 18470
spec 933 5189 934
spec 18560 1 18561
subst 18469 18470 13025 18559 18562
refl 18466
law 18564
subst 18468 18461 13025 18563 18565
+ 1 18463
= 18464 18567
refl 18462
law 18569
subst 18568 55 1 989 18570
subst 18465 18466 13026 18566 18571
= 18452 18462
spec 933 17184 934
spec 18573 1 18574
subst 18460 18462 13026 18572 18575
refl 18457
law 18577
subst 18459 18452 13026 18576 18578
+ 1 18454
= 18455 18580
refl 18453
law 18582
subst 18581 55 1 989 18583
subst 18456 18457 13027 18579 18584
= 18449 18453
spec 933 17185 934
spec 18586 1 18587
subst 18451 18453 13027 18585 18588
= 5728 64
= 5705 1
+ 17185 51
= 18592 1
+ 51 18371
= 18594 212
refl 18594
law 18596
subst 18595 18371 17185 18396 18597
+ 17185 1
+ 51 18391
= 18599 18600
spec 1352 17184 1353
spec 18601 51 18602
subst 18593 18594 18448 18598 18603
s 17185
= 1 18592
+ 17185 0
s 18607
= 18608 178
add0 17185
law 18610
refl 18608
law 18612
subst 18609 18607 17185 18611 18613
addS 17185 0
law 18615
subst 18593 18608 18605 18614 18616
refl 18592
law 18618
subst 18606 18592 18605 18617 18619
= 5705 178
refl 5705
law 18622
subst 18621 5704 17185 18441 18623
subst 18591 18605 18592 18620 18624
subst 18591 18592 18448 18604 18625
refl 5706
law 18627
subst 18590 5705 18448 18626 18628
subst 18447 18449 13027 18589 18629
refl 5707
law 18631
subst 18446 5706 13027 18630 18632
subst 17183 18367 17186 18444 18633
subst 17183 17186 13036 18366 18634
refl 17180
law 18636
subst 17182 5707 13036 18635 18637
+ 1 5729
= 5730 18639
= 5727 1
+ 5733 5733
+ 5733 18642
+ 1 18643
+ 1 18644
+ 1 18645
+ 9935 18646
+ 9975 4023
= 18648 1
+ 5733 9934
+ 5733 18650
+ 5733 18651
+ 1 18652
+ 1 18653
+ 1 18654
+ 5734 18655
+ 4001 9974
+ 4001 18657
+ 4001 18658
+ 5 18659
+ 5 18660
+ 5 18661
+ 5848 18662
= 18663 1
+ 5734 18654
+ 1 18665
+ 5848 18661
+ 5 18667
= 18668 8
= 18667 1
+ 5734 18653
+ 1 18671
+ 5848 18660
+ 5 18673
= 18674 8
= 18673 1
+ 5734 18652
+ 1 18677
+ 5848 18659
+ 5 18679
= 18680 8
= 18679 1
+ 5734 18651
+ 5733 18683
+ 5848 18658
+ 4001 18685
= 18686 6388
= 18685 1
+ 5734 18650
+ 5733 18689
+ 5848 18657
+ 4001 18691
= 18692 6388
+ 5848 6388
+ 4001 6407
= 18694 18695
spec 14298 5733 14299
spec 18696 9934 18697
refl 18690
law 18699
subst 18693 18689 9936 18698 18700
spec 18696 18650 18697
subst 18688 18690 9937 18701 18702
refl 18684
law 18704
subst 18687 18683 9937 18703 18705
spec 18696 18651 18697
subst 18682 18684 9938 18706 18707
refl 18678
law 18709
subst 18681 18677 9938 18708 18710
spec 14294 18652 14300
subst 18676 18678 9939 18711 18712
refl 18672
law 18714
subst 18675 18671 9939 18713 18715
spec 14294 18653 14300
subst 18670 18672 9940 18716 18717
refl 18666
law 18719
subst 18669 18665 9940 18718 18720
spec 14294 18654 14300
subst 18664 18666 9941 18721 18722
+ 9934 18646
+ 5734 18724
+ 9974 4023
+ 5848 18726
= 18727 6407
= 18726 1
+ 5733 9933
+ 5733 18730
+ 5733 18731
+ 1 18732
+ 1 18733
+ 1 18734
+ 5734 18735
+ 4001 9973
+ 4001 18737
+ 4001 18738
+ 5 18739
+ 5 18740
+ 5 18741
+ 5848 18742
= 18743 1
+ 5734 18734
+ 1 18745
+ 5848 18741
+ 5 18747
= 18748 8
= 18747 1
+ 5734 18733
+ 1 18751
+ 5848 18740
+ 5 18753
= 18754 8
= 18753 1
+ 5734 18732
+ 1 18757
+ 5848 18739
+ 5 18759
= 18760 8
= 18759 1
+ 5734 18731
+ 5733 18763
+ 5848 18738
+ 4001 18765
= 18766 6388
= 18765 1
+ 5734 18730
+ 5733 18769
+ 5848 18737
+ 4001 18771
= 18772 6388
spec 18696 9933 18697
refl 18770
law 18775
subst 18773 18769 18650 18774 18776
spec 18696 18730 18697
subst 18768 18770 18651 18777 18778
refl 18764
law 18780
subst 18767 18763 18651 18779 18781
spec 18696 18731 18697
subst 18762 18764 18652 18782 18783
refl 18758
law 18785
subst 18761 18757 18652 18784 18786
spec 14294 18732 14300
subst 18756 18758 18653 18787 18788
refl 18752
law 18790
subst 18755 18751 18653 18789 18791
spec 14294 18733 14300
subst 18750 18752 18654 18792 18793
refl 18746
law 18795
subst 18749 18745 18654 18794 18796
spec 14294 18734 14300
subst 18744 18746 18655 18797 18798
+ 9933 18646
+ 5734 18800
+ 9973 4023
+ 5848 18802
= 18803 6407
= 18802 1
+ 5733 9932
+ 5733 18806
+ 5733 18807
+ 1 18808
+ 1 18809
+ 1 18810
+ 5734 18811
+ 4001 9972
+ 4001 18813
+ 4001 18814
+ 5 18815
+ 5 18816
+ 5 18817
+ 5848 18818
= 18819 1
+ 5734 18810
+ 1 18821
+ 5848 18817
+ 5 18823
= 18824 8
= 18823 1
+ 5734 18809
+ 1 18827
+ 5848 18816
+ 5 18829
= 18830 8
= 18829 1
+ 5734 18808
+ 1 18833
+ 5848 18815
+ 5 18835
= 18836 8
= 18835 1
+ 5734 18807
+ 5733 18839
+ 5848 18814
+ 4001 18841
= 18842 6388
= 18841 1
+ 5734 18806
+ 5733 18845
+ 5848 18813
+ 4001 18847
= 18848 6388
spec 18696 9932 18697
refl 18846
law 18851
subst 18849 18845 18730 18850 18852
spec 18696 18806 18697
subst 18844 18846 18731 18853 18854
refl 18840
law 18856
subst 18843 18839 18731 18855 18857
spec 18696 18807 18697
subst 18838 18840 18732 18858 18859
refl 18834
law 18861
subst 18837 18833 18732 18860 18862
spec 14294 18808 14300
subst 18832 18834 18733 18863 18864
refl 18828
law 18866
subst 18831 18827 18733 18865 18867
spec 14294 18809 14300
subst 18826 18828 18734 18868 18869
refl 18822
law 18871
subst 18825 18821 18734 18870 18872
spec 14294 18810 14300
subst 18820 18822 18735 18873 18874
+ 9932 18646
+ 5734 18876
+ 9972 4023
+ 5848 18878
= 18879 6407
= 18878 1
+ 5733 9931
+ 5733 18882
+ 5733 18883
+ 1 18884
+ 1 18885
+ 1 18886
+ 5734 18887
+ 4001 9971
+ 4001 18889
+ 4001 18890
+ 5 18891
+ 5 18892
+ 5 18893
+ 5848 18894
= 18895 1
+ 5734 18886
+ 1 18897
+ 5848 18893
+ 5 18899
= 18900 8
= 18899 1
+ 5734 18885
+ 1 18903
+ 5848 18892
+ 5 18905
= 18906 8
= 18905 1
+ 5734 18884
+ 1 18909
+ 5848 18891
+ 5 18911
= 18912 8
= 18911 1
+ 5734 18883
+ 5733 18915
+ 5848 18890
+ 4001 18917
= 18918 6388
= 18917 1
+ 5734 18882
+ 5733 18921
+ 5848 18889
+ 4001 18923
= 18924 6388
spec 18696 9931 18697
refl 18922
law 18927
subst 18925 18921 18806 18926 18928
spec 18696 18882 18697
subst 18920 18922 18807 18929 18930
refl 18916
law 18932
subst 18919 18915 18807 18931 18933
spec 18696 18883 18697
subst 18914 18916 18808 18934 18935
refl 18910
law 18937
subst 18913 18909 18808 18936 18938
spec 14294 18884 14300
subst 18908 18910 18809 18939 18940
refl 18904
law 18942
subst 18907 18903 18809 18941 18943
spec 14294 18885 14300
subst 18902 18904 18810 18944 18945
refl 18898
law 18947
subst 18901 18897 18810 18946 18948
spec 14294 18886 14300
subst 18896 18898 18811 18949 18950
+ 9931 18646
+ 5734 18952
+ 9971 4023
+ 5848 18954
= 18955 6407
= 18954 1
+ 5733 9930
+ 5733 18958
+ 5733 18959
+ 1 18960
+ 1 18961
+ 1 18962
+ 5734 18963
+ 4001 9970
+ 4001 18965
+ 4001 18966
+ 5 18967
+ 5 18968
+ 5 18969
+ 5848 18970
= 18971 1
+ 5734 18962
+ 1 18973
+ 5848 18969
+ 5 18975
= 18976 8
= 18975 1
+ 5734 18961
+ 1 18979
+ 5848 18968
+ 5 18981
= 18982 8
= 18981 1
+ 5734 18960
+ 1 18985
+ 5848 18967
+ 5 18987
= 18988 8
= 18987 1
+ 5734 18959
+ 5733 18991
+ 5848 18966
+ 4001 18993
= 18994 6388
= 18993 1
+ 5734 18958
+ 5733 18997
+ 5848 18965
+ 4001 18999
= 19000 6388
spec 18696 9930 18697
refl 18998
law 19003
subst 19001 18997 18882 19002 19004
spec 18696 18958 18697
subst 18996 18998 18883 19005 19006
refl 18992
law 19008
subst 18995 18991 18883 19007 19009
spec 18696 18959 18697
subst 18990 18992 18884 19010 19011
refl 18986
law 19013
subst 18989 18985 18884 19012 19014
spec 14294 18960 14300
subst 18984 18986 18885 19015 19016
refl 18980
law 19018
subst 18983 18979 18885 19017 19019
spec 14294 18961 14300
subst 18978 18980 18886 19020 19021
refl 18974
law 19023
subst 18977 18973 18886 19022 19024
spec 14294 18962 14300
subst 18972 18974 18887 19025 19026
+ 9930 18646
+ 5734 19028
+ 9970 4023
+ 5848 19030
= 19031 6407
= 19030 1
+ 5733 9929
+ 5733 19034
+ 5733 19035
+ 1 19036
+ 1 19037
+ 1 19038
+ 5734 19039
+ 4001 9969
+ 4001 19041
+ 4001 19042
+ 5 19043
+ 5 19044
+ 5 19045
+ 5848 19046
= 19047 1
+ 5734 19038
+ 1 19049
+ 5848 19045
+ 5 19051
= 19052 8
= 19051 1
+ 5734 19037
+ 1 19055
+ 5848 19044
+ 5 19057
= 19058 8
= 19057 1
+ 5734 19036
+ 1 19061
+ 5848 19043
+ 5 19063
= 19064 8
= 19063 1
+ 5734 19035
+ 5733 19067
+ 5848 19042
+ 4001 19069
= 19070 6388
= 19069 1
+ 5734 19034
+ 5733 19073
+ 5848 19041
+ 4001 19075
= 19076 6388
spec 18696 9929 18697
refl 19074
law 19079
subst 19077 19073 18958 19078 19080
spec 18696 19034 18697
subst 19072 19074 18959 19081 19082
refl 19068
law 19084
subst 19071 19067 18959 19083 19085
spec 18696 19035 18697
subst 19066 19068 18960 19086 19087
refl 19062
law 19089
subst 19065 19061 18960 19088 19090
spec 14294 19036 14300
subst 19060 19062 18961 19091 19092
refl 19056
law 19094
subst 19059 19055 18961 19093 19095
spec 14294 19037 14300
subst 19054 19056 18962 19096 19097
refl 19050
law 19099
subst 19053 19049 18962 19098 19100
spec 14294 19038 14300
subst 19048 19050 18963 19101 19102
+ 9929 18646
+ 5734 19104
+ 9969 4023
+ 5848 19106
= 19107 6407
= 19106 1
+ 5733 9928
+ 5733 19110
+ 5733 19111
+ 1 19112
+ 1 19113
+ 1 19114
+ 121 19115
+ 4001 9968
+ 4001 19117
+ 4001 19118
+ 5 19119
+ 5 19120
+ 5 19121
+ 228 19122
= 19123 1
+ 121 19114
+ 1 19125
+ 228 19121
+ 5 19127
= 19128 8
= 19127 1
+ 121 19113
+ 1 19131
+ 228 19120
+ 5 19133
= 19134 8
= 19133 1
+ 121 19112
+ 1 19137
+ 228 19119
+ 5 19139
= 19140 8
= 19139 1
+ 121 19111
+ 5733 19143
+ 228 19118
+ 4001 19145
= 19146 6388
= 19145 1
+ 121 19110
+ 5733 19149
+ 228 19117
+ 4001 19151
= 19152 6388
spec 6473 9928 6474
refl 19150
law 19155
subst 19153 19149 19034 19154 19156
spec 6473 19110 6474
subst 19148 19150 19035 19157 19158
refl 19144
law 19160
subst 19147 19143 19035 19159 19161
spec 6473 19111 6474
subst 19142 19144 19036 19162 19163
refl 19138
law 19165
subst 19141 19137 19036 19164 19166
spec 6492 19112 6493
subst 19136 19138 19037 19167 19168
refl 19132
law 19170
subst 19135 19131 19037 19169 19171
spec 6492 19113 6493
subst 19130 19132 19038 19172 19173
refl 19126
law 19175
subst 19129 19125 19038 19174 19176
spec 6492 19114 6493
subst 19124 19126 19039 19177 19178
+ 9928 18646
+ 121 19180
+ 9968 4023
+ 228 19182
= 19183 605
= 19182 1
+ 5733 9927
+ 5733 19186
+ 5733 19187
+ 1 19188
+ 1 19189
+ 1 19190
+ 121 19191
+ 4001 9967
+ 4001 19193
+ 4001 19194
+ 5 19195
+ 5 19196
+ 5 19197
+ 228 19198
= 19199 1
+ 121 19190
+ 1 19201
+ 228 19197
+ 5 19203
= 19204 8
= 19203 1
+ 121 19189
+ 1 19207
+ 228 19196
+ 5 19209
= 19210 8
= 19209 1
+ 121 19188
+ 1 19213
+ 228 19195
+ 5 19215
= 19216 8
= 19215 1
+ 121 19187
+ 5733 19219
+ 228 19194
+ 4001 19221
= 19222 6388
= 19221 1
+ 121 19186
+ 5733 19225
+ 228 19193
+ 4001 19227
= 19228 6388
spec 6473 9927 6474
refl 19226
law 19231
subst 19229 19225 19110 19230 19232
spec 6473 19186 6474
subst 19224 19226 19111 19233 19234
refl 19220
law 19236
subst 19223 19219 19111 19235 19237
spec 6473 19187 6474
subst 19218 19220 19112 19238 19239
refl 19214
law 19241
subst 19217 19213 19112 19240 19242
spec 6492 19188 6493
subst 19212 19214 19113 19243 19244
refl 19208
law 19246
subst 19211 19207 19113 19245 19247
spec 6492 19189 6493
subst 19206 19208 19114 19248 19249
refl 19202
law 19251
subst 19205 19201 19114 19250 19252
spec 6492 19190 6493
subst 19200 19202 19115 19253 19254
+ 9927 18646
+ 121 19256
+ 9967 4023
+ 228 19258
= 19259 605
= 19258 1
+ 5733 5792
+ 5733 19262
+ 5733 19263
+ 1 19264
+ 1 19265
+ 1 19266
+ 121 19267
+ 4001 5808
+ 4001 19269
+ 4001 19270
+ 5 19271
+ 5 19272
+ 5 19273
+ 228 19274
= 19275 1
+ 121 19266
+ 1 19277
+ 228 19273
+ 5 19279
= 19280 8
= 19279 1
+ 121 19265
+ 1 19283
+ 228 19272
+ 5 19285
= 19286 8
= 19285 1
+ 121 19264
+ 1 19289
+ 228 19271
+ 5 19291
= 19292 8
= 19291 1
+ 121 19263
+ 5733 19295
+ 228 19270
+ 4001 19297
= 19298 6388
= 19297 1
+ 121 19262
+ 5733 19301
+ 228 19269
+ 4001 19303
= 19304 6388
spec 6473 5792 6474
refl 19302
law 19307
subst 19305 19301 19186 19306 19308
spec 6473 19262 6474
subst 19300 19302 19187 19309 19310
refl 19296
law 19312
subst 19299 19295 19187 19311 19313
spec 6473 19263 6474
subst 19294 19296 19188 19314 19315
refl 19290
law 19317
subst 19293 19289 19188 19316 19318
spec 6492 19264 6493
subst 19288 19290 19189 19319 19320
refl 19284
law 19322
subst 19287 19283 19189 19321 19323
spec 6492 19265 6493
subst 19282 19284 19190 19324 19325
refl 19278
law 19327
subst 19281 19277 19190 19326 19328
spec 6492 19266 6493
subst 19276 19278 19191 19329 19330
+ 5792 18646
+ 121 19332
+ 5808 4023
+ 228 19334
= 19335 605
= 19334 1
+ 5733 5791
+ 5733 19338
+ 5733 19339
+ 1 19340
+ 1 19341
+ 1 19342
+ 121 19343
+ 4001 5807
+ 4001 19345
+ 4001 19346
+ 5 19347
+ 5 19348
+ 5 19349
+ 228 19350
= 19351 1
+ 121 19342
+ 1 19353
+ 228 19349
+ 5 19355
= 19356 8
= 19355 1
+ 121 19341
+ 1 19359
+ 228 19348
+ 5 19361
= 19362 8
= 19361 1
+ 121 19340
+ 1 19365
+ 228 19347
+ 5 19367
= 19368 8
= 19367 1
+ 121 19339
+ 5733 19371
+ 228 19346
+ 4001 19373
= 19374 6388
= 19373 1
+ 121 19338
+ 5733 19377
+ 228 19345
+ 4001 19379
= 19380 6388
spec 6473 5791 6474
refl 19378
law 19383
subst 19381 19377 19262 19382 19384
spec 6473 19338 6474
subst 19376 19378 19263 19385 19386
refl 19372
law 19388
subst 19375 19371 19263 19387 19389
spec 6473 19339 6474
subst 19370 19372 19264 19390 19391
refl 19366
law 19393
subst 19369 19365 19264 19392 19394
spec 6492 19340 6493
subst 19364 19366 19265 19395 19396
refl 19360
law 19398
subst 19363 19359 19265 19397 19399
spec 6492 19341 6493
subst 19358 19360 19266 19400 19401
refl 19354
law 19403
subst 19357 19353 19266 19402 19404
spec 6492 19342 6493
subst 19352 19354 19267 19405 19406
+ 5791 18646
+ 121 19408
+ 5807 4023
+ 228 19410
= 19411 605
= 19410 1
+ 5733 121
+ 5733 19414
+ 5733 19415
+ 1 19416
+ 1 19417
+ 1 19418
+ 121 19419
+ 4001 228
+ 4001 19421
+ 4001 19422
+ 5 19423
+ 5 19424
+ 5 19425
+ 228 19426
= 19427 1
+ 121 19418
+ 1 19429
+ 228 19425
+ 5 19431
= 19432 8
= 19431 1
+ 121 19417
+ 1 19435
+ 228 19424
+ 5 19437
= 19438 8
= 19437 1
+ 121 19416
+ 1 19441
+ 228 19423
+ 5 19443
= 19444 8
= 19443 1
+ 121 19415
+ 5733 19447
+ 228 19422
+ 4001 19449
= 19450 6388
= 19449 1
+ 121 19414
+ 5733 19453
+ 228 19421
+ 4001 19455
= 19456 6388
spec 6473 121 6474
refl 19454
law 19459
subst 19457 19453 19338 19458 19460
spec 6473 19414 6474
subst 19452 19454 19339 19461 19462
refl 19448
law 19464
subst 19451 19447 19339 19463 19465
spec 6473 19415 6474
subst 19446 19448 19340 19466 19467
refl 19442
law 19469
subst 19445 19441 19340 19468 19470
spec 6492 19416 6493
subst 19440 19442 19341 19471 19472
refl 19436
law 19474
subst 19439 19435 19341 19473 19475
spec 6492 19417 6493
subst 19434 19436 19342 19476 19477
refl 19430
law 19479
subst 19433 19429 19342 19478 19480
spec 6492 19418 6493
subst 19428 19430 19343 19481 19482
+ 121 18646
+ 121 19484
+ 228 4023
+ 228 19486
= 19487 605
= 19486 1
+ 121 18645
+ 1 19490
+ 228 4022
+ 5 19492
= 19493 8
= 19492 1
+ 121 18644
+ 1 19496
+ 228 4021
+ 5 19498
= 19499 8
= 19498 1
+ 121 18643
+ 1 19502
+ 228 4020
+ 5 19504
= 19505 8
= 19504 1
+ 121 18642
+ 5733 19508
+ 228 4019
+ 4001 19510
= 19511 6388
= 19510 1
+ 121 5733
+ 5733 19514
+ 228 4001
+ 4001 19516
= 19517 6388
spec 9535 5733 9536
refl 19515
law 19520
subst 19518 19514 19414 19519 19521
spec 6473 5733 6474
subst 19513 19515 19415 19522 19523
refl 19509
law 19525
subst 19512 19508 19415 19524 19526
spec 6473 18642 6474
subst 19507 19509 19416 19527 19528
refl 19503
law 19530
subst 19506 19502 19416 19529 19531
spec 6492 18643 6493
subst 19501 19503 19417 19532 19533
refl 19497
law 19535
subst 19500 19496 19417 19534 19536
spec 6492 18644 6493
subst 19495 19497 19418 19537 19538
refl 19491
law 19540
subst 19494 19490 19418 19539 19541
spec 6492 18645 6493
subst 19489 19491 19419 19542 19543
refl 19485
law 19545
subst 19488 19484 19419 19544 19546
spec 7202 18646 7208
subst 19413 19485 19420 19547 19548
subst 19413 19420 19343 19483 19549
refl 19409
law 19551
subst 19412 19408 19343 19550 19552
spec 7217 18646 7218
subst 19337 19409 19344 19553 19554
subst 19337 19344 19267 19407 19555
refl 19333
law 19557
subst 19336 19332 19267 19556 19558
spec 17035 18646 17036
subst 19261 19333 19268 19559 19560
subst 19261 19268 19191 19331 19561
refl 19257
law 19563
subst 19260 19256 19191 19562 19564
spec 17045 18646 17046
subst 19185 19257 19192 19565 19566
subst 19185 19192 19115 19255 19567
refl 19181
law 19569
subst 19184 19180 19115 19568 19570
spec 17055 18646 17056
subst 19109 19181 19116 19571 19572
subst 19109 19116 19039 19179 19573
refl 19105
law 19575
subst 19108 19104 19039 19574 19576
spec 17065 18646 17066
subst 19033 19105 19040 19577 19578
subst 19033 19040 18963 19103 19579
refl 19029
law 19581
subst 19032 19028 18963 19580 19582
spec 17075 18646 17076
subst 18957 19029 18964 19583 19584
subst 18957 18964 18887 19027 19585
refl 18953
law 19587
subst 18956 18952 18887 19586 19588
spec 17085 18646 17086
subst 18881 18953 18888 19589 19590
subst 18881 18888 18811 18951 19591
refl 18877
law 19593
subst 18880 18876 18811 19592 19594
spec 17095 18646 17096
subst 18805 18877 18812 19595 19596
subst 18805 18812 18735 18875 19597
refl 18801
law 19599
subst 18804 18800 18735 19598 19600
spec 17105 18646 17106
subst 18729 18801 18736 19601 19602
subst 18729 18736 18655 18799 19603
refl 18725
law 19605
subst 18728 18724 18655 19604 19606
spec 17115 18646 17116
subst 18649 18725 18656 19607 19608
subst 18649 18656 9941 18723 19609
+ 9935 5701
+ 9975 5726
= 19612 17113
= 5726 1
+ 1 5733
* 1914 19615
* 1914 5035
= 19617 1
+ 1 18642
+ 1 19619
+ 19615 19620
+ 5035 4954
= 19622 1
+ 5733 19620
+ 1 19624
= 4988 8
= 4987 1
+ 5733 19619
+ 1 19628
= 4992 8
spec 13547 18642 13552
refl 19629
law 19632
subst 19630 19628 18644 19631 19633
spec 13547 19619 13552
subst 19627 19629 18645 19634 19635
refl 19625
law 19637
subst 19626 19624 18645 19636 19638
+ 5035 1
= 19640 13546
spec 22 5733 7228
spec 19641 19620 19642
subst 19623 19625 18646 19639 19643
* 51 19615
* 849 19615
+ 19645 19646
* 51 5035
* 849 5035
+ 19648 19649
= 19650 1
+ 19615 19646
+ 5035 19649
= 19653 19640
= 19649 1
+ 19615 19615
+ 5035 5035
= 19657 1
+ 5733 19615
+ 1 19659
= 5074 8
spec 13547 5733 13552
refl 19660
law 19663
subst 19661 19659 19619 19662 19664
spec 19641 19615 19642
subst 19658 19660 19620 19665 19666
+ 19645 19645
+ 19648 19648
= 19669 1
+ 19615 19645
+ 5035 19648
= 19672 19640
= 19648 1
* 51 5733
+ 55 19675
+ 908 5365
= 19677 1
+ 1 19675
+ 5 5365
= 19680 8
spec 56 5733 414
refl 19679
law 19683
subst 19681 19675 5733 19682 19684
+ 1 5365
= 19677 19686
refl 19676
law 19688
subst 19687 55 1 989 19689
subst 19678 19679 19615 19685 19690
spec 1691 5733 9113
subst 19674 19676 19615 19691 19692
refl 19671
law 19694
subst 19673 19645 19615 19693 19695
+ 1 19648
= 19669 19697
refl 19668
law 19699
subst 19698 19645 19615 19693 19700
subst 19670 19671 19656 19696 19701
spec 928 19615 935
subst 19655 19668 19656 19702 19703
subst 19655 19656 19620 19667 19704
refl 19652
law 19706
subst 19654 19646 19620 19705 19707
+ 1 19649
= 19650 19709
refl 19647
law 19711
subst 19710 19645 19615 19693 19712
subst 19651 19652 19621 19708 19713
spec 1994 19615 1995
subst 19618 19647 19621 19714 19715
subst 19618 19621 18646 19644 19716
* 1914 5700
* 1914 5725
= 19719 1992
= 5725 1
* 1 212
* 5 929
= 19723 1
+ 52 5733
+ 853 4001
+ 1 4001
= 19726 19727
refl 19725
law 19729
subst 19728 52 1 962 19730
spec 974 1 976
subst 19724 19725 19615 19731 19732
= 5725 59
= 6 1
= 1 4408
= 4408 1
+ 1 0
s 19738
= 4484 178
add0 1
law 19741
refl 19739
law 19743
subst 19740 19738 1 19742 19744
addS 1 0
law 19746
subst 19737 19739 178 19745 19747
refl 3800
law 19749
subst 19736 3800 178 19748 19750
subst 19735 3800 212 18236 19751
refl 5700
law 19753
subst 19734 178 212 19752 19754
subst 19721 19722 19615 19733 19755
refl 19718
law 19757
subst 19720 5700 19615 19756 19758
* 1 5725
= 5726 19760
refl 5701
law 19762
subst 19761 203 1914 2056 19763
subst 19614 19718 19616 19759 19764
subst 19614 19616 18646 19717 19765
refl 19611
law 19767
subst 19613 5701 18646 19766 19768
+ 1 5726
= 5727 19770
= 5724 1
+ 5734 121
* 5188 19773
+ 5848 228
* 5188 19775
= 19776 1
+ 5734 9928
+ 5734 19778
+ 5734 19779
+ 5734 19780
+ 5734 19781
+ 19773 19782
+ 5848 9968
+ 5848 19784
+ 5848 19785
+ 5848 19786
+ 5848 19787
+ 19775 19788
= 19789 1
+ 121 19782
+ 5734 19791
+ 228 19788
+ 5848 19793
= 19794 6407
= 19793 1
+ 121 19781
+ 5734 19797
+ 228 19787
+ 5848 19799
= 19800 6407
= 19799 1
+ 121 19780
+ 5734 19803
+ 228 19786
+ 5848 19805
= 19806 6407
= 19805 1
+ 121 19779
+ 5734 19809
+ 228 19785
+ 5848 19811
= 19812 6407
= 19811 1
+ 121 19778
+ 5734 19815
+ 228 19784
+ 5848 19817
= 19818 6407
spec 6435 9928 6441
refl 19816
law 19821
subst 19819 19815 9930 19820 19822
spec 6435 19778 6441
subst 19814 19816 9931 19823 19824
refl 19810
law 19826
subst 19813 19809 9931 19825 19827
spec 6435 19779 6441
subst 19808 19810 9932 19828 19829
refl 19804
law 19831
subst 19807 19803 9932 19830 19832
spec 6435 19780 6441
subst 19802 19804 9933 19833 19834
refl 19798
law 19836
subst 19801 19797 9933 19835 19837
spec 6435 19781 6441
subst 19796 19798 9934 19838 19839
refl 19792
law 19841
subst 19795 19791 9934 19840 19842
+ 19775 1
= 19844 6434
spec 8170 121 8171
spec 19845 19782 19846
subst 19790 19792 9935 19843 19847
* 51 19773
* 2904 19773
+ 19849 19850
* 51 19775
* 2904 19775
+ 19852 19853
= 19854 1
+ 19773 19850
+ 19775 19853
= 19857 19844
= 19853 1
+ 5734 9927
+ 5734 19860
+ 5734 19861
+ 5734 19862
+ 19773 19863
+ 5848 9967
+ 5848 19865
+ 5848 19866
+ 5848 19867
+ 19775 19868
= 19869 1
+ 121 19863
+ 5734 19871
+ 228 19868
+ 5848 19873
= 19874 6407
= 19873 1
+ 121 19862
+ 5734 19877
+ 228 19867
+ 5848 19879
= 19880 6407
= 19879 1
+ 121 19861
+ 5734 19883
+ 228 19866
+ 5848 19885
= 19886 6407
= 19885 1
+ 121 19860
+ 5734 19889
+ 228 19865
+ 5848 19891
= 19892 6407
spec 6435 9927 6441
refl 19890
law 19895
subst 19893 19889 19778 19894 19896
spec 6435 19860 6441
subst 19888 19890 19779 19897 19898
refl 19884
law 19900
subst 19887 19883 19779 19899 19901
spec 6435 19861 6441
subst 19882 19884 19780 19902 19903
refl 19878
law 19905
subst 19881 19877 19780 19904 19906
spec 6435 19862 6441
subst 19876 19878 19781 19907 19908
refl 19872
law 19910
subst 19875 19871 19781 19909 19911
spec 19845 19863 19846
subst 19870 19872 19782 19912 19913
* 2903 19773
+ 19849 19915
* 2903 19775
+ 19852 19917
= 19918 1
+ 19773 19915
+ 19775 19917
= 19921 19844
= 19917 1
+ 5734 5792
+ 5734 19924
+ 5734 19925
+ 19773 19926
+ 5848 5808
+ 5848 19928
+ 5848 19929
+ 19775 19930
= 19931 1
+ 121 19926
+ 5734 19933
+ 228 19930
+ 5848 19935
= 19936 6407
= 19935 1
+ 121 19925
+ 5734 19939
+ 228 19929
+ 5848 19941
= 19942 6407
= 19941 1
+ 121 19924
+ 5734 19945
+ 228 19928
+ 5848 19947
= 19948 6407
spec 6435 5792 6441
refl 19946
law 19951
subst 19949 19945 19860 19950 19952
spec 6435 19924 6441
subst 19944 19946 19861 19953 19954
refl 19940
law 19956
subst 19943 19939 19861 19955 19957
spec 6435 19925 6441
subst 19938 19940 19862 19958 19959
refl 19934
law 19961
subst 19937 19933 19862 19960 19962
spec 19845 19926 19846
subst 19932 19934 19863 19963 19964
* 1914 19773
+ 19849 19966
* 1914 19775
+ 19852 19968
= 19969 1
+ 19773 19966
+ 19775 19968
= 19972 19844
= 19968 1
+ 5734 5791
+ 5734 19975
+ 19773 19976
+ 5848 5807
+ 5848 19978
+ 19775 19979
= 19980 1
+ 121 19976
+ 5734 19982
+ 228 19979
+ 5848 19984
= 19985 6407
= 19984 1
+ 121 19975
+ 5734 19988
+ 228 19978
+ 5848 19990
= 19991 6407
spec 6435 5791 6441
refl 19989
law 19994
subst 19992 19988 19924 19993 19995
spec 6435 19975 6441
subst 19987 19989 19925 19996 19997
refl 19983
law 19999
subst 19986 19982 19925 19998 20000
spec 19845 19976 19846
subst 19981 19983 19926 20001 20002
* 849 19773
+ 19849 20004
* 849 19775
+ 19852 20006
= 20007 1
+ 19773 20004
+ 19775 20006
= 20010 19844
= 20006 1
+ 19773 19773
+ 19775 19775
= 20014 1
+ 121 19773
+ 5734 20016
+ 228 19775
+ 5848 20018
= 20019 6407
spec 6435 121 6441
refl 20017
law 20022
subst 20020 20016 19975 20021 20023
spec 19845 19773 19846
subst 20015 20017 19976 20024 20025
+ 19849 19849
+ 19852 19852
= 20028 1
+ 19773 19849
+ 19775 19852
= 20031 19844
= 19852 1
* 51 5734
+ 20034 9060
* 51 5848
+ 20036 9063
= 20037 1
+ 5734 9060
+ 5848 9063
= 20040 6407
refl 20039
law 20042
subst 20041 9060 121 9077 20043
= 20037 9081
spec 56 5734 414
refl 20035
law 20047
subst 20045 20034 5734 20046 20048
subst 20038 20039 19773 20044 20049
* 51 6407
+ 20036 55
= 20051 20052
spec 1692 5734 1693
spec 20053 121 20054
subst 20033 20035 19773 20050 20055
refl 20030
law 20057
subst 20032 19849 19773 20056 20058
+ 1 19852
= 20028 20060
refl 20027
law 20062
subst 20061 19849 19773 20056 20063
subst 20029 20030 20013 20059 20064
spec 928 19773 935
subst 20012 20027 20013 20065 20066
subst 20012 20013 19976 20026 20067
refl 20009
law 20069
subst 20011 20004 19976 20068 20070
+ 1 20006
= 20007 20072
refl 20005
law 20074
subst 20073 19849 19773 20056 20075
subst 20008 20009 19977 20071 20076
spec 1994 19773 1995
subst 19974 20005 19977 20077 20078
subst 19974 19977 19926 20003 20079
refl 19971
law 20081
subst 19973 19966 19926 20080 20082
+ 1 19968
= 19969 20084
refl 19967
law 20086
subst 20085 19849 19773 20056 20087
subst 19970 19971 19927 20083 20088
spec 3222 19773 3223
subst 19923 19967 19927 20089 20090
subst 19923 19927 19863 19965 20091
refl 19920
law 20093
subst 19922 19915 19863 20092 20094
+ 1 19917
= 19918 20096
refl 19916
law 20098
subst 20097 19849 19773 20056 20099
subst 19919 19920 19864 20095 20100
spec 5245 19773 5246
subst 19859 19916 19864 20101 20102
subst 19859 19864 19782 19914 20103
refl 19856
law 20105
subst 19858 19850 19782 20104 20106
+ 1 19853
= 19854 20108
refl 19851
law 20110
subst 20109 19849 19773 20056 20111
subst 19855 19856 19783 20107 20112
spec 5260 19773 5261
subst 19777 19851 19783 20113 20114
subst 19777 19783 9935 19848 20115
* 5188 5698
* 5188 5723
= 20118 5258
= 5723 1
* 121 212
* 228 929
= 20122 1
+ 121 5734
spec 9535 5734 9536
+ 8321 1538
+ 8324 8574
= 20127 1
+ 121 1538
+ 228 8574
= 20130 605
refl 20129
law 20132
subst 20131 1538 5734 8632 20133
+ 1 8574
= 20127 20135
refl 20126
law 20137
subst 20136 8321 121 8670 20138
subst 20128 20129 20124 20134 20139
spec 8677 1 8678
subst 20123 20126 20124 20140 20141
subst 20123 20124 19773 20125 20142
= 5723 8607
refl 5698
law 20145
subst 20144 178 212 19752 20146
subst 20120 20121 19773 20143 20147
refl 20117
law 20149
subst 20119 5698 19773 20148 20150
* 1 5723
= 5724 20152
refl 5699
law 20154
subst 20153 4003 5188 5346 20155
subst 19772 20117 19774 20151 20156
subst 19772 19774 9935 20116 20157
refl 5702
law 20159
subst 19771 5699 9935 20158 20160
subst 18641 19611 18647 19769 20161
subst 18641 18647 9941 19610 20162
refl 5708
law 20164
subst 18640 5702 9941 20163 20165
subst 13019 17180 13037 18638 20166
subst 13019 13037 9960 17179 20167
refl 13016
law 20169
subst 13018 5708 9960 20168 20170
+ 1 5730
= 5731 20172
= 5680 1
+ 9925 51
+ 9965 51
= 20176 1
+ 9924 51
+ 51 20178
+ 9964 51
+ 51 20180
= 20181 212
= 20180 1
+ 9923 51
+ 51 20184
+ 9963 51
+ 51 20186
= 20187 212
= 20186 1
+ 9922 51
+ 51 20190
+ 9962 51
+ 51 20192
= 20193 212
= 20192 1
+ 5743 51
+ 51 20196
+ 5858 51
+ 51 20198
= 20199 212
= 20198 1
+ 51 5742
+ 121 20202
spec 6546 5742 6547
+ 5742 51
+ 121 20205
+ 5857 51
+ 228 20207
= 20208 605
= 20207 1
+ 51 5741
+ 121 20211
spec 6546 5741 6547
+ 5741 51
+ 121 20214
+ 5856 51
+ 228 20216
= 20217 605
= 20216 1
+ 51 5740
+ 121 20220
spec 6546 5740 6547
+ 5740 51
+ 121 20223
+ 5855 51
+ 228 20225
= 20226 605
= 20225 1
+ 51 5739
+ 121 20229
spec 6546 5739 6547
+ 5739 51
+ 121 20232
+ 5854 51
+ 228 20234
= 20235 605
= 20234 1
+ 51 5738
+ 121 20238
spec 6546 5738 6547
+ 5738 51
+ 121 20241
+ 5853 51
+ 228 20243
= 20244 605
= 20243 1
+ 51 5737
+ 121 20247
spec 6546 5737 6547
+ 5737 51
+ 121 20250
+ 5852 51
+ 228 20252
= 20253 605
= 20252 1
+ 51 5736
+ 121 20256
spec 6546 5736 6547
+ 5736 51
+ 121 20259
+ 5851 51
+ 228 20261
= 20262 605
= 20261 1
+ 51 5735
+ 2494 20265
spec 11948 5735 11949
+ 5735 51
+ 2494 20268
+ 5850 51
+ 5849 20270
= 20271 8604
= 20270 1
+ 51 2494
+ 2494 20274
spec 11948 2494 11949
+ 2494 51
+ 2494 20277
+ 5849 51
+ 5849 20279
= 20280 8604
spec 12693 51 12694
refl 20278
law 20283
subst 20281 20277 20274 20282 20284
spec 12881 51 12887
subst 20273 20278 20275 20285 20286
subst 20273 20275 20265 20276 20287
refl 20269
law 20289
subst 20272 20268 20265 20288 20290
spec 12896 51 12897
subst 20264 20269 20266 20291 20292
subst 20264 20266 20256 20267 20293
refl 20260
law 20295
subst 20263 20259 20256 20294 20296
spec 12906 51 12907
subst 20255 20260 20257 20297 20298
subst 20255 20257 20247 20258 20299
refl 20251
law 20301
subst 20254 20250 20247 20300 20302
spec 12916 51 12917
subst 20246 20251 20248 20303 20304
subst 20246 20248 20238 20249 20305
refl 20242
law 20307
subst 20245 20241 20238 20306 20308
spec 12926 51 12927
subst 20237 20242 20239 20309 20310
subst 20237 20239 20229 20240 20311
refl 20233
law 20313
subst 20236 20232 20229 20312 20314
spec 12936 51 12937
subst 20228 20233 20230 20315 20316
subst 20228 20230 20220 20231 20317
refl 20224
law 20319
subst 20227 20223 20220 20318 20320
spec 12946 51 12947
subst 20219 20224 20221 20321 20322
subst 20219 20221 20211 20222 20323
refl 20215
law 20325
subst 20218 20214 20211 20324 20326
spec 12956 51 12957
subst 20210 20215 20212 20327 20328
subst 20210 20212 20202 20213 20329
refl 20206
law 20331
subst 20209 20205 20202 20330 20332
spec 12966 51 12967
subst 20201 20206 20203 20333 20334
subst 20201 20203 9922 20204 20335
refl 20197
law 20337
subst 20200 20196 9922 20336 20338
spec 12976 51 12977
subst 20195 20197 9923 20339 20340
refl 20191
law 20342
subst 20194 20190 9923 20341 20343
spec 12985 51 12986
subst 20189 20191 9924 20344 20345
refl 20185
law 20347
subst 20188 20184 9924 20346 20348
spec 12994 51 12995
subst 20183 20185 9925 20349 20350
refl 20179
law 20352
subst 20182 20178 9925 20351 20353
spec 13003 51 13004
subst 20177 20179 9926 20354 20355
s 9925
= 1 20176
+ 9925 0
s 20359
+ 9965 0
s 20361
= 20362 178
add0 9925
law 20364
refl 20360
law 20366
subst 20363 20359 9925 20365 20367
addS 9925 0
law 20369
subst 20177 20360 20357 20368 20370
refl 20175
law 20372
subst 20358 20175 20357 20371 20373
= 5680 178
= 496 1
* 9467 9370
* 9472 9375
= 20378 1
+ 9370 5740
+ 9375 5855
= 20381 1
+ 9369 5740
+ 51 20383
+ 9374 5855
+ 51 20385
= 20386 212
= 20385 1
+ 9368 5740
+ 51 20389
+ 9373 5855
+ 51 20391
= 20392 212
= 20391 1
+ 9367 5740
+ 51 20395
+ 9372 5855
+ 51 20397
= 20398 212
= 20397 1
+ 5792 5740
+ 51 20401
+ 5808 5855
+ 51 20403
= 20404 212
= 20403 1
+ 5791 5740
+ 121 20407
+ 5807 5855
+ 228 20409
= 20410 605
spec 7202 5740 7208
refl 20408
law 20413
subst 20411 20407 5742 20412 20414
spec 7217 5740 7218
subst 20406 20408 5743 20415 20416
refl 20402
law 20418
subst 20405 20401 5743 20417 20419
+ 9372 1
+ 51 7215
= 20421 20422
spec 1352 5792 1353
spec 20423 5740 20424
subst 20400 20402 9922 20420 20425
refl 20396
law 20427
subst 20399 20395 9922 20426 20428
+ 9373 1
+ 51 20421
= 20430 20431
spec 1352 9367 1353
spec 20432 5740 20433
subst 20394 20396 9923 20429 20434
refl 20390
law 20436
subst 20393 20389 9923 20435 20437
+ 9374 1
+ 51 20430
= 20439 20440
spec 1352 9368 1353
spec 20441 5740 20442
subst 20388 20390 9924 20438 20443
refl 20384
law 20445
subst 20387 20383 9924 20444 20446
+ 9375 1
+ 51 20439
= 20448 20449
spec 1352 9369 1353
spec 20450 5740 20451
subst 20382 20384 9925 20447 20452
* 51 9370
* 121 9370
+ 20454 20455
* 51 9375
* 228 9375
+ 20457 20458
= 20459 1
+ 9370 20455
+ 9375 20458
= 20462 20448
= 20458 1
* 121 9369
+ 8321 20465
* 228 9374
+ 8324 20467
= 20468 1
+ 121 20465
+ 228 20467
= 20471 605
= 20467 1
* 121 9368
+ 8321 20474
* 228 9373
+ 8324 20476
= 20477 1
+ 121 20474
+ 228 20476
= 20480 605
= 20476 1
* 121 9367
+ 8321 20483
* 228 9372
+ 8324 20485
= 20486 1
+ 121 20483
+ 228 20485
= 20489 605
= 20485 1
+ 8321 8591
+ 8324 8593
= 20493 1
+ 121 8591
+ 228 8593
= 20496 605
refl 20495
law 20498
subst 20497 8591 5736 8623 20499
= 20493 8627
refl 20492
law 20502
subst 20501 8321 121 8670 20503
subst 20494 20495 5737 20500 20504
spec 8677 5792 8678
subst 20491 20492 5737 20505 20506
refl 20488
law 20508
subst 20490 20483 5737 20507 20509
+ 1 20485
= 20486 20511
refl 20484
law 20513
subst 20512 8321 121 8670 20514
subst 20487 20488 5738 20510 20515
spec 8677 9367 8678
subst 20482 20484 5738 20516 20517
refl 20479
law 20519
subst 20481 20474 5738 20518 20520
+ 1 20476
= 20477 20522
refl 20475
law 20524
subst 20523 8321 121 8670 20525
subst 20478 20479 5739 20521 20526
spec 8677 9368 8678
subst 20473 20475 5739 20527 20528
refl 20470
law 20530
subst 20472 20465 5739 20529 20531
+ 1 20467
= 20468 20533
refl 20466
law 20535
subst 20534 8321 121 8670 20536
subst 20469 20470 5740 20532 20537
spec 8677 9369 8678
subst 20464 20466 5740 20538 20539
refl 20461
law 20541
subst 20463 20455 5740 20540 20542
+ 1 20458
= 20459 20544
= 20457 1
* 51 9369
+ 1616 20547
* 51 9374
+ 1616 20549
= 20550 1
+ 51 20547
+ 51 20549
= 20553 212
= 20549 1
* 51 9368
+ 1616 20556
* 51 9373
+ 1616 20558
= 20559 1
+ 51 20556
+ 51 20558
= 20562 212
= 20558 1
* 51 9367
+ 1616 20565
* 51 9372
+ 1616 20567
= 20568 1
+ 51 20565
+ 51 20567
= 20571 212
= 20567 1
+ 1616 9051
+ 1616 9053
= 20575 1
+ 51 9051
+ 51 9053
= 20578 212
refl 20577
law 20580
subst 20579 9051 5792 9103 20581
= 20575 9107
refl 20574
law 20584
subst 20583 1616 51 1713 20585
subst 20576 20577 9367 20582 20586
spec 1720 5792 1721
subst 20573 20574 9367 20587 20588
refl 20570
law 20590
subst 20572 20565 9367 20589 20591
+ 1 20567
= 20568 20593
refl 20566
law 20595
subst 20594 1616 51 1713 20596
subst 20569 20570 9368 20592 20597
spec 1720 9367 1721
subst 20564 20566 9368 20598 20599
refl 20561
law 20601
subst 20563 20556 9368 20600 20602
+ 1 20558
= 20559 20604
refl 20557
law 20606
subst 20605 1616 51 1713 20607
subst 20560 20561 9369 20603 20608
spec 1720 9368 1721
subst 20555 20557 9369 20609 20610
refl 20552
law 20612
subst 20554 20547 9369 20611 20613
+ 1 20549
= 20550 20615
refl 20548
law 20617
subst 20616 1616 51 1713 20618
subst 20551 20552 9370 20614 20619
spec 1720 9369 1721
subst 20546 20548 9370 20620 20621
refl 20456
law 20623
subst 20545 20454 9370 20622 20624
subst 20460 20461 20380 20543 20625
* 9472 1
+ 55 8607
= 20627 20628
spec 933 121 934
spec 20629 9370 20630
subst 20379 20456 20380 20626 20631
subst 20379 20380 9925 20453 20632
* 9467 484
* 9472 495
= 20635 20627
= 495 1
+ 5792 307
+ 5808 307
= 20639 7215
refl 20638
law 20641
subst 20640 307 2903 3166 20642
= 495 3548
= 494 1
* 1914 121
* 1914 228
= 20647 1
* 849 121
+ 9060 20649
* 849 228
+ 9063 20651
= 20652 1
+ 121 20649
+ 228 20651
= 20655 605
= 20651 1
spec 928 121 935
subst 20657 9071 5791 9086 20658
refl 20654
law 20660
subst 20656 20649 5791 20659 20661
+ 1 20651
= 20652 20663
refl 20650
law 20665
subst 20664 9060 121 9077 20666
subst 20653 20654 5792 20662 20667
spec 1994 121 1995
subst 20648 20650 5792 20668 20669
= 494 8629
refl 483
law 20672
subst 20671 203 1914 2056 20673
subst 20645 20646 5792 20670 20674
refl 484
law 20676
subst 20644 483 5792 20675 20677
subst 20637 20638 9411 20643 20678
subst 20637 9411 9370 9564 20679
refl 20634
law 20681
subst 20636 484 9370 20680 20682
* 1 495
= 496 20684
refl 485
law 20686
subst 20685 226 9467 9841 20687
subst 20376 20634 20377 20683 20688
subst 20376 20377 9925 20633 20689
refl 1013
law 20691
subst 20375 485 9925 20690 20692
subst 20174 20357 20175 20374 20693
subst 20174 20175 9926 20356 20694
refl 5709
law 20696
subst 20173 1013 9926 20695 20697
subst 5732 13016 9961 20171 20698
subst 5732 9961 5785 13015 20699
subst 5732 5785 5713 9921 20700
mp 5714 5722 20701
intro 20702
subst 5697 227 106 414 20703
mp 5689 414 20704
intro 20705
gen 20706
mp 342 414 20707
intro 20708
dne 20709
subst 5685 316 202 3603 20710
subst 1010 357 293 5679 20711
subst 950 202 951 1006 20712
subst 844 293 825 944 20713
mp 829 840 20714
intro 20715
intro 20716
intro 20717
gen 20718
gen 20719
gen 20720
gen 20721
mp 366 5678 20722
intro 20723
subst 1011 293 346 414 941
s 543
+ 20726 1
= 20727 5
imp 20728 83
all 20729
imp 20730 83
subst 1019 202 297 414 1003
= 20727 528
imp 20733 83
all 20734
imp 20735 83
s 559
+ 20737 1
= 20738 206
imp 20739 83
all 20740
imp 20741 83
* 5703 1
+ 20743 4004
+ 5702 20744
+ 3597 20745
+ 5711 201
* 5710 20747
= 20746 20748
+ 5717 201
* 5716 20750
= 20727 20751
imp 20752 83
spec 20753 20745 414
* 5703 5
+ 20755 4004
+ 5727 20756
+ 20726 20757
= 20758 1
+ 51 10195
+ 51 20760
+ 51 20761
+ 51 20762
+ 51 20763
+ 51 20764
+ 51 20765
+ 51 20766
+ 51 20767
+ 51 20768
= 1 20751
= 20751 1
* 5790 5800
* 5806 5816
= 20773 1
+ 51 10720
+ 51 20775
+ 51 20776
+ 51 20777
+ 51 20778
+ 5800 20779
+ 51 10736
+ 51 20781
+ 51 20782
+ 51 20783
+ 51 20784
+ 5816 20785
= 20786 1
+ 5799 20779
+ 51 20788
+ 5815 20785
+ 51 20790
= 20791 212
= 20790 1
+ 5798 20779
+ 51 20794
+ 5814 20785
+ 51 20796
= 20797 212
= 20796 1
+ 5797 20779
+ 51 20800
+ 5813 20785
+ 51 20802
= 20803 212
= 20802 1
+ 5796 20779
+ 51 20806
+ 5812 20785
+ 51 20808
= 20809 212
= 20808 1
+ 5795 20779
+ 51 20812
+ 5811 20785
+ 51 20814
= 20815 212
= 20814 1
+ 1 6609
+ 5 6636
= 20819 1
+ 1 6608
+ 51 20821
+ 5 6635
+ 51 20823
= 20824 212
= 20823 1
+ 1 6607
+ 51 20827
+ 5 6634
+ 51 20829
= 20830 212
= 20829 1
+ 1 6606
+ 51 20833
+ 5 6633
+ 51 20835
= 20836 212
= 20835 1
+ 1 6605
+ 51 20839
+ 5 6632
+ 51 20841
= 20842 212
spec 6009 6604 6011
refl 20840
law 20845
subst 20843 20839 20760 20844 20846
spec 6009 6605 6011
subst 20838 20840 20761 20847 20848
refl 20834
law 20850
subst 20837 20833 20761 20849 20851
spec 6009 6606 6011
subst 20832 20834 20762 20852 20853
refl 20828
law 20855
subst 20831 20827 20762 20854 20856
spec 6009 6607 6011
subst 20826 20828 20763 20857 20858
refl 20822
law 20860
subst 20825 20821 20763 20859 20861
spec 6009 6608 6011
subst 20820 20822 20764 20862 20863
+ 5794 20779
+ 1 20865
+ 5810 20785
+ 5 20867
= 20868 8
= 20867 1
+ 51 6603
+ 51 20871
+ 51 20872
+ 51 20873
+ 51 20874
+ 1 20875
+ 51 6630
+ 51 20877
+ 51 20878
+ 51 20879
+ 51 20880
+ 5 20881
= 20882 1
+ 1 20874
+ 51 20884
+ 5 20880
+ 51 20886
= 20887 212
= 20886 1
+ 1 20873
+ 51 20890
+ 5 20879
+ 51 20892
= 20893 212
= 20892 1
+ 1 20872
+ 51 20896
+ 5 20878
+ 51 20898
= 20899 212
= 20898 1
+ 1 20871
+ 51 20902
+ 5 20877
+ 51 20904
= 20905 212
spec 6009 6603 6011
refl 20903
law 20908
subst 20906 20902 6605 20907 20909
spec 6009 20871 6011
subst 20901 20903 6606 20910 20911
refl 20897
law 20913
subst 20900 20896 6606 20912 20914
spec 6009 20872 6011
subst 20895 20897 6607 20915 20916
refl 20891
law 20918
subst 20894 20890 6607 20917 20919
spec 6009 20873 6011
subst 20889 20891 6608 20920 20921
refl 20885
law 20923
subst 20888 20884 6608 20922 20924
spec 6009 20874 6011
subst 20883 20885 6609 20925 20926
+ 5793 20779
+ 1 20928
+ 5809 20785
+ 5 20930
= 20931 8
= 20930 1
+ 51 6602
+ 51 20934
+ 51 20935
+ 51 20936
+ 51 20937
+ 1 20938
+ 51 6629
+ 51 20940
+ 51 20941
+ 51 20942
+ 51 20943
+ 5 20944
= 20945 1
+ 1 20937
+ 51 20947
+ 5 20943
+ 51 20949
= 20950 212
= 20949 1
+ 1 20936
+ 51 20953
+ 5 20942
+ 51 20955
= 20956 212
= 20955 1
+ 1 20935
+ 51 20959
+ 5 20941
+ 51 20961
= 20962 212
= 20961 1
+ 1 20934
+ 51 20965
+ 5 20940
+ 51 20967
= 20968 212
spec 6009 6602 6011
refl 20966
law 20971
subst 20969 20965 20871 20970 20972
spec 6009 20934 6011
subst 20964 20966 20872 20973 20974
refl 20960
law 20976
subst 20963 20959 20872 20975 20977
spec 6009 20935 6011
subst 20958 20960 20873 20978 20979
refl 20954
law 20981
subst 20957 20953 20873 20980 20982
spec 6009 20936 6011
subst 20952 20954 20874 20983 20984
refl 20948
law 20986
subst 20951 20947 20874 20985 20987
spec 6009 20937 6011
subst 20946 20948 20875 20988 20989
+ 5792 20779
+ 1 20991
+ 5808 20785
+ 5 20993
= 20994 8
= 20993 1
+ 51 5837
+ 51 20997
+ 51 20998
+ 51 20999
+ 51 21000
+ 121 21001
+ 51 5878
+ 51 21003
+ 51 21004
+ 51 21005
+ 51 21006
+ 228 21007
= 21008 1
+ 121 21000
+ 51 21010
+ 228 21006
+ 51 21012
= 21013 212
= 21012 1
+ 121 20999
+ 51 21016
+ 228 21005
+ 51 21018
= 21019 212
= 21018 1
+ 121 20998
+ 51 21022
+ 228 21004
+ 51 21024
= 21025 212
= 21024 1
+ 121 20997
+ 51 21028
+ 228 21003
+ 51 21030
= 21031 212
= 21030 1
+ 51 6970
+ 51 6972
= 21035 212
refl 21034
law 21037
subst 21036 6970 6602 7151 21038
spec 6546 5837 6547
subst 21033 21034 20934 21039 21040
refl 21029
law 21042
subst 21032 21028 20934 21041 21043
spec 6546 20997 6547
subst 21027 21029 20935 21044 21045
refl 21023
law 21047
subst 21026 21022 20935 21046 21048
spec 6546 20998 6547
subst 21021 21023 20936 21049 21050
refl 21017
law 21052
subst 21020 21016 20936 21051 21053
spec 6546 20999 6547
subst 21015 21017 20937 21054 21055
refl 21011
law 21057
subst 21014 21010 20937 21056 21058
spec 6546 21000 6547
subst 21009 21011 20938 21059 21060
+ 5791 20779
+ 121 21062
+ 5807 20785
+ 228 21064
= 21065 605
= 21064 1
+ 51 10519
+ 51 21068
+ 51 21069
+ 51 21070
+ 51 21071
+ 121 21072
+ 51 10535
+ 51 21074
+ 51 21075
+ 51 21076
+ 51 21077
+ 228 21078
= 21079 1
+ 121 21071
+ 51 21081
+ 228 21077
+ 51 21083
= 21084 212
= 21083 1
+ 121 21070
+ 51 21087
+ 228 21076
+ 51 21089
= 21090 212
= 21089 1
+ 121 21069
+ 51 21093
+ 228 21075
+ 51 21095
= 21096 212
= 21095 1
+ 121 21068
+ 51 21099
+ 228 21074
+ 51 21101
= 21102 212
= 21101 1
+ 51 10630
+ 51 10632
= 21106 212
refl 21105
law 21108
subst 21107 10630 5837 10643 21109
spec 6546 10519 6547
subst 21104 21105 20997 21110 21111
refl 21100
law 21113
subst 21103 21099 20997 21112 21114
spec 6546 21068 6547
subst 21098 21100 20998 21115 21116
refl 21094
law 21118
subst 21097 21093 20998 21117 21119
spec 6546 21069 6547
subst 21092 21094 20999 21120 21121
refl 21088
law 21123
subst 21091 21087 20999 21122 21124
spec 6546 21070 6547
subst 21086 21088 21000 21125 21126
refl 21082
law 21128
subst 21085 21081 21000 21127 21129
spec 6546 21071 6547
subst 21080 21082 21001 21130 21131
+ 121 20779
+ 121 21133
+ 228 20785
+ 228 21135
= 21136 605
= 21135 1
+ 121 20778
+ 51 21139
+ 228 20784
+ 51 21141
= 21142 212
= 21141 1
+ 121 20777
+ 51 21145
+ 228 20783
+ 51 21147
= 21148 212
= 21147 1
+ 121 20776
+ 51 21151
+ 228 20782
+ 51 21153
= 21154 212
= 21153 1
+ 121 20775
+ 51 21157
+ 228 20781
+ 51 21159
= 21160 212
= 21159 1
+ 51 10831
+ 51 10833
= 21164 212
refl 21163
law 21166
subst 21165 10831 10519 10844 21167
spec 6546 10720 6547
subst 21162 21163 21068 21168 21169
refl 21158
law 21171
subst 21161 21157 21068 21170 21172
spec 6546 20775 6547
subst 21156 21158 21069 21173 21174
refl 21152
law 21176
subst 21155 21151 21069 21175 21177
spec 6546 20776 6547
subst 21150 21152 21070 21178 21179
refl 21146
law 21181
subst 21149 21145 21070 21180 21182
spec 6546 20777 6547
subst 21144 21146 21071 21183 21184
refl 21140
law 21186
subst 21143 21139 21071 21185 21187
spec 6546 20778 6547
subst 21138 21140 21072 21188 21189
refl 21134
law 21191
subst 21137 21133 21072 21190 21192
spec 7202 20779 7208
subst 21067 21134 21073 21193 21194
subst 21067 21073 21001 21132 21195
refl 21063
law 21197
subst 21066 21062 21001 21196 21198
spec 7217 20779 7218
subst 20996 21063 21002 21199 21200
subst 20996 21002 20938 21061 21201
refl 20992
law 21203
subst 20995 20991 20938 21202 21204
spec 7227 20779 7229
subst 20933 20992 20939 21205 21206
subst 20933 20939 20875 20990 21207
refl 20929
law 21209
subst 20932 20928 20875 21208 21210
spec 7238 20779 7239
subst 20870 20929 20876 21211 21212
subst 20870 20876 6609 20927 21213
refl 20866
law 21215
subst 20869 20865 6609 21214 21216
spec 7248 20779 7249
subst 20817 20866 20818 21217 21218
subst 20817 20818 20764 20864 21219
refl 20813
law 21221
subst 20816 20812 20764 21220 21222
spec 7258 20779 7259
subst 20811 20813 20765 21223 21224
refl 20807
law 21226
subst 20810 20806 20765 21225 21227
spec 7267 20779 7268
subst 20805 20807 20766 21228 21229
refl 20801
law 21231
subst 20804 20800 20766 21230 21232
spec 7276 20779 7277
subst 20799 20801 20767 21233 21234
refl 20795
law 21236
subst 20798 20794 20767 21235 21237
spec 7285 20779 7286
subst 20793 20795 20768 21238 21239
refl 20789
law 21241
subst 20792 20788 20768 21240 21242
spec 7294 20779 7295
subst 20787 20789 20769 21243 21244
* 5789 5800
+ 8979 21246
* 5805 5816
+ 8981 21248
= 21249 1
+ 5800 21246
+ 5816 21248
= 21252 7292
= 21248 1
+ 5734 8334
+ 5734 21255
+ 5734 21256
+ 5733 21257
+ 5733 21258
+ 5733 21259
+ 1 21260
+ 1 21261
+ 1 21262
+ 1 21263
+ 1 21264
+ 5800 21265
+ 5848 8338
+ 5848 21267
+ 5848 21268
+ 4001 21269
+ 4001 21270
+ 4001 21271
+ 5 21272
+ 5 21273
+ 5 21274
+ 5 21275
+ 5 21276
+ 5816 21277
= 21278 1
+ 5799 21265
+ 51 21280
+ 5815 21277
+ 51 21282
= 21283 212
= 21282 1
+ 5798 21265
+ 51 21286
+ 5814 21277
+ 51 21288
= 21289 212
= 21288 1
+ 5797 21265
+ 51 21292
+ 5813 21277
+ 51 21294
= 21295 212
= 21294 1
+ 5796 21265
+ 51 21298
+ 5812 21277
+ 51 21300
= 21301 212
= 21300 1
+ 5795 21265
+ 51 21304
+ 5811 21277
+ 51 21306
= 21307 212
= 21306 1
+ 5794 21265
+ 1 21310
+ 5810 21277
+ 5 21312
= 21313 8
= 21312 1
+ 5793 21265
+ 1 21316
+ 5809 21277
+ 5 21318
= 21319 8
= 21318 1
+ 5792 21265
+ 1 21322
+ 5808 21277
+ 5 21324
= 21325 8
= 21324 1
+ 5791 21265
+ 121 21328
+ 5807 21277
+ 228 21330
= 21331 605
= 21330 1
+ 121 21265
+ 121 21334
+ 228 21277
+ 228 21336
= 21337 605
= 21336 1
+ 121 21264
+ 1 21340
+ 228 21276
+ 5 21342
= 21343 8
= 21342 1
+ 121 21263
+ 1 21346
+ 228 21275
+ 5 21348
= 21349 8
= 21348 1
+ 121 21262
+ 1 21352
+ 228 21274
+ 5 21354
= 21355 8
= 21354 1
+ 121 21261
+ 1 21358
+ 228 21273
+ 5 21360
= 21361 8
= 21360 1
+ 121 21260
+ 1 21364
+ 228 21272
+ 5 21366
= 21367 8
= 21366 1
+ 121 21259
+ 5733 21370
+ 228 21271
+ 4001 21372
= 21373 6388
= 21372 1
+ 121 21258
+ 5733 21376
+ 228 21270
+ 4001 21378
= 21379 6388
= 21378 1
+ 121 21257
+ 5733 21382
+ 228 21269
+ 4001 21384
= 21385 6388
= 21384 1
+ 121 21256
+ 5734 21388
+ 228 21268
+ 5848 21390
= 21391 6407
= 21390 1
+ 121 21255
+ 5734 21394
+ 228 21267
+ 5848 21396
= 21397 6407
= 21396 1
+ 5734 8335
+ 5848 8339
= 21401 6407
refl 21400
law 21403
subst 21402 8335 8292 8362 21404
spec 6435 8334 6441
subst 21399 21400 11122 21405 21406
refl 21395
law 21408
subst 21398 21394 11122 21407 21409
spec 6435 21255 6441
subst 21393 21395 11123 21410 21411
refl 21389
law 21413
subst 21392 21388 11123 21412 21414
spec 6435 21256 6441
subst 21387 21389 11124 21415 21416
refl 21383
law 21418
subst 21386 21382 11124 21417 21419
spec 6473 21257 6474
subst 21381 21383 11125 21420 21421
refl 21377
law 21423
subst 21380 21376 11125 21422 21424
spec 6473 21258 6474
subst 21375 21377 11126 21425 21426
refl 21371
law 21428
subst 21374 21370 11126 21427 21429
spec 6473 21259 6474
subst 21369 21371 11127 21430 21431
refl 21365
law 21433
subst 21368 21364 11127 21432 21434
spec 6492 21260 6493
subst 21363 21365 11128 21435 21436
refl 21359
law 21438
subst 21362 21358 11128 21437 21439
spec 6492 21261 6493
subst 21357 21359 11129 21440 21441
refl 21353
law 21443
subst 21356 21352 11129 21442 21444
spec 6492 21262 6493
subst 21351 21353 11130 21445 21446
refl 21347
law 21448
subst 21350 21346 11130 21447 21449
spec 6492 21263 6493
subst 21345 21347 11131 21450 21451
refl 21341
law 21453
subst 21344 21340 11131 21452 21454
spec 6492 21264 6493
subst 21339 21341 11132 21455 21456
refl 21335
law 21458
subst 21338 21334 11132 21457 21459
spec 7202 21265 7208
subst 21333 21335 11277 21460 21461
subst 21333 11277 7340 11400 21462
refl 21329
law 21464
subst 21332 21328 7340 21463 21465
spec 7217 21265 7218
subst 21327 21329 7840 21466 21467
subst 21327 7840 7641 7988 21468
refl 21323
law 21470
subst 21326 21322 7641 21469 21471
spec 7227 21265 7229
subst 21321 21323 7642 21472 21473
refl 21317
law 21475
subst 21320 21316 7642 21474 21476
spec 7238 21265 7239
subst 21315 21317 7643 21477 21478
refl 21311
law 21480
subst 21314 21310 7643 21479 21481
spec 7248 21265 7249
subst 21309 21311 10720 21482 21483
refl 21305
law 21485
subst 21308 21304 10720 21484 21486
spec 7258 21265 7259
subst 21303 21305 20775 21487 21488
refl 21299
law 21490
subst 21302 21298 20775 21489 21491
spec 7267 21265 7268
subst 21297 21299 20776 21492 21493
refl 21293
law 21495
subst 21296 21292 20776 21494 21496
spec 7276 21265 7277
subst 21291 21293 20777 21497 21498
refl 21287
law 21500
subst 21290 21286 20777 21499 21501
spec 7285 21265 7286
subst 21285 21287 20778 21502 21503
refl 21281
law 21505
subst 21284 21280 20778 21504 21506
spec 7294 21265 7295
subst 21279 21281 20779 21507 21508
* 5788 5800
+ 8979 21510
* 5804 5816
+ 8981 21512
= 21513 1
+ 5800 21510
+ 5816 21512
= 21516 7292
= 21512 1
+ 8079 8334
+ 8092 8338
= 21520 1
+ 8078 8334
+ 1 21522
+ 8091 8338
+ 5 21524
= 21525 8
= 21524 1
+ 8077 8334
+ 1 21528
+ 8090 8338
+ 5 21530
= 21531 8
= 21530 1
+ 8076 8334
+ 1 21534
+ 8089 8338
+ 5 21536
= 21537 8
= 21536 1
+ 8075 8334
+ 1 21540
+ 8088 8338
+ 5 21542
= 21543 8
= 21542 1
+ 8074 8334
+ 1 21546
+ 8087 8338
+ 5 21548
= 21549 8
= 21548 1
+ 8073 8334
+ 5733 21552
+ 8086 8338
+ 4001 21554
= 21555 6388
= 21554 1
+ 8072 8334
+ 5733 21558
+ 8085 8338
+ 4001 21560
= 21561 6388
= 21560 1
+ 8071 8334
+ 5733 21564
+ 8084 8338
+ 4001 21566
= 21567 6388
= 21566 1
+ 8070 8334
+ 5734 21570
+ 8083 8338
+ 5848 21572
= 21573 6407
spec 8164 8334 8172
refl 21571
law 21576
subst 21574 21570 21256 21575 21577
spec 8179 8334 8180
subst 21569 21571 21257 21578 21579
refl 21565
law 21581
subst 21568 21564 21257 21580 21582
spec 8188 8334 8195
subst 21563 21565 21258 21583 21584
refl 21559
law 21586
subst 21562 21558 21258 21585 21587
spec 8203 8334 8204
subst 21557 21559 21259 21588 21589
refl 21553
law 21591
subst 21556 21552 21259 21590 21592
spec 8212 8334 8213
subst 21551 21553 21260 21593 21594
refl 21547
law 21596
subst 21550 21546 21260 21595 21597
spec 8221 8334 8222
subst 21545 21547 21261 21598 21599
refl 21541
law 21601
subst 21544 21540 21261 21600 21602
spec 8230 8334 8231
subst 21539 21541 21262 21603 21604
refl 21535
law 21606
subst 21538 21534 21262 21605 21607
spec 8239 8334 8240
subst 21533 21535 21263 21608 21609
refl 21529
law 21611
subst 21532 21528 21263 21610 21612
spec 8248 8334 8249
subst 21527 21529 21264 21613 21614
refl 21523
law 21616
subst 21526 21522 21264 21615 21617
spec 8257 8334 8258
subst 21521 21523 21265 21618 21619
+ 8769 8363
+ 8771 8365
= 21622 1
+ 8079 8363
+ 8092 8365
= 21625 8255
refl 21624
law 21627
subst 21626 8363 8334 8729 21628
= 21622 8733
refl 21621
law 21631
subst 21630 8769 8079 8929 21632
subst 21623 21624 21519 21629 21633
spec 8958 5800 8960
subst 21518 21621 21519 21634 21635
subst 21518 21519 21265 21620 21636
refl 21515
law 21638
subst 21517 21510 21265 21637 21639
+ 1 21512
= 21513 21641
refl 21511
law 21643
subst 21642 8979 5800 9192 21644
subst 21514 21515 21266 21640 21645
spec 9221 5800 9222
subst 21254 21511 21266 21646 21647
subst 21254 21266 20779 21509 21648
refl 21251
law 21650
subst 21253 21246 20779 21649 21651
+ 1 21248
= 21249 21653
refl 21247
law 21655
subst 21654 8979 5800 9192 21656
subst 21250 21251 20780 21652 21657
spec 9237 5800 9238
subst 20774 21247 20780 21658 21659
subst 20774 20780 20769 21245 21660
* 5790 20747
* 5806 20750
= 21663 9235
= 20750 1
+ 5798 849
+ 5814 849
= 21667 1
+ 5797 849
+ 51 21669
+ 5813 849
+ 51 21671
= 21672 212
= 21671 1
+ 5796 849
+ 51 21675
+ 5812 849
+ 51 21677
= 21678 212
= 21677 1
+ 5795 849
+ 51 21681
+ 5811 849
+ 51 21683
= 21684 212
= 21683 1
+ 5794 849
+ 1 21687
+ 5810 849
+ 5 21689
= 21690 8
= 21689 1
+ 5793 849
+ 1 21693
+ 5809 849
+ 5 21695
= 21696 8
= 21695 1
+ 5792 849
+ 1 21699
+ 5808 849
+ 5 21701
= 21702 8
= 21701 1
+ 5791 849
+ 121 21705
+ 5807 849
+ 228 21707
= 21708 605
= 21707 1
+ 121 9523
+ 228 9525
= 21712 605
refl 21711
law 21714
subst 21713 9523 9468 9542 21715
spec 7202 849 7208
subst 21710 21711 9484 21716 21717
subst 21710 9484 9418 9500 21718
refl 21706
law 21720
subst 21709 21705 9418 21719 21721
spec 7217 849 7218
subst 21704 21706 9434 21722 21723
subst 21704 9434 9368 9450 21724
refl 21700
law 21726
subst 21703 21699 9368 21725 21727
spec 7227 849 7229
subst 21698 21700 9384 21728 21729
subst 21698 9384 9318 9400 21730
refl 21694
law 21732
subst 21697 21693 9318 21731 21733
spec 7238 849 7239
subst 21692 21694 9334 21734 21735
subst 21692 9334 9268 9350 21736
refl 21688
law 21738
subst 21691 21687 9268 21737 21739
spec 7248 849 7249
subst 21686 21688 9284 21740 21741
subst 21686 9284 5797 9300 21742
refl 21682
law 21744
subst 21685 21681 5797 21743 21745
spec 7258 849 7259
subst 21680 21682 5798 21746 21747
refl 21676
law 21749
subst 21679 21675 5798 21748 21750
spec 7267 849 7268
subst 21674 21676 5799 21751 21752
refl 21670
law 21754
subst 21673 21669 5799 21753 21755
spec 7276 849 7277
subst 21668 21670 5800 21756 21757
+ 5798 201
+ 5814 201
= 21760 7274
refl 21759
law 21762
subst 21761 201 849 899 21763
= 20750 1911
refl 20747
law 21766
subst 21765 5711 5798 9855 21767
subst 21665 21759 21666 21764 21768
subst 21665 21666 5800 21758 21769
refl 21662
law 21771
subst 21664 20747 5800 21770 21772
* 1 20750
= 20751 21774
refl 20748
law 21776
subst 21775 5710 5790 9915 21777
subst 20771 21662 20772 21773 21778
subst 20771 20772 20769 21661 21779
subst 20770 20748 20769 21780 21777
+ 51 20211
+ 51 21782
+ 21783 13173
+ 51 5856
+ 51 21785
+ 51 21786
+ 21787 13183
= 21788 1
+ 21782 13173
+ 51 21790
+ 21786 13183
+ 51 21792
= 21793 212
= 21792 1
+ 20211 13173
+ 51 21796
+ 21785 13183
+ 51 21798
= 21799 212
= 21798 1
+ 5741 13173
+ 51 21802
+ 5856 13183
+ 51 21804
= 21805 212
= 21804 1
+ 51 10357
+ 51 21808
+ 51 21809
+ 51 21810
+ 51 21811
+ 51 21812
+ 51 21813
+ 121 21814
+ 51 10370
+ 51 21816
+ 51 21817
+ 51 21818
+ 51 21819
+ 51 21820
+ 51 21821
+ 228 21822
= 21823 1
+ 121 21813
+ 51 21825
+ 228 21821
+ 51 21827
= 21828 212
= 21827 1
+ 121 21812
+ 51 21831
+ 228 21820
+ 51 21833
= 21834 212
= 21833 1
+ 121 21811
+ 51 21837
+ 228 21819
+ 51 21839
= 21840 212
= 21839 1
+ 121 21810
+ 51 21843
+ 228 21818
+ 51 21845
= 21846 212
= 21845 1
+ 121 21809
+ 51 21849
+ 228 21817
+ 51 21851
= 21852 212
= 21851 1
+ 121 21808
+ 51 21855
+ 228 21816
+ 51 21857
= 21858 212
= 21857 1
+ 51 10444
+ 51 10446
= 21862 212
refl 21861
law 21864
subst 21863 10444 10195 10457 21865
spec 6546 10357 6547
subst 21860 21861 20760 21866 21867
refl 21856
law 21869
subst 21859 21855 20760 21868 21870
spec 6546 21808 6547
subst 21854 21856 20761 21871 21872
refl 21850
law 21874
subst 21853 21849 20761 21873 21875
spec 6546 21809 6547
subst 21848 21850 20762 21876 21877
refl 21844
law 21879
subst 21847 21843 20762 21878 21880
spec 6546 21810 6547
subst 21842 21844 20763 21881 21882
refl 21838
law 21884
subst 21841 21837 20763 21883 21885
spec 6546 21811 6547
subst 21836 21838 20764 21886 21887
refl 21832
law 21889
subst 21835 21831 20764 21888 21890
spec 6546 21812 6547
subst 21830 21832 20765 21891 21892
refl 21826
law 21894
subst 21829 21825 20765 21893 21895
spec 6546 21813 6547
subst 21824 21826 20766 21896 21897
+ 5740 13173
+ 121 21899
+ 5855 13183
+ 228 21901
= 21902 605
= 21901 1
+ 51 10522
+ 51 21905
+ 51 21906
+ 51 21907
+ 51 21908
+ 51 21909
+ 51 21910
+ 121 21911
+ 51 10538
+ 51 21913
+ 51 21914
+ 51 21915
+ 51 21916
+ 51 21917
+ 51 21918
+ 228 21919
= 21920 1
+ 121 21910
+ 51 21922
+ 228 21918
+ 51 21924
= 21925 212
= 21924 1
+ 121 21909
+ 51 21928
+ 228 21917
+ 51 21930
= 21931 212
= 21930 1
+ 121 21908
+ 51 21934
+ 228 21916
+ 51 21936
= 21937 212
= 21936 1
+ 121 21907
+ 51 21940
+ 228 21915
+ 51 21942
= 21943 212
= 21942 1
+ 121 21906
+ 51 21946
+ 228 21914
+ 51 21948
= 21949 212
= 21948 1
+ 121 21905
+ 51 21952
+ 228 21913
+ 51 21954
= 21955 212
= 21954 1
+ 51 10612
+ 51 10614
= 21959 212
refl 21958
law 21961
subst 21960 10612 10357 10658 21962
spec 6546 10522 6547
subst 21957 21958 21808 21963 21964
refl 21953
law 21966
subst 21956 21952 21808 21965 21967
spec 6546 21905 6547
subst 21951 21953 21809 21968 21969
refl 21947
law 21971
subst 21950 21946 21809 21970 21972
spec 6546 21906 6547
subst 21945 21947 21810 21973 21974
refl 21941
law 21976
subst 21944 21940 21810 21975 21977
spec 6546 21907 6547
subst 21939 21941 21811 21978 21979
refl 21935
law 21981
subst 21938 21934 21811 21980 21982
spec 6546 21908 6547
subst 21933 21935 21812 21983 21984
refl 21929
law 21986
subst 21932 21928 21812 21985 21987
spec 6546 21909 6547
subst 21927 21929 21813 21988 21989
refl 21923
law 21991
subst 21926 21922 21813 21990 21992
spec 6546 21910 6547
subst 21921 21923 21814 21993 21994
+ 5739 13173
+ 121 21996
+ 5854 13183
+ 228 21998
= 21999 605
= 21998 1
+ 51 10723
+ 51 22002
+ 51 22003
+ 51 22004
+ 51 22005
+ 51 22006
+ 51 22007
+ 121 22008
+ 51 10739
+ 51 22010
+ 51 22011
+ 51 22012
+ 51 22013
+ 51 22014
+ 51 22015
+ 228 22016
= 22017 1
+ 121 22007
+ 51 22019
+ 228 22015
+ 51 22021
= 22022 212
= 22021 1
+ 121 22006
+ 51 22025
+ 228 22014
+ 51 22027
= 22028 212
= 22027 1
+ 121 22005
+ 51 22031
+ 228 22013
+ 51 22033
= 22034 212
= 22033 1
+ 121 22004
+ 51 22037
+ 228 22012
+ 51 22039
= 22040 212
= 22039 1
+ 121 22003
+ 51 22043
+ 228 22011
+ 51 22045
= 22046 212
= 22045 1
+ 121 22002
+ 51 22049
+ 228 22010
+ 51 22051
= 22052 212
= 22051 1
+ 51 10813
+ 51 10815
= 22056 212
refl 22055
law 22058
subst 22057 10813 10522 10859 22059
spec 6546 10723 6547
subst 22054 22055 21905 22060 22061
refl 22050
law 22063
subst 22053 22049 21905 22062 22064
spec 6546 22002 6547
subst 22048 22050 21906 22065 22066
refl 22044
law 22068
subst 22047 22043 21906 22067 22069
spec 6546 22003 6547
subst 22042 22044 21907 22070 22071
refl 22038
law 22073
subst 22041 22037 21907 22072 22074
spec 6546 22004 6547
subst 22036 22038 21908 22075 22076
refl 22032
law 22078
subst 22035 22031 21908 22077 22079
spec 6546 22005 6547
subst 22030 22032 21909 22080 22081
refl 22026
law 22083
subst 22029 22025 21909 22082 22084
spec 6546 22006 6547
subst 22024 22026 21910 22085 22086
refl 22020
law 22088
subst 22023 22019 21910 22087 22089
spec 6546 22007 6547
subst 22018 22020 21911 22090 22091
+ 5738 13173
+ 121 22093
+ 5853 13183
+ 228 22095
= 22096 605
= 22095 1
+ 51 10924
+ 51 22099
+ 51 22100
+ 51 22101
+ 51 22102
+ 51 22103
+ 51 22104
+ 121 22105
+ 51 10940
+ 51 22107
+ 51 22108
+ 51 22109
+ 51 22110
+ 51 22111
+ 51 22112
+ 228 22113
= 22114 1
+ 121 22104
+ 51 22116
+ 228 22112
+ 51 22118
= 22119 212
= 22118 1
+ 121 22103
+ 51 22122
+ 228 22111
+ 51 22124
= 22125 212
= 22124 1
+ 121 22102
+ 51 22128
+ 228 22110
+ 51 22130
= 22131 212
= 22130 1
+ 121 22101
+ 51 22134
+ 228 22109
+ 51 22136
= 22137 212
= 22136 1
+ 121 22100
+ 51 22140
+ 228 22108
+ 51 22142
= 22143 212
= 22142 1
+ 121 22099
+ 51 22146
+ 228 22107
+ 51 22148
= 22149 212
= 22148 1
+ 51 11014
+ 51 11016
= 22153 212
refl 22152
law 22155
subst 22154 11014 10723 11060 22156
spec 6546 10924 6547
subst 22151 22152 22002 22157 22158
refl 22147
law 22160
subst 22150 22146 22002 22159 22161
spec 6546 22099 6547
subst 22145 22147 22003 22162 22163
refl 22141
law 22165
subst 22144 22140 22003 22164 22166
spec 6546 22100 6547
subst 22139 22141 22004 22167 22168
refl 22135
law 22170
subst 22138 22134 22004 22169 22171
spec 6546 22101 6547
subst 22133 22135 22005 22172 22173
refl 22129
law 22175
subst 22132 22128 22005 22174 22176
spec 6546 22102 6547
subst 22127 22129 22006 22177 22178
refl 22123
law 22180
subst 22126 22122 22006 22179 22181
spec 6546 22103 6547
subst 22121 22123 22007 22182 22183
refl 22117
law 22185
subst 22120 22116 22007 22184 22186
spec 6546 22104 6547
subst 22115 22117 22008 22187 22188
+ 5737 13173
+ 121 22190
+ 5852 13183
+ 228 22192
= 22193 605
= 22192 1
+ 51 11138
+ 51 22196
+ 51 22197
+ 51 22198
+ 51 22199
+ 51 22200
+ 51 22201
+ 121 22202
+ 51 11167
+ 51 22204
+ 51 22205
+ 51 22206
+ 51 22207
+ 51 22208
+ 51 22209
+ 228 22210
= 22211 1
+ 121 22201
+ 51 22213
+ 228 22209
+ 51 22215
= 22216 212
= 22215 1
+ 121 22200
+ 51 22219
+ 228 22208
+ 51 22221
= 22222 212
= 22221 1
+ 121 22199
+ 51 22225
+ 228 22207
+ 51 22227
= 22228 212
= 22227 1
+ 121 22198
+ 51 22231
+ 228 22206
+ 51 22233
= 22234 212
= 22233 1
+ 121 22197
+ 51 22237
+ 228 22205
+ 51 22239
= 22240 212
= 22239 1
+ 121 22196
+ 51 22243
+ 228 22204
+ 51 22245
= 22246 212
= 22245 1
+ 51 11241
+ 51 11243
= 22250 212
refl 22249
law 22252
subst 22251 11241 10924 11430 22253
spec 6546 11138 6547
subst 22248 22249 22099 22254 22255
refl 22244
law 22257
subst 22247 22243 22099 22256 22258
spec 6546 22196 6547
subst 22242 22244 22100 22259 22260
refl 22238
law 22262
subst 22241 22237 22100 22261 22263
spec 6546 22197 6547
subst 22236 22238 22101 22264 22265
refl 22232
law 22267
subst 22235 22231 22101 22266 22268
spec 6546 22198 6547
subst 22230 22232 22102 22269 22270
refl 22226
law 22272
subst 22229 22225 22102 22271 22273
spec 6546 22199 6547
subst 22224 22226 22103 22274 22275
refl 22220
law 22277
subst 22223 22219 22103 22276 22278
spec 6546 22200 6547
subst 22218 22220 22104 22279 22280
refl 22214
law 22282
subst 22217 22213 22104 22281 22283
spec 6546 22201 6547
subst 22212 22214 22105 22284 22285
+ 5736 13173
+ 121 22287
+ 5851 13183
+ 228 22289
= 22290 605
= 22289 1
+ 51 11517
+ 51 22293
+ 51 22294
+ 51 22295
+ 51 22296
+ 51 22297
+ 51 22298
+ 2494 22299
+ 51 11555
+ 51 22301
+ 51 22302
+ 51 22303
+ 51 22304
+ 51 22305
+ 51 22306
+ 5849 22307
= 22308 1
+ 2494 22298
+ 51 22310
+ 5849 22306
+ 51 22312
= 22313 212
= 22312 1
+ 2494 22297
+ 51 22316
+ 5849 22305
+ 51 22318
= 22319 212
= 22318 1
+ 2494 22296
+ 51 22322
+ 5849 22304
+ 51 22324
= 22325 212
= 22324 1
+ 2494 22295
+ 51 22328
+ 5849 22303
+ 51 22330
= 22331 212
= 22330 1
+ 2494 22294
+ 51 22334
+ 5849 22302
+ 51 22336
= 22337 212
= 22336 1
+ 2494 22293
+ 51 22340
+ 5849 22301
+ 51 22342
= 22343 212
= 22342 1
+ 51 11629
+ 51 11631
= 22347 212
refl 22346
law 22349
subst 22348 11629 11138 11932 22350
spec 11948 11517 11949
subst 22345 22346 22196 22351 22352
refl 22341
law 22354
subst 22344 22340 22196 22353 22355
spec 11948 22293 11949
subst 22339 22341 22197 22356 22357
refl 22335
law 22359
subst 22338 22334 22197 22358 22360
spec 11948 22294 11949
subst 22333 22335 22198 22361 22362
refl 22329
law 22364
subst 22332 22328 22198 22363 22365
spec 11948 22295 11949
subst 22327 22329 22199 22366 22367
refl 22323
law 22369
subst 22326 22322 22199 22368 22370
spec 11948 22296 11949
subst 22321 22323 22200 22371 22372
refl 22317
law 22374
subst 22320 22316 22200 22373 22375
spec 11948 22297 11949
subst 22315 22317 22201 22376 22377
refl 22311
law 22379
subst 22314 22310 22201 22378 22380
spec 11948 22298 11949
subst 22309 22311 22202 22381 22382
+ 5735 13173
+ 2494 22384
+ 5850 13183
+ 5849 22386
= 22387 8604
= 22386 1
+ 51 12023
+ 51 22390
+ 51 22391
+ 51 22392
+ 51 22393
+ 51 22394
+ 51 22395
+ 2494 22396
+ 51 12061
+ 51 22398
+ 51 22399
+ 51 22400
+ 51 22401
+ 51 22402
+ 51 22403
+ 5849 22404
= 22405 1
+ 2494 22395
+ 51 22407
+ 5849 22403
+ 51 22409
= 22410 212
= 22409 1
+ 2494 22394
+ 51 22413
+ 5849 22402
+ 51 22415
= 22416 212
= 22415 1
+ 2494 22393
+ 51 22419
+ 5849 22401
+ 51 22421
= 22422 212
= 22421 1
+ 2494 22392
+ 51 22425
+ 5849 22400
+ 51 22427
= 22428 212
= 22427 1
+ 2494 22391
+ 51 22431
+ 5849 22399
+ 51 22433
= 22434 212
= 22433 1
+ 2494 22390
+ 51 22437
+ 5849 22398
+ 51 22439
= 22440 212
= 22439 1
+ 51 12135
+ 51 12137
= 22444 212
refl 22443
law 22446
subst 22445 12135 11517 12415 22447
spec 11948 12023 11949
subst 22442 22443 22293 22448 22449
refl 22438
law 22451
subst 22441 22437 22293 22450 22452
spec 11948 22390 11949
subst 22436 22438 22294 22453 22454
refl 22432
law 22456
subst 22435 22431 22294 22455 22457
spec 11948 22391 11949
subst 22430 22432 22295 22458 22459
refl 22426
law 22461
subst 22429 22425 22295 22460 22462
spec 11948 22392 11949
subst 22424 22426 22296 22463 22464
refl 22420
law 22466
subst 22423 22419 22296 22465 22467
spec 11948 22393 11949
subst 22418 22420 22297 22468 22469
refl 22414
law 22471
subst 22417 22413 22297 22470 22472
spec 11948 22394 11949
subst 22412 22414 22298 22473 22474
refl 22408
law 22476
subst 22411 22407 22298 22475 22477
spec 11948 22395 11949
subst 22406 22408 22299 22478 22479
+ 2494 13173
+ 2494 22481
+ 5849 13183
+ 5849 22483
= 22484 8604
= 22483 1
+ 2494 13172
+ 51 22487
+ 5849 13182
+ 51 22489
= 22490 212
= 22489 1
+ 2494 13171
+ 51 22493
+ 5849 13181
+ 51 22495
= 22496 212
= 22495 1
+ 2494 13170
+ 51 22499
+ 5849 13180
+ 51 22501
= 22502 212
= 22501 1
+ 2494 13169
+ 51 22505
+ 5849 13179
+ 51 22507
= 22508 212
= 22507 1
+ 2494 13168
+ 51 22511
+ 5849 13178
+ 51 22513
= 22514 212
= 22513 1
+ 2494 13167
+ 51 22517
+ 5849 13177
+ 51 22519
= 22520 212
= 22519 1
+ 51 12537
+ 51 12539
= 22524 212
refl 22523
law 22526
subst 22525 12537 12023 12820 22527
spec 11948 9949 11949
subst 22522 22523 22390 22528 22529
refl 22518
law 22531
subst 22521 22517 22390 22530 22532
spec 11948 13167 11949
subst 22516 22518 22391 22533 22534
refl 22512
law 22536
subst 22515 22511 22391 22535 22537
spec 11948 13168 11949
subst 22510 22512 22392 22538 22539
refl 22506
law 22541
subst 22509 22505 22392 22540 22542
spec 11948 13169 11949
subst 22504 22506 22393 22543 22544
refl 22500
law 22546
subst 22503 22499 22393 22545 22547
spec 11948 13170 11949
subst 22498 22500 22394 22548 22549
refl 22494
law 22551
subst 22497 22493 22394 22550 22552
spec 11948 13171 11949
subst 22492 22494 22395 22553 22554
refl 22488
law 22556
subst 22491 22487 22395 22555 22557
spec 11948 13172 11949
subst 22486 22488 22396 22558 22559
refl 22482
law 22561
subst 22485 22481 22396 22560 22562
spec 12881 13173 12887
subst 22389 22482 22397 22563 22564
subst 22389 22397 22299 22480 22565
refl 22385
law 22567
subst 22388 22384 22299 22566 22568
spec 12896 13173 12897
subst 22292 22385 22300 22569 22570
subst 22292 22300 22202 22383 22571
refl 22288
law 22573
subst 22291 22287 22202 22572 22574
spec 12906 13173 12907
subst 22195 22288 22203 22575 22576
subst 22195 22203 22105 22286 22577
refl 22191
law 22579
subst 22194 22190 22105 22578 22580
spec 12916 13173 12917
subst 22098 22191 22106 22581 22582
subst 22098 22106 22008 22189 22583
refl 22094
law 22585
subst 22097 22093 22008 22584 22586
spec 12926 13173 12927
subst 22001 22094 22009 22587 22588
subst 22001 22009 21911 22092 22589
refl 21997
law 22591
subst 22000 21996 21911 22590 22592
spec 12936 13173 12937
subst 21904 21997 21912 22593 22594
subst 21904 21912 21814 21995 22595
refl 21900
law 22597
subst 21903 21899 21814 22596 22598
spec 12946 13173 12947
subst 21807 21900 21815 22599 22600
subst 21807 21815 20766 21898 22601
refl 21803
law 22603
subst 21806 21802 20766 22602 22604
+ 21785 1
+ 51 12944
= 22606 22607
spec 1352 5741 1353
spec 22608 13173 22609
subst 21801 21803 20767 22605 22610
refl 21797
law 22612
subst 21800 21796 20767 22611 22613
+ 21786 1
+ 51 22606
= 22615 22616
spec 1352 20211 1353
spec 22617 13173 22618
subst 21795 21797 20768 22614 22619
refl 21791
law 22621
subst 21794 21790 20768 22620 22622
+ 21787 1
+ 51 22615
= 22624 22625
spec 1352 21782 1353
spec 22626 13173 22627
subst 21789 21791 20769 22623 22628
+ 21783 20745
+ 21787 20757
= 22631 22624
= 20757 1
+ 9941 17310
+ 9981 17320
= 22635 1
+ 9940 17310
+ 1 22637
+ 9980 17320
+ 5 22639
= 22640 8
= 22639 1
+ 51 9947
+ 51 22643
+ 51 22644
+ 51 22645
+ 51 22646
+ 51 22647
+ 51 22648
+ 1 22649
+ 51 9987
+ 51 22651
+ 51 22652
+ 51 22653
+ 51 22654
+ 51 22655
+ 51 22656
+ 5 22657
= 22658 1
+ 1 22648
+ 51 22660
+ 5 22656
+ 51 22662
= 22663 212
= 22662 1
+ 1 22647
+ 51 22666
+ 5 22655
+ 51 22668
= 22669 212
= 22668 1
+ 1 22646
+ 51 22672
+ 5 22654
+ 51 22674
= 22675 212
= 22674 1
+ 1 22645
+ 51 22678
+ 5 22653
+ 51 22680
= 22681 212
= 22680 1
+ 1 22644
+ 51 22684
+ 5 22652
+ 51 22686
= 22687 212
= 22686 1
+ 1 22643
+ 51 22690
+ 5 22651
+ 51 22692
= 22693 212
spec 6009 9947 6011
refl 22691
law 22696
subst 22694 22690 13282 22695 22697
spec 6009 22643 6011
subst 22689 22691 13283 22698 22699
refl 22685
law 22701
subst 22688 22684 13283 22700 22702
spec 6009 22644 6011
subst 22683 22685 13284 22703 22704
refl 22679
law 22706
subst 22682 22678 13284 22705 22707
spec 6009 22645 6011
subst 22677 22679 13285 22708 22709
refl 22673
law 22711
subst 22676 22672 13285 22710 22712
spec 6009 22646 6011
subst 22671 22673 13286 22713 22714
refl 22667
law 22716
subst 22670 22666 13286 22715 22717
spec 6009 22647 6011
subst 22665 22667 13287 22718 22719
refl 22661
law 22721
subst 22664 22660 13287 22720 22722
spec 6009 22648 6011
subst 22659 22661 13288 22723 22724
+ 9939 17310
+ 1 22726
+ 9979 17320
+ 5 22728
= 22729 8
= 22728 1
+ 51 9946
+ 51 22732
+ 51 22733
+ 51 22734
+ 51 22735
+ 51 22736
+ 51 22737
+ 1 22738
+ 51 9986
+ 51 22740
+ 51 22741
+ 51 22742
+ 51 22743
+ 51 22744
+ 51 22745
+ 5 22746
= 22747 1
+ 1 22737
+ 51 22749
+ 5 22745
+ 51 22751
= 22752 212
= 22751 1
+ 1 22736
+ 51 22755
+ 5 22744
+ 51 22757
= 22758 212
= 22757 1
+ 1 22735
+ 51 22761
+ 5 22743
+ 51 22763
= 22764 212
= 22763 1
+ 1 22734
+ 51 22767
+ 5 22742
+ 51 22769
= 22770 212
= 22769 1
+ 1 22733
+ 51 22773
+ 5 22741
+ 51 22775
= 22776 212
= 22775 1
+ 1 22732
+ 51 22779
+ 5 22740
+ 51 22781
= 22782 212
spec 6009 9946 6011
refl 22780
law 22785
subst 22783 22779 22643 22784 22786
spec 6009 22732 6011
subst 22778 22780 22644 22787 22788
refl 22774
law 22790
subst 22777 22773 22644 22789 22791
spec 6009 22733 6011
subst 22772 22774 22645 22792 22793
refl 22768
law 22795
subst 22771 22767 22645 22794 22796
spec 6009 22734 6011
subst 22766 22768 22646 22797 22798
refl 22762
law 22800
subst 22765 22761 22646 22799 22801
spec 6009 22735 6011
subst 22760 22762 22647 22802 22803
refl 22756
law 22805
subst 22759 22755 22647 22804 22806
spec 6009 22736 6011
subst 22754 22756 22648 22807 22808
refl 22750
law 22810
subst 22753 22749 22648 22809 22811
spec 6009 22737 6011
subst 22748 22750 22649 22812 22813
+ 9938 17310
+ 1 22815
+ 9978 17320
+ 5 22817
= 22818 8
= 22817 1
+ 51 13404
+ 51 22821
+ 51 22822
+ 51 22823
+ 51 22824
+ 51 22825
+ 51 22826
+ 5733 22827
+ 51 13424
+ 51 22829
+ 51 22830
+ 51 22831
+ 51 22832
+ 51 22833
+ 51 22834
+ 4001 22835
= 22836 1
+ 5733 22826
+ 51 22838
+ 4001 22834
+ 51 22840
= 22841 212
= 22840 1
+ 5733 22825
+ 51 22844
+ 4001 22833
+ 51 22846
= 22847 212
= 22846 1
+ 5733 22824
+ 51 22850
+ 4001 22832
+ 51 22852
= 22853 212
= 22852 1
+ 5733 22823
+ 51 22856
+ 4001 22831
+ 51 22858
= 22859 212
= 22858 1
+ 5733 22822
+ 51 22862
+ 4001 22830
+ 51 22864
= 22865 212
= 22864 1
+ 5733 22821
+ 51 22868
+ 4001 22829
+ 51 22870
= 22871 212
= 22870 1
+ 51 13498
+ 51 13500
= 22875 212
refl 22874
law 22877
subst 22876 13498 9946 13588 22878
spec 13604 13404 13605
subst 22873 22874 22732 22879 22880
refl 22869
law 22882
subst 22872 22868 22732 22881 22883
spec 13604 22821 13605
subst 22867 22869 22733 22884 22885
refl 22863
law 22887
subst 22866 22862 22733 22886 22888
spec 13604 22822 13605
subst 22861 22863 22734 22889 22890
refl 22857
law 22892
subst 22860 22856 22734 22891 22893
spec 13604 22823 13605
subst 22855 22857 22735 22894 22895
refl 22851
law 22897
subst 22854 22850 22735 22896 22898
spec 13604 22824 13605
subst 22849 22851 22736 22899 22900
refl 22845
law 22902
subst 22848 22844 22736 22901 22903
spec 13604 22825 13605
subst 22843 22845 22737 22904 22905
refl 22839
law 22907
subst 22842 22838 22737 22906 22908
spec 13604 22826 13605
subst 22837 22839 22738 22909 22910
+ 9937 17310
+ 5733 22912
+ 9977 17320
+ 4001 22914
= 22915 6388
= 22914 1
+ 51 13661
+ 51 22918
+ 51 22919
+ 51 22920
+ 51 22921
+ 51 22922
+ 51 22923
+ 5733 22924
+ 51 13681
+ 51 22926
+ 51 22927
+ 51 22928
+ 51 22929
+ 51 22930
+ 51 22931
+ 4001 22932
= 22933 1
+ 5733 22923
+ 51 22935
+ 4001 22931
+ 51 22937
= 22938 212
= 22937 1
+ 5733 22922
+ 51 22941
+ 4001 22930
+ 51 22943
= 22944 212
= 22943 1
+ 5733 22921
+ 51 22947
+ 4001 22929
+ 51 22949
= 22950 212
= 22949 1
+ 5733 22920
+ 51 22953
+ 4001 22928
+ 51 22955
= 22956 212
= 22955 1
+ 5733 22919
+ 51 22959
+ 4001 22927
+ 51 22961
= 22962 212
= 22961 1
+ 5733 22918
+ 51 22965
+ 4001 22926
+ 51 22967
= 22968 212
= 22967 1
+ 51 13755
+ 51 13757
= 22972 212
refl 22971
law 22974
subst 22973 13755 13404 13837 22975
spec 13604 13661 13605
subst 22970 22971 22821 22976 22977
refl 22966
law 22979
subst 22969 22965 22821 22978 22980
spec 13604 22918 13605
subst 22964 22966 22822 22981 22982
refl 22960
law 22984
subst 22963 22959 22822 22983 22985
spec 13604 22919 13605
subst 22958 22960 22823 22986 22987
refl 22954
law 22989
subst 22957 22953 22823 22988 22990
spec 13604 22920 13605
subst 22952 22954 22824 22991 22992
refl 22948
law 22994
subst 22951 22947 22824 22993 22995
spec 13604 22921 13605
subst 22946 22948 22825 22996 22997
refl 22942
law 22999
subst 22945 22941 22825 22998 23000
spec 13604 22922 13605
subst 22940 22942 22826 23001 23002
refl 22936
law 23004
subst 22939 22935 22826 23003 23005
spec 13604 22923 13605
subst 22934 22936 22827 23006 23007
+ 9936 17310
+ 5733 23009
+ 9976 17320
+ 4001 23011
= 23012 6388
= 23011 1
+ 51 13906
+ 51 23015
+ 51 23016
+ 51 23017
+ 51 23018
+ 51 23019
+ 51 23020
+ 5733 23021
+ 51 13926
+ 51 23023
+ 51 23024
+ 51 23025
+ 51 23026
+ 51 23027
+ 51 23028
+ 4001 23029
= 23030 1
+ 5733 23020
+ 51 23032
+ 4001 23028
+ 51 23034
= 23035 212
= 23034 1
+ 5733 23019
+ 51 23038
+ 4001 23027
+ 51 23040
= 23041 212
= 23040 1
+ 5733 23018
+ 51 23044
+ 4001 23026
+ 51 23046
= 23047 212
= 23046 1
+ 5733 23017
+ 51 23050
+ 4001 23025
+ 51 23052
= 23053 212
= 23052 1
+ 5733 23016
+ 51 23056
+ 4001 23024
+ 51 23058
= 23059 212
= 23058 1
+ 5733 23015
+ 51 23062
+ 4001 23023
+ 51 23064
= 23065 212
= 23064 1
+ 51 14000
+ 51 14002
= 23069 212
refl 23068
law 23071
subst 23070 14000 13661 14082 23072
spec 13604 13906 13605
subst 23067 23068 22918 23073 23074
refl 23063
law 23076
subst 23066 23062 22918 23075 23077
spec 13604 23015 13605
subst 23061 23063 22919 23078 23079
refl 23057
law 23081
subst 23060 23056 22919 23080 23082
spec 13604 23016 13605
subst 23055 23057 22920 23083 23084
refl 23051
law 23086
subst 23054 23050 22920 23085 23087
spec 13604 23017 13605
subst 23049 23051 22921 23088 23089
refl 23045
law 23091
subst 23048 23044 22921 23090 23092
spec 13604 23018 13605
subst 23043 23045 22922 23093 23094
refl 23039
law 23096
subst 23042 23038 22922 23095 23097
spec 13604 23019 13605
subst 23037 23039 22923 23098 23099
refl 23033
law 23101
subst 23036 23032 22923 23100 23102
spec 13604 23020 13605
subst 23031 23033 22924 23103 23104
+ 9935 17310
+ 5733 23106
+ 9975 17320
+ 4001 23108
= 23109 6388
= 23108 1
+ 51 14151
+ 51 23112
+ 51 23113
+ 51 23114
+ 51 23115
+ 51 23116
+ 51 23117
+ 5734 23118
+ 51 14171
+ 51 23120
+ 51 23121
+ 51 23122
+ 51 23123
+ 51 23124
+ 51 23125
+ 5848 23126
= 23127 1
+ 5734 23117
+ 51 23129
+ 5848 23125
+ 51 23131
= 23132 212
= 23131 1
+ 5734 23116
+ 51 23135
+ 5848 23124
+ 51 23137
= 23138 212
= 23137 1
+ 5734 23115
+ 51 23141
+ 5848 23123
+ 51 23143
= 23144 212
= 23143 1
+ 5734 23114
+ 51 23147
+ 5848 23122
+ 51 23149
= 23150 212
= 23149 1
+ 5734 23113
+ 51 23153
+ 5848 23121
+ 51 23155
= 23156 212
= 23155 1
+ 5734 23112
+ 51 23159
+ 5848 23120
+ 51 23161
= 23162 212
= 23161 1
+ 51 14245
+ 51 14247
= 23166 212
refl 23165
law 23168
subst 23167 14245 13906 14336 23169
spec 14352 14151 14353
subst 23164 23165 23015 23170 23171
refl 23160
law 23173
subst 23163 23159 23015 23172 23174
spec 14352 23112 14353
subst 23158 23160 23016 23175 23176
refl 23154
law 23178
subst 23157 23153 23016 23177 23179
spec 14352 23113 14353
subst 23152 23154 23017 23180 23181
refl 23148
law 23183
subst 23151 23147 23017 23182 23184
spec 14352 23114 14353
subst 23146 23148 23018 23185 23186
refl 23142
law 23188
subst 23145 23141 23018 23187 23189
spec 14352 23115 14353
subst 23140 23142 23019 23190 23191
refl 23136
law 23193
subst 23139 23135 23019 23192 23194
spec 14352 23116 14353
subst 23134 23136 23020 23195 23196
refl 23130
law 23198
subst 23133 23129 23020 23197 23199
spec 14352 23117 14353
subst 23128 23130 23021 23200 23201
+ 9934 17310
+ 5734 23203
+ 9974 17320
+ 5848 23205
= 23206 6407
= 23205 1
+ 51 14409
+ 51 23209
+ 51 23210
+ 51 23211
+ 51 23212
+ 51 23213
+ 51 23214
+ 5734 23215
+ 51 14429
+ 51 23217
+ 51 23218
+ 51 23219
+ 51 23220
+ 51 23221
+ 51 23222
+ 5848 23223
= 23224 1
+ 5734 23214
+ 51 23226
+ 5848 23222
+ 51 23228
= 23229 212
= 23228 1
+ 5734 23213
+ 51 23232
+ 5848 23221
+ 51 23234
= 23235 212
= 23234 1
+ 5734 23212
+ 51 23238
+ 5848 23220
+ 51 23240
= 23241 212
= 23240 1
+ 5734 23211
+ 51 23244
+ 5848 23219
+ 51 23246
= 23247 212
= 23246 1
+ 5734 23210
+ 51 23250
+ 5848 23218
+ 51 23252
= 23253 212
= 23252 1
+ 5734 23209
+ 51 23256
+ 5848 23217
+ 51 23258
= 23259 212
= 23258 1
+ 51 14503
+ 51 14505
= 23263 212
refl 23262
law 23265
subst 23264 14503 14151 14585 23266
spec 14352 14409 14353
subst 23261 23262 23112 23267 23268
refl 23257
law 23270
subst 23260 23256 23112 23269 23271
spec 14352 23209 14353
subst 23255 23257 23113 23272 23273
refl 23251
law 23275
subst 23254 23250 23113 23274 23276
spec 14352 23210 14353
subst 23249 23251 23114 23277 23278
refl 23245
law 23280
subst 23248 23244 23114 23279 23281
spec 14352 23211 14353
subst 23243 23245 23115 23282 23283
refl 23239
law 23285
subst 23242 23238 23115 23284 23286
spec 14352 23212 14353
subst 23237 23239 23116 23287 23288
refl 23233
law 23290
subst 23236 23232 23116 23289 23291
spec 14352 23213 14353
subst 23231 23233 23117 23292 23293
refl 23227
law 23295
subst 23230 23226 23117 23294 23296
spec 14352 23214 14353
subst 23225 23227 23118 23297 23298
+ 9933 17310
+ 5734 23300
+ 9973 17320
+ 5848 23302
= 23303 6407
= 23302 1
+ 51 14654
+ 51 23306
+ 51 23307
+ 51 23308
+ 51 23309
+ 51 23310
+ 51 23311
+ 5734 23312
+ 51 14674
+ 51 23314
+ 51 23315
+ 51 23316
+ 51 23317
+ 51 23318
+ 51 23319
+ 5848 23320
= 23321 1
+ 5734 23311
+ 51 23323
+ 5848 23319
+ 51 23325
= 23326 212
= 23325 1
+ 5734 23310
+ 51 23329
+ 5848 23318
+ 51 23331
= 23332 212
= 23331 1
+ 5734 23309
+ 51 23335
+ 5848 23317
+ 51 23337
= 23338 212
= 23337 1
+ 5734 23308
+ 51 23341
+ 5848 23316
+ 51 23343
= 23344 212
= 23343 1
+ 5734 23307
+ 51 23347
+ 5848 23315
+ 51 23349
= 23350 212
= 23349 1
+ 5734 23306
+ 51 23353
+ 5848 23314
+ 51 23355
= 23356 212
= 23355 1
+ 51 14748
+ 51 14750
= 23360 212
refl 23359
law 23362
subst 23361 14748 14409 14830 23363
spec 14352 14654 14353
subst 23358 23359 23209 23364 23365
refl 23354
law 23367
subst 23357 23353 23209 23366 23368
spec 14352 23306 14353
subst 23352 23354 23210 23369 23370
refl 23348
law 23372
subst 23351 23347 23210 23371 23373
spec 14352 23307 14353
subst 23346 23348 23211 23374 23375
refl 23342
law 23377
subst 23345 23341 23211 23376 23378
spec 14352 23308 14353
subst 23340 23342 23212 23379 23380
refl 23336
law 23382
subst 23339 23335 23212 23381 23383
spec 14352 23309 14353
subst 23334 23336 23213 23384 23385
refl 23330
law 23387
subst 23333 23329 23213 23386 23388
spec 14352 23310 14353
subst 23328 23330 23214 23389 23390
refl 23324
law 23392
subst 23327 23323 23214 23391 23393
spec 14352 23311 14353
subst 23322 23324 23215 23394 23395
+ 9932 17310
+ 5734 23397
+ 9972 17320
+ 5848 23399
= 23400 6407
= 23399 1
+ 51 14899
+ 51 23403
+ 51 23404
+ 51 23405
+ 51 23406
+ 51 23407
+ 51 23408
+ 5734 23409
+ 51 14919
+ 51 23411
+ 51 23412
+ 51 23413
+ 51 23414
+ 51 23415
+ 51 23416
+ 5848 23417
= 23418 1
+ 5734 23408
+ 51 23420
+ 5848 23416
+ 51 23422
= 23423 212
= 23422 1
+ 5734 23407
+ 51 23426
+ 5848 23415
+ 51 23428
= 23429 212
= 23428 1
+ 5734 23406
+ 51 23432
+ 5848 23414
+ 51 23434
= 23435 212
= 23434 1
+ 5734 23405
+ 51 23438
+ 5848 23413
+ 51 23440
= 23441 212
= 23440 1
+ 5734 23404
+ 51 23444
+ 5848 23412
+ 51 23446
= 23447 212
= 23446 1
+ 5734 23403
+ 51 23450
+ 5848 23411
+ 51 23452
= 23453 212
= 23452 1
+ 51 14993
+ 51 14995
= 23457 212
refl 23456
law 23459
subst 23458 14993 14654 15075 23460
spec 14352 14899 14353
subst 23455 23456 23306 23461 23462
refl 23451
law 23464
subst 23454 23450 23306 23463 23465
spec 14352 23403 14353
subst 23449 23451 23307 23466 23467
refl 23445
law 23469
subst 23448 23444 23307 23468 23470
spec 14352 23404 14353
subst 23443 23445 23308 23471 23472
refl 23439
law 23474
subst 23442 23438 23308 23473 23475
spec 14352 23405 14353
subst 23437 23439 23309 23476 23477
refl 23433
law 23479
subst 23436 23432 23309 23478 23480
spec 14352 23406 14353
subst 23431 23433 23310 23481 23482
refl 23427
law 23484
subst 23430 23426 23310 23483 23485
spec 14352 23407 14353
subst 23425 23427 23311 23486 23487
refl 23421
law 23489
subst 23424 23420 23311 23488 23490
spec 14352 23408 14353
subst 23419 23421 23312 23491 23492
+ 9931 17310
+ 5734 23494
+ 9971 17320
+ 5848 23496
= 23497 6407
= 23496 1
+ 51 15144
+ 51 23500
+ 51 23501
+ 51 23502
+ 51 23503
+ 51 23504
+ 51 23505
+ 5734 23506
+ 51 15164
+ 51 23508
+ 51 23509
+ 51 23510
+ 51 23511
+ 51 23512
+ 51 23513
+ 5848 23514
= 23515 1
+ 5734 23505
+ 51 23517
+ 5848 23513
+ 51 23519
= 23520 212
= 23519 1
+ 5734 23504
+ 51 23523
+ 5848 23512
+ 51 23525
= 23526 212
= 23525 1
+ 5734 23503
+ 51 23529
+ 5848 23511
+ 51 23531
= 23532 212
= 23531 1
+ 5734 23502
+ 51 23535
+ 5848 23510
+ 51 23537
= 23538 212
= 23537 1
+ 5734 23501
+ 51 23541
+ 5848 23509
+ 51 23543
= 23544 212
= 23543 1
+ 5734 23500
+ 51 23547
+ 5848 23508
+ 51 23549
= 23550 212
= 23549 1
+ 51 15238
+ 51 15240
= 23554 212
refl 23553
law 23556
subst 23555 15238 14899 15320 23557
spec 14352 15144 14353
subst 23552 23553 23403 23558 23559
refl 23548
law 23561
subst 23551 23547 23403 23560 23562
spec 14352 23500 14353
subst 23546 23548 23404 23563 23564
refl 23542
law 23566
subst 23545 23541 23404 23565 23567
spec 14352 23501 14353
subst 23540 23542 23405 23568 23569
refl 23536
law 23571
subst 23539 23535 23405 23570 23572
spec 14352 23502 14353
subst 23534 23536 23406 23573 23574
refl 23530
law 23576
subst 23533 23529 23406 23575 23577
spec 14352 23503 14353
subst 23528 23530 23407 23578 23579
refl 23524
law 23581
subst 23527 23523 23407 23580 23582
spec 14352 23504 14353
subst 23522 23524 23408 23583 23584
refl 23518
law 23586
subst 23521 23517 23408 23585 23587
spec 14352 23505 14353
subst 23516 23518 23409 23588 23589
+ 9930 17310
+ 5734 23591
+ 9970 17320
+ 5848 23593
= 23594 6407
= 23593 1
+ 51 15389
+ 51 23597
+ 51 23598
+ 51 23599
+ 51 23600
+ 51 23601
+ 51 23602
+ 5734 23603
+ 51 15409
+ 51 23605
+ 51 23606
+ 51 23607
+ 51 23608
+ 51 23609
+ 51 23610
+ 5848 23611
= 23612 1
+ 5734 23602
+ 51 23614
+ 5848 23610
+ 51 23616
= 23617 212
= 23616 1
+ 5734 23601
+ 51 23620
+ 5848 23609
+ 51 23622
= 23623 212
= 23622 1
+ 5734 23600
+ 51 23626
+ 5848 23608
+ 51 23628
= 23629 212
= 23628 1
+ 5734 23599
+ 51 23632
+ 5848 23607
+ 51 23634
= 23635 212
= 23634 1
+ 5734 23598
+ 51 23638
+ 5848 23606
+ 51 23640
= 23641 212
= 23640 1
+ 5734 23597
+ 51 23644
+ 5848 23605
+ 51 23646
= 23647 212
= 23646 1
+ 51 15483
+ 51 15485
= 23651 212
refl 23650
law 23653
subst 23652 15483 15144 15565 23654
spec 14352 15389 14353
subst 23649 23650 23500 23655 23656
refl 23645
law 23658
subst 23648 23644 23500 23657 23659
spec 14352 23597 14353
subst 23643 23645 23501 23660 23661
refl 23639
law 23663
subst 23642 23638 23501 23662 23664
spec 14352 23598 14353
subst 23637 23639 23502 23665 23666
refl 23633
law 23668
subst 23636 23632 23502 23667 23669
spec 14352 23599 14353
subst 23631 23633 23503 23670 23671
refl 23627
law 23673
subst 23630 23626 23503 23672 23674
spec 14352 23600 14353
subst 23625 23627 23504 23675 23676
refl 23621
law 23678
subst 23624 23620 23504 23677 23679
spec 14352 23601 14353
subst 23619 23621 23505 23680 23681
refl 23615
law 23683
subst 23618 23614 23505 23682 23684
spec 14352 23602 14353
subst 23613 23615 23506 23685 23686
+ 9929 17310
+ 5734 23688
+ 9969 17320
+ 5848 23690
= 23691 6407
= 23690 1
+ 51 15634
+ 51 23694
+ 51 23695
+ 51 23696
+ 51 23697
+ 51 23698
+ 51 23699
+ 121 23700
+ 51 15654
+ 51 23702
+ 51 23703
+ 51 23704
+ 51 23705
+ 51 23706
+ 51 23707
+ 228 23708
= 23709 1
+ 121 23699
+ 51 23711
+ 228 23707
+ 51 23713
= 23714 212
= 23713 1
+ 121 23698
+ 51 23717
+ 228 23706
+ 51 23719
= 23720 212
= 23719 1
+ 121 23697
+ 51 23723
+ 228 23705
+ 51 23725
= 23726 212
= 23725 1
+ 121 23696
+ 51 23729
+ 228 23704
+ 51 23731
= 23732 212
= 23731 1
+ 121 23695
+ 51 23735
+ 228 23703
+ 51 23737
= 23738 212
= 23737 1
+ 121 23694
+ 51 23741
+ 228 23702
+ 51 23743
= 23744 212
= 23743 1
+ 51 15728
+ 51 15730
= 23748 212
refl 23747
law 23750
subst 23749 15728 15389 15810 23751
spec 6546 15634 6547
subst 23746 23747 23597 23752 23753
refl 23742
law 23755
subst 23745 23741 23597 23754 23756
spec 6546 23694 6547
subst 23740 23742 23598 23757 23758
refl 23736
law 23760
subst 23739 23735 23598 23759 23761
spec 6546 23695 6547
subst 23734 23736 23599 23762 23763
refl 23730
law 23765
subst 23733 23729 23599 23764 23766
spec 6546 23696 6547
subst 23728 23730 23600 23767 23768
refl 23724
law 23770
subst 23727 23723 23600 23769 23771
spec 6546 23697 6547
subst 23722 23724 23601 23772 23773
refl 23718
law 23775
subst 23721 23717 23601 23774 23776
spec 6546 23698 6547
subst 23716 23718 23602 23777 23778
refl 23712
law 23780
subst 23715 23711 23602 23779 23781
spec 6546 23699 6547
subst 23710 23712 23603 23782 23783
+ 9928 17310
+ 121 23785
+ 9968 17320
+ 228 23787
= 23788 605
= 23787 1
+ 51 15879
+ 51 23791
+ 51 23792
+ 51 23793
+ 51 23794
+ 51 23795
+ 51 23796
+ 121 23797
+ 51 15899
+ 51 23799
+ 51 23800
+ 51 23801
+ 51 23802
+ 51 23803
+ 51 23804
+ 228 23805
= 23806 1
+ 121 23796
+ 51 23808
+ 228 23804
+ 51 23810
= 23811 212
= 23810 1
+ 121 23795
+ 51 23814
+ 228 23803
+ 51 23816
= 23817 212
= 23816 1
+ 121 23794
+ 51 23820
+ 228 23802
+ 51 23822
= 23823 212
= 23822 1
+ 121 23793
+ 51 23826
+ 228 23801
+ 51 23828
= 23829 212
= 23828 1
+ 121 23792
+ 51 23832
+ 228 23800
+ 51 23834
= 23835 212
= 23834 1
+ 121 23791
+ 51 23838
+ 228 23799
+ 51 23840
= 23841 212
= 23840 1
+ 51 15973
+ 51 15975
= 23845 212
refl 23844
law 23847
subst 23846 15973 15634 16055 23848
spec 6546 15879 6547
subst 23843 23844 23694 23849 23850
refl 23839
law 23852
subst 23842 23838 23694 23851 23853
spec 6546 23791 6547
subst 23837 23839 23695 23854 23855
refl 23833
law 23857
subst 23836 23832 23695 23856 23858
spec 6546 23792 6547
subst 23831 23833 23696 23859 23860
refl 23827
law 23862
subst 23830 23826 23696 23861 23863
spec 6546 23793 6547
subst 23825 23827 23697 23864 23865
refl 23821
law 23867
subst 23824 23820 23697 23866 23868
spec 6546 23794 6547
subst 23819 23821 23698 23869 23870
refl 23815
law 23872
subst 23818 23814 23698 23871 23873
spec 6546 23795 6547
subst 23813 23815 23699 23874 23875
refl 23809
law 23877
subst 23812 23808 23699 23876 23878
spec 6546 23796 6547
subst 23807 23809 23700 23879 23880
+ 9927 17310
+ 121 23882
+ 9967 17320
+ 228 23884
= 23885 605
= 23884 1
+ 51 16121
+ 51 23888
+ 51 23889
+ 51 23890
+ 51 23891
+ 51 23892
+ 51 23893
+ 121 23894
+ 51 16138
+ 51 23896
+ 51 23897
+ 51 23898
+ 51 23899
+ 51 23900
+ 51 23901
+ 228 23902
= 23903 1
+ 121 23893
+ 51 23905
+ 228 23901
+ 51 23907
= 23908 212
= 23907 1
+ 121 23892
+ 51 23911
+ 228 23900
+ 51 23913
= 23914 212
= 23913 1
+ 121 23891
+ 51 23917
+ 228 23899
+ 51 23919
= 23920 212
= 23919 1
+ 121 23890
+ 51 23923
+ 228 23898
+ 51 23925
= 23926 212
= 23925 1
+ 121 23889
+ 51 23929
+ 228 23897
+ 51 23931
= 23932 212
= 23931 1
+ 121 23888
+ 51 23935
+ 228 23896
+ 51 23937
= 23938 212
= 23937 1
+ 51 16212
+ 51 16214
= 23942 212
refl 23941
law 23944
subst 23943 16212 15879 16294 23945
spec 6546 16121 6547
subst 23940 23941 23791 23946 23947
refl 23936
law 23949
subst 23939 23935 23791 23948 23950
spec 6546 23888 6547
subst 23934 23936 23792 23951 23952
refl 23930
law 23954
subst 23933 23929 23792 23953 23955
spec 6546 23889 6547
subst 23928 23930 23793 23956 23957
refl 23924
law 23959
subst 23927 23923 23793 23958 23960
spec 6546 23890 6547
subst 23922 23924 23794 23961 23962
refl 23918
law 23964
subst 23921 23917 23794 23963 23965
spec 6546 23891 6547
subst 23916 23918 23795 23966 23967
refl 23912
law 23969
subst 23915 23911 23795 23968 23970
spec 6546 23892 6547
subst 23910 23912 23796 23971 23972
refl 23906
law 23974
subst 23909 23905 23796 23973 23975
spec 6546 23893 6547
subst 23904 23906 23797 23976 23977
+ 5792 17310
+ 121 23979
+ 5808 17320
+ 228 23981
= 23982 605
= 23981 1
+ 51 16361
+ 51 23985
+ 51 23986
+ 51 23987
+ 51 23988
+ 51 23989
+ 51 23990
+ 121 23991
+ 51 16379
+ 51 23993
+ 51 23994
+ 51 23995
+ 51 23996
+ 51 23997
+ 51 23998
+ 228 23999
= 24000 1
+ 121 23990
+ 51 24002
+ 228 23998
+ 51 24004
= 24005 212
= 24004 1
+ 121 23989
+ 51 24008
+ 228 23997
+ 51 24010
= 24011 212
= 24010 1
+ 121 23988
+ 51 24014
+ 228 23996
+ 51 24016
= 24017 212
= 24016 1
+ 121 23987
+ 51 24020
+ 228 23995
+ 51 24022
= 24023 212
= 24022 1
+ 121 23986
+ 51 24026
+ 228 23994
+ 51 24028
= 24029 212
= 24028 1
+ 121 23985
+ 51 24032
+ 228 23993
+ 51 24034
= 24035 212
= 24034 1
+ 51 16453
+ 51 16455
= 24039 212
refl 24038
law 24041
subst 24040 16453 16121 16521 24042
spec 6546 16361 6547
subst 24037 24038 23888 24043 24044
refl 24033
law 24046
subst 24036 24032 23888 24045 24047
spec 6546 23985 6547
subst 24031 24033 23889 24048 24049
refl 24027
law 24051
subst 24030 24026 23889 24050 24052
spec 6546 23986 6547
subst 24025 24027 23890 24053 24054
refl 24021
law 24056
subst 24024 24020 23890 24055 24057
spec 6546 23987 6547
subst 24019 24021 23891 24058 24059
refl 24015
law 24061
subst 24018 24014 23891 24060 24062
spec 6546 23988 6547
subst 24013 24015 23892 24063 24064
refl 24009
law 24066
subst 24012 24008 23892 24065 24067
spec 6546 23989 6547
subst 24007 24009 23893 24068 24069
refl 24003
law 24071
subst 24006 24002 23893 24070 24072
spec 6546 23990 6547
subst 24001 24003 23894 24073 24074
+ 5791 17310
+ 121 24076
+ 5807 17320
+ 228 24078
= 24079 605
= 24078 1
+ 51 16589
+ 51 24082
+ 51 24083
+ 51 24084
+ 51 24085
+ 51 24086
+ 51 24087
+ 121 24088
+ 51 16608
+ 51 24090
+ 51 24091
+ 51 24092
+ 51 24093
+ 51 24094
+ 51 24095
+ 228 24096
= 24097 1
+ 121 24087
+ 51 24099
+ 228 24095
+ 51 24101
= 24102 212
= 24101 1
+ 121 24086
+ 51 24105
+ 228 24094
+ 51 24107
= 24108 212
= 24107 1
+ 121 24085
+ 51 24111
+ 228 24093
+ 51 24113
= 24114 212
= 24113 1
+ 121 24084
+ 51 24117
+ 228 24092
+ 51 24119
= 24120 212
= 24119 1
+ 121 24083
+ 51 24123
+ 228 24091
+ 51 24125
= 24126 212
= 24125 1
+ 121 24082
+ 51 24129
+ 228 24090
+ 51 24131
= 24132 212
= 24131 1
+ 51 16682
+ 51 16684
= 24136 212
refl 24135
law 24138
subst 24137 16682 16361 16761 24139
spec 6546 16589 6547
subst 24134 24135 23985 24140 24141
refl 24130
law 24143
subst 24133 24129 23985 24142 24144
spec 6546 24082 6547
subst 24128 24130 23986 24145 24146
refl 24124
law 24148
subst 24127 24123 23986 24147 24149
spec 6546 24083 6547
subst 24122 24124 23987 24150 24151
refl 24118
law 24153
subst 24121 24117 23987 24152 24154
spec 6546 24084 6547
subst 24116 24118 23988 24155 24156
refl 24112
law 24158
subst 24115 24111 23988 24157 24159
spec 6546 24085 6547
subst 24110 24112 23989 24160 24161
refl 24106
law 24163
subst 24109 24105 23989 24162 24164
spec 6546 24086 6547
subst 24104 24106 23990 24165 24166
refl 24100
law 24168
subst 24103 24099 23990 24167 24169
spec 6546 24087 6547
subst 24098 24100 23991 24170 24171
+ 121 17310
+ 121 24173
+ 228 17320
+ 228 24175
= 24176 605
= 24175 1
+ 121 17309
+ 51 24179
+ 228 17319
+ 51 24181
= 24182 212
= 24181 1
+ 121 17308
+ 51 24185
+ 228 17318
+ 51 24187
= 24188 212
= 24187 1
+ 121 17307
+ 51 24191
+ 228 17317
+ 51 24193
= 24194 212
= 24193 1
+ 121 17306
+ 51 24197
+ 228 17316
+ 51 24199
= 24200 212
= 24199 1
+ 121 17305
+ 51 24203
+ 228 17315
+ 51 24205
= 24206 212
= 24205 1
+ 121 17304
+ 51 24209
+ 228 17314
+ 51 24211
= 24212 212
= 24211 1
+ 51 16883
+ 51 16885
= 24216 212
refl 24215
law 24218
subst 24217 16883 16589 16962 24219
spec 6546 13025 6547
subst 24214 24215 24082 24220 24221
refl 24210
law 24223
subst 24213 24209 24082 24222 24224
spec 6546 17304 6547
subst 24208 24210 24083 24225 24226
refl 24204
law 24228
subst 24207 24203 24083 24227 24229
spec 6546 17305 6547
subst 24202 24204 24084 24230 24231
refl 24198
law 24233
subst 24201 24197 24084 24232 24234
spec 6546 17306 6547
subst 24196 24198 24085 24235 24236
refl 24192
law 24238
subst 24195 24191 24085 24237 24239
spec 6546 17307 6547
subst 24190 24192 24086 24240 24241
refl 24186
law 24243
subst 24189 24185 24086 24242 24244
spec 6546 17308 6547
subst 24184 24186 24087 24245 24246
refl 24180
law 24248
subst 24183 24179 24087 24247 24249
spec 6546 17309 6547
subst 24178 24180 24088 24250 24251
refl 24174
law 24253
subst 24177 24173 24088 24252 24254
spec 7202 17310 7208
subst 24081 24174 24089 24255 24256
subst 24081 24089 23991 24172 24257
refl 24077
law 24259
subst 24080 24076 23991 24258 24260
spec 7217 17310 7218
subst 23984 24077 23992 24261 24262
subst 23984 23992 23894 24075 24263
refl 23980
law 24265
subst 23983 23979 23894 24264 24266
spec 17035 17310 17036
subst 23887 23980 23895 24267 24268
subst 23887 23895 23797 23978 24269
refl 23883
law 24271
subst 23886 23882 23797 24270 24272
spec 17045 17310 17046
subst 23790 23883 23798 24273 24274
subst 23790 23798 23700 23881 24275
refl 23786
law 24277
subst 23789 23785 23700 24276 24278
spec 17055 17310 17056
subst 23693 23786 23701 24279 24280
subst 23693 23701 23603 23784 24281
refl 23689
law 24283
subst 23692 23688 23603 24282 24284
spec 17065 17310 17066
subst 23596 23689 23604 24285 24286
subst 23596 23604 23506 23687 24287
refl 23592
law 24289
subst 23595 23591 23506 24288 24290
spec 17075 17310 17076
subst 23499 23592 23507 24291 24292
subst 23499 23507 23409 23590 24293
refl 23495
law 24295
subst 23498 23494 23409 24294 24296
spec 17085 17310 17086
subst 23402 23495 23410 24297 24298
subst 23402 23410 23312 23493 24299
refl 23398
law 24301
subst 23401 23397 23312 24300 24302
spec 17095 17310 17096
subst 23305 23398 23313 24303 24304
subst 23305 23313 23215 23396 24305
refl 23301
law 24307
subst 23304 23300 23215 24306 24308
spec 17105 17310 17106
subst 23208 23301 23216 24309 24310
subst 23208 23216 23118 23299 24311
refl 23204
law 24313
subst 23207 23203 23118 24312 24314
spec 17115 17310 17116
subst 23111 23204 23119 24315 24316
subst 23111 23119 23021 23202 24317
refl 23107
law 24319
subst 23110 23106 23021 24318 24320
spec 17125 17310 17126
subst 23014 23107 23022 24321 24322
subst 23014 23022 22924 23105 24323
refl 23010
law 24325
subst 23013 23009 22924 24324 24326
spec 17135 17310 17136
subst 22917 23010 22925 24327 24328
subst 22917 22925 22827 23008 24329
refl 22913
law 24331
subst 22916 22912 22827 24330 24332
spec 17145 17310 17146
subst 22820 22913 22828 24333 24334
subst 22820 22828 22738 22911 24335
refl 22816
law 24337
subst 22819 22815 22738 24336 24338
spec 17155 17310 17156
subst 22731 22816 22739 24339 24340
subst 22731 22739 22649 22814 24341
refl 22727
law 24343
subst 22730 22726 22649 24342 24344
spec 17165 17310 17166
subst 22642 22727 22650 24345 24346
subst 22642 22650 13288 22725 24347
refl 22638
law 24349
subst 22641 22637 13288 24348 24350
spec 17175 17310 17176
subst 22636 22638 13309 24351 24352
subst 22636 13309 13173 13380 24353
+ 9941 20744
+ 9981 20756
= 24356 17173
= 20756 1
+ 13025 5189
+ 13038 5189
= 24360 1
+ 13024 5189
+ 1 24362
+ 4946 5189
+ 5 24364
= 24365 8
= 24364 1
+ 13023 5189
+ 1 24368
+ 4945 5189
+ 5 24370
= 24371 8
= 24370 1
+ 13022 5189
+ 1 24374
+ 4944 5189
+ 5 24376
= 24377 8
= 24376 1
+ 13021 5189
+ 1 24380
+ 4943 5189
+ 5 24382
= 24383 8
= 24382 1
+ 13020 5189
+ 1 24386
+ 4034 5189
+ 5 24388
= 24389 8
= 24388 1
+ 953 5189
+ 1 24392
+ 846 5189
+ 5 24394
= 24395 8
= 24394 1
+ 1 18202
+ 5 18204
= 24399 8
refl 24398
law 24401
subst 24400 18202 18098 18266 24402
spec 18282 5189 18283
subst 24397 24398 18115 24403 24404
subst 24397 18115 17996 18179 24405
refl 24393
law 24407
subst 24396 24392 17996 24406 24408
spec 18292 5189 18293
subst 24391 24393 18013 24409 24410
subst 24391 18013 17885 18077 24411
refl 24387
law 24413
subst 24390 24386 17885 24412 24414
spec 18302 5189 18303
subst 24385 24387 17902 24415 24416
subst 24385 17902 17770 17973 24417
refl 24381
law 24419
subst 24384 24380 17770 24418 24420
spec 18312 5189 18313
subst 24379 24381 17791 24421 24422
subst 24379 17791 17655 17862 24423
refl 24375
law 24425
subst 24378 24374 17655 24424 24426
spec 18322 5189 18323
subst 24373 24375 17676 24427 24428
subst 24373 17676 17540 17747 24429
refl 24369
law 24431
subst 24372 24368 17540 24430 24432
spec 18332 5189 18333
subst 24367 24369 17561 24433 24434
subst 24367 17561 17425 17632 24435
refl 24363
law 24437
subst 24366 24362 17425 24436 24438
spec 18342 5189 18343
subst 24361 24363 17446 24439 24440
subst 24361 17446 17310 17517 24441
+ 13025 4004
+ 13038 4004
= 24444 18340
refl 24443
law 24446
subst 24445 4004 5189 5351 24447
+ 1 4004
= 20756 24449
= 20755 1
= 20755 64
refl 20743
law 24453
subst 24452 5703 17184 18436 24454
subst 24451 18461 13025 18563 24455
refl 20744
law 24457
subst 24450 20743 13025 24456 24458
subst 24358 24443 24359 24448 24459
subst 24358 24359 17310 24442 24460
refl 24355
law 24462
subst 24357 20744 17310 24461 24463
+ 1 20756
= 20757 24465
refl 20745
law 24467
subst 24466 5702 9941 20163 24468
subst 22633 24355 22634 24464 24469
subst 22633 22634 13173 24354 24470
refl 22630
law 24472
subst 22632 20745 13173 24471 24473
+ 1 20757
= 20758 24475
= 20726 1
+ 21782 51
+ 21786 51
= 24479 1
+ 20211 51
+ 51 24481
+ 21785 51
+ 51 24483
= 24484 212
= 24483 1
+ 51 20214
+ 51 20216
= 24488 212
refl 24487
law 24490
subst 24489 20214 20211 20324 24491
spec 22608 51 22609
subst 24486 24487 21782 24492 24493
refl 24482
law 24495
subst 24485 24481 21782 24494 24496
spec 22617 51 22618
subst 24480 24482 21783 24497 24498
s 21782
= 1 24479
+ 21782 0
s 24502
+ 21786 0
s 24504
= 24505 178
add0 21782
law 24507
refl 24503
law 24509
subst 24506 24502 21782 24508 24510
addS 21782 0
law 24512
subst 24480 24503 24500 24511 24513
refl 24478
law 24515
subst 24501 24478 24500 24514 24516
= 20726 178
= 543 1
* 9467 9368
* 9472 9373
= 24521 1
+ 9368 5738
+ 9373 5853
= 24524 1
+ 9367 5738
+ 51 24526
+ 9372 5853
+ 51 24528
= 24529 212
= 24528 1
+ 5792 5738
+ 51 24532
+ 5808 5853
+ 51 24534
= 24535 212
= 24534 1
+ 5791 5738
+ 121 24538
+ 5807 5853
+ 228 24540
= 24541 605
spec 7202 5738 7208
refl 24539
law 24544
subst 24542 24538 5740 24543 24545
spec 7217 5738 7218
subst 24537 24539 5741 24546 24547
refl 24533
law 24549
subst 24536 24532 5741 24548 24550
spec 20423 5738 20424
subst 24531 24533 20211 24551 24552
refl 24527
law 24554
subst 24530 24526 20211 24553 24555
spec 20432 5738 20433
subst 24525 24527 21782 24556 24557
+ 20556 20474
+ 20558 20476
= 24560 1
+ 9368 20474
+ 9373 20476
= 24563 20430
refl 24562
law 24565
subst 24564 20474 5738 20518 24566
= 24560 20522
refl 24559
law 24569
subst 24568 20556 9368 20600 24570
subst 24561 24562 24523 24567 24571
spec 20629 9368 20630
subst 24522 24559 24523 24572 24573
subst 24522 24523 21782 24558 24574
* 9467 527
* 9472 542
= 24577 20627
= 542 1
+ 5792 201
+ 5808 201
= 24581 7215
refl 24580
law 24583
subst 24582 201 849 899 24584
= 542 1911
refl 527
law 24587
subst 24586 483 5792 20675 24588
subst 24579 24580 21699 24585 24589
subst 24579 21699 9368 21725 24590
refl 24576
law 24592
subst 24578 527 9368 24591 24593
* 1 542
= 543 24595
refl 528
law 24597
subst 24596 226 9467 9841 24598
subst 24519 24576 24520 24594 24599
subst 24519 24520 21782 24575 24600
refl 3597
law 24602
subst 24518 528 21782 24601 24603
subst 24477 24500 24478 24517 24604
subst 24477 24478 21783 24499 24605
refl 20746
law 24607
subst 24476 3597 21783 24606 24608
subst 20759 22630 21784 24474 24609
subst 20759 21784 20769 22629 24610
subst 20759 20769 20748 21781 24611
mp 20749 20754 24612
intro 24613
subst 20742 227 106 414 24614
mp 20736 414 24615
intro 24616
gen 24617
mp 342 414 24618
intro 24619
dne 24620
subst 20731 297 202 20732 24621
subst 1010 346 293 20725 24622
subst 950 202 951 1006 24623
subst 844 293 825 944 24624
mp 829 840 24625
intro 24626
intro 24627
intro 24628
gen 24629
gen 24630
gen 24631
gen 24632
mp 355 20724 24633
intro 24634
= 25 106
imp 24636 83
all 24637
imp 24638 83
imp 24639 83
imp 115 83
imp 24641 515
spec 224 5 414
spec 24642 17 24643
= 327 142
imp 24645 83
all 24646
imp 24647 83
spec 166 70 414
+ 69 1
= 24650 142
imp 24651 83
all 24652
imp 24653 83
s 140
+ 24655 1
* 106 17
= 24656 24657
imp 24658 83
all 24659
imp 24660 83
+ 24657 1
= 24662 5
imp 24663 83
all 24664
imp 24665 83
= 24656 5
imp 24667 83
all 24668
imp 24669 83
imp 24666 24670
imp 24661 24671
* 228 106
s 24673
+ 24674 1
= 24675 17
imp 24676 83
all 24677
imp 24678 83
= 24675 5
imp 24680 83
all 24681
imp 24682 83
imp 102 24683
imp 24679 24684
all 24685
s 70
spec 119 24687 414
spec 24686 59 24688
spec 24672 70 24689
mp 331 24690 414
= 107 121
imp 24692 83
all 24693
imp 24694 83
= 24662 265
imp 24696 83
all 24697
imp 24698 83
imp 102 24699
imp 24695 24700
= 122 228
imp 24702 83
all 24703
imp 24704 83
= 141 8574
imp 24706 83
all 24707
imp 24708 83
imp 102 24709
imp 24705 24710
all 24711
= 605 106
imp 24713 83
all 24714
imp 24715 83
* 228 17
+ 24717 1
= 24718 142
imp 24719 83
all 24720
imp 24721 83
imp 102 24722
imp 24716 24723
all 24724
all 24725
spec 151 5 414
spec 24726 17 24727
spec 24712 1 24728
spec 24701 1 24729
mp 24639 24730 414
spec 86 1 414
mp 86 24731 24732
mp 24654 24691 24733
mp 24648 24649 24734
intro 24735
mp 24640 24644 24736
intro 24737
gen 24738
gen 24739
gen 24740
mp 339 24635 24741
intro 24742
imp 788 83
all 24744
spec 313 17 414
= 482 357
= 1 106
= 5 0
imp 24749 83
imp 272 24750
= 212 201
imp 24752 83
all 24753
imp 24754 83
+ 202 0
= 24756 357
imp 24757 83
imp 24755 24758
imp 24759 83
= 154 201
imp 24761 83
all 24762
imp 24763 83
+ 482 5
= 24765 357
imp 24766 83
imp 24764 24767
imp 24768 83
= 250 201
imp 24770 83
all 24771
imp 24772 83
+ 709 17
= 24774 485
imp 24775 83
imp 24773 24776
imp 24777 83
= 294 485
imp 24779 83
imp 292 24780
imp 24781 83
imp 24782 275
imp 24778 24783
= 227 201
imp 24785 83
all 24786
imp 24787 83
* 201 121
+ 24789 106
= 24790 496
imp 24791 83
imp 24788 24792
imp 24793 83
= 294 496
imp 24795 83
imp 292 24796
imp 24797 83
= 121 5
= 106 1
imp 24800 83
imp 24799 24801
imp 24802 83
imp 24798 24803
imp 24794 24804
all 24805
* 201 228
+ 24807 17
= 24808 5691
imp 24809 83
imp 24773 24810
imp 24811 83
= 294 5691
imp 24813 83
imp 292 24814
imp 24815 83
= 228 5
imp 24817 273
imp 24818 83
imp 24816 24819
imp 24812 24820
all 24821
all 24822
+ 731 307
* 565 24824
= 24774 24825
imp 24826 83
imp 24773 24827
imp 24828 83
= 294 24825
imp 24830 83
imp 292 24831
imp 24832 83
imp 24833 275
imp 24829 24834
all 24835
all 24836
all 24837
* 203 724
+ 24839 307
* 725 24840
= 256 24841
imp 24842 83
imp 254 24843
imp 24844 83
= 266 24841
imp 24846 83
imp 264 24847
imp 24848 83
imp 24849 275
imp 24845 24850
all 24851
all 24852
all 24853
all 24854
spec 282 357 414
spec 24855 201 24856
spec 24838 17 24857
spec 24823 5 24858
spec 24806 1 24859
spec 24784 0 24860
mp 24769 24861 414
spec 287 51 414
mp 24755 414 24863
+ 293 0
= 24865 1
subst 1019 202 953 1005 1003
+ 953 0
add0 953
law 24869
= 24865 19738
refl 24756
law 24872
subst 24871 202 953 1005 24873
subst 24866 24868 953 24870 24874
subst 24866 953 202 24867 24875
subst 24866 202 357 414 24876
mp 24757 24864 24877
intro 24878
mp 24760 24862 24879
mp 272 414 414
intro 24881
intro 24882
mp 24751 24880 24883
intro 24884
dne 24885
refl 17
law 24887
subst 24748 17 1 24886 24888
subst 764 1 17 24889 414
mp 24747 414 24890
intro 24891
gen 24892
mp 24745 24746 24893
intro 24894
dne 24895
intro 24896
gen 24897
gen 24898
gen 24899
mp 325 24743 24900
intro 24901
s 6
* 203 6
+ 24904 307
* 24903 24905
= 202 24906
imp 24907 83
all 24908
imp 24909 83
imp 313 24910
all 24911
* 203 0
+ 24913 307
* 51 24914
= 202 24915
imp 24916 83
all 24917
imp 24918 83
ind 313
* 201 201
= 24921 24915
spec 24917 201 414
= 24921 1
= 1 24915
= 24915 1
* 51 2903
= 24927 1
* 51 1914
+ 1616 24929
= 24930 1
+ 51 24929
= 24932 212
= 24929 1
* 51 849
+ 1616 24935
= 24936 1
+ 51 24935
= 24938 212
= 24935 1
+ 1616 1616
= 24941 1
+ 51 1616
= 24943 212
refl 24943
law 24945
subst 24944 1616 51 1713 24946
+ 1 1616
= 24941 24948
refl 24941
law 24950
subst 24949 1616 51 1713 24951
subst 24942 24943 849 24947 24952
spec 1720 51 1721
subst 24940 24941 849 24953 24954
refl 24938
law 24956
subst 24939 24935 849 24955 24957
+ 1 24935
= 24936 24959
refl 24936
law 24961
subst 24960 1616 51 1713 24962
subst 24937 24938 1914 24958 24963
spec 1720 849 1721
subst 24934 24936 1914 24964 24965
refl 24932
law 24967
subst 24933 24929 1914 24966 24968
+ 1 24929
= 24930 24970
refl 24930
law 24972
subst 24971 1616 51 1713 24973
subst 24931 24932 2903 24969 24974
spec 1720 1914 1721
subst 24928 24930 2903 24975 24976
= 24915 55
= 24914 1
+ 0 2903
spec 3 2903 414
+ 0 307
= 24982 2
refl 24982
law 24984
subst 24983 307 2903 3166 24985
= 24914 3548
= 24913 1
* 1914 0
mul0 1914
law 24990
* 1 0
= 24913 24992
refl 24913
law 24994
subst 24993 203 1914 2056 24995
subst 24988 24989 0 24991 24996
refl 24914
law 24998
subst 24987 24913 0 24997 24999
subst 24979 24982 24980 24986 25000
subst 24979 24980 2903 24981 25001
refl 24915
law 25003
subst 24978 24914 2903 25002 25004
subst 24926 24927 2903 24977 25005
subst 24925 24915 2903 25006 25004
* 849 849
= 25008 1
+ 849 849
spec 2031 849 2032
+ 24935 24935
= 25012 1
+ 849 24935
= 25014 2029
refl 25014
law 25016
subst 25015 24935 849 24955 25017
= 25012 24959
refl 25012
law 25020
subst 25019 24935 849 24955 25021
subst 25013 25014 25010 25018 25022
spec 928 849 935
subst 25009 25012 25010 25023 25024
subst 25009 25010 2903 25011 25025
* 849 201
= 25027 926
refl 25027
law 25029
subst 25028 201 849 899 25030
= 24921 951
refl 24921
law 25033
subst 25032 201 849 899 25034
subst 24924 25027 25008 25031 25035
subst 24924 25008 2903 25026 25036
subst 24924 2903 24915 25007 25037
mp 24922 24923 25038
intro 25039
mp 24919 24920 25040
+ 378 307
* 377 25042
= 202 25043
imp 25044 83
all 25045
imp 25046 83
+ 204 1023
+ 1 25048
* 201 25049
= 25050 24906
spec 25045 25049 414
+ 295 1023
+ 5 25053
* 201 25054
= 25055 1
* 201 25048
+ 202 25057
* 201 25053
+ 293 25059
= 25060 1
+ 309 25057
+ 316 25059
= 25063 1
+ 5 4027
+ 5 25065
+ 5 25066
+ 5 25067
+ 5 25068
+ 5 25069
+ 51 25070
+ 51 25071
+ 51 25072
+ 51 25073
+ 51 25074
+ 51 25075
+ 51 25076
+ 51 25077
+ 51 25078
+ 51 25079
+ 51 25080
+ 51 25081
+ 51 25082
+ 51 25083
= 1 25043
= 25043 1
* 4364 17891
+ 51 1070
+ 51 25088
* 1063 25089
= 25090 1
+ 51 25067
+ 51 25092
+ 51 25093
+ 51 25094
+ 51 25095
+ 51 25096
+ 51 25097
+ 17891 25098
+ 51 1141
+ 51 25100
+ 25089 25101
= 25102 1
+ 17890 25098
+ 51 25104
+ 25088 25101
+ 51 25106
= 25107 212
= 25106 1
+ 17889 25098
+ 51 25110
+ 1070 25101
+ 51 25112
= 25113 212
= 25112 1
+ 4038 25098
+ 51 25116
+ 1069 25101
+ 51 25118
= 25119 212
= 25118 1
+ 4037 25098
+ 51 25122
+ 1068 25101
+ 51 25124
= 25125 212
= 25124 1
+ 4036 25098
+ 51 25128
+ 1067 25101
+ 51 25130
= 25131 212
= 25130 1
+ 4035 25098
+ 51 25134
+ 1066 25101
+ 51 25136
= 25137 212
= 25136 1
+ 4034 25098
+ 51 25140
+ 1065 25101
+ 51 25142
= 25143 212
= 25142 1
+ 51 25069
+ 51 25146
+ 51 25147
+ 51 25148
+ 51 25149
+ 51 25150
+ 51 25151
+ 5 25152
+ 17 1049
+ 51 25154
+ 51 25155
+ 51 25156
+ 51 25157
+ 51 25158
+ 51 25159
+ 51 25160
+ 17 25161
= 25162 1
+ 5 25151
+ 51 25164
+ 17 25160
+ 51 25166
= 25167 212
= 25166 1
+ 5 25150
+ 51 25170
+ 17 25159
+ 51 25172
= 25173 212
= 25172 1
+ 5 25149
+ 51 25176
+ 17 25158
+ 51 25178
= 25179 212
= 25178 1
+ 5 25148
+ 51 25182
+ 17 25157
+ 51 25184
= 25185 212
= 25184 1
+ 5 25147
+ 51 25188
+ 17 25156
+ 51 25190
= 25191 212
= 25190 1
+ 5 25146
+ 51 25194
+ 17 25155
+ 51 25196
= 25197 212
spec 4338 25069 4343
refl 25195
law 25200
subst 25198 25194 25071 25199 25201
spec 4338 25146 4343
subst 25193 25195 25072 25202 25203
refl 25189
law 25205
subst 25192 25188 25072 25204 25206
spec 4338 25147 4343
subst 25187 25189 25073 25207 25208
refl 25183
law 25210
subst 25186 25182 25073 25209 25211
spec 4338 25148 4343
subst 25181 25183 25074 25212 25213
refl 25177
law 25215
subst 25180 25176 25074 25214 25216
spec 4338 25149 4343
subst 25175 25177 25075 25217 25218
refl 25171
law 25220
subst 25174 25170 25075 25219 25221
spec 4338 25150 4343
subst 25169 25171 25076 25222 25223
refl 25165
law 25225
subst 25168 25164 25076 25224 25226
spec 4338 25151 4343
subst 25163 25165 25077 25227 25228
+ 846 25098
+ 5 25230
+ 1064 25101
+ 17 25232
= 25233 25
= 25232 1
+ 51 25068
+ 51 25236
+ 51 25237
+ 51 25238
+ 51 25239
+ 51 25240
+ 51 25241
+ 5 25242
+ 17 1056
= 25244 1
+ 5 25241
+ 51 25246
+ 17 1055
+ 51 25248
= 25249 212
= 25248 1
+ 5 25240
+ 51 25252
+ 17 1054
+ 51 25254
= 25255 212
= 25254 1
+ 5 25239
+ 51 25258
+ 17 1053
+ 51 25260
= 25261 212
= 25260 1
+ 5 25238
+ 51 25264
+ 17 1052
+ 51 25266
= 25267 212
= 25266 1
+ 5 25237
+ 51 25270
+ 17 1051
+ 51 25272
= 25273 212
= 25272 1
+ 5 25236
+ 51 25276
+ 17 1050
+ 51 25278
= 25279 212
spec 4338 25068 4343
refl 25277
law 25282
subst 25280 25276 25146 25281 25283
spec 4338 25236 4343
subst 25275 25277 25147 25284 25285
refl 25271
law 25287
subst 25274 25270 25147 25286 25288
spec 4338 25237 4343
subst 25269 25271 25148 25289 25290
refl 25265
law 25292
subst 25268 25264 25148 25291 25293
spec 4338 25238 4343
subst 25263 25265 25149 25294 25295
refl 25259
law 25297
subst 25262 25258 25149 25296 25298
spec 4338 25239 4343
subst 25257 25259 25150 25299 25300
refl 25253
law 25302
subst 25256 25252 25150 25301 25303
spec 4338 25240 4343
subst 25251 25253 25151 25304 25305
refl 25247
law 25307
subst 25250 25246 25151 25306 25308
spec 4338 25241 4343
subst 25245 25247 25152 25309 25310
+ 5 25098
+ 5 25312
+ 17 25101
+ 17 25314
= 25315 25
= 25314 1
+ 5 25097
+ 51 25318
+ 17 25100
+ 51 25320
= 25321 212
= 25320 1
+ 5 25096
+ 51 25324
+ 51 1142
= 25326 212
= 1142 1
+ 5 25095
+ 51 25329
= 1153 212
= 1152 1
+ 5 25094
+ 51 25333
= 1159 212
= 1158 1
+ 5 25093
+ 51 25337
= 1165 212
= 1164 1
+ 5 25092
+ 51 25341
= 1171 212
spec 4338 25067 4343
refl 25342
law 25345
subst 25343 25341 25236 25344 25346
spec 4338 25092 4343
subst 25340 25342 25237 25347 25348
refl 25338
law 25350
subst 25339 25337 25237 25349 25351
spec 4338 25093 4343
subst 25336 25338 25238 25352 25353
refl 25334
law 25355
subst 25335 25333 25238 25354 25356
spec 4338 25094 4343
subst 25332 25334 25239 25357 25358
refl 25330
law 25360
subst 25331 25329 25239 25359 25361
spec 4338 25095 4343
subst 25328 25330 25240 25362 25363
refl 25325
law 25365
subst 25327 25324 25240 25364 25366
spec 4338 25096 4343
subst 25323 25325 25241 25367 25368
refl 25319
law 25370
subst 25322 25318 25241 25369 25371
spec 4338 25097 4343
subst 25317 25319 25242 25372 25373
refl 25313
law 25375
subst 25316 25312 25242 25374 25376
spec 4064 25098 4070
subst 25235 25313 25243 25377 25378
subst 25235 25243 25152 25311 25379
refl 25231
law 25381
subst 25234 25230 25152 25380 25382
spec 4077 25098 4078
subst 25145 25231 25153 25383 25384
subst 25145 25153 25077 25229 25385
refl 25141
law 25387
subst 25144 25140 25077 25386 25388
spec 4086 25098 4087
subst 25139 25141 25078 25389 25390
refl 25135
law 25392
subst 25138 25134 25078 25391 25393
spec 4095 25098 4096
subst 25133 25135 25079 25394 25395
refl 25129
law 25397
subst 25132 25128 25079 25396 25398
spec 4104 25098 4105
subst 25127 25129 25080 25399 25400
refl 25123
law 25402
subst 25126 25122 25080 25401 25403
spec 4113 25098 4114
subst 25121 25123 25081 25404 25405
refl 25117
law 25407
subst 25120 25116 25081 25406 25408
+ 1070 1
+ 51 4111
= 25410 25411
spec 1352 4038 1353
spec 25412 25098 25413
subst 25115 25117 25082 25409 25414
refl 25111
law 25416
subst 25114 25110 25082 25415 25417
+ 25088 1
+ 51 25410
= 25419 25420
spec 1352 17889 1353
spec 25421 25098 25422
subst 25109 25111 25083 25418 25423
refl 25105
law 25425
subst 25108 25104 25083 25424 25426
+ 25089 1
+ 51 25419
= 25428 25429
spec 1352 17890 1353
spec 25430 25098 25431
subst 25103 25105 25084 25427 25432
* 51 17891
* 929 17891
+ 25434 25435
* 51 25089
* 1062 25089
+ 25437 25438
= 25439 1
+ 17891 25435
+ 25089 25438
= 25442 25428
= 25438 1
+ 17891 4027
+ 25089 1045
= 25446 1
+ 17890 4027
+ 51 25448
+ 25088 1045
+ 51 25450
= 25451 212
= 25450 1
+ 17889 4027
+ 51 25454
+ 1070 1045
+ 51 25456
= 25457 212
= 25456 1
+ 4038 4027
+ 51 25460
+ 1069 1045
+ 51 25462
= 25463 212
= 25462 1
+ 4037 4027
+ 51 25466
+ 1068 1045
+ 51 25468
= 25469 212
= 25468 1
+ 4036 4027
+ 51 25472
+ 1067 1045
+ 51 25474
= 25475 212
= 25474 1
+ 4035 4027
+ 51 25478
+ 1066 1045
+ 51 25480
= 25481 212
= 25480 1
+ 4034 4027
+ 51 25484
+ 1065 1045
+ 51 25486
= 25487 212
= 25486 1
+ 846 4027
+ 5 25490
+ 1064 1045
+ 17 25492
= 25493 25
spec 4064 4027 4070
refl 25491
law 25496
subst 25494 25490 25066 25495 25497
spec 4077 4027 4078
subst 25489 25491 25067 25498 25499
refl 25485
law 25501
subst 25488 25484 25067 25500 25502
spec 4086 4027 4087
subst 25483 25485 25092 25503 25504
refl 25479
law 25506
subst 25482 25478 25092 25505 25507
spec 4095 4027 4096
subst 25477 25479 25093 25508 25509
refl 25473
law 25511
subst 25476 25472 25093 25510 25512
spec 4104 4027 4105
subst 25471 25473 25094 25513 25514
refl 25467
law 25516
subst 25470 25466 25094 25515 25517
spec 4113 4027 4114
subst 25465 25467 25095 25518 25519
refl 25461
law 25521
subst 25464 25460 25095 25520 25522
spec 25412 4027 25413
subst 25459 25461 25096 25523 25524
refl 25455
law 25526
subst 25458 25454 25096 25525 25527
spec 25421 4027 25422
subst 25453 25455 25097 25528 25529
refl 25449
law 25531
subst 25452 25448 25097 25530 25532
spec 25430 4027 25431
subst 25447 25449 25098 25533 25534
* 5 17891
+ 25434 25536
* 17 25089
+ 25437 25538
= 25539 1
+ 17891 25536
+ 25089 25538
= 25542 25428
= 25538 1
* 5 17890
+ 853 25545
* 17 25088
+ 855 25547
= 25548 1
+ 5 25545
+ 17 25547
= 25551 25
= 25547 1
* 5 17889
+ 853 25554
+ 855 1473
= 25556 1
+ 5 25554
+ 17 1473
= 25559 25
= 1473 1
+ 853 4118
= 1483 1
+ 5 4118
= 1488 25
refl 25564
law 25566
subst 25565 4118 4024 4205 25567
= 1483 4209
refl 25562
law 25570
subst 25569 853 5 861 25571
subst 25563 25564 4025 25568 25572
spec 873 4038 880
subst 25561 25562 4025 25573 25574
refl 25558
law 25576
subst 25560 25554 4025 25575 25577
+ 1 1473
= 25556 25579
refl 25555
law 25581
subst 25580 853 5 861 25582
subst 25557 25558 4026 25578 25583
spec 873 17889 880
subst 25553 25555 4026 25584 25585
refl 25550
law 25587
subst 25552 25545 4026 25586 25588
+ 1 25547
= 25548 25590
refl 25546
law 25592
subst 25591 853 5 861 25593
subst 25549 25550 4027 25589 25594
spec 873 17890 880
subst 25544 25546 4027 25595 25596
refl 25541
law 25598
subst 25543 25536 4027 25597 25599
+ 1 25538
= 25539 25601
= 25437 1
* 51 17890
+ 1616 25604
* 51 25088
+ 1616 25606
= 25607 1
+ 51 25604
+ 51 25606
= 25610 212
= 25606 1
* 51 17889
+ 1616 25613
+ 1616 1393
= 25615 1
+ 51 25613
+ 51 1393
= 25618 212
= 1393 1
+ 1616 4117
= 1618 1
+ 51 4117
= 1622 212
refl 25623
law 25625
subst 25624 4117 4038 4302 25626
+ 1 1617
= 1618 25628
refl 25621
law 25630
subst 25629 1616 51 1713 25631
subst 25622 25623 17889 25627 25632
spec 1720 4038 1721
subst 25620 25621 17889 25633 25634
refl 25617
law 25636
subst 25619 25613 17889 25635 25637
+ 1 1393
= 25615 25639
refl 25614
law 25641
subst 25640 1616 51 1713 25642
subst 25616 25617 17890 25638 25643
spec 1720 17889 1721
subst 25612 25614 17890 25644 25645
refl 25609
law 25647
subst 25611 25604 17890 25646 25648
+ 1 25606
= 25607 25650
refl 25605
law 25652
subst 25651 1616 51 1713 25653
subst 25608 25609 17891 25649 25654
spec 1720 17890 1721
subst 25603 25605 17891 25655 25656
refl 25537
law 25658
subst 25602 25434 17891 25657 25659
subst 25540 25541 25445 25600 25660
spec 4309 17891 4310
subst 25444 25537 25445 25661 25662
subst 25444 25445 25098 25535 25663
refl 25441
law 25665
subst 25443 25435 25098 25664 25666
+ 1 25438
= 25439 25668
refl 25436
law 25670
subst 25669 25434 17891 25657 25671
subst 25440 25441 25099 25667 25672
* 1063 1
+ 55 4307
= 25674 25675
spec 933 929 934
spec 25676 17891 25677
subst 25091 25436 25099 25673 25678
subst 25091 25099 25084 25433 25679
* 4364 24905
* 1063 25042
= 25682 25674
= 25042 1
+ 4037 2903
+ 1068 2903
= 25686 1
+ 4036 2903
+ 51 25688
+ 1067 2903
+ 51 25690
= 25691 212
= 25690 1
+ 4035 2903
+ 51 25694
+ 1066 2903
+ 51 25696
= 25697 212
= 25696 1
+ 51 4317
+ 51 3518
= 25701 212
refl 25700
law 25703
subst 25702 4317 4038 4440 25704
spec 4086 2903 4087
subst 25699 25700 17889 25705 25706
refl 25695
law 25708
subst 25698 25694 17889 25707 25709
spec 4095 2903 4096
subst 25693 25695 17890 25710 25711
refl 25689
law 25713
subst 25692 25688 17890 25712 25714
spec 4104 2903 4105
subst 25687 25689 17891 25715 25716
+ 4037 307
+ 1068 307
= 25719 4102
refl 25718
law 25721
subst 25720 307 2903 3166 25722
= 25042 3548
= 378 1
* 1914 929
= 1915 1
+ 929 4320
= 1918 1
+ 1062 1
= 25730 4337
spec 1352 5 1353
spec 25731 4320 25732
subst 25729 4330 4037 4352 25733
* 51 929
* 849 929
+ 25735 25736
= 1934 1
+ 929 25736
= 1939 25730
= 1933 1
+ 929 929
= 1943 1
spec 25731 929 25732
subst 25743 4378 4320 4383 25744
+ 25735 25735
= 1948 1
+ 929 25735
= 1951 25730
= 1932 1
+ 1616 908
= 1955 1
+ 51 908
= 1958 212
refl 25753
law 25755
subst 25754 908 5 916 25756
= 1955 920
refl 25751
law 25759
subst 25758 1616 51 1713 25760
subst 25752 25753 929 25757 25761
spec 1720 5 1721
subst 25750 25751 929 25762 25763
refl 25748
law 25765
subst 25749 25735 929 25764 25766
+ 1 1932
= 1948 25768
refl 25746
law 25770
subst 25769 25735 929 25764 25771
subst 25747 25748 25742 25767 25772
spec 928 929 935
subst 25741 25746 25742 25773 25774
subst 25741 25742 4320 25745 25775
refl 25739
law 25777
subst 25740 25736 4320 25776 25778
+ 1 1933
= 1934 25780
refl 25737
law 25782
subst 25781 25735 929 25764 25783
subst 25738 25739 25728 25779 25784
spec 1994 929 1995
subst 25727 25737 25728 25785 25786
subst 25727 25728 4037 25734 25787
* 1914 6
= 1999 1992
refl 25789
law 25791
subst 25790 6 929 4497 25792
* 1 153
= 378 25794
refl 24904
law 25796
subst 25795 203 1914 2056 25797
subst 25725 25789 25726 25793 25798
subst 25725 25726 4037 25788 25799
refl 24905
law 25801
subst 25724 24904 4037 25800 25802
subst 25684 25718 25685 25723 25803
subst 25684 25685 17891 25717 25804
refl 25681
law 25806
subst 25683 24905 17891 25805 25807
* 1 25042
= 25043 25809
= 377 1
+ 929 51
= 2073 1
spec 25731 51 25732
subst 25813 4409 4364 4416 25814
s 929
= 1 2073
+ 929 0
s 25818
= 2081 178
add0 929
law 25821
refl 25819
law 25823
subst 25820 25818 929 25822 25824
addS 929 0
law 25826
subst 25813 25819 25816 25825 25827
refl 25812
law 25829
subst 25817 25812 25816 25828 25830
= 377 178
refl 24903
law 25833
subst 25832 6 929 4497 25834
subst 25811 25816 25812 25831 25835
subst 25811 25812 4364 25815 25836
refl 24906
law 25838
subst 25810 24903 4364 25837 25839
subst 25086 25681 25087 25808 25840
subst 25086 25087 25084 25680 25841
subst 25085 24906 25084 25842 25839
+ 51 17552
+ 4031 25844
+ 51 4949
+ 51 25846
+ 51 25847
+ 51 25848
+ 51 25849
+ 51 25850
+ 51 25851
+ 51 25852
+ 51 25853
+ 51 25854
+ 2111 25855
= 25856 1
+ 4030 25844
+ 51 25858
+ 2110 25855
+ 51 25860
= 25861 212
= 25860 1
+ 4029 25844
+ 51 25864
+ 2109 25855
+ 51 25866
= 25867 212
= 25866 1
+ 4028 25844
+ 51 25870
+ 2108 25855
+ 51 25872
= 25873 212
= 25872 1
+ 4027 25844
+ 51 25876
+ 1045 25855
+ 51 25878
= 25879 212
= 25878 1
+ 51 25152
+ 51 25882
+ 51 25883
+ 5 25884
+ 51 25161
+ 51 25886
+ 51 25887
+ 17 25888
= 25889 1
+ 5 25883
+ 51 25891
+ 17 25887
+ 51 25893
= 25894 212
= 25893 1
+ 5 25882
+ 51 25897
+ 17 25886
+ 51 25899
= 25900 212
= 25899 1
+ 51 25153
+ 51 25162
= 25904 212
refl 25903
law 25906
subst 25905 25153 25077 25229 25907
spec 4338 25152 4343
subst 25902 25903 25078 25908 25909
refl 25898
law 25911
subst 25901 25897 25078 25910 25912
spec 4338 25882 4343
subst 25896 25898 25079 25913 25914
refl 25892
law 25916
subst 25895 25891 25079 25915 25917
spec 4338 25883 4343
subst 25890 25892 25080 25918 25919
+ 4026 25844
+ 5 25921
+ 1044 25855
+ 17 25923
= 25924 25
= 25923 1
+ 51 25242
+ 51 25927
+ 51 25928
+ 5 25929
+ 17 1059
= 25931 1
+ 5 25928
+ 51 25933
+ 17 1058
+ 51 25935
= 25936 212
= 25935 1
+ 5 25927
+ 51 25939
+ 17 1057
+ 51 25941
= 25942 212
= 25941 1
+ 51 25243
+ 51 25244
= 25946 212
refl 25945
law 25948
subst 25947 25243 25152 25311 25949
spec 4338 25242 4343
subst 25944 25945 25882 25950 25951
refl 25940
law 25953
subst 25943 25939 25882 25952 25954
spec 4338 25927 4343
subst 25938 25940 25883 25955 25956
refl 25934
law 25958
subst 25937 25933 25883 25957 25959
spec 4338 25928 4343
subst 25932 25934 25884 25960 25961
+ 4025 25844
+ 5 25963
+ 1043 25855
+ 17 25965
= 25966 25
= 25965 1
+ 51 25098
+ 51 25969
+ 51 25970
+ 5 25971
+ 51 25101
+ 51 25973
+ 51 25974
+ 17 25975
= 25976 1
+ 5 25970
+ 51 25978
+ 17 25974
+ 51 25980
= 25981 212
= 25980 1
+ 5 25969
+ 51 25984
+ 17 25973
+ 51 25986
= 25987 212
= 25986 1
+ 51 25312
+ 51 25314
= 25991 212
refl 25990
law 25993
subst 25992 25312 25242 25374 25994
spec 4338 25098 4343
subst 25989 25990 25927 25995 25996
refl 25985
law 25998
subst 25988 25984 25927 25997 25999
spec 4338 25969 4343
subst 25983 25985 25928 26000 26001
refl 25979
law 26003
subst 25982 25978 25928 26002 26004
spec 4338 25970 4343
subst 25977 25979 25929 26005 26006
+ 4024 25844
+ 5 26008
+ 1042 25855
+ 17 26010
= 26011 25
= 26010 1
+ 51 25066
+ 51 26014
+ 51 26015
+ 51 26016
+ 51 26017
+ 51 26018
+ 51 26019
+ 51 26020
+ 51 26021
+ 51 26022
+ 5 26023
+ 51 1215
+ 51 26025
+ 51 26026
+ 51 26027
+ 51 26028
+ 17 26029
= 26030 1
+ 5 26022
+ 51 26032
+ 17 26028
+ 51 26034
= 26035 212
= 26034 1
+ 5 26021
+ 51 26038
+ 17 26027
+ 51 26040
= 26041 212
= 26040 1
+ 5 26020
+ 51 26044
+ 17 26026
+ 51 26046
= 26047 212
= 26046 1
+ 5 26019
+ 51 26050
+ 17 26025
+ 51 26052
= 26053 212
= 26052 1
+ 5 26018
+ 51 26056
+ 51 1216
= 26058 212
= 1216 1
+ 5 26017
+ 51 26061
= 1225 212
= 1224 1
+ 5 26016
+ 51 26065
= 1231 212
= 1230 1
+ 5 26015
+ 51 26069
= 1237 212
= 1236 1
+ 5 26014
+ 51 26073
= 1243 212
spec 4338 25066 4343
refl 26074
law 26077
subst 26075 26073 25092 26076 26078
spec 4338 26014 4343
subst 26072 26074 25093 26079 26080
refl 26070
law 26082
subst 26071 26069 25093 26081 26083
spec 4338 26015 4343
subst 26068 26070 25094 26084 26085
refl 26066
law 26087
subst 26067 26065 25094 26086 26088
spec 4338 26016 4343
subst 26064 26066 25095 26089 26090
refl 26062
law 26092
subst 26063 26061 25095 26091 26093
spec 4338 26017 4343
subst 26060 26062 25096 26094 26095
refl 26057
law 26097
subst 26059 26056 25096 26096 26098
spec 4338 26018 4343
subst 26055 26057 25097 26099 26100
refl 26051
law 26102
subst 26054 26050 25097 26101 26103
spec 4338 26019 4343
subst 26049 26051 25098 26104 26105
refl 26045
law 26107
subst 26048 26044 25098 26106 26108
spec 4338 26020 4343
subst 26043 26045 25969 26109 26110
refl 26039
law 26112
subst 26042 26038 25969 26111 26113
spec 4338 26021 4343
subst 26037 26039 25970 26114 26115
refl 26033
law 26117
subst 26036 26032 25970 26116 26118
spec 4338 26022 4343
subst 26031 26033 25971 26119 26120
+ 4023 25844
+ 5 26122
+ 1041 25855
+ 17 26124
= 26125 25
= 26124 1
+ 51 25065
+ 51 26128
+ 51 26129
+ 51 26130
+ 51 26131
+ 51 26132
+ 51 26133
+ 51 26134
+ 51 26135
+ 51 26136
+ 5 26137
+ 51 1087
+ 51 26139
+ 51 26140
+ 51 26141
+ 51 26142
+ 17 26143
= 26144 1
+ 5 26136
+ 51 26146
+ 17 26142
+ 51 26148
= 26149 212
= 26148 1
+ 5 26135
+ 51 26152
+ 17 26141
+ 51 26154
= 26155 212
= 26154 1
+ 5 26134
+ 51 26158
+ 17 26140
+ 51 26160
= 26161 212
= 26160 1
+ 5 26133
+ 51 26164
+ 17 26139
+ 51 26166
= 26167 212
= 26166 1
+ 5 26132
+ 51 26170
+ 51 1268
= 26172 212
= 1268 1
+ 5 26131
+ 51 26175
= 1275 212
= 1274 1
+ 5 26130
+ 51 26179
= 1281 212
= 1280 1
+ 5 26129
+ 51 26183
= 1287 212
= 1286 1
+ 5 26128
+ 51 26187
= 1293 212
spec 4338 25065 4343
refl 26188
law 26191
subst 26189 26187 26014 26190 26192
spec 4338 26128 4343
subst 26186 26188 26015 26193 26194
refl 26184
law 26196
subst 26185 26183 26015 26195 26197
spec 4338 26129 4343
subst 26182 26184 26016 26198 26199
refl 26180
law 26201
subst 26181 26179 26016 26200 26202
spec 4338 26130 4343
subst 26178 26180 26017 26203 26204
refl 26176
law 26206
subst 26177 26175 26017 26205 26207
spec 4338 26131 4343
subst 26174 26176 26018 26208 26209
refl 26171
law 26211
subst 26173 26170 26018 26210 26212
spec 4338 26132 4343
subst 26169 26171 26019 26213 26214
refl 26165
law 26216
subst 26168 26164 26019 26215 26217
spec 4338 26133 4343
subst 26163 26165 26020 26218 26219
refl 26159
law 26221
subst 26162 26158 26020 26220 26222
spec 4338 26134 4343
subst 26157 26159 26021 26223 26224
refl 26153
law 26226
subst 26156 26152 26021 26225 26227
spec 4338 26135 4343
subst 26151 26153 26022 26228 26229
refl 26147
law 26231
subst 26150 26146 26022 26230 26232
spec 4338 26136 4343
subst 26145 26147 26023 26233 26234
+ 4022 25844
+ 5 26236
+ 1040 25855
+ 17 26238
= 26239 25
= 26238 1
+ 51 4031
+ 51 26242
+ 51 26243
+ 51 26244
+ 51 26245
+ 51 26246
+ 5 26247
+ 51 2112
+ 51 26249
+ 51 26250
+ 51 26251
+ 51 26252
+ 17 26253
= 26254 1
+ 5 26246
+ 51 26256
+ 17 26252
+ 51 26258
= 26259 212
= 26258 1
+ 5 26245
+ 51 26262
+ 17 26251
+ 51 26264
= 26265 212
= 26264 1
+ 5 26244
+ 51 26268
+ 17 26250
+ 51 26270
= 26271 212
= 26270 1
+ 5 26243
+ 51 26274
+ 17 26249
+ 51 26276
= 26277 212
= 26276 1
+ 5 26242
+ 51 26280
+ 51 2181
= 26282 212
= 2181 1
+ 5 4031
+ 51 26285
= 2185 212
= 2184 1
+ 5 4030
+ 51 26289
= 2191 212
= 2190 1
+ 5 4029
+ 51 26293
= 2197 212
= 2196 1
+ 5 4028
+ 51 26297
= 2203 212
spec 4338 4027 4343
refl 26298
law 26301
subst 26299 26297 26128 26300 26302
spec 4338 4028 4343
subst 26296 26298 26129 26303 26304
refl 26294
law 26306
subst 26295 26293 26129 26305 26307
spec 4338 4029 4343
subst 26292 26294 26130 26308 26309
refl 26290
law 26311
subst 26291 26289 26130 26310 26312
spec 4338 4030 4343
subst 26288 26290 26131 26313 26314
refl 26286
law 26316
subst 26287 26285 26131 26315 26317
spec 4338 4031 4343
subst 26284 26286 26132 26318 26319
refl 26281
law 26321
subst 26283 26280 26132 26320 26322
spec 4338 26242 4343
subst 26279 26281 26133 26323 26324
refl 26275
law 26326
subst 26278 26274 26133 26325 26327
spec 4338 26243 4343
subst 26273 26275 26134 26328 26329
refl 26269
law 26331
subst 26272 26268 26134 26330 26332
spec 4338 26244 4343
subst 26267 26269 26135 26333 26334
refl 26263
law 26336
subst 26266 26262 26135 26335 26337
spec 4338 26245 4343
subst 26261 26263 26136 26338 26339
refl 26257
law 26341
subst 26260 26256 26136 26340 26342
spec 4338 26246 4343
subst 26255 26257 26137 26343 26344
+ 4021 25844
+ 5 26346
+ 1039 25855
+ 17 26348
= 26349 25
= 26348 1
+ 51 4511
+ 51 26352
+ 51 26353
+ 51 26354
+ 51 26355
+ 51 26356
+ 51 26357
+ 5 26358
+ 51 2238
+ 51 26360
+ 51 26361
+ 51 26362
+ 51 26363
+ 17 26364
= 26365 1
+ 5 26357
+ 51 26367
+ 17 26363
+ 51 26369
= 26370 212
= 26369 1
+ 5 26356
+ 51 26373
+ 17 26362
+ 51 26375
= 26376 212
= 26375 1
+ 5 26355
+ 51 26379
+ 17 26361
+ 51 26381
= 26382 212
= 26381 1
+ 5 26354
+ 51 26385
+ 17 26360
+ 51 26387
= 26388 212
= 26387 1
+ 5 26353
+ 51 26391
+ 51 2239
= 26393 212
= 2239 1
+ 5 26352
+ 51 26396
= 2248 212
= 2247 1
+ 51 4512
= 2254 212
refl 26400
law 26402
subst 26401 4512 4030 4531 26403
spec 4338 4511 4343
subst 26399 26400 4031 26404 26405
refl 26397
law 26407
subst 26398 26396 4031 26406 26408
spec 4338 26352 4343
subst 26395 26397 26242 26409 26410
refl 26392
law 26412
subst 26394 26391 26242 26411 26413
spec 4338 26353 4343
subst 26390 26392 26243 26414 26415
refl 26386
law 26417
subst 26389 26385 26243 26416 26418
spec 4338 26354 4343
subst 26384 26386 26244 26419 26420
refl 26380
law 26422
subst 26383 26379 26244 26421 26423
spec 4338 26355 4343
subst 26378 26380 26245 26424 26425
refl 26374
law 26427
subst 26377 26373 26245 26426 26428
spec 4338 26356 4343
subst 26372 26374 26246 26429 26430
refl 26368
law 26432
subst 26371 26367 26246 26431 26433
spec 4338 26357 4343
subst 26366 26368 26247 26434 26435
+ 4020 25844
+ 5 26437
+ 1038 25855
+ 17 26439
= 26440 25
= 26439 1
+ 51 4958
+ 51 26443
+ 51 26444
+ 51 26445
+ 51 26446
+ 51 26447
+ 51 26448
+ 51 26449
+ 51 26450
+ 51 26451
+ 4001 26452
+ 51 4962
+ 51 26454
+ 51 26455
+ 51 26456
+ 51 26457
+ 51 26458
+ 51 26459
+ 51 26460
+ 51 26461
+ 51 26462
+ 1036 26463
= 26464 1
+ 4001 26451
+ 51 26466
+ 1036 26462
+ 51 26468
= 26469 212
= 26468 1
+ 4001 26450
+ 51 26472
+ 1036 26461
+ 51 26474
= 26475 212
= 26474 1
+ 4001 26449
+ 51 26478
+ 1036 26460
+ 51 26480
= 26481 212
= 26480 1
+ 4001 26448
+ 51 26484
+ 1036 26459
+ 51 26486
= 26487 212
= 26486 1
+ 4001 26447
+ 51 26490
+ 1036 26458
+ 51 26492
= 26493 212
= 26492 1
+ 4001 26446
+ 51 26496
+ 1036 26457
+ 51 26498
= 26499 212
= 26498 1
+ 4001 26445
+ 51 26502
+ 1036 26456
+ 51 26504
= 26505 212
= 26504 1
+ 4001 26444
+ 51 26508
+ 1036 26455
+ 51 26510
= 26511 212
= 26510 1
+ 4001 26443
+ 51 26514
+ 1036 26454
+ 51 26516
= 26517 212
= 26516 1
+ 51 4966
+ 51 4968
= 26521 212
refl 26520
law 26523
subst 26522 4966 4026 5023 26524
spec 4756 4958 4762
subst 26519 26520 4509 26525 26526
refl 26515
law 26528
subst 26518 26514 4509 26527 26529
spec 4756 26443 4762
subst 26513 26515 4510 26530 26531
refl 26509
law 26533
subst 26512 26508 4510 26532 26534
spec 4756 26444 4762
subst 26507 26509 4511 26535 26536
refl 26503
law 26538
subst 26506 26502 4511 26537 26539
spec 4756 26445 4762
subst 26501 26503 26352 26540 26541
refl 26497
law 26543
subst 26500 26496 26352 26542 26544
spec 4756 26446 4762
subst 26495 26497 26353 26545 26546
refl 26491
law 26548
subst 26494 26490 26353 26547 26549
spec 4756 26447 4762
subst 26489 26491 26354 26550 26551
refl 26485
law 26553
subst 26488 26484 26354 26552 26554
spec 4756 26448 4762
subst 26483 26485 26355 26555 26556
refl 26479
law 26558
subst 26482 26478 26355 26557 26559
spec 4756 26449 4762
subst 26477 26479 26356 26560 26561
refl 26473
law 26563
subst 26476 26472 26356 26562 26564
spec 4756 26450 4762
subst 26471 26473 26357 26565 26566
refl 26467
law 26568
subst 26470 26466 26357 26567 26569
spec 4756 26451 4762
subst 26465 26467 26358 26570 26571
+ 4019 25844
+ 4001 26573
+ 1037 25855
+ 1036 26575
= 26576 4150
= 26575 1
+ 51 5040
+ 51 26579
+ 51 26580
+ 51 26581
+ 51 26582
+ 51 26583
+ 51 26584
+ 51 26585
+ 51 26586
+ 51 26587
+ 4001 26588
+ 51 5044
+ 51 26590
+ 51 26591
+ 51 26592
+ 51 26593
+ 51 26594
+ 51 26595
+ 51 26596
+ 51 26597
+ 51 26598
+ 1036 26599
= 26600 1
+ 4001 26587
+ 51 26602
+ 1036 26598
+ 51 26604
= 26605 212
= 26604 1
+ 4001 26586
+ 51 26608
+ 1036 26597
+ 51 26610
= 26611 212
= 26610 1
+ 4001 26585
+ 51 26614
+ 1036 26596
+ 51 26616
= 26617 212
= 26616 1
+ 4001 26584
+ 51 26620
+ 1036 26595
+ 51 26622
= 26623 212
= 26622 1
+ 4001 26583
+ 51 26626
+ 1036 26594
+ 51 26628
= 26629 212
= 26628 1
+ 4001 26582
+ 51 26632
+ 1036 26593
+ 51 26634
= 26635 212
= 26634 1
+ 4001 26581
+ 51 26638
+ 1036 26592
+ 51 26640
= 26641 212
= 26640 1
+ 4001 26580
+ 51 26644
+ 1036 26591
+ 51 26646
= 26647 212
= 26646 1
+ 4001 26579
+ 51 26650
+ 1036 26590
+ 51 26652
= 26653 212
= 26652 1
+ 51 5048
+ 51 5050
= 26657 212
refl 26656
law 26659
subst 26658 5048 4958 5101 26660
spec 4756 5040 4762
subst 26655 26656 26443 26661 26662
refl 26651
law 26664
subst 26654 26650 26443 26663 26665
spec 4756 26579 4762
subst 26649 26651 26444 26666 26667
refl 26645
law 26669
subst 26648 26644 26444 26668 26670
spec 4756 26580 4762
subst 26643 26645 26445 26671 26672
refl 26639
law 26674
subst 26642 26638 26445 26673 26675
spec 4756 26581 4762
subst 26637 26639 26446 26676 26677
refl 26633
law 26679
subst 26636 26632 26446 26678 26680
spec 4756 26582 4762
subst 26631 26633 26447 26681 26682
refl 26627
law 26684
subst 26630 26626 26447 26683 26685
spec 4756 26583 4762
subst 26625 26627 26448 26686 26687
refl 26621
law 26689
subst 26624 26620 26448 26688 26690
spec 4756 26584 4762
subst 26619 26621 26449 26691 26692
refl 26615
law 26694
subst 26618 26614 26449 26693 26695
spec 4756 26585 4762
subst 26613 26615 26450 26696 26697
refl 26609
law 26699
subst 26612 26608 26450 26698 26700
spec 4756 26586 4762
subst 26607 26609 26451 26701 26702
refl 26603
law 26704
subst 26606 26602 26451 26703 26705
spec 4756 26587 4762
subst 26601 26603 26452 26706 26707
+ 4001 25844
+ 4001 26709
+ 1036 25855
+ 1036 26711
= 26712 4150
= 26711 1
+ 4001 17552
+ 51 26715
+ 1036 25854
+ 51 26717
= 26718 212
= 26717 1
+ 4001 17551
+ 51 26721
+ 1036 25853
+ 51 26723
= 26724 212
= 26723 1
+ 4001 17550
+ 51 26727
+ 1036 25852
+ 51 26729
= 26730 212
= 26729 1
+ 4001 17549
+ 51 26733
+ 1036 25851
+ 51 26735
= 26736 212
= 26735 1
+ 4001 17548
+ 51 26739
+ 1036 25850
+ 51 26741
= 26742 212
= 26741 1
+ 4001 17547
+ 51 26745
+ 1036 25849
+ 51 26747
= 26748 212
= 26747 1
+ 4001 17546
+ 51 26751
+ 1036 25848
+ 51 26753
= 26754 212
= 26753 1
+ 4001 17545
+ 51 26757
+ 1036 25847
+ 51 26759
= 26760 212
= 26759 1
+ 4001 17544
+ 51 26763
+ 1036 25846
+ 51 26765
= 26766 212
= 26765 1
+ 51 5113
+ 51 5115
= 26770 212
refl 26769
law 26772
subst 26771 5113 5040 5166 26773
spec 4756 4945 4762
subst 26768 26769 26579 26774 26775
refl 26764
law 26777
subst 26767 26763 26579 26776 26778
spec 4756 17544 4762
subst 26762 26764 26580 26779 26780
refl 26758
law 26782
subst 26761 26757 26580 26781 26783
spec 4756 17545 4762
subst 26756 26758 26581 26784 26785
refl 26752
law 26787
subst 26755 26751 26581 26786 26788
spec 4756 17546 4762
subst 26750 26752 26582 26789 26790
refl 26746
law 26792
subst 26749 26745 26582 26791 26793
spec 4756 17547 4762
subst 26744 26746 26583 26794 26795
refl 26740
law 26797
subst 26743 26739 26583 26796 26798
spec 4756 17548 4762
subst 26738 26740 26584 26799 26800
refl 26734
law 26802
subst 26737 26733 26584 26801 26803
spec 4756 17549 4762
subst 26732 26734 26585 26804 26805
refl 26728
law 26807
subst 26731 26727 26585 26806 26808
spec 4756 17550 4762
subst 26726 26728 26586 26809 26810
refl 26722
law 26812
subst 26725 26721 26586 26811 26813
spec 4756 17551 4762
subst 26720 26722 26587 26814 26815
refl 26716
law 26817
subst 26719 26715 26587 26816 26818
spec 4756 17552 4762
subst 26714 26716 26588 26819 26820
refl 26710
law 26822
subst 26713 26709 26588 26821 26823
spec 4844 25844 4850
subst 26578 26710 26589 26824 26825
subst 26578 26589 26452 26708 26826
refl 26574
law 26828
subst 26577 26573 26452 26827 26829
spec 4859 25844 4860
subst 26442 26574 26453 26830 26831
subst 26442 26453 26358 26572 26832
refl 26438
law 26834
subst 26441 26437 26358 26833 26835
spec 4869 25844 4870
subst 26351 26438 26359 26836 26837
subst 26351 26359 26247 26436 26838
refl 26347
law 26840
subst 26350 26346 26247 26839 26841
spec 4879 25844 4880
subst 26241 26347 26248 26842 26843
subst 26241 26248 26137 26345 26844
refl 26237
law 26846
subst 26240 26236 26137 26845 26847
spec 4889 25844 4890
subst 26127 26237 26138 26848 26849
subst 26127 26138 26023 26235 26850
refl 26123
law 26852
subst 26126 26122 26023 26851 26853
spec 4899 25844 4900
subst 26013 26123 26024 26854 26855
subst 26013 26024 25971 26121 26856
refl 26009
law 26858
subst 26012 26008 25971 26857 26859
spec 4909 25844 4910
subst 25968 26009 25972 26860 26861
subst 25968 25972 25929 26007 26862
refl 25964
law 26864
subst 25967 25963 25929 26863 26865
spec 4919 25844 4920
subst 25926 25964 25930 26866 26867
subst 25926 25930 25884 25962 26868
refl 25922
law 26870
subst 25925 25921 25884 26869 26871
spec 4929 25844 4930
subst 25881 25922 25885 26872 26873
subst 25881 25885 25080 25920 26874
refl 25877
law 26876
subst 25880 25876 25080 26875 26877
+ 2108 1
+ 51 4927
= 26879 26880
spec 1352 4027 1353
spec 26881 25844 26882
subst 25875 25877 25081 26878 26883
refl 25871
law 26885
subst 25874 25870 25081 26884 26886
+ 2109 1
+ 51 26879
= 26888 26889
spec 1352 4028 1353
spec 26890 25844 26891
subst 25869 25871 25082 26887 26892
refl 25865
law 26894
subst 25868 25864 25082 26893 26895
+ 2110 1
+ 51 26888
= 26897 26898
spec 1352 4029 1353
spec 26899 25844 26900
subst 25863 25865 25083 26896 26901
refl 25859
law 26903
subst 25862 25858 25083 26902 26904
+ 2111 1
+ 51 26897
= 26906 26907
spec 1352 4030 1353
spec 26908 25844 26909
subst 25857 25859 25084 26905 26910
+ 4031 25057
+ 2111 25059
= 26913 26906
= 25059 1
* 849 17889
* 849 1070
= 26917 1
+ 17889 17889
+ 1070 1070
= 26920 1
+ 4038 17889
+ 51 26922
+ 1069 1070
+ 51 26924
= 26925 212
= 26924 1
+ 4037 17889
+ 51 26928
+ 1068 1070
+ 51 26930
= 26931 212
= 26930 1
+ 4036 17889
+ 51 26934
+ 1067 1070
+ 51 26936
= 26937 212
= 26936 1
+ 4035 17889
+ 51 26940
+ 1066 1070
+ 51 26942
= 26943 212
= 26942 1
+ 4034 17889
+ 51 26946
+ 1065 1070
+ 51 26948
= 26949 212
= 26948 1
+ 51 4948
+ 51 26952
+ 51 26953
+ 51 26954
+ 51 26955
+ 17 26956
= 26957 1
+ 17 26955
+ 51 26959
= 26960 212
= 26959 1
+ 17 26954
+ 51 26963
= 26964 212
= 26963 1
+ 17 26953
+ 51 26967
= 26968 212
= 26967 1
+ 17 26952
+ 51 26971
= 26972 212
spec 4338 4944 4343
refl 17715
law 26975
subst 26973 17714 17544 26974 26976
spec 4338 17659 4343
subst 26970 17715 17545 26977 26978
refl 17709
law 26980
subst 26969 17708 17545 26979 26981
spec 4338 17660 4343
subst 26966 17709 17546 26982 26983
refl 17703
law 26985
subst 26965 17702 17546 26984 26986
spec 4338 17661 4343
subst 26962 17703 17547 26987 26988
refl 17697
law 26990
subst 26961 17696 17547 26989 26991
spec 4338 17662 4343
subst 26958 17697 17548 26992 26993
+ 846 17889
+ 5 26995
+ 1064 1070
+ 17 26997
= 26998 25
= 26997 1
+ 17 2118
= 27001 1
+ 17 2117
+ 51 27003
= 27004 212
= 27003 1
+ 17 2116
+ 51 27007
= 27008 212
= 27007 1
+ 17 2115
+ 51 27011
= 27012 212
= 27011 1
+ 17 2114
+ 51 27015
= 27016 212
spec 4338 4943 4343
refl 17830
law 27019
subst 27017 17829 17659 27018 27020
spec 4338 17774 4343
subst 27014 17830 17660 27021 27022
refl 17824
law 27024
subst 27013 17823 17660 27023 27025
spec 4338 17775 4343
subst 27010 17824 17661 27026 27027
refl 17818
law 27029
subst 27009 17817 17661 27028 27030
spec 4338 17776 4343
subst 27006 17818 17662 27031 27032
refl 17812
law 27034
subst 27005 17811 17662 27033 27035
spec 4338 17777 4343
subst 27002 17812 17663 27036 27037
+ 5 17916
+ 17 2908
= 27040 25
= 2908 1
= 2912 212
= 2911 1
= 2918 212
= 2917 1
= 2924 212
= 2923 1
= 2930 212
spec 4338 4034 4343
refl 17941
law 27051
subst 27049 17940 17774 27050 27052
spec 4338 4035 4343
subst 27048 17941 17775 27053 27054
refl 17935
law 27056
subst 27047 17934 17775 27055 27057
spec 4338 4036 4343
subst 27046 17935 17776 27058 27059
refl 17929
law 27061
subst 27045 17928 17776 27060 27062
spec 4338 4037 4343
subst 27044 17929 17777 27063 27064
refl 17923
law 27066
subst 27043 17922 17777 27065 27067
spec 4338 4038 4343
subst 27042 17923 17778 27068 27069
refl 27039
law 27071
subst 27041 17916 17778 27070 27072
spec 4064 17889 4070
subst 27000 27039 17805 27073 27074
subst 27000 17805 17663 27038 27075
refl 26996
law 27077
subst 26999 26995 17663 27076 27078
spec 4077 17889 4078
subst 26951 26996 17690 27079 27080
subst 26951 17690 17548 26994 27081
refl 26947
law 27083
subst 26950 26946 17548 27082 27084
spec 4086 17889 4087
subst 26945 26947 17549 27085 27086
refl 26941
law 27088
subst 26944 26940 17549 27087 27089
spec 4095 17889 4096
subst 26939 26941 17550 27090 27091
refl 26935
law 27093
subst 26938 26934 17550 27092 27094
spec 4104 17889 4105
subst 26933 26935 17551 27095 27096
refl 26929
law 27098
subst 26932 26928 17551 27097 27099
spec 4113 17889 4114
subst 26927 26929 17552 27100 27101
refl 26923
law 27103
subst 26926 26922 17552 27102 27104
spec 25412 17889 25413
subst 26921 26923 25844 27105 27106
+ 25613 25613
+ 1393 1393
= 27109 1
+ 17889 25613
+ 1070 1393
= 27112 25410
refl 27111
law 27114
subst 27113 25613 17889 25635 27115
= 27109 25639
refl 27108
law 27118
subst 27117 25613 17889 25635 27119
subst 27110 27111 26919 27116 27120
spec 928 17889 935
subst 26918 27108 26919 27121 27122
subst 26918 26919 25844 27107 27123
* 849 25048
* 849 25053
= 27126 926
= 25053 1
+ 4034 2904
= 2955 1
= 2964 1
= 2971 212
refl 18033
law 27133
subst 27132 4323 4038 4359 27134
spec 4338 4322 4343
subst 27131 18033 17889 27135 27136
+ 846 2904
+ 5 27138
= 2995 25
= 2994 1
= 3003 1
= 3010 212
refl 18135
law 27144
subst 27143 4367 4322 4395 27145
spec 4338 4366 4343
subst 27142 18135 18000 27146 27147
+ 5 18216
= 3040 25
= 3039 1
= 3046 212
refl 18222
law 27153
subst 27152 4396 4366 4428 27154
spec 4338 2903 4343
subst 27151 18222 18102 27155 27156
refl 27149
law 27158
subst 27150 18216 18102 27157 27159
spec 4064 2904 4070
subst 27141 27149 18129 27160 27161
subst 27141 18129 18000 27148 27162
refl 27139
law 27164
subst 27140 27138 18000 27163 27165
spec 4077 2904 4078
subst 27130 27139 18027 27166 27167
subst 27130 18027 17889 27137 27168
+ 4034 1023
+ 1065 1023
= 27171 4075
refl 27170
law 27173
subst 27172 1023 2904 3171 27174
= 25053 3175
refl 25048
law 27177
subst 27176 204 4034 4469 27178
subst 27128 27170 27129 27175 27179
subst 27128 27129 17889 27169 27180
refl 27125
law 27182
subst 27127 25048 17889 27181 27183
* 1 25053
= 25059 27185
refl 25057
law 27187
subst 27186 201 849 899 27188
subst 26915 27125 26916 27184 27189
subst 26915 26916 25844 27124 27190
refl 26912
law 27192
subst 26914 25057 25844 27191 27193
+ 1 25059
= 25063 27195
refl 25062
law 27197
subst 27196 309 4031 4502 27198
subst 25064 26912 25845 27194 27199
subst 25064 25845 25084 26911 27200
subst 25064 25084 24906 25843 27201
= 27195 25063
subst 27203 309 202 4000 27198
subst 25061 25062 24906 27202 27204
+ 1 4945
+ 1 27206
+ 51 27207
+ 51 27208
+ 51 27209
+ 51 27210
+ 51 27211
+ 51 27212
+ 51 27213
+ 51 27214
+ 51 27215
+ 51 27216
= 1 25060
+ 953 25844
+ 846 25855
= 27220 1
+ 51 27206
+ 51 27222
+ 51 27223
+ 51 27224
+ 51 27225
+ 51 27226
+ 51 27227
+ 51 27228
+ 51 27229
+ 51 27230
+ 1 27231
+ 5 4949
+ 51 27233
+ 51 27234
+ 51 27235
+ 51 27236
+ 51 27237
+ 51 27238
+ 51 27239
+ 51 27240
+ 51 27241
+ 51 27242
+ 5 27243
= 27244 1
+ 1 27230
+ 51 27246
+ 5 27242
+ 51 27248
= 27249 212
= 27248 1
+ 1 27229
+ 51 27252
+ 5 27241
+ 51 27254
= 27255 212
= 27254 1
+ 1 27228
+ 51 27258
+ 5 27240
+ 51 27260
= 27261 212
= 27260 1
+ 1 27227
+ 51 27264
+ 5 27239
+ 51 27266
= 27267 212
= 27266 1
+ 1 27226
+ 51 27270
+ 5 27238
+ 51 27272
= 27273 212
= 27272 1
+ 1 27225
+ 51 27276
+ 5 27237
+ 51 27278
= 27279 212
= 27278 1
+ 1 27224
+ 51 27282
+ 5 27236
+ 51 27284
= 27285 212
= 27284 1
+ 1 27223
+ 51 27288
+ 5 27235
+ 51 27290
= 27291 212
= 27290 1
+ 1 27222
+ 51 27294
+ 5 27234
+ 51 27296
= 27297 212
spec 6009 27206 6011
refl 27295
law 27300
subst 27298 27294 27208 27299 27301
spec 6009 27222 6011
subst 27293 27295 27209 27302 27303
refl 27289
law 27305
subst 27292 27288 27209 27304 27306
spec 6009 27223 6011
subst 27287 27289 27210 27307 27308
refl 27283
law 27310
subst 27286 27282 27210 27309 27311
spec 6009 27224 6011
subst 27281 27283 27211 27312 27313
refl 27277
law 27315
subst 27280 27276 27211 27314 27316
spec 6009 27225 6011
subst 27275 27277 27212 27317 27318
refl 27271
law 27320
subst 27274 27270 27212 27319 27321
spec 6009 27226 6011
subst 27269 27271 27213 27322 27323
refl 27265
law 27325
subst 27268 27264 27213 27324 27326
spec 6009 27227 6011
subst 27263 27265 27214 27327 27328
refl 27259
law 27330
subst 27262 27258 27214 27329 27331
spec 6009 27228 6011
subst 27257 27259 27215 27332 27333
refl 27253
law 27335
subst 27256 27252 27215 27334 27336
spec 6009 27229 6011
subst 27251 27253 27216 27337 27338
refl 27247
law 27340
subst 27250 27246 27216 27339 27341
spec 6009 27230 6011
subst 27245 27247 27217 27342 27343
+ 1 25844
+ 1 27345
+ 5 25855
+ 5 27347
= 27348 8
= 27347 1
+ 1 17552
+ 51 27351
+ 5 25854
+ 51 27353
= 27354 212
= 27353 1
+ 1 17551
+ 51 27357
+ 5 25853
+ 51 27359
= 27360 212
= 27359 1
+ 1 17550
+ 51 27363
+ 5 25852
+ 51 27365
= 27366 212
= 27365 1
+ 1 17549
+ 51 27369
+ 5 25851
+ 51 27371
= 27372 212
= 27371 1
+ 1 17548
+ 51 27375
+ 5 25850
+ 51 27377
= 27378 212
= 27377 1
+ 1 17547
+ 51 27381
+ 5 25849
+ 51 27383
= 27384 212
= 27383 1
+ 1 17546
+ 51 27387
+ 5 25848
+ 51 27389
= 27390 212
= 27389 1
+ 1 17545
+ 51 27393
+ 5 25847
+ 51 27395
= 27396 212
= 27395 1
+ 1 17544
+ 51 27399
+ 5 25846
+ 51 27401
= 27402 212
spec 6009 4945 6011
refl 27400
law 27405
subst 27403 27399 27222 27404 27406
spec 6009 17544 6011
subst 27398 27400 27223 27407 27408
refl 27394
law 27410
subst 27397 27393 27223 27409 27411
spec 6009 17545 6011
subst 27392 27394 27224 27412 27413
refl 27388
law 27415
subst 27391 27387 27224 27414 27416
spec 6009 17546 6011
subst 27386 27388 27225 27417 27418
refl 27382
law 27420
subst 27385 27381 27225 27419 27421
spec 6009 17547 6011
subst 27380 27382 27226 27422 27423
refl 27376
law 27425
subst 27379 27375 27226 27424 27426
spec 6009 17548 6011
subst 27374 27376 27227 27427 27428
refl 27370
law 27430
subst 27373 27369 27227 27429 27431
spec 6009 17549 6011
subst 27368 27370 27228 27432 27433
refl 27364
law 27435
subst 27367 27363 27228 27434 27436
spec 6009 17550 6011
subst 27362 27364 27229 27437 27438
refl 27358
law 27440
subst 27361 27357 27229 27439 27441
spec 6009 17551 6011
subst 27356 27358 27230 27442 27443
refl 27352
law 27445
subst 27355 27351 27230 27444 27446
spec 6009 17552 6011
subst 27350 27352 27231 27447 27448
refl 27346
law 27450
subst 27349 27345 27231 27449 27451
spec 18282 25844 18283
subst 27221 27346 27232 27452 27453
subst 27221 27232 27217 27344 27454
+ 953 25057
+ 846 25059
= 27457 18280
refl 27456
law 27459
subst 27458 25057 25844 27191 27460
= 25060 27195
refl 25058
law 27463
subst 27462 202 953 1005 27464
subst 25061 27456 27219 27461 27465
subst 25061 27219 27217 27455 27466
subst 27218 25058 27217 27467 27464
+ 1 4034
+ 51 27469
+ 51 27470
+ 51 27471
+ 51 27472
+ 51 27473
* 849 27474
+ 5 1065
+ 51 27476
+ 51 27477
+ 51 27478
+ 51 27479
+ 51 27480
* 849 27481
= 27482 1
+ 27474 27474
+ 27481 27481
= 27485 1
+ 27473 27474
+ 51 27487
+ 27480 27481
+ 51 27489
= 27490 212
= 27489 1
+ 27472 27474
+ 51 27493
+ 27479 27481
+ 51 27495
= 27496 212
= 27495 1
+ 27471 27474
+ 51 27499
+ 27478 27481
+ 51 27501
= 27502 212
= 27501 1
+ 27470 27474
+ 51 27505
+ 27477 27481
+ 51 27507
= 27508 212
= 27507 1
+ 27469 27474
+ 51 27511
+ 27476 27481
+ 51 27513
= 27514 212
= 27513 1
+ 4034 27474
+ 1 27517
+ 1065 27481
+ 5 27519
= 27520 8
= 27519 1
+ 1 4944
+ 51 27523
+ 51 27524
+ 51 27525
+ 51 27526
+ 51 27527
+ 5 27528
+ 5 4948
+ 51 27530
+ 51 27531
+ 51 27532
+ 51 27533
+ 51 27534
+ 17 27535
= 27536 1
+ 5 27527
+ 51 27538
+ 17 27534
+ 51 27540
= 27541 212
= 27540 1
+ 5 27526
+ 51 27544
+ 17 27533
+ 51 27546
= 27547 212
= 27546 1
+ 5 27525
+ 51 27550
+ 17 27532
+ 51 27552
= 27553 212
= 27552 1
+ 5 27524
+ 51 27556
+ 17 27531
+ 51 27558
= 27559 212
= 27558 1
+ 5 27523
+ 51 27562
+ 17 27530
+ 51 27564
= 27565 212
spec 4341 1 4342
spec 32 4944 27567
refl 27563
law 27569
subst 27566 27562 27206 27568 27570
spec 4338 27523 4343
subst 27561 27563 27222 27571 27572
refl 27557
law 27574
subst 27560 27556 27222 27573 27575
spec 4338 27524 4343
subst 27555 27557 27223 27576 27577
refl 27551
law 27579
subst 27554 27550 27223 27578 27580
spec 4338 27525 4343
subst 27549 27551 27224 27581 27582
refl 27545
law 27584
subst 27548 27544 27224 27583 27585
spec 4338 27526 4343
subst 27543 27545 27225 27586 27587
refl 27539
law 27589
subst 27542 27538 27225 27588 27590
spec 4338 27527 4343
subst 27537 27539 27226 27591 27592
+ 846 27474
+ 5 27594
+ 1064 27481
+ 17 27596
= 27597 25
= 27596 1
+ 1 4943
+ 51 27600
+ 51 27601
+ 51 27602
+ 51 27603
+ 51 27604
+ 5 27605
+ 5 2113
+ 51 27607
+ 51 27608
+ 51 27609
+ 51 27610
+ 51 27611
+ 17 27612
= 27613 1
+ 5 27604
+ 51 27615
+ 17 27611
+ 51 27617
= 27618 212
= 27617 1
+ 5 27603
+ 51 27621
+ 17 27610
+ 51 27623
= 27624 212
= 27623 1
+ 5 27602
+ 51 27627
+ 17 27609
+ 51 27629
= 27630 212
= 27629 1
+ 5 27601
+ 51 27633
+ 17 27608
+ 51 27635
= 27636 212
= 27635 1
+ 5 27600
+ 51 27639
+ 17 27607
+ 51 27641
= 27642 212
spec 32 4943 27567
refl 27640
law 27645
subst 27643 27639 27523 27644 27646
spec 4338 27600 4343
subst 27638 27640 27524 27647 27648
refl 27634
law 27650
subst 27637 27633 27524 27649 27651
spec 4338 27601 4343
subst 27632 27634 27525 27652 27653
refl 27628
law 27655
subst 27631 27627 27525 27654 27656
spec 4338 27602 4343
subst 27626 27628 27526 27657 27658
refl 27622
law 27660
subst 27625 27621 27526 27659 27661
spec 4338 27603 4343
subst 27620 27622 27527 27662 27663
refl 27616
law 27665
subst 27619 27615 27527 27664 27666
spec 4338 27604 4343
subst 27614 27616 27528 27667 27668
+ 5 27474
+ 5 27670
+ 17 27481
+ 17 27672
= 27673 25
= 27672 1
+ 5 27473
+ 51 27676
+ 17 27480
+ 51 27678
= 27679 212
= 27678 1
+ 5 27472
+ 51 27682
+ 17 27479
+ 51 27684
= 27685 212
= 27684 1
+ 5 27471
+ 51 27688
+ 17 27478
+ 51 27690
= 27691 212
= 27690 1
+ 5 27470
+ 51 27694
+ 17 27477
+ 51 27696
= 27697 212
= 27696 1
+ 5 27469
+ 51 27700
+ 17 27476
+ 51 27702
= 27703 212
spec 32 4034 27567
refl 27701
law 27706
subst 27704 27700 27600 27705 27707
spec 4338 27469 4343
subst 27699 27701 27601 27708 27709
refl 27695
law 27711
subst 27698 27694 27601 27710 27712
spec 4338 27470 4343
subst 27693 27695 27602 27713 27714
refl 27689
law 27716
subst 27692 27688 27602 27715 27717
spec 4338 27471 4343
subst 27687 27689 27603 27718 27719
refl 27683
law 27721
subst 27686 27682 27603 27720 27722
spec 4338 27472 4343
subst 27681 27683 27604 27723 27724
refl 27677
law 27726
subst 27680 27676 27604 27725 27727
spec 4338 27473 4343
subst 27675 27677 27605 27728 27729
refl 27671
law 27731
subst 27674 27670 27605 27730 27732
spec 4064 27474 4070
subst 27599 27671 27606 27733 27734
subst 27599 27606 27528 27669 27735
refl 27595
law 27737
subst 27598 27594 27528 27736 27738
spec 4077 27474 4078
subst 27522 27595 27529 27739 27740
subst 27522 27529 27226 27593 27741
refl 27518
law 27743
subst 27521 27517 27226 27742 27744
+ 27476 1
+ 5 4075
= 27746 27747
spec 22 4034 7228
spec 27748 27474 27749
subst 27516 27518 27270 27745 27750
subst 27516 27270 27212 27319 27751
refl 27512
law 27753
subst 27515 27511 27212 27752 27754
+ 27477 1
+ 51 27746
= 27756 27757
spec 1352 27469 1353
spec 27758 27474 27759
subst 27510 27512 27213 27755 27760
refl 27506
law 27762
subst 27509 27505 27213 27761 27763
+ 27478 1
+ 51 27756
= 27765 27766
spec 1352 27470 1353
spec 27767 27474 27768
subst 27504 27506 27214 27764 27769
refl 27500
law 27771
subst 27503 27499 27214 27770 27772
+ 27479 1
+ 51 27765
= 27774 27775
spec 1352 27471 1353
spec 27776 27474 27777
subst 27498 27500 27215 27773 27778
refl 27494
law 27780
subst 27497 27493 27215 27779 27781
+ 27480 1
+ 51 27774
= 27783 27784
spec 1352 27472 1353
spec 27785 27474 27786
subst 27492 27494 27216 27782 27787
refl 27488
law 27789
subst 27491 27487 27216 27788 27790
+ 27481 1
+ 51 27783
= 27792 27793
spec 1352 27473 1353
spec 27794 27474 27795
subst 27486 27488 27217 27791 27796
* 51 27474
+ 27798 27798
* 51 27481
+ 27800 27800
= 27801 1
+ 27474 27798
+ 27481 27800
= 27804 27792
= 27800 1
* 51 27473
+ 1616 27807
* 51 27480
+ 1616 27809
= 27810 1
+ 51 27807
+ 51 27809
= 27813 212
= 27809 1
* 51 27472
+ 1616 27816
* 51 27479
+ 1616 27818
= 27819 1
+ 51 27816
+ 51 27818
= 27822 212
= 27818 1
* 51 27471
+ 1616 27825
* 51 27478
+ 1616 27827
= 27828 1
+ 51 27825
+ 51 27827
= 27831 212
= 27827 1
* 51 27470
+ 1616 27834
* 51 27477
+ 1616 27836
= 27837 1
+ 51 27834
+ 51 27836
= 27840 212
= 27836 1
* 51 27469
+ 1616 27843
* 51 27476
+ 1616 27845
= 27846 1
+ 51 27843
+ 51 27845
= 27849 212
= 27845 1
+ 55 4230
+ 908 1653
= 27853 1
+ 1 4230
+ 5 1653
= 27856 8
refl 27855
law 27858
subst 27857 4230 4034 4258 27859
= 27853 4262
refl 27852
law 27862
subst 27861 55 1 989 27863
subst 27854 27855 27469 27860 27864
spec 1691 4034 9113
subst 27851 27852 27469 27865 27866
refl 27848
law 27868
subst 27850 27843 27469 27867 27869
+ 1 27845
= 27846 27871
refl 27844
law 27873
subst 27872 1616 51 1713 27874
subst 27847 27848 27470 27870 27875
spec 1720 27469 1721
subst 27842 27844 27470 27876 27877
refl 27839
law 27879
subst 27841 27834 27470 27878 27880
+ 1 27836
= 27837 27882
refl 27835
law 27884
subst 27883 1616 51 1713 27885
subst 27838 27839 27471 27881 27886
spec 1720 27470 1721
subst 27833 27835 27471 27887 27888
refl 27830
law 27890
subst 27832 27825 27471 27889 27891
+ 1 27827
= 27828 27893
refl 27826
law 27895
subst 27894 1616 51 1713 27896
subst 27829 27830 27472 27892 27897
spec 1720 27471 1721
subst 27824 27826 27472 27898 27899
refl 27821
law 27901
subst 27823 27816 27472 27900 27902
+ 1 27818
= 27819 27904
refl 27817
law 27906
subst 27905 1616 51 1713 27907
subst 27820 27821 27473 27903 27908
spec 1720 27472 1721
subst 27815 27817 27473 27909 27910
refl 27812
law 27912
subst 27814 27807 27473 27911 27913
+ 1 27809
= 27810 27915
refl 27808
law 27917
subst 27916 1616 51 1713 27918
subst 27811 27812 27474 27914 27919
spec 1720 27473 1721
subst 27806 27808 27474 27920 27921
refl 27803
law 27923
subst 27805 27798 27474 27922 27924
+ 1 27800
= 27801 27926
refl 27799
law 27928
subst 27927 27798 27474 27922 27929
subst 27802 27803 27484 27925 27930
spec 928 27474 935
subst 27483 27799 27484 27931 27932
subst 27483 27484 27217 27797 27933
* 849 25049
* 849 25054
= 27936 926
= 25054 1
+ 1 17889
+ 5 1070
= 27940 1
+ 1 4038
+ 51 27942
+ 5 1069
+ 51 27944
= 27945 212
= 27944 1
+ 1 4037
+ 51 27948
+ 5 1068
+ 51 27950
= 27951 212
= 27950 1
+ 1 4036
+ 51 27954
+ 5 1067
+ 51 27956
= 27957 212
= 27956 1
+ 1 4035
+ 51 27960
+ 5 1066
+ 51 27962
= 27963 212
spec 6009 4034 6011
refl 27961
law 27966
subst 27964 27960 27470 27965 27967
spec 6009 4035 6011
subst 27959 27961 27471 27968 27969
refl 27955
law 27971
subst 27958 27954 27471 27970 27972
spec 6009 4036 6011
subst 27953 27955 27472 27973 27974
refl 27949
law 27976
subst 27952 27948 27472 27975 27977
spec 6009 4037 6011
subst 27947 27949 27473 27978 27979
refl 27943
law 27981
subst 27946 27942 27473 27980 27982
spec 6009 4038 6011
subst 27941 27943 27474 27983 27984
= 25054 8
refl 25049
law 27987
subst 27986 25048 17889 27181 27988
subst 27938 27939 27474 27985 27989
refl 27935
law 27991
subst 27937 25049 27474 27990 27992
* 1 25054
= 25055 27994
refl 25050
law 27996
subst 27995 201 849 899 27997
subst 25056 27935 27475 27993 27998
subst 25056 27475 27217 27934 27999
subst 25056 27217 25058 27468 28000
subst 25056 25058 24906 27205 28001
mp 25051 25052 28002
intro 28003
mp 25047 414 28004
intro 28005
gen 28006
mp 312 414 28007
intro 28008
dne 28009
intro 28010
gen 28011
mp 24912 25041 28012
mp 314 24902 28013
intro 28014
= 482 346
= 24756 346
imp 28017 83
imp 24755 28018
imp 28019 83
= 24765 346
imp 28021 83
imp 24764 28022
imp 28023 83
= 24774 528
imp 28025 83
imp 24773 28026
imp 28027 83
= 294 528
imp 28029 83
imp 292 28030
imp 28031 83
imp 28032 275
imp 28028 28033
= 24790 543
imp 28035 83
imp 24788 28036
imp 28037 83
= 294 543
imp 28039 83
imp 292 28040
imp 28041 83
imp 28042 24803
imp 28038 28043
all 28044
= 24808 559
imp 28046 83
imp 24773 28047
imp 28048 83
= 294 559
imp 28050 83
imp 292 28051
imp 28052 83
imp 28053 24819
imp 28049 28054
all 28055
all 28056
= 24774 733
imp 28058 83
imp 24773 28059
imp 28060 83
= 294 733
imp 28062 83
imp 292 28063
imp 28064 83
imp 28065 275
imp 28061 28066
all 28067
all 28068
all 28069
+ 24839 201
* 725 28071
= 256 28072
imp 28073 83
imp 254 28074
imp 28075 83
= 266 28072
imp 28077 83
imp 264 28078
imp 28079 83
imp 28080 275
imp 28076 28081
all 28082
all 28083
all 28084
all 28085
spec 282 346 414
spec 28086 201 28087
spec 28070 17 28088
spec 28057 5 28089
spec 28045 1 28090
spec 28034 0 28091
mp 28024 28092 414
subst 24866 202 346 414 24876
mp 28017 24864 28094
intro 28095
mp 28020 28093 28096
mp 24751 28097 24883
intro 28098
dne 28099
subst 24748 17 1 28100 24888
subst 711 1 17 28101 414
mp 28016 414 28102
intro 28103
gen 28104
mp 688 689 28105
intro 28106
dne 28107
intro 28108
gen 28109
gen 28110
gen 28111
mp 306 28015 28112
intro 28113
imp 91 287
spec 160 0 414
spec 28115 1 28116
spec 91 1 414
mp 91 28117 28118
gen 28119
mp 288 28114 28120
intro 28121
= 228 178
imp 28123 83
all 28124
= 212 228
imp 28126 83
all 28127
imp 28128 83
spec 217 121 414
= 212 249
imp 28131 83
all 28132
imp 28133 83
= 212 226
imp 28135 83
all 28136
imp 28137 83
imp 475 216
imp 28138 28139
imp 102 216
imp 3984 28141
all 28142
spec 119 51 414
spec 28143 153 28144
spec 28140 121 28145
= 2 106
imp 28147 83
all 28148
imp 28149 83
spec 28115 17 28116
spec 91 17 414
mp 28150 28151 28152
mp 28134 28146 28153
mp 254 414 414
intro 28155
intro 28156
mp 259 414 28157
intro 28158
dne 28159
mp 254 28154 28160
mp 28129 28130 28161
= 121 17
imp 271 83
imp 28163 28164
imp 28165 83
= 227 6
imp 28167 83
all 28168
imp 28169 83
* 178 121
+ 28171 106
= 28172 536
imp 28173 83
imp 28170 28174
imp 28175 83
* 178 17
+ 28177 5
= 28178 536
imp 28179 83
imp 158 28180
imp 28181 83
= 107 228
imp 28183 83
all 28184
imp 28185 83
= 8 536
imp 28187 83
all 28188
imp 28189 83
imp 28190 745
imp 615 28191
spec 199 121 414
spec 28192 17 28193
= 250 153
imp 28195 83
all 28196
imp 28197 83
* 6 106
+ 28199 17
= 28200 551
+ 58 121
= 28202 551
= 8 121
imp 28204 83
all 28205
imp 28206 83
imp 28203 28207
imp 28201 28208
imp 28198 28209
= 227 249
imp 28211 83
all 28212
imp 28213 83
* 153 5
+ 28215 106
= 28216 724
* 153 1
+ 28218 228
= 28219 724
imp 28220 189
imp 28217 28221
imp 28214 28222
all 28223
= 590 226
imp 28225 83
all 28226
imp 28227 83
* 249 5
+ 28229 121
v n9
= 28230 28231
* 249 1
+ 28233 17
= 28234 28231
imp 28235 189
imp 28232 28236
imp 28228 28237
all 28238
all 28239
v n10
= 235 28241
= 238 28241
imp 28243 189
imp 28242 28244
imp 233 28245
all 28246
all 28247
all 28248
v n11
= 235 28250
= 238 28250
imp 28252 189
imp 28251 28253
imp 233 28254
all 28255
all 28256
all 28257
all 28258
spec 247 536 414
spec 28259 1 28260
spec 28249 5 28261
spec 28240 106 28262
spec 28224 17 28263
spec 28210 121 28264
mp 158 28265 414
mp 28179 28266 414
mp 28173 28267 414
mp 24716 28194 28268
= 590 153
imp 28270 83
all 28271
imp 28272 83
* 6 228
+ 28274 121
= 28275 551
+ 58 17
= 28277 551
imp 28278 28190
imp 28276 28279
imp 28273 28280
= 704 249
imp 28282 83
all 28283
imp 28284 83
+ 28215 228
= 28286 724
+ 28218 106
= 28288 724
imp 28289 189
imp 28287 28290
imp 28285 28291
all 28292
= 715 226
imp 28294 83
all 28295
imp 28296 83
+ 28229 536
= 28298 28231
imp 28299 28236
imp 28297 28300
all 28301
all 28302
spec 28249 106 28261
spec 28303 5 28304
spec 28293 121 28305
spec 28281 17 28306
mp 28170 28307 414
mp 28173 28308 414
mp 28179 28309 414
mp 28186 28269 28310
mp 28163 414 28311
+ 28171 5
= 28172 28313
= 5788 42
imp 28315 28163
= 9534 13
imp 28317 24817
all 28318
spec 46 106 414
spec 28319 5 28320
spec 28316 28171 28321
= 28275 1
= 551 1
= 28200 28277
= 1 228
refl 121
law 28327
subst 28326 121 17 28311 28328
refl 28178
law 28330
subst 28325 17 121 28329 28331
= 1 28200
subst 28333 28178 536 414 28331
subst 28324 28178 28313 28332 28334
subst 28323 536 28313 28335 414
mp 28314 28322 28336
mp 271 28312 28337
intro 28338
intro 28339
mp 28179 414 414
intro 28341
intro 28342
mp 28181 414 28343
intro 28344
dne 28345
mp 28179 28340 28346
intro 28347
mp 158 414 414
intro 28349
intro 28350
mp 28181 414 28351
intro 28352
dne 28353
mp 158 28348 28354
intro 28355
+ 3226 17
= 28357 551
imp 28358 83
imp 465 28359
imp 28360 83
subst 28361 228 178 414 414
mp 28182 28356 28362
intro 28363
mp 28173 414 414
intro 28365
intro 28366
mp 28175 414 28367
intro 28368
dne 28369
mp 28173 28364 28370
intro 28371
mp 28170 414 414
intro 28373
intro 28374
mp 28175 414 28375
intro 28376
dne 28377
mp 28170 28372 28378
intro 28379
+ 8629 121
= 28381 551
imp 28382 83
imp 594 28383
imp 28384 83
subst 28385 228 178 414 414
mp 28176 28380 28386
mp 28166 414 28387
intro 28388
gen 28389
mp 28125 28162 28390
intro 28391
dne 28392
intro 28393
intro 28394
gen 28395
gen 28396
gen 28397
gen 28398
gen 28399
gen 28400
mp 283 28122 28401
intro 28402
* 229 17
+ 28404 121
s 28405
+ 28406 1
= 28407 28405
imp 28408 83
all 28409
imp 28410 83
spec 166 235 414
* 229 5
+ 28413 106
+ 28414 1
= 28415 28405
imp 28416 83
all 28417
imp 28418 83
= 28407 28414
imp 28420 83
all 28421
imp 28422 83
* 548 106
+ 28424 228
s 28425
+ 28426 1
* 548 17
+ 28428 121
= 28427 28429
imp 28430 83
all 28431
imp 28432 83
+ 28429 1
= 28434 5
imp 28435 83
all 28436
imp 28437 83
= 28427 5
imp 28439 83
all 28440
imp 28441 83
imp 28438 28442
imp 28433 28443
* 565 121
+ 28445 536
s 28446
+ 28447 1
= 28448 17
imp 28449 83
all 28450
imp 28451 83
= 28448 5
imp 28453 83
all 28454
imp 28455 83
imp 102 28456
imp 28452 28457
all 28458
s 235
spec 119 28460 414
spec 28459 238 28461
spec 28444 235 28462
+ 28404 229
+ 28464 1
= 28465 28414
imp 28466 83
all 28467
imp 28468 83
= 28407 28464
imp 28470 83
all 28471
imp 28472 83
+ 28424 548
= 28427 28474
imp 28475 83
all 28476
imp 28477 83
+ 28474 1
= 28479 5
imp 28480 83
all 28481
imp 28482 83
imp 28483 28442
imp 28478 28484
+ 234 226
spec 28459 28486 28461
spec 28485 238 28487
+ 28404 226
+ 28489 1
= 28490 28464
imp 28491 83
all 28492
imp 28493 83
= 28407 28489
imp 28495 83
all 28496
imp 28497 83
+ 28424 229
= 28427 28499
imp 28500 83
all 28501
imp 28502 83
+ 28499 1
= 28504 5
imp 28505 83
all 28506
imp 28507 83
imp 28508 28442
imp 28503 28509
+ 234 249
spec 28459 28511 28461
spec 28510 28486 28512
= 28460 28511
= 28406 1
imp 28515 28442
spec 104 28460 414
spec 28516 28511 28517
= 1 28489
addS 234 106
law 28520
refl 28511
law 28522
subst 28519 28511 28460 28521 28523
mp 28514 28518 28524
mp 28498 28513 28525
+ 28404 1
= 28527 28404
imp 28528 83
all 28529
imp 28530 83
+ 28424 1
= 28532 28424
imp 28533 83
all 28534
imp 28535 83
+ 28424 5
= 28504 28537
imp 28538 83
all 28539
imp 28540 83
imp 594 28541
imp 28536 28542
+ 28445 1
= 28544 28445
imp 28545 83
all 28546
imp 28547 83
+ 28445 17
+ 28549 1
+ 28445 5
= 28550 28551
imp 28552 83
all 28553
imp 28554 83
imp 102 28555
imp 28548 28556
all 28557
* 725 228
+ 28559 1
= 28560 106
imp 28561 83
all 28562
imp 28563 83
+ 28559 17
+ 28565 1
= 28566 129
imp 28567 83
all 28568
imp 28569 83
imp 102 28570
imp 28564 28571
all 28572
all 28573
spec 138 234 414
spec 28574 234 28575
spec 28558 249 28576
spec 28543 226 28577
spec 86 234 414
mp 28531 28578 28579
mp 233 28580 414
mp 28494 28526 28581
mp 28473 28488 28582
+ 28413 1
= 28584 28414
imp 28585 83
all 28586
imp 28587 83
= 28465 28413
imp 28589 83
all 28590
imp 28591 83
= 28479 28428
imp 28593 83
all 28594
imp 28595 83
+ 28428 1
= 28597 5
imp 28598 83
all 28599
imp 28600 83
imp 28601 28483
imp 28596 28602
+ 28445 565
+ 28604 1
= 28605 17
imp 28606 83
all 28607
imp 28608 83
= 28605 5
imp 28610 83
all 28611
imp 28612 83
imp 102 28613
imp 28609 28614
all 28615
spec 119 28486 414
spec 28616 237 28617
spec 28603 238 28618
* 229 153
+ 28620 1
= 28621 28413
imp 28622 83
all 28623
imp 28624 83
= 28465 28620
imp 28626 83
all 28627
imp 28628 83
* 548 249
= 28479 28630
imp 28631 83
all 28632
imp 28633 83
+ 28630 1
= 28635 5
imp 28636 83
all 28637
imp 28638 83
imp 28639 28483
imp 28634 28640
* 226 6
spec 28616 28642 28617
spec 28641 237 28643
= 28486 28642
= 28464 1
imp 28646 28483
spec 104 28486 414
spec 28647 28642 28648
= 1 28620
mulS 226 5
law 28651
refl 28642
law 28653
subst 28650 28642 28486 28652 28654
mp 28645 28649 28655
mp 28629 28644 28656
= 590 229
imp 28658 83
all 28659
imp 28660 83
= 704 548
imp 28662 83
all 28663
imp 28664 83
* 548 5
= 28635 28666
imp 28667 83
all 28668
imp 28669 83
imp 465 28670
imp 28665 28671
= 715 565
imp 28673 83
all 28674
imp 28675 83
* 565 17
+ 28677 1
* 565 5
= 28678 28679
imp 28680 83
all 28681
imp 28682 83
imp 102 28683
imp 28676 28684
all 28685
* 725 17
+ 28687 1
= 28688 142
imp 28689 83
all 28690
imp 28691 83
imp 102 28692
imp 730 28693
all 28694
all 28695
spec 151 226 414
spec 28696 226 28697
spec 28686 6 28698
spec 28672 1 28699
spec 86 226 414
mp 28661 28700 28701
mp 171 28702 414
mp 28625 28657 28703
mp 28592 28619 28704
= 238 238
spec 28586 17 414
refl 238
law 28708
mp 28706 28707 28709
intro 28710
mp 28588 28705 28711
mp 28469 28583 28712
mp 28423 28463 28713
= 238 235
= 28414 1
imp 28716 28438
spec 104 238 414
spec 28717 235 28718
= 1 28405
refl 235
law 28721
subst 28720 235 228 414 28722
subst 28716 228 235 28723 414
mp 28715 28719 28724
mp 28419 28714 28725
mp 28411 28412 28726
intro 28727
imp 189 83
spec 224 1 414
spec 223 5 28730
mp 28729 28731 414
mp 171 28728 28732
intro 28733
dne 28734
intro 28735
intro 28736
intro 28737
gen 28738
gen 28739
gen 28740
gen 28741
gen 28742
gen 28743
mp 248 28403 28744
intro 28745
imp 443 83
spec 195 1 414
spec 194 5 28748
imp 24641 461
spec 191 5 414
spec 28750 1 28751
mp 185 28752 414
mp 189 28749 28753
imp 272 115
spec 104 5 414
spec 28755 1 28756
refl 1
law 28758
subst 443 1 5 414 28759
mp 98 28757 28760
mp 102 414 28761
intro 28762
mp 28747 28754 28763
intro 28764
gen 28765
gen 28766
mp 225 28746 28767
intro 28768
spec 183 1 414
= 0 1
imp 28771 83
imp 216 28772
spec 174 0 414
spec 28773 1 28774
mp 216 28775 414
subst 443 1 0 414 28759
mp 28771 28776 28777
intro 28778
mp 177 28770 28779
intro 28780
gen 28781
mp 218 28769 28782
intro 28783
+ 24904 201
* 24903 28785
= 202 28786
imp 28787 83
all 28788
imp 28789 83
imp 210 28790
all 28791
+ 24913 201
* 51 28793
= 202 28794
imp 28795 83
all 28796
imp 28797 83
ind 210
* 201 51
= 28800 28794
spec 28796 51 414
= 28800 1
= 1 28794
= 28794 1
= 28794 55
= 28793 1
+ 0 849
spec 3 849 414
+ 0 201
= 28810 2
refl 28810
law 28812
subst 28811 201 849 899 28813
= 28793 1911
refl 28793
law 28816
subst 28815 24913 0 24997 28817
subst 28807 28810 28808 28814 28818
subst 28807 28808 849 28809 28819
refl 28794
law 28821
subst 28806 28793 849 28820 28822
subst 28805 24935 849 24955 28823
subst 28804 28794 849 28824 28822
* 849 51
= 28826 1
spec 928 51 935
subst 28827 24941 849 24953 28828
= 28800 52
refl 28800
law 28831
subst 28830 201 849 899 28832
subst 28803 28826 849 28829 28833
subst 28803 849 28794 28825 28834
mp 28801 28802 28835
intro 28836
mp 28798 28799 28837
imp 381 83
all 28839
imp 28840 83
+ 1 308
* 201 28842
= 28843 28786
spec 28839 28842 414
+ 5 315
* 201 28846
= 28847 1
* 201 308
+ 202 28849
* 201 315
+ 293 28851
= 28852 1
+ 206 28849
+ 297 28851
= 28855 1
= 1 380
= 380 1
* 4364 17889
= 1071 1
+ 17889 26132
= 1088 1
+ 4038 26132
+ 51 28863
= 1108 212
= 1107 1
+ 4037 26132
+ 51 28867
= 1114 212
= 1113 1
+ 4036 26132
+ 51 28871
= 1120 212
= 1119 1
+ 4035 26132
+ 51 28875
= 1126 212
= 1125 1
+ 4034 26132
+ 51 28879
= 1132 212
= 1131 1
+ 846 26132
+ 5 28883
= 1206 25
= 1205 1
+ 5 26170
= 1269 25
refl 28887
law 28889
subst 28888 26170 26018 26210 28890
spec 4064 26132 4070
subst 28886 28887 26056 28891 28892
subst 28886 26056 25096 26096 28893
refl 28884
law 28895
subst 28885 28883 25096 28894 28896
spec 4077 26132 4078
subst 28882 28884 25324 28897 28898
subst 28882 25324 25240 25364 28899
refl 28880
law 28901
subst 28881 28879 25240 28900 28902
spec 4086 26132 4087
subst 28878 28880 25241 28903 28904
refl 28876
law 28906
subst 28877 28875 25241 28905 28907
spec 4095 26132 4096
subst 28874 28876 25242 28908 28909
refl 28872
law 28911
subst 28873 28871 25242 28910 28912
spec 4104 26132 4105
subst 28870 28872 25927 28913 28914
refl 28868
law 28916
subst 28869 28867 25927 28915 28917
spec 4113 26132 4114
subst 28866 28868 25928 28918 28919
refl 28864
law 28921
subst 28865 28863 25928 28920 28922
spec 25412 26132 25413
subst 28862 28864 25929 28923 28924
* 929 17889
+ 25613 28926
= 1395 1
+ 17889 28926
= 1400 25410
= 1394 1
+ 17889 4025
= 1404 1
+ 4038 4025
+ 51 28934
= 1408 212
= 1407 1
+ 4037 4025
+ 51 28938
= 1414 212
= 1413 1
+ 4036 4025
+ 51 28942
= 1420 212
= 1419 1
+ 4035 4025
+ 51 28946
= 1426 212
= 1425 1
+ 4034 4025
+ 51 28950
= 1432 212
= 1431 1
+ 846 4025
+ 5 28954
= 1438 25
spec 4064 4025 4070
refl 28955
law 28958
subst 28956 28954 4027 28957 28959
spec 4077 4025 4078
subst 28953 28955 25065 28960 28961
refl 28951
law 28963
subst 28952 28950 25065 28962 28964
spec 4086 4025 4087
subst 28949 28951 26128 28965 28966
refl 28947
law 28968
subst 28948 28946 26128 28967 28969
spec 4095 4025 4096
subst 28945 28947 26129 28970 28971
refl 28943
law 28973
subst 28944 28942 26129 28972 28974
spec 4104 4025 4105
subst 28941 28943 26130 28975 28976
refl 28939
law 28978
subst 28940 28938 26130 28977 28979
spec 4113 4025 4114
subst 28937 28939 26131 28980 28981
refl 28935
law 28983
subst 28936 28934 26131 28982 28984
spec 25412 4025 25413
subst 28933 28935 26132 28985 28986
+ 25613 25554
= 1474 1
+ 17889 25554
= 1478 25410
refl 28990
law 28992
subst 28991 25554 4025 25575 28993
= 1474 25579
refl 28988
law 28996
subst 28995 25613 17889 25635 28997
subst 28989 28990 28932 28994 28998
spec 4309 17889 4310
subst 28931 28988 28932 28999 29000
subst 28931 28932 26132 28987 29001
refl 28929
law 29003
subst 28930 28926 26132 29002 29004
+ 1 1394
= 1395 29006
refl 28927
law 29008
subst 29007 25613 17889 25635 29009
subst 28928 28929 28861 29005 29010
spec 25676 17889 25677
subst 28860 28927 28861 29011 29012
subst 28860 28861 25929 28925 29013
* 4364 28785
= 1795 25674
= 379 1
+ 4037 849
= 1799 1
+ 4036 849
+ 51 29020
= 1803 212
= 1802 1
+ 4035 849
+ 51 29024
= 1809 212
= 1808 1
+ 51 5501
= 1815 212
refl 29028
law 29030
subst 29029 5501 4036 5520 29031
spec 4086 849 4087
subst 29027 29028 4037 29032 29033
refl 29025
law 29035
subst 29026 29024 4037 29034 29036
spec 4095 849 4096
subst 29023 29025 4038 29037 29038
refl 29021
law 29040
subst 29022 29020 4038 29039 29041
spec 4104 849 4105
subst 29019 29021 17889 29042 29043
+ 4037 201
= 1905 4102
refl 29045
law 29047
subst 29046 201 849 899 29048
= 379 1911
refl 28785
law 29051
subst 29050 24904 4037 25800 29052
subst 29017 29045 29018 29049 29053
subst 29017 29018 17889 29044 29054
refl 29015
law 29056
subst 29016 28785 17889 29055 29057
* 1 379
= 380 29059
refl 28786
law 29061
subst 29060 24903 4364 25837 29062
subst 28858 29015 28859 29058 29063
subst 28858 28859 25929 29014 29064
subst 28857 28786 25929 29065 29062
+ 4539 17551
+ 2298 25853
= 29068 1
+ 4538 17551
+ 51 29070
+ 2297 25853
+ 51 29072
= 29073 212
= 29072 1
+ 4025 17551
+ 51 29076
+ 1043 25853
+ 51 29078
= 29079 212
= 29078 1
+ 4024 17551
+ 5 29082
+ 1042 25853
+ 17 29084
= 29085 25
= 29084 1
+ 4023 17551
+ 5 29088
+ 1041 25853
+ 17 29090
= 29091 25
= 29090 1
+ 4022 17551
+ 5 29094
+ 1040 25853
+ 17 29096
= 29097 25
= 29096 1
+ 4021 17551
+ 5 29100
+ 1039 25853
+ 17 29102
= 29103 25
= 29102 1
+ 4020 17551
+ 5 29106
+ 1038 25853
+ 17 29108
= 29109 25
= 29108 1
+ 4019 17551
+ 4001 29112
+ 1037 25853
+ 1036 29114
= 29115 4150
= 29114 1
+ 4001 26721
+ 1036 26723
= 29119 4150
refl 29118
law 29121
subst 29120 26721 26586 26811 29122
spec 4844 17551 4850
subst 29117 29118 26608 29123 29124
subst 29117 26608 26450 26698 29125
refl 29113
law 29127
subst 29116 29112 26450 29126 29128
spec 4859 17551 4860
subst 29111 29113 26472 29129 29130
subst 29111 26472 26356 26562 29131
refl 29107
law 29133
subst 29110 29106 26356 29132 29134
spec 4869 17551 4870
subst 29105 29107 26373 29135 29136
subst 29105 26373 26245 26426 29137
refl 29101
law 29139
subst 29104 29100 26245 29138 29140
spec 4879 17551 4880
subst 29099 29101 26262 29141 29142
subst 29099 26262 26135 26335 29143
refl 29095
law 29145
subst 29098 29094 26135 29144 29146
spec 4889 17551 4890
subst 29093 29095 26152 29147 29148
subst 29093 26152 26021 26225 29149
refl 29089
law 29151
subst 29092 29088 26021 29150 29152
spec 4899 17551 4900
subst 29087 29089 26038 29153 29154
subst 29087 26038 25969 26111 29155
refl 29083
law 29157
subst 29086 29082 25969 29156 29158
spec 4909 17551 4910
subst 29081 29083 25984 29159 29160
subst 29081 25984 25927 25997 29161
refl 29077
law 29163
subst 29080 29076 25927 29162 29164
+ 2297 1
+ 51 4907
= 29166 29167
spec 1352 4025 1353
spec 29168 17551 29169
subst 29075 29077 25928 29165 29170
refl 29071
law 29172
subst 29074 29070 25928 29171 29173
+ 2298 1
+ 51 29166
= 29175 29176
spec 1352 4538 1353
spec 29177 17551 29178
subst 29069 29071 25929 29174 29179
+ 4539 28849
+ 2298 28851
= 29182 29175
= 28851 1
* 849 4038
* 849 1069
= 29186 1
+ 4038 4038
+ 1069 1069
= 29189 1
+ 4037 4038
+ 51 29191
+ 1068 1069
+ 51 29193
= 29194 212
= 29193 1
+ 4036 4038
+ 51 29197
+ 1067 1069
+ 51 29199
= 29200 212
= 29199 1
+ 4035 4038
+ 51 29203
+ 1066 1069
+ 51 29205
= 29206 212
= 29205 1
+ 4034 4038
+ 51 29209
+ 1065 1069
+ 51 29211
= 29212 212
= 29211 1
+ 846 4038
+ 5 29215
+ 1064 1069
+ 17 29217
= 29218 25
= 29217 1
+ 5 17922
+ 17 2911
= 29222 25
refl 29221
law 29224
subst 29223 17922 17777 27065 29225
spec 4064 4038 4070
subst 29220 29221 17811 29226 29227
subst 29220 17811 17662 27033 29228
refl 29216
law 29230
subst 29219 29215 17662 29229 29231
spec 4077 4038 4078
subst 29214 29216 17696 29232 29233
subst 29214 17696 17547 26989 29234
refl 29210
law 29236
subst 29213 29209 17547 29235 29237
spec 4086 4038 4087
subst 29208 29210 17548 29238 29239
refl 29204
law 29241
subst 29207 29203 17548 29240 29242
spec 4095 4038 4096
subst 29202 29204 17549 29243 29244
refl 29198
law 29246
subst 29201 29197 17549 29245 29247
spec 4104 4038 4105
subst 29196 29198 17550 29248 29249
refl 29192
law 29251
subst 29195 29191 17550 29250 29252
spec 4113 4038 4114
subst 29190 29192 17551 29253 29254
+ 4117 4117
+ 1617 1617
= 29257 1
+ 4038 4117
+ 1069 1617
= 29260 4111
refl 29259
law 29262
subst 29261 4117 4038 4302 29263
= 29257 25628
refl 29256
law 29266
subst 29265 4117 4038 4302 29267
subst 29258 29259 29188 29264 29268
spec 928 4038 935
subst 29187 29256 29188 29269 29270
subst 29187 29188 17551 29255 29271
* 849 308
* 849 315
= 29274 926
refl 29273
law 29276
subst 29275 308 4038 4474 29277
= 28851 4478
refl 28849
law 29280
subst 29279 201 849 899 29281
subst 29184 29273 29185 29278 29282
subst 29184 29185 17551 29272 29283
refl 29181
law 29285
subst 29183 28849 17551 29284 29286
+ 1 28851
= 28855 29288
refl 28854
law 29290
subst 29289 206 4539 5541 29291
subst 28856 29181 29067 29287 29292
subst 28856 29067 25929 29180 29293
subst 28856 25929 28786 29066 29294
= 29288 28855
subst 29296 206 202 5436 29291
subst 28853 28854 28786 29295 29297
= 1 28852
+ 953 17551
+ 846 25853
= 29301 1
+ 1 27357
+ 5 27359
= 29304 8
refl 29303
law 29306
subst 29305 27357 27229 27439 29307
spec 18282 17551 18283
subst 29302 29303 27252 29308 29309
subst 29302 27252 27215 27334 29310
+ 953 28849
+ 846 28851
= 29313 18280
refl 29312
law 29315
subst 29314 28849 17551 29284 29316
= 28852 29288
refl 28850
law 29319
subst 29318 202 953 1005 29320
subst 28853 29312 29300 29317 29321
subst 28853 29300 27215 29311 29322
subst 29299 28850 27215 29323 29320
* 849 27473
* 849 27480
= 29326 1
+ 27473 27473
+ 27480 27480
= 29329 1
+ 27472 27473
+ 51 29331
+ 27479 27480
+ 51 29333
= 29334 212
= 29333 1
+ 27471 27473
+ 51 29337
+ 27478 27480
+ 51 29339
= 29340 212
= 29339 1
+ 27470 27473
+ 51 29343
+ 27477 27480
+ 51 29345
= 29346 212
= 29345 1
+ 27469 27473
+ 51 29349
+ 27476 27480
+ 51 29351
= 29352 212
= 29351 1
+ 4034 27473
+ 1 29355
+ 1065 27480
+ 5 29357
= 29358 8
= 29357 1
+ 846 27473
+ 5 29361
+ 1064 27480
+ 17 29363
= 29364 25
= 29363 1
+ 5 27676
+ 17 27678
= 29368 25
refl 29367
law 29370
subst 29369 27676 27604 27725 29371
spec 4064 27473 4070
subst 29366 29367 27615 29372 29373
subst 29366 27615 27527 27664 29374
refl 29362
law 29376
subst 29365 29361 27527 29375 29377
spec 4077 27473 4078
subst 29360 29362 27538 29378 29379
subst 29360 27538 27225 27588 29380
refl 29356
law 29382
subst 29359 29355 27225 29381 29383
spec 27748 27473 27749
subst 29354 29356 27276 29384 29385
subst 29354 27276 27211 27314 29386
refl 29350
law 29388
subst 29353 29349 27211 29387 29389
spec 27758 27473 27759
subst 29348 29350 27212 29390 29391
refl 29344
law 29393
subst 29347 29343 27212 29392 29394
spec 27767 27473 27768
subst 29342 29344 27213 29395 29396
refl 29338
law 29398
subst 29341 29337 27213 29397 29399
spec 27776 27473 27777
subst 29336 29338 27214 29400 29401
refl 29332
law 29403
subst 29335 29331 27214 29402 29404
spec 27785 27473 27786
subst 29330 29332 27215 29405 29406
+ 27807 27807
+ 27809 27809
= 29409 1
+ 27473 27807
+ 27480 27809
= 29412 27783
refl 29411
law 29414
subst 29413 27807 27473 27911 29415
= 29409 27915
refl 29408
law 29418
subst 29417 27807 27473 27911 29419
subst 29410 29411 29328 29416 29420
spec 928 27473 935
subst 29327 29408 29328 29421 29422
subst 29327 29328 27215 29407 29423
* 849 28842
* 849 28846
= 29426 926
= 28846 1
= 28846 8
refl 28842
law 29430
subst 29429 308 4038 4474 29431
subst 29428 27942 27473 27980 29432
refl 29425
law 29434
subst 29427 28842 27473 29433 29435
* 1 28846
= 28847 29437
refl 28843
law 29439
subst 29438 201 849 899 29440
subst 28848 29425 29325 29436 29441
subst 28848 29325 27215 29424 29442
subst 28848 27215 28850 29324 29443
subst 28848 28850 28786 29298 29444
mp 28844 28845 29445
intro 29446
mp 28841 414 29447
intro 29448
gen 29449
mp 209 414 29450
intro 29451
dne 29452
intro 29453
gen 29454
mp 28792 28838 29455
mp 211 28784 29456
intro 29457
= 154 17
imp 29459 83
all 29460
imp 29461 83
spec 166 5 414
spec 467 5 480
imp 273 465
imp 115 29465
spec 195 5 414
spec 29466 1 29467
mp 102 29468 414
mp 172 29469 414
mp 171 29464 29470
mp 189 29471 414
mp 29462 29463 29472
intro 29473
dne 29474
intro 29475
intro 29476
gen 29477
gen 29478
mp 200 29458 29479
intro 29480
mp 177 28770 414
spec 341 1 414
+ 226 5
= 29484 1
= 1 127
refl 129
law 29487
subst 29486 129 17 414 29488
subst 24748 17 129 29489 24888
= 29484 122
subst 646 5 178 414 648
+ 51 1869
+ 106 178
+ 121 6
= 1 29495
= 29495 1
+ 121 929
= 29498 1
+ 51 1324
= 29500 212
= 122 5788
spec 15 106 414
spec 29502 1 29503
refl 1176
law 29505
subst 29501 107 1869 29504 29506
+ 121 212
= 29508 9808
all 6492
spec 34 106 414
spec 29510 51 29511
spec 29509 1 29512
subst 29499 1176 29493 29507 29513
= 29495 122
refl 29494
law 29516
subst 29515 178 212 19752 29517
subst 29497 1175 29493 29514 29518
subst 29496 29494 29493 29519 29517
+ 9467 5
= 29521 1
= 9805 9808
spec 1352 106 1353
spec 29523 1 29524
subst 29522 1176 29493 29507 29525
= 29484 13
spec 29502 51 29503
= 1 9529
= 9529 1
= 9826 178
add0 106
law 29532
refl 2008
law 29534
subst 29531 2007 106 29533 29535
addS 106 0
law 29537
subst 29530 2008 249 29536 29538
refl 1866
law 29540
subst 29529 1866 249 29539 29541
subst 595 1866 1072 29528 29542
refl 250
law 29544
subst 29527 249 1072 29543 29545
subst 29485 1927 29493 29526 29546
subst 29485 29493 29494 29520 29547
subst 29491 178 5 29492 29548
subst 29485 129 17 29490 29549
mp 332 29483 29550
intro 29551
mp 343 414 29552
intro 29553
gen 29554
mp 181 29482 29555
intro 29556
dne 29557
mp 335 414 29558
intro 29559
= 106 107
= 1 2007
refl 2005
law 29563
subst 29562 2005 17 2011 29564
subst 29561 0 1 28777 29565
subst 24800 25 5 414 29566
mp 37 414 29567
intro 29568
dne 29569
mp 335 414 29570
intro 29571
mp 177 29560 29572
intro 29573
dne 29574
mp 335 414 29575
intro 29576
gen 29577
mp 101 414 29578
intro 29579
dne 29580
intro 29581
intro 29582
gen 29583
gen 29584
mp 196 29481 29585
intro 29586
imp 171 83
= 8 153
imp 29589 83
all 29590
imp 29591 83
imp 29588 29592
all 29593
imp 191 29594
all 29595
imp 91 83
= 8 0
imp 29598 83
all 29599
imp 29600 83
imp 29597 29601
all 29602
ind 191
mp 91 414 28118
intro 29605
dne 29606
intro 29607
gen 29608
mp 29603 29604 29609
= 25 249
imp 29611 83
all 29612
imp 29613 83
= 8 226
imp 29615 83
all 29616
imp 29617 83
spec 160 1 414
spec 159 17 29619
= 122 5
imp 29621 83
all 29622
imp 29623 83
imp 29624 83
imp 29625 28207
spec 29626 1 414
imp 29624 28170
spec 160 17 414
spec 29628 1 29629
mp 115 29630 414
subst 475 178 5 29492 29631
mp 335 414 29632
intro 29633
mp 24641 29627 29634
mp 461 29620 29635
subst 29618 178 5 29492 29636
mp 29614 414 29637
intro 29638
gen 29639
mp 181 29482 29640
intro 29641
dne 29642
mp 29592 414 29643
intro 29644
= 8 249
imp 29646 83
all 29647
imp 29648 83
spec 91 6 414
subst 29649 0 1 28777 29650
mp 29592 414 29651
intro 29652
mp 177 29645 29653
intro 29654
dne 29655
intro 29656
gen 29657
intro 29658
gen 29659
mp 29596 29610 29660
mp 192 29587 29661
intro 29662
= 178 0
imp 29664 83
= 6 178
imp 29666 83
all 29667
imp 29668 83
imp 29665 29669
imp 183 29670
all 29671
= 0 0
imp 29673 83
= 0 178
imp 29675 83
all 29676
imp 29677 83
imp 29674 29678
ind 183
refl 0
law 29681
mp 29673 414 29682
intro 29683
dne 29684
intro 29685
mp 29679 29680 29686
= 178 178
spec 29667 1 414
refl 178
law 29690
mp 29688 29689 29691
intro 29692
intro 29693
intro 29694
gen 29695
mp 29672 29687 29696
mp 184 29663 29697
intro 29698
mp 171 29464 414
spec 104 1 414
spec 103 5 29701
mp 443 29702 649
mp 189 29700 29703
mp 29462 29463 29704
intro 29705
intro 29706
gen 29707
gen 29708
mp 175 29699 29709
intro 29710
nz 1
law 29712
+ 5 178
= 29714 4483
+ 1 6
= 29716 19738
= 6 0
imp 29717 29718
+ 1 153
= 29720 13
= 153 5
imp 29721 29722
all 29723
spec 46 178 414
spec 29724 0 29725
spec 29719 5 29726
+ 17 6
= 29728 1
+ 153 5
= 29730 1
= 1 2005
refl 4483
law 29733
subst 29732 4483 5 4487 29734
subst 29731 5 4483 29735 414
+ 51 13
= 1 29730
+ 1062 5
= 29739 1
+ 51 18
= 29741 212
spec 4411 1 4412
refl 1350
law 29744
subst 29742 8 13 29743 29745
spec 25731 1 25732
subst 29740 1350 29737 29746 29747
= 29730 13
refl 7
law 29750
subst 29749 6 929 4497 29751
subst 29731 1349 29737 29748 29752
subst 29738 7 29737 29753 29751
+ 17 929
= 29755 1
spec 4338 1 4343
subst 29756 1350 29737 29746 29757
= 29728 25
refl 29714
law 29760
subst 29759 178 212 19752 29761
subst 29729 6008 29737 29758 29762
subst 29729 29737 7 29754 29763
subst 29729 7 4483 29736 29764
mp 29715 29727 29765
mp 29664 29713 29766
mp 83 414 29767
intro 29768
gen 29769
mp 164 414 29770
intro 29771
dne 29772
intro 29773
gen 29774
mp 167 29711 29775
intro 29776
spec 28196 1 414
+ 249 5
= 29779 178
= 1 129
refl 25
law 29782
subst 29781 25 5 414 29783
subst 646 5 25 29784 648
= 29779 1
+ 51 42
s 25
s 129
= 1 29789
= 29789 1
+ 42 51
+ 5 106
+ 29793 51
= 29794 1
+ 1 1062
spec 6009 17 6011
+ 1 1864
+ 5 1866
= 29799 8
refl 29798
law 29801
subst 29800 1864 1062 1872 29802
+ 29793 1
= 29804 4339
spec 22 17 7228
spec 29805 51 29806
subst 29795 29798 29796 29803 29807
subst 29795 29796 29787 29797 29808
s 42
= 1 29794
+ 42 0
s 29812
+ 29793 0
s 29814
= 29815 178
add0 42
law 29817
refl 29813
law 29819
subst 29816 29812 42 29818 29820
addS 42 0
law 29822
subst 29795 29813 29810 29821 29823
refl 29792
law 29825
subst 29811 29792 29810 29824 29826
= 29789 178
spec 1870 1 1871
refl 29788
law 29830
subst 29828 25 42 29829 29831
subst 29791 29810 29792 29827 29832
subst 29791 29792 29787 29809 29833
subst 29790 29788 29787 29834 29831
+ 1072 5
= 29836 1
+ 51 129
= 29838 212
refl 4337
law 29840
subst 29839 25 42 29829 29841
spec 1928 1 1929
subst 29837 4337 29787 29842 29843
= 29779 13
refl 154
law 29846
subst 29845 153 1062 2021 29847
subst 29786 25730 29787 29844 29848
subst 29786 29787 29788 29835 29849
subst 29780 25 5 29785 29850
mp 155 29778 29851
intro 29852
mp 28198 414 29853
intro 29854
gen 29855
mp 101 414 29856
intro 29857
dne 29858
intro 29859
gen 29860
gen 29861
mp 161 29777 29862
intro 29863
+ 24673 1
= 29865 140
imp 29866 83
all 29867
imp 29868 83
* 536 121
+ 29870 1
= 29871 24673
imp 29872 83
all 29873
imp 29874 83
* 5 106
+ 29876 1538
+ 24673 29877
= 29878 140
spec 29873 29877 414
* 17 121
+ 29881 64
+ 29870 29882
= 29883 3226
+ 536 17
= 1 29885
refl 9809
law 29887
subst 29886 9809 121 414 29888
subst 28326 121 9809 29889 28328
* 29885 5
+ 29881 29891
+ 29870 29892
* 29885 1
= 29893 29894
= 1 1324
refl 107
law 29897
subst 29896 107 17 414 29898
subst 24748 17 107 29899 24888
= 29893 1
* 106 228
+ 29876 29902
+ 8629 29903
+ 64 29904
* 9809 107
* 29885 1324
= 1 29907
= 29907 1
* 5804 1869
+ 17 536
+ 5 121
* 29911 29912
= 29913 1
+ 64 29876
+ 8629 29902
+ 29915 29916
* 5 17
+ 29918 29881
* 5 536
* 121 536
+ 29920 29921
+ 29919 29922
= 29923 1
+ 29876 29916
+ 64 29925
+ 29881 29922
+ 29918 29927
+ 29918 1
= 29928 29929
+ 29920 1
+ 29881 29931
+ 29881 1
+ 29920 29933
= 29932 29934
+ 29902 8
+ 29902 1
+ 5 29937
= 29936 29938
all 29939
spec 34 29876 414
spec 29940 8629 29941
spec 29935 29902 29942
refl 29926
law 29944
subst 29930 29925 29904 29943 29945
+ 29919 1
+ 29918 29933
= 29947 29948
* 17 106
+ 29950 5
+ 29951 1
+ 29950 8
= 29952 29953
all 29954
spec 23 64 414
spec 29955 29876 29956
spec 29949 29916 29957
subst 29924 29926 29905 29946 29958
* 5 1869
* 228 1869
+ 29960 29961
* 17 29912
* 536 29912
+ 29963 29964
= 29965 1
+ 29915 29961
+ 29919 29964
= 29968 29947
= 29964 1
+ 8607 24673
+ 8611 29870
= 29972 1
+ 8629 24673
+ 29920 29870
= 29975 29931
* 1 536
= 8612 29977
spec 66 228 414
spec 29978 106 29979
refl 29974
law 29981
subst 29976 24673 29902 29980 29982
+ 1 29870
= 29972 29984
spec 29978 1 29979
refl 29971
law 29987
subst 29985 8607 8629 29986 29988
subst 29973 29974 29916 29983 29989
* 551 8
* 551 5
* 551 1
+ 29992 29993
= 29991 29994
all 29995
spec 74 228 414
spec 29996 1 29997
spec 8614 106 29998
subst 29970 29971 29916 29990 29999
refl 29967
law 30001
subst 29969 29961 29916 30000 30002
+ 1 29964
= 29965 30004
= 29963 1
+ 59 29876
+ 69 29881
+ 1 29881
= 30008 30009
= 70 938
spec 66 5 414
spec 30011 1 30012
refl 30007
law 30014
subst 30010 59 64 30013 30015
spec 878 1 879
spec 72 106 30017
subst 30006 30007 29915 30016 30018
refl 29962
law 30020
subst 30005 29960 29915 30019 30021
subst 29966 29967 29917 30003 30022
* 29911 1
+ 70 8612
= 30024 30025
* 129 1
+ 875 59
= 30027 30028
all 30029
spec 80 5 414
spec 30030 228 30031
spec 30026 1869 30032
subst 29914 29962 29917 30023 30033
subst 29914 29917 29905 29959 30034
* 5804 107
* 29911 1324
= 30037 30024
refl 30036
law 30039
subst 30038 107 1869 29504 30040
* 1 1324
= 29907 30042
+ 1 536
= 611 30044
spec 15 228 414
spec 30045 5 30046
refl 29906
law 30048
subst 30043 9809 5804 30047 30049
subst 29909 30036 29910 30041 30050
subst 29909 29910 29905 30035 30051
subst 29908 29906 29905 30052 30049
+ 8629 29876
+ 64 30054
+ 29902 30055
+ 29920 29881
+ 29918 30057
+ 29921 30058
= 30059 1
+ 29902 30054
+ 64 30061
+ 29921 30057
+ 29918 30063
= 30064 29929
= 30063 1
+ 29902 29876
+ 8629 30067
+ 29921 29881
+ 29920 30069
= 30070 29931
+ 29921 1
+ 1 29921
= 30072 30073
spec 15 29902 414
spec 30074 29876 30075
refl 30068
law 30077
subst 30071 30067 29903 30076 30078
+ 29921 29931
+ 29920 30072
= 30080 30081
* 228 551
+ 30083 8
+ 30083 1
+ 5 30085
= 30084 30086
all 30087
spec 34 29902 414
spec 30088 8629 30089
spec 30082 29876 30090
subst 30066 30068 29904 30079 30091
refl 30062
law 30093
subst 30065 30061 29904 30092 30094
+ 29921 29929
+ 29918 30072
= 30096 30097
spec 30088 64 30089
spec 30098 30054 30099
subst 30060 30062 29905 30095 30100
* 9809 1
+ 29876 30102
+ 29902 30103
+ 29921 29892
= 30105 30072
= 29892 1
+ 64 8629
+ 29876 30108
+ 29918 29920
+ 29881 30110
= 30111 1
+ 29876 8629
+ 64 30113
+ 29881 29920
+ 29918 30115
= 30116 29929
= 29933 30009
spec 15 29876 414
spec 30118 8629 30119
refl 30114
law 30121
subst 30117 30113 30054 30120 30122
+ 29881 29929
= 30124 29948
spec 29940 64 29941
spec 30125 8629 30126
subst 30112 30114 30055 30123 30127
= 29892 29933
= 29891 1
* 29911 5
= 30131 1
+ 69 8611
= 30133 1
+ 64 8607
+ 29918 8611
= 30136 29929
refl 30135
law 30138
subst 30137 8607 8629 29986 30139
+ 1 8611
= 30133 30141
refl 8957
law 30143
subst 30142 59 64 30013 30144
subst 30134 30135 30108 30140 30145
spec 30026 1 30032
subst 30132 8957 30108 30146 30147
= 29891 64
refl 30102
law 30150
subst 30149 9809 5804 30047 30151
subst 30130 8956 30108 30148 30152
refl 30103
law 30154
subst 30129 30102 30108 30153 30155
subst 30107 30109 30055 30128 30156
refl 30104
law 30158
subst 30106 30103 30055 30157 30159
+ 1 29892
= 29893 30161
+ 24673 30103
refl 30163
law 30164
subst 30162 24673 29902 29980 30165
subst 29901 30104 30056 30160 30166
subst 29901 30056 29905 30101 30167
subst 29901 29905 29906 30053 30168
subst 29895 107 17 29900 30169
subst 29884 9809 121 29890 30170
mp 29879 29880 30171
intro 30172
mp 29875 414 30173
intro 30174
gen 30175
mp 110 414 30176
intro 30177
dne 30178
mp 29869 414 30179
intro 30180
gen 30181
mp 125 414 30182
intro 30183
dne 30184
intro 30185
intro 30186
gen 30187
gen 30188
gen 30189
gen 30190
mp 152 29864 30191
intro 30192
+ 228 106
+ 30194 1
= 30195 127
imp 30196 83
all 30197
imp 30198 83
+ 536 121
+ 30200 1
= 30201 30194
imp 30202 83
all 30203
imp 30204 83
+ 30194 8
= 30206 127
spec 30203 8 414
+ 30200 18
= 30209 1869
+ 29885 1
= 30209 30211
= 30209 1
+ 106 228
+ 5 30214
+ 1 30215
+ 9809 107
+ 29885 1324
= 1 30218
= 30218 1
+ 5804 1869
+ 29911 29912
= 30222 1
+ 1 30214
+ 5 30224
spec 32 30214 27567
+ 228 1869
+ 5 30227
+ 536 29912
+ 17 30229
= 30230 25
= 30229 1
+ 1 30194
+ 5 30200
= 30234 8
spec 30045 106 30046
refl 30233
law 30237
subst 30235 30194 30214 30236 30238
+ 551 8
+ 551 1
+ 5 30241
= 30240 30242
all 30243
spec 34 228 414
spec 30244 1 30245
spec 6438 106 30246
subst 30232 30233 30224 30239 30247
refl 30228
law 30249
subst 30231 30227 30224 30248 30250
+ 29911 1
+ 17 611
= 30252 30253
spec 4068 228 4069
spec 30254 1869 30255
subst 30223 30228 30225 30251 30256
subst 30223 30225 30216 30226 30257
+ 5804 107
+ 29911 1324
= 30260 30252
refl 30259
law 30262
subst 30261 107 1869 29504 30263
+ 1 1324
= 30218 30265
refl 30217
law 30267
subst 30266 9809 5804 30047 30268
subst 30220 30259 30221 30264 30269
subst 30220 30221 30216 30258 30270
subst 30219 30217 30216 30271 30268
+ 30214 13
+ 121 536
+ 5 17
+ 30274 30275
= 30276 1
+ 1 5804
+ 106 30278
+ 5 29911
+ 121 30280
= 30281 1
+ 106 5804
+ 1 30283
+ 121 29911
+ 5 30285
= 30286 8
+ 121 25
+ 17 122
= 30288 30289
spec 29510 5 29511
spec 30290 228 30291
refl 30284
law 30293
subst 30287 30283 30215 30292 30294
spec 29510 1 29511
spec 1180 5804 30296
subst 30282 30284 30216 30295 30297
+ 228 13
+ 106 30299
+ 536 30275
+ 121 30301
= 30302 122
= 30301 1
+ 1 9809
+ 5 29885
= 30306 8
refl 30305
law 30308
subst 30307 9809 5804 30047 30309
spec 6438 5 30246
subst 30304 30305 30278 30310 30311
refl 30300
law 30313
subst 30303 30299 30278 30312 30314
+ 30274 1
+ 121 611
= 30316 30317
+ 9809 1
= 30319 6490
all 30320
spec 23 106 414
spec 30321 228 30322
spec 30318 13 30323
subst 30277 30300 30279 30315 30324
subst 30277 30279 30216 30298 30325
+ 30214 8
+ 30274 18
= 30328 30316
refl 30327
law 30330
subst 30329 8 13 29743 30331
+ 1 18
= 30209 30333
refl 30206
law 30335
subst 30334 30194 30214 30236 30336
subst 30213 30327 30273 30332 30337
subst 30213 30273 30216 30326 30338
subst 30213 30216 30217 30272 30339
subst 30212 107 17 29900 30340
subst 30210 9809 121 29890 30341
mp 30207 30208 30342
intro 30343
mp 30205 414 30344
intro 30345
gen 30346
mp 110 414 30347
intro 30348
dne 30349
mp 30199 414 30350
intro 30351
gen 30352
mp 125 414 30353
intro 30354
dne 30355
intro 30356
intro 30357
gen 30358
gen 30359
gen 30360
gen 30361
mp 139 30193 30362
intro 30363
= 122 17
imp 30365 83
all 30366
imp 30367 83
= 1178 17
spec 24714 8 414
+ 228 18
= 30371 1
= 30371 13
+ 228 17
= 1 30374
refl 1324
law 30376
subst 30375 1324 106 414 30377
subst 797 106 1324 30378 799
+ 1 29912
+ 30374 5
= 1 30381
= 30381 1
+ 29912 1
+ 17 228
+ 30385 5
= 30386 1
+ 5 5788
spec 32 121 27567
+ 17 9809
= 30390 25
refl 1179
law 30392
subst 30391 122 5788 9812 30393
+ 30385 1
+ 17 605
= 30395 30396
spec 4068 121 4069
spec 30397 1 30398
subst 30387 1179 30388 30394 30399
subst 30387 30388 30380 30389 30400
= 30381 13
spec 9535 5 9536
refl 1325
law 30404
subst 30402 1324 29912 30403 30405
subst 30383 30384 30380 30401 30406
subst 30382 1325 30380 30407 30405
+ 121 13
+ 228 30275
= 30410 1
+ 5 30374
= 30412 8
refl 30265
law 30414
subst 30413 1324 29912 30403 30415
spec 6492 5 6493
subst 30411 30265 30380 30416 30417
= 30371 605
refl 1178
law 30420
subst 30419 8 13 29743 30421
subst 30372 30409 30380 30418 30422
subst 30372 30380 1325 30408 30423
subst 30373 1324 106 30379 30424
subst 30372 107 17 29900 30425
mp 30369 30370 30426
intro 30427
mp 24716 414 30428
intro 30429
gen 30430
mp 110 414 30431
intro 30432
dne 30433
mp 30368 414 30434
intro 30435
gen 30436
mp 110 414 30437
intro 30438
dne 30439
intro 30440
intro 30441
gen 30442
gen 30443
gen 30444
mp 120 30364 30445
intro 30446
= 4483 1
spec 100 0 414
= 2005 1
subst 30450 5 1 414 4487
mp 30448 30449 30451
intro 30452
intro 30453
gen 30454
gen 30455
mp 105 30447 30456
intro 30457
= 3800 178
spec 94 51 414
= 1 6
subst 30461 178 212 19752 29691
subst 19737 212 178 30462 18236
mp 30459 30460 30463
intro 30464
gen 30465
mp 97 30458 30466
intro 30467
spec 89 1 414
spec 3 1 414
mp 3 30469 30470
intro 30471
gen 30472
mp 92 30468 30473
intro 30474
= 19738 1
spec 84 0 414
mp 30476 30477 19742
intro 30478
gen 30479
mp 87 30475 30480
intro 30481
+ 106 17
* 30483 5
= 30484 1
* 1 18
* 5 30483
= 30487 1
+ 938 64
+ 29876 29918
= 30490 1
+ 70 64
+ 142 29918
+ 142 1
= 30493 30494
spec 66 1 414
spec 65 5 30496
refl 30492
law 30498
subst 30495 64 59 30497 30499
+ 1 29918
= 30490 30501
spec 65 17 30496
refl 30489
law 30504
subst 30502 938 70 30503 30505
subst 30491 30492 77 30500 30506
* 5 107
+ 29876 59
= 30508 30509
spec 73 17 975
spec 30510 5 30511
subst 30488 30489 77 30507 30512
* 30483 1
* 1 30483
= 30514 30515
spec 66 18 414
spec 30516 1 30517
subst 30485 30486 77 30513 30518
gen 30519
gen 30520
gen 30521
mp 81 30482 30522
intro 30523
* 17 29714
* 17 178
+ 69 30526
= 30525 30527
imp 72 30528
all 30529
* 5 19738
* 5 0
+ 59 30532
= 30531 30533
ind 72
* 17 4483
= 30536 1
= 69 1
+ 59 0
+ 69 0
= 30540 24650
* 17 0
= 1 30542
mul0 5
law 30544
refl 30532
law 30546
subst 30543 30532 0 30545 30547
refl 30539
law 30549
subst 30541 0 30532 30548 30550
= 1 30540
add0 59
law 30553
subst 30552 30539 59 30554 30550
subst 30538 30539 30533 30551 30555
= 30536 70
refl 30531
law 30558
subst 30557 19738 1 19742 30559
subst 30537 59 30533 30556 30560
mp 30534 30535 30561
* 106 29728
= 30563 1
* 17 9
s 18
* 106 30566
= 30567 1
+ 68 17
* 106 18
+ 30570 106
= 30571 1
+ 71 17
+ 24657 142
+ 30574 106
= 30575 1
+ 70 17
+ 69 30577
+ 142 106
+ 24657 30579
= 30580 24662
* 106 6
= 1 30582
mulS 17 1
law 30584
refl 30526
law 30586
subst 30583 30526 30577 30585 30587
refl 30578
law 30589
subst 30581 30577 30526 30588 30590
+ 30574 1
+ 24657 30494
= 30592 30593
+ 255 5
+ 30595 1
+ 255 8
= 30596 30597
all 30598
spec 23 69 414
spec 30599 70 30600
spec 30594 17 30601
subst 30576 30578 30527 30591 30602
= 30571 1869
refl 30569
law 30605
subst 30604 68 71 414 30606
subst 30572 30573 30527 30603 30607
mulS 17 8
law 30609
subst 30568 30569 30527 30608 30610
= 30563 875
addS 5 1
law 30613
refl 30525
law 30615
subst 30612 29714 9 30614 30616
subst 30564 30565 30527 30611 30617
intro 30618
gen 30619
mp 30530 30562 30620
gen 30621
gen 30622
mp 75 30524 30623
intro 30624
* 5 178
* 178 5
= 30626 30627
imp 65 30628
all 30629
= 24992 48
ind 65
= 30532 1
= 1 3974
spec 49 1 414
refl 48
law 30636
subst 30634 48 0 30635 30637
mul0 1
law 30639
subst 30633 0 48 30638 30640
mp 30631 30632 30641
* 17 6
= 30643 1
+ 59 5
+ 69 17
= 30646 1
+ 64 5
* 6 17
= 1 30649
spec 62 1 414
spec 61 5 30651
refl 30627
law 30653
subst 30650 30627 30648 30652 30654
= 30646 42
refl 30645
law 30657
subst 30656 59 64 414 30658
subst 30647 30648 30627 30655 30659
mulS 5 1
law 30661
subst 30644 30645 30627 30660 30662
intro 30663
gen 30664
mp 30630 30642 30665
gen 30666
mp 67 30625 30667
intro 30668
* 6 178
+ 30626 178
= 30670 30671
imp 61 30672
all 30673
* 178 0
+ 24992 0
= 30675 30676
ind 61
* 6 0
= 30679 1
+ 30532 0
= 1 30681
add0 24992
law 30683
refl 30676
law 30685
subst 30682 30676 24992 30684 30686
= 1 30532
refl 24992
law 30689
subst 30688 24992 0 30640 30690
subst 28771 24992 30676 30687 30691
mul0 178
law 30693
subst 30680 0 30676 30692 30694
mp 30677 30678 30695
* 153 6
= 30697 1
+ 58 6
+ 28215 153
= 30700 1
+ 60 6
+ 69 5
+ 30703 153
= 30704 1
+ 60 5
s 30706
+ 30703 17
s 30708
= 30709 1
+ 30645 1
s 30711
+ 30646 5
s 30713
= 30714 1
+ 30645 178
+ 30646 6
= 30717 29716
= 1 30643
refl 30626
law 30720
subst 30719 30626 30645 30662 30721
refl 30716
law 30723
subst 30718 30645 30626 30722 30724
= 1 30717
addS 30645 1
law 30727
subst 30726 30716 30712 30728 30724
subst 30715 30716 30671 30725 30729
= 30709 178
+ 30703 1
+ 24650 5
= 30732 30733
+ 24657 5
+ 30735 1
+ 24662 5
= 30736 30737
all 30738
spec 29 59 414
spec 30739 1 30740
spec 30734 5 30741
refl 30707
law 30743
subst 30731 30706 30711 30742 30744
subst 30710 30712 30671 30730 30745
addS 60 5
law 30747
subst 30705 30707 30671 30746 30748
= 30700 29720
refl 30699
law 30751
subst 30750 58 60 414 30752
subst 30701 30702 30671 30749 30753
mulS 6 1
law 30755
subst 30698 30699 30671 30754 30756
intro 30757
gen 30758
mp 30674 30696 30759
gen 30760
mp 63 30669 30761
intro 30762
* 51 178
= 30764 178
imp 56 30765
all 30766
* 51 0
= 30768 0
ind 56
mul0 51
law 30771
mp 30769 30770 30772
* 51 6
= 30774 1
+ 55 51
+ 908 51
= 30777 1
+ 55 0
s 30779
+ 908 0
s 30781
= 30782 1
s 55
s 908
= 30785 178
refl 30784
law 30787
subst 30786 55 1 414 30788
= 30782 178
add0 55
law 30791
refl 30780
law 30793
subst 30790 30779 55 30792 30794
subst 30783 30784 178 30789 30795
addS 55 0
law 30797
subst 30778 30780 178 30796 30798
mulS 51 1
law 30800
subst 30775 30776 178 30799 30801
intro 30802
gen 30803
mp 30767 30773 30804
mp 57 30763 30805
intro 30806
= 853 1
+ 24992 1
+ 30532 5
= 30810 1
= 30810 13
refl 30809
law 30813
subst 30812 24992 0 30640 30814
subst 30811 2 1 30470 30815
mulS 1 0
law 30817
subst 30808 30809 1 30816 30818
gen 30819
mp 54 30807 30820
intro 30821
* 0 178
= 30823 0
imp 49 30824
all 30825
* 0 0
= 30827 0
ind 49
mul0 0
law 30830
mp 30828 30829 30831
* 0 6
= 30833 1
+ 48 0
+ 3974 0
= 30836 1
add0 48
law 30838
subst 30837 48 0 414 30839
mulS 0 1
law 30841
subst 30834 30835 0 30840 30842
intro 30843
gen 30844
mp 30826 30832 30845
mp 50 30822 30846
intro 30847
= 107 25
imp 30849 681
= 122 8
imp 30851 24799
all 30852
spec 40 17 414
spec 30853 5 30854
spec 30850 1 30855
= 129 1
= 29793 1
spec 14 5 18235
subst 30858 13 8 30859 414
subst 30857 42 8 30860 29829
mp 36 30856 30861
intro 30862
gen 30863
gen 30864
gen 30865
mp 47 30848 30866
intro 30867
+ 17 178
= 30869 29714
imp 30870 37
imp 38 30871
all 30872
= 4483 19738
imp 30874 98
ind 38
subst 30450 19738 1 19742 414
subst 272 4483 1 30877 29735
intro 30878
mp 30875 30876 30879
= 29788 9
inj 25 8
law 30882
+ 106 6
= 30884 1
subst 30885 29714 9 30614 414
= 1 30884
addS 17 1
law 30888
refl 30869
law 30890
subst 30887 30869 29788 30889 30891
subst 29791 30869 9 30886 30892
mp 30881 30883 30893
mp 36 414 30894
intro 30895
intro 30896
gen 30897
mp 30873 30880 30898
gen 30899
gen 30900
mp 41 30868 30901
intro 30902
+ 106 18
= 30904 1
+ 30483 5
= 30906 1
+ 30275 1
+ 17 106
+ 30909 1
+ 17 107
= 30910 30911
spec 4068 17 4069
spec 30912 1 30913
= 30906 13
spec 1870 5 1871
refl 19
law 30917
subst 30915 18 30275 30916 30918
subst 30907 30908 31 30914 30919
= 1 30906
+ 30483 1
+ 106 25
= 30922 30923
spec 1327 5 1328
spec 30924 1 30925
subst 30921 19 20 30926 30918
subst 30905 19 31 30920 30927
gen 30928
gen 30929
gen 30930
mp 35 30903 30931
intro 30932
+ 17 13
+ 129 17
= 1 30935
spec 1327 1 1328
spec 4067 5 30937
refl 26
law 30939
subst 30936 26 30934 30938 30940
= 30904 107
refl 20
law 30943
subst 30942 8 13 29743 30944
subst 30905 30934 26 30941 30945
subst 30907 20 26 30946 30926
gen 30947
gen 30948
gen 30949
mp 30 30933 30950
intro 30951
+ 18 178
+ 17 29714
= 30953 30954
imp 21 30955
all 30956
+ 8 0
+ 5 19738
= 30958 30959
ind 21
+ 18 0
= 30962 1
= 18 25
= 1 4483
refl 19738
law 30966
subst 30965 19738 1 19742 30967
refl 8
law 30969
subst 30964 1 19738 30968 30970
add0 8
law 30972
subst 30963 8 30959 30971 30973
mp 30960 30961 30974
+ 30483 6
= 30976 1
s 19
s 30906
= 30979 1
s 20
s 30904
= 30982 1
+ 17 9
+ 106 30566
= 30985 107
= 1 29728
subst 30987 29714 9 30614 29761
refl 30984
law 30989
subst 30986 9 29714 30988 30990
= 1 30985
addS 17 8
law 30993
subst 30992 30984 30981 30994 30990
subst 30983 30984 30954 30991 30995
= 30979 178
refl 30978
law 30998
subst 30997 19 20 414 30999
subst 30980 30981 30954 30996 31000
addS 18 1
law 31002
subst 30977 30978 30954 31001 31003
intro 31004
gen 31005
mp 30957 30975 31006
gen 31007
gen 31008
mp 24 30952 31009
intro 31010
+ 178 5
= 29714 31012
imp 14 31013
all 31014
= 19738 2
ind 14
+ 0 5
= 1 31018
refl 2
law 31020
subst 31019 2 1 30470 31021
subst 30448 1 2 31022 19742
mp 31016 31017 31023
= 30566 1
s 13
+ 6 17
= 1 31027
spec 11 1 414
spec 10 5 31029
refl 31012
law 31031
subst 31028 31012 31026 31030 31032
= 30566 178
refl 9
law 31035
subst 31034 8 13 414 31036
subst 31025 31026 31012 31033 31037
subst 29729 9 31012 31038 30614
intro 31039
gen 31040
mp 31015 31024 31041
gen 31042
mp 16 31011 31043
intro 31044
+ 6 178
s 29714
= 31046 31047
imp 10 31048
all 31049
+ 178 0
= 31051 19739
ind 10
+ 6 0
= 31054 1
subst 29666 1 19738 30968 29691
add0 178
law 31057
subst 31055 178 19739 31056 31058
mp 31052 31053 31059
+ 153 6
= 31061 1
s 7
s 29730
= 31064 1
s 9
s 30566
= 31067 178
refl 31066
law 31069
subst 31068 9 29714 30988 31070
= 31064 178
refl 31063
law 31073
subst 31072 7 9 414 31074
subst 31065 31066 31047 31071 31075
addS 6 1
law 31077
subst 31062 31063 31047 31076 31078
intro 31079
gen 31080
mp 31050 31060 31081
gen 31082
mp 12 31045 31083
intro 31084
+ 0 178
= 31086 178
imp 3 31087
all 31088
+ 0 0
= 31090 0
ind 3
add0 0
law 31093
mp 31091 31092 31094
+ 0 6
= 31096 1
s 2
s 31018
= 31099 178
refl 31098
law 31101
subst 31100 2 1 414 31102
addS 0 1
law 31104
subst 31097 31098 178 31103 31105
intro 31106
gen 31107
mp 31089 31095 31108
mp 4 31085 31109"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 7
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 1
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 6
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 1
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 1
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 1
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 1
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 1
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 1
theorem result12 : part12.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part12.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 7 result1
    (link Peanis.Theory.pa target part1.rest 1 result2
    (link Peanis.Theory.pa target part2.rest 6 result3
    (link Peanis.Theory.pa target part3.rest 1 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 1 result6
    (link Peanis.Theory.pa target part6.rest 1 result7
    (link Peanis.Theory.pa target part7.rest 1 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 1 result11
    (link Peanis.Theory.pa target part11.rest 1 result12 bodyOk)))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n1) + n2) = ((Nat.succ n0) * (((Nat.succ (Nat.succ (Nat.succ 0))) * n0) + (Nat.succ (Nat.succ 0))))) → False)) → False) → (((Nat.succ (Nat.succ 0)) * n1) = ((Nat.succ n0) * (((Nat.succ (Nat.succ (Nat.succ 0))) * n0) + (Nat.succ (Nat.succ 0))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n1) + n2) = ((Nat.succ n0) * (((Nat.succ (Nat.succ (Nat.succ 0))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → False)) → False) → (((Nat.succ (Nat.succ 0)) * n1) = ((Nat.succ n0) * (((Nat.succ (Nat.succ (Nat.succ 0))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → ((((Nat.succ (Nat.succ 0)) * n2) = ((Nat.succ n0) * (((Nat.succ (Nat.succ (Nat.succ 0))) * n0) + (Nat.succ (Nat.succ 0))))) → ((((Nat.succ (Nat.succ 0)) * n3) = ((Nat.succ n1) * (((Nat.succ (Nat.succ (Nat.succ 0))) * n1) + (Nat.succ (Nat.succ 0))))) → ((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n3) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → ((((Nat.succ (Nat.succ 0)) * n2) = ((Nat.succ n0) * (((Nat.succ (Nat.succ (Nat.succ 0))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → ((((Nat.succ (Nat.succ 0)) * n3) = ((Nat.succ n1) * (((Nat.succ (Nat.succ (Nat.succ 0))) * n1) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → ((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n3) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = ((Nat.succ n0) * (((Nat.succ (Nat.succ (Nat.succ 0))) * n0) + (Nat.succ (Nat.succ 0))))) → ((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = ((Nat.succ n0) * (((Nat.succ (Nat.succ (Nat.succ 0))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → ((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = ((Nat.succ n0) * (((Nat.succ (Nat.succ (Nat.succ 0))) * n0) + (Nat.succ (Nat.succ 0))))) → ((((Nat.succ (Nat.succ 0)) * n2) = ((Nat.succ n0) * (((Nat.succ (Nat.succ (Nat.succ 0))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → ((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n2) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = ((Nat.succ n0) * (((Nat.succ (Nat.succ (Nat.succ 0))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → ((((Nat.succ (Nat.succ 0)) * n2) = ((Nat.succ (Nat.succ n0)) * (((Nat.succ (Nat.succ (Nat.succ 0))) * (Nat.succ n0)) + (Nat.succ (Nat.succ 0))))) → ((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n2) → False)) → False)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) = ((Nat.succ n0) * (((Nat.succ (Nat.succ (Nat.succ 0))) * n0) + (Nat.succ (Nat.succ 0))))) → ((((Nat.succ (Nat.succ 0)) * n3) = ((Nat.succ n1) * (((Nat.succ (Nat.succ (Nat.succ 0))) * n1) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → ((n2 = n3) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n1) + n2) = ((Nat.succ n0) * (((Nat.succ (Nat.succ (Nat.succ 0))) * n0) + (Nat.succ (Nat.succ 0)))))) → (((Nat.succ (Nat.succ 0)) * n1) = ((Nat.succ n0) * (((Nat.succ (Nat.succ (Nat.succ 0))) * n0) + (Nat.succ (Nat.succ 0))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n1) + n2) = ((Nat.succ n0) * (((Nat.succ (Nat.succ (Nat.succ 0))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) → (((Nat.succ (Nat.succ 0)) * n1) = ((Nat.succ n0) * (((Nat.succ (Nat.succ (Nat.succ 0))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → ((((Nat.succ (Nat.succ 0)) * n2) = ((Nat.succ n0) * (((Nat.succ (Nat.succ (Nat.succ 0))) * n0) + (Nat.succ (Nat.succ 0))))) → ((((Nat.succ (Nat.succ 0)) * n3) = ((Nat.succ n1) * (((Nat.succ (Nat.succ (Nat.succ 0))) * n1) + (Nat.succ (Nat.succ 0))))) → (∃ n4 : Nat, (((Nat.succ n2) + n4) = n3))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → ((((Nat.succ (Nat.succ 0)) * n2) = ((Nat.succ n0) * (((Nat.succ (Nat.succ (Nat.succ 0))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → ((((Nat.succ (Nat.succ 0)) * n3) = ((Nat.succ n1) * (((Nat.succ (Nat.succ (Nat.succ 0))) * n1) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → (∃ n4 : Nat, (((Nat.succ n2) + n4) = n3))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = ((Nat.succ n0) * (((Nat.succ (Nat.succ (Nat.succ 0))) * n0) + (Nat.succ (Nat.succ 0))))) → (∃ n2 : Nat, (((Nat.succ 0) + n2) = n1))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = ((Nat.succ n0) * (((Nat.succ (Nat.succ (Nat.succ 0))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → (∃ n2 : Nat, (((Nat.succ 0) + n2) = n1))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = ((Nat.succ n0) * (((Nat.succ (Nat.succ (Nat.succ 0))) * n0) + (Nat.succ (Nat.succ 0))))) → ((((Nat.succ (Nat.succ 0)) * n2) = ((Nat.succ n0) * (((Nat.succ (Nat.succ (Nat.succ 0))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → (∃ n3 : Nat, (((Nat.succ n1) + n3) = n2))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = ((Nat.succ n0) * (((Nat.succ (Nat.succ (Nat.succ 0))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → ((((Nat.succ (Nat.succ 0)) * n2) = ((Nat.succ (Nat.succ n0)) * (((Nat.succ (Nat.succ (Nat.succ 0))) * (Nat.succ n0)) + (Nat.succ (Nat.succ 0))))) → (∃ n3 : Nat, (((Nat.succ n1) + n3) = n2))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) = ((Nat.succ n0) * (((Nat.succ (Nat.succ (Nat.succ 0))) * n0) + (Nat.succ (Nat.succ 0))))) → ((((Nat.succ (Nat.succ 0)) * n3) = ((Nat.succ n1) * (((Nat.succ (Nat.succ (Nat.succ 0))) * n1) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → ((n2 = n3) → False))))))))))))))) :=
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
